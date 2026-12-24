#!/usr/bin/env bash
set -euo pipefail
root=$PWD
out=$root/build/arm
python3 -B checks/cortex.py >"$out/vectors.c"
cd "$1"
inputs=("$out/velocity.c" "$root/checks/cortex.c" "$out/vectors.c")
# Run both analysis tools on the linked image, including register-based accesses.
export STACK_SIZE=0x8000
unset STACK_DEPTHS
assembly=()
for source in "${inputs[@]}"; do
    name=${source##*/}
    assembly+=("$out/${name%.c}.s")
    "$CCOMP" ${CCOMP_STDLIB:+-stdlib "$CCOMP_STDLIB"} -fno-common -S "$source" -o "${assembly[-1]}"
done
for board in mps2-an500 nucleo-f767zi; do
    elf=$out/$board.elf
    BOARD=$board baremetal/armv7m/build.sh "$elf" "${inputs[@]}"
    arm-none-eabi-objdump -d --no-show-raw-insn "$elf" >"$elf.dis"
    stack=$(arm-none-eabi-nm "$elf" | awk '$3 == "__stack_top" { t=$1 } $3 == "__stack_bottom" { b=$1 }
        END { if (!t || !b) exit 1; print "0x" t " - 0x" b }')
    baremetal/armv7m/stack-bound.sh -r main -l "$((stack))" -d "$elf.dis" "$out/velocity.depth" \
        "${assembly[@]}" >"$elf.bound"
    python3 -B "$root/checks/arm_access.py" "$elf"
    arm-none-eabi-size -A "$elf"
    cat "$elf.bound"
done
serial=$out/mps2-an500.serial
status=0
qemu-system-arm -M mps2-an500 -display none -semihosting-config enable=on,target=native \
    -monitor none -serial "file:$serial" -kernel "$out/mps2-an500.elf" </dev/null || status=$?
cat "$serial"
if (( status )); then exit "$status"; fi
read -r bound _ <"$out/mps2-an500.elf.bound"
awk -v bound="$bound" '
    NR == 1 && /^heap top [0-9]+$/ && $3 > 4096 && $3 <= 65536 { heap = 1 }
    NR == 2 && /^R:exit 0 stack [0-9]+$/ && $4 > 0 && $4 <= bound { stack = 1 }
    END { exit !(heap && stack && NR == 2) }
' "$serial"
