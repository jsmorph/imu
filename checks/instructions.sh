#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
out=build/arm
elf=$out/mps2-an500.elf
serial=$out/count.serial
cases=$(awk '/^const unsigned int case_count = / {print $6+0}' "$out/vectors.c")
test "$cases" -gt 0

qemu-system-arm -M mps2-an500 -display none -semihosting-config enable=on,target=native \
    -monitor none -serial "file:$serial" -kernel "$elf" -accel tcg,one-insn-per-tb=on \
    -d exec,nochain </dev/null 2>&1 |
awk -v cases="$cases" '
    !/^Trace / { print > "/dev/stderr"; next }
    $5 == "lxf_velocity" { inside = 1 }
    inside && ($5 == "main" || $5 == "check") {
        print "case", completed+0, "instructions", count
        ++completed
        count = inside = 0
    }
    inside {
        ++count
        if (!completed) ++first[$5]
    }
    END {
        if (inside || completed != cases) {
            print "Incomplete velocity trace" > "/dev/stderr"
            exit 1
        }
        for (name in first) print "case 0 symbol", name, first[name]
    }'
cmp "$serial" "$out/mps2-an500.serial"
