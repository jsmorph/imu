"""Check the constant addresses of Cortex-M7 VFP accesses reported by LeanExe."""
from pathlib import Path
import re
import subprocess
import sys


branch = re.compile(r"b(?:l|eq|ne|cs|cc|hs|lo|mi|pl|vs|vc|hi|ls|ge|lt|gt|le|al)?(?:\.[nw])?")
access = re.compile(r"access-check: [^:]+: +([0-9a-f]+):\t(vldr|vstr)\td\d+, \[\w+\]")


def instructions(lines):
    code, entries = {}, set()
    for line in lines:
        if m := re.fullmatch(r"([0-9a-f]+) <[^>]+>:", line):
            entries.add(int(m[1], 16))
            continue
        if not (m := re.match(r"^ *([0-9a-f]+):\t([^\t]+)(?:\t([^\t]+))?", line)):
            continue
        addr, op, args = int(m[1], 16), m[2], m[3] or ""
        if addr in code:
            raise ValueError(f"Repeated instruction address {addr:x}")
        if not args:
            code[addr] = ("", "")
            continue
        code[addr] = (op, args)
        if branch.fullmatch(op):
            entries.add(int(args.split()[0], 16))
        elif op in ("bx", "bxeq") and args == "lr":
            continue
        elif (op.startswith(("cb", "tb")) or re.search(r"(?<!\[)\bpc\b", args) or
              (op.startswith("b") and not op.startswith(("bic", "bkpt", "bfi", "bfc")))):
            raise ValueError(f"Unsupported control transfer at {addr:x}")
    return code, entries


def addresses(code, entries):
    """Track constant assignments only along a single fall-through path."""
    regs = {}
    for addr, (op, args) in code.items():
        if addr in entries:
            regs.clear()
        dst, _, src = args.partition(", ")
        if op == "movw":
            regs[dst] = int(src.removeprefix("#"))
        elif op == "movt" and dst in regs:
            regs[dst] = (regs[dst] & 65535) | (int(src.removeprefix("#")) << 16)
        elif op == "mov" and src in regs:
            regs[dst] = regs[src]
        elif op in ("mov", "movs", "movt", "adds", "adds.w", "adc.w", "mla"):
            regs.pop(dst, None)
        elif op == "umull":
            regs.pop(dst, None)
            regs.pop(src.split(", ")[0], None)
        elif op in ("ldr", "str") and src.endswith("]"):
            if op == "ldr":
                regs.pop(dst, None)
        elif op in ("vldr", "vstr"):
            if m := re.fullmatch(r"d\d+, \[(\w+)\]", args):
                if m[1] in regs:
                    yield addr, regs[m[1]]
        elif op.startswith(("beq.", "bne.")) or op in ("cmp", "vadd.f64", "vcmp.f64"):
            continue
        elif op == "vmrs" and dst == "APSR_nzcv":
            continue
        else:
            regs.clear()


def check(elf):
    dis = Path(elf + ".dis")
    scan = subprocess.run(["baremetal/armv7m/access-check.sh", dis], text=True,
                          stderr=subprocess.PIPE)
    if scan.returncode == 0 and not scan.stderr:
        return
    if scan.returncode != 1 or not scan.stderr:
        raise RuntimeError(f"Alignment checker exited with {scan.returncode}\n{scan.stderr}")
    symbols = subprocess.check_output(["arm-none-eabi-nm", "-S", elf], text=True)
    allowed = {int(a, 16) for a in re.findall(
        r"^([0-9a-f]+) 00000008 B lx_(?:pun|r\d+_d)$", symbols, re.M)}
    resolved = dict(addresses(*instructions(dis.read_text().splitlines())))
    reports = scan.stderr.splitlines()
    for line in reports:
        m = access.fullmatch(line)
        address = resolved.get(int(m[1], 16)) if m else None
        if address not in allowed or address % 8:
            raise ValueError(f"Unproved alignment: {line}")
    print(f"{elf}: checked {len(reports)} accesses to aligned doubleword globals")


if __name__ == "__main__":
    check(sys.argv[1])
