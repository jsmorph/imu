"""Emit binary64 inputs and checked WebAssembly answers for the Cortex-M7 comparison."""
from run import bits, cases, encode, parse, run, verify


def emit(items):
    print("  " + ", ".join(f"{x}ULL" for x in items) + ",")


tests = list(cases())
fields = [encode(args, threshold) for _, args, threshold, _ in tests]
data = "".join("|".join(row) + "\n" for row in fields)
lines = run(["node", "checks/wasm.mjs", "dist/velocity.wasm"], data)
if len(lines) != 6 * len(tests):
    raise ValueError("Incomplete WebAssembly results")
print(f"const unsigned int case_count = {len(tests)};")
print("const unsigned long long vectors[] = {")
for i, (_, arrays, threshold, expected) in enumerate(tests):
    row = parse(lines[6*i:6*i+6])
    verify(arrays, threshold, row, expected)
    emit([bits(threshold)])
    for array in arrays:
        emit([len(array), *map(bits, array)])
    emit(row[:4])
    for endpoint in row[4:]:
        emit([len(endpoint), *endpoint])
print("};")
