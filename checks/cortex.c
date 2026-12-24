typedef unsigned long long word;

extern void lx_init(void);
extern word lxf_alloc(word);
extern void lxf_release(word);
extern void lxf_velocity(word, word, word, word, word, word, word, word, double);
extern unsigned int lx_status, lx_pages;
extern word lx_mem[], lx_g0, lx_g2, lx_g3;
extern word lx_r0_l, lx_r1_l, lx_r4_l, lx_r5_l;
extern double lx_r2_d, lx_r3_d;
extern void lx_putc(unsigned int);
extern const word vectors[];
extern const unsigned int case_count;

typedef union { word bits; double value; } binary64;

static void report(const char *label, unsigned int n) {
    char digits[10];
    int k = 0;
    while (*label) lx_putc(*label++);
    do {
        digits[k++] = (char)('0' + n % 10);
        n /= 10;
    } while (n);
    while (k) lx_putc(digits[--k]);
    lx_putc('\n');
}

static int compare(word p, const word **data) {
    const word *input = *data;
    unsigned int base, i;
    word length = *input++;
    if ((p & 7) || p >= 65536 || length > 243) return 0;
    base = (unsigned int)(p / 8);
    if (base + length >= 8192 || lx_mem[base] != length) return 0;
    for (i = 0; i < length; i++) {
        if (lx_mem[base + 1 + i] != *input++) return 0;
    }
    *data = input;
    return 1;
}

static int check(const word **data) {
    const word *input = *data;
    word args[8], l, h;
    unsigned int i, j, remaining = 258;
    binary64 threshold, lo, hi;
    threshold.bits = *input++;
    for (i = 0; i < 8; i++) {
        word n = *input++;
        unsigned int base;
        if (n > remaining) return 1;
        remaining -= (unsigned int)n;
        args[i] = lxf_alloc(8 * (n + 1));
        if (lx_status || (args[i] & 7) || args[i] >= 65536) return 2;
        base = (unsigned int)(args[i] / 8);
        if (base + n >= 8192) return 3;
        lx_mem[base] = n;
        for (j = 0; j < n; j++) lx_mem[base + 1 + j] = *input++;
    }
    lxf_velocity(args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7],
                 threshold.value);
    if (lx_status || lx_pages != 1 || lx_g0 > 65536) return 4;
    lo.value = lx_r2_d;
    hi.value = lx_r3_d;
    l = lx_r4_l;
    h = lx_r5_l;
    if (lx_r0_l != *input++ || lx_r1_l != *input++) return 5;
    if (lo.bits != *input++ || hi.bits != *input++) return 6;
    if (!compare(l, &input) || !compare(h, &input)) return 7;
    lxf_release(l);
    if (lx_status) return 8;
    lxf_release(h);
    if (lx_status) return 9;
    for (i = 0; i < 8; i++) {
        lxf_release(args[i]);
        if (lx_status) return 10;
    }
    if (lx_g2 != lx_g3) return 11;
    *data = input;
    return 0;
}

int main(void) {
    const word *data = vectors;
    unsigned int i;
    lx_init();
    if (lx_status) return 12;
    for (i = 0; i < case_count; i++) {
        int status = check(&data);
        if (status) {
            report("case ", i);
            return status;
        }
    }
    report("heap top ", (unsigned int)lx_g0);
    return 0;
}
