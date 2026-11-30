// Online C compiler (editor)
// Write and run C online using this editor.

#include <stdio.h>

int main() {
    int S, B, E, L, i;
    int count = 0, consistent = 1;

    printf("S B E L | Orig Simp Locked\n");
    printf("--------+-----------------\n");

    for (i = 0; i < 16; i++) {
        S = (i >> 3) & 1;
        B = (i >> 2) & 1;
        E = (i >> 1) & 1;
        L = i & 1;

        int orig   = (S && B && !L) || (E && !L) || (S && B && E && !L);
        int simp   = !L && ((S && B) || E);
        int locked = L || ((!S || !B) && !E);

        printf("%d %d %d %d |  %d    %d     %d\n", S, B, E, L, orig, simp, locked);

        if (orig != simp || locked != !orig)
            consistent = 0;
        count += orig;
    }

    printf("\nDoor unlocks in %d of 16 combinations\n", count);
    if (consistent)
        printf("Original, simplified and locked forms are consistent.\n");
    else
        printf("Mismatch found!\n");

    return 0;
}
