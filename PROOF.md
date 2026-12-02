# Order 13, ternary Spencer discrepancy

For every 13 by 13 matrix with entries in {-1,0,1}, some signing has max absolute row sum at most 6. Equivalently, thirteen threshold-7 row sets cannot cover the signing cube.

Run `g++ -O3 -std=c++17 verify.cpp -o verify && ./verify`. Compare with `expected.txt`. The code uses exact integers and exhausts column-pattern counts, not a heuristic or a solver verdict.

A row with support k<7 covers nothing. For k>=7 its covered set is the radius floor((k-7)/2) ball on the support, with free coordinates arbitrary, and its antipode. Quotient by antipodes, leaving 4096 pairs. Capacities for k=7,...,13 are 64,32,160,88,268,158,378. Thus at most five full rows contribute at most 4034 pairs in total.

For exact full count f=6,...,12, take a=1,2,3 or 4 full rows as anchors as printed by the verifier. Column flips normalize the first. Permutations leave only the counts of column patterns in the other a-1 anchors. Negating those anchors translates the patterns by XOR, so a largest block may be placed first. Equal anchor rows are allowed. Permuting within each block leaves only the numbers of plus, minus and zero coefficients for an extra row. If U is the union of anchor sets and g_k the largest extra gain outside U for support k, total coverage is at most |U|+(f-a)g_13+(13-f)max(g_11,160). We can use 160 for all other short rows by their capacities. The verifier maximizes this expression over all anchor block counts; every value is below 4096.

The published binary covering-code table of G. Kéri (https://old.sztaki.hu/~keri/codes/2_tables.pdf), length 13, radius 3, gives K_2(13,3)>=28. Thirteen full rows would supply at most 26 ordinary radius-3 centers on the unquotiented cube, so the case f=13 is excluded by that result, not by the code.

This does not change the real-entry Spencer constant or raise its lower bound.
