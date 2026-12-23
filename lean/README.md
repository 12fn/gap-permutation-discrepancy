# The Lean proof

[GapPermutations.lean](GapPermutations.lean) proves in Lean 4 with Mathlib all theorems of the paper: both sharp bounds, all cases of equality, and Conjecture 1 as it is printed in the source, with the two proposed constants. All definitions and statements are at the top of the file, the theorems are at the end.

Source: R. Tomás García, *A General Lower Bound for Average Local Discrepancy and an Application to the Farey Sequence*, Mathematics 14 (2026) 2543, Section 3, Conjecture 1, p. 10.

## What is proved

No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
Notation: x has N real entries with sum 0. f(x) is the mean over all N! orders of the sum of |partial sums|. |x| is the Euclidean norm.

| Theorem | Statement |
|---|---|
| `sharpBounds` | (N+1)/(3 √2) \|x\| ≤ f(x) ≤ ((N+1)/3) √((N-1)/N) \|x\| for all N ≥ 1. |
| `equalityUpper` | For x ≠ 0: equality on the right if and only if all entries but one are equal. |
| `equalityLower` | For x ≠ 0: equality on the left if and only if exactly two entries are not 0. |
| `conjecture1` | Conjecture 1 of the source: absolute constants c1, c2 > 0 exist. |
| `conjecture1_constants` | It holds with c1 = 1/(3 √2) and c2 = (4/9) √(2/3), the values proposed in the source. |
| `rangeOfRatio` | The two sharp bounds for every N, for sequences. |
| `constantsBest` | No larger c1 and no smaller c2 is possible. |
| `upperConstantAttained` | For sigma > 0, c2 is attained if and only if N = 3 and all gaps but one are equal. Such a sequence exists. |
| `lowerConstantNotAttained` | For sigma > 0, c1 is never attained. |
| `lower_weak` | f(x) ≥ (√15/18)(N+1)\|x\|, from second and fourth moments only (Proposition 3 of the paper). |
| `khintchine` | Szarek's inequality with 1/√2, in the form that is needed, with a full proof. |

## Differences from the source

* The source numbers a_1, ..., a_N. The file uses a 0, ..., a (N-1), so i/N becomes (i+1)/N.
* "Sequence in the unit interval" is read as on p. 9-10: a_1 < ... < a_N in (0,1] with a_N = 1, and a_0 = 0.
* The mean is taken over the *distinct* sequences, as in the source. The lemma `rbar_eq` proves that it equals the mean over all N! orders.
* The standard deviation uses division by N. The source does not say which one it uses. Its formula for one distinct gap is right only for division by N. The version with division by N-1 is not treated.
* N ≥ 1 is assumed. For N = 1 both sides are 0.

## Differences from the informal proofs

No step of the informal proofs was found to fail. Some steps were done in another way:

* There are no integrals. The mean over t in [0,1] is a sum over j = 0..N. The basic fact is `sum_E_prod`: the sum over j of P(K is among the first j) is (N+1)/(|K|+1).
* Thinning by 1/2 is done with sizes: if a(k) = a(N-k), then sum_j 2^-j sum_k C(j,k) a(k) = sum_j a(j) (`halving`).
* The Khintchine step uses no Fourier expansion. A Poincaré inequality for even functions is proved by induction on the dimension (`poincare`). The extra sign eps_0 appears as the exchange of a set with its complement.
* f(x) ≥ (N+1)/3 max|x_i| comes from |S_j| ≥ +-(2 I - 1) S_j, where I says whether the largest term is among the first j. There is no convexity argument.
* The Gini bound is Cauchy-Schwarz over pairs (i,l).

## What is not proved

* Nothing about the Farey sequence, and nothing about whether the result is new.
* The remark about division by N-1, and the statement that every value between the two bounds occurs.

## How to check it

The file was compiled with Lean 4.33.1 and Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`):

```sh
export FC=/path/to/project   # a Lean 4.33.1 project with a built Mathlib in .lake/packages
./check.sh                   # about 10 seconds, should end with LEAN CHECK PASSED
```

The Lean proof was written by a Claude model (Anthropic) from the text of the paper. A second session compiled it again and compared the definitions and statements with the paper and with the quoted conjecture.
