# How uneven is a cut stick, on average over all orders of its pieces?

## In short

Cut a stick into N pieces. If all pieces are equal, the cuts are at equally spaced marks. If not, each cut is some distance away from its mark. Add up these distances. The sum depends on the **order** of the pieces. Now take the mean of the sum over all orders.

How large is this mean? It should depend mostly on how unequal the pieces are. This is measured by their standard deviation σ, a kind of typical distance from the mean length. In 2026 **R. Tomás García** conjectured that the mean always lies between c₁ · σ · N^(3/2) and c₂ · σ · N^(3/2), with two fixed numbers c₁ and c₂, and proposed

- c₁ = 1/(3√2) = 0.2357…
- c₂ = (4/9) · √(2/3) = 0.3628…

as "empirical and provisional" values.

**The conjecture is true, and both proposed numbers are exactly right.** No larger c₁ and no smaller c₂ works. The value c₂ is reached, for three pieces of which exactly two are equal. The value c₁ is only approached, when the number of pieces grows.

![For 2 to 14 pieces a bar shows all possible values of the mean divided by sigma times N to the power 3/2. All bars lie between the two dashed lines at 0.2357 and 0.3628. The bar for 3 pieces touches the upper line](figure/range.svg)

**Status.** Draft. The proofs are by hand and take less than four pages. They are also **checked in Lean 4**. No peer review, no human expert. Details are [below](#status).

## An example by hand

A stick of length 12 is cut into three pieces. Equal pieces would give cuts at 4 and 8. Take the pieces 7, 3, 2. There are six orders:

| Order | Cuts at | Distance from 4 and from 8 | Sum |
|---|---|---|---|
| 7, 3, 2 | 7 and 10 | 3 and 2 | 5 |
| 7, 2, 3 | 7 and 9 | 3 and 1 | 4 |
| 3, 7, 2 | 3 and 10 | 1 and 2 | 3 |
| 2, 7, 3 | 2 and 9 | 2 and 1 | 3 |
| 3, 2, 7 | 3 and 5 | 1 and 3 | 4 |
| 2, 3, 7 | 2 and 5 | 2 and 3 | 5 |

The mean is 24/6 = **4**.

To compare different sticks, divide by the size of the deviations. The pieces differ from 4 by 3, −1, −2. The root of the sum of the squares is √(9 + 1 + 4) = √14. For three pieces the theorem says that the quotient lies between 4/(3√2) = 0.9428… and (4/3)√(2/3) = 1.0886…

| Pieces | Deviations | Mean over all orders | Quotient |
|---|---|---|---|
| 3, 4, 5 | −1, 0, 1 | 4/3 | (4/3)/√2 = 0.9428…, the smallest possible |
| 7, 3, 2 | 3, −1, −2 | 4 | 4/√14 = 1.0690… |
| 6, 3, 3 | 2, −1, −1 | 8/3 | (8/3)/√6 = 1.0886…, the largest possible |

## The result

Let N ≥ 2, and let x₁, …, x_N be real numbers with sum 0. (In the example they are the deviations.) Let f(x) be the mean, over all orders, of |S₁| + … + |S_(N−1)|, where S_j is the sum of the first j numbers. Let ‖x‖ be the root of the sum of the squares. Then

```math
\frac{N+1}{3\sqrt2}\,\|x\|\ \le\ f(x)\ \le\ \frac{N+1}{3}\sqrt{\frac{N-1}{N}}\,\|x\| .
```

If the x are not all 0, then

- the left side is reached **exactly when two of the numbers are not 0 and all others are 0**,
- the right side is reached **exactly when all numbers but one are equal**.

Since ‖x‖ = σ√N, this gives the conjecture with both constants.

## How the proof works

- **Upper bound.** The numbers sum to 0, so one can write them around a circle and start anywhere. This turns f into the mean distance between two of the N partial sums. A classical inequality bounds the mean distance of numbers (the *Gini mean difference*) by their standard deviation. The standard deviation of the partial sums is easy to compute.
- **Who reaches it?** Then in every order the partial sums, sorted by size, must be equally spaced, with the same step. Two well-chosen orders show that this forces all numbers but one to be equal.
- **Lower bound.** Choose a random set of the numbers, instead of the first j. Its sum can be written with random signs, plus or minus. For random signs the best possible lower bound was found by **S. J. Szarek** in 1976. The rest is a calculation with fourth powers. If one number is very large, a simpler argument is used.
- **A shorter way.** Without random signs, half a page gives the lower bound with 0.2151… in place of 0.2357… (Proposition 3 of the paper). This is enough for the conjecture as stated, which only asks for some constants.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 6 pages. **Start here.** Section 3 has the short proof with a smaller constant, Section 4 the upper bound, Section 5 the lower bound |
| [lean/](lean/README.md) | The Lean proof of all theorems and of the conjecture as printed, with a table of what it covers |
| [check/check.py](check/check.py) | Tests of the theorem and of the steps of the proofs with whole numbers and fractions, each one also with a planted error |
| [check/run.sh](check/run.sh) | Runs the tests and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # a few seconds, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The program goes through 1665 vectors of whole numbers with 2 to 9 entries and finds both bounds confirmed, with equality only in the stated cases. It never uses rounding. **The proofs do not depend on it.**

## What this does not say

The question in the source comes from the **Farey sequence**, the list of all fractions with small denominators. The order of its gaps is linked to the Riemann Hypothesis. The conjecture and our theorem are about the mean over **all** orders. They say nothing about the one order in which the Farey gaps really come. We claim nothing about number theory.

## Credit and prior work

- **The conjecture, both constants and both extreme examples:** R. Tomás García, *A General Lower Bound for Average Local Discrepancy and an Application to the Farey Sequence*, Mathematics 14 (2026), 2543, [doi:10.3390/math14142543](https://doi.org/10.3390/math14142543), Section 3, Conjecture 1 on page 10.
- **The constant 1/√2 for random signs (Khinchin inequality):** S. J. Szarek, *On the best constants in the Khinchin inequality*, Studia Math. 58 (1976), 197–208. See also R. Latała, K. Oleszkiewicz, *On the best constant in the Khinchin–Kahane inequality*, Studia Math. 109 (1994), 101–104. The paper includes a short proof. It is the one from 1994, written for real numbers.
- **The bound for the Gini mean difference** is classical. See for example R. La Haye, P. Zizler, *The Gini mean difference and variance*, Metron 77 (2019), 43–52. The paper includes a proof.

**What we have not read:** the papers of Szarek and of La Haye and Zizler. What we need from them is proved in our paper. Also not read: H. König, C. Schütt, N. Tomczak-Jaegermann, *Projection constants of symmetric spaces and variants of Khintchine's inequality*, J. Reine Angew. Math. 511 (1999), 1–42. By its review in zbMATH it uses averages over permutations and a variant of the Khinchin inequality. We could not check whether it contains more that is close to our theorem.

**What the searches found.** On 23 December 2026 DataCite, zbMATH, Zenodo and the web were searched, with few queries. No earlier proof was found. arXiv and Crossref could not be searched directly on that day, and MathSciNet was not searched. If you know of earlier work, please open an issue.

## Status

- **The notes** behind the paper contained the lower bound and a weaker upper bound. They were refereed by a separate AI session with its own programs. It found no error and asked for small corrections, which are included.
- **The sharp upper bound and the cases of equality on both sides** were found by that referee.
- **When the paper was written,** all proofs, with the cases of equality, were gone through again step by step. The short proof with the smaller constant and the proof of Szarek's inequality were added.
- **The whole paper** was then refereed by another separate AI session with its own programs. It read every proof line by line and found no error in the proofs. Its small corrections of the text are included.
- **After that, all theorems were proved in Lean 4** ([lean/](lean/README.md)), with the conjecture as it is printed in the source.
- No peer review, no human expert.

## Use of AI

The proofs, the Lean proof, the programs, the refereeing, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Tomás García for the conjecture, and Szarek for the constant behind the lower bound.

## Licence

Code, Lean file, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
