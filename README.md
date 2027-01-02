# max-width-law

A Lean 4 proof that the second hidden layer limits how well a neural network can compute the maximum of `N` numbers.

Take a network whose first layer has no biases and an activation with `act t - act (-t) = c*t` (ReLU, for example). Let `k` be the width of its second hidden layer and `q >= 2` an integer with `k*(q-1)+1 <= N`; the best choice is `q = ceil(N/k)`. However wide the first layer is, and whatever comes after the second layer's inputs, its worst-case error on `[-1,1]^N` is at least `(q-2)/(2q-2)`.

| Theorem in `WidthLaw.lean` | Statement (`k = d+1` in the first five) |
|---|---|
| `network_width_law`, `network_width_law_ceil` | the error bound above; the second has `q = ceil(N/k)` built in |
| `exact_max_width` | a ReLU network with a bias-free first layer that computes the maximum exactly on the cube has `N <= 2k` |
| `biased_width_law` | first-layer biases allowed: the bound on a cube of side `R`, minus an explicit price for the size of the biases |
| `global_max_width` | arbitrary biases: bounded error on all of `R^N` forces `N <= 2k` |
| `median_exact`, `median_floor` | median of `2m-1` numbers: error at least `p/(q-p)` whenever `1 <= p < q` and `p*(2m-1) <= q*(m-k)+k-1`; in particular at least `1/(1+floor((m-1)/(m-k)))` |
| `blocks_ge`, `blocks_le` | the best such `p/(q-p)` equals the error bound of the best block network, `min max_j g_j/(n_j-g_j)`; with the construction in the paper (not formalized) this makes the median bound exact for every `k < m` |
| `order_stat_bound` | the same kind of bound for nearby order statistics |
| `rank_law` | error at least `(q-2)/(2q-2)` for the `s`-th largest entry if `q*(k+s-1) < N+k`; positive only if `2k+3(s-1) < N`; `s = 1` is the maximum, with a second proof that avoids Tverberg's theorem |
| `order_stat_law`, `median_law`, `order_stat_law'`, `median_law_last` | simpler special cases: `(m-k)/(m+k-1)` for the median, and `1/(N-k)` for order statistics with `k < s <= N-k` |

Tverberg's theorem is not in the Mathlib version used, so it is proved here too (`tverberg_weighted`), by Sarkaria's argument from Barany's colourful Caratheodory theorem. Everything rests only on Lean's three standard axioms.

## What is not covered
Networks that match the bounds, skip connections, and a proof that GELU or SiLU satisfy the activation condition. The two theorems with biases assume that the rest of the network is Lipschitz.

## Check it
    lake update
    lake env lean WidthLaw.lean     # output should match check.log
This needs several GB of disk for Mathlib v4.33.1. The GitHub workflow runs the same check on every push.

## Credit
- The symmetry argument and the `N/2` threshold for the maximum were published first by 512 Lab, *Second-Layer Width for Exact and Approximate Maxima*, [doi:10.5281/zenodo.25607824](https://doi.org/10.5281/zenodo.25607824) (version 2, 24 December 2026). For exact computation with two hidden layers that preprint proves a much stronger bound, `N - O(sqrt N)`.
- The key matrix inequality (`rows_bound` is a form of it) is Theorem 3.1 of Y. Lavi, *The maximum permanent of a stochastic matrix of bounded rank*, [arXiv:2609.27911](https://arxiv.org/abs/2609.27911), with the same Tverberg argument.
- The passage from asymmetry to low-rank nonnegative matrices follows E. D. Gluskin and A. E. Litvak, *On the asymmetry constant of a body with few vertices*, Geom. Dedicata 90 (2002).
- The question comes from J. P. Zimmermann, *Two hidden layers suffice: the caterpillar net*, [arXiv:2610.26795](https://arxiv.org/abs/2610.26795).

The proof and text were written by AI (Claude). Lean checks the logic; no human expert has reviewed the statements or their novelty.
