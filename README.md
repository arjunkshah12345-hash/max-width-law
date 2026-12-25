# max-width-law

A Lean 4 proof that the second hidden layer limits how well a neural network can compute the maximum of `N` numbers.

Take a network whose first layer has no biases and an activation with `act t - act (-t) = c*t` (ReLU, for example). Let `k` be the width of its second hidden layer and `q >= 2` an integer with `k*(q-1)+1 <= N`; the best choice is `q = ceil(N/k)`. However wide the first layer is, and whatever comes after the second layer's inputs, its worst-case error on `[-1,1]^N` is at least `(q-2)/(2q-2)`.

| Theorem in `WidthLaw.lean` | Statement (`k = d+1`) |
|---|---|
| `network_width_law` | the error bound above |
| `exact_max_width` | a ReLU network with a bias-free first layer that computes the maximum exactly on the cube has `N <= 2k` |

## What is assumed
**Tverberg's theorem (1966)** is not proved here. It is not in the Mathlib version used, so each theorem takes it as the explicit hypothesis `Tverberg`. Beyond that the proof uses only Lean's standard axioms.

## What is not covered
Networks that match the bound, skip connections, first-layer biases, and a proof that GELU or SiLU satisfy the activation condition.

## Check it
    lake update
    lake env lean WidthLaw.lean     # output should match check.log
This needs several GB of disk for Mathlib v4.33.1. The GitHub workflow runs the same check on every push.

## Credit
- The key matrix inequality (`rows_bound` is a form of it) is Theorem 3.1 of Y. Lavi, *The maximum permanent of a stochastic matrix of bounded rank*, [arXiv:2609.27911](https://arxiv.org/abs/2609.27911), with the same Tverberg argument.
- The passage from asymmetry to low-rank nonnegative matrices follows E. D. Gluskin and A. E. Litvak, *On the asymmetry constant of a body with few vertices*, Geom. Dedicata 90 (2002).
- The question comes from J. P. Zimmermann, *Two hidden layers suffice: the caterpillar net*, [arXiv:2610.26795](https://arxiv.org/abs/2610.26795).

The proof and text were written by AI (Claude). Lean checks the logic; no human expert has reviewed the statements or their novelty.
