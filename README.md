# Local energy decay in four-dimensional SU(2) Wilson lattice gauge theory

Hanyong Wang

## Manuscript

[WilsonPointwise](paper/WilsonPointwise.pdf) ([LaTeX](paper/WilsonPointwise.tex)) is the main manuscript. [WilsonDecay](paper/WilsonDecay.pdf) ([LaTeX](paper/WilsonDecay.tex)) is the companion manuscript on finite-parameter and coupling-window estimates.

## Lean 4

The accompanying Lean project uses Lean 4.33.1 and a pinned mathlib revision.

```sh
cd lean
lake exe cache get
lake build
```

### Formalization scope

[`Wilson.Decay`](lean/Wilson/Decay.lean) proves a telescoping second-difference identity, its exact spectral form, a stationarity bound, and the normalized time-difference bound under the transfer comparison conditions. Establishing those conditions for the Wilson transfer and deriving the unconditional manuscript bounds are open formalization steps.

[`Wilson.Pointwise`](lean/Wilson/Pointwise.lean) defines the periodic SU(2) model with the product Haar law, proves the plaquette and cell energy identities, and verifies the spectral pairing, Gaussian covariance row bound, finite-box averaging comparison, and removal of the time average. `periodicConclusion_of_transfer` gives the spatially uniform normalized pointwise decay statement for the Wilson covariances from its stated transfer, local comparison, averaging, and variance inputs.

Open steps for the pointwise manuscript include the Wilson transfer and covariance-trace construction, the pressure and variance estimates, the local Gaussian limit, and the infinite-time vacuum passage.
