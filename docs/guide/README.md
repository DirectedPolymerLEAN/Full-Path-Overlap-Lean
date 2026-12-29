# Full-path overlap for directed polymers in strong disorder

Zi’an Li, Rongfeng Sun, Ran Wei and Hang Zhang

The 36-page copy prepared for arXiv submission on 29 December 2026 contains 16 numbered results and four numbered remarks. These correspond to 23 Lean declarations in Full-Path-Overlap-Lean, separate from the 518 library entries. Check page numbers again in the posted version.

[Companion software](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/releases/tag/v1.0.0) · [DOI 10.5281/zenodo.25719596](https://doi.org/10.5281/zenodo.25719596) · [How to cite](#citations)

For the interactive diagrams and searchable index of all 201 declarations, download a ZIP of the [default branch](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean), extract it and open `docs/guide/index.html` in a browser. The `v1.0.0` tag predates this guide. The [complete list of declarations](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/docs/INDEX.md) is also available on GitHub.

[Proposition 1.1](#paper-1-1) · [Theorem 1.2](#paper-1-2) · [Theorem 1.3](#paper-1-3) · [Remark 1.4](#paper-1-4)

Use `import PathOverlap`.

## Model and notation

### Walk and disorder

A simple symmetric walk starts at the origin of $\mathbb{Z} ^d$, with $d\ge 1$. The real disorder variables $\omega (k,x)$ are independent and identically distributed over times and sites. For a fixed environment and $\beta >0$, weight each path by the exponential of $\beta$ times the sum of the disorder it visits at times 1 through $N$. Dividing by the walk expectation $Z_N$ gives the polymer law. We call the law obtained by first sampling the environment and then sampling a polymer path the joint law.

### Admissible inverse temperatures

Write $\lambda (\beta )=\log  \mathbb{E} [e^{\beta \omega }]$ for the annealed free energy, using $\omega$ for a single disorder variable. We call $\beta \ge 0$ admissible if $\lambda (\beta )<\infty$. For admissible $\beta$, the normalized weight is $Y_\beta =e^{\beta \omega - \lambda (\beta )}$ and the normalized partition function is $W_N=e^{- N\lambda (\beta )}Z_N$.

### Disorder phases

At an admissible inverse temperature, $W_N$ converges almost surely as $N$ tends to infinity. In weak disorder the limit is positive almost surely. In strong disorder it is zero almost surely. The critical inverse temperature $\beta _c$ is the supremum of the admissible $\beta \ge 0$ at which weak disorder holds. Theorem 1.2 treats $\lambda (\beta )=\infty$ as a separate case.

### Assumption (1.6) and free energies

Assumption (1.6) requires mean zero, variance one and $\mathbb{E} [e^{a|\omega |}]<\infty$ for some $a>0$. Under (1.6) at admissible $\beta$, let $f_N(\beta )=\mathbb{E} [\log  Z_N]/N$ and $F_N(\beta )=f_N(\beta )- \lambda (\beta )$. Their limits are the original and normalized quenched free energies $f(\beta )$ and $F(\beta )$. An interior point has a neighborhood on which $\lambda$ is finite.

### Three meanings of overlap

On an interval $I$ of consecutive times in $1,\ldots ,N$, the overlap of two paths is the fraction of times at which they meet. Given the environment and one fixed path $S$, the conditional overlap $r_{N,I}^\omega (S)$ is the mean of that fraction when only the second path is sampled. Equivalently, average the polymer probabilities of visiting $S_k$ at time $k$ over $k\in I$.

### Averaging at fixed disorder

Averaging over the first path too gives $R_{N,I}^\omega$, the expected overlap of two conditionally independent polymer paths. Write $R_N^\omega$ for the entire horizon. The outer expectation $\mathbb{E}$ averages over environments. With $\eta$ fixed, a long interval means one with $|I|\ge \eta N$.

<a id="paper-1-1"></a>

## Proposition 1.1 · Strong disorder and negative normalized free energy (p. 3)

Under (1.6), for every admissible $\beta >0$, strong disorder holds if and only if $F(\beta )<0$. This includes a right endpoint where the exponential moment is finite at $\beta$ and infinite at every larger inverse temperature.

Appendix A adapts the argument of Junk and Lacoin. For the direction from negative free energy to strong disorder, the almost sure limit of the logarithm of $W_N$ divided by $N$ is $F(\beta )$. If this limit is negative, $W_N$ tends to zero almost surely.

### The paper’s argument

- [Dimensions one and two](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/LowDimensionalFreeEnergyGap.lean#L29) · The paper invokes Lacoin’s result on negativity of the normalized free energy.
- Dimensions three and higher
    - [Moment bound at and below the collision threshold](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/CollisionMomentBound.lean#L62) · Strong disorder forces the strict inequality in [Lemma A.1](#paper-A-1).
    - [Lemma A.1](#paper-A-1) · Under strong disorder, comparing the maxima shows that the supremum of the normalized point-to-point partition functions has infinite expectation. For each fixed $\rho >0$, the probability that this supremum exceeds $u$ is at least $u^{- 1- \rho }$ for [arbitrarily large levels](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/StrongDisorderEndpointTail.lean#L11) $u$.
    - [Restart the walk](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/StrongDisorderShortBlockTail.lean#L15) · Apply the preceding bound with $\rho /4$ in place of $\rho$. Restart from the first endpoint where the normalized point-to-point partition function exceeds a chosen large level. The disorder at later times is independent of the past. Multiplying the partition functions of successive segments gives a lower bound for the partition function from the origin to the final endpoint.
    - This gives a bound for every sufficiently large $u$. There is a deterministic time $1\le s\le C_\rho  \log  u$, which can depend on $u$, at which the probability that $W_s$ exceeds $u$ is at least $u^{- 1- \rho }$.
    - The short-block estimate gives a small fractional moment at a suitable horizon. This implies that the normalized free energy is strictly negative.

### The Lean proof

In dimensions one and two, the Lean proof first establishes negativity at [small positive inverse temperatures](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/LowDimensionalSmallTemperature.lean#L346) and then uses monotonicity. The [library results used in this proof](#use) depend on the dimension.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.strong_disorder_iff_normalized_free_energy_neg
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/StrongDisorderFreeEnergyGap.lean#L19) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/StrongDisorderFreeEnergyGap.lean#L28)

<a id="paper-1-2"></a>

## Theorem 1.2 · Full-path overlap (p. 4)

Fix $\beta >0$. Suppose either $\lambda (\beta )=\infty$, or (1.6) holds, $\beta$ is admissible and strong disorder holds. In the first case there is no additional moment assumption.

Fix $0<\eta \le 1$. Given any $\varepsilon >0$, one can choose $\delta >0$ so that for all sufficiently large $N$, the following holds with probability at least $1- \varepsilon$ over the disorder. Every interval $I$ of length at least $\eta N$ satisfies $R_{N,I}^\omega >\delta$. The threshold may depend on $\eta$ and $\varepsilon$. The statement concerns the expected overlap in the given environment.

In the other direction, under (1.6) at admissible $\beta$ with $F(\beta )=0$, the disorder mean $\mathbb{E} [R_N^\omega ]$ tends to zero as $N$ tends to infinity.

### The paper’s argument

- Infinite annealed free energy
    - [Lemma 2.2](#paper-2-2) and [Lemma 2.3](#paper-2-3) control the fraction of visits to sites with small visit probability.
    - [Proposition 2.1](#paper-2-1) · Conditional overlap is unlikely to be small on any long interval. If the expected overlap is small, at least half the polymer mass has conditional overlap at most twice that threshold.
- Admissible inverse temperature in strong disorder
    - [Proposition 1.1](#paper-1-1) · The normalized free energy is negative.
    - In the interior, [Proposition 4.3](#paper-4-3) bounds the probability of small conditional overlap.
        - [Lemma 3.2](#paper-3-2) and [Lemma 3.3](#paper-3-3) give the derivative gap in [Proposition 3.1](#paper-3-1).
        - [Lemma 4.1](#paper-4-1) gives the path estimate in [Lemma 4.2](#paper-4-2). The derivative gap and [Lemma 4.4](#paper-4-4) turn this into the overlap bound.
    - At the boundary, perturb the exponent by $t h(\omega )$ with $h(x)=x/(1+|x|)$ and apply [Corollary 4.5](#paper-4-5).
    - [Pass to all long intervals](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/FiniteNegativeFreeEnergyIntervalOverlap.lean#L23) · Use a fixed partition fine enough that each long interval contains a whole block.
- [Zero normalized free energy](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/VanishingOverlapFinite.lean#L21) · The paper uses [Lemma 3.2](#paper-3-2) in the interior and a bounded perturbation at the boundary to show that the mean full-path overlap tends to zero.

### The Lean proof

When $\lambda (\beta )=\infty$, the Lean proof uses [Proposition 2.1](#paper-2-1) as in the paper. For each admissible $\beta$ with $F(\beta )<0$, the Lean proof obtains the [bound on the probability of small conditional overlap](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/FiniteConditionalOverlapPolynomialBound.lean#L23) by a bounded perturbation. This argument works both in the interior and at the boundary of the domain of $\lambda$. For admissible $\beta$ with $F(\beta )=0$, Lean also uses a bounded perturbation to prove that the mean overlap tends to zero.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.full_path_overlap
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/FullPathOverlap.lean#L21) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/FullPathOverlap.lean#L24)

<a id="paper-1-3"></a>

## Theorem 1.3 · A finite collection of favorite paths (p. 5)

Assume either hypothesis of Theorem 1.2 that gives positive overlap. Fix $0<\eta <1$ and $0<\varepsilon <1$. There are deterministic integers $J,N_0$ and a number $\delta >0$ such that the following holds for every $N\ge N_0$.

With probability at least $1- \varepsilon$ over the disorder, one can choose $J$ nearest-neighbor paths from the origin. With polymer probability at least $1- \varepsilon$, a sampled path overlaps one of these paths by at least $\delta$ on every interval of length at least $\eta N$.

The collection may depend on the environment and $N$. The choice within it may depend on the sampled path. That one choice must work on all the intervals.

### The paper’s argument

- Control conditional overlap on each block
    - [Proposition 2.1](#paper-2-1) applies when $\lambda (\beta )=\infty$. For admissible $\beta$, use [Proposition 4.3](#paper-4-3) in the interior and apply [Corollary 4.5](#paper-4-5) to a bounded observable at the boundary.
- Sample finitely many candidates using the argument of Bates and Chatterjee. The best candidate may still depend on the block.
- [Join path segments at meetings](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/FavoritePathEnlargement.lean#L335) · Bates’s construction enlarges the collection so that one path works across the blocks.
- [Choose the collection](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/FavoritePaths.lean#L731) · Each sufficiently long interval contains a block. The size of the collection is independent of the horizon.

### The Lean proof

When $\lambda (\beta )=\infty$, the Lean proof applies [Lemma 2.2](#paper-2-2) and [Lemma 2.3](#paper-2-3) directly to control the conditional overlap on each block. For each admissible $\beta$ with $F(\beta )<0$, the Lean proof obtains the [bound on the probability of small conditional overlap](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/FiniteConditionalOverlapPolynomialBound.lean#L23) by a bounded perturbation. This argument works both in the interior and at the boundary of the domain of $\lambda$.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.exists_favorite_paths
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/FavoritePaths.lean#L19) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/FavoritePaths.lean#L731)

<a id="paper-1-4"></a>

## Remark 1.4 · Atoms in the time marginals of a scaling limit (p. 5)

Under either positive-overlap hypothesis of Theorem 1.2, interpolate paths linearly, divide time by $N$ and divide space by any deterministic $a_N>0$ tending to infinity. Suppose the random polymer laws converge in distribution along a deterministic subsequence to a random law $Q$ on continuous paths in $\mathbb{R} ^d$ over $[0,1]$. The path space has the uniform topology and the space of laws has the weak topology.

Almost surely, the set of times at which the time marginal of $Q$ has an atom has positive Lebesgue measure. This rules out Wiener measure as a limit. Existence of a subsequential limit is an assumption.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.scaling_limit_has_atomic_marginals
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/ScalingLimit.lean#L23) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/ScalingLimit.lean#L26)

<a id="paper-2-1"></a>

## Proposition 2.1 · Small conditional overlap when the exponential moment is infinite (p. 8)

Suppose $\lambda (\beta )=\infty$. For fixed $0<\eta \le 1$, under the joint law the probability that some interval of length at least $\eta N$ has $r_{N,I}^\omega (S)\le \delta$ tends to zero as $\delta$ decreases to zero, uniformly over every $N\ge 1$. The minimum over intervals is taken before averaging over paths and disorder.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.small_conditional_overlap_probability_tendsto_zero
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/SmallConditionalOverlap.lean#L18) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/SmallConditionalOverlap.lean#L13)

<a id="paper-2-2"></a>

## Lemma 2.2 · Small visit probabilities and bounded site values (p. 8)

Suppose $\lambda (\beta )=\infty$ and fix a real number $K$. At the site visited by the sampled path at time $k$, consider the event that the disorder is at most $K$ and that the polymer probability of visiting that site is at most $u$. For $0<u<1$, its joint probability is bounded by a function of $u$ tending to zero as $u$ decreases to zero, uniformly over $N\ge 1$ and $1\le k\le N$.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.small_visit_probability_disorder_bound
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/SmallVisitProbability.lean#L17) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/SmallVisitProbability.lean#L11)

<a id="paper-2-3"></a>

## Lemma 2.3 · Few visits to very large disorder along any path (p. 8)

For each environment, maximize the fraction of times with disorder above $K$ over all length-$`N`$ nearest-neighbor paths from the origin. The expectation of this maximum tends to zero as $K$ tends to infinity, uniformly over $N\ge 1$. This estimate only needs the independent, identically distributed real disorder.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.large_disorder_path_fraction_tendsto_zero
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/LargeDisorderVisits.lean#L17) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/LargeDisorderVisits.lean#L12)

<a id="paper-3-1"></a>

## Proposition 3.1 · A strict gap between the free energy derivatives (p. 10)

Assume (1.6). At any positive interior $\beta$ with $F(\beta )<0$, the right derivative of the original free energy satisfies $`f'_+(\beta )<\lambda '(\beta )`$. Equivalently, $`F'_+(\beta )<0`$. The statement does not assume differentiability of $f$ at $\beta$.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.strict_free_energy_derivative_gap
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/StrictFreeEnergyDerivativeGap.lean#L13) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/StrictFreeEnergyDerivativeGap.lean#L19)

<a id="paper-3-2"></a>

## Lemma 3.2 · The derivative bound for expected overlap (p. 11)

Assume (1.6). Fix a closed interval $I=[\beta _- ,\beta _+]$ of positive length strictly inside the positive domain of $\lambda$. There is a constant $c>0$, depending only on the disorder law and $I$, such that $- F_N'(\beta )\ge c\mathbb{E} [R_N^\omega ]$ for every $\beta \in I$, dimension $d\ge 1$ and horizon $N\ge 1$. Here $I$ is an interval of inverse temperatures.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.expected_full_path_overlap_le_neg_normalized_free_energy_deriv
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/NormalizedFreeEnergyDerivative.lean#L16) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/NormalizedFreeEnergyDerivative.lean#L16)

<a id="paper-3-3"></a>

## Lemma 3.3 · Bounding the free energy by an average over horizons (p. 12)

Under the assumptions of Lemma 3.2, fix $\varepsilon >0$. Then $- F_N(\beta )$ is at most $\varepsilon$ plus a constant times the arithmetic mean of $\mathbb{E} [R_n^\omega ]$ over $n=1,\ldots ,N$. The constant depends only on the disorder law, the interval of inverse temperatures and $\varepsilon$. The bound holds throughout the interval and for every dimension and horizon.

Each term uses the whole polymer of length $n$. One changes the horizon when passing from one term to the next.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.neg_normalized_free_energy_le_expected_overlap_average
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/NormalizedFreeEnergyOverlapAverage.lean#L17) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/NormalizedFreeEnergyOverlapAverage.lean#L13)

<a id="paper-3-4"></a>

## Remark 3.4 · Two ways to remove the additive error (p. 13)

Keep (1.6). For fixed dimension and a fixed positive interior $\beta$ with $F(\beta )<0$, choose $\varepsilon =- F(\beta )/2$ in Lemma 3.3. Since $F_N(\beta )\le F(\beta )$, the error can be absorbed into the left side. The resulting constant is uniform in $N$.

Alternatively, in the setting of Lemma 3.2 suppose $\lambda (2\beta _+)<\infty$. Then the bound without the additive error holds uniformly over the whole interval, dimensions and horizons, including when $F(\beta )=0$.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.neg_normalized_free_energy_le_overlap_average_of_double_moment
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/DoubleMomentOverlapAverage.lean#L16) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/DoubleMomentOverlapAverage.lean#L23)

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.neg_normalized_free_energy_le_overlap_average_of_neg
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/NegativeGapOverlapAverage.lean#L16) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/NegativeGapOverlapAverage.lean#L21)

<a id="paper-3-5"></a>

## Lemma 3.5 · The expected logarithm of a weighted sum (p. 14)

Assume (1.6) and take the interval of inverse temperatures of Lemma 3.2. Let $\pi$ be a finite or countable probability vector and let $Y_{\beta ,i}$ be independent copies of the normalized weight. Put $`Z=\sum _i \pi _iY_{\beta ,i}`$ and $`q_i=\pi _iY_{\beta ,i}/Z`$.

For each $\varepsilon >0$ there is a finite $C>0$ such that $0\le - \mathbb{E} [\log  Z]\le \varepsilon +C\mathbb{E} [\sum _i q_i^2]$. The same constant works for every such vector and every $\beta$ in the interval. Almost surely $Z$ is positive and finite and the $q_i$ sum to one. Also $\mathbb{E} [Z]=1$, the logarithm is integrable and the sum of squares is at most one almost surely.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.weighted_sum_log_defect_countable
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/CountableWeightedSumLogDefect.lean#L17) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/CountableWeightedSumLogDefect.lean#L18)

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.weighted_sum_log_integrable_countable
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/CountableWeightedSumLogIntegrability.lean#L16) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/CountableWeightedSumLogIntegrability.lean#L15)

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.weighted_sum_normalization_countable
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/CountableWeightedSumNormalization.lean#L17) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/CountableWeightedSumNormalization.lean#L14)

<a id="paper-3-6"></a>

## Remark 3.6 · Junk’s comparison for bounded disorder (p. 16)

Assume (1.6) and bounded disorder. On any fixed compact interval of positive inverse temperatures there are $c,r>0$ such that for $\beta ,\beta '$ in the interval with $0<\beta '- \beta \le r$, the factor $\rho =1- c(\beta '- \beta )$ lies in $(0,1)$ and $F(\beta )\ge \rho F(\beta ')$. The constants work in all dimensions.

To include the upper endpoint, choose the constants on a slightly larger compact interval of positive inverse temperatures. Then for every $\beta$ in the original interval and all sufficiently small $h>0$, the comparison with $\beta '=\beta +h$ gives $(F(\beta +h)- F(\beta ))/h\le cF(\beta +h)$.

The right derivative exists because $f$ is convex and $\lambda$ is differentiable. Letting $h$ decrease to zero and using continuity of $F$ gives $F'_+(\beta )\le cF(\beta )<0$ whenever $F(\beta )<0$.

The paper derives the comparison from Junk’s results and then deduces the derivative bound. The Lean proof first obtains a derivative estimate on the larger interval and then uses it to prove the comparison.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.bounded_disorder_free_energy_comparison_and_right_derivative
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/BoundedDisorderFreeEnergyComparison.lean#L16) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/BoundedDisorderFreeEnergyComparison.lean#L26)

<a id="paper-4-1"></a>

## Lemma 4.1 · Changing the inverse temperature on one interval (p. 18)

Assume (1.6) and fix $\beta ,t$ such that $\beta$ and $\beta +t$ are positive interior points. Change the inverse temperature to $\beta +t$ only on a time interval $I$. Take the logarithm of the ratio of the modified partition function to the original one and divide by $|I|$.

For each fixed $0<\eta _0\le 1$, this quantity converges to $f(\beta +t)- f(\beta )$ in mean as $N$ tends to infinity, uniformly over intervals of length at least $\eta _0N$. The supremum is taken over the expected absolute errors.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.interval_partition_log_ratio_tendsto_free_energy_difference
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/IntervalFreeEnergy.lean#L11) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/IntervalFreeEnergy.lean#L13)

<a id="paper-4-2"></a>

## Lemma 4.2 · The average disorder seen by a polymer path (p. 20)

Assume (1.6) at a positive interior $\beta$. Fix $`0<\eta _0\le 1`$ and $`\varepsilon >0`$. Average the disorder visited by the sampled path on an interval $`I`$. Subtract $`f'_+(\beta )+\varepsilon`$ from this average and take the positive part. The joint expectation of the result tends to zero as $N$ tends to infinity, uniformly over $|I|\ge \eta _0N$.

If $f$ is differentiable at $\beta$, the joint probability that the average differs from $f'(\beta )$ by more than $\varepsilon$ also tends to zero, with the same uniformity.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.path_interval_disorder_upper_and_concentration
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/PathDisorder.lean#L11) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/PathDisorder.lean#L13)

<a id="paper-4-3"></a>

## Proposition 4.3 · A power bound for small conditional overlap (p. 20)

Assume (1.6) at a positive interior $\beta$ with $F(\beta )<0$. There are $0<a<1$ and a finite $C$ depending only on dimension, $\beta$ and the disorder law.

Fix $0<\eta _0\le 1$ and $0<\delta \le 1$. For each $N$, take the supremum over intervals $`|I|\ge \eta _0N`$ of the joint probability that $`r_{N,I}^\omega (S)\le \delta`$. The limit superior as $N$ tends to infinity is at most $C\delta ^a$. Here each interval gives a separate probability. Proposition 2.1 bounds the probability of the union over intervals in a different regime.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.small_conditional_overlap_probability_polynomial_bound
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/ConditionalOverlapPolynomialBound.lean#L17) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/ConditionalOverlapPolynomialBound.lean#L15)

<a id="paper-4-4"></a>

## Lemma 4.4 · A bound after averaging over one disorder variable (p. 23)

Fix admissible $\beta >0$. Here $Y=e^{\beta \omega }$ is the unnormalized weight. Take a Borel function $g$ with $\mathbb{E} [(1+Y)|g(\omega )|]<\infty$ and put $m=\mathbb{E} [Yg(\omega )]/\mathbb{E} [Y]$.

For $\alpha ,c\in [0,1]$, set $Q=\alpha Y/(1- \alpha +\alpha Y)$. Define $V$ by dividing $Y$ by the product of $(1- \alpha +\alpha Y)^{1- a}$ and $(1- c+cY)^a$.

For every $\varepsilon >0$ there are $0<a_0<1$ and a finite $K$ such that $\mathbb{E} [V(m- g(\omega ))]\le \varepsilon \mathbb{E} [V]+K\mathbb{E} [VQ]$ for all $0\le a\le a_0$ and every $\alpha ,c\in [0,1]$.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.one_variable_weighted_disorder_bound
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/OneVariableWeightedDisorder.lean#L12) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/OneVariableWeightedDisorder.lean#L11)

<a id="paper-4-5"></a>

## Corollary 4.5 · A criterion using an observable of the disorder (p. 24)

Fix admissible $\beta >0$ and a Borel function $g$ with $\mathbb{E} [(1+Y_\beta )|g(\omega )|]<\infty$. Put $m_g=\mathbb{E} [Y_\beta g(\omega )]$. Let $H_{I,g}^\omega$ be the average of $g$ applied to the disorder along the sampled path on $I$.

Suppose there is a single $\kappa >0$ such that, for every fixed $`0<\eta _0\le 1`$, the joint expectation of the positive part of $`H_{I,g}^\omega - m_g+\kappa`$ tends to zero as $N$ tends to infinity, uniformly over $|I|\ge \eta _0N$.

Then the bound of Proposition 4.3 holds for each fixed $\eta _0,\delta \in (0,1]$, with $a,C$ depending only on the model, $g$ and $\kappa$. The proof at the boundary of the moment domain uses a bounded observable.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.small_conditional_overlap_probability_polynomial_bound_of_integrable_path_observable
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/ObservableConditionalOverlapLocal.lean#L19) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/ObservableConditionalOverlapLocal.lean#L22)

<a id="paper-A-1"></a>

## Lemma A.1 · Comparing the maxima of two partition functions (p. 29)

Fix $d\ge 3$ and admissible $\beta >0$. Let $G_\infty (0,0)$ be the expected number of positive-time collisions of two independent simple symmetric walks from the origin. Assume $\sigma (\beta )^2G_\infty (0,0)>1$, where $\sigma (\beta )^2$ is the variance of the normalized weight and may be infinite. Assumption (1.6) is unnecessary here.

The normalized point-to-plane partition function $W_n$ is the walk expectation of the product of the normalized weights along the path up to time $n$. For the point-to-point partition function $W_n^\omega (x)$, multiply that product by the indicator of $S_n=x$ before taking the expectation. The walk starts at the origin in both cases.

The expected maximum of $W_n$ over $0\le n\le N$ is at most a constant times the expected maximum of $W_n^\omega (x)$ over the same times and all endpoints $x$. Both maxima are integrable. The constant may depend on the dimension and the weight law, and works for all $N\ge 1$.

In the submission copy, (A.4) is the bound on the maxima. The proof of Proposition 1.1 just before (A.5) explains the strict collision inequality.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.expected_normalized_partition_function_max_le_point_to_point_max
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/ExpectedPartitionFunctionMaxComparison.lean#L17) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/ExpectedPartitionFunctionMaxComparison.lean#L12)

<a id="paper-A-2"></a>

## Remark A.2 · Weak disorder at the critical inverse temperature (p. 30)

Under (1.6), if the critical inverse temperature $\beta _c$ for weak disorder is finite and admissible, weak disorder holds there. For $\beta _c>0$, equality of the original and annealed free energies below $\beta _c$, convexity of $f$ and left continuity of $\lambda$ give $F(\beta _c)=0$. Apply Proposition 1.1. If $\beta _c=0$, the normalized partition function equals one at every horizon.

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.weak_disorder_at_critical_inverse_temperature
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/WeakDisorderAtCriticalInverseTemperature.lean#L17) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/WeakDisorderAtCriticalInverseTemperature.lean#L29)

## Comparing definitions

Consider a simple symmetric walk from the origin in $\mathbb{Z} ^d$ with $d\ge 1$. Fix a real-valued environment, a finite horizon $N$ and an inverse temperature $\beta \ge 0$. No moment condition is required.

<a id="comparison-1"></a>

### Visit probability

For every site and every time $1\le k\le N$, the library and the companion give the same polymer probability of visiting that site at time $k$.

[Definition 5.11](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/results/DirectedPolymer.polymerVisitProbability.html)

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.Internal.LibraryComparison.library_polymerVisitProbability_eq
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/OverlapComparisons/P1.lean#L17) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/LeanPractice/PathOverlap/OverlapComparisons/Providers/P1.lean#L10)

<a id="comparison-2"></a>

### Expected interval overlap

For every interval of times from $a$ to $b$ with $1\le a\le b\le N$, the library and the companion give the same expected fraction of times at which two independent polymer paths meet.

[Definition 5.13](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/results/DirectedPolymer.expectedIntervalOverlap.html)

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.Internal.LibraryComparison.library_expectedIntervalOverlap_eq
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/OverlapComparisons/P2.lean#L17) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/LeanPractice/PathOverlap/OverlapComparisons/Providers/P2.lean#L10)

<a id="comparison-3"></a>

### Conditional overlap

Fix a walk path of length $N$ and use its encoding in the library. For every interval of times from $a$ to $b$ with $1\le a\le b\le N$, the library and the companion give the same expected fraction of times at which a sampled polymer path meets the fixed path.

[Definition 5.12](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/results/DirectedPolymer.conditionalOverlap.html)

~~~lean
import PathOverlap
#check LeanPractice.PathOverlap.Internal.LibraryComparison.library_conditionalOverlap_eq
~~~

[Lean statement](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Frozen/OverlapComparisons/P3.lean#L17) · [Lean proof](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/LeanPractice/PathOverlap/OverlapComparisons/Providers/P3.lean#L10)

<a id="use"></a>

## Library dependencies

Following types and bodies from all 201 declarations reaches 78 indexed library declarations. Theorem 1.2 reaches 60. See [the Lean index](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/docs/INDEX.md) and [dependency data by declaration](companion-dependencies.json).

### Where the library enters the proof of [Proposition 1.1](#paper-1-1)

In dimensions one and two, the proof first treats small positive inverse temperatures. In dimension one it changes the disorder law in a finite box. In dimension two it uses the weighted block criterion in [Theorem 7.6](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.html). The proof of that criterion uses shift invariance of the disorder law ([Theorem 3.17](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/results/DirectedPolymer.environmentShift_preserves_iid_law.html)) and the relation between finite and limiting normalized free energies ([Theorem 5.28](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/results/DirectedPolymer.normalizedFreeEnergy_characterization.html)).

In dimensions three and higher, [Theorem 7.12](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/results/DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail.html) turns the short-block tail estimate into a small square-root moment. Its proof uses [Theorem 7.35](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/results/DirectedPolymer.probability_all_partitionFunctions_along_spine_le.html) to bound the probability that none of the successive block partition functions along a distinguished path exceeds the threshold. The companion’s [finite-block estimate](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/Drafts/PathOverlap/Providers/FiniteBlockFreeEnergyCriterion.lean#L464) then gives a strictly negative upper bound for the limiting normalized free energy.

## Citations

For a mathematical result, cite Zi’an Li, Rongfeng Sun, Ran Wei and Hang Zhang, *Full-path overlap for directed polymers in strong disorder*, submission copy of 29 December 2026, with the appropriate manuscript label.

For a claim about a Lean proof, give the exact Lean declaration, the companion version (Full-Path-Overlap-Lean 1.0.0) and the library version (Directed Polymer, SHF and KPZ 0.1.0).

Zi’an Li, Rongfeng Sun, Ran Wei and Hang Zhang, *Full-path overlap for directed polymers in strong disorder — Lean formalization*, version 1.0.0. [DOI 10.5281/zenodo.25719596](https://doi.org/10.5281/zenodo.25719596) · [BibTeX](citations/companion.bib).

*Directed Polymer, SHF and KPZ*, version 0.1.0. [DOI 10.5281/zenodo.25719403](https://doi.org/10.5281/zenodo.25719403). For a library result, also give its library number.
