# Mathematical sources and software

The paper *Full-path overlap for directed polymers in strong disorder* is by Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang.

## Lean formalization

**Authors of the Lean formalization** · Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang

The companion includes a quantitative form of Proposition 3.1 and alternative arguments for the conclusions of Remarks 3.4 and 3.6.

## Acknowledgements

The authors thank Stefan Junk for observing that the bounded-disorder derivative estimate in Remark 3.6 follows from his earlier work, cited as [26] and [27] in the submission copy of 29 December 2026. The direct estimate using the logarithmic loss of a weighted sum and the resulting quantitative gap are additional work from the formalization. Their inclusion here makes no claim of priority.

Scott Armstrong's Lean workflow informed the statement reviews, the separation of approved statements from proofs, and verification. OpenAI research and coding assistants contributed technical ideas and mathematical arguments, drafted Lean statements and proofs, and assisted with testing, documentation and separate review passes. These automated reviews should be distinguished from independent human peer review. The Lean checks apply to the statements in the code. See the [source notes](docs/SOURCES.md) for selected proof credits and differences from the paper.

## Software dependencies

This work uses Lean 4.35.0, the [Mathlib community library](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and the separately versioned library *Directed Polymer, SHF and KPZ*. The latter supplies definitions and proved results. The three supplementary comparisons in the [index](docs/INDEX.md#supplement) relate the two formalizations.

## Citing the work

When referring to a result, cite the paper and identify the theorem or remark. For a computational claim, also identify the exact formalization version, the Lean declaration and the version of *Directed Polymer, SHF and KPZ* used. The paper and the Lean formalization have the same four authors in the same order. Cite the library separately from the companion.
