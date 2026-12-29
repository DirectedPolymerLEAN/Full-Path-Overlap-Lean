# Full-path overlap for directed polymers in strong disorder

**Lean formalization by Zi’an Li, Rongfeng Sun, Ran Wei and Hang Zhang**

[**Read the mathematical guide**](docs/guide/README.md) for the 16 numbered results and four remarks, with their assumptions and links to the Lean statements and proofs. For the interactive diagrams and searchable index of all 201 declarations, download a ZIP of the [default branch](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean), extract it and open `docs/guide/index.html` in a browser. The `v1.0.0` tag predates this guide.

[Results and remarks in the paper](docs/PAPER.md) · [Complete Lean index](docs/INDEX.md) · [Proof sources and conventions](docs/SOURCES.md) · [Credits](CREDITS.md)

This companion formalizes the mathematical results in *Full-path overlap for directed polymers in strong disorder*. The [table](docs/PAPER.md) connects the paper’s numbered results and remarks to the corresponding Lean declarations. A single passage can require several declarations. Some formal proofs use a different argument.

The companion contains 118 theorems and 83 definitions. Three [supplementary results](docs/INDEX.md#supplement) compare visit probabilities, expected interval overlap and conditional overlap in the paper and library. They describe the relation between the two formalizations.

## Find the main theorem

The main result is Theorem 1.2 in the version used for this comparison. To see its complete Lean statement, use

~~~lean
import PathOverlap

#check LeanPractice.PathOverlap.full_path_overlap
~~~

For its mathematical context, read the paper alongside the [source notes](docs/SOURCES.md).

## Build and check

For version 1.0.0, clone the tagged release and enter its directory.

~~~sh
git clone --branch v1.0.0 --single-branch https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean.git
cd Full-Path-Overlap-Lean
~~~

Use the Lean 4.35.0 toolchain specified in [lean-toolchain](lean-toolchain). The [package configuration](lakefile.toml) and [Lake manifest](lake-manifest.json) identify the required version of [Directed Polymer, SHF and KPZ](https://github.com/DirectedPolymerLEAN/DirectedPolymer-SHF-KPZ-Lean/blob/05857c6542b02a013c912e6abaa746d5c848e324/README.md). Lake retrieves the library at the commit specified by this release. You do not have to clone the library separately. Keep the dependency versions fixed.

The reader checker requires the library’s Git checkout in `.lake/packages/directed_polymer` under the companion root. Keep the default location and the revision selected by Lake.

From the companion root with the pinned packages available, run

~~~sh
lake --no-cache build
python3 -B checks/verify_imports.py
python3 -B checks/verify_imports.py --module
~~~

The two Python commands require Python 3.9 or later. They ask Lean to look up the 201 indexed declarations and check their recorded axioms in ordinary files and files beginning with `module`. The [joint checks](https://github.com/DirectedPolymerLEAN/DirectedPolymer-SHF-KPZ-Lean/blob/05857c6542b02a013c912e6abaa746d5c848e324/docs/CHECKS.md) also cover the library in both import orders. See the [guide to the underlying library](https://github.com/DirectedPolymerLEAN/DirectedPolymer-SHF-KPZ-Lean/blob/05857c6542b02a013c912e6abaa746d5c848e324/docs/guide/INDEX.md) for assumptions, literature comparisons and recommended imports.

## Cite the paper and the formalization

*Full-path overlap for directed polymers in strong disorder — Lean formalization*, version 1.0.0 (DOI `10.5281/zenodo.25719596`).

The companion uses *Directed Polymer, SHF and KPZ*, version 0.1.0 (DOI `10.5281/zenodo.25719403`).

For a mathematical result, cite the paper and identify the theorem or remark. When relying on the Lean proof, also cite the [software](CITATION.cff) with its version, the exact Lean declaration and the version of *Directed Polymer, SHF and KPZ* used by the companion. The [credits](CREDITS.md) distinguish the paper, the proof methods and the software.


[Licensing and credits](LICENSING.md)
