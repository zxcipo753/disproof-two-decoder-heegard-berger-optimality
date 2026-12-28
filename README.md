# A counterexample to single-letter optimality in the two-decoder Heegard–Berger problem

**Qian Peng** (corresponding author, [email](mailto:qianpeng@student.unimelb.edu.au), [ORCID](https://orcid.org/0009-0009-2486-2485)) and **Peiwei Wu** ([ORCID](https://orcid.org/0009-0008-3096-1669))  
December 28, 2026

[Published preprint with the six formalized statements](https://doi.org/10.5281/zenodo.25695735) · [All versions](https://doi.org/10.5281/zenodo.25694133)

[Read the preprint](main.pdf) · [LaTeX source](main.tex) · [Verification program](verify.py)

## Result

A fixed-length broadcast can beat the closed two-decoder Heegard–Berger single-letter region. Theorem 1 gives a finite joint distribution with full support and Hamming losses on two functions of the source. At equal distortion budgets of 2⁻¹⁵, the rates in bits per sample satisfy

| Quantity | Bound |
| --- | ---: |
| Operational rate | ≤ 96257/4096 |
| Infimum rate in the closed single-letter region | > 579533/24576 |
| Single-letter rate minus operational rate | > 1991/24576 |

The encoder matches records for which each decoder already knows the answer required at the other position. It broadcasts a permutation index. Section 3 proves that a finite covering list exists. Section 4 bounds every single-letter auxiliary law, including coupled refinements. Section 5 gives the binary lookup and the full-support perturbation. Section 6 gives a separate family with deterministic side information and an additive gap of at least (log₂ q)/2 − 1 at vanishing expected loss. The block-length limit is taken separately for each finite alphabet.

Section 7 explains when the posterior inequality is sharp. Section 7.1 improves the analytic lower bound on the gap to more than 1/9 bit per sample on the same finite examples. It also shows that 4q² columns suffice in the coordinate construction and gives a polynomial-size source alphabet for powers of two. The Lean proofs cover the six numbered statements, including the table above. The additional estimates in Section 7 are proved in the text.

[Heegard and Berger (1985)](https://doi.org/10.1109/TIT.1985.1057103) proposed the bound. [Timo, Chan and Grant (2011)](https://doi.org/10.1109/TIT.2011.2158472) ([arXiv:0901.1705](https://arxiv.org/abs/0901.1705)) showed that the proposed multi-decoder bound can underestimate the necessary rate for three or more decoders. The two-decoder expression remains achievable. This paper shows that it can overestimate the necessary rate. The exact general operational rate–distortion region and the general binary BSC/BEC problem remain open.

## Reproduce the checks

From this directory, use Python 3.8 or later with assertions enabled. The program uses only the standard library.

```sh
python3 -B verify.py
```

A successful run ends with `All checks passed.`

- Integer and rational checks cover the field modulus, 256 masks, all 32,640 unordered pair sums, a signed fourth moment over 65,536 seeds, the finite-block inequalities, the replacement-noise allowance and selected values of the growing-alphabet parameters. The program also checks the refined numerical comparisons and all 1,820 four-column ranks of the projected polynomial at q = 2.
- Floating-point checks compare 136 posterior laws and 12 coupled auxiliary kernels in a smaller model, with tolerance 10⁻¹¹.
- The code tests a length-five permutation cover on binary words. A separate exhaustive test checks both decoders on all 65,536 length-four blocks of a toy source.

The proof of existence of the length-2⁷⁹ codebook and the inequalities for all probability laws are analytic. The program does not construct that codebook.

## Files and integrity

Check the distributed files before rebuilding the PDF. The manifest covers the manuscript, PDF, program, Lean archive, README and citation file.

```sh
shasum -a 256 -c SHA256SUMS.txt
```

The manuscript is self-contained. Compile with Tectonic or run pdfLaTeX twice to resolve references.

```sh
tectonic main.tex
```

Recompiling can change the PDF checksum through the creation timestamp. [CITATION.cff](CITATION.cff) gives the citation metadata.

## Lean 4 formalization

The archive `HB-Lean4-verified.tar.gz` provides an end-to-end Lean 4 formalization of all six numbered results of the paper with zero custom axioms. Extract the archive and consult `LEAN_BUNDLE/README.md` and `LEAN_BUNDLE/SCOPE.md` for exact statement mappings and replay instructions.
