# A counterexample to single-letter optimality in the two-decoder Heegard–Berger problem

**Qian Peng** (corresponding author, [email](mailto:qianpeng@student.unimelb.edu.au), [ORCID](https://orcid.org/0009-0009-2486-2485)) and **Peiwei Wu** ([ORCID](https://orcid.org/0009-0008-3096-1669))  
December 28, 2026

[Published preprint](https://doi.org/10.5281/zenodo.25704045) · [All versions](https://doi.org/10.5281/zenodo.25694133) · [Manuscript source](main.tex) · [Verification program](verify.py)

## Result

The encoder sees the source alone and broadcasts one fixed-length message. The two receivers have different side information and incur Hamming loss on different functions of the source. The Heegard–Berger formula minimizes the sum of a common rate and two refinement rates. A block code can beat even the infimum over its closed single-letter region.

For the finite full-support example at equal distortions of 2⁻¹⁵, Theorem 1 gives the following bounds in bits per sample.

| Quantity | Bound |
| --- | ---: |
| Operational rate | ≤ 96257/4096 |
| Closed single-letter rate | > 579533/24576 |
| Single-letter rate minus operational rate | > 1991/24576 |

The encoder matches records so that each receiver can read its missing answer at the other position. It sends a permutation index. The proof charges all transmitted bits and places no bound on the computation or storage needed for the codebook. A posterior entropy inequality controls all finite auxiliary laws, including coupled refinements. With deterministic side information a family indexed by integers q ≥ 2 gives a gap of at least (log₂ q)/2 − 1 at vanishing expected loss.

## Further results in the manuscript source

The published preprint linked above predates the two-letter construction. The six numbered statements are unchanged.

- Section 7 shows how to absorb private refinements into a common description when both side observations are deterministic. It also explains when the posterior norm bound is attained.
- Section 7.1 improves the finite gap to more than 0.115 bit per sample. It gives a quadratic column threshold for the stated norm target and a source of size 2¹⁷ q¹⁷ for powers of two.
- Section 7.2 pairs arbitrary records by transmitting a change of coordinates. For powers of two q ≥ 2 the new full-support family has 2¹⁷ q²⁷ source letters. At D = 2⁻¹⁵, subtracting either the normalized two-letter Heegard–Berger rate or the rate of a separate length-64 code from the one-letter rate gives at least (1/4 − 20D) log₂ q − 2 − 48D. The two-letter rate is an information bound on a product source. The length-64 scheme is a deterministic fixed-length code.

[Heegard and Berger](https://doi.org/10.1109/TIT.1985.1057103) proposed the bound. [Timo, Chan and Grant](https://arxiv.org/abs/0901.1705) showed that the original multi-decoder expression can underestimate the necessary rate for three decoders. The two-decoder expression remains achievable. The present counterexample shows that it can overestimate the necessary rate.

## Verification

Run from this directory with Python 3.8 or later. Only the standard library is needed.

```sh
OMP_NUM_THREADS=1 python3 -B -W error verify.py
```

A successful run ends with `All checks passed.` The program uses exact arithmetic for the field operations, mask pair sums, a signed fourth moment, the rate comparisons, finite-block penalties and binomial tail. It checks projected polynomial ranks over fields of orders 16 and 32, checks argument translation on a binary basis, and exhausts two small pairing models. Floating-point tests compare posterior identities and costs for coupled auxiliary kernels at tolerance 10⁻¹¹. The script does not build the length-2⁷⁹ codebook or establish uniform bounds over arbitrary laws.

The archive `HB-Lean4-verified.tar.gz` contains the end-to-end Lean 4 proofs of the six numbered results, including the rational bounds in the table. The additional results in Section 7, including the 0.115 bound, the two-letter comparison and the length-64 code, are analytic. After extraction, see `LEAN_BUNDLE/SCOPE.md` for the correspondence and `LEAN_BUNDLE/README.md` for replay instructions.

## Integrity and typesetting

Check the distributed files before rebuilding. Recompilation can change the PDF checksum.

```sh
shasum -a 256 -c SHA256SUMS.txt
```

To typeset the manuscript use Tectonic on `main.tex` or run pdfLaTeX twice. Citation metadata are in [CITATION.cff](CITATION.cff).
