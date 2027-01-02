# A counterexample to single-letter optimality in the two-decoder Heegard–Berger problem

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, <qianpeng@student.unimelb.edu.au>) and Peiwei Wu

[Preprint v1.0.2](https://doi.org/10.5281/zenodo.25704045) · [All versions](https://doi.org/10.5281/zenodo.25694133) · [GitHub](https://github.com/zxcipo753/disproof-two-decoder-heegard-berger-optimality)

One fixed-length message serves two decoders with different side information. Each decoder wants a different function of the source. A permutation tells both decoders where to look in their own observations for answers. For a finite memoryless source with full joint support, this block code beats the [Heegard–Berger](https://doi.org/10.1109/TIT.1985.1057103) single-letter scheme even after taking its closure.

At equal expected Hamming distortion budgets $D=2^{-15}$, **Theorem 1** gives the following bounds in bits per sample, both with deterministic sides and after adding replacement noise.

| Quantity | Bound |
| --- | ---: |
| Operational infimum $R_{\rm op}(D,D)$ | $\le 96257/4096$ |
| Closed single-letter infimum $R_{\rm HB}(D,D)$ | $>579533/24576$ |
| $R_{\rm HB}(D,D)-R_{\rm op}(D,D)$ | $>1991/24576$ |

A separate family with deterministic sides gives a gap of at least $(\log_2 q)/2-1$ at vanishing expected loss for each integer $q\ge 2$. The gaps are therefore unbounded as the finite alphabets grow.

## Why the direction matters

Heegard and Berger (1985, Theorem 2) proposed an upper bound for multiple decoders. [Timo, Chan and Grant](https://doi.org/10.1109/TIT.2011.2158472) identified a failure for three or more decoders. Their [Example 3](https://arxiv.org/pdf/0901.1705#page=13) has three decoders, constant sides and a uniform ternary source. At zero distortion the proposed bound is zero, an **underestimate** of the required $\log_2 3$ bits. Their Example 2 retains the two-decoder upper bound.

For two decoders the expression remains achievable and is exact for degraded sides. Here it **overestimates** the operational infimum. For researchers in multiterminal source coding, this rules out a general converse that would make the expression exact for every finite joint law. The comparison covers even coupled refinements.

## The two regions

All logarithms are base two. A deterministic encoder observes only $X^n$ and broadcasts one of $2^b$ indices. Each decoder sees that index and its own side word. The rate is $b/n$ and each distortion is the expected total loss divided by $n$ under independent samples. Operational triples bound the three simultaneous limit superiors along one sequence of positive lengths tending to infinity. A zero budget means vanishing expected average loss.

In [Timo, Oechtering and Wigger, Lemma 2](https://doi.org/10.1109/TIT.2014.2337297), write $(C,A,B)=(W,R_1,R_2)$ for the common description and two refinements. Draw them jointly given $X$ alone. Decoder $h$ uses $(W,R_h,Y_h)$. The rate cost is

$$
\max_{h=1,2} I(X;W\mid Y_h)+\sum_{h=1}^2 I(X;R_h\mid W,Y_h).
$$

Take the maximum **after** averaging each common cost. We allow every finite auxiliary alphabet, without imposing the cardinality bounds of Lemma 2. Take all triples coordinatewise above the cost and both mean losses, then take the topological closure of their union over kernels and rules. A lower bound on this region also applies under the cardinality restrictions. Both rates are extended-real infima at the specified budgets, with an empty slice giving $+\infty$. For these examples sending $X$ or taking $W=X$ gives a finite option at zero loss.

## The source and the separation

Let $L$ be a lookup on finite row and column alphabets of sizes $B$ and $k$. Set $S=Bk$ and $d=B+k$. Draw $Z=(u,j,i,v)$ uniformly from the $m>0$ records satisfying $L(u,j)=L(v,i)$. The source $X=(T,Z)$ includes an independent fair bit. Side symbols and reproductions lie in the disjoint union of the row and column alphabets. The summand identifies the tag for that decoder before noise. Each loss is one for a wrong demand and zero otherwise. A lookup with $q$ labels is balanced if each label occurs $B/q$ times in every column.

| Tag | Decoder 1 sees | Wants | Decoder 2 sees | Wants |
| --- | --- | --- | --- | --- |
| 0 | $u$ | $i$ | $j$ | $v$ |
| 1 | $i$ | $u$ | $v$ | $j$ |

In the noisy example, independently for each decoder and sample, replace the **whole** side symbol, including its tag, with probability $2^{-100}$ by a uniform draw on the entire union. This gives every source and side triple positive mass. The encoder never sees the replacement seed.

For prediction tables $f$ from rows to columns and $g$ in reverse, set $M_{uj}=\mathbf{1}\{L(u,j)=L(g(j),f(u))\}$. Write $\rho$ for the supremum of $x^\top My$ over all such tables and all pairs of real Euclidean unit vectors, with unrestricted signs. This is the largest operator norm among the prediction matrices.

## What Comparator selects

The [Challenge](HBChallenge.lean) gives the definitions and statements. The [Solution](HBSolution.lean) imports the [local proofs](HB.lean). The following 19 theorems appear here in [configuration order](comparator.json). The first 12 cover the six numbered results. The final seven justify parts of the definitions and occur earlier in the Challenge.

### Theorem 1 · Two examples and a family

- `HB.main` asserts both the existence of the binary lookup and the family statement for every integer $q\ge2$. It has no external hypotheses.
- `HB.binary_example` gives a balanced lookup with 65,536 rows, 256 columns and two labels that realizes both finite examples. The source itself has $2^{48}$ letters.
- `HB.Record.witness` applies to any lookup on nonempty finite row and column alphabets with $m=2^{47}$, $S=2^{24}$, $d=65792$ and $\rho\le 2\sqrt S/3$. It gives full support after replacement, deterministic sides before replacement, and the three bounds in the table at $D=2^{-15}$ in each model. Each has a length-$2^{79}$ code meeting the rate and both budgets. With deterministic sides it also gives $R_{\rm op}(0,0)\le47/2$ and $R_{\rm HB}(0,0)\ge23+\log(3/2)$.
- `HB.Family.unbounded` gives a balanced finite lookup with $q$ labels and deterministic sides for each integer $q\ge2$. The zero-budget gap is at least $(\log q)/2-1$. This bound is nonpositive for $2\le q\le4$ and tends to infinity with $q$.

### Lemma 2 and Proposition 3 · Cover and code

- `HB.covering` gives one list of $M_\ell=\lceil m^\ell(2\ell\log m+1)\rceil$ permutations for any nonempty finite alphabet of size $m$ and any length $\ell\ge0$. Repeats are allowed. For every ordered pair of words with identical symbol counts, some listed permutation satisfies $x_s=y_{\pi(s)}$ at all positions.
- `HB.Record.block_code` gives a deterministic code for every nonempty record set before noise and every length $n$. It uses exactly $\lceil\log\max_{0\le\ell\le\lfloor n/2\rfloor}M_\ell\rceil$ bits. Each expected average loss is at most $\sqrt{(m-1)/n}+1/\sqrt n$. The formal statement includes $n=0$ by Lean's zero-division convention.
- `HB.Record.vanishing` puts $(\tfrac12\log m,0,0)$ in the operational region for any such record set using positive lengths tending to infinity.
- `HB.Record.op_zero` gives $R_{\rm op}(0,0)\le\tfrac12\log m$ for the same source.
- `HB.Record.log_card` gives $\log m=2\log S-\log q$ when all three alphabets are finite and nonempty and the lookup is balanced.

### Lemma 4, Proposition 5 and Lemma 6 · Single-letter bounds

- `HB.Record.posterior` gives both tag inequalities for **any** probability law on the records. With observations $Q_h$ and demands $A_h$ from the table, each bounds $H(Z)-(H(Q_1)+H(Q_2))/2-H(A_1\mid Q_1)-H(A_2\mid Q_2)$ above by $\log\rho$.
- `HB.Record.lower` applies to any nonempty record set with the deterministic sides. Every point of its closed single-letter region satisfies the following inequality for every real $K\ge0$.

  $$
  R+K(D_1+D_2)\ge\log m-\tfrac12\log S-\log\rho-2\log(1+(d-1)2^{-K}).
  $$

- `HB.Binary.norm` takes any characteristic-two field $F$ of size $k=256$ and any additive isomorphism $\varphi:F^2\to\mathbb F_2^{16}$. For $L(u,j)=u\cdot\varphi(j,j^3+1)$ over $\mathbb F_2$, it gives $\rho\le(\sqrt S/2)(1+(3/k)^{1/4})<2\sqrt S/3$.

### Supporting theorems

- `HB.hamming_nonneg` gives nonnegative loss for every target function, source letter and reproduction.
- `HB.Law.iid_total` gives total mass one for the product of $n$ copies of any finite law, including the empty word at $n=0$.
- `HB.Law.extend_total` gives total mass one after extending a finite law by any finite conditional probability kernel.
- `HB.uniform_nonneg` and `HB.uniform_total` show that on a nonempty finite alphabet of size $a$, the weights $1/a$ are nonnegative and sum to one.
- `HB.repl_nonneg` and `HB.repl_total` show the same for the optional replacement law on any nonempty finite alphabet of size $a$. Keeping the original symbol has weight $1-\eta$ and each replacement draw has weight $\eta/a$, where $\eta=2^{-100}$. A draw can repeat the original value.

## How the proofs fit together

[Counting missed pairs](HB/Cover.lean) proves existence of the lists. [Matching](HB/Match.lean) minimizes disagreements and rules out an improving swap. Reindexing the first word gives an equal-type target for the cover. The [code](HB/Code.lean) uses a fixed layout for each tag word, with equally many positions of each tag. Each decoder copies its partner's symbol. Second moments control record discrepancies and unmatched tags. Classical choice supplies the codebook without enumerating it. [Repetition](HB/Repeat.lean) at multiples of the fixed length preserves performance.

[The entropy proof](HB/Entropy.lean) sums the tangent inequality $\ln t\le t-1$ and converts to bits. Independent sampling of complete prediction tables with posterior answer probabilities yields the [norm bound on posterior weights](HB/Posterior.lean). Averaging given the common description and tag, then testing the private reconstructions against exponential Hamming weights, gives the closed half-space. To transfer this inequality to the noisy single-letter model, [`degrade`](HB/Channel.lean#L77) and [`channel_price`](HB/Noisy.lean#L30) combine independent side-information noise with the fact that each clean side symbol is a deterministic function of the source $X$, showing that neither the common rate term nor either private rate term decreases under noise while conditioning on the noise seed preserves the deterministic-side rate-distortion bound. The [finite witness proof](HB/Witness.lean) reuses the same code in both models. Each decoder's expected average loss increases by at most $n2^{-100}$. The finite comparison takes $K=32$.

For the [binary masks](HB/Binary.lean), unpaired products of four signs cancel by a bit flip. The three possible pairings bound the normalized [fourth moment](HB/Moment.lean) by three for unit coefficients. Cauchy–Schwarz controls the data-dependent choice of column. The proof uses Mathlib's field of order 256 and obtains coordinates by dimension. The [growing family](HB/Family.lean) uses all $q$-ary rows of length $3q^4$ and exchanges a singleton coordinate with a fresh label to prove cancellation. Block length tends to infinity separately for each fixed alphabet.

## Scope and credits

The six numbered statements are unchanged from [v1.0.0](https://doi.org/10.5281/zenodo.25694134). This repository builds on Qian Peng and Peiwei Wu's [archived Lean development](https://doi.org/10.5281/zenodo.25695735), also distributed with v1.0.2. Of the 28 modules under `HB/`, 12 are unchanged and 16 have adjustments for the comparison, including explicit casts, extracted proof obligations and revised proof steps. The root `HB.lean` is unchanged. The comparison permits only `propext`, `Quot.sound` and `Classical.choice`.

The comparison concerns the two defined regions. General achievability of the single-letter expression is background. The manuscript's Section 7 is outside the proof, including sharpness for one posterior, the two-position comparison, extra rate bounds, the gap above $1/9$, quadratic column estimates and the projected polynomial construction. The companion `verify.py` experiments and specific polynomial-basis byte encoding are also outside scope. The manuscript leaves open the exact general operational region, exact rates for these examples and the general binary BSC/BEC problem with Hamming loss on the source. Novelty and priority have not been independently established.

Qian Peng and Peiwei Wu conceived the research program, shaped the theoretical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.

The [review notes](formalization.yaml) distinguish the authors' review of the manuscript and scope, the static comparison by Codex and the reported six-kernel Colab run. The run had its sandbox disabled. It provides preliminary evidence only.

This repository carries the [MIT License](LICENSE), copyright (c) 2026 Qian Peng and Peiwei Wu. The [Zenodo deposit](https://doi.org/10.5281/zenodo.25704045) lists [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the archived material.
