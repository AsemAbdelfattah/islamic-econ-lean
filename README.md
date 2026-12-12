# Islamic Economics in Lean 4

This repository checks claims from published work in Islamic economics with Lean 4, a proof assistant. For each paper, the model is written down as the author states it, and each of the author's claims is proved, proved under a condition the author did not state, or shown to fail. Lean checks every step of every proof.

The aim is narrow. Lean confirms that a conclusion follows from a model. It does not confirm that the model describes an economy, or that the claim is right as a matter of fiqh. Each entry says which reading of the paper it uses, and points to the page it comes from, so that a reader can judge whether the definitions are the author's.

## Entries

| Paper | File | Theorems | Verdict |
|---|---|---|---|
| Mohsin S. Khan, "Islamic Interest-Free Banking: A Theoretical Analysis," *IMF Staff Papers* 33(1), 1986, pp. 1–27 | [`IslamicEcon/Khan1986.lean`](IslamicEcon/Khan1986.lean) | 33 | The stability claim holds, and holds exactly. The speed claim holds in one of the paper's four versions of the model. |

Each file begins with a comment that describes the model, lists its parts, and names the theorems behind each finding. Page and equation numbers in a file refer to its paper.

## Khan (1986)

Khan compares an Islamic banking system, in which deposits are shares whose value is not guaranteed, with a traditional system, in which deposits are guaranteed and banks raise rates to keep them ("liability management"). He studies how each responds to a fall in income, first with fixed prices and then with flexible prices, and concludes that the Islamic system is stable while the traditional one is a saddle, and that the Islamic system adjusts faster. Like Khan, the file works with the linear approximation of the dynamics at the steady state.

What holds:

- The two systems have the same steady states (`rateChange_eq_zero_iff`).
- The Islamic system is stable with fixed and with flexible prices (`islamicRoot_neg`, `islamicRootFlex_neg`).
- In both regimes, the traditional system is a saddle exactly when the Islamic system is stable (`tradMatrix_isSaddle_iff`, `det_tradMatrixFlex`). Khan proves the two halves as separate facts.
- With fixed prices and Khan's main rule for liability management, the Islamic system adjusts faster, for every speed of liability management (`islamic_faster_fixed`). Khan argues this from a diagram; the file proves it.

What needs a condition, or fails:

- The fixed-price model is stable because the marginal propensity to consume is below one. In Khan's model that propensity is the propensity to consume out of wealth divided by the yield, so the condition is that the first is below the second (`hasDerivAt_outputChange_y`, `fY_neg_iff`).
- The yield cannot be negative, although a footnote (p. 13, n. 19) says it can (`yield_pos_of_moneyMarketClears`).
- The flexible-price equation (20) leaves out a term of the equation it comes from, eq. (15). The traditional system is still a saddle, but with the term restored it adjusts faster than the Islamic system (`traditional_faster_flex_withMoney`).
- A footnote (p. 22, n. 26) offers a second rule for liability management and says it gives the same results. It does for the saddle. Under that rule, which system adjusts faster depends on how fast banks change their rates, with fixed and with flexible prices (`islamic_faster_fn26_iff`, `islamic_faster_flexFn26_iff`).
- With flexible prices, the deposit guarantee in eq. (9) cannot hold at the new steady state that the paper's Figure 4 shows (`guarantee_pins_yield`).

Not covered: whether the full nonlinear system behaves like its linear approximation, which Khan also assumes, and the paper's policy proposal for two deposit windows (pp. 20–21).

## Checking the proofs yourself

You need [elan](https://github.com/leanprover/elan), which installs the version of Lean that this project names. Then, from the top folder of the repository:

```bash
lake exe cache get
```

```bash
lake build
```

```bash
lake env lean scripts/CheckAxioms.lean
```

The first command downloads a compiled copy of Mathlib, Lean's mathematical library, so that you do not have to compile it yourself. The second checks every proof in every file. The third confirms that every theorem uses only Lean's three standard axioms (`propext`, `Classical.choice`, and `Quot.sound`), which means no proof contains an unproved step. It reports the number of theorems it checked in each file and stops with an error if any theorem uses another axiom.

The project uses Lean 4 version 4.37.0-rc2, a release candidate, and Mathlib at tag v4.37.0-rc2. `lean-toolchain` and `lake-manifest.json` pin both, so the commands above use exactly these versions.

## Adding a paper

Each paper gets one file, `IslamicEcon/AuthorYear.lean`, imported from [`IslamicEcon.lean`](IslamicEcon.lean). The file should state the paper's model in its own notation where possible, give a page or equation number for each definition and claim, and say in its opening comment which claims hold, which need a condition, and which fail. The axiom check picks up a new file without changes.

## How the files were written

The author wrote the formalizations with an AI assistant, Claude (Anthropic), which drafted most of the proofs under the author's direction. Lean rejects an invalid proof whatever its source, so the validity of the proofs does not depend on who drafted them. The definitions and theorem statements, which decide what the theorems say about each paper, are the author's responsibility.

## Related work

The method follows the author's machine-checked reading of Niskanen's model of bureaucracy, [niskanen-lean](https://github.com/AsemAbdelfattah/niskanen-lean).

## Citing

Use the details in [`CITATION.cff`](CITATION.cff).

## License

Apache License 2.0. See [`LICENSE`](LICENSE).
