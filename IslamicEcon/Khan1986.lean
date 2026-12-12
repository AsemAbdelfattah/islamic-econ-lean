module

public import Mathlib

/-!
# Khan's model of Islamic interest-free banking

A formalization of the model in M. S. Khan, "Islamic Interest-Free Banking: A Theoretical
Analysis", *IMF Staff Papers* 33(1), 1986, pp. 1–27. Page and equation numbers below refer
to that article.

Banks are the only intermediaries. They issue shares (deposits) and own all income `y`.
The real value of the shares is income capitalized at the real yield `r` (eq. 1). Money is
currency supplied by the government; the public splits its wealth between money and shares
according to the yield (eqs. 2–3). Output, or with flexible prices the real money stock,
moves slowly in response to excess demand for goods (eqs. 6–8).

The two banking systems differ in one respect.

* **Islamic:** the nominal value of shares is not guaranteed, so eq. (1) holds at every
  moment, and the yield `r` jumps to keep the money market cleared (p. 13).
* **Traditional:** the nominal value of deposits is guaranteed (eq. 1a). The yield moves
  slowly as banks raise rates to hold on to deposits ("liability management", eq. 15,
  appendix).

Khan analyzes the dynamics through their linear approximation at the steady state
(p. 23 n. 27), using only the signs of the derivatives. Part 2 does the same: the
derivatives at the steady state are real numbers, and the theorems take Khan's sign
assumptions as hypotheses. Part 1 records the model as written, so that Part 2's
coefficients can be checked against it.

* Part 1: the model as written (eqs. 1–16).
* Part 2: the linear approximation at a steady state (eqs. 18 and 21).
* Part 3: the two systems share their steady states; the signs of the derivatives; the
  yield must be positive.
* Part 4: facts about the roots of a 2 × 2 system.
* Part 5 (fixed prices): the Islamic system is stable exactly when the traditional system
  is a saddle, and then the Islamic system adjusts faster, for every `α`.
* Part 6 (flexible prices): both systems as Khan writes them, and the traditional system
  with the term Khan drops from eq. (20) restored.
* Part 7: footnote 26's alternative rule for liability management.
* Part 8: the deposit guarantee at the new steady state.

Five statements in the article hold only under a condition, or fail.

* The marginal propensity to consume that Khan assumes is below one is `C_w / r`, so the
  stability of the fixed-price model rests on `C_w < r` (`fY_neg_iff`).
* The yield cannot be negative, against p. 13 n. 19 (`yield_pos_of_moneyMarketClears`).
* Eq. (20) leaves out a term of eq. (15). The traditional system is still a saddle, but
  with the term restored it adjusts **faster** than the Islamic system, which reverses
  Khan's conclusion on p. 25 (`traditional_faster_flex_withMoney`).
* Footnote 26 says its alternative rule "yields the same qualitative results". It does for
  the saddle, but which system adjusts faster then depends on `α`, in both price regimes
  (`islamic_faster_fn26_iff`, `islamic_faster_flexFn26_iff`).
* With flexible prices the deposit guarantee, eq. (9), pins the yield to its old value, so
  it cannot hold at the new steady state of Figure 4 (`guarantee_pins_yield`).

Khan's assumption `γ_rr = 0` (p. 23 n. 27) is not needed (`hasDerivAt_rateChange_r`).

Not covered: whether the nonlinear system behaves like its linear approximation, which
Khan also assumes; the derivatives `f_r` and `f_m` are taken from Khan's eq. (4) rather
than derived from the model as `f_y` is; the two-window policy proposal (pp. 20–21).
-/

@[expose] public section

namespace Khan1986

/-! ## Part 1: the model as written -/

/-- Real value of bank shares, `s = y / r` (eq. 1): income `y` capitalized at the real
yield `r`. Khan notes the formula is an approximation that holds exactly in the steady
state (p. 11 n. 18). -/
noncomputable def shareValue (y r : ℝ) : ℝ := y / r

/-- Total real wealth, `w = m + y / r` (eq. 5): real money balances plus shares. -/
noncomputable def wealth (m y r : ℝ) : ℝ := m + shareValue y r

/-- The money market clears, `m = g(r) · y / r` (eqs. 2–3). `g(r)` is the ratio of money
to shares the public wants to hold, and falls as the yield rises (`g_r < 0`). -/
def MoneyMarketClears (g : ℝ → ℝ) (r y m : ℝ) : Prop :=
  m = g r * shareValue y r

/-- Excess demand for goods, `C(r, w) + I(r) - y` (eqs. 4–6). Consumption `C` depends on
the yield and on wealth; investment `I` on the yield. -/
noncomputable def excessDemand (C : ℝ → ℝ → ℝ) (I : ℝ → ℝ) (r y m : ℝ) : ℝ :=
  C r (wealth m y r) + I r - y

/-- Fixed prices: output rises in proportion to excess demand,
`ẏ = β [C(r, m + y/r) + I(r) - y]` (eq. 6). Khan's `f(r, y; m)` in eq. (7). -/
noncomputable def outputChange (β : ℝ) (C : ℝ → ℝ → ℝ) (I : ℝ → ℝ) (r y m : ℝ) : ℝ :=
  β * excessDemand C I r y m

/-- Flexible prices: output is fixed at `y*`, prices rise with excess demand, and so real
money balances fall, `ṁ = -β [y^d - y*]` (eq. 8 and p. 16 n. 23). -/
noncomputable def moneyChange (β : ℝ) (C : ℝ → ℝ → ℝ) (I : ℝ → ℝ) (r m yStar : ℝ) : ℝ :=
  -(β * excessDemand C I r yStar m)

/-- Traditional system, liability management, in the form Khan writes it (eq. 16):
`ṙ = α γ(r) r / γ'(r) - α y / (m γ'(r))`, where `γ = 1/g`. Banks raise the yield they
pay when the deposits they owe, valued at that yield, exceed their income. Khan derives
it from eq. (15), `d/dt [γ(r) m] = α (γ(r) m r - y)`, with `m` held fixed. -/
noncomputable def rateChange (α : ℝ) (γ : ℝ → ℝ) (r y m : ℝ) : ℝ :=
  α * γ r * r / deriv γ r - α * y / (m * deriv γ r)

/-- Eq. (15) solved for `ṙ` when `m` also moves at rate `ṁ`, as it does with flexible
prices: `ṙ = [α (γ(r) m r - y) - γ(r) ṁ] / (m γ'(r))`. Khan's eq. (20) uses
`rateChange` instead, which leaves out the term `γ(r) ṁ`. -/
noncomputable def rateChangeWithMoney (α : ℝ) (γ : ℝ → ℝ) (r y m mdot : ℝ) : ℝ :=
  (α * (γ r * m * r - y) - γ r * mdot) / (m * deriv γ r)

/-- A **steady state** with fixed prices: the money market clears and there is no excess
demand for goods (eqs. 3 and 7, and 16a–17a for the traditional system). -/
def IsSteadyState (g : ℝ → ℝ) (C : ℝ → ℝ → ℝ) (I : ℝ → ℝ) (r y m : ℝ) : Prop :=
  MoneyMarketClears g r y m ∧ excessDemand C I r y m = 0

/-- The deposit guarantee, `S̄ / P = y / r` (eqs. 1a and 9): the real value of the
guaranteed deposits `S̄` equals the value of the banks' assets. -/
def GuaranteeHolds (Sbar P y r : ℝ) : Prop :=
  Sbar / P = shareValue y r

/-! ## Part 2: the linear approximation at a steady state

Each definition below is a number computed from the derivatives at the steady state. The
names follow Khan's: `Cr`, `Cw` and `Ir` are the derivatives of consumption and investment
(eq. 4), `γ` and `γr` are `γ(r)` and `γ'(r)` (eq. 10), and `fr`, `fy`, `fm` are the
derivatives of the excess-demand function `f` (eq. 7). -/

/-- `f_r`: how output's rate of change responds to the yield. A higher yield cuts
consumption and investment directly, and cuts wealth by lowering the value of shares:
`f_r = β (C_r - C_w y / r² + I_r)`. -/
noncomputable def fR (β Cr Cw Ir y r : ℝ) : ℝ := β * (Cr - Cw * y / r ^ 2 + Ir)

/-- `f_y`: how output's rate of change responds to output, `f_y = β (C_w / r - 1)`.
Output raises consumption only through wealth, since shares are worth `y / r`. So the
marginal propensity to consume that Khan assumes is below one (p. 12) is `C_w / r`. -/
noncomputable def fY (β Cw r : ℝ) : ℝ := β * (Cw / r - 1)

/-- `f_m`: how output's rate of change responds to real money balances, `f_m = β C_w`. -/
def fM (β Cw : ℝ) : ℝ := β * Cw

/-- Fixed prices: the slope `dr/dy` of the money-market curve (Khan's LM curve), from
`γ(r) m r = y` with `m` fixed: `1 / (m (γ + γ_r r))`. -/
noncomputable def lmSlope (γ γr m r : ℝ) : ℝ := 1 / (m * (γ + γr * r))

/-- Fixed prices, Islamic system. The yield jumps to stay on the money-market curve, so
the system has one variable, `y`, and its linear approximation is `ẏ = λ (y - y*)` with
`λ = f_y + f_r · dr/dy`. The system is stable when `λ < 0`, and adjusts faster the more
negative `λ` is. -/
noncomputable def islamicRoot (fr fy γ γr m r : ℝ) : ℝ := fy + fr * lmSlope γ γr m r

/-- Fixed prices, traditional system: Khan's matrix `K` (eq. 18), the linear approximation
of eqs. (16)–(17). Rows and columns are ordered `r`, `y`. -/
noncomputable def tradMatrix (α γ γr m r fr fy : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![α * γ / γr + α * r, -α / (m * γr);
     fr, fy]

/-- Flexible prices: the slope `dr/dm` of the money-market curve, from `γ(r) m r = y*`:
`-γ r / (m (γ + γ_r r))`. -/
noncomputable def lmSlopeFlex (γ γr m r : ℝ) : ℝ := -(γ * r) / (m * (γ + γr * r))

/-- Flexible prices, Islamic system: the yield jumps to stay on the money-market curve, so
`ṁ = λ (m - m*)` with `λ = -(f_m + f_r · dr/dm)`. -/
noncomputable def islamicRootFlex (fr fm γ γr m r : ℝ) : ℝ :=
  -(fm + fr * lmSlopeFlex γ γr m r)

/-- Flexible prices, traditional system: Khan's matrix `K` (eq. 21), the linear
approximation of eqs. (19)–(20). Rows and columns are ordered `m`, `r`. -/
noncomputable def tradMatrixFlex (α γ γr m r yStar fr fm : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-fm, -fr;
     α * yStar / (m ^ 2 * γr), α * γ / γr + α * r]

/-- Flexible prices, traditional system, from `rateChangeWithMoney` instead of eq. (20):
the same matrix with the term `γ(r) ṁ` kept. At a steady state `ṁ = 0` and
`γ m r = y*`, which gives these entries. -/
noncomputable def tradMatrixFlexWithMoney (α γ γr m r fr fm : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![-fm, -fr;
     α * γ * r / (γr * m) + γ * fm / (γr * m), α * (r + γ / γr) + γ * fr / (γr * m)]

/-- A 2 × 2 linear system is a **saddle** when its determinant is negative: one root is
positive and one negative (p. 23). -/
def IsSaddle (K : Matrix (Fin 2) (Fin 2) ℝ) : Prop := K.det < 0

/-- The smaller root of the characteristic equation `λ² - tr(K) λ + |K| = 0` (p. 23
n. 28). In a saddle it is the negative root: along the saddle path the system closes its
gap at this rate. -/
noncomputable def stableRoot (K : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (K.trace - √(K.trace ^ 2 - 4 * K.det)) / 2

/-! ## Checks on the definitions

These check that the definitions say what the docstrings claim. They are not yet results
about the article. -/

/-- `stableRoot` is a root of the characteristic equation whenever the roots are real. -/
theorem stableRoot_isRoot (K : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : 0 ≤ K.trace ^ 2 - 4 * K.det) :
    stableRoot K ^ 2 - K.trace * stableRoot K + K.det = 0 := by
  unfold stableRoot
  have h := Real.sq_sqrt hdisc
  nlinarith [h]

/-- `f_y` is the derivative of output's rate of change with respect to output (eq. 7),
when consumption responds to wealth at rate `C_w`. -/
theorem hasDerivAt_outputChange_y (β : ℝ) (C : ℝ → ℝ → ℝ) (I : ℝ → ℝ) {r y m Cw : ℝ}
    (hC : HasDerivAt (C r) Cw (wealth m y r)) :
    HasDerivAt (fun y' ↦ outputChange β C I r y' m) (fY β Cw r) y := by
  have hw : HasDerivAt (fun y' ↦ wealth m y' r) (1 / r) y := by
    unfold wealth shareValue
    simpa using ((hasDerivAt_id y).div_const r).const_add m
  have := ((hC.comp y hw).add_const (I r)).sub (hasDerivAt_id y)
  unfold outputChange excessDemand fY
  convert this.const_mul β using 1
  · rfl
  · ring

/-! ## Part 3: the steady state and the signs of the derivatives -/

/-- **The two systems have the same steady states** (p. 23, eqs. 16a–17a). The
traditional banks stop changing the yield exactly when the money market clears. -/
theorem rateChange_eq_zero_iff {α : ℝ} {γ g : ℝ → ℝ} {r y m : ℝ} (hα : α ≠ 0)
    (hγ' : deriv γ r ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (hγg : γ r * g r = 1) :
    rateChange α γ r y m = 0 ↔ MoneyMarketClears g r y m := by
  have hγ : γ r ≠ 0 := left_ne_zero_of_mul_eq_one hγg
  have hg : g r = 1 / γ r := by field_simp; linarith
  unfold rateChange MoneyMarketClears shareValue
  rw [hg]
  constructor
  · intro h
    field_simp at h ⊢
    have : α * (γ r * r * m - y) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hα
    · linarith
  · intro h
    field_simp at h ⊢
    rw [h]; ring

/-- `f_y < 0` exactly when the propensity to consume out of wealth is below the yield,
`C_w < r`. This is what Khan's "marginal propensity to consume below one" (p. 12)
amounts to in his model. -/
theorem fY_neg_iff {β Cw r : ℝ} (hβ : 0 < β) (hr : 0 < r) : fY β Cw r < 0 ↔ Cw < r := by
  unfold fY
  have e : Cw / r - 1 < 0 ↔ Cw < r := by rw [sub_neg, div_lt_one hr]
  rw [← e]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

/-- `f_r < 0` under Khan's signs (eq. 4): consumption and investment fall as the yield
rises, and consumption rises with wealth. -/
theorem fR_neg {β Cr Cw Ir y r : ℝ} (hβ : 0 < β) (hCr : Cr < 0) (hCw : 0 ≤ Cw)
    (hIr : Ir < 0) (hy : 0 ≤ y) : fR β Cr Cw Ir y r < 0 := by
  unfold fR
  have : 0 ≤ Cw * y / r ^ 2 := by positivity
  nlinarith

/-- `f_m > 0` when consumption rises with wealth. -/
theorem fM_pos {β Cw : ℝ} (hβ : 0 < β) (hCw : 0 < Cw) : 0 < fM β Cw := mul_pos hβ hCw

/-- **The yield must be positive** (against p. 13 n. 19, which allows a negative yield
"without affecting the argument"). If income and money are positive and the public holds
some money for each unit of shares, the money market clears only at a positive yield. -/
theorem yield_pos_of_moneyMarketClears {g : ℝ → ℝ} {r y m : ℝ} (hy : 0 < y) (hm : 0 < m)
    (hg : 0 < g r) (h : MoneyMarketClears g r y m) : 0 < r := by
  unfold MoneyMarketClears shareValue at h
  by_contra hr
  push Not at hr
  have : y / r ≤ 0 := div_nonpos_of_nonneg_of_nonpos hy.le hr
  nlinarith

/-- With a negative yield, positive income gives shares a negative value (eq. 1). -/
theorem shareValue_neg {y r : ℝ} (hy : 0 < y) (hr : r < 0) : shareValue y r < 0 :=
  div_neg_of_pos_of_neg hy hr

/-! ## Part 4: roots of a 2 × 2 system -/

/-- The larger root, `(tr K + √(tr K² - 4 |K|)) / 2`. -/
noncomputable def otherRoot (K : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (K.trace + √(K.trace ^ 2 - 4 * K.det)) / 2

/-- The characteristic polynomial `x² - tr(K) x + |K|`. -/
def charPoly (K : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : ℝ := x ^ 2 - K.trace * x + K.det

/-- In a saddle the two roots are real, and the characteristic polynomial factors through
them. -/
theorem charPoly_eq_of_saddle (K : Matrix (Fin 2) (Fin 2) ℝ) (h : IsSaddle K) (x : ℝ) :
    charPoly K x = (x - stableRoot K) * (x - otherRoot K) := by
  unfold IsSaddle at h
  have hd : 0 ≤ K.trace ^ 2 - 4 * K.det := by nlinarith [sq_nonneg K.trace]
  have hs := Real.sq_sqrt hd
  unfold charPoly stableRoot otherRoot
  nlinarith [hs]

/-- In a saddle the stable root is negative and the other root positive. -/
theorem stableRoot_neg_of_saddle (K : Matrix (Fin 2) (Fin 2) ℝ) (h : IsSaddle K) :
    stableRoot K < 0 ∧ 0 < otherRoot K := by
  have hprod : stableRoot K * otherRoot K = K.det := by
    have := charPoly_eq_of_saddle K h 0
    unfold charPoly at this
    linarith
  have hle : stableRoot K ≤ otherRoot K := by
    unfold stableRoot otherRoot
    have := Real.sqrt_nonneg (K.trace ^ 2 - 4 * K.det)
    linarith
  unfold IsSaddle at h
  constructor
  · by_contra hc; push Not at hc; nlinarith
  · by_contra hc; push Not at hc; nlinarith

/-- In a saddle, a negative number where the characteristic polynomial is positive lies
below the stable root: the saddle path closes its gap more slowly than at that rate. -/
theorem lt_stableRoot_of_charPoly_pos (K : Matrix (Fin 2) (Fin 2) ℝ) (h : IsSaddle K)
    {x : ℝ} (hx : x < 0) (hp : 0 < charPoly K x) : x < stableRoot K := by
  rw [charPoly_eq_of_saddle K h] at hp
  obtain ⟨-, hpos⟩ := stableRoot_neg_of_saddle K h
  by_contra hc; push Not at hc
  nlinarith

/-- In a saddle, a number where the characteristic polynomial is negative lies above the
stable root: the saddle path closes its gap faster than at that rate. -/
theorem stableRoot_lt_of_charPoly_neg (K : Matrix (Fin 2) (Fin 2) ℝ) (h : IsSaddle K)
    {x : ℝ} (hp : charPoly K x < 0) : stableRoot K < x := by
  rw [charPoly_eq_of_saddle K h] at hp
  by_contra hc; push Not at hc
  have : stableRoot K ≤ otherRoot K := by
    unfold stableRoot otherRoot
    have := Real.sqrt_nonneg (K.trace ^ 2 - 4 * K.det)
    linarith
  nlinarith

/-! ## Part 5: fixed prices -/

/-- `a = γ / γ_r + r`, the factor that links the two systems. -/
noncomputable def linkFactor (γ γr r : ℝ) : ℝ := γ / γr + r

theorem linkFactor_pos {γ γr r : ℝ} (hγ : 0 < γ) (hγr : 0 < γr) (hr : 0 < r) :
    0 < linkFactor γ γr r := by unfold linkFactor; positivity

/-- **The determinant of Khan's matrix (eq. 18) is `α a λ`**, where `λ` is the Islamic
system's root. -/
theorem det_tradMatrix {α γ γr m r fr fy : ℝ} (hγr : γr ≠ 0) (hm : m ≠ 0)
    (ha : γ + γr * r ≠ 0) :
    (tradMatrix α γ γr m r fr fy).det =
      α * linkFactor γ γr r * islamicRoot fr fy γ γr m r := by
  unfold tradMatrix linkFactor islamicRoot lmSlope
  rw [Matrix.det_fin_two_of]
  field_simp
  ring

theorem trace_tradMatrix (α γ γr m r fr fy : ℝ) :
    (tradMatrix α γ γr m r fr fy).trace = α * linkFactor γ γr r + fy := by
  unfold tradMatrix linkFactor
  rw [Matrix.trace_fin_two_of]
  ring

/-- **Khan's matrix entry `α γ / γ_r + α r` (eq. 18) needs no assumption on `γ''`.**
Footnote 27 assumes `γ_rr = 0` to linearize eq. (16). At a steady state the derivative of
eq. (16) with respect to the yield is `α γ / γ_r + α r` whatever `γ''` is, because the
term it multiplies is zero there. -/
theorem hasDerivAt_rateChange_r {α y m r γr γrr : ℝ} {γ : ℝ → ℝ}
    (hγ : HasDerivAt γ γr r) (hγ' : HasDerivAt (deriv γ) γrr r) (hγr : γr ≠ 0)
    (hm : m ≠ 0) (hss : γ r * m * r = y) :
    HasDerivAt (fun r' ↦ rateChange α γ r' y m) (α * γ r / γr + α * r) r := by
  have hfun : (fun r' ↦ rateChange α γ r' y m) =
      fun r' ↦ α * (γ r' * m * r' - y) / (m * deriv γ r') := by
    funext r'
    unfold rateChange
    rcases eq_or_ne (deriv γ r') 0 with h0 | h0
    · simp [h0]
    · field_simp
  rw [hfun]
  have hN : HasDerivAt (fun r' ↦ α * (γ r' * m * r' - y))
      (α * (γr * m * r + γ r * m)) r := by
    have := ((hγ.mul_const m).mul (hasDerivAt_id r)).sub_const y
    convert this.const_mul α using 1
    · simp
    · rw [mul_one]; rfl
  have hD : HasDerivAt (fun r' ↦ m * deriv γ r') (m * γrr) r := hγ'.const_mul m
  have hDr : deriv γ r = γr := hγ.deriv
  have hD0 : m * deriv γ r ≠ 0 := by rw [hDr]; exact mul_ne_zero hm hγr
  convert hN.div hD hD0 using 1
  rw [hDr, hss]
  field_simp
  ring

/-- **The Islamic system is stable** with fixed prices (p. 14), given Khan's signs. -/
theorem islamicRoot_neg {fr fy γ γr m r : ℝ} (hfr : fr < 0) (hfy : fy < 0) (hγ : 0 < γ)
    (hγr : 0 < γr) (hm : 0 < m) (hr : 0 < r) : islamicRoot fr fy γ γr m r < 0 := by
  unfold islamicRoot lmSlope
  have : 0 < 1 / (m * (γ + γr * r)) := by positivity
  nlinarith

/-- **The traditional system is a saddle exactly when the Islamic system is stable**
(fixed prices). Khan shows that the first is a saddle (eq. 18) and that the second is
stable (p. 14) as separate facts; they are the same condition. -/
theorem tradMatrix_isSaddle_iff {α γ γr m r fr fy : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hγr : 0 < γr) (hm : 0 < m) (hr : 0 < r) :
    IsSaddle (tradMatrix α γ γr m r fr fy) ↔ islamicRoot fr fy γ γr m r < 0 := by
  unfold IsSaddle
  rw [det_tradMatrix hγr.ne' hm.ne' (by positivity)]
  have := mul_pos hα (linkFactor_pos hγ hγr hr)
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

/-- When the Islamic system is unstable, so is the traditional one: both its roots have
positive sum and positive product. -/
theorem tradMatrix_unstable_of_islamicRoot_pos {α γ γr m r fr fy : ℝ} (hα : 0 < α)
    (hγ : 0 < γ) (hγr : 0 < γr) (hm : 0 < m) (hr : 0 < r) (hfr : fr < 0)
    (h : 0 < islamicRoot fr fy γ γr m r) :
    0 < (tradMatrix α γ γr m r fr fy).det ∧ 0 < (tradMatrix α γ γr m r fr fy).trace := by
  rw [det_tradMatrix hγr.ne' hm.ne' (by positivity), trace_tradMatrix]
  have ha := linkFactor_pos hγ hγr hr
  have hfy : 0 < fy := by
    unfold islamicRoot lmSlope at h
    have : 0 < 1 / (m * (γ + γr * r)) := by positivity
    nlinarith
  exact ⟨by positivity, by positivity⟩

/-- **The Islamic system adjusts faster** with fixed prices (p. 23). The traditional
system's stable root lies strictly between the Islamic root and zero, for every speed of
liability management `α`. Khan argues this only from the size of the initial excess
demand. -/
theorem islamic_faster_fixed {α γ γr m r fr fy : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hγr : 0 < γr) (hm : 0 < m) (hr : 0 < r) (hfr : fr < 0)
    (hstable : islamicRoot fr fy γ γr m r < 0) :
    islamicRoot fr fy γ γr m r < stableRoot (tradMatrix α γ γr m r fr fy) ∧
      stableRoot (tradMatrix α γ γr m r fr fy) < 0 := by
  have hs := (tradMatrix_isSaddle_iff hα hγ hγr hm hr).2 hstable
  refine ⟨lt_stableRoot_of_charPoly_pos _ hs hstable ?_, (stableRoot_neg_of_saddle _ hs).1⟩
  unfold charPoly
  rw [det_tradMatrix hγr.ne' hm.ne' (by positivity), trace_tradMatrix]
  have hslope : 0 < lmSlope γ γr m r := by unfold lmSlope; positivity
  have key : islamicRoot fr fy γ γr m r - fy = fr * lmSlope γ γr m r := by
    unfold islamicRoot; ring
  have : 0 < islamicRoot fr fy γ γr m r * (fr * lmSlope γ γr m r) :=
    mul_pos_of_neg_of_neg hstable (mul_neg_of_neg_of_pos hfr hslope)
  nlinarith

/-! ## Part 6: flexible prices -/

/-- **The Islamic system is stable** with flexible prices (p. 17), with no condition
beyond Khan's signs. -/
theorem islamicRootFlex_neg {fr fm γ γr m r : ℝ} (hfr : fr < 0) (hfm : 0 < fm)
    (hγ : 0 < γ) (hγr : 0 < γr) (hm : 0 < m) (hr : 0 < r) :
    islamicRootFlex fr fm γ γr m r < 0 := by
  unfold islamicRootFlex lmSlopeFlex
  have : 0 < γ * r / (m * (γ + γr * r)) := by positivity
  have h : fr * (-(γ * r) / (m * (γ + γr * r))) = -(fr * (γ * r / (m * (γ + γr * r)))) := by
    ring
  rw [h]
  nlinarith

/-- The determinant of Khan's matrix (eq. 21) at a steady state, where `y* = γ m r`. -/
theorem det_tradMatrixFlex {α γ γr m r fr fm : ℝ} (hγr : γr ≠ 0) (hm : m ≠ 0)
    (ha : γ + γr * r ≠ 0) :
    (tradMatrixFlex α γ γr m r (γ * m * r) fr fm).det =
      α * linkFactor γ γr r * islamicRootFlex fr fm γ γr m r := by
  unfold tradMatrixFlex linkFactor islamicRootFlex lmSlopeFlex
  rw [Matrix.det_fin_two_of]
  field_simp
  ring

/-- The matrix with the dropped term restored has the same determinant. -/
theorem det_tradMatrixFlexWithMoney {α γ γr m r fr fm : ℝ} (hγr : γr ≠ 0) (hm : m ≠ 0)
    (ha : γ + γr * r ≠ 0) :
    (tradMatrixFlexWithMoney α γ γr m r fr fm).det =
      α * linkFactor γ γr r * islamicRootFlex fr fm γ γr m r := by
  unfold tradMatrixFlexWithMoney linkFactor islamicRootFlex lmSlopeFlex
  rw [Matrix.det_fin_two_of]
  have ha' : r * γr + γ ≠ 0 := by rwa [add_comm, mul_comm]
  field_simp
  linear_combination (-α * r * γ * fr) * inv_mul_cancel₀ ha'

/-- **The traditional system is a saddle with flexible prices** (eq. 21), whether or not
the term Khan drops from eq. (20) is restored. -/
theorem tradMatrixFlex_isSaddle {α γ γr m r fr fm : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hγr : 0 < γr) (hm : 0 < m) (hr : 0 < r) (hfr : fr < 0) (hfm : 0 < fm) :
    IsSaddle (tradMatrixFlex α γ γr m r (γ * m * r) fr fm) ∧
      IsSaddle (tradMatrixFlexWithMoney α γ γr m r fr fm) := by
  have hl := islamicRootFlex_neg hfr hfm hγ hγr hm hr
  have hp := mul_pos hα (linkFactor_pos hγ hγr hr)
  unfold IsSaddle
  rw [det_tradMatrixFlex hγr.ne' hm.ne' (by positivity),
    det_tradMatrixFlexWithMoney hγr.ne' hm.ne' (by positivity)]
  exact ⟨by nlinarith, by nlinarith⟩

/-- **With Khan's eq. (20), the Islamic system adjusts faster** under flexible prices
(p. 25). -/
theorem islamic_faster_flex {α γ γr m r fr fm : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hγr : 0 < γr) (hm : 0 < m) (hr : 0 < r) (hfr : fr < 0) (hfm : 0 < fm) :
    islamicRootFlex fr fm γ γr m r < stableRoot (tradMatrixFlex α γ γr m r (γ * m * r) fr fm) := by
  have hl := islamicRootFlex_neg hfr hfm hγ hγr hm hr
  have hs := (tradMatrixFlex_isSaddle hα hγ hγr hm hr hfr hfm).1
  refine lt_stableRoot_of_charPoly_pos _ hs hl ?_
  unfold charPoly
  rw [det_tradMatrixFlex hγr.ne' hm.ne' (by positivity)]
  have htr : (tradMatrixFlex α γ γr m r (γ * m * r) fr fm).trace =
      α * linkFactor γ γr r - fm := by
    unfold tradMatrixFlex linkFactor; rw [Matrix.trace_fin_two_of]; ring
  rw [htr]
  -- λ + f_m = f_r γ r / (m (γ + γ_r r)), which is negative.
  have hc : 0 < γ * r / (m * (γ + γr * r)) := by positivity
  have key : islamicRootFlex fr fm γ γr m r + fm = fr * (γ * r / (m * (γ + γr * r))) := by
    unfold islamicRootFlex lmSlopeFlex; ring
  have : 0 < islamicRootFlex fr fm γ γr m r * (fr * (γ * r / (m * (γ + γr * r)))) :=
    mul_pos_of_neg_of_neg hl (mul_neg_of_neg_of_pos hfr hc)
  nlinarith

/-- **With the dropped term restored, the traditional system adjusts faster** under
flexible prices: its stable root lies below the Islamic root, for every `α`. This
reverses Khan's conclusion on p. 25. -/
theorem traditional_faster_flex_withMoney {α γ γr m r fr fm : ℝ} (hα : 0 < α)
    (hγ : 0 < γ) (hγr : 0 < γr) (hm : 0 < m) (hr : 0 < r) (hfr : fr < 0) (hfm : 0 < fm) :
    stableRoot (tradMatrixFlexWithMoney α γ γr m r fr fm) < islamicRootFlex fr fm γ γr m r := by
  have hl := islamicRootFlex_neg hfr hfm hγ hγr hm hr
  have hs := (tradMatrixFlex_isSaddle hα hγ hγr hm hr hfr hfm).2
  refine stableRoot_lt_of_charPoly_neg _ hs ?_
  unfold charPoly
  rw [det_tradMatrixFlexWithMoney hγr.ne' hm.ne' (by positivity)]
  have htr : (tradMatrixFlexWithMoney α γ γr m r fr fm).trace =
      α * linkFactor γ γr r - fm + γ * fr / (γr * m) := by
    unfold tradMatrixFlexWithMoney linkFactor; rw [Matrix.trace_fin_two_of]; ring
  rw [htr]
  -- λ + f_m - γ f_r / (γ_r m) = -f_r γ² / (m γ_r (γ + γ_r r)), which is positive.
  have key : islamicRootFlex fr fm γ γr m r + fm - γ * fr / (γr * m) =
      -(fr * (γ ^ 2 / (m * γr * (γ + γr * r)))) := by
    unfold islamicRootFlex lmSlopeFlex
    field_simp
    ring
  have hc : 0 < γ ^ 2 / (m * γr * (γ + γr * r)) := by positivity
  have : islamicRootFlex fr fm γ γr m r * (-(fr * (γ ^ 2 / (m * γr * (γ + γr * r))))) < 0 :=
    mul_neg_of_neg_of_pos hl (by nlinarith)
  nlinarith

/-! ## Part 7: footnote 26's rule

Khan offers a second liability-management rule (p. 22 n. 26), `ṙ = α [(S̄/P) r - y]`, and
says it "yields the same qualitative results". It does for the saddle. For the speed of
adjustment it does not: which system is faster depends on `α`, in both price regimes, with
the same threshold `α* = -λ / (m γ_r r)`. -/

/-- In a saddle, a negative number lies below the stable root exactly when the
characteristic polynomial is positive there. -/
theorem lt_stableRoot_iff (K : Matrix (Fin 2) (Fin 2) ℝ) (h : IsSaddle K) {x : ℝ}
    (hx : x < 0) : x < stableRoot K ↔ 0 < charPoly K x := by
  refine ⟨fun hlt ↦ ?_, lt_stableRoot_of_charPoly_pos K h hx⟩
  rw [charPoly_eq_of_saddle K h]
  obtain ⟨-, hpos⟩ := stableRoot_neg_of_saddle K h
  nlinarith

/-- Fixed prices, footnote 26's rule: `ṙ = α (c r - y)` with `c = S̄ / P` fixed. At the
steady state `c = y / r = γ m`. Rows and columns are ordered `r`, `y`. -/
def tradMatrixFn26 (α γ m fr fy : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![α * γ * m, -α;
     fr, fy]

/-- Flexible prices, footnote 26's rule: `ṙ = α (k m r - y*)` with `k = S̄ / M` fixed,
since `S̄ / P = k m`. Rows and columns are ordered `m`, `r`.

This rule's steady state keeps the guarantee and so, by `guarantee_pins_yield`, does not
clear the money market once the yield moves. The matrix is taken at the old steady state,
where `k = γ`. It describes the response to a small fall in income. -/
def tradMatrixFlexFn26 (α γ m r fr fm : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-fm, -fr;
     α * γ * r, α * γ * m]

/-- The speed of liability management at which the two systems adjust equally fast,
`α* = -λ / (m γ_r r)`, where `λ` is the Islamic root. -/
noncomputable def speedThreshold (lam γr m r : ℝ) : ℝ := -lam / (m * γr * r)

/-- Footnote 26's rule, fixed prices: **the traditional system is a saddle** whenever the
Islamic system is stable, as Khan says. -/
theorem tradMatrixFn26_isSaddle {α γ γr m r fr fy : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hγr : 0 < γr) (hm : 0 < m) (hr : 0 < r) (hfr : fr < 0)
    (hstable : islamicRoot fr fy γ γr m r < 0) : IsSaddle (tradMatrixFn26 α γ m fr fy) := by
  unfold IsSaddle tradMatrixFn26
  rw [Matrix.det_fin_two_of]
  unfold islamicRoot lmSlope at hstable
  -- `γ m f_y + f_r < 0` because `1 / (γ m)` exceeds the slope of the money-market curve.
  have hk : 0 < m * (γ + γr * r) := by positivity
  have h1 : fy * (m * (γ + γr * r)) + fr < 0 := by
    have := mul_neg_of_neg_of_pos hstable hk
    field_simp at this
    linarith
  have h2 : γ * m * fy + fr < 0 := by
    rcases le_or_gt 0 fy with hfy | hfy
    · nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hfy hm.le) hγr.le) hr.le]
    · nlinarith [mul_pos hγ hm]
  nlinarith

/-- Footnote 26's rule, fixed prices: **the Islamic system adjusts faster exactly when
liability management is slower than `α*`.** -/
theorem islamic_faster_fn26_iff {α γ γr m r fr fy : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hγr : 0 < γr) (hm : 0 < m) (hr : 0 < r) (hfr : fr < 0)
    (hstable : islamicRoot fr fy γ γr m r < 0) :
    islamicRoot fr fy γ γr m r < stableRoot (tradMatrixFn26 α γ m fr fy) ↔
      α < speedThreshold (islamicRoot fr fy γ γr m r) γr m r := by
  have hs := tradMatrixFn26_isSaddle hα hγ hγr hm hr hfr hstable
  rw [lt_stableRoot_iff _ hs hstable]
  have hslope : 0 < lmSlope γ γr m r := by unfold lmSlope; positivity
  have hq : 0 < m * γr * r := by positivity
  -- The characteristic polynomial at the Islamic root is `f_r · slope · (λ + α m γ_r r)`.
  have key : charPoly (tradMatrixFn26 α γ m fr fy) (islamicRoot fr fy γ γr m r) =
      fr * lmSlope γ γr m r * (islamicRoot fr fy γ γr m r + α * (m * γr * r)) := by
    unfold charPoly tradMatrixFn26
    rw [Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
    unfold islamicRoot lmSlope
    have : m * (γ + γr * r) ≠ 0 := by positivity
    field_simp
    ring
  rw [key, speedThreshold, lt_div_iff₀ hq]
  have hneg : fr * lmSlope γ γr m r < 0 := mul_neg_of_neg_of_pos hfr hslope
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

/-- Footnote 26's rule, flexible prices: **the traditional system is a saddle**. -/
theorem tradMatrixFlexFn26_isSaddle {α γ m r fr fm : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hm : 0 < m) (hr : 0 < r) (hfr : fr < 0) (hfm : 0 < fm) :
    IsSaddle (tradMatrixFlexFn26 α γ m r fr fm) := by
  unfold IsSaddle tradMatrixFlexFn26
  rw [Matrix.det_fin_two_of]
  have : 0 < α * γ := mul_pos hα hγ
  nlinarith [mul_pos this hm, mul_pos this hr]

/-- Footnote 26's rule, flexible prices: **the Islamic system adjusts faster exactly when
liability management is slower than `α*`**, the same threshold as with fixed prices. -/
theorem islamic_faster_flexFn26_iff {α γ γr m r fr fm : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hγr : 0 < γr) (hm : 0 < m) (hr : 0 < r) (hfr : fr < 0) (hfm : 0 < fm) :
    islamicRootFlex fr fm γ γr m r < stableRoot (tradMatrixFlexFn26 α γ m r fr fm) ↔
      α < speedThreshold (islamicRootFlex fr fm γ γr m r) γr m r := by
  have hl := islamicRootFlex_neg hfr hfm hγ hγr hm hr
  have hs := tradMatrixFlexFn26_isSaddle hα hγ hm hr hfr hfm
  rw [lt_stableRoot_iff _ hs hl]
  have hc : 0 < γ * r / (m * (γ + γr * r)) := by positivity
  have hq : 0 < m * γr * r := by positivity
  have key : charPoly (tradMatrixFlexFn26 α γ m r fr fm) (islamicRootFlex fr fm γ γr m r) =
      fr * (γ * r / (m * (γ + γr * r))) *
        (islamicRootFlex fr fm γ γr m r + α * (m * γr * r)) := by
    unfold charPoly tradMatrixFlexFn26
    rw [Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
    unfold islamicRootFlex lmSlopeFlex
    have : m * (γ + γr * r) ≠ 0 := by positivity
    field_simp
    ring
  rw [key, speedThreshold, lt_div_iff₀ hq]
  have hneg : fr * (γ * r / (m * (γ + γr * r))) < 0 := mul_neg_of_neg_of_pos hfr hc
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

/-! ## Part 8: the deposit guarantee in the long run -/

/-- **With flexible prices, the guarantee pins the yield** (against eq. 9 holding at the
new steady state of Figure 4). If nominal money `M` and guaranteed deposits `S̄` are
fixed, any two steady states at which the money market clears and the guarantee holds
have the same yield. Figure 4's new steady state has a different yield, so the guarantee
cannot hold there. -/
theorem guarantee_pins_yield {g : ℝ → ℝ} (hg : StrictAnti g) {M Sbar r₁ y₁ P₁ r₂ y₂ P₂ : ℝ}
    (hS : Sbar ≠ 0) (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0)
    (h₁ : MoneyMarketClears g r₁ y₁ (M / P₁)) (hG₁ : GuaranteeHolds Sbar P₁ y₁ r₁)
    (h₂ : MoneyMarketClears g r₂ y₂ (M / P₂)) (hG₂ : GuaranteeHolds Sbar P₂ y₂ r₂) :
    r₁ = r₂ := by
  unfold MoneyMarketClears GuaranteeHolds at *
  rw [← hG₁] at h₁
  rw [← hG₂] at h₂
  have e₁ : g r₁ = M / Sbar := by field_simp at h₁ ⊢; linarith
  have e₂ : g r₂ = M / Sbar := by field_simp at h₂ ⊢; linarith
  exact hg.injective (e₁.trans e₂.symm)

/-- **After the shock, the traditional banks' assets exceed their guaranteed deposits**
when the new yield is higher, as in Figure 4. The guarantee held at the old steady state;
at the new one the price rise has cut the real value of deposits by more than the fall in
income has cut the value of the banks' assets. -/
theorem assets_exceed_deposits {g : ℝ → ℝ} (hg : StrictAnti g)
    {M Sbar r₀ y₀ P₀ r y P : ℝ} (hM : 0 < M) (hS : 0 < Sbar) (hP₀ : 0 < P₀) (hP : 0 < P)
    (h₀ : MoneyMarketClears g r₀ y₀ (M / P₀)) (hG₀ : GuaranteeHolds Sbar P₀ y₀ r₀)
    (h : MoneyMarketClears g r y (M / P)) (hgpos : 0 < g r) (hrr : r₀ < r) :
    Sbar / P < shareValue y r := by
  unfold MoneyMarketClears GuaranteeHolds at *
  rw [← hG₀] at h₀
  have e₀ : g r₀ = M / Sbar := by field_simp at h₀ ⊢; linarith
  have hlt : g r < M / Sbar := e₀ ▸ hg hrr
  -- `y / r = (M / P) / g r`, and `g r < M / S̄` makes this exceed `S̄ / P`.
  have hv : shareValue y r = M / P / g r := by
    rw [h]; field_simp
  rw [hv, lt_div_iff₀ hgpos]
  calc Sbar / P * g r < Sbar / P * (M / Sbar) := by gcongr
    _ = M / P := by field_simp

end Khan1986
