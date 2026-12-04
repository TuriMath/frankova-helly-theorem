import Mathlib

/-!
# Fraňková–Helly selection theorem: statement B (Gauss, blind to A)

Source: Wikipedia, "Fraňková–Helly selection theorem" (read 2026-12-04);
original D. Fraňková, *Regulated functions*, Math. Bohem. 116 (1991), Thm 2.14.

Everything is phrased elementarily (ε–δ, explicit partitions, explicit subsequence
index), so it differs in form from a filter / `eVariationOn` / `WeakSpace` phrasing.
Functions are `ℝ → X`; only their values on `[0, T]` are ever looked at.

## Source ↦ Lean, one line each
* "X a separable Hilbert space" ↦ `X : Type`, `[NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [TopologicalSpace.SeparableSpace X]` (real Hilbert space, per issue notes).
* "[0, T]" ↦ `T : ℝ`, `0 < T`, points `t` with `0 ≤ t ∧ t ≤ T`.
* "Reg([0, T]; X)" ↦ `Regulated T f`: a right limit (in norm) at every `t ∈ [0, T)` and a
  left limit at every `t ∈ (0, T]`, written ε–δ with the test points kept inside `[0, T]`.
* "(fn)n∈N a sequence in Reg" ↦ `f : ℕ → ℝ → X`, `∀ n, Regulated T (f n)`.
* "for every ε > 0 there exists Lε > 0" ↦ `∀ ε > 0, ∃ L > 0, ∀ n, ∃ u, …` (L independent of n,
  u depends on n and ε).
* "‖fn − un‖∞ < ε" ↦ `∃ δ < ε, ∀ t ∈ [0, T], ‖f n t - u t‖ ≤ δ` (the sup over [0, T] is < ε).
* "|un(0)| + Var(un) ≤ Lε", Var = sup over partitions `0 = t0 < ⋯ < tm = T` of
  `Σ_{j=1}^m |u(tj) − u(tj−1)|` ↦ `VarBound T u L`: for every `m` and every strictly increasing
  `t : Fin (m+1) → ℝ` with `t 0 = 0`, `t (last m) = T`,
  `‖u 0‖ + Σ_{j : Fin m} ‖u (t j.succ) - u (t j.castSucc)‖ ≤ L`.
  (A sup is ≤ L iff every term is; this bound also gives `Var(un) < ∞`, i.e. `un ∈ BV`.)
* "there exists a subsequence (fn(k))" ↦ `∃ φ : ℕ → ℕ, ∀ k, φ k < φ (k + 1)`.
* "and a limit function f ∈ Reg([0, T]; X)" ↦ `∃ g : ℝ → X, Regulated T g`.
* "for every t ∈ [0, T], for every continuous linear functional λ ∈ X*,
  λ(fn(k)(t)) → λ(f(t)) in ℝ" ↦ `∀ t ∈ [0, T], ∀ λ : X →L[ℝ] ℝ, ∀ ε > 0, ∃ K, ∀ k ≥ K,
  |λ (f (φ k) t) - λ (g t)| < ε`.
-/

namespace TuriMath.FrankovaHelly.B

/-- `u` is regulated on `[0, T]`: one-sided limits in norm, ε–δ, staying inside `[0, T]`. -/
def Regulated {X : Type} [NormedAddCommGroup X] (T : ℝ) (u : ℝ → X) : Prop :=
  (∀ t, 0 ≤ t → t < T → ∃ x : X, ∀ ε > 0, ∃ δ > 0, ∀ s, t < s → s < t + δ → s ≤ T →
      ‖u s - x‖ < ε) ∧
  (∀ t, 0 < t → t ≤ T → ∃ x : X, ∀ ε > 0, ∃ δ > 0, ∀ s, t - δ < s → s < t → 0 ≤ s →
      ‖u s - x‖ < ε)

/-- `‖u 0‖ + Var(u) ≤ L`, where `Var` is the sup over partitions `0 = t₀ < ⋯ < tₘ = T`. -/
def VarBound {X : Type} [NormedAddCommGroup X] (T : ℝ) (u : ℝ → X) (L : ℝ) : Prop :=
  ∀ (m : ℕ) (t : Fin (m + 1) → ℝ), t 0 = 0 → t (Fin.last m) = T → StrictMono t →
    ‖u 0‖ + ∑ j : Fin m, ‖u (t j.succ) - u (t j.castSucc)‖ ≤ L

/-- The Fraňková–Helly selection theorem. -/
def Statement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (T : ℝ), 0 < T →
  ∀ f : ℕ → ℝ → X, (∀ n, Regulated T (f n)) →
    (∀ ε > 0, ∃ L > 0, ∀ n, ∃ u : ℝ → X,
        (∃ δ < ε, ∀ t, 0 ≤ t → t ≤ T → ‖f n t - u t‖ ≤ δ) ∧ VarBound T u L) →
    ∃ φ : ℕ → ℕ, (∀ k, φ k < φ (k + 1)) ∧
      ∃ g : ℝ → X, Regulated T g ∧
        ∀ t, 0 ≤ t → t ≤ T → ∀ lam : X →L[ℝ] ℝ, ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K,
          |lam (f (φ k) t) - lam (g t)| < ε

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- A constant function is regulated. -/
theorem regulated_const {X : Type} [NormedAddCommGroup X] (T : ℝ) (c : X) :
    Regulated T (fun _ => c) := by
  refine ⟨fun t _ _ => ⟨c, fun ε hε => ⟨1, one_pos, fun s _ _ _ => by simpa using hε⟩⟩,
          fun t _ _ => ⟨c, fun ε hε => ⟨1, one_pos, fun s _ _ _ => by simpa using hε⟩⟩⟩

/-- A constant function has `‖u 0‖ + Var u = ‖c‖`. -/
theorem varBound_const {X : Type} [NormedAddCommGroup X] (T : ℝ) (c : X) :
    VarBound T (fun _ => c) ‖c‖ := by
  intro m t _ _ _; simp

/-- All hypotheses hold together, with `X = ℝ`, `T = 1` and the constant
sequence `f n ≡ 1` (take `u = f n`, `δ = 0`, `L = 1`). -/
example : ∃ (T : ℝ) (f : ℕ → ℝ → ℝ), 0 < T ∧ (∀ n, Regulated T (f n)) ∧
    (∀ ε > 0, ∃ L > 0, ∀ n, ∃ u : ℝ → ℝ,
        (∃ δ < ε, ∀ t, 0 ≤ t → t ≤ T → ‖f n t - u t‖ ≤ δ) ∧ VarBound T u L) := by
  refine ⟨1, fun _ _ => 1, one_pos, fun _ => regulated_const 1 1, fun ε hε => ⟨1, one_pos,
    fun _ => ⟨fun _ => 1, ⟨0, hε, fun t _ _ => by simp⟩, by simpa using varBound_const 1 (1 : ℝ)⟩⟩⟩

/-- ℝ is an instance of the setting: a separable real Hilbert space. -/
example : TopologicalSpace.SeparableSpace ℝ ∧ CompleteSpace ℝ := ⟨inferInstance, inferInstance⟩

/-! ## Concrete checks -/

/-- The jump function `u t = 0` for `t < 1/2`, `1` otherwise, on `[0, 1]`, with partition
`0 < 1/2 < 1` (m = 2): `|u 0| + |u(1/2) − u 0| + |u 1 − u(1/2)| = 0 + 1 + 0 = 1`. -/
example :
    let u : ℝ → ℝ := fun s => if s < 1/2 then 0 else 1
    let t : Fin 3 → ℝ := ![0, 1/2, 1]
    ‖u 0‖ + ∑ j : Fin 2, ‖u (t j.succ) - u (t j.castSucc)‖ = 1 := by
  simp [Fin.sum_univ_two]
  norm_num

/-- The sup-norm hypothesis is strict: `f ≡ 1`, `u ≡ 0` are at distance exactly 1, so the
condition fails for ε = 1 but holds for ε = 2 (δ = 1). -/
example : ¬ ∃ δ < (1 : ℝ), ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖(1 : ℝ) - 0‖ ≤ δ := by
  rintro ⟨δ, hδ, h⟩; have := h 0 le_rfl zero_le_one; norm_num at this; linarith

example : ∃ δ < (2 : ℝ), ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖(1 : ℝ) - 0‖ ≤ δ :=
  ⟨1, by norm_num, fun _ _ _ => by norm_num⟩

/-- A function that is unbounded near 0 from the right, `u t = 1/t` (with `u 0 = 0`), is not
regulated on `[0, 1]`: there is no right limit at 0. -/
example : ¬ Regulated (1 : ℝ) (fun s : ℝ => s⁻¹) := by
  rintro ⟨hr, -⟩
  obtain ⟨x, hx⟩ := hr 0 le_rfl one_pos
  obtain ⟨δ, hδ, h⟩ := hx 1 one_pos
  -- pick s = min (δ/2) (1/(|x|+2)) > 0, then 1/s ≥ |x| + 2, so |1/s - x| ≥ 2
  set s : ℝ := min (δ / 2) (1 / (|x| + 2)) with hs
  have hpos : 0 < |x| + 2 := by positivity
  have hs0 : 0 < s := lt_min (by linarith) (by positivity)
  have hsδ : s < 0 + δ := by have := min_le_left (δ / 2) (1 / (|x| + 2)); linarith
  have hs1 : s ≤ 1 := by
    have := min_le_right (δ / 2) (1 / (|x| + 2))
    have : 1 / (|x| + 2) ≤ 1 := by rw [div_le_one hpos]; linarith [abs_nonneg x]
    linarith
  have key := h s hs0 hsδ hs1
  have hinv : |x| + 2 ≤ s⁻¹ := by
    have h2 : s ≤ 1 / (|x| + 2) := min_le_right _ _
    rw [le_inv_comm₀ hpos hs0]; simpa [one_div] using h2
  rw [Real.norm_eq_abs] at key
  have := abs_sub_abs_le_abs_sub s⁻¹ x
  rw [abs_of_pos (inv_pos.mpr hs0)] at this
  linarith

end TuriMath.FrankovaHelly.B
