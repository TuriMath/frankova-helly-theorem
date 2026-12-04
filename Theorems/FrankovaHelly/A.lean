import Mathlib

/-!
# Fraňková–Helly selection theorem — statement A (Noether)

Source: Wikipedia, "Fraňková–Helly selection theorem" (read 2026-12-04);
D. Fraňková, "Regulated functions", Math. Bohem. 116 (1991), Theorem 2.14.

Modelling choices:
* Functions `[0, T] → X` are modelled as `ℝ → X`. Every notion below (regulated, sup norm,
  variation, value at `0`, pointwise weak limit) reads only the values on `Set.Icc 0 T`;
  one-sided limits at `t` use `𝓝[>] t` / `𝓝[<] t`, which are eventually inside `[0, T]`
  when `t < T` / `0 < t`. So values outside `[0, T]` are irrelevant.
* `X : Type` (universe 0). Every separable Hilbert space is isometric to one in `Type`
  (ℝⁿ or ℓ²), so this loses nothing mathematically.
* Norms, sup norm and variation are taken in `ℝ≥0∞`, so "finite variation" is `Var u < ⊤` and
  the sup norm needs no boundedness side condition. `‖fₙ − uₙ‖∞ < ε` is kept strict, on the
  supremum (not pointwise), exactly as quoted.
* `Var` is the partition supremum of the source, written out literally (not Mathlib's
  `eVariationOn`), over `m ∈ ℕ` and strictly increasing `t₀ = 0 < … < tₘ = T`.
-/

open Filter Topology
open scoped ENNReal NNReal

namespace TuriMath.FrankovaHelly.A

/-- Var(u) on `[0, T]`: the supremum over partitions `0 = t₀ < t₁ < ⋯ < tₘ = T` (`m ∈ ℕ`)
of `∑_{j=1}^{m} |u(tⱼ) − u(tⱼ₋₁)|`, valued in `ℝ≥0∞`. -/
noncomputable def Var {X : Type} [NormedAddCommGroup X] (T : ℝ) (u : ℝ → X) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (t : Fin (m + 1) → ℝ) (_ : t 0 = 0 ∧ t (Fin.last m) = T ∧ StrictMono t),
    ∑ j : Fin m, (‖u (t j.succ) - u (t j.castSucc)‖₊ : ℝ≥0∞)

/-- `‖f − u‖∞` on `[0, T]`: the supremum over `t ∈ [0, T]` of `|f(t) − u(t)|`, in `ℝ≥0∞`. -/
noncomputable def supDist {X : Type} [NormedAddCommGroup X] (T : ℝ) (f u : ℝ → X) : ℝ≥0∞ :=
  ⨆ t ∈ Set.Icc (0 : ℝ) T, (‖f t - u t‖₊ : ℝ≥0∞)

/-- `f ∈ Reg([0, T]; X)`: a right limit (in norm) at every `t ∈ [0, T)` and a left limit at
every `t ∈ (0, T]`. -/
def IsRegulated {X : Type} [NormedAddCommGroup X] (T : ℝ) (f : ℝ → X) : Prop :=
  (∀ t ∈ Set.Ico (0 : ℝ) T, ∃ l : X, Tendsto f (𝓝[>] t) (𝓝 l)) ∧
  (∀ t ∈ Set.Ioc (0 : ℝ) T, ∃ l : X, Tendsto f (𝓝[<] t) (𝓝 l))

/-- **Fraňková–Helly selection theorem.**

Source quote ↦ Lean, line by line:
* "X be a separable Hilbert space" ↦ `X : Type`, `NormedAddCommGroup X`,
  `InnerProductSpace ℝ X`, `CompleteSpace X`, `TopologicalSpace.SeparableSpace X`
  (real scalars, per the issue notes).
* "[0, T]" ↦ `T : ℝ`, `0 < T` (issue notes: T > 0).
* "(fn)n∈N be a sequence in Reg([0, T]; X)" ↦ `f : ℕ → ℝ → X`, `∀ n, IsRegulated T (f n)`.
* "for every ε > 0, there exists some Lε > 0" ↦ `∀ ε > 0, ∃ L > 0` (L chosen before n).
* "each fn may be approximated by a un ∈ BV([0, T]; X)" ↦ `∀ n, ∃ u : ℝ → X, Var T u < ⊤ ∧ …`
  (BV = finite total variation; u depends on n and ε).
* "‖fn − un‖∞ < ε" ↦ `supDist T (f n) u < ENNReal.ofReal ε`.
* "|un(0)| + Var(un) ≤ Lε" ↦ `‖u 0‖₊ + Var T u ≤ ENNReal.ofReal L`.
* "Var(u) … sup_Π Σ_{j=1}^{m} |u(tj) − u(tj−1)| over all partitions Π" ↦ `Var` above.
* "there exists a subsequence (fn(k))" ↦ `∃ φ : ℕ → ℕ, StrictMono φ`.
* "and a limit function f ∈ Reg([0, T]; X)" ↦ `∃ g : ℝ → X, IsRegulated T g`.
* "fn(k)(t) converges weakly in X to f(t) for every t ∈ [0, T]", i.e.
  "for every continuous linear functional λ ∈ X*, λ(fn(k)(t)) → λ(f(t)) in R as k → ∞" ↦
  `∀ t ∈ Set.Icc 0 T, ∀ λ : StrongDual ℝ X, Tendsto (fun k ↦ λ (f (φ k) t)) atTop (𝓝 (λ (g t)))`.
-/
def Statement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (T : ℝ), 0 < T →
    ∀ f : ℕ → ℝ → X, (∀ n, IsRegulated T (f n)) →
    (∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, ∃ u : ℝ → X,
        Var T u < ⊤ ∧ supDist T (f n) u < ENNReal.ofReal ε ∧
        (‖u 0‖₊ : ℝ≥0∞) + Var T u ≤ ENNReal.ofReal L) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → X, IsRegulated T g ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ℓ : StrongDual ℝ X,
        Tendsto (fun k ↦ ℓ (f (φ k) t)) atTop (𝓝 (ℓ (g t)))

/-! ## Sanity section

The hypotheses can all hold at once: `X = ℝ`, `T = 1`, every `fₙ = 0`, and for every `ε`
take `L = 1`, `uₙ = 0`. -/

lemma var_const {X : Type} [NormedAddCommGroup X] (T : ℝ) (c : X) :
    Var T (fun _ ↦ c) = 0 := by
  simp [Var]

example : ∃ (T : ℝ) (f : ℕ → ℝ → ℝ), 0 < T ∧ (∀ n, IsRegulated T (f n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, ∃ u : ℝ → ℝ,
        Var T u < ⊤ ∧ supDist T (f n) u < ENNReal.ofReal ε ∧
        (‖u 0‖₊ : ℝ≥0∞) + Var T u ≤ ENNReal.ofReal L) := by
  refine ⟨1, fun _ _ ↦ 0, one_pos, fun _ ↦ ⟨fun _ _ ↦ ⟨0, tendsto_const_nhds⟩,
    fun _ _ ↦ ⟨0, tendsto_const_nhds⟩⟩, fun ε hε ↦ ⟨1, one_pos, fun _ ↦ ⟨fun _ ↦ 0, ?_⟩⟩⟩
  have h0 : Var 1 (fun _ : ℝ ↦ (0 : ℝ)) = 0 := var_const 1 0
  refine ⟨by simp [h0], ?_, by simp [h0]⟩
  simpa [supDist] using hε

/-- `Var` is not vacuous: the partition `{0 < 1}` is counted, so `Var 1 id ≥ 1`. -/
example : (1 : ℝ≥0∞) ≤ Var 1 (fun t : ℝ ↦ t) := by
  have hmono : StrictMono (![0, 1] : Fin 2 → ℝ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  refine le_trans ?_ (le_iSup_of_le 1 (le_iSup_of_le ![0, 1]
    (le_iSup_of_le ⟨by simp, by simp, hmono⟩ le_rfl)))
  simp

end TuriMath.FrankovaHelly.A
