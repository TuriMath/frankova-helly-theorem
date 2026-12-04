import Mathlib
import Theorems.FrankovaHelly.A
import Theorems.FrankovaHelly.B

/-!
# Fraňková–Helly: A ↔ B (Euler)

The equivalence is proved by matching the two phrasings piece by piece (regulated, sup-norm,
variation bound, subsequence, weak convergence) and transporting hypotheses and conclusions
across the dictionary; neither statement is proved on its own.
-/

open Filter Topology
open scoped ENNReal NNReal

namespace TuriMath.FrankovaHelly

lemma reg_iff {X : Type} [NormedAddCommGroup X] (T : ℝ) (f : ℝ → X) :
    A.IsRegulated T f ↔ B.Regulated T f := by
  have right : ∀ t, t < T → ∀ l : X, Tendsto f (𝓝[>] t) (𝓝 l) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ s, t < s → s < t + δ → s ≤ T → ‖f s - l‖ < ε := by
    intro t ht l
    rw [Metric.tendsto_nhdsWithin_nhds]
    constructor
    · intro h ε hε
      obtain ⟨δ, hδ, h⟩ := h ε hε
      refine ⟨δ, hδ, fun s h1 h2 _ => ?_⟩
      have := h (show s ∈ Set.Ioi t from h1) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
      simpa [dist_eq_norm] using this
    · intro h ε hε
      obtain ⟨δ, hδ, h⟩ := h ε hε
      refine ⟨min δ (T - t), lt_min hδ (by linarith), fun s hs hd => ?_⟩
      have h1 : t < s := hs
      rw [Real.dist_eq, abs_of_pos (by linarith)] at hd
      have := h s h1 (by linarith [min_le_left δ (T - t)]) (by linarith [min_le_right δ (T - t)])
      simpa [dist_eq_norm] using this
  have left : ∀ t, 0 < t → ∀ l : X, Tendsto f (𝓝[<] t) (𝓝 l) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ s, t - δ < s → s < t → 0 ≤ s → ‖f s - l‖ < ε := by
    intro t ht l
    rw [Metric.tendsto_nhdsWithin_nhds]
    constructor
    · intro h ε hε
      obtain ⟨δ, hδ, h⟩ := h ε hε
      refine ⟨δ, hδ, fun s h1 h2 _ => ?_⟩
      have := h (show s ∈ Set.Iio t from h2) (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
      simpa [dist_eq_norm] using this
    · intro h ε hε
      obtain ⟨δ, hδ, h⟩ := h ε hε
      refine ⟨min δ t, lt_min hδ ht, fun s hs hd => ?_⟩
      have h2 : s < t := hs
      rw [Real.dist_eq, abs_of_neg (by linarith)] at hd
      have := h s (by linarith [min_le_left δ t]) h2 (by linarith [min_le_right δ t])
      simpa [dist_eq_norm] using this
  constructor
  · rintro ⟨hr, hl⟩
    refine ⟨fun t h0 hT => ?_, fun t h0 hT => ?_⟩
    · obtain ⟨l, hl⟩ := hr t ⟨h0, hT⟩
      exact ⟨l, (right t hT l).1 hl⟩
    · obtain ⟨l, hl'⟩ := hl t ⟨h0, hT⟩
      exact ⟨l, (left t h0 l).1 hl'⟩
  · rintro ⟨hr, hl⟩
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨l, h⟩ := hr t ht.1 ht.2
      exact ⟨l, (right t ht.2 l).2 h⟩
    · obtain ⟨l, h⟩ := hl t ht.1 ht.2
      exact ⟨l, (left t ht.1 l).2 h⟩

lemma sup_iff {X : Type} [NormedAddCommGroup X] (T : ℝ) (f u : ℝ → X) {ε : ℝ} (hε : 0 < ε) :
    A.supDist T f u < ENNReal.ofReal ε ↔
      ∃ δ < ε, ∀ t, 0 ≤ t → t ≤ T → ‖f t - u t‖ ≤ δ := by
  constructor
  · intro h
    refine ⟨(A.supDist T f u).toReal, ?_, fun t h0 hT => ?_⟩
    · exact (ENNReal.toReal_lt_of_lt_ofReal h)
    · have hle : (‖f t - u t‖₊ : ℝ≥0∞) ≤ A.supDist T f u :=
        le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0:ℝ) T) => (‖f t - u t‖₊ : ℝ≥0∞)) t ⟨h0, hT⟩
      have := ENNReal.toReal_mono h.ne_top hle
      simpa using this
  · rintro ⟨δ, hδ, h⟩
    refine lt_of_le_of_lt (iSup₂_le fun t ht => ?_) (ENNReal.ofReal_lt_ofReal_iff hε |>.2 hδ)
    have := h t ht.1 ht.2
    show ‖f t - u t‖ₑ ≤ _
    simpa using ENNReal.ofReal_le_ofReal this

lemma var_iff {X : Type} [NormedAddCommGroup X] (T : ℝ) (hT : 0 < T) (u : ℝ → X) {L : ℝ}
    (hL : 0 < L) :
    (A.Var T u < ⊤ ∧ (‖u 0‖₊ : ℝ≥0∞) + A.Var T u ≤ ENNReal.ofReal L) ↔ B.VarBound T u L := by
  constructor
  · rintro ⟨_, h⟩ m t h0 hl hm
    have hs : (∑ j : Fin m, (‖u (t j.succ) - u (t j.castSucc)‖₊ : ℝ≥0∞)) ≤ A.Var T u :=
      le_iSup_of_le m (le_iSup_of_le t (le_iSup_of_le ⟨h0, hl, hm⟩ le_rfl))
    have h2 : (‖u 0‖₊ : ℝ≥0∞) + ∑ j : Fin m, (‖u (t j.succ) - u (t j.castSucc)‖₊ : ℝ≥0∞)
        ≤ ENNReal.ofReal L := (by gcongr : (‖u 0‖₊ : ℝ≥0∞) + _ ≤ (‖u 0‖₊ : ℝ≥0∞) + A.Var T u).trans h
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_ofReal hL.le, ENNReal.toReal_add (by simp)
      (ENNReal.sum_ne_top.2 fun _ _ => by simp), ENNReal.toReal_sum (fun _ _ => by simp)] at h3
    simpa using h3
  · intro h
    have h0 : ‖u 0‖ ≤ L := by
      have hmono : StrictMono (![0, T] : Fin 2 → ℝ) := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      have := h 1 ![0, T] (by simp) (by simp) hmono
      simp at this
      exact le_trans (by linarith [norm_nonneg (u T - u 0)]) this
    have hv : A.Var T u ≤ ENNReal.ofReal (L - ‖u 0‖) := by
      refine iSup_le fun m => iSup_le fun t => iSup_le fun ht => ?_
      have := h m t ht.1 ht.2.1 ht.2.2
      have h5 : ∑ j : Fin m, ‖u (t j.succ) - u (t j.castSucc)‖ ≤ L - ‖u 0‖ := by linarith
      calc (∑ j : Fin m, (‖u (t j.succ) - u (t j.castSucc)‖₊ : ℝ≥0∞))
          = ENNReal.ofReal (∑ j : Fin m, ‖u (t j.succ) - u (t j.castSucc)‖) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
            simp only [ofReal_norm]; rfl
        _ ≤ _ := ENNReal.ofReal_le_ofReal h5
    refine ⟨hv.trans_lt ENNReal.ofReal_lt_top, ?_⟩
    calc (‖u 0‖₊ : ℝ≥0∞) + A.Var T u ≤ ENNReal.ofReal ‖u 0‖ + ENNReal.ofReal (L - ‖u 0‖) := by
          gcongr
          simp
      _ = ENNReal.ofReal L := by
          rw [← ENNReal.ofReal_add (norm_nonneg _) (by linarith)]; congr 1; ring

lemma sub_iff (φ : ℕ → ℕ) : StrictMono φ ↔ ∀ k, φ k < φ (k + 1) :=
  ⟨fun h k => h (Nat.lt_succ_self k), strictMono_nat_of_lt_succ⟩

lemma weak_iff (a : ℕ → ℝ) (b : ℝ) :
    Tendsto a atTop (𝓝 b) ↔ ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, |a k - b| < ε := by
  rw [Metric.tendsto_atTop]
  simp [Real.dist_eq]

/-- **Equivalence** of statements A and B. -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA X _ _ _ _ T hT f hf hcond
    obtain ⟨φ, hφ, g, hg, hw⟩ := hA X T hT f (fun n => (reg_iff T _).2 (hf n))
      (by
        intro ε hε
        obtain ⟨L, hL, h⟩ := hcond ε hε
        refine ⟨L, hL, fun n => ?_⟩
        obtain ⟨u, hu1, hu2⟩ := h n
        exact ⟨u, ((var_iff T hT u hL).2 hu2).1, (sup_iff T _ u hε).2 hu1,
          ((var_iff T hT u hL).2 hu2).2⟩)
    refine ⟨φ, (sub_iff φ).1 hφ, g, (reg_iff T g).1 hg, fun t h0 hT' lam => ?_⟩
    exact (weak_iff _ _).1 (hw t ⟨h0, hT'⟩ lam)
  · intro hB X _ _ _ _ T hT f hf hcond
    obtain ⟨φ, hφ, g, hg, hw⟩ := hB X T hT f (fun n => (reg_iff T _).1 (hf n))
      (by
        intro ε hε
        obtain ⟨L, hL, h⟩ := hcond ε hε
        refine ⟨L, hL, fun n => ?_⟩
        obtain ⟨u, hu1, hu2, hu3⟩ := h n
        exact ⟨u, (sup_iff T _ u hε).1 hu2, (var_iff T hT u hL).1 ⟨hu1, hu3⟩⟩)
    refine ⟨φ, (sub_iff φ).2 hφ, g, (reg_iff T g).2 hg, fun t ht lam => ?_⟩
    exact (weak_iff _ _).2 (hw t ht.1 ht.2 lam)

end TuriMath.FrankovaHelly
