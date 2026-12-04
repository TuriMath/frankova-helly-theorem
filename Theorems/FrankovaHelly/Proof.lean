import Mathlib
import Theorems.FrankovaHelly.A
import Theorems.FrankovaHelly.Equiv

/-!
# Fraňková–Helly selection theorem: proof (Euler)

Plan.  Put `c t = clamp t [0,T]`, `F n t = f n (c t)`, and let `V j n t` be the variation of the
`1/(j+1)`-approximant `u j n` on `[0, c t]`.  Then `V j n` is monotone, bounded by `L j`, and
`‖F n s' - F n s‖ ≤ 2/(j+1) + V j n s' - V j n s` for `s ≤ s'`.

`core` is the abstract selection argument: a diagonal pass over (rational points, dense
functionals, `V`-values) by compactness of a countable product of intervals; a jump-set
argument making `V`-limits "continuous" off a countable set; a second pass on that countable
set; weak limits via Riesz; and regularity of the limit from weak lower semicontinuity of the
norm plus the monotone `V`-limits.  Only the approximation hypothesis is used (regularity of the
`f n` is not needed).

Mathlib lemmas used: `IsCompact.tendsto_subseq`, `isCompact_univ_pi`, `InnerProductSpace.toDual`,
`cauchy_map_iff_exists_tendsto`, `exists_rat_btwn`, `Set.MapsTo.countable_of_injOn`,
`TopologicalSpace.exists_dense_seq`, `ENNReal.iSup_add`, `Fin.snoc`.
-/

open Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace TuriMath.FrankovaHelly


lemma extract {I : Type} [Countable I] (a : ℕ → I → ℝ) (r : I → ℝ)
    (h : ∀ n i, |a n i| ≤ r i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ l, Tendsto (fun k => a (φ k) i) atTop (𝓝 l) := by
  have hK : IsCompact (Set.pi Set.univ fun i => Set.Icc (-r i) (r i)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  obtain ⟨b, -, φ, hφ, hb⟩ := hK.tendsto_subseq (x := a) (fun n i _ => abs_le.1 (h n i))
  refine ⟨φ, hφ, fun i => ⟨b i, ?_⟩⟩
  exact (tendsto_pi_nhds.1 hb) i

section jump

variable (w : ℚ → ℝ) (L : ℝ) (hm : Monotone w) (hb : ∀ q, |w q| ≤ L)
include hm hb

lemma jump_right (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℚ, t < d ∧ ∀ q : ℚ, t < q → w d - w q < δ := by
  have hne : Nonempty {q : ℚ // t < q} := by
    obtain ⟨q, hq⟩ := exists_rat_gt t; exact ⟨⟨q, hq⟩⟩
  have hbdd : BddBelow (Set.range fun q : {q : ℚ // t < q} => w q) :=
    ⟨-L, by rintro _ ⟨q, rfl⟩; exact (abs_le.1 (hb q)).1⟩
  have : ⨅ q : {q : ℚ // t < q}, w q < (⨅ q : {q : ℚ // t < q}, w q) + δ := by linarith
  obtain ⟨⟨d, hd⟩, hlt⟩ := exists_lt_of_ciInf_lt this
  refine ⟨d, hd, fun q hq => ?_⟩
  have := ciInf_le hbdd ⟨q, hq⟩
  simp only at this hlt
  linarith

lemma jump_left (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℚ, d < t ∧ ∀ q : ℚ, q < t → w q - w d < δ := by
  have hne : Nonempty {q : ℚ // q < t} := by
    obtain ⟨q, hq⟩ := exists_rat_lt t; exact ⟨⟨q, hq⟩⟩
  have hbdd : BddAbove (Set.range fun q : {q : ℚ // q < t} => w q) :=
    ⟨L, by rintro _ ⟨q, rfl⟩; exact (abs_le.1 (hb q)).2⟩
  have : (⨆ q : {q : ℚ // q < t}, w q) - δ < ⨆ q : {q : ℚ // q < t}, w q := by linarith
  obtain ⟨⟨d, hd⟩, hlt⟩ := exists_lt_of_lt_ciSup this
  refine ⟨d, hd, fun q hq => ?_⟩
  have := le_ciSup hbdd ⟨q, hq⟩
  simp only at this hlt
  linarith

lemma jump_countable :
    ∃ C : Set ℝ, C.Countable ∧ ∀ t ∉ C, ∀ δ > 0, ∃ d d' : ℚ, d < t ∧ t < d' ∧ w d' - w d < δ := by
  have hbddB : ∀ t : ℝ, BddBelow (Set.range fun q : {q : ℚ // t < q} => w q) := fun t =>
    ⟨-L, by rintro _ ⟨q, rfl⟩; exact (abs_le.1 (hb q)).1⟩
  have hbddA : ∀ t : ℝ, BddAbove (Set.range fun q : {q : ℚ // q < t} => w q) := fun t =>
    ⟨L, by rintro _ ⟨q, rfl⟩; exact (abs_le.1 (hb q)).2⟩
  have hneR : ∀ t : ℝ, Nonempty {q : ℚ // t < q} := fun t => by
    obtain ⟨q, hq⟩ := exists_rat_gt t; exact ⟨⟨q, hq⟩⟩
  have hneL : ∀ t : ℝ, Nonempty {q : ℚ // q < t} := fun t => by
    obtain ⟨q, hq⟩ := exists_rat_lt t; exact ⟨⟨q, hq⟩⟩
  set a : ℝ → ℝ := fun t => ⨆ q : {q : ℚ // q < t}, w q with ha
  set b : ℝ → ℝ := fun t => ⨅ q : {q : ℚ // t < q}, w q with hbdef
  -- b t ≤ a t' for t < t'
  have hba : ∀ t t' : ℝ, t < t' → b t ≤ a t' := by
    intro t t' htt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn htt
    calc b t ≤ w q := ciInf_le (hbddB t) ⟨q, hq1⟩
      _ ≤ a t' := le_ciSup (hbddA t') ⟨q, hq2⟩
  refine ⟨{t | a t < b t}, ?_, fun t ht δ hδ => ?_⟩
  · have key : ∀ t : ℝ, ∃ r : ℚ, t ∈ {t | a t < b t} → a t < r ∧ (r : ℝ) < b t := by
      intro t
      by_cases h : a t < b t
      · obtain ⟨r, hr⟩ := exists_rat_btwn h; exact ⟨r, fun _ => hr⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose r hr using key
    refine Set.MapsTo.countable_of_injOn (f := r) (t := Set.univ) (fun _ _ => trivial) ?_
      Set.countable_univ
    intro t ht t' ht' htt
    rcases lt_trichotomy t t' with h | h | h
    · have := hba t t' h
      have h1 := hr t ht; have h2 := hr t' ht'
      have : (r t : ℝ) < r t' := by linarith [h1.2, h2.1]
      rw [htt] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := hba t' t h
      have h1 := hr t ht; have h2 := hr t' ht'
      have : (r t' : ℝ) < r t := by linarith [h1.1, h2.2]
      rw [htt] at this; exact absurd this (lt_irrefl _)
  · have hnot : b t ≤ a t := not_lt.1 ht
    have h2 : δ / 2 > 0 := by linarith
    obtain ⟨d, hd, hdl⟩ := jump_left w L hm hb t h2
    obtain ⟨d', hd', hdr⟩ := jump_right w L hm hb t h2
    -- relate
    have e1 : a t - δ / 2 < w d ∨ True := Or.inr trivial
    have hsup : a t - δ / 2 < a t := by linarith
    obtain ⟨⟨q, hq⟩, hq'⟩ := exists_lt_of_lt_ciSup (f := fun q : {q : ℚ // q < t} => w q) hsup
    have hinf : b t < b t + δ / 2 := by linarith
    obtain ⟨⟨q', hq2⟩, hq2'⟩ := exists_lt_of_ciInf_lt (f := fun q : {q : ℚ // t < q} => w q) hinf
    refine ⟨q, q', hq, hq2, ?_⟩
    simp only at hq' hq2'
    linarith
end jump



lemma weak_limit {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (e : ℕ → X) (he : DenseRange e) (x : ℕ → X) (R : ℝ) (hR : ∀ k, ‖x k‖ ≤ R)
    (hc : ∀ i, ∃ l, Tendsto (fun k => ⟪e i, x k⟫) atTop (𝓝 l)) :
    ∃ y : X, ∀ z : X, Tendsto (fun k => ⟪z, x k⟫) atTop (𝓝 ⟪z, y⟫) := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR 0)
  have hcauchy : ∀ z : X, ∃ l, Tendsto (fun k => ⟪z, x k⟫) atTop (𝓝 l) := by
    intro z
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨i, hi⟩ : ∃ i, dist z (e i) < ε / (4 * (R + 1)) := by
      exact he.exists_dist_lt z (show 0 < ε / (4 * (R + 1)) by positivity)
    obtain ⟨l, hl⟩ := hc i
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hl (ε / 4) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    have h1 : ∀ m, |⟪z, x m⟫ - ⟪e i, x m⟫| ≤ ε / 4 := by
      intro m
      rw [← inner_sub_left]
      calc |⟪z - e i, x m⟫| ≤ ‖z - e i‖ * ‖x m‖ := abs_real_inner_le_norm _ _
        _ ≤ ε / (4 * (R + 1)) * R := by
          rw [← dist_eq_norm]
          exact mul_le_mul hi.le (hR m) (norm_nonneg _) (by positivity)
        _ ≤ ε / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hε]
    have h2 := hN k hk
    have h3 := hN N le_rfl
    rw [Real.dist_eq] at h2 h3 ⊢
    have a1 := abs_le.1 (h1 k); have a2 := abs_le.1 (h1 N)
    rw [abs_lt] at h2 h3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, h2.1, h2.2, h3.1, h3.2]
  choose ℓ hℓ using hcauchy
  have hlin : ∀ a b : X, ℓ (a + b) = ℓ a + ℓ b := fun a b => by
    refine tendsto_nhds_unique (hℓ (a + b)) ?_
    simp_rw [inner_add_left]
    exact (hℓ a).add (hℓ b)
  have hsmul : ∀ (c : ℝ) (a : X), ℓ (c • a) = c * ℓ a := fun c a => by
    refine tendsto_nhds_unique (hℓ (c • a)) ?_
    simp_rw [real_inner_smul_left]
    exact (hℓ a).const_mul c
  have hbd : ∀ z, |ℓ z| ≤ R * ‖z‖ := by
    intro z
    have : Tendsto (fun k => |⟪z, x k⟫|) atTop (𝓝 |ℓ z|) := (hℓ z).abs
    refine le_of_tendsto this (Eventually.of_forall fun k => ?_)
    calc |⟪z, x k⟫| ≤ ‖z‖ * ‖x k‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z‖ * R := by gcongr; exact hR k
      _ = R * ‖z‖ := mul_comm _ _
  let L : X →ₗ[ℝ] ℝ := { toFun := ℓ, map_add' := hlin, map_smul' := hsmul }
  let Lc : X →L[ℝ] ℝ := L.mkContinuous R hbd
  refine ⟨(InnerProductSpace.toDual ℝ X).symm Lc, fun z => ?_⟩
  have : ⟪z, (InnerProductSpace.toDual ℝ X).symm Lc⟫ = ℓ z := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; rfl
  rw [this]; exact hℓ z

lemma weak_lsc {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x : ℕ → X) (y : X) (hy : ∀ z : X, Tendsto (fun k => ⟪z, x k⟫) atTop (𝓝 ⟪z, y⟫))
    (b : ℕ → ℝ) (β : ℝ) (hb : Tendsto b atTop (𝓝 β)) (hxb : ∀ k, ‖x k‖ ≤ b k) :
    ‖y‖ ≤ β := by
  have h1 : Tendsto (fun k => ‖y‖ * b k) atTop (𝓝 (‖y‖ * β)) := hb.const_mul _
  have h2 : ⟪y, y⟫ ≤ ‖y‖ * β := by
    refine le_of_tendsto_of_tendsto (hy y) h1 (Eventually.of_forall fun k => ?_)
    calc ⟪y, x k⟫ ≤ ‖y‖ * ‖x k‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * b k := by gcongr; exact hxb k
  rw [real_inner_self_eq_norm_sq] at h2
  rcases eq_or_lt_of_le (norm_nonneg y) with h | h
  · rw [← h]
    exact ge_of_tendsto' hb fun k => (norm_nonneg _).trans (hxb k)
  · nlinarith

lemma cauchy_limit {X : Type} [NormedAddCommGroup X] [CompleteSpace X] (g : ℝ → X)
    (ℱ : Filter ℝ) [ℱ.NeBot] (h : ∀ ε > 0, ∃ S ∈ ℱ, ∀ s ∈ S, ∀ s' ∈ S, ‖g s - g s'‖ ≤ ε) :
    ∃ l, Tendsto g ℱ (𝓝 l) := by
  have hc : Cauchy (ℱ.map g) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨S, hS, hS'⟩ := h (ε / 2) (by positivity)
    refine ⟨g '' S, image_mem_map hS, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    rw [dist_eq_norm]
    linarith [hS' s hs s' hs']
  obtain ⟨l, hl⟩ := cauchy_map_iff_exists_tendsto.1 hc
  exact ⟨l, hl⟩



lemma var_step {X : Type} [NormedAddCommGroup X] (u : ℝ → X) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    A.Var s u + (‖u t - u s‖₊ : ℝ≥0∞) ≤ A.Var t u := by
  unfold A.Var
  have hne : ∀ {r : ℝ}, Nonempty (ℕ) := fun {r} => ⟨0⟩
  rw [ENNReal.iSup_add]
  have key : ∀ (m : ℕ) (P : Fin (m + 1) → ℝ), P 0 = 0 ∧ P (Fin.last m) = s ∧ StrictMono P →
      (∑ j : Fin m, (‖u (P j.succ) - u (P j.castSucc)‖₊ : ℝ≥0∞)) + ‖u t - u s‖₊ ≤
        ⨆ (m : ℕ) (t' : Fin (m + 1) → ℝ) (_ : t' 0 = 0 ∧ t' (Fin.last m) = t ∧ StrictMono t'),
          ∑ j : Fin m, (‖u (t' j.succ) - u (t' j.castSucc)‖₊ : ℝ≥0∞) := by
    intro m P hP
    set Q : Fin (m + 2) → ℝ := Fin.snoc P t with hQ
    have hQ1 : Q 0 = 0 := by
      have : (0 : Fin (m + 2)) = Fin.castSucc 0 := rfl
      rw [this, hQ, Fin.snoc_castSucc]; exact hP.1
    have hQ2 : Q (Fin.last (m + 1)) = t := by rw [hQ, Fin.snoc_last]
    have hQ3 : StrictMono Q := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      induction i using Fin.lastCases with
      | last =>
        rw [hQ, Fin.succ_last, Fin.snoc_last]
        simp only [Fin.snoc_castSucc, hP.2.1, Fin.snoc_last]
        simpa [hP.2.1] using hst
      | cast i =>
        rw [hQ, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hP.2.2 (Fin.castSucc_lt_succ)
    have hsum : (∑ j : Fin (m + 1), (‖u (Q j.succ) - u (Q j.castSucc)‖₊ : ℝ≥0∞)) =
        (∑ j : Fin m, (‖u (P j.succ) - u (P j.castSucc)‖₊ : ℝ≥0∞)) + ‖u t - u s‖₊ := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hQ, Fin.succ_castSucc]; simp only [Fin.snoc_castSucc]
      · rw [hQ, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hP.2.1]
    calc (∑ j : Fin m, (‖u (P j.succ) - u (P j.castSucc)‖₊ : ℝ≥0∞)) + ‖u t - u s‖₊
        = ∑ j : Fin (m + 1), (‖u (Q j.succ) - u (Q j.castSucc)‖₊ : ℝ≥0∞) := hsum.symm
      _ ≤ _ := by
        refine le_iSup_of_le (m + 1) ?_
        refine le_iSup_of_le Q ?_
        have hh : Q 0 = 0 ∧ Q (Fin.last (m + 1)) = t ∧ StrictMono Q := ⟨hQ1, hQ2, hQ3⟩
        refine le_iSup_of_le hh ?_
        exact le_rfl
  refine iSup_le fun m => ?_
  rw [ENNReal.iSup_add]
  refine iSup_le fun P => ?_
  by_cases hP : P 0 = 0 ∧ P (Fin.last m) = s ∧ StrictMono P
  · rw [iSup_pos hP]; exact key m P hP
  · rw [iSup_neg hP, bot_eq_zero, zero_add]
    rcases hs.eq_or_lt with h0 | h0
    · have := key 0 (fun _ => 0) ⟨rfl, h0.symm ▸ rfl, fun a b hab => by
        have : a = b := Subsingleton.elim (α := Fin 1) a b
        exact absurd hab (by simp [this])⟩
      simpa using this
    · have hm : StrictMono (![0, s] : Fin 2 → ℝ) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
      have := key 1 ![0, s] ⟨by simp, by simp, hm⟩
      exact le_trans (le_add_self) this

lemma var_mono {X : Type} [NormedAddCommGroup X] (u : ℝ → X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    A.Var s u + (‖u t - u s‖₊ : ℝ≥0∞) ≤ A.Var t u := by
  rcases hst.eq_or_lt with rfl | h
  · simp
  · exact var_step u hs h



theorem core {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (F : ℕ → ℝ → X) (R : ℝ) (hR : ∀ n t, ‖F n t‖ ≤ R)
    (V : ℕ → ℕ → ℝ → ℝ) (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hεlim : ∀ δ > 0, ∃ j, ε j < δ)
    (hVmono : ∀ j n, Monotone (V j n)) (hVb : ∀ j n t, 0 ≤ V j n t ∧ V j n t ≤ L j)
    (hosc : ∀ j n s s', s ≤ s' → ‖F n s' - F n s‖ ≤ 2 * ε j + (V j n s' - V j n s)) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ g : ℝ → X,
      (∀ t (z : X), Tendsto (fun k => ⟪z, F (χ k) t⟫) atTop (𝓝 ⟪z, g t⟫)) ∧
      (∀ t, (∃ l, Tendsto g (𝓝[>] t) (𝓝 l)) ∧ ∃ l, Tendsto g (𝓝[<] t) (𝓝 l)) := by
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq X
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 0)
  -- pass 1
  obtain ⟨ψ, hψ, hl1⟩ := extract
    (fun n => Sum.elim (fun p : ℕ × ℚ => V p.1 n p.2) (fun p : ℕ × ℚ => ⟪e p.1, F n p.2⟫))
    (Sum.elim (fun p : ℕ × ℚ => L p.1) (fun p : ℕ × ℚ => ‖e p.1‖ * R)) (by
      rintro n (p | p)
      · simp only [Sum.elim_inl]
        rw [abs_of_nonneg (hVb _ _ _).1]; exact (hVb _ _ _).2
      · simp only [Sum.elim_inr]
        calc |⟪e p.1, F n p.2⟫| ≤ ‖e p.1‖ * ‖F n p.2‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖e p.1‖ * R := by gcongr; exact hR _ _)
  have hw : ∀ j (q : ℚ), ∃ l, Tendsto (fun k => V j (ψ k) q) atTop (𝓝 l) :=
    fun j q => hl1 (Sum.inl (j, q))
  have hc : ∀ i (q : ℚ), ∃ l, Tendsto (fun k => ⟪e i, F (ψ k) q⟫) atTop (𝓝 l) :=
    fun i q => hl1 (Sum.inr (i, q))
  choose w hw using hw
  have wmono : ∀ j, Monotone (w j) := fun j q q' h =>
    le_of_tendsto_of_tendsto (hw j q) (hw j q')
      (Eventually.of_forall fun k => hVmono j _ (Rat.cast_le.2 h))
  have wbd : ∀ j q, |w j q| ≤ L j := fun j q => by
    rw [abs_of_nonneg (ge_of_tendsto' (hw j q) fun k => (hVb _ _ _).1)]
    exact le_of_tendsto' (hw j q) fun k => (hVb _ _ _).2
  have hCj : ∀ j, ∃ C : Set ℝ, C.Countable ∧ ∀ t ∉ C, ∀ δ > 0,
      ∃ d d' : ℚ, d < t ∧ t < d' ∧ w j d' - w j d < δ := fun j =>
    jump_countable (w j) (L j) (wmono j) (wbd j)
  choose C hCc hCj using hCj
  set Cs : Set ℝ := ⋃ j, C j with hCs
  have hCsc : Cs.Countable := Set.countable_iUnion hCc
  -- pass 2
  have : Countable Cs := hCsc.to_subtype
  obtain ⟨φ, hφ, hl2⟩ := extract
    (fun k (p : ℕ × Cs) => ⟪e p.1, F (ψ k) p.2⟫) (fun p => ‖e p.1‖ * R) (by
      intro n p
      calc |⟪e p.1, F (ψ n) p.2⟫| ≤ ‖e p.1‖ * ‖F (ψ n) p.2‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖e p.1‖ * R := by gcongr; exact hR _ _)
  have hχ : StrictMono (ψ ∘ φ) := hψ.comp hφ
  -- off the exceptional set: convergence along ψ
  have off : ∀ t, t ∉ Cs → ∀ i, ∃ l, Tendsto (fun k => ⟪e i, F (ψ k) t⟫) atTop (𝓝 l) := by
    intro t ht i
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε' hε' => ?_)
    set c := ‖e i‖ with hc_def
    have hc0 : 0 ≤ c := norm_nonneg _
    obtain ⟨j, hj⟩ := hεlim (ε' / (12 * (c + 1))) (by positivity)
    have htj : t ∉ C j := fun h => ht (Set.mem_iUnion.2 ⟨j, h⟩)
    have hη := hε j
    obtain ⟨d, d', hd, hd', hdd⟩ := hCj j t htj (ε j) hη
    obtain ⟨l, hl⟩ := hc i d
    have hβ : Tendsto (fun k => V j (ψ k) d' - V j (ψ k) d) atTop (𝓝 (w j d' - w j d)) :=
      (hw j d').sub (hw j d)
    have ev1 := hβ.eventually_lt_const (u := 2 * ε j) (by linarith)
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 ev1
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hl (ε' / 6) (by positivity)
    refine ⟨max N0 N1, fun k hk => ?_⟩
    have key : ∀ m, max N0 N1 ≤ m → |⟪e i, F (ψ m) t⟫ - ⟪e i, F (ψ m) d⟫| ≤ ε' / 3 := by
      intro m hm
      have h1 := hosc j (ψ m) d t hd.le
      have h2 : V j (ψ m) t ≤ V j (ψ m) d' := hVmono j _ hd'.le
      have h3 := hN0 m (le_trans (le_max_left _ _) hm)
      rw [← inner_sub_right]
      calc |⟪e i, F (ψ m) t - F (ψ m) d⟫| ≤ ‖e i‖ * ‖F (ψ m) t - F (ψ m) d‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ c * (4 * ε j) := by gcongr; linarith
        _ ≤ c * (4 * (ε' / (12 * (c + 1)))) := by gcongr
        _ = ε' / 3 * (c / (c + 1)) := by field_simp; ring
        _ ≤ ε' / 3 := by
          have : c / (c + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          nlinarith [show 0 < ε' / 3 by positivity]
    have hkN : max N0 N1 ≤ k := hk
    have a1 := key k hkN
    have a2 := key (max N0 N1) le_rfl
    have b1 := hN1 k (le_trans (le_max_right _ _) hkN)
    have b2 := hN1 (max N0 N1) (le_max_right _ _)
    rw [Real.dist_eq] at b1 b2 ⊢
    rw [abs_le] at a1 a2
    rw [abs_lt] at b1 b2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]
  -- convergence along χ for every coordinate and every real t
  have conv : ∀ t i, ∃ l, Tendsto (fun k => ⟪e i, F ((ψ ∘ φ) k) t⟫) atTop (𝓝 l) := by
    intro t i
    by_cases ht : t ∈ Cs
    · obtain ⟨l, hl⟩ := hl2 (i, ⟨t, ht⟩)
      exact ⟨l, hl⟩
    · obtain ⟨l, hl⟩ := off t ht i
      exact ⟨l, hl.comp hφ.tendsto_atTop⟩
  have hex : ∀ t, ∃ y : X, ∀ z : X,
      Tendsto (fun k => ⟪z, F ((ψ ∘ φ) k) t⟫) atTop (𝓝 ⟪z, y⟫) := fun t =>
    weak_limit e he (fun k => F ((ψ ∘ φ) k) t) R (fun k => hR _ _) (conv t)
  choose g hg using hex
  -- key estimate
  have elim : ∀ j (s s' : ℝ) (d d' : ℚ), (d : ℝ) ≤ s → s ≤ s' → s' ≤ d' →
      ‖g s' - g s‖ ≤ 2 * ε j + (w j d' - w j d) := by
    intro j s s' d d' h1 h2 h3
    refine weak_lsc (fun k => F ((ψ ∘ φ) k) s' - F ((ψ ∘ φ) k) s) (g s' - g s) ?_
      (fun k => 2 * ε j + (V j ((ψ ∘ φ) k) d' - V j ((ψ ∘ φ) k) d))
      (2 * ε j + (w j d' - w j d)) ?_ ?_
    · intro z
      simp_rw [inner_sub_right]
      exact (hg s' z).sub (hg s z)
    · exact tendsto_const_nhds.add (((hw j d').comp hφ.tendsto_atTop).sub
        ((hw j d).comp hφ.tendsto_atTop))
    · intro k
      have := hosc j ((ψ ∘ φ) k) s s' h2
      have a := hVmono j ((ψ ∘ φ) k) h3
      have b := hVmono j ((ψ ∘ φ) k) h1
      linarith
  refine ⟨ψ ∘ φ, hχ, g, hg, fun t => ⟨?_, ?_⟩⟩
  · apply cauchy_limit g (𝓝[>] t)
    intro ε' hε'
    obtain ⟨j, hj⟩ := hεlim (ε' / 4) (by positivity)
    obtain ⟨d₁, ht1, hd1⟩ := jump_right (w j) (L j) (wmono j) (wbd j) t (δ := ε' / 2) (by positivity)
    refine ⟨Set.Ioo t d₁, Ioo_mem_nhdsGT ht1, ?_⟩
    have main : ∀ s ∈ Set.Ioo t (d₁ : ℝ), ∀ s' ∈ Set.Ioo t (d₁ : ℝ), s ≤ s' →
        ‖g s' - g s‖ ≤ ε' := by
      rintro s ⟨hs1, hs2⟩ s' ⟨hs1', hs2'⟩ hss
      obtain ⟨d, hd1', hd2'⟩ := exists_rat_btwn hs1
      have := elim j s s' d d₁ hd2'.le hss hs2'.le
      have := hd1 d hd1'
      linarith
    intro s hs s' hs'
    rcases le_total s s' with h | h
    · rw [norm_sub_rev]; exact main s hs s' hs' h
    · exact main s' hs' s hs h
  · apply cauchy_limit g (𝓝[<] t)
    intro ε' hε'
    obtain ⟨j, hj⟩ := hεlim (ε' / 4) (by positivity)
    obtain ⟨d₁, ht1, hd1⟩ := jump_left (w j) (L j) (wmono j) (wbd j) t (δ := ε' / 2) (by positivity)
    refine ⟨Set.Ioo (d₁ : ℝ) t, Ioo_mem_nhdsLT ht1, ?_⟩
    have main : ∀ s ∈ Set.Ioo (d₁ : ℝ) t, ∀ s' ∈ Set.Ioo (d₁ : ℝ) t, s ≤ s' →
        ‖g s' - g s‖ ≤ ε' := by
      rintro s ⟨hs1, hs2⟩ s' ⟨hs1', hs2'⟩ hss
      obtain ⟨d, hd1', hd2'⟩ := exists_rat_btwn hs2'
      have := elim j s s' d₁ d hs1.le hss hd1'.le
      have := hd1 d hd2'
      linarith
    intro s hs s' hs'
    rcases le_total s s' with h | h
    · rw [norm_sub_rev]; exact main s hs s' hs' h
    · exact main s' hs' s hs h


lemma fin_steps {X : Type} [NormedAddCommGroup X] (T : ℝ) (u : ℝ → X) (hT : A.Var T u < ⊤)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (A.Var s u).toReal + ‖u t - u s‖ ≤ (A.Var t u).toReal := by
  have h1 := var_mono u hs hst
  have h2 : A.Var t u ≤ A.Var T u := by
    have := var_mono u (hs.trans hst) htT
    exact le_trans le_self_add this
  have hne : A.Var t u ≠ ⊤ := (h2.trans_lt hT).ne
  have h3 := ENNReal.toReal_mono hne h1
  have hs' : A.Var s u ≠ ⊤ := ((le_trans le_self_add h1).trans_lt (h2.trans_lt hT)).ne
  rw [ENNReal.toReal_add hs' (by simp)] at h3
  simpa using h3

theorem main : A.Statement := by
  intro X _ _ _ _ T hT f _ h
  set ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hε
  have hεpos : ∀ j, 0 < ε j := fun j => by positivity
  have hex := fun j => h (ε j) (hεpos j)
  choose L hLpos hu using hex
  choose u hu1 hu2 hu3 using hu
  set c : ℝ → ℝ := fun t => max 0 (min t T) with hc
  have hc0 : ∀ t, 0 ≤ c t := fun t => le_max_left _ _
  have hcT : ∀ t, c t ≤ T := fun t => max_le hT.le (min_le_right _ _)
  have hcmono : Monotone c := fun s t hst => max_le_max le_rfl (min_le_min hst le_rfl)
  have hcid : ∀ t, 0 ≤ t → t ≤ T → c t = t := fun t h0 h1 => by
    simp only [hc, min_eq_left h1, max_eq_right h0]
  -- sup-norm bound
  have hsup : ∀ j n s, 0 ≤ s → s ≤ T → ‖f n s - u j n s‖ ≤ ε j := fun j n s h0 h1 => by
    obtain ⟨δ, hδ, hb⟩ := (sup_iff T _ _ (hεpos j)).1 (hu2 j n)
    exact (hb s h0 h1).trans hδ.le
  -- real variation facts
  have hVT : ∀ j n, ‖u j n 0‖ + (A.Var T (u j n)).toReal ≤ L j := by
    intro j n
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu3 j n)
    rwa [ENNReal.toReal_ofReal (hLpos j).le,
      ENNReal.toReal_add (by simp) (hu1 j n).ne] at this
  have hstep : ∀ j n {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
      (A.Var s (u j n)).toReal + ‖u j n t - u j n s‖ ≤ (A.Var t (u j n)).toReal :=
    fun j n {s t} => fin_steps T (u j n) (hu1 j n)
  set V : ℕ → ℕ → ℝ → ℝ := fun j n t => (A.Var (c t) (u j n)).toReal with hV
  have hVmono : ∀ j n, Monotone (V j n) := fun j n s t hst => by
    have := hstep j n (hc0 s) (hcmono hst) (hcT t)
    simp only [hV]
    linarith [norm_nonneg (u j n (c t) - u j n (c s))]
  have hVle : ∀ j n t, V j n t ≤ (A.Var T (u j n)).toReal := fun j n t => by
    have := hstep j n (hc0 t) (hcT t) (le_refl T)
    simp only [hV]
    linarith [norm_nonneg (u j n T - u j n (c t))]
  have hVb : ∀ j n t, 0 ≤ V j n t ∧ V j n t ≤ L j := fun j n t =>
    ⟨ENNReal.toReal_nonneg, (hVle j n t).trans (by linarith [hVT j n, norm_nonneg (u j n 0)])⟩
  set F : ℕ → ℝ → X := fun n t => f n (c t) with hF
  have hosc : ∀ j n s s', s ≤ s' → ‖F n s' - F n s‖ ≤ 2 * ε j + (V j n s' - V j n s) := by
    intro j n s s' hss'
    have a := hsup j n (c s') (hc0 _) (hcT _)
    have b := hsup j n (c s) (hc0 _) (hcT _)
    have st := hstep j n (hc0 s) (hcmono hss') (hcT s')
    have e : f n (c s') - f n (c s) = (f n (c s') - u j n (c s')) + (u j n (c s') - u j n (c s))
        - (f n (c s) - u j n (c s)) := by abel
    simp only [hF, hV]
    rw [e]
    calc _ ≤ ‖(f n (c s') - u j n (c s')) + (u j n (c s') - u j n (c s))‖
          + ‖f n (c s) - u j n (c s)‖ := norm_sub_le _ _
      _ ≤ (‖f n (c s') - u j n (c s')‖ + ‖u j n (c s') - u j n (c s)‖)
          + ‖f n (c s) - u j n (c s)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith
  have hε0 : ε 0 = 1 := by simp [hε]
  have hR : ∀ n t, ‖F n t‖ ≤ L 0 + 1 := by
    intro n t
    have a := hsup 0 n (c t) (hc0 _) (hcT _)
    have b : ‖u 0 n (c t)‖ ≤ ‖u 0 n 0‖ + ‖u 0 n (c t) - u 0 n 0‖ := by
      simpa using norm_add_le (u 0 n 0) (u 0 n (c t) - u 0 n 0)
    have st := hstep 0 n (le_refl 0) (hc0 t) (hcT t)
    have v := hVle 0 n t
    have h0 := hVT 0 n
    have : ‖f n (c t)‖ ≤ ‖f n (c t) - u 0 n (c t)‖ + ‖u 0 n (c t)‖ := by
      simpa using norm_add_le (f n (c t) - u 0 n (c t)) (u 0 n (c t))
    simp only [hF, hV] at *
    linarith [ENNReal.toReal_nonneg (a := A.Var 0 (u 0 n))]
  have hεlim : ∀ δ > 0, ∃ j, ε j < δ := fun δ hδ => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact ⟨n, hn⟩
  obtain ⟨χ, hχ, g, hg, hreg⟩ := core F (L 0 + 1) hR V ε L hεpos hεlim hVmono hVb hosc
  refine ⟨χ, hχ, g, ⟨fun t _ => (hreg t).1, fun t _ => (hreg t).2⟩, fun t ht ℓ => ?_⟩
  have h1 := hg t ((InnerProductSpace.toDual ℝ X).symm ℓ)
  simp only [InnerProductSpace.toDual_symm_apply] at h1
  have h2 : ∀ k, F (χ k) t = f (χ k) t := fun k => by simp only [hF, hcid t ht.1 ht.2]
  simpa [h2] using h1

end TuriMath.FrankovaHelly
