import Mathlib

open Finset

namespace WidthLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `⟪x, y⟫ < ‖x‖²`, moving from `x` towards `y` gets closer to the origin. -/
theorem exists_closer {x y : E} (h : inner ℝ x y < ‖x‖ ^ 2) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ‖(1 - t) • x + t • y‖ < ‖x‖ := by
  set δ := ‖x‖ ^ 2 - inner ℝ x y with hδ
  have hδ0 : 0 < δ := by linarith
  set D := ‖y - x‖ ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hDδ : 0 < D + δ := by linarith
  refine ⟨δ / (D + δ), by positivity, (div_le_one hDδ).mpr (by linarith), ?_⟩
  set t := δ / (D + δ) with ht
  have ht0 : 0 < t := by positivity
  have htD : t * (D + δ) = δ := by rw [ht]; field_simp
  have e : (1 - t) • x + t • y = x + t • (y - x) := by module
  have hin : inner ℝ x (y - x) = -δ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; linarith
  have hsq : ‖(1 - t) • x + t • y‖ ^ 2 = ‖x‖ ^ 2 - 2 * t * δ + t ^ 2 * D := by
    rw [e, norm_add_sq_real, inner_smul_right, hin, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have hlt : ‖(1 - t) • x + t • y‖ ^ 2 < ‖x‖ ^ 2 := by
    rw [hsq]
    have : t ^ 2 * D ≤ t * δ := by nlinarith [mul_pos ht0 hδ0]
    nlinarith [mul_pos ht0 hδ0]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt

/-- Colourful Caratheodory, for colour classes whose vectors sum to zero. -/
theorem colourful [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [DecidableEq ι] (u : ι → κ → E) (hu : ∀ i, ∑ j, u i j = 0)
    (hcard : Module.finrank ℝ E < Fintype.card ι) :
    ∃ c : ι → κ, (0 : E) ∈ convexHull ℝ (Set.range fun i => u i (c i)) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let K : (ι → κ) → Set E := fun c => convexHull ℝ (Set.range fun i => u i (c i))
  have hKc : ∀ c, IsCompact (K c) := fun c => (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)
  have hKn : ∀ c, (K c).Nonempty := fun c => (Set.range_nonempty _).convexHull
  choose x hxK hxmin using fun c => (hKc c).exists_isMinOn (hKn c) continuous_norm.continuousOn
  obtain ⟨c, hc⟩ := Finite.exists_min fun c => ‖x c‖
  refine ⟨c, ?_⟩
  by_contra h0
  have hx0 : x c ≠ 0 := fun h => h0 (h ▸ hxK c)
  have hpos : 0 < ‖x c‖ ^ 2 := by positivity
  have hvar : ∀ y ∈ K c, ‖x c‖ ^ 2 ≤ inner ℝ (x c) y := by
    intro y hy
    by_contra hlt
    push Not at hlt
    obtain ⟨t, ht0, ht1, hn⟩ := exists_closer hlt
    have hmem : (1 - t) • x c + t • y ∈ K c :=
      convex_convexHull ℝ _ (hxK c) hy (by linarith) ht0 (by ring)
    exact absurd (hxmin c hmem) (not_le.mpr hn)
  -- Caratheodory: an affinely independent finite subset already contains `x c` in its hull
  have hx' : x c ∈ convexHull ℝ (Set.range fun i => u i (c i)) := hxK c
  rw [convexHull_eq_union] at hx'
  simp only [Set.mem_iUnion] at hx'
  obtain ⟨t, hts, hti, hxt⟩ := hx'
  obtain ⟨w, hw0, hw1, hwx⟩ := (Finset.mem_convexHull').mp hxt
  -- points carrying positive weight lie on the supporting hyperplane
  let s := t.filter fun v => w v ≠ 0
  have hface : ∀ v ∈ s, inner ℝ (x c) v = ‖x c‖ ^ 2 := by
    have hge : ∀ v ∈ t, 0 ≤ w v * (inner ℝ (x c) v - ‖x c‖ ^ 2) := fun v hv =>
      mul_nonneg (hw0 v hv) (sub_nonneg.mpr (hvar v (subset_convexHull ℝ _ (hts hv))))
    have hsum : ∑ v ∈ t, w v * (inner ℝ (x c) v - ‖x c‖ ^ 2) = 0 := by
      have h1 : ∑ v ∈ t, w v * inner ℝ (x c) v = ‖x c‖ ^ 2 := by
        calc ∑ v ∈ t, w v * inner ℝ (x c) v = inner ℝ (x c) (∑ v ∈ t, w v • v) := by
              rw [inner_sum]; exact sum_congr rfl fun v _ => by rw [inner_smul_right]
          _ = ‖x c‖ ^ 2 := by rw [hwx, real_inner_self_eq_norm_sq]
      simp only [mul_sub, sum_sub_distrib, h1, ← sum_mul, hw1]; ring
    intro v hv
    obtain ⟨hvt, hvw⟩ := mem_filter.mp hv
    have := (sum_eq_zero_iff_of_nonneg hge).mp hsum v hvt
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hvw
    · linarith
  have hsx : x c ∈ convexHull ℝ (s : Set E) := by
    refine (Finset.mem_convexHull').mpr ⟨w, fun v hv => hw0 v (mem_filter.mp hv).1, ?_, ?_⟩
    · rw [← hw1]; exact sum_filter_ne_zero t
    · rw [← hwx]
      refine sum_subset (filter_subset _ _) fun v hv hvs => ?_
      have : w v = 0 := by by_contra hne; exact hvs (mem_filter.mpr ⟨hv, hne⟩)
      rw [this, zero_smul]
  have hli : LinearIndependent ℝ ((↑) : s → E) := by
    have hai : AffineIndependent ℝ ((↑) : s → E) :=
      hti.mono (fun v hv => (mem_filter.mp hv).1)
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : ∑ i, g i = 0 := by
      have := congrArg (fun z => inner ℝ (x c) z) hg
      simp only [inner_sum, inner_smul_right, inner_zero_right] at this
      have h2 : ∑ i : s, g i * ‖x c‖ ^ 2 = 0 := by
        rw [← this]; exact sum_congr rfl fun i _ => by rw [hface i i.2]
      rw [← sum_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_right hpos.ne'
    intro i
    exact (affineIndependent_iff.mp hai) univ g hg0 hg i (mem_univ i)
  have hscard : s.card ≤ Module.finrank ℝ E := by
    simpa using hli.fintype_card_le_finrank
  have hsr : ∀ v : s, ∃ i, u i (c i) = v := fun v => hts (mem_filter.mp v.2).1
  choose idx hidx using hsr
  obtain ⟨i0, hi0⟩ : ∃ i0, ∀ v : s, idx v ≠ i0 := by
    by_contra hcon
    push Not at hcon
    have : Fintype.card ι ≤ Fintype.card s := Fintype.card_le_of_surjective idx hcon
    rw [Fintype.card_coe] at this; omega
  obtain ⟨j, hj⟩ : ∃ j, inner ℝ (x c) (u i0 j) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have : 0 < ∑ j, inner ℝ (x c) (u i0 j) := sum_pos (fun j _ => hcon j) univ_nonempty
    rw [← inner_sum, hu, inner_zero_right] at this
    exact lt_irrefl _ this
  let c' := Function.update c i0 j
  have hsub : (s : Set E) ⊆ Set.range fun i => u i (c' i) := fun v hv =>
    ⟨idx ⟨v, hv⟩, by simp only [c', Function.update_of_ne (hi0 ⟨v, hv⟩)]; exact hidx ⟨v, hv⟩⟩
  have hx1 : x c ∈ K c' := convexHull_mono hsub hsx
  have hx2 : u i0 j ∈ K c' := subset_convexHull ℝ _ ⟨i0, by simp [c']⟩
  obtain ⟨r, hr0, hr1, hn⟩ := exists_closer (lt_of_le_of_lt hj hpos)
  have hmem : (1 - r) • x c + r • u i0 j ∈ K c' :=
    convex_convexHull ℝ _ hx1 hx2 (by linarith) hr0 (by ring)
  exact absurd ((hc c').trans (hxmin c' hmem)) (not_le.mpr hn)

/-- Tverberg's theorem in weighted form, by Sarkaria's argument. -/
theorem tverberg_weighted (d q N : ℕ) (a : Fin N → Fin d → ℝ) (hq : 1 ≤ q)
    (hN : (d + 1) * (q - 1) + 1 ≤ N) :
    ∃ (c : Fin N → Fin q) (w : Fin N → ℝ) (z : Fin d → ℝ), (∀ i, 0 ≤ w i) ∧
      (∀ j, ∑ i with c i = j, w i = 1) ∧ ∀ j m, ∑ i with c i = j, w i * a i m = z m := by
  classical
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hN
  let b : Fin N → Option (Fin d) → ℝ := fun i m => m.elim 1 (a i)
  let v : Fin (p + 1) → Fin p → ℝ := fun j l =>
    (if j = l.castSucc then 1 else 0) - (if j = Fin.last p then 1 else 0)
  let u : Fin N → Fin (p + 1) → EuclideanSpace ℝ (Option (Fin d) × Fin p) :=
    fun i j => WithLp.toLp 2 fun ml => b i ml.1 * v j ml.2
  have hu : ∀ i, ∑ j, u i j = 0 := by
    intro i; ext ml
    simp only [u, v, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply]
    rw [← mul_sum, sum_sub_distrib]; simp
  obtain ⟨c, hc⟩ := colourful u hu (by simpa using hN)
  rw [convexHull_range_eq_exists_affineCombination] at hc
  obtain ⟨S, w0, hw0, hw1, hcomb⟩ := hc
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcomb
  let w1 : Fin N → ℝ := fun i => if i ∈ S then w0 i else 0
  have hw1n : ∀ i, 0 ≤ w1 i := fun i => by
    simp only [w1]; split_ifs with h
    · exact hw0 i h
    · exact le_rfl
  have hw1s : ∑ i, w1 i = 1 := by simp only [w1]; rw [sum_ite_mem, univ_inter]; exact hw1
  have hz : ∀ m l, ∑ i, w1 i * (b i m * v (c i) l) = 0 := by
    intro m l
    have := congrArg (fun y : EuclideanSpace ℝ (Option (Fin d) × Fin p) => WithLp.ofLp y (m, l)) hcomb
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, u] at this
    simp only [w1, ite_mul, zero_mul]; rw [sum_ite_mem, univ_inter]; exact this
  let P : Fin (p + 1) → Option (Fin d) → ℝ := fun j m => ∑ i with c i = j, w1 i * b i m
  have hP : ∀ j m, P j m = P (Fin.last p) m := by
    intro j m
    rcases Fin.eq_castSucc_or_eq_last j with ⟨l, rfl⟩ | rfl
    · have h := hz m l
      have e : ∑ i, w1 i * (b i m * v (c i) l) = P l.castSucc m - P (Fin.last p) m := by
        simp only [P, v, sum_filter]
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      linarith
    · rfl
  have hone : ∀ j, (p + 1 : ℝ) * P j none = 1 := by
    intro j
    have h1 : ∑ j, P j none = 1 := by
      simp only [P, b, Option.elim, mul_one]
      rw [sum_fiberwise]; exact hw1s
    simp only [hP _ none, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [hP j none]; push_cast at h1; exact h1
  refine ⟨c, fun i => (p + 1 : ℝ) * w1 i, fun m => (p + 1 : ℝ) * P (Fin.last p) (some m),
    fun i => by have := hw1n i; positivity, fun j => ?_, fun j m => ?_⟩
  · have h := hone j
    simp only [P, b, Option.elim, mul_one] at h
    simp only [← mul_sum]; exact h
  · change ∑ i with c i = j, (p + 1 : ℝ) * w1 i * a i m = (p + 1 : ℝ) * P (Fin.last p) (some m)
    rw [← hP j (some m)]; simp only [P, b, Option.elim, mul_sum, mul_assoc]

end WidthLaw

#print axioms WidthLaw.tverberg_weighted
