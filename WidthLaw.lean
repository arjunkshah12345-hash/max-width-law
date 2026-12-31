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

/-- Rows `b i = u i ᵥ* L`, nonnegative, diagonal at least 1, row sums `S`: then `q ≤ S`. -/
theorem rows_bound {N d q : ℕ} (hq : 1 ≤ q) (hN : (d + 1) * (q - 1) + 1 ≤ N)
    (L : Fin (d + 1) → Fin N → ℝ) (u : Fin N → Fin (d + 1) → ℝ) (S : ℝ) (hS : 0 < S)
    (h0 : ∀ i n, 0 ≤ ∑ j, u i j * L j n) (h1 : ∀ i, 1 ≤ ∑ j, u i j * L j i)
    (hs : ∀ i, ∑ n, ∑ j, u i j * L j n = S) : (q : ℝ) ≤ S := by
  classical
  set l : Fin (d + 1) → ℝ := fun j => ∑ n, L j n with hl
  have hs' : ∀ i, ∑ j, u i j * l j = S := by
    intro i; rw [← hs i, sum_comm]; simp [hl, mul_sum]
  have hne : ∃ p, l p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := hs' ⟨0, by omega⟩
    simp [hcon] at this; linarith
  obtain ⟨p, hp⟩ := hne
  obtain ⟨c, w, z, hw, hw1, hz⟩ := WidthLaw.tverberg_weighted d q N (fun i m => u i (p.succAbove m)) hq hN
  let U : Fin q → Fin (d + 1) → ℝ := fun t j => ∑ i with c i = t, w i * u i j
  have hUl : ∀ t, ∑ j, U t j * l j = S := by
    intro t
    calc ∑ j, U t j * l j = ∑ i with c i = t, w i * ∑ j, u i j * l j := by
          simp only [U, sum_mul, mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = S := by simp only [hs']; rw [← sum_mul, hw1, one_mul]
  have hUeq : ∀ t t' j, U t j = U t' j := by
    intro t t'
    have hs1 : ∀ m, U t (p.succAbove m) = U t' (p.succAbove m) := fun m => by
      simp only [U]; rw [hz t m, hz t' m]
    have hpp : U t p = U t' p := by
      have e1 := hUl t; have e2 := hUl t'
      rw [Fin.sum_univ_succAbove _ p] at e1 e2
      simp only [hs1] at e1
      exact mul_right_cancel₀ hp (by linarith)
    intro j
    rcases Fin.eq_self_or_eq_succAbove p j with h | ⟨m, h⟩
    · rw [h]; exact hpp
    · rw [h]; exact hs1 m
  have key : ∀ t i, c i = t → w i ≤ ∑ j, U t j * L j i := by
    intro t i hi
    have e : ∑ j, U t j * L j i = ∑ i' with c i' = t, w i' * ∑ j, u i' j * L j i := by
      simp only [U, sum_mul, mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun j _ => by ring
    rw [e]
    calc w i ≤ w i * ∑ j, u i j * L j i := le_mul_of_one_le_right (hw i) (h1 i)
      _ ≤ _ := single_le_sum (f := fun i' => w i' * ∑ j, u i' j * L j i)
          (fun i' _ => mul_nonneg (hw i') (h0 i' i)) (by simp [hi])
  let t0 : Fin q := ⟨0, hq⟩
  have tot : ∑ i, w i = q := by
    rw [← sum_fiberwise (s := univ) (g := c) (f := w)]; simp [hw1]
  calc (q : ℝ) = ∑ i, w i := tot.symm
    _ ≤ ∑ i, ∑ j, U t0 j * L j i := sum_le_sum fun i _ => by
        have := key (c i) i rfl
        simpa only [hUeq (c i) t0] using this
    _ = ∑ j, U t0 j * l j := by rw [sum_comm]; simp [hl, mul_sum]
    _ = S := hUl t0

/-- Farkas step: if no `x` in the kernel of `L` has `x i + s * x n < 0` for all `n`, a good row exists. -/
theorem exists_row {N k : ℕ} (L : Fin k → Fin N → ℝ) (s : ℝ) (hs : 0 ≤ s) (i : Fin N)
    (H : ∀ x : Fin N → ℝ, (∀ j, ∑ n, L j n * x n = 0) → ∃ n, 0 ≤ x i + s * x n) :
    ∃ u : Fin k → ℝ, (∀ n, 0 ≤ ∑ j, u j * L j n) ∧ 1 ≤ ∑ j, u j * L j i ∧
      ∑ n, ∑ j, u j * L j n = 1 + s := by
  classical
  let A : (Fin k → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun u n => ∑ j, u j * L j n
      map_add' := fun a b => by ext n; simp [add_mul, sum_add_distrib]
      map_smul' := fun a b => by ext n; simp [mul_sum, mul_assoc] }
  let φ : (Fin N → ℝ) → (Fin N → ℝ) := fun y => Pi.single i 1 + s • y
  have hK : IsCompact (φ '' stdSimplex ℝ (Fin N)) :=
    (isCompact_stdSimplex ℝ (Fin N)).image (by fun_prop)
  have hC : Convex ℝ (φ '' stdSimplex ℝ (Fin N)) := by
    have := ((convex_stdSimplex ℝ (Fin N)).smul s).translate (Pi.single i 1)
    simpa [φ, Set.image_image, ← Set.image_smul] using this
  by_cases hd : Disjoint (φ '' stdSimplex ℝ (Fin N)) (LinearMap.range A : Set (Fin N → ℝ))
  · exfalso
    obtain ⟨f, a, b, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed hC hK
      (LinearMap.range A).convex (LinearMap.range A).closed_of_finiteDimensional hd
    have hb : b < 0 := by simpa using h3 0 (Submodule.zero_mem _)
    have hz : ∀ v, f (A v) = 0 := by
      intro v
      by_contra hv
      have := h3 (A ((b / f (A v)) • v)) ⟨_, rfl⟩
      rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv] at this
      exact lt_irrefl _ this
    have hf : ∀ y : Fin N → ℝ, f y = ∑ n, y n * f (Pi.single n 1) := by
      intro y
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul]; simp
    obtain ⟨n, hn⟩ := H (fun n => f (Pi.single n 1)) (fun j => by
      have := hz (Pi.single j 1)
      rw [hf] at this
      simpa [A, Pi.single_apply] using this)
    have := h1 (φ (Pi.single n 1)) ⟨_, single_mem_stdSimplex ℝ n, rfl⟩
    simp only [φ, map_add, map_smul, smul_eq_mul] at this
    linarith
  · rw [Set.not_disjoint_iff] at hd
    obtain ⟨_, ⟨y, ⟨hy0, hy1⟩, rfl⟩, ⟨u, hu⟩⟩ := hd
    have hu' : ∀ n, ∑ j, u j * L j n = (Pi.single i 1 : Fin N → ℝ) n + s * y n := fun n => by
      have := congrFun hu n; simpa [A, φ] using this
    refine ⟨u, fun n => ?_, ?_, ?_⟩
    · rw [hu', Pi.single_apply]; have := mul_nonneg hs (hy0 n); split_ifs <;> linarith
    · rw [hu']; have := mul_nonneg hs (hy0 i); simp; linarith
    · simp only [hu', sum_add_distrib, ← mul_sum, hy1]; simp

/-- Maximum of the coordinates. -/
noncomputable def vmax {N : ℕ} [NeZero N] (x : Fin N → ℝ) : ℝ := univ.sup' univ_nonempty x

/-- Core law: if `F x` and `F (-x)` differ by at most `2η` on the cube points of a subspace cut out by
`d+1` linear equations, then `F` misses the maximum somewhere on the cube by at least the law minus `η`. -/
theorem law_core {N d q : ℕ} [NeZero N] (hq : 2 ≤ q) (hN : (d + 1) * (q - 1) + 1 ≤ N)
    (F : (Fin N → ℝ) → ℝ) (L : Fin (d + 1) → Fin N → ℝ) (ε₀ η : ℝ)
    (hF : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) → (∀ j, ∑ n, L j n * x n = 0) → |F x - F (-x)| ≤ 2 * η)
    (hε : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) → |F x - vmax x| ≤ ε₀) :
    ((q : ℝ) - 2) / (2 * q - 2) ≤ ε₀ + η := by
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = ε₀ + η := ⟨_, rfl⟩
  rw [← hεdef]
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [div_le_iff₀ (by linarith)]
  by_cases hhalf : 1 / 2 ≤ ε
  · nlinarith
  push Not at hhalf
  have hε0 : 0 ≤ ε := by
    have h1 := (abs_nonneg _).trans (hε 0 (by simp))
    have h2 := (abs_nonneg _).trans (hF 0 (by simp) (by simp))
    linarith
  have hpos : 0 < 1 - 2 * ε := by linarith
  set s := 1 / (1 - 2 * ε) with hsdef
  have hs1 : 1 ≤ s := by rw [hsdef, le_div_iff₀ hpos]; linarith
  have hse : s * (1 - 2 * ε) = 1 := by rw [hsdef]; field_simp
  have H : ∀ i : Fin N, ∀ x : Fin N → ℝ, (∀ j, ∑ n, L j n * x n = 0) → ∃ n, 0 ≤ x i + s * x n := by
    intro i x hx
    by_contra hcon
    push Not at hcon
    have hxi : x i < 0 := by nlinarith [hcon i]
    obtain ⟨m, -, hm⟩ := exists_max_image univ (fun n => |x n|) univ_nonempty
    have hr : 0 < |x m| := lt_of_lt_of_le (abs_pos.mpr hxi.ne) (hm i (mem_univ _))
    set y : Fin N → ℝ := fun n => x n / |x m| with hy
    have hy1 : ∀ n, |y n| ≤ 1 := fun n => by
      simp only [hy, abs_div, abs_abs]; exact (div_le_one hr).mpr (hm n (mem_univ _))
    have hyn : ∀ n, y i + s * y n < 0 := fun n => by
      have : y i + s * y n = (x i + s * x n) / |x m| := by simp only [hy]; ring
      rw [this]; exact div_neg_of_neg_of_pos (hcon n) hr
    have hLy : ∀ j, ∑ n, L j n * y n = 0 := fun j => by
      have : ∑ n, L j n * y n = (∑ n, L j n * x n) / |x m| := by
        rw [sum_div]; exact sum_congr rfl fun n _ => by simp only [hy]; ring
      rw [this, hx j, zero_div]
    have hev := abs_le.mp (hF y hy1 hLy)
    have e1 := abs_le.mp (hε y hy1)
    have e2 := abs_le.mp (hε (-y) (by simpa using hy1))
    obtain ⟨n1, -, hn1⟩ := exists_mem_eq_sup' univ_nonempty y
    have hv : y i + s * vmax y < 0 := by unfold vmax; rw [hn1]; exact hyn n1
    have hi : -y i ≤ vmax (-y) := by
      unfold vmax; exact le_sup' (f := -y) (mem_univ i)
    have hle : vmax (-y) ≤ 1 := by
      unfold vmax; exact sup'_le _ _ fun n _ => by simpa using (abs_le.mp (hy1 n)).1 |> neg_le.mp
    have hmabs : |y m| = 1 := by simp only [hy, abs_div, abs_abs]; exact div_self hr.ne'
    have hbig : 1 - 2 * ε ≤ vmax y := by
      rcases abs_choice (y m) with h | h
      · have : y m ≤ vmax y := by unfold vmax; exact le_sup' (f := y) (mem_univ m)
        linarith
      · have : -y m ≤ vmax (-y) := by unfold vmax; exact le_sup' (f := -y) (mem_univ m)
        linarith [e1.1, e1.2, e2.1, e2.2, hev.1, hev.2]
    have : 1 ≤ s * vmax y := by
      rw [← hse]; exact mul_le_mul_of_nonneg_left hbig (by linarith)
    linarith
  choose u h0 h1 h2 using fun i => exists_row L s (by linarith) i (H i)
  have hfin := rows_bound (by omega) hN L u (1 + s) (by linarith) h0 h1 h2
  nlinarith [mul_le_mul_of_nonneg_right hfin hpos.le]

/-- Two-sided form for `F = Φ ∘ g` where the odd part of `g : ℝ^N → ℝ^(d+1)` is linear. -/
theorem width_law {N d q : ℕ} [NeZero N] (hq : 2 ≤ q) (hN : (d + 1) * (q - 1) + 1 ≤ N)
    (g : (Fin N → ℝ) → Fin (d + 1) → ℝ) (L : Fin (d + 1) → Fin N → ℝ)
    (hg : ∀ x j, g x j - g (-x) j = ∑ n, L j n * x n) (Φ : (Fin (d + 1) → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) → |Φ (g x) - vmax x| ≤ ε) :
    ((q : ℝ) - 2) / (2 * q - 2) ≤ ε := by
  have := law_core hq hN (fun x => Φ (g x)) L ε 0 (fun x _ hx => by
    have : g x = g (-x) := funext fun j => by linarith [hg x j, hx j]
    simp [← this]) hε
  simpa using this

/-- Network form. First layer: any finite width `ι`, any activation with linear odd part, no bias.
Second hidden layer: width `d+1`. Everything after its preactivations is an arbitrary function `Φ`. -/
theorem network_width_law {N d q : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (hq : 2 ≤ q) (hN : (d + 1) * (q - 1) + 1 ≤ N) (act : ℝ → ℝ) (c : ℝ)
    (hact : ∀ t, act t - act (-t) = c * t) (W₁ : ι → Fin N → ℝ) (W₂ : Fin (d + 1) → ι → ℝ)
    (Φ : (Fin (d + 1) → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) →
      |Φ (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n)) - vmax x| ≤ ε) :
    ((q : ℝ) - 2) / (2 * q - 2) ≤ ε := by
  refine width_law hq hN (fun x j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n))
    (fun j n => ∑ l, W₂ j l * c * W₁ l n) (fun x j => ?_) Φ ε hε
  have e : ∀ l, ∑ n, W₁ l n * (-x) n = -∑ n, W₁ l n * x n := fun l => by simp
  simp only [e]
  rw [← sum_sub_distrib]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_sub, hact, mul_sum, mul_sum]
  exact sum_congr rfl fun n _ => by ring

/-- ReLU satisfies the activation hypothesis with `c = 1`. -/
theorem relu_odd (t : ℝ) : max t 0 - max (-t) 0 = 1 * t := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- The bound with `q = ⌈N/k⌉`, `k = d+1 < N`, written as the natural-number quotient `(N+d)/(d+1)`. -/
theorem network_width_law_ceil {N d : ℕ} [NeZero N] {ι : Type*} [Fintype ι] (hk : d + 1 < N)
    (act : ℝ → ℝ) (c : ℝ) (hact : ∀ t, act t - act (-t) = c * t)
    (W₁ : ι → Fin N → ℝ) (W₂ : Fin (d + 1) → ι → ℝ) (Φ : (Fin (d + 1) → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) →
      |Φ (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n)) - vmax x| ≤ ε) :
    ((((N + d) / (d + 1) : ℕ) : ℝ) - 2) / (2 * (((N + d) / (d + 1) : ℕ) : ℝ) - 2) ≤ ε := by
  have h2 : 2 ≤ (N + d) / (d + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr (by omega)
  refine network_width_law h2 ?_ act c hact W₁ W₂ Φ ε hε
  have hm := Nat.div_mul_le_self (N + d) (d + 1)
  obtain ⟨p, hp⟩ : ∃ p, (N + d) / (d + 1) = p + 1 := ⟨(N + d) / (d + 1) - 1, by omega⟩
  rw [hp] at hm ⊢
  simp only [Nat.add_sub_cancel]
  nlinarith

/-- Exact case: a bias-free ReLU network computing the maximum on the cube has second width at least `N/2`. -/
theorem exact_max_width {N d : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (W₁ : ι → Fin N → ℝ) (W₂ : Fin (d + 1) → ι → ℝ) (Φ : (Fin (d + 1) → ℝ) → ℝ)
    (h : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) →
      Φ (fun j => ∑ l, W₂ j l * max (∑ n, W₁ l n * x n) 0) = vmax x) :
    N ≤ 2 * (d + 1) := by
  by_contra hN
  have := network_width_law (q := 3) (by norm_num) (by omega) (fun t => max t 0) 1 relu_odd W₁ W₂ Φ 0
    (fun x hx => by simp [h x hx])
  norm_num at this

theorem vmax_smul {N : ℕ} [NeZero N] (R : ℝ) (hR : 0 < R) (x : Fin N → ℝ) :
    vmax (fun n => R * x n) = R * vmax x := by
  unfold vmax
  apply le_antisymm
  · exact sup'_le _ _ fun n hn => mul_le_mul_of_nonneg_left (le_sup' x hn) hR.le
  · obtain ⟨n, hn, h⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin N)) x
    rw [h]; exact le_sup' (fun n => R * x n) hn

theorem relu_shift (t b : ℝ) : |max (t + b) 0 - max (-t + b) 0 - t| ≤ 2 * |b| := by
  have h1 := abs_max_sub_max_le_abs (t + b) t 0
  have h2 := abs_max_sub_max_le_abs (-t + b) (-t) 0
  have h3 := relu_odd t
  rw [show t + b - t = b by ring] at h1
  rw [show -t + b - -t = b by ring] at h2
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- ReLU networks WITH first-layer biases on a cube of side `R`. `Φ`, the rest of the network, is
`K`-Lipschitz for the sup norm, and `β` bounds the first-layer biases seen by each second-layer unit. -/
theorem biased_width_law {N d q : ℕ} [NeZero N] {ι : Type*} [Fintype ι] (hq : 2 ≤ q)
    (hN : (d + 1) * (q - 1) + 1 ≤ N) (W₁ : ι → Fin N → ℝ) (b : ι → ℝ) (W₂ : Fin (d + 1) → ι → ℝ)
    (Φ : (Fin (d + 1) → ℝ) → ℝ) (K : NNReal) (hΦ : LipschitzWith K Φ) (β : ℝ)
    (hβ : ∀ j, ∑ l, |W₂ j l| * |b l| ≤ β) (R ε : ℝ) (hR : 0 < R)
    (hε : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ R) →
      |Φ (fun j => ∑ l, W₂ j l * max (∑ n, W₁ l n * x n + b l) 0) - vmax x| ≤ ε) :
    R * (((q : ℝ) - 2) / (2 * q - 2)) ≤ ε + K * β := by
  let G : (Fin N → ℝ) → Fin (d + 1) → ℝ := fun x j => ∑ l, W₂ j l * max (∑ n, W₁ l n * x n + b l) 0
  let S : (Fin N → ℝ) → Fin N → ℝ := fun x n => R * x n
  have hβ0 : 0 ≤ β := (sum_nonneg fun l _ => by positivity).trans (hβ 0)
  have key := law_core hq hN (fun x => Φ (G (S x)) / R) (fun j n => ∑ l, W₂ j l * W₁ l n)
    (ε / R) (K * β / R) (fun x _ hx => ?_) (fun x hx => ?_)
  · rw [← add_div, le_div_iff₀ hR] at key; linarith
  · have hG : dist (G (S x)) (G (S (-x))) ≤ 2 * β := by
      refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
      rw [Real.dist_eq]
      have hlin : ∑ l, W₂ j l * (R * ∑ n, W₁ l n * x n) = 0 := by
        have h := hx j
        simp only [sum_mul] at h
        rw [sum_comm] at h
        calc ∑ l, W₂ j l * (R * ∑ n, W₁ l n * x n)
            = R * ∑ l, ∑ n, W₂ j l * W₁ l n * x n := by
              rw [mul_sum]; refine sum_congr rfl fun l _ => ?_
              rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun n _ => by ring
          _ = 0 := by rw [h, mul_zero]
      have e1 : ∀ l, ∑ n, W₁ l n * S x n = R * ∑ n, W₁ l n * x n := fun l => by
        rw [mul_sum]; exact sum_congr rfl fun n _ => by simp only [S]; ring
      have e2 : ∀ l, ∑ n, W₁ l n * S (-x) n = -(R * ∑ n, W₁ l n * x n) := fun l => by
        rw [mul_sum, ← sum_neg_distrib]
        exact sum_congr rfl fun n _ => by simp only [S, Pi.neg_apply]; ring
      have e3 : G (S x) j - G (S (-x)) j = ∑ l, W₂ j l *
          (max (R * ∑ n, W₁ l n * x n + b l) 0 - max (-(R * ∑ n, W₁ l n * x n) + b l) 0
            - R * ∑ n, W₁ l n * x n) := by
        simp only [G, e1, e2, mul_sub, sum_sub_distrib, hlin, sub_zero]
      rw [e3]
      calc |∑ l, W₂ j l * _| ≤ ∑ l, |W₂ j l| * (2 * |b l|) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (relu_shift _ _) (abs_nonneg _)
        _ = 2 * ∑ l, |W₂ j l| * |b l| := by
            rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
        _ ≤ 2 * β := by linarith [hβ j]
    have h2 := hΦ.dist_le_mul (G (S x)) (G (S (-x)))
    rw [Real.dist_eq] at h2
    have h3 : |Φ (G (S x)) - Φ (G (S (-x)))| ≤ 2 * (K * β) :=
      h2.trans (by nlinarith [mul_le_mul_of_nonneg_left hG K.coe_nonneg])
    rw [← sub_div, abs_div, abs_of_pos hR, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h3 hR.le
  · have h := hε (S x) fun n => by
      simp only [S, abs_mul, abs_of_pos hR]; nlinarith [hx n]
    have hv : vmax (S x) = R * vmax x := vmax_smul R hR x
    rw [hv] at h
    have : Φ (G (S x)) / R - vmax x = (Φ (G (S x)) - R * vmax x) / R := by field_simp
    rw [this, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right h hR.le

/-- A ReLU network with arbitrary biases that stays within a bounded distance `D` of the maximum on
all of `ℝ^N` has second width at least `N/2`. -/
theorem global_max_width {N d : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (W₁ : ι → Fin N → ℝ) (b : ι → ℝ) (W₂ : Fin (d + 1) → ι → ℝ)
    (Φ : (Fin (d + 1) → ℝ) → ℝ) (K : NNReal) (hΦ : LipschitzWith K Φ) (D : ℝ)
    (hD : ∀ x : Fin N → ℝ,
      |Φ (fun j => ∑ l, W₂ j l * max (∑ n, W₁ l n * x n + b l) 0) - vmax x| ≤ D) :
    N ≤ 2 * (d + 1) := by
  by_contra hN
  set β := ∑ j, ∑ l, |W₂ j l| * |b l| with hβ
  have hb : ∀ j, ∑ l, |W₂ j l| * |b l| ≤ β := fun j =>
    single_le_sum (f := fun j => ∑ l, |W₂ j l| * |b l|)
      (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ j)
  have hβ0 : 0 ≤ β := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hK : 0 ≤ (K : ℝ) * β := mul_nonneg K.coe_nonneg hβ0
  have := biased_width_law (q := 3) (by norm_num) (by omega) W₁ b W₂ Φ K hΦ β hb
    (4 * (D + K * β) + 4) D (by linarith) (fun x _ => hD x)
  norm_num at this
  linarith

/-! ### Order statistics other than the maximum -/

/-- The `s`-th largest entry of `x` (for `1 ≤ s ≤ N`): the largest `a` such that at least `s` entries
are `≥ a`. For `N = 2 * s - 1` this is the median. -/
noncomputable def rankVal {N : ℕ} (s : ℕ) (x : Fin N → ℝ) : ℝ :=
  sSup {a : ℝ | s ≤ (univ.filter fun i => a ≤ x i).card}

theorem move_to_boundary {N : ℕ} (z d : Fin N → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hne : ∃ i, d i ≠ 0) :
    ∃ s : ℝ, 0 ≤ s ∧ (∀ i, 0 ≤ z i + s * d i ∧ z i + s * d i ≤ 1) ∧
      ∃ i, d i ≠ 0 ∧ (z i + s * d i = 0 ∨ z i + s * d i = 1) := by
  classical
  let ρ : Fin N → ℝ := fun i => if 0 < d i then (1 - z i) / d i else z i / (-d i)
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨j, hj, hmin⟩ := exists_min_image (univ.filter fun i => d i ≠ 0) ρ
    ⟨i₀, by simp [hi₀]⟩
  have hj' : d j ≠ 0 := by simpa using hj
  have hρ : 0 ≤ ρ j := by
    simp only [ρ]
    split_ifs with h
    · exact div_nonneg (by linarith [(hz j).2]) h.le
    · exact div_nonneg (hz j).1 (by linarith [not_lt.mp h])
  refine ⟨ρ j, hρ, fun i => ?_, j, hj', ?_⟩
  · by_cases h0 : d i = 0
    · simpa [h0] using hz i
    · have hle := hmin i (by simp [h0])
      rcases lt_or_gt_of_ne h0 with h | h
      · have e : ρ i = z i / (-d i) := by simp only [ρ]; rw [if_neg (not_lt.mpr h.le)]
        rw [e, le_div_iff₀ (by linarith)] at hle
        exact ⟨by linarith, by nlinarith [(hz i).2]⟩
      · have e : ρ i = (1 - z i) / d i := by simp only [ρ]; rw [if_pos h]
        rw [e, le_div_iff₀ h] at hle
        exact ⟨by nlinarith [(hz i).1], by linarith⟩
  · rcases lt_or_gt_of_ne hj' with h | h
    · left
      have e : ρ j = z j / (-d j) := by simp only [ρ]; rw [if_neg (not_lt.mpr h.le)]
      rw [e]; field_simp; ring
    · right
      have e : ρ j = (1 - z j) / d j := by simp only [ρ]; rw [if_pos h]
      rw [e]; field_simp; ring

/-- More than `k` coordinates carry a nonzero vector killed by `k` linear forms. -/
theorem exists_relation {N k : ℕ} (W : Fin k → Fin N → ℝ) (A : Finset (Fin N)) (hA : k < A.card) :
    ∃ d : Fin N → ℝ, (∃ i, d i ≠ 0) ∧ (∀ i, d i ≠ 0 → i ∈ A) ∧ ∀ j, ∑ i, W j i * d i = 0 := by
  classical
  let f : (A → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.mulVecLin (Matrix.of fun j (a : A) => W j a)
  have hk : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hA)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hv0
  refine ⟨fun i => if h : i ∈ A then v ⟨i, h⟩ else 0, ⟨a, by simpa using ha⟩, fun i hi => ?_,
    fun j => ?_⟩
  · by_contra h
    exact hi (by simp [h])
  · have h1 : ∑ a : A, W j a * v a = 0 := by
      have := congrFun (LinearMap.mem_ker.mp hv) j
      simpa [f, Matrix.mulVec, dotProduct] using this
    refine Eq.trans ?_ h1
    rw [← sum_subset (subset_univ A) (fun i _ hi => by simp [hi]), ← sum_coe_sort A]
    exact sum_congr rfl fun i _ => by simp

/-- Rounding: a point of the cube can be moved, keeping `k` linear forms and not decreasing the sum
of the entries, until at most `k` entries are strictly between `0` and `1`. -/
theorem rounding {N k : ℕ} (W : Fin k → Fin N → ℝ) (n : ℕ) : ∀ z : Fin N → ℝ,
    (∀ i, 0 ≤ z i ∧ z i ≤ 1) → (univ.filter fun i => 0 < z i ∧ z i < 1).card ≤ n →
    ∃ y : Fin N → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ (∀ j, ∑ i, W j i * y i = ∑ i, W j i * z i) ∧
      ∑ i, z i ≤ ∑ i, y i ∧ (univ.filter fun i => 0 < y i ∧ y i < 1).card ≤ k := by
  classical
  induction n with
  | zero => exact fun z hz h => ⟨z, hz, fun _ => rfl, le_rfl, h.trans (Nat.zero_le k)⟩
  | succ n ih =>
    intro z hz hn
    by_cases hk : (univ.filter fun i => 0 < z i ∧ z i < 1).card ≤ k
    · exact ⟨z, hz, fun _ => rfl, le_rfl, hk⟩
    obtain ⟨d, hne, hsupp, hW⟩ : ∃ d : Fin N → ℝ, (∃ i, d i ≠ 0) ∧
        (∀ i, d i ≠ 0 → 0 < z i ∧ z i < 1) ∧ (∀ j, ∑ i, W j i * d i = 0) := by
      obtain ⟨d, h1, h2, h3⟩ := exists_relation W _ (not_le.mp hk)
      exact ⟨d, h1, fun i hi => by simpa using h2 i hi, h3⟩
    obtain ⟨d, hne, hsupp, hW, hsum⟩ : ∃ d : Fin N → ℝ, (∃ i, d i ≠ 0) ∧
        (∀ i, d i ≠ 0 → 0 < z i ∧ z i < 1) ∧ (∀ j, ∑ i, W j i * d i = 0) ∧ 0 ≤ ∑ i, d i := by
      rcases le_total 0 (∑ i, d i) with h | h
      · exact ⟨d, hne, hsupp, hW, h⟩
      · refine ⟨fun i => -d i, ?_, fun i hi => hsupp i (by simpa using hi), fun j => ?_, ?_⟩
        · obtain ⟨i, hi⟩ := hne
          exact ⟨i, by simpa using hi⟩
        · simp [hW j]
        · rw [sum_neg_distrib]; linarith
    obtain ⟨s, hs, hbox, i₁, hi₁, hhit⟩ := move_to_boundary z d hz hne
    have hlt : (univ.filter fun i => 0 < z i + s * d i ∧ z i + s * d i < 1).card
        < (univ.filter fun i => 0 < z i ∧ z i < 1).card := by
      refine card_lt_card ((ssubset_iff_of_subset fun i hi => ?_).mpr ⟨i₁, ?_, ?_⟩)
      · simp only [mem_filter, mem_univ, true_and] at hi ⊢
        by_cases h : d i = 0
        · simpa [h] using hi
        · exact hsupp i h
      · simpa using hsupp i₁ hi₁
      · simp only [mem_filter, mem_univ, true_and, not_and, not_lt]
        intro h
        rcases hhit with h' | h' <;> linarith
    obtain ⟨y, hy, hyW, hyS, hyk⟩ := ih (fun i => z i + s * d i) hbox (by omega)
    refine ⟨y, hy, fun j => ?_, ?_, hyk⟩
    · rw [hyW j]
      simp only [mul_add, sum_add_distrib]
      have : ∑ i, W j i * (s * d i) = s * ∑ i, W j i * d i := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [this, hW j]; ring
    · refine le_trans ?_ hyS
      rw [sum_add_distrib, ← mul_sum]
      nlinarith [mul_nonneg hs hsum]

/-- On the common kernel of `k` linear forms there is a point of the cube whose largest value `t`
is taken at least `N + 1 - r` times. -/
theorem exists_flat_top {N k r : ℕ} (hk1 : 1 ≤ k) (hk : k < r) (hr : 2 * r ≤ N + 1)
    (L : Fin k → Fin N → ℝ) (t : ℝ) (ht : t = ((r : ℝ) - k) / (N - r + k)) :
    ∃ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) ∧ (∀ j, ∑ n, L j n * x n = 0) ∧ (∀ n, x n ≤ t) ∧
      N + 1 - r ≤ (univ.filter fun n => x n = t).card := by
  classical
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h2 : (k : ℝ) + 1 ≤ r := by exact_mod_cast hk
  have h3 : 2 * (r : ℝ) ≤ N + 1 := by exact_mod_cast hr
  have hden : (0 : ℝ) < N - r + k := by linarith
  have hN : (0 : ℝ) < N := by linarith
  have ht0 : 0 < t := by rw [ht]; exact div_pos (by linarith) hden
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hden]; linarith
  have hts : (1 + t) * (N - r + k) = N := by rw [ht]; field_simp; ring
  obtain ⟨y, hy, hyW, hyS, hyk⟩ := rounding L N (fun _ => ((N : ℝ) - r + k) / N)
    (fun _ => ⟨by positivity, by rw [div_le_one hN]; linarith⟩)
    ((card_le_univ _).trans (by simp))
  have hS : (N : ℝ) - r + k ≤ ∑ i, y i := by
    refine le_trans (le_of_eq ?_) hyS
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hones : N + 1 - r ≤ (univ.filter fun i => y i = 1).card := by
    by_contra hcon
    have hc : (univ.filter fun i => y i = 1).card + r ≤ N := by omega
    have hc' : ((univ.filter fun i => y i = 1).card : ℝ) + r ≤ N := by exact_mod_cast hc
    have hsplit : ∑ i, y i = ((univ.filter fun i => y i = 1).card : ℝ) +
        ∑ i ∈ univ.filter (fun i => 0 < y i ∧ y i < 1), y i := by
      rw [card_filter, sum_filter]
      push_cast
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases (hy i).1.eq_or_lt with h | h
      · simp [← h]
      · rcases (hy i).2.eq_or_lt with h' | h'
        · simp [h']
        · simp [h, h', h'.ne]
    have hyk' : ((univ.filter fun i => 0 < y i ∧ y i < 1).card : ℝ) ≤ k := by exact_mod_cast hyk
    rcases (univ.filter fun i => 0 < y i ∧ y i < 1).eq_empty_or_nonempty with he | he
    · rw [he, sum_empty] at hsplit
      linarith
    · have : ∑ i ∈ univ.filter (fun i => 0 < y i ∧ y i < 1), y i
          < ∑ i ∈ univ.filter (fun i => 0 < y i ∧ y i < 1), (1 : ℝ) :=
        sum_lt_sum_of_nonempty he fun i hi => by
          simp only [mem_filter, mem_univ, true_and] at hi
          exact hi.2
      rw [sum_const, nsmul_eq_mul, mul_one] at this
      linarith
  refine ⟨fun n => (1 + t) * y n - 1, fun n => ?_, fun j => ?_, fun n => ?_, ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith [(hy n).1, (hy n).2]
  · have e : ∑ n, L j n * ((1 + t) * y n - 1) = (1 + t) * ∑ n, L j n * y n - ∑ n, L j n := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun n _ => by ring
    rw [e, hyW j, ← sum_mul]
    have : (1 + t) * (((N : ℝ) - r + k) / N) = 1 := by rw [← mul_div_assoc, hts, div_self hN.ne']
    calc (1 + t) * ((∑ n, L j n) * (((N : ℝ) - r + k) / N)) - ∑ n, L j n
        = (∑ n, L j n) * ((1 + t) * (((N : ℝ) - r + k) / N)) - ∑ n, L j n := by ring
      _ = 0 := by rw [this]; ring
  · nlinarith [(hy n).2]
  · refine hones.trans (card_le_card fun n hn => ?_)
    simp only [mem_filter, mem_univ, true_and] at hn ⊢
    rw [hn]; ring

/-- **Order statistics.** A network with a bias-free first layer and second hidden layer of width `k`
approximates the `s`-th largest entry, `r ≤ s ≤ N + 1 - r`, on the cube with error at least
`(r - k) / (N - r + k)`. -/
theorem order_stat_law {N k r s : ℕ} {ι : Type*} [Fintype ι] (hk1 : 1 ≤ k) (hk : k < r)
    (hr : 2 * r ≤ N + 1) (hs1 : r ≤ s) (hs2 : s + r ≤ N + 1) (act : ℝ → ℝ) (c : ℝ)
    (hact : ∀ t, act t - act (-t) = c * t) (W₁ : ι → Fin N → ℝ) (W₂ : Fin k → ι → ℝ)
    (Φ : (Fin k → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) →
      |Φ (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n)) - rankVal s x| ≤ ε) :
    ((r : ℝ) - k) / (N - r + k) ≤ ε := by
  classical
  obtain ⟨x, hx1, hx0, hxt, hT⟩ := exists_flat_top hk1 hk hr
    (fun j n => ∑ l, W₂ j l * c * W₁ l n) _ rfl
  set t := ((r : ℝ) - k) / (N - r + k) with ht
  have heven : (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * (-x) n))
      = fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n) := by
    funext j
    have e : ∀ l, ∑ n, W₁ l n * (-x) n = -∑ n, W₁ l n * x n := fun l => by simp
    have h : ∑ l, W₂ j l * act (∑ n, W₁ l n * x n) - ∑ l, W₂ j l * act (∑ n, W₁ l n * (-x) n)
        = ∑ n, (∑ l, W₂ j l * c * W₁ l n) * x n := by
      simp only [e]
      rw [← sum_sub_distrib]
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [← mul_sub, hact, mul_sum, mul_sum]
      exact sum_congr rfl fun n _ => by ring
    linarith [hx0 j]
  have hup : t ≤ rankVal s x := by
    refine le_csSup ⟨t, fun a ha => ?_⟩ ?_
    · have h : 0 < (univ.filter fun i => a ≤ x i).card := lt_of_lt_of_le (by omega) ha
      obtain ⟨i, hi⟩ := card_pos.mp h
      exact (by simpa using hi : a ≤ x i).trans (hxt i)
    · refine le_trans (by omega : s ≤ N + 1 - r) (hT.trans (card_le_card fun i hi => ?_))
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hi.ge
  have hdown : rankVal s (-x) ≤ -t := by
    refine csSup_le ⟨-t, ?_⟩ fun a ha => ?_
    · have h : (univ.filter fun i => -t ≤ (-x) i) = univ :=
        filter_true_of_mem fun i _ => by simpa using hxt i
      simp only [Set.mem_ofPred_eq, h, card_univ, Fintype.card_fin]
      omega
    · have ha' : s ≤ (univ.filter fun i => a ≤ (-x) i).card := ha
      have hi : ((univ.filter fun i => a ≤ (-x) i) ∩ (univ.filter fun i => x i = t)).Nonempty := by
        by_contra h
        have hd := card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
        have hle := card_le_univ ((univ.filter fun i => a ≤ (-x) i) ∪ (univ.filter fun i => x i = t))
        rw [Fintype.card_fin] at hle
        omega
      obtain ⟨i, hi⟩ := hi
      simp only [mem_inter, mem_filter, mem_univ, true_and, Pi.neg_apply] at hi
      rw [← hi.2]; exact hi.1
  have e1 := hε x hx1
  have e2 := hε (-x) fun n => by simpa using hx1 n
  rw [heven] at e2
  rw [abs_le] at e1 e2
  linarith [e1.1, e2.2]

/-- The median of `N = 2 * m - 1` numbers. -/
theorem median_law {m k : ℕ} {ι : Type*} [Fintype ι] (hk1 : 1 ≤ k) (hk : k < m)
    (act : ℝ → ℝ) (c : ℝ) (hact : ∀ t, act t - act (-t) = c * t)
    (W₁ : ι → Fin (2 * m - 1) → ℝ) (W₂ : Fin k → ι → ℝ) (Φ : (Fin k → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin (2 * m - 1) → ℝ, (∀ n, |x n| ≤ 1) →
      |Φ (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n)) - rankVal m x| ≤ ε) :
    ((m : ℝ) - k) / (m + k - 1) ≤ ε := by
  have h := order_stat_law hk1 hk (by omega) le_rfl (by omega) act c hact W₁ W₂ Φ ε hε
  have e : (((2 * m - 1 : ℕ) : ℝ) - m + k) = m + k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rwa [e] at h

/-! ### A second lower bound, sharp when `k = m - 1` -/

/-- An injective `N × n` matrix has a nonzero `n × n` minor. -/
theorem exists_minor {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) (L : Matrix (Fin n) (Fin N) ℝ)
    (hL : L * A = 1) : ∃ J : Fin n → Fin N, (Matrix.of fun j => A (J j)).det ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.of fun i => ∑ j, L i j • A j := by
    rw [← hL]
    ext i l
    simp [Matrix.mul_apply, Finset.sum_apply]
  have h2 : (Matrix.of fun i => ∑ j, L i j • A j).det = 0 := by
    change Matrix.detRowAlternating.toMultilinearMap (fun i => ∑ j, L i j • A j) = 0
    rw [MultilinearMap.map_sum]
    refine sum_eq_zero fun r _ => ?_
    rw [MultilinearMap.map_smul_univ]
    have : Matrix.detRowAlternating.toMultilinearMap (fun i => A (r i)) = 0 := h r
    rw [this, smul_zero]
  rw [← h1, Matrix.det_one] at h2
  exact one_ne_zero h2

/-- In the column space of an injective `N × n` matrix there is a point of the cube with at least
`n` entries `≥ 1 / n` (take a minor of largest absolute value). -/
theorem max_minor_point {N n : ℕ} (hn : 0 < n) (A : Matrix (Fin N) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin N) ℝ) (hL : L * A = 1) :
    ∃ y : Fin n → ℝ, (∀ i, |A.mulVec y i| ≤ 1) ∧
      n ≤ (univ.filter fun i => 1 / (n : ℝ) ≤ A.mulVec y i).card := by
  classical
  obtain ⟨J₀, hJ₀⟩ := exists_minor A L hL
  have : Nonempty (Fin n → Fin N) := ⟨J₀⟩
  obtain ⟨J, hJ⟩ := Finite.exists_max fun J : Fin n → Fin N => |(Matrix.of fun j => A (J j)).det|
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j => A (J j) with hM
  have hd : M.det ≠ 0 := by
    have := (abs_pos.mpr hJ₀).trans_le (hJ J₀)
    exact abs_pos.mp this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let y : Fin n → ℝ := M⁻¹.mulVec fun _ => 1 / (n : ℝ)
  have hy : M.mulVec y = fun _ => 1 / (n : ℝ) := by
    simp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  have hyJ : ∀ j, A.mulVec y (J j) = 1 / (n : ℝ) := fun j => congrFun hy j
  refine ⟨y, fun i => ?_, ?_⟩
  · let c : Fin n → ℝ := Matrix.cramer M.transpose (A i)
    have hc : ∀ j, |c j| ≤ |M.det| := fun j => by
      have e : c j = (Matrix.of fun j' => A (Function.update J j i j')).det := by
        simp only [c]
        rw [Matrix.cramer_transpose_apply]
        congr 1
        ext j' l
        by_cases h : j' = j
        · subst h; simp
        · simp [h, hM]
      rw [e]
      exact hJ (Function.update J j i)
    have h1 : M.transpose.mulVec c = M.det • A i := by
      simp only [c]
      rw [Matrix.mulVec_cramer, Matrix.det_transpose]
    have h2 : M.det * A.mulVec y i = ∑ j, c j * (1 / (n : ℝ)) := by
      have e1 : M.det * A.mulVec y i = dotProduct (M.det • A i) y := by
        rw [smul_dotProduct, smul_eq_mul]; rfl
      rw [e1, ← h1, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hy]
      rfl
    have h3 : |M.det| * |A.mulVec y i| ≤ |M.det| * 1 := by
      rw [← abs_mul, h2]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |c j * (1 / (n : ℝ))| ≤ ∑ _j : Fin n, |M.det| * (1 / (n : ℝ)) := by
            refine sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hn')]
            exact mul_le_mul_of_nonneg_right (hc j) (one_div_pos.mpr hn').le
        _ = |M.det| * 1 := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    exact le_of_mul_le_mul_left h3 (abs_pos.mpr hd)
  · have hinj : Function.Injective J := fun a b hab => by
      by_contra hne
      exact hd (Matrix.det_zero_of_row_eq hne (show A (J a) = A (J b) by rw [hab]))
    calc n = (univ.image J).card := by rw [card_image_of_injective _ hinj]; simp
      _ ≤ _ := card_le_card fun i hi => by
          obtain ⟨j, _, rfl⟩ := mem_image.mp hi
          simp only [mem_filter, mem_univ, true_and]
          exact (hyJ j).ge

/-- On the common kernel of `k < N` linear forms there is a point of the cube with at least `N - k`
entries `≥ 1 / (N - k)`. -/
theorem exists_large_entries {N k : ℕ} (hk : k < N) (W : Fin k → Fin N → ℝ) :
    ∃ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) ∧ (∀ j, ∑ i, W j i * x i = 0) ∧
      N - k ≤ (univ.filter fun i => 1 / ((N - k : ℕ) : ℝ) ≤ x i).card := by
  classical
  let f : (Fin N → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.mulVecLin (Matrix.of W)
  have hker : N - k ≤ Module.finrank ℝ (LinearMap.ker f) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := Submodule.finrank_le (LinearMap.range f)
    simp only [Module.finrank_fin_fun] at h1 h2
    omega
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hker
  let g : (Fin (N - k) → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    (LinearMap.ker f).subtype.comp (Fintype.linearCombination ℝ v)
  have hg : Function.Injective g :=
    Subtype.val_injective.comp ((injective_iff_map_eq_zero (Fintype.linearCombination ℝ v)).mpr
      fun a ha => funext (Fintype.linearIndependent_iff.mp hv a
        (by simpa [Fintype.linearCombination_apply] using ha)))
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective g (LinearMap.ker_eq_bot.mpr hg)
  obtain ⟨y, hy1, hy2⟩ := max_minor_point (by omega) (LinearMap.toMatrix' g) (LinearMap.toMatrix' l)
    (by rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id])
  rw [LinearMap.toMatrix'_mulVec] at hy1 hy2
  refine ⟨g y, hy1, fun j => ?_, hy2⟩
  have h : f (g y) = 0 := (Fintype.linearCombination ℝ v y).2
  exact congrFun h j

/-- **Second bound for order statistics.** For `k < s ≤ N - k` the error for the `s`-th largest entry
is at least `1 / (N - k)`. -/
theorem order_stat_law' {N k s : ℕ} {ι : Type*} [Fintype ι] (hk : k < s) (hs : s + k ≤ N)
    (act : ℝ → ℝ) (c : ℝ) (hact : ∀ t, act t - act (-t) = c * t)
    (W₁ : ι → Fin N → ℝ) (W₂ : Fin k → ι → ℝ) (Φ : (Fin k → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) →
      |Φ (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n)) - rankVal s x| ≤ ε) :
    1 / ((N - k : ℕ) : ℝ) ≤ ε := by
  classical
  obtain ⟨x, hx1, hx0, hT⟩ := exists_large_entries (by omega) (fun j n => ∑ l, W₂ j l * c * W₁ l n)
  set t := 1 / ((N - k : ℕ) : ℝ) with ht
  have heven : (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * (-x) n))
      = fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n) := by
    funext j
    have e : ∀ l, ∑ n, W₁ l n * (-x) n = -∑ n, W₁ l n * x n := fun l => by simp
    have h : ∑ l, W₂ j l * act (∑ n, W₁ l n * x n) - ∑ l, W₂ j l * act (∑ n, W₁ l n * (-x) n)
        = ∑ n, (∑ l, W₂ j l * c * W₁ l n) * x n := by
      simp only [e]
      rw [← sum_sub_distrib]
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [← mul_sub, hact, mul_sum, mul_sum]
      exact sum_congr rfl fun n _ => by ring
    linarith [hx0 j]
  have hup : t ≤ rankVal s x := by
    refine le_csSup ⟨1, fun a ha => ?_⟩ ?_
    · have h : 0 < (univ.filter fun i => a ≤ x i).card := lt_of_lt_of_le (by omega) ha
      obtain ⟨i, hi⟩ := card_pos.mp h
      exact (by simpa using hi : a ≤ x i).trans (abs_le.mp (hx1 i)).2
    · exact le_trans (by omega : s ≤ N - k) hT
  have hdown : rankVal s (-x) ≤ -t := by
    refine csSup_le ⟨-1, ?_⟩ fun a ha => ?_
    · have h : (univ.filter fun i => -1 ≤ (-x) i) = univ :=
        filter_true_of_mem fun i _ => by simpa using (abs_le.mp (hx1 i)).2
      simp only [Set.mem_ofPred_eq, h, card_univ, Fintype.card_fin]
      omega
    · have ha' : s ≤ (univ.filter fun i => a ≤ (-x) i).card := ha
      have hi : ((univ.filter fun i => a ≤ (-x) i) ∩ (univ.filter fun i => t ≤ x i)).Nonempty := by
        by_contra h
        have hd := card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
        have hle := card_le_univ ((univ.filter fun i => a ≤ (-x) i) ∪ (univ.filter fun i => t ≤ x i))
        rw [Fintype.card_fin] at hle
        omega
      obtain ⟨i, hi⟩ := hi
      simp only [mem_inter, mem_filter, mem_univ, true_and, Pi.neg_apply] at hi
      linarith [hi.1, hi.2]
  have e1 := hε x hx1
  have e2 := hε (-x) fun n => by simpa using hx1 n
  rw [heven] at e2
  rw [abs_le] at e1 e2
  linarith [e1.1, e2.2]

/-- The median of `2 * k + 1` numbers with second width `k`, one less than the zero-error threshold:
the error is at least `1 / (k + 1)`. -/
theorem median_law_last {k : ℕ} {ι : Type*} [Fintype ι]
    (act : ℝ → ℝ) (c : ℝ) (hact : ∀ t, act t - act (-t) = c * t)
    (W₁ : ι → Fin (2 * k + 1) → ℝ) (W₂ : Fin k → ι → ℝ) (Φ : (Fin k → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin (2 * k + 1) → ℝ, (∀ n, |x n| ≤ 1) →
      |Φ (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n)) - rankVal (k + 1) x| ≤ ε) :
    1 / ((k : ℝ) + 1) ≤ ε := by
  have h := order_stat_law' (by omega) (by omega) act c hact W₁ W₂ Φ ε hε
  have e : 2 * k + 1 - k = k + 1 := by omega
  rw [e] at h
  exact_mod_cast h

#print axioms network_width_law
#print axioms network_width_law_ceil
#print axioms exact_max_width
#print axioms biased_width_law
#print axioms global_max_width
#print axioms order_stat_law
#print axioms median_law
#print axioms order_stat_law'
#print axioms median_law_last
