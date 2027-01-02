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

theorem move_to_boundary {ι : Type*} [Fintype ι] (z d : ι → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hne : ∃ i, d i ≠ 0) :
    ∃ s : ℝ, 0 ≤ s ∧ (∀ i, 0 ≤ z i + s * d i ∧ z i + s * d i ≤ 1) ∧
      ∃ i, d i ≠ 0 ∧ (z i + s * d i = 0 ∨ z i + s * d i = 1) := by
  classical
  let ρ : ι → ℝ := fun i => if 0 < d i then (1 - z i) / d i else z i / (-d i)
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

/-- More coordinates than linear forms: some nonzero vector on these coordinates is killed by all
the forms. -/
theorem exists_relation {ι κ : Type*} [Fintype ι] [Fintype κ] (W : κ → ι → ℝ) (A : Finset ι)
    (hA : Fintype.card κ < A.card) :
    ∃ d : ι → ℝ, (∃ i, d i ≠ 0) ∧ (∀ i, d i ≠ 0 → i ∈ A) ∧ ∀ j, ∑ i, W j i * d i = 0 := by
  classical
  let f : (A → ℝ) →ₗ[ℝ] (κ → ℝ) := Matrix.mulVecLin (Matrix.of fun j (a : A) => W j a)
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

/-- The entries of a table strictly between `0` and `1`. -/
noncomputable def frac {ι : Type*} [Fintype ι] (z : ι → ℝ) : Finset ι :=
  univ.filter fun e => 0 < z e ∧ z e < 1

theorem mem_frac {ι : Type*} [Fintype ι] (z : ι → ℝ) (e : ι) : e ∈ frac z ↔ 0 < z e ∧ z e < 1 := by
  simp [frac]

/-- If a table has more than `#(rows with fractional entries) + k * q` fractional entries, it can be
moved on these entries, keeping all row sums and `k` linear forms of each of the `q + 1` columns. -/
theorem table_direction {N k q : ℕ} (L : Fin k → Fin N → ℝ) (A : Finset (Fin N × Fin (q + 1)))
    (hA : (A.image Prod.fst).card + k * q < A.card) :
    ∃ d : Fin N × Fin (q + 1) → ℝ, (∃ e, d e ≠ 0) ∧ (∀ e, d e ≠ 0 → e ∈ A) ∧
      (∀ i, ∑ j, d (i, j) = 0) ∧ ∀ a j, ∑ i, L a i * d (i, j) = 0 := by
  classical
  let W : ({i // i ∈ A.image Prod.fst} ⊕ (Fin k × Fin q)) → Fin N × Fin (q + 1) → ℝ :=
    Sum.elim (fun i e => if e.1 = i.1 then 1 else 0)
      (fun c e => if e.2 = c.2.castSucc then L c.1 e.1 else 0)
  obtain ⟨d, hne, hsupp, hW⟩ := exists_relation W A (by
    simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using hA)
  have hrow : ∀ i, ∑ j, d (i, j) = 0 := by
    intro i
    by_cases hi : i ∈ A.image Prod.fst
    · have h := hW (Sum.inl ⟨i, hi⟩)
      rw [Fintype.sum_prod_type, sum_eq_single i] at h
      · simpa [W] using h
      · intro b _ hb
        simp [W, hb]
      · simp
    · refine sum_eq_zero fun j _ => ?_
      by_contra h
      exact hi (mem_image_of_mem Prod.fst (hsupp _ h))
  have hcol : ∀ a (j : Fin q), ∑ i, L a i * d (i, j.castSucc) = 0 := by
    intro a j
    have h := hW (Sum.inr (a, j))
    rw [Fintype.sum_prod_type] at h
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h
    simp [W, ite_mul]
  refine ⟨d, hne, hsupp, hrow, fun a j => ?_⟩
  have htot : ∑ j, ∑ i, L a i * d (i, j) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [← mul_sum, hrow i, mul_zero]
  refine Fin.lastCases ?_ (fun j => hcol a j) j
  rw [Fin.sum_univ_castSucc, sum_eq_zero fun j _ => hcol a j, zero_add] at htot
  exact htot

/-- Rounding a table to a vertex: afterwards few entries are strictly between `0` and `1`. -/
theorem table_rounding {N k q : ℕ} (L : Fin k → Fin N → ℝ) (n : ℕ) :
    ∀ z : Fin N × Fin (q + 1) → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) → (frac z).card ≤ n →
    ∃ y : Fin N × Fin (q + 1) → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧
      (∀ i, ∑ j, y (i, j) = ∑ j, z (i, j)) ∧
      (∀ a j, ∑ i, L a i * y (i, j) = ∑ i, L a i * z (i, j)) ∧
      (frac y).card ≤ ((frac y).image Prod.fst).card + k * q := by
  classical
  induction n with
  | zero => exact fun z hz h => ⟨z, hz, fun _ => rfl, fun _ _ => rfl, h.trans (Nat.zero_le _)⟩
  | succ n ih =>
    intro z hz hn
    by_cases hk : (frac z).card ≤ ((frac z).image Prod.fst).card + k * q
    · exact ⟨z, hz, fun _ => rfl, fun _ _ => rfl, hk⟩
    obtain ⟨d, hne, hsupp, hrow, hcol⟩ := table_direction L (frac z) (not_le.mp hk)
    obtain ⟨s, -, hbox, e₁, he₁, hhit⟩ := move_to_boundary z d hz hne
    have hlt : (frac fun e => z e + s * d e).card < (frac z).card := by
      refine card_lt_card ((ssubset_iff_of_subset fun e he => ?_).mpr ⟨e₁, hsupp _ he₁, ?_⟩)
      · by_cases h : d e = 0
        · rw [mem_frac] at he ⊢
          simpa [h] using he
        · exact hsupp e h
      · rw [mem_frac]
        rintro ⟨h1, h2⟩
        rcases hhit with h' | h' <;> linarith
    obtain ⟨y, hy, hyr, hyc, hyk⟩ := ih (fun e => z e + s * d e) hbox (by omega)
    refine ⟨y, hy, fun i => ?_, fun a j => ?_, hyk⟩
    · rw [hyr i, sum_add_distrib, ← mul_sum, hrow i, mul_zero, add_zero]
    · rw [hyc a j]
      simp only [mul_add, sum_add_distrib]
      have : ∑ i, L a i * (s * d (i, j)) = s * ∑ i, L a i * d (i, j) := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [this, hcol a j, mul_zero, add_zero]

/-- On the common kernel of `k` linear forms there is a point of the cube whose largest value
`p / (q - p)` is taken at least `N + 1 - r` times, as soon as `p * N + q * k < q * r + k`.
Proof: write the constant vector `p` as a sum of `q` points of the cube on which the forms agree,
and take a vertex of the polytope of all such decompositions. It has many zeros. -/
theorem exists_flat_top {N k r p q : ℕ} (hp : 1 ≤ p) (hpq : 2 * p ≤ q)
    (h : p * N + q * k < q * r + k) (L : Fin k → Fin N → ℝ) (t : ℝ)
    (ht : t = (p : ℝ) / (q - p)) :
    ∃ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) ∧ (∀ j, ∑ n, L j n * x n = 0) ∧ (∀ n, x n ≤ t) ∧
      N + 1 - r ≤ (univ.filter fun n => x n = t).card := by
  classical
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h2 : 2 * (p : ℝ) ≤ ((q' + 1 : ℕ) : ℝ) := by exact_mod_cast hpq
  set Q : ℝ := ((q' + 1 : ℕ) : ℝ) with hQ
  have hQ0 : 0 < Q := by linarith
  have hden : 0 < Q - p := by linarith
  have ht0 : 0 < t := by rw [ht]; exact div_pos (by linarith) hden
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hden]; linarith
  have htu : (1 + t) * (p / Q) = t := by rw [ht]; field_simp; ring
  obtain ⟨y, hy, hyr, hyc, hyk⟩ := table_rounding (q := q') L _ (fun _ => (p : ℝ) / Q)
    (fun _ => ⟨by positivity, by rw [div_le_one hQ0]; linarith⟩) le_rfl
  have hrow : ∀ i, ∑ j, y (i, j) = p := by
    intro i
    rw [hyr i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hQ]
    field_simp
  -- each row has at most `p` ones, and fewer if it has a fractional entry
  have hones : ∀ i, (univ.filter fun j => y (i, j) = 1).card
      + (if i ∈ (frac y).image Prod.fst then 1 else 0) ≤ p := by
    intro i
    have hle : ∀ j, (if y (i, j) = 1 then (1 : ℝ) else 0) ≤ y (i, j) := by
      intro j
      split_ifs with h'
      · exact h'.ge
      · exact (hy (i, j)).1
    have hc : ((univ.filter fun j => y (i, j) = 1).card : ℝ)
        = ∑ j, if y (i, j) = 1 then (1 : ℝ) else 0 := by
      rw [card_filter]; push_cast; rfl
    split_ifs with hi
    · obtain ⟨⟨i', j⟩, he, rfl⟩ := mem_image.mp hi
      rw [mem_frac] at he
      have hlt : ((univ.filter fun j => y (i', j) = 1).card : ℝ) < p := by
        rw [hc, ← hrow i']
        refine sum_lt_sum (fun j _ => hle j) ⟨j, mem_univ _, ?_⟩
        rw [if_neg he.2.ne]
        exact he.1
      have : (univ.filter fun j => y (i', j) = 1).card < p := by exact_mod_cast hlt
      exact this
    · have : ((univ.filter fun j => y (i, j) = 1).card : ℝ) ≤ p := by
        rw [hc, ← hrow i]
        exact sum_le_sum fun j _ => hle j
      have : (univ.filter fun j => y (i, j) = 1).card ≤ p := by exact_mod_cast this
      simpa using this
  have hO : (univ.filter fun e => y e = 1).card + ((frac y).image Prod.fst).card ≤ N * p := by
    have e1 : (univ.filter fun e => y e = 1).card
        = ∑ i, (univ.filter fun j => y (i, j) = 1).card := by
      simp only [card_filter]
      rw [Fintype.sum_prod_type]
    have e2 : ((frac y).image Prod.fst).card
        = ∑ i, if i ∈ (frac y).image Prod.fst then 1 else 0 := by
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
    rw [e1, e2, ← sum_add_distrib]
    refine (sum_le_sum fun i _ => hones i).trans ?_
    simp
  have hsplit : (univ.filter fun e => y e = 0).card + (univ.filter fun e => y e = 1).card
      + (frac y).card = N * (q' + 1) := by
    have e3 : N * (q' + 1) = ∑ _e : Fin N × Fin (q' + 1), 1 := by simp
    rw [e3, frac, card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rcases (hy e).1.eq_or_lt with h' | h'
    · simp [← h']
    · rcases (hy e).2.eq_or_lt with h'' | h''
      · simp [h'']
      · simp [h', h'', h'.ne', h''.ne]
  -- some column has many zeros
  obtain ⟨j, hj⟩ : ∃ j, N + 1 - r ≤ (univ.filter fun i => y (i, j) = 0).card := by
    by_contra hcon
    push Not at hcon
    have hr : r ≤ N := by
      have := hcon 0
      omega
    have e4 : (univ.filter fun e => y e = 0).card
        = ∑ j, (univ.filter fun i => y (i, j) = 0).card := by
      simp only [card_filter]
      rw [Fintype.sum_prod_type_right]
    have e5 : (univ.filter fun e => y e = 0).card ≤ (q' + 1) * (N - r) := by
      rw [e4]
      refine (sum_le_sum fun j _ => (by have := hcon j; omega :
        (univ.filter fun i => y (i, j) = 0).card ≤ N - r)).trans ?_
      simp
    obtain ⟨c, rfl⟩ : ∃ c, N = r + c := ⟨N - r, by omega⟩
    have e6 : r + c - r = c := by omega
    rw [e6] at e5
    nlinarith
  refine ⟨fun n => t - (1 + t) * y (n, j), fun n => ?_, fun a => ?_, fun n => ?_, ?_⟩
  · have := hy (n, j)
    rw [abs_le]
    constructor <;> nlinarith
  · have e : ∑ n, L a n * (t - (1 + t) * y (n, j))
        = t * ∑ n, L a n - (1 + t) * ∑ n, L a n * y (n, j) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun n _ => by ring
    rw [e, hyc a j, ← sum_mul]
    calc t * ∑ n, L a n - (1 + t) * ((∑ n, L a n) * (p / Q))
        = (∑ n, L a n) * (t - (1 + t) * (p / Q)) := by ring
      _ = 0 := by rw [htu]; ring
  · nlinarith [(hy (n, j)).1]
  · refine hj.trans (card_le_card fun n hn => ?_)
    simp only [mem_filter, mem_univ, true_and] at hn ⊢
    rw [hn]; ring

/-- **Order statistics.** A network with a bias-free first layer and second hidden layer of width `k`
approximates the `s`-th largest entry, `r ≤ s ≤ N + 1 - r`, on the cube with error at least
`p / (q - p)` whenever `p * N + q * k < q * r + k` and `2 * p ≤ q`. -/
theorem order_stat_bound {N k r s p q : ℕ} {ι : Type*} [Fintype ι] (hp : 1 ≤ p) (hpq : 2 * p ≤ q)
    (h : p * N + q * k < q * r + k) (hr1 : 1 ≤ r)
    (hs1 : r ≤ s) (hs2 : s + r ≤ N + 1) (act : ℝ → ℝ) (c : ℝ)
    (hact : ∀ t, act t - act (-t) = c * t) (W₁ : ι → Fin N → ℝ) (W₂ : Fin k → ι → ℝ)
    (Φ : (Fin k → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) →
      |Φ (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n)) - rankVal s x| ≤ ε) :
    (p : ℝ) / (q - p) ≤ ε := by
  classical
  obtain ⟨x, hx1, hx0, hxt, hT⟩ := exists_flat_top hp hpq h
    (fun j n => ∑ l, W₂ j l * c * W₁ l n) _ rfl
  set t := (p : ℝ) / (q - p) with ht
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

/-- The bound with `p / q = (r - k) / N`. -/
theorem order_stat_law {N k r s : ℕ} {ι : Type*} [Fintype ι] (hk1 : 1 ≤ k) (hk : k < r)
    (hr : 2 * r ≤ N + 1) (hs1 : r ≤ s) (hs2 : s + r ≤ N + 1)
    (act : ℝ → ℝ) (c : ℝ) (hact : ∀ t, act t - act (-t) = c * t)
    (W₁ : ι → Fin N → ℝ) (W₂ : Fin k → ι → ℝ) (Φ : (Fin k → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) →
      |Φ (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n)) - rankVal s x| ≤ ε) :
    ((r : ℝ) - k) / (N - r + k) ≤ ε := by
  obtain ⟨g, rfl⟩ : ∃ g, r = k + g := ⟨r - k, by omega⟩
  have h := order_stat_bound (p := g) (q := N) (by omega) (by omega) (by nlinarith)
    (by omega) hs1 hs2 act c hact W₁ W₂ Φ ε hε
  have e : (((k + g : ℕ) : ℝ) - k) / (N - ((k + g : ℕ) : ℝ) + k) = (g : ℝ) / (N - g) := by
    push_cast
    congr 1 <;> ring
  rw [e]
  exact h

/-- **Median.** For `N = 2 * m - 1` inputs and `p < q` with `p * N ≤ q * (m - k) + k - 1` the error is
at least `p / (q - p)`. The best choice of `p` and `q` gives the exact error (see the paper). -/
theorem median_exact {m k p q : ℕ} {ι : Type*} [Fintype ι] (hk1 : 1 ≤ k) (hk : k < m) (hp : 1 ≤ p)
    (hpq : p < q) (h : p * (2 * m - 1) ≤ q * (m - k) + k - 1)
    (act : ℝ → ℝ) (c : ℝ) (hact : ∀ t, act t - act (-t) = c * t)
    (W₁ : ι → Fin (2 * m - 1) → ℝ) (W₂ : Fin k → ι → ℝ) (Φ : (Fin k → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin (2 * m - 1) → ℝ, (∀ n, |x n| ≤ 1) →
      |Φ (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n)) - rankVal m x| ≤ ε) :
    (p : ℝ) / (q - p) ≤ ε := by
  obtain ⟨g, rfl⟩ : ∃ g, m = k + g := ⟨m - k, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e1 : k' + 1 + g - (k' + 1) = g := by omega
  have e2 : 2 * (k' + 1 + g) - 1 = 2 * k' + 2 * g + 1 := by omega
  have h' : p * (2 * k' + 2 * g + 1) ≤ q * g + k' := by
    rw [e1, e2] at h
    omega
  have h2 : 2 * p ≤ q := by
    by_contra hc
    have hc' : q + 1 ≤ 2 * p := by omega
    have h3 := Nat.mul_le_mul_right (2 * k' + 2 * g + 1) hc'
    nlinarith [Nat.zero_le (q * k')]
  exact order_stat_bound hp h2 (by rw [e2]; nlinarith) (by omega) le_rfl (by omega)
    act c hact W₁ W₂ Φ ε hε

/-- Closed form of a special case: the error for the median is at least
`1 / (1 + ⌊(m - 1) / (m - k)⌋)`. -/
theorem median_floor {m k : ℕ} {ι : Type*} [Fintype ι] (hk1 : 1 ≤ k) (hk : k < m)
    (act : ℝ → ℝ) (c : ℝ) (hact : ∀ t, act t - act (-t) = c * t)
    (W₁ : ι → Fin (2 * m - 1) → ℝ) (W₂ : Fin k → ι → ℝ) (Φ : (Fin k → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin (2 * m - 1) → ℝ, (∀ n, |x n| ≤ 1) →
      |Φ (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n)) - rankVal m x| ≤ ε) :
    1 / (1 + (((m - 1) / (m - k) : ℕ) : ℝ)) ≤ ε := by
  have hlt := Nat.lt_mul_div_succ (m - 1) (by omega : 0 < m - k)
  generalize (m - 1) / (m - k) = X at hlt ⊢
  have hmul : (2 + X) * (m - k) = (m - k) * (X + 1) + (m - k) := by ring
  have h := median_exact (p := 1) (q := 2 + X) hk1 hk le_rfl (by omega)
    (by omega) act c hact W₁ W₂ Φ ε hε
  have e : (((2 + X : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 1 + (X : ℝ) := by
    push_cast; ring
  rw [e] at h
  simpa using h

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

/-- **Second bound for order statistics.** For `k < s ≤ N - k` the error for the `s`-th largest entry
is at least `1 / (N - k)`. -/
theorem order_stat_law' {N k s : ℕ} {ι : Type*} [Fintype ι] (hk : k < s) (hs : s + k ≤ N)
    (act : ℝ → ℝ) (c : ℝ) (hact : ∀ t, act t - act (-t) = c * t)
    (W₁ : ι → Fin N → ℝ) (W₂ : Fin k → ι → ℝ) (Φ : (Fin k → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) →
      |Φ (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n)) - rankVal s x| ≤ ε) :
    1 / ((N - k : ℕ) : ℝ) ≤ ε := by
  have hmul : (N - k + 1) * (k + 1) = (N - k + 1) * k + (N - k + 1) := by ring
  have h := order_stat_bound (r := k + 1) (p := 1) (q := N - k + 1) le_rfl (by omega) (by omega)
    (by omega) hk (by omega) act c hact W₁ W₂ Φ ε hε
  simpa using h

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

/-! ### One proof for the maximum and other small ranks

The same table, with `p = 1`, gives a second proof of the bound for the maximum (`s = 1` below). It
uses neither Tverberg's theorem nor the matrix inequality. -/

/-- On the common kernel of `k` linear forms there is a point of the cube with at least `s` entries
equal to `1` and no entry below `-1 / (q - 1)`. -/
theorem exists_ones {N k q s : ℕ} (hq : 2 ≤ q) (h : q * (k + s) < N + k + q)
    (L : Fin k → Fin N → ℝ) :
    ∃ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) ∧ (∀ j, ∑ n, L j n * x n = 0) ∧
      (∀ n, -(1 / ((q : ℝ) - 1)) ≤ x n) ∧ s ≤ (univ.filter fun n => x n = 1).card := by
  classical
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hq' : (1 : ℝ) ≤ q' := by exact_mod_cast (by omega : 1 ≤ q')
  have hQ : ((q' + 1 : ℕ) : ℝ) = (q' : ℝ) + 1 := by push_cast; ring
  obtain ⟨y, hy, hyr, hyc, hyk⟩ := table_rounding (q := q') L _ (fun _ => 1 / ((q' : ℝ) + 1))
    (fun _ => ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩) le_rfl
  have hrow : ∀ i, ∑ j, y (i, j) = 1 := by
    intro i
    rw [hyr i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hQ]
    field_simp
  -- a row has an entry `1`, or at least two fractional entries
  have hcount : ∀ i, 1 + (if i ∈ (frac y).image Prod.fst then 1 else 0)
      ≤ (univ.filter fun j => y (i, j) = 1).card
        + (univ.filter fun j => 0 < y (i, j) ∧ y (i, j) < 1).card := by
    intro i
    have hle : ∀ j, y (i, j) ≤ (if y (i, j) = 1 then (1 : ℝ) else 0)
        + (if 0 < y (i, j) ∧ y (i, j) < 1 then 1 else 0) := by
      intro j
      rcases (hy (i, j)).1.eq_or_lt with h' | h'
      · simp [← h']
      · rcases (hy (i, j)).2.eq_or_lt with h'' | h''
        · simp [h'']
        · simp [h', h'', h''.ne, h''.le]
    have hc : (((univ.filter fun j => y (i, j) = 1).card
        + (univ.filter fun j => 0 < y (i, j) ∧ y (i, j) < 1).card : ℕ) : ℝ)
        = ∑ j, ((if y (i, j) = 1 then (1 : ℝ) else 0)
          + (if 0 < y (i, j) ∧ y (i, j) < 1 then 1 else 0)) := by
      rw [card_filter, card_filter, sum_add_distrib]; push_cast; rfl
    split_ifs with hi
    · obtain ⟨⟨i', j⟩, he, rfl⟩ := mem_image.mp hi
      rw [mem_frac] at he
      have hlt : (1 : ℝ) < (((univ.filter fun j => y (i', j) = 1).card
          + (univ.filter fun j => 0 < y (i', j) ∧ y (i', j) < 1).card : ℕ) : ℝ) := by
        rw [hc]
        calc (1 : ℝ) = ∑ j, y (i', j) := (hrow i').symm
          _ < _ := sum_lt_sum (fun j _ => hle j) ⟨j, mem_univ _, by simp [he.1, he.2, he.2.ne]⟩
      have : 1 < (univ.filter fun j => y (i', j) = 1).card
          + (univ.filter fun j => 0 < y (i', j) ∧ y (i', j) < 1).card := by exact_mod_cast hlt
      exact this
    · have : (1 : ℝ) ≤ (((univ.filter fun j => y (i, j) = 1).card
          + (univ.filter fun j => 0 < y (i, j) ∧ y (i, j) < 1).card : ℕ) : ℝ) := by
        rw [hc]
        calc (1 : ℝ) = ∑ j, y (i, j) := (hrow i).symm
          _ ≤ _ := sum_le_sum fun j _ => hle j
      have : 1 ≤ (univ.filter fun j => y (i, j) = 1).card
          + (univ.filter fun j => 0 < y (i, j) ∧ y (i, j) < 1).card := by exact_mod_cast this
      simpa using this
  have hO : N + ((frac y).image Prod.fst).card
      ≤ (univ.filter fun e => y e = 1).card + (frac y).card := by
    have e1 : (univ.filter fun e => y e = 1).card
        = ∑ i, (univ.filter fun j => y (i, j) = 1).card := by
      simp only [card_filter]
      rw [Fintype.sum_prod_type]
    have e2 : ((frac y).image Prod.fst).card
        = ∑ i, if i ∈ (frac y).image Prod.fst then 1 else 0 := by
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
    have e3 : (frac y).card = ∑ i, (univ.filter fun j => 0 < y (i, j) ∧ y (i, j) < 1).card := by
      simp only [frac, card_filter]
      rw [Fintype.sum_prod_type]
    have h5 := sum_le_sum fun i (_ : i ∈ univ) => hcount i
    rw [sum_add_distrib, sum_add_distrib, ← e1, ← e2, ← e3, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at h5
    exact h5
  obtain ⟨j, hj⟩ : ∃ j, s ≤ (univ.filter fun i => y (i, j) = 1).card := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by have := hcon 0; omega⟩
    have e4 : (univ.filter fun e => y e = 1).card
        = ∑ j, (univ.filter fun i => y (i, j) = 1).card := by
      simp only [card_filter]
      rw [Fintype.sum_prod_type_right]
    have e5 : (univ.filter fun e => y e = 1).card ≤ (q' + 1) * s' := by
      rw [e4]
      refine (sum_le_sum fun j _ => (by have := hcon j; omega :
        (univ.filter fun i => y (i, j) = 1).card ≤ s')).trans ?_
      simp
    nlinarith
  have hq0 : (0 : ℝ) < q' := by linarith
  have e1 : ((q' + 1 : ℕ) : ℝ) - 1 = q' := by rw [hQ]; ring
  rw [e1]
  have hlow : ∀ n, -(1 / (q' : ℝ)) ≤ (((q' : ℝ) + 1) * y (n, j) - 1) / q' := by
    intro n
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by nlinarith [(hy (n, j)).1]) hq0.le
  refine ⟨fun n => (((q' : ℝ) + 1) * y (n, j) - 1) / q', fun n => ?_, fun a => ?_, hlow, ?_⟩
  · rw [abs_le]
    constructor
    · rw [le_div_iff₀ hq0]; nlinarith [(hy (n, j)).1]
    · rw [div_le_one hq0]; nlinarith [(hy (n, j)).2]
  · have e : ∑ n, L a n * ((((q' : ℝ) + 1) * y (n, j) - 1) / q')
        = (((q' : ℝ) + 1) * ∑ n, L a n * y (n, j) - ∑ n, L a n) / q' := by
      rw [mul_sum, ← sum_sub_distrib, sum_div]; exact sum_congr rfl fun n _ => by ring
    rw [e, hyc a j, ← sum_mul]
    have : ((q' : ℝ) + 1) * ((∑ n, L a n) * (1 / ((q' : ℝ) + 1))) = ∑ n, L a n := by field_simp
    rw [this, sub_self, zero_div]
  · refine hj.trans (card_le_card fun n hn => ?_)
    simp only [mem_filter, mem_univ, true_and] at hn ⊢
    rw [hn]; field_simp; ring

/-- **Small ranks.** The error for the `s`-th largest entry is at least `(q - 2) / (2 * q - 2)` if
`q * (k + s - 1) < N + k`. For the maximum, `s = 1`, this says `k * (q - 1) < N`. -/
theorem rank_law {N k q s : ℕ} {ι : Type*} [Fintype ι] (hq : 2 ≤ q) (hs : 1 ≤ s) (hsN : s ≤ N)
    (h : q * (k + s) < N + k + q) (act : ℝ → ℝ) (c : ℝ)
    (hact : ∀ t, act t - act (-t) = c * t) (W₁ : ι → Fin N → ℝ) (W₂ : Fin k → ι → ℝ)
    (Φ : (Fin k → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) →
      |Φ (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n)) - rankVal s x| ≤ ε) :
    ((q : ℝ) - 2) / (2 * q - 2) ≤ ε := by
  classical
  obtain ⟨x, hx1, hx0, hxt, hT⟩ := exists_ones hq h (fun j n => ∑ l, W₂ j l * c * W₁ l n)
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
  have hup : 1 ≤ rankVal s x := by
    refine le_csSup ⟨1, fun a ha => ?_⟩ ?_
    · have h : 0 < (univ.filter fun i => a ≤ x i).card := lt_of_lt_of_le (by omega) ha
      obtain ⟨i, hi⟩ := card_pos.mp h
      exact (by simpa using hi : a ≤ x i).trans (abs_le.mp (hx1 i)).2
    · refine hT.trans (card_le_card fun i hi => ?_)
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hi.ge
  have hdown : rankVal s (-x) ≤ 1 / ((q : ℝ) - 1) := by
    refine csSup_le ⟨-1, ?_⟩ fun a ha => ?_
    · have h : (univ.filter fun i => -1 ≤ (-x) i) = univ :=
        filter_true_of_mem fun i _ => by simpa using (abs_le.mp (hx1 i)).2
      simp only [Set.mem_ofPred_eq, h, card_univ, Fintype.card_fin]
      omega
    · have h : 0 < (univ.filter fun i => a ≤ (-x) i).card := lt_of_lt_of_le (by omega) ha
      obtain ⟨i, hi⟩ := card_pos.mp h
      have hi' : a ≤ -x i := by simpa using hi
      linarith [hxt i]
  have e1 := hε x hx1
  have e2 := hε (-x) fun n => by simpa using hx1 n
  rw [heven] at e2
  rw [abs_le] at e1 e2
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have e3 : ((q : ℝ) - 2) / (2 * q - 2) = (1 - 1 / ((q : ℝ) - 1)) / 2 := by
    have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have h2 : 2 * (q : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [e3]
  linarith [e1.1, e2.2]

/-! ### The best bound equals the best block network

The networks that match `median_exact` split the inputs into `k` blocks of sizes `n j` and have error
at most `max_j g j / (n j - g j)`, where `∑ n j = N` and `∑ g j = m - k`. Here we prove that the best
choice of blocks gives the same number as the best choice of `p, q` in `median_exact`. -/

/-- Euclid's algorithm on `a * (n, g) + b * (n', g')`, where `(n', g')` is steeper than `P / Q`, and
`(n, g)` is not. -/
theorem euclid_walk {k N G P Q : ℕ} (hGN : G * Q ≤ P * N)
    (hbest : ∀ α β : ℕ, α < β → P * β < α * Q → G * β + k ≤ N * α) (s : ℕ) :
    ∀ n g n' g' a b : ℕ, a + b ≤ s → 1 ≤ n → g < n → g' ≤ n' → n * g' = g * n' + 1 →
      N = a * n + b * n' → G = a * g + b * g' → g * Q ≤ P * n → P * n' < g' * Q → k ≤ a → 1 ≤ k →
      ∃ n₁ g₁ n₂ g₂ c d : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ g₁ * Q ≤ P * n₁ ∧ g₂ * Q ≤ P * n₂ ∧ k ≤ c + d ∧
        N = c * n₁ + d * n₂ ∧ G = c * g₁ + d * g₂ := by
  induction s with
  | zero => intro n g n' g' a b h; intros; omega
  | succ s ih =>
    intro n g n' g' a b hs hn hg hg' hdet hN hG hgood hbad hka hk1
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact ⟨n, g, n, g, a, 0, hn, hn, hgood, hgood, by omega, by simpa using hN, by simpa using hG⟩
    rcases Nat.lt_or_ge b a with hab | hab
    · obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
      have hN' : N = c * n + b * (n + n') := by rw [hN]; ring
      have hG' : G = c * g + b * (g + g') := by rw [hG]; ring
      rcases Nat.lt_or_ge (P * (n + n')) ((g + g') * Q) with h | h
      · have hdet' : n * (g + g') = g * (n + n') + 1 := by nlinarith
        have hc := hbest (g + g') (n + n') (by omega) h
        have e : N * (g + g') = G * (n + n') + c := by
          rw [hN', hG']
          calc (c * n + b * (n + n')) * (g + g')
              = c * (n * (g + g')) + b * (n + n') * (g + g') := by ring
            _ = (c * g + b * (g + g')) * (n + n') + c := by rw [hdet']; ring
        exact ih n g (n + n') (g + g') c b (by omega) hn hg (by omega) hdet' hN' hG' hgood h
          (by omega) hk1
      · exact ⟨n, g, n + n', g + g', c, b, hn, by omega, hgood, h, by omega, hN', hG'⟩
    · obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
      have hN' : N = a * (n + n') + c * n' := by rw [hN]; ring
      have hG' : G = a * (g + g') + c * g' := by rw [hG]; ring
      have hdet' : (n + n') * g' = (g + g') * n' + 1 := by nlinarith
      refine ih (n + n') (g + g') n' g' a c (by omega) (by omega) (by omega) hg' hdet' hN' hG' ?_
        hbad hka hk1
      by_contra h
      have h1 : P * (n + n') + 1 ≤ (g + g') * Q := by omega
      have h2 := Nat.mul_le_mul_left a h1
      have h3 := Nat.mul_le_mul_left c hbad.le
      rw [hN', hG'] at hGN
      nlinarith

/-- Merge `c` copies of one piece and `d` copies of another into exactly `k` blocks. -/
theorem merge_blocks {P Q n₁ g₁ n₂ g₂ : ℕ} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) (hg1 : g₁ * Q ≤ P * n₁)
    (hg2 : g₂ * Q ≤ P * n₂) (k : ℕ) : ∀ c d : ℕ, k + 1 ≤ c + d →
    ∃ n g : Fin (k + 1) → ℕ, (∀ j, 1 ≤ n j) ∧ (∀ j, g j * Q ≤ P * n j) ∧
      ∑ j, n j = c * n₁ + d * n₂ ∧ ∑ j, g j = c * g₁ + d * g₂ := by
  induction k with
  | zero =>
    intro c d h
    refine ⟨fun _ => c * n₁ + d * n₂, fun _ => c * g₁ + d * g₂, fun _ => ?_, fun _ => ?_,
      by simp, by simp⟩
    · show 1 ≤ c * n₁ + d * n₂
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · have := Nat.mul_le_mul (by omega : 1 ≤ d) h2
        omega
      · have := Nat.mul_le_mul hc h1
        omega
    · have e1 := Nat.mul_le_mul_left c hg1
      have e2 := Nat.mul_le_mul_left d hg2
      nlinarith
  | succ k ih =>
    intro c d h
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      obtain ⟨n, g, a1, a2, a3, a4⟩ := ih 0 d (by omega)
      refine ⟨Fin.cons n₂ n, Fin.cons g₂ g, Fin.cases h2 a1, Fin.cases hg2 a2, ?_, ?_⟩
      · rw [Fin.sum_cons, a3]; ring
      · rw [Fin.sum_cons, a4]; ring
    · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      obtain ⟨n, g, a1, a2, a3, a4⟩ := ih c d (by omega)
      refine ⟨Fin.cons n₁ n, Fin.cons g₁ g, Fin.cases h1 a1, Fin.cases hg1 a2, ?_, ?_⟩
      · rw [Fin.sum_cons, a3]; ring
      · rw [Fin.sum_cons, a4]; ring

/-- Every choice of blocks is at least as bad as every admissible `p / (q - p)`. -/
theorem blocks_ge {N G k p q : ℕ} (hpq : p < q) (h : N * p < G * q + k)
    (n g : Fin k → ℕ) (hg : ∀ j, g j < n j) (hn : ∑ j, n j = N) (hG : ∑ j, g j = G) :
    ∃ j, (p : ℝ) / (q - p) ≤ (g j : ℝ) / (n j - g j) := by
  by_contra hcon
  push Not at hcon
  have hlt : ∀ j, g j * q + 1 ≤ n j * p := by
    intro j
    have h1 : (0 : ℝ) < q - p := by
      have : (p : ℝ) < q := by exact_mod_cast hpq
      linarith
    have h2 : (0 : ℝ) < n j - g j := by
      have : (g j : ℝ) < n j := by exact_mod_cast hg j
      linarith
    have h3 := hcon j
    rw [div_lt_div_iff₀ h2 h1] at h3
    have h4 : (g j : ℝ) * q < n j * p := by nlinarith
    exact_mod_cast h4
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => hlt j
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, hn, hG] at hsum
  simp at hsum
  omega

/-- Some choice of blocks is as good as the best admissible `p / (q - p)`. Together with `blocks_ge`
and `median_exact` (where `N = 2 * m - 1`, `G = m - k`) this identifies the error of the best block
network with the lower bound that holds for all networks. -/
theorem blocks_le {N G k : ℕ} (hk : 1 ≤ k) (hG : 1 ≤ G) (hN : 2 * G + k ≤ N + 1) :
    ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ N * p < G * q + k ∧ ∃ n g : Fin k → ℕ, (∀ j, g j < n j) ∧
      ∑ j, n j = N ∧ ∑ j, g j = G ∧ ∀ j, (g j : ℝ) / (n j - g j) ≤ (p : ℝ) / (q - p) := by
  classical
  let T : Finset (ℕ × ℕ) := (range (N + 1) ×ˢ range (N + 1)).filter fun e =>
    1 ≤ e.1 ∧ e.1 < e.2 ∧ N * e.1 < G * e.2 + k
  have hT : (G, N) ∈ T := by
    simp only [T, mem_filter, mem_product, mem_range]
    refine ⟨⟨by omega, by omega⟩, hG, by omega, ?_⟩
    rw [mul_comm]; omega
  obtain ⟨⟨P, Q⟩, hPQ, hmax⟩ := exists_max_image T (fun e => (e.1 : ℚ) / e.2) ⟨_, hT⟩
  simp only [T, mem_filter, mem_product, mem_range] at hPQ
  obtain ⟨⟨-, hQN⟩, hP1, hPQ1, hadm⟩ := hPQ
  have hmax' : ∀ α β : ℕ, 1 ≤ α → α < β → β ≤ N → N * α < G * β + k → α * Q ≤ P * β := by
    intro α β h1 h2 h3 h4
    have h := hmax (α, β) (by
      simp only [T, mem_filter, mem_product, mem_range]
      exact ⟨⟨by omega, by omega⟩, h1, h2, h4⟩)
    have hb : (0 : ℚ) < β := by exact_mod_cast (by omega : 0 < β)
    have hq : (0 : ℚ) < Q := by exact_mod_cast (by omega : 0 < Q)
    simp only at h
    rw [div_le_div_iff₀ hb hq] at h
    exact_mod_cast h
  have hGN : G * Q ≤ P * N := hmax' G N hG (by omega) le_rfl (by rw [mul_comm]; omega)
  have hbest : ∀ α β : ℕ, α < β → P * β < α * Q → G * β + k ≤ N * α := by
    intro α β
    induction β using Nat.strong_induction_on generalizing α with
    | _ β ih =>
      intro h1 h2
      by_contra h3
      have h3 : N * α < G * β + k := not_le.mp h3
      have hα : 1 ≤ α := by
        rcases Nat.eq_zero_or_pos α with rfl | h
        · simp at h2
        · exact h
      rcases Nat.lt_or_ge N β with hβ | hβ
      · -- subtract `(G, N)`: this keeps `N * α - G * β` and makes the slope larger
        have h4 : G * β < N * α := by
          have e1 : N * (P * β) < N * (α * Q) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
          have e2 := Nat.mul_le_mul_right β hGN
          have e3 : Q * (G * β) < Q * (N * α) := by nlinarith
          exact lt_of_mul_lt_mul_left e3 (Nat.zero_le _)
        have h5 : G < α := by
          have e1 := Nat.mul_le_mul_left G hβ.le
          have e2 : N * G < N * α := by nlinarith
          exact lt_of_mul_lt_mul_left e2 (Nat.zero_le _)
        obtain ⟨α', rfl⟩ : ∃ α', α = G + α' := ⟨α - G, by omega⟩
        obtain ⟨β', rfl⟩ : ∃ β', β = N + β' := ⟨β - N, by omega⟩
        have h6 : N * α' < G * β' + k := by nlinarith
        have h7 : P * β' < α' * Q := by nlinarith
        have h8 : α' < β' := by
          by_contra hc
          have e1 := Nat.mul_le_mul_left N (not_lt.mp hc)
          have e2 : (G + k) * β' ≤ N * β' := Nat.mul_le_mul_right _ (by omega)
          have e3 : k * 1 ≤ k * β' := Nat.mul_le_mul_left k (by omega)
          nlinarith
        exact absurd h6 (not_lt.mpr (ih β' (by omega) α' h8 h7))
      · exact absurd (hmax' α β hα h1 hβ h3) (not_le.mpr h2)
  obtain ⟨n₁, g₁, n₂, g₂, c, d, a1, a2, a3, a4, a5, a6, a7⟩ :=
    euclid_walk hGN hbest (N - G + G) 1 0 1 1 (N - G) G le_rfl le_rfl (by omega) le_rfl
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, g, b1, b2, b3, b4⟩ := merge_blocks a1 a2 a3 a4 k' c d a5
  have hlt : ∀ j, g j < n j := by
    intro j
    by_contra hc
    have e1 := Nat.mul_le_mul_right Q (not_lt.mp hc)
    have e2 : P * n j < Q * n j := Nat.mul_lt_mul_of_pos_right hPQ1 (b1 j)
    have e3 := b2 j
    nlinarith
  refine ⟨P, Q, hP1, hPQ1, hadm, n, g, hlt, by rw [b3, a6], by rw [b4, a7], fun j => ?_⟩
  have h1 : (0 : ℝ) < Q - P := by
    have : (P : ℝ) < Q := by exact_mod_cast hPQ1
    linarith
  have h2 : (0 : ℝ) < n j - g j := by
    have : (g j : ℝ) < n j := by exact_mod_cast hlt j
    linarith
  have h3 : (g j : ℝ) * Q ≤ P * n j := by exact_mod_cast b2 j
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

#print axioms network_width_law
#print axioms network_width_law_ceil
#print axioms exact_max_width
#print axioms biased_width_law
#print axioms global_max_width
#print axioms order_stat_bound
#print axioms order_stat_law
#print axioms median_law
#print axioms median_exact
#print axioms median_floor
#print axioms order_stat_law'
#print axioms median_law_last
#print axioms blocks_ge
#print axioms blocks_le
#print axioms rank_law
