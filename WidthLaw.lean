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

#print axioms network_width_law
#print axioms network_width_law_ceil
#print axioms exact_max_width
#print axioms biased_width_law
#print axioms global_max_width
