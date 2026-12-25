import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset

/-- Tverberg's theorem (1966), in weighted form. NOT proved here: it enters the results below as an explicit hypothesis. -/
def Tverberg : Prop :=
  ∀ (d q N : ℕ) (a : Fin N → Fin d → ℝ), 1 ≤ q → (d + 1) * (q - 1) + 1 ≤ N →
    ∃ (c : Fin N → Fin q) (w : Fin N → ℝ) (z : Fin d → ℝ), (∀ i, 0 ≤ w i) ∧
      (∀ j, ∑ i with c i = j, w i = 1) ∧ ∀ j m, ∑ i with c i = j, w i * a i m = z m

/-- Rows `b i = u i ᵥ* L`, nonnegative, diagonal at least 1, row sums `S`: then `q ≤ S`. -/
theorem rows_bound (T : Tverberg) {N d q : ℕ} (hq : 1 ≤ q) (hN : (d + 1) * (q - 1) + 1 ≤ N)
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
  obtain ⟨c, w, z, hw, hw1, hz⟩ := T d q N (fun i m => u i (p.succAbove m)) hq hN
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

/-- Core law: `F = Φ ∘ g` where the odd part of `g : ℝ^N → ℝ^(d+1)` is linear. -/
theorem width_law (T : Tverberg) {N d q : ℕ} [NeZero N] (hq : 2 ≤ q) (hN : (d + 1) * (q - 1) + 1 ≤ N)
    (g : (Fin N → ℝ) → Fin (d + 1) → ℝ) (L : Fin (d + 1) → Fin N → ℝ)
    (hg : ∀ x j, g x j - g (-x) j = ∑ n, L j n * x n) (Φ : (Fin (d + 1) → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) → |Φ (g x) - vmax x| ≤ ε) :
    ((q : ℝ) - 2) / (2 * q - 2) ≤ ε := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [div_le_iff₀ (by linarith)]
  by_cases hhalf : 1 / 2 ≤ ε
  · nlinarith
  push Not at hhalf
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 (by simp))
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
    have heven : g y = g (-y) := by
      funext j
      have h := hg y j
      have : ∑ n, L j n * y n = 0 := by
        have : ∑ n, L j n * y n = (∑ n, L j n * x n) / |x m| := by
          rw [sum_div]; exact sum_congr rfl fun n _ => by simp only [hy]; ring
        rw [this, hx j, zero_div]
      linarith
    have e1 := abs_le.mp (hε y hy1)
    have e2 := abs_le.mp (hε (-y) (by simpa using hy1))
    rw [heven] at e1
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
        linarith [e1.1, e1.2, e2.1, e2.2]
    have : 1 ≤ s * vmax y := by
      rw [← hse]; exact mul_le_mul_of_nonneg_left hbig (by linarith)
    linarith
  choose u h0 h1 h2 using fun i => exists_row L s (by linarith) i (H i)
  have hfin := rows_bound T (by omega) hN L u (1 + s) (by linarith) h0 h1 h2
  nlinarith [mul_le_mul_of_nonneg_right hfin hpos.le]

/-- Network form. First layer: any finite width `ι`, any activation with linear odd part, no bias.
Second hidden layer: width `d+1`. Everything after its preactivations is an arbitrary function `Φ`. -/
theorem network_width_law (T : Tverberg) {N d q : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (hq : 2 ≤ q) (hN : (d + 1) * (q - 1) + 1 ≤ N) (act : ℝ → ℝ) (c : ℝ)
    (hact : ∀ t, act t - act (-t) = c * t) (W₁ : ι → Fin N → ℝ) (W₂ : Fin (d + 1) → ι → ℝ)
    (Φ : (Fin (d + 1) → ℝ) → ℝ) (ε : ℝ)
    (hε : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) →
      |Φ (fun j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n)) - vmax x| ≤ ε) :
    ((q : ℝ) - 2) / (2 * q - 2) ≤ ε := by
  refine width_law T hq hN (fun x j => ∑ l, W₂ j l * act (∑ n, W₁ l n * x n))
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

/-- Exact case: a bias-free ReLU network computing the maximum on the cube has second width at least `N/2`. -/
theorem exact_max_width (T : Tverberg) {N d : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (W₁ : ι → Fin N → ℝ) (W₂ : Fin (d + 1) → ι → ℝ) (Φ : (Fin (d + 1) → ℝ) → ℝ)
    (h : ∀ x : Fin N → ℝ, (∀ n, |x n| ≤ 1) →
      Φ (fun j => ∑ l, W₂ j l * max (∑ n, W₁ l n * x n) 0) = vmax x) :
    N ≤ 2 * (d + 1) := by
  by_contra hN
  have := network_width_law T (q := 3) (by norm_num) (by omega) (fun t => max t 0) 1 relu_odd W₁ W₂ Φ 0
    (fun x hx => by simp [h x hx])
  norm_num at this

#print axioms network_width_law
#print axioms exact_max_width
