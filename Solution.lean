module

public import Mathlib

/-!
# OPEN-059 — La somme harmonique peut croître comme le carré du logarithme

Formalisation complète de la réfutation d'OPEN-059.

On considère sur `ℝ/ℤ` la fonction `f(x) = {x}² - {x} + 1/6`.
En partant d'un point initial `x₀ : ℝ` quelconque et en choisissant à chaque étape
un minimum global de `∑_{j=0}^{n-1} f(x - x_j)`, la somme harmonique
`S(n) = ∑_{ℓ=1}^{n} (1/ℓ) * ‖∑_{j=0}^{n-1} exp(2πi ℓ x_j)‖` vérifie :

1. **Identité exacte de grille dyadique** (`dyadic_grid_sum_f`) :
   `∑_{j=0}^{2^a - 1} f(x - (c + j / 2^a)) = 2^{-a} * f(2^a * (x - c))`.
2. **Structure gloutonne des préfixes** (`greedy_has_dyadic_prefix`) :
   pour toute suite gloutonne partant d'un point `x₀` quelconque (avec départage
   arbitraire des égalités), tout préfixe de longueur `n ≥ 1` est (modulo `ℤ`) une
   réunion disjointe de grilles dyadiques `G_a(c_a)` indexées par les bits `1` de `n`,
   avec `G_b(c_b) ⊂ M_a(c_a)` pour tous `b < a` dans `A`.
3. **Module exact à chaque fréquence** (`greedy_fourier_modulus`) :
   pour `ℓ = 2^v * h` (`h` impair),
   `‖∑_{j=0}^{n-1} e(ℓ x_j)‖ = 2^{v+1} * d_v(n)`, où `d_v(n) = dist(n / 2^{v+1}, ℤ)`.
4. **Constante optimale et réfutation de `S(n) = O(log n)`** :
   - `S(2^m) = 1` pour tout `m ≥ 1` (`greedy_S_pow_two`).
   - `S(n) ≤ (1 / (6 * log 2)) * (log n)² + 4 * (log n + 1)` (`greedy_S_upper_bound`).
   - Pour `n_m = (4^m - 1) / 3`, `|d_v(n_m) - 1/3| ≤ 2^{-(v+1)}` (`dist_subseq_approx`)
     et `S(n_m) ≥ (1 / (6 * log 2)) * (log n_m)² - 4 * (log n_m + 1)` (`greedy_S_subseq_lower_bound`).
   - `Filter.limsup (fun n => S n / (Real.log n)^2) Filter.atTop = 1 / (6 * Real.log 2)`
     (`greedy_limsup_eq`).
   - Réfutation de `S(n) = O(log n)` (`greedy_refutes_O_log`).
-/

noncomputable section

namespace Open059

open Finset Filter Topology Real Complex

/-! ## 1. La fonction `f(x) = {x}² - {x} + 1/6` et le caractère `e(t)` -/

/-- La fonction `f(x) = {x}² - {x} + 1/6` sur `ℝ` (1-périodique). -/
@[expose]
public def f (x : ℝ) : ℝ :=
  (Int.fract x) ^ 2 - Int.fract x + 1 / 6

/-- Caractère exponentiel `e(t) = exp(2πi t)`. -/
@[expose]
public def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

lemma f_add_int (x : ℝ) (z : ℤ) : f (x + z) = f x := by
  simp [f, Int.fract_add_intCast]

lemma f_sub_int (x : ℝ) (z : ℤ) : f (x - z) = f x := by
  simp [f, Int.fract_sub_intCast]

lemma f_ge_neg_twelfth (x : ℝ) : -1 / 12 ≤ f x := by
  unfold f
  nlinarith [sq_nonneg (Int.fract x - 1 / 2)]

lemma f_le_sixth (x : ℝ) : f x ≤ 1 / 6 := by
  unfold f
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  nlinarith

lemma f_eq_min_iff (x : ℝ) : f x = -1 / 12 ↔ Int.fract x = 1 / 2 := by
  unfold f
  constructor
  · intro h
    have : (Int.fract x - 1 / 2) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp this]
  · intro h
    rw [h]; norm_num

lemma f_add_half_eq (x : ℝ) (h : Int.fract x = 1 / 2) : f x = -1 / 12 :=
  (f_eq_min_iff x).mpr h

lemma e_add (s t : ℝ) : e (s + t) = e s * e t := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_int (z : ℤ) : e (z : ℝ) = 1 := by
  unfold e
  have : (2 * Real.pi * Complex.I * ((z : ℝ) : ℂ)) = (z : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma e_add_int (s : ℝ) (z : ℤ) : e (s + z) = e s := by
  rw [e_add, e_int, mul_one]

lemma e_half : e (1 / 2 : ℝ) = -1 := by
  unfold e
  have : (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

lemma e_odd_half (h : ℕ) (hh : Odd h) : e ((h : ℝ) / 2) = -1 := by
  obtain ⟨k, rfl⟩ := hh
  have : ((2 * k + 1 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) + (k : ℤ) := by
    push_cast; ring
  rw [this, e_add_int, e_half]

lemma e_neg_eq_conj (t : ℝ) : e (-t) = starRingEnd ℂ (e t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-! ## 2. Identité exacte de grille dyadique -/

private lemma sum_fin_natCast (N : ℕ) :
    ∑ k : Fin N, (k.val : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast; ring

private lemma sum_fin_sq_natCast (N : ℕ) :
    ∑ k : Fin N, ((k.val : ℝ) ^ 2) = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast; ring

/-- Identité générale de grille régulière à `N ≥ 1` points :
    `∑_{j=0}^{N-1} f(x - (c + j / N)) = f(N * (x - c)) / N`. -/
theorem grid_sum_f_nat (N : ℕ) (hN : 0 < N) (c x : ℝ) :
    ∑ j : Fin N, f (x - (c + (j.val : ℝ) / (N : ℝ))) = f ((N : ℝ) * (x - c)) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  set u := x - c
  set m : ℤ := ⌊(N : ℝ) * u⌋
  set t := Int.fract ((N : ℝ) * u)
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  have ht1 : t < 1 := Int.fract_lt_one _
  have hfl : t + (m : ℝ) = (N : ℝ) * u := Int.fract_add_floor ((N : ℝ) * u)
  have hNZpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  let σFun : Fin N → Fin N := fun j =>
    ⟨((m - (j.val : ℤ)) % (N : ℤ)).toNat, by
      have h0 : 0 ≤ (m - (j.val : ℤ)) % (N : ℤ) := Int.emod_nonneg _ hNZpos.ne'
      have h1 : (m - (j.val : ℤ)) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ hNZpos
      omega⟩
  let σ : Fin N ≃ Fin N :=
    { toFun := σFun
      invFun := σFun
      left_inv := fun j => by
        ext
        dsimp only [σFun]
        have h0 : 0 ≤ (m - (j.val : ℤ)) % (N : ℤ) := Int.emod_nonneg _ hNZpos.ne'
        have hcast : (((m - (j.val : ℤ)) % (N : ℤ)).toNat : ℤ) = (m - (j.val : ℤ)) % (N : ℤ) :=
          Int.toNat_of_nonneg h0
        have heq : (m - ((m - (j.val : ℤ)) % (N : ℤ))) % (N : ℤ) = (j.val : ℤ) := by
          have := Int.emod_add_mul_ediv (m - (j.val : ℤ)) (N : ℤ)
          have hsub : m - (m - (j.val : ℤ)) % (N : ℤ) =
              (j.val : ℤ) + (N : ℤ) * ((m - (j.val : ℤ)) / (N : ℤ)) := by linarith
          rw [hsub, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j.isLt)]
        rw [hcast, heq, Int.toNat_natCast]
      right_inv := fun j => by
        ext
        dsimp only [σFun]
        have h0 : 0 ≤ (m - (j.val : ℤ)) % (N : ℤ) := Int.emod_nonneg _ hNZpos.ne'
        have hcast : (((m - (j.val : ℤ)) % (N : ℤ)).toNat : ℤ) = (m - (j.val : ℤ)) % (N : ℤ) :=
          Int.toNat_of_nonneg h0
        have heq : (m - ((m - (j.val : ℤ)) % (N : ℤ))) % (N : ℤ) = (j.val : ℤ) := by
          have := Int.emod_add_mul_ediv (m - (j.val : ℤ)) (N : ℤ)
          have hsub : m - (m - (j.val : ℤ)) % (N : ℤ) =
              (j.val : ℤ) + (N : ℤ) * ((m - (j.val : ℤ)) / (N : ℤ)) := by linarith
          rw [hsub, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j.isLt)]
        rw [hcast, heq, Int.toNat_natCast] }
  have hterm : ∀ j : Fin N,
      f (x - (c + (j.val : ℝ) / (N : ℝ))) = ((t + ((σ j).val : ℝ)) / (N : ℝ)) ^ 2 -
        (t + ((σ j).val : ℝ)) / (N : ℝ) + 1 / 6 := by
    intro j
    set q : ℤ := (m - (j.val : ℤ)) / (N : ℤ)
    have h0 : 0 ≤ (m - (j.val : ℤ)) % (N : ℤ) := Int.emod_nonneg _ hNZpos.ne'
    have hdm : ((σ j).val : ℤ) + (N : ℤ) * q = m - (j.val : ℤ) := by
      have hcast : ((σ j).val : ℤ) = (m - (j.val : ℤ)) % (N : ℤ) := Int.toNat_of_nonneg h0
      rw [hcast]; exact Int.emod_add_mul_ediv (m - (j.val : ℤ)) (N : ℤ)
    have heq_arg : x - (c + (j.val : ℝ) / (N : ℝ)) =
        (t + ((σ j).val : ℝ)) / (N : ℝ) + (q : ℝ) := by
      have hdmR : ((σ j).val : ℝ) + (N : ℝ) * (q : ℝ) = (m : ℝ) - (j.val : ℝ) := by
        exact_mod_cast hdm
      have hu_eq : x - (c + (j.val : ℝ) / (N : ℝ)) = u - (j.val : ℝ) / (N : ℝ) := by
        simp [u]; ring
      rw [hu_eq]
      field_simp [hNne]
      linarith [hfl, hdmR]
    rw [heq_arg, f_add_int]
    unfold f
    have hlo : 0 ≤ (t + ((σ j).val : ℝ)) / (N : ℝ) := by positivity
    have hhi : (t + ((σ j).val : ℝ)) / (N : ℝ) < 1 := by
      rw [div_lt_one hNpos]
      have hlt : ((σ j).val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (σ j).isLt
      linarith
    rw [Int.fract_eq_self.mpr ⟨hlo, hhi⟩]
  simp_rw [hterm]
  rw [Equiv.sum_comp σ (fun k : Fin N =>
    ((t + (k.val : ℝ)) / (N : ℝ)) ^ 2 - (t + (k.val : ℝ)) / (N : ℝ) + 1 / 6)]
  have hexpand : ∀ k : Fin N,
      ((t + (k.val : ℝ)) / (N : ℝ)) ^ 2 - (t + (k.val : ℝ)) / (N : ℝ) + 1 / 6 =
        ((t ^ 2 / (N : ℝ) ^ 2 - t / (N : ℝ) + 1 / 6) +
          (2 * t / (N : ℝ) ^ 2 - 1 / (N : ℝ)) * (k.val : ℝ) +
          (1 / (N : ℝ) ^ 2) * (k.val : ℝ) ^ 2) := by
    intro k; ring
  simp_rw [hexpand, sum_add_distrib, ← mul_sum, sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_fin_natCast, sum_fin_sq_natCast]
  unfold f
  change _ = (t ^ 2 - t + 1 / 6) / (N : ℝ)
  field_simp [hNne]
  ring

/-- Identité exacte de grille dyadique :
    `∑_{y ∈ G_a(c)} f(x - y) = 2^{-a} * f(2^a * (x - c))`. -/
theorem dyadic_grid_sum_f (a : ℕ) (c x : ℝ) :
    ∑ j : Fin (2 ^ a), f (x - (c + (j.val : ℝ) / (2 : ℝ) ^ a)) =
      (2 : ℝ) ^ (-(a : ℤ)) * f ((2 : ℝ) ^ a * (x - c)) := by
  have h := grid_sum_f_nat (2 ^ a) (by positivity) c x
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  rw [h, zpow_neg, zpow_natCast]
  ring

/-- Duplication de `f` : `f(u) + f(u - 1/2) = (1/2) * f(2u)`. -/
lemma f_add_f_half (u : ℝ) : f u + f (u - 1 / 2) = (1 / 2 : ℝ) * f (2 * u) := by
  have h := grid_sum_f_nat 2 (by norm_num) 0 u
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_div, add_zero, sub_zero] at h
  linarith

/-- Somme géométrique de `e` sur une grille dyadique `G_a(c)`. -/
theorem dyadic_grid_sum_e (a ℓ : ℕ) (c : ℝ) :
    ∑ j : Fin (2 ^ a), e ((ℓ : ℝ) * (c + (j.val : ℝ) / (2 : ℝ) ^ a)) =
      if 2 ^ a ∣ ℓ then (2 : ℂ) ^ a * e ((ℓ : ℝ) * c) else 0 := by
  have hsplit : ∀ j : Fin (2 ^ a),
      e ((ℓ : ℝ) * (c + (j.val : ℝ) / (2 : ℝ) ^ a)) =
        e ((ℓ : ℝ) * c) * (e ((ℓ : ℝ) / (2 : ℝ) ^ a)) ^ j.val := by
    intro j
    have hmul : (ℓ : ℝ) * (c + (j.val : ℝ) / (2 : ℝ) ^ a) =
        (ℓ : ℝ) * c + (j.val : ℝ) * ((ℓ : ℝ) / (2 : ℝ) ^ a) := by ring
    rw [hmul, e_add]
    congr 1
    unfold e
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hsplit, ← Finset.mul_sum]
  set ω := e ((ℓ : ℝ) / (2 : ℝ) ^ a)
  by_cases hdvd : 2 ^ a ∣ ℓ
  · rw [if_pos hdvd]
    obtain ⟨q, hq⟩ := hdvd
    have hω : ω = 1 := by
      show e ((ℓ : ℝ) / (2 : ℝ) ^ a) = 1
      have : (ℓ : ℝ) / (2 : ℝ) ^ a = (q : ℤ) := by
        rw [hq]; push_cast
        have hne : (2 : ℝ) ^ a ≠ 0 := by positivity
        field_simp [hne]
      rw [this, e_int]
    simp [hω, mul_comm]
  · rw [if_neg hdvd]
    have hω_ne : ω ≠ 1 := by
      intro hω
      unfold ω e at hω
      rw [Complex.exp_eq_one_iff] at hω
      obtain ⟨k, hk⟩ := hω
      have hne : (2 : ℝ) ^ a ≠ 0 := by positivity
      have hpi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heq_C : (((ℓ : ℝ) / (2 : ℝ) ^ a : ℝ) : ℂ) = (k : ℂ) := by
        have hprod : (2 * Real.pi * Complex.I) * (((ℓ : ℝ) / (2 : ℝ) ^ a : ℝ) : ℂ) =
            (2 * Real.pi * Complex.I) * (k : ℂ) := by
          linear_combination hk
        exact mul_left_cancel₀ hpi_ne hprod
      have heq_R : (ℓ : ℝ) / (2 : ℝ) ^ a = (k : ℝ) := by exact_mod_cast heq_C
      have heq_R2 : (ℓ : ℝ) = (2 : ℝ) ^ a * (k : ℝ) := by
        field_simp [hne] at heq_R; linarith
      have hk_nonneg : 0 ≤ k := by
        by_contra hneg
        push Not at hneg
        have : (2 : ℝ) ^ a * (k : ℝ) < 0 := by
          have hk' : (k : ℝ) < 0 := by exact_mod_cast hneg
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) a]
        have hℓ_nn : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
        linarith
      lift k to ℕ using hk_nonneg
      have hnat : ℓ = 2 ^ a * k := by exact_mod_cast heq_R2
      exact hdvd ⟨k, hnat⟩
    have hω_pow : ω ^ (2 ^ a) = 1 := by
      show e ((ℓ : ℝ) / (2 : ℝ) ^ a) ^ (2 ^ a) = 1
      unfold e
      rw [← Complex.exp_nat_mul]
      have hneC : (2 : ℂ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
      have : ((2 ^ a : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (((ℓ : ℝ) / (2 : ℝ) ^ a : ℝ) : ℂ)) =
          (ℓ : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hneC]
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : ∑ j : Fin (2 ^ a), ω ^ j.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ω ^ j) (2 ^ a)]
      rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div]
    simp [hgeom]

/-! ## 3. Invariant binaire des préfixes gloutons -/

/-- `x ∈ M_a(c)` : `{2^a * (x - c)} = 1/2`. -/
def inMid (a : ℕ) (c x : ℝ) : Prop :=
  Int.fract ((2 : ℝ) ^ a * (x - c)) = 1 / 2

lemma inMid_iff_exists_int (a : ℕ) (c x : ℝ) :
    inMid a c x ↔ ∃ z : ℤ, (2 : ℝ) ^ a * (x - c) = z + 1 / 2 := by
  unfold inMid
  constructor
  · intro h
    refine ⟨⌊(2 : ℝ) ^ a * (x - c)⌋, ?_⟩
    linarith [Int.fract_add_floor ((2 : ℝ) ^ a * (x - c))]
  · rintro ⟨z, hz⟩
    rw [hz]
    have h1 : (z : ℝ) + 1 / 2 = (1 / 2 : ℝ) + (z : ℤ) := by ring
    rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr (by norm_num)]

/-- Si `b < a` et `c_b ∈ M_a(c_a)`, alors `M_b(c_b) ⊂ M_a(c_a)`. -/
lemma inMid_of_mid_sub (a b : ℕ) (hba : b < a) (ca cb x : ℝ)
    (h : inMid a ca cb) (hx : inMid b cb x) :
    inMid a ca x := by
  rw [inMid_iff_exists_int] at h hx ⊢
  obtain ⟨z₁, hz₁⟩ := h
  obtain ⟨z₂, hz₂⟩ := hx
  have hpow : (2 : ℝ) ^ a = (2 : ℝ) ^ (a - b) * (2 : ℝ) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hba.le]
  have hdiv : (2 : ℝ) ^ (a - b) = 2 * (2 : ℝ) ^ (a - b - 1) := by
    have : a - b = (a - b - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  refine ⟨z₁ + (2 * z₂ + 1) * (2 : ℤ) ^ (a - b - 1), ?_⟩
  calc (2 : ℝ) ^ a * (x - ca)
      = (2 : ℝ) ^ a * (cb - ca) + (2 : ℝ) ^ (a - b) * ((2 : ℝ) ^ b * (x - cb)) := by
          rw [hpow]; ring
    _ = (z₁ : ℝ) + 1 / 2 + 2 * (2 : ℝ) ^ (a - b - 1) * ((z₂ : ℝ) + 1 / 2) := by
          rw [hz₁, hz₂, hdiv]
    _ = ((z₁ + (2 * z₂ + 1) * (2 : ℤ) ^ (a - b - 1) : ℤ) : ℝ) + 1 / 2 := by
          push_cast; ring

/-- Si `b < a` et `c_b ∈ M_a(c_a)`, alors tout point de `G_b(c_b)` est dans `M_a(c_a)`. -/
lemma inMid_of_grid_sub (a b : ℕ) (hba : b < a) (ca cb : ℝ)
    (h : inMid a ca cb) (j : ℕ) :
    inMid a ca (cb + (j : ℝ) / (2 : ℝ) ^ b) := by
  rw [inMid_iff_exists_int] at h ⊢
  obtain ⟨z, hz⟩ := h
  refine ⟨z + (j : ℤ) * (2 : ℤ) ^ (a - b), ?_⟩
  have hpow : (2 : ℝ) ^ a = (2 : ℝ) ^ (a - b) * (2 : ℝ) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hba.le]
  have hne : (2 : ℝ) ^ b ≠ 0 := by positivity
  calc (2 : ℝ) ^ a * (cb + (j : ℝ) / (2 : ℝ) ^ b - ca)
      = (2 : ℝ) ^ a * (cb - ca) + (2 : ℝ) ^ a * ((j : ℝ) / (2 : ℝ) ^ b) := by ring
    _ = (z : ℝ) + 1 / 2 + (2 : ℝ) ^ (a - b) * (j : ℝ) := by
          rw [hz, hpow]; field_simp [hne]
    _ = ((z + (j : ℤ) * (2 : ℤ) ^ (a - b) : ℤ) : ℝ) + 1 / 2 := by
          push_cast; ring

/-- Structure d'un préfixe dyadique de taille `n`. -/
structure DyadicPrefix (n : ℕ) where
  A : Finset ℕ
  c : ℕ → ℝ
  card_eq : ∑ a ∈ A, 2 ^ a = n
  nested : ∀ a ∈ A, ∀ b ∈ A, b < a → inMid a (c a) (c b)

/-- Le potentiel `Φ_A(x) = ∑_{a ∈ A} 2^{-a} f(2^a (x - c_a))`. -/
def DyadicPrefix.potential {n : ℕ} (P : DyadicPrefix n) (x : ℝ) : ℝ :=
  ∑ a ∈ P.A, (2 : ℝ) ^ (-(a : ℤ)) * f ((2 : ℝ) ^ a * (x - P.c a))

/-- La somme exponentielle `∑_{a ∈ A, 2^a ∣ ℓ} 2^a e(ℓ c_a)`. -/
def DyadicPrefix.fourierSum {n : ℕ} (P : DyadicPrefix n) (ℓ : ℕ) : ℂ :=
  ∑ a ∈ P.A, if 2 ^ a ∣ ℓ then (2 : ℂ) ^ a * e ((ℓ : ℝ) * P.c a) else 0

/-- Caractérisation exacte des minima globaux d'un préfixe dyadique non vide. -/
theorem DyadicPrefix.isGlobalMin_iff {n : ℕ} (P : DyadicPrefix n) (hne : P.A.Nonempty) (x : ℝ) :
    (∀ y : ℝ, P.potential x ≤ P.potential y) ↔ inMid (P.A.min' hne) (P.c (P.A.min' hne)) x := by
  set a₀ := P.A.min' hne
  have ha₀ : a₀ ∈ P.A := P.A.min'_mem hne
  have hall_min : ∀ x', inMid a₀ (P.c a₀) x' →
      P.potential x' = ∑ a ∈ P.A, -(2 : ℝ) ^ (-(a : ℤ)) / 12 := by
    intro x' hx'
    unfold DyadicPrefix.potential
    refine Finset.sum_congr rfl fun a ha => ?_
    have hmid : inMid a (P.c a) x' := by
      rcases eq_or_lt_of_le (P.A.min'_le a ha) with heq | hlt
      · rwa [← heq]
      · exact inMid_of_mid_sub a a₀ hlt (P.c a) (P.c a₀) x' (P.nested a ha a₀ ha₀ hlt) hx'
    rw [f_add_half_eq _ hmid]; ring
  have hge_lb : ∀ y : ℝ, ∑ a ∈ P.A, -(2 : ℝ) ^ (-(a : ℤ)) / 12 ≤ P.potential y := by
    intro y
    unfold DyadicPrefix.potential
    refine Finset.sum_le_sum fun a _ => ?_
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(a : ℤ)) := by positivity
    nlinarith [f_ge_neg_twelfth ((2 : ℝ) ^ a * (y - P.c a))]
  set x₀ := P.c a₀ + 1 / (2 * (2 : ℝ) ^ a₀)
  have hx₀ : inMid a₀ (P.c a₀) x₀ := by
    rw [inMid_iff_exists_int]
    refine ⟨0, ?_⟩
    have hpow_ne : (2 : ℝ) ^ a₀ ≠ 0 := by positivity
    simp only [x₀, Int.cast_zero, zero_add]
    field_simp [hpow_ne]; ring
  constructor
  · intro hmin
    have hle := hmin x₀
    rw [hall_min x₀ hx₀] at hle
    have heq := le_antisymm hle (hge_lb x)
    unfold DyadicPrefix.potential at heq
    have hterm_eq : (2 : ℝ) ^ (-(a₀ : ℤ)) * f ((2 : ℝ) ^ a₀ * (x - P.c a₀)) =
        -(2 : ℝ) ^ (-(a₀ : ℤ)) / 12 := by
      by_contra hne_t
      have hlt : -(2 : ℝ) ^ (-(a₀ : ℤ)) / 12 <
          (2 : ℝ) ^ (-(a₀ : ℤ)) * f ((2 : ℝ) ^ a₀ * (x - P.c a₀)) := by
        refine lt_of_le_of_ne ?_ (Ne.symm hne_t)
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(a₀ : ℤ)) := by positivity
        nlinarith [f_ge_neg_twelfth ((2 : ℝ) ^ a₀ * (x - P.c a₀))]
      have hlt_sum : ∑ a ∈ P.A, -(2 : ℝ) ^ (-(a : ℤ)) / 12 <
          ∑ a ∈ P.A, (2 : ℝ) ^ (-(a : ℤ)) * f ((2 : ℝ) ^ a * (x - P.c a)) :=
        Finset.sum_lt_sum
          (fun a _ => by
            have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(a : ℤ)) := by positivity
            nlinarith [f_ge_neg_twelfth ((2 : ℝ) ^ a * (x - P.c a))])
          ⟨a₀, ha₀, hlt⟩
      linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(a₀ : ℤ)) := by positivity
    have hfx : f ((2 : ℝ) ^ a₀ * (x - P.c a₀)) = -1 / 12 := by nlinarith
    exact (f_eq_min_iff _).mp hfx
  · intro hx y
    rw [hall_min x hx]
    exact hge_lb y

/-- Fusion de deux grilles `G_k(c)` et `G_k(d)` avec `d ∈ M_k(c)` sur le potentiel `f`. -/
lemma merge_potential_eq (k : ℕ) (c d x : ℝ) (hcd : inMid k c d) :
    (2 : ℝ) ^ (-(k : ℤ)) * f ((2 : ℝ) ^ k * (x - c)) +
      (2 : ℝ) ^ (-(k : ℤ)) * f ((2 : ℝ) ^ k * (x - d)) =
    (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * f ((2 : ℝ) ^ (k + 1) * (x - c)) := by
  obtain ⟨z, hz⟩ := (inMid_iff_exists_int k c d).mp hcd
  have harg : (2 : ℝ) ^ k * (x - d) = ((2 : ℝ) ^ k * (x - c) - 1 / 2) + ((-z : ℤ) : ℝ) := by
    push_cast; linarith
  rw [harg, f_add_int]
  have h2 := f_add_f_half ((2 : ℝ) ^ k * (x - c))
  have hpow : (2 : ℝ) ^ (k + 1) * (x - c) = 2 * ((2 : ℝ) ^ k * (x - c)) := by
    rw [pow_succ]; ring
  rw [hpow]
  have hzpow : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) * (1 / 2 : ℝ) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ]
    field_simp
  rw [hzpow, mul_assoc, ← mul_add, h2]

/-- Fusion de deux grilles `G_k(c)` et `G_k(d)` avec `d ∈ M_k(c)` sur la somme exponentielle. -/
lemma merge_fourier_eq (k ℓ : ℕ) (c d : ℝ) (hcd : inMid k c d) :
    (if 2 ^ k ∣ ℓ then (2 : ℂ) ^ k * e ((ℓ : ℝ) * c) else 0) +
      (if 2 ^ k ∣ ℓ then (2 : ℂ) ^ k * e ((ℓ : ℝ) * d) else 0) =
    (if 2 ^ (k + 1) ∣ ℓ then (2 : ℂ) ^ (k + 1) * e ((ℓ : ℝ) * c) else 0) := by
  obtain ⟨z, hz⟩ := (inMid_iff_exists_int k c d).mp hcd
  by_cases hdk : 2 ^ k ∣ ℓ
  · obtain ⟨q, hq⟩ := hdk
    have hdk' : 2 ^ k ∣ ℓ := ⟨q, hq⟩
    simp only [if_pos hdk']
    have hed : e ((ℓ : ℝ) * d) = e ((ℓ : ℝ) * c) * e ((q : ℝ) / 2) := by
      have hdiff : (ℓ : ℝ) * d = (ℓ : ℝ) * c + ((q * z : ℤ) : ℝ) + (q : ℝ) / 2 := by
        have h1 : (2 : ℝ) ^ k * d = (2 : ℝ) ^ k * c + (z : ℝ) + 1 / 2 := by linarith
        have hℓ : (ℓ : ℝ) = (q : ℝ) * (2 : ℝ) ^ k := by
          rw [hq]; push_cast; ring
        rw [hℓ]
        push_cast
        linear_combination (q : ℝ) * h1
      rw [hdiff, add_assoc, e_add, add_comm ((q * z : ℤ) : ℝ) ((q : ℝ) / 2), e_add_int]
    rw [hed]
    by_cases hqeven : Even q
    · have hdvd2 : 2 ^ (k + 1) ∣ ℓ := by
        obtain ⟨m, rfl⟩ := hqeven
        exact ⟨m, by rw [hq, pow_succ]; ring⟩
      rw [if_pos hdvd2]
      obtain ⟨m, rfl⟩ := hqeven
      have heq1 : e (((m + m : ℕ) : ℝ) / 2) = 1 := by
        have : ((m + m : ℕ) : ℝ) / 2 = (m : ℤ) := by push_cast; ring
        rw [this, e_int]
      rw [heq1, mul_one, pow_succ]; ring
    · have hndvd2 : ¬ (2 ^ (k + 1) ∣ ℓ) := by
        rintro ⟨m, hm⟩
        rw [pow_succ] at hm
        have hpos : 0 < 2 ^ k := by positivity
        have : q = 2 * m := by
          have : 2 ^ k * q = 2 ^ k * (2 * m) := by linarith
          exact Nat.eq_of_mul_eq_mul_left hpos this
        exact hqeven ⟨m, by linarith⟩
      rw [if_neg hndvd2]
      have hqodd : Odd q := Nat.not_even_iff_odd.mp hqeven
      rw [e_odd_half q hqodd]; ring
  · have hndvd2 : ¬ (2 ^ (k + 1) ∣ ℓ) := fun h => hdk (dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) h)
    simp [hdk, hndvd2]

/-- Étape de retenue : ajouter une grille `G_k(d)` vérifiant `d ∈ M_a(c_a)` pour tout `a ∈ A`
    avec `k ≤ a` (et aucun bit `< k` dans `A`) préserve l'invariant, le potentiel et la somme
    exponentielle à toute fréquence. -/
private lemma add_grid_carry :
    ∀ (r : ℕ) {m : ℕ} (A : Finset ℕ) (c : ℕ → ℝ),
      A.card ≤ r →
      ∑ a ∈ A, 2 ^ a = m →
      (∀ a ∈ A, ∀ b ∈ A, b < a → inMid a (c a) (c b)) →
      ∀ (k : ℕ) (d : ℝ),
        (∀ a ∈ A, k ≤ a → inMid a (c a) d) →
        (∀ b ∈ A, k ≤ b) →
        ∃ (A' : Finset ℕ) (c' : ℕ → ℝ),
          ∑ a ∈ A', 2 ^ a = m + 2 ^ k ∧
          (∀ a ∈ A', ∀ b ∈ A', b < a → inMid a (c' a) (c' b)) ∧
          (∀ x : ℝ, (∑ a ∈ A', (2 : ℝ) ^ (-(a : ℤ)) * f ((2 : ℝ) ^ a * (x - c' a))) =
            (∑ a ∈ A, (2 : ℝ) ^ (-(a : ℤ)) * f ((2 : ℝ) ^ a * (x - c a))) +
              (2 : ℝ) ^ (-(k : ℤ)) * f ((2 : ℝ) ^ k * (x - d))) ∧
          (∀ ℓ : ℕ, (∑ a ∈ A', if 2 ^ a ∣ ℓ then (2 : ℂ) ^ a * e ((ℓ : ℝ) * c' a) else 0) =
            (∑ a ∈ A, if 2 ^ a ∣ ℓ then (2 : ℂ) ^ a * e ((ℓ : ℝ) * c a) else 0) +
              (if 2 ^ k ∣ ℓ then (2 : ℂ) ^ k * e ((ℓ : ℝ) * d) else 0)) := by
  intro r
  induction r with
  | zero =>
    intro m A c hcard hm hnested k d hd_above hbelow
    have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hA
    refine ⟨{k}, fun _ => d, by simp at hm ⊢; omega, by simp, by simp, by simp⟩
  | succ r ih =>
    intro m A c hcard hm hnested k d hd_above hbelow
    by_cases hk : k ∈ A
    · -- Retenue au rang k : fusionner G_k(c k) et G_k(d) en G_{k+1}(c k)
      set A₁ := A.erase k
      have hcard₁ : A₁.card ≤ r := by
        have h1 : A₁.card = A.card - 1 := Finset.card_erase_of_mem hk
        have h2 : 0 < A.card := Finset.card_pos.mpr ⟨k, hk⟩
        omega
      have hsum_er : 2 ^ k + ∑ a ∈ A₁, 2 ^ a = m := by
        rw [Finset.add_sum_erase A (fun a => 2 ^ a) hk, hm]
      have hm₁ : ∑ a ∈ A₁, 2 ^ a = m - 2 ^ k := by omega
      have hnested₁ : ∀ a ∈ A₁, ∀ b ∈ A₁, b < a → inMid a (c a) (c b) := by
        intro a ha b hb hlt
        exact hnested a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hlt
      have hd_above₁ : ∀ a ∈ A₁, k + 1 ≤ a → inMid a (c a) (c k) := by
        intro a ha hlt
        exact hnested a (Finset.mem_of_mem_erase ha) k hk (by omega)
      have hbelow₁ : ∀ b ∈ A₁, k + 1 ≤ b := by
        intro b hb
        have hne : b ≠ k := Finset.ne_of_mem_erase hb
        have hge : k ≤ b := hbelow b (Finset.mem_of_mem_erase hb)
        omega
      obtain ⟨A', c', hcard', hnested', hpot', hfouv'⟩ :=
        ih A₁ c hcard₁ hm₁ hnested₁ (k + 1) (c k) hd_above₁ hbelow₁
      have hckd : inMid k (c k) d := hd_above k hk le_rfl
      refine ⟨A', c', ?_, hnested', ?_, ?_⟩
      · rw [hcard', pow_succ]; omega
      · intro x
        rw [hpot' x]
        have hsum := Finset.add_sum_erase A
          (fun a => (2 : ℝ) ^ (-(a : ℤ)) * f ((2 : ℝ) ^ a * (x - c a))) hk
        have hmerge := merge_potential_eq k (c k) d x hckd
        linarith
      · intro ℓ
        rw [hfouv' ℓ]
        have hsum := Finset.add_sum_erase A
          (fun a => if 2 ^ a ∣ ℓ then (2 : ℂ) ^ a * e ((ℓ : ℝ) * c a) else 0) hk
        have hmerge := merge_fourier_eq k ℓ (c k) d hckd
        calc (∑ a ∈ A₁, if 2 ^ a ∣ ℓ then (2 : ℂ) ^ a * e ((ℓ : ℝ) * c a) else 0) +
              (if 2 ^ (k + 1) ∣ ℓ then (2 : ℂ) ^ (k + 1) * e ((ℓ : ℝ) * c k) else 0)
            = (∑ a ∈ A₁, if 2 ^ a ∣ ℓ then (2 : ℂ) ^ a * e ((ℓ : ℝ) * c a) else 0) +
              ((if 2 ^ k ∣ ℓ then (2 : ℂ) ^ k * e ((ℓ : ℝ) * c k) else 0) +
                (if 2 ^ k ∣ ℓ then (2 : ℂ) ^ k * e ((ℓ : ℝ) * d) else 0)) := by rw [hmerge]
          _ = ((if 2 ^ k ∣ ℓ then (2 : ℂ) ^ k * e ((ℓ : ℝ) * c k) else 0) +
                ∑ a ∈ A₁, if 2 ^ a ∣ ℓ then (2 : ℂ) ^ a * e ((ℓ : ℝ) * c a) else 0) +
              (if 2 ^ k ∣ ℓ then (2 : ℂ) ^ k * e ((ℓ : ℝ) * d) else 0) := by ring
          _ = _ := by rw [hsum]
    · -- Pas de retenue au rang k
      refine ⟨insert k A, Function.update c k d, ?_, ?_, ?_, ?_⟩
      · rw [Finset.sum_insert hk, hm]; ring
      · intro a ha b hb hlt
        simp only [Finset.mem_insert] at ha hb
        by_cases hak : a = k
        · subst hak
          rcases hb with hbk | hb
          · exact absurd hlt (by rw [hbk]; exact lt_irrefl _)
          · exact absurd (hbelow b hb) (not_le.mpr hlt)
        · rw [Function.update_of_ne hak]
          by_cases hbk : b = k
          · subst hbk
            rw [Function.update_self]
            exact hd_above a (ha.resolve_left hak) hlt.le
          · rw [Function.update_of_ne hbk]
            exact hnested a (ha.resolve_left hak) b (hb.resolve_left hbk) hlt
      · intro x
        rw [Finset.sum_insert hk, Function.update_self, add_comm]
        exact congrArg (· + (2 : ℝ) ^ (-(k : ℤ)) * f ((2 : ℝ) ^ k * (x - d)))
          (Finset.sum_congr rfl fun a ha => by
            rw [Function.update_of_ne (fun h : a = k => hk (h ▸ ha))])
      · intro ℓ
        rw [Finset.sum_insert hk, Function.update_self, add_comm]
        exact congrArg (· + (if 2 ^ k ∣ ℓ then (2 : ℂ) ^ k * e ((ℓ : ℝ) * d) else 0))
          (Finset.sum_congr rfl fun a ha => by
            rw [Function.update_of_ne (fun h : a = k => hk (h ▸ ha))])

/-- Une suite gloutonne partant de `x₀` : à chaque étape `n ≥ 1`, `x n` minimise
    globalement `∑_{j=0}^{n-1} f(x - x_j)`. -/
@[expose]
public def IsGreedySeq (x : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ y : ℝ,
    ∑ j ∈ Finset.range n, f (x n - x j) ≤ ∑ j ∈ Finset.range n, f (y - x j)

/-- **Théorème de structure des préfixes** : pour toute suite gloutonne (quel que soit
    le départage des égalités), tout préfixe de longueur `n ≥ 1` admet une représentation
    dyadique exacte `DyadicPrefix n` ayant le même potentiel en tout point et la même
    somme exponentielle à toute fréquence. -/
theorem greedy_has_dyadic_prefix (x : ℕ → ℝ) (hg : IsGreedySeq x) :
    ∀ n : ℕ, 0 < n →
      ∃ P : DyadicPrefix n,
        (∀ y : ℝ, P.potential y = ∑ j ∈ Finset.range n, f (y - x j)) ∧
        (∀ ℓ : ℕ, P.fourierSum ℓ = ∑ j ∈ Finset.range n, e ((ℓ : ℝ) * x j)) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨⟨{0}, fun _ => x 0, by simp, by intro a ha b hb hlt; simp at ha hb; omega⟩, ?_, ?_⟩
      · intro y; simp [DyadicPrefix.potential]
      · intro ℓ; simp [DyadicPrefix.fourierSum]
    | succ m =>
      obtain ⟨P, hpot, hfouv⟩ := ih (Nat.succ_pos m)
      have hne : P.A.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have := P.card_eq
        rw [hempty] at this
        simp at this
      have hmin : ∀ y : ℝ, P.potential (x (m + 1)) ≤ P.potential y := by
        intro y
        rw [hpot (x (m + 1)), hpot y]
        exact hg (m + 1) (Nat.succ_pos m) y
      have hmid_min : inMid (P.A.min' hne) (P.c (P.A.min' hne)) (x (m + 1)) :=
        (P.isGlobalMin_iff hne (x (m + 1))).mp hmin
      have hall_mid : ∀ a ∈ P.A, 0 ≤ a → inMid a (P.c a) (x (m + 1)) := by
        intro a ha _
        rcases eq_or_lt_of_le (P.A.min'_le a ha) with heq | hlt
        · rwa [← heq]
        · exact inMid_of_mid_sub a (P.A.min' hne) hlt (P.c a) (P.c (P.A.min' hne))
            (x (m + 1)) (P.nested a ha _ (P.A.min'_mem hne) hlt) hmid_min
      obtain ⟨A', c', hcard', hnested', hpot', hfouv'⟩ :=
        add_grid_carry P.A.card P.A P.c le_rfl P.card_eq P.nested 0 (x (m + 1))
          hall_mid (fun _ _ => Nat.zero_le _)
      refine ⟨⟨A', c', by simpa using hcard', hnested'⟩, ?_, ?_⟩
      · intro y
        rw [Finset.sum_range_succ, ← hpot y]
        have h := hpot' y
        simpa [DyadicPrefix.potential] using h
      · intro ℓ
        rw [Finset.sum_range_succ, ← hfouv ℓ]
        have h := hfouv' ℓ
        simpa [DyadicPrefix.fourierSum] using h

/-! ## 4. Module exact à chaque fréquence -/

/-- Distance à l'entier le plus proche `d_v(n) = dist(n / 2^{v+1}, ℤ)`. -/
def dv (n v : ℕ) : ℝ :=
  min (Int.fract ((n : ℝ) / (2 : ℝ) ^ (v + 1)))
      (1 - Int.fract ((n : ℝ) / (2 : ℝ) ^ (v + 1)))

lemma dv_nonneg (n v : ℕ) : 0 ≤ dv n v := by
  unfold dv
  exact le_min (Int.fract_nonneg _) (by linarith [Int.fract_lt_one ((n : ℝ) / (2 : ℝ) ^ (v + 1))])

lemma dv_le_half (n v : ℕ) : dv n v ≤ 1 / 2 := by
  unfold dv
  have h1 := min_le_left (Int.fract ((n : ℝ) / (2 : ℝ) ^ (v + 1)))
    (1 - Int.fract ((n : ℝ) / (2 : ℝ) ^ (v + 1)))
  have h2 := min_le_right (Int.fract ((n : ℝ) / (2 : ℝ) ^ (v + 1)))
    (1 - Int.fract ((n : ℝ) / (2 : ℝ) ^ (v + 1)))
  linarith

/-- Représentation de `2^{v+1} d_v(n)` en fonction de `r = n % 2^{v+1}`. -/
lemma two_pow_mul_dv (n v : ℕ) :
    (2 : ℝ) ^ (v + 1) * dv n v =
      if n % 2 ^ (v + 1) < 2 ^ v then ((n % 2 ^ (v + 1) : ℕ) : ℝ)
      else ((2 ^ (v + 1) - n % 2 ^ (v + 1) : ℕ) : ℝ) := by
  set M := 2 ^ (v + 1)
  have hMpos : 0 < M := by positivity
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hMne : (M : ℝ) ≠ 0 := hMposR.ne'
  have hdivmod : (n : ℝ) = ((n / M : ℕ) : ℝ) * (M : ℝ) + ((n % M : ℕ) : ℝ) := by
    have h := (Nat.div_add_mod n M).symm
    have hR : (n : ℝ) = ((M * (n / M) + n % M : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hR; linarith
  have hfract : Int.fract ((n : ℝ) / (2 : ℝ) ^ (v + 1)) = ((n % M : ℕ) : ℝ) / (M : ℝ) := by
    have heq : (n : ℝ) / (2 : ℝ) ^ (v + 1) = ((n % M : ℕ) : ℝ) / (M : ℝ) + ((n / M : ℕ) : ℤ) := by
      have hMcast : (M : ℝ) = (2 : ℝ) ^ (v + 1) := by simp [M]
      rw [← hMcast, hdivmod, Int.cast_natCast]
      field_simp [hMne]; ring
    rw [heq, Int.fract_add_intCast]
    refine Int.fract_eq_self.mpr ⟨by positivity, ?_⟩
    rw [div_lt_one hMposR]
    exact_mod_cast Nat.mod_lt n hMpos
  unfold dv
  rw [hfract]
  have hMcast : (M : ℝ) = (2 : ℝ) ^ (v + 1) := by simp [M]
  have hM_two : M = 2 * 2 ^ v := by simp [M, pow_succ]; ring
  have hrlt : n % M < M := Nat.mod_lt n hMpos
  rw [← hMcast]
  by_cases hlt : n % M < 2 ^ v
  · rw [ite_eq_left hlt]
    have hmin : ((n % M : ℕ) : ℝ) / (M : ℝ) ≤ 1 - ((n % M : ℕ) : ℝ) / (M : ℝ) := by
      have h2r : 2 * (n % M) < M := by omega
      have h2rR : 2 * ((n % M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2r.le
      rw [le_sub_iff_add_le]; field_simp [hMne]; linarith
    rw [min_eq_left hmin]; field_simp [hMne]
  · rw [ite_eq_right hlt]
    have hmin : 1 - ((n % M : ℕ) : ℝ) / (M : ℝ) ≤ ((n % M : ℕ) : ℝ) / (M : ℝ) := by
      have h2r : M ≤ 2 * (n % M) := by omega
      have h2rR : (M : ℝ) ≤ 2 * ((n % M : ℕ) : ℝ) := by exact_mod_cast h2r
      rw [sub_le_iff_le_add]; field_simp [hMne]; linarith
    rw [min_eq_right hmin, Nat.cast_sub hrlt.le]
    field_simp [hMne]

private lemma sum_range_pow_two (m : ℕ) :
    ∑ a ∈ Finset.range m, 2 ^ a = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    omega

/-- **Lemme clé binaire** : pour tout `A : Finset ℕ`, `∑_{a ∈ A, a ≤ v} 2^a = (∑_{a ∈ A} 2^a) % 2^{v+1}`. -/
private lemma sum_filter_le_eq_mod (A : Finset ℕ) (v : ℕ) :
    (∑ a ∈ A.filter (· ≤ v), 2 ^ a) = (∑ a ∈ A, 2 ^ a) % 2 ^ (v + 1) := by
  have hlt : ∑ a ∈ A.filter (· ≤ v), 2 ^ a < 2 ^ (v + 1) := by
    calc ∑ a ∈ A.filter (· ≤ v), 2 ^ a
        ≤ ∑ a ∈ Finset.range (v + 1), 2 ^ a := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro a ha
          simp only [Finset.mem_filter] at ha
          exact Finset.mem_range.mpr (by omega)
      _ = 2 ^ (v + 1) - 1 := sum_range_pow_two (v + 1)
      _ < 2 ^ (v + 1) := by have : 1 ≤ 2 ^ (v + 1) := Nat.one_le_pow _ 2 (by norm_num); omega
  have hsplit : (∑ a ∈ A, 2 ^ a) =
      (∑ a ∈ A.filter (· ≤ v), 2 ^ a) + (∑ a ∈ A.filter (fun a => ¬ a ≤ v), 2 ^ a) :=
    (Finset.sum_filter_add_sum_filter_not A (· ≤ v) (fun a => 2 ^ a)).symm
  have hdvd : 2 ^ (v + 1) ∣ ∑ a ∈ A.filter (fun a => ¬ a ≤ v), 2 ^ a := by
    refine Finset.dvd_sum fun a ha => ?_
    simp only [Finset.mem_filter] at ha
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨q, hq⟩ := hdvd
  rw [hsplit, hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Pour `ℓ = 2^v * h` (`h` impair), `2^a ∣ ℓ ↔ a ≤ v`. -/
lemma pow_two_dvd_iff_le (a v h : ℕ) (hh : Odd h) :
    2 ^ a ∣ 2 ^ v * h ↔ a ≤ v := by
  constructor
  · intro hdvd
    by_contra hlt
    push_neg at hlt
    have h1 : 2 ^ (v + 1) ∣ 2 ^ v * h := dvd_trans (pow_dvd_pow 2 hlt) hdvd
    rw [pow_succ] at h1
    have h2 : 2 ∣ h := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ v)).mp h1
    exact Nat.not_even_iff_odd.mpr hh (even_iff_two_dvd.mpr h2)
  · intro hle
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hle) h

/-- **Théorème du module exact** : pour toute fréquence `ℓ = 2^v * h` (`h` impair) et tout
    préfixe dyadique `P` de taille `n`, `‖P.fourierSum ℓ‖ = 2^{v+1} * d_v(n)`. -/
theorem DyadicPrefix.norm_fourierSum_eq {n : ℕ} (P : DyadicPrefix n) (v h : ℕ) (hh : Odd h) :
    ‖P.fourierSum (2 ^ v * h)‖ = (2 : ℝ) ^ (v + 1) * dv n v := by
  set ℓ := 2 ^ v * h
  have hℓ : P.fourierSum ℓ = ∑ a ∈ P.A.filter (· ≤ v), (2 : ℂ) ^ a * e ((ℓ : ℝ) * P.c a) := by
    unfold DyadicPrefix.fourierSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hle : a ≤ v
    · rw [ite_eq_left hle, ite_eq_left ((pow_two_dvd_iff_le a v h hh).mpr hle)]
    · rw [ite_eq_right hle, ite_eq_right (fun hd => hle ((pow_two_dvd_iff_le a v h hh).mp hd))]
  rw [hℓ, two_pow_mul_dv]
  set r := n % 2 ^ (v + 1)
  have hr_eq : ∑ a ∈ P.A.filter (· ≤ v), 2 ^ a = r := by
    rw [sum_filter_le_eq_mod P.A v, P.card_eq]
  have hphase : ∀ a ∈ P.A, ∀ b ∈ P.A, b < a → a ≤ v →
      e ((ℓ : ℝ) * P.c b) = (if a = v then -1 else 1) * e ((ℓ : ℝ) * P.c a) := by
    intro a ha b hb hba hav
    obtain ⟨z, hz⟩ := (inMid_iff_exists_int a (P.c a) (P.c b)).mp (P.nested a ha b hb hba)
    have hdiff : (ℓ : ℝ) * P.c b =
        (ℓ : ℝ) * P.c a + ((2 ^ (v - a) * h * z : ℤ) : ℝ) + ((2 ^ (v - a) * h : ℕ) : ℝ) / 2 := by
      have hℓpow : (ℓ : ℝ) = ((2 ^ (v - a) * h : ℕ) : ℝ) * (2 : ℝ) ^ a := by
        simp only [ℓ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have : (2 : ℝ) ^ v = (2 : ℝ) ^ (v - a) * (2 : ℝ) ^ a := by
          rw [← pow_add, Nat.sub_add_cancel hav]
        rw [this]; ring
      rw [hℓpow]; push_cast
      have hz' : (2 : ℝ) ^ a * P.c b = (2 : ℝ) ^ a * P.c a + (z : ℝ) + 1 / 2 := by linarith
      linear_combination ((2 : ℝ) ^ (v - a) * (h : ℝ)) * hz'
    rw [hdiff, add_assoc, e_add, add_comm (((2 ^ (v - a) * h * z : ℤ) : ℝ)) _, e_add_int]
    by_cases heq : a = v
    · simp only [heq, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
      rw [e_odd_half h hh]; ring
    · simp only [heq, ↓reduceIte, one_mul]
      have hlt : a < v := lt_of_le_of_ne hav heq
      have hpow_even : ((2 ^ (v - a) * h : ℕ) : ℝ) / 2 = ((2 ^ (v - a - 1) * h : ℤ) : ℝ) := by
        have : v - a = (v - a - 1) + 1 := by omega
        rw [this, pow_succ]; push_cast; ring
      rw [hpow_even, e_int, mul_one]
  set S := P.A.filter (· ≤ v)
  by_cases hv : v ∈ P.A
  · -- v ∈ A : r ≥ 2^v, la somme vaut (2^{v+1} - r) * e(ℓ c_v)
    have hr_ge : 2 ^ v ≤ r := by
      rw [← hr_eq]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hv, le_rfl⟩)
    rw [if_neg (not_lt.mpr hr_ge)]
    have hsum_eq : ∑ a ∈ S, (2 : ℂ) ^ a * e ((ℓ : ℝ) * P.c a) =
        ((2 : ℂ) ^ v - (∑ a ∈ S.erase v, (2 : ℂ) ^ a)) * e ((ℓ : ℝ) * P.c v) := by
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, le_rfl⟩
      rw [← Finset.add_sum_erase S _ hvS]
      have htail : ∑ a ∈ S.erase v, (2 : ℂ) ^ a * e ((ℓ : ℝ) * P.c a) =
          -(∑ a ∈ S.erase v, (2 : ℂ) ^ a) * e ((ℓ : ℝ) * P.c v) := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hne_a : a ≠ v := Finset.ne_of_mem_erase ha
        have haS := Finset.mem_of_mem_erase ha
        simp only [S, Finset.mem_filter] at haS
        have hlt_a : a < v := lt_of_le_of_ne haS.2 hne_a
        rw [hphase v hv a haS.1 hlt_a le_rfl, if_pos rfl]
        ring
      rw [htail]; ring
    rw [hsum_eq, norm_mul, norm_e, mul_one]
    have hS_er : ∑ a ∈ S.erase v, 2 ^ a = r - 2 ^ v := by
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, le_rfl⟩
      have := Finset.add_sum_erase S (fun a => 2 ^ a) hvS
      omega
    have hS_er_C : ∑ a ∈ S.erase v, (2 : ℂ) ^ a = ((r - 2 ^ v : ℕ) : ℂ) := by
      rw [← hS_er]; push_cast; rfl
    have hr_lt : r < 2 ^ (v + 1) := Nat.mod_lt n (by positivity)
    rw [hS_er_C]
    have hreal : ((2 : ℂ) ^ v - ((r - 2 ^ v : ℕ) : ℂ)) = (((2 ^ (v + 1) - r : ℕ) : ℝ) : ℂ) := by
      have h2v : 2 ^ (v + 1) = 2 ^ v + 2 ^ v := by rw [pow_succ]; ring
      have hnat : (2 ^ v : ℕ) = (r - 2 ^ v) + (2 ^ (v + 1) - r) := by omega
      have hC : ((2 ^ v : ℕ) : ℂ) = ((r - 2 ^ v : ℕ) : ℂ) + ((2 ^ (v + 1) - r : ℕ) : ℂ) := by
        exact_mod_cast hnat
      push_cast at hC ⊢
      linear_combination hC
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  · -- v ∉ A : r < 2^v, tous les termes de S ont la même phase
    have hr_lt : r < 2 ^ v := by
      rw [← hr_eq]
      calc ∑ a ∈ S, 2 ^ a
          ≤ ∑ a ∈ Finset.range v, 2 ^ a := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
            intro a ha
            simp only [S, Finset.mem_filter] at ha
            have hne : a ≠ v := fun heq => hv (heq ▸ ha.1)
            exact Finset.mem_range.mpr (lt_of_le_of_ne ha.2 hne)
        _ = 2 ^ v - 1 := sum_range_pow_two v
        _ < 2 ^ v := by have : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by norm_num); omega
    rw [if_pos hr_lt]
    by_cases hSne : S.Nonempty
    · set a₁ := S.max' hSne
      have ha₁S : a₁ ∈ S := S.max'_mem hSne
      have ha₁A : a₁ ∈ P.A := (Finset.mem_filter.mp ha₁S).1
      have ha₁lt : a₁ < v := lt_of_le_of_ne (Finset.mem_filter.mp ha₁S).2 (fun heq => hv (heq ▸ ha₁A))
      have hsum_eq : ∑ a ∈ S, (2 : ℂ) ^ a * e ((ℓ : ℝ) * P.c a) =
          (∑ a ∈ S, (2 : ℂ) ^ a) * e ((ℓ : ℝ) * P.c a₁) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        rcases eq_or_lt_of_le (S.le_max' a ha) with heq | hlt
        · rw [heq]
        · rw [hphase a₁ ha₁A a (Finset.mem_filter.mp ha).1 hlt ha₁lt.le, if_neg (ne_of_lt ha₁lt),
            one_mul]
      rw [hsum_eq, norm_mul, norm_e, mul_one]
      have hSC : ∑ a ∈ S, (2 : ℂ) ^ a = ((r : ℕ) : ℂ) := by
        rw [← hr_eq]; push_cast; rfl
      rw [hSC, Complex.norm_natCast]
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      have hr0 : r = 0 := by rw [← hr_eq, hSne]; simp
      simp [hSne, hr0]

/-- **Théorème du module exact pour une suite gloutonne** : pour tout `n ≥ 1`, tout `v, h` avec `h`
    impair, `‖∑_{j=0}^{n-1} e(2^v h x_j)‖ = 2^{v+1} d_v(n)`. -/
theorem greedy_fourier_modulus (x : ℕ → ℝ) (hg : IsGreedySeq x)
    (n : ℕ) (hn : 0 < n) (v h : ℕ) (hh : Odd h) :
    ‖∑ j ∈ Finset.range n, e (((2 ^ v * h : ℕ) : ℝ) * x j)‖ = (2 : ℝ) ^ (v + 1) * dv n v := by
  obtain ⟨P, _, hfouv⟩ := greedy_has_dyadic_prefix x hg n hn
  rw [← hfouv (2 ^ v * h)]
  exact P.norm_fourierSum_eq v h hh

/-! ## 5. Somme harmonique `S(n)`, constante optimale et réfutation de `O(log n)` -/

/-- La somme harmonique `S(x, n) = ∑_{ℓ=1}^{n} (1/ℓ) * ‖∑_{j=0}^{n-1} e(ℓ x_j)‖`. -/
@[expose]
public def S (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 n, (1 / (ℓ : ℝ)) * ‖∑ j ∈ Finset.range n, e ((ℓ : ℝ) * x j)‖

/-- Décomposition par valuation 2-adique : pour tout `n ≥ 1`,
    `S(x, n) = ∑_{v=0}^{L} 2 * d_v(n) * H_odd(n / 2^v)` avec `L = Nat.log 2 n`. -/
def Hodd (X : ℕ) : ℝ :=
  ∑ h ∈ (Finset.Icc 1 X).filter Odd, (1 / (h : ℝ))

theorem greedy_S_decomp (x : ℕ → ℝ) (hg : IsGreedySeq x) (n : ℕ) (hn : 0 < n) :
    S x n = ∑ v ∈ Finset.range (Nat.log 2 n + 1), 2 * dv n v * Hodd (n / 2 ^ v) := by
  unfold S Hodd
  have hmem : ∀ ℓ ∈ Finset.Icc 1 n, multiplicity 2 ℓ ∈ Finset.range (Nat.log 2 n + 1) := by
    intro ℓ hℓ
    rw [Finset.mem_range]
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hℓn : ℓ ≤ n := (Finset.mem_Icc.mp hℓ).2
    have hpow : 2 ^ multiplicity 2 ℓ ≤ n :=
      le_trans (Nat.le_of_dvd (by omega) (pow_multiplicity_dvd 2 ℓ)) hℓn
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hpow)
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  have hpow_pos : 0 < 2 ^ v := by positivity
  have hfin2 : FiniteMultiplicity 2 (2 ^ v) := Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, by positivity⟩
  refine Finset.sum_bij
    (fun ℓ _ => ℓ / 2 ^ v)
    (fun ℓ hℓ => ?_)
    (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq => ?_)
    (fun h hh => ?_)
    (fun ℓ hℓ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ ⊢
    have hdvd : 2 ^ v ∣ ℓ := hℓ.2 ▸ pow_multiplicity_dvd 2 ℓ
    have hℓeq : ℓ = 2 ^ v * (ℓ / 2 ^ v) := (Nat.mul_div_cancel' hdvd).symm
    refine ⟨⟨?_, Nat.div_le_div_right hℓ.1.2⟩, ?_⟩
    · have : 0 < ℓ / 2 ^ v := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hpow_pos
      omega
    · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2
      have hdvds : 2 ^ (v + 1) ∣ ℓ := by
        rw [hℓeq, pow_succ]; exact mul_dvd_mul_left (2 ^ v) h2
      have hfin : FiniteMultiplicity 2 ℓ := Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, by omega⟩
      have hv1 : v + 1 ≤ multiplicity 2 ℓ := hfin.pow_dvd_iff_le_multiplicity.mp hdvds
      omega
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ₁ hℓ₂
    have h1 : 2 ^ v ∣ ℓ₁ := hℓ₁.2 ▸ pow_multiplicity_dvd 2 ℓ₁
    have h2 : 2 ^ v ∣ ℓ₂ := hℓ₂.2 ▸ pow_multiplicity_dvd 2 ℓ₂
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hh
    refine ⟨2 ^ v * h, ?_, Nat.mul_div_right h hpow_pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hne : h ≠ 0 := by omega
    have hndvd : ¬ 2 ∣ h := fun h2 => Nat.not_even_iff_odd.mpr hh.2 (even_iff_two_dvd.mpr h2)
    have hval : multiplicity 2 (2 ^ v * h) = v := by
      have hprime : Prime (2 : ℕ) := Nat.prime_iff.mp (by norm_num)
      rw [Nat.multiplicity_mul (by positivity) hne, multiplicity_pow_self_of_prime hprime,
        multiplicity_eq_zero_of_not_dvd hndvd, add_zero]
    refine ⟨⟨by nlinarith, ?_⟩, hval⟩
    exact le_trans (Nat.mul_le_mul_left (2 ^ v) hh.1.2) (Nat.mul_div_le n (2 ^ v))
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ
    have hdvd : 2 ^ v ∣ ℓ := hℓ.2 ▸ pow_multiplicity_dvd 2 ℓ
    set h := ℓ / 2 ^ v
    have hℓeq : ℓ = 2 ^ v * h := (Nat.mul_div_cancel' hdvd).symm
    have hodd : Odd h := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2
      have hdvds : 2 ^ (v + 1) ∣ ℓ := by
        rw [hℓeq, pow_succ]; exact mul_dvd_mul_left (2 ^ v) h2
      have hfin : FiniteMultiplicity 2 ℓ := Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, by omega⟩
      have hv1 : v + 1 ≤ multiplicity 2 ℓ := hfin.pow_dvd_iff_le_multiplicity.mp hdvds
      omega
    rw [hℓeq, greedy_fourier_modulus x hg n hn v h hodd]
    have hpowR : (2 : ℝ) ^ (v + 1) = 2 * (2 : ℝ) ^ v := by rw [pow_succ]; ring
    rw [hpowR]; push_cast
    have hne : (2 : ℝ) ^ v ≠ 0 := by positivity
    have hne_h : (h : ℝ) ≠ 0 := by exact_mod_cast hodd.pos.ne'
    field_simp [hne, hne_h]

/-- **Contraste de taille** : pour `n = 2^m` (`m ≥ 1`), seule la fréquence `ℓ = 2^m`
    contribue et `S(2^m) = 1`. -/
theorem greedy_S_pow_two (x : ℕ → ℝ) (hg : IsGreedySeq x) (m : ℕ) (hm : 1 ≤ m) :
    S x (2 ^ m) = 1 := by
  have hn : 0 < 2 ^ m := by positivity
  rw [greedy_S_decomp x hg (2 ^ m) hn]
  have hlog : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by norm_num) m
  rw [hlog]
  have hterm : ∀ v ∈ Finset.range (m + 1),
      2 * dv (2 ^ m) v * Hodd (2 ^ m / 2 ^ v) = if v = m then 1 else 0 := by
    intro v hv
    have hvle : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    by_cases hvm : v = m
    · rw [ite_eq_left hvm, hvm]
      have hdv : dv (2 ^ m) m = 1 / 2 := by
        have h := two_pow_mul_dv (2 ^ m) m
        have hmod : 2 ^ m % 2 ^ (m + 1) = 2 ^ m := Nat.mod_eq_of_lt (by rw [pow_succ]; omega)
        rw [hmod, ite_eq_right (lt_irrefl _)] at h
        have hsub : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by rw [pow_succ]; omega
        rw [hsub] at h
        have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have h' : (2 : ℝ) ^ m * (2 * dv (2 ^ m) m) = (2 : ℝ) ^ m * 1 := by
          rw [pow_succ] at h; push_cast at h; linarith
        linarith [mul_left_cancel₀ hpos.ne' h']
      rw [hdv, Nat.div_self hn]
      simp [Hodd, Finset.filter_singleton, odd_one]
    · rw [ite_eq_right hvm]
      have hvlt : v < m := lt_of_le_of_ne hvle hvm
      have hdvd : 2 ^ (v + 1) ∣ 2 ^ m := pow_dvd_pow 2 hvlt
      have hdv : dv (2 ^ m) v = 0 := by
        have h := two_pow_mul_dv (2 ^ m) v
        have hmod : 2 ^ m % 2 ^ (v + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
        rw [hmod, ite_eq_left (by positivity)] at h
        simp only [Nat.cast_zero] at h
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (v + 1) := by positivity
        exact (mul_eq_zero.mp h).resolve_left hpos.ne'
      simp [hdv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (m + 1)) m]
  simp

/-! ### Bornes élémentaires sur la somme harmonique des impairs `Hodd(X)` -/

/-- Borne inférieure et supérieure uniforme sur `Hodd(X)` en fonction de `Nat.log 2 X` :
    pour tout `X ≥ 1`, `((log 2)/2) * Nat.log 2 X - 1 ≤ Hodd X ≤ ((log 2)/2) * Nat.log 2 X + 2`. -/
private lemma harmonic_bounds (N : ℕ) (hN : 1 ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ (∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ))) ∧
    (∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ))) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      constructor
      · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        simp only [Nat.reduceAdd, Nat.cast_ofNat, Finset.Icc_self, Finset.sum_singleton,
          Nat.cast_one, div_one]
        linarith
      · simp
    | succ k =>
      obtain ⟨hlo, hhi⟩ := ih (Nat.succ_pos k)
      have hsum : ∑ j ∈ Finset.Icc 1 (k + 2), (1 / (j : ℝ)) =
          (∑ j ∈ Finset.Icc 1 (k + 1), (1 / (j : ℝ))) + 1 / ((k + 2 : ℕ) : ℝ) := by
        have : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [this, Finset.sum_insert (by simp), add_comm]
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hk3 : (0 : ℝ) < (k + 3 : ℕ) := by positivity
      constructor
      · rw [hsum]
        have hstep : Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ) ≤
            1 / ((k + 2 : ℕ) : ℝ) := by
          rw [← Real.log_div hk3.ne' hk2.ne']
          calc Real.log (((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ))
              ≤ ((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 :=
                Real.log_le_sub_one_of_pos (div_pos hk3 hk2)
            _ = 1 / ((k + 2 : ℕ) : ℝ) := by push_cast; field_simp [hk2.ne']; ring
        linarith
      · rw [hsum]
        have hstep : 1 / ((k + 2 : ℕ) : ℝ) ≤
            Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
          rw [Real.log_div hk1.ne' hk2.ne'] at h1
          have h2 : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = -1 / ((k + 2 : ℕ) : ℝ) := by
            push_cast; field_simp [hk2.ne']; ring
          have h3 : -1 / ((k + 2 : ℕ) : ℝ) = -(1 / ((k + 2 : ℕ) : ℝ)) := by ring
          linarith
        linarith

private lemma Hodd_eq_sub (X : ℕ) :
    Hodd X = (∑ k ∈ Finset.Icc 1 X, (1 / (k : ℝ))) -
      (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 1 (X / 2), (1 / (k : ℝ))) := by
  unfold Hodd
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) Odd (fun k => 1 / (k : ℝ))
  have heven : ∑ k ∈ (Finset.Icc 1 X).filter (fun k => ¬ Odd k), (1 / (k : ℝ)) =
      (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 1 (X / 2), (1 / (k : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun k _ => k / 2)
      (fun k hk => ?_)
      (fun k₁ hk₁ k₂ hk₂ heq => ?_)
      (fun m hm => ?_)
      (fun k hk => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have h2 : 2 ∣ k := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hk.2)
      exact ⟨by omega, Nat.div_le_div_right hk.1.2⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      have h1 : 2 ∣ k₁ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hk₁.2)
      have h2 : 2 ∣ k₂ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hk₂.2)
      omega
    · simp only [Finset.mem_Icc] at hm
      refine ⟨2 * m, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.not_odd_iff_even]; exact even_two_mul m
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      have h2 : 2 ∣ k := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hk.2)
      have hkeq : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' h2).symm
      rw [hkeq]; ring
  linarith

lemma Hodd_bounds_natLog (X : ℕ) (hX : 1 ≤ X) :
    (Real.log 2 / 2) * (Nat.log 2 X : ℝ) - 1 ≤ Hodd X ∧
    Hodd X ≤ (Real.log 2 / 2) * (Nat.log 2 X : ℝ) + 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hpow_le : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hX_lt : (X : ℝ) < (2 : ℝ) ^ (Nat.log 2 X + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
  have hlogX_lo : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow_le
  have hlogX_hi : Real.log (X : ℝ) ≤ ((Nat.log 2 X : ℝ) + 1) * Real.log 2 := by
    calc Real.log (X : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 X + 1)) :=
          Real.log_le_log (by exact_mod_cast hX) hX_lt.le
      _ = ((Nat.log 2 X : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  rw [Hodd_eq_sub]
  obtain ⟨hXlo, hXhi⟩ := harmonic_bounds X hX
  by_cases hX2 : X / 2 = 0
  · have hX1 : X = 1 := by omega
    subst hX1
    simp only [Nat.log_one_right, Nat.cast_zero, mul_zero, zero_sub, zero_add,
      Nat.reduceDiv, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty,
      Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
    constructor <;> norm_num
  · have hX2_ge : 1 ≤ X / 2 := Nat.pos_of_ne_zero hX2
    obtain ⟨h2lo, h2hi⟩ := harmonic_bounds (X / 2) hX2_ge
    have h2_le : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
      have : 2 * (X / 2) ≤ X := Nat.mul_div_le X 2
      have : 2 * ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
      linarith
    have h2_ge : (X : ℝ) / 2 ≤ ((X / 2 + 1 : ℕ) : ℝ) := by
      have : X ≤ 2 * (X / 2 + 1) := by omega
      have : (X : ℝ) ≤ 2 * ((X / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hlog2_hi : Real.log ((X / 2 : ℕ) : ℝ) ≤ Real.log (X : ℝ) - Real.log 2 := by
      calc Real.log ((X / 2 : ℕ) : ℝ)
          ≤ Real.log ((X : ℝ) / 2) := Real.log_le_log (by exact_mod_cast hX2_ge) h2_le
        _ = Real.log (X : ℝ) - Real.log 2 := Real.log_div (by positivity) (by norm_num)
    have hlog2_lo : Real.log (X : ℝ) - Real.log 2 ≤ Real.log ((X / 2 + 1 : ℕ) : ℝ) := by
      calc Real.log (X : ℝ) - Real.log 2
          = Real.log ((X : ℝ) / 2) := (Real.log_div (by positivity) (by norm_num)).symm
        _ ≤ Real.log ((X / 2 + 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) h2_ge
    have hlog_succ : Real.log (X : ℝ) ≤ Real.log ((X + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hX) (by exact_mod_cast Nat.le_succ X)
    constructor
    · linarith
    · linarith

/-! ### Inégalité de récurrence sur `d_v(n)` et somme pondérée -/

lemma dv_step_le (n v : ℕ) (hv : 1 ≤ v) :
    2 * dv n v + dv n (v - 1) ≤ 1 := by
  set u := (n : ℝ) / (2 : ℝ) ^ (v + 1)
  have hu2 : (n : ℝ) / (2 : ℝ) ^ (v - 1 + 1) = 2 * u := by
    have hv' : v - 1 + 1 = v := Nat.sub_add_cancel hv
    rw [hv']
    simp only [u, pow_succ]
    have hne : (2 : ℝ) ^ v ≠ 0 := by positivity
    field_simp [hne]
  unfold dv
  rw [hu2]
  have h0 : 0 ≤ Int.fract u := Int.fract_nonneg u
  have h1 : Int.fract u < 1 := Int.fract_lt_one u
  have hfu : 2 * u = 2 * Int.fract u + ((2 * ⌊u⌋ : ℤ) : ℝ) := by
    push_cast; linarith [Int.fract_add_floor u]
  rw [hfu, Int.fract_add_intCast]
  by_cases hlt : Int.fract u < 1 / 2
  · have hfr : Int.fract (2 * Int.fract u) = 2 * Int.fract u :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr]
    have hm1 : min (Int.fract u) (1 - Int.fract u) = Int.fract u := min_eq_left (by linarith)
    rw [hm1]
    have hm2 : min (2 * Int.fract u) (1 - 2 * Int.fract u) ≤ 1 - 2 * Int.fract u :=
      min_le_right _ _
    linarith
  · have hsub : 2 * Int.fract u = (2 * Int.fract u - 1) + (1 : ℤ) := by push_cast; ring
    rw [hsub, Int.fract_add_intCast]
    have hfr : Int.fract (2 * Int.fract u - 1) = 2 * Int.fract u - 1 :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr]
    have hm1 : min (Int.fract u) (1 - Int.fract u) = 1 - Int.fract u := min_eq_right (by linarith)
    rw [hm1]
    have hm2 : min (2 * Int.fract u - 1) (1 - (2 * Int.fract u - 1)) ≤ 2 * Int.fract u - 1 :=
      min_le_left _ _
    linarith

lemma three_mul_sum_dv_le (n j : ℕ) :
    3 * ∑ v ∈ Finset.range (j + 1), dv n v ≤ (j : ℝ) + 2 * dv n 0 + dv n j := by
  induction j with
  | zero => simp; linarith
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep := dv_step_le n (m + 1) (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel] at hstep
    push_cast
    linarith

lemma weighted_sum_dv_le (n L : ℕ) :
    ∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ) * dv n v ≤
      (L : ℝ) ^ 2 / 6 + (L : ℝ) := by
  have hrewrite : ∀ L : ℕ,
      ∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ) * dv n v =
        ∑ j ∈ Finset.range L, ∑ v ∈ Finset.range (j + 1), dv n v := by
    intro L
    induction L with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ (fun j => ∑ v ∈ Finset.range (j + 1), dv n v) m, ← ih]
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvle : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      rw [Nat.cast_sub (by omega), Nat.cast_sub hvle]; push_cast; ring
  rw [hrewrite L]
  have hbound : ∑ j ∈ Finset.range L, ∑ v ∈ Finset.range (j + 1), dv n v ≤
      ∑ j ∈ Finset.range L, ((j : ℝ) / 3 + 1 / 2) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := three_mul_sum_dv_le n j
    have hd0 := dv_le_half n 0
    have hdj := dv_le_half n j
    linarith
  calc ∑ j ∈ Finset.range L, ∑ v ∈ Finset.range (j + 1), dv n v
      ≤ ∑ j ∈ Finset.range L, ((j : ℝ) / 3 + 1 / 2) := hbound
    _ = (1 / 3 : ℝ) * (∑ j ∈ Finset.range L, (j : ℝ)) + (1 / 2 : ℝ) * (L : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_comm (L : ℝ)]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = (L : ℝ) ^ 2 / 6 + (L : ℝ) / 3 := by
          have hsum : ∑ j ∈ Finset.range L, (j : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
            rw [← Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) L]
            exact sum_fin_natCast L
          rw [hsum]; ring
    _ ≤ (L : ℝ) ^ 2 / 6 + (L : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) L]

/-- **Majoration uniforme** de `S(x, n)` pour toute suite gloutonne et tout `n ≥ 1`. -/
theorem greedy_S_upper_bound (x : ℕ → ℝ) (hg : IsGreedySeq x) (n : ℕ) (hn : 1 ≤ n) :
    S x n ≤ (1 / (6 * Real.log 2)) * (Real.log (n : ℝ)) ^ 2 + 4 * (Real.log (n : ℝ) + 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  set L := Nat.log 2 n
  have hL_le : (L : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have hL_nonneg : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [greedy_S_decomp x hg n hn]
  have hsum_le : ∑ v ∈ Finset.range (L + 1), 2 * dv n v * Hodd (n / 2 ^ v) ≤
      ∑ v ∈ Finset.range (L + 1), 2 * dv n v * ((Real.log 2 / 2) * ((L - v : ℕ) : ℝ) + 2) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have hvle : v ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    have hdiv_ge : 1 ≤ n / 2 ^ v := by
      have hpow : 2 ^ v ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) hvle)
        (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
      exact Nat.div_pos hpow (by positivity)
    have hlog_div : Nat.log 2 (n / 2 ^ v) = L - v := by
      have h1 : Nat.log 2 (n / 2 ^ v) ≤ L - v := by
        by_contra hlt; push_neg at hlt
        have hpow1 : 2 ^ (L - v + 1) ≤ n / 2 ^ v :=
          le_trans (Nat.pow_le_pow_right (by norm_num) hlt)
            (Nat.pow_log_le_self 2 (by omega : n / 2 ^ v ≠ 0))
        have hpow2 : 2 ^ (L + 1) ≤ n := by
          calc 2 ^ (L + 1) = 2 ^ v * 2 ^ (L - v + 1) := by
                rw [← pow_add]; congr 1; omega
            _ ≤ 2 ^ v * (n / 2 ^ v) := Nat.mul_le_mul_left _ hpow1
            _ ≤ n := Nat.mul_div_le n (2 ^ v)
        exact absurd hpow2 (not_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) n))
      have h2 : L - v ≤ Nat.log 2 (n / 2 ^ v) := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        have hpow : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
        rw [Nat.le_div_iff_mul_le (by positivity)]
        calc 2 ^ (L - v) * 2 ^ v = 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel hvle]
          _ ≤ n := hpow
      omega
    have hH := (Hodd_bounds_natLog (n / 2 ^ v) hdiv_ge).2
    rw [hlog_div] at hH
    have hdvn : 0 ≤ 2 * dv n v := by linarith [dv_nonneg n v]
    exact mul_le_mul_of_nonneg_left hH hdvn
  have hsplit : ∑ v ∈ Finset.range (L + 1),
      2 * dv n v * ((Real.log 2 / 2) * ((L - v : ℕ) : ℝ) + 2) =
      Real.log 2 * (∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ) * dv n v) +
        4 * (∑ v ∈ Finset.range (L + 1), dv n v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hw := weighted_sum_dv_le n L
  have hdsum : ∑ v ∈ Finset.range (L + 1), dv n v ≤ (L : ℝ) / 3 + 1 / 2 := by
    have := three_mul_sum_dv_le n L
    linarith [dv_le_half n 0, dv_le_half n L]
  have hsq : Real.log 2 * ((L : ℝ) ^ 2 / 6) ≤ (1 / (6 * Real.log 2)) * (Real.log (n : ℝ)) ^ 2 := by
    have h1 : (L : ℝ) ^ 2 * (Real.log 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by
      have hmul : 0 ≤ (L : ℝ) * Real.log 2 := by positivity
      nlinarith
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (mul_pos (by norm_num) hlog2_pos)]
    linarith
  have hlin : Real.log 2 * (L : ℝ) + 4 * ((L : ℝ) / 3 + 1 / 2) ≤ 4 * (Real.log (n : ℝ) + 1) := by
    have hLlog : (L : ℝ) ≤ 2 * Real.log (n : ℝ) := by nlinarith
    nlinarith
  have h_final_le : Real.log 2 * (∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ) * dv n v) +
      4 * (∑ v ∈ Finset.range (L + 1), dv n v) ≤
      (1 / (6 * Real.log 2)) * (Real.log (n : ℝ)) ^ 2 + 4 * (Real.log (n : ℝ) + 1) := by
    nlinarith
  change ∑ v ∈ Finset.range (L + 1), 2 * dv n v * Hodd (n / 2 ^ v) ≤ _
  linarith

/-! ### Sous-suite optimale `n_m = (4^m - 1) / 3` -/

/-- La sous-suite optimale `n_m = (4^m - 1) / 3 = 1 + 4 + ⋯ + 4^{m-1}`. -/
def subseq (m : ℕ) : ℕ := (4 ^ m - 1) / 3

lemma three_mul_subseq (m : ℕ) : 3 * subseq m = 4 ^ m - 1 := by
  unfold subseq
  refine Nat.mul_div_cancel' ?_
  induction m with
  | zero => simp
  | succ k ih =>
    have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    have : 4 ^ (k + 1) - 1 = 4 * (4 ^ k - 1) + 3 := by rw [pow_succ]; omega
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right ih 4) dvd_rfl

lemma subseq_pos (m : ℕ) (hm : 1 ≤ m) : 0 < subseq m := by
  have h := three_mul_subseq m
  have h4 : 4 ≤ 4 ^ m := calc 4 = 4 ^ 1 := by norm_num
    _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

lemma log2_subseq (m : ℕ) (hm : 1 ≤ m) : Nat.log 2 (subseq m) = 2 * m - 2 := by
  have h := three_mul_subseq m
  have h4eq : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hpow4 : 2 ^ (2 * m) = 4 * 2 ^ (2 * m - 2) := by
    have hadd : (2 * m - 2) + 2 = 2 * m := by omega
    calc 2 ^ (2 * m) = 2 ^ ((2 * m - 2) + 2) := by rw [hadd]
      _ = 2 ^ (2 * m - 2) * 2 ^ 2 := by rw [pow_add]
      _ = 4 * 2 ^ (2 * m - 2) := by ring
  have hge1 : 1 ≤ 2 ^ (2 * m - 2) := Nat.one_le_pow _ 2 (by norm_num)
  have hlo : 2 ^ (2 * m - 2) ≤ subseq m := by omega
  have hpow2 : 2 ^ (2 * m - 2 + 1) = 2 * 2 ^ (2 * m - 2) := by rw [pow_succ]; ring
  have hhi : subseq m < 2 ^ (2 * m - 2 + 1) := by omega
  exact le_antisymm
    (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (subseq_pos m hm).ne' hhi))
    (Nat.le_log_of_pow_le (by norm_num) hlo)

/-- **Approximation exacte sur la sous-suite** :
    pour tout `m ≥ 1` et `0 ≤ v ≤ 2m - 2`, `|d_v(n_m) - 1/3| ≤ 2^{-(v+1)}`. -/
theorem dist_subseq_approx (m v : ℕ) (hm : 1 ≤ m) (hv : v ≤ 2 * m - 2) :
    |dv (subseq m) v - 1 / 3| ≤ 1 / (2 : ℝ) ^ (v + 1) := by
  have h3 := three_mul_subseq m
  have h4eq : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h3R : 3 * (subseq m : ℝ) = (2 : ℝ) ^ (2 * m) - 1 := by
    have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ 2 (by norm_num)
    rw [h4eq] at h3
    have := congrArg (Nat.cast (R := ℝ)) h3
    push_cast [Nat.cast_sub h1] at this
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (v + 1) := by positivity
  have hpow_ne : (2 : ℝ) ^ (v + 1) ≠ 0 := hpow_pos.ne'
  set u := (subseq m : ℝ) / (2 : ℝ) ^ (v + 1)
  -- 3 * u = 2^{2m - v - 1} - 1 / 2^{v+1}
  set k := 2 * m - v - 1
  have hk_eq : k + (v + 1) = 2 * m := by omega
  have h3u : 3 * u = (2 : ℝ) ^ k - 1 / (2 : ℝ) ^ (v + 1) := by
    have hpow : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ k * (2 : ℝ) ^ (v + 1) := by
      rw [← pow_add, hk_eq]
    simp only [u]; field_simp [hpow_ne]; linarith [h3R, hpow]
  -- Distinction selon la parité de v (donc 2^k mod 3 ∈ {1, 2})
  have hmod : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
    have hne0 : ¬ 3 ∣ 2 ^ k := by
      intro hd
      have := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) hd)
      omega
    have := Nat.mod_lt (2 ^ k) (by norm_num : 0 < 3)
    omega
  set q := 2 ^ k / 3
  have hε_lt : 1 / (3 * (2 : ℝ) ^ (v + 1)) ≤ 1 / 6 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (v + 1) := calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (v + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
  rcases hmod with hmod1 | hmod2
  · have h2k : (2 : ℝ) ^ k = 3 * (q : ℝ) + 1 := by
      have : 2 ^ k = 3 * q + 1 := by omega
      exact_mod_cast this
    have hu_eq : u = (1 / 3 - 1 / (3 * (2 : ℝ) ^ (v + 1))) + (q : ℤ) := by
      push_cast; field_simp [hpow_ne] at h3u ⊢; nlinarith
    have hfr : Int.fract u = 1 / 3 - 1 / (3 * (2 : ℝ) ^ (v + 1)) := by
      rw [hu_eq, Int.fract_add_intCast]
      have hpos_eps : 0 < 1 / (3 * (2 : ℝ) ^ (v + 1)) := by positivity
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hdv : dv (subseq m) v = 1 / 3 - 1 / (3 * (2 : ℝ) ^ (v + 1)) := by
      unfold dv; rw [hfr]
      exact min_eq_left (by linarith [one_div_pos.mpr (by positivity : (0:ℝ) < 3 * 2^(v+1))])
    rw [hdv, abs_le]
    have hpos : 0 ≤ 1 / (3 * (2 : ℝ) ^ (v + 1)) := by positivity
    have hle : 1 / (3 * (2 : ℝ) ^ (v + 1)) ≤ 1 / (2 : ℝ) ^ (v + 1) := by
      rw [one_div_le_one_div (by positivity) hpow_pos]; linarith
    constructor <;> linarith
  · have h2k : (2 : ℝ) ^ k = 3 * (q : ℝ) + 2 := by
      have : 2 ^ k = 3 * q + 2 := by omega
      exact_mod_cast this
    have hu_eq : u = (2 / 3 - 1 / (3 * (2 : ℝ) ^ (v + 1))) + (q : ℤ) := by
      push_cast; field_simp [hpow_ne] at h3u ⊢; nlinarith
    have hfr : Int.fract u = 2 / 3 - 1 / (3 * (2 : ℝ) ^ (v + 1)) := by
      rw [hu_eq, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [one_div_pos.mpr (by positivity : (0:ℝ) < 3 * 2^(v+1))]⟩
    have hdv : dv (subseq m) v = 1 / 3 + 1 / (3 * (2 : ℝ) ^ (v + 1)) := by
      unfold dv; rw [hfr]
      have : 1 - (2 / 3 - 1 / (3 * (2 : ℝ) ^ (v + 1))) = 1 / 3 + 1 / (3 * (2 : ℝ) ^ (v + 1)) := by ring
      rw [this]
      exact min_eq_right (by linarith)
    rw [hdv, abs_le]
    have hpos : 0 ≤ 1 / (3 * (2 : ℝ) ^ (v + 1)) := by positivity
    have hle : 1 / (3 * (2 : ℝ) ^ (v + 1)) ≤ 1 / (2 : ℝ) ^ (v + 1) := by
      rw [one_div_le_one_div (by positivity) hpow_pos]; linarith
    constructor <;> linarith

private lemma sum_geom_half_le (N : ℕ) :
    ∑ v ∈ Finset.range N, (1 / (2 : ℝ) ^ (v + 1)) ≤ 1 := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsum : ∀ M : ℕ, ∑ v ∈ Finset.range M, (1 / (2 : ℝ) ^ (v + 1)) = 1 - 1 / (2 : ℝ) ^ M := by
      intro M
      induction M with
      | zero => simp
      | succ j ihj =>
        rw [Finset.sum_range_succ, ihj, pow_succ]
        have hne : (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [hne]; ring
    rw [hsum (k + 1)]
    linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))]

/-- **Minoration sur la sous-suite optimale** `n_m = (4^m - 1) / 3`. -/
theorem greedy_S_subseq_lower_bound (x : ℕ → ℝ) (hg : IsGreedySeq x) (m : ℕ) (hm : 1 ≤ m) :
    (1 / (6 * Real.log 2)) * (Real.log (subseq m : ℝ)) ^ 2 -
      4 * (Real.log (subseq m : ℝ) + 1) ≤ S x (subseq m) := by
  set n := subseq m
  have hn : 1 ≤ n := subseq_pos m hm
  set L := 2 * m - 2
  have hlog_eq : Nat.log 2 n = L := log2_subseq m hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hL_ge : Real.log (n : ℝ) - Real.log 2 ≤ (L : ℝ) * Real.log 2 := by
    have hlt : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by
      rw [← hlog_eq]; exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
    have hlog_lt : Real.log (n : ℝ) ≤ ((L : ℝ) + 1) * Real.log 2 := by
      calc Real.log (n : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (L + 1)) := Real.log_le_log (by exact_mod_cast hn) hlt.le
        _ = ((L : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    linarith
  have hL_le : (L : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← hlog_eq, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [greedy_S_decomp x hg n hn, hlog_eq]
  have hterm_lb : ∑ v ∈ Finset.range (L + 1), 2 * dv n v * ((Real.log 2 / 2) * ((L - v : ℕ) : ℝ) - 1) ≤
      ∑ v ∈ Finset.range (L + 1), 2 * dv n v * Hodd (n / 2 ^ v) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have hvle : v ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    have hdiv_ge : 1 ≤ n / 2 ^ v := by
      have hpow : 2 ^ v ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) hvle)
        (by rw [← hlog_eq]; exact Nat.pow_log_le_self 2 (by omega : n ≠ 0))
      exact Nat.div_pos hpow (by positivity)
    have hlog_div : Nat.log 2 (n / 2 ^ v) = L - v := by
      have h1 : Nat.log 2 (n / 2 ^ v) ≤ L - v := by
        by_contra hlt; push_neg at hlt
        have hpow1 : 2 ^ (L - v + 1) ≤ n / 2 ^ v :=
          le_trans (Nat.pow_le_pow_right (by norm_num) hlt)
            (Nat.pow_log_le_self 2 (by omega : n / 2 ^ v ≠ 0))
        have hpow2 : 2 ^ (L + 1) ≤ n := by
          calc 2 ^ (L + 1) = 2 ^ v * 2 ^ (L - v + 1) := by rw [← pow_add]; congr 1; omega
            _ ≤ 2 ^ v * (n / 2 ^ v) := Nat.mul_le_mul_left _ hpow1
            _ ≤ n := Nat.mul_div_le n (2 ^ v)
        have hlt_n := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
        rw [hlog_eq] at hlt_n; omega
      have h2 : L - v ≤ Nat.log 2 (n / 2 ^ v) := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        have hpow : 2 ^ L ≤ n := by rw [← hlog_eq]; exact Nat.pow_log_le_self 2 (by omega : n ≠ 0)
        rw [Nat.le_div_iff_mul_le (by positivity)]
        calc 2 ^ (L - v) * 2 ^ v = 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel hvle]
          _ ≤ n := hpow
      omega
    have hH := (Hodd_bounds_natLog (n / 2 ^ v) hdiv_ge).1
    rw [hlog_div] at hH
    exact mul_le_mul_of_nonneg_left hH (by linarith [dv_nonneg n v])
  have hsplit : ∑ v ∈ Finset.range (L + 1),
      2 * dv n v * ((Real.log 2 / 2) * ((L - v : ℕ) : ℝ) - 1) =
      Real.log 2 * (∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ) * dv n v) -
        2 * (∑ v ∈ Finset.range (L + 1), dv n v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hw_lb : (L : ℝ) ^ 2 / 6 - (L : ℝ) ≤
      ∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ) * dv n v := by
    have h1 : ∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ) * (1 / 3 - 1 / (2 : ℝ) ^ (v + 1)) ≤
        ∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ) * dv n v := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hvle : v ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      have happ := dist_subseq_approx m v hm hvle
      have hdv_lb : 1 / 3 - 1 / (2 : ℝ) ^ (v + 1) ≤ dv n v := by linarith [(abs_le.mp happ).1]
      exact mul_le_mul_of_nonneg_left hdv_lb (Nat.cast_nonneg _)
    have hsum_tri : ∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
      have hrev : ∀ M : ℕ, ∑ v ∈ Finset.range (M + 1), ((M - v : ℕ) : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
        intro M
        induction M with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, add_zero]
          have : ∑ v ∈ Finset.range (k + 1), ((k + 1 - v : ℕ) : ℝ) =
              ∑ v ∈ Finset.range (k + 1), (((k - v : ℕ) : ℝ) + 1) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hvle : v ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
            rw [Nat.cast_sub (by omega), Nat.cast_sub hvle]; push_cast; ring
          rw [this, Finset.sum_add_distrib, ihk]; simp; push_cast; ring
      exact hrev L
    have herr : ∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (v + 1)) ≤ (L : ℝ) := by
      calc ∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (v + 1))
          ≤ ∑ v ∈ Finset.range (L + 1), (L : ℝ) * (1 / (2 : ℝ) ^ (v + 1)) := by
            refine Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le L v) (by positivity)
        _ = (L : ℝ) * ∑ v ∈ Finset.range (L + 1), (1 / (2 : ℝ) ^ (v + 1)) := by
            rw [Finset.mul_sum]
        _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left (sum_geom_half_le (L + 1)) (Nat.cast_nonneg _)
        _ = (L : ℝ) := mul_one _
    have hsub : ∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ) * (1 / 3 - 1 / (2 : ℝ) ^ (v + 1)) =
        (1 / 3 : ℝ) * (∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ)) -
          ∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (v + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hsub, hsum_tri] at h1
    linarith
  have hdsum : ∑ v ∈ Finset.range (L + 1), dv n v ≤ (L : ℝ) / 3 + 1 / 2 := by
    have := three_mul_sum_dv_le n L
    linarith [dv_le_half n 0, dv_le_half n L]
  have hsq_lb : (1 / (6 * Real.log 2)) * (Real.log (n : ℝ)) ^ 2 - Real.log (n : ℝ) / 3 ≤
      Real.log 2 * ((L : ℝ) ^ 2 / 6) := by
    by_cases hm1 : m = 1
    · have hn1 : n = 1 := by simp [n, subseq, hm1]
      rw [hn1]; simp; positivity
    · have hm2 : 2 ≤ m := by omega
      have hn_ge2 : 2 ≤ n := by
        have h3 := three_mul_subseq m
        have h4 : 16 ≤ 4 ^ m := calc 16 = 4 ^ 2 := by norm_num
          _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
        omega
      have hlog_ge2 : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn_ge2)
      have h1 : (Real.log (n : ℝ) - Real.log 2) ^ 2 ≤ ((L : ℝ) * Real.log 2) ^ 2 := by
        have h0 : 0 ≤ (L : ℝ) * Real.log 2 := by positivity
        nlinarith
      have hne : (0 : ℝ) < 6 * Real.log 2 := by positivity
      rw [sub_le_iff_le_add]
      have hdiv : (Real.log (n : ℝ) - Real.log 2) ^ 2 / (6 * Real.log 2) ≤
          Real.log 2 * ((L : ℝ) ^ 2 / 6) := by
        rw [div_le_iff₀ hne]
        nlinarith
      have hexp : (1 / (6 * Real.log 2)) * (Real.log (n : ℝ)) ^ 2 =
          (Real.log (n : ℝ) - Real.log 2) ^ 2 / (6 * Real.log 2) +
            Real.log (n : ℝ) / 3 - Real.log 2 / 6 := by
        field_simp [hne.ne']; ring
      linarith
  have hlin : Real.log 2 * (L : ℝ) + 2 * ((L : ℝ) / 3 + 1 / 2) ≤ 4 * (Real.log (n : ℝ) + 1) - Real.log (n : ℝ) / 3 := by
    have hLlog : (L : ℝ) ≤ 2 * Real.log (n : ℝ) := by nlinarith
    nlinarith
  have h_final : (1 / (6 * Real.log 2)) * (Real.log (n : ℝ)) ^ 2 - 4 * (Real.log (n : ℝ) + 1) ≤
      Real.log 2 * (∑ v ∈ Finset.range (L + 1), ((L - v : ℕ) : ℝ) * dv n v) -
        2 * (∑ v ∈ Finset.range (L + 1), dv n v) := by
    nlinarith
  change _ ≤ ∑ v ∈ Finset.range (L + 1), 2 * dv n v * Hodd (n / 2 ^ v)
  linarith

/-- **Réfutation de la borne `O(log n)`** (avec constante arbitraire et point initial arbitraire). -/
public theorem greedy_refutes_O_log (x : ℕ → ℝ) (hg : IsGreedySeq x) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → S x n ≤ C * (Real.log (n : ℝ) + 1) := by
  rintro ⟨C, hC⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set α := 1 / (6 * Real.log 2)
  have hα_pos : 0 < α := by positivity
  -- Choisir m assez grand pour que log(subseq m) soit très grand
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (6 * Real.log 2 * (max C 0 + 5) / Real.log 2 + 2))
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    exact_mod_cast this.le
  set n := subseq m
  have hn : 1 ≤ n := subseq_pos m hm1
  have hlo := greedy_S_subseq_lower_bound x hg m hm1
  have hhi := hC n hn
  have hlog_ge : (2 * (m : ℝ) - 2) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hpow : 2 ^ (2 * m - 2) ≤ n := by
      have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      rwa [log2_subseq m hm1] at this
    have hcast : ((2 * m - 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
    have hsub : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rwa [hsub] at hcast
  have hlog_big : 6 * Real.log 2 * (max C 0 + 5) < Real.log (n : ℝ) := by
    have h2 : 6 * Real.log 2 * (max C 0 + 5) / Real.log 2 + 2 < (m : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hm
    have h3 : 6 * Real.log 2 * (max C 0 + 5) < ((m : ℝ) - 2) * Real.log 2 := by
      have := mul_lt_mul_of_pos_right (show 6 * Real.log 2 * (max C 0 + 5) / Real.log 2 < (m : ℝ) - 2 by linarith) hlog2_pos
      rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at this
    have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlog_gt1 : 1 ≤ Real.log (n : ℝ) := by
    have : 6 * Real.log 2 * 5 ≤ 6 * Real.log 2 * (max C 0 + 5) := by
      nlinarith [le_max_right C 0]
    nlinarith [Real.log_two_gt_d9]
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hcontr : α * (Real.log (n : ℝ)) ^ 2 ≤ (max C 0 + 4) * (Real.log (n : ℝ) + 1) := by
    have : C * (Real.log (n : ℝ) + 1) ≤ max C 0 * (Real.log (n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hC_le (by linarith)
    linarith
  have hα_mul : α * Real.log (n : ℝ) > max C 0 + 5 := by
    change (1 / (6 * Real.log 2)) * Real.log (n : ℝ) > max C 0 + 5
    rw [one_div_mul_eq_div, gt_iff_lt, lt_div_iff₀ (by positivity)]
    linarith
  have hstrict : (max C 0 + 4) * (Real.log (n : ℝ) + 1) < α * (Real.log (n : ℝ)) ^ 2 := by
    have hM_nn : 0 ≤ max C 0 := le_max_right C 0
    have h1 : (max C 0 + 5) * Real.log (n : ℝ) < α * (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have h2 : (max C 0 + 4) * (Real.log (n : ℝ) + 1) ≤ (max C 0 + 5) * Real.log (n : ℝ) := by
      have : max C 0 + 4 ≤ Real.log (n : ℝ) := by
        have : 6 * Real.log 2 > 3 := by linarith [Real.log_two_gt_d9]
        nlinarith
      nlinarith
    linarith
  linarith

/-- **Théorème principal OPEN-059** : pour toute suite gloutonne et tout départage des égalités,
    `limsup_{n → ∞} S(n) / (log n)² = 1 / (6 log 2)`. -/
public theorem greedy_limsup_eq (x : ℕ → ℝ) (hg : IsGreedySeq x) :
    Filter.limsup (fun n : ℕ => S x n / (Real.log (n : ℝ)) ^ 2) Filter.atTop =
      1 / (6 * Real.log 2) := by
  set α := 1 / (6 * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_tendsto : Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsubseq_tendsto : Tendsto subseq Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun m hm => ?_⟩
    have hm1 : 1 ≤ m := by omega
    have hpow : 2 ^ (2 * m - 2) ≤ subseq m := by
      have := Nat.pow_log_le_self 2 (subseq_pos m hm1).ne'
      rwa [log2_subseq m hm1] at this
    have hlin : m ≤ 2 ^ (2 * m - 2) := by
      have h1 : m - 1 ≤ 2 * m - 2 := by omega
      have h2 : m - 1 < 2 ^ (m - 1) := Nat.lt_two_pow_self
      have h3 : 2 ^ (m - 1) ≤ 2 ^ (2 * m - 2) := Nat.pow_le_pow_right (by norm_num) h1
      omega
    omega
  have herr_tendsto : Tendsto (fun n : ℕ => 4 * (Real.log (n : ℝ) + 1) / (Real.log (n : ℝ)) ^ 2)
      Filter.atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => 4 * (t + 1) / t ^ 2) Filter.atTop (nhds 0) := by
      have heq : (fun t : ℝ => 4 * (t + 1) / t ^ 2) =ᶠ[atTop] (fun t : ℝ => 4 / t + 4 / t ^ 2) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ht.ne']
      refine Filter.Tendsto.congr' heq.symm ?_
      have hinv : Tendsto (fun t : ℝ => 4 / t) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_id
      have hinv2 : Tendsto (fun t : ℝ => 4 / t ^ 2) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa using hinv.add hinv2
    exact h1.comp hlog_tendsto
  -- Encadrement global et sur la sous-suite
  have h_upper : ∀ᶠ n : ℕ in atTop,
      S x n / (Real.log (n : ℝ)) ^ 2 ≤
        α + 4 * (Real.log (n : ℝ) + 1) / (Real.log (n : ℝ)) ^ 2 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hsq_pos : 0 < (Real.log (n : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
    have hb := greedy_S_upper_bound x hg n (by omega)
    rw [div_le_iff₀ hsq_pos]
    have : (α + 4 * (Real.log (n : ℝ) + 1) / (Real.log (n : ℝ)) ^ 2) * (Real.log (n : ℝ)) ^ 2 =
        α * (Real.log (n : ℝ)) ^ 2 + 4 * (Real.log (n : ℝ) + 1) := by
      field_simp [hsq_pos.ne']
    linarith
  have h_sub_lower : ∀ᶠ m : ℕ in atTop,
      α - 4 * (Real.log (subseq m : ℝ) + 1) / (Real.log (subseq m : ℝ)) ^ 2 ≤
        S x (subseq m) / (Real.log (subseq m : ℝ)) ^ 2 := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hn_ge2 : 2 ≤ subseq m := by
      have h := three_mul_subseq m
      have h4 : 16 ≤ 4 ^ m := calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      omega
    have hlog_pos : 0 < Real.log (subseq m : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < subseq m by omega))
    have hsq_pos : 0 < (Real.log (subseq m : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
    have hb := greedy_S_subseq_lower_bound x hg m (by omega)
    rw [le_div_iff₀ hsq_pos]
    have : (α - 4 * (Real.log (subseq m : ℝ) + 1) / (Real.log (subseq m : ℝ)) ^ 2) *
        (Real.log (subseq m : ℝ)) ^ 2 =
        α * (Real.log (subseq m : ℝ)) ^ 2 - 4 * (Real.log (subseq m : ℝ) + 1) := by
      field_simp [hsq_pos.ne']
    linarith
  have h_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ S x n / (Real.log (n : ℝ)) ^ 2 := by
    filter_upwards [eventually_ge_atTop 2] with n _
    refine div_nonneg ?_ (sq_nonneg _)
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (by positivity) (norm_nonneg _)
  -- Bornitude pour Filter.limsup
  have h_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => S x n / (Real.log (n : ℝ)) ^ 2) := by
    refine ⟨α + 1, ?_⟩
    rw [Filter.eventually_map]
    have hev : ∀ᶠ n : ℕ in atTop, 4 * (Real.log (n : ℝ) + 1) / (Real.log (n : ℝ)) ^ 2 < 1 :=
      herr_tendsto.eventually (gt_mem_nhds one_pos)
    filter_upwards [h_upper, hev] with n hn1 hn2
    linarith
  have h_cobdd_below : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => S x n / (Real.log (n : ℝ)) ^ 2) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0) (by filter_upwards [h_nonneg] with n hn; exact hn)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev : ∀ᶠ n : ℕ in atTop, 4 * (Real.log (n : ℝ) + 1) / (Real.log (n : ℝ)) ^ 2 < ε :=
      herr_tendsto.eventually (gt_mem_nhds hε)
    refine Filter.limsup_le_of_le h_cobdd_below ?_
    filter_upwards [h_upper, hev] with n hn1 hn2
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev : ∀ᶠ m : ℕ in atTop,
        4 * (Real.log (subseq m : ℝ) + 1) / (Real.log (subseq m : ℝ)) ^ 2 < ε :=
      (herr_tendsto.comp hsubseq_tendsto).eventually (gt_mem_nhds hε)
    have hfreq : ∃ᶠ n : ℕ in atTop, α - ε ≤ S x n / (Real.log (n : ℝ)) ^ 2 := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (h_sub_lower.and hev)
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hsubseq_tendsto.eventually (eventually_ge_atTop N))
      refine ⟨subseq (max M K), hK _ (le_max_right M K), ?_⟩
      obtain ⟨h1, h2⟩ := hM _ (le_max_left M K)
      linarith
    have hge := Filter.le_limsup_of_frequently_le hfreq h_bdd_above
    linarith

end Open059
