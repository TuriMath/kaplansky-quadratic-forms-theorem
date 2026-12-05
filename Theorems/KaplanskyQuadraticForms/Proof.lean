import Theorems.KaplanskyQuadraticForms.Equiv

/-!
# Kaplansky's theorem on quadratic forms: proof (Euler)

Plan. For a prime `p ≡ 1 (mod 8)` write `t = 2^((p-1)/4) ∈ {±1}` in `ZMod p`. Then
* `Rep64 p ↔ t = 1` (Gauss' criterion): `p = a² + (4c)²`, and `t = (-1)^c`, computed with
  `i = b/a`, `2 = (1+i)²/i`, Euler's criterion and Jacobi reciprocity;
* `Rep32 p ↔ t = (-1)^((p-1)/8)`: `p = x² + 8w²` (Thue/Dirichlet approximation), and
  `t = (-1)^w · (-1)^((p-1)/8)`, computed with `s = x/(2w)`, `2 = -s²`.
For `p ≡ 1 (16)` the sign is `+1`, for `p ≡ 9 (16)` it is `-1`, which gives both parts.
Mathlib lemmas used: Jacobi symbol reciprocity, `Nat.Prime.sq_add_sq`, Euler's criterion,
`ZMod.exists_sq_eq_neg_two_iff`, `Real.exists_int_int_abs_mul_sub_le`.
-/

namespace TuriMath.KaplanskyQuadraticForms.P

open jacobiSym NumberTheorySymbols

theorem jacobiSym_two_eq_one (p : ℕ) (h8 : p % 8 = 1) : J((2 : ℤ) | p) = 1 := by
  rw [jacobiSym.at_two (by rw [Nat.odd_iff]; omega), ZMod.χ₈_nat_eq_if_mod_eight]
  have : p % 2 ≠ 0 := by omega
  simp [this, h8]

/-- If `n` odd, `p ≡ 1 (4)`, `p ≡ t² (mod n)` and `p, n` coprime, then `J(n | p) = 1`. -/
theorem jac_odd (p n : ℕ) (t : ℤ) (hp4 : p % 4 = 1) (hn : Odd n)
    (hdiv : (n : ℤ) ∣ (p : ℤ) - t ^ 2) (hcop : Nat.Coprime p n) : J((n : ℤ) | p) = 1 := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hn hp4]
  have hmod : (p : ℤ) % n = (t ^ 2) % n := by
    have : t ^ 2 ≡ p [ZMOD n] := Int.modEq_iff_dvd.2 hdiv
    exact this.symm
  rw [jacobiSym.mod_left' hmod, jacobiSym.pow_left]
  have hn0 : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have hne : J((p : ℤ) | n) ≠ 0 := by
    apply jacobiSym.ne_zero
    simpa [Int.gcd, Nat.Coprime] using hcop
  have hne' : J((p : ℤ) | n) ≠ 0 := hne
  rw [jacobiSym.mod_left' hmod, jacobiSym.pow_left] at hne'
  rcases jacobiSym.trichotomy t n with h | h | h
  · rw [h] at hne'; simp at hne'
  · rw [h]; norm_num
  · rw [h]; norm_num

/-- `J(n | p) = 1` for `0 < n < p` with `n ∣ p - t²`, `p ≡ 1 (8)`. -/
theorem jac_pos (p n : ℕ) [hp : Fact p.Prime] (t : ℤ) (h8 : p % 8 = 1) (hn0 : 0 < n)
    (hnp : n < p) (hdiv : (n : ℤ) ∣ (p : ℤ) - t ^ 2) : J((n : ℤ) | p) = 1 := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0.ne'
  have hm0 : 0 < m := hm.pos
  have hmle : m ≤ 2 ^ k * m := Nat.le_mul_of_pos_left m (by positivity)
  have hcop : Nat.Coprime p m := by
    refine (Nat.Prime.coprime_iff_not_dvd hp.out).2 (fun h => ?_)
    have := Nat.le_of_dvd hm0 h
    omega
  have hdm : (m : ℤ) ∣ (p : ℤ) - t ^ 2 := (Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)).trans hdiv
  have h1 := jac_odd p m t (by omega) hm hdm hcop
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym_two_eq_one p h8, h1]
  simp


/-- Thue / Dirichlet: a prime `p ≡ 1 (mod 8)` is `x² + 2 z²`. -/
theorem exists_sq_add_two_sq (p : ℕ) [hp : Fact p.Prime] (h8 : p % 8 = 1) :
    ∃ x z : ℕ, x ^ 2 + 2 * z ^ 2 = p := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).2 (Or.inl h8)
  set U : ℤ := (r.val : ℤ) with hU
  have hUr : ((U : ℤ) : ZMod p) = r := by simp [hU]
  have hdvd : (p : ℤ) ∣ U ^ 2 + 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hUr, sq]
    linear_combination -hr
  have hp1 : 2 ≤ p := hp.out.two_le
  set n := Nat.sqrt p with hn
  have hnpos : 0 < n := Nat.sqrt_pos.2 (by omega)
  have hn1 : p < (n + 1) * (n + 1) := Nat.lt_succ_sqrt p
  have hn2 : n * n ≤ p := Nat.sqrt_le p
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le ((U : ℝ) / p) hnpos
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hn1R : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set X : ℤ := k * U - j * p with hX
  have hXR : (X : ℝ) = p * ((k : ℝ) * ((U : ℝ) / p) - j) := by
    rw [hX]; push_cast; field_simp
  have habs : |(X : ℝ)| * ((n : ℝ) + 1) ≤ p := by
    rw [hXR, abs_mul, abs_of_pos hpR]
    have := mul_le_mul_of_nonneg_left hjk hpR.le
    calc p * |(k : ℝ) * ((U : ℝ) / p) - j| * ((n : ℝ) + 1)
        ≤ p * (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right this hn1R.le
      _ = p := by field_simp
  have hX2R : (X : ℝ) ^ 2 < p := by
    have h1 : (X : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 ≤ (p : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) habs 2
      rw [mul_pow, sq_abs] at this
      exact this
    have h2 : (p : ℝ) < ((n : ℝ) + 1) ^ 2 := by
      have : (p : ℝ) < ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn1
      push_cast at this; nlinarith
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_right hcon (sq_nonneg ((n : ℝ) + 1))]
  have hX2 : X ^ 2 < p := by exact_mod_cast hX2R
  have hk2 : k ^ 2 ≤ p := by
    have : k ≤ (n : ℤ) := hkn
    have h3 : (n : ℤ) * n ≤ p := by exact_mod_cast hn2
    nlinarith
  have hdiv : (p : ℤ) ∣ X ^ 2 + 2 * k ^ 2 := by
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨k ^ 2 * c + (-2 * k * U * j + j ^ 2 * p), ?_⟩
    rw [hX]
    linear_combination k ^ 2 * hc
  obtain ⟨q, hq⟩ := hdiv
  have hpZ : (0 : ℤ) < p := by exact_mod_cast (by omega : 0 < p)
  have hk0' : 0 < k ^ 2 := by positivity
  have hq1 : 0 < q := by
    by_contra h; push Not at h
    nlinarith [sq_nonneg X, mul_nonpos_of_nonneg_of_nonpos hpZ.le h]
  have hq3 : q < 3 := by
    by_contra h; push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h hpZ.le]
  have hknat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0.le
  interval_cases q
  · refine ⟨X.natAbs, k.toNat, ?_⟩
    have : ((X.natAbs ^ 2 + 2 * k.toNat ^ 2 : ℕ) : ℤ) = p := by
      push_cast; rw [hknat, sq_abs]; linarith
    exact_mod_cast this
  · have hXe : Even X := by
      have : Even (X ^ 2) := ⟨p - k ^ 2, by linarith⟩
      exact (Int.even_pow.1 this).1
    obtain ⟨Y, hY⟩ := hXe
    refine ⟨k.toNat, Y.natAbs, ?_⟩
    have : ((k.toNat ^ 2 + 2 * Y.natAbs ^ 2 : ℕ) : ℤ) = p := by
      push_cast; rw [hknat, sq_abs]
      rw [hY] at hq; nlinarith
    exact_mod_cast this


theorem coprime_of_prime_sq_add (p x w k : ℕ) (hp : p.Prime) (h : x ^ 2 + k * w ^ 2 = p) :
    Nat.Coprime x w := by
  set d := Nat.gcd x w with hd
  have hx : d ∣ x := Nat.gcd_dvd_left x w
  have hw : d ∣ w := Nat.gcd_dvd_right x w
  have hdp : d ^ 2 ∣ p := by
    rw [← h]
    exact dvd_add (pow_dvd_pow_of_dvd hx 2) (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hw 2) k)
  rcases (Nat.dvd_prime hp).1 hdp with h1 | h1
  · have : d = 1 := by simpa using h1
    exact this
  · exfalso
    have hd2 : d ∣ p := (dvd_pow_self d two_ne_zero).trans hdp
    rcases (Nat.dvd_prime hp).1 hd2 with h2 | h2
    · rw [h2] at h1; have := hp.two_le; omega
    · rw [h2] at h1; have := hp.two_le; nlinarith


theorem jac_apb (p a b : ℕ) (hp4 : p % 4 = 1) (hab : a ^ 2 + b ^ 2 = p) (ha : Odd a)
    (hb : Even b) (hcop : Nat.Coprime a b) :
    J(((a + b : ℕ) : ℤ) | p) = J((2 : ℤ) | (a + b : ℕ)) := by
  have hn : Odd (a + b) := ha.add_even hb
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hn hp4]
  have hdiv : ((a + b : ℕ) : ℤ) ∣ (p : ℤ) - 2 * (b : ℤ) ^ 2 := by
    refine ⟨(a : ℤ) - b, ?_⟩
    rw [← hab]; push_cast; ring
  have hmod : (p : ℤ) % ((a + b : ℕ) : ℤ) = (2 * (b : ℤ) ^ 2) % ((a + b : ℕ) : ℤ) := by
    have : 2 * (b : ℤ) ^ 2 ≡ p [ZMOD ((a + b : ℕ) : ℤ)] := Int.modEq_iff_dvd.2 hdiv
    exact this.symm
  rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, jacobiSym.sq_one']
  · simp
  · have : Nat.Coprime b (a + b) := by
      rw [Nat.coprime_comm, Nat.coprime_add_self_left]; exact hcop |>.symm |> Nat.coprime_comm.1
    show Int.gcd (b : ℤ) ((a + b : ℕ) : ℤ) = 1
    rw [Int.gcd_natCast_natCast]; exact this


theorem natCast_ne_zero_of_lt (p a : ℕ) [Fact p.Prime] (h0 : 0 < a) (h : a < p) :
    (a : ZMod p) ≠ 0 := by
  intro h'
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd h0 h'
  omega

theorem euler_J (p : ℕ) [Fact p.Prime] (z : ℤ) :
    (z : ZMod p) ^ (p / 2) = ((J(z | p) : ℤ) : ZMod p) := by
  rw [← legendreSym.to_jacobiSym, legendreSym.eq_pow]

theorem two_pow_core (p a b : ℕ) [hp : Fact p.Prime] (h8 : p % 8 = 1) (hab : a ^ 2 + b ^ 2 = p)
    (ha : Odd a) (hb : Even b) (hb0 : 0 < b) :
    (2 : ZMod p) ^ (p / 4) = ((J((2 : ℤ) | (a + b : ℕ)) : ℤ) : ZMod p) * (-1) ^ (p / 8) := by
  have ha0 : 0 < a := ha.pos
  have hap : a < p := by nlinarith
  have hbp : b < p := by nlinarith
  have hcop := coprime_of_prime_sq_add p a b 1 hp.out (by simpa using hab)
  have hJ1 := jac_apb p a b (by omega) hab ha hb hcop
  have hJ2 : J((a : ℤ) | p) = 1 := by
    refine jac_pos p a b h8 ha0 hap ?_
    refine ⟨a, ?_⟩
    rw [← hab]; push_cast; ring
  have hane : (a : ZMod p) ≠ 0 := natCast_ne_zero_of_lt p a ha0 hap
  have hbne : (b : ZMod p) ≠ 0 := natCast_ne_zero_of_lt p b hb0 hbp
  have hsum : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    have := congrArg (fun n : ℕ => (n : ZMod p)) hab
    simpa using this
  set i : ZMod p := (b : ZMod p) / a with hi
  have hi2 : i ^ 2 = -1 := by
    rw [hi]; field_simp; linear_combination hsum
  have hine : i ≠ 0 := by
    intro h0; rw [h0] at hi2; simp at hi2
  have h2 : (2 : ZMod p) = (1 + i) ^ 2 * i⁻¹ := by
    field_simp; linear_combination (-1 : ZMod p) * hi2
  have hq : p / 4 = 2 * (p / 8) := by omega
  have hq2 : p / 2 = 4 * (p / 8) := by omega
  have hone : (1 + i) = ((a + b : ℕ) : ZMod p) / a := by
    rw [hi]; push_cast; field_simp
  have e1 : (2 : ZMod p) ^ (p / 4) = (1 + i) ^ (p / 2) * (-1) ^ (p / 8) := by
    rw [h2, hq, mul_pow, ← pow_mul, hq2, show 2 * (2 * (p / 8)) = 4 * (p / 8) by ring]
    congr 1
    rw [inv_pow, pow_mul, hi2]; rw [← inv_pow, inv_neg, inv_one]
  rw [e1, hone, div_pow]
  have e2 := euler_J p ((a + b : ℕ) : ℤ)
  have e3 := euler_J p (a : ℤ)
  push_cast at e2 e3
  push_cast at hJ1
  rw [hJ1] at e2
  rw [hJ2] at e3
  push_cast
  rw [e2, e3]
  simp


theorem sq_mod16 (a : ℕ) (ha : a % 2 = 1) :
    (a ^ 2 % 16 = 1 ∧ (a % 8 = 1 ∨ a % 8 = 7)) ∨ (a ^ 2 % 16 = 9 ∧ (a % 8 = 3 ∨ a % 8 = 5)) := by
  have h : a ^ 2 % 16 = (a % 16) ^ 2 % 16 := Nat.pow_mod a 2 16
  have hlt : a % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have h8 : a % 8 = (a % 16) % 8 := by omega
  rw [h, h8]
  have hr2 : (a % 16) % 2 = 1 := by omega
  generalize a % 16 = r at hlt hr2 ⊢
  have : r % 2 = 1 := hr2
  interval_cases r <;> simp_all

theorem neg_one_pow_eq_ite (n : ℕ) : ((-1 : ℤ)) ^ n = if n % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd n with h | h
  · have := Nat.even_iff.1 h
    rw [h.neg_one_pow]; split_ifs <;> omega
  · have := Nat.odd_iff.1 h
    rw [h.neg_one_pow]; split_ifs <;> omega

theorem two_pow_L1 (p a c : ℕ) [hp : Fact p.Prime] (h8 : p % 8 = 1)
    (hab : a ^ 2 + (4 * c) ^ 2 = p) (ha : Odd a) (hc : 0 < c) :
    (2 : ZMod p) ^ (p / 4) = (-1) ^ c := by
  have he4 : Even (4 * c) := ⟨2 * c, by ring⟩
  have hcore := two_pow_core p a (4 * c) h8 hab ha he4 (by omega)
  have ha2 : a % 2 = 1 := Nat.odd_iff.1 ha
  have hn : Odd (a + 4 * c) := ha.add_even he4
  have hz : ((J((2 : ℤ) | (a + 4 * c : ℕ)) : ℤ)) * (-1) ^ (p / 8) = (-1) ^ c := by
    rw [jacobiSym.at_two hn, ZMod.χ₈_nat_eq_if_mod_eight, neg_one_pow_eq_ite, neg_one_pow_eq_ite]
    have hp16 : p % 16 = a ^ 2 % 16 := by
      rw [← hab]; ring_nf; omega
    have := sq_mod16 a ha2
    have h2 : (a + 4 * c) % 2 ≠ 0 := by omega
    simp only [h2, ite_false]
    split_ifs <;> omega
  have := congrArg (Int.cast : ℤ → ZMod p) hz
  push_cast at this
  rw [hcore]
  exact_mod_cast this


theorem jac_x (p x w : ℕ) (hp4 : p % 4 = 1) (hxw : x ^ 2 + 8 * w ^ 2 = p) (hx : Odd x)
    (hcop : Nat.Coprime x w) : J((x : ℤ) | p) = J((2 : ℤ) | x) := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hx hp4]
  have hmod : (p : ℤ) % x = (2 * (2 * (w : ℤ)) ^ 2) % x := by
    have hdiv : (x : ℤ) ∣ (p : ℤ) - 2 * (2 * (w : ℤ)) ^ 2 := ⟨x, by rw [← hxw]; push_cast; ring⟩
    have : 2 * (2 * (w : ℤ)) ^ 2 ≡ p [ZMOD x] := Int.modEq_iff_dvd.2 hdiv
    exact this.symm
  rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, jacobiSym.sq_one']
  · simp
  · have h2 : Nat.Coprime (2 * w) x :=
      Nat.Coprime.mul_left (Nat.coprime_two_left.2 hx) hcop.symm
    show Int.gcd ((2 * (w : ℤ))) (x : ℤ) = 1
    have : Int.gcd (((2 * w : ℕ) : ℤ)) (x : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact h2
    simpa using this

theorem two_pow_core2 (p x w : ℕ) [hp : Fact p.Prime] (h8 : p % 8 = 1)
    (hxw : x ^ 2 + 8 * w ^ 2 = p) (hx : Odd x) (hw0 : 0 < w) :
    (2 : ZMod p) ^ (p / 4) = ((J((2 : ℤ) | x) : ℤ) : ZMod p) := by
  have hx0 : 0 < x := hx.pos
  have hxp : x < p := by nlinarith
  have hwp : w < p := by nlinarith
  have hcop := coprime_of_prime_sq_add p x w 8 hp.out hxw
  have hJx := jac_x p x w (by omega) hxw hx hcop
  have hJw : J((w : ℤ) | p) = 1 := by
    refine jac_pos p w x h8 hw0 hwp ?_
    refine ⟨8 * w, ?_⟩
    rw [← hxw]; push_cast; ring
  have hxne : (x : ZMod p) ≠ 0 := natCast_ne_zero_of_lt p x hx0 hxp
  have hwne : (w : ZMod p) ≠ 0 := natCast_ne_zero_of_lt p w hw0 hwp
  have h2ne : (2 : ZMod p) ≠ 0 := by
    have := natCast_ne_zero_of_lt p 2 (by norm_num) (by have := hp.out.two_le; omega)
    simpa using this
  have hsum : (x : ZMod p) ^ 2 + 8 * (w : ZMod p) ^ 2 = 0 := by
    have := congrArg (fun n : ℕ => (n : ZMod p)) hxw
    simpa using this
  set s : ZMod p := (x : ZMod p) / (2 * w) with hs
  have hs2 : s ^ 2 = -2 := by
    rw [hs]; field_simp; linear_combination hsum
  have hq : p / 4 = 2 * (p / 8) := by omega
  have hq2 : p / 2 = 4 * (p / 8) := by omega
  have e1 : (2 : ZMod p) ^ (p / 4) = s ^ (p / 2) := by
    have : (2 : ZMod p) = -s ^ 2 := by rw [hs2]; ring
    rw [this, hq, hq2, neg_pow, ← pow_mul, Even.neg_one_pow ⟨p / 8, by ring⟩, one_mul]
    congr 1; ring
  have e2 := euler_J p (x : ℤ)
  have e3 := euler_J p (w : ℤ)
  have e4 := euler_J p (2 : ℤ)
  rw [jacobiSym_two_eq_one p h8] at e4
  rw [hJw] at e3
  rw [hJx] at e2
  push_cast at e2 e3 e4
  rw [e1, hs, div_pow, mul_pow, e2, e3, e4]
  simp


theorem two_pow_L2 (p x w : ℕ) [hp : Fact p.Prime] (h8 : p % 8 = 1)
    (hxw : x ^ 2 + 8 * w ^ 2 = p) (hx : Odd x) (hw0 : 0 < w) :
    (2 : ZMod p) ^ (p / 4) = (-1) ^ w * (-1) ^ (p / 8) := by
  have hcore := two_pow_core2 p x w h8 hxw hx hw0
  have hx2 : x % 2 = 1 := Nat.odd_iff.1 hx
  have hz : ((J((2 : ℤ) | x) : ℤ)) = (-1) ^ w * (-1) ^ (p / 8) := by
    rw [jacobiSym.at_two hx, ZMod.χ₈_nat_eq_if_mod_eight, neg_one_pow_eq_ite, neg_one_pow_eq_ite]
    have hw16 : (8 * w ^ 2) % 16 = 8 * (w % 2) := by
      rcases Nat.even_or_odd w with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk; ring_nf; omega
      · subst hk; ring_nf; omega
    have hp16 : p % 16 = (x ^ 2 % 16 + 8 * (w % 2)) % 16 := by
      rw [← hxw]; omega
    have := sq_mod16 x hx2
    simp only [show x % 2 ≠ 0 by omega, ite_false]
    split_ifs <;> omega
  have := congrArg (Int.cast : ℤ → ZMod p) hz
  push_cast at this
  rw [hcore]
  exact_mod_cast this

theorem not_prime_sq (p a : ℕ) (hp : p.Prime) (h : a ^ 2 = p) : False := by
  have h2 := hp.two_le
  rcases hp.eq_one_or_self_of_dvd a ⟨a, by rw [← h]; ring⟩ with h1 | h1
  · subst h1; omega
  · subst h1; nlinarith

theorem neg_one_pow_eq_one_iff' (p : ℕ) [hp : Fact p.Prime] (h8 : p % 8 = 1) (n : ℕ) :
    ((-1 : ZMod p)) ^ n = 1 ↔ n % 2 = 0 := by
  have : Fact (2 < p) := ⟨by have := hp.out.two_le; omega⟩
  rw [neg_one_pow_eq_one_iff_even ZMod.neg_one_ne_one, Nat.even_iff]

theorem fermat_par (p : ℕ) [hp : Fact p.Prime] (h8 : p % 8 = 1) :
    ∃ a c : ℕ, a ^ 2 + (4 * c) ^ 2 = p ∧ Odd a ∧ 0 < c := by
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  -- parities
  have key : ∀ a b : ℕ, a ^ 2 + b ^ 2 = p → a % 2 = 1 → b % 2 = 0 →
      ∃ a c : ℕ, a ^ 2 + (4 * c) ^ 2 = p ∧ Odd a ∧ 0 < c := by
    intro a b hab ha hb
    have ha8 := sq_mod16 a ha
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
    have hk2 : k % 2 = 0 := by
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
      · omega
      · exfalso
        subst hj; subst hk
        have : (a ^ 2 + (2 * (2 * j + 1)) ^ 2) % 8 = 1 := by omega
        ring_nf at this
        omega
    obtain ⟨c, hc⟩ : ∃ c, k = 2 * c := ⟨k / 2, by omega⟩
    refine ⟨a, c, ?_, Nat.odd_iff.2 ha, ?_⟩
    · rw [← hab, hk, hc]; ring
    · rcases Nat.eq_zero_or_pos c with h0 | h0
      · exfalso
        subst h0
        exact not_prime_sq p a hp.out (by rw [← hab, hk, hc]; ring)
      · exact h0
  have hodd : p % 2 = 1 := by omega
  rcases Nat.even_or_odd a with ha | ha
  · have ha' := Nat.even_iff.1 ha
    have hb : b % 2 = 1 := by
      by_contra hc
      have : b % 2 = 0 := by omega
      have h1 : (a ^ 2 + b ^ 2) % 2 = 0 := by
        rw [Nat.add_mod, Nat.pow_mod, ha', Nat.pow_mod b, this]
      omega
    exact key b a (by rw [← hab]; ring) hb ha'
  · have ha' := Nat.odd_iff.1 ha
    have hb : b % 2 = 0 := by
      by_contra hc
      have : b % 2 = 1 := by omega
      have h1 : (a ^ 2 + b ^ 2) % 2 = 0 := by
        rw [Nat.add_mod, Nat.pow_mod, ha', Nat.pow_mod b, this]
      omega
    exact key a b hab ha' hb

theorem rep64_iff (p : ℕ) [hp : Fact p.Prime] (h8 : p % 8 = 1) :
    B.Rep64 p ↔ (2 : ZMod p) ^ (p / 4) = 1 := by
  constructor
  · rintro ⟨x, y, h⟩
    have hy : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h0 | h0
      · exfalso; subst h0; exact not_prime_sq p x hp.out (by rw [← h]; ring)
      · exact h0
    have hx : Odd x := by
      rw [Nat.odd_iff]
      have : (x ^ 2 + 64 * y ^ 2) % 2 = 1 := by rw [h]; omega
      rcases Nat.even_or_odd x with ⟨j, hj⟩ | ⟨j, hj⟩
      · subst hj; exfalso; ring_nf at this; omega
      · omega
    rw [two_pow_L1 p x (2 * y) h8 (by rw [← h]; ring) hx (by omega)]
    exact (neg_one_pow_eq_one_iff' p h8 _).2 (by omega)
  · intro h
    obtain ⟨a, c, hac, ha, hc⟩ := fermat_par p h8
    rw [two_pow_L1 p a c h8 hac ha hc, neg_one_pow_eq_one_iff' p h8] at h
    obtain ⟨y, hy⟩ : ∃ y, c = 2 * y := ⟨c / 2, by omega⟩
    exact ⟨a, y, by rw [← hac, hy]; ring⟩

theorem rep32_iff (p : ℕ) [hp : Fact p.Prime] (h8 : p % 8 = 1) :
    B.Rep32 p ↔ (2 : ZMod p) ^ (p / 4) = (-1) ^ (p / 8) := by
  have hunit : ((-1 : ZMod p) ^ (p / 8)) * (-1) ^ (p / 8) = 1 := by
    rw [← mul_pow]; simp
  constructor
  · rintro ⟨x, y, h⟩
    have hy : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h0 | h0
      · exfalso; subst h0; exact not_prime_sq p x hp.out (by rw [← h]; ring)
      · exact h0
    have hx : Odd x := by
      rw [Nat.odd_iff]
      have : (x ^ 2 + 32 * y ^ 2) % 2 = 1 := by rw [h]; omega
      rcases Nat.even_or_odd x with ⟨j, hj⟩ | ⟨j, hj⟩
      · subst hj; exfalso; ring_nf at this; omega
      · omega
    rw [two_pow_L2 p x (2 * y) h8 (by rw [← h]; ring) hx (by omega)]
    rw [Even.neg_one_pow ⟨y, by ring⟩, one_mul]
  · intro h
    obtain ⟨X, Z, hXZ⟩ := exists_sq_add_two_sq p h8
    have hX : X % 2 = 1 := by
      have : (X ^ 2 + 2 * Z ^ 2) % 2 = 1 := by rw [hXZ]; omega
      rcases Nat.even_or_odd X with ⟨j, hj⟩ | ⟨j, hj⟩
      · subst hj; exfalso; ring_nf at this; omega
      · omega
    have hZ : Z % 2 = 0 := by
      have hX8 := sq_mod16 X hX
      have : (X ^ 2 + 2 * Z ^ 2) % 8 = 1 := by rw [hXZ]; exact h8
      rcases Nat.even_or_odd Z with ⟨j, hj⟩ | ⟨j, hj⟩
      · omega
      · subst hj; exfalso; ring_nf at this; omega
    obtain ⟨w, hw⟩ : ∃ w, Z = 2 * w := ⟨Z / 2, by omega⟩
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · exfalso; subst h0
        exact not_prime_sq p X hp.out (by rw [← hXZ, hw]; ring)
      · exact h0
    have hxw : X ^ 2 + 8 * w ^ 2 = p := by rw [← hXZ, hw]; ring
    rw [two_pow_L2 p X w h8 hxw (Nat.odd_iff.2 hX) hw0] at h
    have h' : (-1 : ZMod p) ^ w = 1 := by
      have := congrArg (fun t => t * (-1 : ZMod p) ^ (p / 8)) h
      simp only [mul_assoc, hunit, mul_one] at this
      exact this
    rw [neg_one_pow_eq_one_iff' p h8] at h'
    obtain ⟨y, hy⟩ : ∃ y, w = 2 * y := ⟨w / 2, by omega⟩
    exact ⟨X, y, by rw [← hxw, hy]; ring⟩

theorem two_pow_quarter_pm (p : ℕ) [hp : Fact p.Prime] (h8 : p % 8 = 1) :
    (2 : ZMod p) ^ (p / 4) = 1 ∨ (2 : ZMod p) ^ (p / 4) = -1 := by
  have h := euler_J p 2
  rw [jacobiSym_two_eq_one p h8] at h
  push_cast at h
  have : (2 : ZMod p) ^ (p / 4) * (2 : ZMod p) ^ (p / 4) = 1 := by
    rw [← pow_add, show p / 4 + p / 4 = p / 2 by omega]; exact h
  exact mul_self_eq_one_iff.1 this

theorem mainB : B.Statement := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  constructor
  · intro h
    have h' : p % 16 = 1 := by simpa [Nat.ModEq] using h
    have h8 : p % 8 = 1 := by omega
    have : Fact (2 < p) := ⟨by omega⟩
    have hm : (-1 : ZMod p) ^ (p / 8) = 1 := (neg_one_pow_eq_one_iff' p h8 _).2 (by omega)
    rw [rep32_iff p h8, rep64_iff p h8, hm]
  · intro h
    have h' : p % 16 = 9 := by simpa [Nat.ModEq] using h
    have h8 : p % 8 = 1 := by omega
    have : Fact (2 < p) := ⟨by omega⟩
    have hm : (-1 : ZMod p) ^ (p / 8) = -1 := Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
    have hne : (-1 : ZMod p) ≠ 1 := ZMod.neg_one_ne_one
    rcases two_pow_quarter_pm p h8 with ht | ht
    · right
      refine ⟨?_, (rep64_iff p h8).2 ht⟩
      rw [rep32_iff p h8, hm, ht]; exact hne.symm
    · left
      refine ⟨(rep32_iff p h8).2 (by rw [hm, ht]), ?_⟩
      rw [rep64_iff p h8, ht]; exact hne

end TuriMath.KaplanskyQuadraticForms.P

namespace TuriMath.KaplanskyQuadraticForms

/-- Kaplansky's theorem on quadratic forms: statement A. -/
theorem main : A.Statement := equiv.mpr P.mainB

end TuriMath.KaplanskyQuadraticForms
