import OMAReductions.R_oeis_a392283_R1

/-!
For an even member m of A039777, the exponent product is odd. A prime
cube must then divide m - 1, since the squarefree case gives φ(m) = m.
That prime yields 9φ(m) ≤ m + 26, sharpened to 25φ(m) ≤ m + 74 if 3 ∣ m.
The product splitting follows factor_sum_bound in oeis-a392283.R1.

For an opposite bound, order the prime factors above 3 and use their
residues modulo 6 to telescope the cube of Euler's product. Combining
the two bounds forces at least 62 distinct prime factors if 3 ∤ m and
at least 388 otherwise. Both remaining cases are open.
-/

namespace OMA.R_oeis_a392283_R1_H1_R1

open OMA.S_oeis_a392283

private theorem local_bound (p e : ℕ) (hp : 3 ≤ p) (he : 3 ≤ e) :
    p ^ 2 * e ≤ 3 * p ^ (e - 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he
  have hpow : 3 + k ≤ 3 * p ^ k := by
    have ht := @Nat.lt_two_pow_self k
    have hu := Nat.pow_le_pow_left (by omega : 2 ≤ p) k
    omega
  rw [hk, show 3 + k - 1 = 2 + k by omega, pow_add]
  exact (Nat.mul_le_mul_left (p ^ 2) hpow).trans_eq (by ring)

set_option maxHeartbeats 800000 in
private theorem improved {m d : ℕ} (hm : 9 < m) (heven : Even m)
    (hs : satisfiesA039777 m) (hmin : ∀ p ∈ (m - 1).primeFactors, d ≤ p ^ 2) :
    d * m.totient ≤ m - 1 + 3 * d := by
  let n := m - 1
  let f := n.factorization.support
  let r := ∏ p ∈ f, p
  let e := ∏ p ∈ f, n.factorization p
  let s := ∏ p ∈ f, p ^ (n.factorization p - 1)
  have hn : 1 < n := by dsimp [n]; omega
  have ho : ¬ 2 ∣ n := by
    have := Nat.even_iff.mp heven
    dsimp [n]
    omega
  have hp (p : ℕ) (h : p ∈ f) : p.Prime := Nat.prime_of_mem_primeFactors h
  have hge (p : ℕ) (h : p ∈ f) : 3 ≤ p := by
    have := (hp p h).two_le
    have hd : p ∣ n := Nat.dvd_of_mem_primeFactors h
    by_contra! hlt
    exact ho ((show p = 2 by omega) ▸ hd)
  have hpos (p : ℕ) (h : p ∈ f) : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
  have hprod : r * s = n := by
    dsimp only [r,s]
    rw [← Finset.prod_mul_distrib]
    calc
      _ = n.factorization.prod (· ^ ·) := by
        apply Finset.prod_congr rfl
        intro p h
        rw [← pow_succ', Nat.sub_add_cancel (hpos p h)]
      _ = n := Nat.prod_factorization_pow_eq_self (by omega)
  change m.totient = r + e at hs
  have hor : ¬ 2 ∣ r := fun h => ho (dvd_trans h ⟨s, hprod.symm⟩)
  have hoe : ¬ 2 ∣ e := by
    have ht := even_iff_two_dvd.mp (Nat.totient_even (by omega : 2 < m))
    omega
  have hbig : ∃ p ∈ f, 3 ≤ n.factorization p := by
    by_contra! hall
    have hone (p : ℕ) (h : p ∈ f) : n.factorization p = 1 := by
      have hd : n.factorization p ∣ e := Finset.dvd_prod_of_mem n.factorization h
      have hne : n.factorization p ≠ 2 := fun eq => hoe (eq ▸ hd)
      have hpa := hpos p h
      have hpb := hall p h
      omega
    have he : e = 1 := Finset.prod_eq_one hone
    have hs1 : s = 1 := Finset.prod_eq_one (fun p h => by simp [hone p h])
    rw [hs1, mul_one] at hprod
    have := Nat.totient_lt m (by omega)
    dsimp only [n] at hprod
    omega
  obtain ⟨p,h,hle⟩ := hbig
  have hrpos : 0 < r := Finset.prod_pos (fun q hq => (hp q hq).pos)
  have hepos : 0 < e := Finset.prod_pos hpos
  have hr : 3 ≤ r := (hge p h).trans
    (Nat.le_of_dvd hrpos (Finset.dvd_prod_of_mem id h))
  have he : 3 ≤ e := hle.trans
    (Nat.le_of_dvd hepos (Finset.dvd_prod_of_mem n.factorization h))
  have hde : d * e ≤ 3 * s := by
    have hfirst : d * n.factorization p ≤ 3 * p ^ (n.factorization p - 1) :=
      (Nat.mul_le_mul_right _ (hmin p h)).trans (local_bound p _ (hge p h) hle)
    have hrest : (∏ q ∈ f.erase p, n.factorization q) ≤
        ∏ q ∈ f.erase p, q ^ (n.factorization q - 1) := by
      apply Finset.prod_le_prod'
      intro q hq
      have hq' := (Finset.mem_erase.mp hq).2
      have hqpos := hpos q hq'
      exact (show n.factorization q ≤ 2 ^ (n.factorization q - 1) by
        have := @Nat.lt_two_pow_self (n.factorization q - 1)
        omega).trans (Nat.pow_le_pow_left (hp q hq').two_le _)
    dsimp only [e,s]
    rw [← Finset.mul_prod_erase f n.factorization h,
        ← Finset.mul_prod_erase f (fun q => q ^ (n.factorization q - 1)) h,
        ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hfirst hrest
  have hds : d ≤ s := by nlinarith only [Nat.mul_le_mul_left d he, hde]
  have hnn : (0 : ℤ) ≤ ((r : ℤ) - 3) * ((s : ℤ) - d) :=
    mul_nonneg (by omega) (by omega)
  change d * m.totient ≤ n + 3 * d
  zify at hprod hde hs ⊢
  nlinarith only [hprod, hde, congrArg (fun x : ℤ => (d : ℤ) * x) hs, hnn]

/-- Lower bound on the cube of Euler's product over the primes above 3.
The ranks assigned to 5, 7, 11, 13, ... are 5, 8, 11, 14, ... . -/
private theorem sieve_product (s : Finset ℕ) (d : ℕ)
    (hs : ∀ p ∈ s, p % 6 = 1 ∨ p % 6 = 5)
    (hle : ∀ p ∈ s, d + 3 ≤ p + (if p % 6 = 1 then 1 else 0)) :
    d * (∏ p ∈ s, p) ^ 3 ≤ (d + 3 * s.card) * (∏ p ∈ s, (p - 1)) ^ 3 := by
  induction s using Finset.induction_on_min generalizing d with
  | empty => simp
  | insert p s hlt ih =>
    have hnot : p ∉ s := fun h => (lt_irrefl p) (hlt p h)
    have hp := hs p (Finset.mem_insert_self p s)
    have hb := hle p (Finset.mem_insert_self p s)
    have hd : d + 2 ≤ p := by split at hb <;> omega
    have hi := ih (d + 3) (fun q hq => hs q (Finset.mem_insert_of_mem hq)) (by
      intro q hq
      have hqr := hs q (Finset.mem_insert_of_mem hq)
      have hpq := hlt q hq
      split_ifs at hb ⊢ <;> omega)
    have hloc : d * p ^ 3 ≤ (d + 3) * (p - 1) ^ 3 := by
      obtain ⟨u,hu⟩ : ∃ u : ℕ, p = u + 1 := ⟨p-1, by omega⟩
      rw [hu, Nat.add_sub_cancel]
      have hx := Nat.mul_le_mul_right (3*u^2 + 3*u + 1) (show d + 1 ≤ u by omega)
      nlinarith only [hx, Nat.zero_le u]
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot]
    calc
      _ = d * p ^ 3 * (∏ q ∈ s, q) ^ 3 := by ring
      _ ≤ (d + 3) * (p - 1) ^ 3 * (∏ q ∈ s, q) ^ 3 := Nat.mul_le_mul_right _ hloc
      _ = (p - 1) ^ 3 * ((d + 3) * (∏ q ∈ s, q) ^ 3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hi
      _ = _ := by ring

private theorem tail_bounds (m a b : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p)
    (ht : a * m.totient * (∏ p ∈ s, p) = m * (∏ p ∈ s, (p - 1)))
    (hm : b * (∏ p ∈ s, p) ≤ m) :
    2 * m ^ 3 ≤ a ^ 3 * (2 + 3 * s.card) * m.totient ^ 3 ∧ b * 5 ^ s.card ≤ m := by
  constructor
  · have hres : ∀ p ∈ s, p % 6 = 1 ∨ p % 6 = 5 := by
      intro p h
      obtain ⟨hp,hge⟩ := hs p h
      have h2 : ¬ 2 ∣ p := by
        intro hd
        have := hp.eq_one_or_self_of_dvd 2 hd
        omega
      have h3 : ¬ 3 ∣ p := by
        intro hd
        have := hp.eq_one_or_self_of_dvd 3 hd
        omega
      omega
    have hv := sieve_product s 2 hres (by
      intro p h
      have := (hs p h).2
      omega)
    have hpos : 0 < ∏ p ∈ s, (p - 1) := Finset.prod_pos (by
      intro p h
      have := (hs p h).2
      omega)
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hpos 3)
    calc
      _ = 2 * (m * ∏ p ∈ s, (p - 1)) ^ 3 := by ring
      _ = (a * m.totient) ^ 3 * (2 * (∏ p ∈ s, p) ^ 3) := by rw [← ht]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hv
      _ = _ := by ring
  · refine le_trans ?_ hm
    apply Nat.mul_le_mul_left
    calc
      _ = ∏ _p ∈ s, (5 : ℕ) := by simp
      _ ≤ _ := Finset.prod_le_prod' (fun p h => (hs p h).2)

private theorem ratio_bound {m f k a b : ℕ} (hf : 0 < f)
    (hc : 2 * m ^ 3 ≤ k * f ^ 3) (h : a * f ≤ b * m) : 2 * a ^ 3 ≤ b ^ 3 * k := by
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hf 3)
  calc
    _ = 2 * (a * f) ^ 3 := by ring
    _ ≤ 2 * (b * m) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)
    _ = b ^ 3 * (2 * m ^ 3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- An even member of A039777 above 9 must have at least 62 distinct prime
factors. If 3 divides it, at least 388 distinct prime factors are needed. -/
theorem even_prime_factor_bounds {m : ℕ} (hm : 9 < m) (he : Even m)
    (hs : satisfiesA039777 m) :
    (3 ∣ m ∧ 388 ≤ m.primeFactors.card ∧ 25 * m.totient ≤ m + 74) ∨
    (¬ 3 ∣ m ∧ 62 ≤ m.primeFactors.card ∧ 9 * m.totient ≤ m + 26) := by
  have hmod := Nat.even_iff.mp he
  have hc : 3 ≤ m.primeFactors.card := by
    by_contra! hlt
    have hv := (OMA.R_oeis_a392283_R1.at_most_two_primes hm (by omega)).mpr hs
    have hodd := (even_iff_two_dvd.mp (Nat.totient_even (by omega : 2 < m))).trans hv
    omega
  have htwo : 2 ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he, by omega⟩
  have hphi := Nat.totient_mul_prod_primeFactors m
  have hr := Nat.le_of_dvd (by omega : 0 < m) (Nat.prod_primeFactors_dvd m)
  rw [← Finset.mul_prod_erase _ (fun p => p) htwo,
      ← Finset.mul_prod_erase _ (fun p => p - 1) htwo] at hphi
  rw [← Finset.mul_prod_erase _ (fun p => p) htwo] at hr
  let s := m.primeFactors.erase 2
  have hc2 : s.card = m.primeFactors.card - 1 := Finset.card_erase_of_mem htwo
  have hf := Nat.totient_pos.mpr (by omega : 0 < m)
  have hp5 (p : ℕ) (h : p ∈ s) (hne : p ≠ 3) : p.Prime ∧ 5 ≤ p := by
    obtain ⟨h2,hp⟩ := Finset.mem_erase.mp h
    have pp := Nat.prime_of_mem_primeFactors hp
    refine ⟨pp, ?_⟩
    have := pp.two_le
    have hn : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) pp
    omega
  by_cases hd : 3 ∣ m
  · have ht := improved (d := 25) hm he hs (by
      intro p hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hge : 5 ≤ p := by
        have := hpp.two_le
        by_contra! hlt
        interval_cases p
        · omega
        · omega
        · exact (by decide : ¬ Nat.Prime 4) hpp
      nlinarith)
    have hthree : 3 ∈ s := Finset.mem_erase.mpr
      ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, by omega⟩⟩
    have hc3 : (s.erase 3).card = s.card - 1 := Finset.card_erase_of_mem hthree
    rw [← Finset.mul_prod_erase _ (fun p => p) hthree,
        ← Finset.mul_prod_erase _ (fun p => p - 1) hthree] at hphi
    rw [← Finset.mul_prod_erase _ (fun p => p) hthree] at hr
    norm_num only [Nat.reduceSub] at hphi
    obtain ⟨hu,hl⟩ := tail_bounds m 3 6 (s.erase 3) (by
      intro p h
      exact hp5 p (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1)
      (by linarith only [hphi]) (by linarith only [hr])
    refine Or.inl ⟨hd, ?_, by omega⟩
    by_cases hb : 8 ≤ (s.erase 3).card
    · have hlarge := Nat.pow_le_pow_right (by decide : 0 < 5) hb
      have hrat := ratio_bound hf hu (show 24999 * m.totient ≤ 1000 * m by omega)
      norm_num at hrat
      omega
    · have hsmall := Nat.pow_le_pow_right (by decide : 0 < 5)
        (show 1 ≤ (s.erase 3).card by omega)
      have hrat := ratio_bound hf hu (show 7 * m.totient ≤ 1 * m by omega)
      norm_num at hrat
      omega
  · have ht := improved (d := 9) hm he hs (by
      intro p hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      have hge : 3 ≤ p := by
        by_contra! hlt
        have : p = 2 := by omega
        subst p
        omega
      nlinarith)
    norm_num only [Nat.reduceSub] at hphi
    obtain ⟨hu,hl⟩ := tail_bounds m 2 2 s (by
      intro p h
      apply hp5 p h
      rintro rfl
      exact hd (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp h).2))
      (by linarith only [hphi]) hr
    refine Or.inr ⟨hd, ?_, by omega⟩
    by_cases hb : 8 ≤ s.card
    · have hlarge := Nat.pow_le_pow_right (by decide : 0 < 5) hb
      have hrat := ratio_bound hf hu (show 8999 * m.totient ≤ 1000 * m by omega)
      norm_num at hrat
      omega
    · have hsmall := Nat.pow_le_pow_right (by decide : 0 < 5) (show 2 ≤ s.card by omega)
      have hrat := ratio_bound hf hu (show 5 * m.totient ≤ 1 * m by omega)
      norm_num at hrat
      omega

def H1 : Prop := ∀ m : ℕ, 9 < m → 62 ≤ m.primeFactors.card → Even m →
  ¬ 3 ∣ m → 9 * m.totient ≤ m + 26 → ¬ satisfiesA039777 m

def H2 : Prop := ∀ m : ℕ, 9 < m → 388 ≤ m.primeFactors.card → Even m →
  3 ∣ m → 25 * m.totient ≤ m + 74 → ¬ satisfiesA039777 m

theorem main : H1 → H2 → OMA.R_oeis_a392283_R1.H1 := by
  intro h1 h2 m hm _ he _ _ hs
  rcases even_prime_factor_bounds hm he hs with ⟨hd,hc,ht⟩ | ⟨hd,hc,ht⟩
  · exact h2 m hm hc he hd ht hs
  · exact h1 m hm hc he hd ht hs

end OMA.R_oeis_a392283_R1_H1_R1
