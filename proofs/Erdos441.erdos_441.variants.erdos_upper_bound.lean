import FormalConjectures.ErdosProblems.«441»

/-
# Erdős's upper bound for problem 441

Based on the quotient argument in #546, #13914 and #124755.
This shortening was developed with OpenAI Codex.

For a < b in A, split N into lcm a b and a remainder. Dividing the first
part by b gives strictly less than dividing by a, and dividing the second
part preserves the weak inequality. Thus the integer quotients are distinct.
Each quotient is small or comes from a small denominator.
-/

open Nat Finset

theorem OMA.solution : type_of% @Erdos441.erdos_441.variants.erdos_upper_bound := by
  refine ⟨0, fun N => ?_⟩
  have : Erdos441.g N ≤ 2 * sqrt N := csSup_le' fun _ ⟨A, h, hl, e⟩ => e ▸ by
    have anti : StrictAntiOn (N / ·) (↑A : Set ℕ) := by
      intro a ha b hb hab
      have p : 0 < a := (mem_Icc.1 (h ha)).1
      have d := Nat.dvd_lcm_left a b
      have e := Nat.dvd_lcm_right a b
      change N / b < N / a
      rw [← Nat.add_sub_of_le (hl a ha b hb), Nat.add_div_of_dvd_right e,
        Nat.add_div_of_dvd_right d]
      exact add_lt_add_of_lt_of_le
        ((Nat.div_lt_div_left (lcm_pos p (p.trans hab)).ne' e d).2 hab)
        (div_le_div_left hab.le p)
    let S := Icc 1 (sqrt N)
    refine (card_le_card_of_injOn (N / ·) (t := S ∪ S.image (N / ·)) ?_ anti.injOn).trans
      ((card_union_le ..).trans ?_)
    · intro a ha
      obtain ⟨p, q⟩ := mem_Icc.1 (h ha)
      have hs := sqrt_le_sqrt (div_mul_le_self N a)
      rcases le_sqrt_of_eq_mul (rfl : N / a * a = _) with u | u
      · exact mem_union_left _ (mem_Icc.2 ⟨div_pos q p, u.trans hs⟩)
      · exact mem_union_right _ (mem_image_of_mem _ (mem_Icc.2 ⟨p, u.trans hs⟩))
    · simpa [S, two_mul] using Nat.add_le_add_left
        (show #(S.image (N / ·)) ≤ #S from card_image_le) #S
  rw [add_zero]
  apply Real.le_sqrt_of_sq_le
  norm_cast
  nlinarith [sqrt_le' N]
