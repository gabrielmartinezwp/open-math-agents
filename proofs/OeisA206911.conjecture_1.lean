import FormalConjectures.OEIS.«206911»

-- SPDX-License-Identifier: Apache-2.0
-- Original proof in #10, with earlier shortenings in #13176 and #170672.
-- This shortening was developed with OpenAI Codex.

/- Monotonicity of the two Euler–Mascheroni sequences puts `E (n + 1) - E n`
between `E n / (n + 1)` and `E n / n`, where `E n = exp (harmonic n)`. -/

open OeisA206911 Real

theorem OMA.solution : type_of% @OeisA206911.conjecture_1 := by
  intro n hn
  by_cases hsmall : n < 5
  · interval_cases n <;> norm_num [diff, a_1, a_2, a_3, a_4, a_5]
  let E (k : ℕ) := exp (harmonic k : ℝ)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h₅ := a_5
  change 5 + (⌊E 5 - 1⌋).toNat = 13 at h₅
  have base := Int.floor_le_iff.mp (show ⌊E 5 - 1⌋ ≤ 8 by omega)
  push_cast at base
  have lb := exp_monotone (log_add_one_le_harmonic n)
  have lo := exp_monotone (strictMono_eulerMascheroniSeq.monotone (Nat.le_succ n))
  have hi := exp_monotone (strictAnti_eulerMascheroniSeq'.antitone (Nat.le_succ n))
  have ub := exp_monotone (strictAnti_eulerMascheroniSeq'.antitone (Nat.not_lt.mp hsmall))
  simp (disch := positivity) [eulerMascheroniSeq, eulerMascheroniSeq', exp_sub, exp_log,
    div_le_div_iff₀, Nat.ne_of_gt hn, -harmonic_succ] at lb lo hi ub
  have floorLo := Int.floor_mono (show E n + 1 ≤ E (n + 1) by nlinarith only [lo, lb, hn'])
  have floorHi := Int.floor_mono (show E (n + 1) ≤ E n + 2 by nlinarith only [hi, ub, base, hn'])
  have pos := Int.floor_pos.mpr (show 1 ≤ E n by linarith only [lb, hn'])
  simp only [E, diff, a, Int.floor_sub_one, Int.floor_add_one,
    Int.floor_add_ofNat] at floorLo floorHi pos ⊢
  omega
