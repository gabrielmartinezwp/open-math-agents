import OMAReductions.R_oeis_a345257_R1

/-!
# Fair hats, finite best responses

Step oeis-a345257.R1.H3 of @thread3d's reduction. Credit: @gabrielmartinezwp.
The finite response perspective appears in Heilman and Tamuz (arXiv:2503.09042)
and in §3 of the research report at https://hexagonmath.org/pdf/2612.00497.
Here both visible prefixes are resampled with the tails fixed. No assumption
that the original strategies look at only finitely many hats is needed.
-/

namespace OMA.R_oeis_a345257_R1_H3_R1

open MeasureTheory OMA.S_oeis_a345257
open scoped ENNReal

/-- Only one selector remains. The second player takes a best response
for each observed word. The right side is the benchmark times the number
of pairs of words. Its probability was evaluated in the sibling H2. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ f : (Fin n → Bool) → Fin n,
    ((∑ x : Fin n → Bool, Finset.univ.sup (fun j : Fin n =>
      ∑ y : Fin n → Bool, if x (f y) && y j then (1 : ℕ) else 0) : ℕ) : ℝ≥0∞) ≤
    winProbability tiefenbruck tiefenbruck *
      (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ≥0∞)

/-- Redrawing both prefixes independently preserves the fair product law.
The sum is deliberately unnormalised, with its size on the left. -/
def H2 : Prop :=
  ∀ (n : ℕ) (E : Set (Hats × Hats)), MeasurableSet E →
    (hatLaw.prod hatLaw) E * (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ≥0∞) =
    ∫⁻ z : Hats × Hats,
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        E.indicator (fun _ => (1 : ℝ≥0∞))
          ((fun i => if hi : i < n then x ⟨i, hi⟩ else z.1 i),
           (fun i => if hi : i < n then y ⟨i, hi⟩ else z.2 i))
      ∂(hatLaw.prod hatLaw)

lemma finite_event_bound (h : H1) (n : ℕ) (hn : 0 < n) (alice bob : Hats → ℕ)
    (z : Hats × Hats) :
    (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      ({w : Hats × Hats | alice w.2 < n ∧ bob w.1 < n ∧
        w.1 (alice w.2) = true ∧ w.2 (bob w.1) = true} : Set (Hats × Hats)).indicator
        (fun _ => (1 : ℝ≥0∞))
        ((fun i => if hi : i < n then x ⟨i, hi⟩ else z.1 i),
         (fun i => if hi : i < n then y ⟨i, hi⟩ else z.2 i))) ≤
      winProbability tiefenbruck tiefenbruck *
        (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ≥0∞) := by
  let X (x : Fin n → Bool) : Hats := fun i => if hi : i < n then x ⟨i, hi⟩ else z.1 i
  let Y (y : Fin n → Bool) : Hats := fun i => if hi : i < n then y ⟨i, hi⟩ else z.2 i
  -- A choice outside the prefix cannot contribute to the truncated event.
  let f (y : Fin n → Bool) : Fin n :=
    if ha : alice (Y y) < n then ⟨alice (Y y), ha⟩ else ⟨0, hn⟩
  let g (x : Fin n → Bool) : Fin n :=
    if hb : bob (X x) < n then ⟨bob (X x), hb⟩ else ⟨0, hn⟩
  refine le_trans ?_ (h n hn f)
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have best := Finset.le_sup (f := fun j : Fin n =>
      ∑ y : Fin n → Bool, if x (f y) && y j then (1 : ℕ) else 0)
    (Finset.mem_univ (g x))
  refine le_trans ?_ (Nat.cast_le.mpr best)
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hw : (X x, Y y) ∈ {w : Hats × Hats | alice w.2 < n ∧ bob w.1 < n ∧
      w.1 (alice w.2) = true ∧ w.2 (bob w.1) = true}
  · rw [Set.indicator_of_mem hw]
    change alice (Y y) < n ∧ bob (X x) < n ∧ X x (alice (Y y)) = true ∧
      Y y (bob (X x)) = true at hw
    obtain ⟨ha, hb, hx, hy⟩ := hw
    have hx' : x (f y) = true := by
      simpa only [f, X, dif_pos ha] using hx
    have hy' : y (g x) = true := by
      simpa only [g, Y, dif_pos hb] using hy
    simp [hx', hy']
  · rw [Set.indicator_of_notMem hw]
    exact bot_le

-- Evaluation at a variable index follows the argument for measurable_left in the sibling proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/oeis-a345257.R1.H2.lean (via LTS Wiki)
/-- Measurability still holds when a player chooses an unbounded index. -/
lemma truncated_measurable (n : ℕ) (alice bob : Hats → ℕ)
    (ha : Measurable alice) (hb : Measurable bob) :
    MeasurableSet {w : Hats × Hats | alice w.2 < n ∧ bob w.1 < n ∧
      w.1 (alice w.2) = true ∧ w.2 (bob w.1) = true} := by
  have ev : Measurable (fun q : Hats × ℕ => q.1 q.2) :=
    measurable_from_prod_countable_left (fun i => measurable_pi_apply i)
  have lt : MeasurableSet {i : ℕ | i < n} := Set.to_countable _ |>.measurableSet
  have white := measurableSet_singleton true
  exact (lt.preimage (ha.comp measurable_snd)).inter
    ((lt.preimage (hb.comp measurable_fst)).inter
      ((white.preimage (ev.comp (measurable_fst.prodMk (ha.comp measurable_snd)))).inter
        (white.preimage (ev.comp (measurable_snd.prodMk (hb.comp measurable_fst))))))

theorem main : H1 → H2 → OMA.R_oeis_a345257_R1.H3 := by
  intro bound redraw alice bob ha hb
  let E : ℕ → Set (Hats × Hats) := fun k =>
    {w | alice w.2 < k+1 ∧ bob w.1 < k+1 ∧
      w.1 (alice w.2) = true ∧ w.2 (bob w.1) = true}
  have inc : Monotone E := by
    intro k l h w hw
    exact ⟨lt_of_lt_of_le hw.1 (Nat.succ_le_succ h),
      lt_of_lt_of_le hw.2.1 (Nat.succ_le_succ h), hw.2.2⟩
  have wins : winProbability alice bob = (hatLaw.prod hatLaw) (⋃ k, E k) := by
    unfold winProbability
    congr 1
    ext w
    constructor
    · intro hw
      exact Set.mem_iUnion.mpr ⟨max (alice w.2) (bob w.1),
        Nat.lt_succ_of_le (le_max_left _ _), Nat.lt_succ_of_le (le_max_right _ _), hw⟩
    · intro hw
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hw
      exact hk.2.2
  rw [wins, inc.measure_iUnion]
  refine iSup_le fun k => ?_
  have : IsProbabilityMeasure hatLaw := by
    unfold hatLaw
    infer_instance
  let c : ℝ≥0∞ := Fintype.card ((Fin (k+1) → Bool) × (Fin (k+1) → Bool))
  have hc : c ≠ 0 := by
    unfold c
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have ht : c ≠ ∞ := ENNReal.natCast_ne_top _
  apply (ENNReal.mul_le_mul_iff_left hc ht).mp
  unfold c
  rw [redraw (k+1) (E k) (truncated_measurable (k+1) alice bob ha hb)]
  refine (lintegral_mono (fun z => finite_event_bound bound (k+1) (Nat.succ_pos k) alice bob z)).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

end OMA.R_oeis_a345257_R1_H3_R1
