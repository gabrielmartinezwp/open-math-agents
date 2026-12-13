import OMAReductions.R_oeis_a345257_R1_H3_R1

/-!
# Joint prefix redraw for fair hats

Proof of oeis-a345257.R1.H3.R1.H2, paired with its reduction.
Credit: @gabrielmartinezwp.
-/

open MeasureTheory OMA.S_oeis_a345257
open scoped ENNReal

-- For each observed prefix, XOR permutes the words of length n.
private def xorWords {n : ℕ} (z : Hats) : Equiv.Perm (Fin n → Bool) where
  toFun w i := Bool.xor (z i.val) (w i)
  invFun w i := Bool.xor (z i.val) (w i)
  left_inv w := by
    funext i
    change Bool.xor (z i.val) (Bool.xor (z i.val) (w i)) = w i
    cases z i.val <;> cases w i <;> rfl
  right_inv w := by
    funext i
    change Bool.xor (z i.val) (Bool.xor (z i.val) (w i)) = w i
    cases z i.val <;> cases w i <;> rfl

private def maskBit {n : ℕ} (w : Fin n → Bool) (i : ℕ) (b : Bool) : Bool :=
  if hi : i < n then Bool.xor b (w ⟨i, hi⟩) else b

private def maskStack {n : ℕ} (w : Fin n → Bool) (z : Hats) : Hats :=
  fun i => maskBit w i (z i)

private def writeWord {n : ℕ} (w : Fin n → Bool) (z : Hats) : Hats :=
  fun i => if hi : i < n then w ⟨i, hi⟩ else z i

private lemma maskBit_preserves {n : ℕ} (w : Fin n → Bool) (i : ℕ) :
    Measure.map (maskBit w i) (PMF.uniformOfFintype Bool).toMeasure =
    (PMF.uniformOfFintype Bool).toMeasure := by
  have hinv : Function.Involutive (maskBit w i) := by
    intro b
    by_cases hi : i < n
    · simp only [maskBit, dif_pos hi]
      cases w ⟨i, hi⟩ <;> cases b <;> rfl
    · simp only [maskBit, dif_neg hi]
  apply Measure.ext_of_singleton
  intro b
  have hpre : maskBit w i ⁻¹' {b} = {maskBit w i b} := by
    ext a
    change maskBit w i a = b ↔ a = maskBit w i b
    constructor
    · intro h
      rw [← h, hinv a]
    · intro h
      rw [h, hinv b]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b), hpre]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]

private lemma maskStack_preserves {n : ℕ} (w : Fin n → Bool) :
    MeasurePreserving (maskStack w) hatLaw hatLaw := by
  have hm (i : ℕ) : Measurable (maskBit w i) := measurable_of_countable _
  refine ⟨measurable_pi_lambda _ fun i => (hm i).comp (measurable_pi_apply i), ?_⟩
  unfold maskStack hatLaw
  rw [Measure.infinitePi_map_pi _ hm]
  congr 1
  funext i
  exact maskBit_preserves w i

-- For fixed z, summing over all possible new prefixes is the same as
-- summing over all pairs of masks applied to the old prefixes.
private lemma redraw_reindex (n : ℕ) (f : Hats × Hats → ℝ≥0∞) (z : Hats × Hats) :
    (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, f (writeWord x z.1, writeWord y z.2)) =
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, f (Prod.map (maskStack x) (maskStack y) z) := by
  rw [← Equiv.sum_comp (xorWords (n := n) z.1)
    (fun x => ∑ y : Fin n → Bool, f (writeWord x z.1, writeWord y z.2))]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (Equiv.sum_comp (xorWords (n := n) z.2)
    (fun y => f (maskStack x z.1, writeWord y z.2))).symm

theorem OMA.solution : OMA.R_oeis_a345257_R1_H3_R1.H2 := by
  intro n E hE
  let _ : IsProbabilityMeasure hatLaw := by unfold hatLaw; infer_instance
  let μ := hatLaw.prod hatLaw
  let f := E.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hE
  let P (x y : Fin n → Bool) := Prod.map (maskStack x) (maskStack y)
  have hP (x y : Fin n → Bool) : MeasurePreserving (P x y) μ μ :=
    (maskStack_preserves x).prod (maskStack_preserves y)
  have hm (x y : Fin n → Bool) : Measurable (fun z => f (P x y z)) :=
    hf.comp (hP x y).measurable
  have hrow (x : Fin n → Bool) :
      (∫⁻ z, ∑ y : Fin n → Bool, f (P x y z) ∂μ) = ∑ _y : Fin n → Bool, μ E := by
    rw [lintegral_finsetSum _ (fun y _ => hm x y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [(hP x y).lintegral_comp hf]
    exact lintegral_indicator_one hE
  symm
  change (∫⁻ z, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
    f (writeWord x z.1, writeWord y z.2) ∂μ) = _
  simp_rw [redraw_reindex n f]
  rw [lintegral_finsetSum _ (fun x _ => Finset.measurable_sum _ (fun y _ => hm x y))]
  simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  ac_rfl
