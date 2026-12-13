import OMAStatements.S_mo_436769

/-!
# First absolute drawdown and sale price via Gaussian grids

Source: https://mathoverflow.net/questions/436769 (Nate River).
Credit: @gabrielmartinezwp.

This characterization uses the driftless geometric Brownian price itself.
No assumption on almost sure finiteness of the hitting time is required.
At each finite horizon T the CDF is computed from finite Gaussian vectors.
The monitoring dates increase first, then the candidate dates, and finally
the tolerance tends to zero. The order allows paths that only touch the
drawdown level and gives equality even on the boundary of the CDF event.
-/

open Set Filter MeasureTheory ProbabilityTheory OMA.S_mo_436769
open scoped NNReal ENNReal Topology

namespace OMA.Drawdown

/-- Minimize the later time among ordered pairs witnessing a drop. Continuity
rules out a strict overshoot there, even if the path touches the level only
once. The pre-hit price cap then recovers the bound on the sale price. -/
lemma hit_iff_reach (f : ℝ≥0 → ℝ) (T : ℝ≥0) (a y : ℝ) (hf : Continuous f) (ha : 0 < a) :
    joint f T a y ↔ reach f T a y := by
  have ordered (u t : ℝ≥0) (hu : u ≤ t) (hd : a ≤ f u - f t) : u < t := by
    refine lt_of_le_of_ne hu (fun eq => ?_)
    rw [eq, sub_self] at hd
    exact ha.not_ge hd
  constructor
  · rintro ⟨t, ht, _, ⟨⟨u, hu, he⟩, hmax⟩, _, hy⟩
    refine ⟨u, t, ordered u t hu he.ge, ht, he.ge, ?_⟩
    intro w hw
    exact (sub_le_iff_le_add.mp (hmax w hw.le)).trans (add_le_add le_rfl hy)
  · rintro ⟨u, v, huv, hvT, hdrop, hcap⟩
    let E : Set (ℝ≥0 × ℝ≥0) :=
      (Icc 0 v ×ˢ Icc 0 v) ∩ {p | p.1 ≤ p.2} ∩ {p | a ≤ f p.1 - f p.2}
    have hc : IsCompact E :=
      ((isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_le continuous_fst continuous_snd)).inter_right
          (isClosed_le continuous_const ((hf.comp continuous_fst).sub (hf.comp continuous_snd)))
    have mem (b t : ℝ≥0) (hbt : b ≤ t) (htv : t ≤ v) (hd : a ≤ f b - f t) :
        (b, t) ∈ E :=
      ⟨⟨⟨⟨bot_le, hbt.trans htv⟩, ⟨bot_le, htv⟩⟩, hbt⟩, hd⟩
    obtain ⟨⟨b, t⟩, hp, hmin⟩ := hc.exists_isMinOn
      ⟨(u, v), mem u v huv.le le_rfl hdrop⟩ continuous_snd.continuousOn
    have htv : t ≤ v := hp.1.1.2.2
    have hbt : b < t := ordered b t hp.1.2 hp.2
    have first (w s : ℝ≥0) (hw : w ≤ s) (hs : s < t) (hd : a ≤ f w - f s) : False :=
      hs.not_ge (isMinOn_iff.mp hmin (w, s) (mem w s hw (hs.le.trans htv) hd))
    have hmax (w : ℝ≥0) (hw : w ≤ t) : f w - f t ≤ a := by
      refine le_of_not_gt (fun hgt => ?_)
      have interior : a ∈ Ioo (f w - f w) (f w - f t) := ⟨by simpa using ha, hgt⟩
      obtain ⟨s, hs, he⟩ := intermediate_value_Ioo (f := fun z => f w - f z)
        hw (continuous_const.sub hf).continuousOn interior
      exact first w s hs.1.le hs.2 he.ge
    have he : f b - f t = a := le_antisymm (hmax b hbt.le) hp.2
    refine ⟨t, htv.trans hvT, lt_of_le_of_lt bot_le hbt,
      ⟨⟨b, hbt.le, he⟩, hmax⟩, ?_, ?_⟩
    · rintro s hs ⟨⟨w, hw, heq⟩, _⟩
      exact first w s hw hs heq.ge
    · have bound := hcap b (hbt.trans_le htv)
      rw [← sub_add_cancel (f b) (f t), he] at bound
      exact le_of_add_le_add_left bound

/-- Approximate the second date from the left so that it respects both the
horizon and all constraints before the exact second date. -/
lemma screen_of_reach (d : ℕ → ℝ≥0) (hd : DenseRange d) (f : ℝ≥0 → ℝ)
    (T : ℝ≥0) (a y e : ℝ) (hf : Continuous f) (he : 0 < e)
    (h : reach f T a y) :
    ∃ n : ℕ, ∀ m : ℕ, screen f T a y e (grid d n) (grid d m) := by
  obtain ⟨u, v, huv, hvT, hgap, hcap⟩ := h
  have hU : IsOpen {s : ℝ≥0 | s < v ∧ f u - e / 2 < f s} :=
    isOpen_Iio.inter (isOpen_lt continuous_const hf)
  obtain ⟨i, hi⟩ := hd.exists_mem_open hU ⟨u, huv, by linarith⟩
  change d i < v ∧ f u - e / 2 < f (d i) at hi
  have hc : v ∈ closure (Ioo (d i) v) := by
    rw [closure_Ioo hi.1.ne]
    exact ⟨hi.1.le, le_rfl⟩
  have hV : IsOpen {s : ℝ≥0 | f s < f v + e / 2} :=
    isOpen_lt hf continuous_const
  have hnv : v ∈ {s : ℝ≥0 | f s < f v + e / 2} := by
    change f v < f v + e / 2
    linarith
  obtain ⟨j, hj⟩ := hd.exists_mem_open (hV.inter isOpen_Ioo)
    (mem_closure_iff.mp hc _ hV hnv)
  change f (d j) < f v + e / 2 ∧ d i < d j ∧ d j < v at hj
  refine ⟨i + j + 1, fun m => ⟨d i, ?_, d j, ?_, hj.2.1,
    hj.2.2.le.trans hvT, ?_, ?_⟩⟩
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
  · linarith [hi.2, hj.1]
  · intro w _ hw
    exact (hcap w (hw.trans hj.2.2)).trans (le_add_of_nonneg_right he.le)

/-- Compactness keeps the two dates in the horizon. Every fixed grid date
strictly before the limiting second date is eventually monitored. -/
lemma reach_of_screens (d : ℕ → ℝ≥0) (hd : DenseRange d) (f : ℝ≥0 → ℝ)
    (T : ℝ≥0) (a y : ℝ) (hf : Continuous f) (ha : 0 < a)
    (h : ∀ k : ℕ, ∃ n : ℕ, ∀ m : ℕ,
      screen f T a y (tol k) (grid d n) (grid d m)) :
    reach f T a y := by
  have pick (k : ℕ) : ∃ p : ℝ≥0 × ℝ≥0, p.1 < p.2 ∧ p.2 ≤ T ∧
      a - tol k ≤ f p.1 - f p.2 ∧
      ∀ w ∈ grid d k, w < p.2 → f w ≤ a + y + tol k := by
    obtain ⟨n, hn⟩ := h k
    obtain ⟨u, _, v, _, huv, hvT, hgap, hcap⟩ := hn k
    exact ⟨(u, v), huv, hvT, hgap, hcap⟩
  choose p hp using pick
  have hpI : ∀ k, p k ∈ Icc 0 T ×ˢ Icc 0 T := fun k =>
    ⟨⟨bot_le, (hp k).1.le.trans (hp k).2.1⟩, ⟨bot_le, (hp k).2.1⟩⟩
  obtain ⟨q, hq, φ, hφ, hqφ⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hpI
  have hu : Tendsto (fun k => (p (φ k)).1) atTop (𝓝 q.1) := hqφ.fst_nhds
  have hv : Tendsto (fun k => (p (φ k)).2) atTop (𝓝 q.2) := hqφ.snd_nhds
  have ht : Tendsto (fun k => tol (φ k)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hle : q.1 ≤ q.2 :=
    le_of_tendsto_of_tendsto hu hv (Eventually.of_forall fun k => (hp (φ k)).1.le)
  have hgap : a - 0 ≤ f q.1 - f q.2 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.sub ht)
      ((hf.continuousAt.tendsto.comp hu).sub (hf.continuousAt.tendsto.comp hv))
      (Eventually.of_forall fun k => (hp (φ k)).2.2.1)
  rw [sub_zero] at hgap
  have hlt : q.1 < q.2 := lt_of_le_of_ne hle (by
    intro heq
    rw [heq, sub_self] at hgap
    exact ha.not_ge hgap)
  refine ⟨q.1, q.2, hlt, hq.2.2, hgap, ?_⟩
  intro w hw
  by_contra! hbad
  have hO : IsOpen {r : ℝ≥0 | r < q.2 ∧ a + y < f r} :=
    isOpen_Iio.inter (isOpen_lt continuous_const hf)
  obtain ⟨i, hi⟩ := hd.exists_mem_open hO ⟨w, hw, hbad⟩
  change d i < q.2 ∧ a + y < f (d i) at hi
  have hmon : f (d i) ≤ a + y + 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.add ht) ?_
    filter_upwards [hv.eventually (lt_mem_nhds hi.1),
      hφ.tendsto_atTop.eventually (eventually_gt_atTop i)] with k hkv hik
    exact (hp (φ k)).2.2.2 (d i)
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hik, rfl⟩) hkv
  rw [add_zero] at hmon
  exact hi.2.not_ge hmon

lemma reach_iff_grid (d : ℕ → ℝ≥0) (hd : DenseRange d) (f : ℝ≥0 → ℝ)
    (T : ℝ≥0) (a y : ℝ) (hf : Continuous f) (ha : 0 < a) :
    reach f T a y ↔ ∀ k : ℕ, ∃ n : ℕ, ∀ m : ℕ,
      screen f T a y (tol k) (grid d n) (grid d m) := by
  refine ⟨fun h k => screen_of_reach d hd f T a y (tol k) hf ?_ h,
    reach_of_screens d hd f T a y hf ha⟩
  unfold tol
  positivity

lemma grid_mono (d : ℕ → ℝ≥0) : Monotone (grid d) := by
  intro i j h
  exact Finset.image_subset_image (Finset.range_mono h)

lemma tol_anti : Antitone tol := by
  intro i j h
  exact one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr h) le_rfl)

lemma screen_mono {f : ℝ≥0 → ℝ} {T : ℝ≥0} {a y e e' : ℝ}
    {F G F' G' : Finset ℝ≥0} (he : e ≤ e') (hF : F ⊆ F') (hG : G' ⊆ G)
    (hs : screen f T a y e F G) : screen f T a y e' F' G' := by
  obtain ⟨u, hu, v, hv, huv, hvT, hgap, hcap⟩ := hs
  exact ⟨u, hF hu, v, hF hv, huv, hvT, (sub_le_sub_left he a).trans hgap,
    fun w hw hwv => (hcap w (hG hw) hwv).trans (add_le_add le_rfl he)⟩

lemma screen_sample (b : ℝ≥0 → ℝ) (σ : ℝ) (T : ℝ≥0) (a y e : ℝ) (F G : Finset ℝ≥0) :
    screen (price σ b) T a y e F G ↔
      screen (price σ (extendSample (F ∪ G) ((F ∪ G).restrict b))) T a y e F G := by
  have atDate (t : ℝ≥0) (ht : t ∈ F ∪ G) :
      price σ (extendSample (F ∪ G) ((F ∪ G).restrict b)) t = price σ b t := by
    simp [price, extendSample, ht, Finset.restrict]
  unfold screen
  refine exists_congr fun u => and_congr_right fun hu =>
    exists_congr fun v => and_congr_right fun hv => ?_
  rw [atDate u (Finset.mem_union_left G hu), atDate v (Finset.mem_union_left G hv)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun w => forall_congr' fun hw => ?_
  rw [atDate w (Finset.mem_union_right F hw)]

lemma measurable_screen (σ : ℝ) (T : ℝ≥0) (a y e : ℝ) (F G : Finset ℝ≥0) :
    MeasurableSet {z : ↥(F ∪ G) → ℝ | screen (price σ (extendSample (F ∪ G) z)) T a y e F G} := by
  let X : ℝ≥0 → (↥(F ∪ G) → ℝ) → ℝ := fun t z => price σ (extendSample (F ∪ G) z) t
  have hm (t : ℝ≥0) : Measurable (X t) := by
    have hext : Measurable (fun z : ↥(F ∪ G) → ℝ => extendSample (F ∪ G) z t) := by
      by_cases ht : t ∈ F ∪ G
      · simpa only [extendSample, dif_pos ht] using
          (measurable_pi_apply (⟨t, ht⟩ : ↥(F ∪ G)) (X := fun _ => ℝ))
      · simp only [extendSample, dif_neg ht]
        exact measurable_const
    exact (measurable_const.mul hext |>.sub measurable_const).exp
  have desc : {z : ↥(F ∪ G) → ℝ | screen (price σ (extendSample (F ∪ G) z)) T a y e F G} =
      ⋃ u : F, ⋃ v : F, {z | (u : ℝ≥0) < v ∧ (v : ℝ≥0) ≤ T ∧
        a - e ≤ X u z - X v z ∧ ∀ w : G, (w : ℝ≥0) < v → X w z ≤ a + y + e} := by
    ext z
    simp [screen, X, and_assoc]
  rw [desc]
  refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v => ?_
  by_cases huv : (u : ℝ≥0) < v
  · by_cases hv : (v : ℝ≥0) ≤ T
    · simp only [huv, hv, true_and, Set.ofPred_and, Set.ofPred_forall]
      exact (measurableSet_le measurable_const ((hm u).sub (hm v))).inter
        (MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ =>
          measurableSet_le (hm w) measurable_const)
    · simp [hv]
  · simp [huv]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

lemma sample_probability (hB : IsBrownianReal B P) (σ : ℝ) (T : ℝ≥0)
    (a y e : ℝ) (F G : Finset ℝ≥0) :
    NullMeasurableSet {ω | screen (price σ (fun t => B t ω)) T a y e F G} P ∧
      P {ω | screen (price σ (fun t => B t ω)) T a y e F G} = finiteCDF σ T a y e F G := by
  have hset : {ω | screen (price σ (fun t => B t ω)) T a y e F G} =
      {ω | screen (price σ (extendSample (F ∪ G) ((F ∪ G).restrict (fun t => B t ω))))
        T a y e F G} := Set.ext fun ω => screen_sample _ _ _ _ _ _ _ _
  rw [hset]
  have law := hB.toIsPreBrownianReal.hasLaw (F ∪ G)
  have hm := measurable_screen σ T a y e F G
  exact ⟨law.aemeasurable.nullMeasurableSet_preimage hm, law.measure_eq hm⟩

lemma probability_limits [IsProbabilityMeasure P] (hB : IsBrownianReal B P)
    (σ : ℝ) (T : ℝ≥0) (a y : ℝ) (d : ℕ → ℝ≥0) :
    P {ω | ∀ k : ℕ, ∃ n : ℕ, ∀ m : ℕ,
      screen (price σ (fun t => B t ω)) T a y (tol k) (grid d n) (grid d m)} =
    ⨅ k : ℕ, ⨆ n : ℕ, ⨅ m : ℕ, finiteCDF σ T a y (tol k) (grid d n) (grid d m) := by
  let E : ℕ → ℕ → ℕ → Set Ω := fun k n m =>
    {ω | screen (price σ (fun t => B t ω)) T a y (tol k) (grid d n) (grid d m)}
  have hE (k n m : ℕ) : NullMeasurableSet (E k n m) P :=
    (sample_probability hB σ T a y _ _ _).1
  have hmon (k n : ℕ) : Antitone (E k n) := by
    intro i j hij ω h
    exact screen_mono le_rfl (Finset.Subset.refl _) (grid_mono d hij) h
  have hcand (k : ℕ) : Monotone fun n => ⋂ m, E k n m := by
    intro i j hij
    exact iInter_mono fun m ω h =>
      screen_mono le_rfl (grid_mono d hij) (Finset.Subset.refl _) h
  have hrelax : Antitone fun k => ⋃ n, ⋂ m, E k n m := by
    intro i j hij
    exact iUnion_mono fun n => iInter_mono fun m ω h =>
      screen_mono (tol_anti hij) (Finset.Subset.refl _) (Finset.Subset.refl _) h
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  rw [hrelax.measure_iInter (μ := P)
    (fun k => NullMeasurableSet.iUnion fun n => NullMeasurableSet.iInter (hE k n))
    ⟨0, measure_ne_top _ _⟩]
  refine iInf_congr fun k => ?_
  rw [(hcand k).measure_iUnion]
  refine iSup_congr fun n => ?_
  rw [(hmon k n).measure_iInter (hE k n) ⟨0, measure_ne_top _ _⟩]
  exact iInf_congr fun m => (sample_probability hB σ T a y _ _ _).2

end OMA.Drawdown

open OMA.Drawdown

theorem OMA.solution : type_of% @OMA.S_mo_436769.main := by
  intro Ω _ P _ B hB σ a _ ha T y d hd
  refine Eq.trans ?_ (probability_limits hB σ T a y d)
  refine measure_congr ?_
  filter_upwards [hB.cont] with ω hω
  let f := price σ (fun t => B t ω)
  have hf : Continuous f := by
    unfold f price
    exact (continuous_const.mul hω |>.sub
      ((continuous_const.mul NNReal.continuous_coe).div_const 2)).rexp
  exact propext ((hit_iff_reach f T a y hf ha).trans
    (reach_iff_grid d hd f T a y hf ha))
