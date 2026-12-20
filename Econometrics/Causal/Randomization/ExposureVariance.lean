module

public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Design variance of a signed Horvitz–Thompson exposure sum

The index set can include many exposure categories and signed contrast weights. A mark
is fixed whenever its index is selected. The estimator uses only selected marks. The
variance and correction sum over ordered pairs, including the diagonal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace Econometrics.Causal.ExposureVariance

/-- An assignment probability law and a family of measurable selection events. Every
index has positive marginal selection probability. -/
structure Design (I Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  isProbability : IsProbabilityMeasure law
  selected : I → Set Ω
  measurable_selected : ∀ i, MeasurableSet (selected i)
  marginal_pos : ∀ i, 0 < law.real (selected i)

namespace Design

variable {I Ω : Type*} [MeasurableSpace Ω]

instance (d : Design I Ω) : IsProbabilityMeasure d.law := d.isProbability

/-- Marginal selection probability. -/
noncomputable def marginal (d : Design I Ω) (i : I) : ℝ :=
  d.law.real (d.selected i)

/-- Joint selection probability, including when the two events coincide. -/
noncomputable def pair (d : Design I Ω) (i j : I) : ℝ :=
  d.law.real (d.selected i ∩ d.selected j)

theorem pair_nonneg (d : Design I Ω) (i j : I) : 0 ≤ d.pair i j := measureReal_nonneg

@[simp]
theorem pair_self (d : Design I Ω) (i : I) : d.pair i i = d.marginal i := by
  simp [pair, marginal]

/-- Mask an observed mark outside its selection event. -/
noncomputable def maskedMark (d : Design I Ω) (mark : Ω → I → ℝ) (i : I) (ω : Ω) : ℝ :=
  (d.selected i).indicator (fun z => mark z i) ω

/-- The contribution of an index with a fixed signed mark to the HT sum. -/
noncomputable def htTerm (d : Design I Ω) (v : I → ℝ) (i : I) (ω : Ω) : ℝ :=
  (d.selected i).indicator (fun _ => v i / d.marginal i) ω

/-- One ordered pair's contribution to the exact design variance. -/
noncomputable def varianceTerm (d : Design I Ω) (v : I → ℝ) (i j : I) : ℝ :=
  (d.pair i j - d.marginal i * d.marginal j) * (v i / d.marginal i) * (v j / d.marginal j)

/-- An observable contribution from a pair selected jointly. Zero joint probability gives
a zero term by the real division convention. -/
noncomputable def pairVarianceTerm (d : Design I Ω) (mark : Ω → I → ℝ) (i j : I) (ω : Ω) : ℝ :=
  (d.selected i ∩ d.selected j).indicator (fun z =>
    (d.pair i j - d.marginal i * d.marginal j) / d.pair i j *
      (mark z i / d.marginal i) * (mark z j / d.marginal j)) ω

/-- The weighted square of a mark selected marginally. -/
noncomputable def selectedSquare (d : Design I Ω) (mark : Ω → I → ℝ) (i : I) (ω : Ω) : ℝ :=
  (d.selected i).indicator (fun z => (mark z i) ^ 2 / d.marginal i) ω

open scoped Classical in
/-- For each zero pair, the Young correction uses one half of each marginal weighted
square. Both ordered pairs are counted when the two indices differ. -/
noncomputable def zeroPairTerm (d : Design I Ω) (mark : Ω → I → ℝ) (i j : I) (ω : Ω) : ℝ :=
  if d.pair i j = 0 then (d.selectedSquare mark i ω + d.selectedSquare mark j ω) / 2 else 0

variable [Fintype I]

/-- Horvitz–Thompson sum of fixed signed marks. -/
noncomputable def htSum (d : Design I Ω) (v : I → ℝ) (ω : Ω) : ℝ :=
  ∑ i, d.htTerm v i ω

/-- Observed selected marks reproduce the signed HT sum when selection reveals the
corresponding fixed mark. -/
theorem htSum_eq_observed (d : Design I Ω) (mark : Ω → I → ℝ) (v : I → ℝ)
    (hMark : ∀ i ω, ω ∈ d.selected i → mark ω i = v i) (ω : Ω) :
    d.htSum v ω = ∑ i, d.maskedMark mark i ω / d.marginal i := by
  unfold htSum
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : ω ∈ d.selected i
  · simp [htTerm, maskedMark, hi, hMark i ω hi]
  · simp [htTerm, maskedMark, hi]

/-- The pairwise formula for the exact variance of the signed HT sum. -/
noncomputable def designVariance (d : Design I Ω) (v : I → ℝ) : ℝ :=
  ∑ i, ∑ j, d.varianceTerm v i j

/-- The part of the design variance estimator using jointly observable pairs. -/
noncomputable def pairVarianceEstimate (d : Design I Ω) (mark : Ω → I → ℝ) (ω : Ω) : ℝ :=
  ∑ i, ∑ j, d.pairVarianceTerm mark i j ω

/-- The sum of Young corrections for all ordered zero pairs. -/
noncomputable def zeroPairCorrection (d : Design I Ω) (mark : Ω → I → ℝ) (ω : Ω) : ℝ :=
  ∑ i, ∑ j, d.zeroPairTerm mark i j ω

/-- The pair estimator augmented by marginal-square corrections for zero pairs. -/
noncomputable def conservativeVarianceEstimate (d : Design I Ω) (mark : Ω → I → ℝ) (ω : Ω) : ℝ :=
  d.pairVarianceEstimate mark ω + d.zeroPairCorrection mark ω

omit [Fintype I] in
private theorem integral_indicator_const_real (d : Design I Ω) {s : Set Ω}
    (hs : MeasurableSet s) (c : ℝ) :
    (∫ ω, s.indicator (fun _ => c) ω ∂d.law) = d.law.real s * c := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul]

omit [Fintype I] in
private theorem memLp_htTerm (d : Design I Ω) (v : I → ℝ) (i : I) :
    MemLp (d.htTerm v i) 2 d.law :=
  MemLp.indicator (d.measurable_selected i).nullMeasurableSet (memLp_const _)

omit [Fintype I] in
private theorem integral_htTerm (d : Design I Ω) (v : I → ℝ) (i : I) :
    (∫ ω, d.htTerm v i ω ∂d.law) = v i := by
  unfold htTerm
  rw [d.integral_indicator_const_real (d.measurable_selected i)]
  exact mul_div_cancel₀ _ (d.marginal_pos i).ne'

/-- The signed HT estimator is unbiased for the sum of the fixed marks. -/
theorem integral_htSum (d : Design I Ω) (v : I → ℝ) :
    (∫ ω, d.htSum v ω ∂d.law) = ∑ i, v i := by
  unfold htSum
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => d.integral_htTerm v i
  · exact fun i _ => (d.memLp_htTerm v i).integrable one_le_two

omit [Fintype I] in
private theorem marginal_rescale (d : Design I Ω) (v : I → ℝ) (i j : I) :
    d.marginal i * d.marginal j * (v i / d.marginal i) * (v j / d.marginal j) = v i * v j := by
  calc
    _ = (d.marginal i * (v i / d.marginal i)) * (d.marginal j * (v j / d.marginal j)) := by ring
    _ = _ := by
      have hi : d.marginal i ≠ 0 := (d.marginal_pos i).ne'
      have hj : d.marginal j ≠ 0 := (d.marginal_pos j).ne'
      rw [mul_div_cancel₀ _ hi, mul_div_cancel₀ _ hj]

omit [Fintype I] in
private theorem covariance_htTerm (d : Design I Ω) (v : I → ℝ) (i j : I) :
    cov[d.htTerm v i, d.htTerm v j; d.law] = d.varianceTerm v i j := by
  rw [covariance_eq_sub (d.memLp_htTerm v i) (d.memLp_htTerm v j),
    d.integral_htTerm v i, d.integral_htTerm v j]
  have hProduct : d.htTerm v i * d.htTerm v j =
      (d.selected i ∩ d.selected j).indicator
        (fun _ => (v i / d.marginal i) * (v j / d.marginal j)) := by
    classical
    funext ω
    by_cases hi : ω ∈ d.selected i <;> by_cases hj : ω ∈ d.selected j <;>
      simp [htTerm, hi, hj]
  rw [hProduct, d.integral_indicator_const_real ((d.measurable_selected i).inter (d.measurable_selected j))]
  change d.pair i j * ((v i / d.marginal i) * (v j / d.marginal j)) - v i * v j = _
  rw [varianceTerm, sub_mul, sub_mul, d.marginal_rescale v i j]
  ring

/-- The pairwise formula equals the actual probability-theoretic variance. -/
theorem variance_htSum (d : Design I Ω) (v : I → ℝ) :
    Var[d.htSum v; d.law] = d.designVariance v := by
  have hInt : AEMeasurable (d.htSum v) d.law :=
    Finset.aemeasurable_fun_sum _ fun i _ => (d.memLp_htTerm v i).aemeasurable
  rw [← covariance_self hInt]
  unfold htSum designVariance
  rw [covariance_fun_sum_fun_sum (d.memLp_htTerm v) (d.memLp_htTerm v)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => d.covariance_htTerm v i j

omit [Fintype I] in
private theorem pairVarianceTerm_congr_selected (d : Design I Ω) (mark mark' : Ω → I → ℝ)
    (h : ∀ i ω, ω ∈ d.selected i → mark ω i = mark' ω i) (i j : I) :
    d.pairVarianceTerm mark i j = d.pairVarianceTerm mark' i j := by
  funext ω
  by_cases hw : ω ∈ d.selected i ∩ d.selected j
  · simp [pairVarianceTerm, hw, h i ω hw.1, h j ω hw.2]
  · simp [pairVarianceTerm, hw]

omit [Fintype I] in
private theorem selectedSquare_congr_selected (d : Design I Ω) (mark mark' : Ω → I → ℝ)
    (h : ∀ i ω, ω ∈ d.selected i → mark ω i = mark' ω i) (i : I) :
    d.selectedSquare mark i = d.selectedSquare mark' i := by
  funext ω
  by_cases hw : ω ∈ d.selected i
  · simp [selectedSquare, hw, h i ω hw]
  · simp [selectedSquare, hw]

omit [Fintype I] in
private theorem zeroPairTerm_congr_selected (d : Design I Ω) (mark mark' : Ω → I → ℝ)
    (h : ∀ i ω, ω ∈ d.selected i → mark ω i = mark' ω i) (i j : I) :
    d.zeroPairTerm mark i j = d.zeroPairTerm mark' i j := by
  funext ω
  rw [zeroPairTerm, zeroPairTerm, d.selectedSquare_congr_selected mark mark' h i,
    d.selectedSquare_congr_selected mark mark' h j]

/-- The pair estimator depends only on the marks observed when their indices are selected. -/
theorem pairVarianceEstimate_congr_selected (d : Design I Ω) (mark mark' : Ω → I → ℝ)
    (h : ∀ i ω, ω ∈ d.selected i → mark ω i = mark' ω i) :
    d.pairVarianceEstimate mark = d.pairVarianceEstimate mark' := by
  funext ω
  unfold pairVarianceEstimate
  simp_rw [d.pairVarianceTerm_congr_selected mark mark' h]

/-- The zero-pair correction depends only on the marks observed at selected indices. -/
theorem zeroPairCorrection_congr_selected (d : Design I Ω) (mark mark' : Ω → I → ℝ)
    (h : ∀ i ω, ω ∈ d.selected i → mark ω i = mark' ω i) :
    d.zeroPairCorrection mark = d.zeroPairCorrection mark' := by
  funext ω
  unfold zeroPairCorrection
  simp_rw [d.zeroPairTerm_congr_selected mark mark' h]

/-- Masking all unselected marks leaves the conservative estimator unchanged. -/
theorem conservativeVarianceEstimate_eq_masked (d : Design I Ω) (mark : Ω → I → ℝ) :
    d.conservativeVarianceEstimate mark =
      d.conservativeVarianceEstimate (fun ω i => d.maskedMark mark i ω) := by
  have h (i : I) (ω : Ω) (hω : ω ∈ d.selected i) :
      mark ω i = d.maskedMark mark i ω := by
    exact (Set.indicator_of_mem hω (fun z => mark z i)).symm
  funext ω
  rw [conservativeVarianceEstimate, conservativeVarianceEstimate,
    d.pairVarianceEstimate_congr_selected _ _ h, d.zeroPairCorrection_congr_selected _ _ h]

omit [Fintype I] in
private theorem integrable_pairVarianceTerm (d : Design I Ω) (mark : Ω → I → ℝ) (v : I → ℝ)
    (hMark : ∀ i ω, ω ∈ d.selected i → mark ω i = v i) (i j : I) :
    Integrable (d.pairVarianceTerm mark i j) d.law := by
  rw [d.pairVarianceTerm_congr_selected mark (fun _ => v) hMark]
  exact (integrable_const _).indicator ((d.measurable_selected i).inter (d.measurable_selected j))

omit [Fintype I] in
private theorem integrable_selectedSquare (d : Design I Ω) (mark : Ω → I → ℝ) (v : I → ℝ)
    (hMark : ∀ i ω, ω ∈ d.selected i → mark ω i = v i) (i : I) :
    Integrable (d.selectedSquare mark i) d.law := by
  rw [d.selectedSquare_congr_selected mark (fun _ => v) hMark]
  exact (integrable_const _).indicator (d.measurable_selected i)

omit [Fintype I] in
private theorem integrable_zeroPairTerm (d : Design I Ω) (mark : Ω → I → ℝ) (v : I → ℝ)
    (hMark : ∀ i ω, ω ∈ d.selected i → mark ω i = v i) (i j : I) :
    Integrable (d.zeroPairTerm mark i j) d.law := by
  change Integrable (fun ω => d.zeroPairTerm mark i j ω) d.law
  by_cases hp : d.pair i j = 0
  · simpa only [zeroPairTerm, ite_eq_left hp, Pi.add_apply] using
      ((d.integrable_selectedSquare mark v hMark i).add
        (d.integrable_selectedSquare mark v hMark j)).div_const 2
  · simpa only [zeroPairTerm, ite_eq_right hp] using (integrable_const (0 : ℝ) :
      Integrable (fun _ : Ω => (0 : ℝ)) d.law)

private theorem integral_sum_sum (d : Design I Ω) (f : I → I → Ω → ℝ)
    (h : ∀ i j, Integrable (f i j) d.law) :
    (∫ ω, ∑ i, ∑ j, f i j ω ∂d.law) = ∑ i, ∑ j, ∫ ω, f i j ω ∂d.law := by
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h i j
  · exact fun i _ => integrable_finsetSum _ fun j _ => h i j

/-- The pair estimator recovers exactly the variance contributions with positive joint mass. -/
theorem integral_pairVarianceEstimate (d : Design I Ω) (mark : Ω → I → ℝ) (v : I → ℝ)
    (hMark : ∀ i ω, ω ∈ d.selected i → mark ω i = v i) :
    (∫ ω, d.pairVarianceEstimate mark ω ∂d.law) =
      ∑ i, ∑ j, if 0 < d.pair i j then d.varianceTerm v i j else 0 := by
  unfold pairVarianceEstimate
  rw [d.integral_sum_sum _ (d.integrable_pairVarianceTerm mark v hMark)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [d.pairVarianceTerm_congr_selected mark (fun _ => v) hMark]
  unfold pairVarianceTerm
  rw [d.integral_indicator_const_real ((d.measurable_selected i).inter (d.measurable_selected j))]
  change d.pair i j * ((d.pair i j - d.marginal i * d.marginal j) / d.pair i j *
      (v i / d.marginal i) * (v j / d.marginal j)) = _
  by_cases hp : 0 < d.pair i j
  · rw [ite_eq_left hp, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hp.ne', varianceTerm]
  · have hz := le_antisymm (le_of_not_gt hp) (d.pair_nonneg i j)
    simp [hz]

omit [Fintype I] in
private theorem integral_selectedSquare (d : Design I Ω) (mark : Ω → I → ℝ) (v : I → ℝ)
    (hMark : ∀ i ω, ω ∈ d.selected i → mark ω i = v i) (i : I) :
    (∫ ω, d.selectedSquare mark i ω ∂d.law) = (v i) ^ 2 := by
  rw [d.selectedSquare_congr_selected mark (fun _ => v) hMark]
  unfold selectedSquare
  rw [d.integral_indicator_const_real (d.measurable_selected i)]
  exact mul_div_cancel₀ _ (d.marginal_pos i).ne'

open scoped Classical in
/-- The marginal weighting recovers the average of the two squared marks at each zero pair. -/
theorem integral_zeroPairCorrection (d : Design I Ω) (mark : Ω → I → ℝ) (v : I → ℝ)
    (hMark : ∀ i ω, ω ∈ d.selected i → mark ω i = v i) :
    (∫ ω, d.zeroPairCorrection mark ω ∂d.law) =
      ∑ i, ∑ j, if d.pair i j = 0 then ((v i) ^ 2 + (v j) ^ 2) / 2 else 0 := by
  unfold zeroPairCorrection
  rw [d.integral_sum_sum _ (d.integrable_zeroPairTerm mark v hMark)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hp : d.pair i j = 0
  · simp only [zeroPairTerm, ite_eq_left hp]
    rw [integral_div, integral_add (d.integrable_selectedSquare mark v hMark i)
      (d.integrable_selectedSquare mark v hMark j),
      d.integral_selectedSquare mark v hMark, d.integral_selectedSquare mark v hMark]
  · simp [zeroPairTerm, hp]

/-- If all pairs can be observed jointly, the pair estimator is unbiased for the design
variance of the signed HT sum. -/
theorem integral_pairVarianceEstimate_eq_variance (d : Design I Ω) (mark : Ω → I → ℝ)
    (v : I → ℝ) (hMark : ∀ i ω, ω ∈ d.selected i → mark ω i = v i)
    (hPairs : ∀ i j, 0 < d.pair i j) :
    (∫ ω, d.pairVarianceEstimate mark ω ∂d.law) = Var[d.htSum v; d.law] := by
  rw [d.integral_pairVarianceEstimate mark v hMark, d.variance_htSum v]
  simp [designVariance, hPairs]

open scoped Classical in
/-- The expected conservative estimator equals the exact expected pair component plus the
expected marginal-square correction. -/
theorem integral_conservativeVarianceEstimate (d : Design I Ω) (mark : Ω → I → ℝ)
    (v : I → ℝ) (hMark : ∀ i ω, ω ∈ d.selected i → mark ω i = v i) :
    (∫ ω, d.conservativeVarianceEstimate mark ω ∂d.law) =
      (∑ i, ∑ j, if 0 < d.pair i j then d.varianceTerm v i j else 0) +
        ∑ i, ∑ j, if d.pair i j = 0 then ((v i) ^ 2 + (v j) ^ 2) / 2 else 0 := by
  have hPair : Integrable (d.pairVarianceEstimate mark) d.law :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      d.integrable_pairVarianceTerm mark v hMark i j
  have hCorrection : Integrable (d.zeroPairCorrection mark) d.law :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      d.integrable_zeroPairTerm mark v hMark i j
  unfold conservativeVarianceEstimate
  rw [integral_add hPair hCorrection, d.integral_pairVarianceEstimate mark v hMark,
    d.integral_zeroPairCorrection mark v hMark]

/-- With zero pairs, the marginal-square Young correction makes the estimator conservative
in expectation. No sign restriction on the fixed marks is needed. -/
theorem variance_le_integral_conservativeVarianceEstimate (d : Design I Ω) (mark : Ω → I → ℝ)
    (v : I → ℝ) (hMark : ∀ i ω, ω ∈ d.selected i → mark ω i = v i) :
    Var[d.htSum v; d.law] ≤ ∫ ω, d.conservativeVarianceEstimate mark ω ∂d.law := by
  classical
  rw [d.variance_htSum v, d.integral_conservativeVarianceEstimate mark v hMark, designVariance,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hp : 0 < d.pair i j
  · simp [hp, hp.ne']
  · have hz : d.pair i j = 0 := le_antisymm (le_of_not_gt hp) (d.pair_nonneg i j)
    have hv : d.varianceTerm v i j = -(v i * v j) := by
      rw [varianceTerm, hz, zero_sub, neg_mul, neg_mul, d.marginal_rescale v i j]
    rw [hv, ite_eq_right hp, ite_eq_left hz, zero_add]
    nlinarith [sq_nonneg (v i + v j)]

end Design

end Econometrics.Causal.ExposureVariance
