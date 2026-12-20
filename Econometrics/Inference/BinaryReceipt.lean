module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! # Binary receipt and a Gaussian paired outcome

Each independent pair has an encouraged
member with binary receipt and an untreated control. We observe receipt and
the outcome difference. The primitive error is independent of receipt by the
product law. The effect is constant and the error variance is known to be one.
This is a model of the paired data directly. No randomization argument is
needed to infer that law from potential outcomes.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Econometrics.Inference.BinaryReceipt
noncomputable section

abbrev Rate := Set.Icc (0:ℝ) 1
abbrev Pair := Bool × ℝ
def law (p : Rate) : Measure Pair :=
  (bernoulliMeasure true false p).prod (gaussianReal 0 1)
instance (p : Rate) : IsProbabilityMeasure (law p) := by unfold law; infer_instance
def bit (d : Bool) := if d then (1:ℝ) else 0
def observe (θ : ℝ) (z : Pair) : Pair := (z.1, θ * bit z.1 + z.2)
def observed (p : Rate) (θ : ℝ) := (law p).map (observe θ)

theorem measurable_observe (θ : ℝ) : Measurable (observe θ) :=
  measurable_fst.prodMk ((measurable_const.mul ((measurable_of_finite bit).comp
    measurable_fst)).add measurable_snd)

theorem bit_mean (p : Rate) : (∫ z, bit z.1 ∂law p) = (p:ℝ) := by
  rw [law, integral_fun_fst, integral_bernoulliMeasure]
  simp [bit]

theorem error_law (p : Rate) : HasLaw Prod.snd (gaussianReal 0 1) (law p) :=
  ⟨measurable_snd.aemeasurable, by simp [law]⟩

theorem outcome_mean (p : Rate) (θ : ℝ) :
    (∫ x, x.2 ∂observed p θ) = θ * (p:ℝ) := by
  have hb : Integrable (fun z => bit z.1) (law p) :=
    ((memLp_one_iff_integrable.mpr (integrable_bernoulliMeasure true false p bit)).comp_fst
      (gaussianReal 0 1)).integrable le_rfl
  have hz : Integrable Prod.snd (law p) := (error_law p).integrable
    (IsGaussian.integrable_id (μ := gaussianReal 0 1))
  rw [observed, integral_map (measurable_observe θ).aemeasurable
    measurable_snd.aestronglyMeasurable]
  change (∫ z, θ * bit z.1 + z.2 ∂law p) = _
  rw [integral_add (hb.const_mul θ) hz, integral_const_mul, bit_mean,
    (error_law p).integral_eq, integral_id_gaussianReal, add_zero]

theorem identified (p q : Rate) (a b : ℝ) (hp : 0 < (p:ℝ))
    (h : observed p a = observed q b) : p = q ∧ a = b := by
  have first (r : Rate) (t : ℝ) : (∫ x, bit x.1 ∂observed r t) = (r:ℝ) := by
    have hf : Measurable (fun z : Pair => bit z.1) :=
      (measurable_of_finite bit).comp measurable_fst
    rw [observed, integral_map (measurable_observe t).aemeasurable hf.aestronglyMeasurable]
    exact bit_mean r
  have he : p = q := Subtype.ext (by rw [← first p a, h, first])
  subst q
  exact ⟨rfl, mul_right_cancel₀ hp.ne' (by rw [← outcome_mean, h, outcome_mean])⟩

theorem zero_law (a b : ℝ) : observed 0 a = observed 0 b := by
  unfold observed law
  rw [bernoulliMeasure_zero, Measure.dirac_prod,
    Measure.map_map (measurable_observe a) measurable_prodMk_left,
    Measure.map_map (measurable_observe b) measurable_prodMk_left]
  simp [Function.comp_def, observe, bit]

def pivot (b : ℝ) (n : ℕ) (x : ℕ → Pair) :=
  (∑ i ∈ Finset.range n, ((x i).2 - b * bit (x i).1)) / Real.sqrt n

def interval (c : ℝ) (n : ℕ) (x : ℕ → Pair) : Set ℝ :=
  {b | pivot b n x ∈ Set.Icc (-c) c}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (p : Rate) (Z : ℕ → Ω → Pair) (hi : iIndepFun Z μ) (hl : ∀ i, HasLaw (Z i) (law p) μ)

include hi hl in
theorem pivot_law (θ : ℝ) (n : ℕ) (hn : 0 < n) :
    HasLaw (fun ω => pivot θ n (fun i => observe θ (Z i ω))) (gaussianReal 0 1) μ := by
  let E (i : ℕ) (ω : Ω) := (Z i ω).2
  have hE (i : ℕ) : HasLaw (E i) (gaussianReal 0 1) μ := (error_law p).fun_comp (hl i)
  have hind : iIndepFun E μ := hi.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hs (k : ℕ) : HasLaw (∑ i ∈ Finset.range k, E i) (gaussianReal 0 k) μ := by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
      exact ⟨aemeasurable_const, by simp [Pi.zero_def]⟩
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hI := hind.indepFun_finsetSum_of_notMem₀ (fun i => (hE i).aemeasurable)
        (by simp : k ∉ Finset.range k)
      exact ⟨ih.aemeasurable.add (hE k).aemeasurable,
        by simpa using gaussianReal_add_gaussianReal_of_indepFun hI ih (hE k)⟩
  have hv : NNReal.mk ((Real.sqrt n)⁻¹ ^ 2) (sq_nonneg _) * (n : ℝ≥0) = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one]
    change (Real.sqrt n)⁻¹ ^ 2 * (n:ℝ) = 1
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), inv_mul_cancel₀ (by positivity)]
  have h := gaussianReal_const_mul (hs n) (Real.sqrt n)⁻¹
  rw [hv, mul_zero] at h
  simpa only [pivot, observe, add_sub_cancel_left, Finset.sum_apply, E, div_eq_inv_mul] using h

include hi hl in
theorem coverage (θ c : ℝ) (n : ℕ) (hn : 0 < n) :
    μ.real {ω | θ ∈ interval c n (fun i => observe θ (Z i ω))} =
      (gaussianReal 0 1).real (Set.Icc (-c) c) :=
  (pivot_law p Z hi hl θ n hn).measureReal_eq (p := fun x => x ∈ Set.Icc (-c) c)
    measurableSet_Icc

/-- Every row uses its own product experiment. No requirement that the
first stage be bounded below or that the sequence even converge. -/
theorem sequence_coverage (rates : ℕ → Rate) (effects : ℕ → ℝ) (c : ℝ)
    (n : ℕ) (hn : 0 < n) :
    (Measure.infinitePi (fun _ : ℕ => law (rates n))).real
      {z | effects n ∈ interval c n (fun i => observe (effects n) (z i))} =
      (gaussianReal 0 1).real (Set.Icc (-c) c) :=
  coverage (rates n) (fun i (z : ℕ → Pair) => z i)
    (iIndepFun_infinitePi (P := fun _ : ℕ => law (rates n))
      (X := fun _ z => z) (fun _ => measurable_id))
    (fun i => ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩)
    (effects n) c n hn

end
end Econometrics.Inference.BinaryReceipt
