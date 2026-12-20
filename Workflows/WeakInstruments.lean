import Econometrics.Inference.ReceiptRatio
import Econometrics.Identification.IdentifiedSet
import Mathlib.Tactic

/-! Local-to-zero take-up, an empty first stage and changing eligible
groups in a paired experiment. -/
open Econometrics.Inference.BinaryReceipt Econometrics.Identification
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Walkthrough.WeakInstruments
noncomputable section

def weak (n : ℕ) : Rate :=
  if hn : 0 < n then
    ⟨(Real.sqrt n)⁻¹, by positivity, inv_le_one_of_one_le₀
      (Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n from hn)))⟩
  else 0

theorem local_sequence :
    Tendsto (fun n => (weak n : ℝ)) atTop (𝓝 0) ∧
      ∀ n : ℕ, 0 < n → Real.sqrt n * (weak n : ℝ) = 1 := by
  constructor
  · refine (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [weak, hn]
  · intro n hn
    simp [weak, hn, (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']

theorem weak_coverage (θ c : ℝ) (n : ℕ) (hn : 0 < n) :
    (Measure.infinitePi (fun _ : ℕ => law (weak n))).real
      {z | θ ∈ interval c n (fun i => observe θ (z i))} =
      (gaussianReal 0 1).real (Set.Icc (-c) c) :=
  sequence_coverage weak (fun _ => θ) c n hn

theorem zero_fiber (a : ℝ) :
    identifiedSet (fun _ : ℝ => True) (observed 0) id (observed 0 a) = Set.univ := by
  ext b
  exact iff_of_true (mem_identifiedSet.mpr ⟨b,trivial,zero_law b a,rfl⟩) trivial

/-- Two equally prevalent groups with effects a and b. The population
Wald ratio uses the encouraged outcome difference and the take-up rate
in each group. Equal group shares cancel. -/
def pooled (p q : Rate) (a b : ℝ) :=
  ((∫ x, x.2 ∂observed p a) + (∫ x, x.2 ∂observed q b)) / ((p:ℝ) + (q:ℝ))

theorem changing_group (p : Rate) (hp : 0 < (p:ℝ)) (a b : ℝ) (hne : a ≠ b) :
    pooled p p a b = (a+b)/2 ∧ pooled p 0 a b = a ∧ pooled p p a b ≠ pooled p 0 a b := by
  have he : pooled p p a b = (a+b)/2 := by
    rw [pooled, outcome_mean, outcome_mean, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  have hf : pooled p 0 a b = a := by
    rw [pooled, outcome_mean, outcome_mean]
    simp [hp.ne']
  exact ⟨he,hf,by rw [he,hf]; intro h; apply hne; linarith⟩

end
end Walkthrough.WeakInstruments
