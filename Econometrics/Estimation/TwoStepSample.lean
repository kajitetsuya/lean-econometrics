module

public import Econometrics.Estimation.ScalarIVExample
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # An endogenous-regressor IV model with heteroskedastic disturbances

One draw comprises two independent fair signs. The instrument vector includes a
constant and the first sign. The second sign supplies the structural shock.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ProbabilityTheory ENNReal

noncomputable section
namespace Econometrics.Estimation.TwoStepSample

abbrev Sample := ℕ → Bool × Bool

def coin := bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1)
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

def pairLaw := coin.prod coin
instance : IsProbabilityMeasure pairLaw := by unfold pairLaw; infer_instance

def law : Measure Sample := Measure.infinitePi (fun _ : ℕ => pairLaw)
instance : IsProbabilityMeasure law := by unfold law; infer_instance

def Z (b : Bool × Bool) : Fin 2 → ℝ := ![1, scalarIVSign b.1]
def ε (b : Bool × Bool) := (3/2 + scalarIVSign b.1 / 2) * scalarIVSign b.2
def D (b : Bool × Bool) := 1 + 2 * scalarIVSign b.1 + ε b
def Y (β : ℝ) (b : Bool × Bool) := β * D b + ε b

def A₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 2]
def V : Matrix (Fin 2) (Fin 2) ℝ := !![5/2, 3/2; 3/2, 5/2]

def avg (f : Bool × Bool → ℝ) (n : ℕ) (ω : Sample) :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (ω i)

def A (n : ℕ) (ω : Sample) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ => avg (fun b => Z b i * D b) n ω

def H (n : ℕ) (ω : Sample) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => avg (fun b => Z b i * Z b j) n ω

def q (β : ℝ) (n : ℕ) (ω : Sample) : Fin 2 → ℝ :=
  fun i => avg (fun b => Z b i * Y β b) n ω

theorem record_memLp (f : Bool × Bool → ℝ) (p : ℝ≥0∞) : MemLp f p pairLaw := by
  refine MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable
    (∑ z : Bool × Bool, ‖f z‖) (ae_of_all _ fun z => ?_)
  exact Finset.single_le_sum (fun x _ => norm_nonneg (f x)) (Finset.mem_univ z)

theorem pair_mean (f : Bool × Bool → ℝ) :
    (∫ b, f b ∂pairLaw) =
      (f (true,true) + f (true,false) + f (false,true) + f (false,false))/4 := by
  have hi := (record_memLp f 1).integrable le_rfl
  unfold pairLaw at *
  rw [integral_prod f hi]
  simp only [coin, integral_bernoulliMeasure, smul_eq_mul]
  ring

theorem score_mean (i : Fin 2) : (∫ b, Z b i * ε b ∂pairLaw) = 0 := by
  rw [pair_mean]
  fin_cases i <;> norm_num [Z, ε, scalarIVSign]

theorem score_second (i j : Fin 2) :
    (∫ b, Z b i * Z b j * ε b ^ 2 ∂pairLaw) = V i j := by
  rw [pair_mean]
  fin_cases i <;> fin_cases j <;> norm_num [Z, ε, scalarIVSign, V]

theorem endogenous : cov[D, ε; pairLaw] = 5/2 := by
  rw [covariance_eq_sub (record_memLp D 2) (record_memLp ε 2), pair_mean, pair_mean, pair_mean]
  norm_num [D, ε, scalarIVSign]

theorem design_mean (i : Fin 2) (j : Fin 1) :
    (∫ b, Z b i * D b ∂pairLaw) = A₀ i j := by
  rw [pair_mean]
  fin_cases i <;> fin_cases j <;> norm_num [Z, D, ε, scalarIVSign, A₀]

theorem instrument_gram (i j : Fin 2) :
    (∫ b, Z b i * Z b j ∂pairLaw) = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  rw [pair_mean]
  fin_cases i <;> fin_cases j <;> norm_num [Z, scalarIVSign, Matrix.one_apply]

theorem outcome_mean (β : ℝ) (i : Fin 2) :
    (∫ b, Z b i * Y β b ∂pairLaw) = (A₀ *ᵥ (fun _ => β)) i := by
  rw [pair_mean]
  fin_cases i <;> norm_num [Z, Y, D, ε, scalarIVSign, A₀, Matrix.mulVec, dotProduct] <;> ring

theorem draw_indep : iIndepFun (fun i (ω : Sample) => ω i) law :=
  iIndepFun_infinitePi (P := fun _ : ℕ => pairLaw) (X := fun _ => id) (fun _ => measurable_id)

theorem draw_law (i : ℕ) : HasLaw (fun ω : Sample => ω i) pairLaw law :=
  ⟨(measurable_pi_apply i).aemeasurable,
    (measurePreserving_eval_infinitePi (fun _ : ℕ => pairLaw) i).map_eq⟩

theorem avg_measurable (f : Bool × Bool → ℝ) (n : ℕ) : Measurable (avg f n) :=
  (Finset.measurable_sum _ (fun i _ =>
    (measurable_of_finite f).comp (measurable_pi_apply i))).const_mul _

theorem avg_tendsto_ae (f : Bool × Bool → ℝ) :
    ∀ᵐ ω ∂law, Tendsto (fun n => avg f n ω) atTop (𝓝 (∫ b, f b ∂pairLaw)) := by
  have hm := measurable_of_finite f
  have hh := draw_indep.comp (fun _ => f) (fun _ => hm)
  have hInt := (draw_law 0).integrable_comp ((record_memLp f 1).integrable le_rfl)
  have hLLN := strong_law_ae_real (fun i (ω : Sample) => f (ω i)) hInt
    (fun _ _ hne => hh.indepFun hne) (fun i => ((draw_law i).identDistrib (draw_law 0)).comp hm)
  have hmean := (draw_law 0).integral_comp hm.aestronglyMeasurable
  rw [Function.comp_def] at hmean
  simpa only [avg, div_eq_mul_inv, mul_comm, hmean] using hLLN

theorem A_measurable (n : ℕ) : Measurable (A n) := by
  apply (Matrix.ofMeasurableEquiv _ _ ℝ).measurable.comp
  exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun _ => avg_measurable _ n

theorem H_measurable (n : ℕ) : Measurable (H n) := by
  apply (Matrix.ofMeasurableEquiv _ _ ℝ).measurable.comp
  exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => avg_measurable _ n

theorem q_measurable (β : ℝ) (n : ℕ) : Measurable (q β n) :=
  measurable_pi_iff.mpr fun _ => avg_measurable _ n

theorem A_tendsto_ae : ∀ᵐ ω ∂law, Tendsto (fun n => A n ω) atTop (𝓝 A₀) := by
  have h : ∀ᵐ ω ∂law, ∀ i j, Tendsto (fun n => A n ω i j) atTop (𝓝 (A₀ i j)) := by
    simp only [ae_all_iff]
    intro i j
    rw [← design_mean]
    exact avg_tendsto_ae _
  exact h.mono fun _ hω => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hω i)

theorem H_tendsto_ae : ∀ᵐ ω ∂law, Tendsto (fun n => H n ω) atTop (𝓝 1) := by
  have h : ∀ᵐ ω ∂law, ∀ i j, Tendsto (fun n => H n ω i j) atTop
      (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)) := by
    simp only [ae_all_iff]
    intro i j
    rw [← instrument_gram]
    exact avg_tendsto_ae _
  exact h.mono fun _ hω => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hω i)

theorem q_tendsto_ae (β : ℝ) :
    ∀ᵐ ω ∂law, Tendsto (fun n => q β n ω) atTop (𝓝 (A₀ *ᵥ fun _ => β)) := by
  have h : ∀ᵐ ω ∂law, ∀ i, Tendsto (fun n => q β n ω i) atTop (𝓝 ((A₀ *ᵥ fun _ => β) i)) := by
    rw [ae_all_iff]
    intro i
    rw [← outcome_mean]
    exact avg_tendsto_ae _
  exact h.mono fun _ hω => tendsto_pi_nhds.mpr hω

end Econometrics.Estimation.TwoStepSample
