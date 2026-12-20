module

public import Econometrics.Estimation.GMMWeights
public import Econometrics.Estimation.TwoStepSample
import Mathlib.Tactic.Ring

/-!
# Observable residual covariance for the two-instrument experiment

The estimator uses only the first n observations of instruments, treatment and
outcome, together with the preliminary coefficient. Only observable monomials enter
the LLNs. The preliminary fit may use all n observations.
-/

@[expose] public section

open Filter MeasureTheory Econometrics.Statistics
open scoped Matrix Matrix.Norms.Elementwise Topology

noncomputable section
namespace Econometrics.Estimation.TwoStepSample

/-- The uncentered second moment of fitted instrument scores. -/
def observedResidualCov (z : ℕ → Fin 2 → ℝ) (d y : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
    z k i * z k j * (y k - t * d k) ^ 2

theorem observedResidualCov_congr {n : ℕ} {z z' : ℕ → Fin 2 → ℝ} {d y d' y' : ℕ → ℝ} {t t' : ℝ}
    (hz : ∀ k < n, z k = z' k) (hd : ∀ k < n, d k = d' k) (hy : ∀ k < n, y k = y' k)
    (ht : t = t') :
    observedResidualCov z d y t n = observedResidualCov z' d' y' t' n := by
  ext i j
  simp only [observedResidualCov, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := Finset.mem_range.mp hk
  rw [hz k h, hd k h, hy k h, ht]

/-- The parameter β enters through the generated outcomes alone. -/
def residualCov (β : ℝ) (b : ℕ → Sample → ℝ) (n : ℕ) (ω : Sample) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  observedResidualCov (fun i => Z (ω i)) (fun i => D (ω i)) (fun i => Y β (ω i)) (b n ω) n

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

private def weighted (f : Bool × Bool → ℝ) (i j : Fin 2) (x : Bool × Bool) : ℝ :=
  Z x i * Z x j * f x

private def empirical (f : Bool × Bool → ℝ) (n : ℕ) (ω : Sample) : Mat :=
  Matrix.of fun i j => avg (weighted f i j) n ω

private def population (f : Bool × Bool → ℝ) : Mat :=
  Matrix.of fun i j => ∫ x, weighted f i j x ∂pairLaw

private theorem empirical_measurable (f : Bool × Bool → ℝ) (n : ℕ) :
    Measurable (empirical f n) := by
  exact (Matrix.ofMeasurableEquiv (Fin 2) (Fin 2) ℝ).measurable.comp
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      avg_measurable (weighted f i j) n)

private theorem empirical_consistent (f : Bool × Bool → ℝ) :
    TendstoInMeasure law (empirical f) atTop (fun _ => population f) := by
  let : SecondCountableTopology Mat :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  apply tendstoInMeasure_of_tendsto_ae fun n => (empirical_measurable f n).aestronglyMeasurable
  have h : ∀ᵐ ω ∂law, ∀ i j,
      Tendsto (fun n => empirical f n ω i j) atTop (𝓝 (population f i j)) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => avg_tendsto_ae (weighted f i j)
  filter_upwards [h] with ω hω
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (hω i)

private def quadratic (p : ℝ × Mat × Mat × Mat) : Mat :=
  Matrix.of fun i j => p.2.1 i j - 2 * p.1 * p.2.2.1 i j +
    p.1 ^ 2 * p.2.2.2 i j

private theorem quadratic_continuous : Continuous quadratic := by
  apply continuous_matrix
  intro i j
  simp only [quadratic, Matrix.of_apply]
  exact ((continuous_fst.comp continuous_snd).matrix_elem i j |>.sub
    ((continuous_const.mul continuous_fst).mul
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).matrix_elem i j))).add
    ((continuous_fst.pow 2).mul
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).matrix_elem i j))

private def f₀ (β : ℝ) (x : Bool × Bool) := Y β x ^ 2
private def f₁ (β : ℝ) (x : Bool × Bool) := Y β x * D x
private def f₂ (x : Bool × Bool) := D x ^ 2

private theorem residualCov_expansion (β : ℝ) (b : ℕ → Sample → ℝ) (n : ℕ) (ω : Sample) :
    residualCov β b n ω = quadratic
      (b n ω, empirical (f₀ β) n ω, empirical (f₁ β) n ω, empirical f₂ n ω) := by
  ext i j
  simp only [residualCov, observedResidualCov, quadratic, empirical, weighted, avg, Matrix.of_apply,
    f₀, f₁, f₂]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  ring

theorem residualCov_measurable (β : ℝ) (b : ℕ → Sample → ℝ)
    (hb : ∀ n, Measurable (b n)) (n : ℕ) : Measurable (residualCov β b n) := by
  let : SecondCountableTopology Mat :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  rw [funext (residualCov_expansion β b n)]
  exact quadratic_continuous.measurable.comp ((hb n).prodMk
    ((empirical_measurable (f₀ β) n).prodMk
      ((empirical_measurable (f₁ β) n).prodMk (empirical_measurable f₂ n))))

private theorem population_identity (β : ℝ) :
    quadratic (β, population (f₀ β), population (f₁ β), population f₂) = V := by
  ext i j
  rw [← score_second i j]
  simp only [quadratic, Matrix.of_apply, population, weighted, f₀, f₁, f₂, pair_mean, Y]
  ring

set_option maxHeartbeats 750000 in
/-- Consistency follows by a polynomial expansion, three moment LLNs and convergence
of the preliminary estimator. No sample splitting or independence of the fit is used. -/
theorem residualCov_consistent (β : ℝ) (b : ℕ → Sample → ℝ)
    (hb : TendstoInMeasure law b atTop (fun _ => β)) :
    TendstoInMeasure law (residualCov β b) atTop (fun _ => V) := by
  have h₀ := empirical_consistent (f₀ β)
  have h₁ := empirical_consistent (f₁ β)
  have h₂ := empirical_consistent f₂
  have h₁₂ := tendstoInMeasure_prod_const (E := Mat) (F := Mat) h₁ h₂
  have h₀₁₂ := tendstoInMeasure_prod_const (E := Mat) (F := Mat × Mat) h₀ h₁₂
  have h := tendstoInMeasure_prod_const (E := ℝ) (F := Mat × Mat × Mat) hb h₀₁₂
  have hq := tendstoInMeasure_continuousAt_const (f := quadratic) h
    quadratic_continuous.continuousAt
  rw [funext (fun n => funext (residualCov_expansion β b n))]
  rw [population_identity] at hq
  exact hq

end Econometrics.Estimation.TwoStepSample
