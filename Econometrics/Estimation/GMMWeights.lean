module

public import Econometrics.Estimation.GMMEfficiency

/-!
# Measurability and feasibility of two-step GMM weights

Sample matrices use the total inverse, including on singular data. Only the
limiting covariance and population normal matrix must be nonsingular.
-/

@[expose] public section

open Filter MeasureTheory Econometrics.Statistics
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Econometrics.Estimation.GMM

variable {Ω I K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype I] [Fintype K]

local instance {m n : Type*} [Finite m] [Finite n] :
    SecondCountableTopology (Matrix m n ℝ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℝ))

/-- The loading is measurable in both the derivative and the weight. -/
theorem measurable_loading [DecidableEq K] {D : Ω → Matrix I K ℝ} {W : Ω → Matrix I I ℝ}
    (hD : Measurable D) (hW : Measurable W) :
    Measurable (fun ω => loading (D ω) (W ω)) := by
  have hn : Continuous (fun p : Matrix I K ℝ × Matrix I I ℝ => normal p.1 p.2) := by
    unfold normal
    fun_prop
  have ht : Continuous (fun p : Matrix I K ℝ × Matrix I I ℝ => p.1ᵀ * p.2) := by
    fun_prop
  have hi := measurable_inv_realMatrix.comp (hn.measurable.comp (hD.prodMk hW))
  exact (continuous_fst.matrix_mul continuous_snd).measurable.comp
    (hi.prodMk (ht.measurable.comp (hD.prodMk hW)))

/-- The linear estimate is measurable even on singular samples. -/
theorem measurable_linearEstimate [DecidableEq K]
    {d : Ω → Matrix I K ℝ} {w : Ω → Matrix I I ℝ} {y : Ω → I → ℝ}
    (hd : Measurable d) (hw : Measurable w) (hy : Measurable y) :
    Measurable (fun ω => linearEstimate (d ω) (w ω) (y ω)) := by
  have hc : Continuous (fun p : Matrix K I ℝ × (I → ℝ) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact hc.measurable.comp ((measurable_loading hd hw).prodMk hy)

set_option maxHeartbeats 450000 in
/-- The plug-in covariance is measurable in the loading and moment covariance. -/
theorem measurable_sandwich {B : Ω → Matrix K I ℝ} {V : Ω → Matrix I I ℝ}
    (hB : Measurable B) (hV : Measurable V) :
    Measurable (fun ω => sandwich (B ω) (V ω)) := by
  have hs : Continuous (fun p : Matrix K I ℝ × Matrix I I ℝ => sandwich p.1 p.2) := by
    unfold sandwich
    fun_prop
  have hm := hs.measurable.comp (hB.prodMk hV)
  exact hm

/-- Consistency of an inverse weighting matrix, without assuming sample invertibility. -/
theorem tendstoInMeasure_inv [DecidableEq I] {X : ℕ → Ω → Matrix I I ℝ} {V : Matrix I I ℝ}
    (h : TendstoInMeasure μ X atTop (fun _ => V)) (hd : V.det ≠ 0) :
    TendstoInMeasure μ (fun n ω => (X n ω)⁻¹) atTop (fun _ => V⁻¹) := by
  apply tendstoInMeasure_continuousAt_const (f := fun M : Matrix I I ℝ => M⁻¹) h
  exact continuousAt_inv_realMatrix V hd

/-- The estimated efficient sandwich converges even if the preliminary
estimate uses the same observations as the final fit. -/
theorem tendstoInMeasure_efficient_sandwich [DecidableEq I] [DecidableEq K]
    {Dₙ : ℕ → Ω → Matrix I K ℝ} {Vₙ : ℕ → Ω → Matrix I I ℝ}
    {D : Matrix I K ℝ} {V : Matrix I I ℝ}
    (hD : TendstoInMeasure μ Dₙ atTop (fun _ => D))
    (hV : TendstoInMeasure μ Vₙ atTop (fun _ => V))
    (hd : V.det ≠ 0) (hn : (normal D V⁻¹).det ≠ 0) :
    TendstoInMeasure μ (fun n ω => sandwich (loading (Dₙ n ω) (Vₙ n ω)⁻¹) (Vₙ n ω))
      atTop (fun _ => sandwich (loading D V⁻¹) V) := by
  exact tendstoInMeasure_sandwich Dₙ (fun n ω => (Vₙ n ω)⁻¹) Vₙ D V⁻¹ V hn
    (tendstoInMeasure_prod_const hD
      (tendstoInMeasure_prod_const (tendstoInMeasure_inv hV hd) hV))

end Econometrics.Estimation.GMM
