module

public import Econometrics.Statistics.Sampling.FDistributionDefs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The squared norm of a standard Gaussian projected onto a subspace has the
central chi-square law indexed by the dimension of that subspace. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

namespace Econometrics.Statistics

/-- The central chi-square law with zero degrees of freedom is a point mass at zero. -/
theorem centralChiSquare_zero : centralChiSquare 0 = Measure.dirac 0 := by
  have h : sumSquares (ι := Fin 0) = fun _ => 0 := by
    funext x
    simp [sumSquares]
  rw [centralChiSquare, h, Measure.map_const, measure_univ, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal projection of a standard Gaussian onto a subspace, viewed as a
random vector in that subspace, gives its standard Gaussian law. -/
theorem map_orthogonalProjectionOnto_stdGaussian (U : Submodule ℝ E) :
    (stdGaussian E).map U.orthogonalProjectionOnto = stdGaussian U := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  calc
    charFun ((stdGaussian E).map U.orthogonalProjectionOnto) t =
        charFun (stdGaussian E) (t : E) := by
      rw [charFun_apply, integral_map U.orthogonalProjectionOnto.continuous.measurable.aemeasurable
        (by fun_prop), charFun_apply]
      congr 1
      funext x
      rw [U.inner_orthogonalProjectionOnto_eq_of_mem_right]
    _ = charFun (stdGaussian U) t := by
      simp only [charFun_stdGaussian, Submodule.norm_coe]

/-- The squared Euclidean norm of a standard Gaussian has a central chi-square law. -/
theorem map_normSq_stdGaussian :
    (stdGaussian E).map (fun x => ‖x‖ ^ 2) = centralChiSquare (finrank ℝ E) := by
  let b := stdOrthonormalBasis ℝ E
  calc
    (stdGaussian E).map (fun x => ‖x‖ ^ 2) =
        (stdGaussian E).map ((fun z : EuclideanSpace ℝ (Fin (finrank ℝ E)) => ‖z‖ ^ 2) ∘
          b.repr) := by simp only [Function.comp_def, LinearIsometryEquiv.norm_map]
    _ = (stdGaussian (EuclideanSpace ℝ (Fin (finrank ℝ E)))).map (fun x => ‖x‖ ^ 2) := by
      rw [← Measure.map_map (by fun_prop) b.repr.continuous.measurable, stdGaussian_map b.repr]
    _ = centralChiSquare (finrank ℝ E) := by
      rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext x
      simp [EuclideanSpace.real_norm_sq_eq, sumSquares]

/-- The degrees of freedom are the dimension of the projection space, including zero. -/
theorem map_normSq_projection_stdGaussian (U : Submodule ℝ E) :
    (stdGaussian E).map (fun x => ‖U.orthogonalProjectionOnto x‖ ^ 2) =
      centralChiSquare (finrank ℝ U) := by
  change (stdGaussian E).map ((fun u : U => ‖u‖ ^ 2) ∘ U.orthogonalProjectionOnto) = _
  rw [← Measure.map_map (by fun_prop) U.orthogonalProjectionOnto.continuous.measurable,
    map_orthogonalProjectionOnto_stdGaussian, map_normSq_stdGaussian]

end Econometrics.Statistics
