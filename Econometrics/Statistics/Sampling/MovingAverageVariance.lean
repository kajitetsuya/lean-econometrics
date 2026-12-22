module

public import Econometrics.Statistics.Sampling.MovingAverage
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Observable long-run variance for a moving-average score

Even-indexed scores use disjoint pairs of innovations. Twice their empirical variance
estimates the innovation variance, which is also the long-run variance of the overlapping
score sequence. The estimator uses observed scores only and does not need the unknown mean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ProbabilityTheory

namespace Econometrics.Statistics

variable {Ω : Type*}

/-- The even-indexed subsequence of an observed score series. -/
def evenScores (score : ℕ → Ω → ℝ) (j : ℕ) : Ω → ℝ :=
  score (2 * j)

/-- Twice the empirical variance of the first `n / 2` even-indexed observed scores.
The empirical variance uses the second moment minus the square of the first moment. -/
noncomputable def movingAverageLRV (score : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  2 * (scoreSampleMean (fun j ω => evenScores score j ω ^ 2) (n / 2) ω -
    scoreSampleMean (evenScores score) (n / 2) ω ^ 2)

/-- Every selected score index lies in the observed prefix. -/
theorem evenScore_index_lt {j n : ℕ} (hj : j < n / 2) : 2 * j < n := by
  have h := Nat.div_mul_le_self n 2
  rw [Nat.mul_comm] at h
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj (by decide)) h

/-- The second innovation used by each selected score is also before index `n`. -/
theorem evenScore_nextInnovation_index_lt {j n : ℕ} (hj : j < n / 2) : 2 * j + 1 < n := by
  calc
    2 * j + 1 < 2 * (j + 1) := by rw [Nat.mul_succ]; exact Nat.lt_succ_self _
    _ ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 hj
    _ ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n 2

/-- Changing scores outside the observed prefix leaves the estimator unchanged. -/
theorem movingAverageLRV_congr_prefix (score score' : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (h : ∀ k < n, score k ω = score' k ω) :
    movingAverageLRV score n ω = movingAverageLRV score' n ω := by
  have hfirst : scoreSampleMean (evenScores score) (n / 2) ω =
      scoreSampleMean (evenScores score') (n / 2) ω := by
    unfold scoreSampleMean
    congr 1
    exact Finset.sum_congr rfl fun j hj => h _ (evenScore_index_lt (Finset.mem_range.mp hj))
  have hsecond : scoreSampleMean (fun j ω => evenScores score j ω ^ 2) (n / 2) ω =
      scoreSampleMean (fun j ω => evenScores score' j ω ^ 2) (n / 2) ω := by
    unfold scoreSampleMean
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    change score (2 * j) ω ^ 2 = score' (2 * j) ω ^ 2
    rw [h _ (evenScore_index_lt (Finset.mem_range.mp hj))]
  rw [movingAverageLRV, movingAverageLRV, hfirst, hsecond]

theorem movingAverageLRV_nonneg (score : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ movingAverageLRV score n ω := by
  apply mul_nonneg (by norm_num)
  apply sub_nonneg.mpr
  simpa only [scoreSampleMean, Finset.card_range] using
    (sum_div_card_sq_le_sum_sq_div_card (s := Finset.range (n / 2)) (f := fun j => evenScores score j ω))

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- The long-run variance estimate is almost everywhere measurable if the scores are. -/
theorem aemeasurable_movingAverageLRV (score : ℕ → Ω → ℝ)
    (hMeas : ∀ k, AEMeasurable (score k) μ) (n : ℕ) :
    AEMeasurable (movingAverageLRV score n) μ := by
  have hmean (f : ℕ → Ω → ℝ) (hf : ∀ k, AEMeasurable (f k) μ) :
      AEMeasurable (scoreSampleMean f (n / 2)) μ :=
    (Finset.aemeasurable_fun_sum _ fun k _ => hf k).div_const _
  exact ((hmean (fun j ω => evenScores score j ω ^ 2) (fun j => (hMeas (2 * j)).pow_const 2)).sub
    ((hmean (evenScores score) (fun j => hMeas (2 * j))).pow_const 2)).const_mul 2

variable [IsProbabilityMeasure μ]

/-- Grouping independent innovations into disjoint pairs gives independent pair-valued
random variables. -/
private theorem iIndepFun_evenBlocks (innovation : ℕ → Ω → ℝ)
    (hindep : iIndepFun innovation μ) (hmeas : ∀ k, AEMeasurable (innovation k) μ) :
    iIndepFun (fun j ω (b : Fin 2) => innovation (2 * j + b.val) ω) μ := by
  let index (p : Σ _ : ℕ, Fin 2) := 2 * p.1 + p.2.val
  have hinj : Function.Injective index := by
    rintro ⟨j, a⟩ ⟨k, b⟩ h
    change 2 * j + a.val = 2 * k + b.val at h
    have ha := a.isLt
    have hb := b.isLt
    have hjk : j = k := by omega
    subst k
    congr
    exact Fin.ext (by omega)
  have hFlat := iIndepFun.map_fun_eq_infinitePi_map₀'
    (fun p => hmeas (index p)) (hindep.precomp (g := index) hinj)
  have hBlock (j : ℕ) :
      μ.map (fun ω (b : Fin 2) => innovation (2 * j + b.val) ω) =
        Measure.infinitePi (fun b : Fin 2 => μ.map (innovation (2 * j + b.val))) :=
    iIndepFun.map_fun_eq_infinitePi_map₀' (fun b => hmeas (2 * j + b.val))
      (hindep.precomp (g := fun b : Fin 2 => 2 * j + b.val)
        (fun a b h => Fin.ext (by change 2 * j + a.val = 2 * j + b.val at h; omega)))
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map₀'
    (fun j => aemeasurable_pi_iff.2 fun b : Fin 2 => hmeas (2 * j + b.val))).2 ?_
  let curry := MeasurableEquiv.piCurry (fun (_ : ℕ) (_ : Fin 2) => ℝ)
  have hCurry : (fun ω j (b : Fin 2) => innovation (2 * j + b.val) ω) =
      curry ∘ (fun ω p => innovation (index p) ω) := rfl
  rw [hCurry, ← AEMeasurable.map_map_of_aemeasurable curry.measurable.aemeasurable
    (aemeasurable_pi_iff.2 fun p => hmeas (index p)), hFlat]
  change (Measure.infinitePi fun p : Σ _ : ℕ, Fin 2 =>
    μ.map (innovation (2 * p.1 + p.2.val))).map curry = _
  unfold curry
  rw [Measure.infinitePi_map_piCurry (fun j (b : Fin 2) => μ.map (innovation (2 * j + b.val)))]
  simp_rw [hBlock]

/-- The even-indexed moving-average scores are independent, including after a common
unknown location shift. -/
theorem iIndepFun_evenMovingAverageScore (innovation : ℕ → Ω → ℝ)
    (hindep : iIndepFun innovation μ) (hmeas : ∀ k, AEMeasurable (innovation k) μ) (θ : ℝ) :
    iIndepFun (evenScores (fun k ω => θ + movingAverageScore innovation k ω)) μ := by
  let combine (p : Fin 2 → ℝ) := θ + (1 / 2 : ℝ) * (p 0 + p 1)
  have hcombine : Measurable combine := by unfold combine; fun_prop
  have hb := (iIndepFun_evenBlocks innovation hindep hmeas).comp (fun _ => combine)
    (fun _ => hcombine)
  exact hb

/-- Even-indexed scores have a common distribution because each innovation pair consists
of two independent draws from the common innovation law. -/
theorem identDistrib_evenMovingAverageScore (innovation : ℕ → Ω → ℝ)
    (hindep : iIndepFun innovation μ) (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (θ : ℝ) (j : ℕ) :
    IdentDistrib (evenScores (fun k ω => θ + movingAverageScore innovation k ω) j)
      (evenScores (fun k ω => θ + movingAverageScore innovation k ω) 0) μ μ := by
  let combine (p : ℝ × ℝ) := θ + (1 / 2 : ℝ) * (p.1 + p.2)
  have hcombine : Measurable combine := by unfold combine; fun_prop
  exact ((hident (2 * j)).prodMk ((hident (2 * j + 1)).trans (hident 1).symm)
    (hindep.indepFun (by omega : 2 * j ≠ 2 * j + 1))
    (hindep.indepFun (by decide : (0 : ℕ) ≠ 1))).comp hcombine

theorem memLp_evenMovingAverageScore (innovation : ℕ → Ω → ℝ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ) (hLp : MemLp (innovation 0) 2 μ)
    (θ : ℝ) (j : ℕ) :
    MemLp (evenScores (fun k ω => θ + movingAverageScore innovation k ω) j) 2 μ := by
  have hlp (i : ℕ) := (hident i).memLp_iff.mpr hLp
  exact (memLp_const θ).add (((hlp (2 * j)).add (hlp (2 * j + 1))).const_smul (1 / 2 : ℝ))

theorem integral_evenMovingAverageScore (innovation : ℕ → Ω → ℝ)
    (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ) (hLp : MemLp (innovation 0) 2 μ)
    (θ : ℝ) (j : ℕ) :
    (∫ ω, evenScores (fun k ω => θ + movingAverageScore innovation k ω) j ω ∂μ) =
      θ + ∫ ω, innovation 0 ω ∂μ := by
  have hInt (k : ℕ) : Integrable (innovation k) μ :=
    ((hident k).memLp_iff.mpr hLp).integrable one_le_two
  change (∫ ω, θ + (1 / 2 : ℝ) * (innovation (2 * j) ω + innovation (2 * j + 1) ω) ∂μ) = _
  have hweighted : Integrable (fun ω => (1 / 2 : ℝ) *
      (innovation (2 * j) ω + innovation (2 * j + 1) ω)) μ :=
    ((hInt (2 * j)).add (hInt (2 * j + 1))).const_mul _
  rw [integral_add (integrable_const θ) hweighted]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [integral_add (hInt (2 * j)) (hInt (2 * j + 1)),
    (hident (2 * j)).integral_eq, (hident (2 * j + 1)).integral_eq]
  ring

/-- The variance of an even score is one half of the innovation variance, irrespective
of the unknown location. -/
theorem variance_evenMovingAverageScore (innovation : ℕ → Ω → ℝ)
    (hindep : iIndepFun innovation μ) (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (θ : ℝ) (j : ℕ) :
    Var[evenScores (fun k ω => θ + movingAverageScore innovation k ω) j; μ] =
      Var[innovation 0; μ] / 2 := by
  have hlp (i : ℕ) := (hident i).memLp_iff.mpr hLp
  change Var[fun ω => θ + movingAverageScore innovation (2 * j) ω; μ] = _
  have hLpScore : MemLp (movingAverageScore innovation (2 * j)) 2 μ :=
    (((hlp (2 * j)).add (hlp (2 * j + 1))).const_smul (1 / 2 : ℝ))
  rw [variance_const_add hLpScore.aestronglyMeasurable]
  unfold movingAverageScore
  rw [variance_smul,
    (hindep.indepFun (by omega : 2 * j ≠ 2 * j + 1)).variance_add (hlp _) (hlp _),
    (hident (2 * j)).variance_eq, (hident (2 * j + 1)).variance_eq]
  ring

theorem integral_sq_evenMovingAverageScore (innovation : ℕ → Ω → ℝ)
    (hindep : iIndepFun innovation μ) (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (θ : ℝ) (j : ℕ) :
    (∫ ω, evenScores (fun k ω => θ + movingAverageScore innovation k ω) j ω ^ 2 ∂μ) =
      (θ + ∫ ω, innovation 0 ω ∂μ) ^ 2 + Var[innovation 0; μ] / 2 := by
  have hv := variance_evenMovingAverageScore innovation hindep hident hLp θ j
  rw [variance_eq_sub (memLp_evenMovingAverageScore innovation hident hLp θ j),
    integral_evenMovingAverageScore innovation hident hLp θ j] at hv
  change (∫ ω, evenScores (fun k ω => θ + movingAverageScore innovation k ω) j ω ^ 2 ∂μ) -
    (θ + ∫ ω, innovation 0 ω ∂μ) ^ 2 = Var[innovation 0; μ] / 2 at hv
  linarith

/-- Almost-sure consistency from finite second moments and independent identically
distributed innovations. Centering the observed scores by their sample mean removes
the unknown location. -/
theorem tendsto_ae_movingAverageLRV (innovation : ℕ → Ω → ℝ)
    (hindep : iIndepFun innovation μ) (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (θ : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => movingAverageLRV (fun k ω => θ + movingAverageScore innovation k ω) n ω)
      atTop (𝓝 Var[innovation 0; μ]) := by
  let E := evenScores (fun k ω => θ + movingAverageScore innovation k ω)
  have hE := iIndepFun_evenMovingAverageScore innovation hindep
    (fun k => (hident k).aemeasurable_fst) θ
  have hEident := identDistrib_evenMovingAverageScore innovation hindep hident θ
  have hElp := memLp_evenMovingAverageScore innovation hident hLp θ 0
  have hmean := strong_law_ae_real E (hElp.integrable one_le_two)
    (fun _ _ hij => hE.indepFun hij) hEident
  have hsquare : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  have hEsquare := hE.comp (fun _ => fun x : ℝ => x ^ 2) (fun _ => hsquare)
  have hsecond := strong_law_ae_real (fun j ω => E j ω ^ 2) hElp.integrable_sq
    (fun _ _ hij => hEsquare.indepFun hij) (fun j => (hEident j).comp hsquare)
  have hn : Tendsto (fun n : ℕ => n / 2) atTop atTop := Nat.tendsto_div_const_atTop (by decide)
  filter_upwards [hmean, hsecond] with ω hω₁ hω₂
  have hvar := (hω₂.comp hn).sub ((hω₁.comp hn).pow 2)
  have hv : (∫ ω, E 0 ω ^ 2 ∂μ) - (∫ ω, E 0 ω ∂μ) ^ 2 = Var[innovation 0; μ] / 2 := by
    exact (variance_eq_sub hElp).symm.trans
      (variance_evenMovingAverageScore innovation hindep hident hLp θ 0)
  rw [hv] at hvar
  have hres := hvar.const_mul (2 : ℝ)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hres
  exact hres

/-- The observed long-run variance estimator also converges in probability. -/
theorem tendstoInMeasure_movingAverageLRV (innovation : ℕ → Ω → ℝ)
    (hindep : iIndepFun innovation μ) (hident : ∀ k, IdentDistrib (innovation k) (innovation 0) μ μ)
    (hLp : MemLp (innovation 0) 2 μ) (θ : ℝ) :
    TendstoInMeasure μ
      (fun n => movingAverageLRV (fun k ω => θ + movingAverageScore innovation k ω) n)
      atTop (fun _ => Var[innovation 0; μ]) := by
  refine tendstoInMeasure_of_tendsto_ae (fun n => (aemeasurable_movingAverageLRV _ ?_ n).aestronglyMeasurable)
    (tendsto_ae_movingAverageLRV innovation hindep hident hLp θ)
  intro k
  have hsum := (hident k).aemeasurable_fst.add (hident (k + 1)).aemeasurable_fst
  exact (hsum.const_mul (1 / 2 : ℝ)).const_add θ

end Econometrics.Statistics
