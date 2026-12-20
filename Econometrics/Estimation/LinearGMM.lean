module

public import Econometrics.Estimation.GMMEfficiency
public import Econometrics.Statistics.Sampling.StochasticOrder
public import Econometrics.Statistics.Testing.NormalInterval
import Mathlib.Tactic.Abel

/-! # Linear GMM with random weights

The observed moments are a design A and a right hand side q. The structural
score uses q − Aβ. A sample failure of column rank is allowed, because only
the population normal matrix needs to be nonsingular.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Econometrics.Statistics
open scoped Matrix Matrix.Norms.Elementwise Topology ProbabilityTheory
noncomputable section
namespace Econometrics.Estimation.GMM

local instance linearGMMSecondCountable {m n : Type*} [Finite m] [Finite n] : SecondCountableTopology (Matrix m n ℝ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℝ))

variable {I K Ω Ω' : Type*} [Fintype I] [Fintype K] [DecidableEq K]
  [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'}
  {Aₙ : ℕ → Ω → Matrix I K ℝ} {Wₙ : ℕ → Ω → Matrix I I ℝ}
  {A : Matrix I K ℝ} {W : Matrix I I ℝ}

set_option maxHeartbeats 650000 in
/-- Probability of a singular sample normal matrix vanishes, even with estimated weights. -/
theorem linear_rank_failure
    (ha : TendstoInMeasure μ Aₙ atTop (fun _ => A))
    (hw : TendstoInMeasure μ Wₙ atTop (fun _ => W)) (hn : (normal A W).det ≠ 0) :
    Tendsto (fun n => μ {ω | (normal (Aₙ n ω) (Wₙ n ω)).det = 0}) atTop (𝓝 0) := by
  have hc : Continuous (fun p : Matrix I K ℝ × Matrix I I ℝ => (normal p.1 p.2).det) := by
    unfold normal
    fun_prop
  have h := tendstoInMeasure_continuousAt_const
    (f := fun p : Matrix I K ℝ × Matrix I I ℝ => (normal p.1 p.2).det)
    (tendstoInMeasure_prod_const ha hw) hc.continuousAt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_dist.mp h _ (dist_pos.mpr hn.symm)) (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro ω he
  change (normal (Aₙ n ω) (Wₙ n ω)).det = 0 at he
  change dist 0 (normal A W).det ≤ dist (normal (Aₙ n ω) (Wₙ n ω)).det (normal A W).det
  exact le_of_eq (by rw [he])

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Convergence of the exact linear fit follows from the structural score limit.
The score need not be Gaussian, and sample weights may use the same observations. -/
theorem linearEstimate_limit
    (q : ℕ → Ω → I → ℝ) (β : K → ℝ) (scale : ℕ → ℝ) {S : Ω' → I → ℝ}
    (ha : TendstoInMeasure μ Aₙ atTop (fun _ => A))
    (hw : TendstoInMeasure μ Wₙ atTop (fun _ => W))
    (hma : ∀ n, Measurable (Aₙ n)) (hmw : ∀ n, Measurable (Wₙ n))
    (hm : ∀ n, Measurable (fun ω => linearEstimate (Aₙ n ω) (Wₙ n ω) (q n ω)))
    (hn : (normal A W).det ≠ 0)
    (hs : TendstoInDistribution (fun n ω => scale n • (q n ω - Aₙ n ω *ᵥ β))
      atTop S (fun _ => μ) ν) :
    TendstoInDistribution
      (fun n ω => scale n • (linearEstimate (Aₙ n ω) (Wₙ n ω) (q n ω) - β))
      atTop (fun ω => loading A W *ᵥ S ω) (fun _ => μ) ν := by
  let fit n ω := linearEstimate (Aₙ n ω) (Wₙ n ω) (q n ω)
  let g (n : ℕ) (ω : Ω) (b : K → ℝ) := Aₙ n ω *ᵥ b - q n ω
  have he (n : ℕ) (ω : Ω) : g n ω (fit n ω) =
      g n ω β + Aₙ n ω *ᵥ (fit n ω - β) := by
    unfold g
    rw [Matrix.mulVec_sub]
    abel
  have hneg : TendstoInDistribution (fun n ω => scale n • g n ω β) atTop
      (fun ω => -S ω) (fun _ => μ) ν := by
    simpa only [Function.comp_def, ← smul_neg, neg_sub, g] using
      hs.continuous_comp (continuous_neg : Continuous (fun v : I → ℝ => -v))
  have hfoc : TendstoInMeasure μ
      (fun n ω => scale n • (((Aₙ n ω)ᵀ * Wₙ n ω) *ᵥ g n ω (fit n ω)))
        atTop (fun _ => 0) := by
    refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (linear_rank_failure ha hw hn) (fun _ => bot_le) ?_
    intro n
    apply measure_mono
    intro ω hbad
    by_contra hgood
    have hz := linearEstimate_normal_eq (Aₙ n ω) (Wₙ n ω) (q n ω) hgood
    simp [g, fit, hz, hε.not_ge] at hbad
  have h := tendstoInDistribution_gmm fit β scale g Aₙ Aₙ Wₙ A W (fun ω => -S ω) hn
    (tendstoInMeasure_prod_const ha (tendstoInMeasure_prod_const ha hw))
    (fun n => ((hma n).prodMk ((hma n).prodMk (hmw n))).aemeasurable)
    (fun n => (hm n).aemeasurable) he hneg hfoc
  simpa only [Function.comp_def, Matrix.mulVec_neg, neg_neg] using
    h.continuous_comp continuous_snd

end Econometrics.Estimation.GMM
