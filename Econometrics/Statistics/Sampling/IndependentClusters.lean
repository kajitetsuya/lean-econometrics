module

public import Econometrics.Statistics.Sampling.MartingaleArray
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FunProp

/-! # Independent clusters of unequal sizes

Local corollaries of MartingaleArray.terminal_tendstoInDistribution.
X n i is the normalized sum in cluster i of row n. Only i < n enters the sum.
Rows may be padded with zeros. Independence concerns cluster sums within one
row, with no restriction on dependence among observations in the same cluster.
-/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology

namespace Econometrics.Statistics.IndependentClusters

open MartingaleArray

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private def past (x : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (x i)) : Filtration ℕ m where
  seq k := ⨆ i ∈ Iio k, MeasurableSpace.comap (x i) inferInstance
  mono' := by
    intro i j hij
    exact iSup₂_le fun k hk => le_iSup₂_of_le k (lt_of_lt_of_le hk hij) le_rfl
  le' k := iSup₂_le fun i _ => (hm i).comap_le

omit [IsProbabilityMeasure μ] in
private theorem fresh (x : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (x i)) (hi : iIndepFun x μ)
    (k : ℕ) : Indep (MeasurableSpace.comap (x k) inferInstance) (past x hm k) μ := by
  suffices Indep (⨆ i ∈ ({k} : Set ℕ), MeasurableSpace.comap (x i) inferInstance)
      (⨆ i ∈ Iio k, MeasurableSpace.comap (x i) inferInstance) μ by
    rw [iSup_singleton] at this
    exact this
  exact indep_iSup_of_disjoint (fun i => (hm i).comap_le) hi (by simp)

private def row (n : ℕ) (x : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (x i))
    (hi : iIndepFun x μ) (hc : ∀ i, (∫ ω, x i ω ∂μ) = 0)
    (h₂ : ∀ i, MemLp (x i) 2 μ) : Row μ n where
  filtration := past x hm
  increment := x
  adapted k := by
    apply (comap_measurable (x k)).stronglyMeasurable.mono
    exact le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl
  squareIntegrable := h₂
  centered k := by
    have he := condExp_indep_eq (hm k).comap_le ((past x hm).le k)
      (comap_measurable (x k)).stronglyMeasurable (fresh x hm hi k)
    rw [hc] at he
    exact he

/-- Independent cluster sums with deterministic Lindeberg tails and converging
total second moments. Application of the martingale-array theorem. -/
theorem clt_of_lindeberg (X : ℕ → ℕ → Ω → ℝ) (hm : ∀ n i, Measurable (X n i))
    (hi : ∀ n, iIndepFun (X n) μ) (hc : ∀ n i, (∫ ω, X n i ω ∂μ) = 0)
    (h₂ : ∀ n i, MemLp (X n i) 2 μ) (v : NNReal)
    (hv : Tendsto (fun n => ∑ i ∈ Finset.range n, ∫ ω, X n i ω ^ 2 ∂μ) atTop (𝓝 (v:ℝ)))
    (hl : ∀ ε > 0, Tendsto (fun n => ∑ i ∈ Finset.range n,
      ∫ ω, if ε < |X n i ω| then X n i ω ^ 2 else 0 ∂μ) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ i ∈ Finset.range n, X n i ω)
      atTop id (fun _ => μ) (gaussianReal 0 v) := by
  let R := fun n => row n (X n) (hm n) (hi n) (hc n) (h₂ n)
  refine terminal_tendstoInDistribution R (v := v) ⟨?_,?_⟩ id HasLaw.id
  · have he (n k : ℕ) : (R n).variance k =ᵐ[μ] fun _ => ∫ ω, X n k ω ^ 2 ∂μ :=
      condExp_indep_eq (hm n k).comap_le ((past (X n) (hm n)).le k)
        ((comap_measurable (X n k)).pow_const 2).stronglyMeasurable
        (fresh (X n) (hm n) (hi n) k)
    have he' (n : ℕ) : (R n).bracket n =ᵐ[μ]
        fun _ => ∑ i ∈ Finset.range n, ∫ ω, X n i ω ^ 2 ∂μ := by
      filter_upwards [ae_all_iff.mpr (he n)] with ω hw
      exact Finset.sum_congr rfl fun i _ => hw i
    exact TendstoInMeasure.congr' (.of_forall fun n => (he' n).symm) EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall fun _ => hv))
  · intro ε hε
    have he (n k : ℕ) : (R n).tail ε k =ᵐ[μ] fun _ =>
        ∫ ω, if ε < |X n k ω| then X n k ω ^ 2 else 0 ∂μ := by
      have ht : Measurable (fun u : ℝ => if ε < |u| then u ^ 2 else 0) :=
        Measurable.ite (measurableSet_lt measurable_const (show Measurable (fun u : ℝ => |u|) from continuous_abs.measurable))
          (measurable_id.pow_const 2) measurable_const
      exact condExp_indep_eq (hm n k).comap_le ((past (X n) (hm n)).le k)
        (ht.comp (comap_measurable (X n k))).stronglyMeasurable (fresh (X n) (hm n) (hi n) k)
    have he' (n : ℕ) : (R n).lindeberg ε =ᵐ[μ] fun _ => ∑ i ∈ Finset.range n,
        ∫ ω, if ε < |X n i ω| then X n i ω ^ 2 else 0 ∂μ := by
      filter_upwards [ae_all_iff.mpr (he n)] with ω hw
      exact Finset.sum_congr rfl fun i _ => hw i
    exact TendstoInMeasure.congr' (.of_forall fun n => (he' n).symm) EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall fun _ => hl ε hε))

/-- A vanishing envelope on the normalized totals implies Lindeberg and
therefore the cluster CLT. Bounded case. -/
theorem clt (X : ℕ → ℕ → Ω → ℝ) (hm : ∀ n i, Measurable (X n i))
    (hi : ∀ n, iIndepFun (X n) μ) (hc : ∀ n i, (∫ ω, X n i ω ∂μ) = 0)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hbound : ∀ n i, ∀ᵐ ω ∂μ, |X n i ω| ≤ b n) (v : NNReal)
    (hv : Tendsto (fun n => ∑ i ∈ Finset.range n, ∫ ω, X n i ω ^ 2 ∂μ) atTop (𝓝 (v:ℝ))) :
    TendstoInDistribution (fun n ω => ∑ i ∈ Finset.range n, X n i ω)
      atTop id (fun _ => μ) (gaussianReal 0 v) := by
  have h₂ (n i : ℕ) : MemLp (X n i) 2 μ :=
    (memLp_const (b n)).mono' (hm n i).aestronglyMeasurable (by simpa using hbound n i)
  refine clt_of_lindeberg X hm hi hc h₂ v hv ?_
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn
  symm
  refine Finset.sum_eq_zero fun i _ => ?_
  trans ∫ _ : Ω, (0 : ℝ) ∂μ
  · apply integral_congr_ae
    filter_upwards [hbound n i] with ω hw
    exact ite_eq_right (not_lt.mpr (hw.trans hn.le))
  · simp

end Econometrics.Statistics.IndependentClusters
