module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.CharacteristicFunction

/-! # Characteristic exponents of normalized independent sums

Local synthesis of Mathlib's Lévy convergence theorem, tightness
criterion and complex exponential power limit. No second moment enters.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set BoundedContinuousFunction
open scoped Topology

namespace Econometrics.Statistics

/-- A continuous-at-zero characteristic function limit supplies its own
probability law. This uses Mathlib's Prokhorov theorem. -/
theorem exists_law_of_charFun_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hm : ∀ n, AEMeasurable (X n) P) {f : ℝ → ℂ} (hc : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun n => charFun (P.map (X n)) t) atTop (𝓝 (f t))) :
    ∃ Q : ProbabilityMeasure ℝ, (∀ t, charFun (Q : Measure ℝ) t = f t) ∧
      TendstoInDistribution X atTop id (fun _ => P) (Q : Measure ℝ) := by
  have prob (n : ℕ) : IsProbabilityMeasure (P.map (X n)) :=
    (Measure.isProbabilityMeasure_map_iff (hm n)).mpr inferInstance
  let laws : ℕ → ProbabilityMeasure ℝ := fun n => ⟨P.map (X n), prob n⟩
  have ht : IsTightMeasureSet (range fun n => (laws n : Measure ℝ)) :=
    isTightMeasureSet_of_tendsto_charFun hc h
  have hcompact : IsCompact (closure (range laws)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa [Set.range] using ht)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨Q,_,hq : Tendsto laws U (𝓝 Q)⟩ := hcompact.ultrafilter_le_nhds (U.map laws)
    (.trans (by simp) (monotone_principal subset_closure))
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at hq
  have he (t : ℝ) : charFun (Q : Measure ℝ) t = f t := by
    refine tendsto_nhds_unique (l := (U : Filter ℕ)) ?_
      ((h t).mono_left (Ultrafilter.of_le _))
    simp_rw [charFun_eq_integral_innerProbChar]
    exact hq (innerProbChar t)
  refine ⟨Q,he,TendstoInDistribution.of_tendsto_charFun hm measurable_id.aemeasurable ?_⟩
  intro t
  rw [Measure.map_id, he]
  exact h t

/-- I.i.d. transfer from the exponent of one centered summand to the
distribution of a normalized sum. The centering can depend on n.
Local generalization of the power calculation in Mathlib's CLT. -/
theorem iid_exponent_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hi : iIndepFun X P) (hd : ∀ i, IdentDistrib (X i) (X 0) P P)
    (a b : ℕ → ℝ) (ψ : ℝ → ℂ) (hc : ContinuousAt (fun t => Complex.exp (ψ t)) 0)
    (h : ∀ t : ℝ, Tendsto (fun (n : ℕ) => (n:ℂ) *
      (charFun (P.map (fun ω => X 0 ω - b n)) (a n * t) - 1)) atTop (𝓝 (ψ t))) :
    ∃ Q : ProbabilityMeasure ℝ, (∀ t, charFun (Q : Measure ℝ) t = Complex.exp (ψ t)) ∧
      TendstoInDistribution (fun n ω => a n * ∑ k ∈ Finset.range n, (X k ω - b n))
        atTop id (fun _ => P) (Q : Measure ℝ) := by
  let Y := fun n k ω => X k ω - b n
  have hy (n i : ℕ) : IdentDistrib (Y n i) (Y n 0) P P :=
    (hd i).comp (measurable_id.sub_const _)
  have hs (n : ℕ) : AEMeasurable (fun ω => ∑ k ∈ Finset.range n, Y n k ω) P :=
    Finset.aemeasurable_fun_sum _ fun k _ => (hy n k).aemeasurable_fst
  refine exists_law_of_charFun_limit (P := P) (fun n => aemeasurable_const.mul (hs n)) hc ?_
  intro t
  have hp := Complex.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n => charFun (P.map (Y n 0)) (a n * t) - 1) (h t)
  refine hp.congr' (.of_forall fun n => ?_)
  have ind : iIndepFun (Y n) P :=
    hi.comp (fun _ (x : ℝ) => x - b n) (fun _ => measurable_id.sub_const _)
  change _ = charFun (P.map (fun ω => a n * ∑ k ∈ Finset.range n, Y n k ω)) t
  rw [charFun_map_mul_comp (hs n),
      (ind.restrict _).charFun_map_fun_finsetSum_eq_prod (fun k _ => (hy n k).aemeasurable_fst)]
  simp [fun k => (hy n k).map_eq]

end Econometrics.Statistics
