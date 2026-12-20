module

public import Econometrics.Statistics.Sampling.HeldOutScores
public import Mathlib.Probability.HasLaw

/-!
# Held-out scores on a common sample space

The product law used in a held-out bound may be the pushforward of an experiment shared
by several folds. Only the joint law for the particular training–evaluation split is
needed. The training space and the evaluation size may depend on sample size.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ProbabilityTheory Topology ENNReal

namespace Econometrics.Statistics.HeldOut

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Training and evaluation tuples formed from disjoint indices of one i.i.d. sequence
have the corresponding product law. -/
theorem hasLaw_training_evaluation_of_iid (P : Measure X) [IsProbabilityMeasure P]
    (sample : ℕ → Ω → X) (hindep : iIndepFun sample μ)
    (hLaw : ∀ i, HasLaw (sample i) P μ) {a b : ℕ}
    (iTrain : Fin a → ℕ) (iEval : Fin b → ℕ)
    (hIndex : Function.Injective (Sum.elim iTrain iEval)) :
    HasLaw (fun ω => ((fun i => sample (iTrain i) ω), (fun i => sample (iEval i) ω)))
      ((Measure.pi (fun _ : Fin a => P)).prod (Measure.pi (fun _ : Fin b => P))) μ := by
  let index : Fin a ⊕ Fin b → ℕ := Sum.elim iTrain iEval
  have hfull : HasLaw (fun ω i => sample (index i) ω)
      (Measure.pi (fun _ : Fin a ⊕ Fin b => P)) μ :=
    iIndepFun.hasLaw_pi (fun i => hLaw (index i)) (hindep.precomp hIndex)
  let split := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => X)
  have hp : MeasurePreserving split (Measure.pi (fun _ : Fin a ⊕ Fin b => P))
      ((Measure.pi (fun _ : Fin a => P)).prod (Measure.pi (fun _ : Fin b => P))) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => P)
  have hs : HasLaw split
      ((Measure.pi (fun _ : Fin a => P)).prod (Measure.pi (fun _ : Fin b => P)))
      (Measure.pi (fun _ : Fin a ⊕ Fin b => P)) :=
    ⟨hp.measurable.aemeasurable, hp.map_eq⟩
  exact hs.fun_comp hfull

variable {Training : ℕ → Type*} [∀ n, MeasurableSpace (Training n)]

/-- A vanishing training-dependent variance envelope implies that the normalized
centered held-out sum vanishes in probability on the original sample space. -/
theorem tendstoInMeasure_centeredSum_of_jointLaw (P : Measure X) [IsProbabilityMeasure P]
    (R : (n : ℕ) → Measure (Training n)) [∀ n, IsProbabilityMeasure (R n)]
    (size : ℕ → ℕ) (hSize : ∀ n, size n ≠ 0)
    (train : (n : ℕ) → Ω → Training n) (evaluation : (n : ℕ) → Ω → Fin (size n) → X)
    (hJoint : ∀ n, HasLaw (fun ω => (train n ω, evaluation n ω))
      ((R n).prod (Measure.pi (fun _ : Fin (size n) => P))) μ)
    (score : (n : ℕ) → Training n → X → ℝ) (hScore : ∀ n t, MemLp (score n t) 2 P)
    (hMeas : ∀ n, Measurable
      (fun p : Training n × (Fin (size n) → X) => centeredSum P (score n) (size n) p.1 p.2))
    (v : (n : ℕ) → Training n → ℝ) (hv : ∀ n, Measurable (v n))
    (hVar : ∀ n t, Var[score n t; P] ≤ v n t)
    (htendsto : TendstoInMeasure μ (fun n ω => v n (train n ω)) atTop (fun _ => 0)) :
    TendstoInMeasure μ
      (fun n ω => centeredSum P (score n) (size n) (train n ω) (evaluation n ω))
      atTop (fun _ => 0) := by
  apply tendstoInMeasure_centered_of_tail _ _ htendsto
  intro n ε b hε hb
  let joint (ω : Ω) := (train n ω, evaluation n ω)
  let s : Set (Training n × (Fin (size n) → X)) :=
    {p | ε ≤ |centeredSum P (score n) (size n) p.1 p.2|}
  let r : Set (Training n) := {t | b < v n t}
  have hs : MeasurableSet s :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hMeas n))
  have hr : MeasurableSet r := measurableSet_lt measurable_const (hv n)
  have hmap : μ.map joint = (R n).prod (Measure.pi (fun _ : Fin (size n) => P)) :=
    (hJoint n).map_eq
  have htrain : μ.map (train n) = R n := by
    change μ.map (Prod.fst ∘ joint) = _
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hJoint n).aemeasurable,
      hmap, Measure.map_fst_prod, measure_univ, one_smul]
  have hrOriginal : (R n).real r = μ.real {ω | b < v n (train n ω)} := by
    unfold Measure.real
    rw [← htrain, Measure.map_apply_of_aemeasurable (hJoint n).aemeasurable.fst hr]
    rfl
  have hTail := product_centeredSum_tail P (R n) (score n) (size n) (hSize n)
    (hScore n) (hMeas n) (v n) (hv n) (hVar n) ε b hε
  change ((R n).prod (Measure.pi (fun _ : Fin (size n) => P))) s ≤
    (R n) r + ENNReal.ofReal (b / ε ^ 2) at hTail
  have hTailOrig : μ (joint ⁻¹' s) ≤ (R n) r + ENNReal.ofReal (b / ε ^ 2) := by
    rw [← Measure.map_apply_of_aemeasurable (hJoint n).aemeasurable hs, hmap]
    exact hTail
  calc
    _ ≤ ((R n) r + ENNReal.ofReal (b / ε ^ 2)).toReal :=
      ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hTailOrig
    _ ≤ (R n).real r + b / ε ^ 2 := by
      exact ENNReal.toReal_add_le.trans_eq
        (congrArg (fun c => (R n).real r + c) (ENNReal.toReal_ofReal (div_nonneg hb.le (sq_nonneg ε))))
    _ ≤ _ := by
      rw [hrOriginal]
      have hsub : {ω | b < v n (train n ω)} ⊆ {ω | b ≤ |v n (train n ω)|} := by
        intro ω hω
        change b < v n (train n ω) at hω
        change b ≤ |v n (train n ω)|
        exact (le_of_lt hω).trans (le_abs_self _)
      exact add_le_add (measureReal_mono hsub (measure_ne_top μ _)) le_rfl

end Econometrics.Statistics.HeldOut
