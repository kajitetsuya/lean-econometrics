module

public import Econometrics.Statistics.Prediction.ExchangeableRanks
public import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! # Split-conformal prediction under independent training -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Econometrics.Statistics.Prediction

variable {Ω T X Y ι : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]

omit [Fintype ι] in
/-- The joint law of fitted scores inherits held-out exchangeability whenever the training
statistic is independent of the entire held-out vector. -/
theorem Exchangeable.fittedScores {μ : Measure Ω} [IsProbabilityMeasure μ]
    {train : Ω → T} {held : Ω → ι → X} (htrain : Measurable train) (hheld : Measurable held)
    (hex : Exchangeable μ held) (hind : IndepFun train held μ)
    {score : T × X → ℝ} (hs : Measurable score) :
    Exchangeable μ (fun ω i => score (train ω, held ω i)) := by
  intro σ
  let P (z : T × (ι → X)) : ι → ℝ := fun i => score (z.1, z.2 i)
  have hP : Measurable P := Measurable.of_eval fun i =>
    hs.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hσ : Measurable (reindex (S := X) σ) := measurable_reindex σ
  have hσheld := hσ.comp hheld
  have hindσ : IndepFun train (reindex σ ∘ held) μ := hind.comp measurable_id hσ
  change μ.map (P ∘ fun ω => (train ω, (reindex σ ∘ held) ω)) =
    μ.map (P ∘ fun ω => (train ω, held ω))
  rw [← Measure.map_map hP (htrain.prodMk hσheld), ← Measure.map_map hP (htrain.prodMk hheld),
    hindσ.map_prod_eq_prod_map_map htrain.aemeasurable hσheld.aemeasurable,
    hind.map_prod_eq_prod_map_map htrain.aemeasurable hheld.aemeasurable, hex σ]

/-- The adjusted one-based rank for desired marginal coverage `c`. -/
noncomputable def adjustedRank (n : ℕ) (c : ℝ) : ℕ := ⌈(n + 1) * c⌉₊

/-- At prediction time only the training statistic, calibration observations and the new
feature are supplied. A candidate response is accepted when its lower rank is below `k`. -/
def responseSet {n : ℕ} (score : T × (X × Y) → ℝ) (train : T)
    (calibration : Fin n → X × Y) (feature : X) (k : ℕ) : Set Y :=
  {y | lowerRank (Fin.lastCases (score (train, (feature, y)))
    fun j => score (train, calibration j)) (Fin.last n) < k}

theorem measurableSet_responseSet {n : ℕ} {score : T × (X × Y) → ℝ} (hs : Measurable score)
    (train : T) (calibration : Fin n → X × Y) (feature : X) (k : ℕ) :
    MeasurableSet (responseSet score train calibration feature k) := by
  have hf : Measurable (fun y : Y => score (train, (feature, y))) :=
    hs.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let W (y : Y) : Fin (n + 1) → ℝ :=
    Fin.lastCases (score (train, (feature, y))) fun j => score (train, calibration j)
  have hv : Measurable W := by
    apply Measurable.of_eval
    intro i
    induction i using Fin.lastCases with
    | last => simpa [W] using hf
    | cast j => simp [W]
  exact measurableSet_lt ((measurable_lowerRank (Fin.last n)).comp hv) measurable_const

omit [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y] in
theorem responseSet_eq_univ {n : ℕ} (score : T × (X × Y) → ℝ) (train : T)
    (calibration : Fin n → X × Y) (feature : X) {k : ℕ} (hk : n < k) :
    responseSet score train calibration feature k = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  exact (lowerRank_lt_card _ _).trans_le (by simpa using hk)

/-- Predictive coverage of the response set obtained by trying candidate labels at the
held-out feature. This probability averages over both training and held-out observations. -/
theorem splitConformal_coverage {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {train : Ω → T} {held : Ω → Fin (n + 1) → X × Y}
    (htrain : Measurable train) (hheld : Measurable held) (hex : Exchangeable μ held)
    (hind : IndepFun train held μ) {score : T × (X × Y) → ℝ} (hs : Measurable score)
    (k : ℕ) (hk : k ≤ n + 1) :
    (k : ℝ) / (n + 1 : ℕ) ≤ μ.real {ω | (held ω (Fin.last n)).2 ∈
      responseSet score (train ω) (fun j => held ω j.castSucc) (held ω (Fin.last n)).1 k} := by
  let S (ω : Ω) (i : Fin (n + 1)) := score (train ω, held ω i)
  have hS : Measurable S := Measurable.of_eval fun i =>
    hs.comp (htrain.prodMk ((measurable_pi_apply i).comp hheld))
  have h := exchangeable_rank_coverage hS (hex.fittedScores htrain hheld hind hs)
    (Fin.last n) k (by simpa using hk)
  have hEvent : {ω | lowerRank (S ω) (Fin.last n) < k} =
      {ω | (held ω (Fin.last n)).2 ∈
        responseSet score (train ω) (fun j => held ω j.castSucc) (held ω (Fin.last n)).1 k} := by
    ext ω
    have hv : Fin.lastCases (S ω (Fin.last n)) (fun j => S ω j.castSucc) = S ω := by
      funext i
      induction i using Fin.lastCases <;> simp
    change lowerRank (S ω) (Fin.last n) < k ↔
      lowerRank (Fin.lastCases (S ω (Fin.last n)) (fun j => S ω j.castSucc)) (Fin.last n) < k
    rw [hv]
  simpa only [Fintype.card_fin, hEvent] using h

theorem splitConformal_adjusted_coverage {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {train : Ω → T} {held : Ω → Fin (n + 1) → X × Y}
    (htrain : Measurable train) (hheld : Measurable held) (hex : Exchangeable μ held)
    (hind : IndepFun train held μ) {score : T × (X × Y) → ℝ} (hs : Measurable score)
    {c : ℝ} (hc : c ≤ 1) :
    c ≤ μ.real {ω | (held ω (Fin.last n)).2 ∈
      responseSet score (train ω) (fun j => held ω j.castSucc) (held ω (Fin.last n)).1
        (adjustedRank n c)} := by
  have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hce : (↑(n + 1) : ℝ) * c ≤ adjustedRank n c := by
    simpa [adjustedRank] using (Nat.le_ceil ((n + 1 : ℝ) * c))
  have hk : adjustedRank n c ≤ n + 1 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (mul_one _)
  have hfrac : c ≤ (adjustedRank n c : ℝ) / (n + 1 : ℕ) :=
    (le_div_iff₀ hpos).2 (by simpa only [mul_comm] using hce)
  exact hfrac.trans (splitConformal_coverage htrain hheld hex hind hs _ hk)

end Econometrics.Statistics.Prediction
