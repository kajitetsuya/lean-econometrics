module

import Econometrics.Inference.ReversalPolicy
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ConditionalExpectation

/-! # Realizing the reversal experiment with independent biased coins

The history before step k contains exactly the previous k draws. At a treatment,
the next arm is the next draw. At a control, the next arm flips the next draw.
-/

open Econometrics.Statistics MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ProbabilityTheory
noncomputable section
namespace Econometrics.Examples.ReversalDesign

abbrev Sample := ℕ → Bool

def coin : Measure Bool := bernoulliMeasure true false (⟨1/3, by norm_num⟩ : Icc (0 : ℝ) 1)
local instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

def law : Measure Sample := Measure.infinitePi (fun _ : ℕ => coin)
local instance : IsProbabilityMeasure law := by unfold law; infer_instance

def bit (b : Bool) : ℝ := if b then 1 else 0
def draw (i : ℕ) (ω : Sample) := bit (ω i)

theorem draw_binary (i : ℕ) (ω : Sample) : draw i ω = 0 ∨ draw i ω = 1 := by
  unfold draw bit
  split <;> simp

theorem draw_meas (i : ℕ) : Measurable (draw i) :=
  (measurable_of_finite bit).comp (measurable_pi_apply i)

theorem draw_independent : iIndepFun draw law :=
  iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ => bit)
    (fun _ => measurable_of_finite _)

theorem draw_mean (k : ℕ) : (∫ ω, draw k ω ∂law) = 1/3 := by
  have hm : law.map (fun ω => ω k) = coin := Measure.infinitePi_map_eval _ k
  have h := integral_map (μ := law) (measurable_pi_apply k).aemeasurable
    (measurable_of_finite bit).aestronglyMeasurable
  rw [hm, coin, integral_bernoulliMeasure] at h
  exact h.symm.trans (by norm_num [bit])

def history : Filtration ℕ (inferInstance : MeasurableSpace Sample) where
  seq k := ⨆ i ∈ Iio k, MeasurableSpace.comap (draw i) inferInstance
  mono' := by
    intro i j hij
    exact iSup₂_le fun k hk => le_iSup₂_of_le k (lt_of_lt_of_le hk hij) le_rfl
  le' k := iSup₂_le fun i _ => (draw_meas i).comap_le

theorem draw_next (k : ℕ) : StronglyMeasurable[history (k+1)] (draw k) := by
  apply (comap_measurable (draw k)).stronglyMeasurable.mono
  exact le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl

theorem fresh (k : ℕ) : law[draw k | history k] =ᵐ[law] fun _ => 1/3 := by
  have hind : Indep (MeasurableSpace.comap (draw k) inferInstance) (history k) law := by
    suffices Indep (⨆ i ∈ ({k} : Set ℕ), MeasurableSpace.comap (draw i) inferInstance)
        (⨆ i ∈ Iio k, MeasurableSpace.comap (draw i) inferInstance) law by
      rw [iSup_singleton] at this
      exact this
    exact indep_iSup_of_disjoint (fun i => (draw_meas i).comap_le) draw_independent (by simp)
  rw [← draw_mean k]
  exact condExp_indep_eq (draw_meas k).comap_le (history.le k)
    (comap_measurable (draw k)).stronglyMeasurable hind

def arm : ℕ → Sample → ℝ
  | 0 => draw 0
  | k+1 => fun ω => (1 - arm k ω) + (2 * arm k ω - 1) * draw (k+1) ω

theorem binary (k : ℕ) (ω : Sample) : arm k ω = 0 ∨ arm k ω = 1 := by
  induction k with
  | zero => exact draw_binary 0 ω
  | succ k ih =>
    rcases ih with he | he <;> rcases draw_binary (k+1) ω with hd | hd <;>
      norm_num [arm, he, hd]

theorem reversal_rule (k : ℕ) (ω : Sample) :
    arm (k+1) ω = if arm k ω = 1 then draw (k+1) ω else 1 - draw (k+1) ω := by
  rcases binary k ω with h | h <;> simp [arm, h] <;> ring

theorem adapted (k : ℕ) : StronglyMeasurable[history (k+1)] (arm k) := by
  induction k with
  | zero => exact draw_next 0
  | succ k ih =>
    have h := ih.mono (history.mono (Nat.le_succ _))
    exact (stronglyMeasurable_const.sub h).add
      (((stronglyMeasurable_const.mul h).sub stronglyMeasurable_const).mul (draw_next (k+1)))

theorem step_law (k : ℕ) :
    law[arm (k+1) | history (k+1)] =ᵐ[law] fun ω => 2/3 - arm k ω / 3 := by
  let f (ω : Sample) := 1 - arm k ω
  let g (ω : Sample) := 2 * arm k ω - 1
  have hf : StronglyMeasurable[history (k+1)] f := stronglyMeasurable_const.sub (adapted k)
  have hg : StronglyMeasurable[history (k+1)] g :=
    (stronglyMeasurable_const.mul (adapted k)).sub stronglyMeasurable_const
  have hi : Integrable f law := by
    refine (integrable_const (1 : ℝ)).mono'
      (hf.mono (history.le _)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rcases binary k ω with h | h <;> norm_num [f,h]
  have hd : Integrable (draw (k+1)) law := by
    refine (integrable_const (1 : ℝ)).mono'
      (draw_meas _).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rcases draw_binary (k+1) ω with h | h <;> norm_num [h]
  have hm : Integrable (g * draw (k+1)) law := by
    refine (integrable_const (1 : ℝ)).mono'
      (((hg.mono (history.le _)).measurable.mul (draw_meas _)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rcases binary k ω with h | h <;> rcases draw_binary (k+1) ω with hd' | hd' <;>
      norm_num [g,h,hd']
  change law[f + g * draw (k+1) | history (k+1)] =ᵐ[law] _
  refine (condExp_add hi hm _).trans ?_
  rw [condExp_of_stronglyMeasurable (history.le _) hf hi]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hg hm hd, fresh (k+1)] with ω h h'
  simp only [Pi.add_apply, h, Pi.mul_apply, h', f, g]
  ring

theorem policy_law (k : ℕ) :
    law[arm k | history k] =ᵐ[law] Reversal.policy arm k := by
  cases k with
  | zero => exact fresh 0
  | succ k => exact step_law k

def experiment := Reversal.design history arm adapted binary policy_law

theorem coverage {α : ℝ} (ha : 0 < α) (ha' : α < 1) :
    Tendsto (fun n => law.real {ω | (2 : ℝ) ∈
      BoundedMartingale.interval experiment.workedScore n α ω})
      atTop (𝓝 (1-α)) :=
  Reversal.reversal_coverage history arm adapted binary policy_law ha ha'

theorem coverage95 :
    Tendsto (fun n => law.real {ω | (2 : ℝ) ∈
      BoundedMartingale.interval experiment.workedScore n (1/20) ω})
      atTop (𝓝 (19/20)) := by
  rw [show (19/20 : ℝ) = 1 - 1/20 by norm_num]
  exact coverage (by norm_num) (by norm_num)

#print axioms reversal_rule
#print axioms adapted
#print axioms fresh
#print axioms policy_law
#print axioms coverage95

end Econometrics.Examples.ReversalDesign
