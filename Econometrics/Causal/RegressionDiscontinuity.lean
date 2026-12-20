module

public import Econometrics.Identification.IdentifiedSet
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Population sharp regression discontinuity

The observed object specifies the support and the conditional-mean version on
that support. The strict limits ignore the value assigned at the cutoff.
-/

@[expose] public section

open Filter Set Econometrics.Identification
open scoped Topology

namespace Econometrics.Causal.RegressionDiscontinuity

/-- The function off the support is filled with zero by `record`. -/
structure Regression where
  support : Set ℝ
  mean : ℝ → ℝ

namespace Regression

/-- Record a version of a conditional mean on the observed support. -/
noncomputable def record (support : Set ℝ) (mean : ℝ → ℝ) : Regression := by
  classical
  exact ⟨support, support.indicator mean⟩

def lower (r : Regression) (c : ℝ) : Filter ℝ := 𝓝[r.support ∩ Iio c] c

def upper (r : Regression) (c : ℝ) : Filter ℝ := 𝓝[r.support ∩ Ioi c] c

/-- Each strict side of the support accumulates at the cutoff. -/
def TwoSided (r : Regression) (c : ℝ) : Prop := NeBot (r.lower c) ∧ NeBot (r.upper c)

/-- The jump is the right limit minus the left limit of the recorded version. -/
def Jump (r : Regression) (c δ : ℝ) : Prop :=
  ∃ lo hi : ℝ, Tendsto r.mean (r.lower c) (𝓝 lo) ∧
    Tendsto r.mean (r.upper c) (𝓝 hi) ∧ δ = hi - lo

theorem jump_unique {r : Regression} {c δ δ' : ℝ} (hs : r.TwoSided c)
    (h : r.Jump c δ) (h' : r.Jump c δ') : δ = δ' := by
  let _ := hs.1
  let _ := hs.2
  obtain ⟨lo,hi,hlo,hhi,rfl⟩ := h
  obtain ⟨lo',hi',hlo',hhi',rfl⟩ := h'
  rw [tendsto_nhds_unique hlo hlo', tendsto_nhds_unique hhi hhi']

/-- A switching regression inherits the separate continuous limits of its two
potential mean functions. Treatment is assigned on `[c, ∞)`. -/
theorem jump_record_switch (support : Set ℝ) (c : ℝ) (y₀ y₁ : ℝ → ℝ)
    (h₀ : ContinuousAt y₀ c) (h₁ : ContinuousAt y₁ c) :
    (record support (fun x => if c ≤ x then y₁ x else y₀ x)).Jump c (y₁ c - y₀ c) := by
  refine ⟨y₀ c,y₁ c,?_,?_,rfl⟩
  · apply (h₀.tendsto.mono_left (nhdsWithin_le_nhds (s := support ∩ Iio c))).congr'
    filter_upwards [self_mem_nhdsWithin (a := c) (s := support ∩ Iio c)] with x hx
    simp [record,Set.indicator_of_mem hx.1,not_le_of_gt (Set.mem_Iio.mp hx.2)]
  · apply (h₁.tendsto.mono_left (nhdsWithin_le_nhds (s := support ∩ Ioi c))).congr'
    filter_upwards [self_mem_nhdsWithin (a := c) (s := support ∩ Ioi c)] with x hx
    simp [record,Set.indicator_of_mem hx.1,(Set.mem_Ioi.mp hx.2).le]

end Regression

/-- The potential outcome means and the support of the running variable.
Consistency is enforced by the switching rule in `observed`. -/
structure SharpModel where
  support : Set ℝ
  untreatedMean : ℝ → ℝ
  treatedMean : ℝ → ℝ

namespace SharpModel

noncomputable def observed (c : ℝ) (m : SharpModel) : Regression :=
  .record m.support (fun x => if c ≤ x then m.treatedMean x else m.untreatedMean x)

def effect (c : ℝ) (m : SharpModel) : ℝ := m.treatedMean c - m.untreatedMean c

def Admissible (c : ℝ) (m : SharpModel) : Prop :=
  (observed c m).TwoSided c ∧ ContinuousAt m.untreatedMean c ∧ ContinuousAt m.treatedMean c

theorem observed_jump (c : ℝ) (m : SharpModel) (hm : m.Admissible c) :
    (observed c m).Jump c (effect c m) :=
  Regression.jump_record_switch m.support c m.untreatedMean m.treatedMean hm.2.1 hm.2.2

/-- The population sharp effect is constant across admissible models sharing
the observed support and regression. -/
theorem pointIdentified_effect (c : ℝ) (m : SharpModel) (hm : m.Admissible c) :
    PointIdentified (Admissible c) (observed c) (effect c) (observed c m) := by
  refine pointIdentified_of_constant m hm rfl (t := effect c m) ?_
  intro other hother heq
  have h := observed_jump c other hother
  rw [heq] at h
  exact Regression.jump_unique hm.1 h (observed_jump c m hm)

end SharpModel
end Econometrics.Causal.RegressionDiscontinuity
