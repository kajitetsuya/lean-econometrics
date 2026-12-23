module

import Econometrics.Identification.SharpBounds
import Econometrics.Identification.Composition

/-! # Rescaling on feasible and impossible fibers -/

open Set Econometrics.Identification
namespace Econometrics.Examples.Normalization

theorem impossible (t d : ℝ → ℝ) :
    identifiedSet (fun _ : ℝ => False) id (fun x => t x / d x) 0 =
      (fun x : ℝ => x / 2) '' identifiedSet (fun _ : ℝ => False) id t 0 :=
  identifiedSet_div_of_constant fun _ h _ => h.elim

/-- The denominator varies across observations but is fixed at a given observation. -/
theorem missing_sup (p : ℝ) (hp : 0 < p) :
    identifiedSet (fun m : ℝ × ℝ => m.2 ∈ Ico 0 m.1) Prod.fst
      (fun m => m.2 / m.1) p = Ico 0 1 := by
  rw [identifiedSet_div_of_constant (d := Prod.fst) (t := Prod.snd) (c := p)
    (fun _ _ h => h)]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨q, y⟩, hy, he, rfl⟩ := mem_identifiedSet.mp hx
    change q = p at he
    subst q
    exact ⟨div_nonneg hy.1 hp.le, (div_lt_one hp).mpr hy.2⟩
  · rintro x ⟨hx, hx'⟩
    refine ⟨x*p, mem_identifiedSet.mpr ⟨(p, x*p), ?_, rfl, rfl⟩, mul_div_cancel_right₀ _ hp.ne'⟩
    exact ⟨mul_nonneg hx hp.le, by simpa using mul_lt_mul_of_pos_right hx' hp⟩

#print axioms missing_sup
#print axioms impossible
#print axioms eq_Ico_of_unattained_sup
#print axioms eq_Ioc_of_unattained_inf
#print axioms eq_Ioo_of_unattained
#print axioms identifiedSet_eq_image_of_factor
end Econometrics.Examples.Normalization
