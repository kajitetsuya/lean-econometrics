module

public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! # Directional derivative of a finite value function
Local derivation for perturbations through positive scales, with
convergent directions. At a tie the derivative maximizes only over
the active indices. A maximizing direction can switch as the direction varies.
-/

@[expose] public section
open Filter
open scoped Topology

namespace Econometrics.Estimation

variable {I : Type*} [Fintype I] [Nonempty I]

/-- A finite profile value. -/
noncomputable def finiteMaximum (x : I → ℝ) := Finset.univ.sup' Finset.univ_nonempty x

/-- Sequential Hadamard directional limit, local. One maximizing
index for the directional value works for all perturbing sequences.
The derivative at a unique maximizer is evaluation at that index. -/
theorem finiteMaximum_directional (x d : I → ℝ) :
    ∃ j, x j = finiteMaximum x ∧ (∀ i, x i = finiteMaximum x → d i ≤ d j) ∧
    ∀ (r : ℕ → ℝ) (v : ℕ → I → ℝ), (∀ᶠ n in atTop, 0 < r n) →
      Tendsto r atTop (𝓝 0) → (∀ i, Tendsto (fun n => v n i) atTop (𝓝 (d i))) →
      Tendsto (fun n => (finiteMaximum (fun i => x i + r n * v n i) - finiteMaximum x) / r n)
        atTop (𝓝 (d j)) := by
  classical
  let s := Finset.univ.filter (fun i => x i = finiteMaximum x)
  obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk,he.symm⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s d hs
  have hX : x j = finiteMaximum x := (Finset.mem_filter.mp hj).2
  have hD (i : I) (h : x i = finiteMaximum x) : d i ≤ d j :=
    hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  refine ⟨j,hX,hD,?_⟩
  intro r v hpos hr hv
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    filter_upwards [hpos,(hv j).eventually (lt_mem_nhds hb)] with n hn ht
    have hl : x j + r n * v n j ≤ finiteMaximum (fun i => x i + r n * v n i) :=
      Finset.le_sup' (fun i => x i + r n * v n i) (Finset.mem_univ j)
    rw [hX] at hl
    exact (lt_div_iff₀ hn).mpr (by linarith [mul_lt_mul_of_pos_left ht hn])
  · intro b hb
    have upper (i : I) : ∀ᶠ n in atTop,
        x i + r n * v n i < finiteMaximum x + r n * b := by
      have hle : x i ≤ finiteMaximum x := Finset.le_sup' x (Finset.mem_univ i)
      rcases hle.eq_or_lt with heq | hlt
      · filter_upwards [hpos,(hv i).eventually (gt_mem_nhds ((hD i heq).trans_lt hb))]
          with n hn hv'
        rw [heq]
        exact add_lt_add_right (mul_lt_mul_of_pos_left hv' hn) _
      · have hleft := (hr.mul (hv i)).const_add (x i)
        have hright := (hr.mul_const b).const_add (finiteMaximum x)
        rw [zero_mul,add_zero] at hleft hright
        exact hleft.eventually_lt hright hlt
    filter_upwards [hpos,eventually_all.mpr upper] with n hn hu
    have hlt : finiteMaximum (fun i => x i + r n * v n i) < finiteMaximum x + r n * b :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr (fun i _ => hu i)
    exact (div_lt_iff₀ hn).mpr (by linarith)

end Econometrics.Estimation
