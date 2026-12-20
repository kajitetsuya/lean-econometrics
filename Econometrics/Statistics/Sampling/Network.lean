module

public import Econometrics.Statistics.Sampling.ProbabilityLimits
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Exchangeable dyads and sampled motifs -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ProbabilityTheory Topology

namespace Econometrics.Statistics.Network

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The undirected dyads are unordered two-element subsets of the vertex set. -/
def dyads : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 2

omit [DecidableEq V] in
theorem card_dyads : (dyads (V := V)).card = (Fintype.card V).choose 2 := by
  simp [dyads, Finset.card_powersetCard]

theorem card_disjoint_dyads {e : Finset V} (he : e ∈ dyads (V := V)) :
    ((dyads (V := V)).filter (Disjoint e)).card = (Fintype.card V - 2).choose 2 := by
  have hc := (Finset.mem_powersetCard.mp he).2
  rw [show (dyads (V := V)).filter (Disjoint e) =
      ((Finset.univ : Finset V) \ e).powersetCard 2 by
    ext f
    simp only [dyads, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    have : f ⊆ Finset.univ \ e ↔ Disjoint e f := by
      simp [Finset.disjoint_left, Finset.subset_iff]
      tauto
    rw [this, and_comm]]
  simp [Finset.card_powersetCard, Finset.card_sdiff_of_subset, hc]

/-- Among two-element dyads, overlap of size two is equivalent to equality. -/
theorem inter_card_eq_two_iff {e f : Finset V}
    (he : e ∈ dyads (V := V)) (hf : f ∈ dyads (V := V)) :
    (e ∩ f).card = 2 ↔ e = f := by
  have hce := (Finset.mem_powersetCard.mp he).2
  have hcf := (Finset.mem_powersetCard.mp hf).2
  constructor
  · intro hh
    exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))
  · rintro rfl
    simpa using hce

private theorem nonDisjoint_dyads {e : Finset V} (he : e ∈ dyads (V := V)) :
    (dyads (V := V)).filter (fun f => ¬ Disjoint e f) =
      insert e ((dyads (V := V)).filter (fun f => (e ∩ f).card = 1)) := by
  have hc := (Finset.mem_powersetCard.mp he).2
  ext f
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hf, hnd⟩
    have hle : (e ∩ f).card ≤ 2 := hc ▸ Finset.card_le_card Finset.inter_subset_left
    have hnz : (e ∩ f).card ≠ 0 := by
      simpa [Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty] using hnd
    by_cases h2 : (e ∩ f).card = 2
    · exact Or.inl ((inter_card_eq_two_iff he hf).mp h2).symm
    · exact Or.inr ⟨hf, by omega⟩
  · rintro (rfl | ⟨hf,h1⟩)
    · exact ⟨he, by simp [← Finset.card_eq_zero, hc]⟩
    · exact ⟨hf, fun hd => by simp [Finset.disjoint_iff_inter_eq_empty.mp hd] at h1⟩

/-- For a given dyad on n + 2 vertices there are 2n other dyads sharing exactly one vertex. -/
theorem card_shared_dyads {n : ℕ} (hn : Fintype.card V = n + 2)
    {e : Finset V} (he : e ∈ dyads (V := V)) :
    ((dyads (V := V)).filter (fun f => (e ∩ f).card = 1)).card = 2 * n := by
  classical
  have hc := (Finset.mem_powersetCard.mp he).2
  have htot := Finset.card_filter_add_card_filter_not (s := dyads (V := V)) (p := Disjoint e)
  rw [nonDisjoint_dyads he, Finset.card_insert_of_notMem (by simp [hc]),
    card_disjoint_dyads he, card_dyads, hn, Nat.add_sub_cancel] at htot
  have hChoose : (n + 1 + 1).choose 2 = n.choose 2 + (2 * n + 1) := by
    calc
      (n + 1 + 1).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 :=
        Nat.choose_succ_succ (n + 1) 1
      _ = (n + 1) + (n + n.choose 2) := by
        rw [Nat.choose_one_right, Nat.choose_succ_succ n 1, Nat.choose_one_right]
      _ = _ := by omega
  change n.choose 2 + _ = (n + 1 + 1).choose 2 at htot
  rw [hChoose] at htot
  omega

/-- Counts for the three overlap classes of ordered pairs of undirected dyads. The
outer index is the first dyad and the filtered inner index is the second dyad. -/
theorem ordered_dyadPair_counts {n : ℕ} (hn : Fintype.card V = n + 2) :
    ((∑ e ∈ dyads (V := V), ((dyads (V := V)).filter (fun f => f = e)).card) =
      (n + 2).choose 2) ∧
    ((∑ e ∈ dyads (V := V), ((dyads (V := V)).filter (fun f => (e ∩ f).card = 1)).card) =
      (n + 2).choose 2 * (2 * n)) ∧
    ((∑ e ∈ dyads (V := V), ((dyads (V := V)).filter (Disjoint e)).card) =
      (n + 2).choose 2 * n.choose 2) := by
  have heq (e : Finset V) (he : e ∈ dyads) :
      ((dyads (V := V)).filter (fun f => f = e)).card = 1 := by
    rw [show ((dyads (V := V)).filter (fun f => f = e)) = {e} by ext f; simp +contextual [he]]
    simp
  exact ⟨by rw [Finset.sum_const_nat heq, mul_one, card_dyads, hn],
    by rw [Finset.sum_const_nat (fun _ he => card_shared_dyads hn he), card_dyads, hn],
    by
      rw [Finset.sum_const_nat (fun _ he => card_disjoint_dyads he), card_dyads, hn, Nat.add_sub_cancel]⟩

section Variance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The equally weighted mean over undirected dyads. -/
noncomputable def dyadMean (Y : Finset V → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ e ∈ dyads (V := V), Y e ω) / (dyads (V := V)).card

/-- Exchangeability gives one covariance for the shared-node class and one variance for the
diagonal class. Dissociation supplies zero covariance for the disjoint class. The statement
exposes exactly these second-moment consequences. -/
theorem variance_dyadMean {n : ℕ} (hn : Fintype.card V = n + 2)
    (Y : Finset V → Ω → ℝ) (hLp : ∀ e ∈ dyads, MemLp (Y e) 2 μ)
    (diagonal shared : ℝ)
    (hDiag : ∀ e ∈ dyads, Var[Y e; μ] = diagonal)
    (hShared : ∀ e ∈ dyads, ∀ f ∈ dyads, (e ∩ f).card = 1 → cov[Y e, Y f; μ] = shared)
    (hDisj : ∀ e ∈ dyads, ∀ f ∈ dyads, Disjoint e f → cov[Y e, Y f; μ] = 0) :
    Var[dyadMean Y; μ] = (diagonal + (2 * n : ℕ) * shared) / (n + 2).choose 2 := by
  classical
  have hsum (e : Finset V) (he : e ∈ dyads) :
      (∑ f ∈ dyads, cov[Y e, Y f; μ]) = diagonal + (2 * n : ℕ) * shared := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (Disjoint e), nonDisjoint_dyads he]
    have hd : (∑ f ∈ (dyads (V := V)).filter (Disjoint e), cov[Y e, Y f; μ]) = 0 :=
      Finset.sum_eq_zero fun f hf => hDisj e he f (Finset.mem_filter.mp hf).1
        (Finset.mem_filter.mp hf).2
    rw [hd, zero_add, Finset.sum_insert (by simp [(Finset.mem_powersetCard.mp he).2]),
      covariance_self (hLp e he).aemeasurable, hDiag e he]
    congr 1
    calc
      _ = ∑ _ ∈ (dyads (V := V)).filter (fun f => (e ∩ f).card = 1), shared :=
        Finset.sum_congr rfl fun f hf => hShared e he f (Finset.mem_filter.mp hf).1
          (Finset.mem_filter.mp hf).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_shared_dyads hn he]
  have hcard : (dyads (V := V)).card ≠ 0 := by
    rw [card_dyads, hn]
    exact Nat.ne_of_gt (Nat.choose_pos (by omega))
  unfold dyadMean
  simp_rw [div_eq_inv_mul]
  rw [variance_const_mul, variance_fun_sum' hLp]
  simp_rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul]
  rw [← hn, ← card_dyads (V := V)]
  field_simp [show ((dyads (V := V)).card : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hcard]

/-- Identically distributed dyad pairs have the same covariance. This converts the
observable pair-law formulation of exchangeability into the overlap moments. -/
theorem covariance_eq_of_pair_identDistrib {A B C D : Ω → ℝ}
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (hC : MemLp C 2 μ) (hD : MemLp D 2 μ)
    (hd : IdentDistrib (fun ω => (A ω, B ω)) (fun ω => (C ω, D ω)) μ μ) :
    cov[A, B; μ] = cov[C, D; μ] := by
  rw [covariance_eq_sub hA hB, covariance_eq_sub hC hD]
  have hAC : (∫ ω, A ω ∂μ) = ∫ ω, C ω ∂μ := (hd.comp measurable_fst).integral_eq
  have hBD : (∫ ω, B ω ∂μ) = ∫ ω, D ω ∂μ := (hd.comp measurable_snd).integral_eq
  have hABCD : (∫ ω, (A * B) ω ∂μ) = ∫ ω, (C * D) ω ∂μ :=
    (hd.comp (u := fun z : ℝ × ℝ => z.1 * z.2) (by fun_prop)).integral_eq
  rw [hAC, hBD, hABCD]

/-- An equal one-dyad law, a common joint law for the shared-node class, and independence
for disjoint dyads imply the exact variance formula. The two references may come from
different pairs in the observed network. -/
theorem variance_dyadMean_of_pair_laws {n : ℕ} (hn : Fintype.card V = n + 2)
    (Y : Finset V → Ω → ℝ) (hLp : ∀ e ∈ dyads, MemLp (Y e) 2 μ)
    (a b c : Finset V) (hb : b ∈ dyads) (hc : c ∈ dyads)
    (hOne : ∀ e ∈ dyads, IdentDistrib (Y e) (Y a) μ μ)
    (hShared : ∀ e ∈ dyads, ∀ f ∈ dyads, (e ∩ f).card = 1 →
      IdentDistrib (fun ω => (Y e ω, Y f ω)) (fun ω => (Y b ω, Y c ω)) μ μ)
    (hDisj : ∀ e ∈ dyads, ∀ f ∈ dyads, Disjoint e f → IndepFun (Y e) (Y f) μ) :
    Var[dyadMean Y; μ] = (Var[Y a; μ] + (2 * n : ℕ) * cov[Y b, Y c; μ]) / (n + 2).choose 2 :=
  variance_dyadMean hn Y hLp _ _
    (fun e he => (hOne e he).variance_eq)
    (fun e he f hf hov => covariance_eq_of_pair_identDistrib (hLp e he) (hLp f hf) (hLp b hb) (hLp c hc)
      (hShared e he f hf hov))
    (fun e he f hf hdf => (hDisj e he f hf hdf).covariance_eq_zero (hLp e he) (hLp f hf))

/-- Each dyad contains one disturbance from each endpoint and its own edge disturbance.
The index sum keeps node and edge draws distinct even if a graph is sparse. -/
def additiveDyad (Z : (V ⊕ Finset V) → Ω → ℝ) (e : Finset V) (ω : Ω) : ℝ :=
  (∑ i ∈ e, Z (.inl i) ω) + Z (.inr e) ω

omit [Fintype V] [DecidableEq V] [IsProbabilityMeasure μ] in
theorem memLp_additiveDyad (Z : (V ⊕ Finset V) → Ω → ℝ)
    (hLp : ∀ p, MemLp (Z p) 2 μ) (e : Finset V) : MemLp (additiveDyad Z e) 2 μ :=
  (memLp_finsetSum e fun i _ => hLp (.inl i)).add (hLp (.inr e))

omit [Fintype V] in
/-- Covariance of the two additive dyads comes from their shared endpoints and their
common edge disturbance when the dyads coincide. -/
theorem covariance_additiveDyad (Z : (V ⊕ Finset V) → Ω → ℝ)
    (hi : iIndepFun Z μ) (hLp : ∀ p, MemLp (Z p) 2 μ) (nodeVar edgeVar : ℝ)
    (hNode : ∀ i, Var[Z (.inl i); μ] = nodeVar)
    (hEdge : ∀ e, Var[Z (.inr e); μ] = edgeVar) (e f : Finset V) :
    cov[additiveDyad Z e, additiveDyad Z f; μ] =
      (e ∩ f).card * nodeVar + if e = f then edgeVar else 0 := by
  classical
  let N (a : Finset V) (ω : Ω) := ∑ i ∈ a, Z (.inl i) ω
  let E (a : Finset V) := Z (.inr a)
  have hN (a : Finset V) : MemLp (N a) 2 μ := memLp_finsetSum a fun i _ => hLp (.inl i)
  have hE (a : Finset V) : MemLp (E a) 2 μ := hLp (.inr a)
  have hzero {i j : V ⊕ Finset V} (h : i ≠ j) : cov[Z i, Z j; μ] = 0 :=
    (hi.indepFun h).covariance_eq_zero (hLp i) (hLp j)
  have hNE (a b : Finset V) : cov[N a, E b; μ] = 0 := by
    unfold N
    rw [covariance_fun_sum_left' (fun i _ => hLp (.inl i)) (hE b)]
    exact Finset.sum_eq_zero fun i _ => hzero (by simp)
  have hNN : cov[N e, N f; μ] = (e ∩ f).card * nodeVar := by
    unfold N
    rw [covariance_fun_sum_fun_sum' (fun i _ => hLp (.inl i)) (fun i _ => hLp (.inl i))]
    have hrow (i : V) : (∑ j ∈ f, cov[Z (.inl i), Z (.inl j); μ]) =
        if i ∈ f then nodeVar else 0 := by
      by_cases hi : i ∈ f
      · rw [ite_eq_left hi, Finset.sum_eq_single i]
        · rw [covariance_self (hLp (.inl i)).aemeasurable, hNode]
        · intro j _ hj
          exact hzero (fun h => hj (Sum.inl.inj h).symm)
        · exact fun hni => (hni hi).elim
      · rw [ite_eq_right hi]
        exact Finset.sum_eq_zero fun j hj => hzero (fun h => hi ((Sum.inl.inj h).symm ▸ hj))
    simp_rw [hrow, ← Finset.sum_filter]
    rw [show e.filter (· ∈ f) = e ∩ f by ext i; simp, Finset.sum_const, nsmul_eq_mul]
  have hEE : cov[E e, E f; μ] = if e = f then edgeVar else 0 := by
    by_cases he : e = f
    · subst f
      rw [ite_eq_left rfl, covariance_self (hE e).aemeasurable]
      exact hEdge e
    · rw [ite_eq_right he]
      exact hzero (fun h => he (Sum.inr.inj h))
  change cov[N e + E e, N f + E f; μ] = _
  rw [covariance_add_left (hN e) (hE e) ((hN f).add (hE f)),
    covariance_add_right (hN e) (hN f) (hE f),
    covariance_add_right (hE e) (hN f) (hE f), hNN, hNE, covariance_comm (E e) (N f),
    hNE, hEE, add_zero, zero_add]

theorem variance_additiveDyadMean {n : ℕ} (hn : Fintype.card V = n + 2)
    (Z : (V ⊕ Finset V) → Ω → ℝ)
    (hi : iIndepFun Z μ) (hLp : ∀ p, MemLp (Z p) 2 μ) (nodeVar edgeVar : ℝ)
    (hNode : ∀ i, Var[Z (.inl i); μ] = nodeVar)
    (hEdge : ∀ e, Var[Z (.inr e); μ] = edgeVar) :
    Var[dyadMean (additiveDyad Z); μ] =
      (2 * nodeVar + edgeVar + (2 * n : ℕ) * nodeVar) / (n + 2).choose 2 := by
  apply variance_dyadMean hn _ (fun e _ => memLp_additiveDyad Z hLp e)
  · intro e he
    rw [← covariance_self (memLp_additiveDyad Z hLp e).aemeasurable,
      covariance_additiveDyad Z hi hLp nodeVar edgeVar hNode hEdge,
      Finset.inter_self, (Finset.mem_powersetCard.mp he).2]
    simp
  · intro e he f hf h1
    have hne : e ≠ f := by
      intro h
      subst f
      simp [(Finset.mem_powersetCard.mp he).2] at h1
    rw [covariance_additiveDyad Z hi hLp nodeVar edgeVar hNode hEdge, h1]
    simp [hne]
  · intro e he f hf hd
    have hne : e ≠ f := by
      intro h
      subst f
      simp [← Finset.card_eq_zero, (Finset.mem_powersetCard.mp he).2] at hd
    rw [covariance_additiveDyad Z hi hLp nodeVar edgeVar hNode hEdge,
      Finset.disjoint_iff_inter_eq_empty.mp hd]
    simp [hne]

private theorem choose_two_cast (n : ℕ) :
    ((n + 2).choose 2 : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 := by
  have hn := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2
  rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.descFactorial_zero,
    Nat.mul_one] at hn
  change (n + 2) * (n + 1) = 2 * (n + 2).choose 2 at hn
  have hh := congrArg (fun a : ℕ => (a : ℝ)) hn
  push_cast at hh
  linarith

omit [MeasurableSpace Ω] in
/-- The exact node contribution is the node mean times two. The edge term is one
average of edge-specific effects. -/
theorem dyadMean_additiveDyad {n : ℕ} (hn : Fintype.card V = n + 2)
    (Z : (V ⊕ Finset V) → Ω → ℝ) (ω : Ω) :
    dyadMean (additiveDyad Z) ω =
      (2 / (n + 2 : ℝ)) * (∑ i, Z (.inl i) ω) + dyadMean (fun e => Z (.inr e)) ω := by
  classical
  have hcount (i : V) : ((dyads (V := V)).filter (fun e => i ∈ e)).card = n + 1 := by
    have h := Finset.card_filter_powersetCard_subset ({i} : Finset V) Finset.univ 2
      (Finset.subset_univ _) (by simp)
    simpa [dyads, hn] using h
  have hsum : (∑ e ∈ dyads (V := V), ∑ i ∈ e, Z (.inl i) ω) =
      (n + 1 : ℝ) * ∑ i, Z (.inl i) ω := by
    simp_rw [show ∀ e : Finset V, (∑ i ∈ e, Z (.inl i) ω) =
        ∑ i : V, if i ∈ e then Z (.inl i) ω else 0 from fun e =>
      by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount, Nat.cast_add, Nat.cast_one]
    simp
  unfold dyadMean additiveDyad
  rw [Finset.sum_add_distrib, hsum, add_div, card_dyads, hn, choose_two_cast]
  field_simp

/-- The node and edge contributions to the finite-sample variance have denominators
equal to the vertex and dyad counts, respectively. -/
theorem variance_additiveDyadMean_split {n : ℕ} (hn : Fintype.card V = n + 2)
    (Z : (V ⊕ Finset V) → Ω → ℝ)
    (hi : iIndepFun Z μ) (hLp : ∀ p, MemLp (Z p) 2 μ) (nodeVar edgeVar : ℝ)
    (hNode : ∀ i, Var[Z (.inl i); μ] = nodeVar)
    (hEdge : ∀ e, Var[Z (.inr e); μ] = edgeVar) :
    Var[dyadMean (additiveDyad Z); μ] = 4 * nodeVar / (n + 2 : ℝ) + edgeVar / (n + 2).choose 2 := by
  rw [variance_additiveDyadMean hn Z hi hLp nodeVar edgeVar hNode hEdge, choose_two_cast]
  push_cast
  field_simp
  ring

end Variance

omit [DecidableEq V] in
private theorem memLp_dyadMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : Finset V → Ω → ℝ) (hY : ∀ e ∈ dyads, MemLp (Y e) 2 μ) :
    MemLp (dyadMean Y) 2 μ := by
  have h : MemLp (fun ω => ∑ e ∈ dyads, Y e ω) 2 μ := memLp_finsetSum _ hY
  unfold dyadMean
  simpa only [div_eq_inv_mul] using h.const_mul ((dyads (V := V)).card : ℝ)⁻¹

section Limit

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']

/-- Independent centered edge effects of uniformly bounded second moment are negligible at
the node square-root rate. The vertex count is n + 2. -/
theorem edgeMean_tendstoInMeasure
    (E : (n : ℕ) → Finset (Fin (n + 2)) → Ω → ℝ)
    (hInd : ∀ n, iIndepFun (E n) μ) (hLp : ∀ n e, MemLp (E n e) 2 μ)
    (hMean : ∀ n e, (∫ ω, E n e ω ∂μ) = 0)
    (M : ℝ) (hM : ∀ n e, Var[E n e; μ] ≤ M) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) + 2) * dyadMean (E n) ω)
      atTop (fun _ => 0) := by
  have hMean0 (n : ℕ) : (∫ ω, dyadMean (E n) ω ∂μ) = 0 := by
    unfold dyadMean
    rw [integral_div, integral_finsetSum _ (fun e _ => (hLp n e).integrable (by norm_num))]
    simp [hMean]
  have hMem (n : ℕ) : MemLp (dyadMean (E n)) 2 μ := memLp_dyadMean (E n) (fun e _ => hLp n e)
  apply tendstoInMeasure_of_integral_square
  · exact fun n => ((hMem n).const_mul _).integrable_sq
  · have hlim : Tendsto (fun n : ℕ => (2 * M) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have hh := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop)).const_mul (2 * M)
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    intro n
    have hVs : Var[dyadMean (E n); μ] ≤ M / ((n + 2).choose 2 : ℝ) := by
      let d := dyads (V := Fin (n + 2))
      let a : ℝ := (d.card : ℝ)⁻¹
      have hNum : Var[fun ω => ∑ e ∈ d, E n e ω; μ] ≤ d.card * M := by
        rw [variance_fun_sum' fun e _ => hLp n e]
        have heq (e : Finset (Fin (n + 2))) (he : e ∈ d) :
            (∑ f ∈ d, cov[E n e, E n f; μ]) = Var[E n e; μ] := by
          rw [Finset.sum_eq_single e, covariance_self (hLp n e).aemeasurable]
          · exact fun f _ h => ((hInd n).indepFun h.symm).covariance_eq_zero (hLp n e) (hLp n f)
          · exact fun h => (h he).elim
        calc
          _ = ∑ e ∈ d, Var[E n e; μ] := Finset.sum_congr rfl heq
          _ ≤ ∑ _ ∈ d, M := Finset.sum_le_sum fun e _ => hM n e
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      unfold dyadMean
      simp_rw [div_eq_inv_mul]
      rw [variance_const_mul]
      change a ^ 2 * Var[fun ω => ∑ e ∈ d, E n e ω; μ] ≤ _
      apply (mul_le_mul_of_nonneg_left hNum (sq_nonneg a)).trans
      have hd : (d.card : ℝ) = ((n + 2).choose 2 : ℝ) := by
        simp [d, card_dyads]
      have hpos : (0 : ℝ) < (d.card : ℝ) := by rw [hd, choose_two_cast]; positivity
      dsimp [a]
      rw [← hd]
      field_simp
      exact le_rfl
    have hEq : (∫ ω, dyadMean (E n) ω ^ 2 ∂μ) = Var[dyadMean (E n); μ] := by
      rw [variance_eq_integral (hMem n).aemeasurable, hMean0]
      simp only [sub_zero]
    simp_rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 2), integral_const_mul, hEq]
    apply (mul_le_mul_of_nonneg_left hVs (by positivity)).trans
    rw [choose_two_cast]
    field_simp
    exact le_rfl

/-- The Gaussian limit at the vertex square-root rate has variance four times the variance
of a node effect. The independent centered edge terms only need a uniform second moment. -/
theorem additiveDyadMean_tendstoInDistribution
    (N : ℕ → Ω → ℝ) (hind : iIndepFun N μ) (hIdent : ∀ n, IdentDistrib (N n) (N 0) μ μ)
    (hN : MemLp (N 0) 2 μ) (hN0 : (∫ ω, N 0 ω ∂μ) = 0)
    (E : (n : ℕ) → Finset (Fin (n + 2)) → Ω → ℝ)
    (hInd : ∀ n, iIndepFun (E n) μ) (hLp : ∀ n e, MemLp (E n e) 2 μ)
    (hMean : ∀ n e, (∫ ω, E n e ω ∂μ) = 0)
    (M : ℝ) (hM : ∀ n e, Var[E n e; μ] ≤ M)
    (Z : Ω' → ℝ) (hZ : HasLaw Z (gaussianReal 0 (Var[N 0; μ]).toNNReal) μ') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) + 2) *
      dyadMean (additiveDyad (Sum.elim (fun i : Fin (n + 2) => N i.val) (E n))) ω)
      atTop (fun ω => 2 * Z ω) (fun _ => μ) μ' := by
  have H := tendstoInDistribution_inv_sqrt_mul_sum_sub hZ hN hind hIdent
  simp only [hN0, mul_zero, sub_zero] at H
  have Hshift : TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt ((n + 2 : ℕ) : ℝ))⁻¹ * ∑ j ∈ Finset.range (n + 2), N j ω)
      atTop Z (fun _ => μ) μ' :=
    ⟨fun n => H.forall_aemeasurable (n + 2), H.aemeasurable_limit,
      H.tendsto.comp (tendsto_add_atTop_nat 2)⟩
  have H' : TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt ((n : ℝ) + 2))⁻¹ * ∑ j ∈ Finset.range (n + 2), N j ω)
      atTop Z (fun _ => μ) μ' :=
    Hshift.congr (fun n => Eventually.of_forall fun _ => by push_cast; rfl) EventuallyEq.rfl
  have HD := H'.continuous_comp (g := fun z : ℝ => 2 * z) (by fun_prop)
  have HE := edgeMean_tendstoInMeasure E hInd hLp hMean M hM
  have hEm (n : ℕ) : AEMeasurable (fun ω => Real.sqrt (n + 2 : ℝ) * dyadMean (E n) ω) μ :=
    ((memLp_dyadMean (E n) (fun e _ => hLp n e)).const_mul _).aemeasurable
  have HF := HD.add_of_tendstoInMeasure_const HE hEm
  refine HF.congr (fun n => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => add_zero _)
  change _ = Real.sqrt ((n : ℝ) + 2) *
    dyadMean (additiveDyad (Sum.elim (fun i : Fin (n + 2) => N i.val) (E n))) ω
  rw [dyadMean_additiveDyad (n := n) (by simp)]
  simp only [Pi.add_apply, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (fun j => N j ω)]
  have hS : Real.sqrt ((n : ℝ) + 2) ≠ 0 := by positivity
  have hEq := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 2 by positivity)
  conv_rhs => rw [← hEq]
  field_simp
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring

end Limit

section Motifs

variable {Ω G L : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace L]

/-- An observed network and its map from graphs to labeled induced subgraphs. A permutation
acts before taking the labeled observation. -/
structure MotifExperiment (k : ℕ) (V : Type*) (Ω G L : Type*)
    [MeasurableSpace G] [MeasurableSpace L] where
  graph : Ω → G
  relabel : Equiv.Perm V → G → G
  observe : (Fin k ↪ V) → G → L
  observe_measurable : ∀ e, Measurable (observe e)
  relabel_measurable : ∀ σ, Measurable (relabel σ)
  observe_relabel : ∀ σ e g, observe e (relabel σ g) = observe (e.trans σ.toEmbedding) g

variable {k : ℕ} {μ : Measure Ω}

namespace MotifExperiment

omit [Fintype V] [DecidableEq V] in
theorem observationLaw_eq (M : MotifExperiment k V Ω G L)
    (hG : Measurable M.graph)
    (hex : ∀ σ, μ.map (M.relabel σ ∘ M.graph) = μ.map M.graph)
    (e f : Fin k ↪ V) :
    μ.map (M.observe e ∘ M.graph) = μ.map (M.observe f ∘ M.graph) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e f e.injective f.injective
  have h : e.trans σ.toEmbedding = f := Function.Embedding.ext hσ
  rw [← Measure.map_map (M.observe_measurable e) hG, ← hex σ,
    Measure.map_map (M.observe_measurable e) ((M.relabel_measurable σ).comp hG)]
  congr 1
  ext ω
  exact (M.observe_relabel σ e (M.graph ω)).trans (by rw [h]; rfl)

/-- An arbitrary real criterion on the induced observation, such as an indicator that
certain edges occur, is averaged over injective labeled tuples. -/
noncomputable def count (M : MotifExperiment k V Ω G L) (hit : L → ℝ) (ω : Ω) : ℝ :=
  (∑ e : Fin k ↪ V, hit (M.observe e (M.graph ω))) / Fintype.card (Fin k ↪ V)

omit [DecidableEq V] in
/-- The expected fraction of tuples hitting the criterion is its probability under the
labeled observation law when the criterion is an indicator. -/
theorem integral_count (M : MotifExperiment k V Ω G L) (hG : Measurable M.graph)
    (hex : ∀ σ, μ.map (M.relabel σ ∘ M.graph) = μ.map M.graph) (e : Fin k ↪ V)
    (hit : L → ℝ) (hh : Integrable hit (μ.map (M.observe e ∘ M.graph))) :
    (∫ ω, M.count hit ω ∂μ) = ∫ l, hit l ∂(μ.map (M.observe e ∘ M.graph)) := by
  classical
  let : Nonempty (Fin k ↪ V) := ⟨e⟩
  have hMP (f : Fin k ↪ V) :
      MeasurePreserving (M.observe f ∘ M.graph) μ (μ.map (M.observe e ∘ M.graph)) :=
    ⟨(M.observe_measurable f).comp hG, M.observationLaw_eq hG hex f e⟩
  unfold count
  rw [integral_div, integral_finsetSum]
  · simp_rw [show ∀ f : Fin k ↪ V, (∫ ω, hit (M.observe f (M.graph ω)) ∂μ) =
        ∫ l, hit l ∂(μ.map (M.observe e ∘ M.graph)) from fun f =>
          by
          exact ((hMP f).map_eq ▸
            integral_map (hMP f).measurable.aemeasurable
              (show AEStronglyMeasurable hit (μ.map (M.observe f ∘ M.graph)) by
                rw [(hMP f).map_eq]; exact hh.aestronglyMeasurable)).symm,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · exact fun f _ => (hMP f).integrable_comp_of_integrable hh

end MotifExperiment
end Motifs

end Econometrics.Statistics.Network











