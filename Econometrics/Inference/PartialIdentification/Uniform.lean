module

public import Econometrics.Inference.PartialIdentification.Experiments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Uniform inference for interval bounds

Refine any adverse sequence to an ultrafilter. Along it each nonnegative
scaled distance converges or escapes to infinity. In the finite case the
width error vanishes, so overlap of the rejection tails is negligible.
In the other case only one rejection tail can matter. The filter on
sampled rows is internal to this proof.
-/
open MeasureTheory Filter Set
open scoped Topology

namespace Econometrics.Statistics
noncomputable section

namespace IMRow

section
variable {ι : Type*} (D : ι → IMRow) (F : Filter ι)

/-- Events with probability tending to one form a filter on sampled rows. -/
def samples : Filter (Σ i, (D i).Ω) where
  sets := {A | ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, (D i).μ.real {ω | (⟨i,ω⟩ : Σ i, (D i).Ω) ∉ A} < ε}
  univ_sets := by
    intro ε hε
    exact Eventually.of_forall fun i => by simpa using hε
  sets_of_superset := by
    intro A B h hs ε hε
    filter_upwards [h ε hε] with i hi
    refine lt_of_le_of_lt (measureReal_mono ?_ (measure_ne_top _ _)) hi
    exact fun _ hw ha => hw (hs ha)
  inter_sets := by
    intro A B h g ε hε
    filter_upwards [h _ (half_pos hε), g _ (half_pos hε)] with i ha hb
    apply lt_of_le_of_lt _ ((add_lt_add ha hb).trans_eq (add_halves ε))
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hw
    exact not_and_or.mp hw

variable {D F}

theorem project : Tendsto (fun x : Σ i, (D i).Ω => x.1) (samples D F) F := by
  intro s hs ε hε
  filter_upwards [hs] with i hi
  have he : {ω : (D i).Ω | (⟨i,ω⟩ : Σ i, (D i).Ω) ∉ Sigma.fst ⁻¹' s} = ∅ :=
    eq_empty_of_forall_notMem fun _ h => h hi
  rw [he, measureReal_empty]
  exact hε

theorem compare {A B : (i : ι) → Set (D i).Ω}
    (h : ∀ᶠ x in samples D F, x.2 ∈ A x.1 → x.2 ∈ B x.1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, (D i).μ.real (A i) < (D i).μ.real (B i) + ε := by
  change ∀ δ : ℝ, 0 < δ → ∀ᶠ i in F, (D i).μ.real
    {ω | ¬ (ω ∈ A i → ω ∈ B i)} < δ at h
  filter_upwards [h ε hε] with i hi
  apply lt_of_le_of_lt _ (add_lt_add_right hi ((D i).μ.real (B i)))
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hw
  exact or_iff_not_imp_left.mpr fun hn hh => hn (hh hw)

theorem sandwich {A : (i : ι) → Set (D i).Ω} {q : ℝ}
    (lo : ∀ b < q, ∃ B : (i : ι) → Set (D i).Ω, ∃ c > b,
      (∀ᶠ x in samples D F, x.2 ∈ B x.1 → x.2 ∈ A x.1) ∧
      ∀ᶠ i in F, c < (D i).μ.real (B i))
    (hi : ∀ b > q, ∃ B : (i : ι) → Set (D i).Ω, ∃ c < b,
      (∀ᶠ x in samples D F, x.2 ∈ A x.1 → x.2 ∈ B x.1) ∧
      ∀ᶠ i in F, (D i).μ.real (B i) < c) :
    Tendsto (fun i => (D i).μ.real (A i)) F (𝓝 q) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨B,c,hc,hm,hp⟩ := lo b hb
    filter_upwards [compare (A := B) (B := A) hm (sub_pos.mpr hc), hp] with i hh hk
    linarith
  · intro b hb
    obtain ⟨B,c,hc,hm,hp⟩ := hi b hb
    filter_upwards [compare (A := A) (B := B) hm (sub_pos.mpr hc), hp] with i hh hk
    linarith


/-- Gaussian approximation of an inward error in standard-deviation units. -/
def Margin (D : ι → IMRow) (F : Filter ι)
    (X : (i : ι) → (D i).Ω → ℝ) (S : ι → ℝ) : Prop :=
  ∀ z : ℝ, Tendsto (fun i => (D i).μ.real {ω | X i ω ≤ z * S i}) F (𝓝 (normalCDF z))

variable {X : (i : ι) → (D i).Ω → ℝ} {S : ι → ℝ}
  {A : (i : ι) → Set (D i).Ω} {s : ℝ}

theorem Margin.finite (g : Margin D F X S) (hs : Tendsto S F (𝓝 s)) (hs₀ : 0 < s)
    {Y : (i : ι) → (D i).Ω → ℝ} {y : ℝ}
    (ht : Tendsto (fun x => Y x.1 x.2) (samples D F) (𝓝 y))
    (he : ∀ᶠ x in samples D F, x.2 ∈ A x.1 ↔ X x.1 x.2 ≤ Y x.1 x.2) :
    Tendsto (fun i => (D i).μ.real (A i)) F (𝓝 (normalCDF (y/s))) := by
  have h := hs.comp (project (D := D))
  apply sandwich
  · intro b hb
    obtain ⟨z,hz,hb'⟩ := ((show ∀ᶠ z in 𝓝[<] (y/s), z < y/s from self_mem_nhdsWithin) |>.and
      ((continuous_normalCDF.continuousWithinAt (s := Iio (y/s))).eventually (lt_mem_nhds hb))).exists
    obtain ⟨c,hc,hc'⟩ := exists_between hb'
    refine ⟨fun i => {ω | X i ω ≤ z * S i}, c, hc, ?_, (g z).eventually (lt_mem_nhds hc')⟩
    filter_upwards [he, (h.const_mul z).eventually_lt ht ((lt_div_iff₀ hs₀).mp hz)] with x hx hlt
    exact fun hw => hx.mpr (le_trans hw hlt.le)
  · intro b hb
    obtain ⟨z,hz,hb'⟩ := ((show ∀ᶠ z in 𝓝[>] (y/s), y/s < z from self_mem_nhdsWithin) |>.and
      ((continuous_normalCDF.continuousWithinAt (s := Ioi (y/s))).eventually (gt_mem_nhds hb))).exists
    obtain ⟨c,hc,hc'⟩ := exists_between hb'
    refine ⟨fun i => {ω | X i ω ≤ z * S i}, c, hc', ?_, (g z).eventually (gt_mem_nhds hc)⟩
    filter_upwards [he, ht.eventually_lt (h.const_mul z) ((div_lt_iff₀ hs₀).mp hz)] with x hx hlt
    exact fun hw => (hx.mp hw).trans hlt.le

theorem Margin.upper (g : Margin D F X S) (mx : ∀ i, Measurable (X i)) (hs : Tendsto S F (𝓝 s))
    {Y : (i : ι) → (D i).Ω → ℝ}
    (ht : Tendsto (fun x => Y x.1 x.2) (samples D F) atTop) :
    ∀ᶠ x in samples D F, X x.1 x.2 ≤ Y x.1 x.2 := by
  intro ε hε
  have hn : Tendsto normalCDF atTop (𝓝 1) := ProbabilityTheory.tendsto_cdf_atTop _
  obtain ⟨z,hz⟩ := (hn.eventually (lt_mem_nhds (sub_lt_self 1 (half_pos hε)))).exists
  have hl := (hs.const_mul z).eventually (gt_mem_nhds (lt_add_one (z*s)))
  have ht' := ht.eventually (eventually_ge_atTop (z*s+1))
  change ∀ δ : ℝ, 0 < δ → ∀ᶠ i in F, (D i).μ.real {ω | ¬ z*s+1 ≤ Y i ω} < δ at ht'
  specialize ht' (ε/2) (half_pos hε)
  have hm := (g z).eventually (lt_mem_nhds hz)
  filter_upwards [hl, ht', hm] with i hi hu hv
  have hm' : MeasurableSet {ω | X i ω ≤ z*S i} := measurableSet_le (mx i) measurable_const
  have hp' := probReal_compl_eq_one_sub (μ := (D i).μ) hm'
  apply lt_of_le_of_lt _ (show (D i).μ.real ({ω | X i ω ≤ z*S i}ᶜ) +
      (D i).μ.real {ω | ¬ z*s+1 ≤ Y i ω} < ε by rw [hp']; linarith)
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hw
  exact or_iff_not_imp_right.mpr fun hh hx => hw ((le_trans hx hi.le).trans (not_not.mp hh))

end

section
variable {ι : Type*} {D : ι → IMRow} {F : Filter ι}

private theorem prob_congr {A B : (i : ι) → Set (D i).Ω} {q : ℝ}
    (h : Tendsto (fun i => (D i).μ.real (B i)) F (𝓝 q))
    (he : ∀ᶠ x in samples D F, x.2 ∈ A x.1 ↔ x.2 ∈ B x.1) :
    Tendsto (fun i => (D i).μ.real (A i)) F (𝓝 q) := by
  apply sandwich
  · intro b hb
    obtain ⟨c,hc,hc'⟩ := exists_between hb
    exact ⟨B,c,hc,he.mono fun _ hx => hx.mpr,h.eventually (lt_mem_nhds hc')⟩
  · intro b hb
    obtain ⟨c,hc,hc'⟩ := exists_between hb
    exact ⟨B,c,hc',he.mono fun _ hx => hx.mp,h.eventually (gt_mem_nhds hc)⟩

private theorem prob_one {A : (i : ι) → Set (D i).Ω}
    (h : ∀ᶠ x in samples D F, x.2 ∈ A x.1) :
    Tendsto (fun i => (D i).μ.real (A i)) F (𝓝 1) :=
  prob_congr (B := fun _ => univ) (by simp; exact tendsto_const_nhds) (h.mono fun _ hx => iff_of_true hx (mem_univ _))

private theorem both {A B C : (i : ι) → Set (D i).Ω} {a b : ℝ}
    (hm : ∀ i, MeasurableSet (B i))
    (ha : Tendsto (fun i => (D i).μ.real (A i)) F (𝓝 a))
    (hb : Tendsto (fun i => (D i).μ.real (B i)) F (𝓝 b))
    (hu : ∀ᶠ x in samples D F, x.2 ∈ A x.1 ∨ x.2 ∈ B x.1)
    (he : ∀ᶠ x in samples D F, x.2 ∈ C x.1 ↔ x.2 ∈ A x.1 ∧ x.2 ∈ B x.1) :
    Tendsto (fun i => (D i).μ.real (C i)) F (𝓝 (a+b-1)) := by
  refine prob_congr (B := fun i => A i ∩ B i) ?_ he
  refine ((ha.add hb).sub (prob_one (A := fun i => A i ∪ B i) hu)).congr' ?_
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [← measureReal_union_add_inter (μ := (D i).μ) (s := A i) (hm i), add_sub_cancel_left]

variable {r L U S T θ : ι → ℝ} {s t α : ℝ}

/-- Limits along a sequence (or a finer filter) of laws with converging scales. -/
structure Limits (D : ι → IMRow) (F : Filter ι) (r L U S T : ι → ℝ) (s t : ℝ) : Prop where
  rate : Tendsto r F atTop
  sp : 0 < s
  tp : 0 < t
  sl : Tendsto S F (𝓝 s)
  tl : Tendsto T F (𝓝 t)
  sh : Tendsto (fun x => (D x.1).s x.2) (samples D F) (𝓝 s)
  th : Tendsto (fun x => (D x.1).t x.2) (samples D F) (𝓝 t)
  left : Margin D F (fun i ω => r i * ((D i).l ω - L i)) S
  right : Margin D F (fun i ω => r i * (U i - (D i).u ω)) T

def crit (d : IMRow) (r α : ℝ) (ω : d.Ω) :=
  imCutoff α (r * (d.u ω - d.l ω) / max (d.s ω) (d.t ω))

private theorem final_limit (h : Limits D F r L U S T s t)
    {a b : ℝ}
    (ha : Tendsto (fun i => (D i).μ.real {ω | r i * ((D i).l ω - L i) ≤
      (D i).crit (r i) α ω * (D i).s ω + r i * (θ i-L i)}) F (𝓝 a))
    (hb : Tendsto (fun i => (D i).μ.real {ω | r i * (U i-(D i).u ω) ≤
      (D i).crit (r i) α ω * (D i).t ω + r i * (U i-θ i)}) F (𝓝 b))
    (hw : ∀ᶠ x in samples D F, 0 ≤ r x.1 * ((D x.1).u x.2 - (D x.1).l x.2) +
        (D x.1).crit (r x.1) α x.2 * ((D x.1).s x.2 + (D x.1).t x.2)) :
    Tendsto (fun i => (D i).coverage (r i) α (θ i)) F (𝓝 (a+b-1)) := by
  unfold coverage
  refine both ?_ ha hb ?_ ?_
  · intro i
    have hm : Measurable ((D i).crit (r i) α) :=
      (continuous_imCutoff α).measurable.comp ((measurable_const.mul
        ((D i).mu.sub (D i).ml)).div ((D i).ms.max (D i).mt))
    exact measurableSet_le (measurable_const.mul (measurable_const.sub (D i).mu))
      ((hm.mul (D i).mt).add measurable_const)
  · filter_upwards [hw] with x hx
    by_contra! hh
    linarith
  · filter_upwards [h.sh.eventually (lt_mem_nhds h.sp), h.th.eventually (lt_mem_nhds h.tp),
      (h.rate.comp (project (D := D))).eventually (eventually_gt_atTop 0)] with x hs ht hr
    exact mem_imInterval_iff hs ht hr


/-- Exact limit at finite local distances. No joint density is needed. -/
theorem Limits.local_limit (h : Limits D F r L U S T s t)
    (ha : 0 < α ∧ α ≤ 1/2) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : Tendsto (fun i => r i * (θ i-L i)) F (𝓝 x))
    (hu : Tendsto (fun i => r i * (U i-θ i)) F (𝓝 y))
    (he : Tendsto (fun z => (D z.1).error (r z.1) (U z.1-L z.1) z.2)
      (samples D F) (𝓝 0)) :
    let c := imCutoff α ((x+y)/max s t)
    Tendsto (fun i => (D i).coverage (r i) α (θ i)) F
      (𝓝 (normalCDF (c+x/s) + normalCDF (c+y/t) - 1)) := by
  intro c
  have hw : Tendsto (fun z => r z.1 * ((D z.1).u z.2 - (D z.1).l z.2))
      (samples D F) (𝓝 (x+y)) := by
    have hh := he.add ((hl.add hu).comp (project (D := D)))
    rw [zero_add] at hh
    refine hh.congr' (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, error]
    ring
  have hc : Tendsto (fun z => (D z.1).crit (r z.1) α z.2) (samples D F) (𝓝 c) :=
    continuous_imCutoff α |>.continuousAt |>.tendsto |>.comp
      (hw.div (h.sh.max h.th) (ne_of_gt (h.sp.trans_le (le_max_left _ _))))
  have hs := h.sp
  have ht := h.tp
  have hp : 0 < c := imCutoff_pos ha _
  have hh := hw.add (hc.mul (h.sh.add h.th))
  refine final_limit h ?_ ?_ ?_
  · rw [show c+x/s = (c*s+x)/s by field_simp]
    exact h.left.finite h.sl hs (Y := fun i ω =>
      (D i).crit (r i) α ω * (D i).s ω + r i * (θ i-L i))
      ((hc.mul h.sh).add (hl.comp project)) (.of_forall fun _ => Iff.rfl)
  · rw [show c+y/t = (c*t+y)/t by field_simp]
    exact h.right.finite h.tl ht (Y := fun i ω =>
      (D i).crit (r i) α ω * (D i).t ω + r i * (U i-θ i))
      ((hc.mul h.th).add (hu.comp project)) (.of_forall fun _ => Iff.rfl)
  · exact (hh.eventually (lt_mem_nhds (by positivity : 0 < x+y+c*(s+t)))).mono
      fun _ hz => le_of_lt hz

theorem local_nominal (ha : 0 < α ∧ α ≤ 1/2) (hs : 0 < s) (ht : 0 < t)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let c := imCutoff α ((x+y)/max s t)
    1 - α ≤ normalCDF (c+x/s) + normalCDF (c+y/t) - 1 := by
  intro c
  have hm := hs.trans_le (le_max_left s t)
  have hc : 0 < c := imCutoff_pos ha _
  have he := imCutoff_spec (show 0 < α ∧ α < 1 from ⟨ha.1, by linarith [ha.2]⟩) ((x+y)/max s t)
  change normalCDF (c + _) - normalCDF (-c) = _ at he
  rw [normalCDF_neg, add_div] at he
  have hd := normalCDF_split hc.le (div_nonneg hx hm.le) (div_nonneg hy hm.le)
  have h1 := strictMono_normalCDF.monotone (add_le_add_right
    (div_le_div_of_nonneg_left hx hs (le_max_left s t)) c)
  have h2 := strictMono_normalCDF.monotone (add_le_add_right
    (div_le_div_of_nonneg_left hy ht (le_max_right s t)) c)
  linarith


private theorem distant (h : Limits D F r L U S T s t)
    (hw : Tendsto (fun i => r i * (U i-L i)) F atTop) :
    Tendsto (fun z => r z.1 * ((D z.1).u z.2 - (D z.1).l z.2)) (samples D F) atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  let y := fun i => (r i*(U i-L i)-b)/2
  have hy : Tendsto y F atTop :=
    (show Tendsto (fun i => r i*(U i-L i)-b) F atTop by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right F (-b) hw).atTop_div_const (by norm_num : (0:ℝ)<2)
  have hl := h.left.upper (fun i => measurable_const.mul ((D i).ml.sub measurable_const))
    h.sl (Y := fun i _ => y i) (hy.comp project)
  have hu := h.right.upper (fun i => measurable_const.mul (measurable_const.sub (D i).mu))
    h.tl (Y := fun i _ => y i) (hy.comp project)
  filter_upwards [hl, hu] with z h1 h2
  dsimp [y] at h1 h2
  linarith

/-- At separated widths the random critical value converges to the one-sided cutoff. -/
theorem Limits.separated (h : Limits D F r L U S T s t)
    (ha : 0 < α ∧ α ≤ 1/2)
    (hw : Tendsto (fun i => r i * (U i-L i)) F atTop) :
    Tendsto (fun z => (D z.1).crit (r z.1) α z.2) (samples D F)
      (𝓝 (normalCutoff (2*α))) := by
  have hp : 0 < max s t := h.sp.trans_le (le_max_left _ _)
  have hd := (distant h hw).atTop_mul_pos (inv_pos.mpr hp) ((h.sh.max h.th).inv₀ hp.ne')
  apply (tendsto_imCutoff ha).comp
  simpa only [div_eq_mul_inv] using hd

private theorem Limits.left_nominal (h : Limits D F r L U S T s t)
    (ha : 0 < α ∧ α ≤ 1/2)
    (hw : Tendsto (fun i => r i * (U i-L i)) F atTop) :
    Tendsto (fun i => (D i).μ.real {ω | r i * ((D i).l ω - L i) ≤
      (D i).crit (r i) α ω * (D i).s ω}) F (𝓝 (1-α)) := by
  have H := h.left.finite h.sl h.sp
    (A := fun i => {ω | r i * ((D i).l ω - L i) ≤ (D i).crit (r i) α ω * (D i).s ω})
    (Y := fun i ω => (D i).crit (r i) α ω * (D i).s ω)
    ((h.separated ha hw).mul h.sh) (.of_forall fun _ => Iff.rfl)
  rwa [mul_div_cancel_right₀ _ h.sp.ne', normalCDF_normalCutoff_double ha] at H

private theorem Limits.right_nominal (h : Limits D F r L U S T s t)
    (ha : 0 < α ∧ α ≤ 1/2)
    (hw : Tendsto (fun i => r i * (U i-L i)) F atTop) :
    Tendsto (fun i => (D i).μ.real {ω | r i * (U i - (D i).u ω) ≤
      (D i).crit (r i) α ω * (D i).t ω}) F (𝓝 (1-α)) := by
  have H := h.right.finite h.tl h.tp
    (A := fun i => {ω | r i * (U i - (D i).u ω) ≤ (D i).crit (r i) α ω * (D i).t ω})
    (Y := fun i ω => (D i).crit (r i) α ω * (D i).t ω)
    ((h.separated ha hw).mul h.th) (.of_forall fun _ => Iff.rfl)
  rwa [mul_div_cancel_right₀ _ h.tp.ne', normalCDF_normalCutoff_double ha] at H

private theorem Limits.right_far (h : Limits D F r L U S T s t)
    (ha : 0 < α ∧ α ≤ 1/2)
    (hw : Tendsto (fun i => r i * (U i-L i)) F atTop)
    (hy : Tendsto (fun i => r i * (U i-θ i)) F atTop) :
    ∀ᶠ z in samples D F, r z.1 * (U z.1 - (D z.1).u z.2) ≤
      (D z.1).crit (r z.1) α z.2 * (D z.1).t z.2 + r z.1 * (U z.1-θ z.1) :=
  h.right.upper (fun i => measurable_const.mul (measurable_const.sub (D i).mu))
    h.tl (Y := fun i ω => (D i).crit (r i) α ω * (D i).t ω + r i * (U i-θ i))
    (((h.separated ha hw).mul h.th).add_atTop (hy.comp project))


private theorem below_of_subset {A B : (i : ι) → Set (D i).Ω} {b q : ℝ}
    (ha : Tendsto (fun i => (D i).μ.real (A i)) F (𝓝 q))
    (hs : ∀ᶠ x in samples D F, x.2 ∈ A x.1 → x.2 ∈ B x.1) (hb : b < q) :
    ∀ᶠ i in F, b < (D i).μ.real (B i) := by
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  filter_upwards [compare (A := A) (B := B) hs (sub_pos.mpr hc),
    ha.eventually (lt_mem_nhds hc')] with i hi hh
  linarith

theorem Limits.far_lower (h : Limits D F r L U S T s t)
    (ha : 0 < α ∧ α ≤ 1/2) (feas : ∀ i, θ i ∈ Icc (L i) (U i))
    (hw : Tendsto (fun i => r i * (U i-L i)) F atTop)
    (hd : Tendsto (fun i => r i * (θ i-L i)) F atTop ∨
      Tendsto (fun i => r i * (U i-θ i)) F atTop)
    {b : ℝ} (hb : b < 1-α) :
    ∀ᶠ i in F, b < (D i).coverage (r i) α (θ i) := by
  have hg := (h.sh.eventually (lt_mem_nhds h.sp)).and
    ((h.th.eventually (lt_mem_nhds h.tp)).and
      ((h.rate.comp (project (D := D))).eventually (eventually_gt_atTop 0)))
  unfold coverage
  rcases hd with hx | hy
  · have hh := h.left.upper (fun i => measurable_const.mul ((D i).ml.sub measurable_const))
      h.sl (Y := fun i ω => (D i).crit (r i) α ω * (D i).s ω + r i * (θ i-L i))
      (((h.separated ha hw).mul h.sh).add_atTop (hx.comp project))
    refine below_of_subset (h.right_nominal ha hw) ?_ hb
    filter_upwards [hg, hh] with z hz hl
    intro hu
    exact (mem_imInterval_iff (L := L z.1) (U := U z.1) hz.1 hz.2.1 hz.2.2).mpr
      ⟨hl, le_trans hu (le_add_of_nonneg_right
        (mul_nonneg (le_of_lt hz.2.2) (sub_nonneg.mpr (feas z.1).2)))⟩
  · refine below_of_subset (h.left_nominal ha hw) ?_ hb
    filter_upwards [hg, h.right_far ha hw hy] with z hz hu
    intro hl
    exact (mem_imInterval_iff (L := L z.1) (U := U z.1) hz.1 hz.2.1 hz.2.2).mpr
      ⟨le_trans hl (le_add_of_nonneg_right
        (mul_nonneg (le_of_lt hz.2.2) (sub_nonneg.mpr (feas z.1).1))), hu⟩

theorem Limits.separated_endpoint (h : Limits D F r L U S T s t)
    (ha : 0 < α ∧ α ≤ 1/2) (hw : Tendsto (fun i => r i * (U i-L i)) F atTop) :
    Tendsto (fun i => (D i).coverage (r i) α (L i)) F (𝓝 (1-α)) := by
  unfold coverage
  refine prob_congr (h.left_nominal ha hw) ?_
  filter_upwards [h.sh.eventually (lt_mem_nhds h.sp), h.th.eventually (lt_mem_nhds h.tp),
    (h.rate.comp (project (D := D))).eventually (eventually_gt_atTop 0),
    h.right_far ha hw (θ := L) hw] with z hs ht hr hu
  exact (mem_imInterval_iff (L := L z.1) (U := U z.1) (θ := L z.1)
    (l := (D z.1).l z.2) (u := (D z.1).u z.2) (α := α) hs ht hr).trans
      (by simp only [sub_self, mul_zero, add_zero]; exact and_iff_left hu)

end

variable {P : Type*} {D : ℕ → P → IMRow} {r : ℕ → ℝ} {L U S T : P → ℝ}
  {α : ℝ} {F : Filter ℕ}

private theorem all_ultra {p : ℕ → Prop}
    (h : ∀ f : Ultrafilter ℕ, (f : Filter ℕ) ≤ atTop → ∀ᶠ n in f, p n) :
    ∀ᶠ n in atTop, p n := by
  by_contra hn
  have hb : (atTop ⊓ 𝓟 {n | ¬p n}).NeBot :=
    frequently_iff_neBot.mp (not_eventually.mp hn)
  let f := Ultrafilter.of (atTop ⊓ 𝓟 {n | ¬p n})
  have hf : (f : Filter ℕ) ≤ atTop ⊓ 𝓟 {n | ¬p n} := Ultrafilter.of_le _
  have he : ∀ᶠ n in f, ¬ p n := le_principal_iff.mp (hf.trans inf_le_right)
  exact (Ultrafilter.eventually_not.mp he) (h f (hf.trans inf_le_left))

private theorem extract (f : Ultrafilter ℕ) (x : ℕ → ℝ) {a b : ℝ}
    (hx : ∀ᶠ n in f, x n ∈ Icc a b) :
    ∃ c ∈ Icc a b, Tendsto x f (𝓝 c) := by
  obtain ⟨c,hc,ht⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (Ultrafilter.map x f) (show Icc a b ∈ Ultrafilter.map x f from hx)
  exact ⟨c,hc,ht⟩

private theorem escape (f : Ultrafilter ℕ) (x : ℕ → ℝ) (hx : ∀ᶠ n in f, 0 ≤ x n) :
    Tendsto x f atTop ∨ ∃ c ≥ 0, Tendsto x f (𝓝 c) := by
  by_cases h : Tendsto x f atTop
  · exact Or.inl h
  rw [tendsto_atTop] at h
  obtain ⟨b,hb⟩ := not_forall.mp h
  have hu := Ultrafilter.eventually_not.mpr hb
  obtain ⟨c,hc,ht⟩ := extract f x (a := 0) (b := b)
    ((hx.and hu).mono fun _ hn => ⟨hn.1,(lt_of_not_ge hn.2).le⟩)
  exact Or.inr ⟨c,hc.1,ht⟩

private theorem along (h : Regular D r L U S T) (p : ℕ → P) (hf : F ≤ atTop)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hl : Tendsto (S ∘ p) F (𝓝 s)) (hu : Tendsto (T ∘ p) F (𝓝 t)) :
    Limits (fun n => D n (p n)) F r (L ∘ p) (U ∘ p) (S ∘ p) (T ∘ p) s t := by
  let d := fun n => D n (p n)
  have hc (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ z in samples d F, |(d z.1).s z.2 - S (p z.1)| < ε ∧ |(d z.1).t z.2 - T (p z.1)| < ε := by
    intro δ hδ
    exact ((h.scales ε δ hε hδ).filter_mono hf).mono fun n hn => hn (p n)
  have h1 : Tendsto (fun z => (d z.1).s z.2 - S (p z.1)) (samples d F) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    exact fun ε hε => (hc ε hε).mono fun z hz => by simpa [Real.dist_eq] using hz.1
  have h2 : Tendsto (fun z => (d z.1).t z.2 - T (p z.1)) (samples d F) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    exact fun ε hε => (hc ε hε).mono fun z hz => by simpa [Real.dist_eq] using hz.2
  refine ⟨h.rate.mono_left hf,hs,ht,hl,hu,?_,?_,?_,?_⟩
  · simpa only [Function.comp_apply, sub_add_cancel, zero_add, d] using
      h1.add (hl.comp (project (D := d)))
  · simpa only [Function.comp_apply, sub_add_cancel, zero_add, d] using
      h2.add (hu.comp (project (D := d)))
  · intro z
    rw [Metric.tendsto_nhds]
    intro ε hε
    simp only [Real.dist_eq]
    exact ((h.left z ε hε).filter_mono hf).mono fun n hn => hn (p n)
  · intro z
    rw [Metric.tendsto_nhds]
    intro ε hε
    simp only [Real.dist_eq]
    exact ((h.right z ε hε).filter_mono hf).mono fun n hn => hn (p n)

private theorem local_error (hw : LocalWidth D r (fun p => U p-L p))
    (p : ℕ → P) (hf : F ≤ atTop) (hr : Tendsto r F atTop) {d : ℝ}
    (hd : Tendsto (fun n => r n * (U (p n)-L (p n))) F (𝓝 d)) :
    Tendsto (fun z => (D z.1 (p z.1)).error (r z.1) (U (p z.1)-L (p z.1)) z.2)
      (samples (fun n => D n (p n)) F) (𝓝 0) := by
  obtain ⟨a,_,_,had,H⟩ := hw
  rw [Metric.tendsto_nhds]
  intro ε hε δ hδ
  filter_upwards [(H _ _ (half_pos hε) hδ).filter_mono hf,
    hr.eventually (eventually_gt_atTop 0), hd.eventually (gt_mem_nhds (lt_add_one d)),
    (had.mono_left hf).eventually (eventually_gt_atTop (d+1))] with n hn hpos hl hu
  have hw' : U (p n)-L (p n) ≤ a n := (le_of_mul_le_mul_left (hl.trans hu).le hpos)
  apply lt_of_le_of_lt (measureReal_mono ?_) (hn (p n) hw')
  intro ω hω
  change ¬ dist ((D n (p n)).error (r n) (U (p n)-L (p n)) ω) 0 < ε at hω
  rw [Real.dist_eq, sub_zero] at hω
  exact (half_lt_self hε).trans_le (le_of_not_gt hω)


/-- Uniform scalar coverage over all laws and all feasible points. The local
condition is used only along refinements with bounded scaled width. -/
public theorem Regular.uniform (h : Regular D r L U S T)
    (hw : LocalWidth D r (fun p => U p-L p)) (ha : 0 < α ∧ α ≤ 1/2) :
    UniformLowerCoverage (fun n (i : {x : P × ℝ // x.2 ∈ Icc (L x.1) (U x.1)}) =>
      (D n i.val.1).coverage (r n) α i.val.2) (1-α) := by
  rw [uniformLowerCoverage_iff_sequences]
  intro i b hb
  let p := fun n => (i n).val.1
  let θ := fun n => (i n).val.2
  have hp : ∀ n, θ n ∈ Icc (L (p n)) (U (p n)) := fun n => (i n).property
  apply all_ultra
  intro f hf
  obtain ⟨m,M,hm,hM⟩ := h.bounds
  obtain ⟨s,hs,hl⟩ := extract f (S ∘ p) (a := m) (b := M)
    (Eventually.of_forall fun n => (hM (p n)).1)
  obtain ⟨t,ht,hu⟩ := extract f (T ∘ p) (a := m) (b := M)
    (Eventually.of_forall fun n => (hM (p n)).2)
  have H := along h p hf (hm.trans_le hs.1) (hm.trans_le ht.1) hl hu
  let x := fun n => r n*(θ n-L (p n))
  let y := fun n => r n*(U (p n)-θ n)
  let w := fun n => r n*(U (p n)-L (p n))
  have hr := H.rate.eventually (eventually_ge_atTop 0)
  have hx : ∀ᶠ n in f, 0 ≤ x n := hr.mono fun n hn =>
    mul_nonneg hn (sub_nonneg.mpr (hp n).1)
  have hy : ∀ᶠ n in f, 0 ≤ y n := hr.mono fun n hn =>
    mul_nonneg hn (sub_nonneg.mpr (hp n).2)
  have he (n : ℕ) : w n = x n + y n := by unfold w x y; ring
  rcases escape f x hx with hX | ⟨a,ha₀,hX⟩
  · have hd : Tendsto w f atTop := tendsto_atTop_mono' _ (hy.mono fun n hn =>
      show x n ≤ w n by rw [he]; exact le_add_of_nonneg_right hn) hX
    exact H.far_lower ha (θ := θ) hp hd (.inl hX) hb
  rcases escape f y hy with hY | ⟨c,hc,hY⟩
  · have hd : Tendsto w f atTop := tendsto_atTop_mono' _ (hx.mono fun n hn =>
      show y n ≤ w n by rw [he]; exact le_add_of_nonneg_left hn) hY
    exact H.far_lower ha (θ := θ) hp hd (.inr hY) hb
  have hd : Tendsto w f (𝓝 (a+c)) :=
    (hX.add hY).congr' (.of_forall fun n => (he n).symm)
  have he' := local_error hw p hf H.rate hd
  exact (H.local_limit ha (θ := θ) ha₀ hc hX hY he').eventually
    (lt_mem_nhds (hb.trans_le (local_nominal ha H.sp H.tp ha₀ hc)))

/-- For any fixed law the lower endpoint is least favorable asymptotically,
including zero width. -/
public theorem Regular.endpoint (h : Regular D r L U S T)
    (hw : LocalWidth D r (fun p => U p-L p)) (ha : 0 < α ∧ α ≤ 1/2) (p : P) :
    Tendsto (fun n => (D n p).coverage (r n) α (L p)) atTop (𝓝 (1-α)) := by
  obtain ⟨m,M,hm,hM⟩ := h.bounds
  have H := along h (fun _ => p) le_rfl (hm.trans_le (hM p).1.1) (hm.trans_le (hM p).2.1)
    tendsto_const_nhds tendsto_const_nhds
  rcases (h.ordered p).eq_or_lt with he|hlt
  · have hz : Tendsto (fun n => r n*(U p-L p)) atTop (𝓝 0) := by
      simp only [he, sub_self, mul_zero]
      exact tendsto_const_nhds
    have hx : Tendsto (fun n => r n*(L p-L p)) atTop (𝓝 0) := by
      simp only [sub_self, mul_zero]
      exact tendsto_const_nhds
    have ht := H.local_limit ha (θ := fun _ => L p) le_rfl le_rfl hx hz
      (local_error hw (fun _ => p) le_rfl H.rate hz)
    have hs := imCutoff_spec (show 0 < α ∧ α < 1 from ⟨ha.1, by linarith [ha.2]⟩) 0
    rw [add_zero, normalCDF_neg] at hs
    simp only [zero_div, add_zero] at ht
    rw [show 1-α = normalCDF (imCutoff α 0) + normalCDF (imCutoff α 0) - 1 by linarith]
    exact ht
  · exact H.separated_endpoint ha (h.rate.atTop_mul_pos (sub_pos.mpr hlt) tendsto_const_nhds)

/-- Exact limiting infimal coverage for a nonempty model class. -/
public theorem Regular.infimal [Nonempty P] (h : Regular D r L U S T)
    (hw : LocalWidth D r (fun p => U p-L p)) (ha : 0 < α ∧ α ≤ 1/2) :
    Tendsto (fun n => ⨅ i : {x : P × ℝ // x.2 ∈ Icc (L x.1) (U x.1)},
      (D n i.val.1).coverage (r n) α i.val.2) atTop (𝓝 (1-α)) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact (h.uniform hw ha).tendsto_inf (fun _ _ => measureReal_nonneg)
    (fun _ => ⟨(p,L p), le_rfl, h.ordered p⟩) (h.endpoint hw ha p)

end IMRow
end
end Econometrics.Statistics
