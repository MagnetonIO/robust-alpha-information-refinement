import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Information refinement and robust alpha
Matthew Long, The YonedaAI Collaboration, YonedaAI Research Collective

The input consists of candidate conditional mean excess returns.
A guaranteed level is a lower bound on these means after execution costs.
No probability model or empirical calibration is inferred here.
-/

noncomputable section
open CategoryTheory
open scoped InnerProductSpace
namespace MarketAlpha

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expected net excess return for a given portfolio and scenario. -/
def net (c : ℝ) (w μ : E) : ℝ := ⟪w, μ⟫_ℝ - c * ‖w‖

/-- All levels that some unit-ball portfolio covers simultaneously. -/
def levels (S : Set E) (c : ℝ) : Set ℝ :=
  {a | ∃ w : E, ‖w‖ ≤ 1 ∧ ∀ μ ∈ S, a ≤ net c w μ}

theorem zero_level (S : Set E) (c : ℝ) : 0 ∈ levels S c := by
  exact ⟨0, by simp, fun μ _ => by simp [net]⟩

theorem levels_antitone {S T : Set E} (h : S ⊆ T) (c : ℝ) :
    levels T c ⊆ levels S c := by
  rintro a ⟨w, hw, hguar⟩
  exact ⟨w, hw, fun μ hμ => hguar μ (h hμ)⟩

/-- Linear lower bounds pass to the closed convex hull. -/
theorem levels_hull (S : Set E) (c : ℝ) :
    levels (closedConvexHull ℝ S) c = levels S c := by
  apply Set.Subset.antisymm (levels_antitone subset_closedConvexHull c)
  rintro a ⟨w, hw, ha⟩
  have hlin : IsLinearMap ℝ (fun x : E => ⟪w, x⟫_ℝ) :=
    ⟨fun x y => inner_add_right _ _ _, fun r x => real_inner_smul_right _ _ _⟩
  have hsub : S ⊆ {x : E | a + c * ‖w‖ ≤ ⟪w, x⟫_ℝ} :=
    fun x hx => le_sub_iff_add_le.mp (ha x hx)
  have hclosed : IsClosed {x : E | a + c * ‖w‖ ≤ ⟪w, x⟫_ℝ} :=
    isClosed_le continuous_const (continuous_const.inner continuous_id)
  refine ⟨w, hw, fun μ hμ => le_sub_iff_add_le.mpr ?_⟩
  exact closedConvexHull_min hsub (convex_halfSpace_ge hlin _) hclosed hμ

/-- An indistinguishable pair of opposing means gives zero maximal guarantee. -/
theorem opposite_means {S : Set E} {m : E} (hp : m ∈ S) (hn : -m ∈ S)
    {c : ℝ} (hc : 0 ≤ c) : IsGreatest (levels S c) 0 := by
  refine ⟨zero_level S c, ?_⟩
  rintro a ⟨w, _, ha⟩
  have h₁ := ha m hp
  have h₂ := ha (-m) hn
  simp only [net, inner_neg_right] at h₁ h₂
  linarith [mul_nonneg hc (norm_nonneg w)]

/-- Distance to the origin, used only for nonempty sets in the theorems. -/
def radius (K : Set E) : ℝ := ⨅ x : K, ‖(x : E)‖

theorem supporting_minimizer {K : Set E} (hne : K.Nonempty)
    (hcomplete : IsComplete K) (hconv : Convex ℝ K) :
    ∃ v ∈ K, ‖v‖ = radius K ∧ ∀ μ ∈ K, ‖v‖ ^ 2 ≤ ⟪v, μ⟫_ℝ := by
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcomplete hconv 0
  refine ⟨v, hv, by simpa [radius] using hmin, ?_⟩
  intro μ hμ
  have hs := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp hmin μ hμ
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hs
  linarith

/-- Upper bound for any unit-ball portfolio against a single mean. -/
theorem net_upper {w : E} (hw : ‖w‖ ≤ 1) (v : E) (c : ℝ) :
    net c w v ≤ max 0 (‖v‖ - c) := by
  calc
    net c w v ≤ ‖w‖ * (‖v‖ - c) := by
      unfold net
      linarith [real_inner_le_norm w v]
    _ ≤ ‖w‖ * max 0 (‖v‖ - c) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg w)
    _ ≤ max 0 (‖v‖ - c) := mul_le_of_le_one_left (le_max_left _ _) hw

/-- The normalized closest point provides the lower bound above costs. -/
theorem unit_witness {K : Set E} {v : E} (hv : 0 < ‖v‖)
    (hs : ∀ μ ∈ K, ‖v‖ ^ 2 ≤ ⟪v, μ⟫_ℝ) (c : ℝ) :
    ‖‖v‖⁻¹ • v‖ = 1 ∧ ∀ μ ∈ K, ‖v‖ - c ≤ net c (‖v‖⁻¹ • v) μ := by
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  refine ⟨hu, fun μ hμ => ?_⟩
  rw [net, hu, mul_one, real_inner_smul_left]
  apply sub_le_sub_right
  calc
    ‖v‖ = ‖v‖⁻¹ * ‖v‖ ^ 2 := by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs μ hμ) (inv_pos.mpr hv).le

theorem convex_value {K : Set E} (hne : K.Nonempty)
    (hcomplete : IsComplete K) (hconv : Convex ℝ K) {c : ℝ} (hc : 0 ≤ c) :
    IsGreatest (levels K c) (max 0 (radius K - c)) := by
  obtain ⟨v, hv, heq, hs⟩ := supporting_minimizer hne hcomplete hconv
  rw [← heq]
  constructor
  · by_cases h : ‖v‖ ≤ c
    · rw [max_eq_left (sub_nonpos.mpr h)]
      exact zero_level _ _
    · have hpos := lt_of_not_ge h
      rw [max_eq_right (sub_nonneg.mpr hpos.le)]
      obtain ⟨hu, ha⟩ := unit_witness (hc.trans_lt hpos) hs c
      exact ⟨_, hu.le, ha⟩
  · rintro a ⟨w, hw, ha⟩
    exact (ha v hv).trans (net_upper hw v c)

/-- Raw scenarios may be nonconvex and unbounded. -/
def value (S : Set E) (c : ℝ) : ℝ := max 0 (radius (closedConvexHull ℝ S) - c)

variable [CompleteSpace E]

theorem robust_value {S : Set E} (hne : S.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    IsGreatest (levels S c) (value S c) := by
  rw [← levels_hull S c]
  exact convex_value (hne.mono subset_closedConvexHull)
    isClosed_closedConvexHull.isComplete convex_closedConvexHull hc

theorem positive_iff {S : Set E} (hne : S.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    (∃ a ∈ levels S c, 0 < a) ↔ c < radius (closedConvexHull ℝ S) := by
  have h := robust_value hne hc
  have he : 0 < value S c ↔ c < radius (closedConvexHull ℝ S) := by
    simp [value]
  exact ⟨fun ⟨_, ha, hp⟩ => he.mp (hp.trans_le (h.2 ha)),
    fun hp => ⟨_, h.1, he.mpr hp⟩⟩

end Geometry

/-- A deterministic observation, represented by its partition of the states. -/
structure Info (Ω : Type*) where
  indist : Setoid Ω

section Information
variable {Ω E : Type*}

/-- There is an arrow from coarse information to finer information. -/
instance : Preorder (Info Ω) where
  le P Q := ∀ x y, Q.indist.r x y → P.indist.r x y
  le_refl _ := fun _ _ h => h
  le_trans _ _ _ h k := fun x y hxy => h x y (k x y hxy)

def observe {Y : Type*} (p : Ω → Y) : Info Ω := ⟨Setoid.ker p⟩

theorem refines_of_factor {Y Z : Type*} (q : Ω → Z) (g : Z → Y) :
    observe (g ∘ q) ≤ observe q :=
  fun _ _ h => congrArg g h

def scenarios (P : Info Ω) (μ : Ω → E) (x : Ω) : Set E :=
  {v | ∃ y, P.indist.r x y ∧ μ y = v}

theorem own_mean (P : Info Ω) (μ : Ω → E) (x : Ω) : μ x ∈ scenarios P μ x :=
  ⟨x, P.indist.iseqv.refl x, rfl⟩

theorem same_scenarios {P : Info Ω} (μ : Ω → E) {x y : Ω}
    (h : P.indist.r x y) : scenarios P μ x = scenarios P μ y := by
  ext v
  exact ⟨fun ⟨z, hx, e⟩ => ⟨z, P.indist.iseqv.trans (P.indist.iseqv.symm h) hx, e⟩,
    fun ⟨z, hy, e⟩ => ⟨z, P.indist.iseqv.trans h hy, e⟩⟩

theorem scenarios_shrink {P Q : Info Ω} (h : P ≤ Q) (μ : Ω → E) (x : Ω) :
    scenarios Q μ x ⊆ scenarios P μ x :=
  fun _ ⟨y, hxy, e⟩ => ⟨y, h x y hxy, e⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A single state-contingent policy, constrained to use only the signal. -/
def guarantees (μ : Ω → E) (c : ℝ) (P : Info Ω) : Set ℝ :=
  {a | ∃ π : Ω → E, (∀ x y, P.indist.r x y → π x = π y) ∧
                      ∀ x, ‖π x‖ ≤ 1 ∧ a ≤ net c (π x) (μ x)}

theorem guarantees_mono (μ : Ω → E) (c : ℝ) : Monotone (guarantees μ c) := by
  intro P Q h
  rintro a ⟨π, hπ, ha⟩
  exact ⟨π, fun x y hxy => hπ x y (h x y hxy), ha⟩

/-- The functor of attainable expected-return thresholds. -/
def guaranteeFunctor (μ : Ω → E) (c : ℝ) : Info Ω ⥤ Set ℝ :=
  (guarantees_mono μ c).functor

/-- Local guarantees glue to a policy by choosing once for each distinct
scenario set. No measurable-selection requirement is imposed. -/
theorem global_iff_local (P : Info Ω) (μ : Ω → E) (c a : ℝ) :
    a ∈ guarantees μ c P ↔ ∀ x, a ∈ levels (scenarios P μ x) c := by
  constructor
  · rintro ⟨π, hπ, ha⟩ x
    refine ⟨π x, (ha x).1, ?_⟩
    rintro v ⟨y, hy, rfl⟩
    rw [hπ x y hy]
    exact (ha y).2
  · intro h
    let D := Set.range (scenarios P μ)
    have hD : ∀ S : D, ∃ w : E, ‖w‖ ≤ 1 ∧ ∀ v ∈ S.val, a ≤ net c w v := by
      rintro ⟨S, x, rfl⟩
      exact h x
    let F (x : Ω) : D := ⟨scenarios P μ x, x, rfl⟩
    let f (S : D) := Classical.choose (hD S)
    refine ⟨fun x => f (F x), fun x y hxy => ?_, fun x => ?_⟩
    · exact congrArg f (Subtype.ext (same_scenarios μ hxy))
    · have hw := Classical.choose_spec (hD (F x))
      exact ⟨hw.1, hw.2 (μ x) (own_mean P μ x)⟩

theorem history_obstruction {P : Info Ω} {μ : Ω → E} {x y : Ω}
    (h : P.indist.r x y) (hop : μ y = -μ x) {c : ℝ} (hc : 0 ≤ c) :
    IsGreatest (guarantees μ c P) 0 := by
  refine ⟨(global_iff_local P μ c 0).mpr (fun _ => zero_level _ _), ?_⟩
  intro a ha
  have hn : -μ x ∈ scenarios P μ x := ⟨y, h, hop⟩
  exact (opposite_means (own_mean P μ x) hn hc).2 ((global_iff_local P μ c a).mp ha x)

variable [CompleteSpace E]

theorem local_value_mono (μ : Ω → E) {c : ℝ} (hc : 0 ≤ c) (x : Ω) :
    Monotone (fun P : Info Ω => value (scenarios P μ x) c) := by
  intro P Q h
  have hP := robust_value (Set.nonempty_of_mem (own_mean P μ x)) hc
  have hQ := robust_value (Set.nonempty_of_mem (own_mean Q μ x)) hc
  exact hQ.2 (levels_antitone (scenarios_shrink h μ x) c hP.1)

/-- One greatest ex ante lower bound across every information cell. -/
theorem global_value [Nonempty Ω] (P : Info Ω) (μ : Ω → E) {c : ℝ} (hc : 0 ≤ c) :
    IsGreatest (guarantees μ c P) (⨅ x, value (scenarios P μ x) c) := by
  have hv := fun x => robust_value (Set.nonempty_of_mem (own_mean P μ x)) hc
  have hb : BddBelow (Set.range (fun x => value (scenarios P μ x) c)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact le_max_left _ _⟩
  constructor
  · apply (global_iff_local _ _ _ _).mpr
    intro x
    obtain ⟨w, hw, ha⟩ := (hv x).1
    exact ⟨w, hw, fun m hm => (ciInf_le hb x).trans (ha m hm)⟩
  · intro a ha
    exact le_ciInf fun x => (hv x).2 ((global_iff_local _ _ _ _).mp ha x)

end Information

section Tests
variable {Ω : Type*}

/-- A two-valued, one-asset test family. -/
def signMean (b : Ω → Bool) (m : ℝ) (x : Ω) : ℝ := if b x then m else -m

lemma real_net (w μ c : ℝ) : net c w μ = μ * w - c * |w| := by
  rw [net, Real.norm_eq_abs]
  rfl

theorem signed_policy {P : Info Ω} {b : Ω → Bool}
    (hb : ∀ x y, P.indist.r x y → b x = b y) (m c : ℝ) :
    m - c ∈ guarantees (signMean b m) c P := by
  refine ⟨signMean b 1, ?_, ?_⟩
  · intro x y h
    simp only [signMean, hb x y h]
  · intro x
    rw [real_net, Real.norm_eq_abs]
    cases h : b x <;> simp [signMean, h]

theorem sign_flip {b : Ω → Bool} {x y : Ω} (h : b x ≠ b y) (m : ℝ) :
    signMean b m y = -signMean b m x := by
  unfold signMean
  cases hx : b x <;> cases hy : b y <;> simp_all

/-- The value of the sign test is exactly the spread or zero. -/
theorem signed_value [Nonempty Ω] {P : Info Ω} {b : Ω → Bool}
    (hb : ∀ x y, P.indist.r x y → b x = b y) {m c : ℝ} (hc : 0 ≤ c) (hm : c < m) :
    IsGreatest (guarantees (signMean b m) c P) (m - c) := by
  refine ⟨signed_policy hb m c, ?_⟩
  rintro a ⟨π, _, ha⟩
  obtain ⟨x⟩ := ‹Nonempty Ω›
  have hnorm : ‖signMean b m x‖ = m := by
    cases h : b x <;> simp [signMean, h, Real.norm_eq_abs, abs_of_nonneg (hc.trans hm.le)]
  have hu := (ha x).2.trans (net_upper (ha x).1 (signMean b m x) c)
  rwa [hnorm, max_eq_right (sub_nonneg.mpr hm.le)] at hu

theorem sign_test {P : Info Ω} {b : Ω → Bool} {m c : ℝ} (hc : 0 ≤ c) (hm : c < m) :
    m - c ∈ guarantees (signMean b m) c P ↔
      ∀ x y, P.indist.r x y → b x = b y := by
  refine ⟨fun ha x y h => ?_, fun hb => signed_policy hb m c⟩
  by_contra hn
  have hz := history_obstruction h (sign_flip hn m) hc
  exact (sub_pos.mpr hm).not_ge (hz.2 ha)

/-- The family of one-asset tests jointly detects the refinement order. -/
theorem refinement_iff {P Q : Info Ω} {m c : ℝ} (hc : 0 ≤ c) (hm : c < m) :
    P ≤ Q ↔ ∀ b : Ω → Bool, guarantees (signMean b m) c P ⊆
      guarantees (signMean b m) c Q := by
  classical
  refine ⟨fun h b => guarantees_mono (signMean b m) c h, ?_⟩
  intro ht x y hxy
  let b : Ω → Bool := fun z => decide (P.indist.r x z)
  have hb : ∀ u v, P.indist.r u v → b u = b v := by
    intro u v huv
    have he : P.indist.r x u ↔ P.indist.r x v :=
      ⟨fun h => P.indist.iseqv.trans h huv,
       fun h => P.indist.iseqv.trans h (P.indist.iseqv.symm huv)⟩
    simp only [b, he]
  have hq := (sign_test hc hm).mp (ht b (signed_policy hb m c)) x y hxy
  have ht' : b y = true := hq.symm.trans (by simp [b, P.indist.iseqv.refl x])
  exact of_decide_eq_true ht'

/-- Natural transformations of observation diagrams are detected by composing
with every one-asset guarantee functor. The diagram category is arbitrary. -/
theorem diagram_iff {J : Type*} [Category J] (F G : J ⥤ Info Ω)
    {m c : ℝ} (hc : 0 ≤ c) (hm : c < m) :
    Nonempty (F ⟶ G) ↔ ∀ b : Ω → Bool,
      Nonempty (F ⋙ guaranteeFunctor (signMean b m) c ⟶
        G ⋙ guaranteeFunctor (signMean b m) c) := by
  constructor
  · rintro ⟨η⟩ b
    exact ⟨{ app := fun j => (guaranteeFunctor (signMean b m) c).map (η.app j)
             naturality := fun _ _ _ => Subsingleton.elim _ _ }⟩
  · intro h
    refine ⟨{ app := fun j => homOfLE ?_
              naturality := fun _ _ _ => Subsingleton.elim _ _ }⟩
    apply (refinement_iff hc hm).mpr
    intro b
    obtain ⟨η⟩ := h b
    exact leOfHom (η.app j)

end Tests

section Error
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expand every nominal mean by a closed ball of possible error. -/
def expanded (S : Set E) (ε : ℝ) : Set E :=
  {v | ∃ μ ∈ S, ∃ e : E, ‖e‖ ≤ ε ∧ μ + e = v}

theorem worst_error (w : E) {ε : ℝ} (he : 0 ≤ ε) :
    ∃ e : E, ‖e‖ ≤ ε ∧ ⟪w, e⟫_ℝ = -ε * ‖w‖ := by
  by_cases hz : w = 0
  · exact ⟨0, by simpa using he, by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  refine ⟨(-ε) • (‖w‖⁻¹ • w), ?_, ?_⟩
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg he,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne', mul_one]
  · rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        sq, ← mul_assoc ‖w‖⁻¹, inv_mul_cancel₀ hp.ne', one_mul]

/-- Euclidean uncertainty is exactly an additional per-unit charge. -/
theorem expanded_levels (S : Set E) (c : ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    levels (expanded S ε) c = levels S (c + ε) := by
  ext a
  constructor
  · rintro ⟨w, hw, ha⟩
    refine ⟨w, hw, fun μ hμ => ?_⟩
    obtain ⟨e, he', heq⟩ := worst_error w he
    have h := ha (μ + e) ⟨μ, hμ, e, he', rfl⟩
    rw [net, inner_add_right, heq] at h
    unfold net
    linarith
  · rintro ⟨w, hw, ha⟩
    refine ⟨w, hw, ?_⟩
    rintro v ⟨μ, hμ, e, he', rfl⟩
    have h := (real_inner_le_norm w (-e))
    rw [inner_neg_right, norm_neg] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left he' (norm_nonneg w))
    have hμ' := ha μ hμ
    unfold net at *
    rw [inner_add_right]
    linarith

theorem expanded_value [CompleteSpace E] {S : Set E} (hne : S.Nonempty)
    {c ε : ℝ} (hc : 0 ≤ c) (he : 0 ≤ ε) :
    IsGreatest (levels (expanded S ε) c) (value S (c + ε)) := by
  rw [expanded_levels S c he]
  exact robust_value hne (add_nonneg hc he)

end Error


section Compression
variable {Ω I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A message rule using only available information can attain a level iff
a fixed menu of portfolios covers every available information cell. -/
theorem menu_iff (P : Info Ω) (μ : Ω → E) (c a : ℝ) (I : Type*) :
    (∃ q : Ω → I, observe q ≤ P ∧ a ∈ guarantees μ c (observe q)) ↔
    (∃ w : I → E, (∀ i, ‖w i‖ ≤ 1) ∧
      ∀ x, ∃ i, ∀ y, P.indist.r x y → a ≤ net c (w i) (μ y)) := by
  classical
  constructor
  · rintro ⟨q, hq, π, hπ, ha⟩
    have hw : ∀ i : I, ∃ v : E, ‖v‖ ≤ 1 ∧ ∀ y, q y = i → v = π y := by
      intro i
      by_cases h : ∃ x, q x = i
      · obtain ⟨x, hx⟩ := h
        exact ⟨π x, (ha x).1, fun y hy => hπ x y (hx.trans hy.symm)⟩
      · exact ⟨0, by simp, fun y hy => False.elim (h ⟨y, hy⟩)⟩
    refine ⟨fun i => Classical.choose (hw i), fun i => (Classical.choose_spec (hw i)).1,
      fun x => ⟨q x, fun y hxy => ?_⟩⟩
    have he : q x = q y := hq x y hxy
    change a ≤ net c (Classical.choose (hw (q x))) (μ y)
    rw [(Classical.choose_spec (hw (q x))).2 y he.symm]
    exact (ha y).2
  · rintro ⟨w, hw, cover⟩
    let D := Set.range (scenarios P μ)
    have hc : ∀ S : D, ∃ i, ∀ v ∈ S.val, a ≤ net c (w i) v := by
      rintro ⟨_, x, rfl⟩
      obtain ⟨i, hi⟩ := cover x
      refine ⟨i, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hi y hy
    let F (x : Ω) : D := ⟨scenarios P μ x, x, rfl⟩
    let f (S : D) := Classical.choose (hc S)
    let q := f ∘ F
    refine ⟨q, fun x y hxy => congrArg f (Subtype.ext (same_scenarios μ hxy) : F x = F y),
      w ∘ q, fun _ _ he => congrArg w he, fun x => ⟨hw (q x), ?_⟩⟩
    exact Classical.choose_spec (hc (F x)) (μ x) (own_mean P μ x)

end Compression

section Example

/-- A two-state example in basis points. -/
theorem example_coarse :
    IsGreatest (guarantees (signMean id 12) 3 (observe (fun _ : Bool => ()))) 0 := by
  apply history_obstruction (x := true) (y := false)
  · rfl
  · simp [signMean]
  · norm_num

theorem example_fine :
    IsGreatest (guarantees (signMean id 12) 3 (observe (id : Bool → Bool))) 9 := by
  have h := signed_value (P := observe (id : Bool → Bool)) (b := id)
    (fun _ _ h => h) (m := 12) (c := 3) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem example_with_error :
    IsGreatest (guarantees (signMean id 12) (3 + 4) (observe (id : Bool → Bool))) 5 := by
  have h := signed_value (P := observe (id : Bool → Bool)) (b := id)
    (fun _ _ h => h) (m := 12) (c := 3 + 4) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end Example
end MarketAlpha
