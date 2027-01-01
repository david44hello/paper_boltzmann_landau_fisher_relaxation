-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftTail

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

/-- The common regularization argument needs no angular estimates. -/
def FisherCalculus (A : Density) (ε : ℕ → ℝ) : Prop :=
  ∀ (γ T : ℝ) (u : Flow), -3 ≤ γ → γ ≤ 1 →
    Classical .landau γ T u → SchwartzStrips T u →
    ∀ a c, 0 < a → a ≤ c → c ≤ T → Regularization T a c u A ε

/-- Integrated Landau lifting, including the Coulomb endpoint. The
defect retains the full spherical curvature before interpolation. -/
theorem landau_lifting {p : ℕ} (horder : 5 ≤ p) {ε : ℕ → ℝ}
    (hsmall : ∀ n, ε n ∈ Ioc (0:ℝ) 1) (hlim₀ : Tendsto ε atTop (𝓝 0))
    (hg : SphereGreen) (hr : ∀ F, PositiveSphere F → EvenSphere F → RoundCalculus F)
    (hcalc : FisherCalculus (tail p) ε) :
    ∀ (γ T : ℝ) (f : Flow), -3 ≤ γ → γ ≤ 1 →
      Classical .landau γ T f → SchwartzStrips T f →
      ∀ a c : ℝ, 0 < a → a ≤ c → c ≤ T →
      ENNReal.ofReal (fisherInfo (gradient (rootD (f c)))) + ENNReal.ofReal (4 * Real.pi) *
        (∫⁻ t in Icc a c, ∫⁻ m : V, ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (raw γ (landauDefect γ) (f t) (m,r))) ≤
        ENNReal.ofReal (fisherInfo (gradient (rootD (f a)))) := by
  intro γ T f hlo hhi hu hS a c ha hac hc
  let A := tail p
  have sub : Icc a c ⊆ Ioc 0 T := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans hc⟩
  have hcont := hu.continuous.mono (prod_mono sub (Subset.refl _))
  have hf (t) (ht : t ∈ Icc a c) := hu.smooth t (sub ht)
  have hp (t) (ht : t ∈ Icc a c) := hu.positive t (sub ht)
  have hrapid (t) (ht : t ∈ Icc a c) : Rapid (f t) := by
    intro k m
    obtain ⟨D,hD⟩ := (hS k).1 a c ha hac hc m
    exact ⟨D,hD t ht⟩
  have hreg := hcalc γ T f hlo hhi hu hS a c ha hac hc
  obtain ⟨B,hB,hv⟩ := hreg.variation
  obtain ⟨C₁,hC₁,hf₁⟩ := jet_on_strip hS hf ha hac hc
  obtain ⟨C₂,hA₂⟩ := jet_tail horder
  let C := max C₁ C₂
  have bf (t) (ht : t ∈ Icc a c) : JetBound (f t) C := (hf₁ t ht).mono (le_max_left _ _)
  have bA : JetBound A C := hA₂.mono (le_max_right _ _)
  have he (n : ℕ) : ε n ∈ Icc (0:ℝ) 1 := ⟨(hsmall n).1.le,(hsmall n).2⟩
  have hP (n) (t) (ht : t ∈ Icc a c) : PolarIdentity γ (perturb A (ε n) (f t)) :=
    static_identity hg hlo hhi (hf _ ht) (hp _ ht) (hrapid _ ht) horder (hsmall n).1
      (JetBound.perturb_le (hf _ ht) (tail_smooth p) (bf _ ht) bA (he n))
  obtain ⟨hi,hl⟩ := error_limit hlo hhi hcont hf hp (tail_smooth p) (tail_pos p)
    (hC₁.trans (le_max_left _ _)) bf bA he hlim₀ hB hv
  have hstep (n) := regularized_bound hg hr hlo hhi hu sub (tail_smooth p) (tail_pos p) bf bA
    (hsmall n).1 (hsmall n).2 (hv n) (hP n) (hi n) (hreg.chain n).1 (hreg.chain n).2
  have h₁ := left_mem_Icc.mpr hac
  have h₂ := right_mem_Icc.mpr hac
  have hlim := ((hreg.endpoints a h₁).sub (hreg.endpoints c h₂)).add hl
  rw [add_zero] at hlim
  have hn : 0 ≤ scoreInfo (f a) - scoreInfo (f c) :=
    ge_of_tendsto hlim (Eventually.of_forall fun n => (hstep n).1)
  have hfatou := dissipation_fatou (γ := γ) hcont hf hp (tail_smooth p) (tail_pos p)
    (fun n => (he n).1) hlim₀
  have hbound : (∫⁻ z, dissipation γ f z ∂strip a c) ≤
      ENNReal.ofReal (scoreInfo (f a) - scoreInfo (f c)) :=
    hfatou.trans ((liminf_le_liminf (Eventually.of_forall fun n => (hstep n).2)).trans_eq
      (ENNReal.tendsto_ofReal hlim).liminf_eq)
  have hnn : 0 ≤ scoreInfo (f c) := integral_nonneg fun v =>
    mul_nonneg (sq_nonneg _) (hp c h₂ v).le
  rw [← scoreInfo_eq_fisherInfo ((hf c h₂).differentiable (by simp)) (hp c h₂),
    ← scoreInfo_eq_fisherInfo ((hf a h₁).differentiable (by simp)) (hp a h₁),
    ← dissipation_integral (measurable_dissipation hcont hf hp γ)]
  refine (add_le_add (le_refl _) hbound).trans_eq ?_
  rw [← ENNReal.ofReal_add hnn hn, add_sub_cancel]

end Fisher.LandauLift
