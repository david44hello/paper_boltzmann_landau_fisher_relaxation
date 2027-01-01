-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftRotation
public import Fisher.BoltzLiftHorizontal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

variable {k : Kernel} {J : Mode → State → ℝ}

theorem divergence_continuous (hs : ∀ j, ContDiff ℝ ∞ (J j)) (γ : ℝ) :
    Continuous (divergence γ J) := by
  have hd (j) := directional_continuous (hs j) j
  exact (((continuous_finsetSum _ fun i _ => hd (.center i)).add (hd .dilation)).add
    (continuous_const.mul (hs .dilation).continuous)).add
    (continuous_finsetSum _ fun i _ => hd (.spin i))

private theorem integrable_component {F : State → ℝ}
    (hi : Integrable (fun p => k (cosine p)) pairMeasure) (hf : Continuous F)
    (x : Chart) : Integrable (fun p => F (state x p) * k (cosine p)) pairMeasure :=
  pair_integrable hi (hf.comp (state_continuous.comp (continuous_const.prodMk continuous_id)))

private theorem lifted_add {F G : State → ℝ}
    (hi : Integrable (fun p => k (cosine p)) pairMeasure) (hf : Continuous F)
    (hg : Continuous G) (γ : ℝ) (z : Chart) :
    lifted k γ (fun y => F y + G y) z = lifted k γ F z + lifted k γ G z := by
  unfold lifted mean
  simp_rw [add_mul (F _) (G _)]
  rw [integral_add (integrable_component hi hf _) (integrable_component hi hg _), mul_add]

private theorem lifted_sum {F : Fin 3 → State → ℝ}
    (hi : Integrable (fun p => k (cosine p)) pairMeasure) (hf : ∀ i, Continuous (F i))
    (γ : ℝ) (z : Chart) :
    lifted k γ (fun y => ∑ i, F i y) z = ∑ i, lifted k γ (F i) z := by
  unfold lifted mean
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_component hi (hf i) _), Finset.mul_sum]

private theorem lifted_const_mul (a : ℝ) (F : State → ℝ) (γ : ℝ) (z : Chart) :
    lifted k γ (fun y => a * F y) z = a * lifted k γ F z := by
  unfold lifted mean
  simp_rw [mul_assoc a (F _) _, integral_const_mul]
  ring

theorem lifted_divergence (hi : Integrable (fun p => k (cosine p)) pairMeasure)
    (hs : ∀ j, ContDiff ℝ ∞ (J j)) (γ : ℝ) (z : Chart) :
    lifted k γ (divergence γ J) z =
      (∑ i, transportDeriv k γ (.center i) (east i,0) (J (.center i)) z) +
      transportDeriv k γ .dilation (0,1) (J .dilation) z := by
  let T := fun j => directional j (J j)
  have hd (j) : Continuous (T j) := directional_continuous (hs j) j
  have hm : Continuous (fun y => ∑ i, T (.center i) y) :=
    continuous_finsetSum _ fun i _ => hd _
  have ha : Continuous (fun y => ∑ i, T (.spin i) y) :=
    continuous_finsetSum _ fun i _ => hd _
  have hr : Continuous (fun y => (γ+1) * J .dilation y) := continuous_const.mul (hs _).continuous
  have he (i) : lifted k γ (T (.spin i)) z = 0 := by
    rw [lifted, show mean k (T (.spin i)) (expPoint z) = 0 from
      spin_mean_zero hi (hs _) (expPoint z) i, mul_zero]
  change lifted k γ (fun y => (∑ i, T (.center i) y) + T .dilation y + (γ+1)*J .dilation y +
    ∑ i, T (.spin i) y) z = _
  have h₁ : Continuous (fun y => (∑ i, T (.center i) y) + T .dilation y) :=
    hm.add (hd .dilation)
  have h₂ : Continuous (fun y => (∑ i, T (.center i) y) + T .dilation y +
      (γ+1) * J .dilation y) := h₁.add hr
  rw [lifted_add hi h₂ ha, lifted_add hi h₁ hr,
    lifted_add hi hm (hd .dilation), lifted_sum hi (F := fun i => T (.center i)) (fun i => hd _),
    lifted_sum hi (F := fun i => T (.spin i)) (fun i => hd _), lifted_const_mul]
  simp_rw [he, Finset.sum_const_zero, add_zero]
  simp only [transportDeriv, mul_zero, zero_mul, add_zero, mul_one, add_assoc, T]

/-- Green's formula for arbitrary smooth fields and bounded measurable
zonal weights follows from line integration by parts in log coordinates
and invariance under the three rotation flows. -/
theorem compact_green : CompactGreen := by
  intro γ k hk hb J hs φ hp hc
  have hi := kernel_integrable hk hb
  obtain ⟨ht, he⟩ := transfer_lift hi (divergence_continuous hs γ) hp.continuous hc γ
  refine ⟨ht, he.trans ?_⟩
  let M := fun i z => φ z * transportDeriv k γ (.center i) (east i,0) (J (.center i)) z
  let R := fun z => φ z * transportDeriv k γ .dilation (0,1) (J .dilation) z
  let B := fun d j x => testDiff φ d (logPoint x) * average k γ (J j) x
  have hM (i) : Integrable (M i) ∧
      (∫ z, M i z) = -∫ x, B (east i,0) (.center i) x ∂polarVolume :=
    horizontal_ibp hi (hs _) hp hc γ (.center i) (east i,0)
      (fun z p => by simp [vector])
  have hR : Integrable R ∧ (∫ z, R z) = -∫ x, B (0,1) .dilation x ∂polarVolume :=
    horizontal_ibp hi (hs _) hp hc γ .dilation (0,1)
      (fun z p => by simp [vector, expPoint, state])
  have hB (d j) : Integrable (B d j) polarVolume :=
    (transfer_lift hi (hs j).continuous (testDiff_continuous hp d) (testDiff_compact hc d) γ).1
  have hM' : Integrable (fun z => ∑ i, M i z) :=
    integrable_finsetSum _ fun i _ => (hM i).1
  have hB' : Integrable (fun x => ∑ i, B (east i,0) (.center i) x) polarVolume :=
    integrable_finsetSum _ fun i _ => hB _ _
  simp_rw [lifted_divergence hi hs, mul_add (φ _), Finset.mul_sum]
  change (∫ z, (∑ i, M i z) + R z) =
    -∫ x, (∑ i, B (east i,0) (.center i) x) + B (0,1) .dilation x ∂polarVolume
  rw [integral_add hM' hR.1, integral_add hB' (hB _ _),
    integral_finsetSum _ (fun i _ => (hM i).1), integral_finsetSum _ (fun i _ => hB _ _), hR.2]
  simp_rw [(hM _).2, Finset.sum_neg_distrib, neg_add]

end Fisher.BoltzLift
