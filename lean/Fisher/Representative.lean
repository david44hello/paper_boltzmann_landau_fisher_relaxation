-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.RepresentativeBounds
public import Fisher.RepresentativeCollision
public import Fisher.RepresentativeInterpolation
public import Fisher.RepresentativePairs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Fisher.Representative

variable {s A B γ : ℝ} {b : Kernel}

/-- A common pointwise even part for the two-pole, one-pole and Jacobian-weighted
representatives. The input comparison only needs to hold almost everywhere.
The angular estimates are `symm_sin_bounds`, `tilde_theta` and `b22_theta`. -/
theorem representatives (hb : AngularKernel b) (hA : 0 < A) (hB : 0 < B)
    (h : ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 1),
      A * symm (sinePower s) x ≤ symm b x ∧ symm b x ≤ B * symm (sinePower s) x) :
    let d := evenVersion s b A B
    TwoSided s d A B ∧ 0 < B₂ b ∧
      ∀ k ∈ ({d, tilde s d A, b22 s d} : Set Kernel),
        AngularKernel k ∧ symm k = d ∧ SameSymm b k ∧ B₂ k = B₂ b ∧
        ∀ (γ : ℝ) (f : Density) (v : V) (rhs : ℝ),
          BoltzmannAt γ k f v rhs ↔ BoltzmannAt γ b f v rhs := by
  intro d
  obtain ⟨he, hd, ht⟩ := repair hb hA hB h
  obtain ⟨h₁, h₂, h₃⟩ := representatives_symm s b A B
  refine ⟨ht, (ht.B₂_pos hd).trans_eq (he.B₂_eq hb hd).symm, ?_⟩
  intro k hk
  have hrep : AngularKernel k ∧ symm k = d := by
    simp only [mem_insert_iff, mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨hd, h₁⟩
    · exact ⟨angular_tilde hd ht, h₂⟩
    · exact ⟨angular_b22 hd s, h₃⟩
  have hsame : SameSymm b k := by
    unfold SameSymm
    rw [hrep.2, ← (show symm d = d from h₁)]
    exact he
  exact ⟨hrep.1, hrep.2, hsame, (hsame.B₂_eq hb hrep.1).symm,
    fun γ f v r => (hsame.boltzmannAt γ f v r).symm⟩

/-- The positive perturbation also converges in the weighted angular L¹ norm.
The right hand side is exact for the normalized spherical measure. -/
theorem perturb_distance (b : Kernel) (hp : AngularKernel (sinePower (3 / 4)))
    {η : ℝ} (hη : 0 ≤ η) :
    (∫ x in Icc (-1 : ℝ) 1, (1 - x ^ 2) * |symm (perturb b η) x - symm b x|) / 2 =
      η * B₂ (sinePower (3 / 4)) := by
  rw [← B₂_symm hp, B₂, ← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  rw [symm_perturb, add_sub_cancel_left, abs_of_nonneg
    (mul_nonneg hη ((angular_symm hp).2.1 x hx)), mul_left_comm]

/-- The symmetrized approximation at the higher order is admissible at every index
and recovers the original collision scale in the limit. -/
theorem verySoft_collision (hl : -3 < γ) (hu : γ + 2 * s ≤ -2) (hs : 0 < s)
    (h : TwoSided s b A B) (hb : AngularKernel b) (hp : AngularKernel (sinePower (3 / 4))) :
    -2 < γ + 2 * (3 / 4 : ℝ) ∧
    (∀ n : ℕ, (Collision.boltzmann (symm (approx b n))).allowed γ ∧
      TwoSided (3 / 4) (symm (approx b n)) (1 / (n + 1 : ℝ)) (B + 1 / (n + 1 : ℝ)) ∧
      B₂ (symm (approx b n)) = B₂ b + 1 / (n + 1 : ℝ) * B₂ (sinePower (3 / 4))) ∧
    Tendsto (fun n => B₂ (symm (approx b n))) atTop (𝓝 (B₂ b)) := by
  obtain ⟨hγ, hn, hlim⟩ := verySoft_approx hl hu h hb hp
  refine ⟨hγ, fun n => ?_, hlim.congr (fun n => (B₂_symm (hn n).1).symm)⟩
  obtain ⟨ha, ht⟩ := hn n
  exact ⟨⟨hl, by linarith, angular_symm ha, ht.symm.B₂_pos (angular_symm ha)⟩,
    ht.symm, (B₂_symm ha).trans (B₂_perturb hb hp _)⟩

end Fisher.Representative
