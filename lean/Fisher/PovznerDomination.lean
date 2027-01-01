-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerCancellation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

open scoped ContDiff

/-- An integrable comparison density after multiplication by either of
the two weights required by the radial estimate. -/
def comparison (k : ℝ) (v : V) := s v ^ (-(k+3))

lemma comparison_pos (k : ℝ) (v : V) : 0 < comparison k v := Real.rpow_pos_of_pos (s_pos _) _

lemma comparison_integrable {k γ : ℝ} (hk : 1 < k) (hg : -3 < γ) (hg' : γ ≤ 1) :
    Integrable (collisionWeight k γ (comparison k)) := by
  have hm : Measurable (comparison k) := by unfold comparison s; fun_prop
  have h₁ : FiniteMoment k (comparison k) := by
    have he : (fun v => s v ^ k * comparison k v) = fun v => s v ^ (-(6:ℝ)/2) := by
      funext v
      rw [comparison, ← Real.rpow_add (s_pos v), show k + -(k+3) = -(6:ℝ)/2 by ring]
    rw [FiniteMoment,he]
    exact integrable_rpow_neg_one_add_norm_sq (by norm_num [V])
  have h₂ : FiniteMoment (k+1) (comparison k) := by
    have he : (fun v => s v ^ (k+1) * comparison k v) = fun v => s v ^ (-(4:ℝ)/2) := by
      funext v
      rw [comparison, ← Real.rpow_add (s_pos v), show k+1 + -(k+3) = -(4:ℝ)/2 by ring]
    rw [FiniteMoment,he]
    exact integrable_rpow_neg_one_add_norm_sq (by norm_num [V])
  refine weight_integrable hk hg hg' hm (comparison_pos _) h₁ h₂ zero_le_one (fun v => ?_)
  rw [comparison, ← Real.rpow_add (s_pos v)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_s _) (by linarith)

lemma absorb_decay {k C : ℝ} {N : ℕ} (hk : 1 < k) (hN : 2*k+7 ≤ N) (v w : V) :
    pairDecay C N v w * (s v+s w) ≤ C^2 * 4^N * pairDensity (comparison k) (v,w) := by
  have hv := s_pos v
  have hw := s_pos w
  have hs := add_pos hv hw
  have h₁ : s v ^ (k+3) * s w ^ (k+3) * (s v+s w) ≤ (s v+s w)^N := by
    calc
      _ ≤ (s v+s w)^(k+3) * (s v+s w)^(k+3) * (s v+s w) := by
        gcongr <;> linarith
      _ = (s v+s w)^(2*k+7) := by
        rw [← Real.rpow_add hs, ← Real.rpow_add_one hs.ne', show k+3+(k+3)+1 = 2*k+7 by ring]
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [one_le_s v]) hN
  simp only [pairDecay, pairDensity, comparison, Real.rpow_neg hv.le, Real.rpow_neg hw.le]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg C)]

theorem tested_sphere_bound {b : Kernel} {k γ C : ℝ} {N : ℕ} {u : Density}
    (hk : 1 < k) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hu : ContDiff ℝ ∞ u) (h : ∀ x, s x ^ N * jet u x ≤ C) (hN : 2*k+7 ≤ N)
    (j : ℕ) (v w : V) :
    ‖bracket v ^ (2*k) * ∫ σ, boltzIntegrand γ (boundedSymm b j) u v (w,σ) ∂surf‖ ≤
      6 * B₂ b * C^2 * 4^N * collisionWeight k γ (comparison k) (v,w) := by
  have he : (fun σ => boltzIntegrand γ (boundedSymm b j) u v (w,σ)) =
      (fun σ => ‖v-w‖ ^ γ * (boundedSymm b j (angle v w σ) * jump u v w σ)) := by
    funext σ
    simp only [boltzIntegrand]
    ring
  have hv := s_pos v
  have hw := s_pos w
  have hd : 0 ≤ pairDecay C N v w := by unfold pairDecay; positivity
  have hr := Real.rpow_nonneg (norm_nonneg (v-w)) γ
  rw [he, integral_const_mul, ← s_pow, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg hr, abs_of_pos (Real.rpow_pos_of_pos hv _)]
  have h₁ := (surface_jump hb j hu h v w).trans (show _ ≤
      B₂ b * (6 * (C^2 * 4^N * pairDensity (comparison k) (v,w))) by
    rw [mul_assoc 6]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (absorb_decay hk hN v w) (by norm_num)) hB.le)
  have h₂ := Real.rpow_le_rpow hv.le (le_add_of_nonneg_right hw.le) (by linarith : 0 ≤ k)
  refine (mul_le_mul h₂ (mul_le_mul_of_nonneg_left h₁ hr)
    (mul_nonneg hr (abs_nonneg _)) (by positivity)).trans ?_
  simp only [collisionWeight]
  exact le_of_eq (by ring)


/-- The angular cancellation estimate gives domination independent of the
cutoff. No convergence in a weighted norm is assumed. -/
theorem dominated_rates {b : Kernel} {k γ T : ℝ} {f : Flow}
    (hk : 1 < k) (hg : -3 < γ) (hg' : γ ≤ 1) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hc : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f) :
    DominatedRates k γ T b f := by
  intro t ht
  have ht' : t ∈ Ioc 0 T := ⟨ht.1,ht.2.le⟩
  obtain ⟨N,hN⟩ := exists_nat_ge (2*k+7)
  obtain ⟨C,_,h⟩ := jet_decay hd ht' N
  have hi := (comparison_integrable hk hg hg').const_mul (6 * B₂ b * C^2 * 4^N)
  rw [Measure.volume_eq_prod] at hi
  refine ⟨_,hi.integral_prod_left,fun j => ?_⟩
  filter_upwards [hi.prod_right_ae] with v hv
  obtain ⟨d,_,hq⟩ := hc.pde t ht' v
  have hj := (show BoltzmannAt γ b (f t) v d from hq).1 j
  rw [velocityRate, integral_prod _ hj, ← integral_const_mul]
  exact norm_integral_le_of_norm_le hv (ae_of_all _
    (fun w => tested_sphere_bound hk hb hB (hc.smooth t ht') h hN j v w))

end Fisher.Povzner
