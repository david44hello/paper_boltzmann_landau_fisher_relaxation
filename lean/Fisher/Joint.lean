-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Main
public import Fisher.BoltzmannRelaxation
public import Fisher.PhysicalRange

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Fisher

/-- Theorem 3.5(a). For every physical exponent p + 1 with p > 1,
both the kernel and its even part satisfy the two-sided power comparison
at every interior cosine. Both comparison coefficients are positive. -/
theorem Main.physical_comparison {p : ℝ} (hp : 1 < p) :
    0 < Scatter.cLower p ∧ 0 < Scatter.cUpper p ∧
    ∀ c ∈ Ioo (-1:ℝ) 1,
      Scatter.cLower p * sinePower (Scatter.s p) c ≤ collisionKernel p c ∧
      collisionKernel p c ≤ Scatter.cUpper p * sinePower (Scatter.s p) c ∧
      Scatter.cLower p * symm (sinePower (Scatter.s p)) c ≤ symm (collisionKernel p) c ∧
      symm (collisionKernel p) c ≤ Scatter.cUpper p * symm (sinePower (Scatter.s p)) c := by
  refine ⟨Scatter.cLower_pos hp, Scatter.cUpper_pos hp, ?_⟩
  intro c hc
  have hn : -c ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  rw [symm, symm, physical_open hp hc, physical_open hp hn]
  exact ⟨(Scatter.cosine_comparison hp hc).1, (Scatter.cosine_comparison hp hc).2,
    Scatter.even_comparison hp hc⟩

/-- Theorems 6.2(a) and 6.4(a). For −3 ≤ γ ≤ 1 and entropy ceiling H,
assume a normalized classical positive Landau solution with Schwartz strip
bounds, the entropy law and initial continuity of each moment used. The
creation bound holds for positive times through T. The polynomial estimate
uses 1 ≤ t ≤ T and q ≥ max(2,2−γ), with positive decay for q > 2−γ. -/
theorem Main.landau_smooth_rates {γ : ℝ} (hγ : γ ∈ Icc (-3:ℝ) 1) (H : ℝ) :
    (∃ K > 0, ∀ {T : ℝ} {f : Flow}, SmoothLandau γ T H f →
      MomentAtZero f T (initialOrder γ 1) → ∀ t ∈ Ioc 0 T,
      smoothInfo (f t) ≤ K * (1 + weightMoment (initialOrder γ 1) (f 0)) * creationRate γ 1 t) ∧
    (∀ q : ℝ, initialOrder γ 1 ≤ q → ∃ C > 0, ∀ {T : ℝ} {f : Flow},
      SmoothLandau γ T H f → MomentAtZero f T q → ∀ t ∈ Icc 1 T,
      smoothInfo (f t) ≤ C * (1 + weightMoment q (f 0)) * decayRate γ q t) := by
  exact ⟨landau_creation sphere_facts (landau_lift sphere_facts) hγ H,
    fun _ hq => landau_polynomial sphere_facts (landau_lift sphere_facts) hγ hq H⟩

/-- Theorems 6.2(b) and 6.4(a). Given LandauTheory for −3 ≤ γ ≤ 0 and entropy
ceiling H, normalized L log L data with finite moment at the initial order give a global evolution.
It satisfies every polynomial bound for t ≥ 1 with finite initial q-moment
and q ≥ max(2,2−γ). At the soft threshold the polynomial exponent is zero. -/
theorem Main.landau_family {γ : ℝ} (hc : LandauTheory)
    (hγ : γ ∈ Icc (-3:ℝ) 0) (H : ℝ) :
    ∃ K > 0, ∃ C : Ici (initialOrder γ 1) → ℝ, (∀ q, 0 < C q) ∧
      ∀ g : Density, RoughData g (initialOrder γ 1) H →
        ∃ F u G, LandauSolution γ H K g F u G ∧
          ∀ q : Ici (initialOrder γ 1), FiniteMoment q g → ∀ t ≥ 1,
            relativeInfo (u t) (G t) ≤ C q * (1 + weightMoment q g) * decayRate γ q t := by
  obtain ⟨K,hK,existence⟩ := Main.landau_creation_weak hc hγ H
  let bound := fun q : Ici (initialOrder γ 1) =>
    Main.landau_rough_polynomial (q := q.val) hγ q.property H
  refine ⟨K,hK,fun q => (bound q).choose,fun q => (bound q).choose_spec.1,?_⟩
  intro g hg
  obtain ⟨F,u,G,solution⟩ := existence g hg
  exact ⟨F,u,G,solution,fun q => (bound q).choose_spec.2 solution⟩

/-- Theorems 6.2(b) and 6.4(a). Assume SphereAnalysis and BoltzmannTheory,
−3 < γ ≤ 0 and BoltzmannRange with two-sided angular power comparison
at 0 < s < 1, positive finite angular second moment and strict certificate.
For normalized L log L data with finite moment at the initial order with entropy at most H, one
path obeys all the bounds for t ≥ 1 and q ≥ max(2,(2−γ)/s) with finite moment. -/
theorem Main.boltzmann_family {b : Kernel} {γ s A B L : ℝ}
    (hs : SphereAnalysis) (hc : BoltzmannTheory)
    (r : BoltzmannRange b γ s A L) (h : PowerComparison b s A B) (hγ : γ ≤ 0) (H : ℝ) :
    ∃ K > 0, ∃ C : Ici (initialOrder γ s) → ℝ, (∀ q, 0 < C q) ∧
      ∀ g : Density, RoughData g (initialOrder γ s) H →
        ∃ F u G, BoltzmannSolution b γ s A L H K g F u G ∧
          ∀ q : Ici (initialOrder γ s), FiniteMoment q g → ∀ t ≥ 1,
            relativeInfo (u t) (G t) ≤ C q * (1 + weightMoment q g) * decayRate γ q t := by
  obtain ⟨K,hK,existence⟩ := boltzmann_creation_weak hs hc r h hγ H
  let bound := fun q : Ici (initialOrder γ s) =>
    boltzmann_rough_polynomial (q := q.val) hs r hγ q.property H
  refine ⟨K,hK,fun q => (bound q).choose,fun q => (bound q).choose_spec.1,?_⟩
  intro g hg
  obtain ⟨F,u,G,solution⟩ := existence g hg
  exact ⟨F,u,G,solution,fun q => (bound q).choose_spec.2 solution⟩

/-- Theorems 6.2(b) and 6.4(a,b). Given LandauTheory and CDHBounds, take
−3 ≤ γ < 0, a > 0 and β > 0 with β < 2 when γ ≥ −2 or β < (γ+4)/abs(γ+1)
otherwise. For normalized L log L data at the initial order with entropy ceiling H and finite initial
exponential moment, one path combines the entire polynomial family and the
stretched estimate with a common envelope at a/2 on the approximants. -/
theorem Main.landau_combined {γ β a : ℝ} (hc : LandauTheory) (hd : CDHBounds)
    (hp : Automatic γ β) (ha : 0 < a) (H : ℝ) :
    ∃ K > 0, ∃ P : Ici (initialOrder γ 1) → ℝ, (∀ q, 0 < P q) ∧
      ∃ C > 0, ∃ c > 0, ∀ g : Density, RoughData g (initialOrder γ 1) H →
        FiniteExponential β a g → ∃ F u G, LandauSolution γ H K g F u G ∧
          (∀ q : Ici (initialOrder γ 1), FiniteMoment q g → ∀ t ≥ 1,
            relativeInfo (u t) (G t) ≤ P q * (1 + weightMoment q g) * decayRate γ q t) ∧
          ∃ E ≥ 1, (∀ n, Decay.ExpEnvelope (F n) β (a/2) E) ∧
            ∀ t ≥ 1, relativeInfo (u t) (G t) ≤ C * E * Real.exp (-c * t ^ (β/(β+2-γ))) := by
  obtain ⟨K,hK,P,hP,existence⟩ := Main.landau_family hc ⟨hp.1,hp.2.1.le⟩ H
  obtain ⟨C,hC,c,hc',rates⟩ := Main.landau_rough_automatic hd hp ha H
  refine ⟨K,hK,P,hP,C,hC,c,hc',?_⟩
  intro g hg he
  obtain ⟨F,u,G,solution,poly⟩ := existence g hg
  exact ⟨F,u,G,solution,poly,rates solution he⟩

end Fisher
