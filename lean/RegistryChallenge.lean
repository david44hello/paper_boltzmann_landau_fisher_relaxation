-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Real Interval
open Complex (I)
open Polynomial WithLp
namespace Fisher
abbrev Kernel := ℝ → ℝ
namespace Spectral
def legendre (n : ℕ) (x : ℝ) : ℝ :=
  aeval ((1 - x) / 2) (shiftedLegendre n)
end Spectral
def heatKernel (t : ℝ) : Kernel := fun c =>
  ∑' n : ℕ, (2*(n:ℝ)+1) * Real.exp (-t*((n:ℝ)*(n+1))) * Spectral.legendre n c
namespace Spectral
def symbolAt (s : ℝ) (w : ℂ) : ℂ :=
  ((Real.Gamma (1 - s) / Real.Gamma (1 + s) : ℝ) *
    (Complex.Gamma (w + s) / Complex.Gamma (w - s)) - 1) / (s : ℂ)
def halfLine (y : ℝ) : ℂ := 1/2 + (y : ℂ) * I
def rho (s r : ℝ) : ℝ :=
  (symbolAt s (halfLine (Real.sqrt (r - 1/4)))).im / π
end Spectral
def omegaWeight (s t : ℝ) : ℝ :=
  ∫ r in Ioi (1/4:ℝ), Spectral.rho s r * Real.exp (-r*t)
def sinePower (s : ℝ) : Kernel := fun c => ((1-c)/2)^(-1-s)
def truncated (s δ : ℝ) : Kernel := fun c =>
  ∫ t in Ioi δ, heatKernel t c * omegaWeight s t
structure SineMixture (s : ℝ) : Prop where
  exactKernel : ∀ x ∈ Ico (-1:ℝ) 1, IntegrableOn (fun t => heatKernel t x * omegaWeight s t)
    (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), heatKernel t x * omegaWeight s t) = sinePower s x
  smooth : ∀ δ > 0, ContDiffOn ℝ ∞ (truncated s δ) (Icc (-1:ℝ) 1)
  bounded : ∀ δ > 0, ∃ B, ∀ x ∈ Icc (-1:ℝ) 1, 0 < truncated s δ x ∧ truncated s δ x ≤ B
  monotone : ∀ x ∈ Icc (-1:ℝ) 1, AntitoneOn (fun δ => truncated s δ x) (Ioi 0)
  converge : ∀ x ∈ Ico (-1:ℝ) 1, Tendsto (fun δ => truncated s δ x) (𝓝[>] 0) (𝓝 (sinePower s x))
  uniform : ∀ η > 0, TendstoUniformlyOn (truncated s) (sinePower s) (𝓝[>] 0) (Icc (-1) (1-η))
  pole : Tendsto (fun δ => truncated s δ 1) (𝓝[>] 0) atTop
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Density := V → ℝ
abbrev Sphere := Metric.sphere (0 : V) 1
namespace Variation
def Smooth (g : Density) : Prop := ∀ x : Sphere, ContDiffAt ℝ ∞ g x
end Variation
def tanProj (x v : V) : V := v - ⟪v,x⟫ • x
def east (i : Fin 3) : V := EuclideanSpace.single i (1:ℝ)
def Hess (f : Density) (x : V) (i j : Fin 3) : ℝ :=
  let u := tanProj x (east i)
  let v := tanProj x (east j)
  ⟪fderiv ℝ (gradient f) x u,v⟫ - ⟪gradient f x,x⟫ * ⟪u,v⟫
def lap (f : Density) (x : V) : ℝ := ∑ i, Hess f x i i
def qGrad (f : Density) (x : V) : ℝ := ‖tanProj x (gradient f x)‖^2
def hessNorm (f : Density) (x : V) : ℝ := ∑ i, ∑ j, (Hess f x i j)^2
def tangential (f : Density) (x : Sphere) : V :=
  gradient f x - ⟪gradient f x, (x : V)⟫ • (x : V)
def EvenSphere (f : Density) : Prop := ∀ x : Sphere, f (-(x : V)) = f x
def surf : Measure Sphere :=
  ((volume : Measure V).toSphere univ)⁻¹ • (volume : Measure V).toSphere
def squareLap (u : Density) : ℝ := ∫ x : Sphere, (lap u x)^2 ∂surf
def PositiveSphere (f : Density) : Prop :=
  (∀ x : Sphere, ContDiffAt ℝ ∞ f x) ∧ (∀ x : Sphere, 0 < f x)
abbrev Flow := ℝ → Density
abbrev Pair := Sphere × Sphere
def cosine (p : Pair) : ℝ := ⟪(p.1 : V), (p.2 : V)⟫
def heatAction (h : ℝ → Kernel) (f : Density) (t : ℝ) (x : Sphere) : ℝ :=
  ∫ z : Sphere, f z * h t (cosine (x,z)) ∂surf
def sMass (f : Density) : ℝ := ∫ x : Sphere, f x ∂surf
def logGrad (f : Density) := tangential (fun v => Real.log (f v))
def sFisher (f : Density) : ℝ := ∫ x : Sphere, ‖logGrad f x‖^2 * f x ∂surf
open Variation in
structure ClassicalHeat (f : Density) (F : Flow) : Prop where
  initial : F 0 = f
  action : ∀ t > 0, ∀ x : Sphere, F t x = heatAction heatKernel f t x
  normalized : ∀ t > 0, sMass (F t) = sMass f
  smooth : ∀ t > 0, PositiveSphere (F t)
  even : ∀ t > 0, EvenSphere (F t)
  cont : ContinuousOn (fun t => sFisher (F t)) (Ici 0)
  diff : ∀ t > 0, DifferentiableAt ℝ (fun r => sFisher (F r)) t
  weak : ∀ t > 0, ∀ φ : Density, Smooth φ →
    HasDerivAt (fun r => ∫ x : Sphere, φ x * F r x ∂surf)
      (∫ x : Sphere, φ x * lap (F t) x ∂surf) t
def HeatExistence : Prop := ∀ f, PositiveSphere f → EvenSphere f → ∃ F, ClassicalHeat f F
namespace Spectral
def eigenvalue (b : Kernel) (n : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (1 - legendre n (1 - 2*u)) * b (1 - 2*u)
end Spectral
def pairMeasure : Measure Pair := surf.prod surf
structure SphereAnalysis : Prop where
  evolution : HeatExistence
namespace Spectral
def psi (s t : ℝ) : ℝ :=
  (Real.Gamma (1 - s) / Real.Gamma (1 + s) *
    (Real.Gamma (Real.sqrt (t + 1 / 4) + 1 / 2 + s) /
      Real.Gamma (Real.sqrt (t + 1 / 4) + 1 / 2 - s)) - 1) / s
end Spectral
def pairCost (g : Pair → ℝ) (b : Kernel) (p : Pair) : ℝ := g p * b (cosine p)
def transport (u v x : V) : V := ⟪u,v⟫ • x - ⟪v,x⟫ • u
def cost (u v x y : V) : ℝ := ‖x‖^2 + ‖y‖^2 - 2 * ⟪y, transport u v x⟫
def jumpCost (f : Density) (p : Pair) : ℝ :=
  cost p.2 p.1 (logGrad f p.2) (logGrad f p.1) * f p.1 / 2
def jumpK (b : Kernel) (f : Density) : ℝ := ∫ p, pairCost (jumpCost f) b p ∂pairMeasure
def lambdaZero (s : ℝ) := 3 * Spectral.psi s 10 / Spectral.psi s 6
def hellCost (f : Density) (p : Pair) : ℝ :=
  (f p.2 - f p.1)^2 / (f p.2 + f p.1)
structure FinitePair (b : Kernel) (f : Density) : Prop where
  curvature : Integrable (pairCost (jumpCost f) b) pairMeasure
  hellinger : Integrable (pairCost (hellCost f) b) pairMeasure
def jumpH (b : Kernel) (f : Density) : ℝ := ∫ p, pairCost (hellCost f) b p ∂pairMeasure
def Certified (b : Kernel) (L : ℝ) : Prop :=
  ∀ f : Density, PositiveSphere f → EvenSphere f →
    FinitePair b f ∧ L * jumpH b f ≤ jumpK b f
def constants (b : Kernel) : Set ℝ := {L | 0 ≤ L ∧ Certified b L}
def best (b : Kernel) := sSup (constants b)
def rationalLower (s : ℝ) := (31 - 3*s + 2*s^2) / (3 * (3-s))
def AngularKernel (b : Kernel) : Prop :=
  Measurable b ∧ (∀ c ∈ Icc (-1:ℝ) 1, 0 ≤ b c) ∧
    IntegrableOn (fun c => (1-c^2)*b c) (Icc (-1:ℝ) 1)
structure Approximates (g : ℝ → Kernel) (b : Kernel) : Prop where
  angular : ∀ δ > 0, AngularKernel (g δ)
  even : ∀ δ > 0, ∀ x : ℝ, g δ (-x) = g δ x
  bounded : ∀ δ > 0, ∃ B : ℝ, ∀ x ∈ Ioo (-1:ℝ) 1, g δ x ≤ B
  monotone : ∀ x ∈ Ioo (-1:ℝ) 1, AntitoneOn (fun δ => g δ x) (Ioi 0)
  converge : ∀ x ∈ Ioo (-1:ℝ) 1, Tendsto (fun δ => g δ x) (𝓝[>] 0) (𝓝 (b x))
def symm (b : Kernel) : Kernel := fun c => (b c + b (-c)) / 2
def partialSymbol (s δ freq : ℝ) : ℝ :=
  ∫ t in Ioi δ, (1 - Real.exp (-t*freq)) * omegaWeight s t
def lambdaCut (s δ : ℝ) := 3 * partialSymbol s δ 10 / partialSymbol s δ 6
def scatteringRatio (s : ℝ) := s ^ (1 + 2*s) / (2:ℝ) ^ (2 - 2*s)
namespace Scatter
def s (p : ℝ) : ℝ := 1 / p
def impactSlope (p x : ℝ) : ℝ := (1 + (2*s p - 1)*x) / (1-x) ^ (1 + 2*s p)
def f (p t : ℝ) : ℝ := if t = 1 then p else (1 - t ^ p) / (1 - t)
def Q (p x t : ℝ) : ℝ := x * (1 + t) + (1 - x) * f p t
def angleDensity (p x t : ℝ) : ℝ := √x / (√(1 - t) * √(Q p x t))
def A (p x : ℝ) : ℝ := ∫ t in Ioo (0 : ℝ) 1, angleDensity p x t
def theta (p x : ℝ) : ℝ := π - 2 * A p x
def angleIntegral (p x : ℝ) : ℝ :=
  ∫ t in Ioo (0:ℝ) 1, 1 / (√(1-t) * √(Q p x t))
def slopeDensity (p x t : ℝ) : ℝ := f p t / (√(1 - t) * √(Q p x t) * Q p x t)
def slopeIntegral (p x : ℝ) : ℝ := ∫ t in Ioo (0 : ℝ) 1, slopeDensity p x t
def regularKernel (p x : ℝ) : ℝ :=
  impactSlope p x / (4 * sin (theta p x / 2) * (sinc (A p x) * angleIntegral p x) *
    slopeIntegral p x)
def angleParam (p : ℝ) : ℝ → ℝ := Function.invFunOn (theta p) (Ioo 0 1)
def cosParam (p c : ℝ) : ℝ := if c = -1 then 0 else angleParam p (arccos c)
def physicalKernel (p : ℝ) : Kernel := fun c => regularKernel p (cosParam p c)
end Scatter
open Scatter in
def collisionKernel (p : ℝ) : Kernel := (Ico (-1:ℝ) 1).indicator (physicalKernel p)
def ratioCut (p δ : ℝ) : Kernel :=
  fun c => symm (collisionKernel p) c / symm (sinePower (Scatter.s p)) c *
    symm (truncated (Scatter.s p) δ) c
namespace Scatter
def cutoffEdge (k : ℕ) : ℝ := 1 - 1 / (k:ℝ)
def powerKernel (σ : ℝ) : Kernel := fun c => ((1-c)/2) ^ (-1 - σ)
structure CutoffTime (p : ℝ) (g : ℝ → Kernel) (Lδ : ℝ → ℝ) (L : ℝ) (k : ℕ) (u : ℝ) : Prop where
  pos : 0 < u
  spectral : 99/100 * L ≤ Lδ u
  lower : ∀ c ∈ Icc (-1:ℝ) 1, 48/49 ≤ g u c
  away : ∀ c ∈ Icc (-1:ℝ) (cutoffEdge k), 48/49 * powerKernel (s p) c ≤ g u c
structure CutoffSchedule (p : ℝ) (g : ℝ → Kernel) (Lδ : ℝ → ℝ) (L : ℝ) (δ : ℕ → ℝ) : Prop where
  first : δ 1 = δ 2
  antitone : Antitone δ
  strict : StrictAntiOn δ (Ici 2)
  tendsto : Tendsto δ atTop (𝓝[>] 0)
  chosen : ∀ k, CutoffTime p g Lδ L (max k 2) (δ k)
def cLower (p : ℝ) : ℝ := if p ≤ 2 then 1 / (16*p) else 1 / (8*p^2)
def cUpper (p : ℝ) : ℝ :=
  if p ≤ 2 then p ^ (1 + 2*s p) * s p * (2 : ℝ) ^ (2 - 2*s p) / 16
  else p ^ ((5:ℝ)/2 + 2*s p) / 8
def rho (b : ℕ → Kernel) (k : ℕ) : ℝ := sInf (b k '' Icc (cutoffEdge k) 1)
structure CutoffProperties (p : ℝ) (g : ℝ → Kernel) (δ : ℕ → ℝ) (b : ℕ → Kernel) : Prop where
  first : b 1 = b 2
  continuous : ∀ k, ContinuousOn (b k) (Icc (-1) 1)
  bounded : ∃ m : ℝ, 0 < m ∧ ∀ k, ∃ M : ℝ, ∀ c ∈ Icc (-1:ℝ) 1, m ≤ b k c ∧ b k c ≤ M
  monotone : ∀ c ∈ Icc (-1:ℝ) 1, Monotone fun k => b k c
  agrees : ∀ k, 1 ≤ k → EqOn (b k) (physicalKernel p) (Icc (-1) (cutoffEdge k))
  comparison : ∀ k, ∀ c ∈ Icc (-1:ℝ) 1,
    cLower p * g (δ k) c ≤ b k c ∧ b k c ≤ 49/48 * cUpper p * g (δ k) c
  rho_mono : MonotoneOn (rho b) (Ici 1)
  rho_tendsto : Tendsto (rho b) atTop atTop
def cutoff (p : ℝ) (g : ℝ → Kernel) (δ : ℝ) : Kernel := fun c =>
  if c = 1 then 49/48 * cUpper p * g δ c
  else min (physicalKernel p c) (49/48 * cUpper p * g δ c)
end Scatter
namespace WeakSphere
def hellinger (b : Kernel) (f : Sphere → ℝ) (p : Pair) : ℝ :=
  (f p.2 - f p.1)^2 / (f p.2 + f p.1) * b (cosine p)
def H (b : Kernel) (f : Sphere → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (hellinger b f p) ∂pairMeasure
structure Sobolev (u : Sphere → ℝ) (g : Sphere → V) : Prop where
  value : MemLp u 2 surf
  grad : MemLp g 2 surf
  tangent : ∀ᵐ x ∂surf, ⟪g x, (x : V)⟫ = 0
  parts : ∀ (w : V) (φ : Density), ContDiff ℝ ∞ φ →
    (∫ x : Sphere, ⟪g x, w⟫ * φ x ∂surf) =
      -(∫ x : Sphere, u x * (⟪tangential φ x, w⟫ - 2 * ⟪w, (x : V)⟫ * φ x) ∂surf)
def curvature (b : Kernel) (f : Sphere → ℝ) (s : Sphere → V) (p : Pair) : ℝ :=
  cost p.2 p.1 (s p.2) (s p.1) * f p.1 / 2 * b (cosine p)
def K (b : Kernel) (f : Sphere → ℝ) (s : Sphere → V) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (curvature b f s p) ∂pairMeasure
def score (f : Sphere → ℝ) (g : Sphere → V) (x : Sphere) : V :=
  (2 / Real.sqrt (f x)) • g x
open Classical in
def weakK (b : Kernel) (f : Sphere → ℝ) : ℝ≥0∞ :=
  if h : ∃ g, Sobolev (fun x => Real.sqrt (f x)) g then K b f (score f h.choose) else ⊤
end WeakSphere
def strongConstant (s θ : ℝ) : ℝ := 1/1700 / (4 * (8:ℝ)^θ * (1-s))
def uniformConstant (s : ℝ) : ℝ := 1 / (54400*(1-s))
def ScaledBelow (r : ℝ) (b c : Kernel) : Prop :=
  ∀ᵐ p ∂pairMeasure, r * b (cosine p) ≤ c (cosine p)
structure Superlinear (s θ : ℝ) (f : Density) : Prop where
  strong : strongConstant s θ * (sMass f ^(-θ) * sFisher f ^(1+θ)) ≤ jumpK (sinePower s) f
  uniform : uniformConstant s * (sMass f ^(-θ) * sFisher f ^(1+θ)) ≤ jumpK (sinePower s) f
  general : ∀ b : Kernel, AngularKernel b → ∀ a > 0,
    ScaledBelow a (symm (sinePower s)) (symm b) →
    a * jumpK (sinePower s) f ≤ jumpK b f ∧
    a * uniformConstant s * (sMass f ^(-θ) * sFisher f ^(1+θ)) ≤ jumpK b f
  cutoff : ∀ δ ∈ Ioc (0:ℝ) (1/2), sFisher f / sMass f ≤ 4/δ →
    1/1700 / 64 * (sMass f ^(-θ) * sFisher f ^(1+θ)) ≤
      jumpK (symm (truncated s δ)) f
def B₂ (b : Kernel) : ℝ := (∫ c in Icc (-1:ℝ) 1, (1-c^2)*b c) / 2
inductive Collision where
  | boltzmann (b : Kernel)
  | landau
def post (v w : V) (σ : Sphere) : V :=
  (1/2 : ℝ) • (v+w) + (‖v-w‖/2) • (σ : V)
def jump (f : Density) (v w : V) (σ : Sphere) : ℝ :=
  f (post v w σ) * f (post v w (-σ)) - f v * f w
def normal (z : V) : V := ‖z‖⁻¹ • z
def angle (v w : V) (σ : Sphere) : ℝ := ⟪normal (v-w), (σ:V)⟫
def boltzIntegrand (γ : ℝ) (b : Kernel) (f : Density) (v : V) (p : V × Sphere) :=
  jump f v p.1 p.2 * ‖v-p.1‖ ^ γ * b (angle v p.1 p.2)
def boundedSymm (b : Kernel) (n : ℕ) : Kernel := fun c => min (symm b c) n
def BoltzmannAt (γ : ℝ) (b : Kernel) (f : Density) (v : V) (rhs : ℝ) : Prop :=
  let μ := (volume : Measure V).prod surf
  (∀ n : ℕ, Integrable (boltzIntegrand γ (boundedSymm b n) f v) μ) ∧
    Tendsto (fun n : ℕ => ∫ p, boltzIntegrand γ (boundedSymm b n) f v p ∂μ)
      atTop (𝓝 rhs)
def project (z u : V) : V := tanProj (normal z) u
def flux (γ : ℝ) (f : Density) (v w : V) : V :=
  ‖v-w‖ ^ (γ+2) • project (v-w) (f w • gradient f v - f v • gradient f w)
def divV (g : V → V) (v : V) : ℝ :=
  ∑ i, ⟪fderiv ℝ g v (east i), east i⟫
def LandauAt (γ : ℝ) (f : Density) (v : V) (rhs : ℝ) : Prop :=
  let A := fun u => ∫ w, flux γ f u w
  Integrable (flux γ f v) ∧ DifferentiableAt ℝ A v ∧ divV A v = rhs
def Collision.atVelocity (γ : ℝ) (f : Density) (v : V) (rhs : ℝ) : Collision → Prop
  | .boltzmann b => BoltzmannAt γ b f v rhs
  | .landau => LandauAt γ f v rhs
structure Classical (Q : Collision) (γ T : ℝ) (f : Flow) : Prop where
  positive : ∀ t ∈ Ioc 0 T, ∀ v, 0 < f t v
  smooth : ∀ t ∈ Ioc 0 T, ContDiff ℝ ∞ (f t)
  mass : ∀ t ∈ Ioc 0 T, (∫ v, f t v) = 1
  continuous : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ)
  pde : ∀ t ∈ Ioc 0 T, ∀ v, ∃ d : ℝ,
    HasDerivWithinAt (fun r => f r v) d (Ioc 0 T) t ∧ Q.atVelocity γ (f t) v d
def bracket (v : V) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
def DecayOnStrips (T : ℝ) (f : Flow) (k : ℕ) : Prop :=
  ∀ a c : ℝ, 0 < a → a ≤ c → c ≤ T → ∀ m : ℕ, ∃ C : ℝ,
    ∀ t ∈ Icc a c, ∀ v, bracket v ^ m * ‖iteratedFDeriv ℝ k (f t) v‖ ≤ C
def timeD (T : ℝ) (f : Flow) : Flow :=
  fun t v => derivWithin (fun r => f r v) (Ioc 0 T) t
def LiftRegularity (T : ℝ) (f : Flow) : Prop :=
  (∀ k ≤ 3, DecayOnStrips T f k) ∧ (∀ k ≤ 1, DecayOnStrips T (timeD T f) k)
def fisherInfo (g : V → V) : ℝ := 4 * ∫ v, ‖g v‖ ^ 2
def rootD (f : Density) : Density := fun x => Real.sqrt (f x)
namespace HolderLift
def fiber (f : Density) (x : V × ℝ) : Density := fun w =>
  f (x.1 + (x.2 / 2) • w) * f (x.1 - (x.2 / 2) • w)
def raw (γ : ℝ) (D : Density → ℝ) (f : Density) (x : V × ℝ) : ℝ :=
  x.2 ^ (γ - 2) * D (fiber f x) * x.2 ^ 2
end HolderLift
open HolderLift in
def RawLift (γ : ℝ) (D : Density → ℝ) (f : Flow) (a b : ℝ) : Prop :=
  ENNReal.ofReal (fisherInfo (gradient (rootD (f b)))) + ENNReal.ofReal (4 * Real.pi) *
    (∫⁻ t in Icc a b, ∫⁻ m : V, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (raw γ D (f t) (m,r))) ≤
    ENNReal.ofReal (fisherInfo (gradient (rootD (f a))))
namespace HolderLift
def boltzmannDefect (b : Kernel) (γ : ℝ) (g : Density) : ℝ :=
  2 * jumpK b g - γ ^ 2 / 2 * jumpH b g
end HolderLift
open HolderLift in
def BoltzmannLifting : Prop :=
  ∀ (γ L T : ℝ) (b : Kernel) (f : Flow), -3 ≤ γ → γ ≤ 1 →
    AngularKernel b → 0 < B₂ b → γ^2/4 ≤ L → Certified b L →
    Classical (.boltzmann b) γ T f → LiftRegularity T f →
    ∀ a c : ℝ, 0 < a → a ≤ c → c ≤ T → RawLift γ (boltzmannDefect b γ) f a c
namespace Holder
def weightedPower (γ θ : ℝ) (u : V × ℝ → ℝ) (x : V × ℝ) : ℝ :=
  x.2 ^ (γ - 2) * u x ^ (1 + θ)
def velocityPair (m : V) (r : ℝ) (σ : Sphere) : V × V :=
  (m + (r / 2) • (σ : V), m - (r / 2) • (σ : V))
def fiberMass (f : Density) (m : V) (r : ℝ) : ℝ :=
  ∫ σ, f (velocityPair m r σ).1 * f (velocityPair m r σ).2 ∂surf
def fiberAverage (f : Density) (A : V × V → ℝ) (x : V × ℝ) : ℝ :=
  (∫ σ, A (velocityPair x.1 x.2 σ) *
    (f (velocityPair x.1 x.2 σ).1 * f (velocityPair x.1 x.2 σ).2) ∂surf) /
    fiberMass f x.1 x.2
def pairScoreSq (f : Density) (z : V × V) : ℝ :=
  let U := gradient (fun v => Real.log (f v))
  ‖toLp 2 (crossProduct (ofLp (z.1 - z.2)) (ofLp (U z.1 - U z.2)))‖ ^ 2
def angularInfo (f : Density) : V × ℝ → ℝ :=
  fiberAverage f (fun z => 1 / 4 * pairScoreSq f z)
def centerRadius (z : V × V) : V × ℝ :=
  ((1 / 2 : ℝ) • (z.1 + z.2), ‖z.1 - z.2‖)
def fiberMeasure (f : Density) : Measure (V × ℝ) :=
  (volume.withDensity (fun z : V × V => ENNReal.ofReal (f z.1 * f z.2))).map centerRadius
end Holder
open Holder in
structure IntegratedLift (f : Flow) (a c γ θ K : ℝ) : Prop where
  space : ∀ᵐ t ∂volume.restrict (Icc a c),
    Integrable (weightedPower γ θ (angularInfo (f t))) (fiberMeasure (f t))
  time : IntegrableOn (fun t => ∫ x, weightedPower γ θ (angularInfo (f t)) x ∂fiberMeasure (f t))
    (Icc a c)
  bound : fisherInfo (gradient (rootD (f c))) + K *
    (∫ t in Icc a c, ∫ x, weightedPower γ θ (angularInfo (f t)) x ∂fiberMeasure (f t)) ≤
      fisherInfo (gradient (rootD (f a)))
def liftedFactor (A s θ γ L : ℝ) :=
  A * strongConstant s θ * ((4*L - γ^2)/(2*L))
namespace Holder
def boltzmannFactor (c₁ s γ Λ : ℝ) : ℝ :=
  c₁ * (1 / (54400 * (1 - s))) * ((4 * Λ - γ ^ 2) / (2 * Λ))
end Holder
def Collision.allowed (γ : ℝ) : Collision → Prop
  | .boltzmann b => -3 < γ ∧ γ ≤ 1 ∧ AngularKernel b ∧ 0 < B₂ b
  | .landau => -3 ≤ γ ∧ γ ≤ 1
structure BoltzmannRange (b : Kernel) (γ s A L : ℝ) : Prop where
  allowed : (Collision.boltzmann b).allowed γ
  exponent : 0 < s
  subunit : s < 1
  scale : 0 < A
  lower : ScaledBelow A (symm (sinePower s)) (symm b)
  margin : γ^2 / 4 < L
  cert : Certified b L
def SchwartzStrips (T : ℝ) (f : Flow) : Prop :=
  ∀ k : ℕ, DecayOnStrips T f k ∧ DecayOnStrips T (timeD T f) k ∧
    ContinuousOn (fun p : ℝ × V => iteratedFDeriv ℝ k (f p.1) p.2) (Ioc 0 T ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × V => iteratedFDeriv ℝ k (timeD T f p.1) p.2) (Ioc 0 T ×ˢ univ)
structure Normalized (f : Density) : Prop where
  nonneg : ∀ᵐ v, 0 ≤ f v
  mass : ∫ v, f v = 1
  meanInt : Integrable (fun v : V => f v • v)
  mean : ∫ v : V, f v • v = 0
  energy : ∫ v : V, ‖v‖ ^ 2 * f v = 3
def gauss (v : V) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)/2) * Real.exp (-(‖v‖^2)/2)
def entropy (f : Density) : ℝ := ∫ v, f v * Real.log (f v / gauss v)
structure PositiveTime (Q : Collision) (γ T H : ℝ) (f : Flow) : Prop where
  classical : Classical Q γ T f
  decay : SchwartzStrips T f
  normalized : ∀ t ∈ Ioc 0 T, Normalized (f t)
  entropy : ∀ t ∈ Ioc 0 T, entropy (f t) ≤ H
namespace Holder
def holderConstant (H₀ γ : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(2 - γ)) * (Real.exp (-H₀) / Real.sqrt 3) ^ 2
def boltzmannKappa (H₀ c₁ s γ Λ : ℝ) : ℝ :=
  boltzmannFactor c₁ s γ Λ * holderConstant H₀ γ
end Holder
def relativeInfo (f : Density) (g : V → V) : ℝ :=
  ∫ v, ‖(2:ℝ) • g v + Real.sqrt (f v) • v‖ ^ 2
def smoothInfo (f : Density) : ℝ :=
  relativeInfo f (gradient fun v => Real.sqrt (f v))
def moment (q : ℝ) (f : Density) : ℝ := ∫ v, ‖v‖ ^ q * f v
namespace Holder
def fisherRate (γ θ : ℝ) (f : Density) : ℝ :=
  smoothInfo f ^ (1 + θ) / moment ((2 - γ) / θ) f ^ θ
end Holder
def ClosedDecay (f : Flow) (T γ κ θ : ℝ) : Prop :=
  ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ T →
    IntegrableOn (fun t => Holder.fisherRate γ θ (f t)) (Icc u v) ∧
    smoothInfo (f v) + κ * (∫ t in Icc u v, Holder.fisherRate γ θ (f t)) ≤ smoothInfo (f u)
namespace Holder
def landauKappa (H₀ γ : ℝ) : ℝ :=
  min (40 - 2 * γ ^ 2) (1 / 2) * holderConstant H₀ γ
end Holder
structure EntropyLaw (f : Flow) (T H : ℝ) (D : ℝ → ℝ) : Prop where
  finite : Integrable (fun v => f 0 v * Real.log (f 0 v / gauss v))
  initial : entropy (f 0) ≤ H
  dissipation : ∀ t ∈ Ioc 0 T, IntegrableOn D (Ioc 0 t)
  nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ D t
  bound : ∀ t ∈ Ioc 0 T, entropy (f t) + (∫ u in Ioc 0 t, D u) ≤ entropy (f 0)
structure SmoothSolution (Q : Collision) (γ T H : ℝ) (f : Flow) (D : ℝ → ℝ) : Prop where
  classical : Classical Q γ T f
  decay : SchwartzStrips T f
  measurable : Measurable (Function.uncurry f)
  normalized : ∀ t ∈ Icc 0 T, Normalized (f t)
  entropy : EntropyLaw f T H D
namespace Povzner
abbrev Event := (V × V) × Sphere
def eventMeasure : Measure Event := (volume : Measure (V × V)).prod surf
def crossSection (γ : ℝ) (b : Kernel) (e : Event) :=
  ‖e.1.1-e.1.2‖ ^ γ * symm b (angle e.1.1 e.1.2 e.2)
def pairDensity (f : Density) (p : V × V) := f p.1 * f p.2
def pre (e : Event) := e.1
def after (e : Event) := (post e.1.1 e.1.2 e.2, post e.1.1 e.1.2 (-e.2))
def entropyIntegrand (γ : ℝ) (b : Kernel) (f : Density) (e : Event) :=
  crossSection γ b e * ((pairDensity f (pre e) - pairDensity f (after e)) *
    Real.log (pairDensity f (pre e) / pairDensity f (after e)))
def dissipation (γ : ℝ) (b : Kernel) (f : Density) :=
  (∫ e, entropyIntegrand γ b f e ∂eventMeasure) / 4
end Povzner
def boltzmannD (γ : ℝ) (b : Kernel) (f : Flow) : ℝ → ℝ :=
  fun t => Povzner.dissipation γ b (f t)
structure SmoothBoltzmann (b : Kernel) (γ T H : ℝ) (f : Flow) : Prop extends
    SmoothSolution (.boltzmann b) γ T H f (boltzmannD γ b f) where
  production : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    Integrable (Povzner.entropyIntegrand γ b (f t)) Povzner.eventMeasure
def weightMoment (q : ℝ) (f : Density) : ℝ := ∫ v, bracket v ^ q * f v
def MomentAtZero (f : Flow) (T q : ℝ) : Prop :=
  ContinuousWithinAt (fun r => weightMoment q (f r)) (Icc 0 T) 0
def initialOrder (γ s : ℝ) : ℝ := max 2 ((2-γ)/s)
def creationRate (γ s t : ℝ) :=
  if 0 ≤ γ then t ^ (-1 / s)
  else if s = 1 then (Real.log (1+t))⁻¹
  else ((1-s) / ((1+t) ^ (1-s) - 1)) ^ (1/s)
structure GaussianLandau (γ : ℝ) (f : Flow) : Prop where
  classical : ∀ T > 0, Classical .landau γ T f
  normalized : ∀ t ≥ 0, Normalized (f t)
  measurable : Measurable (Function.uncurry f)
  trace : ∀ᵐ v, Tendsto (fun t => f t v) (𝓝[≥] 0) (𝓝 (f 0 v))
  upper : ∀ T > 0, ∃ a > 0, ∃ C > 0, ∀ t ∈ Icc 0 T, ∀ v,
    f t v ≤ C * Real.exp (-(a * bracket v ^ (2:ℝ)))
namespace LandauMoment
abbrev pairs := (volume : Measure V).prod (volume : Measure V)
def pair (f : Density) (K : V → V → ℝ) (u : V × V) :=
  K u.1 u.2 * (f u.1 * f u.2)
end LandauMoment
def logD (f : Density) : Density := fun x => Real.log (f x)
namespace LandauMoment
def score (f : Density) (v w : V) :=
  project (v-w) (gradient (logD f) v - gradient (logD f) w)
def dissKernel (γ : ℝ) (f : Density) (v w : V) :=
  (1/2:ℝ) * ‖v-w‖^(γ+2) * ‖score f v w‖^2
def dissipation (γ : ℝ) (f : Density) :=
  ∫ u, pair f (dissKernel γ f) u ∂pairs
end LandauMoment
def landauD (γ : ℝ) (f : Flow) : ℝ → ℝ := fun t => LandauMoment.dissipation γ (f t)
structure LandauTheory : Prop where
  cauchy : ∀ γ ∈ Icc (-3:ℝ) 0, ∀ g : Density, Normalized g → ContDiff ℝ ∞ g →
    (∃ c > 0, ∀ v, c * gauss v ≤ g v) → (∃ C > 0, ∀ v, g v ≤ C * gauss v) →
    ∃ f : Flow, f 0 = g ∧ GaussianLandau γ f
  regularity : ∀ γ ∈ Icc (-3:ℝ) 0, ∀ f : Flow, GaussianLandau γ f →
    ∀ T > 0, SchwartzStrips T f
  entropy : ∀ γ ∈ Icc (-3:ℝ) 0, ∀ f : Flow, GaussianLandau γ f →
    ContinuousWithinAt (fun t => Fisher.entropy (f t)) (Ici 0) 0 →
    ∀ T > 0, SchwartzStrips T f → EntropyLaw f T (Fisher.entropy (f 0)) (landauD γ f)
def FiniteMoment (q : ℝ) (f : Density) := Integrable (fun v => bracket v ^ q * f v)
structure RoughData (g : Density) (q H : ℝ) : Prop where
  normalized : Normalized g
  finite : FiniteMoment q g
  log : Integrable (fun v => g v * Real.log (1 + g v))
  entropy_le : entropy g ≤ H
namespace RoughInfo
abbrev LOne := Lp ℝ 1 (volume : Measure V)
end RoughInfo
namespace InitApprox
structure Prepared (g : Density) : Prop where
  normalized : Normalized g
  smooth : ContDiff ℝ ∞ g
  lower : ∃ c : ℝ, 0 < c ∧ ∀ v, c * gauss v ≤ g v
  upper : ∃ C : ℝ, 0 < C ∧ ∀ v, g v ≤ C * gauss v
  tail : ∃ c : ℝ, 0 < c ∧ HasCompactSupport (g - c • gauss)
structure Recovery (F : Density) (G : ℕ → Density) : Prop where
  base : Integrable F
  integrable : ∀ n, Integrable (G n)
  integral : Tendsto (fun n => ∫ v, G n v) atTop (𝓝 (∫ v, F v))
  distance : Tendsto (fun n => ∫ v, |G n v - F v|) atTop (𝓝 0)
def entropyDensity (f : Density) : Density := fun v => f v * Real.log (f v / gauss v)
structure GaussianWeight (w : Density) : Prop where
  cont : Continuous w
  integrable : Integrable (fun v => w v * gauss v)
  bounded : ∃ C : ℝ, ∀ v, ‖w v * gauss v‖ ≤ C
def weightError (w : Density) : ℝ :=
  3 * |∫ v, w v * gauss v| + 4 * (⨆ v, ‖w v * gauss v‖)
structure Approximation (f : Density) (g : ℕ → Density) : Prop where
  normalized : Normalized f
  prepared : ∀ n, Prepared (g n)
  pointwise : ∀ᵐ v, Tendsto (fun n => g n v) atTop (𝓝 (f v))
  entropy_recovery : Recovery (entropyDensity f) (fun n => entropyDensity (g n))
  weighted : ∀ {w : Density}, GaussianWeight w → Integrable (fun v => w v * f v) →
    Recovery (fun v => w v * f v) (fun n v => w v * g n v)
  moment_bound : ∀ {w : Density}, GaussianWeight w → (∀ v, 0 ≤ w v) →
    Integrable (fun v => w v * f v) → ∀ n, (∫ v, w v * g n v) ≤
      (∫ v, w v * f v) + weightError w
end InitApprox
abbrev SmoothLandau (γ T H : ℝ) (f : Flow) := SmoothSolution .landau γ T H f (landauD γ f)
structure GlobalLandau (γ H : ℝ) (f : Flow) : Prop where
  solution : ∀ T > 0, SmoothLandau γ T H f
  trace : ∀ ψ : Density, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ContinuousWithinAt (fun t => ∫ v, ψ v * f t v) (Ici 0) 0
  moments : ∀ T > 0, ∀ q : ℝ, 2 ≤ q →
    Integrable (fun v => bracket v ^ q * f 0 v) → MomentAtZero f T q
namespace RoughInfo
def energy (f : Density) : Density := fun v => ‖v‖ ^ 2 * f v
structure StrongOn (F : ℕ → Flow) (k : ℕ → ℕ) (u : ℝ → LOne) (S : Set ℝ) : Prop where
  continuous : ContinuousOn u S
  normalized : ∀ t ∈ S, Normalized (u t : Density)
  uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ S,
    lpNorm (F (k n) t - (u t : Density)) 1 volume < ε ∧
    lpNorm (energy (F (k n) t) - energy (u t)) 1 volume < ε
end RoughInfo
def WeakGrad (u : Density) (g : V → V) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable g volume ∧
  ∀ (w : V) (φ : Density), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ v, ⟪g v, w⟫ * φ v) = -(∫ v, u v * (fderiv ℝ φ v) w)
def RootGrad (f : Density) (g : V → V) : Prop :=
  WeakGrad (fun v => Real.sqrt (f v)) g ∧ MemLp g 2 volume
namespace Sobolev
def sobolevConstant : ℝ :=
  1 + (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure V) 2 : ℝ≥0)
end Sobolev
namespace RoughInfo
open Sobolev in
structure Estimate (f : Density) (G : V → V) (Φ : ℝ) : Prop where
  rootGrad : RootGrad f G
  info_int : Integrable (fun v => ‖(2 : ℝ) • G v + Real.sqrt (f v) • v‖ ^ 2)
  info_le : relativeInfo f G ≤ Φ
  l3_mem : MemLp f 3 volume
  l3_le : lpNorm f 3 volume ≤ (1/4 : ℝ) * sobolevConstant ^ 2 * (3 + relativeInfo f G)
end RoughInfo
def Rate (F : ℕ → Flow) (t y : ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ᶠ n in atTop, smoothInfo (F n t) ≤ c n) ∧ Tendsto c atTop (𝓝 y)
open RoughInfo in
structure FisherLimit (F : ℕ → Flow) (k : ℕ → ℕ) (u : ℝ → LOne)
    (G : ℝ → V → V) (φ : ℝ → ℝ) : Prop where
  index : StrictMono k
  continuous : ContinuousOn u (Ioi 0)
  strips : ∀ a b, 0 < a → a ≤ b → StrongOn F k u (Icc a b)
  pointwise : ∀ t > 0, ∀ᵐ v, Tendsto (fun n => F (k n) t v) atTop (𝓝 (u t v))
  normalized : ∀ t > 0, Normalized (u t : Density)
  estimate : ∀ t > 0, Estimate (u t) (G t) (φ t)
  pass : ∀ t > 0, ∀ y : ℝ, Rate F t y → relativeInfo (u t) (G t) ≤ y
def creationBound (γ s K : ℝ) (g : Density) (t : ℝ) :=
  K * (1 + weightMoment (initialOrder γ s) g) * creationRate γ s t
abbrev WeakCollision := Density → Density → ℝ
abbrev WeakDissipation := Density → (V → V) → ℝ≥0∞
namespace WeakTime
open RoughInfo in
def patch (f₀ : Density) (u : ℝ → LOne) : Flow :=
  fun t => if t = 0 then f₀ else (u t : Density)
end WeakTime
namespace RoughInfo
def pairing (f φ : Density) : ℝ := ∫ v, φ v * f v
end RoughInfo
open RoughInfo WeakTime in
structure WeakEvolution (g : Density) (u : ℝ → LOne) (G : ℝ → V → V)
    (R : WeakCollision) (D : WeakDissipation) (φ : ℝ → ℝ) : Prop where
  normalized : ∀ t ≥ 0, Normalized (patch g u t)
  weak : ∀ ψ : Density, MemLp ψ ⊤ volume →
    ContinuousOn (fun t => pairing (patch g u t) ψ) (Ici 0)
  strong : ContinuousOn u (Ioi 0)
  representative : ∃ f : Flow, Measurable (Function.uncurry f) ∧
    ∀ t > 0, f t =ᵐ[volume] (u t : Density)
  estimate : ∀ t > 0, Estimate (u t) (G t) (φ t)
  finite : ∀ t > 0, Integrable (fun v => u t v * Real.log (u t v / gauss v))
  entropy_bound : ∀ T > 0, ENNReal.ofReal (entropy (u T)) +
    (∫⁻ t in Ioc 0 T, D (u t) (G t)) ≤ ENNReal.ofReal (entropy g)
  equation : ∀ T > 0, ∀ ψ : Density, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    IntegrableOn (fun t => R ψ (u t)) (Ioc 0 T) ∧
    IntegrableOn (fun t => (R ψ (u t))^2) (Ioc 0 T) ∧
    pairing (u T) ψ - pairing g ψ = ∫ t in Ioc 0 T, R ψ (u t)
namespace LandauTail
def direction (ψ : Density) (w v : V) :=
  let z := v-w
  let U := gradient ψ v - gradient ψ w
  ‖z‖^2 • U - ⟪U,z⟫ • z
end LandauTail
namespace LandauPass
open LandauTail in
def increment (ψ : Density) (p : V × V) : ℝ :=
  divV (direction ψ p.2) p.1
def integrand (ψ : Density) (γ : ℝ) (f : Density) (p : V × V) : ℝ :=
  ‖p.1 - p.2‖ ^ γ * increment ψ p * f p.1 * f p.2
open LandauMoment in
def roughCollision (ψ : Density) (γ : ℝ) (f : Density) : ℝ :=
  ∫ p, integrand ψ γ f p ∂pairs
end LandauPass
def landauCollision (γ : ℝ) : WeakCollision := fun ψ f => LandauPass.roughCollision ψ γ f
namespace WeakLandau
def pairGrad (u : Density) (G : V → V) (p : V × V) : V :=
  u p.2 • G p.1 - u p.1 • G p.2
end WeakLandau
namespace Sobolev
def root (f : Density) : Density := fun v => Real.sqrt (f v)
end Sobolev
namespace WeakLandau
open Sobolev LandauMoment in
def production (γ : ℝ) (f : Density) (G : V → V) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (2 * ‖p.1 - p.2‖ ^ (γ+2) *
    ‖project (p.1 - p.2) (pairGrad (root f) G p)‖ ^ 2) ∂pairs
end WeakLandau
open RoughInfo in
structure LandauSolution (γ H K : ℝ) (g : Density) (F : ℕ → Flow)
    (u : ℝ → LOne) (G : ℝ → V → V) : Prop where
  initial : InitApprox.Approximation g (fun n => F n 0)
  sequence : ∀ n, GlobalLandau γ (H+1) (F n)
  limit : ∃ k, FisherLimit F k u G (creationBound γ 1 K g)
  solution : WeakEvolution g u G (landauCollision γ)
    (WeakLandau.production γ) (creationBound γ 1 K g)
namespace Representative
def SameSymm (b d : Kernel) : Prop :=
  symm b =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] symm d
end Representative
open Representative in
structure KernelVersions (b : Kernel) (s : ℝ) : Prop where
  symmetric : ∃ d : Kernel, AngularKernel d ∧ SameSymm b d ∧ symm d = d ∧
    ∃ a > 0, ∃ c > 0, ∀ θ ∈ Ioo (0:ℝ) Real.pi,
      a * Real.sin θ ^ (-2-2*s) ≤ d (Real.cos θ) ∧
      d (Real.cos θ) ≤ c * Real.sin θ ^ (-2-2*s)
  angular : ∃ d : Kernel, AngularKernel d ∧ SameSymm b d ∧
    ∃ a > 0, ∃ c > 0, ∀ θ ∈ Ioc (0:ℝ) Real.pi,
      a * θ ^ (-2-2*s) ≤ d (Real.cos θ) ∧ d (Real.cos θ) ≤ c * θ ^ (-2-2*s)
  jacobian : ∃ d : Kernel, AngularKernel d ∧ SameSymm b d ∧
    ∃ a > 0, ∃ c > 0, ∀ θ ∈ Ioo (0:ℝ) Real.pi,
      a * θ ^ (-1-2*s) ≤ d (Real.cos θ) * Real.sin θ ∧
      d (Real.cos θ) * Real.sin θ ≤ c * θ ^ (-1-2*s)
structure InitialControl (f : Flow) : Prop where
  initial : ∀ᵐ v, Tendsto (fun t => f t v) (𝓝[≥] 0) (𝓝 (f 0 v))
  continuous : ∀ᶠ t in 𝓝[≥] (0:ℝ), Continuous (f t)
  positive : ∀ᶠ t in 𝓝[≥] (0:ℝ), ∀ v, 0 < f t v
  bounded : ∀ q : ℝ, 0 ≤ q → ∃ C : ℝ, ∀ᶠ t in 𝓝[≥] (0:ℝ),
    ∀ v, bracket v ^ q * f t v ≤ C
structure RegularBoltzmann (b : Kernel) (γ T : ℝ) (f : Flow) : Prop where
  classical : Classical (.boltzmann b) γ T f
  decay : SchwartzStrips T f
  normalized : ∀ t ∈ Icc 0 T, Normalized (f t)
structure ContinuationBounds (f : Flow) (γ s T : ℝ) : Prop where
  conserved : ∀ t ∈ Ico (T/2) T, Normalized (f t)
  moments : ∀ q ≥ 1, ∃ C, ∀ t ∈ Ico (T/2) T,
    FiniteMoment q (f t) ∧ weightMoment q (f t) ≤ C
  weighted : ∃ p : ℝ, max 1 (3 / (3 + γ + 2*s)) < p ∧ p < 3 ∧
    ∀ k : ℝ, 1 ≤ k → ∃ C, ∀ t ∈ Ico (T/2) T,
      Integrable (fun v => bracket v ^ k * f t v ^ p) ∧
      (∫ v, bracket v ^ k * f t v ^ p) ≤ C
def BoltzmannTheory : Prop :=
  ∀ (b : Kernel) (γ s : ℝ), γ ∈ Ioo (-3:ℝ) 0 → s ∈ Ioo (0:ℝ) 1 →
    -2 < γ + 2*s → AngularKernel b → KernelVersions b s →
    ∀ g : Density, Normalized g → ContDiff ℝ ∞ g →
      (∃ c > 0, ∀ v, c * gauss v ≤ g v) →
      (∃ d > 0, ∀ v, ‖v‖ ≤ 1 → d ≤ g v) →
      (∀ q > (0:ℝ), ∃ C : ℝ, ∀ v, ‖bracket v ^ q * g v‖ ≤ C) →
      (∃ c : ℝ, 0 < c ∧ HasCompactSupport (g - c • gauss)) →
      ∃ f : Flow, f 0 = g ∧ Measurable (Function.uncurry f) ∧ InitialControl f ∧
        ((∀ T > 0, RegularBoltzmann b γ T f) ∨
          ∃ S > 0, (∀ T ∈ Ioo 0 S, RegularBoltzmann b γ T f) ∧
            ¬ ContinuationBounds f γ s S)
def PowerComparison (b : Kernel) (s A B : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ ∀ᵐ x ∂volume.restrict (Ioo (-1:ℝ) 1),
    A * symm (sinePower s) x ≤ symm b x ∧ symm b x ≤ B * symm (sinePower s) x
structure GlobalBoltzmann (b : Kernel) (γ H : ℝ) (f : Flow) : Prop where
  solution : ∀ T > 0, SmoothBoltzmann b γ T H f
  control : InitialControl f
namespace Representative
def perturb (b : Kernel) (η : ℝ) : Kernel :=
  fun x => b x + η * sinePower (3 / 4) x
end Representative
def inverseIndex (j : ℕ → ℕ) (n : ℕ) := 1 / (j n : ℝ)
def topOrder (s : ℝ) (n : ℕ) : ℝ := 2/s + n
def errorScale (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
structure MaxwellSchedule (b : Kernel) (s A L : ℝ) (g : ℕ → Density) (j : ℕ → ℕ) : Prop where
  strict : StrictMono j
  positive : ∀ n, 0 < inverseIndex j n
  limit : Tendsto (fun n => -inverseIndex j n) atTop (𝓝 0)
  small : ∀ n, inverseIndex j n < s/2 ∧ inverseIndex j n < 1/2
  range : ∀ n, BoltzmannRange b (-inverseIndex j n) s A L
  shift : ∀ n q, 2/s ≤ q → q ≤ topOrder s n → inverseIndex j n * (1+q) ≤ 1
  control : ∀ (n : ℕ) (q : ℝ), 2/s ≤ q → q ≤ topOrder s n →
    ∀ {T H : ℝ} {f : Flow}, T ≤ n → f 0 = g n →
      SmoothBoltzmann b (-inverseIndex j n) T H f → MomentAtZero f T (topOrder s n + 1) →
      ∀ t ∈ Ioc 0 T,
        inverseIndex j n * (1+q) * weightMoment (q+1) (f t) ≤ errorScale n
open Representative in
structure BoltzmannSequence (b : Kernel) (γ s A L H : ℝ) (g : Density)
    (F : ℕ → Flow) (p η : ℕ → ℝ) : Prop where
  initial : InitApprox.Approximation g (fun n => F n 0)
  kinetic : ∀ n, p n ∈ Ioo (-3:ℝ) 0
  limit : Tendsto p atTop (𝓝 γ)
  small : ∀ n, η n ∈ Icc (0:ℝ) 1
  vanishing : Tendsto η atTop (𝓝 0)
  classical : ∀ n, GlobalBoltzmann (perturb b (η n)) (p n) H (F n)
  cases : (γ < 0 ∧ ∀ n, p n = γ) ∨
    (γ = 0 ∧ (∀ n, η n = 0) ∧ ∃ j, MaxwellSchedule b s A L (fun n => F n 0) j ∧
      ∀ n, p n = -inverseIndex j n)
namespace BoltzTest
def testSum (ψ : Density) (z : V × V) := ψ z.1 + ψ z.2
open Povzner in
def change (ψ : Density) (e : Event) := testSum ψ (after e) - testSum ψ (pre e)
end BoltzTest
namespace BoltzLift
def onSphere (U : V ≃ₗᵢ[ℝ] V) (ξ : Sphere) : Sphere :=
  ⟨U ξ, by simp⟩
def turn (ξ : Sphere) : Sphere → Sphere :=
  onSphere (Submodule.reflection (Submodule.span ℝ {(ξ : V)}))
end BoltzLift
namespace Povzner
lemma norm_normal {z : V} (hz : ‖z‖ ≠ 0) : ‖normal z‖ = 1 := by
  rw [normal, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hz]
def incoming (z : V) (wdir : Sphere) : Sphere :=
  ⟨if ‖z‖ = 0 then (wdir:V) else normal z, by
    split
    · exact wdir.property
    · exact Metric.mem_sphere.mpr ((dist_zero_right _).trans (norm_normal (by assumption)))⟩
def axis (v w : V) := incoming (v-w) ⟨east 0, by simp [east]⟩
end Povzner
namespace BoltzTest
open Povzner in
def pole (z : V × V) : Sphere := axis z.1 z.2
def azimuth (ψ : Density) (z : V × V) (σ : Sphere) :=
  (change ψ (z,σ) + change ψ (z,BoltzLift.turn (pole z) σ)) / 4
def A (b : Kernel) (ψ : Density) (z : V × V) : ℝ :=
  ∫ σ, azimuth ψ z σ * symm b (cosine (pole z, σ)) ∂surf
def integrand (γ : ℝ) (b : Kernel) (ψ f : Density) (z : V × V) :=
  ‖z.1-z.2‖ ^ γ * A b ψ z * f z.1 * f z.2
end BoltzTest
namespace BoltzPass
open BoltzTest in
def collision (γ : ℝ) (b : Kernel) (ψ f : Density) : ℝ :=
  ∫ z, integrand γ b ψ f z
end BoltzPass
def extendedProduction (x y : ℝ) : ℝ≥0∞ :=
  if (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y = 0) then ⊤
  else ENNReal.ofReal ((x-y) * Real.log (x/y))
open Povzner in
def boltzProduction (γ : ℝ) (b : Kernel) (f : Density) : ℝ≥0∞ :=
  (∫⁻ e, ENNReal.ofReal (crossSection γ b e) *
    extendedProduction (pairDensity f (pre e)) (pairDensity f (after e)) ∂eventMeasure) / 4
def boltzmannProduction (γ : ℝ) (b : Kernel) : WeakDissipation :=
  fun f _ => boltzProduction γ b f
open RoughInfo in
structure BoltzmannSolution (b : Kernel) (γ s A L H K : ℝ) (g : Density)
    (F : ℕ → Flow) (u : ℝ → LOne) (G : ℝ → V → V) : Prop where
  sequence : ∃ p η, BoltzmannSequence b γ s A L (H+1) g F p η
  limit : ∃ k, FisherLimit F k u G (creationBound γ s K g)
  solution : WeakEvolution g u G (BoltzPass.collision γ b)
    (boltzmannProduction γ b) (creationBound γ s K g)
def decayRate (γ q t : ℝ) :=
  if 0 ≤ γ then (1+t) ^ (-q / (2-γ))
  else (1+t) ^ (-(q-(2-γ)) / (2-γ))
def FiniteExponential (β a : ℝ) (f : Density) : Prop :=
  Integrable (fun v => Real.exp (a * bracket v ^ β) * f v)
def expMoment (β a : ℝ) (f : Density) : ℝ :=
  ∫ v, Real.exp (a * bracket v ^ β) * f v
structure CDHBounds : Prop where
  moderate : ∀ γ β a : ℝ, -2 ≤ γ → γ < 0 → 0 < β → 0 < a →
    (β < 2 ∨ (β = 2 ∧ a < 1/(2*Real.exp 1))) → ∃ C > 0, ∀ (f : Flow) (H : ℝ),
      GlobalLandau γ H f → FiniteExponential β a (f 0) → ∀ t > 0,
        FiniteExponential β a (f t) ∧
        expMoment β a (f t) ≤ expMoment β a (f 0) + C * (if β+γ < 0 then t else 1)
  verySoft : ∀ γ β a H : ℝ, -3 ≤ γ → γ < -2 → 0 < β → β < (γ+4)/|γ+1| → 0 < a →
    ∃ C > 0, ∀ f : Flow, GlobalLandau γ H f → FiniteExponential β a (f 0) → ∀ t > 0,
      FiniteExponential β a (f t) ∧
      expMoment β a (f t) ≤ C * expMoment β a (f 0) + C * t
def Automatic (γ β : ℝ) : Prop :=
  -3 ≤ γ ∧ γ < 0 ∧ 0 < β ∧
    ((-2 ≤ γ ∧ β < 2) ∨ (γ < -2 ∧ β < (γ+4)/|γ+1|))
namespace Decay
structure ExpEnvelope (f : Flow) (β a E₀ : ℝ) : Prop where
  measurable : Measurable (fun z : Ioi (0 : ℝ) × V => f z.1 z.2)
  normalized : ∀ τ > 0, Normalized (f τ)
  integrable : ∀ τ > 0, Integrable (fun v => Real.exp (a * bracket v ^ β) * f τ v)
  bound : ∀ τ > 0, expMoment β a (f τ) ≤ E₀ * (1 + τ)
end Decay

open Holder HolderLift RoughInfo WeakSphere

/-- Theorem 3.4(c). For 0 < s < 1, heat subordination and pointwise convergence
hold for cosines in [−1,1). The truncations are smooth on the closed interval
for positive cutoff and tend to infinity at the forward pole. -/
theorem sine_mixture {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : SineMixture s := by sorry

/-- Theorem 3.4(d). For 0 < s < 1, given SphereAnalysis, the spectral bound
holds for smooth, strictly positive, even sphere data. The even parts of
the heat cutoffs approximate the even part of the kernel. -/
theorem SphereAnalysis.sine_spectral_bounds {s : ℝ} (h : SphereAnalysis) (hs : 0 < s) (hs1 : s < 1) :
    (∀ f, PositiveSphere f → EvenSphere f →
      Spectral.psi s 10 / 2 * sFisher f ≤ jumpK (sinePower s) f) ∧
    lambdaZero s ≤ best (sinePower s) ∧ rationalLower s ≤ lambdaZero s ∧
    3 < rationalLower s ∧
    Approximates (fun d => symm (truncated s d)) (symm (sinePower s)) ∧
    (∀ d > 0, 3 < lambdaCut s d ∧ lambdaCut s d ≤ best (symm (truncated s d))) ∧
    Tendsto (lambdaCut s) (𝓝[>] 0) (𝓝 (lambdaZero s)) := by sorry

/-- Theorem 3.5(a). For every physical exponent p + 1 with p > 1,
both the kernel and its even part satisfy the two-sided power comparison
at every interior cosine. Both comparison coefficients are positive. -/
theorem Main.physical_comparison {p : ℝ} (hp : 1 < p) :
    0 < Scatter.cLower p ∧ 0 < Scatter.cUpper p ∧
    ∀ c ∈ Ioo (-1:ℝ) 1,
      Scatter.cLower p * sinePower (Scatter.s p) c ≤ collisionKernel p c ∧
      collisionKernel p c ≤ Scatter.cUpper p * sinePower (Scatter.s p) c ∧
      Scatter.cLower p * symm (sinePower (Scatter.s p)) c ≤ symm (collisionKernel p) c ∧
      symm (collisionKernel p) c ≤ Scatter.cUpper p * symm (sinePower (Scatter.s p)) c := by sorry

/-- Theorem 3.5(b). For 1 < p ≤ 4/3, given SphereAnalysis, the physical
kernel has a strict margin. Bounded even kernels approximate its even
part monotonically off the poles. -/
theorem SphereAnalysis.physical_soft_bounds {p : ℝ} (h : SphereAnalysis) (hp : 1 < p) (hpr : p ≤ 4/3) :
    scatteringRatio (Scatter.s p) * lambdaZero (Scatter.s p) ≤ best (collisionKernel p) ∧
    25/24 * ((1-4*Scatter.s p)^2/4) ≤ scatteringRatio (Scatter.s p) * lambdaZero (Scatter.s p) ∧
    (1-4*Scatter.s p)^2/4 < 25/24 * ((1-4*Scatter.s p)^2/4) ∧
    Approximates (ratioCut p) (symm (collisionKernel p)) ∧
    ENNReal.ofReal (25/24*((1-4*Scatter.s p)^2/4)) ≤
      Filter.liminf (fun d => ENNReal.ofReal (best (ratioCut p d))) (𝓝[>] 0) := by sorry

/-- Theorem 3.5(c). For 1 < p ≤ 4/3, given SphereAnalysis, the unsymmetrized
cutoff bounds hold for every integrable sphere density which is
nonnegative and even almost everywhere, including the zero density. -/
theorem SphereAnalysis.physical_weak {p : ℝ} (h : SphereAnalysis)
    (hp : 1 < p) (hp' : p ≤ 4/3) :
    let g := truncated (Scatter.s p)
    let threshold := (1-4*Scatter.s p)^2 / 4
    threshold < 99/98 * threshold ∧
    ∃ d : ℕ → ℝ, Scatter.CutoffSchedule p g (lambdaCut (Scatter.s p)) (lambdaZero (Scatter.s p)) d ∧
      Scatter.CutoffProperties p g d (fun k => Scatter.cutoff p g (d k)) ∧
      ∀ k, let b := Scatter.cutoff p g (d k)
           99/98 * threshold ≤ best b ∧ Certified b (best b) ∧
           ∀ f : Sphere → ℝ, Integrable f surf → 0 ≤ᵐ[surf] f →
            (∀ᵐ x ∂surf, f (-x) = f x) → H b f ≠ ⊤ ∧
            ENNReal.ofReal (best b) * H b f ≤ weakK b f := by sorry

/-- Theorem 4.1. Assume HeatExistence, 0 < θ ≤ s < 1 and smooth positive
even data on the sphere. Transfer uses a positive lower comparison of
the even angular kernels. The cutoff estimate requires 0 < δ ≤ 1/2
and Fisher information divided by mass at most 4/δ. -/
theorem Main.angular_theorem {f : Density} (e : HeatExistence) {s θ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hθ : 0 < θ) (hθs : θ ≤ s)
    (hf : PositiveSphere f) (he : EvenSphere f) : Superlinear s θ f := by sorry

/-- Theorem 4.4(a). For −3 ≤ γ ≤ 1 and a nonnegative measurable angular
kernel with positive finite second moment, assume a certificate at
L ≥ γ²/4. The integrated inequality holds for classical positive unit-mass
solutions with LiftRegularity on intervals 0 < a ≤ c ≤ T. -/
theorem boltzmann_lifting : BoltzmannLifting := by sorry

/-- Theorem 4.4(b). Assume SphereAnalysis, −3 ≤ γ ≤ 1, 0 < θ ≤ s < 1, a
measurable nonnegative angular kernel with positive finite second moment,
a positive lower comparison with the even sine power and a certificate at
L > γ²/4. Both bounds hold on 0 < a ≤ c ≤ T for a classical positive
unit-mass solution with LiftRegularity. -/
theorem boltzmann_lift_power {b : Kernel} {T γ s A L θ a c : ℝ} {f : Flow} (h : SphereAnalysis)
    (hγ : -3 ≤ γ) (h₁ : γ ≤ 1) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hs : 0 < s) (hs1 : s < 1) (hA : 0 < A)
    (hlo : ScaledBelow A (symm (sinePower s)) (symm b))
    (hL : γ^2/4 < L) (hcert : Certified b L)
    (hf : Classical (.boltzmann b) γ T f) (hd : LiftRegularity T f)
    (ha : 0 < a) (hac : a ≤ c) (hcT : c ≤ T) (hθ : 0 < θ) (hθs : θ ≤ s) :
    IntegratedLift f a c γ θ (liftedFactor A s θ γ L) ∧
    IntegratedLift f a c γ θ (boltzmannFactor A s γ L) := by sorry

/-- Theorem 5.2(a). Assume SphereAnalysis and BoltzmannRange, including
−3 < γ ≤ 1, 0 < s < 1, positive finite second angular moment, the
positive lower comparison and strict certificate. For 0 < θ ≤ s the
integrated inequality holds on 0 < u ≤ v ≤ T for a classical normalized
positive solution with Schwartz strip bounds and entropy ceiling H. -/
theorem boltzmann_ode {b : Kernel} {T H γ s A L θ : ℝ} {f : Flow} (hg : SphereAnalysis) (hr : BoltzmannRange b γ s A L)
    (hf : PositiveTime (.boltzmann b) γ T H f) (hθ : 0 < θ) (hθs : θ ≤ s) :
    0 < boltzmannKappa H A s γ L ∧ ClosedDecay f T γ (boltzmannKappa H A s γ L) θ := by sorry

/-- Theorem 5.2(b). For −3 ≤ γ ≤ 1 and 0 < θ ≤ 1, the integrated Landau
inequality holds on 0 < u ≤ v ≤ T for a classical normalized positive
solution with Schwartz strip bounds and entropy ceiling H. -/
theorem Main.landau_ode {γ θ T H : ℝ} {f : Flow} (hγ : γ ∈ Icc (-3:ℝ) 1)
    (h : PositiveTime .landau γ T H f) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    0 < landauKappa H γ ∧ ClosedDecay f T γ (landauKappa H γ) θ := by sorry

/-- Theorem 6.2(a). Assume SphereAnalysis and BoltzmannRange, with −3 < γ ≤ 1,
0 < s < 1, positive finite second angular moment, positive lower comparison
and strict certificate. At 0 < t ≤ T, smooth normalized positive Boltzmann
solutions with Schwartz strip bounds, the entropy law, almost-everywhere
finite production and continuous initial moment of order max(2,(2−γ)/s)
satisfy the creation estimate without initial Fisher control. -/
theorem boltzmann_creation {b : Kernel} {γ s A L : ℝ} (hg : SphereAnalysis) (hr : BoltzmannRange b γ s A L) (H : ℝ) :
    ∃ K > 0, ∀ {T : ℝ} {f : Flow}, SmoothBoltzmann b γ T H f →
      MomentAtZero f T (initialOrder γ s) → ∀ t ∈ Ioc 0 T,
      smoothInfo (f t) ≤ K * (1 + weightMoment (initialOrder γ s) (f 0)) * creationRate γ s t := by sorry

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
      smoothInfo (f t) ≤ C * (1 + weightMoment q (f 0)) * decayRate γ q t) := by sorry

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
            relativeInfo (u t) (G t) ≤ C q * (1 + weightMoment q g) * decayRate γ q t := by sorry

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
            relativeInfo (u t) (G t) ≤ C q * (1 + weightMoment q g) * decayRate γ q t := by sorry

/-- Theorem 6.2(b). Given SphereAnalysis and BoltzmannTheory, take the
physical exponent p + 1 with 1 < p ≤ 4. Initial data are normalized
L log L densities with entropy at most H and finite moment of order p + 4. -/
theorem physical_creation_weak (hs : SphereAnalysis) (hc : BoltzmannTheory)
    {p : ℝ} (hp : 1 < p) (hp' : p ≤ 4) (H : ℝ) :
    let s := Scatter.s p
    let b := collisionKernel p
    ∃ K > 0, ∀ g : Density, RoughData g (initialOrder (1-4*s) s) H →
      ∃ F u G, BoltzmannSolution b (1-4*s) s (Scatter.cLower p) (best b) H K g F u G := by sorry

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
            ∀ t ≥ 1, relativeInfo (u t) (G t) ≤ C * E * Real.exp (-c * t ^ (β/(β+2-γ))) := by sorry

namespace Sharp
def InRange (f : Density) : Prop :=
  ∀ x : Sphere, f x ∈ Icc (1/2 : ℝ) (3/2)
def Cutoff (b : Kernel) (B : ℝ) : Prop :=
  Measurable b ∧ ∀ c ∈ Icc (-1:ℝ) 1, b c ∈ Icc 0 B
/-- Proposition 4.3(a). For 0 < s < 1 and θ > s, no positive uniform coefficient works even on positive smooth even tests in the indicated range with finite pair forms. -/
theorem power_sharpness {s θ : ℝ} (hs : 0 < s) (hs' : s < 1) (hθ : s < θ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ f : Density, PositiveSphere f → EvenSphere f →
      InRange f → FinitePair (sinePower s) f →
      c * sMass f ^ (-θ) * sFisher f ^ (1+θ) ≤ jumpK (sinePower s) f := by sorry
/-- Proposition 4.3(b). For a bounded measurable nonnegative kernel and θ > 0, no positive uniform coefficient works on the same restricted tests. -/
theorem cutoff_sharpness {b : Kernel} {B θ : ℝ} (hb : Cutoff b B) (hθ : 0 < θ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ f : Density, PositiveSphere f → EvenSphere f →
      InRange f → FinitePair b f →
      c * sMass f ^ (-θ) * sFisher f ^ (1+θ) ≤ jumpK b f := by sorry
end Sharp
/-- Theorems 3.5 and 5.2(a). Given spherical heat evolution, all physical powers p + 1 with p > 1 satisfy the full lower comparison and strict certificate in BoltzmannRange. -/
theorem physical_range (h : SphereAnalysis) {p : ℝ} (hp : 1 < p) :
    BoltzmannRange (collisionKernel p) (1-4*Scatter.s p) (Scatter.s p)
      (Scatter.cLower p) (best (collisionKernel p)) := by sorry
namespace Sobolev
def drift (u : Density) : V → V := fun v => u v • v
def maxwellGrad : V → V := (-(1/2) : ℝ) • drift (root gauss)
def densityGrad (f : Density) (G : V → V) : V → V := root f • ((2 : ℝ) • G)
def gradDiff (f : Density) (G : V → V) : V → V :=
  densityGrad f G - densityGrad gauss maxwellGrad
structure Bounds (f : Density) (G : V → V) (Φ C₁ C : ℝ) : Prop where
  info_int : Integrable (fun v => ‖(2 : ℝ) • G v + Real.sqrt (f v) • v‖ ^ 2)
  weak_density : WeakGrad (f - gauss) (gradDiff f G)
  density_int : Integrable (f - gauss)
  grad_int : Integrable (gradDiff f G)
  weak_root : WeakGrad (root f - root gauss) (G - maxwellGrad)
  root_mem : MemLp (root f - root gauss) 2 volume
  grad_mem : MemLp (G - maxwellGrad) 2 volume
  density_mem : MemLp (f - gauss) 3 volume
  w11 : lpNorm (f - gauss) 1 volume + lpNorm (gradDiff f G) 1 volume ≤
    (2 + Real.sqrt 6) * Real.sqrt Φ
  h1 : lpNorm (root f - root gauss) 2 volume ^ 2 + lpNorm (G - maxwellGrad) 2 volume ^ 2
    ≤ 3 / 2 * Φ
  l3 : lpNorm (f - gauss) 3 volume ≤ C * (1 + Real.sqrt C₁) * Real.sqrt Φ
/-- Corollary 6.5. For normalized data with a square-integrable weak square-root gradient and two upper bounds on relative Fisher information, the three time-slice bounds hold with a universal positive constant. -/
theorem time_slice :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Density) (G : V → V) (Φ C₁ : ℝ),
      Normalized f → RootGrad f G → relativeInfo f G ≤ Φ → relativeInfo f G ≤ C₁ →
      Bounds f G Φ C₁ C := by sorry
end Sobolev
end Fisher
