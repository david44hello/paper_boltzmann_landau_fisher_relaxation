-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RegistrySolution

#check @Fisher.local_identity
#print axioms Fisher.local_identity
#check @Fisher.local_bound
#print axioms Fisher.local_bound
#check @Fisher.Variation.gradient_jump
#print axioms Fisher.Variation.gradient_jump
#check @Fisher.Variation.jump_variation
#print axioms Fisher.Variation.jump_variation
#check @Fisher.AngularKernel.pairAdmissible
#print axioms Fisher.AngularKernel.pairAdmissible
#check @Fisher.even_pair
#print axioms Fisher.even_pair
#check @Fisher.curvature_extended
#print axioms Fisher.curvature_extended
#check @Fisher.direct_spectrum
#print axioms Fisher.direct_spectrum
#check @Fisher.jump_poincare
#print axioms Fisher.jump_poincare
#check @Fisher.transfer_best
#print axioms Fisher.transfer_best
#check @Fisher.general_best
#print axioms Fisher.general_best
#check @Fisher.spherical_eigenvalue
#print axioms Fisher.spherical_eigenvalue
#check @Fisher.Spectral.B₂_bPow
#print axioms Fisher.Spectral.B₂_bPow
#check @Fisher.stieltjes_exact
#print axioms Fisher.stieltjes_exact
#check @Fisher.bernstein_exact
#print axioms Fisher.bernstein_exact
#check @Fisher.short_time
#print axioms Fisher.short_time
#check @Fisher.sine_mixture
#print axioms Fisher.sine_mixture
#check @Fisher.SphereAnalysis.sine_spectral_bounds
#print axioms Fisher.SphereAnalysis.sine_spectral_bounds
#check @Fisher.Scatter.angularKernel_eq_crossSection
#print axioms Fisher.Scatter.angularKernel_eq_crossSection
#check @Fisher.Scatter.cosine_comparison
#print axioms Fisher.Scatter.cosine_comparison
#check @Fisher.Scatter.even_comparison
#print axioms Fisher.Scatter.even_comparison
#check @Fisher.physical_comparison_both
#print axioms Fisher.physical_comparison_both
#check @Fisher.Main.physical_comparison
#print axioms Fisher.Main.physical_comparison
#check @Fisher.SphereAnalysis.physical_soft_bounds
#print axioms Fisher.SphereAnalysis.physical_soft_bounds
#check @Fisher.SphereAnalysis.physical_other_bounds
#print axioms Fisher.SphereAnalysis.physical_other_bounds
#check @Fisher.SphereAnalysis.physical_weak
#print axioms Fisher.SphereAnalysis.physical_weak
#check @Fisher.Main.angular_theorem
#print axioms Fisher.Main.angular_theorem
#check @Fisher.Sharp.chebyshev_bounds
#print axioms Fisher.Sharp.chebyshev_bounds
#check @Fisher.Sharp.power_sharpness
#print axioms Fisher.Sharp.power_sharpness
#check @Fisher.Sharp.cutoff_sharpness
#print axioms Fisher.Sharp.cutoff_sharpness
#check @Fisher.boltzmann_lifting
#print axioms Fisher.boltzmann_lifting
#check @Fisher.boltzmann_lift_real
#print axioms Fisher.boltzmann_lift_real
#check @Fisher.boltzmann_lift_power
#print axioms Fisher.boltzmann_lift_power
#check @Fisher.boltzmann_lift_physical
#print axioms Fisher.boltzmann_lift_physical
#check @Fisher.physical_eta
#print axioms Fisher.physical_eta
#check @Fisher.Covariance.fisher_covariance
#print axioms Fisher.Covariance.fisher_covariance
#check @Fisher.Covariance.principal_decomposition
#print axioms Fisher.Covariance.principal_decomposition
#check @Fisher.Covariance.covariance_decomposition
#print axioms Fisher.Covariance.covariance_decomposition
#check @Fisher.Covariance.dissipation_finite_iff
#print axioms Fisher.Covariance.dissipation_finite_iff
#check @Fisher.exact_coercivity
#print axioms Fisher.exact_coercivity
#check @Fisher.boltzmann_ode
#print axioms Fisher.boltzmann_ode
#check @Fisher.Main.landau_ode
#print axioms Fisher.Main.landau_ode
#check @Fisher.bernoulli_extended
#print axioms Fisher.bernoulli_extended
#check @Fisher.boltzmann_propagation
#print axioms Fisher.boltzmann_propagation
#check @Fisher.landau_propagation
#print axioms Fisher.landau_propagation
#check @Fisher.landau_moderate_exponential
#print axioms Fisher.landau_moderate_exponential
#check @Fisher.landau_soft_exponential
#print axioms Fisher.landau_soft_exponential
#check @Fisher.BoltzmannRange.creation_raw
#print axioms Fisher.BoltzmannRange.creation_raw
#check @Fisher.landau_creation_raw
#print axioms Fisher.landau_creation_raw
#check @Fisher.boltzmann_creation
#print axioms Fisher.boltzmann_creation
#check @Fisher.landau_creation
#print axioms Fisher.landau_creation
#check @Fisher.Main.landau_smooth_rates
#print axioms Fisher.Main.landau_smooth_rates
#check @Fisher.Main.landau_creation_weak
#print axioms Fisher.Main.landau_creation_weak
#check @Fisher.boltzmann_creation_weak
#print axioms Fisher.boltzmann_creation_weak
#check @Fisher.physical_creation_weak
#print axioms Fisher.physical_creation_weak
#check @Fisher.Main.landau_family
#print axioms Fisher.Main.landau_family
#check @Fisher.Main.boltzmann_family
#print axioms Fisher.Main.boltzmann_family
#check @Fisher.landau_polynomial
#print axioms Fisher.landau_polynomial
#check @Fisher.BoltzmannRange.polynomial
#print axioms Fisher.BoltzmannRange.polynomial
#check @Fisher.Main.landau_rough_polynomial
#print axioms Fisher.Main.landau_rough_polynomial
#check @Fisher.boltzmann_rough_polynomial
#print axioms Fisher.boltzmann_rough_polynomial
#check @Fisher.landau_rough_all_orders
#print axioms Fisher.landau_rough_all_orders
#check @Fisher.boltzmann_rough_all_orders
#print axioms Fisher.boltzmann_rough_all_orders
#check @Fisher.landau_stretched
#print axioms Fisher.landau_stretched
#check @Fisher.BoltzmannRange.stretched
#print axioms Fisher.BoltzmannRange.stretched
#check @Fisher.landau_rough_stretched
#print axioms Fisher.landau_rough_stretched
#check @Fisher.boltzmann_rough_stretched
#print axioms Fisher.boltzmann_rough_stretched
#check @Fisher.Main.landau_rough_automatic
#print axioms Fisher.Main.landau_rough_automatic
#check @Fisher.Main.landau_combined
#print axioms Fisher.Main.landau_combined
#check @Fisher.Sobolev.time_slice
#print axioms Fisher.Sobolev.time_slice
#check @Fisher.RoughExample.datum_no_weak_gradient
#print axioms Fisher.RoughExample.datum_no_weak_gradient
#check @Fisher.RoughExample.rough_all
#print axioms Fisher.RoughExample.rough_all
#check @Fisher.RoughExample.physical
#print axioms Fisher.RoughExample.physical
#check @Fisher.RoughExample.coulomb
#print axioms Fisher.RoughExample.coulomb
#check @Fisher.sphere_facts
#print axioms Fisher.sphere_facts
#check @Fisher.LaplaceProof.identity
#print axioms Fisher.LaplaceProof.identity
#check @Fisher.physical_range
#print axioms Fisher.physical_range
