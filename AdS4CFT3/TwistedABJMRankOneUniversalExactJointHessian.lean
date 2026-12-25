import AdS4CFT3.TwistedABJMActualCompleteJointIndexHessian
import AdS4CFT3.TwistedABJMRankOneUniversalRootMoments
/-! # Exact rank-one universal g3 complete signed Hessian across chiral resonances

For k>2, the actual full signed universal g=3,n_a=−1
rank-one index was proved equal to the polynomial
−k⁶[2+(Y₀+Y₁)(Y₂+Y₃)], for all actual nonzero balanced
fugacities and physical half lifts. The proof used the true
zero extension at forbidden ratios, so it is also valid
when the active support changes at a chiral resonance.

Consequently the exact true index has a first derivative
−k⁶ Σ_{a lower,b upper} Y_a Y_b (h_a+h_b) and mixed
chemical derivative −k⁶ Σ Y_aY_b (h_a+h_b)(probe_a+probe_b).
Both are exactly independent of topological source, including
mixed chemical/topological response. No active-support
nonresonance, enumeration or Z≠0 assumption is needed. This
is an explicit true finite-index Hessian through support
changes, not an unjustified termwise derivative of missing
singular roots. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

def rankOneUniversalPhysicalProbePolynomial(k:ℕ)(Y h:Flavors):ℂ:=
  -(k:ℂ)^6*(Y 0*Y 2*(h 0+h 2)+Y 0*Y 3*(h 0+h 3)+
    Y 1*Y 2*(h 1+h 2)+Y 1*Y 3*(h 1+h 3))

def rankOneUniversalPhysicalMixedPolynomial(k:ℕ)(Y h probe:Flavors):ℂ:=
  -(k:ℂ)^6*(Y 0*Y 2*(h 0+h 2)*(probe 0+probe 2)+Y 0*Y 3*(h 0+h 3)*(probe 0+probe 3)+
    Y 1*Y 2*(h 1+h 2)*(probe 1+probe 2)+Y 1*Y 3*(h 1+h 3)*(probe 1+probe 3))

theorem rank_one_universal_physical_mixed_polynomial_symm(k:ℕ)(Y h probe:Flavors):
    rankOneUniversalPhysicalMixedPolynomial k Y h probe=rankOneUniversalPhysicalMixedPolynomial k Y probe h:=by
  unfold rankOneUniversalPhysicalMixedPolynomial
  ring

theorem rank_one_universal_probe_polynomial_derivative {Yt:ℂ→Flavors}{h:Flavors}
    (Y0:Yt 0=Y)(D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)(probe:Flavors):
    HasDerivAt (fun t=>rankOneUniversalPhysicalProbePolynomial k (Yt t) probe)
      (rankOneUniversalPhysicalMixedPolynomial k Y h probe) 0:=by
  have E(a b:Fin 4):HasDerivAt (fun t=>Yt t a*Yt t b*(probe a+probe b))
      (Y a*Y b*(h a+h b)*(probe a+probe b)) 0:=by
    have F:=((D a).mul (D b)).mul_const (probe a+probe b)
    rw [Y0] at F
    exact F.congr_deriv (by ring)
  unfold rankOneUniversalPhysicalProbePolynomial rankOneUniversalPhysicalMixedPolynomial
  exact ((((E 0 2).add (E 0 3)).add (E 1 2)).add (E 1 3)).const_mul (-(k:ℂ)^6)

theorem rank_one_universal_exact_full_index_probe_derivative (hk:2<k)(nt:τ≠0)(ny:∀a,Y a≠0)(BY:balanced Y)(L:PhysicalHalfLift Y H)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ):
    HasDerivAt (actualFullJointExponentialIndex 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
      1 k τ ny BY H h HB u) (rankOneUniversalPhysicalProbePolynomial k Y h) 0:=by
  let Yt:=actualExponentialChemicalSource Y h
  let τt:=actualExponentialTopologicalSource τ u
  let Ht:=localPhysicalChemicalHalfLift H Y Yt
  have Y0:Yt 0=Y:=actual_exponential_chemical_source_at_zero Y h
  have D:=actual_exponential_chemical_source_derivative Y h
  have E(a b:Fin 4):HasDerivAt (fun t=>Yt t a*Yt t b) (Y a*Y b*(h a+h b)) 0:=by
    have F:=(D a).mul (D b)
    change HasDerivAt (fun t=>Yt t a*Yt t b) _ 0 at F
    rw [actual_exponential_chemical_source_at_zero] at F
    exact F.congr_deriv (by ring)
  have F:HasDerivAt (fun t=> -(k:ℂ)^6*(2+(Yt t 0+Yt t 1)*(Yt t 2+Yt t 3)))
      (rankOneUniversalPhysicalProbePolynomial k Y h) 0:=by
    have A:=((((E 0 2).add (E 0 3)).add (E 1 2)).add (E 1 3)).const_add (2:ℂ)
    have T:=A.const_mul (-(k:ℂ)^6)
    apply T.congr_of_eventuallyEq
    exact .of_forall (fun t=>by simp only [Pi.add_apply];ring)
  have Hvalid:∀ᶠt:ℂ in 𝓝 0,PhysicalHalfLift (Yt t) (Ht t):=
    local_physical_chemical_half_lift_eventual Y0 ny L D (Eventually.of_forall (actual_exponential_chemical_source_balanced BY HB))
  apply F.congr_of_eventuallyEq
  filter_upwards [Hvalid] with t Ht'
  unfold actualFullJointExponentialIndex
  exact rank_one_universal_index_large_level_exact hk (mul_ne_zero nt (Complex.exp_ne_zero _))
    (actual_exponential_chemical_source_nonzero ny t) (actual_exponential_chemical_source_balanced BY HB t) Ht'

theorem rank_one_universal_exact_full_index_mixed_derivative (hk:2<k)(nt:τ≠0)(ny:∀a,Y a≠0)(BY:balanced Y)(L:PhysicalHalfLift Y H)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(probe:Flavors)(PB:∑a:Fin 4,probe a=0)(u':ℂ):
    HasDerivAt (fun t=>actualFullJointIndexProbeDerivative 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
      1 k (actualExponentialTopologicalSource τ u t) (actual_exponential_chemical_source_nonzero ny t)
      (actual_exponential_chemical_source_balanced BY HB t) (localPhysicalChemicalHalfLift H Y (actualExponentialChemicalSource Y h) t)
      probe PB u') (rankOneUniversalPhysicalMixedPolynomial k Y h probe) 0:=by
  let Yt:=actualExponentialChemicalSource Y h
  let Ht:=localPhysicalChemicalHalfLift H Y Yt
  have Y0:Yt 0=Y:=actual_exponential_chemical_source_at_zero Y h
  have D:=actual_exponential_chemical_source_derivative Y h
  have Hvalid:∀ᶠt:ℂ in 𝓝 0,PhysicalHalfLift (Yt t) (Ht t):=
    local_physical_chemical_half_lift_eventual Y0 ny L D (Eventually.of_forall (actual_exponential_chemical_source_balanced BY HB))
  have E:=rank_one_universal_probe_polynomial_derivative (k:=k) Y0 D probe
  apply E.congr_of_eventuallyEq
  filter_upwards [Hvalid] with t Ht'
  unfold actualFullJointIndexProbeDerivative
  exact (rank_one_universal_exact_full_index_probe_derivative hk (mul_ne_zero nt (Complex.exp_ne_zero _))
    (actual_exponential_chemical_source_nonzero ny t) (actual_exponential_chemical_source_balanced BY HB t) Ht' probe PB u').deriv

theorem rank_one_universal_exact_topological_probe_zero (k:ℕ)(Y:Flavors):
    rankOneUniversalPhysicalProbePolynomial k Y (fun _=>0)=0:=by
  unfold rankOneUniversalPhysicalProbePolynomial;ring

theorem rank_one_universal_exact_mixed_topological_zero(k:ℕ)(Y probe:Flavors):
    rankOneUniversalPhysicalMixedPolynomial k Y (fun _=>0) probe=0:=by
  unfold rankOneUniversalPhysicalMixedPolynomial;ring

#print axioms rank_one_universal_exact_full_index_probe_derivative
#print axioms rank_one_universal_exact_full_index_mixed_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
