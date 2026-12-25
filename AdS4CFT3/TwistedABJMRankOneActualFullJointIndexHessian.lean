import AdS4CFT3.TwistedABJMActualCompleteJointIndexHessian
import AdS4CFT3.TwistedABJMRankOneExactChiralSupportCount
/-! # Genuine complete rank-one mixed chemical/topological index Hessian

At an abelian saturated base, the true joint IFT branch
family exhausts every nearby balanced physical spectrum,
by actual injectivity and the global k² active root bound.
Thus the full signed joint index Hessian is not merely
conditional on a local enumeration here. Four explicit
actual forbidden-ratio nonresonances suffice, with arbitrary
nonzero τ and nonzero balanced Y; no integer-independent
principal angles or finite-order τ assumption is required.
Original genus, arbitrary balanced integer flux, and both
chemical and topological directions remain exact. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem rank_one_saturated_complete_joint_enumeration
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)
    (C:Nat.card (ActiveOriginalPoint 1 k τ Y)=k^2):
    let A:=ActiveOriginalPoint 1 k τ Y
    ∃G:A→JointFlavorHolonomyParam→CoeffPoint 1,
      (∀a,G a (Y,τ)=a.val)∧(∀a,ContDiffAt ℂ 2 (G a) (Y,τ))∧
      (∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),balanced p.1→ActualJointSpectrumEnumeration (k:=k) G p):=by
  let A:=ActiveOriginalPoint 1 k τ Y
  letI:Finite A:=rankOneActiveOriginalFinite ny B
  obtain ⟨G,G0,Gs,GA⟩:=rank_one_joint_active_local_spectrum hk nt ny B C
  refine ⟨G,G0,Gs,?_⟩
  have NY:∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),∀a,p.1 a≠0:=by
    apply Filter.eventually_all.mpr
    intro a
    exact (show ContinuousAt (fun p:JointFlavorHolonomyParam=>p.1 a) (Y,τ) by fun_prop).eventually_ne (ny a)
  have NT:∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),p.2≠0:=continuous_snd.continuousAt.eventually_ne nt
  filter_upwards [GA,NY,NT] with p E Ny Nt Bal
  obtain ⟨I,R⟩:=E Bal
  exact ⟨R,rank_one_saturated_injective_active_family_bijective hk Nt Ny Bal C (G · p) I R⟩

theorem actual_physical_mixed_weight_at_equal_root {N:ℕ}{z z':CoeffPoint N}
    (E:z=z')(R:ActiveOriginalVacuum k τ Y z)(R':ActiveOriginalVacuum k τ Y z')
    (g:ℕ)(n:Fin 4→ℤ)(H:Flavors)(h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):
    actualPhysicalAllGenusMixedWeightRate g n H R h u probe u'=
      actualPhysicalAllGenusMixedWeightRate g n H R' h u probe u':=by
  subst z'
  rfl

theorem rank_one_saturated_actual_full_joint_mixed_derivative
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (C:Nat.card (ActiveOriginalPoint 1 k τ Y)=k^2)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(probe:Flavors)(PB:∑a:Fin 4,probe a=0)(u':ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let A:=ActiveOriginalPoint 1 k τ Y
    letI:Fintype A:=@Fintype.ofFinite _ (rankOneActiveOriginalFinite ny B)
    HasDerivAt (fun t=>actualFullJointIndexProbeDerivative g n Bn 1 k (actualExponentialTopologicalSource τ u t)
      (actual_exponential_chemical_source_nonzero ny t) (actual_exponential_chemical_source_balanced B HB t)
      (localPhysicalChemicalHalfLift H Y (actualExponentialChemicalSource Y h) t) probe PB u')
      (∑a:A,actualPhysicalAllGenusMixedWeightRate g n H a.property h u probe u') 0:=by
  let A:=ActiveOriginalPoint 1 k τ Y
  letI:Fintype A:=@Fintype.ofFinite _ (rankOneActiveOriginalFinite ny B)
  obtain ⟨G,G0,Gs,E⟩:=rank_one_saturated_complete_joint_enumeration hk nt ny B C
  have R(a:A):ActiveOriginalVacuum k τ Y (G a (Y,τ)):=by rw [G0 a];exact a.property
  have D:=actual_complete_joint_full_index_mixed_derivative G ny B L Gs R E h HB u probe PB u' g n Bn
  apply D.congr_deriv
  apply sum_congr rfl
  intro a _
  exact actual_physical_mixed_weight_at_equal_root (G0 a) (R a) a.property g n H h u probe u'

theorem rank_one_explicit_nonresonance_actual_full_joint_mixed_derivative
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (H0:τ*(Y 0)^k≠1)(H1:τ*(Y 1)^k≠1)(H2:τ*((Y 2)⁻¹)^k≠1)(H3:τ*((Y 3)⁻¹)^k≠1)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(probe:Flavors)(PB:∑a:Fin 4,probe a=0)(u':ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let A:=ActiveOriginalPoint 1 k τ Y
    letI:Fintype A:=@Fintype.ofFinite _ (rankOneActiveOriginalFinite ny B)
    HasDerivAt (fun t=>actualFullJointIndexProbeDerivative g n Bn 1 k (actualExponentialTopologicalSource τ u t)
      (actual_exponential_chemical_source_nonzero ny t) (actual_exponential_chemical_source_balanced B HB t)
      (localPhysicalChemicalHalfLift H Y (actualExponentialChemicalSource Y h) t) probe PB u')
      (∑a:A,actualPhysicalAllGenusMixedWeightRate g n H a.property h u probe u') 0:=
  rank_one_saturated_actual_full_joint_mixed_derivative hk nt ny B L
    (rank_one_actual_original_saturated_of_explicit_nonresonance hk nt ny B H0 H1 H2 H3)
    h HB u probe PB u' g n Bn

#print axioms rank_one_saturated_complete_joint_enumeration
#print axioms rank_one_explicit_nonresonance_actual_full_joint_mixed_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
