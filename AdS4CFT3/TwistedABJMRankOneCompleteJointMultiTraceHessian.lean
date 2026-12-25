import AdS4CFT3.TwistedABJMActualCompleteJointMultiTraceHessian
import AdS4CFT3.TwistedABJMRankOneActualFullJointIndexHessian
/-! # Exact complete abelian physical multitrace Hessian and center selection

At rank one a saturated actual local active root family has
exactly k² Weyl orbits and exhausts the entire nearby joint
chemical/topological spectrum. The previously proved true
complete signed inserted-index mixed derivative therefore
needs no extra joint enumeration hypothesis here. Four
explicit actual forbidden-ratio nonresonances are enough.
Arbitrary genuine integer-winding multitraces and all genus
and balanced flux remain valid, including Z=0.

At arbitrary rank, nonzero total center character forces
the full original signed insertion itself identically zero
for every balanced source point. Consequently all first
and mixed joint-source responses of such insertions vanish
without any regular local enumeration hypothesis, even
through support changes. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem actual_physical_multitrace_mixed_rate_at_equal_root {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    {z z':CoeffPoint N}(E:z=z')(R:ActiveOriginalVacuum k τ Y z)(R':ActiveOriginalVacuum k τ Y z')
    (g:ℕ)(n:Fin 4→ℤ)(H:Flavors)(h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):
    actualPhysicalMultiTraceInsertedMixedRate upper d g n H R h u probe u'=
      actualPhysicalMultiTraceInsertedMixedRate upper d g n H R' h u probe u':=by
  subst z'
  rfl

theorem rank_one_saturated_full_multitrace_joint_mixed_derivative {J:Type*}[Fintype J]
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (C:Nat.card (ActiveOriginalPoint 1 k τ Y)=k^2)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(probe:Flavors)(PB:∑a:Fin 4,probe a=0)(u':ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(upper:J→Bool)(d:J→ℤ):
    let A:=ActiveOriginalPoint 1 k τ Y
    letI:Fintype A:=@Fintype.ofFinite _ (rankOneActiveOriginalFinite ny B)
    HasDerivAt (fun t=>actualFullJointMultiTraceProbeDerivative upper d g n Bn 1 k (actualExponentialTopologicalSource τ u t)
      (actual_exponential_chemical_source_nonzero ny t) (actual_exponential_chemical_source_balanced B HB t)
      (localPhysicalChemicalHalfLift H Y (actualExponentialChemicalSource Y h) t) probe PB u')
      (∑a:A,actualPhysicalMultiTraceInsertedMixedRate upper d g n H a.property h u probe u') 0:=by
  let A:=ActiveOriginalPoint 1 k τ Y
  letI:Fintype A:=@Fintype.ofFinite _ (rankOneActiveOriginalFinite ny B)
  obtain ⟨G,G0,Gs,E⟩:=rank_one_saturated_complete_joint_enumeration hk nt ny B C
  have R(a:A):ActiveOriginalVacuum k τ Y (G a (Y,τ)):=by rw [G0 a];exact a.property
  have D:=actual_complete_joint_full_multitrace_mixed_derivative G ny B L Gs R E h HB u probe PB u' g n Bn upper d
  apply D.congr_deriv
  apply sum_congr rfl
  intro a _
  exact actual_physical_multitrace_mixed_rate_at_equal_root upper d (G0 a) (R a) a.property g n H h u probe u'

theorem rank_one_explicit_nonresonance_full_multitrace_joint_mixed_derivative {J:Type*}[Fintype J]
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (H0:τ*(Y 0)^k≠1)(H1:τ*(Y 1)^k≠1)(H2:τ*((Y 2)⁻¹)^k≠1)(H3:τ*((Y 3)⁻¹)^k≠1)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(probe:Flavors)(PB:∑a:Fin 4,probe a=0)(u':ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(upper:J→Bool)(d:J→ℤ):
    let A:=ActiveOriginalPoint 1 k τ Y
    letI:Fintype A:=@Fintype.ofFinite _ (rankOneActiveOriginalFinite ny B)
    HasDerivAt (fun t=>actualFullJointMultiTraceProbeDerivative upper d g n Bn 1 k (actualExponentialTopologicalSource τ u t)
      (actual_exponential_chemical_source_nonzero ny t) (actual_exponential_chemical_source_balanced B HB t)
      (localPhysicalChemicalHalfLift H Y (actualExponentialChemicalSource Y h) t) probe PB u')
      (∑a:A,actualPhysicalMultiTraceInsertedMixedRate upper d g n H a.property h u probe u') 0:=
  rank_one_saturated_full_multitrace_joint_mixed_derivative hk nt ny B L
    (rank_one_actual_original_saturated_of_explicit_nonresonance hk nt ny B H0 H1 H2 H3)
    h HB u probe PB u' g n Bn upper d

theorem actual_center_charged_multitrace_joint_index_identically_zero {J:Type*}[Fintype J]
    (hk:0<k)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(upper:J→Bool)(d:J→ℤ)
    (D:¬(k:ℤ)∣∑i:J,d i):
    actualFullJointMultiTraceExponentialIndex upper d g n Bn N k τ ny B H h HB u=fun _=>0:=by
  funext t
  unfold actualFullJointMultiTraceExponentialIndex
  exact actual_all_genus_multitrace_wilson_selection hk g n Bn _ _ _ upper d D

theorem actual_center_charged_multitrace_joint_probe_zero {J:Type*}[Fintype J]
    (hk:0<k)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(upper:J→Bool)(d:J→ℤ)
    (D:¬(k:ℤ)∣∑i:J,d i):
    actualFullJointMultiTraceProbeDerivative upper d g n Bn N k τ ny B H h HB u=0:=by
  unfold actualFullJointMultiTraceProbeDerivative
  rw [actual_center_charged_multitrace_joint_index_identically_zero hk ny B H h HB u g n Bn upper d D]
  simp

theorem actual_center_charged_multitrace_joint_mixed_zero {J:Type*}[Fintype J]
    (hk:0<k)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(probe:Flavors)(PB:∑a:Fin 4,probe a=0)(u':ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(upper:J→Bool)(d:J→ℤ)
    (D:¬(k:ℤ)∣∑i:J,d i):
    HasDerivAt (fun t=>actualFullJointMultiTraceProbeDerivative upper d g n Bn N k (actualExponentialTopologicalSource τ u t)
      (actual_exponential_chemical_source_nonzero ny t) (actual_exponential_chemical_source_balanced B HB t)
      (localPhysicalChemicalHalfLift H Y (actualExponentialChemicalSource Y h) t) probe PB u') 0 0:=by
  apply (hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq
  exact .of_forall (fun t=>actual_center_charged_multitrace_joint_probe_zero hk _ _ _ probe PB u' g n Bn upper d D)

#print axioms rank_one_explicit_nonresonance_full_multitrace_joint_mixed_derivative
#print axioms actual_center_charged_multitrace_joint_mixed_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
