import AdS4CFT3.TwistedABJMActualMultiTraceOrbitalMixedResponse
import AdS4CFT3.TwistedABJMActualCompleteJointIndexHessian
/-! # Complete original signed multitrace-inserted joint-source Hessian

For a genuine complete local active Weyl enumeration of
original joint chemical/topological root branches, the
actual all-genus multitrace-inserted index is the finite
sum of true W T on all active orbits, for arbitrary
integer windings. Its first source derivative is the
actual sum W(T₂+Tℓ₂), and mixed derivative is the full
original signed sum W[T₁₂+T₁ℓ₂+T₂ℓ₁+T(ℓ₁ℓ₂+H₁₂)].
The proof differentiates the actual complete physical probe
index on a locally complete joint spectrum, not just an
individual chosen solution. No division by Wilson trace
or index value, no missing correlated determinant or
Ramond factors. As for the uninserted case, joint full
exhaustion remains an explicit premise at general rank. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualFullJointMultiTraceExponentialIndex {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(s:ℂ):ℂ:=
  actualAllGenusInsertedIndex (N:=N) g n Bn
    (actual_exponential_chemical_source_nonzero ny s) (actual_exponential_chemical_source_balanced B HB s)
    (localPhysicalChemicalHalfLift H Y (actualExponentialChemicalSource Y h) s)
    (actualOrbitalMultiTrace (k:=k) (τ:=actualExponentialTopologicalSource τ u s) upper d)

def actualFullJointMultiTraceProbeDerivative {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ):ℂ:=
  deriv (actualFullJointMultiTraceExponentialIndex upper d g n Bn N k τ ny B H h HB u) 0

theorem actual_joint_full_multitrace_probe_derivative_at_base {I J:Type*}[Fintype I][Fintype J]
    (G:I→JointFlavorHolonomyParam→CoeffPoint N)(ny:∀a,Y a≠0)(BY:balanced Y)(L:PhysicalHalfLift Y H)
    (GD:∀i:I,DifferentiableAt ℂ (G i) (Y,τ))
    (R:∀i:I,ActiveOriginalVacuum k τ Y (G i (Y,τ)))
    (Enum:∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),balanced p.1→ActualJointSpectrumEnumeration (k:=k) G p)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(upper:J→Bool)(d:J→ℤ):
    HasDerivAt (actualFullJointMultiTraceExponentialIndex upper d g n Bn N k τ ny BY H h HB u)
      (∑i:I,actualMultiTraceInsertedFirstRate upper d g n k τ Y H (G i (Y,τ))
        (actualCramerChemicalHolonomyDrift k Y (G i (Y,τ)) h u) h) 0:=by
  let p:=actualJointExponentialSource (Y,τ) h u
  let Yt:=actualExponentialChemicalSource Y h
  let τt:=actualExponentialTopologicalSource τ u
  let Ht:=localPhysicalChemicalHalfLift H Y Yt
  let z(i:I):CoeffPoint N:=G i (Y,τ)
  let zt(i:I)(s:ℂ):CoeffPoint N:=G i (p s)
  let w(i:I):CoeffPoint N:=actualChemicalHolonomyDrift (R i) h u
  have p0:p 0=(Y,τ):=actual_joint_exponential_source_at_zero _ h u
  have Z0(i:I):zt i 0=z i:=by change G i (p 0)=_;rw [p0]
  have pt:Tendsto p (𝓝 0) (𝓝 (Y,τ)):=by
    have T:Tendsto p (𝓝 0) (𝓝 (p 0)):=(actual_joint_exponential_source_derivative (Y,τ) h u).continuousAt.tendsto
    rw [p0] at T;exact T
  have GA(i:I):∀ᶠq:JointFlavorHolonomyParam in 𝓝 (Y,τ),balanced q.1→ActiveOriginalVacuum k q.2 q.1 (G i q):=by
    filter_upwards [Enum] with q E C
    obtain ⟨A,_⟩:=E C
    exact A i
  have V(i:I)(a:CoeffIndex N):HasDerivAt (fun t=>zt i t a) (z i a*w i a) 0:=
    actual_joint_branch_probe_derivative_at_base rfl (GD i) ny BY (R i) (GA i) h HB u a
  have B(i:I):∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt i t):=
    (pt.eventually (GA i)).mono (fun t E=>E (actual_exponential_chemical_source_balanced BY HB t))
  let F(i:I)(t:ℂ):ℂ:=actualRootMultiTraceValue upper d (zt i t)*rootRepresentativeWeight g n k (τt t) (Yt t) (Ht t) (zt i t)
  have D(i:I):HasDerivAt (F i) (actualMultiTraceInsertedFirstRate upper d g n k τ Y H (z i)
      (actualCramerChemicalHolonomyDrift k Y (z i) h u) h) 0:=by
    have E:=actual_physical_multitrace_inserted_first_derivative (actual_exponential_chemical_source_at_zero Y h) (Z0 i)
      (actual_exponential_topological_source_at_zero τ u) ny L (actual_exponential_chemical_source_derivative Y h) (R i) (V i)
      (B i) g n Bn upper d
    rw [←actual_cramer_drift_eq_physical (R i) h u] at E
    exact E
  apply (HasDerivAt.fun_sum (fun i _=>D i)).congr_of_eventuallyEq
  filter_upwards [pt.eventually Enum] with t E
  obtain ⟨A,bij⟩:=E (actual_exponential_chemical_source_balanced BY HB t)
  let XX:=Quotient (activeWeylSetoid N k (τt t) (Yt t))
  let NY:=actual_exponential_chemical_source_nonzero (h:=h) ny t
  let Bal:=actual_exponential_chemical_source_balanced BY HB t
  letI:Fintype XX:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k (τt t) NY Bal)
  let e:I≃XX:=Equiv.ofBijective _ bij
  let I':XX→ℂ:=actualOrbitalMultiTrace upper d
  let W':XX→ℂ:=physicalWeylOrbitalWeight g n Bn NY Bal (Ht t)
  unfold actualFullJointMultiTraceExponentialIndex actualAllGenusInsertedIndex
  change (∑q:XX,I' q*W' q)=∑i:I,F i t
  rw [←Equiv.sum_comp e (fun q=>I' q*W' q)]
  apply sum_congr rfl
  intro i _
  change actualOrbitalMultiTrace upper d (Quotient.mk _ (⟨zt i t,A i⟩:ActiveOriginalPoint N k (τt t) (Yt t)))*
      rootRepresentativeWeight g n k (τt t) (Yt t) (Ht t) (zt i t)=_
  rw [actual_orbital_multiTrace_eq_root]

theorem actual_complete_joint_full_multitrace_mixed_derivative {I J:Type*}[Fintype I][Fintype J]
    (G:I→JointFlavorHolonomyParam→CoeffPoint N)(ny:∀a,Y a≠0)(BY:balanced Y)(L:PhysicalHalfLift Y H)
    (GS:∀i:I,ContDiffAt ℂ 2 (G i) (Y,τ))
    (R:∀i:I,ActiveOriginalVacuum k τ Y (G i (Y,τ)))
    (Enum:∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),balanced p.1→ActualJointSpectrumEnumeration (k:=k) G p)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(probe:Flavors)(PB:∑a:Fin 4,probe a=0)(u':ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(upper:J→Bool)(d:J→ℤ):
    HasDerivAt (fun t=>actualFullJointMultiTraceProbeDerivative upper d g n Bn N k (actualExponentialTopologicalSource τ u t)
      (actual_exponential_chemical_source_nonzero ny t) (actual_exponential_chemical_source_balanced BY HB t)
      (localPhysicalChemicalHalfLift H Y (actualExponentialChemicalSource Y h) t) probe PB u')
      (∑i:I,actualPhysicalMultiTraceInsertedMixedRate upper d g n H (R i) h u probe u') 0:=by
  let p:=actualJointExponentialSource (Y,τ) h u
  let Yt:=actualExponentialChemicalSource Y h
  let τt:=actualExponentialTopologicalSource τ u
  let Ht:=localPhysicalChemicalHalfLift H Y Yt
  let z(i:I):CoeffPoint N:=G i (Y,τ)
  let zt(i:I)(s:ℂ):CoeffPoint N:=G i (p s)
  have p0:p 0=(Y,τ):=actual_joint_exponential_source_at_zero _ h u
  have Z0(i:I):zt i 0=z i:=by change G i (p 0)=_;rw [p0]
  have pt:Tendsto p (𝓝 0) (𝓝 (Y,τ)):=by
    have T:Tendsto p (𝓝 0) (𝓝 (p 0)):=(actual_joint_exponential_source_derivative (Y,τ) h u).continuousAt.tendsto
    rw [p0] at T;exact T
  have GA(i:I):∀ᶠq:JointFlavorHolonomyParam in 𝓝 (Y,τ),balanced q.1→ActiveOriginalVacuum k q.2 q.1 (G i q):=by
    filter_upwards [Enum] with q E C
    obtain ⟨A,_⟩:=E C
    exact A i
  have V(i:I)(a:CoeffIndex N):HasDerivAt (fun t=>zt i t a) (z i a*actualChemicalHolonomyDrift (R i) h u a) 0:=
    actual_joint_branch_probe_derivative_at_base rfl ((GS i).differentiableAt (by norm_num)) ny BY (R i) (GA i) h HB u a
  have B(i:I):∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt i t):=
    (pt.eventually (GA i)).mono (fun t E=>E (actual_exponential_chemical_source_balanced BY HB t))
  have Hvalid:∀ᶠt:ℂ in 𝓝 0,PhysicalHalfLift (Yt t) (Ht t):=
    local_physical_chemical_half_lift_eventual (actual_exponential_chemical_source_at_zero Y h) ny L
      (actual_exponential_chemical_source_derivative Y h) (Eventually.of_forall (actual_exponential_chemical_source_balanced BY HB))
  let F(i:I)(t:ℂ):ℂ:=actualMultiTraceInsertedFirstRate upper d g n k (τt t) (Yt t) (Ht t) (zt i t)
    (actualCramerChemicalHolonomyDrift k (Yt t) (zt i t) probe u') probe
  have D(i:I):HasDerivAt (F i) (actualPhysicalMultiTraceInsertedMixedRate upper d g n H (R i) h u probe u') 0:=
    actual_physical_multitrace_inserted_mixed_derivative (actual_exponential_chemical_source_at_zero Y h) (Z0 i)
      (actual_exponential_topological_source_at_zero τ u) ny L (actual_exponential_chemical_source_derivative Y h)
      (R i) (V i) (actual_exponential_topological_source_derivative τ u) (B i) probe u' g n Bn upper d
  have GSnear:∀ᶠq:JointFlavorHolonomyParam in 𝓝 (Y,τ),∀i:I,ContDiffAt ℂ 2 (G i) q:=
    Filter.eventually_all.mpr (fun i=>(GS i).eventually (by norm_num))
  have Bnear:∀ᶠt:ℂ in 𝓝 0,∀i:I,ActiveOriginalVacuum k (τt t) (Yt t) (zt i t):=
    Filter.eventually_all.mpr B
  apply (HasDerivAt.fun_sum (fun i _=>D i)).congr_of_eventuallyEq
  filter_upwards [pt.eventually GSnear,pt.eventually Enum.eventually_nhds,Hvalid,Bnear] with t Gd En Ht' Rt
  have E:=actual_joint_full_multitrace_probe_derivative_at_base G (actual_exponential_chemical_source_nonzero ny t)
    (actual_exponential_chemical_source_balanced BY HB t) Ht' (fun i=>(Gd i).differentiableAt (by norm_num)) Rt En
    probe PB u' g n Bn upper d
  change actualFullJointMultiTraceProbeDerivative upper d g n Bn N k (τt t) _ _ (Ht t) probe PB u'=∑i:I,F i t
  unfold actualFullJointMultiTraceProbeDerivative
  exact E.deriv

#print axioms actual_joint_full_multitrace_probe_derivative_at_base
#print axioms actual_complete_joint_full_multitrace_mixed_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
