import AdS4CFT3.TwistedABJMActualMultiTraceMixedSourceResponse
import AdS4CFT3.TwistedABJMActualAllGenusMixedOrbitalWeight
/-! # Actual physical mixed response of one multitrace-inserted orbital term

A genuine multitrace T on an actual Weyl orbit multiplies
the true signed integer-twist physical weight W. The probe
response is W(T₂+T ℓ₂); its derivative in another physical
source direction is precisely
 W[T₁₂+T₁ℓ₂+T₂ℓ₁+T(ℓ₁ℓ₂+H₁₂)].
Every trace derivative uses actual microscopic roots and
mixed root-log acceleration. Every weight derivative uses
the unsquared original determinant, both full ordered Weyl
factors, and actual N² Ramond products. No division by an
individual trace or by the signed full index. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}{z:CoeffPoint N}

def actualMultiTraceInsertedFirstRate {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)(Y H:Flavors)(z w:CoeffPoint N)(h:Flavors):ℂ:=
  rootRepresentativeWeight g n k τ Y H z*
    (actualMultiTraceFirstRate upper d z w+actualRootMultiTraceValue upper d z*
      actualAllGenusSquaredOrbitalLogRate g n k Y z w h)

def actualPhysicalMultiTraceInsertedMixedRate {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (g:ℕ)(n:Fin 4→ℤ)(H:Flavors)(R:ActiveOriginalVacuum k τ Y z)
    (h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):ℂ:=
  let w:=actualChemicalHolonomyDrift R h u
  let v:=actualChemicalHolonomyDrift R probe u'
  let ℓ:=actualAllGenusSquaredOrbitalLogRate g n k Y z w h
  let ℓ':=actualAllGenusSquaredOrbitalLogRate g n k Y z v probe
  rootRepresentativeWeight g n k τ Y H z*
    (actualPhysicalMultiTraceMixedRate upper d R h u probe u'+
      actualMultiTraceFirstRate upper d z w*ℓ'+actualMultiTraceFirstRate upper d z v*ℓ+
      actualRootMultiTraceValue upper d z*(ℓ*ℓ'+actualPhysicalAllGenusLogHessian g n R h u probe u'))

theorem actual_physical_multitrace_inserted_mixed_rate_symm {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (g:ℕ)(n:Fin 4→ℤ)(H:Flavors)(R:ActiveOriginalVacuum k τ Y z)
    (h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):
    actualPhysicalMultiTraceInsertedMixedRate upper d g n H R h u probe u'=
      actualPhysicalMultiTraceInsertedMixedRate upper d g n H R probe u' h u:=by
  unfold actualPhysicalMultiTraceInsertedMixedRate
  dsimp only
  rw [actual_physical_multitrace_mixed_rate_symm upper d R h u probe u',
    actual_physical_all_genus_log_hessian_symm g n R h u probe u']
  ring

theorem actual_physical_multitrace_inserted_first_derivative {J:Type*}[Fintype J]
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}{u:ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)(L:PhysicalHalfLift Y H)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)(R:ActiveOriginalVacuum k τ Y z)
    (W:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*actualChemicalHolonomyDrift R h u a) 0)
    (B:∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt t))
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(upper:J→Bool)(d:J→ℤ):
    HasDerivAt (fun t=>actualRootMultiTraceValue upper d (zt t)*rootRepresentativeWeight g n k (τt t) (Yt t)
      (localPhysicalChemicalHalfLift H Y Yt t) (zt t))
      (actualMultiTraceInsertedFirstRate upper d g n k τ Y H z (actualChemicalHolonomyDrift R h u) h) 0:=by
  have nz(i:CoeffIndex N):z i≠0:=by cases i with
    | inl i=>exact R.1.2.2.1.1 i
    | inr j=>exact R.1.2.2.1.2.1 j
  have E:=actual_root_multitrace_first_rate_derivative z0 W nz upper d
  have F:=actual_root_representative_chemical_holonomy_response Y0 z0 τ0 ny L D W R (B.mono (fun _ A=>A.1.2.2.2)) g n Bn
  have A:=E.mul F
  rw [Y0,z0,τ0,local_physical_chemical_lift_at_base Y0 ny,actual_all_genus_squared_orbital_log_rate_eq g n k L] at A
  unfold actualMultiTraceInsertedFirstRate
  exact A.congr_deriv (by ring)

theorem actual_physical_multitrace_inserted_mixed_derivative {J:Type*}[Fintype J]
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}{u:ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)(L:PhysicalHalfLift Y H)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)(R:ActiveOriginalVacuum k τ Y z)
    (W:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*actualChemicalHolonomyDrift R h u a) 0)
    (U:HasDerivAt τt (τ*u) 0)(B:∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt t))
    (probe:Flavors)(u':ℂ)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(upper:J→Bool)(d:J→ℤ):
    HasDerivAt (fun t=>actualMultiTraceInsertedFirstRate upper d g n k (τt t) (Yt t)
      (localPhysicalChemicalHalfLift H Y Yt t) (zt t) (actualCramerChemicalHolonomyDrift k (Yt t) (zt t) probe u') probe)
      (actualPhysicalMultiTraceInsertedMixedRate upper d g n H R h u probe u') 0:=by
  let vt(t:ℂ):CoeffPoint N:=actualCramerChemicalHolonomyDrift k (Yt t) (zt t) probe u'
  let l(t:ℂ):ℂ:=actualAllGenusSquaredOrbitalLogRate g n k (Yt t) (zt t) (vt t) probe
  let T(t:ℂ):ℂ:=actualRootMultiTraceValue upper d (zt t)
  let T'(t:ℂ):ℂ:=actualMultiTraceFirstRate upper d (zt t) (vt t)
  let F(t:ℂ):ℂ:=rootRepresentativeWeight g n k (τt t) (Yt t) (localPhysicalChemicalHalfLift H Y Yt t) (zt t)
  let w:=actualChemicalHolonomyDrift R h u
  let v:=actualChemicalHolonomyDrift R probe u'
  let ℓ:=actualAllGenusSquaredOrbitalLogRate g n k Y z w h
  let ℓ':=actualAllGenusSquaredOrbitalLogRate g n k Y z v probe
  let t:=actualRootMultiTraceValue upper d z
  let t₁:=actualMultiTraceFirstRate upper d z w
  let t₂:=actualMultiTraceFirstRate upper d z v
  let f:=rootRepresentativeWeight g n k τ Y H z
  have v0:vt 0=v:=by unfold vt v;rw [Y0,z0,actual_cramer_drift_eq_physical R probe u']
  have l0:l 0=ℓ':=by unfold l ℓ';rw [Y0,z0,v0]
  have T0:T 0=t:=by unfold T t;rw [z0]
  have T'0:T' 0=t₂:=by unfold T' t₂;rw [z0,v0]
  have F0:F 0=f:=by unfold F f;rw [Y0,z0,τ0,local_physical_chemical_lift_at_base Y0 ny]
  have nz(i:CoeffIndex N):z i≠0:=by cases i with
    | inl i=>exact R.1.2.2.1.1 i
    | inr j=>exact R.1.2.2.1.2.1 j
  have TD:HasDerivAt T t₁ 0:=actual_root_multitrace_first_rate_derivative z0 W nz upper d
  have T'D:HasDerivAt T' (actualPhysicalMultiTraceMixedRate upper d R h u probe u') 0:=
    actual_physical_multitrace_mixed_derivative Y0 z0 τ0 ny D R W U B probe u' upper d
  have LD:HasDerivAt l (actualPhysicalAllGenusLogHessian g n R h u probe u') 0:=
    actual_active_all_genus_probe_rate_mixed_derivative Y0 z0 τ0 ny L D R W U B probe u' g n
  have FD:HasDerivAt F (f*ℓ) 0:=by
    have E:=actual_root_representative_chemical_holonomy_response Y0 z0 τ0 ny L D W R (B.mono (fun _ A=>A.1.2.2.2)) g n Bn
    rw [actual_all_genus_squared_orbital_log_rate_eq g n k L] at E
    exact E
  have E:=FD.mul (T'D.add (TD.mul LD))
  simp only [F0,T0,T'0,l0,Pi.add_apply,Pi.mul_apply] at E
  unfold actualMultiTraceInsertedFirstRate
  apply E.congr_deriv
  change f*ℓ*(t₂+t*ℓ')+f*(actualPhysicalMultiTraceMixedRate upper d R h u probe u'+
    (t₁*ℓ'+t*actualPhysicalAllGenusLogHessian g n R h u probe u'))=
      f*(actualPhysicalMultiTraceMixedRate upper d R h u probe u'+t₁*ℓ'+t₂*ℓ+
        t*(ℓ*ℓ'+actualPhysicalAllGenusLogHessian g n R h u probe u'))
  ring

#print axioms actual_physical_multitrace_inserted_mixed_rate_symm
#print axioms actual_physical_multitrace_inserted_first_derivative
#print axioms actual_physical_multitrace_inserted_mixed_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
