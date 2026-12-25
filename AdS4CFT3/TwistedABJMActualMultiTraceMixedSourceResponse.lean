import AdS4CFT3.TwistedABJMActualWilsonMixedSourceResponse
/-! # Original arbitrary multitrace Wilson mixed-source response

The physical insertion is a finite product of genuine
node Wilson traces, with arbitrary integer windings and
possible zero individual trace values. Its mixed derivative
has one same-factor mixed term and all ordered pairs of
distinct factors with the two first source derivatives.
No normalization by a vanishing Wilson trace is made.
The true original mixed log-root acceleration enters the
individual trace mixed derivative as before. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}{z w v acc:CoeffPoint N}

def actualRootMultiTraceValue {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)(z:CoeffPoint N):ℂ:=
  ∏i:J,actualRootWilsonTrace (upper i) (d i) z

def actualMultiTraceFirstRate {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)(z w:CoeffPoint N):ℂ:=
  ∑i:J,actualWilsonLogVelocity (upper i) (d i) z w*
    ∏j∈univ.erase i,actualRootWilsonTrace (upper j) (d j) z

def actualMultiTraceMixedRate {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)(z w v acc:CoeffPoint N):ℂ:=
  ∑i:J,((actualWilsonMixedLogRate (upper i) (d i) z w v acc*
      ∏j∈univ.erase i,actualRootWilsonTrace (upper j) (d j) z)+
      actualWilsonLogVelocity (upper i) (d i) z v*
        ∑l∈univ.erase i,actualWilsonLogVelocity (upper l) (d l) z w*
          ∏j∈(univ.erase i).erase l,actualRootWilsonTrace (upper j) (d j) z)

theorem actual_root_multitrace_first_rate_derivative {J:Type*}[Fintype J]{zt:ℂ→CoeffPoint N}
    (z0:zt 0=z)(W:∀i:CoeffIndex N,HasDerivAt (fun t=>zt t i) (z i*w i) 0)
    (nz:∀i,z i≠0)(upper:J→Bool)(d:J→ℤ):
    HasDerivAt (fun t=>actualRootMultiTraceValue upper d (zt t)) (actualMultiTraceFirstRate upper d z w) 0:=
  actual_root_multitrace_response z0 W nz upper d

theorem actual_orbital_multiTrace_eq_root {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)(a:ActiveOriginalPoint N k τ Y):
    actualOrbitalMultiTrace upper d (Quotient.mk _ a)=actualRootMultiTraceValue upper d a.val:=by
  unfold actualOrbitalMultiTrace actualRootMultiTraceValue
  apply prod_congr rfl
  intro i _
  cases upper i <;>rfl

theorem actual_multitrace_first_rate_mixed_path_derivative {J:Type*}[Fintype J]{zt vt:ℂ→CoeffPoint N}
    (z0:zt 0=z)(v0:vt 0=v)(nz:∀i,z i≠0)
    (W:∀i:CoeffIndex N,HasDerivAt (fun t=>zt t i) (z i*w i) 0)
    (V:∀i:CoeffIndex N,HasDerivAt (fun t=>vt t i) (acc i) 0)(upper:J→Bool)(d:J→ℤ):
    HasDerivAt (fun t=>actualMultiTraceFirstRate upper d (zt t) (vt t)) (actualMultiTraceMixedRate upper d z w v acc) 0:=by
  unfold actualMultiTraceFirstRate actualMultiTraceMixedRate
  apply HasDerivAt.fun_sum
  intro i _
  have E:=HasDerivAt.fun_finsetProd (u:=(univ:Finset J).erase i)
    (fun j _=>actual_root_wilson_response z0 W nz (upper j) (d j))
  have F:=(actual_wilson_log_velocity_path_derivative z0 v0 nz W V (upper i) (d i)).mul E
  rw [z0,v0] at F
  exact F.congr_deriv (by simp only [smul_eq_mul,mul_comm])

theorem actual_multitrace_mixed_rate_symm {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)(z w v acc:CoeffPoint N):
    actualMultiTraceMixedRate upper d z w v acc=actualMultiTraceMixedRate upper d z v w acc:=by
  let t(i:J):ℂ:=actualRootWilsonTrace (upper i) (d i) z
  let a(i:J):ℂ:=actualWilsonLogVelocity (upper i) (d i) z w
  let b(i:J):ℂ:=actualWilsonLogVelocity (upper i) (d i) z v
  have E:(∑i:J,b i*(∑l∈univ.erase i,a l*∏j∈(univ.erase i).erase l,t j))=
      ∑i:J,a i*(∑l∈univ.erase i,b l*∏j∈(univ.erase i).erase l,t j):=by
    simp only [mul_sum]
    have S(i:J):univ.erase i=univ.filter (fun l:J=>l≠i):=by ext l;simp
    simp_rw [S,Finset.sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases Eq:i=j
    · subst j;simp
    · have N:j≠i:=Ne.symm Eq
      simp only [if_pos Eq,if_pos N]
      have eraseEq:((univ:Finset J).erase i).erase j=(univ.erase j).erase i:=by ext t;simp [and_comm]
      rw [←S i,←S j,eraseEq]
      ring
  unfold actualMultiTraceMixedRate
  simp_rw [actual_wilson_mixed_log_rate_symmetric (z:=z) (w:=w) (v:=v)]
  rw [sum_add_distrib,sum_add_distrib,E]

def actualPhysicalMultiTraceMixedRate {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)(R:ActiveOriginalVacuum k τ Y z)
    (h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):ℂ:=
  actualMultiTraceMixedRate upper d z (actualChemicalHolonomyDrift R h u) (actualChemicalHolonomyDrift R probe u')
    (actualMixedChemicalHolonomyDrift R h u probe u')

theorem actual_physical_multitrace_mixed_rate_symm {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)(R:ActiveOriginalVacuum k τ Y z)
    (h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):
    actualPhysicalMultiTraceMixedRate upper d R h u probe u'=actualPhysicalMultiTraceMixedRate upper d R probe u' h u:=by
  unfold actualPhysicalMultiTraceMixedRate
  rw [actual_multitrace_mixed_rate_symm,actual_mixed_chemical_holonomy_drift_symmetric]

theorem actual_physical_multitrace_mixed_derivative {J:Type*}[Fintype J]
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}{u:ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)(R:ActiveOriginalVacuum k τ Y z)
    (W:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*actualChemicalHolonomyDrift R h u a) 0)
    (U:HasDerivAt τt (τ*u) 0)(B:∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt t))
    (probe:Flavors)(u':ℂ)(upper:J→Bool)(d:J→ℤ):
    HasDerivAt (fun t=>actualMultiTraceFirstRate upper d (zt t) (actualCramerChemicalHolonomyDrift k (Yt t) (zt t) probe u'))
      (actualPhysicalMultiTraceMixedRate upper d R h u probe u') 0:=by
  let vt(t:ℂ):CoeffPoint N:=actualCramerChemicalHolonomyDrift k (Yt t) (zt t) probe u'
  have v0:vt 0=actualChemicalHolonomyDrift R probe u':=by unfold vt;rw [Y0,z0,actual_cramer_drift_eq_physical R probe u']
  have nz(i:CoeffIndex N):z i≠0:=by cases i with
    | inl i=>exact R.1.2.2.1.1 i
    | inr j=>exact R.1.2.2.1.2.1 j
  have V(i:CoeffIndex N):HasDerivAt (fun t=>vt t i) (actualMixedChemicalHolonomyDrift R h u probe u' i) 0:=
    actual_mixed_chemical_holonomy_probe_derivative Y0 z0 τ0 ny D R W U B probe u' i
  exact actual_multitrace_first_rate_mixed_path_derivative z0 v0 nz W V upper d

#print axioms actual_multitrace_first_rate_mixed_path_derivative
#print axioms actual_physical_multitrace_mixed_rate_symm
#print axioms actual_physical_multitrace_mixed_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
