import AdS4CFT3.TwistedABJMActualAllGenusWilsonSelection
/-! # Genuine anti-conjugation of inserted Wilson multi-traces

The actual compensated antiunitary exchange maps a lower
Wilson power trace to ell^d times the conjugate upper
trace, and conversely; arbitrary signed winding d is
allowed because physical regular eigenvalues are nonzero.
Thus the full all-genus balanced flux inserted index
obeys the exact node-swap conjugation relation with
overall phase ell^(total winding). The center projection
makes every nonneutral total winding vanish. In a
surviving sector with winding D=k m the phase is instead
the physical (conjugate τ)^m, independent of compensation
root. No sign or phase is dropped at nonunit τ (which
is outside the hypothesis) or for a nontrivial insertion. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ ell:ℂ}{Y H:Flavors}

theorem actual_root_lower_wilson_anti(ell:ℂ)(d:ℤ)(z:CoeffPoint N):
    actualRootLowerWilson d (compensatedAntiPoint ell z)=
      ell^d*conj (actualRootUpperWilson d z):=by
  unfold actualRootLowerWilson actualRootUpperWilson
  simp_rw [compensated_anti_lower,mul_zpow,map_sum,map_zpow₀,mul_sum]

theorem actual_root_upper_wilson_anti(ell:ℂ)(d:ℤ)(z:CoeffPoint N):
    actualRootUpperWilson d (compensatedAntiPoint ell z)=
      ell^d*conj (actualRootLowerWilson d z):=by
  unfold actualRootLowerWilson actualRootUpperWilson
  simp_rw [compensated_anti_upper,mul_zpow,map_sum,map_zpow₀,mul_sum]

theorem actual_orbital_wilson_trace_anti(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(upper:Bool)(d:ℤ)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    actualOrbitalWilsonTrace upper d (compensatedAntiOrbit T nell L U B o)=
      ell^d*conj (actualOrbitalWilsonTrace (!upper) d o):=by
  refine Quotient.inductionOn o ?_
  intro z
  cases upper
  · exact actual_root_lower_wilson_anti ell d z.val
  · exact actual_root_upper_wilson_anti ell d z.val

theorem actual_orbital_multitrace_anti {I:Type*}[Fintype I]
    (T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)(U:∀a,‖Y a‖=1)(B:balanced Y)
    (upper:I→Bool)(d:I→ℤ)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualOrbitalMultiTrace upper d (compensatedAntiOrbit T nell L U B o)=
      ell^(∑i:I,d i)*conj (actualOrbitalMultiTrace (fun i=> !(upper i)) d o):=by
  unfold actualOrbitalMultiTrace
  simp_rw [actual_orbital_wilson_trace_anti T nell L U B]
  rw [prod_mul_distrib,map_prod]
  congr 1
  have F(s:Finset I):(∏i∈s,ell^(d i))=ell^(∑i∈s,d i):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert i s ni ih=>rw [prod_insert ni,ih,sum_insert ni,zpow_add₀ nell]
  exact F univ

theorem actual_all_genus_multitrace_inserted_anti {I:Type*}[Fintype I]
    (T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)(Eell:‖ell‖=1)(U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(upper:I→Bool)(d:I→ℤ):
    actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H (actualOrbitalMultiTrace upper d)=
      ell^(∑i:I,d i)*conj (actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H
        (actualOrbitalMultiTrace (fun i=> !(upper i)) d)):=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let ny:=unit_chemical_ne_zero U
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let W:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let F:X→ℂ:=actualOrbitalMultiTrace upper d
  let Q:X→ℂ:=actualOrbitalMultiTrace (fun i=> !(upper i)) d
  let e:Equiv.Perm X:=Function.Involutive.toPerm _
    (compensated_anti_orbit_involutive T nell L Eell U B)
  unfold actualAllGenusInsertedIndex
  change (∑o:X,F o*W o)=ell^(∑i:I,d i)*conj (∑o:X,Q o*W o)
  calc
    _=∑o:X,F (e o)*W (e o):=(Equiv.sum_comp e (fun o=>F o*W o)).symm
    _=_:=by
      rw [map_sum,mul_sum]
      apply sum_congr rfl
      intro o _
      change actualOrbitalMultiTrace upper d (compensatedAntiOrbit T nell L U B o)*
        W (compensatedAntiOrbit T nell L U B o)=ell^(∑i:I,d i)*conj (Q o*W o)
      rw [actual_orbital_multitrace_anti T nell L U B,show W (compensatedAntiOrbit T nell L U B o)=conj (W o) from
        compensated_anti_orbital_weight T nell L U B HL g n Bn o,map_mul]
      change ell^(∑i:I,d i)*conj (Q o)*conj (W o)=_
      ring

theorem actual_all_genus_neutral_wilson_reflection {I:Type*}[Fintype I](hk:0<k)
    (T:‖τ‖=1)(U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(upper:I→Bool)(d:I→ℤ)(m:ℤ)
    (D:∑i:I,d i=(k:ℤ)*m):
    actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H (actualOrbitalMultiTrace upper d)=
      (conj τ)^m*conj (actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H
        (actualOrbitalMultiTrace (fun i=> !(upper i)) d)):=by
  obtain ⟨ell,L,Eell⟩:=unit_tau_compensation_exists hk T
  have nell:ell≠0:=by intro E;rw [E,norm_zero] at Eell;exact zero_ne_one Eell
  rw [actual_all_genus_multitrace_inserted_anti T nell L Eell U B HL g n Bn upper d,D,zpow_mul,zpow_natCast,L]

#print axioms actual_all_genus_multitrace_inserted_anti
#print axioms actual_all_genus_neutral_wilson_reflection
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
