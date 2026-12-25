import AdS4CFT3.TwistedABJMActualFlavorReflectionFullIndex
import AdS4CFT3.TwistedABJMActualAllGenusWilsonSelection
/-! # Exact full all-genus Wilson insertion covariance under flavor reflection

Under the genuine root reflection (x,y)↦(c/y,-c/x),
an integer-winding lower trace d maps to c^d times the
old upper trace −d, while an upper trace maps to
(-c)^d times the old lower trace −d. This includes negative
windings because every physical Cartan root is nonzero.
The full original signed flux-weighted inserted sum therefore
transforms by the actual global weight phase times the
finite product of these Wilson phase factors. The
previous center charge rule makes this independent of
the compensation choice for every nonvanishing inserted
index; explicitly, when total winding D=k m, the factor
is τ^(-m) times (-1)^(sum upper windings). No assumption
about dominant saddles or normalized Wilson ratios at Z=0. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{Y H:Flavors}{τ c:ℂ}

theorem joint_half_turn_root_lower_wilson(c:ℂ)(d:ℤ)(z:CoeffPoint N):
    actualRootLowerWilson d (halfTurnPairedInversionPoint c z)=c^d*actualRootUpperWilson (-d) z:=by
  unfold actualRootLowerWilson actualRootUpperWilson
  simp_rw [half_turn_paired_inversion_lower,div_zpow,zpow_neg,div_eq_mul_inv,mul_sum]

theorem joint_half_turn_root_upper_wilson(c:ℂ)(d:ℤ)(z:CoeffPoint N):
    actualRootUpperWilson d (halfTurnPairedInversionPoint c z)=(-c)^d*actualRootLowerWilson (-d) z:=by
  unfold actualRootLowerWilson actualRootUpperWilson
  simp_rw [half_turn_paired_inversion_upper,div_zpow,zpow_neg,div_eq_mul_inv,mul_sum]

theorem joint_half_turn_orbital_wilson(ny:∀a,Y a≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (upper:Bool)(d:ℤ)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualOrbitalWilsonTrace upper d (jointHalfTurnOrbitEquiv ny nc nt C o)=
      (if upper then -c else c)^d*actualOrbitalWilsonTrace (!upper) (-d) o:=by
  refine Quotient.inductionOn o ?_
  intro z
  cases upper
  · exact joint_half_turn_root_lower_wilson c d z.val
  · exact joint_half_turn_root_upper_wilson c d z.val

def jointHalfTurnWilsonFactor {J:Type*}[Fintype J](c:ℂ)(upper:J→Bool)(d:J→ℤ):ℂ:=
  ∏i:J,(if upper i then -c else c)^d i

theorem joint_half_turn_orbital_multitrace {J:Type*}[Fintype J]
    (ny:∀a,Y a≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (upper:J→Bool)(d:J→ℤ)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualOrbitalMultiTrace upper d (jointHalfTurnOrbitEquiv ny nc nt C o)=
      jointHalfTurnWilsonFactor c upper d*actualOrbitalMultiTrace (fun i=> !(upper i)) (fun i=> -d i) o:=by
  unfold actualOrbitalMultiTrace jointHalfTurnWilsonFactor
  simp_rw [joint_half_turn_orbital_wilson ny nc nt C,prod_mul_distrib]

theorem joint_half_turn_full_wilson_index_covariance {J:Type*}[Fintype J]
    (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (upper:J→Bool)(d:J→ℤ):
    actualAllGenusInsertedIndex (N:=N) g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn)
      (half_turn_flavor_reflection_nonzero ny) (half_turn_flavor_reflection_balanced B)
      (halfTurnHalfLiftReflection H)
      (actualOrbitalMultiTrace (N:=N) (k:=k) (τ:=halfTurnHolonomy k τ)
        (Y:=halfTurnFlavorReflection Y) upper d)=
      (halfTurnGeneralFluxPhase N n*jointHalfTurnWilsonFactor c upper d)*
        actualAllGenusInsertedIndex g n Bn ny B H
          (actualOrbitalMultiTrace (N:=N) (k:=k) (τ:=τ) (Y:=Y) (fun i=> !(upper i)) (fun i=> -d i)):=by
  let Y':=halfTurnFlavorReflection Y
  let τ':=halfTurnHolonomy k τ
  let ny':=half_turn_flavor_reflection_nonzero ny
  let B':=half_turn_flavor_reflection_balanced B
  let H':=halfTurnHalfLiftReflection H
  let n':=halfTurnFluxReflection n
  let Bn':=half_turn_flux_reflection_balanced Bn
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let X':=Quotient (activeWeylSetoid N k τ' Y')
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  letI:Fintype X':=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ' ny' B')
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let w':X'→ℂ:=physicalWeylOrbitalWeight g n' Bn' ny' B' H'
  let F:X→ℂ:=actualOrbitalMultiTrace (fun i=> !(upper i)) (fun i=> -d i)
  let F':X'→ℂ:=actualOrbitalMultiTrace upper d
  let e:X≃X':=jointHalfTurnOrbitEquiv ny nc nt C
  unfold actualAllGenusInsertedIndex
  change (∑o:X',F' o*w' o)=(halfTurnGeneralFluxPhase N n*jointHalfTurnWilsonFactor c upper d)*(∑o:X,F o*w o)
  calc
    _=∑o:X,F' (e o)*w' (e o):=(Equiv.sum_comp e (fun q=>F' q*w' q)).symm
    _=_:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro o _
      have W:w' (e o)=halfTurnGeneralFluxPhase N n*w o:=joint_half_turn_orbit_weight ny B L nc nt C g n Bn o
      have Z:F' (e o)=jointHalfTurnWilsonFactor c upper d*F o:=joint_half_turn_orbital_multitrace ny nc nt C upper d o
      rw [W,Z];ring

theorem joint_half_turn_multitrace_factor_split {J:Type*}[Fintype J]
    (nc:c≠0)(upper:J→Bool)(d:J→ℤ):
    jointHalfTurnWilsonFactor c upper d=
      c^(∑i:J,d i)*(-1:ℂ)^(∑i:J,if upper i then d i else 0):=by
  unfold jointHalfTurnWilsonFactor
  have E(i:J):(if upper i then -c else c)^d i=
      c^d i*(-1:ℂ)^(if upper i then d i else 0):=by
    cases h:upper i
    · simp [h]
    · simp only [h,if_true,neg_eq_neg_one_mul c,mul_zpow,mul_comm]
  simp_rw [E,prod_mul_distrib]
  have F (s:Finset J)(z:ℂ)(nz:z≠0)(d':J→ℤ):(∏i∈s,z^(d' i))=z^(∑i∈s,d' i):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert i s ni ih=>rw [prod_insert ni,ih,sum_insert ni,zpow_add₀ nz]
  rw [F univ c nc d,F univ (-1) (neg_ne_zero.mpr one_ne_zero) (fun i=>if upper i then d i else 0)]

theorem joint_half_turn_multitrace_neutral_factor {J:Type*}[Fintype J]
    (nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(upper:J→Bool)(d:J→ℤ)(m:ℤ)
    (D:∑i:J,d i=(k:ℤ)*m):
    jointHalfTurnWilsonFactor c upper d=
      τ^(-m)*(-1:ℂ)^(∑i:J,if upper i then d i else 0):=by
  rw [joint_half_turn_multitrace_factor_split nc,D,zpow_mul,zpow_natCast,C,inv_zpow,zpow_neg]

#print axioms joint_half_turn_orbital_multitrace
#print axioms joint_half_turn_full_wilson_index_covariance
#print axioms joint_half_turn_multitrace_neutral_factor
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
