import AdS4CFT3.TwistedABJMActualRelativeTopologicalFullIndex
import AdS4CFT3.TwistedABJMActualAllGenusWilsonSelection
/-! # Entire physical Wilson multitrace covariance under a relative source

Actual lower Wilson traces are unchanged, upper traces of signed winding d
gain c^d. Thus the full balanced-flux inserted original sum transforms by
c^b where b is exactly the sum of upper-node windings; this includes
negative windings and zero/unbalanced-center selection. The same physical
signed sum with no insertions has no prefactor. A root ambiguity at fixed
τ'=1 is a true relative flavor rotation, not an assertion that every
inserted index is invariant under it. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ c:ℂ}{Y H:Flavors}

theorem relative_topological_lower_wilson(c:ℂ)(d:ℤ)(z:CoeffPoint N):
    actualRootLowerWilson d (relativeTopologicalRoot c z)=actualRootLowerWilson d z:=rfl

theorem relative_topological_upper_wilson(c:ℂ)(d:ℤ)(z:CoeffPoint N):
    actualRootUpperWilson d (relativeTopologicalRoot c z)=c^d*actualRootUpperWilson d z:=by
  unfold actualRootUpperWilson
  simp_rw [relative_topological_root_upper,mul_zpow,mul_sum]

theorem relative_topological_orbital_wilson(nc:c≠0)(ny:∀a,Y a≠0)
    (upper:Bool)(d:ℤ)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualOrbitalWilsonTrace upper d (relativeTopologicalOrbitEquiv nc ny o)=
      c^(if upper then d else 0)*actualOrbitalWilsonTrace upper d o:=by
  refine Quotient.inductionOn o ?_
  intro z
  cases upper
  · change actualRootLowerWilson d (relativeTopologicalRoot c z.val)=c^(0:ℤ)*actualRootLowerWilson d z.val
    rw [zpow_zero,one_mul,relative_topological_lower_wilson]
  · exact relative_topological_upper_wilson c d z.val

def relativeTopologicalUpperWinding {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ):ℤ:=
  ∑i:J,if upper i then d i else 0

theorem relative_topological_orbital_multitrace {J:Type*}[Fintype J]
    (nc:c≠0)(ny:∀a,Y a≠0)(upper:J→Bool)(d:J→ℤ)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualOrbitalMultiTrace upper d (relativeTopologicalOrbitEquiv nc ny o)=
      c^(relativeTopologicalUpperWinding upper d)*actualOrbitalMultiTrace upper d o:=by
  unfold actualOrbitalMultiTrace relativeTopologicalUpperWinding
  simp_rw [relative_topological_orbital_wilson nc ny,prod_mul_distrib]
  have E(s:Finset J):(∏i∈s,c^(if upper i then d i else 0))=c^(∑i∈s,if upper i then d i else 0):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert i s ni ih=>rw [prod_insert ni,ih,sum_insert ni,zpow_add₀ nc]
  rw [E]

theorem relative_topological_full_wilson_index {J:Type*}[Fintype J]
    (nc:c≠0)(ny:∀a,Y a≠0)(B:balanced Y){t:ℂ}(nt:t≠0)(T:t^2=c)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(upper:J→Bool)(d:J→ℤ):
    actualAllGenusInsertedIndex (N:=N) g n Bn (relative_topological_flavor_nonzero nc ny)
      (relative_topological_flavor_balanced nc B) (relativeTopologicalFlavor t H)
      (actualOrbitalMultiTrace (N:=N) (k:=k) (τ:=relativeTopologicalHolonomy k c τ)
        (Y:=relativeTopologicalFlavor c Y) upper d)=
      c^(relativeTopologicalUpperWinding upper d)*
        actualAllGenusInsertedIndex g n Bn ny B H
          (actualOrbitalMultiTrace (N:=N) (k:=k) (τ:=τ) (Y:=Y) upper d):=by
  let Y':=relativeTopologicalFlavor c Y
  let τ':=relativeTopologicalHolonomy k c τ
  let ny':=relative_topological_flavor_nonzero nc ny
  let B':=relative_topological_flavor_balanced nc B
  let H':=relativeTopologicalFlavor t H
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let X':=Quotient (activeWeylSetoid N k τ' Y')
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  letI:Fintype X':=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ' ny' B')
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let w':X'→ℂ:=physicalWeylOrbitalWeight g n Bn ny' B' H'
  let F:X→ℂ:=actualOrbitalMultiTrace upper d
  let F':X'→ℂ:=actualOrbitalMultiTrace upper d
  let e:X≃X':=relativeTopologicalOrbitEquiv nc ny
  unfold actualAllGenusInsertedIndex
  change (∑o:X',F' o*w' o)=c^(relativeTopologicalUpperWinding upper d)*(∑o:X,F o*w o)
  calc
    _=∑o:X,F' (e o)*w' (e o):=(Equiv.sum_comp e (fun q=>F' q*w' q)).symm
    _=_:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro o _
      rw [show w' (e o)=w o from relative_topological_orbit_weight nc ny B nt T g n Bn o,
          show F' (e o)=c^(relativeTopologicalUpperWinding upper d)*F o from relative_topological_orbital_multitrace nc ny upper d o]
      ring

theorem relative_topological_unit_wilson_index_norm {J:Type*}[Fintype J]
    (nc:c≠0)(C:‖c‖=1)(ny:∀a,Y a≠0)(B:balanced Y){t:ℂ}(nt:t≠0)(T:t^2=c)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(upper:J→Bool)(d:J→ℤ):
    ‖actualAllGenusInsertedIndex (N:=N) g n Bn (relative_topological_flavor_nonzero nc ny)
      (relative_topological_flavor_balanced nc B) (relativeTopologicalFlavor t H)
      (actualOrbitalMultiTrace (N:=N) (k:=k) (τ:=relativeTopologicalHolonomy k c τ)
        (Y:=relativeTopologicalFlavor c Y) upper d)‖=
    ‖actualAllGenusInsertedIndex g n Bn ny B H
      (actualOrbitalMultiTrace (N:=N) (k:=k) (τ:=τ) (Y:=Y) upper d)‖:=by
  rw [relative_topological_full_wilson_index nc ny B nt T,norm_mul,norm_zpow,C,one_zpow,one_mul]

#print axioms relative_topological_full_wilson_index
#print axioms relative_topological_unit_wilson_index_norm
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
