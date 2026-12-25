import AdS4CFT3.TwistedABJMActualAllGenusCenterBlocks
/-! # Exact current all-genus center charge selection for Wilson insertions

The previously checked Wilson rule used integer powers
of the old squared genus-three handle. Here it is the
current true balanced integer magnetic-flux Ramond weight
at arbitrary genus. Every genuine holonomy power trace,
including negative winding (invertible eigenvalues),
carries its actual center character. Arbitrary finite
multi-traces are charged by the sum of their windings,
including mixed-node insertions; their entire signed
physical active-orbit sum vanishes unless that total
charge is divisible by the Chern-Simons level. No free
center-action assumption is necessary. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualAllGenusInsertedIndex (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(F:Quotient (activeWeylSetoid N k τ Y)→ℂ):ℂ:=
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  ∑o:Quotient (activeWeylSetoid N k τ Y),F o*physicalWeylOrbitalWeight g n Bn ny B H o

theorem actual_inserted_center_character
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    (F:Quotient (activeWeylSetoid N k τ Y)→ℂ)(d:ℤ)
    (Charge:∀(a:rootsOfUnity k ℂ) o,F (a•o)=(a.val:ℂ)^d*F o)(a:rootsOfUnity k ℂ):
    actualAllGenusInsertedIndex g n Bn ny B H F=
      (a.val:ℂ)^d*actualAllGenusInsertedIndex g n Bn ny B H F:=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let f:X→ℂ:=fun o=>F o*w o
  let e:X≃X:={
    toFun:=fun o => a • o
    invFun:=fun o => a⁻¹ • o
    left_inv:=fun o=>by
      change a⁻¹ • (a • o)=o
      rw [←mul_smul,inv_mul_cancel,one_smul]
    right_inv:=fun o=>by
      change a • (a⁻¹ • o)=o
      rw [←mul_smul,mul_inv_cancel,one_smul]}
  unfold actualAllGenusInsertedIndex
  change (∑o:X,f o)=(a.val:ℂ)^d*(∑o:X,f o)
  calc
    _=∑o:X,f (e o):=(Equiv.sum_comp e f).symm
    _=_:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro o _
      change F (a•o)*w (a•o)=(a.val:ℂ)^d*(F o*w o)
      rw [Charge,show w (a•o)=w o from actual_center_orbital_weight (Units.ne_zero a.val)
        (actual_center_root_phase a) g n Bn ny B o]
      ring

def actualPrimitiveCenter(k:ℕ)(hk:0<k):rootsOfUnity k ℂ:=
  let a:=Complex.exp (2*(Real.pi:ℂ)*I/k)
  ⟨Units.mk0 a (Complex.exp_ne_zero _),Units.ext (Complex.isPrimitiveRoot_exp k hk.ne').pow_eq_one⟩

theorem actual_inserted_nontrivial_center_character_vanishes(hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    (F:Quotient (activeWeylSetoid N k τ Y)→ℂ)(d:ℤ)
    (Charge:∀(a:rootsOfUnity k ℂ) o,F (a•o)=(a.val:ℂ)^d*F o)(D:¬(k:ℤ)∣d):
    actualAllGenusInsertedIndex g n Bn ny B H F=0:=by
  let a:=actualPrimitiveCenter k hk
  have A:(a.val:ℂ)^d≠1:=fun E=>D (((Complex.isPrimitiveRoot_exp k hk.ne').zpow_eq_one_iff_dvd d).mp E)
  have E:=actual_inserted_center_character g n Bn ny B H F d Charge a
  have Z:((a.val:ℂ)^d-1)*actualAllGenusInsertedIndex g n Bn ny B H F=0:=by linear_combination -E
  exact (mul_eq_zero.mp Z).resolve_left (sub_ne_zero.mpr A)

def actualRootLowerWilson(d:ℤ)(z:CoeffPoint N):ℂ:=∑i:Fin N,lowerTuple z i^d
def actualRootUpperWilson(d:ℤ)(z:CoeffPoint N):ℂ:=∑j:Fin N,upperTuple z j^d

theorem actual_root_lower_wilson_weyl(d:ℤ){z w:CoeffPoint N}(E:WeylEquivalent z w):
    actualRootLowerWilson d z=actualRootLowerWilson d w:=by
  obtain ⟨ex,ey,X,Z⟩:=E
  unfold actualRootLowerWilson
  rw [X]
  exact Equiv.sum_comp ex (fun i=>lowerTuple w i^d)

theorem actual_root_upper_wilson_weyl(d:ℤ){z w:CoeffPoint N}(E:WeylEquivalent z w):
    actualRootUpperWilson d z=actualRootUpperWilson d w:=by
  obtain ⟨ex,ey,X,Z⟩:=E
  unfold actualRootUpperWilson
  rw [Z]
  exact Equiv.sum_comp ey (fun j=>upperTuple w j^d)

theorem actual_root_lower_wilson_center(c:ℂ)(d:ℤ)(z:CoeffPoint N):
    actualRootLowerWilson d (actualCenterPoint c z)=c^d*actualRootLowerWilson d z:=by
  unfold actualRootLowerWilson
  simp_rw [actual_center_lower,mul_zpow,mul_sum]

theorem actual_root_upper_wilson_center(c:ℂ)(d:ℤ)(z:CoeffPoint N):
    actualRootUpperWilson d (actualCenterPoint c z)=c^d*actualRootUpperWilson d z:=by
  unfold actualRootUpperWilson
  simp_rw [actual_center_upper,mul_zpow,mul_sum]

def actualOrbitalWilsonTrace(upper:Bool)(d:ℤ):
    Quotient (activeWeylSetoid N k τ Y)→ℂ:=
  Quotient.lift (fun z=>if upper then actualRootUpperWilson d z.val else actualRootLowerWilson d z.val)
    (by intro z w E; have A:=(activeWeylSetoid_is_original_permutation z w).mp E
        cases upper <;>simp [actual_root_lower_wilson_weyl d A,actual_root_upper_wilson_weyl d A])

theorem actual_orbital_wilson_trace_charge(upper:Bool)(d:ℤ)(a:rootsOfUnity k ℂ)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    actualOrbitalWilsonTrace upper d (a•o)=(a.val:ℂ)^d*actualOrbitalWilsonTrace upper d o:=by
  refine Quotient.inductionOn o ?_
  intro z
  cases upper
  · exact actual_root_lower_wilson_center a.val d z.val
  · exact actual_root_upper_wilson_center a.val d z.val

def actualOrbitalMultiTrace {I:Type*}[Fintype I](upper:I→Bool)(d:I→ℤ)
    (o:Quotient (activeWeylSetoid N k τ Y)):ℂ:=
  ∏i:I,actualOrbitalWilsonTrace (upper i) (d i) o

theorem actual_orbital_multiTrace_total_charge {I:Type*}[Fintype I](upper:I→Bool)(d:I→ℤ)
    (a:rootsOfUnity k ℂ)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualOrbitalMultiTrace upper d (a•o)=(a.val:ℂ)^(∑i:I,d i)*actualOrbitalMultiTrace upper d o:=by
  unfold actualOrbitalMultiTrace
  simp_rw [actual_orbital_wilson_trace_charge]
  rw [prod_mul_distrib]
  congr 1
  have F(s:Finset I):(∏i∈s,(a.val:ℂ)^(d i))=(a.val:ℂ)^(∑i∈s,d i):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert i s ni ih=>rw [prod_insert ni,ih,sum_insert ni,zpow_add₀ (Units.ne_zero a.val)]
  exact F univ

theorem actual_all_genus_multitrace_wilson_selection {I:Type*}[Fintype I](hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    (upper:I→Bool)(d:I→ℤ)(D:¬(k:ℤ)∣∑i:I,d i):
    actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H (actualOrbitalMultiTrace upper d)=0:=
  actual_inserted_nontrivial_center_character_vanishes hk g n Bn ny B H _ _
    (fun a o=>actual_orbital_multiTrace_total_charge upper d a o) D

#print axioms actual_inserted_nontrivial_center_character_vanishes
#print axioms actual_all_genus_multitrace_wilson_selection
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
