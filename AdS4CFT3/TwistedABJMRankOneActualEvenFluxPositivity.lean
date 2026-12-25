import AdS4CFT3.TwistedABJMActualAllGenusCenterWeights
import AdS4CFT3.TwistedABJMRankOneActualFullIndexFibres
/-! # Actual abelian even-exponent signed index has no phase cancellation

For N=1 at unit τ, every regular ratio has unit modulus
since τr^k=1. The true compensated antiunitary exchange
fixes that ratio, and therefore moves a regular active
root only within its common center fiber. Every one
of the actual center blocks is anti-fixed after center
identification. Consequently at even g−1 and even
primitive integer magnetic twists, every original active
weight is strictly positive and the complete signed sum
has no phase deficit. This is an actual finite-rank
statement, not a hypothesis about higher-rank vacua. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {k:ℕ}{τ ell:ℂ}{Y H:Flavors}

theorem rank_one_actual_ratio_unit(hk:0<k)(T:‖τ‖=1)(U:∀a,‖Y a‖=1)
    (z:ActiveOriginalPoint 1 k τ Y):
    ‖upperTuple z.val 0/lowerTuple z.val 0‖=1:=by
  have R:=z.property.1.2.2.1
  have E:=((rank_one_rows_det_equations (R.1 0) (R.2.2 0 0) (unit_chemical_ne_zero U)).mp
    z.property.1.2.2.2).2
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').mp
  have N:=congrArg norm E
  simpa only [norm_mul,T,one_mul,norm_pow,norm_one] using N

theorem rank_one_actual_anti_center_fixed(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(o:Quotient (activeWeylSetoid 1 k τ Y)):
    actualAntiCenterFixed T nell L U B o:=by
  refine Quotient.inductionOn o ?_
  intro z
  let w:=compensatedAntiPoint ell z.val
  let x:=lowerTuple z.val 0
  let y:=upperTuple z.val 0
  let r:=y/x
  let c:=lowerTuple w 0/x
  have R:=z.property.1.2.2.1
  have S:=z.property.1.2.2.2
  have RW:=compensated_anti_regular nell U z.val R
  have SW:=compensated_anti_solutions T nell L U B z.val R S
  have nx:x≠0:=R.1 0
  have nc:c≠0:=div_ne_zero (RW.1 0) nx
  have Ur:‖r‖=1:=rank_one_actual_ratio_unit hk T U z
  have Refl:radialReflect r=r:=by
    unfold radialReflect
    rw [←Complex.inv_eq_conj Ur,inv_inv]
  have Eq:upperTuple w 0/lowerTuple w 0=r:=by
    rw [compensated_anti_ratio nell z.val 0 0 (R.1 0) (R.2.1 0)]
    exact Refl
  have X:=((rank_one_rows_det_equations nx (R.2.2 0 0) (unit_chemical_ne_zero U)).mp S).1
  have W:=((rank_one_rows_det_equations (RW.1 0) (RW.2.2 0 0) (unit_chemical_ne_zero U)).mp SW).1
  change (lowerTuple w 0)^k=(matter Y (upperTuple w 0/lowerTuple w 0))⁻¹ at W
  rw [Eq] at W
  have M:matter Y r≠0:=rank_one_matter_nonzero (unit_chemical_ne_zero U) (R.2.2 0 0)
  have C:c^k=1:=by
    unfold c
    rw [div_pow,W,X,div_self (inv_ne_zero M)]
  have A:lowerTuple w 0=c*x:=(div_mul_cancel₀ _ nx).symm
  have D:upperTuple w 0=c*y:=by
    have Eq':upperTuple w 0=r*lowerTuple w 0:=(div_eq_iff (RW.1 0)).mp Eq
    rw [Eq',A]
    unfold r
    field_simp [nx]
  have P:w=actualCenterPoint c z.val:=by
    funext i
    cases i with
    | inl i =>
      have E:i=0:=Subsingleton.elim _ _
      subst i;exact A
    | inr j =>
      have E:j=0:=Subsingleton.elim _ _
      subst j;exact D
  refine ⟨c,nc,C,?_⟩
  change Quotient.mk _ (compensatedAntiActiveRoot T nell L U B z)=Quotient.mk _ (actualCenterActiveRoot nc C z)
  exact congrArg (Quotient.mk _) (Subtype.ext P)

theorem rank_one_actual_even_exponents_orbit_positive(hk:0<k)(T:‖τ‖=1)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (t m1 m2 m3:ℤ)(G:(g:ℤ)-1=2*t)(E1:n 1=2*m1)(E2:n 2=2*m2)(E3:n 3=2*m3)
    (o:Quotient (activeWeylSetoid 1 k τ Y)):
    (physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o).re>0∧
      (physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o).re=
        ‖physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o‖:=by
  obtain ⟨ell,L,Uell⟩:=unit_tau_compensation_exists hk T
  have nell:ell≠0:=by intro E;rw [E,norm_zero] at Uell;exact zero_ne_one Uell
  obtain ⟨r,p,R⟩:=actual_anti_center_fixed_even_exponents_positive T nell L U B HL g n Bn t m1 m2 m3 G E1 E2 E3 o
    (rank_one_actual_anti_center_fixed hk T nell L U B o)
  rw [R,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  exact ⟨p,rfl⟩

theorem rank_one_actual_even_exponents_no_phase_deficit(hk:0<k)(T:‖τ‖=1)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (t m1 m2 m3:ℤ)(G:(g:ℤ)-1=2*t)(E1:n 1=2*m1)(E2:n 2=2*m2)(E3:n 3=2*m3):
    let ny:=unit_chemical_ne_zero U
    letI:Fintype (Quotient (activeWeylSetoid 1 k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum 1 k τ ny B)
    originalActiveAllGenusIndex g n Bn 1 k τ ny B H=
      (((∑o:Quotient (activeWeylSetoid 1 k τ Y),‖physicalWeylOrbitalWeight g n Bn ny B H o‖):ℝ):ℂ):=by
  let ny:=unit_chemical_ne_zero U
  letI:Fintype (Quotient (activeWeylSetoid 1 k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum 1 k τ ny B)
  apply Complex.ext
  · unfold originalActiveAllGenusIndex
    rw [Complex.re_sum,Complex.ofReal_re]
    apply sum_congr rfl
    intro o _
    exact (rank_one_actual_even_exponents_orbit_positive hk T U B HL g n Bn t m1 m2 m3 G E1 E2 E3 o).2
  · rw [complete_original_all_genus_index_real hk T U B HL g n Bn,Complex.ofReal_im]

#print axioms rank_one_actual_anti_center_fixed
#print axioms rank_one_actual_even_exponents_no_phase_deficit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
