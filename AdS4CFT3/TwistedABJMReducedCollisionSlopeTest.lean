import AdS4CFT3.TwistedABJMReducedCollisionPolynomials
/-! # Finite univariate polynomial certificate against single-node collisions
A physical repeated-root quotient zero must give a common root
of the original cleared reduced row P and the distinguished
slope polynomial X P'−2k D, where D is the true cleared
matter denominator. D is nonzero at this root. Thus proving
that all common roots of these explicit polynomials lie on
D=0 for each finite allowed product ζ suffices to rule out
single-node matter-regular Weyl collisions. This is a
concrete necessary diagnostic, not an assumption that all
common polynomial roots are physical. -/
noncomputable section
open scoped Classical Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Polynomial Filter Finset

def lowerCollisionSlopePolynomial(k:ℕ)(τ:ℂ)(Y:Flavors)(ζ:ℂ):ℂ[X]:=
  X*(lowerCollisionRowPolynomial k τ Y ζ).derivative-C (2*(k:ℂ))*lowerCollisionRowDen Y ζ
def upperCollisionSlopePolynomial(k:ℕ)(τ:ℂ)(Y:Flavors)(ζ:ℂ):ℂ[X]:=
  X*(upperCollisionRowPolynomial k τ Y ζ).derivative-C (2*(k:ℂ))*upperCollisionRowDen Y ζ

theorem reduced_collision_regular_neighborhood(Y:Flavors)(ζ r:ℂ)
    (nr:r≠0)(R:regular Y r)(S:regular Y (ζ/r)):
    ∀ᶠv in 𝓝 r,v≠0∧regular Y v∧regular Y (ζ/v):=by
  have N:∀ᶠv in 𝓝 r,v≠0:=continuousAt_id.eventually_ne nr
  have num:Continuous (numerator Y):=by unfold numerator;fun_prop
  have den:Continuous (denominator Y):=by unfold denominator;fun_prop
  have iv:ContinuousAt (fun v:ℂ=>ζ/v) r:=continuousAt_const.div continuousAt_id nr
  filter_upwards [N,num.continuousAt.eventually_ne R.1,den.continuousAt.eventually_ne R.2,
    (num.continuousAt.comp iv).eventually_ne S.1,(den.continuousAt.comp iv).eventually_ne S.2] with v nz a b c d
  exact ⟨nz,⟨a,b⟩,⟨c,d⟩⟩

theorem lower_reduced_collision_polynomial_jet(k:ℕ)(τ:ℂ)(Y:Flavors)(ζ r:ℂ)
    (nr:r≠0)(ny:∀a,Y a≠0)(R:regular Y r)(S:regular Y (ζ/r))
    (Z:collisionLowerRatioRow k τ Y ζ r=1)
    (D:HasDerivAt (collisionLowerRatioRow k τ Y ζ) (2*(k:ℂ)/r) r):
    (lowerCollisionRowPolynomial k τ Y ζ).eval r=0∧
    (lowerCollisionSlopePolynomial k τ Y ζ).eval r=0∧
    (lowerCollisionRowDen Y ζ).eval r≠0:=by
  let p:=lowerCollisionRowPolynomial k τ Y ζ
  let d:=lowerCollisionRowDen Y ζ
  have Z0:p.eval r=0:=by unfold p;rw [lower_collision_row_polynomial_eval k τ Y ζ r nr ny R S,Z,sub_self,zero_mul]
  have E:(fun v=>p.eval v)=ᶠ[𝓝 r](fun v=>(collisionLowerRatioRow k τ Y ζ v-1)*d.eval v):=
    (reduced_collision_regular_neighborhood Y ζ r nr R S).mono
      (fun v h=>lower_collision_row_polynomial_eval k τ Y ζ v h.1 ny h.2.1 h.2.2)
  have J:=((D.sub_const 1).mul (d.hasDerivAt r))
  simp only [Z,sub_self,zero_mul,add_zero] at J
  have J':HasDerivAt (fun v=>p.eval v) ((2*(k:ℂ)/r)*d.eval r) r:=J.congr_of_eventuallyEq E
  have H:p.derivative.eval r=(2*(k:ℂ)/r)*d.eval r:=(p.hasDerivAt r).unique J'
  refine ⟨Z0,?_,lower_collision_den_eval_nonzero Y ζ r nr R S⟩
  change (X*p.derivative-C (2*(k:ℂ))*d).eval r=0
  rw [eval_sub,eval_mul,eval_mul,eval_X,eval_C,H]
  field_simp [nr] <;>ring

theorem upper_reduced_collision_polynomial_jet(k:ℕ)(τ:ℂ)(Y:Flavors)(ζ r:ℂ)
    (nr:r≠0)(ny:∀a,Y a≠0)(R:regular Y r)(S:regular Y (ζ/r))
    (Z:collisionUpperRatioRow k τ Y ζ r=1)
    (D:HasDerivAt (collisionUpperRatioRow k τ Y ζ) (2*(k:ℂ)/r) r):
    (upperCollisionRowPolynomial k τ Y ζ).eval r=0∧
    (upperCollisionSlopePolynomial k τ Y ζ).eval r=0∧
    (upperCollisionRowDen Y ζ).eval r≠0:=by
  let p:=upperCollisionRowPolynomial k τ Y ζ
  let d:=upperCollisionRowDen Y ζ
  have Z0:p.eval r=0:=by unfold p;rw [upper_collision_row_polynomial_eval k τ Y ζ r nr ny R S,Z,sub_self,zero_mul]
  have E:(fun v=>p.eval v)=ᶠ[𝓝 r](fun v=>(collisionUpperRatioRow k τ Y ζ v-1)*d.eval v):=
    (reduced_collision_regular_neighborhood Y ζ r nr R S).mono
      (fun v h=>upper_collision_row_polynomial_eval k τ Y ζ v h.1 ny h.2.1 h.2.2)
  have J:=((D.sub_const 1).mul (d.hasDerivAt r))
  simp only [Z,sub_self,zero_mul,add_zero] at J
  have J':HasDerivAt (fun v=>p.eval v) ((2*(k:ℂ)/r)*d.eval r) r:=J.congr_of_eventuallyEq E
  have H:p.derivative.eval r=(2*(k:ℂ)/r)*d.eval r:=(p.hasDerivAt r).unique J'
  refine ⟨Z0,?_,upper_collision_den_eval_nonzero Y ζ r nr R S⟩
  change (X*p.derivative-C (2*(k:ℂ))*d).eval r=0
  rw [eval_sub,eval_mul,eval_mul,eval_X,eval_C,H]
  field_simp [nr] <;>ring

theorem lower_physical_collision_common_polynomial_root {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint 2)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)(C:lowerTuple z 0=lowerTuple z 1):
    ∃ζ r:ℂ,τ^2*ζ^k=1∧
      (lowerCollisionRowPolynomial k τ Y ζ).eval r=0∧
      (lowerCollisionSlopePolynomial k τ Y ζ).eval r=0∧
      (lowerCollisionRowDen Y ζ).eval r≠0:=by
  let r:=upperTuple z 0/lowerTuple z 0
  let s:=upperTuple z 1/lowerTuple z 0
  let ζ:=r*s
  have nr:r≠0:=div_ne_zero (R.2.1 0) (R.1 0)
  have E:ζ/r=s:=by unfold ζ;field_simp [nr]
  have P:τ^2*ζ^k=1:=(rank_two_lower_repeated_ratio_equations hk ny B z R Q C).2.2.2.2
  obtain ⟨W,D,N⟩:=actual_lower_collision_reduced_row_simple hk ny B z R Q C
  exact ⟨ζ,r,P,lower_reduced_collision_polynomial_jet k τ Y ζ r nr ny (R.2.2 0 0)
    (E.symm ▸ R.2.2 0 1) W D⟩

theorem upper_physical_collision_common_polynomial_root {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint 2)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)(C:upperTuple z 0=upperTuple z 1):
    ∃ζ r:ℂ,τ^2*ζ^k=1∧
      (upperCollisionRowPolynomial k τ Y ζ).eval r=0∧
      (upperCollisionSlopePolynomial k τ Y ζ).eval r=0∧
      (upperCollisionRowDen Y ζ).eval r≠0:=by
  let r:=upperTuple z 0/lowerTuple z 0
  let s:=upperTuple z 0/lowerTuple z 1
  let ζ:=r*s
  have nr:r≠0:=div_ne_zero (R.2.1 0) (R.1 0)
  have E:ζ/r=s:=by unfold ζ;field_simp [nr]
  have P:τ^2*ζ^k=1:=(rank_two_upper_repeated_ratio_equations hk ny B z R Q C).2.2.2.2
  obtain ⟨W,D,N⟩:=actual_upper_collision_reduced_row_simple hk ny B z R Q C
  exact ⟨ζ,r,P,upper_reduced_collision_polynomial_jet k τ Y ζ r nr ny (R.2.2 0 0)
    (E.symm ▸ R.2.2 1 0) W D⟩

#print axioms lower_physical_collision_common_polynomial_root
#print axioms upper_physical_collision_common_polynomial_root
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
