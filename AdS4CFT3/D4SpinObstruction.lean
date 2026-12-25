import AdS4CFT3.D4Tangent
import AdS4CFT3.WrappedD4
/-! The CP² determinant transition really has no continuous square
root, even up to arbitrary continuous rephasings extending over its
two affine CP¹ charts. Thus the odd topological feature behind the
usual spinᶜ/Freed--Witten half-shift is verified geometrically; the
quantum worldsheet anomaly law itself remains a stated physical input. -/
noncomputable section
namespace AdS4CFT3.D4SpinObstruction
open Complex D4Tangent
open scoped Topology
private theorem on_cover (u:ℝ) (m:ℤ):(Circle.exp (2*Real.pi*u))^m=(Circle.exp ((m:ℝ)*Real.pi*u))^2:=by
  rw [←Circle.exp_zsmul,←Circle.exp_nsmul,zsmul_eq_mul,nsmul_eq_mul];congr 1;push_cast;ring
theorem odd_no_root (m:ℤ) (hm:Odd m) (c:Circle):
    ¬∃F:C(Circle,Circle),∀z:Circle,F z^2=c*z^m:=by
  rintro ⟨F,h⟩
  let U:ℝ→Circle:=fun r=>F (Circle.exp (2*Real.pi*r))
  let V:ℝ→Circle:=fun r=>F 1*Circle.exp ((m:ℝ)*Real.pi*r)
  have u:Continuous U:=F.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have v:Continuous V:=continuous_const.mul (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have f1:F 1^2=c:=by simpa using h 1
  have e:(fun z:Circle=>z^2) ∘ U=(fun z:Circle=>z^2) ∘ V:=by
    funext r;change F (Circle.exp (2*Real.pi*r))^2=(F 1*Circle.exp ((m:ℝ)*Real.pi*r))^2
    rw [h,mul_pow,f1,on_cover]
  have eq:U=V:=(Circle.isQuotientCoveringMap_npow 2).isCoveringMap.eq_of_comp_eq u v e 0 (by simp [U,V])
  have at1:=congrFun eq 1
  simp only [U,V,mul_one,Circle.exp_two_pi] at at1
  have one:Circle.exp ((m:ℝ)*Real.pi)=1:=by apply mul_left_cancel (a:=F 1);rw [mul_one];exact at1.symm
  obtain ⟨j,hj⟩:=Circle.exp_eq_one.mp one
  have C:(m:ℝ)=(2:ℝ)*j:=by
    apply mul_right_cancel₀ Real.pi_ne_zero;linear_combination hj
  have Z:m=2*j:=by exact_mod_cast C
  obtain ⟨l,hl⟩:=hm;omega
theorem chart_root (f:C(ℂ,Circle)):∃h:C(ℂ,Circle),∀z:ℂ,h z^2=f z:=by
  let z:=HopfReduction.root 2 (f 0)
  obtain ⟨h,hh,_⟩:=(Circle.isQuotientCoveringMap_npow 2).isCoveringMap.existsUnique_continuousMap_lifts f 0 z (HopfReduction.root_pow _ _)
  exact ⟨h,fun a=>congrFun hh.2 a⟩
/-- Multiplication by arbitrary frame gauges that extend across the
north/south affine lines cannot change the obstruction. -/
theorem affine_gauges (a b:C(ℂ,Circle)):
    ¬∃F:C(Circle,Circle),∀z:Circle,F z^2=a (z:ℂ)*((-1:Circle)*z^(-3:ℤ))/(b ((z⁻¹:Circle):ℂ)):=by
  rintro ⟨F,H⟩
  obtain ⟨A,hA⟩:=chart_root a;obtain ⟨B,hB⟩:=chart_root b
  apply odd_no_root (-3) (by decide) (-1)
  let G:C(Circle,Circle):=⟨fun z=>F z*B ((z⁻¹:Circle):ℂ)/A (z:ℂ),
    (F.continuous.mul (B.continuous.comp (continuous_subtype_val.comp (continuous_inv (G:=Circle))))).div'
      (A.continuous.comp continuous_subtype_val)⟩
  refine ⟨G,fun z=>?_⟩
  change ((F z*B ((z⁻¹:Circle):ℂ))/A (z:ℂ))^2=_
  rw [div_pow,mul_pow,H,hA,hB,div_mul_cancel];exact mul_div_cancel_left _ _
theorem geometric_obstruction (a b:C(ℂ,Circle)):
    ¬∃F:C(Circle,Circle),∀z:Circle,((F z^2:Circle):ℂ)=
      (a (z:ℂ):ℂ)*(jac ((z:ℂ),0)).det/(b ((z⁻¹:Circle):ℂ):ℂ):=by
  rintro ⟨F,h⟩;apply affine_gauges a b;refine ⟨F,fun z=>Circle.ext ?_⟩
  rw [h,equator];rfl
end AdS4CFT3.D4SpinObstruction
#print axioms AdS4CFT3.D4SpinObstruction.geometric_obstruction
