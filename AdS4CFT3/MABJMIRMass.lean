import AdS4CFT3.MABJMHessian
/-! The canonically raised scalar Hessian is the same mass operator
obtained from the physical BPS Jacobian. Derive the normalized
AdS masses and the positive scaling-dimension solutions. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Matrix
open scoped Matrix

def massMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Vtt/gt warner,Vtx/gt warner;Vtx/gx x0,Vxx/gx x0]

theorem cross_relation:3*(1-x0)^2*g0+(1-warner^2)*h0=0:=by
  unfold g0 h0 x0
  rw [fx_IR,ht_IR]
  have P:=warner_poly
  have a:=congrArg (fun x:ℝ=>K warner*x) P
  have b:=congrArg (fun x:ℝ=>K warner*warner*x) P
  nlinarith

theorem mass_bps_matrix :
    massMatrix=flowJac*flowJac+(3*w0) • flowJac:=by
  have g: g0= -(1-warner^2)*h0/(3*(1-x0)^2):=by
    apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_pos.mpr IR_domain.2.2).ne'))).mpr
    linarith [cross_relation]
  have jt_eq:jt= -(1-warner^2)*f0/2:=by unfold jt f0 x0;rw [ft_IR];ring
  have jx_eq:jx= -(1-warner^2)*g0/2:=by unfold jx g0 x0;rw [fx_IR];ring
  have kt_eq:kt=2*x0*h0:=by unfold kt h0 x0;rw [ht_IR];ring
  have w_eq:w0= -W warner x0/2:=rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [massMatrix,flowJac,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,Matrix.add_apply,
      jt_eq,jx_eq,kt_eq,w_eq,Vtt,Vtx,Vxx,gt,gx] <;>
    rw [g] <;>
    field_simp [IR_domain.1.ne',IR_domain.2.1.ne',(sub_pos.mpr IR_domain.2.2).ne'] <;>ring

def normalizedMass:Matrix (Fin 2) (Fin 2) ℝ:=(w0⁻¹)^2 • massMatrix

theorem normalized_mass_relation:
    normalizedMass=normalizedJac*normalizedJac+(3:ℝ) • normalizedJac:=by
  rw [normalizedMass,mass_bps_matrix]
  unfold normalizedJac
  simp only [smul_add,smul_mul_assoc,mul_smul_comm,smul_smul]
  have wn:=w0_positive.ne'
  -- entrywise scalar multiplication at actual finite matrix
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply]
  norm_num
  field_simp [wn] <;>ring

theorem mass_characteristic (m:ℝ):
    (m • (1:Matrix (Fin 2) (Fin 2) ℝ)-normalizedMass).det=m^2-6*m-8:=by
  rw [normalized_mass_relation,Matrix.det_fin_two]
  have ht:jt*w0⁻¹= -1:=by simpa [div_eq_mul_inv] using jt_normalized
  have hc:jx*kt*w0⁻¹^2=4:=by
    have e:=cross_normalized
    simpa [mul_comm,mul_assoc,inv_pow,div_eq_mul_inv] using e
  simp [normalizedJac,flowJac,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,Matrix.add_apply]
  -- Express the two normalized off-diagonal entries as a,b with ab=4.
  let a:=w0⁻¹*jx
  let b:=w0⁻¹*kt
  have hT:w0⁻¹*jt= -1:=by simpa [mul_comm] using ht
  have hC:a*b=4:=by unfold a b;nlinarith
  change (m-(w0⁻¹*jt*(w0⁻¹*jt)+a*b+3*(w0⁻¹*jt)))*
    (m-b*a)-(-(3*a)+ -(w0⁻¹*jt*a))*(-(3*b)+ -(b*(w0⁻¹*jt)))=_
  rw [hT,show b*a=4 by rw [mul_comm,hC],hC]
  nlinarith [hC]

theorem mass_roots (m:ℝ):
    (m • (1:Matrix (Fin 2) (Fin 2) ℝ)-normalizedMass).det=0 ↔
      m=3+sqrt 17 ∨ m=3-sqrt 17:=by
  rw [mass_characteristic]
  have e:m^2-6*m-8=(m-(3+sqrt 17))*(m-(3-sqrt 17)):=by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤17)]
  rw [e,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem IR_scaling_dimensions:
    ((5+sqrt 17)/2)*((5+sqrt 17)/2-3)=3+sqrt 17 ∧
    ((1+sqrt 17)/2)*((1+sqrt 17)/2-3)=3-sqrt 17:=by
  constructor <;>nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤17)]

#print axioms mass_bps_matrix
#print axioms mass_characteristic
#print axioms mass_roots
#print axioms IR_scaling_dimensions
end AdS4CFT3.MABJM
