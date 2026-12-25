import AdS4CFT3.MABJMIRMass
/-! Verify the other mixed potential derivative independently. The
symmetric mass matrix is therefore the actual Hessian, not the
result of an imposed symmetric matrix entry. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real

theorem potX_t_IR:HasDerivAt (fun t=>potX t x0) (2*Vtx) warner:=by
  have df:DifferentiableAt ℝ (fun t=>fx t x0) warner:=by
    unfold fx K x0
    fun_prop (disch:=first | exact IR_domain.1.ne' | exact pow_ne_zero 3 (sqrt_pos.mpr IR_domain.1).ne' | norm_num)
  have e:F warner x0=0:=superpotential_zero_factors.1
  have A:HasDerivAt (fun t=>F t x0*fx t x0) (f0*g0) warner:=by
    have r:HasDerivAt (fun t=>F t x0) f0 warner:=f_t warner_abs (by norm_num [x0])
    have D:=r.fun_mul df.hasDerivAt
    simp only [e,zero_mul,add_zero] at D
    exact D
  have B:HasDerivAt (fun t=>H t^2) 0 warner:=by
    have r:HasDerivAt H h0 warner:=h_t warner_abs
    have D:=r.pow 2
    convert D using 1 <;>simp [superpotential_zero_factors.2]
  have C:HasDerivAt (fun t=>wx t x0) (h0/(1-x0)^2) warner:=by
    unfold wx
    exact (h_t warner_abs).div_const _
  have D:=IR_W_stationary.1.fun_mul C
  simp only [zero_mul,zero_add] at D
  have e':HasDerivAt (fun t=>W t x0*wx t x0) (W warner x0*(h0/(1-x0)^2)) warner:=D
  unfold potX Vtx
  convert ((A.const_mul 3).fun_add (B.const_mul (2*(1+x0)/(1-x0)^3))).fun_sub (e'.const_mul 3) using 1
  · funext t;ring
  · have n:1-x0≠0:=(sub_pos.mpr IR_domain.2.2).ne'
    have p:1-warner^2≠0:=IR_domain.1.ne'
    field_simp [n,p]
    nlinarith [congrArg (fun x:ℝ=>3*W warner x0*(1-x0)*x) cross_relation]

theorem complete_symmetric_hessian :
    HasDerivAt (fun t=>potT t x0) (2*Vtt) warner ∧
    HasDerivAt (potT warner) (2*Vtx) x0 ∧
    HasDerivAt (fun t=>potX t x0) (2*Vtx) warner ∧
    HasDerivAt (potX warner) (2*Vxx) x0:=
  ⟨potT_t_IR,potT_X_IR,potX_t_IR,potX_X_IR⟩

#print axioms complete_symmetric_hessian
end AdS4CFT3.MABJM
