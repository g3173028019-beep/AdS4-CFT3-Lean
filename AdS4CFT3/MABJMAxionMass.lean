import AdS4CFT3.MABJMAxionPotential
/-! All three imaginary vector multiplet modes at Warner: the
actual normalized mass quadratic form is −2/3 on the diagonal
and 4/3 off diagonal. It has one singlet m²L²=2 and two traceless
Cartan modes m²L²=−2. The exact potential limit uses the full
complex-scalar expression, not the real-axis potential. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter Matrix
open scoped Topology Matrix

def axResidual (a b c r:ℝ):ℝ:=
  (axNRem a b c r*(denBase/2)-(numBase/2)*axDRem a b c r)/((denBase/2+r^2*axDRem a b c r)*(denBase/2))
def axMassForm (a b c:ℝ):ℝ:= -(2/3)*chargeNorm a b c+(8/3)*pairSum a b c

theorem ax_residual_cont (a b c:ℝ):ContinuousAt (axResidual a b c) 0:=by
  have A:ContinuousAt (fun r:ℝ=>axNRem a b c r*(denBase/2)-(numBase/2)*axDRem a b c r) 0:=by unfold axNRem axDRem;fun_prop
  have B:ContinuousAt (fun r:ℝ=>(denBase/2+r^2*axDRem a b c r)*(denBase/2)) 0:=by unfold axDRem;fun_prop
  exact A.div B (by norm_num [denBase_pos.ne'])

theorem ax_limit (a b c:ℝ):
    Tendsto (fun r=>(complexPotential warner warner warner (a*r) (b*r) (c*r) (1/3)-
      potential warner (1/3))/r^2) (𝓝[≠] (0:ℝ)) (𝓝 (axResidual a b c 0)):=by
  have d:0<denBase/2:=by positivity [denBase_pos]
  have lim:Tendsto (fun r:ℝ=>denBase/2+r^2*axDRem a b c r) (𝓝[≠] (0:ℝ)) (𝓝 (denBase/2)):=by
    have cc:ContinuousAt (fun r:ℝ=>denBase/2+r^2*axDRem a b c r) 0:=by unfold axDRem;fun_prop
    simpa using cc.tendsto.mono_left (nhdsWithin_le_nhds (a:=0) (s:={0}ᶜ))
  apply ((ax_residual_cont a b c).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (a:=0) (s:={0}ᶜ),lim.eventually (eventually_gt_nhds d)] with r hr hd
  have hr':r≠0:=by simpa using hr
  have base:potential warner (1/3)=(numBase/2)/(denBase/2):=by rw [←potential_base];ring
  unfold complexPotential
  rw [ax_num,ax_den,base]
  unfold axResidual
  rw [div_sub_div _ _ hd.ne' d.ne',div_div]
  apply (div_eq_div_iff (mul_ne_zero hd.ne' d.ne') (mul_ne_zero (mul_ne_zero hd.ne' d.ne') (pow_ne_zero _ hr'))).mpr
  ring

theorem ax_coefficient (a b c:ℝ):
    axResidual a b c 0=2*w0^2/(1-warner^2)^2*axMassForm a b c:=by
  have w:w0^2=3*sqrt 3/4:=ir_warp_square
  have t:sqrt 3=warner+2:=by unfold warner;ring
  rw [w,t]
  have h:0<1-warner^2:=disk_pos warner_abs
  have d:0<denBase/2:=by positivity [denBase_pos]
  have e:axResidual a b c 0=(axNRem a b c 0*(denBase/2)-(numBase/2)*axDRem a b c 0)/(denBase/2)^2:=by
    unfold axResidual
    norm_num
    rw [pow_two]
  rw [e,show 2*(3*(warner+2)/4)/(1-warner^2)^2*axMassForm a b c = (2*(3*(warner+2)/4)*axMassForm a b c)/(1-warner^2)^2 by ring]
  apply (div_eq_div_iff (pow_ne_zero _ d.ne') (pow_ne_zero _ h.ne')).mpr
  unfold axNRem axDRem denBase numBase axMassForm chargeNorm pairSum
  ring_nf
  linear_combination (256/9*((a^2+b^2+c^2)*(44*warner^4-97*warner^3+274*warner^2+1547*warner+410)+
    (a*b+a*c+b*c)*(-104*warner^4+388*warner^3-1240*warner^2-6188*warner-1568)))*warner_poly

theorem ax_normalized_form (a b c:ℝ):
    Tendsto (fun r=>(complexPotential warner warner warner (a*r) (b*r) (c*r) (1/3)-
      potential warner (1/3))/(r^2*(2*w0^2/(1-warner^2)^2))) (𝓝[≠] (0:ℝ)) (𝓝 (axMassForm a b c)):=by
  have e:=ax_limit a b c
  rw [ax_coefficient] at e
  convert e.div_const (2*w0^2/(1-warner^2)^2) using 1
  · funext r;ring
  · field_simp [w0_positive.ne',(disk_pos warner_abs).ne']

def axMatrix : Matrix (Fin 3) (Fin 3) ℝ:=!![-2/3,4/3,4/3;4/3,-2/3,4/3;4/3,4/3,-2/3]

theorem ax_matrix_form (a b c:ℝ):
    dotProduct ![a,b,c] (axMatrix *ᵥ ![a,b,c])=axMassForm a b c:=by
  simp [axMatrix,dotProduct,Matrix.mulVec,Fin.sum_univ_three,axMassForm,chargeNorm,pairSum]
  ring

theorem ax_singlet:axMatrix *ᵥ ![1,1,1]=2 • (![1,1,1]:Fin 3→ℝ):=by
  ext i;fin_cases i <;> norm_num [axMatrix,Matrix.mulVec,Fin.sum_univ_three]

theorem ax_traceless (a b c:ℝ)(h:a+b+c=0):
    axMatrix *ᵥ ![a,b,c]=(-2:ℝ) • (![a,b,c]:Fin 3→ℝ):=by
  ext i;fin_cases i <;> simp [axMatrix,Matrix.mulVec,Fin.sum_univ_three] <;> linarith

#print axioms ax_normalized_form
#print axioms ax_singlet
#print axioms ax_traceless
end AdS4CFT3.MABJM
