import AdS4CFT3.ThermalQuotientCubic

/-! Translation of the sourced Wronskian into the actual metric KG
operator. All required derivatives are obtained in the open exterior from
the Euler integral and the inhomogeneous Green construction. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qKG (f:ℝ→ℝ)(u:ℝ):ℝ:=u*(1-u)*deriv (deriv f) u-(1+u)/2*deriv f u+9/(16*u)*f u
lemma qRed_diff {u:ℝ}(U:0<u):DifferentiableAt ℝ qRed u:=by
  have T:=(bfEuler_jets (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) U).1
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt u T).div_const 2).differentiableAt
lemma qRed_diff2 {u:ℝ}(U:0<u):DifferentiableAt ℝ (deriv qRed) u:=by
  let f:=eulerMode (1/4) (3/4) 0
  have E:deriv qRed=ᶠ[𝓝 u] fun v=>(deriv f v).re/2:=by
    filter_upwards[Ioi_mem_nhds U] with v V
    have J:=(bfEuler_jets (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) V).1.differentiableAt.hasDerivAt
    exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt v J).div_const 2).deriv
  have J:=(bfEuler_jets (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) U).2
  exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt u J).div_const 2).congr_of_eventuallyEq E).differentiableAt
lemma qStatic_diff2 {u:ℝ}(U:0<u):DifferentiableAt ℝ (deriv qStatic) u:=by
  let c:ℝ:=3/4
  have E:deriv qStatic=ᶠ[𝓝 u] fun v=>c*v^(c-1)*qRed v+v^c*deriv qRed v:=by
    filter_upwards[Ioi_mem_nhds U] with v V
    exact ((Real.hasDerivAt_rpow_const (p:=c) (Or.inl (show 0<v from V).ne')).fun_mul (qRed_diff V).hasDerivAt).deriv
  apply DifferentiableAt.congr_of_eventuallyEq _ E
  exact (((Real.hasDerivAt_rpow_const (p:=c-1) (Or.inl U.ne')).const_mul c).differentiableAt.mul (qRed_diff U)).add ((Real.hasDerivAt_rpow_const (p:=c) (Or.inl U.ne')).differentiableAt.mul (qRed_diff2 U))
lemma qEmbed_KG (f:ℝ→ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1)(D:∀v∈Ioo (0:ℝ) 1,DifferentiableAt ℝ f v)(E:DifferentiableAt ℝ (deriv f) u):
    compactKG 0 (-(9/4)) 0 (fun v=>(f v:ℂ)) u=(qKG f u:ℂ):=by
  have J:deriv (fun v=>(f v:ℂ))=ᶠ[𝓝 u] fun v=>((deriv f v:ℝ):ℂ):=by filter_upwards[isOpen_Ioo.mem_nhds U] with v V;exact (D _ V).hasDerivAt.ofReal_comp.deriv
  unfold compactKG qKG;rw[J.deriv_eq,E.hasDerivAt.ofReal_comp.deriv,J.self_of_nhds];push_cast;ring
lemma qKG_complex_scale (ω:ℂ)(m l:ℝ)(f:ℝ→ℂ)(c:ℂ)(u:ℝ):
    compactKG ω m l (fun v=>c*f v) u=c*compactKG ω m l f u:=by
  unfold compactKG;simp only[deriv_const_mul_field',deriv_const_mul_field];ring
lemma qStatic_KG {u:ℝ}(U:u∈Ioo (0:ℝ) 1):qKG qStatic u=0:=by
  have A:quotientBF (1/2) 0=ᶠ[𝓝 u] fun v=>2*(qStatic v:ℂ):=by filter_upwards[Ioi_mem_nhds U.1] with v V;exact qStatic_actual V
  have B:deriv (quotientBF (1/2) 0)=ᶠ[𝓝 u] deriv (fun v=>2*(qStatic v:ℂ)):=A.deriv
  have J:=quotient_equation (σ:=1/2) (w:=0) (by constructor <;> norm_num) (by norm_num) U
  rw[homogeneous_angular_zero] at J
  have T:compactKG 0 (-(9/4)) 0 (fun v=>2*(qStatic v:ℂ)) u=0:=by
    unfold compactKG at J ⊢;rwa[A.self_of_nhds,A.deriv_eq,B.deriv_eq] at J
  rw[qKG_complex_scale 0 (-(9/4)) 0 (fun v=>(qStatic v:ℂ)) 2 u,qEmbed_KG qStatic U (fun _ V=>qStatic_diff V.1) (qStatic_diff2 U.1)] at T
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp T).resolve_left two_ne_zero)
lemma qSlope_diff {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):DifferentiableAt ℝ (qGreenSlope d) u:=by
  have E:qTailAvg d=ᶠ[𝓝 u] fun v=>qTail d v/(1-v):=by filter_upwards[isOpen_Ioo.mem_nhds U] with v V;exact (eq_div_iff (sub_pos.mpr V.2).ne').mpr (by rw[mul_comm,qTailAvg_eq])
  have J:DifferentiableAt ℝ (fun v:ℝ=>1-v) u:=by fun_prop
  have M:DifferentiableAt ℝ (fun v:ℝ=>2*v) u:=by fun_prop
  have A:DifferentiableAt ℝ (qTailAvg d) u:=(((qTail_d D u).differentiableAt.div J (sub_pos.mpr U.2).ne').congr_of_eventuallyEq E)
  exact A.div (M.mul ((qRed_diff U.1).pow 2)) (by positivity [U.1,qRed_positive U.1])
lemma qCorrection_diff2 {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):DifferentiableAt ℝ (deriv (qCorrection d)) u:=by
  have E:deriv (qCorrection d)=ᶠ[𝓝 u] fun v=> -deriv qStatic v*qGreen d v-qStatic v*qGreenSlope d v:=by filter_upwards[isOpen_Ioo.mem_nhds U] with v V;exact (qCorrection_jet D ⟨V.1,V.2.le⟩).deriv
  exact (((qStatic_diff2 U.1).neg.mul (qGreen_jet D ⟨U.1,U.2.le⟩).differentiableAt).sub ((qStatic_diff U.1).mul (qSlope_diff D U))).congr_of_eventuallyEq E
lemma qP_jet {u:ℝ}(U:0<u):HasDerivAt qP (-u^(-(1/2):ℝ) -(1-u)*u^(-(3/2):ℝ)/2) u:=by
  apply (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).fun_mul (Real.hasDerivAt_rpow_const (p:=(-(1/2):ℝ)) (Or.inl U.ne'))).congr_deriv
  norm_num;ring
lemma qP_scale {u:ℝ}(U:0<u):u^(3/2:ℝ)*qP u=u*(1-u) ∧ u^(3/2:ℝ)*deriv qP u= -(1+u)/2:=by
  have X:u^(3/2:ℝ)*u^(-(1/2):ℝ)=u:=by rw[←Real.rpow_add U];norm_num
  have Y:u^(3/2:ℝ)*u^(-(3/2):ℝ)=1:=by rw[←Real.rpow_add U];norm_num
  rw[(qP_jet U).deriv,qP];constructor
  · linear_combination (1-u)*X
  · linear_combination -X-(1-u)/2*Y
theorem qWronskian_KG (f v:ℝ→ℝ){u:ℝ}(U:0<u)(F:DifferentiableAt ℝ f u)(F2:DifferentiableAt ℝ (deriv f) u)(V:DifferentiableAt ℝ v u)(V2:DifferentiableAt ℝ (deriv v) u):
    f u*qKG v u-v u*qKG f u=u^(3/2:ℝ)*deriv (qWronskian f v) u:=by
  have E:=((qP_jet U).differentiableAt.hasDerivAt.fun_mul ((F.hasDerivAt.fun_mul V2.hasDerivAt).sub (V.hasDerivAt.fun_mul F2.hasDerivAt))).deriv
  change deriv (qWronskian f v) u=_ at E
  rw[E,qKG,qKG];simp only[Pi.sub_apply,Pi.mul_apply];obtain ⟨A,B⟩:=qP_scale U
  linear_combination -(f u*deriv (deriv v) u-v u*deriv (deriv f) u)*A-(f u*deriv v u-v u*deriv f u)*B
theorem qCubic_geometric_KG {u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    compactKG 0 (-(9/4)) 0 (fun x=>(qCorrection qQuarticDensity x:ℂ)) u=(qStatic u:ℂ)^3/(4*(u:ℂ)):=by
  let v:=qCorrection qQuarticDensity
  have V:DifferentiableAt ℝ v u:=(qCorrection_jet qQuartic_cont ⟨U.1,U.2.le⟩).differentiableAt
  have D:=qWronskian_KG qStatic v U.1 (qStatic_diff U.1) (qStatic_diff2 U.1) V (qCorrection_diff2 qQuartic_cont U)
  rw[qStatic_KG U,mul_zero,sub_zero,show deriv (qWronskian qStatic v) u=qQuarticDensity u/2 from (qWronskian_source qQuartic_cont U).deriv,qQuartic_weight U.1] at D
  have X:u^(3/2:ℝ)*u^(-(5/2):ℝ)=u⁻¹:=by rw[←Real.rpow_add U.1,show (3/2:ℝ)+ -(5/2)= -1 by norm_num,Real.rpow_neg U.1.le,Real.rpow_one]
  have E:qKG v u=qStatic u^3/(4*u):=by
    apply (mul_left_cancel₀ (qStatic_pos U.1).ne');calc
      _=u^(3/2:ℝ)*((1/2*u^(-(5/2):ℝ)*qStatic u^4)/2):=D
      _=_:=by rw[show u^(3/2:ℝ)*(1/2*u^(-(5/2):ℝ)*qStatic u^4/2)=u^(3/2:ℝ)*u^(-(5/2):ℝ)*qStatic u^4/4 by ring,X];field_simp[U.1.ne']
  change compactKG 0 (-(9/4)) 0 (fun x=>(v x:ℂ)) u=_
  rw[qEmbed_KG v U (fun _ T=>(qCorrection_jet qQuartic_cont ⟨T.1,T.2.le⟩).differentiableAt) (qCorrection_diff2 qQuartic_cont U),E];push_cast;rfl
#print axioms qCubic_geometric_KG
end
end AdS4CFT3.Scalar.Thermal
