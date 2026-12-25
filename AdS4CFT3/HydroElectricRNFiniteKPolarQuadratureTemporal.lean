import AdS4CFT3.HydroElectricRNFiniteKPolarFourQuadratures
/-!
# The compatible temporal fields are regular at the AdS boundary

Solve C and D algebraically after the four quadratures.
The apparent 1/x in D is removed using S'=−x H U/f.
Both temporal metric and scaled electric fields therefore
extend continuously to x=0 with no division by frequency.
The physical UV master source rows will fix their remaining
boundary values.
-/
noncomputable section
set_option maxHeartbeats 1000000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def quadW (A:Input) (z:FreeData) (u:ℝ):ℂ:=
  (A.f u:ℂ)/((A.H u:ℂ)*(A.q:ℂ))*
    ((u:ℂ)*((A.Hd u:ℂ)*A.Φ u+(A.H u:ℂ)*A.Φd u)-
      (A.K:ℂ)/2*quadSd A z u-(A.H u:ℂ)*A.Vd u/(A.a:ℂ)+4*(u:ℂ)*A.V u)

def quadTimeGauge (A:Input) (z:FreeData) (u:ℝ):ℂ:=
  (quadW A z u-A.w*quadL A z u)/(A.q:ℂ)

def quadSumTerm (A:Input) (z:FreeData) (u:ℝ):ℂ:=
  (-(u:ℂ)*(A.H u:ℂ)*(A.b u).fp/(4*(A.f u:ℂ))+
    (A.H u:ℂ)/2-(A.H u:ℂ)*A.w^2/((A.q:ℂ)^2*(A.f u:ℂ)))*quadU A z u

def quadInvTerm (A:Input) (u:ℝ):ℂ:=
  (-(A.K:ℂ)*(u:ℂ)/2+(A.f u:ℂ)*(A.Hd u:ℂ)/(A.H u:ℂ))*A.Φ u+
    (A.f u:ℂ)*A.Φd u+4*(A.f u:ℂ)/(A.H u:ℂ)*A.V u

def quadMetric (A:Input) (z:FreeData) (u:ℝ):ℂ:=
  A.w^2/((A.q:ℂ)^2*(A.f u:ℂ))*quadS A z u+
    2*A.w/((A.q:ℂ)*(A.f u:ℂ))*quadX A z u+
    2/(A.H u:ℂ)*((1+4*(u:ℂ)^2/(A.q:ℂ)^2)*quadInvTerm A u+
      2*(u:ℂ)^2*A.V u-4*(A.f u:ℂ)*(u:ℂ)/(A.K:ℂ)*A.Vd u+quadSumTerm A z u)

def quadProfile (A:Input) (z:FreeData):Profile:=
  ⟨A.a,A.q,A.w,fun x=>(A.f x:ℂ),fun x=>(A.H x:ℂ),quadS A z,quadY A z,
    quadMetric A z,quadX A z,quadTimeGauge A z,quadL A z,A.Φ,A.Φd,A.V,A.Vd⟩

lemma quadProfile_b (A:Input) (z:FreeData) (u:ℝ):
    (quadProfile A z).b u=A.b u:=rfl

lemma quadProfile_W {A:Input} (O:InputOK A) (z:FreeData) (u:ℝ):
    ((quadProfile A z).p u).W (A.b u)=quadW A z u:=by
  have q0:(A.q:ℂ)≠0:=ofReal_ne_zero.mpr O.q0
  unfold quadProfile Profile.p State.W Input.b quadTimeGauge
  dsimp only
  field_simp [q0]
  ring

lemma quadProfile_Sd (A:Input) (z:FreeData) (u:ℝ):
    ((quadProfile A z).d u).S=quadSd A z u:=by
  unfold Profile.d quadProfile Profile.b Profile.p first quadSd quadY
  dsimp only
  ring

lemma quadW_target {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    quadW A z u=electricalTarget (A.b u) ((quadProfile A z).p u):=by
  have e:metricSumD (A.b u) ((quadProfile A z).p u)=quadSd A z u:=quadProfile_Sd A z u
  unfold quadW electricalTarget
  rw [e,O.Hd_eq U]
  simp [Input.b,Background.K,Input.K,quadProfile,Profile.p]

lemma regular_sum_term {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    quadSumTerm A z u=sumFactor (A.b u)*quadSd A z u:=by
  have n:=O.nonzero U
  have x0:(u:ℂ)≠0:=n.x
  have f0:(A.f u:ℂ)≠0:=n.f
  have q0:(A.q:ℂ)≠0:=n.q
  unfold quadSumTerm sumFactor quadSd Input.b
  dsimp only
  field_simp [x0,f0,q0]
  ring

lemma quadInvTerm_eq {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    quadInvTerm A u=invCombination (A.b u) ((quadProfile A z).p u):=by
  unfold quadInvTerm invCombination
  rw [O.Hd_eq U]
  simp [Input.b,Background.K,Input.K,quadProfile,Profile.p]

lemma quadMetric_target {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    quadMetric A z u=metricTarget (A.b u) ((quadProfile A z).p u):=by
  unfold quadMetric metricTarget
  rw [quadInvTerm_eq O z U,regular_sum_term O z U]
  have e:metricSumD (A.b u) ((quadProfile A z).p u)=quadSd A z u:=quadProfile_Sd A z u
  rw [e]
  simp [Input.b,Background.K,Input.K,quadProfile,Profile.p,radialFactor]

/-- Both genuine compatibility curves vanish across the complete
open exterior by construction. -/
theorem quad_compatible {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    (quadProfile A z).C u=0 ∧ (quadProfile A z).D u=0:=by
  change compatC (A.b u) ((quadProfile A z).p u)=0 ∧
    compatD (A.b u) ((quadProfile A z).p u)=0
  refine ⟨(compatibleC_iff _ (O.nonzero U) _).mpr ?_,(compatibleD_iff _ (O.nonzero U) _).mpr ?_⟩
  · rw [quadProfile_W O z u,quadW_target O z U]
  · exact quadMetric_target O z U

lemma InputOK.complex_f_cont {A:Input} (O:InputOK A):
    ContinuousOn (fun u=>(A.f u:ℂ)) (Ico 0 1):=Complex.continuous_ofReal.comp_continuousOn O.fC
lemma InputOK.complex_H_cont {A:Input} (O:InputOK A):
    ContinuousOn (fun u=>(A.H u:ℂ)) (Ico 0 1):=Complex.continuous_ofReal.comp_continuousOn O.HC
lemma InputOK.complex_Hd_cont {A:Input} (O:InputOK A):
    ContinuousOn (fun u=>(A.Hd u:ℂ)) (Ico 0 1):=Complex.continuous_ofReal.comp_continuousOn O.HdC
lemma InputOK.complex_fp_cont {A:Input} (O:InputOK A):
    ContinuousOn (fun u=>(A.b u).fp) (Ico 0 1):=by
  change ContinuousOn (fun u:ℝ=>(u:ℂ)*((A.a:ℂ)*(A.q:ℂ)^2-(A.H u:ℂ))) (Ico 0 1)
  exact Complex.continuous_ofReal.continuousOn.mul
    ((continuousOn_const : ContinuousOn (fun _ : ℝ => (A.a:ℂ)*(A.q:ℂ)^2) (Ico 0 1)).sub O.complex_H_cont)

lemma quadWC {A:Input} (O:InputOK A) (z:FreeData):ContinuousOn (quadW A z) (Ico 0 1):=by
  have H:=O.complex_H_cont
  have f:=O.complex_f_cont
  have Hd:=O.complex_Hd_cont
  have x:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Ico 0 1):=Complex.continuous_ofReal.continuousOn
  have hq:∀u∈Ico (0:ℝ) 1,(A.H u:ℂ)*(A.q:ℂ)≠0:=fun u U=>
    mul_ne_zero (ofReal_ne_zero.mpr (O.HPos u U).ne') (ofReal_ne_zero.mpr O.q0)
  exact (f.div (H.mul_const (A.q:ℂ)) hq).mul
    ((((x.mul ((Hd.mul O.ΦC).add (H.mul O.ΦdC))).sub ((quadSdC O z).const_mul ((A.K:ℂ)/2))).sub
      ((H.mul O.VdC).div_const (A.a:ℂ))).add ((x.const_mul 4).mul O.VC))

lemma quadTimeGaugeC {A:Input} (O:InputOK A) (z:FreeData):ContinuousOn (quadTimeGauge A z) (Ico 0 1):=
  ((quadWC O z).sub ((quadLC O z).const_mul A.w)).div_const (A.q:ℂ)

lemma quadSumTermC {A:Input} (O:InputOK A) (z:FreeData):ContinuousOn (quadSumTerm A z) (Ico 0 1):=by
  have H:=O.complex_H_cont
  have f:=O.complex_f_cont
  have fp:=O.complex_fp_cont
  have x:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Ico 0 1):=Complex.continuous_ofReal.continuousOn
  have f0:∀u∈Ico (0:ℝ) 1,4*(A.f u:ℂ)≠0:=fun u U=>
    mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr (O.fPos u U).ne')
  have qf:∀u∈Ico (0:ℝ) 1,(A.q:ℂ)^2*(A.f u:ℂ)≠0:=fun u U=>
    mul_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr O.q0)) (ofReal_ne_zero.mpr (O.fPos u U).ne')
  exact (((((x.neg.mul H).mul fp).div (f.const_mul 4) f0).add (H.div_const 2)).sub
    ((H.mul_const (A.w^2)).div (f.const_mul ((A.q:ℂ)^2)) qf)).mul (quadUC O z)

lemma quadInvTermC {A:Input} (O:InputOK A):ContinuousOn (quadInvTerm A) (Ico 0 1):=by
  have H:=O.complex_H_cont
  have f:=O.complex_f_cont
  have Hd:=O.complex_Hd_cont
  have x:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Ico 0 1):=Complex.continuous_ofReal.continuousOn
  have h0:∀u∈Ico (0:ℝ) 1,(A.H u:ℂ)≠0:=fun u U=>ofReal_ne_zero.mpr (O.HPos u U).ne'
  exact (((((x.const_mul (-(A.K:ℂ))).div_const 2).add ((f.mul Hd).div H h0)).mul O.ΦC).add
    (f.mul O.ΦdC)).add (((f.const_mul 4).div H h0).mul O.VC)

lemma quadMetricC {A:Input} (O:InputOK A) (z:FreeData):ContinuousOn (quadMetric A z) (Ico 0 1):=by
  have H:=O.complex_H_cont
  have f:=O.complex_f_cont
  have x:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Ico 0 1):=Complex.continuous_ofReal.continuousOn
  have h0:∀u∈Ico (0:ℝ) 1,(A.H u:ℂ)≠0:=fun u U=>ofReal_ne_zero.mpr (O.HPos u U).ne'
  have qf:∀u∈Ico (0:ℝ) 1,(A.q:ℂ)^2*(A.f u:ℂ)≠0:=fun u U=>
    mul_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr O.q0)) (ofReal_ne_zero.mpr (O.fPos u U).ne')
  have qf₁:∀u∈Ico (0:ℝ) 1,(A.q:ℂ)*(A.f u:ℂ)≠0:=fun u U=>
    mul_ne_zero (ofReal_ne_zero.mpr O.q0) (ofReal_ne_zero.mpr (O.fPos u U).ne')
  have W:= ((continuousOn_const : ContinuousOn (fun _ : ℝ=>A.w^2) (Ico 0 1)).div (f.const_mul ((A.q:ℂ)^2)) qf).mul (quadSC O z)
  have X:= ((continuousOn_const : ContinuousOn (fun _ : ℝ=>2*A.w) (Ico 0 1)).div (f.const_mul (A.q:ℂ)) qf₁).mul (quadXC O z)
  have Q:=((x.pow 2).const_mul 4 |>.div_const ((A.q:ℂ)^2) |>.const_add 1).mul (quadInvTermC O)
  exact (W.add X).add (((continuousOn_const : ContinuousOn (fun _ : ℝ=>(2:ℂ)) (Ico 0 1)).div H h0).mul
    (((Q.add (((x.pow 2).const_mul 2).mul O.VC)).sub
      ((((f.const_mul 4).mul x).div_const (A.K:ℂ)).mul O.VdC)).add (quadSumTermC O z)))

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
