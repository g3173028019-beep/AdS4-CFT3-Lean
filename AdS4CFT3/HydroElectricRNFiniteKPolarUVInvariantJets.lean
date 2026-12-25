import AdS4CFT3.HydroElectricRNFiniteKPolarUVMetricRates
/-!
# Right derivatives of the true invariant and reconstruction source profiles

The master equations have regular coefficients at x=0.
We extend both coupled invariant acceleration functions
continuously to the boundary in terms of the actual H′
function, not its singular divided expression. Their one-sided
derivatives and the integrating-factor curve's first derivative
therefore follow rigorously from the interior equations.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def regAlpha (A:Input) (u:ℝ):ℂ:=(A.K:ℂ)+8*(A.a:ℂ)*(A.f u:ℂ)/(A.H u:ℂ)
def regBeta (A:Input) (u:ℝ):ℂ:=
  -((A.K:ℂ)*(u:ℂ)+(A.b u).fp)/(A.H u:ℂ)+
    2*(A.f u:ℂ)*(A.Hd u:ℂ)/(A.H u:ℂ)^2
def regPhiAccel (A:Input) (u:ℝ):ℂ:=
  ((-(A.a:ℂ)*A.w^2/(A.f u:ℂ)+regAlpha A u+(A.Hd u:ℂ)*regBeta A u)*A.Φ u+
    4*regBeta A u*A.V u-(A.b u).fp*A.Φd u)/(A.f u:ℂ)
def regVAccel (A:Input) (u:ℝ):ℂ:=
  ((-(A.a:ℂ)*A.w^2/(A.f u:ℂ)+regAlpha A u)*A.V u+
    (A.a:ℂ)*((A.H u:ℂ)*regBeta A u+(A.b u).fp)*A.Φ u+
    2*(A.a:ℂ)*(A.f u:ℂ)*A.Φd u-(A.b u).fp*A.Vd u)/(A.f u:ℂ)

lemma regAlpha_eq (A:Input) (u:ℝ):regAlpha A u=(A.b u).α:=by
  unfold regAlpha Input.K Input.b Background.α Background.K
  push_cast <;> rfl
lemma regBeta_eq {A:Input} (O:InputOK A) {u:ℝ} (U:u∈Ioo 0 1):
    regBeta A u=(A.b u).β:=by
  unfold regBeta
  rw [O.Hd_eq U]
  unfold Input.K Input.b Background.β Background.K
  push_cast <;> rfl

lemma regAlphaC {A:Input} (O:InputOK A):ContinuousOn (regAlpha A) (Ico 0 1):=
  (((O.complex_f_cont.const_mul (8*(A.a:ℂ))).div O.complex_H_cont
    (fun u U=>ofReal_ne_zero.mpr (O.HPos u U).ne')).const_add _)

lemma regBetaC {A:Input} (O:InputOK A):ContinuousOn (regBeta A) (Ico 0 1):=by
  have H:=O.complex_H_cont
  have f:=O.complex_f_cont
  have Hd:=O.complex_Hd_cont
  have fp:=O.complex_fp_cont
  have x:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Ico 0 1):=Complex.continuous_ofReal.continuousOn
  have H0:∀u∈Ico (0:ℝ) 1,(A.H u:ℂ)≠0:=fun u U=>ofReal_ne_zero.mpr (O.HPos u U).ne'
  exact ((((x.const_mul (A.K:ℂ)).add fp).neg.div H H0)).add
    (((f.const_mul 2).mul Hd).div (H.pow 2) (fun u U=>pow_ne_zero 2 (H0 u U)))

lemma regPhiAccelC {A:Input} (O:InputOK A):ContinuousOn (regPhiAccel A) (Ico 0 1):=by
  have f:=O.complex_f_cont
  have F:∀u∈Ico (0:ℝ) 1,(A.f u:ℂ)≠0:=fun u U=>ofReal_ne_zero.mpr (O.fPos u U).ne'
  have B:=regBetaC O
  have C:=regAlphaC O
  have Hd:=O.complex_Hd_cont
  exact ((((((continuousOn_const : ContinuousOn (fun _ : ℝ=> -(A.a:ℂ)*A.w^2) (Ico 0 1)).div f F).add C).add (Hd.mul B)).mul O.ΦC).add
    ((B.const_mul 4).mul O.VC) |>.sub (O.complex_fp_cont.mul O.ΦdC)).div f F

lemma regVAccelC {A:Input} (O:InputOK A):ContinuousOn (regVAccel A) (Ico 0 1):=by
  have f:=O.complex_f_cont
  have F:∀u∈Ico (0:ℝ) 1,(A.f u:ℂ)≠0:=fun u U=>ofReal_ne_zero.mpr (O.fPos u U).ne'
  have B:=regBetaC O
  have C:=regAlphaC O
  have H:=O.complex_H_cont
  have fp:=O.complex_fp_cont
  exact ((((((continuousOn_const : ContinuousOn (fun _ : ℝ=> -(A.a:ℂ)*A.w^2) (Ico 0 1)).div f F).add C).mul O.VC).add
    ((((H.mul B).add fp).const_mul (A.a:ℂ)).mul O.ΦC)).add
    ((f.const_mul (2*(A.a:ℂ))).mul O.ΦdC) |>.sub (fp.mul O.VdC)).div f F

lemma phiAccel_actual {A:Input} (O:InputOK A) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt A.Φd (regPhiAccel A u) u:=by
  apply (O.φdd u U).congr_deriv
  unfold regPhiAccel
  rw [regAlpha_eq,regBeta_eq O U,O.Hd_eq U]
  ring
lemma vAccel_actual {A:Input} (O:InputOK A) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt A.Vd (regVAccel A u) u:=by
  apply (O.vdd u U).congr_deriv
  unfold regVAccel
  rw [regAlpha_eq,regBeta_eq O U]
  have e:(A.b u).H=(A.H u:ℂ):=rfl
  rw [e]
  ring
  -- The two quotient terms have a common denominator.

lemma input_Hd_actual {A:Input} (O:InputOK A) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (fun x=>(A.Hd x:ℂ)) (-8*(A.a:ℂ)) u:=by
  have x0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have g:=(((O.HDComplex U).sub (hasDerivAt_const u (A.K:ℂ)))).fun_div (clockD u) x0
  have h:=g.sub ((clockD u).const_mul (4*(A.a:ℂ)))
  apply (h.congr_of_eventuallyEq ?_).congr_deriv
  · simp only [Pi.sub_apply,sub_zero,mul_one]
    unfold Input.b Background.Hd Background.K Input.K
    push_cast
    field_simp [x0]
    ring
  · filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    rw [O.Hd_eq X]
    simp [Input.b,Background.Hd,Background.K,Input.K]

theorem input_right_derivatives {A:Input} (O:InputOK A):
    HasDerivWithinAt (fun u=>(A.f u:ℂ)) (A.b 0).fp (Ici 0) 0 ∧
    HasDerivWithinAt (fun u=>(A.H u:ℂ)) (A.Hd 0:ℂ) (Ici 0) 0 ∧
    HasDerivWithinAt (fun u=>(A.Hd u:ℂ)) (-8*(A.a:ℂ)) (Ici 0) 0 ∧
    HasDerivWithinAt A.Φ (A.Φd 0) (Ici 0) 0 ∧
    HasDerivWithinAt A.Φd (regPhiAccel A 0) (Ici 0) 0 ∧
    HasDerivWithinAt A.V (A.Vd 0) (Ici 0) 0 ∧
    HasDerivWithinAt A.Vd (regVAccel A 0) (Ici 0) 0:=by
  refine ⟨boundary_derivative O.complex_f_cont O.complex_fp_cont (fun x X=>O.fpD X),?_,
    boundary_derivative O.complex_Hd_cont continuousOn_const (fun x X=>input_Hd_actual O X),
    boundary_derivative O.ΦC O.ΦdC O.φd,
    boundary_derivative O.ΦdC (regPhiAccelC O) (fun x X=>phiAccel_actual O X),
    boundary_derivative O.VC O.VdC O.vd,
    boundary_derivative O.VdC (regVAccelC O) (fun x X=>vAccel_actual O X)⟩
  exact boundary_derivative (D:=fun u:ℝ=>(A.Hd u:ℂ)) O.complex_H_cont O.complex_Hd_cont
    (fun x X=>(O.HD x X).ofReal_comp)

theorem quadU_right {A:Input} (O:InputOK A) (z:FreeData)
    (H0:A.H 0=A.K):
    HasDerivWithinAt (quadU A z) (-A.Φ 0) (Ici 0) 0:=by
  have F:=O.complex_f_cont
  have f0:∀u∈Ico (0:ℝ) 1,2*(A.f u:ℂ)≠0:=fun u U=>
    mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr (O.fPos u U).ne')
  have Hn:(A.H 0:ℂ)≠0:=ofReal_ne_zero.mpr (O.HPos 0 (by norm_num)).ne'
  have D:=((O.complex_fp_cont.div (F.const_mul 2) f0).mul (quadUC O z)).add (uSourceC O)
  have h:=boundary_derivative (quadUC O z) D (fun x X=>quadUD O z X)
  apply h.congr_deriv
  change (A.b 0).fp/(2*(A.f 0:ℂ))*quadU A z 0+uSource A 0=_
  unfold Input.b Background.fp uSource
  simp only [ofReal_zero,zero_mul,mul_zero,zero_div,zero_pow,OfNat.ofNat_ne_zero,
    not_false_eq_true,add_zero,zero_add,sub_zero]
  rw [←H0]
  field_simp [Hn]
  push_cast
  ring

theorem quadΞ_right {A:Input} (O:InputOK A) (z:FreeData):
    HasDerivWithinAt (quadΞ A z) 0 (Ici 0) 0:=by
  have h:=boundary_derivative (quadΞC O z) (quadΞdC O z) (fun x X=>quadΞD O z X)
  apply h.congr_deriv
  unfold quadΞd
  rw [quadSd_zero]
  ring

/-- Multiplication by the radius needs only a continuous
coefficient at the UV endpoint. -/
lemma radius_mul_right {G:ℝ→ℂ} (C:ContinuousOn G (Ico 0 1)):
    HasDerivWithinAt (fun u:ℝ=>(u:ℂ)*G u) (G 0) (Ici 0) 0:=by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left]
  apply (endLeft_Ico C).congr'
  filter_upwards [self_mem_nhdsWithin] with u (U:0<u)
  have n:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.ne'
  unfold slope
  simp only [ofReal_zero,zero_mul,sub_zero,Complex.real_smul,ofReal_inv,vsub_eq_sub]
  field_simp [n]

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
