import AdS4CFT3.HydroElectricRNFiniteKPolarQuadratureGaugeUV
/-!
# Regular metric slope quotients at the AdS boundary

For the true global quadrature solution, every metric slope
vanishes at x=0. The quotients h'(x)/x extend continuously
to the boundary. This coordinate-regular rate system is
particularly convenient for deriving the metric x² source
corrections and x³ normal coefficients without treating
coordinate-singular Einstein rows as Taylor series.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def rateS (A:Input) (z:FreeData) (u:ℝ):ℂ:= -(A.H u:ℂ)/(A.f u:ℂ)*quadU A z u
def rateY (A:Input) (z:FreeData) (u:ℝ):ℂ:=
  ((A.K:ℂ)-(A.H u:ℂ))/(2*(A.f u:ℂ))*quadU A z u+
    (A.Hd u:ℂ)/(A.H u:ℂ)*A.Φ u+A.Φd u+4*A.V u/(A.H u:ℂ)
def rateX (A:Input) (z:FreeData) (u:ℝ):ℂ:=
  ((A.K:ℂ)-(A.H u:ℂ))*quadΞ A z u-A.w/(A.q:ℂ)*rateS A z u
def rateT (A:Input) (z:FreeData) (u:ℝ):ℂ:=
  A.w/((A.q:ℂ)*(A.f u:ℂ))*rateX A z u-
    ((A.K:ℂ)-(A.H u:ℂ))/(2*(A.f u:ℂ))*quadMetric A z u-
    4*(u:ℂ)*quadW A z u/((A.q:ℂ)*(A.f u:ℂ))-rateY A z u

lemma rateSC {A:Input} (O:InputOK A) (z:FreeData):ContinuousOn (rateS A z) (Ico 0 1):=
  (O.complex_H_cont.neg.div O.complex_f_cont
    (fun u U=>ofReal_ne_zero.mpr (O.fPos u U).ne')).mul (quadUC O z)
lemma rateYC {A:Input} (O:InputOK A) (z:FreeData):ContinuousOn (rateY A z) (Ico 0 1):=by
  have H:=O.complex_H_cont
  have f:=O.complex_f_cont
  have Hd:=O.complex_Hd_cont
  have f0:∀u∈Ico (0:ℝ) 1,2*(A.f u:ℂ)≠0:=fun u U=>
    mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr (O.fPos u U).ne')
  have H0:∀u∈Ico (0:ℝ) 1,(A.H u:ℂ)≠0:=fun u U=>ofReal_ne_zero.mpr (O.HPos u U).ne'
  exact (((((continuousOn_const.sub H).div (f.const_mul 2) f0).mul (quadUC O z)).add
    ((Hd.div H H0).mul O.ΦC)).add O.ΦdC).add ((O.VC.const_mul 4).div H H0)
lemma rateXC {A:Input} (O:InputOK A) (z:FreeData):ContinuousOn (rateX A z) (Ico 0 1):=
  ((continuousOn_const.sub O.complex_H_cont).mul (quadΞC O z)).sub
    ((rateSC O z).const_mul _)
lemma rateTC {A:Input} (O:InputOK A) (z:FreeData):ContinuousOn (rateT A z) (Ico 0 1):=by
  have H:=O.complex_H_cont
  have f:=O.complex_f_cont
  have qf:∀u∈Ico (0:ℝ) 1,(A.q:ℂ)*(A.f u:ℂ)≠0:=fun u U=>
    mul_ne_zero (ofReal_ne_zero.mpr O.q0) (ofReal_ne_zero.mpr (O.fPos u U).ne')
  have tf:∀u∈Ico (0:ℝ) 1,2*(A.f u:ℂ)≠0:=fun u U=>
    mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr (O.fPos u U).ne')
  have x:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Ico 0 1):=Complex.continuous_ofReal.continuousOn
  exact (((((continuousOn_const : ContinuousOn (fun _ : ℝ=>A.w) (Ico 0 1)).div (f.const_mul (A.q:ℂ)) qf).mul (rateXC O z)).sub
    ((((continuousOn_const : ContinuousOn (fun _ : ℝ=>(A.K:ℂ)) (Ico 0 1)).sub H).div (f.const_mul 2) tf).mul (quadMetricC O z))).sub
    (((x.const_mul 4).mul (quadWC O z)).div (f.const_mul _) qf)).sub (rateYC O z)

lemma rate_s_actual (A:Input) (z:FreeData) (u:ℝ):
    ((quadProfile A z).d u).S=(u:ℂ)*rateS A z u:=by
  rw [quadProfile_Sd]
  unfold quadSd rateS
  ring

lemma rate_y_actual {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    ((quadProfile A z).d u).Y=(u:ℂ)*rateY A z u:=by
  have e:=compatible_y_slope (A.b u) (O.nonzero U) ((quadProfile A z).p u)
    (quad_compatible O z U).1
  change (first (A.b u) ((quadProfile A z).p u)).Y=_
  rw [e]
  have h:(A.H u:ℂ)-(u:ℂ)*(A.Hd u:ℂ)=(A.K:ℂ)+4*(A.a:ℂ)*(u:ℂ)^2:=by
    exact_mod_cast O.Hidentity u ⟨U.1.le,U.2⟩
  have eK:(A.K:ℂ)=(A.a:ℂ)*(A.q:ℂ)^2:=by simp [Input.K]
  rw [eK] at h
  unfold quadProfile Profile.p quadY rateY Input.b Background.fp Background.K
  push_cast
  have f0:(A.f u:ℂ)≠0:=(O.nonzero U).f
  have H0:(A.H u:ℂ)≠0:=(O.nonzero U).H
  rw [eK]
  field_simp [f0,H0]
  linear_combination (norm:=ring) 2*(A.f u:ℂ)*A.Φ u*h

lemma rate_x_actual {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    ((quadProfile A z).d u).X=(u:ℂ)*rateX A z u:=by
  change (A.b u).fp/(A.f u:ℂ)*(quadX A z u+A.w/(2*(A.q:ℂ))*quadS A z u)-
    A.w/(A.q:ℂ)*((quadProfile A z).d u).S=_
  rw [rate_s_actual]
  unfold quadX rateX Input.b Background.fp Background.K Input.K
  push_cast
  have f0:(A.f u:ℂ)≠0:=(O.nonzero U).f
  field_simp [f0] <;> ring

lemma rate_t_actual {A:Input} (O:InputOK A) (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    ((quadProfile A z).d u).T=(u:ℂ)*rateT A z u:=by
  change A.w/((A.q:ℂ)*(A.f u:ℂ))*((quadProfile A z).d u).X-
    (A.b u).fp/(2*(A.f u:ℂ))*quadMetric A z u-
    4*(u:ℂ)^2*((quadProfile A z).p u).W (A.b u)/((A.q:ℂ)*(A.f u:ℂ))-
    ((quadProfile A z).d u).Y=_
  rw [rate_x_actual O z U,rate_y_actual O z U,quadProfile_W O z u]
  unfold rateT Input.b Background.fp Background.K Input.K
  push_cast
  ring

/-- Exact radial first derivatives have a regular rate on the
open interval; the four right derivatives vanish at x=0. -/
theorem metric_boundary_first_derivatives {A:Input} (O:InputOK A) (z:FreeData):
    HasDerivWithinAt (quadS A z) 0 (Ici 0) 0 ∧
    HasDerivWithinAt (quadY A z) 0 (Ici 0) 0 ∧
    HasDerivWithinAt (quadX A z) 0 (Ici 0) 0 ∧
    HasDerivWithinAt (quadMetric A z) 0 (Ici 0) 0:=by
  let p:=quadProfile A z
  have x:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Ico 0 1):=Complex.continuous_ofReal.continuousOn
  have S:=boundary_derivative (quadSC O z) (x.mul (rateSC O z))
    (fun u U=> (quadrature_actual_jet O z U).Sd.congr_deriv (rate_s_actual A z u))
  have Y:=boundary_derivative (quadYC O z) (x.mul (rateYC O z))
    (fun u U=> (quadrature_actual_jet O z U).Yd.congr_deriv (rate_y_actual O z U))
  have X:=boundary_derivative (quadXC O z) (x.mul (rateXC O z))
    (fun u U=> (quadrature_actual_jet O z U).Xd.congr_deriv (rate_x_actual O z U))
  have T:=boundary_derivative (quadMetricC O z) (x.mul (rateTC O z))
    (fun u U=> (quadrature_actual_jet O z U).Td.congr_deriv (rate_t_actual O z U))
  simpa only [Pi.mul_apply,ofReal_zero,zero_mul] using And.intro S (And.intro Y (And.intro X T))

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
