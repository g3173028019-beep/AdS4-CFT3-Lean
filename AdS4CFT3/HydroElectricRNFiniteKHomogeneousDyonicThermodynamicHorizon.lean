import Mathlib
/-!
# Normal mass and charge variations of a real dyonic horizon

At fixed four-dimensional Maxwell coupling A>0, solve the
blackening zero *exactly* for the mass coefficient as a
function of the horizon inverse radius and two independent
scaled charge components. This constructs a genuine real
nearby solution family, not an assumed derivative of an
unknown horizon position. Its area and surface-gravity
derivatives implement the planar dyonic first law, and its
nonextremal horizon variation is equivalent to the original
static scalar mass/parallel-charge normal modes.
-/
noncomputable section
open Set Filter
open scoped Topology
set_option maxHeartbeats 250000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousThermodynamic

def effCharge (A q p:ℝ):ℝ:=(q^2+p^2)/A
def massAtHorizon (A q p H:ℝ):ℝ:=H⁻¹^3+effCharge A q p*H
def braneBlackening (A m q p u:ℝ):ℝ:=1-m*u^3+effCharge A q p*u^4
def horizonArea (H:ℝ):ℝ:=H⁻¹^2
def horizonTemperature (A q p H τ:ℝ):ℝ:=τ*(3*H⁻¹-effCharge A q p*H^3)/(4*Real.pi)

lemma horizon_is_exact {H:ℝ} (H0:H≠0) (A q p:ℝ):
    braneBlackening A (massAtHorizon A q p H) q p H=0:=by
  unfold braneBlackening massAtHorizon
  field_simp [H0]
  ring
lemma field_blackening_derivative (A m q p u:ℝ):
    HasDerivAt (braneBlackening A m q p) (-3*m*u^2+4*effCharge A q p*u^3) u:=by
  have X:HasDerivAt id 1 u:=hasDerivAt_id u
  apply (((hasDerivAt_const u (1:ℝ)).fun_sub ((X.fun_pow 3).const_mul m)).fun_add
    ((X.fun_pow 4).const_mul (effCharge A q p))).congr_deriv
  simp only [id_eq]
  ring
lemma horizon_blackening_derivative {H:ℝ} (H0:H≠0) (A q p:ℝ):
    HasDerivAt (braneBlackening A (massAtHorizon A q p H) q p)
      (-3/H+effCharge A q p*H^3) H:=by
  apply (field_blackening_derivative A (massAtHorizon A q p H) q p H).congr_deriv
  unfold massAtHorizon
  field_simp [H0]
  ring
lemma actual_surface_gravity {H:ℝ} (H0:H≠0) (A q p τ:ℝ):
    horizonTemperature A q p H τ=
      -τ*deriv (braneBlackening A (massAtHorizon A q p H) q p) H/(4*Real.pi):=by
  rw [(horizon_blackening_derivative H0 A q p).deriv]
  unfold horizonTemperature
  simp only [div_eq_mul_inv]
  ring

lemma effCharge_derivative (A q p dq dp:ℝ) :
    HasDerivAt (fun t:ℝ=>effCharge A (q+t*dq) (p+t*dp)) (2*(q*dq+p*dp)/A) 0:=by
  have T:HasDerivAt id 1 (0:ℝ):=hasDerivAt_id 0
  have Q:HasDerivAt (fun t:ℝ=>q+t*dq) dq 0:=by simpa using (T.mul_const dq).const_add q
  have P:HasDerivAt (fun t:ℝ=>p+t*dp) dp 0:=by simpa using (T.mul_const dp).const_add p
  apply (((Q.fun_pow 2).fun_add (P.fun_pow 2)).div_const A).congr_deriv
  norm_num
  ring

def horizonRay (h t:ℝ):ℝ:=1+h*t
def electricChargeRay (A c Q P t:ℝ):ℝ:=A*c+t*Q
def magneticChargeRay (A b Q P t:ℝ):ℝ:=A*b+t*P

/-- In normalized RN variables Q is the radial scalar normal
charge and P the independent orthogonal magnetic angle mode. -/
def normalDq (c b Q P:ℝ):ℝ:=-c*Q-b*P
def normalDp (c b Q P:ℝ):ℝ:=-b*Q+c*P

lemma effCharge_unit {A c b:ℝ} (A0:A≠0) (C:c^2+b^2=1):
    effCharge A (A*c) (A*b)=A:=by
  unfold effCharge
  apply (div_eq_iff A0).mpr
  linear_combination A^2*C
lemma effCharge_normal_derivative {A c b:ℝ} (A0:A≠0) (C:c^2+b^2=1) (Q P:ℝ):
    HasDerivAt (fun t:ℝ=>effCharge A (A*c+t*normalDq c b Q P) (A*b+t*normalDp c b Q P)) (-2*Q) 0:=by
  apply (effCharge_derivative A (A*c) (A*b) (normalDq c b Q P) (normalDp c b Q P)).congr_deriv
  unfold normalDq normalDp
  apply (div_eq_iff A0).mpr
  linear_combination -2*A*Q*C

def normalMassRay (A c b Q P h t:ℝ):ℝ:=
  massAtHorizon A (A*c+t*normalDq c b Q P) (A*b+t*normalDp c b Q P) (horizonRay h t)
def normalThermalRay (A c b Q P h B t:ℝ):ℝ:=
  horizonTemperature A (A*c+t*normalDq c b Q P) (A*b+t*normalDp c b Q P) (horizonRay h t) (1-B*t)

lemma horizon_ray_deriv (h:ℝ):HasDerivAt (horizonRay h) h 0:=by
  change HasDerivAt (fun t:ℝ=>1+h*t) h 0
  simpa only [id_eq,mul_one] using ((hasDerivAt_id (0:ℝ)).const_mul h).const_add 1
lemma actual_horizon_area_derivative (h:ℝ):
    HasDerivAt (fun t=>horizonArea (horizonRay h t)) (-2*h) 0:=by
  have H:=horizon_ray_deriv h
  have I:=H.inv (by simp [horizonRay])
  apply (I.fun_pow 2).congr_deriv
  norm_num [horizonRay]

theorem actual_mass_normal_derivative {A c b:ℝ} (A0:A≠0) (C:c^2+b^2=1) (Q P h:ℝ):
    HasDerivAt (normalMassRay A c b Q P h) ((A-3)*h-2*Q) 0:=by
  have H:=horizon_ray_deriv h
  have I:=H.inv (by simp [horizonRay])
  have E:=effCharge_normal_derivative A0 C Q P
  apply ((I.fun_pow 3).fun_add (E.fun_mul H)).congr_deriv
  simp only [Pi.inv_apply,horizonRay,mul_zero,add_zero]
  norm_num
  rw [effCharge_unit A0 C]
  ring

theorem actual_temperature_normal_derivative {A c b:ℝ} (A0:A≠0) (C:c^2+b^2=1) (Q P h B:ℝ):
    HasDerivAt (normalThermalRay A c b Q P h B)
      ( (-(3-A)*B-3*(1+A)*h+2*Q)/(4*Real.pi)) 0:=by
  have H:=horizon_ray_deriv h
  have I:=H.inv (by simp [horizonRay])
  have E:=effCharge_normal_derivative A0 C Q P
  have τ:HasDerivAt (fun t:ℝ=>1-B*t) (-B) 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul B).const_sub 1
  apply ((τ.fun_mul ((I.const_mul 3).fun_sub (E.fun_mul (H.fun_pow 3)))).div_const (4*Real.pi)).congr_deriv
  simp only [Pi.inv_apply,horizonRay,mul_zero,add_zero,sub_zero]
  norm_num
  rw [effCharge_unit A0 C]
  ring

theorem nonextremal_normal_horizon_shift {A c b:ℝ} (A0:A≠0) (hot:A<3)
    (C:c^2+b^2=1) (M Q P B:ℝ):
    let h:= -(M+2*Q)/(3-A)
    HasDerivAt (normalMassRay A c b Q P h) M 0 ∧
    HasDerivAt (fun t=>horizonArea (horizonRay h t)) (2*(M+2*Q)/(3-A)) 0 ∧
    HasDerivAt (normalThermalRay A c b Q P h B)
      ((-(3-A)*B+3*(1+A)*(M+2*Q)/(3-A)+2*Q)/(4*Real.pi)) 0:=by
  let h:= -(M+2*Q)/(3-A)
  have n:3-A≠0:=sub_ne_zero.mpr hot.ne'
  refine ⟨(actual_mass_normal_derivative A0 C Q P h).congr_deriv ?_,
    (actual_horizon_area_derivative h).congr_deriv ?_,
    (actual_temperature_normal_derivative A0 C Q P h B).congr_deriv ?_⟩
  all_goals unfold h;field_simp [n] <;>ring

/-- At A=3 the first-order area shift is not fixed by the
normal mass/charge constraint; a smooth horizon ray can only
be tangent to the extremal mass-charge locus. -/
theorem extremal_normal_charge_constraint {c b:ℝ} (C:c^2+b^2=1) (M Q P h:ℝ)
    (D:HasDerivAt (normalMassRay 3 c b Q P h) M 0):M= -2*Q:=by
  have E:=D.unique (actual_mass_normal_derivative (by norm_num: (3:ℝ)≠0) C Q P h)
  simpa using E

/-- The exact branch is the outer simple horizon whenever the
surface gravity has the hot sign, not just an algebraic zero. -/
theorem exact_outer_horizon {A q p H:ℝ} (AP:0<A) (HP:0<H)
    (T:0<3/H-effCharge A q p*H^3) :
    ∀u∈Ico (0:ℝ) H,0<braneBlackening A (massAtHorizon A q p H) q p u:=by
  let m:=massAtHorizon A q p H
  let a:=effCharge A q p
  have an:0≤a:=by unfold a effCharge;positivity
  have E:(-3*m+4*a*H)*H^2= -3/H+a*H^3:=by
    unfold m massAtHorizon a
    field_simp [HP.ne']
    ring
  have D: -3*m+4*a*H<0:=by
    by_contra! V
    have K:=mul_nonneg V (sq_nonneg H)
    rw [E] at K
    change 0<3/H-a*H^3 at T
    rw [neg_div] at K
    linarith
  have S:StrictAntiOn (braneBlackening A m q p) (Icc 0 H):=by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 H)
    · intro u U;exact (field_blackening_derivative A m q p u).continuousAt.continuousWithinAt
    · intro u U
      rw [interior_Icc] at U
      rw [(field_blackening_derivative A m q p u).deriv]
      have N: -3*m+4*a*u<0:=by nlinarith [mul_nonneg an (sub_nonneg.mpr U.2.le)]
      have Q:0<u^2:=sq_pos_of_pos U.1
      have K:=mul_neg_of_pos_of_neg Q N
      change -3*m*u^2+4*a*u^3<0
      linarith [show u^2*(-3*m+4*a*u)= -3*m*u^2+4*a*u^3 by ring]
  intro u U
  have F:=S ⟨U.1,U.2.le⟩ ⟨HP.le,le_rfl⟩ U.2
  have H0:braneBlackening A m q p H=0:=horizon_is_exact HP.ne' _ _ _
  rw [H0] at F
  exact F

/-- All nearby rays through a positive-temperature background
give the real physical outer black-brane horizon. -/
theorem actual_normal_nearby_horizons {A c b:ℝ} (AP:0<A) (hot:A<3) (C:c^2+b^2=1)
    (Q P h:ℝ):
    ∀ᶠ t in 𝓝 (0:ℝ),
      let r:=horizonRay h t
      let q:=A*c+t*normalDq c b Q P
      let p:=A*b+t*normalDp c b Q P
      let m:=normalMassRay A c b Q P h t
      0<r ∧ braneBlackening A m q p r=0 ∧
        (∀u∈Ico (0:ℝ) r,0<braneBlackening A m q p u):=by
  have RC:ContinuousAt (horizonRay h) 0:=(horizon_ray_deriv h).continuousAt
  have EC:ContinuousAt (fun t:ℝ=>effCharge A (A*c+t*normalDq c b Q P) (A*b+t*normalDp c b Q P)) 0:=
    (effCharge_normal_derivative AP.ne' C Q P).continuousAt
  have HC:ContinuousAt (fun t:ℝ=>3/(horizonRay h t)-
      effCharge A (A*c+t*normalDq c b Q P) (A*b+t*normalDp c b Q P)*(horizonRay h t)^3) 0:=
    (continuousAt_const.div RC (by simp [horizonRay])).sub (EC.mul (RC.pow 3))
  have K:0<3/(horizonRay h 0)-effCharge A (A*c+0*normalDq c b Q P) (A*b+0*normalDp c b Q P)*(horizonRay h 0)^3:=by
    simp [horizonRay,effCharge_unit AP.ne' C]
    linarith
  filter_upwards [RC (Ioi_mem_nhds (show 0<horizonRay h 0 by simp [horizonRay])),HC (Ioi_mem_nhds K)] with t RP TP
  exact ⟨RP,horizon_is_exact RP.ne' _ _ _,exact_outer_horizon AP RP TP⟩

/-- Normalized mass, horizon entropy and two independent
charges obey the planar first law along the *actual*
outer-horizon parameter family. A perturbation purely
orthogonal to the background charge leaves mass and entropy
unchanged at first order. The area here is H^{-2}, so the
thermal coefficient has the corresponding 2π normalization. -/
theorem actual_normal_first_law {A c b:ℝ} (AP:0<A) (C:c^2+b^2=1) (Q P h:ℝ):
    let δS:ℝ:= -2*h
    let δm:ℝ:=(A-3)*h-2*Q
    let δq:=normalDq c b Q P
    let δp:=normalDp c b Q P
    HasDerivAt (normalMassRay A c b Q P h) δm 0∧
      HasDerivAt (fun t=>horizonArea (horizonRay h t)) δS 0∧
      δm=2*Real.pi*horizonTemperature A (A*c) (A*b) 1 1*δS+2*(c*δq+b*δp):=by
  refine ⟨actual_mass_normal_derivative AP.ne' C Q P h,actual_horizon_area_derivative h,?_⟩
  have D:c*normalDq c b Q P+b*normalDp c b Q P= -Q:=by
    unfold normalDq normalDp
    linear_combination (norm:=ring) -Q*C
  change (A-3)*h-2*Q=2*Real.pi*horizonTemperature A (A*c) (A*b) 1 1*(-2*h)+2*(c*normalDq c b Q P+b*normalDp c b Q P)
  rw [D]
  unfold horizonTemperature
  rw [effCharge_unit AP.ne' C]
  norm_num
  field_simp [Real.pi_ne_zero]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousThermodynamic
