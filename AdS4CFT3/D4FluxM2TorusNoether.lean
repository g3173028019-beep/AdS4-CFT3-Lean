import AdS4CFT3.D4FluxM2TorusCalibration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Rotating M2: variational charges and the closed-meridian boundary term

The azimuthal probe velocity is oriented by φ=ϕ−v t, so its positive
Noether generator is opposite the signed target φ momentum. Holding
w fixed, the induced determinant depends only on Ω=ω+w v. Actual
partial derivatives of the DBI+WZ density give S=wJ. With a closed
regular oriented meridian satisfying the derived calibration, the
Legendre energy minus S+J/2 integrates to zero, not an arbitrary
boundary correction. Open spike profiles need not share this result. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusNoether
open Matrix Real MeasureTheory
open D4FluxM2TorusCalibration
def reduced (r θ u h w Ω:ℝ):ℝ:= -density r θ u h w Ω+potential r θ h
def action (r θ u h w ω v:ℝ):ℝ:= -Real.sqrt (-(pull r θ u h w ω v).det)+potential r θ h
def momentum (r θ u h w Ω:ℝ):ℝ:=4*lineSq r u h*az r θ*Ω/density r θ u h w Ω
theorem helical (r θ u h w ω v:ℝ):
    action r θ u h w ω v=reduced r θ u h w (ω+w*v) := by rw [action,determinant];rfl
theorem radicand_jet (r θ u h w Ω:ℝ):
    HasDerivAt (radicand r θ u h w) (-8*lineSq r u h*az r θ*Ω) Ω := by
  have d:=((hasDerivAt_const Ω (g r*(az r θ+4*w^2))).sub
    ((((hasDerivAt_id' Ω).pow 2).const_mul 4).mul_const (az r θ))).const_mul (lineSq r u h)
  convert d using 1 <;> first | rfl | ring
theorem action_jet {r θ u h w Ω:ℝ} (ok:0<radicand r θ u h w Ω) :
    HasDerivAt (reduced r θ u h w) (momentum r θ u h w Ω) Ω := by
  have d:=((radicand_jet r θ u h w Ω).sqrt ok.ne').neg.add_const (potential r θ h)
  convert d using 1 <;> first | rfl | (unfold momentum density;ring)
theorem momentum_y {r θ u h w ω:ℝ} (ok:0<radicand r θ u h w ω) :
    deriv (fun x=>action r θ u h w x 0) ω=momentum r θ u h w ω := by
  simp_rw [helical,mul_zero,add_zero];exact (action_jet ok).deriv
private theorem helix_jet {f:ℝ→ℝ} {ω p:ℝ} (H:HasDerivAt f p ω) (w:ℝ) :
    deriv (fun v:ℝ=>f (ω+w*v)) 0=w*p := by
  calc
    _=w • deriv (fun x:ℝ=>f (ω+x)) (w*0):=deriv_comp_mul_left w (fun x:ℝ=>f (ω+x)) (0:ℝ)
    _=w*p:=by rw [mul_zero,deriv_comp_const_add,add_zero,H.deriv,smul_eq_mul]
theorem momentum_phi {r θ u h w ω:ℝ} (ok:0<radicand r θ u h w ω) :
    deriv (fun v=>action r θ u h w ω v) 0=w*momentum r θ u h w ω := by
  have eq:(fun v:ℝ=>action r θ u h w ω v)=fun v=>reduced r θ u h w (ω+w*v):=funext fun v=>helical r θ u h w ω v
  exact (congrArg (fun f:ℝ→ℝ=>deriv f 0) eq).trans (helix_jet (action_jet ok) w)

def J (r θ u h w ω:ℝ):ℝ:=deriv (fun z=>action r θ u h w z 0) ω
def S (r θ u h w ω:ℝ):ℝ:=deriv (fun v=>action r θ u h w ω v) 0
def E (r θ u h w ω:ℝ):ℝ:=ω*J r θ u h w ω-action r θ u h w ω 0
theorem spin_lock {r θ u h w ω:ℝ} (ok:0<radicand r θ u h w ω) :
    S r θ u h w ω=w*J r θ u h w ω := by rw [S,J,momentum_phi ok,momentum_y ok]
theorem density_relation {r θ u h w:ℝ} (ok:0<radicand r θ u h w (w+1/2))
    (cal:defect r θ u h w=0 ∧ 0≤calibration r θ u h w) :
    let ω:=w+1/2
    E r θ u h w ω-S r θ u h w ω-J r θ u h w ω/2=2*w*primitiveSlope r θ u h := by
  dsimp only;rw [E,spin_lock ok,helical,mul_zero,add_zero,reduced,(saturated ..).mpr cal]
  unfold calibration;ring

def surplus (w:ℝ) (r θ u h:ℝ→ℝ) (t:ℝ):ℝ:=
  E (r t) (θ t) (u t) (h t) w (w+1/2)-S (r t) (θ t) (u t) (h t) w (w+1/2)-
    J (r t) (θ t) (u t) (h t) w (w+1/2)/2
theorem primitive_jet {r θ:ℝ→ℝ} {u h t:ℝ} (dr:HasDerivAt r u t) (dθ:HasDerivAt θ h t) :
    HasDerivAt (fun s=>r s*cos (θ s)) (primitiveSlope (r t) (θ t) u h) t := by
  convert dr.mul dθ.cos using 1;unfold primitiveSlope;ring
theorem endpoints {w a b:ℝ} {r θ u h:ℝ→ℝ}
    (dr:∀t,HasDerivAt r (u t) t) (dθ:∀t,HasDerivAt θ (h t) t)
    (reg:∀t,0<radicand (r t) (θ t) (u t) (h t) w (w+1/2))
    (cal:∀t,defect (r t) (θ t) (u t) (h t) w=0 ∧ 0≤calibration (r t) (θ t) (u t) (h t) w)
    (hi:IntervalIntegrable (fun t=>primitiveSlope (r t) (θ t) (u t) (h t)) volume a b) :
    (∫ t:ℝ in a..b,surplus w r θ u h t)=2*w*(r b*cos (θ b)-r a*cos (θ a)) := by
  have s:(fun t=>surplus w r θ u h t)=fun t=>2*w*primitiveSlope (r t) (θ t) (u t) (h t):=
    funext fun t=>density_relation (reg t) (cal t)
  rw [s,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>r t*cos (θ t))
    (fun t _=>primitive_jet (dr t) (dθ t)) hi]
theorem closed {w a b:ℝ} {r θ u h:ℝ→ℝ}
    (dr:∀t,HasDerivAt r (u t) t) (dθ:∀t,HasDerivAt θ (h t) t)
    (reg:∀t,0<radicand (r t) (θ t) (u t) (h t) w (w+1/2))
    (cal:∀t,defect (r t) (θ t) (u t) (h t) w=0 ∧ 0≤calibration (r t) (θ t) (u t) (h t) w)
    (hi:IntervalIntegrable (fun t=>primitiveSlope (r t) (θ t) (u t) (h t)) volume a b)
    (rc:r b=r a) (θc:cos (θ b)=cos (θ a)) : (∫t:ℝ in a..b,surplus w r θ u h t)=0 := by
  rw [endpoints dr dθ reg cal hi,rc,θc,sub_self,mul_zero]
end AdS4CFT3.D4FluxM2TorusNoether
#print axioms AdS4CFT3.D4FluxM2TorusNoether.spin_lock
#print axioms AdS4CFT3.D4FluxM2TorusNoether.closed
