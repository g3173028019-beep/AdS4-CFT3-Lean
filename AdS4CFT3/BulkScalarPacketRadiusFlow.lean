import AdS4CFT3.BulkScalarPacketUnitChart
import AdS4CFT3.BulkScalarPacketShapeGauss
import AdS4CFT3.BulkScalarPacketNestingKernel

/-!
# Differentiating the true disk energy along a translated dilation

With r=exp(t) and disk center (a+r vx,b+r vy), the normalized cap
charts all share the same reference half-ball. This avoids choosing a
radial cutoff separately on each disk. The spatial weight z^(2d-2),
the cap Jacobian, and both inverse and direct radius factors are kept
separate. The source f is the scalar amplitude and q its kinetic
quadratic density; no positivity of the pointwise mass potential is used.
-/
noncomputable section
open Real MeasureTheory Set Filter
namespace AdS4CFT3.ScalarPacket.Shape
open BulkBallGravity

def orbit (a b vx vy t : ℝ) (p : Three) := center a b+exp t • (p+translate vx vy)
def speed (vx vy t : ℝ) (p : Three) := exp t • (p+translate vx vy)
def along (f : Three→ℝ) (a b vx vy t : ℝ) (p : Three) :=
  fderiv ℝ f (orbit a b vx vy t p) (speed vx vy t p)
def pref (c t : ℝ) := exp (c*t)

theorem orbit_jet (a b vx vy t : ℝ) (p : Three) :
    HasDerivAt (fun s=>orbit a b vx vy s p) (speed vx vy t p) t :=
  ((Real.hasDerivAt_exp t).smul_const (p+translate vx vy)).const_add (center a b)

theorem pref_jet (c t : ℝ) : HasDerivAt (pref c) (c*pref c t) t := by
  apply (((hasDerivAt_id' t).const_mul c).exp).congr_deriv
  unfold pref; ring

theorem orbit_jet_scalar {f : Three→ℝ} (C : ContDiff ℝ 1 f) (a b vx vy t : ℝ) (p : Three) :
    HasDerivAt (fun s=>f (orbit a b vx vy s p)) (along f a b vx vy t p) t :=
  (C.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (orbit_jet a b vx vy t p)

theorem orbit_joint (a b vx vy : ℝ) : Continuous (fun z:ℝ×Three=>orbit a b vx vy z.1 z.2) := by
  unfold orbit; fun_prop

theorem speed_joint (vx vy : ℝ) : Continuous (fun z:ℝ×Three=>speed vx vy z.1 z.2) := by
  unfold speed; fun_prop

theorem along_joint {f : Three→ℝ} (C : ContDiff ℝ 1 f) (a b vx vy : ℝ) :
    Continuous (fun z:ℝ×Three=>along f a b vx vy z.1 z.2) :=
  ((C.continuous_fderiv (by norm_num)).comp (orbit_joint a b vx vy)).clm_apply (speed_joint vx vy)

def flowIntegrand (q f : Three→ℝ) (s d a b vx vy t : ℝ) (p : Three) :=
  (p 2)^s*(pref (s+4) t*(1-originSq 0 0 p)*q (orbit a b vx vy t p)+
      2*d*pref (s+2) t*(f (orbit a b vx vy t p))^2)

def flowRate (q f : Three→ℝ) (s d a b vx vy t : ℝ) (p : Three) :=
  (p 2)^s*(pref (s+4) t*(1-originSq 0 0 p)*
        ((s+4)*q (orbit a b vx vy t p)+along q a b vx vy t p)+
      2*d*pref (s+2) t*((s+2)*(f (orbit a b vx vy t p))^2+
        2*f (orbit a b vx vy t p)*along f a b vx vy t p))

def flowEnergy (q f : Three→ℝ) (s d a b vx vy t : ℝ) :=
  ∫p in capRegion 0 0 1,flowIntegrand q f s d a b vx vy t p

theorem local_flow_derivative {q f : Three→ℝ} (Q : ContDiff ℝ 1 q) (F : ContDiff ℝ 1 f)
    (s d a b vx vy t : ℝ) (p : Three) :
    HasDerivAt (fun τ=>flowIntegrand q f s d a b vx vy τ p) (flowRate q f s d a b vx vy t p) t := by
  have k:=orbit_jet_scalar Q a b vx vy t p
  have u:=orbit_jet_scalar F a b vx vy t p
  have A:=((pref_jet (s+4) t).mul_const (1-originSq 0 0 p)).fun_mul k
  have B:=((pref_jet (s+2) t).const_mul (2*d)).fun_mul (u.fun_pow 2)
  apply ((A.fun_add B).const_mul ((p 2)^s)).congr_deriv
  unfold flowRate; ring

theorem flow_continuous {q f : Three→ℝ} (Q : ContDiff ℝ 1 q) (F : ContDiff ℝ 1 f)
    {s : ℝ} (sp : 0≤s) (d a b vx vy : ℝ) :
    Continuous (flowIntegrand q f s d a b vx vy).uncurry ∧ Continuous (flowRate q f s d a b vx vy).uncurry := by
  let X:=fun z:ℝ×Three=>orbit a b vx vy z.1 z.2
  have cq:=Q.continuous.comp (orbit_joint a b vx vy)
  have cf:=F.continuous.comp (orbit_joint a b vx vy)
  have dq:=along_joint Q a b vx vy; have df:=along_joint F a b vx vy
  have w : Continuous (fun z:ℝ×Three=>(z.2 2)^s) := (continuous_rpow_const sp).comp ((continuous_apply 2).comp continuous_snd)
  have nu : Continuous (fun z:ℝ×Three=>originSq 0 0 z.2) := by unfold originSq; fun_prop
  have k (c:ℝ) : Continuous (fun z:ℝ×Three=>pref c z.1) := (continuous_fst.const_mul c).rexp
  have rad:=continuous_const (y:=(1:ℝ)) |>.sub nu
  exact ⟨w.mul ((((k (s+4)).mul rad).mul cq).add (((k (s+2)).const_mul (2*d)).mul (cf.pow 2))),
    w.mul ((((k (s+4)).mul rad).mul ((cq.const_mul (s+4)).add dq)).add
      (((k (s+2)).const_mul (2*d)).mul (((cf.pow 2).const_mul (s+2)).add ((cf.const_mul 2).mul df))))⟩

theorem true_shape_derivative {q f : Three→ℝ} (Q : ContDiff ℝ 1 q) (F : ContDiff ℝ 1 f)
    {s : ℝ} (sp : 0≤s) (d a b vx vy t : ℝ) :
    HasDerivAt (flowEnergy q f s d a b vx vy) (∫p in capRegion 0 0 1,flowRate q f s d a b vx vy t p) t := by
  obtain ⟨A,B⟩:=flow_continuous Q F sp d a b vx vy
  exact unit_derivative _ _ t A B (local_flow_derivative Q F s d a b vx vy)

#print axioms true_shape_derivative
end AdS4CFT3.ScalarPacket.Shape
