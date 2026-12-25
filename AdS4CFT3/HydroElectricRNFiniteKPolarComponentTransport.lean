import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantCoefficients
/-!
# Component reconstruction transport from true EJL gauge invariants

Start the actual original radial-gauge component reconstruction,
rather than treating the invariant source map as a component
solution. With x=1/r, S=h^x_x+h^y_y, Y=h^y_y, T=h^t_t,
X=h^x_t and W=q a_t+w a_x, the two EJL invariant definitions,
the differentiated electric invariant, Maxwell equations
(3.15),(3.17), and radial Einstein constraints (3.23),(3.24)
give an explicit forced first order component system. We
prove the row equivalence at every exterior point. The remaining
second-order component Einstein equations and global reconstruction
BVP are separate subsequent obligations.
-/
noncomputable section
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

structure ComponentPoint where
  S : ℂ
  Y : ℂ
  T : ℂ
  X : ℂ
  atField : ℂ
  axField : ℂ

@[ext] structure ComponentSlope where
  S : ℂ
  Y : ℂ
  T : ℂ
  X : ℂ
  atField : ℂ
  axField : ℂ

def compElectric (q w:ℂ) (P:ComponentPoint):ℂ:=q*P.atField+w*P.axField

/-- The original unscaled gauge invariants of EJL (3.25),(3.26),
in inverse radial chart. The full physical fields of earlier
modules are ψ=KΦ, v=Kν A, with ν=a/μ. -/
structure ReconstructionRows (a μ q w x f fp H Φ A Ad:ℂ)
    (P:ComponentPoint) (D:ComponentSlope):Prop where
  invariantMetric:Φ=P.Y/x+f/(x^2*H)*D.S
  invariantElectric:A= -D.atField+μ*P.Y-μ/2*P.T
  maxwellGauss: -2*(w*D.atField+q*f*D.axField)-μ*w*(P.T-P.S)+2*μ*q*P.X=0
  maxwellDerivative: -2*f*Ad+2*μ*f*D.Y-μ*f*D.S-2*a*q*compElectric q w P=0
  momentumConstraint:2*w*f*D.S+2*q*f*D.X-w*fp*P.S-2*q*fp*P.X=0
  energyConstraint:2*q*f*(D.T+D.Y)-2*w*D.X+q*fp*P.T+
    8*(a/μ)*x^2*compElectric q w P=0

def sumSlope (x f H Φ:ℂ) (P:ComponentPoint):ℂ:=
  x*H/f*(x*Φ-P.Y)

def transverseMetricSlope (a μ q w f S Ad:ℂ) (P:ComponentPoint):ℂ:=
  Ad/μ+S/2+(a/μ)*q*compElectric q w P/f

def txSlope (q w f fp S:ℂ) (P:ComponentPoint):ℂ:=
  fp/f*P.X+w/q*(fp/(2*f)*P.S-S)

def ttSlope (a μ q w x f fp Y X:ℂ) (P:ComponentPoint):ℂ:=
  w/(q*f)*X-fp/(2*f)*P.T-4*(a/μ)*x^2*compElectric q w P/(q*f)-Y

def aTimeSlope (μ A:ℂ) (P:ComponentPoint):ℂ:= -A+μ*P.Y-μ/2*P.T
def aLongSlope (μ q w f A:ℂ) (P:ComponentPoint):ℂ:=
  (w*A+μ*w*(P.S/2-P.Y)+μ*q*P.X)/(q*f)

def componentTransport (a μ q w x f fp H Φ A Ad:ℂ) (P:ComponentPoint):ComponentSlope:=
  let s:=sumSlope x f H Φ P
  let y:=transverseMetricSlope a μ q w f s Ad P
  let m:=txSlope q w f fp s P
  ⟨s,y,ttSlope a μ q w x f fp y m P,m,aTimeSlope μ A P,aLongSlope μ q w f A P⟩

/-- The six slopes solve the original invariant and constraint
rows identically, without any division by the frequency. -/
theorem component_transport_spec {a μ q w x f fp H Φ A Ad:ℂ}
    (μ0:μ≠0) (q0:q≠0) (x0:x≠0) (f0:f≠0) (H0:H≠0)
    (P:ComponentPoint):
    ReconstructionRows a μ q w x f fp H Φ A Ad P
      (componentTransport a μ q w x f fp H Φ A Ad P):=by
  constructor <;>
    simp only [componentTransport,sumSlope,transverseMetricSlope,txSlope,ttSlope,aTimeSlope,aLongSlope] <;>
    field_simp [μ0,q0,x0,f0,H0] <;>ring

theorem component_transport_unique {a μ q w x f fp H Φ A Ad:ℂ}
    (μ0:μ≠0) (q0:q≠0) (x0:x≠0) (f0:f≠0) (H0:H≠0)
    (P:ComponentPoint) (D:ComponentSlope)
    (R:ReconstructionRows a μ q w x f fp H Φ A Ad P D):
    D=componentTransport a μ q w x f fp H Φ A Ad P:=by
  let C:=componentTransport a μ q w x f fp H Φ A Ad P
  have B:=component_transport_spec μ0 q0 x0 f0 H0 P (a:=a) (w:=w) (fp:=fp) (Φ:=Φ) (A:=A) (Ad:=Ad)
  change ReconstructionRows a μ q w x f fp H Φ A Ad P C at B
  have s:D.S=C.S:=by
    have L:=R.invariantMetric.symm.trans B.invariantMetric
    have E:f*(D.S-C.S)=0:=by
      field_simp [x0,H0] at L
      linear_combination (norm:=ring) L
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left f0)
  have t:D.atField=C.atField:=by
    have E:=R.invariantElectric.symm.trans B.invariantElectric
    linear_combination (norm:=ring) -E
  have y:D.Y=C.Y:=by
    have L:=R.maxwellDerivative
    rw [s] at L
    have E:(2*μ*f)*(D.Y-C.Y)=0:=by
      linear_combination (norm:=ring) L-B.maxwellDerivative
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) μ0) f0))
  have m:D.X=C.X:=by
    have L:=R.momentumConstraint
    rw [s] at L
    have E:(2*q*f)*(D.X-C.X)=0:=by
      linear_combination (norm:=ring) L-B.momentumConstraint
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) q0) f0))
  have T:D.T=C.T:=by
    have L:=R.energyConstraint
    rw [y,m] at L
    have E:(2*q*f)*(D.T-C.T)=0:=by
      linear_combination (norm:=ring) L-B.energyConstraint
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) q0) f0))
  have j:D.axField=C.axField:=by
    have L:=R.maxwellGauss
    rw [t] at L
    have E:(2*q*f)*(D.axField-C.axField)=0:=by
      linear_combination (norm:=ring) B.maxwellGauss-L
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) q0) f0))
  change D=C
  ext <;> assumption

/-- The transport row is uniquely invertible at every interior
physical point with hot RN and nonzero momentum, regardless of
the complex frequency. -/
theorem physical_component_transport {μ q x:ℝ} (μ0:0<μ) (hot:μ^2<3)
    (q0:q≠0) (U:x∈Set.Ioo 0 1) (w Φ A Ad:ℂ) (P:ComponentPoint):
    let a:=μ^2
    let K:=(μ*q)^2
    ∃!D:ComponentSlope,
      ReconstructionRows a μ q w x (f a x) (fp a x) (invariantDen a K x)
        Φ A Ad P D:=by
  dsimp only
  have fp0:f (μ^2) x≠0:=(exterior_positive (sq_nonneg μ) hot ⟨U.1.le,U.2⟩).ne'
  have hp:invariantDen (μ^2) ((μ*q)^2) x≠0:=(invariant_den_positive
    (sq_nonneg μ) hot (sq_pos_of_ne_zero (mul_ne_zero μ0.ne' q0)) ⟨U.1.le,U.2.le⟩).ne'
  refine ⟨_,component_transport_spec (ofReal_ne_zero.mpr μ0.ne')
    (ofReal_ne_zero.mpr q0) (ofReal_ne_zero.mpr U.1.ne')
    (ofReal_ne_zero.mpr fp0) (ofReal_ne_zero.mpr hp) P,?_⟩
  intro D R
  exact component_transport_unique (ofReal_ne_zero.mpr μ0.ne')
    (ofReal_ne_zero.mpr q0) (ofReal_ne_zero.mpr U.1.ne')
    (ofReal_ne_zero.mpr fp0) (ofReal_ne_zero.mpr hp) P D R

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

