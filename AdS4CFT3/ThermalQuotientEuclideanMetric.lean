import AdS4CFT3.ThermalQuotientCompletion

/-! Euclidean metric factors for nonradial probe fields on the smooth
thermal cigar times compact hyperbolic directions. A frame is supplied by
unit-speed curves for unit Euclidean time and two quotient-orthonormal spatial
directions. Its normalization and quotient construction are geometric inputs,
not a claim that a compact hyperbolic surface is globally parallelizable.
The curves may be chosen chartwise or measurably. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

structure QFrame (X:Type*) where
  curve:X→Fin 3→ℝ→X
  base:∀p i,curve p i 0=p
def qPartial {X:Type*}(c:QFrame X)(v:X→ℝ→ℝ)(p:X)(i:Fin 3)(u:ℝ):ℝ:=deriv (fun z=>v (c.curve p i z) u) 0
def qAngular {X:Type*}(c:QFrame X)(v:X→ℝ→ℝ)(p:X)(u:ℝ):ℝ:=(qPartial c v p 0 u)^2/(1-u)+(qPartial c v p 1 u)^2+(qPartial c v p 2 u)^2
def qTangential {X:Type*}(c:QFrame X)(v:X→ℝ→ℝ)(p:X)(u:ℝ):ℝ:=(qRed u)^2/4*qAngular c v p u
/-- Raw Euclidean scalar density in r, per unit time and hyperbolic area,
with inverse metric diag(f,1/f,1/r²,1/r²) in the radial/time/unit Σ frame. -/
def qRawMetric (g r φ vr vt vx vy:ℝ):ℝ:=
  r^2/2*((r^2-1)*vr^2+vt^2/(r^2-1)+(vx^2+vy^2)/r^2-(9/4)*φ^2)+g/4*r^2*φ^4
lemma qRadialFactors {u:ℝ}(U:0<u):
    qP u=(1-u)/(sqrt u) ∧ u^(-(5/2):ℝ)=1/(u^2*sqrt u) ∧ (qStatic u)^2=(u*sqrt u)*(qRed u)^2:=by
  constructor
  · rw[qP,Real.rpow_neg U.le,←Real.sqrt_eq_rpow];ring
  constructor
  · rw[Real.rpow_neg U.le,show (5/2:ℝ)=2+1/2 by norm_num,Real.rpow_add U,Real.rpow_two,←Real.sqrt_eq_rpow];ring
  · rw[qStatic,mul_pow,←Real.rpow_mul_natCast U.le,show (3/4:ℝ)*(2:ℕ)=1+1/2 by norm_num,Real.rpow_add U,Real.rpow_one,←Real.sqrt_eq_rpow]
lemma qChangeJacobian {u:ℝ}(U:0<u):HasDerivAt (fun x:ℝ=>(sqrt x)⁻¹) (-(1/(2*u*sqrt u))) u:=by
  apply ((Real.hasDerivAt_sqrt U.ne').inv (Real.sqrt_pos.mpr U).ne').congr_deriv
  rw[Real.sq_sqrt U.le];field_simp[U.ne',(Real.sqrt_pos.mpr U).ne']
lemma qPartial_physical {X:Type*}(c:QFrame X)(v:X→ℝ→ℝ)(p:X)(i:Fin 3)(u:ℝ):
    qPartial c (fun y x=>qStatic x*v y x) p i u=qStatic u*qPartial c v p i u:=deriv_const_mul_field _
lemma qTangential_nonneg {X:Type*}(c:QFrame X)(v:X→ℝ→ℝ)(p:X){u:ℝ}(U:u∈Ioo (0:ℝ) 1):0≤qTangential c v p u:=by
  unfold qTangential qAngular;positivity [sub_pos.mpr U.2]
lemma qTangential_const {X:Type*}(c:QFrame X)(v:ℝ→ℝ)(p:X)(u:ℝ):qTangential c (fun _=>v) p u=0:=by simp[qTangential,qAngular,qPartial]
/-- Pointwise action after the absolute radial Jacobian. The counterterm
is the same local radial term as for the homogeneous sector; no omitted
spatial or Euclidean-time boundary terms. -/
theorem euclidean_metric_pullback {X:Type*}(c:QFrame X)(v:X→ℝ→ℝ)(p:X)(g:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1)(V:DifferentiableAt ℝ (v p) u):
    1/(2*u*sqrt u)*qRawMetric g (1/sqrt u) (qStatic u*v p u)
    (-(2*u*sqrt u)*deriv (fun x=>qStatic x*v p x) u)
    (qPartial c (fun y x=>qStatic x*v y x) p 0 u) (qPartial c (fun y x=>qStatic x*v y x) p 1 u) (qPartial c (fun y x=>qStatic x*v y x) p 2 u)=
    qLocalAction g (v p) u+deriv (qCounter (v p)) u+qTangential c v p u:=by
  obtain ⟨P,N,S⟩:=qRadialFactors U.1
  have B:=ground_state_subtraction U V
  unfold qLocalAction;rw[show qKinetic (v p) u+g/4*qPot (v p) u+deriv (qCounter (v p)) u=qBare (v p) u+g/4*qPot (v p) u by linarith]
  simp only[qPartial_physical,qRawMetric,one_div_pow,Real.sq_sqrt U.1.le,qBare,qPot,qQuartic_weight U.1,P,N,qTangential,qAngular,mul_pow]
  rw[show 1/u-1=(1-u)/u by field_simp[U.1.ne']]
  have R:qRed u^2=qStatic u^2/(u*sqrt u):=by rw[S];field_simp[U.1.ne',(Real.sqrt_pos.mpr U.1).ne']
  rw[R];field_simp[U.1.ne',(Real.sqrt_pos.mpr U.1).ne',(sub_pos.mpr U.2).ne'] <;> ring_nf <;> simp [Real.sq_sqrt U.1.le] <;> ring
#print axioms euclidean_metric_pullback
end
end AdS4CFT3.Scalar.Thermal
