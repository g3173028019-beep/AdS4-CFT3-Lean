import AdS4CFT3.ThermalHairBaldPolarEulerHorizon
import AdS4CFT3.ThermalHairBaldPolarEulerStress
import AdS4CFT3.ThermalHairBaldPolarStability
import AdS4CFT3.ThermalHairPolarNewtonOptical

/-!
# A genuinely driven retarded gravitational response, not just a candidate mode

The beta-integral Einstein solution supplies existence for every specified
boundary metric source; the previous coercive energy supplies uniqueness
of its three metric components in the open physical upper half-plane.
The BF scalar decouples at vanishing background and is not included in
this uniqueness assertion.  At nonzero real physical frequency we retain
the explicit ingoing boundary value rather than using strict positivity
of Re z. The integrated pressure is normalized by the Einstein action.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
open AdS4CFT3.Scalar.Thermal Set Filter Complex
open scoped Topology

structure Driven (lam : ℝ) (z γ : ℂ) (M : ℝ→ℂ) (m : ℂ) where
  w : ℝ→Cell
  a : ℝ→Advanced
  t : Advanced
  h : ℂ
  j : ℂ
  graviton : Einstein M γ lam z w
  incoming : Ingoing 1 (fun _=>1) speed (fun r=>2*(r:ℂ)) (fun _=>0) γ lam z w (phase z) a t
  trace : MetricTrace z w m h j

def shearCoefficient (lam : ℝ) (z : ℂ) := ((2*z^2+(lam:ℂ))/4)*ratio lam z
def currentCoefficient (lam : ℝ) (z : ℂ) := (z*((lam:ℂ)+2)/4)*ratio lam z
def pressureCoefficient (lam : ℝ) (z : ℂ) := ((lam:ℂ)*((lam:ℂ)+2)/8)*ratio lam z

theorem Driven.geometric_unique {lam : ℝ} {γ z m : ℂ} {M : ℝ→ℂ} (lp : 0<lam) (zp : 0<z.re)
    (X Y : Driven lam z γ M m) (r : ℝ) (er : 1<r) :
    X.w r 0=Y.w r 0 ∧ X.w r 1=Y.w r 1 ∧ X.w r 2=Y.w r 2 :=by
  have h:=X.trace.combine Y.trace 1 (-1)
  rw [show 1*m+ -1*m=0 by ring] at h
  obtain ⟨H,J,C⟩:=no_growing_einstein lp zp (X.graviton.combine Y.graviton 1 (-1))
    (X.incoming.combine Y.incoming 1 (-1)) h r er
  simp only [Flux.combine,combo,one_mul,neg_one_mul,←sub_eq_add_neg,sub_eq_zero] at H J C
  exact ⟨H,J,C⟩

theorem Driven.stress_unique {lam : ℝ} {γ z m : ℂ} {M : ℝ→ℂ} (lp : 0<lam) (zp : 0<z.re)
    (X Y : Driven lam z γ M m) : X.h=Y.h ∧ X.j=Y.j :=by
  have eq:= (eventually_gt_atTop (1:ℝ)).mono (fun r er=>X.geometric_unique lp zp Y r er)
  exact ⟨tendsto_nhds_unique (X.trace.lapse.congr' (eq.mono (fun r e=>by rw [e.1]))) Y.trace.lapse,
    tendsto_nhds_unique (X.trace.current.congr' (eq.mono (fun r e=>by rw [e.2.1]))) Y.trace.current⟩

theorem source_driven {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) (zn : z≠0)
    (γ m : ℂ) (M : ℝ→ℂ) :
    ∃X : Driven lam z γ M m,
      X.h/2=shearCoefficient lam z*m ∧ -(X.j+z*X.h)/2=currentCoefficient lam z*m ∧
      metricPressure lam z X.h X.j=pressureCoefficient lam z*m ∧
      (∀r : ℝ,X.w r 3=0 ∧ X.w r 4=0) :=by
  obtain ⟨m₀,h,j,T,A⟩:=actual_stress lp zp zn
  let k:=m/m₀
  let E:=on_shell lp zp zn γ M
  let I:=true_ingoing lp zp zn γ
  have t:=T.combine T k 0
  have km:k*m₀=m:=by dsimp [k];field_simp [A.source]
  simp only [zero_mul,add_zero,km] at t
  let X:Driven lam z γ M m:=⟨_,_,_,_,_,E.combine E k 0,I.combine I k 0,t⟩
  have hs:h/2=shearCoefficient lam z*m₀:=(div_eq_iff A.source).mp A.shear
  have js:-(j+z*h)/2=currentCoefficient lam z*m₀:=(div_eq_iff A.source).mp A.current
  have ps:metricPressure lam z h j=pressureCoefficient lam z*m₀:=(div_eq_iff A.source).mp A.pressure
  refine ⟨X,?_,?_,?_,?_⟩
  · change (k*h)/2=_;calc _=k*(h/2):=by ring
    _=_:=by rw [hs,←km];ring
  · change -(k*j+z*(k*h))/2=_;calc _=k*(-(j+z*h)/2):=by ring
    _=_:=by rw [js,←km];ring
  · change metricPressure lam z (k*h) (k*j)=_;calc _=k*metricPressure lam z h j:=by dsimp [metricPressure];ring
    _=_:=by rw [ps,←km];ring
  · intro r;constructor <;> simp [X,Flux.combine,combo,metric,reconstruct,decode,pack]

theorem every_retarded_response {lam : ℝ} {z m γ : ℂ} {M : ℝ→ℂ} (lp : 0<lam) (zp : 0<z.re)
    (X : Driven lam z γ M m) (G N : ℝ) :
    X.h/2=shearCoefficient lam z*m ∧ -(X.j+z*X.h)/2=currentCoefficient lam z*m ∧
    (Newton.portScale G N:ℂ)*metricPressure lam z X.h X.j=
      (Newton.portScale G N:ℂ)*pressureCoefficient lam z*m :=by
  have zn:z≠0:=fun e=>by simpa [e] using zp
  obtain ⟨Y,S,J,P,_⟩:=source_driven lp zp.le zn γ m M
  obtain ⟨e,f⟩:=X.stress_unique lp zp Y
  rw [e,f,S,J,P];exact ⟨rfl,rfl,(mul_assoc ..).symm⟩

#print axioms source_driven
#print axioms every_retarded_response
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
