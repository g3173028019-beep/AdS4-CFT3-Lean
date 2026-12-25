import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# A horizon-regular fourth-order local admittance for the charged planar brane

For the true ingoing equation write the trial current as `f g Y` rather
than dividing by `Y`. No WKB convention at the inner endpoint is needed:
`f` vanishes at the horizon and all coefficient functions are polynomials.
At every complex inverse frequency t=1/s the resulting differential
residual is *exactly* t⁴ times a polynomial bounded on the full radius.
-/
noncomputable section
open Complex Polynomial Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Radial

abbrev P := Polynomial ℂ

def black (a : ℝ) : P := 1-C (1+(a:ℂ))*X^3+C (a:ℂ)*X^4

def drive (a k m : ℝ) : P := C (k:ℂ)-C (m:ℂ)*X+C (4*(a:ℂ))*X^2

def val (p : P) (x : ℝ) := p.eval (x:ℂ)

theorem valDeriv (p : P) (x : ℝ) : HasDerivAt (val p) (val p.derivative x) x :=
  (p.hasDerivAt (x:ℂ)).comp_ofReal

@[fun_prop] theorem valContinuous (p : P) : Continuous (val p) :=
  continuous_iff_continuousAt.mpr fun x=>(valDeriv p x).continuousAt

def c₁ (V : P) : P := C (-1/2:ℂ)*V

def c₂ (F V : P) : P := C (1/2:ℂ)*(F*c₁ V).derivative

def c₃ (F V : P) : P := C (1/2:ℂ)*((F*c₂ F V).derivative+F*(c₁ V)^2)

def c₄ (F V : P) : P := C (1/2:ℂ)*((F*c₃ F V).derivative+2*F*c₁ V*c₂ F V)

def pack (A B C D t : ℂ) := A+t*(B+t*(C+t*D))

def quotient (F V : P) (t : ℂ) (x : ℝ) :=
  t*pack (val (c₁ V) x) (val (c₂ F V) x) (val (c₃ F V) x) (val (c₄ F V) x) t

def slope (F V : P) (t : ℂ) (x : ℝ) :=
  t*pack (val (F*c₁ V).derivative x) (val (F*c₂ F V).derivative x)
    (val (F*c₃ F V).derivative x) (val (F*c₄ F V).derivative x) t

def residualTail (f A B C D E t : ℂ) :=
  -E-f*(2*A*C+B^2+t*(2*A*D+2*B*C+t*(2*B*D+C^2+t*(2*C*D+t*D^2))))

def tail (F V : P) (t : ℂ) (x : ℝ) :=
  residualTail (val F x) (val (c₁ V) x) (val (c₂ F V) x)
    (val (c₃ F V) x) (val (c₄ F V) x) (val (F*c₄ F V).derivative x) t

/-- This algebra is independent of the mode and the background. The four
coefficient equations are the successive powers in the current equation. -/
theorem defect_identity (f v A B C D dA dB dC dD s t : ℂ)
    (h₀ : 2*A= -v) (h₁ : 2*B=dA) (h₂ : 2*C=dB+f*A^2)
    (h₃ : 2*D=dC+2*f*A*B) (st : s*t=1) :
    2*s*(t*pack A B C D t)-f*(t*pack A B C D t)^2+v-t*pack dA dB dC dD t=
      t^4*residualTail f A B C D dD t := by
  rw [show 2*s*(t*pack A B C D t)=2*pack A B C D t by calc _=2*(s*t)*pack A B C D t := by ring
                                         _=_ := by rw [st]; ring]
  unfold pack residualTail
  linear_combination (norm:=ring) h₀+t*h₁+t^2*h₂+t^3*h₃

/-- Exact differential residual all the way to u=1. -/
theorem defect (F V : P) (x : ℝ) {s t : ℂ} (st : s*t=1) :
    2*s*quotient F V t x-val F x*(quotient F V t x)^2+val V x-slope F V t x=
      t^4*tail F V t x := by
  apply defect_identity <;> try exact st
  · simp [c₁,val]; ring
  · simp [c₂,val]
  · simp [c₃,val]
  · simp [c₄,val]

/-- Differentiating f*g never divides by f. -/
theorem trial_derivative (F V : P) (t : ℂ) (x : ℝ) :
    HasDerivAt (fun u=>val F u*quotient F V t u) (slope F V t x) x := by
  let A:=F*c₁ V; let B:=F*c₂ F V; let C:=F*c₃ F V; let D:=F*c₄ F V
  have j:=((valDeriv A x).fun_add (((valDeriv B x).fun_add (((valDeriv C x).fun_add
    ((valDeriv D x).const_mul t)).const_mul t)).const_mul t)).const_mul t
  convert j using 1
  · funext u; simp [quotient,pack,A,B,C,D,val]; ring
  · rfl

/-- Both approximation and defect have uniform constants on the closed
disk |1/s|≤1, including the real-frequency edges of the causal domain. -/
theorem uniform (F V : P) : ∃M:ℝ,0≤M ∧ ∀t:ℂ,‖t‖≤1 → ∀x∈Icc (0:ℝ) 1,
    ‖quotient F V t x‖≤M*‖t‖ ∧ ‖tail F V t x‖≤M := by
  let L:=fun p:ℂ×ℝ=>pack (val (c₁ V) p.2) (val (c₂ F V) p.2)
    (val (c₃ F V) p.2) (val (c₄ F V) p.2) p.1
  let R:=fun p:ℂ×ℝ=>tail F V p.1 p.2
  have lc:Continuous L := by unfold L pack; fun_prop
  have rc:Continuous R := by unfold R tail residualTail; fun_prop
  let K:=Metric.closedBall (0:ℂ) 1 ×ˢ Icc (0:ℝ) 1
  have kc:IsCompact K := (isCompact_closedBall ..).prod isCompact_Icc
  obtain ⟨A,ha⟩:=kc.exists_bound_of_continuousOn lc.continuousOn
  obtain ⟨B,hb⟩:=kc.exists_bound_of_continuousOn rc.continuousOn
  refine ⟨max 0 (max A B),le_max_left ..,?_⟩; intro t hp x hx
  have mem:(t,x)∈K := ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hp,hx⟩
  constructor
  · change ‖t*L (t,x)‖≤_; rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((ha _ mem).trans ((le_max_left ..).trans (le_max_right ..))) (norm_nonneg _)
  · exact (hb _ mem).trans ((le_max_right ..).trans (le_max_right ..))

/-- Only the first three boundary coefficients enter the fifth-order
response. The fourth coefficient controls the error, not the observable. -/
theorem boundary_jet (a k m : ℝ) (t : ℂ) :
    quotient (black a) (drive a k m) t 0=
      -(k:ℂ)/2*t+(m:ℂ)/4*t^2+((k:ℂ)^2/8-(a:ℂ))*t^3+
        val (c₄ (black a) (drive a k m)) 0*t^4 := by
  unfold quotient pack
  let D:=val (c₄ (black a) (drive a k m)) 0
  change t*(_+t*(_+t*(_+t*D)))=_+D*t^4
  simp [c₁,c₂,c₃,black,drive,val,Polynomial.derivative_mul,Polynomial.derivative_pow]
  ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Radial
