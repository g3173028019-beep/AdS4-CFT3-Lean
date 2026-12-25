import AdS4CFT3.MellinMixedBarnes
import AdS4CFT3.MellinMixedGamma
/-! # Independent singlet measurement of the mixed 2244 tree at V = 1
The three physical Witten channels are projected onto Y₀₀ before the
Barnes integral; no CFT weight or anomalous dimension is used. -/
namespace AdS4CFT3.MellinMixedScalar
open Real MeasureTheory BarnesProfile BarnesFirst MellinExchangeMoment MellinQuadrature MellinTwistFour
open MellinMixedExchange MellinMixedBarnes
noncomputable section
def pk:=add (scale (-320/3) (Zp (Zp (Zp (Zp [1]))))) (add (scale (-48) (Zp (Zp (Zp [1]))))
  (add (scale (-448/3) (Zp (Zp [1]))) (scale (-256) (Zp [1]))))
def px:=scale (-512) (Zp [1])
def val (v:ℝ):ℂ:=let q:=line v;outerMix (1+q) 4*(MellinSinglet.sing (direct q)+
  MellinSinglet.sing (tchan q)+MellinSinglet.sing (uchan q))
theorem scalar_reduces (v:ℝ):val v=(π:ℂ)*(evalAt (z (1/4) v) 0 pk*B₀ v)+evalAt (z (1/4) v) 0 px*Bx v:=by
  have h:=MellinAnomalous.qa v;have a:=singlet h.2.1 h.1
  simp only [val,kout,a.1,a.2.1,a.2.2,pk,px,Zp,eval_add,eval_scale,eval_z,evalAt,MellinMackMoments.rise,B₀,Bx]
  push_cast;simp only [mul_one,one_mul,add_zero]
  have e:line v=2*z (1/4) v:=rfl
  rw [e];have t:=cr v;rw [e] at t;linear_combination (K₀ v/2)*t
theorem scalar_integral:B val=(π:ℂ)*(64/3):=by
  let f (v:ℝ):=evalAt (z (1/4) v) 0 pk*B₀ v;let g (v:ℝ):=evalAt (z (1/4) v) 0 px*Bx v
  have e:val=fun v=>(π:ℂ)*f v+g v:=funext scalar_reduces
  have A:B (fun v=>(π:ℂ)*f v+g v)=(π:ℂ)*B f+B g:=by
    unfold B;rw [integral_add ((integrand B₀ ki 0 pk).const_mul _) (integrand Bx xi 0 px),integral_const_mul];ring
  rw [e,A];dsimp only [f,g];rw [(exact_quadrature _).1,(exact_quadrature _).2]
  have r:moment 1 0 pk-moment 2 0 px=(64/3:ℚ):=by decide +kernel
  have h:=congrArg (fun a:ℚ=>(a:ℂ)) r;push_cast at h;linear_combination (π:ℂ)*h
#print axioms scalar_integral
end
end AdS4CFT3.MellinMixedScalar
