import AdS4CFT3.HydroElectricRNScalarConnection
/-!
# Derivative terms of the expanding-brane Ricci tensor

All coordinate derivatives in ∂Γ and ∂trΓ below are derivatives of
the exact metric connection. Mixed derivatives of the lapse cancel in
the time-time row, without imposing an independent equation of motion
for an injected mass.
-/
noncomputable section
set_option maxHeartbeats 440000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Scalar.Exact
open AdS4CFT3.Graviton

def divG (m n w t r:ℝ) (i j:I):ℝ:=
    deriv (fun x=>localG m n w t x 0 i j) r+
    deriv (fun s=>localG m n w s r 1 i j) t

def traceDerivative (m n w t r:ℝ) (i j:I):ℝ:=
    if j=0 then deriv (fun x=>traceG m n w t x i) r else
    if j=1 then deriv (fun s=>traceG m n w s r i) t else 0

def divValue (r a w B P Z:ℝ) (i j:I):ℝ:=
    if i=1 ∧ j=1 then (P^2+B*Z)/2 else if pair i j 0 1 then -Z/2
    else if planar i j then -a^2*(B+r*P+4*w*r) else 0

theorem actual_trace_derivative {r:ℝ} (rp:0<r) (m n w t:ℝ) (i j:I):
    traceDerivative m n w t r i j=(if i=0 ∧ j=0 then -2/r^2 else 0) := by
  have D:HasDerivAt (fun x:ℝ=>(2:ℝ)/x) (-2/r^2) r:=by
    apply ((hasDerivAt_const r (2:ℝ)).fun_div (hasDerivAt_id' r) rp.ne').congr_deriv;ring
  fin_cases i <;>fin_cases j <;> norm_num [traceDerivative,trace_formula,D.deriv]

theorem actual_symbol_divergence {r:ℝ} (rp:0<r) (m n w t:ℝ) (i j:I):
    let a:=scale w t;let M:=mass m w t;let N:=charge n w t
    divG m n w t r i j=divValue r a w (black m n w t r) (lapseR M N r-2*w) (Q M N r) i j := by
  let M:=mass m w t;let N:=charge n w t
  let β:=black m n w t;let p:=fun x=>lapseR M N x-2*w;let τ:=fun x=>w*chargeScale M N x
  let a:=scale w t
  have X:=hasDerivAt_id' r
  have b:HasDerivAt β (p r) r:=black_radial rp.ne' m n w t
  have p':HasDerivAt p (Q M N r) r:=(second_radial rp M N).sub_const _
  have T:HasDerivAt τ (w*C1 M N r) r:=(rate_radial rp M N).const_mul w
  have slope':=slope_temporal m n w t r
  have e₁:deriv (fun x=>(β x*p x-τ x)/2) r=
      (p r*p r+β r*Q M N r-w*C1 M N r)/2:=(((b.fun_mul p').fun_sub T).div_const 2).deriv
  have e₂:deriv (fun s=>(lapseR (mass m w s) (charge n w s) r-2*w)/2) t=
      (w*C1 M N r)/2:=(slope'.div_const 2).deriv
  have e₃:deriv (fun x=> -p x/2) r= -(Q M N r)/2:=(p'.neg.div_const 2).deriv
  have V:=((X.const_mul w).fun_add b)
  have e₄:deriv (fun x=> -a^2*x*(w*x+β x)) r= -a^2*(2*w*r+β r+r*p r):=by
    apply HasDerivAt.deriv
    apply ((X.const_mul (-a^2)).fun_mul V).congr_deriv;ring
  have e₅:deriv (fun s=> -(scale w s)^2*r) t= -2*w*a^2*r:=by
    apply HasDerivAt.deriv
    apply (((scale_d w t).fun_pow 2).neg.mul_const r).congr_deriv;unfold a;ring
  have diag₂:divG m n w t r 2 2=divValue r a w (β r) (p r) (Q M N r) 2 2:=by
    change deriv (fun x=> -a^2*x*(w*x+β x)) r+deriv (fun s=> -(scale w s)^2*r) t= -a^2*(β r+r*p r+4*w*r)
    rw [e₄,e₅];ring
  have diag₃:divG m n w t r 3 3=divValue r a w (β r) (p r) (Q M N r) 3 3:=diag₂
  dsimp only;unfold p β τ a M N at *
  fin_cases i <;>fin_cases j
  all_goals first | exact diag₂ | exact diag₃ | skip
  all_goals norm_num [divG,localG,symbol,pair,planar,divValue,e₁,e₂,e₃]
  all_goals first | exact (second_radial rp _ _).deriv | ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Scalar.Exact
