import AdS4CFT3.ThermalHairPolarDynamicRobinUVScale
import AdS4CFT3.ThermalHairPolarDynamicUVMixedLimit

/-!
# Exact cubic protection of mixed potential under scalar Robin shifts

The scalar counterterm acts on the mixed potential only through
D21−rho K12 a−K22 c. With the physical d³ gravitation shift
and the mixed c shift this combination factors P³ *exactly*
throughout the nondegenerate exterior, not just on rho=0.
The slow inverse-log Robin coefficient therefore cannot
reintroduce a mixed UV divergence.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set
open scoped Topology

def scalarShiftMixCoeff (q:Data):ℝ:=
  q.d*q.gamma*q.lam*((2*q.F+q.rho*E q)/(q.L*T q)+q.rho*q.lam/(q.L*(q.lam+2)))

theorem scalar_shift_mixed_cubic (q:Data)
    (d:q.d≠0) (f:q.F≠0) (l:q.L≠0) (g:q.gamma≠0)
    (l2:q.lam+2≠0) (tn:T q≠0):
    drift21 q-q.rho*K12 q*aHat q-K22 q*cHat q=(q.P)^3*scalarShiftMixCoeff q:=by
  unfold drift21 gravArea K12 aHat K22 cHat scalarShiftMixCoeff
  field_simp [d,f,l,g,l2,tn]
  unfold T E
  ring

theorem robin_mixed_exact_difference (q:Data) (theta:ℝ)
    (d:q.d≠0) (f:q.F≠0) (l:q.L≠0) (g:q.gamma≠0)
    (l2:q.lam+2≠0) (tn:T q≠0):
    robinV12 q theta=correctedV12 q+robinBhat q theta*q.P^3*scalarShiftMixCoeff q:=by
  unfold robinV12
  rw [scalar_shift_mixed_cubic q d f l g l2 tn]
  ring

theorem robin_mixed_UV_limit {g l:ℝ} {x:ℝ → Coordinates} {theta:ℝ→ℝ}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0)
    (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (Th:Tendsto theta atTop (𝓝 0))
    (R:∀ᶠ r in atTop,x r 5=(r⁻¹)^2)
    (P3:Tendsto (fun r=>r*(x r 3)^3) atTop (𝓝 0))
    (P2Q:Tendsto (fun r=>r*(x r 3)^2*x r 4) atTop (𝓝 0)):
    Tendsto (fun r=>r*robinV12 (fromCoordinates g l (x r)) (theta r)) atTop (𝓝 0):=by
  let q:ℝ→Data:=fun r=>fromCoordinates g l (x r)
  let q0:=fromCoordinates g l (uvOrigin l)
  have b:=corrected_mixed_UV_zero gn ln l2 X R P3 P2Q
  have J:=tendsto_pi_nhds.mp X
  have d:Tendsto (fun r=>(q r).d) atTop (𝓝 q0.d):=J 0
  have f:Tendsto (fun r=>(q r).F) atTop (𝓝 q0.F):=J 1
  have e:Tendsto (fun r=>(q r).L) atTop (𝓝 q0.L):=J 2
  have p:Tendsto (fun r=>(q r).P) atTop (𝓝 q0.P):=J 3
  have rho:Tendsto (fun r=>(q r).rho) atTop (𝓝 q0.rho):=J 5
  have t:Tendsto (fun r=>T (q r)) atTop (𝓝 (T q0)):=e.add ((f.const_mul (2*g)).mul (p.pow 2))
  have exc:Tendsto (fun r=>E (q r)) atTop (𝓝 (E q0)):=e.sub (d.mul_const l)
  have hND:=uv_origin_nondegenerate g l gn ln l2
  have A:Tendsto (fun r=>scalarShiftMixCoeff (q r)) atTop (𝓝 (scalarShiftMixCoeff q0)):=by
    have a:=((f.const_mul 2).add (rho.mul exc)).div (e.mul t) (mul_ne_zero hND.ell hND.total)
    have c:=(rho.mul_const l).div (e.mul_const (l+2)) (mul_ne_zero hND.ell l2)
    convert ((d.mul_const (g*l)).mul (a.add c)) using 1 <;>
      first | rfl | (funext r;dsimp [scalarShiftMixCoeff,q,fromCoordinates];ring) |
        (dsimp [scalarShiftMixCoeff,q0,fromCoordinates];ring)
  have rb:Tendsto (fun r=>robinBhat (q r) (theta r)) atTop (𝓝 0):=by
    unfold robinBhat
    simpa only [fromCoordinates,q,mul_zero] using (f.const_mul (-2*g)).mul Th
  have j:Tendsto (fun r=>(r*(x r 3)^3)*robinBhat (q r) (theta r)*scalarShiftMixCoeff (q r)) atTop (𝓝 0):=by
    simpa only [zero_mul] using (P3.mul rb).mul A
  have N:=coordinates_eventually_nondegenerate gn ln l2 X
  apply (show Tendsto (fun r=>r*correctedV12 (q r)+(r*(x r 3)^3)*robinBhat (q r) (theta r)*
      scalarShiftMixCoeff (q r)) atTop (𝓝 0) by simpa only [zero_add] using b.add j).congr'
  filter_upwards [N] with r h
  rw [robin_mixed_exact_difference (q r) (theta r) h.lapse h.speed h.ell h.coupling h.angular h.total]
  change _=r*(correctedV12 (q r)+robinBhat (q r) (theta r)*(x r 3)^3*scalarShiftMixCoeff (q r))
  ring

#print axioms scalar_shift_mixed_cubic
#print axioms robin_mixed_UV_limit
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
