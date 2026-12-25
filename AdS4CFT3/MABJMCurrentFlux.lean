import AdS4CFT3.MABJMPrepotential
import AdS4CFT3.MaxwellAction
/-! The same flavor-current ratio is carried by the independently
integrated regular AdS Maxwell quadratic action and its source
variation. The common overall gauge action normalization is fixed
in UV units; no fit of an independent IR coefficient is performed. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Maxwell
open scoped BigOperators

def flavorAction (t a b c:ℝ)(k p:CFT.Spin.X):ℝ:=
  gaugeFlavorQuadratic t a b c * Maxwell.Action.action 1 k (Maxwell.regular k p)

theorem flavor_on_shell {k:CFT.Spin.X}(hk:k≠0)(t a b c:ℝ)(p:CFT.Spin.X):
    flavorAction t a b c k p=
      gaugeFlavorQuadratic t a b c*Scalar.momentumNorm k*CFT.Spin.sqr (Maxwell.transverse k p)/2:=by
  unfold flavorAction
  rw [Maxwell.Action.regular_action hk]
  ring

theorem flavor_current_flux {k:CFT.Spin.X}(hk:k≠0)(t a b c:ℝ)(p v:CFT.Spin.X):
    HasDerivAt (fun s=>flavorAction t a b c k (fun i=>p i+v i*s))
      (gaugeFlavorQuadratic t a b c*Scalar.momentumNorm k*
        CFT.Spin.dot (Maxwell.transverse k p) v) 0:=by
  unfold flavorAction
  convert (Maxwell.Action.variation hk 1 p v).const_mul (gaugeFlavorQuadratic t a b c) using 1
  ring

theorem exact_action_ratio (a b c:ℝ)(k p:CFT.Spin.X):
    flavorAction warner a b c k p=sqrt 3*flavorAction 0 a b c k p:=by
  unfold flavorAction
  rw [gauge_uv_exact,gauge_ir_exact]
  ring

#print axioms flavor_current_flux
#print axioms exact_action_ratio
end AdS4CFT3.MABJM
