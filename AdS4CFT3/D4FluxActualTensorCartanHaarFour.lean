import AdS4CFT3.D4FluxActualTensorCartanHaarAction

/-! # Actual four commuting bounded Haar plane actions as linear circles

The verified geometric bounded pullbacks obey circle and
mutual commutation laws on the actual entire tensor Haar
Hilbert space. Package those *same* actions as FourCircle,
via pointwise continuous-map equalities.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanHaarFour
open D4FluxActualTensorCartanHaarAction
open D4FluxActualTensorHaarHarmonicLayers (HT)
open D4FluxActualTensorCartanReynolds (FourCircle)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem actual_plane_zero_apply (a:Fin 4) (v:HT):hPlaneTurn a 0 v=v:=by
  rw [hPlane_zero]
  rfl

theorem actual_plane_add_apply (a:Fin 4) (t s:ℝ) (v:HT):
    hPlaneTurn a t (hPlaneTurn a s v)=hPlaneTurn a (t+s) v:=by
  change ((hPlaneTurn a t).comp (hPlaneTurn a s)) v=hPlaneTurn a (t+s) v
  rw [hPlane_add]

theorem actual_plane_period_apply (a:Fin 4) (t:ℝ) (v:HT):
    hPlaneTurn a (t+2*Real.pi) v=hPlaneTurn a t v:=by rw [hPlane_period]

theorem actual_plane_commute_apply (a b:Fin 4) (t s:ℝ) (v:HT):
    hPlaneTurn a t (hPlaneTurn b s v)=hPlaneTurn b s (hPlaneTurn a t v):=by
  change ((hPlaneTurn a t).comp (hPlaneTurn b s)) v=((hPlaneTurn b s).comp (hPlaneTurn a t)) v
  rw [hPlane_commute]

def haarFour:FourCircle HT where
  plane a:=
    { turn:=fun t=>(hPlaneTurn a t).toLinearMap
      zero:=actual_plane_zero_apply a
      add:=actual_plane_add_apply a
      period:=actual_plane_period_apply a }
  commute:=actual_plane_commute_apply

end D4FluxActualTensorCartanHaarFour
#print axioms AdS4CFT3.D4FluxActualTensorCartanHaarFour.haarFour
