import AdS4CFT3.ThermalHairPolarDynamicRobinReference
import AdS4CFT3.ThermalHairPolarDynamicUVShiftJets
import AdS4CFT3.ThermalHairPolarDynamicRobinCutoff

/-!
# Actual radial jet of the smoothly supported real Robin shift

No fictitious inverse-log derivative is used inside the finite
transition region. Differentiate the actual scalar support
coefficient and its product with the physical compactified
speed; the resulting tau=r theta′ is the precise jet entering
the full corrected master potential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter
open scoped Topology

def runningRobinShift (q:ℝ→Data) (theta:ℝ→ℝ) (r:ℝ):SymShift:=
  robinPointShift (q r) r (theta r)

theorem running_robin_Bhat_jet {q:ℝ→Data} {theta:ℝ→ℝ} {r tau:ℝ}
    (J:CompactJets q r) (G:FixedCouplings q r) (T:HasDerivAt theta (tau/r) r):
    HasDerivAt (fun t=>robinBhat (q t) (theta t)) (robinBhatJet (q r) (theta r) tau/r) r:=by
  have B:=(J.speed.fun_mul T).const_mul (-2*(q r).gamma)
  convert B using 1
  · funext t;unfold robinBhat;rw [G.gamma t];ring
  · unfold robinBhatJet;ring

theorem running_robin_shift_jet {q:ℝ→Data} {theta:ℝ→ℝ} {r tau:ℝ}
    (J:CompactJets q r) (G:FixedCouplings q r) (T:HasDerivAt theta (tau/r) r)
    (rn:r≠0) (ln:(q r).L≠0) (tn:UVScale.T (q r)≠0):
    shiftDerivative (runningRobinShift q theta) r=robinPointShiftJet (q r) r (theta r) tau:=by
  have A:HasDerivAt (fun t=>(runningRobinShift q theta t).a)
      ((aHatDot (q r)-aHat (q r))/r^2) r:=by
    apply ((compact_aHat_jet J G ln).fun_div (hasDerivAt_id' r) rn).congr_deriv
    field_simp [rn] <;> ring
  have C:HasDerivAt (fun t=>(runningRobinShift q theta t).c)
      (cHatDot (q r)+cHat (q r)) r:=by
    apply ((hasDerivAt_id' r).fun_mul (compact_cHat_jet J G ln)).congr_deriv
    field_simp [rn] <;> ring
  have O:=(((hasDerivAt_id' r).fun_pow 3).fun_mul (compact_correctedBhat_jet J G tn))
  have D:=(((hasDerivAt_id' r).fun_pow 3).fun_mul (running_robin_Bhat_jet J G T))
  have B:HasDerivAt (fun t=>(runningRobinShift q theta t).b)
      (robinPointShiftJet (q r) r (theta r) tau).b r:=by
    apply (O.fun_add D).congr_deriv
    dsimp [robinPointShiftJet,pointShiftJet]
    field_simp [rn] <;> ring
  unfold shiftDerivative
  rw [A.deriv,C.deriv,B.deriv]
  rfl

theorem running_robin_cutoff_uv_jet {q:ℝ→Data} {r μ κ a:ℝ}
    (J:CompactJets q r) (G:FixedCouplings q r)
    (rp:0<r) (mp:0<μ) (H:∀t≥a,0<robinEll μ κ t) (ra:a+1<r)
    (ln:(q r).L≠0) (tn:T (q r)≠0):
    shiftDerivative (runningRobinShift q (robinTheta μ κ a)) r=
      robinPointShiftJet (q r) r (robinTheta μ κ a r) (-((robinTheta μ κ a r)^2)):=by
  exact running_robin_shift_jet J G (robinTheta_uv_jet (R:=0) rp mp H ra) rp.ne' ln tn

#print axioms running_robin_shift_jet
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
