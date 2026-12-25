import AdS4CFT3.HydroNonlinearRNShockEntropyProbe
import AdS4CFT3.HydroNonlinearRNWeakCollision

/-!
# Two optical thermometers predict the weak entropy measure

A strictly charged isobar need not be isothermal. Spectra of the
two incoming reservoirs, in their respective rest frames, determine
the entire leading integrated entropy production of a weak
head-on collision. For incoming rapidities ±u its coefficient is
(p/4)(1/T_L+1/T_R), not a single-temperature average. Moreover
the ratio of the two positive atom weights tends to T_R/T_L.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 490000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

theorem collision_atoms_measured {Q r X s K H : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    (xp : 0<X) (sp : 0<s) (Hot : X^2<3) (kn : K≠0) (hn : H≠0)
    (balanced : RN.pressure Q r=RN.pressure X s) {u P R Y S : ℕ → ℝ}
    (up : ∀n,0<u n) (ut : Tendsto u atTop (𝓝 0))
    (C : ∀n,Collision Q r X s (u n) (P n) (R n) (Y n) (S n)) :
    let p:=pressureReading K (dimensionalAxis hot r K)
    let TL:=temperatureReading K (dimensionalAxis hot r K)
    let TR:=temperatureReading H (dimensionalAxis Hot s H)
    let L:=fun n=>Channel.possibleAtom Q r (u n) (P n) (R n) 0
    let W:=fun n=>Channel.possibleAtom X s (u n) (Y n) (S n) 0
    Tendsto (fun n=>(L n+W n)/u n^3) atTop (𝓝 (p/4*(1/TL+1/TR))) ∧
    Tendsto (fun n=>L n/W n) atTop (𝓝 (TR/TL)) := by
  dsimp only
  rw [(one_point_readback qp rp hot kn).1,temperature_readback qp rp hot kn,temperature_readback xp sp Hot hn]
  let p:=RN.pressure Q r; let T:=RN.horizonTemp Q r; let U:=RN.horizonTemp X s
  have tp:0<T := Grand.temperature_positive rp hot
  have Up:0<U := Grand.temperature_positive sp Hot
  have pp:0<p := by unfold p RN.pressure; positivity
  have a:=universal_atom qp rp hot up ut (fun n=>(C n).left_rest)
  have b:=universal_atom xp sp Hot up ut (fun n=>(C n).right_rest)
  rw [←balanced] at b
  have positive:0<p/(4*U) := by positivity
  have W:=a.add b; have V:=a.div b positive.ne'
  have eq1:p/(4*T)+p/(4*U)=p/4*(1/T+1/U) := by ring
  have eq2:(p/(4*T))/(p/(4*U))=U/T := by field_simp [pp.ne',tp.ne',Up.ne']
  change Tendsto _ atTop (𝓝 (p/(4*T)+p/(4*U))) at W
  change Tendsto _ atTop (𝓝 ((p/(4*T))/(p/(4*U)))) at V
  rw [eq1] at W; rw [eq2] at V; constructor
  · apply W.congr; intro n; simp [add_div]
  · apply V.congr; intro n
    change (_/u n^3)/(_/u n^3)=_
    exact div_div_div_cancel_right₀ (pow_ne_zero 3 (up n).ne') _ _

/-- Equal shock heating in relative units is a test of isothermality,
not of equal masses of the incoming particle species. -/
theorem equal_atom_ratio_iff_isothermal {Q r X s K H : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    (xp : 0<X) (sp : 0<s) (Hot : X^2<3) (kn : K≠0) (hn : H≠0) :
    temperatureReading H (dimensionalAxis Hot s H)/temperatureReading K (dimensionalAxis hot r K)=1 ↔
    RN.horizonTemp X s=RN.horizonTemp Q r := by
  rw [temperature_readback qp rp hot kn,temperature_readback xp sp Hot hn]
  exact div_eq_one_iff_eq (Grand.temperature_positive rp hot).ne'

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
