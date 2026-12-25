import AdS4CFT3.HydroNonlinearRNContactSpectroscopy

/-!
# The colder shock emits the larger entropy atom at small finite rapidity

At equal incoming pressure, a larger charge tag means a genuinely
colder equilibrium. The two moving entropy fronts are ordered for all
sufficiently small positive collision rapidities along any realization,
not merely at the level of a formal coefficient. The ordering is
reversed relative to temperature and aligned with the charge tag.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

theorem colder_shock_heats_more {Q r X s : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    (xp : 0<X) (sp : 0<s) (Hot : X^2<3) (ord : Q<X) (eq : RN.pressure Q r=RN.pressure X s)
    {u P R Y S : ℕ → ℝ} (up : ∀n,0<u n) (ut : Tendsto u atTop (𝓝 0))
    (C : ∀n,Collision Q r X s (u n) (P n) (R n) (Y n) (S n)) :
    ∀ᶠ n in atTop,Channel.possibleAtom Q r (u n) (P n) (R n) 0<
      Channel.possibleAtom X s (u n) (Y n) (S n) 0 := by
  have a:=universal_atom qp rp hot up ut (fun n=>(C n).left_rest)
  have b:=universal_atom xp sp Hot up ut (fun n=>(C n).right_rest)
  have T:=(isobar_order qp rp xp sp Hot eq ord).2.1
  have tp:=Grand.temperature_positive rp hot
  have Tp:=Grand.temperature_positive sp Hot
  have pp:0<RN.pressure X s := by unfold RN.pressure; positivity
  have h:RN.pressure Q r/(4*RN.horizonTemp Q r)<RN.pressure X s/(4*RN.horizonTemp X s) := by
    rw [eq]; apply div_lt_div_of_pos_left pp (by positivity)
    exact mul_lt_mul_of_pos_left T (by norm_num)
  filter_upwards [a.eventually_lt b h] with n J
  exact (div_lt_div_iff_of_pos_right (pow_pos (up n) 3)).mp J

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
