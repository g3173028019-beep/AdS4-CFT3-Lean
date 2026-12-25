import AdS4CFT3.HydroElectricRNContinuedDensityResidueCore
import Mathlib.Analysis.Meromorphic.Order
/-!
# The physical two-source density matrix inherits an isolated simple pole
If the actual positive/negative decoupled master has order
−1 and the other is analytic, each nonzero coefficient of
the pole in the fixed physical density trace map produces a
true simple pole. This rules out cancellation by the analytic
Ward contact or the regular opposite master.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

lemma scaled_simple_pole_plus_regular {f g:ℂ→ℂ} {s c:ℂ} (C:c≠0)
    (F:MeromorphicAt f s) (O:meromorphicOrderAt f s=(-1))
    (G:AnalyticAt ℂ g s):
    MeromorphicAt (fun z=>c*f z+g z) s∧meromorphicOrderAt (fun z=>c*f z+g z) s=(-1):=by
  let h:ℂ→ℂ:=fun _=>c
  have H:AnalyticAt ℂ h s:=analyticAt_const
  have HC:meromorphicOrderAt h s=0:=by
    change meromorphicOrderAt (fun _:ℂ=>c) s=0
    rw [meromorphicOrderAt_const,if_neg C]
  have F0:MeromorphicAt (h*f) s:=H.meromorphicAt.mul F
  have O0:meromorphicOrderAt (h*f) s=(-1):=by
    rw [meromorphicOrderAt_mul H.meromorphicAt F,HC,O]
    simp
  refine ⟨F0.add G.meromorphicAt,?_⟩
  change meromorphicOrderAt (h*f+g) s=(-1)
  rw [meromorphicOrderAt_add_eq_left_of_lt G.meromorphicAt ?_,O0]
  rw [O0]
  have N:(-1:WithTop ℤ)<0:=by
    change ((-1:ℤ):WithTop ℤ)<((0:ℤ):WithTop ℤ)
    exact WithTop.coe_lt_coe.mpr (by decide)
  exact lt_of_lt_of_le N G.meromorphicOrderAt_nonneg

structure DensitySimplePoleAt (R:ℂ→Readout) (s:ℂ):Prop where
  energyMetric:MeromorphicAt (fun z=>(R z).energyMetric) s∧
    meromorphicOrderAt (fun z=>(R z).energyMetric) s=(-1)
  energyElectric:MeromorphicAt (fun z=>(R z).energyElectric) s∧
    meromorphicOrderAt (fun z=>(R z).energyElectric) s=(-1)
  densityMetric:MeromorphicAt (fun z=>(R z).densityMetric) s∧
    meromorphicOrderAt (fun z=>(R z).densityMetric) s=(-1)
  densityElectric:MeromorphicAt (fun z=>(R z).densityElectric) s∧
    meromorphicOrderAt (fun z=>(R z).densityElectric) s=(-1)

theorem density_positive_pole_order {x y:ℂ→ℂ} {s a K ν c e:ℂ}
    (K0:K≠0) (ν0:ν≠0) (c0:c≠0) (e0:e≠0) (C:c≠e)
    (X:MeromorphicAt x s) (O:meromorphicOrderAt x s=(-1)) (Y:AnalyticAt ℂ y s):
    DensitySimplePoleAt (fun z=>response a K ν c e (x z) (y z)) s:=by
  have cE:6*(c-e)≠0:=mul_ne_zero (by norm_num) (sub_ne_zero.mpr C)
  have cJ:8*ν*(c-e)≠0:=mul_ne_zero (mul_ne_zero (by norm_num) ν0) (sub_ne_zero.mpr C)
  have B:3*(c-e)≠0:=mul_ne_zero (by norm_num) (sub_ne_zero.mpr C)
  have L1:K*c/(6*(c-e))≠0:=div_ne_zero (mul_ne_zero K0 c0) cE
  have L2:4*K*ν/(3*(c-e))≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) K0) ν0) B
  have L3:-(c*e)/(8*ν*(c-e))≠0:=div_ne_zero (neg_ne_zero.mpr (mul_ne_zero c0 e0)) cJ
  have L4:-e/(c-e)≠0:=div_ne_zero (neg_ne_zero.mpr e0) (sub_ne_zero.mpr C)
  let g1:=fun z=>-K*e/(6*(c-e))*y z
  let g2:=fun z=>-4*K*ν/(3*(c-e))*y z
  let g3:=fun z=>a/(2*ν*K)+c*e/(8*ν*(c-e))*y z
  let g4:=fun z=>c/(c-e)*y z
  have G1:AnalyticAt ℂ g1 s:=analyticAt_const.mul Y
  have G2:AnalyticAt ℂ g2 s:=analyticAt_const.mul Y
  have G3:AnalyticAt ℂ g3 s:=analyticAt_const.add (analyticAt_const.mul Y)
  have G4:AnalyticAt ℂ g4 s:=analyticAt_const.mul Y
  have E1:(fun z=>(response a K ν c e (x z) (y z)).energyMetric)=
      (fun z=>K*c/(6*(c-e))*x z+g1 z):=by
    funext z;unfold response g1;dsimp only;ring
  have E2:(fun z=>(response a K ν c e (x z) (y z)).energyElectric)=
      (fun z=>4*K*ν/(3*(c-e))*x z+g2 z):=by
    funext z;unfold response g2;dsimp only;ring
  have E3:(fun z=>(response a K ν c e (x z) (y z)).densityMetric)=
      (fun z=> -(c*e)/(8*ν*(c-e))*x z+g3 z):=by
    funext z;unfold response g3;dsimp only;ring
  have E4:(fun z=>(response a K ν c e (x z) (y z)).densityElectric)=
      (fun z=> -e/(c-e)*x z+g4 z):=by
    funext z;unfold response g4;dsimp only;ring
  constructor
  · change MeromorphicAt (fun z=>(response a K ν c e (x z) (y z)).energyMetric) s∧_
    rw [E1]
    exact scaled_simple_pole_plus_regular L1 X O G1
  · change MeromorphicAt (fun z=>(response a K ν c e (x z) (y z)).energyElectric) s∧_
    rw [E2]
    exact scaled_simple_pole_plus_regular L2 X O G2
  · change MeromorphicAt (fun z=>(response a K ν c e (x z) (y z)).densityMetric) s∧_
    rw [E3]
    exact scaled_simple_pole_plus_regular L3 X O G3
  · change MeromorphicAt (fun z=>(response a K ν c e (x z) (y z)).densityElectric) s∧_
    rw [E4]
    exact scaled_simple_pole_plus_regular L4 X O G4

theorem density_negative_pole_order {x y:ℂ→ℂ} {s a K ν c e:ℂ}
    (K0:K≠0) (ν0:ν≠0) (c0:c≠0) (e0:e≠0) (C:c≠e)
    (X:AnalyticAt ℂ x s) (Y:MeromorphicAt y s) (O:meromorphicOrderAt y s=(-1)):
    DensitySimplePoleAt (fun z=>response a K ν c e (x z) (y z)) s:=by
  have E:(fun z=>response a K ν c e (x z) (y z))=
    (fun z=>response a K ν e c (y z) (x z)):=by
    funext z
    have C0:c-e≠0:=sub_ne_zero.mpr C
    have E0:e-c≠0:=sub_ne_zero.mpr C.symm
    simp only [response,Readout.mk.injEq]
    constructor <;> try constructor
    all_goals try {constructor <;> field_simp [C0,E0,ν0,K0] <;> ring}
    all_goals field_simp [C0,E0,ν0,K0] <;> ring
  rw [E]
  exact density_positive_pole_order K0 ν0 e0 c0 C.symm Y O X

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
