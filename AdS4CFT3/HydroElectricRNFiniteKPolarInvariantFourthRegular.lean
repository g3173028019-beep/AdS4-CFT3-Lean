import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonFourthPhysical
import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantSecondRegular
/-!
# Physical invariant third and fourth derivatives on the closed exterior

The two true polar-root masters possess regular derivatives through
fourth order. The master transform is linear in the inverse radius,
so its nth derivative gives the invariant ψ^(n) by a constant
difference quotient and v^(n) by the first master minus the
affine mixing coefficient times ψ^(n), plus n a ψ^(n−1).
All derivative statements are for actual radial functions.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

def invariantPhiThird (a K:ℝ) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  (masterThird a K (rootP a K) s (makeMaster a (rootP a K) ψ v)
      (makeSlope a (rootP a K) ψ ψd vd) u-
    masterThird a K (rootM a K) s (makeMaster a (rootM a K) ψ v)
      (makeSlope a (rootM a K) ψ ψd vd) u)/gap (rootP a K) (rootM a K)

def invariantPhiFourth (a K:ℝ) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  (masterFourth a K (rootP a K) s (makeMaster a (rootP a K) ψ v)
      (makeSlope a (rootP a K) ψ ψd vd) u-
    masterFourth a K (rootM a K) s (makeMaster a (rootM a K) ψ v)
      (makeSlope a (rootM a K) ψ ψd vd) u)/gap (rootP a K) (rootM a K)

def invariantVThird (a K:ℝ) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  masterThird a K (rootP a K) s (makeMaster a (rootP a K) ψ v)
      (makeSlope a (rootP a K) ψ ψd vd) u+
    3*(a:ℂ)*invariantPhiSecond a K s ψ ψd v vd u-
      mixing a (rootP a K) u*invariantPhiThird a K s ψ ψd v vd u

def invariantVFourth (a K:ℝ) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  masterFourth a K (rootP a K) s (makeMaster a (rootP a K) ψ v)
      (makeSlope a (rootP a K) ψ ψd vd) u+
    4*(a:ℂ)*invariantPhiThird a K s ψ ψd v vd u-
      mixing a (rootP a K) u*invariantPhiFourth a K s ψ ψd v vd u

structure InvariantFourthPair (a K:ℝ) (s:ℂ) (ψ ψd v vd P V Q W Z T:ℝ→ℂ):Prop where
  second:InvariantSecondPair a K s ψ ψd v vd P V
  phiThirdC:ContinuousOn Q (Icc 0 1)
  phiFourthC:ContinuousOn Z (Icc 0 1)
  vThirdC:ContinuousOn W (Icc 0 1)
  vFourthC:ContinuousOn T (Icc 0 1)
  phiThirdD:∀u∈Ioo (0:ℝ) 1,HasDerivAt P (Q u) u
  phiFourthD:∀u∈Ioo (0:ℝ) 1,HasDerivAt Q (Z u) u
  vThirdD:∀u∈Ioo (0:ℝ) 1,HasDerivAt V (W u) u
  vFourthD:∀u∈Ioo (0:ℝ) 1,HasDerivAt W (T u) u

theorem invariant_fourth_regular {a K:ℝ} {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (ha:0<a) (hot:a<3) (K0:0<K) (causal:0≤s.re)
    (R:InvariantPair a K (rootP a K) (rootM a K) s ψ ψd v vd):
    InvariantFourthPair a K s ψ ψd v vd
      (invariantPhiSecond a K s ψ ψd v vd) (invariantVSecond a K s ψ ψd v vd)
      (invariantPhiThird a K s ψ ψd v vd) (invariantVThird a K s ψ ψd v vd)
      (invariantPhiFourth a K s ψ ψd v vd) (invariantVFourth a K s ψ ψd v vd):=by
  have ce:(rootP a K)≠(rootM a K):=(roots_order ha.le K0.le).2.2.ne'
  obtain ⟨A,B⟩:=invariant_to_master ce R
  have AP:=regular_fourth ha.le hot K0 (roots ha.le K0.le).1 causal A
  have BM:=regular_fourth ha.le hot K0 (roots ha.le K0.le).2 causal B
  have R2:=invariant_second_regular ha hot K0 causal R
  have PC:ContinuousOn (invariantPhiThird a K s ψ ψd v vd) (Icc 0 1):=
    (AP.thirdC.sub BM.thirdC).div_const _
  have QC:ContinuousOn (invariantPhiFourth a K s ψ ψd v vd) (Icc 0 1):=
    (AP.fourthC.sub BM.fourthC).div_const _
  have MC:Continuous (mixing a (rootP a K)):=continuous_iff_continuousAt.mpr
    (fun u=>(mixing_deriv a (rootP a K) u).continuousAt)
  have VC:ContinuousOn (invariantVThird a K s ψ ψd v vd) (Icc 0 1):=
    ((AP.thirdC.add (R2.phiSecondC.const_mul _)).sub (MC.continuousOn.mul PC))
  have WC:ContinuousOn (invariantVFourth a K s ψ ψd v vd) (Icc 0 1):=
    ((AP.fourthC.add (PC.const_mul _)).sub (MC.continuousOn.mul QC))
  have P:∀u∈Ioo (0:ℝ) 1,HasDerivAt (invariantPhiSecond a K s ψ ψd v vd)
      (invariantPhiThird a K s ψ ψd v vd u) u:=by
    intro u U
    exact ((AP.thirdD u U).sub (BM.thirdD u U)).div_const _
  have Q:∀u∈Ioo (0:ℝ) 1,HasDerivAt (invariantPhiThird a K s ψ ψd v vd)
      (invariantPhiFourth a K s ψ ψd v vd u) u:=by
    intro u U
    exact ((AP.fourthD u U).sub (BM.fourthD u U)).div_const _
  refine ⟨R2,PC,QC,VC,WC,P,Q,?_,?_⟩
  · intro u U
    have D:=((AP.thirdD u U).add ((R2.phiSecondD u U).const_mul (2*(a:ℂ)))).sub
      ((mixing_deriv a (rootP a K) u).mul (P u U))
    apply D.congr_deriv
    unfold invariantVThird
    ring
  · intro u U
    have D:=((AP.fourthD u U).add ((P u U).const_mul (3*(a:ℂ)))).sub
      ((mixing_deriv a (rootP a K) u).mul (Q u U))
    apply D.congr_deriv
    unfold invariantVFourth
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
