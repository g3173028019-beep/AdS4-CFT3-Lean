import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalRegularFourth
import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantFourthRegular
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalInvariantSecond
/-!
# Temperature-independent transport of genuine master derivatives

The established master basis is affine in radius, so an
arbitrary true pair of regular masters with four actual
derivatives gives the exact original invariant jet. This
removes the hot assumption in that algebraic transport and
applies it to the separately proven physical extremal masters.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

theorem invariant_fourth_from_masters {a K:ℝ} {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (ce:rootP a K≠rootM a K)
    (R:InvariantPair a K (rootP a K) (rootM a K) s ψ ψd v vd)
    (AP:RegularFourth a K (rootP a K) s (makeMaster a (rootP a K) ψ v)
      (makeSlope a (rootP a K) ψ ψd vd) (masterSecondPlus a K s ψ ψd v vd)
      (masterThird a K (rootP a K) s (makeMaster a (rootP a K) ψ v)
        (makeSlope a (rootP a K) ψ ψd vd))
      (masterFourth a K (rootP a K) s (makeMaster a (rootP a K) ψ v)
        (makeSlope a (rootP a K) ψ ψd vd)))
    (BM:RegularFourth a K (rootM a K) s (makeMaster a (rootM a K) ψ v)
      (makeSlope a (rootM a K) ψ ψd vd) (masterSecondMinus a K s ψ ψd v vd)
      (masterThird a K (rootM a K) s (makeMaster a (rootM a K) ψ v)
        (makeSlope a (rootM a K) ψ ψd vd))
      (masterFourth a K (rootM a K) s (makeMaster a (rootM a K) ψ v)
        (makeSlope a (rootM a K) ψ ψd vd))):
    InvariantFourthPair a K s ψ ψd v vd
      (invariantPhiSecond a K s ψ ψd v vd) (invariantVSecond a K s ψ ψd v vd)
      (invariantPhiThird a K s ψ ψd v vd) (invariantVThird a K s ψ ψd v vd)
      (invariantPhiFourth a K s ψ ψd v vd) (invariantVFourth a K s ψ ψd v vd):=by
  have R2:=invariant_second_from_masters ce R AP.second BM.second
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


namespace Extremal

theorem extremal_invariant_fourth_regular {K:ℝ} {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (K0:0<K) (S:0≤s.re) (s0:s≠0)
    (R:InvariantPair 3 K (rootP 3 K) (rootM 3 K) s ψ ψd v vd):
    InvariantFourthPair 3 K s ψ ψd v vd
      (invariantPhiSecond 3 K s ψ ψd v vd) (invariantVSecond 3 K s ψ ψd v vd)
      (invariantPhiThird 3 K s ψ ψd v vd) (invariantVThird 3 K s ψ ψd v vd)
      (invariantPhiFourth 3 K s ψ ψd v vd) (invariantVFourth 3 K s ψ ψd v vd):=by
  have ce:rootP 3 K≠rootM 3 K:=(roots_order (by norm_num:0≤(3:ℝ)) K0.le).2.2.ne'
  obtain ⟨A,B⟩:=invariant_to_master ce R
  have rt:=roots (by norm_num:0≤(3:ℝ)) K0.le
  exact invariant_fourth_from_masters ce R (ext_regular_fourth K0 rt.1 S s0 A)
    (ext_regular_fourth K0 rt.2 S s0 B)

end Extremal
end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
