import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalRegularSecond
import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantSecondRegular
/-! Temperature-independent inverse master transport of the actual second jets. -/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
theorem invariant_second_from_masters {a K:ℝ} {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (ce:rootP a K≠rootM a K)
    (R:InvariantPair a K (rootP a K) (rootM a K) s ψ ψd v vd)
    (AP:RegularSecond a K (rootP a K) s (makeMaster a (rootP a K) ψ v)
      (makeSlope a (rootP a K) ψ ψd vd) (masterSecondPlus a K s ψ ψd v vd))
    (BM:RegularSecond a K (rootM a K) s (makeMaster a (rootM a K) ψ v)
      (makeSlope a (rootM a K) ψ ψd vd) (masterSecondMinus a K s ψ ψd v vd)):
    InvariantSecondPair a K s ψ ψd v vd
      (invariantPhiSecond a K s ψ ψd v vd) (invariantVSecond a K s ψ ψd v vd):=by
  have n:=gap_ne ce
  have P:ContinuousOn (invariantPhiSecond a K s ψ ψd v vd) (Icc 0 1):=
    (AP.accelC.sub BM.accelC).div_const _
  have C:Continuous (mixing a (rootP a K)):=continuous_iff_continuousAt.mpr
    (fun u=>(mixing_deriv a (rootP a K) u).continuousAt)
  have V:ContinuousOn (invariantVSecond a K s ψ ψd v vd) (Icc 0 1):=
    ((AP.accelC.add (R.psiSlopeC.const_mul _)).sub (C.continuousOn.mul P))
  refine ⟨R,P,V,?_,?_⟩
  · intro u U
    obtain ⟨ψdd,vdd,ψD,ψDD,vD,vDD,_,_⟩:=R.pairEquation u U
    have ep:masterSecondPlus a K s ψ ψd v vd u=makeSecond a (rootP a K) u ψd ψdd vdd:=
      (AP.accelD u U).deriv.symm.trans (master_second ψD ψDD vDD).deriv
    have em:masterSecondMinus a K s ψ ψd v vd u=makeSecond a (rootM a K) u ψd ψdd vdd:=
      (BM.accelD u U).deriv.symm.trans (master_second ψD ψDD vDD).deriv
    apply ψDD.congr_deriv
    unfold invariantPhiSecond
    rw [ep,em]
    unfold makeSecond
    field_simp [n]
    linear_combination (norm:=ring) -ψdd*mixing_gap a (rootP a K) (rootM a K) u
  · intro u U
    obtain ⟨ψdd,vdd,ψD,ψDD,vD,vDD,_,_⟩:=R.pairEquation u U
    have ep:masterSecondPlus a K s ψ ψd v vd u=makeSecond a (rootP a K) u ψd ψdd vdd:=
      (AP.accelD u U).deriv.symm.trans (master_second ψD ψDD vDD).deriv
    have em:masterSecondMinus a K s ψ ψd v vd u=makeSecond a (rootM a K) u ψd ψdd vdd:=
      (BM.accelD u U).deriv.symm.trans (master_second ψD ψDD vDD).deriv
    have E:invariantPhiSecond a K s ψ ψd v vd u=ψdd:=by
      unfold invariantPhiSecond
      rw [ep,em]
      unfold makeSecond
      field_simp [n]
      linear_combination (norm:=ring) ψdd*mixing_gap a (rootP a K) (rootM a K) u
    apply vDD.congr_deriv
    unfold invariantVSecond
    rw [ep,E]
    unfold makeSecond
    ring


namespace Extremal
theorem extremal_invariant_second_regular {K:ℝ} {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (K0:0<K) (S:0≤s.re) (s0:s≠0)
    (R:InvariantPair 3 K (rootP 3 K) (rootM 3 K) s ψ ψd v vd):
    InvariantSecondPair 3 K s ψ ψd v vd
      (invariantPhiSecond 3 K s ψ ψd v vd) (invariantVSecond 3 K s ψ ψd v vd):=by
  have ce:rootP 3 K≠rootM 3 K:=(roots_order (by norm_num:0≤(3:ℝ)) K0.le).2.2.ne'
  obtain ⟨A,B⟩:=invariant_to_master ce R
  have rt:=roots (by norm_num:0≤(3:ℝ)) K0.le
  exact invariant_second_from_masters ce R (ext_regular_second K0 rt.1 S s0 A)
    (ext_regular_second K0 rt.2 S s0 B)

end Extremal
end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
