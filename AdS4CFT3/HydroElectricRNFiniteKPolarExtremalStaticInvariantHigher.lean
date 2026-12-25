import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticMasterHigher
import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantFourthRegular
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticCoupledUnique
/-!
# Static coupled exact invariant derivatives through fourth order

The two genuine static physical Robin masters have actual
fourth-order jets on the open exterior. Their affine
mixing recovers the original physical coupled invariant
derivatives, independently of ordinary IR regularity.
The definitions are precisely the established nonstatic
EF readout formulas evaluated at s=0 away from the tip.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

structure StaticInvariantHigherOn (K:ℝ) (ψ ψd v vd:ℝ→ℂ):Prop where
  phiSecond:∀u∈Ioo (0:ℝ) 1,HasDerivAt ψd (invariantPhiSecond 3 K 0 ψ ψd v vd u) u
  vSecond:∀u∈Ioo (0:ℝ) 1,HasDerivAt vd (invariantVSecond 3 K 0 ψ ψd v vd u) u
  phiThird:∀u∈Ioo (0:ℝ) 1,HasDerivAt (invariantPhiSecond 3 K 0 ψ ψd v vd)
      (invariantPhiThird 3 K 0 ψ ψd v vd u) u
  vThird:∀u∈Ioo (0:ℝ) 1,HasDerivAt (invariantVSecond 3 K 0 ψ ψd v vd)
      (invariantVThird 3 K 0 ψ ψd v vd u) u
  phiFourth:∀u∈Ioo (0:ℝ) 1,HasDerivAt (invariantPhiThird 3 K 0 ψ ψd v vd)
      (invariantPhiFourth 3 K 0 ψ ψd v vd u) u
  vFourth:∀u∈Ioo (0:ℝ) 1,HasDerivAt (invariantVThird 3 K 0 ψ ψd v vd)
      (invariantVFourth 3 K 0 ψ ψd v vd u) u

theorem actual_static_invariant_higher_on {K:ℝ} (K0:0<K) {ψ ψd v vd:ℝ→ℂ}
    (A:StaticInvariantPair K (rootP 3 K) (rootM 3 K) ψ ψd v vd):
    StaticInvariantHigherOn K ψ ψd v vd:=by
  have ce:rootP 3 K≠rootM 3 K:=(roots_order (by norm_num:0≤(3:ℝ)) K0.le).2.2.ne'
  obtain ⟨P,M⟩:=static_invariant_to_master ce A
  obtain ⟨rp,rm⟩:=roots (by norm_num:0≤(3:ℝ)) K0.le
  have HP (u:ℝ) (U:u∈Ioo 0 1):=static_master_exterior_higher K0 rp P U
  have HM (u:ℝ) (U:u∈Ioo 0 1):=static_master_exterior_higher K0 rm M U
  have n:=gap_ne ce
  have second:∀u∈Ioo (0:ℝ) 1,
      HasDerivAt ψd (invariantPhiSecond 3 K 0 ψ ψd v vd u) u∧
      HasDerivAt vd (invariantVSecond 3 K 0 ψ ψd v vd u) u:=by
    intro u U
    obtain ⟨ψdd,vdd,ψD,ψDD,vD,vDD,_,_⟩:=A.pairEquation u U
    have ep:masterSecondPlus 3 K 0 ψ ψd v vd u=makeSecond 3 (rootP 3 K) u ψd ψdd vdd:=
      ((HP u U).1).unique (master_second ψD ψDD vDD)
    have em:masterSecondMinus 3 K 0 ψ ψd v vd u=makeSecond 3 (rootM 3 K) u ψd ψdd vdd:=
      ((HM u U).1).unique (master_second ψD ψDD vDD)
    have E:invariantPhiSecond 3 K 0 ψ ψd v vd u=ψdd:=by
      unfold invariantPhiSecond
      rw [ep,em]
      unfold makeSecond
      field_simp [n]
      linear_combination (norm:=ring) ψdd*mixing_gap 3 (rootP 3 K) (rootM 3 K) u
    have F:invariantVSecond 3 K 0 ψ ψd v vd u=vdd:=by
      unfold invariantVSecond
      rw [ep,E]
      unfold makeSecond
      ring
    exact ⟨ψDD.congr_deriv E.symm,vDD.congr_deriv F.symm⟩
  have third:∀u∈Ioo (0:ℝ) 1,HasDerivAt (invariantPhiSecond 3 K 0 ψ ψd v vd)
      (invariantPhiThird 3 K 0 ψ ψd v vd u) u:=fun u U=>
    (((HP u U).2.1).sub ((HM u U).2.1)).div_const _
  have fourth:∀u∈Ioo (0:ℝ) 1,HasDerivAt (invariantPhiThird 3 K 0 ψ ψd v vd)
      (invariantPhiFourth 3 K 0 ψ ψd v vd u) u:=fun u U=>
    (((HP u U).2.2).sub ((HM u U).2.2)).div_const _
  refine ⟨fun u U=>(second u U).1,fun u U=>(second u U).2,third,?_,fourth,?_⟩
  · intro u U
    have H:=(((HP u U).2.1).add (((second u U).1).const_mul (2*(3:ℂ)))).sub
      ((mixing_deriv 3 (rootP 3 K) u).mul (third u U))
    apply H.congr_deriv
    unfold invariantVThird
    norm_num
    ring
  · intro u U
    have H:=(((HP u U).2.2).add ((third u U).const_mul (3*(3:ℂ)))).sub
      ((mixing_deriv 3 (rootP 3 K) u).mul (fourth u U))
    apply H.congr_deriv
    unfold invariantVFourth
    norm_num
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
