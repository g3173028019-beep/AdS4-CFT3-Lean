import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonSecondActual
import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantUniqueness
/-!
# Genuine closed-exterior second derivatives of both physical invariants

Diagonalizing the true coupled polar EF pair gives two true regular
physical-root master solutions. Both have the second derivative
extension constructed by the oscillatory horizon comparison.
The linear master-to-invariant relation and derivative uniqueness
then supply continuous second derivatives of Φ and v on the closed
exterior, without an extra horizon smoothness hypothesis.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

def masterSecondPlus (a K:ℝ) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):ℝ→ℂ:=
  filledAccel a K (rootP a K) s (makeMaster a (rootP a K) ψ v)
    (makeSlope a (rootP a K) ψ ψd vd)
def masterSecondMinus (a K:ℝ) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):ℝ→ℂ:=
  filledAccel a K (rootM a K) s (makeMaster a (rootM a K) ψ v)
    (makeSlope a (rootM a K) ψ ψd vd)

def invariantPhiSecond (a K:ℝ) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  (masterSecondPlus a K s ψ ψd v vd u-masterSecondMinus a K s ψ ψd v vd u)/
    gap (rootP a K) (rootM a K)

def invariantVSecond (a K:ℝ) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  masterSecondPlus a K s ψ ψd v vd u+2*(a:ℂ)*ψd u-
    mixing a (rootP a K) u*invariantPhiSecond a K s ψ ψd v vd u

structure InvariantSecondPair (a K:ℝ) (s:ℂ) (ψ ψd v vd P V:ℝ→ℂ):Prop where
  pair:InvariantPair a K (rootP a K) (rootM a K) s ψ ψd v vd
  phiSecondC:ContinuousOn P (Icc 0 1)
  vSecondC:ContinuousOn V (Icc 0 1)
  phiSecondD:∀u∈Ioo (0:ℝ) 1,HasDerivAt ψd (P u) u
  vSecondD:∀u∈Ioo (0:ℝ) 1,HasDerivAt vd (V u) u

theorem invariant_second_regular {a K:ℝ} {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (ha:0<a) (hot:a<3) (K0:0<K) (causal:0≤s.re)
    (R:InvariantPair a K (rootP a K) (rootM a K) s ψ ψd v vd):
    InvariantSecondPair a K s ψ ψd v vd
      (invariantPhiSecond a K s ψ ψd v vd) (invariantVSecond a K s ψ ψd v vd):=by
  have ce:(rootP a K)≠(rootM a K):=(roots_order ha.le K0.le).2.2.ne'
  have n:=gap_ne ce
  obtain ⟨A,B⟩:=invariant_to_master ce R
  have AP:=regular_second ha.le hot K0 (roots ha.le K0.le).1 causal A
  have BM:=regular_second ha.le hot K0 (roots ha.le K0.le).2 causal B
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

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
