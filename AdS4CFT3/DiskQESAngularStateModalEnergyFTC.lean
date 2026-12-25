import AdS4CFT3.DiskQESAngularGlobalStateModalACResponse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Actual compact mode energy FTC for an arbitrary L² state source
The global C¹ measured mode and its genuine integral
flux equation admit local absolutely continuous
primitives on any physical compact interval. Applying
the actual product integration-by-parts theorem to
those primitives proves the true energy-flux balance,
without asserting a classical second derivative of the
height for a merely L² source.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def stateModalEnergyDensity (q : ℕ) (F v : ℝ→ℝ) (t : ℝ) :=
  radialWeight t*(deriv v t)^2+(q:ℝ)^2*angularWeight t*(v t)^2-F t*v t

def stateModalEnergyFlux (v : ℝ→ℝ) (t : ℝ) :=
  v t*(radialWeight t*deriv v t)

theorem actual_state_modal_compact_energy_balance {q : ℕ} {F f g v : ℝ→ℝ}
    (V : GlobalStatePhysicalMode q F f g v) {r s : ℝ} (R : 0<r) (RS : r≤s) (S : s<1)
    (I : IntervalIntegrable F volume r s):
    (∫t in r..s,stateModalEnergyDensity q F v t)=
      stateModalEnergyFlux v s-stateModalEnergyFlux v r := by
  have Z:∀t∈Icc r s,t∈Ioo (0:ℝ) 1:=fun t T=>⟨R.trans_le T.1,T.2.trans_lt S⟩
  have UC:ContinuousOn v (Icc r s):=fun t T=>(V.C1 t (Z t T)).1.continuousAt.continuousWithinAt
  have DC:ContinuousOn (deriv v) (Icc r s):=fun t T=>(V.C1 t (Z t T)).2.continuousWithinAt
  have WC:ContinuousOn angularWeight (Icc r s):=fun t T=>(jacobi_angular_weight_d (Z t T)).continuousAt.continuousWithinAt
  let J:=fun t=>radialWeight t*deriv v t
  let d:=fun t=>(q:ℝ)^2*angularWeight t*v t-F t
  have VI:IntervalIntegrable (deriv v) volume r s:=DC.intervalIntegrable_of_Icc RS
  have DI:IntervalIntegrable d volume r s:=
    (((continuousOn_const.mul WC).mul UC).intervalIntegrable_of_Icc RS).sub I
  let v0:=fun t=>v r+∫x in r..t,deriv v x
  let J0:=fun t=>J r+∫x in r..t,d x
  have VE:EqOn v0 v (Icc r s):=by
    intro t T
    have A0:Icc r t⊆Icc r s:=Icc_subset_Icc_right T.2
    have I0:IntervalIntegrable (deriv v) volume r t:=(DC.mono A0).intervalIntegrable_of_Icc T.1
    have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x X=>(V.C1 x (Z x (A0 (by simpa only [uIcc_of_le T.1] using X)))).1.hasDerivAt) I0
    unfold v0
    rw [E]
    ring
  have JE:EqOn J0 J (Icc r s):=by
    intro t T
    have E:=V.fluxInterval r t R T.1 (T.2.trans_lt S)
    unfold J0 J d
    rw [←E]
    ring
  have VA:AbsolutelyContinuousOnInterval v0 r s:=
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ=>v r) (uIcc r s)).absolutelyContinuousOnInterval.add (VI.absolutelyContinuousOnInterval_intervalIntegral (c:=r) left_mem_uIcc)
  have JA:AbsolutelyContinuousOnInterval J0 r s:=
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ=>J r) (uIcc r s)).absolutelyContinuousOnInterval.add (DI.absolutelyContinuousOnInterval_intervalIntegral (c:=r) left_mem_uIcc)
  have L:=VA.integral_deriv_mul_eq_sub JA
  rw [VE (show s∈Icc r s from ⟨RS,le_rfl⟩),VE (show r∈Icc r s from ⟨le_rfl,RS⟩),JE (show s∈Icc r s from ⟨RS,le_rfl⟩),JE (show r∈Icc r s from ⟨le_rfl,RS⟩)] at L
  have E:(∫t in r..s,deriv v0 t*J0 t+v0 t*deriv J0 t)=∫t in r..s,stateModalEnergyDensity q F v t:=by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [VI.ae_hasDerivAt_integral,DI.ae_hasDerivAt_integral] with t X Y T
    have T0:t∈uIcc r s:=uIoc_subset_uIcc T
    have T1:t∈Icc r s:=by simpa only [uIcc_of_le RS] using T0
    have V0:HasDerivAt v0 (deriv v t) t:=(X T0 r left_mem_uIcc).const_add (v r)
    have J1:HasDerivAt J0 (d t) t:=(Y T0 r left_mem_uIcc).const_add (J r)
    rw [V0.deriv,J1.deriv,VE T1,JE T1]
    unfold J d stateModalEnergyDensity
    ring
  rw [E] at L
  exact L

#print axioms actual_state_modal_compact_energy_balance
end AdS4CFT3.DiskQES.Angular
