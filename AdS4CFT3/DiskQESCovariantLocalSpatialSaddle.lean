import AdS4CFT3.DiskQESCovariantRegularSpatialMomentum
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Actual local spatial saddle variation at fixed temporal gradient

A spatial-line minimum is defined on the true physical-z
regulated covariant area with prescribed affine spatial
state work, for every compact C² periodic physical spatial
test and all sufficiently small true regulators. The previous
actual cut-variation theorem then forces the true spatial
normal first variation to vanish. The weak equation contains
the explicit positive redshift height force in addition to
the prescribed state source. No existence of such a coupled
saddle is assumed or asserted beyond this stated local
minimum premise.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

def ActualCovariantLocalSpatialMinimum (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert)
    (F : ℝ×ℝ→ℝ) (eps : ℝ):Prop:=
  ∀ψ:ℝ×ℝ→ℝ,ContDiff ℝ 2 ψ→CirclePeriodicGraph (compactChartGraph ψ)→
    ∀a b:ℝ,0<a→b<1→a≤b→(∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0)→
    ∃p0>0,∀p∈Ioo (0:ℝ) p0,
      IsLocalMin (fun s=>weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ s) u+
        s*(∫x,eps*F x*ψ x ∂diskMeasure)) 0

theorem covariant_zero_physical_gradient (G : PhysicalFiniteGraph (compactChartGraph (fun _ : ℝ×ℝ=>0))):
    diskEnergyVector G=0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [disk_energy_norm_exact]
  have E:graphQuadValue (compactChartGraph (fun _ : ℝ×ℝ=>0))=0:=by
    unfold graphQuadValue
    have Z:(fun x=>fullQuad (measuredGraphR (compactChartGraph (fun _ : ℝ×ℝ=>0)))
      (measuredGraphA (compactChartGraph (fun _ : ℝ×ℝ=>0))) x)=(fun _=>0):=by
      funext x
      unfold fullQuad quadratic measuredGraphR measuredGraphA graphRadial graphAngular compactChartGraph
      simp
    rw [Z,integral_zero]
  rw [E,mul_zero]

theorem covariant_local_compact_product_integrable {j q : ℝ×ℝ→ℝ}
    (C : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContinuousAt j x) (Q : Continuous q)
    {a b : ℝ} (A : 0<a) (B : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→q x=0):
    Integrable (fun x=>j x*q x) diskMeasure := by
  let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
  have KC:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have T:∀x∈K,x.1∈Ioo (0:ℝ) 1:=fun x X=>⟨A.trans_le X.1.1,X.1.2.trans_lt B⟩
  have L:ContinuousOn (fun x=>j x*q x) K:=fun x X=>((C x (T x X)).mul Q.continuousAt).continuousWithinAt
  have I:IntegrableOn (fun x=>j x*q x) K diskMeasure:=L.integrableOn_compact KC
  apply ((integrable_indicator_iff KC.measurableSet).mpr I).congr
  filter_upwards [ae_actual_angular_chart] with x X
  by_cases V:x∈K
  · rw [indicator_of_mem V]
  · rw [indicator_of_notMem V,Z x (fun Y=>V ⟨Y,Ioc_subset_Icc_self X⟩),mul_zero]

theorem covariant_actual_spatial_variation_full_disk {H P Q R A ψ : ℝ×ℝ→ℝ}
    (Cψ : ContDiff ℝ 2 ψ) {a b : ℝ} (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    (∫x in Icc a b×ˢIcc (0:ℝ) (2*π),actualChartNormalVariation H P Q R A ψ (fun _=>0) x ∂diskMeasure)=
      ∫x,regularSpatialHeightForce H P Q R A x*ψ x+
        regularSpatialMomentumR H P Q R A x*compactChartPartialR ψ x+
        regularSpatialMomentumA H P Q R A x*compactChartPartialA ψ x ∂diskMeasure := by
  rw [←integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
  apply integral_congr_ae
  filter_upwards [ae_actual_angular_chart] with x T
  have E:compactChartPartialR (fun _ : ℝ×ℝ=>0) x=0:=by unfold compactChartPartialR;simp
  have F:compactChartPartialA (fun _ : ℝ×ℝ=>0) x=0:=by unfold compactChartPartialA;simp
  by_cases X:x∈Icc a b×ˢIcc (0:ℝ) (2*π)
  · rw [indicator_of_mem X]
    unfold actualChartNormalVariation
    rw [E,F,mul_zero,mul_zero,sub_zero,sub_zero]
  · have N:x.1∉Icc a b:=fun N=>X ⟨N,Ioc_subset_Icc_self T⟩
    obtain ⟨R0,A0⟩:=compact_chart_derivatives_outside Z (φ:=x.2) N
    rw [compact_chart_radial_eq Cψ] at R0
    rw [compact_chart_angular_eq Cψ] at A0
    rw [indicator_of_notMem X,Z x N,R0,A0,mul_zero,mul_zero,mul_zero,add_zero,add_zero]

set_option maxHeartbeats 600000 in
theorem actual_regular_covariant_spatial_weak_balance {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u : DiskEnergyHilbert} (U : u∈weakTemporalSpacelikeDomain h)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    {F : ℝ×ℝ→ℝ} (CF : ContDiff ℝ 2 F) (eps : ℝ)
    (L : ActualCovariantLocalSpatialMinimum h u F eps)
    {ψ : ℝ×ℝ→ℝ} (Cψ : ContDiff ℝ 2 ψ) (Pψ : CirclePeriodicGraph (compactChartGraph ψ))
    {a b : ℝ} (A0 : 0<a) (B0 : b<1) (AB : a≤b) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    (∫x,regularSpatialMomentumR H P Q R A x*compactChartPartialR ψ x+
      regularSpatialMomentumA H P Q R A x*compactChartPartialA ψ x ∂diskMeasure)=
      ∫x,(-(regularSpatialHeightForce H P Q R A x+eps*F x))*ψ x ∂diskMeasure := by
  let χ:=fun _ : ℝ×ℝ=>(0:ℝ)
  have Cχ:ContDiff ℝ 2 χ:=contDiff_const
  have Pχ:CirclePeriodicGraph (compactChartGraph χ):=fun _ _=>rfl
  have Zχ:∀x:ℝ×ℝ,x.1∉Icc a b→χ x=0:=fun _ _=>rfl
  let G:=compact_chart_trial_physical Cχ Pχ A0 B0 Zχ
  have E:∀s,physicalCovariantTemporalLine u G s=u:=fun s=>by
    unfold physicalCovariantTemporalLine
    rw [covariant_zero_physical_gradient G,smul_zero,add_zero]
  obtain ⟨δ,δ0,p0,p0pos,D,C,V⟩:=actual_covariant_physical_compact_normal_variation S U M Cψ Cχ A0 B0 Pψ Pχ Z Zχ
  obtain ⟨p1,p1pos,L0⟩:=L ψ Cψ Pψ a b A0 B0 AB Z
  let p:=min p0 p1/2
  have ppos:0<p:=div_pos (lt_min p0pos p1pos) (by norm_num)
  have P0:p∈Ioo (0:ℝ) p0:=⟨ppos,by unfold p;have E:=min_le_left p0 p1;linarith only [E,p0pos]⟩
  have P1:p∈Ioo (0:ℝ) p1:=⟨ppos,by unfold p;have E:=min_le_right p0 p1;linarith only [E,p1pos]⟩
  have V0:=V p P0
  have FF:(fun s=>weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s)-
    weakTemporalCovariantCutArea p h u)=(fun s=>weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ s) u-
    weakTemporalCovariantCutArea p h u):=by funext s;rw [E s]
  rw [FF] at V0
  have V1:=V0.add_const (weakTemporalCovariantCutArea p h u)
  have W:(fun s=>weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ s) u-
    weakTemporalCovariantCutArea p h u+weakTemporalCovariantCutArea p h u)=
    (fun s=>weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ s) u):=by funext s;ring
  rw [W] at V1
  let η:=∫x,eps*F x*ψ x ∂diskMeasure
  have V2:=V1.fun_add ((hasDerivAt_id' (0:ℝ)).mul_const η)
  have J: (∫x in Icc a b×ˢIcc (0:ℝ) (2*π),actualChartNormalVariation H P Q R A ψ χ x ∂diskMeasure)+η=0:=by
    apply (L0 p P1).hasDerivAt_eq_zero
    change HasDerivAt (fun s=>weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ s) u+s*η) _ 0
    simpa only [one_mul] using V2
  rw [covariant_actual_spatial_variation_full_disk Cψ Z] at J
  have CR:∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContinuousAt (regularSpatialMomentumR H P Q R A) x:=
    fun x X=>(regular_covariant_spatial_currents_contDiffAt M X).1.continuousAt
  have CA:∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContinuousAt (regularSpatialMomentumA H P Q R A) x:=
    fun x X=>(regular_covariant_spatial_currents_contDiffAt M X).2.1.continuousAt
  have CH:∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContinuousAt (regularSpatialHeightForce H P Q R A) x:=
    fun x X=>(regular_covariant_spatial_currents_contDiffAt M X).2.2.continuousAt
  obtain ⟨ψR,ψA⟩:=compact_chart_partials_differentiable Cψ
  have ZR:∀x:ℝ×ℝ,x.1∉Icc a b→compactChartPartialR ψ x=0:=by
    intro x X
    have E:=(compact_chart_derivatives_outside Z (φ:=x.2) X).1
    rw [compact_chart_radial_eq Cψ] at E;exact E
  have ZA:∀x:ℝ×ℝ,x.1∉Icc a b→compactChartPartialA ψ x=0:=by
    intro x X
    have E:=(compact_chart_derivatives_outside Z (φ:=x.2) X).2
    rw [compact_chart_angular_eq Cψ] at E;exact E
  have IH:=covariant_local_compact_product_integrable CH Cψ.continuous A0 B0 Z
  have IR:=covariant_local_compact_product_integrable CR ψR.continuous A0 B0 ZR
  have IA:=covariant_local_compact_product_integrable CA ψA.continuous A0 B0 ZA
  have IF:=covariant_local_compact_product_integrable (j:=fun x=>eps*F x)
    (fun x _=>(continuous_const.mul CF.continuous).continuousAt) Cψ.continuous A0 B0 Z
  have I0:Integrable (fun x=>regularSpatialHeightForce H P Q R A x*ψ x+
      regularSpatialMomentumR H P Q R A x*compactChartPartialR ψ x) diskMeasure:=IH.add IR
  rw [integral_add I0 IA,integral_add IH IR] at J
  have X:(fun x=>-(regularSpatialHeightForce H P Q R A x+eps*F x)*ψ x)=
    fun x=>-(regularSpatialHeightForce H P Q R A x*ψ x+eps*F x*ψ x):=by funext x;ring
  rw [X,integral_neg,integral_add IH IF,integral_add IR IA]
  unfold η at J
  linarith only [J]

#print axioms actual_regular_covariant_spatial_weak_balance
end AdS4CFT3.DiskQES.Covariant
