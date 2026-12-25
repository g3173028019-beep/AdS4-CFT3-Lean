import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialHigherRegular
import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFGauge
import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalC2
/-!
# Actual full transverse EF C² readout at extremality

The true axial third derivative controls the metric
components containing Y'. The constant physical two-root
inverse mixing carries the actual higher derivatives into
both original transverse invariants. The explicit actual
EF gauge representative is then genuinely radial C² through
the extremal future horizon on the same physical response.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat Polar.Extremal

lemma ext_mixed_higher_c2 {K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (K0:0<K) (charge:m^2=4*3*K) (S:0≤s.re) (s0:s≠0)
    (B:MixedEF 3 K m s Y DY A DA):
    RadialC2 Y∧RadialC2 DY∧RadialC2 A:=by
  have ha:0≤(3:ℝ):=by norm_num
  have m0:m≠0:=by intro e;rw [e] at charge;nlinarith
  obtain ⟨rp,rm⟩:=roots ha K0.le
  let P:=splitField (rootP 3 K) m Y A
  let DP:=splitField (rootP 3 K) m DY DA
  let M:=splitField (rootM 3 K) m Y A
  let DM:=splitField (rootM 3 K) m DY DA
  let P2:=axialOriginalSecond K (rootP 3 K) s P DP
  let P3:=axialOriginalThird K (rootP 3 K) s P DP
  let M2:=axialOriginalSecond K (rootM 3 K) s M DM
  let M3:=axialOriginalThird K (rootM 3 K) s M DM
  have AP:=axial_extremal_third_regular S s0 (decouple charge rp B)
  have AM:=axial_extremal_third_regular S s0 (decouple charge rm B)
  let Y2:=recoverY 3 K P2 M2
  let Y3:=recoverY 3 K P3 M3
  let A2:=recoverA 3 K m P2 M2
  have Y2C:ContinuousOn Y2 (Icc 0 1):=(AP.secondC.sub AM.secondC).div_const _
  have Y3C:ContinuousOn Y3 (Icc 0 1):=(AP.thirdC.sub AM.thirdC).div_const _
  have A2C:ContinuousOn A2 (Icc 0 1):=
    (((AM.secondC.const_mul _).sub (AP.secondC.const_mul _))).div_const _
  have YD:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (DY u) u:=by
    intro u U;obtain ⟨_,_,D,_,_,_,_,_⟩:=B.equation u U;exact D
  have AD:∀u∈Ioo (0:ℝ) 1,HasDerivAt A (DA u) u:=by
    intro u U;obtain ⟨_,_,_,D,_,_,_,_⟩:=B.equation u U;exact D
  have Y2D:∀u∈Ioo (0:ℝ) 1,HasDerivAt DY (Y2 u) u:=by
    intro u U
    apply (((AP.secondD u U).sub (AM.secondD u U)).div_const (delta 3 K:ℂ)).congr_of_eventuallyEq
    filter_upwards [] with x
    exact (inverse_basis ha K0.le m0 DY DA x).1.symm
  have Y3D:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y2 (Y3 u) u:=by
    intro u U
    exact ((AP.thirdD u U).sub (AM.thirdD u U)).div_const _
  have A2D:∀u∈Ioo (0:ℝ) 1,HasDerivAt DA (A2 u) u:=by
    intro u U
    apply (((((AM.secondD u U).const_mul (rootP 3 K:ℂ)).sub
      ((AP.secondD u U).const_mul (rootM 3 K:ℂ))).div_const ((m*delta 3 K:ℝ):ℂ))).congr_of_eventuallyEq
    filter_upwards [] with x
    exact (inverse_basis ha K0.le m0 DY DA x).2.symm
  exact ⟨⟨DY,Y2,B.fieldC.mono Ioc_subset_Icc_self,B.shearC.mono Ioc_subset_Icc_self,
      Y2C.mono Ioc_subset_Icc_self,YD,Y2D⟩,
    ⟨Y2,Y3,B.shearC.mono Ioc_subset_Icc_self,Y2C.mono Ioc_subset_Icc_self,
      Y3C.mono Ioc_subset_Icc_self,Y2D,Y3D⟩,
    ⟨DA,A2,B.photonC.mono Ioc_subset_Icc_self,B.electricC.mono Ioc_subset_Icc_self,
      A2C.mono Ioc_subset_Icc_self,AD,A2D⟩⟩

theorem ext_axial_ef_c2 {K m k:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (K0:0<K) (charge:m^2=4*3*K) (S:0≤s.re) (s0:s≠0)
    (B:MixedEF 3 K m s Y DY A DA):
    RadialC2 (axialEFVy k s Y DY)∧RadialC2 (axialEFUy k Y DY)∧RadialC2 A:=by
  obtain ⟨Y0,Y1,A0⟩:=ext_mixed_higher_c2 K0 charge S s0 B
  have F:=Polar.physical_f_c2 3
  have U:=RadialC2.clock
  exact ⟨(((F.add (U.const_mul s)).mul Y0).sub ((U.mul F).mul Y1)).div_const _,
    (Y0.sub (U.mul Y1)).div_const _,A0⟩

def axialEFMetricMatrix (k:ℝ) (s:ℂ) (Y DY:ℝ→ℂ) (u:ℝ) (i j:Fin 4):ℂ:=
  if (i=0∧j=3)∨(i=3∧j=0) then axialEFVy k s Y DY u else
  if (i=1∧j=3)∨(i=3∧j=1) then axialEFUy k Y DY u else 0
def axialEFMaxwellVector (A:ℝ→ℂ) (u:ℝ) (i:Fin 4):ℂ:=if i=3 then A u else 0

lemma ext_axial_all_metric_c2 {k:ℝ} {s:ℂ} {Y DY:ℝ→ℂ}
    (V:RadialC2 (axialEFVy k s Y DY)) (U:RadialC2 (axialEFUy k Y DY)) (i j:Fin 4):
    RadialC2 (fun u=>axialEFMetricMatrix k s Y DY u i j):=by
  by_cases h:(i=0∧j=3)∨(i=3∧j=0)
  · simpa only [axialEFMetricMatrix,if_pos h] using V
  by_cases e:(i=1∧j=3)∨(i=3∧j=1)
  · simpa only [axialEFMetricMatrix,if_neg h,if_pos e] using U
  · simpa only [axialEFMetricMatrix,if_neg h,if_neg e] using RadialC2.const 0

lemma ext_axial_all_maxwell_c2 {A:ℝ→ℂ} (C:RadialC2 A) (i:Fin 4):
    RadialC2 (fun u=>axialEFMaxwellVector A u i):=by
  by_cases h:i=3
  · simpa only [axialEFMaxwellVector,if_pos h] using C
  · simpa only [axialEFMaxwellVector,if_neg h] using RadialC2.const 0

theorem ext_actual_axial_EF_C2 {k n:ℝ} {s:ℂ}
    (hk:k≠0) (charge:n^2=12) (S:0≤s.re) (s0:s≠0) (T0 X0 A0:ℂ):
    ∃Y DY A DA:ℝ→ℂ,MixedEF 3 (k^2) (k*n) s Y DY A DA ∧
      Y 0=(k:ℂ)*T0+ω s*X0∧A 0=A0∧
      let YS:=fieldSch 3 s Y
      let AS:=fieldSch 3 s A
      let P:=momSch 3 s Y DY
      let Q:=momSch 3 s A DA
      let X:=spaceField 3 s X0 YS
      let T:=timeField 3 k s X0 YS P
      AxialMetric 3 k n s T X AS (timeSlope k n YS AS) (spaceSlope 3 s YS) Q∧
      T 0=T0∧X 0=X0∧AS 0=A0∧
      (∀u∈Ioo (0:ℝ) 1,
        HasDerivAt (axialEFGauge k s X) (axialEFGaugeSlope k s X (spaceSlope 3 s YS) u) u ∧
        inversePhase 3 s u*X u+I*(k:ℂ)*axialEFGauge k s X u=0 ∧
        inversePhase 3 s u*T u+s*axialEFGauge k s X u=axialEFVy k s Y DY u ∧
        inversePhase 3 s u*T u/(f 3 u:ℂ)+axialEFGaugeSlope k s X (spaceSlope 3 s YS) u=axialEFUy k Y DY u ∧
        inversePhase 3 s u*AS u=A u)∧
      (∀i j:Fin 4,RadialC2 (fun u=>axialEFMetricMatrix k s Y DY u i j))∧
      (∀i:Fin 4,RadialC2 (fun u=>axialEFMaxwellVector A u i)):=by
  obtain ⟨Y,DY,A,DA,B,src,asrc,E,T,X,G⟩:=ext_actual_axial_sources (n:=n) hk (by norm_num [charge]) S s0 T0 X0 A0
  have cm:(k*n)^2=4*3*k^2:=by rw [mul_pow,charge];ring
  obtain ⟨V,U,C⟩:=ext_axial_ef_c2 (k:=k) (sq_pos_of_ne_zero hk) cm S s0 B
  exact ⟨Y,DY,A,DA,B,src,asrc,E,T,X,G,fun u U=>axialEFGauge_equivalence hk charge B U,
    ext_axial_all_metric_c2 V U,ext_axial_all_maxwell_c2 C⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
