import AdS4CFT3.HydroElectricRNFiniteKHotAxialThirdRegular
import AdS4CFT3.HydroElectricRNFiniteKDyonicClosedJetPack
/-! The actual two-root inverse mixing gives nonextremal genuine C² EF shear and photon fields at all closed-causal frequencies, including s=0. -/
noncomputable section
set_option maxHeartbeats 500000
open Set Real Complex Filter
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open Polar Polar.ComponentCompat ExtremalAxial DyonicBulk

lemma hot_mixed_higher_c2 {a K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0<a) (hot:a<3) (K0:0<K) (charge:m^2=4*a*K) (S:0≤s.re)
    (B:MixedEF a K m s Y DY A DA):
    RadialC2 Y∧RadialC2 DY∧RadialC2 A:=by
  have h0:=ha.le
  have m0:m≠0:=by intro e;rw [e] at charge;have hp:=mul_pos (mul_pos (by norm_num:0<(4:ℝ)) ha) K0;linarith
  obtain ⟨rp,rm⟩:=roots h0 K0.le
  let P:=splitField (rootP a K) m Y A
  let DP:=splitField (rootP a K) m DY DA
  let M:=splitField (rootM a K) m Y A
  let DM:=splitField (rootM a K) m DY DA
  let P2:=axialHotSecond a K (rootP a K) s P DP
  let P3:=axialHotThird a K (rootP a K) s P DP
  let M2:=axialHotSecond a K (rootM a K) s M DM
  let M3:=axialHotThird a K (rootM a K) s M DM
  have AP:=actual_axial_hot_third_regular h0 hot S (decouple charge rp B)
  have AM:=actual_axial_hot_third_regular h0 hot S (decouple charge rm B)
  let Y2:=recoverY a K P2 M2
  let Y3:=recoverY a K P3 M3
  let A2:=recoverA a K m P2 M2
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
    apply (((AP.secondD u U).sub (AM.secondD u U)).div_const (delta a K:ℂ)).congr_of_eventuallyEq
    filter_upwards [] with x
    exact (inverse_basis h0 K0.le m0 DY DA x).1.symm
  have Y3D:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y2 (Y3 u) u:=by
    intro u U
    exact ((AP.thirdD u U).sub (AM.thirdD u U)).div_const _
  have A2D:∀u∈Ioo (0:ℝ) 1,HasDerivAt DA (A2 u) u:=by
    intro u U
    apply (((((AM.secondD u U).const_mul (rootP a K:ℂ)).sub
      ((AP.secondD u U).const_mul (rootM a K:ℂ))).div_const ((m*delta a K:ℝ):ℂ))).congr_of_eventuallyEq
    filter_upwards [] with x
    exact (inverse_basis h0 K0.le m0 DY DA x).2.symm
  exact ⟨⟨DY,Y2,B.fieldC.mono Ioc_subset_Icc_self,B.shearC.mono Ioc_subset_Icc_self,
      Y2C.mono Ioc_subset_Icc_self,YD,Y2D⟩,
    ⟨Y2,Y3,B.shearC.mono Ioc_subset_Icc_self,Y2C.mono Ioc_subset_Icc_self,
      Y3C.mono Ioc_subset_Icc_self,Y2D,Y3D⟩,
    ⟨DA,A2,B.photonC.mono Ioc_subset_Icc_self,B.electricC.mono Ioc_subset_Icc_self,
      A2C.mono Ioc_subset_Icc_self,AD,A2D⟩⟩

def hotAxialVy (a k:ℝ) (s:ℂ) (Y DY:ℝ→ℂ) (u:ℝ):ℂ:=
  (((f a u:ℂ)+s*(u:ℂ))*Y u-(u:ℂ)*(f a u:ℂ)*DY u)/(k:ℂ)
def hotAxialPhysicalEF (a k n:ℝ) (s:ℂ) (Y DY A:ℝ→ℂ) (u:ℝ):AxialEFComponents:=
  ⟨hotAxialVy a k s Y DY u,axialEFUy k Y DY u,(n:ℂ)/4*A u⟩

theorem hot_axial_ef_c2 {a K m k:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0<a) (hot:a<3) (K0:0<K) (charge:m^2=4*a*K) (S:0≤s.re)
    (B:MixedEF a K m s Y DY A DA):
    RadialC2 (hotAxialVy a k s Y DY)∧RadialC2 (axialEFUy k Y DY)∧RadialC2 A:=by
  obtain ⟨Y0,Y1,A0⟩:=hot_mixed_higher_c2 ha hot K0 charge S B
  have F:=Polar.physical_f_c2 a
  have U:=RadialC2.clock
  exact ⟨(((F.add (U.const_mul s)).mul Y0).sub ((U.mul F).mul Y1)).div_const _,
    (Y0.sub (U.mul Y1)).div_const _,A0⟩

theorem hot_axial_closed_jet_pack {a k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0<a) (hot:a<3) (hk:k≠0) (charge:n^2=4*a) (S:0≤s.re)
    (B:MixedEF a (k^2) (k*n) s Y DY A DA):
    ∃D DD:ℝ→AxialEFComponents,ClosedAxialJets (hotAxialPhysicalEF a k n s Y DY A) D DD:=by
  have m:(k*n)^2=4*a*k^2:=by rw [mul_pow,charge];ring
  obtain ⟨V,U,A0⟩:=hot_axial_ef_c2 (k:=k) ha hot (sq_pos_of_ne_zero hk) m S B
  obtain ⟨v,vd,CV⟩:=ClosedScalarJet.of_C2 V
  obtain ⟨u,ud,CU⟩:=ClosedScalarJet.of_C2 U
  obtain ⟨b,bd,CB⟩:=ClosedScalarJet.of_C2 (A0.const_mul ((n:ℂ)/4))
  refine ⟨fun x=>⟨v x,u x,b x⟩,fun x=>⟨vd x,ud x,bd x⟩,?_⟩
  constructor
  intro i
  fin_cases i
  · exact CV
  · exact CU
  · exact CB

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
