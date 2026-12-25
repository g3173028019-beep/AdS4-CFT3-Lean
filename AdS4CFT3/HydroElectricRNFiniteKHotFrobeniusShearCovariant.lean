import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhysicalThird
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusShearMixedMode
import AdS4CFT3.HydroElectricRNFiniteKHotAxialCovariantRows
/-!
# Original physical EF transverse metric/Maxwell mode on the crossing branch
The true master third jet provides C² physical EF metric
and scaled Maxwell perturbation directly, without using
the causal hypothesis of the earlier regularity theorem.
The checked direct covariant odd Einstein and Maxwell rows
then hold on this same actual noncausal radial solution.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotAxial Polar Polar.ComponentCompat ExtremalAxial DyonicBulk

lemma third_regular_radialC2 {a K c:ℝ} {s:ℂ} {Y D Z W:ℝ→ℂ}
    (B:HotAxialThirdRegular a K c s Y D Z W):RadialC2 Y∧RadialC2 D:=by
  have YD:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (D u) u:=by
    intro u U
    obtain ⟨_,A,_,_⟩:=B.base.equation u U
    exact A
  exact ⟨⟨D,Z,B.base.fieldC.mono Ioc_subset_Icc_self,B.base.slopeC.mono Ioc_subset_Icc_self,
    B.secondC.mono Ioc_subset_Icc_self,YD,B.secondD⟩,⟨Z,W,B.base.slopeC.mono Ioc_subset_Icc_self,
    B.secondC.mono Ioc_subset_Icc_self,B.thirdC.mono Ioc_subset_Icc_self,B.secondD,B.thirdD⟩⟩

theorem actual_continued_eigenmode_EF_jets {a K k n:ℝ} {s:ℂ} {Y D Z W:ℝ→ℂ}
    (B:HotAxialThirdRegular a K (rootP a K) s Y D Z W):
    ∃d dd:ℝ→AxialEFComponents,ClosedAxialJets
      (hotAxialPhysicalEF a k n s Y D (shearEigenPhoton a K (k*n) Y)) d dd:=by
  obtain ⟨Y0,D0⟩:=third_regular_radialC2 B
  have A:RadialC2 (shearEigenPhoton a K (k*n) Y):=Y0.const_mul _
  have F:=physical_f_c2 a
  have U:=RadialC2.clock
  have V:RadialC2 (hotAxialVy a k s Y D):=
    (((F.add (U.const_mul s)).mul Y0).sub ((U.mul F).mul D0)).div_const _
  have T:RadialC2 (axialEFUy k Y D):=(Y0.sub (U.mul D0)).div_const _
  obtain ⟨v,vd,CV⟩:=ClosedScalarJet.of_C2 V
  obtain ⟨u,ud,CU⟩:=ClosedScalarJet.of_C2 T
  obtain ⟨b,bd,CB⟩:=ClosedScalarJet.of_C2 (A.const_mul ((n:ℂ)/4))
  refine ⟨fun x=>⟨v x,u x,b x⟩,fun x=>⟨vd x,ud x,bd x⟩,?_⟩
  constructor
  intro i
  fin_cases i
  · exact CV
  · exact CU
  · exact CB

structure ActualContinuedEigenmodeCovariant (a k n:ℝ) (s:ℂ)
    (Y D:ℝ→ℂ) (d dd:ℝ→AxialEFComponents):Prop where
  mixed:MixedEF a (k^2) (k*n) s Y D
    (shearEigenPhoton a (k^2) (k*n) Y) (shearEigenPhoton a (k^2) (k*n) D)
  jets:ClosedAxialJets
    (hotAxialPhysicalEF a k n s Y D (shearEigenPhoton a (k^2) (k*n) Y)) d dd
  einstein:∀u∈Ioo (0:ℝ) 1,∀B:Background,
    B.a=(a:ℂ)→B.x=(u:ℂ)→B.f=(f a u:ℂ)→B.fp=(fp a u:ℂ)→
    ∀i j:Fin 4,axialOddEinstein B s (I*(k:ℂ))
      (hotAxialPhysicalEF a k n s Y D (shearEigenPhoton a (k^2) (k*n) Y) u) (d u) (dd u) i j=0
  maxwell:∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,∃Q:ℂ,
    HasDerivAt (fun v=>axialOddDensity (a:ℂ) (f a v:ℂ) s (I*(k:ℂ))
      (hotAxialPhysicalEF a k n s Y D (shearEigenPhoton a (k^2) (k*n) Y) v) (d v) 1 j) Q u∧
    s*axialOddDensity (a:ℂ) (f a u:ℂ) s (I*(k:ℂ))
      (hotAxialPhysicalEF a k n s Y D (shearEigenPhoton a (k^2) (k*n) Y) u) (d u) 0 j+
      Q+I*(k:ℂ)*axialOddDensity (a:ℂ) (f a u:ℂ) s (I*(k:ℂ))
      (hotAxialPhysicalEF a k n s Y D (shearEigenPhoton a (k^2) (k*n) Y) u) (d u) 2 j=0

theorem actual_continued_eigenmode_covariant {a k n:ℝ} (ha:0<a) (hk:k≠0) (N:n^2=4*a)
    {s:ℂ} {Y D Z W:ℝ→ℂ}
    (B:HotAxialThirdRegular a (k^2) (rootP a (k^2)) s Y D Z W):
    ∃d dd:ℝ→AxialEFComponents,ActualContinuedEigenmodeCovariant a k n s Y D d dd:=by
  have M:(k*n)^2=4*a*k^2:=by rw [mul_pow,N];ring
  have A:=actual_positive_master_mixed_eigenmode ha.le (sq_nonneg k) M B.base
  obtain ⟨d,dd,J⟩:=actual_continued_eigenmode_EF_jets (k:=k) (n:=n) B
  refine ⟨d,dd,A,J,?_,?_⟩
  · intro u U G aE xE fE pE
    exact actual_hot_axial_Einstein ha hk A J U aE xE fE pE
  · intro u U j
    exact actual_hot_axial_Maxwell hk N A J U j

lemma continued_eigenmode_zero_UV {a k n:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (Y0:Y 0=0):
    let t:=hotAxialPhysicalEF a k n s Y D (shearEigenPhoton a (k^2) (k*n) Y)
    (t 0).vy=0∧(t 0).gaugeY=0:=by
  simp [hotAxialPhysicalEF,hotAxialVy,shearEigenPhoton,Y0,f]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
