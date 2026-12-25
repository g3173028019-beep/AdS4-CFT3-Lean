import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusShearCovariant
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusShearQNM
/-!
# Genuine source-free transverse Einstein–Maxwell quasinormal solution
This is the original odd metric and gauge perturbation,
not merely a decoupled master determinant. For every
sufficiently small nonzero momentum at positive nonextremal
charge, the actual normalized damped shear solution has
continuous true C² EF profile and all direct original
Einstein–Maxwell equations in the bulk, without metric
or gauge boundary sources. Nonzero canonical response
rules out a zero perturbation and the retarded master
readout has a simple pole at the same frequency.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro HotAxial Polar Polar.ComponentCompat ExtremalAxial

theorem actual_hot_shear_physical_QNM {a r:ℝ} (ha:0<a) (hot:a<3) (r0:0<r) (rh:r<shearD a)
    {n:ℝ} (N:n^2=4*a):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∃ell∈ball (shearQNMCenter a) r,
      let s:=ell*(K:ℂ)
      s.re<0∧shearContinuedU a K ha.le hot s=0∧
      meromorphicOrderAt (shearContinuedGreen a K ha.le hot) s=(-1)∧
      ∀k:ℝ,k^2=K→∃Y D:ℝ→ℂ,∃d dd:ℝ→AxialEFComponents,
        ActualContinuedEigenmodeCovariant a k n s Y D d dd∧
        Y 1=1∧Y 0=0∧canonical s Y D≠0∧
        (hotAxialPhysicalEF a k n s Y D (shearEigenPhoton a (k^2) (k*n) Y) 0).vy=0∧
        (hotAxialPhysicalEF a k n s Y D (shearEigenPhoton a (k^2) (k*n) Y) 0).gaugeY=0:=by
  filter_upwards [actual_hot_shear_QNM ha.le hot r0 rh,
    shear_physical_disk_eventual ha.le hot (shear_joint_canonical_nonzero_near ha.le hot)
      (shearQNMCenter a) r,self_mem_nhdsWithin] with K E NC K0
  obtain ⟨ell,L,H,P,U,Field,Mer,O,I⟩:=E
  let s:=ell*(K:ℂ)
  let p:=shearPhysicalP a K s
  let Y:=shearJointY a ha.le hot p
  let D:=shearJointD a ha.le hot p
  let Z:=shearJointSecond a ha.le hot p
  let W:=shearJointThird a ha.le hot p
  have B:=actual_shear_joint_regular ha.le hot P
  have A:HotAxialThirdRegular a K (rootP a K) s Y D Z W:=
    actual_shear_joint_third_regular ha.le hot P
  have Y0:Y 0=0:=B.2.2.1.trans U
  have C0:shearContinuedC a K ha.le hot s≠0:=NC ell (ball_subset_closedBall L)
  have C:canonical s Y D≠0:=by
    have E:canonical s Y D=shearContinuedC a K ha.le hot s:=B.2.2.2
    rw [E]
    exact C0
  refine ⟨ell,L,H,U,O,?_⟩
  intro k Kk
  have hk:k≠0:=by intro E;subst k;norm_num at Kk;exact (ne_of_gt (show 0<K from K0)) Kk.symm
  have A':HotAxialThirdRegular a (k^2) (rootP a (k^2)) s Y D Z W:=by simpa only [Kk] using A
  obtain ⟨d,dd,CV⟩:=actual_continued_eigenmode_covariant ha hk N A'
  obtain ⟨V0,G0⟩:=continued_eigenmode_zero_UV (a:=a) (k:=k) (n:=n) (s:=s) (D:=D) Y0
  exact ⟨Y,D,d,dd,CV,B.2.1,Y0,C,V0,G0⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
