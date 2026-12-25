import AdS4CFT3.DiskQESAngularActualMixedContinuity
import AdS4CFT3.DiskQESDipoleGeneratedWeights

/-!
# Actual mixed generated source endpoint contracts for every output mode

For incoming ordinary integer modes at least two, the true
mixed cubic profiles are continuous inside and vanish at the
physical rim. Their actual common axial exterior controls each
output channel. The normalized ordinary or exceptional dipole
Green kernel receives precisely its own EndpointWeightedSource
or EndpointDipoleSource proof; the zero mode receives an actual
continuous extension on the closed radial chart without altering
any interior source value.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem actual_mixed_max_endpoint {n m k : ℝ} (N : 1<n) (M : 1<m) (K : 1<k)
    {j l h : ℝ→ℝ} (J : InteriorSource j) (L : InteriorSource l) (H : InteriorSource h):
    EndpointWeightedSource (n+m+k) (actualMixedMax n m k j l h) := by
  have P:1<n+m+k:=by linarith only [N,M,K]
  have A:=(actual_mixed_generated_continuity N M K J L H).1
  have B:=(actual_mixed_generated_rim_zero N M K J L H).1
  obtain ⟨C,D⟩:=generated_weight_rim_zero P B
  obtain ⟨E,F⟩:=actual_mixed_max_axis_limits n m k P J L H
  exact ⟨A,C,D,E,F⟩

theorem lower_mixed_endpoint_ordinary {N q : ℝ} {f : ℝ→ℝ}
    (S : LowerMixedAxisProfile N f) (C : ContinuousOn f (Ioo 0 1))
    (R : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0)) (Q : 1<q) (G : q+4≤N):
    EndpointWeightedSource q f := by
  obtain ⟨A,B⟩:=generated_weight_rim_zero Q R
  obtain ⟨D,E⟩:=actual_mixed_lower_ordinary_axis S Q G
  exact ⟨C,A,B,D,E⟩

theorem lower_mixed_endpoint_dipole {N : ℝ} {f : ℝ→ℝ}
    (S : LowerMixedAxisProfile N f) (C : ContinuousOn f (Ioo 0 1))
    (R : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0)) (G : 5≤N):
    Dipole.EndpointDipoleSource f := by
  have A:ContinuousAt Dipole.rimMode 0:=(Dipole.rim_deriv (show (0:ℝ)∈Ico 0 1 by norm_num)).continuousAt
  have D:=A.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  obtain ⟨E,F⟩:=actual_mixed_lower_dipole_axis S G
  exact ⟨C,by simpa using D.mul R,by simpa using Dipole.dipole_axis_mode_rim_one.mul R,E,F⟩

theorem lower_mixed_endpoint_radial {N : ℝ} {f : ℝ→ℝ}
    (S : LowerMixedAxisProfile N f) (C : ContinuousOn f (Ioo 0 1))
    (R : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0)) (G : 4<N):
    ∃g:ℝ→ℝ,Continuous g ∧ ∀t∈Ioo (0:ℝ) 1,g t=f t := by
  let F:=Function.update (Function.update f 0 0) 1 0
  let clamp:=fun t:ℝ=>max 0 (min 1 t)
  have A:ContinuousOn F (Icc 0 1):=finite_endpoint_continuous_extension C R (actual_mixed_lower_zero_axis S G)
  have B:Continuous clamp:=by unfold clamp;fun_prop
  have D:∀t,clamp t∈Icc (0:ℝ) 1:=fun t=>⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨F∘clamp,A.comp_continuous B D,?_⟩
  intro t T
  unfold clamp F
  simp only [Function.comp_apply,min_eq_right T.2.le,max_eq_right T.1.le,
    Function.update_of_ne T.2.ne,Function.update_of_ne T.1.ne']

structure MixedOutputEndpoint (q : ℝ) (f : ℝ→ℝ) : Prop where
  ordinary : 1<q → EndpointWeightedSource q f
  dipole : q=1 → Dipole.EndpointDipoleSource f
  radial : q=0 → ∃g:ℝ→ℝ,Continuous g ∧ ∀t∈Ioo (0:ℝ) 1,g t=f t

theorem lower_mixed_endpoint_dispatch {N q : ℝ} {f : ℝ→ℝ}
    (S : LowerMixedAxisProfile N f) (C : ContinuousOn f (Ioo 0 1))
    (R : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0)) (G : q+4≤N) (N6 : 6≤N):
    MixedOutputEndpoint q f := by
  constructor
  · intro Q;exact lower_mixed_endpoint_ordinary S C R Q G
  · intro Q;exact lower_mixed_endpoint_dipole S C R (by linarith only [N6])
  · intro Q;exact lower_mixed_endpoint_radial S C R (by linarith only [N6])

theorem actual_mixed_lower_endpoints {n m k : ℝ} (N : 2≤n) (M : 2≤m) (K : 2≤k)
    {j l h : ℝ→ℝ} (J : InteriorSource j) (L : InteriorSource l) (H : InteriorSource h):
    MixedOutputEndpoint |n+m-k| (actualMixedMinus n m k j l h) ∧
      MixedOutputEndpoint |n-m+k| (actualMixedAltPlus n m k j l h) ∧
      MixedOutputEndpoint |n-m-k| (actualMixedAltMinus n m k j l h) := by
  have N1:1<n:=by linarith only [N]
  have M1:1<m:=by linarith only [M]
  have K1:1<k:=by linarith only [K]
  have N6:6≤n+m+k:=by linarith only [N,M,K]
  obtain ⟨A,B,D⟩:=actual_mixed_lower_profiles J L H n m k
  obtain ⟨_,C1,C2,C3⟩:=actual_mixed_generated_continuity N1 M1 K1 J L H
  obtain ⟨_,R1,R2,R3⟩:=actual_mixed_generated_rim_zero N1 M1 K1 J L H
  obtain ⟨G1,G2,G3⟩:=mixed_lower_frequency_gap N M K
  exact ⟨lower_mixed_endpoint_dispatch A C1 R1 G1 N6,
    lower_mixed_endpoint_dispatch B C2 R2 G2 N6,lower_mixed_endpoint_dispatch D C3 R3 G3 N6⟩

#print axioms actual_mixed_max_endpoint
#print axioms actual_mixed_lower_endpoints
end AdS4CFT3.DiskQES.Angular
