import AdS4CFT3.DiskQESAngularActualMixedAxis

/-!
# All actual mixed lower channel axis weights, ordinary and exceptional

An actual lower source of three genuine leading Green responses
has a continuous rational axis factor multiplying B_T/gap².
For incoming modes ≥2 the signed lower frequency q=|...| obeys
T−q≥4. The actual output is controlled by its correct Green
basis: ordinary q>1 weighted branches, exceptional q=1 dipole
weighted branches, or genuine continuous q=0 source.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

structure LowerMixedAxisProfile (N : ℝ) (f : ℝ→ℝ) : Prop where
  profile : ∃F : ℝ→ℝ,ContinuousAt F 1 ∧
    f=ᶠ[𝓝[<] (1:ℝ)] (fun t=>F t*B N t/(axisGap t)^2)

theorem actual_mixed_lower_profiles {j l h : ℝ→ℝ} (J : InteriorSource j)
    (L : InteriorSource l) (H : InteriorSource h) (n m k : ℝ):
    LowerMixedAxisProfile (n+m+k) (actualMixedMinus n m k j l h) ∧
      LowerMixedAxisProfile (n+m+k) (actualMixedAltPlus n m k j l h) ∧
      LowerMixedAxisProfile (n+m+k) (actualMixedAltMinus n m k j l h) := by
  let c:=exteriorAmplitude n j
  let d:=exteriorAmplitude m l
  let e:=exteriorAmplitude k h
  let C:=c*d*e*n*m*k/8
  obtain ⟨A,B,D⟩:=mixed_lower_factor_continuity n m k
  refine ⟨⟨⟨fun t=> -C*mixedSumMinusFactor n m k t,D.const_mul (-C),?_⟩⟩,
    ⟨⟨fun t=>C*mixedAltPlusFactor n m k t,A.const_mul C,?_⟩⟩,
    ⟨⟨fun t=>C*mixedAltMinusFactor n m k t,B.const_mul C,?_⟩⟩⟩
  · filter_upwards [actual_mixed_axis_sources n m k J L H] with t E;exact E.2.1
  · filter_upwards [actual_mixed_axis_sources n m k J L H] with t E;exact E.2.2.1
  · filter_upwards [actual_mixed_axis_sources n m k J L H] with t E;exact E.2.2.2

theorem actual_mixed_lower_ordinary_axis {N q : ℝ} {f : ℝ→ℝ}
    (S : LowerMixedAxisProfile N f) (Q : 1<q) (H : q+4≤N):
    (∃L:ℝ,Tendsto (fun t=>anchorMode q t*f t) (𝓝[<] (1:ℝ)) (𝓝 L)) ∧
      (∃L:ℝ,Tendsto (fun t=>U q t*f t) (𝓝[<] (1:ℝ)) (𝓝 L)) := by
  obtain ⟨F,C,E⟩:=S.profile
  obtain ⟨⟨A,X⟩,⟨B,Y⟩⟩:=lower_source_branch_axis_limits Q H C
  refine ⟨⟨A,X.congr' ?_⟩,⟨B,Y.congr' ?_⟩⟩
  · filter_upwards [E] with t T;rw [T]
  · filter_upwards [E] with t T;rw [T]

theorem actual_mixed_lower_zero_axis {N : ℝ} {f : ℝ→ℝ} (S : LowerMixedAxisProfile N f)
    (H : 4<N):Tendsto f (𝓝[<] (1:ℝ)) (𝓝 0) := by
  obtain ⟨F,C,E⟩:=S.profile
  exact (mixed_lower_zero_source_axis H C).congr' E.symm

theorem actual_mixed_lower_dipole_axis {N : ℝ} {f : ℝ→ℝ} (S : LowerMixedAxisProfile N f)
    (H : 5≤N):
    (∃L:ℝ,Tendsto (fun t=>Dipole.rimMode t*f t) (𝓝[<] (1:ℝ)) (𝓝 L)) ∧
      (∃L:ℝ,Tendsto (fun t=>Dipole.axisMode t*f t) (𝓝[<] (1:ℝ)) (𝓝 L)) := by
  obtain ⟨F,C,E⟩:=S.profile
  obtain ⟨⟨A,X⟩,⟨B,Y⟩⟩:=mixed_lower_dipole_axis_limits H C
  refine ⟨⟨A,X.congr' ?_⟩,⟨B,Y.congr' ?_⟩⟩
  · filter_upwards [E] with t T;rw [T]
  · filter_upwards [E] with t T;rw [T]

#print axioms actual_mixed_lower_profiles
#print axioms actual_mixed_lower_ordinary_axis
#print axioms actual_mixed_lower_zero_axis
#print axioms actual_mixed_lower_dipole_axis
end AdS4CFT3.DiskQES.Angular
