import AdS4CFT3.DiskQESAngularPositiveMixedJets

/-!
# Actual source endpoint closure for finite mixtures including incoming dipoles

The generic actual leading-mode jets prove interior continuity
and UV zero limits for all four signed cubic source channels.
Their actual regular axis exterior yields the maximal channel
weighted limits. For lower signed modes, an ordinary frequency
gap ≥4 has the original weighted estimate, while the gap-two
resonance has the newly verified factor-zero cancellation.
Output zero may have a nonzero finite source at the axis; output
dipole uses its actual logarithmic/square-root companion.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem positive_mixed_max_source_eq (n m k : ℕ) (u v z : ℝ→ℝ):
    positiveMaxSource n m k u v z=positiveSignedSource n m (-1) (((n:ℝ)+m+k)*k) u v z := by
  funext t;unfold positiveMaxSource mixedMaxSource positiveSignedSource
  have E:mixedMaxRadial n m k u (deriv u) v (deriv v) z (deriv z)=
      fun x=> -(radialWeight x*deriv z x)*positivePair n m (-1) u v x/8:=by
    funext x;unfold mixedMaxRadial mixedPairSum positivePair;ring
  rw [E];unfold mixedMaxAngular mixedPairSum positivePair;ring

theorem positive_mixed_minus_source_eq (n m k : ℕ) (u v z : ℝ→ℝ):
    positiveMinusSource n m k u v z=positiveSignedSource n m (-1) (-((n:ℝ)+m-k)*k) u v z := by
  funext t;unfold positiveMinusSource mixedMinusSource positiveSignedSource
  have E:mixedMaxRadial n m k u (deriv u) v (deriv v) z (deriv z)=
      fun x=> -(radialWeight x*deriv z x)*positivePair n m (-1) u v x/8:=by
    funext x;unfold mixedMaxRadial mixedPairSum positivePair;ring
  rw [E];unfold mixedMaxAngular mixedPairSum positivePair;ring

theorem positive_mixed_alt_plus_source_eq (n m k : ℕ) (u v z : ℝ→ℝ):
    positiveAltPlusSource n m k u v z=positiveSignedSource n m 1 (((n:ℝ)-m+k)*k) u v z := by
  funext t;unfold positiveAltPlusSource mixedDifferencePlusSource positiveSignedSource
  have E:mixedAltRadial n m k u (deriv u) v (deriv v) z (deriv z)=
      fun x=> -(radialWeight x*deriv z x)*positivePair n m 1 u v x/8:=by
    funext x;unfold mixedAltRadial mixedPairDifference positivePair;ring
  rw [E];unfold mixedAltAngular mixedPairDifference positivePair;ring

theorem positive_mixed_alt_minus_source_eq (n m k : ℕ) (u v z : ℝ→ℝ):
    positiveAltMinusSource n m k u v z=positiveSignedSource n m 1 (-((n:ℝ)-m-k)*k) u v z := by
  funext t;unfold positiveAltMinusSource mixedDifferenceMinusSource positiveSignedSource
  have E:mixedAltRadial n m k u (deriv u) v (deriv v) z (deriv z)=
      fun x=> -(radialWeight x*deriv z x)*positivePair n m 1 u v x/8:=by
    funext x;unfold mixedAltRadial mixedPairDifference positivePair;ring
  rw [E];unfold mixedAltAngular mixedPairDifference positivePair;ring

theorem positive_mixed_all_continuous {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : PositiveLeadingMode n j u) (L : PositiveLeadingMode m l v) (H : PositiveLeadingMode k h z):
    ContinuousOn (positiveMaxSource n m k u v z) (Ioo 0 1) ∧
      ContinuousOn (positiveMinusSource n m k u v z) (Ioo 0 1) ∧
      ContinuousOn (positiveAltPlusSource n m k u v z) (Ioo 0 1) ∧
      ContinuousOn (positiveAltMinusSource n m k u v z) (Ioo 0 1) := by
  rw [positive_mixed_max_source_eq,positive_mixed_minus_source_eq,positive_mixed_alt_plus_source_eq,positive_mixed_alt_minus_source_eq]
  exact ⟨positive_signed_source_continuous J L H _ _,positive_signed_source_continuous J L H _ _,
    positive_signed_source_continuous J L H _ _,positive_signed_source_continuous J L H _ _⟩

theorem positive_mixed_all_rim_zero {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : PositiveLeadingMode n j u) (L : PositiveLeadingMode m l v) (H : PositiveLeadingMode k h z):
    Tendsto (positiveMaxSource n m k u v z) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (positiveMinusSource n m k u v z) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (positiveAltPlusSource n m k u v z) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (positiveAltMinusSource n m k u v z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [positive_mixed_max_source_eq,positive_mixed_minus_source_eq,positive_mixed_alt_plus_source_eq,positive_mixed_alt_minus_source_eq]
  exact ⟨positive_signed_source_rim_zero J L H _ _,positive_signed_source_rim_zero J L H _ _,
    positive_signed_source_rim_zero J L H _ _,positive_signed_source_rim_zero J L H _ _⟩

theorem positive_max_axis_limits {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : PositiveLeadingMode n j u) (L : PositiveLeadingMode m l v) (H : PositiveLeadingMode k h z):
    (∃R:ℝ,Tendsto (fun t=>anchorMode ((n:ℝ)+m+k) t*positiveMaxSource n m k u v z t) (𝓝[<] (1:ℝ)) (𝓝 R)) ∧
      (∃R:ℝ,Tendsto (fun t=>U ((n:ℝ)+m+k) t*positiveMaxSource n m k u v z t) (𝓝[<] (1:ℝ)) (𝓝 R)) := by
  obtain ⟨c,d,e,A⟩:=positive_mixed_actual_axis J L H
  let N:ℝ:=(n:ℝ)+m+k
  have N1:1<N:=by
    have P:1<n+m+k:=by have N0:=J.positive;have M0:=L.positive;have K0:=H.positive;omega
    dsimp [N];exact_mod_cast P
  let f:=fun t:ℝ=> -(c*d*e*(n:ℝ)*m*k/8)*(mixedAxisJet n m k t+N*mixedAxisPoly n m t/t^2)*
      ((1+N*t)*(B N t)^2-(1-N*t))/wr N
  let g:=fun t:ℝ=> -(c*d*e*(n:ℝ)*m*k/8)*(mixedAxisJet n m k t+N*mixedAxisPoly n m t/t^2)*
      (1+N*t)*(B N t)^2
  have B0:=B_axis_continuous (show 0<N by linarith only [N1])
  have F:ContinuousAt f 1:=by unfold f mixedAxisJet mixedAxisPoly;fun_prop (disch:=norm_num)
  have G:ContinuousAt g 1:=by unfold g mixedAxisJet mixedAxisPoly;fun_prop (disch:=norm_num)
  constructor
  · refine ⟨f 1,(F.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).congr' ?_⟩
    filter_upwards [A,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t E T
    rw [E.1];exact (mixed_max_axis_weights n m k c d e N1 T).1.symm
  · refine ⟨g 1,(G.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).congr' ?_⟩
    filter_upwards [A,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t E T
    rw [E.1];exact (mixed_max_axis_weights n m k c d e N1 T).2.symm

theorem positive_max_endpoint {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : PositiveLeadingMode n j u) (L : PositiveLeadingMode m l v) (H : PositiveLeadingMode k h z):
    EndpointWeightedSource ((n:ℝ)+m+k) (positiveMaxSource n m k u v z) := by
  have P:1<(n:ℝ)+m+k:=by
    have Q:1<n+m+k:=by have A:=J.positive;have B:=L.positive;have C:=H.positive;omega
    exact_mod_cast Q
  obtain ⟨A,B⟩:=generated_weight_rim_zero P (positive_mixed_all_rim_zero J L H).1
  obtain ⟨C,D⟩:=positive_max_axis_limits J L H
  exact ⟨(positive_mixed_all_continuous J L H).1,A,B,C,D⟩

theorem positive_lower_axis_ordinary {N q : ℝ} {f : ℝ→ℝ} {R : Prop}
    (S : PositiveLowerAxisProfile N f R) (Q : 1<q)
    (G : q+4≤N ∨ (N=q+2 ∧ R)):
    (∃L:ℝ,Tendsto (fun t=>anchorMode q t*f t) (𝓝[<] (1:ℝ)) (𝓝 L)) ∧
      (∃L:ℝ,Tendsto (fun t=>U q t*f t) (𝓝[<] (1:ℝ)) (𝓝 L)) := by
  obtain ⟨F,D,E,Z⟩:=S.profile
  have H: (∃L:ℝ,Tendsto (fun t=>anchorMode q t*(F t*B N t/(axisGap t)^2)) (𝓝[<] (1:ℝ)) (𝓝 L)) ∧
    (∃L:ℝ,Tendsto (fun t=>U q t*(F t*B N t/(axisGap t)^2)) (𝓝[<] (1:ℝ)) (𝓝 L)):=by
    rcases G with P|⟨M,H⟩
    · exact lower_source_branch_axis_limits Q P D.continuousAt
    · rw [M];exact resonant_lower_ordinary_axis_limits Q D (Z H)
  obtain ⟨⟨A,P⟩,⟨B,Q0⟩⟩:=H
  refine ⟨⟨A,P.congr' ?_⟩,⟨B,Q0.congr' ?_⟩⟩
  · filter_upwards [E] with t T;rw [T]
  · filter_upwards [E] with t T;rw [T]

theorem positive_lower_axis_dipole {N : ℝ} {f : ℝ→ℝ} {R : Prop}
    (S : PositiveLowerAxisProfile N f R) (G : 5≤N ∨ (N=3 ∧ R)):
    (∃L:ℝ,Tendsto (fun t=>Dipole.rimMode t*f t) (𝓝[<] (1:ℝ)) (𝓝 L)) ∧
      (∃L:ℝ,Tendsto (fun t=>Dipole.axisMode t*f t) (𝓝[<] (1:ℝ)) (𝓝 L)) := by
  obtain ⟨F,D,E,Z⟩:=S.profile
  have H:(∃L:ℝ,Tendsto (fun t=>Dipole.rimMode t*(F t*B N t/(axisGap t)^2)) (𝓝[<] (1:ℝ)) (𝓝 L))∧
    (∃L:ℝ,Tendsto (fun t=>Dipole.axisMode t*(F t*B N t/(axisGap t)^2)) (𝓝[<] (1:ℝ)) (𝓝 L)):=by
    rcases G with P|⟨M,H⟩
    · exact mixed_lower_dipole_axis_limits P D.continuousAt
    · rw [M];exact resonant_dipole_axis_limits D (Z H)
  obtain ⟨⟨A,P⟩,⟨B,Q⟩⟩:=H
  refine ⟨⟨A,P.congr' ?_⟩,⟨B,Q.congr' ?_⟩⟩
  · filter_upwards [E] with t T;rw [T]
  · filter_upwards [E] with t T;rw [T]

theorem positive_lower_axis_radial {N : ℝ} {f : ℝ→ℝ} {R : Prop}
    (S : PositiveLowerAxisProfile N f R) (G : 4≤N):
    ∃L:ℝ,Tendsto f (𝓝[<] (1:ℝ)) (𝓝 L) := by
  obtain ⟨F,D,E,Z⟩:=S.profile
  exact ⟨_,(mixed_lower_radial_axis_finite G D.continuousAt).congr' E.symm⟩

theorem positive_lower_endpoint_dispatch {N q : ℝ} {f : ℝ→ℝ} {R : Prop}
    (S : PositiveLowerAxisProfile N f R) (C : ContinuousOn f (Ioo 0 1))
    (UV : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0))
    (G : q+4≤N ∨ (N=q+2 ∧ R)) (G0 : q=0→4≤N):MixedOutputEndpoint q f := by
  constructor
  · intro Q
    obtain ⟨A,B⟩:=generated_weight_rim_zero Q UV
    obtain ⟨D,E⟩:=positive_lower_axis_ordinary S Q G
    exact ⟨C,A,B,D,E⟩
  · intro Q
    have H:5≤N ∨ (N=3∧R):=by simpa [Q,show (1:ℝ)+4=5 by norm_num,show (1:ℝ)+2=3 by norm_num] using G
    obtain ⟨A,B⟩:=positive_lower_axis_dipole S H
    have C0:ContinuousAt Dipole.rimMode 0:=(Dipole.rim_deriv (show (0:ℝ)∈Ico 0 1 by norm_num)).continuousAt
    exact ⟨C,by simpa using C0.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) |>.mul UV,
      by simpa using Dipole.dipole_axis_mode_rim_one.mul UV,A,B⟩
  · intro Q
    obtain ⟨L,H⟩:=positive_lower_axis_radial S (G0 Q)
    let F:=Function.update (Function.update f 0 0) 1 L
    let clamp:=fun t:ℝ=>max 0 (min 1 t)
    have A:ContinuousOn F (Icc 0 1):=finite_endpoint_continuous_extension C UV H
    have B:Continuous clamp:=by unfold clamp;fun_prop
    have D:∀t,clamp t∈Icc (0:ℝ) 1:=fun t=>⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    refine ⟨F∘clamp,A.comp_continuous B D,?_⟩
    intro t T
    unfold clamp F
    simp only [Function.comp_apply,min_eq_right T.2.le,max_eq_right T.1.le,
      Function.update_of_ne T.2.ne,Function.update_of_ne T.1.ne']

#print axioms positive_max_endpoint
#print axioms positive_lower_endpoint_dispatch
end AdS4CFT3.DiskQES.Angular
