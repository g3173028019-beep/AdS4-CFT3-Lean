import AdS4CFT3.DiskQESAngularPositiveLeadingMode
import AdS4CFT3.DiskQESAngularMixedDipoleResonanceOutputs

/-!
# True mixed actual axis exterior including the incoming dipole

All positive leading modes, including the exceptional dipole,
have their actual common regular-axis exterior with true
derivative equal to the ordinary regular homogeneous slope.
Consequently the mixed source exact formulas survive arbitrary
combinations of incoming positive modes, even though the
leading dipole's global Green kernel is different. The three
lower source profiles carry differentiable rational axis factors
and an explicit zero in any possible T−q=2 dipole resonance.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

def positiveMaxSource (n m k : ℕ) (u v z : ℝ→ℝ) :=
  mixedMaxSource n m k u (deriv u) v (deriv v) z (deriv z)
def positiveMinusSource (n m k : ℕ) (u v z : ℝ→ℝ) :=
  mixedMinusSource n m k u (deriv u) v (deriv v) z (deriv z)
def positiveAltPlusSource (n m k : ℕ) (u v z : ℝ→ℝ) :=
  mixedDifferencePlusSource n m k u (deriv u) v (deriv v) z (deriv z)
def positiveAltMinusSource (n m k : ℕ) (u v z : ℝ→ℝ) :=
  mixedDifferenceMinusSource n m k u (deriv u) v (deriv v) z (deriv z)

theorem positive_mixed_actual_axis {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : PositiveLeadingMode n j u) (L : PositiveLeadingMode m l v) (H : PositiveLeadingMode k h z):
    ∃c d e:ℝ,∀ᶠ t in 𝓝[<] (1:ℝ),
      positiveMaxSource n m k u v z t=
        -(c*d*e*(n:ℝ)*m*k/8)*
          (mixedAxisJet n m k t+((n:ℝ)+m+k)*mixedAxisPoly n m t/t^2)*B ((n:ℝ)+m+k) t ∧
      positiveMinusSource n m k u v z t=
        -(c*d*e*(n:ℝ)*m*k/8)*mixedSumMinusFactor n m k t*B ((n:ℝ)+m+k) t/(axisGap t)^2 ∧
      positiveAltPlusSource n m k u v z t=
        (c*d*e*(n:ℝ)*m*k/8)*mixedAltPlusFactor n m k t*B ((n:ℝ)+m+k) t/(axisGap t)^2 ∧
      positiveAltMinusSource n m k u v z t=
        (c*d*e*(n:ℝ)*m*k/8)*mixedAltMinusFactor n m k t*B ((n:ℝ)+m+k) t/(axisGap t)^2 := by
  obtain ⟨c,C⟩:=J.exterior
  obtain ⟨d,D⟩:=L.exterior
  obtain ⟨e,E⟩:=H.exterior
  refine ⟨c,d,e,?_⟩
  have S:∀ᶠ t in 𝓝[<] (1:ℝ),(u t=c*U n t ∧ deriv u t=c*vel n t) ∧
      (v t=d*U m t ∧ deriv v t=d*vel m t) ∧ (z t=e*U k t ∧ deriv z t=e*vel k t):=by
    filter_upwards [C,D,E] with t A B C;exact ⟨A,B,C⟩
  obtain ⟨a,A,F⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp S
  filter_upwards [Ioo_mem_nhdsLT (show max 0 a<1 from max_lt zero_lt_one A)] with t T
  have V:t∈Ioo (0:ℝ) 1:=⟨(le_max_left _ _).trans_lt T.1,T.2⟩
  have W:t∈Ioo a 1:=⟨(le_max_right _ _).trans_lt T.1,T.2⟩
  have R1:deriv (mixedMaxRadial n m k u (deriv u) v (deriv v) z (deriv z)) t=
      deriv (mixedMaxRadial n m k (fun x=>c*U n x) (fun x=>c*vel n x)
       (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x)) t:=by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds W.1 W.2] with x X
    obtain ⟨⟨A,B⟩,⟨C,D⟩,⟨E,G⟩⟩:=F X
    unfold mixedMaxRadial mixedPairSum;rw [A,B,C,D,G]
  have R2:deriv (mixedAltRadial n m k u (deriv u) v (deriv v) z (deriv z)) t=
      deriv (mixedAltRadial n m k (fun x=>c*U n x) (fun x=>c*vel n x)
       (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x)) t:=by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds W.1 W.2] with x X
    obtain ⟨⟨A,B⟩,⟨C,D⟩,⟨E,G⟩⟩:=F X
    unfold mixedAltRadial mixedPairDifference;rw [A,B,C,D,G]
  have Q1:mixedMaxAngular n m k u (deriv u) v (deriv v) z (deriv z) t=
      mixedMaxAngular n m k (fun x=>c*U n x) (fun x=>c*vel n x)
       (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x) t:=by
    obtain ⟨⟨A,B⟩,⟨C,D⟩,⟨E,G⟩⟩:=F W
    unfold mixedMaxAngular mixedPairSum;rw [A,B,C,D,E]
  have Q2:mixedAltAngular n m k u (deriv u) v (deriv v) z (deriv z) t=
      mixedAltAngular n m k (fun x=>c*U n x) (fun x=>c*vel n x)
       (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x) t:=by
    obtain ⟨⟨A,B⟩,⟨C,D⟩,⟨E,G⟩⟩:=F W
    unfold mixedAltAngular mixedPairDifference;rw [A,B,C,D,E]
  refine ⟨?_,?_,?_,?_⟩
  · unfold positiveMaxSource mixedMaxSource
    rw [R1,Q1];exact mixed_max_source_exact n m k c d e V
  · unfold positiveMinusSource mixedMinusSource
    rw [R1,Q1];exact mixed_regular_sum_minus_source n m k c d e V
  · unfold positiveAltPlusSource mixedDifferencePlusSource
    rw [R2,Q2];exact (mixed_regular_difference_sources n m k c d e V).1
  · unfold positiveAltMinusSource mixedDifferenceMinusSource
    rw [R2,Q2];exact (mixed_regular_difference_sources n m k c d e V).2

structure PositiveLowerAxisProfile (N : ℝ) (f : ℝ→ℝ) (resonance : Prop) : Prop where
  profile : ∃F:ℝ→ℝ,DifferentiableAt ℝ F 1 ∧
      f=ᶠ[𝓝[<] (1:ℝ)] (fun t=>F t*B N t/(axisGap t)^2) ∧ (resonance → F 1=0)

theorem positive_mixed_lower_profiles {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : PositiveLeadingMode n j u) (L : PositiveLeadingMode m l v) (H : PositiveLeadingMode k h z):
    PositiveLowerAxisProfile ((n:ℝ)+m+k) (positiveMinusSource n m k u v z) True ∧
      PositiveLowerAxisProfile ((n:ℝ)+m+k) (positiveAltPlusSource n m k u v z) (m=1) ∧
      PositiveLowerAxisProfile ((n:ℝ)+m+k) (positiveAltMinusSource n m k u v z) (n=1) := by
  obtain ⟨c,d,e,A⟩:=positive_mixed_actual_axis J L H
  let C:=c*d*e*(n:ℝ)*m*k/8
  obtain ⟨D,E,F⟩:=mixed_lower_factor_axis_diff n m k
  refine ⟨⟨⟨fun t=> -C*mixedSumMinusFactor n m k t,F.const_mul (-C),?_,?_⟩⟩,
    ⟨⟨fun t=>C*mixedAltPlusFactor n m k t,D.const_mul C,?_,?_⟩⟩,
    ⟨⟨fun t=>C*mixedAltMinusFactor n m k t,E.const_mul C,?_,?_⟩⟩⟩
  · filter_upwards [A] with t X;exact X.2.1
  · intro _;dsimp only [];rw [mixed_sum_minus_factor_axis_zero,mul_zero]
  · filter_upwards [A] with t X;exact X.2.2.1
  · intro X;subst m;dsimp only [];rw [Nat.cast_one,mixed_alt_plus_dipole_axis_zero,mul_zero]
  · filter_upwards [A] with t X;exact X.2.2.2
  · intro X;subst n;dsimp only [];rw [Nat.cast_one,mixed_alt_minus_dipole_axis_zero,mul_zero]

#print axioms positive_mixed_actual_axis
#print axioms positive_mixed_lower_profiles
end AdS4CFT3.DiskQES.Angular
