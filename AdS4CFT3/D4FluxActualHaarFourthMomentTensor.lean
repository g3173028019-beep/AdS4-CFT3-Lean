import AdS4CFT3.D4FluxActualHaarFourthEvenMoments

/-! # Complete actual rank-four Haar Cartesian moment tensor

A monomial with any coordinate appearing exactly once has
zero integral: rotate that coordinate and an unused
coordinate by π, fixing the other three. There is an unused
axis because the actual ambient dimension is eight. In a
quartic, every pattern not paired into two equal-index pairs
has a singleton index. Combine this true rotational
vanishing with the previously derived actual even moments
to give the full isotropic fourth tensor, with actual area
normalization rather than an assumed invariant tensor ansatz.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarFourthMomentTensor
open D4FluxActualHaarFourthEvenMoments (integralPoly integralPoly_apply eval_X squarePair exact_squarePair)
open D4FluxActualHaarCoordinateGram (area half_left fixed_other pair_neg_right)
open D4FluxRealSphereRotationalGreen (pair pull rotation_pair)
open D4FluxRealSpherePolynomialDensity (coord evalPoly)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxChiralRaritaTwoFormRank (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

def moment4 (i j k l:Axis):ℂ:=integralPoly (X i*X j*X k*X l)

theorem pull_one (a b:Axis) (t:ℝ):pull a b t (1:C(Sphere,ℂ))=1:=by
  ext n
  rfl
theorem pull_mul (a b:Axis) (t:ℝ) (f g:C(Sphere,ℂ)):
    pull a b t (f*g)=pull a b t f*pull a b t g:=by
  ext n
  rfl

theorem unused_axis (i j k l:Axis):∃a:Axis,a≠i∧a≠j∧a≠k∧a≠l:=by
  by_contra N
  have H:∀a:Axis,a∈({i,j,k,l}:Finset Axis):=by
    intro a
    by_contra A
    apply N
    use a
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using A
  have E:({i,j,k,l}:Finset Axis)=Finset.univ:=Finset.eq_univ_of_forall H
  have Q:({i,j,k,l}:Finset Axis).card≤4:=Finset.card_le_four
  rw [E,Finset.card_univ,Fintype.card_fin] at Q
  omega

theorem singleton_zero (i j k l:Axis) (ij:i≠j) (ik:i≠k) (il:i≠l):
    moment4 i j k l=0:=by
  obtain ⟨a,ai,aj,ak,al⟩:=unused_axis i j k l
  have E:=rotation_pair i a (1:C(Sphere,ℂ)) (coord i*coord j*coord k*coord l) Real.pi
  rw [pull_one,pull_mul,pull_mul,pull_mul,half_left i a (Ne.symm ai),
    fixed_other i a j Real.pi (Ne.symm ij) (Ne.symm aj),
    fixed_other i a k Real.pi (Ne.symm ik) (Ne.symm ak),
    fixed_other i a l Real.pi (Ne.symm il) (Ne.symm al)] at E
  simp only [neg_mul,pair_neg_right] at E
  unfold moment4
  rw [integralPoly_apply,map_mul,map_mul,map_mul,eval_X,eval_X,eval_X,eval_X]
  exact (mul_eq_zero.mp (by linear_combination (-E): (2:ℂ)*pair (1:C(Sphere,ℂ)) (coord i*coord j*coord k*coord l)=0)).resolve_left (by norm_num)

theorem swap12 (i j k l:Axis):moment4 i j k l=moment4 j i k l:=by
  unfold moment4;apply congrArg integralPoly;ring
theorem front3 (i j k l:Axis):moment4 i j k l=moment4 k i j l:=by
  unfold moment4;apply congrArg integralPoly;ring
theorem front4 (i j k l:Axis):moment4 i j k l=moment4 l i j k:=by
  unfold moment4;apply congrArg integralPoly;ring
theorem paired12 (i j:Axis):moment4 i i j j=squarePair i j:=by
  unfold moment4 squarePair;apply congrArg integralPoly;ring
theorem paired13 (i j:Axis):moment4 i j i j=squarePair i j:=by
  unfold moment4 squarePair;apply congrArg integralPoly;ring
theorem paired14 (i j:Axis):moment4 i j j i=squarePair i j:=by
  unfold moment4 squarePair;apply congrArg integralPoly;ring

theorem unpaired_singleton (i j k l:Axis)
    (h1:¬(i=j∧k=l)) (h2:¬(i=k∧j=l)) (h3:¬(i=l∧j=k)):
    (i≠j∧i≠k∧i≠l)∨(j≠i∧j≠k∧j≠l)∨
      (k≠i∧k≠j∧k≠l)∨(l≠i∧l≠j∧l≠k):=by
  grind

theorem unpaired_zero (i j k l:Axis)
    (h1:¬(i=j∧k=l)) (h2:¬(i=k∧j=l)) (h3:¬(i=l∧j=k)):
    moment4 i j k l=0:=by
  rcases unpaired_singleton i j k l h1 h2 h3 with H|H|H|H
  · exact singleton_zero i j k l H.1 H.2.1 H.2.2
  · rw [swap12]
    exact singleton_zero j i k l H.1 H.2.1 H.2.2
  · rw [front3]
    exact singleton_zero k i j l H.1 H.2.1 H.2.2
  · rw [front4]
    exact singleton_zero l i j k H.1 H.2.1 H.2.2

def delta (i j:Axis):ℂ:=if i=j then 1 else 0
theorem exact_fourth_tensor (i j k l:Axis):
    moment4 i j k l=area/80*(delta i j*delta k l+delta i k*delta j l+delta i l*delta j k):=by
  by_cases h1:i=j∧k=l
  · obtain ⟨rfl,rfl⟩:=h1
    rw [paired12,exact_squarePair]
    by_cases H:i=k
    · subst k
      simp [delta]
      ring
    · simp [H,Ne.symm H,delta]
  · by_cases h2:i=k∧j=l
    · obtain ⟨rfl,rfl⟩:=h2
      rw [paired13,exact_squarePair]
      have H:i≠j:=fun E=>h1 ⟨E,E⟩
      simp [H,Ne.symm H,delta]
    · by_cases h3:i=l∧j=k
      · obtain ⟨rfl,rfl⟩:=h3
        rw [paired14,exact_squarePair]
        have H:i≠j:=fun E=>h1 ⟨E,E.symm⟩
        simp [H,Ne.symm H,delta]
      · rw [unpaired_zero i j k l h1 h2 h3]
        have Z (a b c d:Axis) (H:¬(a=b∧c=d)):delta a b*delta c d=0:=by
          by_cases Q:a=b
          · have N:c≠d:=fun R=>H ⟨Q,R⟩
            simp [delta,Q,N]
          · simp [delta,Q]
        rw [Z i j k l h1,Z i k j l h2,Z i l j k h3]
        simp

end D4FluxActualHaarFourthMomentTensor
#print axioms AdS4CFT3.D4FluxActualHaarFourthMomentTensor.exact_fourth_tensor
