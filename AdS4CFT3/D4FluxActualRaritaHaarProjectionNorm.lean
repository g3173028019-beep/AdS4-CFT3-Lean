import AdS4CFT3.D4FluxActualRaritaProjectionHermitian
import AdS4CFT3.D4FluxActualHaarCoordinateGram

/-! # Physical Haar L² norm of the lowest projected RS angular field

For a spinor-valued skew coefficient tensor t, its true
degree-one spherical vector-spinor function has ambient
components sum_j t_ij x_j. The fixed output Weyl
components are genuine continuous sphere functions in
the same Haar Hilbert space as the prior weak spectra.
Use the exact coordinate Gram Area/8 and skew expansion
to obtain its precise physical pairing:
  ⟨field(t),field(u)⟩ = (Area/4) ⟨t,u⟩_ordered-pairs.
The factor of two converts the ordered rotation labels
to both antisymmetric ambient vector slots.

Consequently the actual transverse projection is also
orthogonal in the genuine spherical L² field metric.
The already checked 5/7 coefficient norm fraction for
every simple rotation × nonzero constant polarization
becomes exactly the 5/7 physical spherical L² norm
fraction. No probability normalization or guessed
relative normalization of field components is used.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualRaritaHaarProjectionNorm
open D4FluxActualHaarCoordinateGram (area exact_gram)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxRealSpherePolynomialDensity (coord)
open D4FluxRealSphereAngularMeasure (embed)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxChiralRaritaTwoFormRank (Axis Pair expand expand_add expand_smul)
open D4FluxEightCliffordChiralRealization (Ket S)
open D4FluxActualKillingSpinorRaritaProjection (TwoSpin projected rotation_expansion)
open D4FluxActualKillingSpinorRaritaDiagonal (localized expand_localized)
open D4FluxActualRaritaProjectionHermitian (spinPair spinNormSq arrayPair arrayNormSq
  spin_zero_left spin_sub_left spin_sum_left insert_left localized_insert array_self spin_self
  array_sum_left projection_hermitian exact_squared_norm_fraction)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

def linearField (v:Axis→ℂ):C(Sphere,ℂ):=∑i:Axis,v i • coord i

theorem linear_field_pair (v w:Axis→ℂ):
    pair (linearField v) (linearField w)=(area/8)*∑i:Axis,inner ℂ (v i) (w i):=by
  unfold pair linearField
  simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right]
  have H (i j:Axis):inner ℂ (embed (coord i)) (embed (coord j))=
      if i=j then area/8 else 0:=exact_gram i j
  simp only [H]
  have E (j:Axis):
      (∑i:Axis,w j*((starRingEnd ℂ) (v i)*(if i=j then area/8 else 0)))=
        w j*((starRingEnd ℂ) (v j)*(area/8)):=by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  simp only [E,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change w i*((starRingEnd ℂ) (v i)*(area/8))=(area/8)*(w i*star (v i))
  rw [starRingEnd_apply]
  ring

def field (t:TwoSpin) (i:Axis) (s:Ket):C(Sphere,ℂ):=
  linearField (fun j=>expand t i j s)
def fieldPair (t u:TwoSpin):ℂ:=∑i:Axis,∑s:Ket,pair (field t i s) (field u i s)
def expandedPair (t u:TwoSpin):ℂ:=
  ∑i:Axis,∑j:Axis,spinPair (expand t i j) (expand u i j)

theorem field_pair (t u:TwoSpin):fieldPair t u=(area/8)*expandedPair t u:=by
  unfold fieldPair expandedPair field spinPair
  simp only [linear_field_pair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem expand_skew (t:TwoSpin) (i j:Axis):expand t j i= -expand t i j:=by
  rcases lt_trichotomy i j with H|rfl|H
  · simp [expand,H,not_lt_of_ge H.le]
  · simp [expand]
  · simp [expand,H,not_lt_of_ge H.le]

theorem local_expanded_pair (a:Pair) (η:S) (u:TwoSpin):
    expandedPair (localized a η) u=2*spinPair η (u a):=by
  unfold expandedPair
  simp only [expand_localized,spin_sub_left]
  have E (i j:Axis) :
      spinPair (if i=a.1.1∧j=a.1.2 then η else 0) (expand u i j)=
        if i=a.1.1∧j=a.1.2 then spinPair η (expand u i j) else 0:=by split_ifs <;>simp [spin_zero_left]
  simp_rw [E]
  have F (i j:Axis) :
      spinPair (if j=a.1.1∧i=a.1.2 then η else 0) (expand u i j)=
        if j=a.1.1∧i=a.1.2 then spinPair η (expand u i j) else 0:=by split_ifs <;>simp [spin_zero_left]
  simp_rw [F]
  simp only [Finset.sum_sub_distrib]
  have A:
      (∑i:Axis,∑j:Axis,if i=a.1.1∧j=a.1.2 then spinPair η (expand u i j) else 0)=
        spinPair η (expand u a.1.1 a.1.2):=by
    rw [Finset.sum_eq_single a.1.1]
    · simp
    · intro i _ hi;simp [hi]
    · simp
  have B:
      (∑i:Axis,∑j:Axis,if j=a.1.1∧i=a.1.2 then spinPair η (expand u i j) else 0)=
        spinPair η (expand u a.1.2 a.1.1):=by
    rw [Finset.sum_eq_single a.1.2]
    · simp
    · intro i _ hi;simp [hi]
    · simp
  rw [A,B,expand_skew u a.1.1 a.1.2]
  have Q:expand u a.1.1 a.1.2=u a:=by simp [expand,a.2]
  rw [Q]
  simp only [spinPair,Pi.neg_apply,inner_neg_right,Finset.sum_neg_distrib,sub_neg_eq_add]
  ring

def expandMap (i j:Axis):TwoSpin→ₗ[ℂ]S where
  toFun t:=expand t i j
  map_add' t u:=expand_add t u i j
  map_smul' c t:=expand_smul c t i j

theorem expanded_sum_left {J:Type*} [Fintype J] (v:J→TwoSpin) (u:TwoSpin):
    expandedPair (∑a,v a) u=∑a,expandedPair (v a) u:=by
  unfold expandedPair
  have E (i j:Axis):expand (∑a,v a) i j=∑a,expand (v a) i j:=map_sum (expandMap i j) v Finset.univ
  simp only [E,spin_sum_left]
  calc
    _=∑i:Axis,∑a:J,∑j:Axis,spinPair (expand (v a) i j) (expand u i j):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _=_:=Finset.sum_comm

theorem expanded_pair_exact (t u:TwoSpin):expandedPair t u=2*arrayPair t u:=by
  have E:(∑a:Pair,localized a (t a))=t:=rotation_expansion t
  calc
    _=∑a:Pair,expandedPair (localized a (t a)) u:=by rw [←expanded_sum_left,E]
    _=∑a:Pair,2*spinPair (t a) (u a):=by
      apply Finset.sum_congr rfl
      intro a _
      exact local_expanded_pair a (t a) u
    _=_:=by rw [←Finset.mul_sum];rfl

theorem exact_field_pair (t u:TwoSpin):fieldPair t u=(area/4)*arrayPair t u:=by
  rw [field_pair,expanded_pair_exact]
  ring

theorem physical_projection_hermitian (c:Bool) (t u:TwoSpin):
    fieldPair (projected c t) u=fieldPair t (projected c u):=by
  rw [exact_field_pair,exact_field_pair,projection_hermitian]

theorem physical_squared_norm_fraction (c:Bool) (a:Pair) (η:S):
    fieldPair (projected c (localized a η)) (projected c (localized a η))=
      (5/7:ℂ)*fieldPair (localized a η) (localized a η):=by
  have E:=exact_squared_norm_fraction c a η
  have F:arrayPair (localized a η) (localized a η)=spinPair η η:=by
    rw [localized_insert,insert_left]
    simp [D4FluxActualRaritaProjectionHermitian.insert]
  rw [exact_field_pair,exact_field_pair,array_self,E,F,spin_self]
  push_cast
  ring

end D4FluxActualRaritaHaarProjectionNorm
#print axioms AdS4CFT3.D4FluxActualRaritaHaarProjectionNorm.exact_field_pair
#print axioms AdS4CFT3.D4FluxActualRaritaHaarProjectionNorm.physical_squared_norm_fraction
