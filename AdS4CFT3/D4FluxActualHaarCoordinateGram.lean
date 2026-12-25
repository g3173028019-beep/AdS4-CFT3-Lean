import AdS4CFT3.D4FluxRealSphereRotationalGreen

/-! # Actual Haar coordinate Gram matrix on the round S⁷

Compute the real ambient coordinate second moments directly
in the genuine angular measure already used by the global
spherical weak spectra. A quarter-turn equates the
diagonal entries, a half-turn in a plane complementary
to a second axis annihilates every unequal-coordinate
pair, and the exact unit-normal identity gives the trace.

Thus ⟨x_i,x_j⟩_Haar=δ_ij Area/8 for the actual angular
measure (not silently assumed probability normalized).
This is the actual linear mode physical norm needed to
transport finite Fock rotation-spinor projector norms to
spherical transverse vector-spinor L² fields.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarCoordinateGram
open D4FluxRealSphereRotationalGreen (pair pull moved moved_value rotation_pair integral_pair)
open D4FluxRealSpherePolynomialDensity (coord)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRealSphereAngularMeasure (angular embed)
open D4FluxChiralRaritaTwoFormRank (Axis)
open MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def area:ℂ:=pair (1:C(Sphere,ℂ)) 1

theorem pull_coordinate (i j a:Axis) (t:ℝ):pull i j t (coord a)=moved i j t a:=by
  ext n
  exact (moved_value i j a t n).symm

theorem pair_neg_left (f g:C(Sphere,ℂ)):pair (-f) g= -pair f g:=by
  unfold pair
  rw [map_neg,inner_neg_left]
theorem pair_neg_right (f g:C(Sphere,ℂ)):pair f (-g)= -pair f g:=by
  unfold pair
  rw [map_neg,inner_neg_right]

theorem quarter_left (i j:Axis) (h:i≠j):
    pull i j (Real.pi/2) (coord i)= -coord j:=by
  rw [pull_coordinate]
  simp [moved,h,Real.cos_pi_div_two,Real.sin_pi_div_two]
theorem half_left (i j:Axis) (h:i≠j):
    pull i j Real.pi (coord i)= -coord i:=by
  rw [pull_coordinate]
  simp [moved,h,Real.cos_pi,Real.sin_pi]
theorem fixed_other (i j a:Axis) (t:ℝ) (hi:a≠i) (hj:a≠j):
    pull i j t (coord a)=coord a:=by
  rw [pull_coordinate]
  simp [moved,hi,hj]

theorem coordinate_diag_equal (i j:Axis):pair (coord i) (coord i)=pair (coord j) (coord j):=by
  by_cases h:i=j
  · subst j;rfl
  · have E:=rotation_pair i j (coord i) (coord i) (Real.pi/2)
    rw [quarter_left i j h,pair_neg_left,pair_neg_right,neg_neg] at E
    exact E.symm

theorem extra_axis:∀i j:Axis,∃k:Axis,k≠i∧k≠j:=by decide
theorem coordinate_cross {i j:Axis} (h:i≠j):pair (coord i) (coord j)=0:=by
  obtain ⟨k,ki,kj⟩:=extra_axis i j
  have E:=rotation_pair i k (coord i) (coord j) Real.pi
  rw [half_left i k (Ne.symm ki),fixed_other i k j Real.pi (Ne.symm h) (Ne.symm kj),pair_neg_left] at E
  have Q:(2:ℂ)*pair (coord i) (coord j)=0:=by linear_combination -E
  exact (mul_eq_zero.mp Q).resolve_left (by norm_num)

theorem coordinate_point_trace (n:Sphere):
    (∑i:Axis,inner ℂ (coord i n) (coord i n))=inner ℂ ((1:C(Sphere,ℂ)) n) ((1:C(Sphere,ℂ)) n):=by
  have H:(∑i:Axis,n.1 i^2)=1:=n.2
  have E (i:Axis):inner ℂ (coord i n) (coord i n)=(((n.1 i)^2:ℝ):ℂ):=by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖((n.1 i:ℝ):ℂ)‖:ℝ):ℂ)^2=_
    rw [←Complex.ofReal_pow]
    congr 1
    simp
  rw [show inner ℂ ((1:C(Sphere,ℂ)) n) ((1:C(Sphere,ℂ)) n)=1 by simp]
  simp only [E]
  exact_mod_cast H

theorem coordinate_trace:(∑i:Axis,pair (coord i) (coord i))=area:=by
  unfold area
  simp_rw [integral_pair]
  rw [←integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [] with n
    exact coordinate_point_trace n
  · intro i _
    apply Continuous.integrable_of_hasCompactSupport
    · exact (coord i).continuous.inner (coord i).continuous
    · exact HasCompactSupport.of_compactSpace _

theorem coordinate_diagonal (i:Axis):pair (coord i) (coord i)=area/8:=by
  have E:=coordinate_trace
  simp_rw [fun j=>coordinate_diag_equal j i] at E
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin] at E
  norm_num [nsmul_eq_mul] at E
  linear_combination E/8

theorem exact_gram (i j:Axis):pair (coord i) (coord j)=if i=j then area/8 else 0:=by
  by_cases H:i=j
  · subst j;simp [coordinate_diagonal]
  · rw [if_neg H,coordinate_cross H]
end D4FluxActualHaarCoordinateGram
#print axioms AdS4CFT3.D4FluxActualHaarCoordinateGram.exact_gram
