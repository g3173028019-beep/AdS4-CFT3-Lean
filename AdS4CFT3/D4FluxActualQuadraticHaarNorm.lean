import AdS4CFT3.D4FluxActualQuadraticLinearProjection
import AdS4CFT3.D4FluxActualRaritaHaarModeImage

/-! # True scalar quadrupole norm and angular trilinear normalization

The real Haar coordinates allow moving one coordinate factor
between the two sides of the actual sesquilinear inner
product. The already checked fourth overlap then gives the
genuine scalar quadratic Gram matrix. For symmetric traceless
A,B the exact physical inner product is
  (Area/40) Σ_ij conjugate(A_ij) B_ij.
Thus the actual norm agrees with the finite Frobenius norm
with a derived coefficient, preparing normalized angular
couplings without asserting interacting kinetic/OPE factors.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualQuadraticHaarNorm
open D4FluxActualQuadraticLinearOverlap (Mat quad symmetric tracefree trace tracefree_coupling exact_basis_coupling)
open D4FluxActualQuadraticLinearProjection (pairing_sum_left)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualHaarAmbientGradientEnergy (pairing_smul_left)
open D4FluxRealSphereRotationalGreen (pair integral_pair)
open D4FluxRealSpherePolynomialDensity (coord)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRealSphereAngularMeasure (embed embed_inj)
open D4FluxActualRaritaHaarModeImage (coordinateNormal)
open D4FluxChiralRaritaTwoFormRank (Axis)
open MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

theorem area_nonzero:area≠0:=by
  intro H
  have E:inner ℂ (embed (1:C(Sphere,ℂ))) (embed (1:C(Sphere,ℂ)))=0:=H
  have Z:embed (1:C(Sphere,ℂ))=0:=inner_self_eq_zero.mp E
  have Q: (1:C(Sphere,ℂ))=0:=embed_inj (by rw [Z,map_zero])
  have V:=congrArg (fun f:C(Sphere,ℂ)=>f (coordinateNormal 0)) Q
  norm_num at V

theorem area_real_positive:0<area.re:=by
  have NZ:embed (1:C(Sphere,ℂ))≠0:=by
    intro E
    exact area_nonzero (by unfold area pair;rw [E,inner_zero_left])
  unfold area pair
  rw [inner_self_eq_norm_sq_to_K]
  rw [pow_two,Complex.mul_re]
  change 0 < ‖embed (1:C(Sphere,ℂ))‖ * ‖embed (1:C(Sphere,ℂ))‖ - 0*0
  rw [mul_zero,sub_zero]
  exact mul_pos (norm_pos_iff.mpr NZ) (norm_pos_iff.mpr NZ)

theorem coordinate_factor (i j:Axis) (f:C(Sphere,ℂ)):
    pair (coord i*coord j) f=pair (coord i) (f*coord j):=by
  rw [integral_pair,integral_pair]
  apply integral_congr_ae
  filter_upwards [] with n
  simp only [ContinuousMap.mul_apply]
  change f n*star (coord i n*coord j n)=(f n*coord j n)*star (coord i n)
  have H:star (coord j n)=coord j n:=by simp [coord,complexify]
  rw [star_mul,H]
  ring

def frobenius (A B:Mat):ℂ:=∑i:Axis,∑j:Axis,star (A i j)*B i j

theorem exact_quad_pair (A B:Mat) (hs:symmetric B) (ht:tracefree B):
    pair (quad A) (quad B)=area/40*frobenius A B:=by
  rw [show quad A=∑i:Axis,∑j:Axis,A i j • (coord i*coord j) from rfl]
  simp only [pairing_sum_left,pairing_smul_left,coordinate_factor,tracefree_coupling B hs ht,frobenius,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem frobenius_self (A:Mat):frobenius A A=
    ((∑i:Axis,∑j:Axis,‖A i j‖^2:ℝ):ℂ):=by
  unfold frobenius
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have E:=inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (A i j)
  change A i j*star (A i j)=_ at E
  rw [mul_comm]
  exact E

theorem exact_quad_norm (A:Mat) (hs:symmetric A) (ht:tracefree A):
    pair (quad A) (quad A)=area/40*((∑i:Axis,∑j:Axis,‖A i j‖^2:ℝ):ℂ):=by
  rw [exact_quad_pair A A hs ht,frobenius_self]

end D4FluxActualQuadraticHaarNorm
#print axioms AdS4CFT3.D4FluxActualQuadraticHaarNorm.exact_quad_norm
