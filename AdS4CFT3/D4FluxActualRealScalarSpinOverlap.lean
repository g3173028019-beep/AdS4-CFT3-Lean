import AdS4CFT3.D4FluxActualRealScalarSpinGradientNorm

/-! # All-degree real scalar–spinor mixed angular overlap

For a real scalar harmonic f on the actual sphere, the
Haar matrix
  A_ij = ⟨f, x_i ∂_j f⟩
is symmetric. Prove this by integrating the real
orbital derivative of f², using the true skew rotational
Green identity. Its trace is the homogeneous Euler
degree times the scalar norm.

The actual scalar-polarized spinor overlap with its
normal Dirac gradient has the contraction of this
symmetric matrix against the true two-Clifford Fock
bilinear. The antisymmetric Clifford terms vanish
exactly, leaving ℓ times the scalar-polarized norm.
After the exact Fischer normalization 1/(2ℓ+6),
this determines the mixed overlap, independently of
an asserted orthogonal harmonic expansion.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualRealScalarSpinOverlap
open D4FluxActualRealScalarSpinGradientNorm
open D4FluxActualHaarAmbientGradientEnergy (pairing_sub_right pairing_smul_left pairing_smul_right pairing_sum_right)
open D4FluxActualHaarFormGradientAdjoint (orbital_skew)
open D4FluxActualFockRealCliffordCombination (opposite_mixed spin_smul_right)
open D4FluxActualRaritaProjectionHermitian (spinPair spin_zero_right)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxRealSphereRotationalGreen (pair integral_pair generator)
open D4FluxRealSpherePolynomialDensity (coord evalPoly)
open D4FluxRealSphereAngularMeasure (angular)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxEightCliffordChiralRealization (Ket S G gamma)
open D4FluxChiralRaritaTwoFormRank (Axis)
open MvPolynomial MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

def realScalar (f:P):Prop:=∀n,star (evalPoly f n)=evalPoly f n

theorem pair_add_right (u v w:C(D4FluxRaritaHomogeneousSphereRestriction.Sphere,ℂ)):
    pair u (v+w)=pair u v+pair u w:=by
  unfold pair;rw [map_add,inner_add_right]
theorem pair_zero_left (u:C(D4FluxRaritaHomogeneousSphereRestriction.Sphere,ℂ)):
    pair 0 u=0:=by unfold pair;rw [map_zero,inner_zero_left]

theorem real_pair (f g:P) (h:realScalar f):
    pair (evalPoly f) (evalPoly g)=pair (evalPoly 1) (evalPoly (f*g)):=by
  rw [integral_pair,integral_pair]
  apply integral_congr_ae
  filter_upwards [] with n
  rw [map_mul,map_one,ContinuousMap.mul_apply]
  change evalPoly g n*star (evalPoly f n)=(evalPoly f n*evalPoly g n)*star (1:ℂ)
  rw [h n,star_one,mul_one,mul_comm]

theorem generator_square (i j:Axis) (f:P):
    generator i j (f*f)=f*generator i j f+f*generator i j f:=by
  simp [generator,pderiv_mul]
  ring

theorem integral_generator_zero (i j:Axis) (g:P):
    pair (evalPoly 1) (evalPoly (generator i j g))=0:=by
  have E:=orbital_skew i j (1:P) g
  have H:generator i j (1:P)=0:=by simp [generator]
  rw [H,map_zero,pair_zero_left] at E
  exact neg_eq_zero.mp E.symm

theorem real_orbital_zero (i j:Axis) (f:P) (h:realScalar f):
    pair (evalPoly f) (evalPoly (generator i j f))=0:=by
  rw [real_pair f _ h]
  have E:=integral_generator_zero i j (f*f)
  rw [generator_square,map_add,pair_add_right] at E
  have Q:(2:ℂ)*pair (evalPoly 1) (evalPoly (f*generator i j f))=0:=by linear_combination E
  exact (mul_eq_zero.mp Q).resolve_left (by norm_num)

def moment (f:P) (i j:Axis):ℂ:=pair (evalPoly f) (evalPoly (X i*pderiv j f))
theorem moment_symmetric (f:P) (h:realScalar f) (i j:Axis):moment f i j=moment f j i:=by
  have E:=real_orbital_zero i j f h
  rw [generator,map_sub,pairing_sub_right,sub_eq_zero] at E
  exact E

theorem moment_trace {n:ℕ} {f:P} (hf:scalarHarmonic n f):
    (∑i:Axis,moment f i i)=(n:ℂ)*pair (evalPoly f) (evalPoly f):=by
  unfold moment
  rw [←pairing_sum_right,←map_sum]
  change pair (evalPoly f) (evalPoly (scalarEuler f))=_
  rw [hf.1,map_smul,pairing_smul_right]

def cliffPair (c:Bool) (η:S) (i j:Axis):ℂ:=
  spinPair η ((gamma (!c)).m i ((gamma (!c)).p j η))
theorem spin_add_right (u v w:S):spinPair u (v+w)=spinPair u v+spinPair u w:=by
  simp only [spinPair,Pi.add_apply,inner_add_right,Finset.sum_add_distrib]
theorem cliff_sym (c:Bool) (η:S) (i j:Axis):
    cliffPair c η i j+cliffPair c η j i=if i=j then 2*spinPair η η else 0:=by
  unfold cliffPair
  rw [←spin_add_right,opposite_mixed]
  split_ifs <;>simp [spin_smul_right,spin_zero_right]

theorem normal_gradient_expanded (c:Bool) (η:S) (f:P) (s:Ket):
    normalLift c (gradient c η f) s=
      ∑i:Axis,∑j:Axis,((gamma (!c)).m i ((gamma (!c)).p j η) s) • evalPoly (X i*pderiv j f):=by
  ext x
  simp only [normalLift,D4FluxActualRealScalarSpinGradientNorm.gradient,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.mul_apply,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have H:evalPoly (X i)=coord i:=by simp [evalPoly]
  rw [H]
  simp [gamma,G]
  ring

theorem mixed_matrix (c:Bool) (η:S) (f:P):
    fieldPair (constantPolarized η f) (normalLift c (gradient c η f))=
      ∑i:Axis,∑j:Axis,moment f i j*cliffPair c η i j:=by
  unfold fieldPair constantPolarized moment cliffPair spinPair
  simp only [normal_gradient_expanded,pairing_smul_left,pairing_sum_right,pairing_smul_right,Finset.mul_sum]
  calc
    _=∑i:Axis,∑s:Ket,∑j:Axis,
        ((gamma (!c)).m i ((gamma (!c)).p j η) s)*(star (η s)*
          pair (evalPoly f) (evalPoly (X i*pderiv j f))) :=Finset.sum_comm
    _=∑i:Axis,∑j:Axis,∑s:Ket,
        ((gamma (!c)).m i ((gamma (!c)).p j η) s)*(star (η s)*
          pair (evalPoly f) (evalPoly (X i*pderiv j f))) :=by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _=_:=by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro s _
      change ((gamma (!c)).m i ((gamma (!c)).p j η) s)*(star (η s)*_)=
        _*(((gamma (!c)).m i ((gamma (!c)).p j η) s)*star (η s))
      ring

theorem symmetric_cliff_sum (c:Bool) (η:S) (f:P) (h:realScalar f):
    (∑i:Axis,∑j:Axis,moment f i j*cliffPair c η i j)=
      (∑i:Axis,moment f i i)*spinPair η η:=by
  let L:=∑i:Axis,∑j:Axis,moment f i j*cliffPair c η i j
  have E:L=∑i:Axis,∑j:Axis,moment f i j*cliffPair c η j i:=by
    unfold L
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [moment_symmetric f h]
  have F:L+L=2*((∑i:Axis,moment f i i)*spinPair η η):=by
    conv_lhs=>rhs;rw [E]
    unfold L
    simp only [←Finset.sum_add_distrib,←mul_add,cliff_sym,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp;ring
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  linear_combination F/2

theorem actual_mixed_overlap {n:ℕ} {f:P} (hf:scalarHarmonic n f) (h:realScalar f)
    (c:Bool) (η:S):
    fieldPair (constantPolarized η f) (normalLift c (gradient c η f))=
      (n:ℂ)*fieldPair (constantPolarized η f) (constantPolarized η f):=by
  rw [mixed_matrix,symmetric_cliff_sum c η f h,moment_trace hf,scalar_pair_fact]
  ring

end D4FluxActualRealScalarSpinOverlap
#print axioms AdS4CFT3.D4FluxActualRealScalarSpinOverlap.actual_mixed_overlap
