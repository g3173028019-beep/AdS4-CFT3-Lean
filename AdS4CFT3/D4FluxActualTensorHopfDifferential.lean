import AdS4CFT3.D4FluxActualTensorHopfContractions
import AdS4CFT3.D4FluxActualTensorHarmonicCoordinates

/-! # Tensor differential intertwining and true harmonic stability

The Laplace and Euler constraints use the actual Cartesian
polynomial derivative chain, and the tensor divergence is a
contraction of the two rotated derivative/slot indices. This
proves geometric Hopf invariance on every homogeneous weak
tensor spectral layer after polynomial restriction. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorHopfDifferential
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorHighestHopfCharacter (rotEntry vTurn tensorTurn)
open D4FluxActualTensorHopfCoordinate
open D4FluxActualTensorHopfContractions
open D4FluxActualFormHopfPullback (polyRotate polyRotate_C)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open D4FluxActualAmbientFormEvaluation (scalarEuler_smul)
open MvPolynomial (C X pderiv pderiv_C_mul smul_eq_C_mul)

theorem tensor_div_equiv (t:ℝ) (T:Field) (j:Axis):
    divergence (tensorTurn t T) j=vTurn t (fun a=>divergence T a) j:=by
  simp only [divergence,tensorTurn,vTurn,map_sum,pderiv_C_mul,polynomial_chain,Finset.mul_sum]
  calc
    _=∑i:Axis,∑a:Axis,∑b:Axis,∑c:Axis,
        R t j b*(R t i a*R t i c*polyRotate t (pderiv c (T (a,b)))):=by
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro a _
      apply Finset.sum_congr rfl;intro b _
      apply Finset.sum_congr rfl;intro c _
      simp only [R,map_mul]
      ring
    _=∑b:Axis,∑i:Axis,∑a:Axis,∑c:Axis,
        R t j b*(R t i a*R t i c*polyRotate t (pderiv c (T (a,b)))):=by
      calc
        _=∑i:Axis,∑b:Axis,∑a:Axis,∑c:Axis,
          R t j b*(R t i a*R t i c*polyRotate t (pderiv c (T (a,b)))):=by
          apply Finset.sum_congr rfl;intro i _
          rw [Finset.sum_comm]
        _=_:=by rw [Finset.sum_comm]
    _=∑b:Axis,R t j b*(∑i:Axis,∑a:Axis,∑c:Axis,
        R t i a*R t i c*polyRotate t (pderiv c (T (a,b)))):=by
      simp only [Finset.mul_sum]
    _=_:=by
      apply Finset.sum_congr rfl
      intro b _
      rw [contract_pair t (fun a c=>polyRotate t (pderiv c (T (a,b))))]
      simp only [R,Finset.mul_sum]
theorem scalar_lap_equiv (t:ℝ) (f:P):scalarLap (polyRotate t f)=polyRotate t (scalarLap f):=by
  simp only [scalarLap_apply,map_sum,polynomial_chain,pderiv_C_mul,Finset.mul_sum]
  calc
    _=∑i:Axis,∑a:Axis,∑b:Axis,R t i a*R t i b*polyRotate t (pderiv b (pderiv a f)):=by
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro a _
      apply Finset.sum_congr rfl;intro b _
      simp only [R,mul_assoc]
    _=_:=contract_pair t _
theorem scalar_euler_equiv (t:ℝ) (f:P):scalarEuler (polyRotate t f)=polyRotate t (scalarEuler f):=by
  simp only [scalarEuler,polynomial_chain,map_sum,map_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [rot_polynomial,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem scalar_harmonic_equiv (t:ℝ) {n:ℕ} {f:P} (hf:scalarHarmonic n f):
    scalarHarmonic n (polyRotate t f):=by
  constructor
  · rw [scalar_euler_equiv,hf.1,map_smul]
  · rw [scalar_lap_equiv,hf.2,map_zero]
theorem tensor_harmonic_equiv (t:ℝ) {n:ℕ} {T:Field} (h:tensorHarmonic n T):
    tensorHarmonic n (tensorTurn t T):=by
  intro ij
  unfold tensorTurn
  apply h_sum;intro a _
  apply h_sum;intro b _
  rw [←smul_eq_C_mul]
  exact h_smul _ (scalar_harmonic_equiv t (h (a,b)))
theorem tensor_TT_equiv (t:ℝ) {n:ℕ} {T:Field} (h:tensorTT n T):
    tensorTT n (tensorTurn t T):=by
  refine ⟨tensor_harmonic_equiv t h.1,tensor_sym_equiv t h.2.1,?_,?_⟩
  · rw [tensor_trace_equiv,h.2.2.1,map_zero]
  · intro j
    rw [tensor_normal_equiv]
    simp only [vTurn,h.2.2.2,map_zero,mul_zero,Finset.sum_const_zero]
theorem v_harmonic_equiv (t:ℝ) {n:ℕ} {v:VecField} (h:vH n v):
    vH n (vTurn t v):=by
  intro i
  apply h_sum;intro a _
  rw [←smul_eq_C_mul]
  exact h_smul _ (scalar_harmonic_equiv t (h a))
end D4FluxActualTensorHopfDifferential
#print axioms AdS4CFT3.D4FluxActualTensorHopfDifferential.tensor_TT_equiv
#print axioms AdS4CFT3.D4FluxActualTensorHopfDifferential.tensor_div_equiv
