import AdS4CFT3.D4FluxActualHaarFormGradientAdjoint
import AdS4CFT3.D4FluxActualScalarHarmonicTop

/-! # Exact physical Haar norm of a homogeneous scalar gradient

The genuine projected-derivative Haar adjoint is
−P_i+7x_i. For a true scalar harmonic of degree ℓ,
the ordinary Cartesian derivative has degree ℓ−1.
Use the checked actual adjoint and Euler identity to
obtain the exact integrated ambient derivative norm:
  sum_i || ∂_i f ||²_Haar = ℓ(2ℓ+6) ||f||²_Haar.

The result uses the actual homogeneous scalar polynomial
harmonic condition, genuine unit-sphere restriction,
and previously derived angular Green identity. The
ambient norm includes the radial ℓ² term as well as
the tangential ℓ(ℓ+6) eigenvalue; no boundary integration
or probability normalization is assumed. It supplies
the all-level scalar-to-spinor Dirac gradient angular
norm for real polarizations.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarAmbientGradientEnergy
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT (scalarHarmonic scalarLap scalarLap_apply)
open D4FluxActualScalarHarmonicTop (scalar_harmonic_derivative)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open D4FluxActualHaarFormGradientAdjoint (projectedDerivative scalar_gradient_green)
open D4FluxActualHaarExteriorAdjoint (coord_pair)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRealSphereAngularMeasure (embed)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxChiralRaritaTwoFormRank (Axis)
open MvPolynomial
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

theorem pairing_sub_left (u v w:C(Sphere,ℂ)):pair (u-v) w=pair u w-pair v w:=by
  unfold pair;rw [map_sub,inner_sub_left]
theorem pairing_sub_right (u v w:C(Sphere,ℂ)):pair u (v-w)=pair u v-pair u w:=by
  unfold pair;rw [map_sub,inner_sub_right]
theorem pairing_smul_left (a:ℂ) (u v:C(Sphere,ℂ)):pair (a • u) v=star a*pair u v:=by
  unfold pair;rw [map_smul,inner_smul_left];rfl
theorem pairing_smul_right (a:ℂ) (u v:C(Sphere,ℂ)):pair u (a • v)=a*pair u v:=by
  unfold pair;rw [map_smul,inner_smul_right]
theorem pairing_sum_right {ι:Type*} [Fintype ι] (u:C(Sphere,ℂ)) (v:ι→C(Sphere,ℂ)):
    pair u (∑i,v i)=∑i,pair u (v i):=by
  unfold pair;rw [map_sum,inner_sum]
theorem pairing_zero_right (u:C(Sphere,ℂ)):pair u 0=0:=by unfold pair;rw [map_zero,inner_zero_right]

theorem projected_eq {n:ℕ} {f:P} (hf:scalarHarmonic n f) (i:Axis):
    projectedDerivative i f=pderiv i f-(n:ℂ) • (X i*f):=by
  unfold projectedDerivative
  rw [hf.1,mul_smul_comm]

theorem one_gradient_energy {n:ℕ} {f:P} (hf:scalarHarmonic (n+1) f) (i:Axis):
    pair (evalPoly (pderiv i f)) (evalPoly (pderiv i f))=
      -pair (evalPoly f) (evalPoly (pderiv i (pderiv i f)))+
      (2*(n:ℂ)+8)*pair (evalPoly f) (evalPoly (X i*pderiv i f)):=by
  have hd:scalarHarmonic n (pderiv i f):=by
    have E:=scalar_harmonic_derivative hf (by omega:0<n+1) i
    simpa only [Nat.add_sub_cancel] using E
  have E:=scalar_gradient_green i f (pderiv i f)
  rw [projected_eq hf i,projected_eq hd i] at E
  simp only [map_sub,map_smul,pairing_sub_left,pairing_sub_right,pairing_smul_left,
    pairing_smul_right,Nat.cast_add,Nat.cast_one] at E
  rw [coord_pair] at E
  have H:star ((n:ℂ)+1)=(n:ℂ)+1:=by simp
  rw [H] at E
  linear_combination E

theorem exact_gradient_energy {n:ℕ} {f:P} (hf:scalarHarmonic (n+1) f):
    (∑i:Axis,pair (evalPoly (pderiv i f)) (evalPoly (pderiv i f)))=
      ((n:ℂ)+1)*(2*(n:ℂ)+8)*pair (evalPoly f) (evalPoly f):=by
  simp only [one_gradient_energy hf,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [←Finset.mul_sum,←pairing_sum_right,←pairing_sum_right,←map_sum,←map_sum,
    ←scalarLap_apply,hf.2,map_zero,pairing_zero_right,neg_zero,zero_add]
  change (2*(n:ℂ)+8)*pair (evalPoly f) (evalPoly (scalarEuler f))=_
  rw [hf.1,map_smul,pairing_smul_right,Nat.cast_add,Nat.cast_one]
  ring

theorem all_levels {n:ℕ} {f:P} (hf:scalarHarmonic n f) (hn:0<n):
    (∑i:Axis,pair (evalPoly (pderiv i f)) (evalPoly (pderiv i f)))=
      (n:ℂ)*(2*(n:ℂ)+6)*pair (evalPoly f) (evalPoly f):=by
  obtain ⟨p,rfl⟩:∃p:ℕ,n=p+1:=⟨n-1,by omega⟩
  rw [exact_gradient_energy hf,Nat.cast_add,Nat.cast_one]
  ring

end D4FluxActualHaarAmbientGradientEnergy
#print axioms AdS4CFT3.D4FluxActualHaarAmbientGradientEnergy.all_levels
