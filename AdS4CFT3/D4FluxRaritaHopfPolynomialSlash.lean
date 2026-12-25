import AdS4CFT3.D4FluxRaritaHopfPolynomialCharge

/-! # The dual Hopf slash is the original Cartesian position-Clifford

The inverse coordinate matrix is genuinely two-sided. Its row indexed
by a null axis is half the transpose column of the opposite null
axis. Consequently the position Clifford operator is exactly
Σ_i z_i γ(u_i*)/2 after the actual coordinate substitution.
Together with the Dirac chain rule this proves charge preservation
for both operators in the physical Fischer decomposition. -/

noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfPolynomialSlash
open D4FluxRaritaActualPolynomialOps (P F actual gp_apply gp x_apply)
open D4FluxRaritaHopfPolynomialCoordinates
open D4FluxRaritaHopfPolynomialDirac
open D4FluxRaritaHopfPolynomialCharge (nullSlash weight_dual)
open D4FluxRaritaHopfBasisTransform
open D4FluxRaritaHopfNullClifford
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxRaritaWeylCliffordAlgebra (slash slash_apply)
open MvPolynomial

theorem row_real:∀(a b:Axis),
    (∑i:Axis,(realEntry a i*realEntry b i+imagEntry a i*imagEntry b i))=
      if a=b then 2 else 0:=by decide
theorem row_imag:∀(a b:Axis),
    (∑i:Axis,(imagEntry a i*realEntry b i-realEntry a i*imagEntry b i))=0:=by decide
theorem row_product (a b i:Axis):
    U a i*V i b=(1/2:ℂ)*(
      ((realEntry a i*realEntry b i+imagEntry a i*imagEntry b i:ℤ):ℂ)+
      ((imagEntry a i*realEntry b i-realEntry a i*imagEntry b i:ℤ):ℂ)*Complex.I):=by
  unfold U V
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring
theorem inverse_right (a b:Axis):(∑i,U a i*V i b)=if a=b then 1 else 0:=by
  simp only [row_product,←Finset.mul_sum]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Int.cast_sum,←Int.cast_sum,row_real,row_imag]
  by_cases h:a=b <;>simp [h]
theorem cart_inverse (a:Axis):substitute (cart a)=X a:=by
  unfold cart
  simp only [map_sum,map_mul,substitute_X,substitute_C,z,Finset.mul_sum]
  simp only [←mul_assoc,←map_mul]
  rw [Finset.sum_comm]
  have H (b:Axis):(∑i:Axis,C (V i a*U b i)*X b)=(if b=a then X a else 0):=by
    rw [←Finset.sum_mul,←map_sum]
    simp_rw [mul_comm (V _ a)]
    rw [inverse_right]
    by_cases h:b=a <;>simp [h]
  simp only [H]
  simp
theorem right_inverse_poly (f:P):substitute (unsubst f)=f:=by
  induction f using MvPolynomial.induction_on with
  | C r=>rw [unsubst_C,substitute_C]
  | add p q hp hq=>simp [map_add,hp,hq]
  | mul_X p i hp=>rw [map_mul,map_mul,hp,unsubst_X,cart_inverse]
theorem substitution_surj:Function.Surjective substitute:=fun f=>⟨unsubst f,right_inverse_poly f⟩
theorem row_dual_real:∀a i:Axis,realEntry a (dual i)=realEntry a i:=by decide
theorem row_dual_imag:∀a i:Axis,imagEntry a (dual i)= -imagEntry a i:=by decide
theorem dual_coordinate (a i:Axis):V i a=(1/2:ℂ)*U a (dual i):=by
  simp only [V,U,row_dual_real,row_dual_imag,Int.cast_neg]
  ring
theorem dual_gamma (i:Axis) (f:F):
    (∑a:Axis,V i a • gp a f)=(1/2:ℂ) • nullGamma (dual i) f:=by
  simp only [dual_coordinate,←smul_smul,←Finset.smul_sum,←null_gamma_sum]

def mulCoord (i:Axis) (f:F):F:=fun c b=>X i*f c b
theorem mulCoord_subst (a:Axis) (f:F):
    actual.X a (liftSubst f)=∑i,V i a • liftSubst (mulCoord i f):=by
  funext c b
  simp only [actual,x_apply,lift_apply,Finset.sum_apply,Pi.smul_apply,
    MvPolynomial.smul_eq_C_mul,mulCoord,map_mul,substitute_X]
  have H:(∑i:Axis,C (V i a)*(z i*substitute (f c b)))=
      (∑i:Axis,C (V i a)*z i)*substitute (f c b):=by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _
    ring
  rw [H,show (∑i:Axis,C (V i a)*z i)=X a by
    simpa only [cart,map_sum,map_mul,substitute_C,substitute_X] using cart_inverse a]
theorem mulCoord_linear (i:Axis) (f:Axis→F):
    mulCoord i (∑a,f a)=∑a,mulCoord i (f a):=by
  funext c b;simp [mulCoord,Finset.sum_apply,Finset.mul_sum]
theorem mulCoord_smul (i:Axis) (r:ℂ) (f:F):
    mulCoord i (r • f)=r • mulCoord i f:=by
  funext c b;simp [mulCoord,MvPolynomial.smul_eq_C_mul];ring

theorem slash_intertwiner (f:F):slash actual (liftSubst f)=liftSubst (nullSlash f):=by
  calc
    _=∑a:Axis,∑i:Axis,V i a • liftSubst (mulCoord i (gp a f)):=by
      rw [slash_apply]
      change (∑i:Axis,actual.X i (gp i (liftSubst f)))=_
      simp only [gp_commute,mulCoord_subst]
    _=∑i:Axis,∑a:Axis,V i a • liftSubst (mulCoord i (gp a f)):=Finset.sum_comm
    _=∑i:Axis,liftSubst (mulCoord i (∑a:Axis,V i a • gp a f)):=by
      simp only [mulCoord_linear,mulCoord_smul,map_smul,map_sum]
    _=∑i:Axis,liftSubst (mulCoord i ((1/2:ℂ) • nullGamma (dual i) f)):=by
      simp only [dual_gamma]
    _=_:=by
      have E:(∑i:Axis,mulCoord i ((1/2:ℂ) • nullGamma (dual i) f))=nullSlash f:=by
        funext c b
        simp only [Finset.sum_apply,mulCoord,Pi.smul_apply,null_apply,MvPolynomial.smul_eq_C_mul,
          nullSlash,div_eq_mul_inv,map_mul]
        apply Finset.sum_congr rfl;intro i _;simp only [map_one,mul_one];ring
      rw [←map_sum,E]
end AdS4CFT3.D4FluxRaritaHopfPolynomialSlash
#print axioms AdS4CFT3.D4FluxRaritaHopfPolynomialSlash.slash_intertwiner
