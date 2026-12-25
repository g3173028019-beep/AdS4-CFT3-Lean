import AdS4CFT3.TwistedABJMActualNaturalAggregateAntiLabels
import AdS4CFT3.TwistedABJMPhysicalRamondLifts

/-! # Exact universal handle chiral sign on the paired natural arc

The literal original universal handle at g=3,n_a=−1 has
(-1)^(N²) times its four-chiral numerator divided by the
Cartan weight squared and the gauge factor squared outside.
For each actual pair with centered log s, its normalized
signed chiral factor is exactly
  Q(s)=4(sinh s−i sin a)(sinh s+i sin b).
The two theta pairs need not be equal. The physical energy
strip gives Q(ir)>0 on the whole imaginary-axis slice,
and Q(-conj s)=conj Q(s). Thus a genuine anti-paired
natural-arc configuration has positive entire chiral
product from the original individual factors, including
their original overall sign and Cartan monomial.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

def actualSplitUniversalChiral(a b:ℝ)(s:ℂ):ℂ:=
  4*(Complex.sinh s-I*(Real.sin a:ℂ))*(Complex.sinh s+I*(Real.sin b:ℂ))

theorem actual_split_universal_chiral_reflect(a b:ℝ)(s:ℂ):
    actualSplitUniversalChiral a b (-conj s)=conj (actualSplitUniversalChiral a b s):=by
  unfold actualSplitUniversalChiral
  rw [Complex.sinh_neg,Complex.sinh_conj]
  simp only [map_mul,map_sub,map_add,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
  ring

theorem actual_split_universal_chiral_nonzero(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s):actualSplitUniversalChiral a b s≠0:=by
  obtain ⟨U,L⟩:=actual_split_natural_factor_nonzero a b P s S
  exact mul_ne_zero (mul_ne_zero (by norm_num) L) U

theorem actual_split_universal_chiral_diagonal(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s)(R:s.re=0):
    ∃p:ℝ,0<p∧actualSplitUniversalChiral a b s=(p:ℂ):=by
  have L:Real.sin (-b)<Real.sin s.im:=Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [P.2.2.2])
    (S.2.le.trans P.2.1) S.1
  have U:Real.sin s.im<Real.sin a:=Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [S.1,P.2.2.2]) P.2.1 S.2
  rw [Real.sin_neg] at L
  refine ⟨4*(Real.sin a-Real.sin s.im)*(Real.sin s.im+Real.sin b),
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr U)) (by linarith),?_⟩
  have E:s=(s.im:ℂ)*I:=by
    apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im,R]
  unfold actualSplitUniversalChiral
  rw [show Complex.sinh s=I*(Real.sin s.im:ℂ) by rw [E,Complex.sinh_mul_I];simp [mul_comm]]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_ofNat]
  calc
    _=4*(I*I)*((Real.sin s.im:ℂ)-(Real.sin a:ℂ))*((Real.sin s.im:ℂ)+(Real.sin b:ℂ)):=by ring
    _=_:=by rw [Complex.I_mul_I];ring

theorem actual_split_normalized_original_chiral(θ:Fin 4→ℝ)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (s x y:ℂ)(nx:x≠0)(ny:y≠0)
    (E:y/x=Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))):
    -fourChirals (actualPhysicalAngleFugacity θ) x y/(x*y)^2=
      actualSplitUniversalChiral (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) s:=by
  let Y:=actualPhysicalAngleFugacity θ
  let r:=y/x
  have Q:r≠0:=div_ne_zero ny nx
  have F:∀a,Y a≠0:=fun _=>Complex.exp_ne_zero _
  have P: -fourChirals Y x y/(x*y)^2= -(Y 0*Y 1)/r^2*
      ((normalizedMatterFactor Y r 0*normalizedMatterFactor Y r 1)*
       (normalizedMatterFactor Y r 2*normalizedMatterFactor Y r 3)):=by
    change -((y-Y 0*x)*(y-Y 1*x)*(x-Y 2*y)*(x-Y 3*y))/(x*y)^2=
      -(Y 0*Y 1)/(y/x)^2*((1-(y/x)/Y 0)*(1-(y/x)/Y 1)*((1-Y 2*(y/x))*(1-Y 3*(y/x))))
    field_simp [nx,ny,F 0,F 1] <;>ring
  have C:Y 0*Y 1= -Complex.exp (2*(I*(actualSplitAngleCenter θ:ℂ))):=by
    unfold Y actualPhysicalAngleFugacity
    rw [←Complex.exp_add]
    have R:I*(θ 0:ℂ)+I*(θ 1:ℂ)=(Real.pi:ℂ)*I+2*(I*(actualSplitAngleCenter θ:ℂ)):=by
      unfold actualSplitAngleCenter;push_cast;ring
    rw [R,Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul]
  have T: -(Y 0*Y 1)/r^2=((Complex.exp s)^2)⁻¹:=by
    rw [C,neg_neg,show r=Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ)) from E,
      Complex.exp_add,mul_pow,pow_two (Complex.exp (I*(actualSplitAngleCenter θ:ℂ))),←Complex.exp_add]
    rw [show I*(actualSplitAngleCenter θ:ℂ)+I*(actualSplitAngleCenter θ:ℂ)=
      2*(I*(actualSplitAngleCenter θ:ℂ)) by ring]
    field_simp [Complex.exp_ne_zero s,Complex.exp_ne_zero (2*(I*(actualSplitAngleCenter θ:ℂ)))]
  have E':r=Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ)):=E
  rw [P,T,E']
  rw [actual_split_physical_lower_product θ Bal s,actual_split_physical_upper_product θ Bal s]
  unfold actualSplitUniversalChiral
  field_simp [Complex.exp_ne_zero s] <;>ring

theorem actual_split_universal_chiral_physical_product(θ:Fin 4→ℝ)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (w:CoeffPoint N):
    (-1:ℂ)^(N*N)*chiralNumerator (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))/
      (cartanWeight (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w)))^2=
      ∏i:Fin N,∏j:Fin N,actualSplitUniversalChiral (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
        (actualSplitShiftedPair θ w i j):=by
  let x:=lowerTuple (actualExpCartanLogPoint w)
  let y:=upperTuple (actualExpCartanLogPoint w)
  have E(i j:Fin N):y j/x i=Complex.exp (actualSplitShiftedPair θ w i j+I*(actualSplitAngleCenter θ:ℂ)):=by
    change Complex.exp (w (.inr j))/Complex.exp (w (.inl i))=_
    rw [←Complex.exp_sub]
    congr 1
    unfold actualSplitShiftedPair
    ring
  have F(i j:Fin N):-fourChirals (actualPhysicalAngleFugacity θ) (x i) (y j)/(x i*y j)^2=
      actualSplitUniversalChiral (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) (actualSplitShiftedPair θ w i j):=
    actual_split_normalized_original_chiral θ Bal _ _ _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (E i j)
  simp_rw [←F]
  simp only [prod_div_distrib,prod_neg,card_univ,Fintype.card_fin,prod_mul_distrib,prod_const,←pow_mul]
  rw [full_pair_cartan_square]
  unfold chiralNumerator
  ring

#print axioms actual_split_universal_chiral_physical_product
#print axioms actual_split_universal_chiral_diagonal
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
