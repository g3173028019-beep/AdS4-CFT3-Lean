import AdS4CFT3.TwistedABJMActualTripledMixedSectorLift
import AdS4CFT3.TwistedABJMFixedSectorSum

/-! # Exact activation and determinant competition of the true mixed lift

The original nonzero base universal handle is H, its actual
on-shell determinant D. The original triple-sheet determinant
has both nontrivial physical characters, product T. Exact
microscopic cyclic identities retain the genuine vector measure,
Cartan factor, chiral numerator and the determinant sign:
  H_lift = H^3 * (T/(3^(4m) D²))².
Thus H_lift≠0 iff T≠0. The original complete mixed candidate
has the exact normalized log-modulus difference determined
by log|T|−2log|D|, not a dropped transverse factor. This
identifies a specific remaining spectral competition inequality
for the actual transverse modes and no fabricated large-N
activation or gap.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {m κ:ℕ}

private def actualTripledOpaqueDecider(X:Type):DecidableEq X:=fun a b=>Classical.propDecidable (a=b)

theorem actual_tripled_full_handle_unrelabel {τ:ℂ}{Y:Flavors}(ω:ℂ)(x y:Fin m→ℂ)
    (S:solutions (3*κ) τ Y (spread (d:=3) ω x) (spread (d:=3) ω y)):
    handleElement (3*κ) τ Y (lowerTuple (actualTripledMixedPoint ω x y))
      (upperTuple (actualTripledMixedPoint ω x y))=
    handleElement (3*κ) τ Y (spread (d:=3) ω x) (spread (d:=3) ω y):=by
  let f:Fin (m*3)≃Fin m×Fin 3:=finProdFinEquiv.symm
  let F(a:DecidableEq (Fin (m*3)))(b:DecidableEq (Fin m×Fin 3)):Prop:=
    @handleElement _ _ a (3*κ) τ Y (spread (d:=3) ω x∘f) (spread (d:=3) ω y∘f)=
      @handleElement _ _ b (3*κ) τ Y (spread (d:=3) ω x) (spread (d:=3) ω y)
  have E:F (actualTripledOpaqueDecider _) (actualTripledOpaqueDecider _):=both_gauge_orderings_same_handle S f f
  exact (congrArg₂ F (Subsingleton.elim (actualTripledOpaqueDecider _) _) (Subsingleton.elim (actualTripledOpaqueDecider _) _)).mp E

def actualTripledBaseJacobian(κ:ℕ)(φ:Fin 4→ℝ)(z:CoeffPoint m):ℂ:=
  (originalJacobian κ 1 (actualPhysicalAngleFugacity φ) (lowerTuple z) (upperTuple z)).det

def actualTripledTransverseDet(ω:ℂ)(κ:ℕ)(φ:Fin 4→ℝ)(x y:Fin m→ℂ):ℂ:=
  transverseProduct (d:=3) ω κ (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) x y

theorem actual_tripled_base_det_nonzero(φ:Fin 4→ℝ)(z:CoeffPoint m)
    (V:ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity φ) z):
    actualTripledBaseJacobian κ φ z≠0:=by
  intro H
  apply V.2
  simp [actualTripledBaseJacobian] at H
  simp [handleElement,H]

theorem actual_tripled_handle_scalar_ratio(m:ℕ)(D T C den:ℂ)(hD:D≠0)(hden:den≠0):
    (-1:ℂ)^((m*3)^2)*((3:ℂ)^(2*m)*D*T)^2*C^3/
      ((3:ℂ)^(2*(m*3))*den^3)^2=
    ((-1:ℂ)^(m^2)*D^2*C/den^2)^3*(T/((3:ℂ)^(4*m)*D^2))^2:=by
  have SG:(-1:ℂ)^((m*3)^2)=((-1:ℂ)^(m^2))^3:=by
    rw [←pow_mul,show (m*3)^2=m^2*3+2*(3*m^2) by ring,pow_add,pow_mul]
    norm_num
  rw [SG,show 2*(m*3)=2*m+4*m by omega,pow_add]
  field_simp [hD,hden] <;>ring

attribute [local irreducible] originalJacobian transverseProduct chiralNumerator fullDenominator Matrix.det in
set_option pp.explicit true in
theorem actual_tripled_mixed_exact_handle_ratio(ω:ℂ)(hω:IsPrimitiveRoot ω 3)(φ:Fin 4→ℝ)
    (z:CoeffPoint m)(V:ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity φ) z)
    (x y:Fin m→ℂ)(X:quotientPoint 3 x=lowerTuple z)(Y:quotientPoint 3 y=upperTuple z):
    handleElement (3*κ) 1 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
      (lowerTuple (actualTripledMixedPoint ω x y)) (upperTuple (actualTripledMixedPoint ω x y))=
    (handleElement κ 1 (actualPhysicalAngleFugacity φ) (lowerTuple z) (upperTuple z))^3*
      (actualTripledTransverseDet ω κ φ x y/((3:ℂ)^(4*m)*(actualTripledBaseJacobian κ φ z)^2))^2:=by
  let F:=actualPhysicalAngleFugacity (actualTripledMixedAngles φ)
  let G:=actualPhysicalAngleFugacity φ
  have P:powered 3 F=G:=actual_tripled_mixed_powered_fugacities φ
  have S:solutions κ 1 (powered 3 F) (quotientPoint 3 x) (quotientPoint 3 y):=by
    rw [P,X,Y];exact V.1.2.2.2
  have nx:∀i,x i≠0:=fun i H=>V.1.2.2.1.1 i (by
    have A:=congrFun X i
    change x i^3=lowerTuple z i at A
    rw [H,zero_pow (by decide)] at A
    exact A.symm)
  have ny:∀j,y j≠0:=fun j H=>V.1.2.2.1.2.1 j (by
    have A:=congrFun Y j
    change y j^3=upperTuple z j at A
    rw [H,zero_pow (by decide)] at A
    exact A.symm)
  have R:∀i j,regular (powered 3 F) ((y j/x i)^3):=by
    intro i j
    rw [div_pow,P,show y j^3=upperTuple z j from congrFun Y j,show x i^3=lowerTuple z i from congrFun X i]
    exact V.1.2.2.1.2.2 i j
  rw [actual_tripled_full_handle_unrelabel ω x y ((quotient_bethe_iff hω (by decide) κ 1 F x y).mpr S)]
  have H:handleElement (3*κ) 1 F (spread (d:=3) ω x) (spread (d:=3) ω y)=lowerFourierWeight ω 3 m κ 1 F x y:=by
    exact indexed_handle_as_lower hω (by decide) x y (show ∀a,F a≠0 from fun _=>Complex.exp_ne_zero _) nx ny R S
  rw [H]
  unfold lowerFourierWeight
  norm_num only [Nat.cast_ofNat]
  rw [P,X,Y]
  let D:=actualTripledBaseJacobian κ φ z
  let T:=actualTripledTransverseDet ω κ φ x y
  let C:=chiralNumerator G (lowerTuple z) (upperTuple z)
  let den:=fullDenominator (lowerTuple z) (upperTuple z)
  have hD:D≠0:=actual_tripled_base_det_nonzero φ z V
  have hden:den≠0:=genuine_full_denominator_nonzero V.1.1 V.1.2.1 V.1.2.2.1
  have Hb:handleElement κ 1 (actualPhysicalAngleFugacity φ) (lowerTuple z) (upperTuple z)=
      (-1:ℂ)^(m^2)*D^2*C/den^2:=by
    unfold handleElement
    simp only [Fintype.card_fin]
    rfl
  rw [Hb]
  have Q:=actual_tripled_handle_scalar_ratio m D T C den hD hden
  simp only [D,T,C,den,actualTripledBaseJacobian,actualTripledTransverseDet,G,F] at Q ⊢
  exact Q

theorem actual_tripled_mixed_handle_nonzero_iff(ω:ℂ)(hω:IsPrimitiveRoot ω 3)(φ:Fin 4→ℝ)
    (z:CoeffPoint m)(V:ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity φ) z)
    (x y:Fin m→ℂ)(X:quotientPoint 3 x=lowerTuple z)(Y:quotientPoint 3 y=upperTuple z):
    handleElement (3*κ) 1 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
      (lowerTuple (actualTripledMixedPoint ω x y)) (upperTuple (actualTripledMixedPoint ω x y))≠0↔
      actualTripledTransverseDet ω κ φ x y≠0:=by
  rw [actual_tripled_mixed_exact_handle_ratio ω hω φ z V x y X Y]
  have H:handleElement κ 1 (actualPhysicalAngleFugacity φ) (lowerTuple z) (upperTuple z)≠0:=V.2
  have D:actualTripledBaseJacobian κ φ z≠0:=actual_tripled_base_det_nonzero φ z V
  constructor
  · intro A B
    simp [B] at A
  · intro A
    exact mul_ne_zero (pow_ne_zero _ H)
      (pow_ne_zero _ (div_ne_zero A (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ D))))

theorem actual_tripled_mixed_exact_log_modulus(ω:ℂ)(hω:IsPrimitiveRoot ω 3)(φ:Fin 4→ℝ)
    (z:CoeffPoint m)(V:ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity φ) z)
    (x y:Fin m→ℂ)(X:quotientPoint 3 x=lowerTuple z)(Y:quotientPoint 3 y=upperTuple z)
    (T:actualTripledTransverseDet ω κ φ x y≠0):
    Real.log ‖handleElement (3*κ) 1 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
      (lowerTuple (actualTripledMixedPoint ω x y)) (upperTuple (actualTripledMixedPoint ω x y))‖=
      3*Real.log ‖handleElement κ 1 (actualPhysicalAngleFugacity φ) (lowerTuple z) (upperTuple z)‖+
      2*Real.log ‖actualTripledTransverseDet ω κ φ x y‖-
      4*Real.log ‖actualTripledBaseJacobian κ φ z‖-8*(m:ℝ)*Real.log 3:=by
  rw [actual_tripled_mixed_exact_handle_ratio ω hω φ z V x y X Y]
  simp only [norm_mul,norm_pow,norm_div,Complex.norm_ofNat]
  have D:‖actualTripledBaseJacobian κ φ z‖≠0:=norm_ne_zero_iff.mpr (actual_tripled_base_det_nonzero φ z V)
  have H:‖handleElement κ 1 (actualPhysicalAngleFugacity φ) (lowerTuple z) (upperTuple z)‖≠0:=norm_ne_zero_iff.mpr V.2
  have A:‖actualTripledTransverseDet ω κ φ x y‖≠0:=norm_ne_zero_iff.mpr T
  rw [Real.log_mul (pow_ne_zero _ H) (pow_ne_zero _ (div_ne_zero A (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ D)))),
    Real.log_pow,Real.log_pow,Real.log_div A (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ D)),
    Real.log_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ D),Real.log_pow,Real.log_pow]
  push_cast
  ring

#print axioms actual_tripled_mixed_handle_nonzero_iff
#print axioms actual_tripled_mixed_exact_log_modulus
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
