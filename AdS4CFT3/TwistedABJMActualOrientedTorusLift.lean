import AdS4CFT3.TwistedABJMActualPrincipalLabelRange

/-! # Genuine torus coverage of the coherent principal orientation

A condition on physical normalized letters, not on an
arbitrarily chosen Cartan logarithm, is sufficient for an
actual global principal-strip lift. For strictly oriented
four letters and physical Δ_a∈(0,π), the principal log
of every physical ratio belongs to the same open pair
strip. Its width is less than π (already a single
lower-letter constraint has width π). Four-cycle products
of actual ratios therefore give exact *additive* four-cycle
identities, with no residual 2πi winding. All pair logs
glue to one actual Cartan lift. Thus no coherent oriented
physical root is missed merely because independently
chosen Cartan logarithms cross a branch cut.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

def actualCoherentLetterOrientation(Y:Flavors)(r:ℂ):Prop:=
  (normalizedLetter Y r 0).im<0∧(normalizedLetter Y r 1).im<0∧
  0<(normalizedLetter Y r 2).im∧0<(normalizedLetter Y r 3).im

def actualCoherentTorusOrientation(Y:Flavors)(z:CoeffPoint N):Prop:=
  ∀i j,actualCoherentLetterOrientation Y (upperTuple z j/lowerTuple z i)

theorem actual_sin_negative_lower_phase {x:ℝ}
    (L: -2*Real.pi<x)(U:x<Real.pi)(S:Real.sin x<0): -Real.pi<x∧x<0:=by
  constructor
  · by_contra! H
    have P:0≤Real.sin (x+2*Real.pi):=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_add_two_pi] at P
    linarith
  · by_contra! H
    have P:=Real.sin_nonneg_of_nonneg_of_le_pi H U.le
    linarith

theorem actual_sin_positive_upper_phase {x:ℝ}
    (L: -Real.pi<x)(U:x<2*Real.pi)(S:0<Real.sin x):0<x∧x<Real.pi:=by
  have E:Real.sin (-x)<0:=by rw [Real.sin_neg];linarith
  have H:=actual_sin_negative_lower_phase (x:= -x) (by linarith) (by linarith) E
  constructor <;>linarith [H.1,H.2]

theorem actual_oriented_ratio_principal_strip(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi){r:ℂ}(nr:r≠0)
    (O:actualCoherentLetterOrientation (actualPhysicalAngleFugacity θ) r):
    actualPrincipalEdgeStrip θ (Complex.log r):=by
  let s:=Complex.log r
  have low(a:Fin 4)(A:a.val<2)(H:(normalizedLetter (actualPhysicalAngleFugacity θ) r a).im<0):
      0<θ a-s.im∧θ a-s.im<Real.pi:=by
    rw [←Complex.exp_log nr,←actual_principal_log_letter_normalized] at H
    rw [actual_principal_log_letter_imaginary,if_pos A] at H
    have S:Real.sin (s.im-θ a)<0:=neg_of_mul_neg_right H (Real.exp_pos _).le
    have E:=actual_sin_negative_lower_phase (x:=s.im-θ a)
      (by linarith [Complex.neg_pi_lt_log_im r,(P a).2])
      (by linarith [Complex.log_im_le_pi r,(P a).1]) S
    constructor <;>linarith [E.1,E.2]
  have up(a:Fin 4)(A:¬a.val<2)(H:0<(normalizedLetter (actualPhysicalAngleFugacity θ) r a).im):
      0<s.im+θ a∧s.im+θ a<Real.pi:=by
    rw [←Complex.exp_log nr,←actual_principal_log_letter_normalized] at H
    rw [actual_principal_log_letter_imaginary,if_neg A] at H
    have S:0<Real.sin (s.im+θ a):=pos_of_mul_pos_right H (Real.exp_pos _).le
    exact actual_sin_positive_upper_phase
      (by linarith [Complex.neg_pi_lt_log_im r,(P a).1])
      (by linarith [Complex.log_im_le_pi r,(P a).2]) S
  exact ⟨low 0 (by decide) O.1,low 1 (by decide) O.2.1,up 2 (by decide) O.2.2.1,up 3 (by decide) O.2.2.2⟩

theorem actual_principal_four_cycle_log {θ:Fin 4→ℝ}{a b c d:ℂ}
    (A:actualPrincipalEdgeStrip θ a)(B:actualPrincipalEdgeStrip θ b)
    (C:actualPrincipalEdgeStrip θ c)(D:actualPrincipalEdgeStrip θ d)
    (E:Complex.exp a*Complex.exp b=Complex.exp c*Complex.exp d):
    a+b=c+d:=by
  have X:Complex.exp (a+b-(c+d))=1:=by
    rw [Complex.exp_sub,Complex.exp_add,Complex.exp_add,E,div_self (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))]
  obtain ⟨m,M⟩:=Complex.exp_eq_one_iff.mp X
  have J:=congrArg Complex.im M
  simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.intCast_re,
    Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,zero_add,add_zero,mul_one] at J
  norm_num at J
  have lo: -1<(m:ℝ):=by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le,A.1.1,A.1.2,B.1.1,B.1.2,C.1.1,C.1.2,D.1.1,D.1.2]
  have hi:(m:ℝ)<1:=by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le,A.1.1,A.1.2,B.1.1,B.1.2,C.1.1,C.1.2,D.1.1,D.1.2]
  have l:(-1:ℤ)<m:=by exact_mod_cast lo
  have u:m<1:=by exact_mod_cast hi
  have Z:m=0:=by omega
  simp only [Z,Int.cast_zero,zero_mul] at M
  exact sub_eq_zero.mp M

theorem actual_coherent_torus_has_principal_lift (θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(i0:Fin N)(z:CoeffPoint N)
    (X:∀i,lowerTuple z i≠0)(Y:∀j,upperTuple z j≠0)
    (O:actualCoherentTorusOrientation (actualPhysicalAngleFugacity θ) z):
    ∃w:CoeffPoint N,actualExpCartanLogPoint w=z∧actualPrincipalCartanStrip θ w:=by
  let l:=fun i j:Fin N=>Complex.log (upperTuple z j/lowerTuple z i)
  have T(i j:Fin N):actualPrincipalEdgeStrip θ (l i j):=
    actual_oriented_ratio_principal_strip θ P (div_ne_zero (Y j) (X i)) (O i j)
  have E (i j : Fin N) : Complex.exp (l i j) = upperTuple z j/lowerTuple z i := by
    exact Complex.exp_log (div_ne_zero (Y j) (X i))
  have Cycle (i j : Fin N) : l i j + l i0 i0 = l i i0 + l i0 j := by
    apply actual_principal_four_cycle_log (T i j) (T i0 i0) (T i i0) (T i0 j)
    rw [E,E,E,E]
    ring
  let a:=Complex.log (lowerTuple z i0)
  have A:Complex.exp a=lowerTuple z i0:=Complex.exp_log (X i0)
  let w:CoeffPoint N:=Sum.elim (fun i=>a+l i0 i0-l i i0) (fun j=>a+l i0 j)
  refine ⟨w,?_,?_⟩
  · funext u
    cases u with
    | inl i=>
      change Complex.exp (a+l i0 i0-l i i0)=lowerTuple z i
      rw [Complex.exp_sub,Complex.exp_add,A,E,E]
      field_simp [X i,X i0,Y i0]
    | inr j=>
      change Complex.exp (a+l i0 j)=upperTuple z j
      rw [Complex.exp_add,A,E]
      field_simp [X i0]
  · intro i j
    have Z:actualPrincipalPairDifference w i j=l i j:=by
      change (a+l i0 j)-(a+l i0 i0-l i i0)=l i j
      linear_combination -(Cycle i j)
    rw [Z]
    exact T i j

#print axioms actual_coherent_torus_has_principal_lift
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
