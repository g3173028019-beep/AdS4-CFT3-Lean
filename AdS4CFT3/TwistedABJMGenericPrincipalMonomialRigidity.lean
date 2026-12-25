import AdS4CFT3.TwistedABJMPhysicalDoubletOrientation
import AdS4CFT3.TwistedABJMPrincipalNonresonance
/-! # Exact monomial rigidity of independent principal chemical phases
Under the usual rational independence of 1,θ₀,θ₁,θ₂ and
Σθ=1, the only integer multiplicative relations among the four
actual chemical fugacities are powers of their balanced product.
This strengthens the previous degree-zero resonance consequence
by retaining all four integer exponents. Same-doublet exchanges
preserve the property. It is useful in classifying additional
active vertices attached to a four-flavor collision square. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def BalancedMonomialOnly (Y:Flavors):Prop:=
  ∀e:Fin 4→ℤ,(∏a:Fin 4,Y a^(e a))=1→∀a,e a=e 3

theorem phase_actual_monomial_integer_moment(θ:Angles)(e:Fin 4→ℤ)
    (H:(∏a:Fin 4,phaseFugacity θ a^(e a))=1):
    ∃n:ℤ,∑a:Fin 4,(e a:ℝ)*θ a=(n:ℝ):=by
  let C:ℂ:=2*(Real.pi:ℂ)*I
  have E:(∏a:Fin 4,phaseFugacity θ a^(e a))=
      Complex.exp (C*((∑a:Fin 4,(e a:ℝ)*θ a):ℂ)):=by
    unfold phaseFugacity
    simp only [←Complex.exp_intCast_mul,←Complex.exp_sum,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl (fun a _=>by ring)
  rw [E] at H
  obtain ⟨n,N⟩:=Complex.exp_eq_one_iff.mp H
  have nc:C≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have D:((∑a:Fin 4,(e a:ℝ)*θ a:ℝ):ℂ)=(n:ℂ):=by
    apply mul_left_cancel₀ nc
    dsimp only [C] at N ⊢
    push_cast
    linear_combination N
  exact ⟨n,by exact_mod_cast D⟩

theorem generic_principal_balanced_monomial_only {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ):
    BalancedMonomialOnly (phaseFugacity θ):=by
  intro e E
  obtain ⟨n,N⟩:=phase_actual_monomial_integer_moment θ e E
  have B:=P.2
  rw [Fin.sum_univ_four] at N B
  have Q:((e 0-e 3:ℤ):ℝ)*θ 0+((e 1-e 3:ℤ):ℝ)*θ 1+((e 2-e 3:ℤ):ℝ)*θ 2=
      ((n-e 3:ℤ):ℝ):=by
    push_cast
    linear_combination N-(e 3:ℝ)*B
  obtain ⟨X,Y,Z,W⟩:=A (e 0-e 3) (e 1-e 3) (e 2-e 3) (n-e 3) Q
  intro a
  fin_cases a
  · exact sub_eq_zero.mp X
  · exact sub_eq_zero.mp Y
  · exact sub_eq_zero.mp Z
  · rfl

theorem orientDoublets_balanced_monomial_only {Y:Flavors}(H:BalancedMonomialOnly Y)(l u:Bool):
    BalancedMonomialOnly (orientDoublets Y l u):=by
  intro e R
  have E:(∏a:Fin 4,Y a^((orientDoublets e l u) a))=1:=by
    rw [Fin.prod_univ_four] at R ⊢
    cases l<;>cases u<;>simp [orientDoublets,mul_comm,mul_left_comm,mul_assoc] at R ⊢<;>exact R
  have D:=H (orientDoublets e l u) E
  have A:=D 0
  have B:=D 1
  have C:=D 2
  have G:=D 3
  intro a
  cases l<;>cases u<;>fin_cases a<;>simp [orientDoublets] at A B C G ⊢<;>omega

theorem balanced_monomial_cross_products_ne {Y:Flavors}(ny:∀a,Y a≠0)(H:BalancedMonomialOnly Y):
    Y 0*Y 3≠Y 1*Y 2∧Y 0*Y 2≠Y 1*Y 3:=by
  constructor
  · intro E
    let e:Fin 4→ℤ:=![1,-1,-1,1]
    have P:(∏a:Fin 4,Y a^(e a))=1:=by
      rw [Fin.prod_univ_four]
      simp [e]
      field_simp [ny 1,ny 2]
      linear_combination E
    have T:=H e P 1
    norm_num [e] at T
  · intro E
    let e:Fin 4→ℤ:=![1,-1,1,-1]
    have P:(∏a:Fin 4,Y a^(e a))=1:=by
      rw [Fin.prod_univ_four]
      simp [e]
      field_simp [ny 1,ny 3]
      linear_combination E
    have T:=H e P 0
    norm_num [e] at T

theorem balanced_monomial_cross_square_ne {Y:Flavors}(H:BalancedMonomialOnly Y):
    (Y 0*Y 2)^2≠1∧(Y 0*Y 3)^2≠1∧(Y 1*Y 2)^2≠1∧(Y 1*Y 3)^2≠1:=by
  constructor
  · intro E
    let e:Fin 4→ℤ:=![2,0,2,0]
    have P:(∏a:Fin 4,Y a^(e a))=1:=by rw [Fin.prod_univ_four];simpa [e,mul_pow] using E
    have T:=H e P 0
    norm_num [e] at T
  constructor
  · intro E
    let e:Fin 4→ℤ:=![2,0,0,2]
    have P:(∏a:Fin 4,Y a^(e a))=1:=by rw [Fin.prod_univ_four];simpa [e,mul_pow] using E
    have T:=H e P 1
    norm_num [e] at T
  constructor
  · intro E
    let e:Fin 4→ℤ:=![0,2,2,0]
    have P:(∏a:Fin 4,Y a^(e a))=1:=by rw [Fin.prod_univ_four];simpa [e,mul_pow] using E
    have T:=H e P 1
    norm_num [e] at T
  · intro E
    let e:Fin 4→ℤ:=![0,2,0,2]
    have P:(∏a:Fin 4,Y a^(e a))=1:=by rw [Fin.prod_univ_four];simpa [e,mul_pow] using E
    have T:=H e P 0
    norm_num [e] at T

#print axioms generic_principal_balanced_monomial_only
#print axioms balanced_monomial_cross_square_ne
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
