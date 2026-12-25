import AdS4CFT3.M2DunklFiniteCurrentRaising
/-! # The full Cartan weights of physical local M2 moments
Both the degree and the number of momenta are read on actual ordered
polynomial coefficients. Thus the middle generator acts with b−a on
t_{a,b} in the finite-N image, even if that degree has trace relations.
The Ward derivation applies to products without assuming weight sectors
are linearly independent or passing to large N. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite
open Finset
variable {N:ℕ}{A:Type*}[Ring A][Algebra ℂ A]

theorem actual_second_middle (x d:A):((formalPencil x d)^2).coeff 1=anti d x:=by
  rw [pow_two,show (1:ℕ)=0+1 by decide,polar_rec_succ]
  simp [formalPencil,anti,add_comm]

theorem raw_cartan_is_anticommutator (c:ℂ):rawMixed N c 2 1=mixedCartan N c:=by
  change (∑i:Fin N,(formalPencil (coordinate i) (D c i))^2).coeff 1=∑i:Fin N,anti (D c i) (coordinate i)
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl (fun i _=>actual_second_middle (coordinate i) (D c i))

theorem cartan_current (c:ℂ):mixedTrace N c 1 1=(1/2:ℂ) • mixedCartan N c:=by
  change ((Nat.choose 2 1:ℂ)⁻¹) • rawMixed N c 2 1=_
  rw [raw_cartan_is_anticommutator]
  rw [show Nat.choose 2 1=2 by decide];norm_num

theorem normalized_cartan_letters (c:ℂ)(i:Fin N):
    bracket (mixedTrace N c 1 1) (coordinate i)=coordinate i ∧
    bracket (mixedTrace N c 1 1) (D c i)= -D c i:=by
  simp only [cartan_current,bracket_smul_left,(mixed_weights c i).1,(mixed_weights c i).2,smul_smul]
  norm_num

theorem pencil_weight (H x d:A)(hx:bracket H x=x)(hd:bracket H d= -d)(n j:ℕ):
    bracket H (((formalPencil x d)^n).coeff j)=
      ((n:ℂ)-2*(j:ℂ)) • ((formalPencil x d)^n).coeff j:=by
  induction n generalizing j with
  | zero=>
    by_cases h:j=0
    · subst j;simp [bracket]
    · simp [Polynomial.coeff_one,h,bracket]
  | succ n ih=>
    cases j with
    | zero=>
      simp only [pow_succ',polar_rec_zero,bracket_times,hx,ih,mul_smul_comm,Nat.cast_zero,
        Nat.cast_succ,mul_zero,sub_zero];module
    | succ j=>
      simp only [pow_succ',polar_rec_succ,bracket_add_right,bracket_times,hx,hd,ih,
        mul_smul_comm,neg_mul,Nat.cast_succ,smul_add];module

theorem physical_cartan_row (c:ℂ)(a b:ℕ):
    bracket (mixedTrace N c 1 1) (mixedTrace N c a b)=((b:ℂ)-a) • mixedTrace N c a b:=by
  have h:bracket (mixedTrace N c 1 1) (rawMixed N c (a+b) a)=
      ((b:ℂ)-a) • rawMixed N c (a+b) a:=by
    rw [rawMixed,formalMeasuredMoment,Polynomial.finsetSum_coeff,bracket_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl;intro i _
    rw [pencil_weight _ _ _ (normalized_cartan_letters c i).1 (normalized_cartan_letters c i).2]
    congr 1;push_cast;ring
  conv_lhs=>arg 2;rw [mixedTrace]
  rw [bracket_smul_right,h]
  conv_rhs=>arg 2;rw [mixedTrace]
  rw [smul_comm]

theorem physical_cartan_current (c:ℂ)(a b:ℕ):
    bracket (currentJ N c 1 1) (currentJ N c a b)=((b:ℂ)-a) • currentJ N c a b:=by
  apply current_ext;intro P
  change bracket (mixedTrace N c 1 1) (mixedTrace N c a b) P=_
  rw [physical_cartan_row];rfl

#print axioms physical_cartan_current
end AdS4CFT3.M2DunklFinite
