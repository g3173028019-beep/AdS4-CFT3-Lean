import AdS4CFT3.M2DunklFiniteWeylTraceMoments
/-! # Measuring principal order by actual nested commutators
A right commutator with the same physical multiplier is iterated. An
ordered coefficient with a momentum letters is killed after a+1 cuts.
At precisely a cuts it equals a! times the coefficient with each
momentum replaced by its true single contact. The replacement need
not commute with the positions in this first operator theorem. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite
variable {A:Type*}[Ring A][Algebra ℂ A]
def rightCuts (p T:A):ℕ→A
  | 0=>T
  | n+1=>bracket (rightCuts p T n) p

theorem rcut_product (u v p:A):bracket (u*v) p=u*bracket v p+bracket u p*v:=by
  unfold bracket;noncomm_ring

theorem rcut_zero (p:A)(k:ℕ):rightCuts p 0 k=0:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [rightCuts,ih,bracket];simp

theorem rcut_add (p u v:A)(k:ℕ):rightCuts p (u+v) k=rightCuts p u k+rightCuts p v k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [rightCuts,ih,bracket_add_left]

theorem rcut_scale (z:ℂ)(p u:A)(k:ℕ):rightCuts p (z • u) k=z • rightCuts p u k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [rightCuts,ih,bracket_smul_left]

theorem rcut_static (p u v:A)(h:bracket u p=0)(k:ℕ):
    rightCuts p (u*v) k=u*rightCuts p v k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [rightCuts,ih,rcut_product,h,zero_mul,add_zero];rfl

/-- Exactly one of the cuts may hit a linear-contact letter. -/
theorem rcut_linear (p d h T:A)(drow:bracket d p=h)(hrow:bracket h p=0)(k:ℕ):
    rightCuts p (d*T) (k+1)=d*rightCuts p T (k+1)+((k:ℂ)+1) • (h*rightCuts p T k):=by
  induction k with
  | zero=>simp only [rightCuts,rcut_product,drow,Nat.cast_zero,zero_add,one_smul]
  | succ k ih=>
    rw [show rightCuts p (d*T) (k+1+1)=bracket (rightCuts p (d*T) (k+1)) p by rfl,ih,bracket_add_left,bracket_smul_left,rcut_product,rcut_product,
      drow,hrow,zero_mul,add_zero]
    simp only [rightCuts,Nat.cast_succ];module

theorem static_pencil (p x h:A)(xrow:bracket x p=0)(hrow:bracket h p=0)(n j:ℕ):
    bracket (((formalPencil x h)^n).coeff j) p=0:=by
  induction n generalizing j with
  | zero=>
    by_cases e:j=0
    · subst j;simp [bracket]
    · simp [Polynomial.coeff_one,e,bracket]
  | succ n ih=>
    cases j with
    | zero=>simp only [pow_succ',polar_rec_zero,rcut_product,ih,xrow,mul_zero,zero_mul,add_zero]
    | succ j=>simp only [pow_succ',polar_rec_succ,bracket_add_left,rcut_product,ih,xrow,hrow,mul_zero,zero_mul,add_zero]

theorem principal_ordered_coefficient (p x d h:A)(xrow:bracket x p=0)
    (drow:bracket d p=h)(hrow:bracket h p=0)(n j:ℕ):
    rightCuts p (((formalPencil x d)^n).coeff j) j=
      (j.factorial:ℂ) • ((formalPencil x h)^n).coeff j:=by
  induction n generalizing j with
  | zero=>
    by_cases e:j=0
    · subst j;simp [rightCuts]
    · simp [Polynomial.coeff_one,e,rcut_zero]
  | succ n ih=>
    cases j with
    | zero=>simp [rightCuts,zeroth_pencil]
    | succ j=>
      have dead:rightCuts p (((formalPencil x d)^n).coeff j) (j+1)=0:=by
        rw [rightCuts,ih,bracket_smul_left,static_pencil p x h xrow hrow,smul_zero]
      rw [pow_succ' (formalPencil x d),pow_succ' (formalPencil x h),polar_rec_succ,polar_rec_succ,
        rcut_add,rcut_static p x _ xrow,rcut_linear p d h _ drow hrow,dead,mul_zero,zero_add,
        ih,ih,mul_smul_comm,mul_smul_comm,smul_smul,smul_add,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]

theorem beyond_principal_symbol (p x d h:A)(xrow:bracket x p=0)
    (drow:bracket d p=h)(hrow:bracket h p=0)(n j:ℕ):
    rightCuts p (((formalPencil x d)^n).coeff j) (j+1)=0:=by
  rw [rightCuts,principal_ordered_coefficient p x d h xrow drow hrow,
    bracket_smul_left,static_pencil p x h xrow hrow,smul_zero]

#print axioms principal_ordered_coefficient
#print axioms beyond_principal_symbol
end AdS4CFT3.M2DunklFinite
