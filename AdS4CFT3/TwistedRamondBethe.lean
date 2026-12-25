import AdS4CFT3.TwistedABJMMatter
import AdS4CFT3.TwistedAlgebraicBAE
/-! Exact dictionary of normalization conventions at any finite rank.
The symmetric Ramond matter row has (−1)^N relative to the polynomial
equations. A **chosen** topological fugacity ζ_R=(−1)^N compensates it;
the original Bethe functions, CS level and logarithmic branches are unmodified. -/
noncomputable section
namespace AdS4CFT3.TwistedRamondBethe
open TwistedCircleProduct TwistedABJMMatter Twisted.AlgebraicBethe
open scoped BigOperators
def point {N:ℕ} (u v:Fin N→ℂ):Point N:=Sum.elim (fun i=>fugacity (u i)) (fun j=>fugacity (v j))
def reg {N:ℕ} (u v:Fin N→ℂ):Prop:=∀i j,Reg (fun _=>delta) (u i-v j)
def step {N:ℕ} (u v:Fin N→ℂ) (i j:Fin N):ℂ:=insertion (fun _=>delta) (u i-v j)
theorem step_eq {N:ℕ} (u v:Fin N→ℂ) (h:reg u v) (i j:Fin N):
    step u v i j= -Twisted.FiniteBethe.hyper (point u v (high j)/point u v (low i)):=by
  rw [step,symmetric _ (h i j),sub_eq_add_neg,f_add,f_neg];simp [point,low,high,div_eq_mul_inv,mul_comm]
def row {N:ℕ} (ζ:ℂ) (k:ℕ) (u v:Fin N→ℂ) (s:Cartan N):ℂ:=
  ζ*(point u v s)^k*(match s with
    | .inl i=>∏j,step u v i j
    | .inr j=>∏i,step u v i j)
theorem row_sign {N:ℕ} (ζ:ℂ) (k:ℕ) (u v:Fin N→ℂ) (h:reg u v) (s:Cartan N):
    row ζ k u v s=ζ*(-1:ℂ)^N*multiplicative k (point u v) s:=by
  have neg_prod (f:Fin N→ℂ):(∏i,-f i)=(-1:ℂ)^N*∏i,f i:=by
    simp_rw [show ∀i,-f i=(-1:ℂ)*f i from fun i=>by ring];rw [Finset.prod_mul_distrib];simp
  cases s <;>unfold row multiplicative <;>simp_rw [step_eq _ _ h] <;>rw [neg_prod] <;>ring
theorem compensated {N:ℕ} (k:ℕ) (u v:Fin N→ℂ) (h:reg u v) (s:Cartan N):
    row ((-1:ℂ)^N) k u v s=multiplicative k (point u v) s:=by
  rw [row_sign _ _ _ _ h,←mul_pow];simp
theorem polynomial_iff {N:ℕ} (k:ℕ) (u v:Fin N→ℂ) (h:reg u v) (H:Twisted.AlgebraicBethe.regular (point u v)) (s:Cartan N):
    MvPolynomial.eval (point u v) (equation N k s)=0 ↔ row ((-1:ℂ)^N) k u v s=1:=by
  rw [compensated _ _ _ h,equation_iff_bethe _ H]
theorem odd_uncompensated {N:ℕ} (hN:Odd N) (k:ℕ) (u v:Fin N→ℂ) (h:reg u v) (s:Cartan N):
    row 1 k u v s=1 ↔ multiplicative k (point u v) s= -1:=by
  rw [row_sign _ _ _ _ h,hN.neg_one_pow];simp only [one_mul,neg_one_mul];exact neg_eq_iff_eq_neg
end AdS4CFT3.TwistedRamondBethe
#print axioms AdS4CFT3.TwistedRamondBethe.polynomial_iff
