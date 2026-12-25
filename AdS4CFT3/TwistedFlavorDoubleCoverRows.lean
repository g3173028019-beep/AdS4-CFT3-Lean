import AdS4CFT3.TwistedFlavorFullPolynomial
/-! # An actual competing all-rank family from the double cover of the Cartan torus
At N=2m,k=2κ, lift every coordinate of a smaller κ,m solution at Y²
to both of its square roots. The equations are the original four
multiplicative equations at Y (arbitrary relative topological fugacity).
We do not equate chemical-potential logarithm branches. The ordinary
Jacobian can acquire an odd-sheet zero mode; this module does not
assert that every lifted solution has nonzero index weight. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Abelian Physical
def squareY (Y:Four):Four:=fun j=>Y j^2
def squarePoint {m:ℕ}(z:Point m):Point m:=fun u=>z u^2
def sheets {m:ℕ}(x:Fin m→ℂ):Fin (m+m)→ℂ:=Fin.addCases x (fun i=> -x i)
def liftPoint {m:ℕ}(z:Point m):Point (m+m):=Sum.elim (sheets (z∘low)) (sheets (z∘high))

theorem product_scattering (Y:Four)(r:ℂ):
    scattering Y r*scattering Y (-r)=scattering (squareY Y) (r^2):=by
  have n:numer Y r*numer Y (-r)=numer (squareY Y) (r^2):=by unfold numer squareY;ring
  have d:denom Y r*denom Y (-r)=denom (squareY Y) (r^2):=by unfold denom squareY;ring
  unfold scattering
  calc _=((Y 0*Y 1)*(Y 0*Y 1))*((numer Y r/denom Y r)*(numer Y (-r)/denom Y (-r))):=by ring
       _=_:=by rw [div_mul_div_comm,n,d];unfold squareY;ring

theorem regular_both_sheets (Y:Four)(r:ℂ):
    reg (squareY Y) (r^2) ↔ reg Y r ∧ reg Y (-r):=by
  have n:numer Y r*numer Y (-r)=numer (squareY Y) (r^2):=by unfold numer squareY;ring
  have d:denom Y r*denom Y (-r)=denom (squareY Y) (r^2):=by unfold denom squareY;ring
  unfold reg;rw [←n,←d,mul_ne_zero_iff,mul_ne_zero_iff];tauto

/-- Uniform identities for the products over the other color node,
with both signs of the distinguished holonomy retained. -/
theorem sheet_row_product {m:ℕ}(Y:Four)(x:ℂ)(b:Fin m→ℂ):
    (∏j,scattering Y (sheets b j/x))=∏j,scattering (squareY Y) (b j^2/x^2) ∧
    (∏j,scattering Y (sheets b j/(-x)))=∏j,scattering (squareY Y) (b j^2/x^2):=by
  constructor <;>rw [Fin.prod_univ_add,←prod_mul_distrib] <;>apply prod_congr rfl <;>intro i _
  · simp only [sheets,Fin.addCases_left,Fin.addCases_right,neg_div,←div_pow,product_scattering]
  · simp only [sheets,Fin.addCases_left,Fin.addCases_right,neg_div_neg_eq,div_neg,neg_div,neg_neg,←div_pow]
    rw [mul_comm,product_scattering]

theorem sheet_col_product {m:ℕ}(Y:Four)(y:ℂ)(a:Fin m→ℂ):
    (∏i,scattering Y (y/sheets a i))=∏i,scattering (squareY Y) (y^2/a i^2) ∧
    (∏i,scattering Y ((-y)/sheets a i))=∏i,scattering (squareY Y) (y^2/a i^2):=by
  constructor <;>rw [Fin.prod_univ_add,←prod_mul_distrib] <;>apply prod_congr rfl <;>intro i _
  · simp only [sheets,Fin.addCases_left,Fin.addCases_right,div_neg,←div_pow,product_scattering]
  · simp only [sheets,Fin.addCases_left,Fin.addCases_right,neg_div_neg_eq,div_neg,neg_div,neg_neg,←div_pow]
    rw [mul_comm,product_scattering]

theorem original_low_rows {m:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(z:Point m)(i:Fin m):
    fourRows (2*k) τ Y (liftPoint z) (low (i.castAdd m))=fourRows k τ (squareY Y) (squarePoint z) (low i) ∧
    fourRows (2*k) τ Y (liftPoint z) (low (i.natAdd m))=fourRows k τ (squareY Y) (squarePoint z) (low i):=by
  obtain ⟨p,n⟩:=sheet_row_product Y (z (low i)) (z∘high)
  constructor
  · change (sheets (z∘low) (i.castAdd m))^(2*k)*
          (∏j,scattering Y (sheets (z∘high) j/sheets (z∘low) (i.castAdd m)))=_
    simp only [sheets,Fin.addCases_left,Function.comp_apply] at p ⊢
    rw [p,pow_mul];rfl
  · change (sheets (z∘low) (i.natAdd m))^(2*k)*
          (∏j,scattering Y (sheets (z∘high) j/sheets (z∘low) (i.natAdd m)))=_
    simp only [sheets,Fin.addCases_right,Function.comp_apply] at n ⊢
    rw [n,pow_mul,neg_sq];rfl

theorem original_high_rows {m:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(z:Point m)(j:Fin m):
    fourRows (2*k) τ Y (liftPoint z) (high (j.castAdd m))=fourRows k τ (squareY Y) (squarePoint z) (high j) ∧
    fourRows (2*k) τ Y (liftPoint z) (high (j.natAdd m))=fourRows k τ (squareY Y) (squarePoint z) (high j):=by
  obtain ⟨p,n⟩:=sheet_col_product Y (z (high j)) (z∘low)
  constructor
  · change τ*((sheets (z∘high) (j.castAdd m))^(2*k)*
          (∏i,scattering Y (sheets (z∘high) (j.castAdd m)/sheets (z∘low) i)))=_
    simp only [sheets,Fin.addCases_left,Function.comp_apply] at p ⊢
    rw [p,pow_mul];rfl
  · change τ*((sheets (z∘high) (j.natAdd m))^(2*k)*
          (∏i,scattering Y (sheets (z∘high) (j.natAdd m)/sheets (z∘low) i)))=_
    simp only [sheets,Fin.addCases_right,Function.comp_apply] at n ⊢
    rw [n,pow_mul,neg_sq];rfl

theorem original_cover_iff {m:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(z:Point m):
    (∀u,fourRows (2*k) τ Y (liftPoint z) u=1) ↔
      (∀u,fourRows k τ (squareY Y) (squarePoint z) u=1):=by
  constructor
  · intro h u;cases u with
    | inl i=>exact (original_low_rows k τ Y z i).1.symm.trans (h _)
    | inr j=>exact (original_high_rows k τ Y z j).1.symm.trans (h _)
  · intro h u;cases u with
    | inl i=>
      exact Fin.addCases (fun i=>(original_low_rows k τ Y z i).1.trans (h _))
        (fun i=>(original_low_rows k τ Y z i).2.trans (h _)) i
    | inr j=>
      exact Fin.addCases (fun j=>(original_high_rows k τ Y z j).1.trans (h _))
        (fun j=>(original_high_rows k τ Y z j).2.trans (h _)) j

theorem every_reduced_solution_lifts {m k:ℕ}{τ:ℂ}{Y:Four}{z:Point m}
    (sol:∀u,fourRows k τ (squareY Y) z u=1):
    ∃r:Point m,squarePoint r=z ∧ ∀u,fourRows (2*k) τ Y (liftPoint r) u=1:=by
  choose r eq using fun u=> IsAlgClosed.exists_pow_nat_eq (z u) (by norm_num:0<2)
  have E:squarePoint r=z:=funext eq
  exact ⟨r,E,(original_cover_iff k τ Y r).mpr (by rw [E];exact sol)⟩

#print axioms original_cover_iff
#print axioms every_reduced_solution_lifts
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
