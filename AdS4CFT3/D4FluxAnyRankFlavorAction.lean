import AdS4CFT3.D4FluxAnyRankWeylCoefficientSpace

/-! # The refined flavor Cartan action on all finite-rank microscopic color polynomials

Scale actual chiral fields A→rA and B→r⁻¹B, independently of the
color gauge transformation. Coefficient transport on the unordered
color occupations gives the product of their single-color weights.
This is also the intertwining statement needed to compute the
refined protected character once completeness has been established. -/
noncomputable section
namespace AdS4CFT3.D4FluxAnyRankFlavorAction
open Matrix Complex MvPolynomial
open D4FluxTwoFlavorColorLaw (P val inputs)
open D4FluxAnyRankDiagonalWeights (Labels DP restrict evaluate xcolor)
open D4FluxAnyRankWeylCoefficientSpace (space Occup States representative ex amp transform)
section Polynomial
variable {ι:Type*} [Fintype ι]
def factor (s:ι→ℂ) (e:ι→₀ℕ):ℂ:=∏i,s i^(e i)
def diagonalize (s:ι→ℂ) (F:MvPolynomial ι ℂ):MvPolynomial ι ℂ:=
  ∑e∈F.support,monomial e (factor s e*F.coeff e)
theorem weighted_coeff (s:ι→ℂ) (F:MvPolynomial ι ℂ) (e:ι→₀ℕ):
    (diagonalize s F).coeff e=factor s e*F.coeff e := by
  classical
  by_cases h:e∈F.support
  · simp [diagonalize,coeff_monomial,Finset.sum_ite_eq,h]
  · have z:=notMem_support_iff.mp h;simp [diagonalize,coeff_monomial,Finset.sum_ite_eq,h,z]
theorem weighted_eval (s v:ι→ℂ) (F:MvPolynomial ι ℂ):eval v (diagonalize s F)=eval (fun i=>s i*v i) F := by
  rw [diagonalize,map_sum,MvPolynomial.eval_eq'];apply Finset.sum_congr rfl;intro e _
  rw [eval_monomial,Finsupp.prod_fintype e _ (fun _=>pow_zero _)]
  simp only [mul_pow,Finset.prod_mul_distrib,factor];ring
def diagonalMap (s:ι→ℂ):MvPolynomial ι ℂ→ₗ[ℂ]MvPolynomial ι ℂ where
  toFun:=diagonalize s
  map_add' P Q:=by apply MvPolynomial.ext;intro e;simp [weighted_coeff,mul_add]
  map_smul' a P:=by apply MvPolynomial.ext;intro e;rw [weighted_coeff,MvPolynomial.coeff_smul,MvPolynomial.coeff_smul,weighted_coeff];simp;ring
end Polynomial
def t (r:ℂ) (b:Bool):ℂ:=if b then r⁻¹ else r
def microscopic {n:ℕ} (r:ℂ):P n→ₗ[ℂ]P n:=diagonalMap (fun a=>t r a.1)
theorem evaluated {n:ℕ} (r:ℂ) (F:P n) (A B:ABJM.ColorMatrix n):
    val (microscopic r F) A B=val F (r•A) (r⁻¹•B) := by
  unfold val;rw [show microscopic r F=diagonalize (fun a=>t r a.1) F by rfl,weighted_eval]
  have eq:(fun a:D4FluxTwoFlavorColorLaw.Ind n=>t r a.1*inputs A B a)=inputs (r•A) (r⁻¹•B):=by
    funext a;rcases a with ⟨b,i,j⟩;cases b <;>simp [inputs,t]
  rw [eq]
theorem restricted {n:ℕ} (r:ℂ) (F:P n):restrict (microscopic r F)=
    diagonalize (fun k:Labels n=>t r k.1) (restrict F) := by
  apply MvPolynomial.funext;intro v;rw [evaluate,evaluated,weighted_eval,evaluate]
  congr 1 <;>ext i j <;>by_cases e:i=j <;>simp [xcolor,t,e,Matrix.diagonal_apply]
def action (n p:ℕ) (r:ℂ):space n p→ₗ[ℂ]space n p where
  toFun F:=⟨microscopic r F.val,by
    intro U V A B;rw [evaluated,evaluated]
    have law:=F.property U V (r•A) (r⁻¹•B)
    simpa [ABJM.bifundamental,Matrix.mul_smul,Matrix.smul_mul] using law⟩
  map_add' _ _:=Subtype.ext (map_add ..)
  map_smul' a F:=Subtype.ext ((microscopic r).map_smul a F.val)
def weight {n p:ℕ} (r:ℂ) (u:Occup n p):ℂ:=∏i:Fin n,(r^(p-(u i).val)*r⁻¹^((u i).val))
theorem exponent {n p:ℕ} (r:ℂ) (u:Occup n p):factor (fun k:Labels n=>t r k.1) (ex u)=weight r u := by
  rw [factor,Fintype.prod_prod_type,Fintype.prod_bool,weight,Finset.prod_mul_distrib];simp [ex,t];ring
theorem intertwines {n p:ℕ} (r:ℂ) (F:space n p) (s:States n p):
    transform n p (action n p r F) s=weight r (representative s)*transform n p F s := by
  change (restrict (microscopic r F.val)).coeff (ex (representative s))=_*(restrict F.val).coeff _
  rw [restricted,weighted_coeff,exponent]
end AdS4CFT3.D4FluxAnyRankFlavorAction
#print axioms AdS4CFT3.D4FluxAnyRankFlavorAction.intertwines
