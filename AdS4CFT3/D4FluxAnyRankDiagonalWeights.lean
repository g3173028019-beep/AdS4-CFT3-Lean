import AdS4CFT3.D4FluxAnyRankDiagonalRestriction

/-! # Every finite-rank two-letter dressing has exactly p letters at each color

On simultaneous diagonal color fields, an arbitrary compact relative
invariant obeys a multihomogeneity identity for independent color-row
scalings. Comparing *actual monomial coefficients* shows that xᵢ and
yᵢ carry exactly p letters together; moreover the same Weyl action
permutes the two sets of coordinates. Restriction is faithful even
though a generic matrix pair is not simultaneously diagonalizable. -/
noncomputable section
namespace AdS4CFT3.D4FluxAnyRankDiagonalWeights
open Matrix Complex
open ABJM (ColorMatrix UN permUnitary)
open D4FluxTwoFlavorColorLaw (P val law inputs)
open D4FluxAnyRankDiagonalRestriction (determines unit_character)
abbrev Labels (n:ℕ):=Bool×Fin n
abbrev DP (n:ℕ):=MvPolynomial (Labels n) ℂ
def restrict {n:ℕ} (F:P n):DP n:=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun a=>if a.2.1=a.2.2 then MvPolynomial.X (a.1,a.2.1) else 0) F
def xcolor {n:ℕ} (v:Labels n→ℂ) (b:Bool):ColorMatrix n:=diagonal (fun i=>v (b,i))
theorem evaluate {n:ℕ} (F:P n) (v:Labels n→ℂ):MvPolynomial.eval v (restrict F)=val F (xcolor v false) (xcolor v true) := by
  unfold restrict val;rw [MvPolynomial.map_eval₂Hom]
  congr 2
  · ext;simp
  · funext a;rcases a with ⟨b,i,j⟩;cases b <;>by_cases h:i=j <;>simp [inputs,xcolor,diagonal_apply,h]
theorem faithful {n p:ℕ} {F G:P n} (HF:law p F) (HG:law p G) (h:restrict F=restrict G):F=G := by
  apply determines HF HG;intro x
  let v:Labels n→ℂ:=fun t=>if t.1 then x t.2 else 1
  have d:=congrArg (MvPolynomial.eval v) h;rw [evaluate,evaluate] at d
  simpa [v,xcolor] using d
def factor {n:ℕ} (i:Fin n) (t:ℂ) (j:Fin n):ℂ:=if j=i then t else 1
def colorScale {n:ℕ} (i:Fin n) (t:ℂ) (v:Labels n→ℂ) (a:Labels n):ℂ:=factor i t a.2*v a
theorem row_law {n p:ℕ} {F:P n} (H:law p F) (i:Fin n) (t:ℂ) (v:Labels n→ℂ):
    MvPolynomial.eval (colorScale i t v) (restrict F)=t^p*MvPolynomial.eval v (restrict F) := by
  have q:=D4FluxTwoFlavorColorLaw.left_complex H (xcolor v false) (xcolor v true) (diagonal (factor i t))
  have mult (b:Bool):diagonal (factor i t)*xcolor v b=xcolor (colorScale i t v) b:=by
    rw [xcolor,Matrix.diagonal_mul_diagonal];rfl
  have det:(diagonal (factor i t)).det=t:=by simp [Matrix.det_diagonal,factor,Finset.prod_ite_eq']
  simpa only [evaluate,mult,det] using q
def deg {n:ℕ} (e:Labels n→₀ℕ) (i:Fin n):ℕ:=e (false,i)+e (true,i)
def colpoly {n:ℕ} (F:DP n) (i:Fin n) (t:ℂ):DP n:=
  ∑e∈F.support,MvPolynomial.monomial e (t^(deg e i)*F.coeff e)
theorem coefficient {n:ℕ} (F:DP n) (i:Fin n) (t:ℂ) (e:Labels n→₀ℕ):
    (colpoly F i t).coeff e=t^(deg e i)*F.coeff e := by
  by_cases h:e∈F.support
  · simp [colpoly,MvPolynomial.coeff_monomial,Finset.sum_ite_eq,h]
  · have z:=MvPolynomial.notMem_support_iff.mp h;simp [colpoly,MvPolynomial.coeff_monomial,Finset.sum_ite_eq,h,z]
theorem pow_factor {n:ℕ} (e:Labels n→₀ℕ) (i:Fin n) (t:ℂ):
    (∏a:Labels n,(factor i t a.2)^(e a))=t^(deg e i) := by
  rw [Fintype.prod_prod_type,Fintype.prod_bool]
  have s (b:Bool):(∏j:Fin n,(factor i t j)^e (b,j))=t^e (b,i):=by
    rw [Finset.prod_eq_single i]
    · simp [factor]
    · intro k _ h;simp [factor,h]
    · simp
  rw [s,s,deg,pow_add];ring
theorem eval_colpoly {n:ℕ} (Q:DP n) (i:Fin n) (t:ℂ) (v:Labels n→ℂ):
    MvPolynomial.eval v (colpoly Q i t)=MvPolynomial.eval (colorScale i t v) Q := by
  rw [colpoly,map_sum,MvPolynomial.eval_eq'];apply Finset.sum_congr rfl;intro e _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype e _ (fun _=>pow_zero _)]
  simp only [colorScale,mul_pow,Finset.prod_mul_distrib,pow_factor];ring
theorem color_content {n p:ℕ} {F:P n} (H:law p F) {e:Labels n→₀ℕ} (present:(restrict F).coeff e≠0)
    (i:Fin n):deg e i=p := by
  let Q:=restrict F
  have E:colpoly Q i 2=MvPolynomial.C ((2:ℂ)^p)*Q:=by
    apply MvPolynomial.funext;intro v;rw [eval_colpoly,row_law H,map_mul,MvPolynomial.eval_C]
  have ex:=congrArg (fun S:DP n=>S.coeff e) E
  change (colpoly Q i 2).coeff e=(MvPolynomial.C ((2:ℂ)^p)*Q).coeff e at ex
  rw [coefficient,MvPolynomial.coeff_C_mul] at ex
  have equality:(2:ℂ)^(deg e i)=(2:ℂ)^p:=mul_right_cancel₀ present ex
  exact Nat.pow_right_injective (a:=2) le_rfl (by exact_mod_cast equality)
theorem simultaneous_weyl {n p:ℕ} {F:P n} (H:law p F) (σ:Equiv.Perm (Fin n)) (v:Labels n→ℂ):
    MvPolynomial.eval (fun a=>v (a.1,σ a.2)) (restrict F)=MvPolynomial.eval v (restrict F) := by
  let U:=permUnitary σ
  have m (b:Bool):ABJM.bifundamental (U,U) (xcolor v b)=xcolor (fun a=>v (a.1,σ a.2)) b:=
    ABJM.perm_conjugate_diagonal σ _
  rw [evaluate,evaluate,←m false,←m true,H,unit_character,one_pow,one_mul]
end AdS4CFT3.D4FluxAnyRankDiagonalWeights
#print axioms AdS4CFT3.D4FluxAnyRankDiagonalWeights.color_content
