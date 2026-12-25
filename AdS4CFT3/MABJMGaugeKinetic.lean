import AdS4CFT3.MABJMFlavorResponse
/-! STU special-Kähler gauge couplings in the real symmetric slice.
Use the actual sections and period formula from Bobev, Min, Pilch,
arXiv:1801.03135 eqs. (3.8)-(3.11), (B.22)-(B.23).
The imaginary prepotential Hessian follows by differentiating
-2 sqrt(X0 X1 X2 X3); its diagonal is +S/(2 X_i²) and
off-diagonal is -S/(2 X_i X_j). Do not confuse that Hessian
with the period matrix that governs the physical Maxwell term. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Matrix
open scoped BigOperators

def imagHess (S:ℝ)(x:Fin 4→ℝ)(i j:Fin 4):ℝ:=
  if i=j then S/(2*x i^2) else -S/(2*x i*x j)

def contractedHess (S:ℝ)(x:Fin 4→ℝ)(i:Fin 4):ℝ:=∑ j,imagHess S x i j*x j

def periodImag (S:ℝ)(x:Fin 4→ℝ)(i j:Fin 4):ℝ:=
  -imagHess S x i j+2*contractedHess S x i*contractedHess S x j /
    (∑ k,contractedHess S x k*x k)

theorem contracted_eq (S:ℝ)(x:Fin 4→ℝ)(hx:∀i,x i≠0)(i:Fin 4):
    contractedHess S x i= -S/x i:=by
  unfold contractedHess
  have h:∀j,imagHess S x i j*x j=if i=j then S/(2*x i) else -S/(2*x i):=by
    intro j
    by_cases e:i=j
    · subst j;simp [imagHess];field_simp [hx i]
    · simp [imagHess,e];field_simp [hx i,hx j]
  simp_rw [h]
  fin_cases i <;> simp [Fin.sum_univ_four] <;> ring

theorem period_diagonal (S:ℝ)(x:Fin 4→ℝ)(hx:∀i,x i≠0)(hS:S≠0)(i j:Fin 4):
    periodImag S x i j=if i=j then -S/x i^2 else 0:=by
  unfold periodImag
  simp_rw [contracted_eq S x hx]
  have q:∀k,-S/x k*x k= -S:=by intro k;field_simp [hx k]
  simp_rw [q]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases e:i=j
  · subst j;simp [imagHess];field_simp [hx i,hS];ring
  · simp [imagHess,e];field_simp [hx i,hx j,hS];ring

def sections (t:ℝ)(i:Fin 4):ℝ:=
  if i=0 then (1-t)^3/(2*sqrt 2) else (1-t)*(1+t)^2/(2*sqrt 2)

def sectionRoot (t:ℝ):ℝ:=(1-t^2)^3/8

theorem sections_pos {t:ℝ}(h:|t|<1)(i:Fin 4):0<sections t i:=by
  have a:0<1-t:=by linarith [(abs_lt.mp h).2]
  have b:0<1+t:=by linarith [(abs_lt.mp h).1]
  unfold sections
  split <;> positivity

theorem section_root_identity {t:ℝ}(h:|t|<1):
    sqrt (∏ i:Fin 4,sections t i)=sectionRoot t:=by
  have a:0<1-t:=by linarith [(abs_lt.mp h).2]
  have b:0<1+t:=by linarith [(abs_lt.mp h).1]
  have p:0<1-t^2:=by nlinarith [mul_pos a b]
  have sp:0<sqrt (2:ℝ):=by positivity
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by unfold sectionRoot;positivity)).mp
  rw [sq_sqrt (Finset.prod_nonneg (fun i _=>(sections_pos h i).le))]
  simp [Fin.prod_univ_four,sections,sectionRoot]
  field_simp [sp.ne']
  have h2:sqrt (2:ℝ)^4=4:=by rw [show sqrt (2:ℝ)^4=(sqrt (2:ℝ)^2)^2 by ring,sq_sqrt (by norm_num)];norm_num
  -- normalize the common denominator by the known square-root identity
  ring_nf
  nlinarith [congrArg (fun z:ℝ=>z*(1-t^2)^6) h2]

theorem flavor_coupling {t:ℝ}(h:|t|<1){i:Fin 4}(hi:i≠0):
    -periodImag (sectionRoot t) (sections t) i i=(1-t)/(1+t):=by
  have a:0<1-t:=by linarith [(abs_lt.mp h).2]
  have b:0<1+t:=by linarith [(abs_lt.mp h).1]
  have p:0<1-t^2:=by nlinarith [mul_pos a b]
  rw [period_diagonal _ _ (fun i=>(sections_pos h i).ne') (by unfold sectionRoot;positivity)]
  simp [sections,hi,sectionRoot]
  field_simp [a.ne',b.ne',show sqrt (2:ℝ)≠0 by positivity]
  ring_nf
  nlinarith [congrArg (fun z:ℝ=>z*(1-t^2)^3*(1+t)) (sq_sqrt (by norm_num:(0:ℝ)≤2))]

#print axioms period_diagonal
#print axioms section_root_identity
#print axioms flavor_coupling
end AdS4CFT3.MABJM
