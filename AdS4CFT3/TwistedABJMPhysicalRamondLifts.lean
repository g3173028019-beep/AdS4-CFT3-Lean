import AdS4CFT3.TwistedABJMQuotientGaugeFactor
/-! # Exact physical half-lift and integer-flux localized orbital term
The four Ramond factors use actual square-root holonomy ratios
and the chosen half-fugacities. On the standard positive
chemical-angle lift the product of those half-fugacities is −1.
The resulting signed universal genus-three term is exactly the
repository's original physical handle, including its Cartan
factor and (-1)^(N²). This exposes the unsquared gauge factor
for arbitrary integral magnetic twists and genera without
inventing a half-integral universal flux. -/
noncomputable section
open scoped Classical Matrix Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N:ℕ}

def PhysicalHalfLift(Y H:Flavors):Prop:=(∀a,H a^2=Y a)∧∏a:Fin 4,H a= -1

def physicalHalfRatio(H:Flavors)(p q:ℂ)(a:Fin 4):ℂ:=
  if a.val<2 then H a*(p/q) else H a*(q/p)
def liftedRamond(H:Flavors)(p q:ℂ)(a:Fin 4):ℂ:=
  let s:=physicalHalfRatio H p q a
  s/(1-s^2)
def liftedMatterProducts(H:Flavors)(p q:Fin N→ℂ)(a:Fin 4):ℂ:=
  ∏i:Fin N,∏j:Fin N,liftedRamond H (p i) (q j) a

def actualAllGenusLiftedTerm(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)(Y H:Flavors)
    (z:CoeffPoint N)(p q:Fin N→ℂ):ℂ:=
  (physicalGaugeFactor k τ Y z)^((g:ℤ)-1)*
    ∏a:Fin 4,(liftedMatterProducts H p q a)^(1-(g:ℤ)-n a)

theorem half_lift_nonzero {Y H:Flavors}(L:PhysicalHalfLift Y H)(a:Fin 4):H a≠0:=by
  have P:(∏a:Fin 4,H a)≠0:=by rw [L.2];norm_num
  exact prod_ne_zero_iff.mp P a (mem_univ _)

theorem physical_halfRatio_square {Y H:Flavors}(L:PhysicalHalfLift Y H)
    {p q x y:ℂ}(P:p^2=x)(Q:q^2=y)(a:Fin 4):
    (physicalHalfRatio H p q a)^2=if a.val<2 then Y a*(x/y) else Y a*(y/x):=by
  unfold physicalHalfRatio
  split_ifs <;>rw [mul_pow,div_pow,L.1,P,Q]

theorem physical_halfRatio_product {Y H:Flavors}(L:PhysicalHalfLift Y H)
    {p q:ℂ}(np:p≠0)(nq:q≠0):
    (∏a:Fin 4,physicalHalfRatio H p q a)= -1:=by
  have E:=L.2
  rw [Fin.prod_univ_four] at E
  rw [Fin.prod_univ_four]
  change H 0*(p/q)*(H 1*(p/q))*(H 2*(q/p))*(H 3*(q/p))= -1
  field_simp [np,nq]
  linear_combination E

theorem lifted_pair_divisor_product {Y H:Flavors}(L:PhysicalHalfLift Y H)
    {p q x y:ℂ}(P:p^2=x)(Q:q^2=y)(nx:x≠0)(nz:y≠0):
    (∏a:Fin 4,(1-(physicalHalfRatio H p q a)^2))=
      fourChirals Y x y/(x*y)^2:=by
  simp_rw [physical_halfRatio_square L P Q]
  rw [Fin.prod_univ_four]
  change (1-Y 0*(x/y))*(1-Y 1*(x/y))*(1-Y 2*(y/x))*(1-Y 3*(y/x))=_
  unfold fourChirals
  field_simp [nx,nz] <;> ring

theorem lifted_pair_inverse_product {Y H:Flavors}(L:PhysicalHalfLift Y H)
    {p q x y:ℂ}(P:p^2=x)(Q:q^2=y)(nx:x≠0)(nz:y≠0):
    (∏a:Fin 4,(liftedRamond H p q a)⁻¹)= -(fourChirals Y x y/(x*y)^2):=by
  have np:p≠0:=by intro E;apply nx;rw [←P,E,zero_pow (by decide)]
  have nq:q≠0:=by intro E;apply nz;rw [←Q,E,zero_pow (by decide)]
  unfold liftedRamond
  simp only [inv_div,prod_div_distrib]
  rw [lifted_pair_divisor_product L P Q nx nz,physical_halfRatio_product L np nq,div_neg,div_one]

theorem lifted_pair_nonzero {Y H:Flavors}(L:PhysicalHalfLift Y H)
    {p q x y:ℂ}(P:p^2=x)(Q:q^2=y)(nx:x≠0)(nz:y≠0)
    (R:regularEdge Y x y)(a:Fin 4):liftedRamond H p q a≠0:=by
  have np:p≠0:=by intro E;apply nx;rw [←P,E,zero_pow (by decide)]
  have nq:q≠0:=by intro E;apply nz;rw [←Q,E,zero_pow (by decide)]
  have both:∏b:Fin 4,(1-(physicalHalfRatio H p q b)^2)≠0:=by
    rw [lifted_pair_divisor_product L P Q nx nz]
    apply div_ne_zero _ (pow_ne_zero _ (mul_ne_zero nx nz))
    have E:fourChirals Y x y=edgeNum Y x y*edgeDen Y x y:=by unfold fourChirals edgeNum edgeDen;ring
    rw [E];exact mul_ne_zero R.1 R.2
  unfold liftedRamond
  have hn:physicalHalfRatio H p q a≠0:=by
    unfold physicalHalfRatio
    split_ifs <;>exact mul_ne_zero (half_lift_nonzero L a) (div_ne_zero (by assumption) (by assumption))
  exact div_ne_zero hn (prod_ne_zero_iff.mp both a (mem_univ a))

theorem full_pair_cartan_square (x y:Fin N→ℂ):
    (∏i:Fin N,∏j:Fin N,(x i*y j)^2)=(cartanWeight x y)^2:=by
  calc
    _=(∏i:Fin N,(x i)^(2*N))*(∏j:Fin N,(y j)^(2*N)):=by
      simp only [mul_pow,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul]
      rw [←Finset.prod_pow];simp only [←pow_mul]
    _=_:=by
      simp only [cartanWeight,Fintype.card_fin,mul_pow,prod_mul_distrib,←Finset.prod_pow,←pow_mul]
      rw [Nat.mul_comm 2 N]

theorem lifted_matter_inverse_product {Y H:Flavors}(L:PhysicalHalfLift Y H)
    (x y p q:Fin N→ℂ)(P:∀i,p i^2=x i)(Q:∀j,q j^2=y j)
    (nx:∀i,x i≠0)(nz:∀j,y j≠0):
    (∏a:Fin 4,(liftedMatterProducts H p q a)^(-1:ℤ))=
      (-1:ℂ)^(N*N)*chiralNumerator Y x y/(cartanWeight x y)^2:=by
  simp only [zpow_neg_one,liftedMatterProducts,←prod_inv_distrib]
  have E:(∏a:Fin 4,∏i:Fin N,∏j:Fin N,(liftedRamond H (p i) (q j) a)⁻¹)=
      ∏i:Fin N,∏j:Fin N,∏a:Fin 4,(liftedRamond H (p i) (q j) a)⁻¹:=by
    rw [Finset.prod_comm]
    apply prod_congr rfl;intro i _;rw [Finset.prod_comm]
  rw [E]
  simp_rw [lifted_pair_inverse_product L (P _) (Q _) (nx _) (nz _)]
  simp only [prod_neg,card_univ,Fintype.card_fin,prod_mul_distrib,prod_const,←pow_mul,prod_div_distrib]
  rw [full_pair_cartan_square]
  unfold chiralNumerator
  ring

theorem actual_universal_lifted_term_is_original_handle {k:ℕ}{τ:ℂ}{Y H:Flavors}
    (L:PhysicalHalfLift Y H)(z:CoeffPoint N)(p q:Fin N→ℂ)
    (P:∀i,p i^2=lowerTuple z i)(Q:∀j,q j^2=upperTuple z j)
    (nx:∀i,lowerTuple z i≠0)(nz:∀j,upperTuple z j≠0):
    actualAllGenusLiftedTerm 3 (fun _=>-1) k τ Y H z p q=
      handleElement k τ Y (lowerTuple z) (upperTuple z):=by
  unfold actualAllGenusLiftedTerm
  have g:((3:ℕ):ℤ)-1=2:=by norm_num
  have f:(1-((3:ℕ):ℤ)-(-1):ℤ)= -1:=by norm_num
  rw [g]
  rw [show (physicalGaugeFactor k τ Y z)^(2:ℤ)=(physicalGaugeFactor k τ Y z)^2 by norm_num]
  change (physicalGaugeFactor k τ Y z)^2*(∏a:Fin 4,(liftedMatterProducts H p q a)^(-1:ℤ))=_
  rw [lifted_matter_inverse_product L _ _ _ _ P Q nx nz]
  unfold physicalGaugeFactor handleElement fullDenominator
  simp only [Fintype.card_fin,Nat.pow_two]
  rw [div_pow,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms actual_universal_lifted_term_is_original_handle
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
