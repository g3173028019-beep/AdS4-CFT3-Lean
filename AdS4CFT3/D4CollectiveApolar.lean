import AdS4CFT3.D4CollectiveFlavorAction

/-! # Apolar change of basis for the determinant Ward-sum coefficients

A flavor matrix changes the polarization arguments by substitution,
not by a permutation of monomial coefficients. In the unnormalized
monomial basis, the unique contraction for which multiplication by Xᵢ
is adjoint to differentiation ∂ᵢ is weighted by the multi-factorial.
We establish transpose adjointness for *arbitrary*, including singular,
matrices without choosing roots, a Haar measure, or a metric. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveApolar
open MvPolynomial Matrix
open D4CollectiveSymmetricCore (F P H)
open D4CollectiveFlavorAction (M sub linear mix mix_eq chain)
abbrev Exp := F→₀ℕ
def mass (m : Exp) : ℂ := ∏ i,((m i).factorial:ℂ)

theorem mass_step (e : Exp) (j : F) :
    mass (e+Finsupp.single j 1)=((e j:ℂ)+1)*mass e := by
  unfold mass
  rw [Fin.prod_univ_four,Fin.prod_univ_four]
  fin_cases j <;> simp [Finsupp.single_apply,Nat.factorial_succ] <;> ring

def pair (p q : P) : ℂ := p.coeff.sum (fun e c=>mass e*c*q.coeff e)

theorem add_left (p r q : P) : pair (p+r) q=pair p q+pair r q := by
  exact Finsupp.sum_add_index' (fun _=>by simp) (fun _ _ _=>by ring)

theorem monomial_left (m : Exp) (c : ℂ) (q : P) :
    pair (monomial m c) q=mass m*c*q.coeff m := by
  exact sum_monomial_eq (by simp)

theorem constant_left (c : ℂ) (q : P) : pair (C c) q=c*q.coeff 0 := by
  change pair (monomial 0 c) q=_
  rw [monomial_left]; simp [mass]

theorem zero_left (q : P) : pair 0 q=0 := by simp [pair]

/-- Both support sets can be replaced with their finite union.
This is valid even when neither polynomial is homogeneous. -/
theorem symmetric (p q : P) : pair p q=pair q p := by
  classical
  let S := p.support ∪ q.support
  have expand (u v : P) (hu : u.support⊆S) :
      pair u v=∑ m∈S,mass m*u.coeff m*v.coeff m :=
    Finsupp.sum_of_support_subset _ hu _ (by simp)
  rw [expand p q Finset.subset_union_left,expand q p Finset.subset_union_right]
  apply Finset.sum_congr rfl; intro m _; ring

theorem add_right (p q r : P) : pair p (q+r)=pair p q+pair p r := by
  rw [symmetric,add_left,symmetric q,symmetric r]

theorem scalar_right (p q : P) (c : ℂ) : pair p (C c*q)=c*pair p q := by
  simp only [pair,Finsupp.sum,coeff_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _; ring

theorem scalar_left (p q : P) (c : ℂ) : pair (C c*p) q=c*pair p q := by
  rw [symmetric,scalar_right,symmetric q]

def observe (q : P) : P →ₗ[ℂ] ℂ where
  toFun p:=pair p q
  map_add' _ _:=add_left _ _ _
  map_smul' c p:=by rw [MvPolynomial.smul_eq_C_mul,scalar_left]; rfl

theorem sum_left {I : Type*} (s : Finset I) (f : I→P) (q : P) :
    pair (∑ i∈s,f i) q=∑ i∈s,pair (f i) q := map_sum (observe q) _ _

theorem sum_right {I : Type*} (s : Finset I) (f : I→P) (q : P) :
    pair q (∑ i∈s,f i)=∑ i∈s,pair q (f i) := by
  rw [symmetric,sum_left]; apply Finset.sum_congr rfl; intro i _; exact symmetric _ _

/-- Creation and contraction are adjoints in this bilinear pairing. -/
theorem ladder (i : F) (p q : P) : pair (p*X i) q=pair p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [← pow_one (X (R:=ℂ) i),← monomial_add_single,monomial_left,monomial_left,
      mass_step,coeff_pderiv]
    ring
  | add p r hp hr => rw [add_mul,add_left,add_left,hp,hr]

theorem constant_invariant (g : M) (p : P) : (sub g p).coeff 0=p.coeff 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,AddMonoidAlgebra.coeff_add,hp,hq,Finsupp.add_apply]
  | mul_X p i ih =>
    change constantCoeff (sub g (p*X i))=constantCoeff (p*X i)
    have gen : sub g (X i)=linear g i := aeval_X _ _
    simp [map_mul,gen,linear,mix_eq,D4CollectiveDoubleKoszul.x]

/-- Move a linear factor across the contraction. -/
theorem directional (g : M) (k : F) (p q : P) :
    pair (p*linear g k) q=∑ j,g k j*pair p (pderiv j q) := by
  rw [linear,mix_eq,Finset.mul_sum,sum_left]
  apply Finset.sum_congr rfl; intro j _
  change pair (p*(C (g k j)*X j)) q=_
  rw [show p*(C (g k j)*X j)=C (g k j)*(p*X j) by ring,scalar_left,ladder]

theorem transpose_adjoint (g : M) (p q : P) : pair (sub g p) q=pair p (sub g.transpose q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C c => simp [constant_left,constant_invariant]
  | add p r hp hr => rw [map_add,add_left,add_left,hp,hr]
  | mul_X p k ih =>
    have gen : sub g (X k)=linear g k := aeval_X _ _
    rw [map_mul,gen,directional,ladder,chain,sum_right]
    apply Finset.sum_congr rfl; intro j _
    rw [ih,mul_comm (sub _ _),scalar_right]; rfl

theorem nondegenerate {p : P} (z : ∀ q,pair p q=0) : p=0 := by
  apply MvPolynomial.ext; intro m
  have e:=z (monomial m 1)
  rw [symmetric,monomial_left,mul_one] at e
  have nonzero : mass m≠0 :=
    Finset.prod_ne_zero_iff.mpr fun i _=>by exact_mod_cast Nat.factorial_ne_zero (m i)
  change p.coeff m=0; exact (mul_eq_zero.mp e).resolve_left nonzero

/-- For a homogeneous test symbol the finite support formula is
identical to the actual sum over all fixed-degree color polarizations. -/
theorem fixed_degree {d : ℕ} (p : H d) (q : P)
    [Fintype {m : Exp //m.degree=d}] :
    pair p.1 q=∑ m : {m : Exp //m.degree=d},mass m.1*p.1.coeff m.1*q.coeff m.1 := by
  classical
  let S := Finset.univ.map (Function.Embedding.subtype fun m:Exp=>m.degree=d)
  have spec (m : Exp) : m∈S ↔ m.degree=d := by simp [S]
  have contain : p.1.support⊆S := by
    intro m hm; apply (spec _).mpr; rw [Finsupp.degree_eq_weight_one]
    exact p.2 (Finsupp.mem_support_iff.mp hm)
  exact (Finsupp.sum_of_support_subset _ contain _ (by simp)).trans
    (Finset.sum_subtype S spec (fun m=>mass m*p.1.coeff m*q.coeff m))

end AdS4CFT3.D4CollectiveApolar
#print axioms AdS4CFT3.D4CollectiveApolar.transpose_adjoint
#print axioms AdS4CFT3.D4CollectiveApolar.nondegenerate
