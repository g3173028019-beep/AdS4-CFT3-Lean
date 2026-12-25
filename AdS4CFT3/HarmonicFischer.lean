import AdS4CFT3.AngularPizzetti
import AdS4CFT3.HarmonicAdjoint
/-! Exact round-lens Hilbert Gram matrix on an entire harmonic
bidegree. All off-diagonal trace contractions cancel, leaving the
canonical *independently defined* diagonal bosonic Fischer pairing, with
a dimension- and degree-dependent scalar. -/
noncomputable section
namespace AdS4CFT3.HarmonicFischer
open ABJM MvPolynomial Gravity HarmonicNorm MeasureTheory
open scoped ComplexConjugate
abbrev P:=MixedPolynomial

def factorial (e:MixedExp):ℂ:=∏ j,(e j).factorial
def form (q:P):P→ₗ[ℂ]ℂ:=(Finsupp.linearCombination ℂ (fun e:MixedExp=>factorial e * conj (q.coeff e))).comp
  (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

theorem monomial_form (q:P) (e:MixedExp) (c:ℂ):form q (monomial e c)=c*factorial e*conj (q.coeff e):=by
  change Finsupp.linearCombination ℂ _ (Finsupp.single e c)=_
  rw [Finsupp.linearCombination_single];change c*(_*_)=_;ring

theorem explicit (p q:P):form q p=∑ e∈p.support,p.coeff e*factorial e*conj (q.coeff e):=by
  conv_lhs => rw [p.as_sum,map_sum]
  apply Finset.sum_congr rfl;intro e _;rw [monomial_form]

theorem derivative_monomial (q:P) (e:MixedExp) (c:ℂ) (i:MixedIndex):
    form (pderiv i q) (pderiv i (monomial e c))=(e i:ℂ)*form q (monomial e c):=by
  classical
  rw [pderiv_monomial,monomial_form,monomial_form,coeff_pderiv]
  by_cases hz:e i=0
  · simp [hz]
  have hp:0<e i:=Nat.pos_of_ne_zero hz
  have le:Finsupp.single i 1≤e:=by intro j;by_cases he:j=i <;> simp [Finsupp.single_apply,he,eq_comm] <;> omega
  have hs:(e-Finsupp.single i 1:MixedExp) i+1=e i:=by simp only [Finsupp.tsub_apply,Finsupp.single_eq_same];omega
  have hsc:((e-Finsupp.single i 1:MixedExp) i:ℂ)+1=(e i:ℂ):=by exact_mod_cast hs
  have fac:factorial e=(e i:ℂ)*factorial (e-Finsupp.single i 1:MixedExp):=by
    have z (j:MixedIndex):(e-Finsupp.single i 1:MixedExp) j=if j=i then e j-1 else e j:=by
      by_cases he:j=i
      · subst j;simp
      · simp [Finsupp.single_apply,he,Ne.symm he]
    simp only [factorial,z]
    exact_mod_cast AngularPizzetti.fact_lower (fun j=>e j) i hp
  rw [tsub_add_cancel_of_le le,hsc,fac,map_mul];simp only [map_natCast];ring

theorem derivative_sum {n:ℕ} {p:P} (hp:p.IsHomogeneous n) (q:P):
    (∑ i:MixedIndex,form (pderiv i q) (pderiv i p))=(n:ℂ)*form q p:=by
  classical
  calc
    _=∑ i:MixedIndex,∑ e∈p.support,form (pderiv i q) (pderiv i (monomial e (p.coeff e))):=by
      apply Finset.sum_congr rfl;intro i _;conv_lhs=>rw [p.as_sum,map_sum,map_sum]
    _=∑ e∈p.support,(n:ℂ)*form q (monomial e (p.coeff e)):=by
      rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro e he
      simp_rw [derivative_monomial];rw [←Finset.sum_mul]
      have hd:e.degree=n:=by rw [Finsupp.degree_eq_weight_one];exact hp (mem_support_iff.mp he)
      rw [Finsupp.degree_eq_sum] at hd
      have hdc:(∑ i:MixedIndex,(e i:ℂ))=(n:ℂ):=by exact_mod_cast hd
      rw [hdc]
    _=_:=by rw [←Finset.mul_sum];congr 1;conv_rhs=>rw [p.as_sum,map_sum]

def gram (p q:P):ℂ:=AngularPizzetti.mean (p*HarmonicAdjoint.sharp q)

theorem gram_rec {p q:P} {n:ℕ} (h:p.IsHomogeneous n) (g:q.IsHomogeneous n) (hp:mixedTrace p=0) (hq:mixedTrace q=0):
    ((n:ℂ)*(n+3))*gram p q=∑ i:MixedIndex, gram (pderiv i p) (pderiv i q):=by
  calc
    _=AngularPizzetti.mean (mixedTrace (p*HarmonicAdjoint.sharp q)):=(AngularPizzetti.trace_homogeneous (h.mul (HarmonicAdjoint.homogeneous g))).symm
    _=_:=by rw [HarmonicAdjoint.harmonic_product hp hq,map_sum];rfl

theorem constant (c d:ℂ):gram (C c) (C d)=c*conj d ∧ form (C d) (C c)=c*conj d:=by
  have e:HarmonicAdjoint.sharp (C d)=C (conj d):=by simp [HarmonicAdjoint.sharp,Complex.star_def]
  have h0 (u:ℂ):AngularPizzetti.mean (C u)=u:=by
    rw [show (C u:P)=monomial 0 u from rfl,AngularPizzetti.monomial_mean]
    have eq:leftExp 0=rightExp 0:=rfl
    rw [AngularPizzetti.kernel,if_pos eq];norm_num [leftExp,moment,weight,multiFact]
  constructor
  · rw [gram,e,←map_mul,h0]
  · rw [show (C c:P)=monomial 0 c from rfl,monomial_form]
    simp [factorial]

/-- The Fischer-Gaussian pairing divided by the exact sphere radial
factor. Proved for *all* degree-n harmonic polynomials, not just highest
weights, bipartite monomials, or fixed Hopf charge. -/
theorem spherical (n:ℕ) (p q:P) (h:p.IsHomogeneous n) (g:q.IsHomogeneous n) (hp:mixedTrace p=0) (hq:mixedTrace q=0):
    ((n+3).factorial:ℂ)*gram p q=6*form q p:=by
  induction n generalizing p q with
  | zero =>
    obtain ⟨c,pc⟩:∃ c:ℂ,p=C c:=⟨p.coeff 0,totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous MixedIndex).mpr h)⟩
    obtain ⟨d,qd⟩:∃ d:ℂ,q=C d:=⟨q.coeff 0,totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous MixedIndex).mpr g)⟩
    rw [pc,qd,(constant c d).1,(constant c d).2];norm_num
  | succ n ih =>
    have hi (i:MixedIndex):((n+3).factorial:ℂ)*gram (pderiv i p) (pderiv i q)=6*form (pderiv i q) (pderiv i p):=
      ih _ _ h.pderiv g.pderiv (by rw [HarmonicAdjoint.trace_deriv,hp,map_zero]) (by rw [HarmonicAdjoint.trace_deriv,hq,map_zero])
    have e:=Finset.sum_congr rfl (fun i (_:i∈(Finset.univ:Finset MixedIndex))=>hi i)
    rw [←Finset.mul_sum,←Finset.mul_sum,←gram_rec h g hp hq,derivative_sum h q] at e
    have he:((n+1+3).factorial:ℂ)=((n+1:ℂ)+3)*((n+3).factorial:ℂ):=by
      rw [show n+1+3=n+3+1 by omega,Nat.factorial_succ];push_cast;ring
    rw [he];apply mul_left_cancel₀ (show (n:ℂ)+1≠0 by exact_mod_cast (Nat.succ_ne_zero n))
    push_cast at e;linear_combination e

/-- Physical quotient probability integral in any orbifold-invariant
bidegree; RHS has only *same-exponent* contractions. -/
theorem lens {k:ℕ} [NeZero k] {a b:ℕ} (p q:invariantBiforms k a b):
    (∫ x,mixedLensRestriction k a b p x*conj (mixedLensRestriction k a b q x) ∂lensProbability k)=
    (6/((a+b+3).factorial:ℂ))*∑ e∈p.val.val.val.support,p.val.val.val.coeff e*factorial e*conj (q.val.val.val.coeff e):=by
  rw [probability_pullback k (fun x=>mixedLensRestriction k a b p x*conj (mixedLensRestriction k a b q x)) ((mixedRestriction_measurable p).mul (Complex.continuous_conj.measurable.comp (mixedRestriction_measurable q)))]
  change sphereMean (fun s:SevenSphere=>mixedEval (fun j=>s.val j) p.val.val.val * conj (mixedEval (fun j=>s.val j) q.val.val.val))=_
  have ge:gram p.val.val.val q.val.val.val=sphereMean (fun s:SevenSphere=>mixedEval (fun j=>s.val j) p.val.val.val * conj (mixedEval (fun j=>s.val j) q.val.val.val)):=by
    rw [gram,←AngularPizzetti.integral];apply congrArg sphereMean;funext s
    change eval _ (p.val.val.val*HarmonicAdjoint.sharp q.val.val.val)=_
    rw [map_mul];rw [←HarmonicAdjoint.eval_sharp];rfl
  rw [←ge,←explicit]
  have e:=spherical (a+b) _ _ (biform_homogeneous p.val.val.property) (biform_homogeneous q.val.val.property) p.val.property q.val.property
  have hn:((a+b+3).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero _
  field_simp;linear_combination e

end AdS4CFT3.HarmonicFischer
#print axioms AdS4CFT3.HarmonicFischer.lens

