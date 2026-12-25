import AdS4CFT3.TwistedBetheFinite
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Field.GeomSum
/-! # The complete rank-one genus-three abelian Bethe sum at any CS level
We enumerate the regular Cartan solutions by their ratio and all centre
lifts, with their actual multiplicities. Singular ratios have zero residue
in the continuous specialization. The result is an explicit finite example;
it is not a large-N argument. -/
noncomputable section
namespace AdS4CFT3.Twisted.FiniteBethe
open Complex Finset Polynomial
def regular (z:ℂ):Prop:=1-I*z≠0 ∧ 1+I*z≠0
private theorem factor (z:ℂ):(1-I*z)*(1+I*z)=1+z^2:=by
  linear_combination (-z^2)*Complex.I_sq
theorem hyper_ne {z:ℂ}(h:regular z):hyper z≠0:=
  div_ne_zero (pow_ne_zero _ h.1) (pow_ne_zero _ h.2)
def ratioVacua (k:ℕ)(z:ℂ):Finset ℂ:=nthRootsFinset k (1/hyper z)
theorem lifts_card {k:ℕ}(hk:0<k){z:ℂ}(hz:regular z):(ratioVacua k z).card=k:=by
  classical
  have hw:=Complex.isPrimitiveRoot_exp k hk.ne'
  have hd:1/hyper z≠0:=by exact one_div_ne_zero (hyper_ne hz)
  rw [ratioVacua,nthRootsFinset_def,Multiset.toFinset_card_of_nodup (hw.nthRoots_nodup hd),
    hw.card_nthRoots,if_pos (IsAlgClosed.exists_pow_nat_eq _ hk)]
theorem lifts_equations {k:ℕ}(hk:0<k){x z:ℂ}(hz:regular z)(hu:z^k=1):
    x∈ratioVacua k z ↔ x≠0 ∧ IsRoot hyper k x (x*z):=by
  rw [ratioVacua,mem_nthRootsFinset hk]
  constructor
  · intro hw
    have hx:x≠0:=by intro h;rw [h,zero_pow hk.ne'] at hw;exact (one_div_ne_zero (hyper_ne hz)) hw.symm
    refine ⟨hx,(diagonal_factorization _ _ hx).2 ?_⟩
    rw [show x*z/x=z by field_simp [hx]];refine ⟨?_,hu⟩
    unfold F;rw [show x*z/x=z by field_simp [hx],hw];field_simp [hyper_ne hz]
  · rintro ⟨hx,h⟩;have hh:=h.1;unfold F at hh
    rw [show x*z/x=z by field_simp [hx]] at hh
    exact (eq_div_iff (hyper_ne hz)).2 hh
/-- Each BAE point determines one and only one fundamental ratio label. -/
theorem unique_ratio_label {k:ℕ}(hk:0<k){x y:ℂ}(hx:x≠0)(hb:IsRoot hyper k x y):
    let w:=Complex.exp (2*Real.pi*I/k)
    ∃!j:Fin k,w^j.val=y/x:=by
  dsimp only;haveI:NeZero k:=⟨hk.ne'⟩
  have hw:=Complex.isPrimitiveRoot_exp k hk.ne'
  obtain ⟨j,hj,hz⟩:=hw.eq_pow_of_pow_eq_one ((diagonal_factorization _ _ hx).1 hb).2
  exact ⟨⟨j,hj⟩,hz,fun i hi=>Fin.ext (hw.pow_inj i.isLt hj (hi.trans hz.symm))⟩
/-- Recombination of the four equal-pair square roots after raising the
handle to the power −2. This formula is polynomial on the excluded ratios. -/
def residue (k:ℕ)(x y:ℂ):ℂ:= -((k:ℂ)^2*(y-I*x)*(x-I*y)/(x*y))^2
theorem paired_roots {q a b x y:ℂ}{k:ℕ}(hq:q^2=I)(ha:a^2=y-I*x)(hb:b^2=x-I*y):
    q^4*((x*y/((k:ℂ)^2*a^2*b^2))⁻¹)^2=residue k x y:=by
  rw [show q^4=(q^2)^2 by ring,hq,Complex.I_sq,ha,hb,inv_div];unfold residue;ring
def character (z:ℂ):ℂ:=(z+z⁻¹)^2
theorem ratio_residue {x z:ℂ}(hx:x≠0)(hz:z≠0)(k:ℕ):
    residue k x (x*z)=(k:ℂ)^4*character z:=by
  have hid:(x*z-I*x)*(x-I*(x*z))= -I*x^2*(1+z^2):=by
    linear_combination x^2*z*Complex.I_sq
  unfold residue character
  rw [show (k:ℂ)^2*(x*z-I*x)*(x-I*(x*z))=(k:ℂ)^2*((x*z-I*x)*(x-I*(x*z))) by ring,hid]
  field_simp [hx,hz];ring_nf;norm_num [Complex.I_sq] <;>ring
private theorem vanishes {z:ℂ}(hz:z≠0)(h:¬regular z):character z=0:=by
  have hh:(1-I*z)*(1+I*z)=0:=by
    unfold regular at h;push Not at h;by_cases h1:1-I*z=0
    · rw [h1,zero_mul]
    · rw [h h1,mul_zero]
  rw [factor] at hh;unfold character
  rw [show z+z⁻¹=0 by field_simp [hz];linear_combination hh];norm_num
open scoped Classical in
def fibreSum (k:ℕ)(z:ℂ):ℂ:=
  if regular z then ∑x∈ratioVacua k z,residue k x (x*z) else 0
theorem fibre_sum {k:ℕ}(hk:0<k){z:ℂ}(hz:z≠0):
    fibreSum k z=(k:ℂ)^5*character z:=by
  classical
  unfold fibreSum;split_ifs with h
  · trans ∑x∈ratioVacua k z,(k:ℂ)^4*character z
    · apply Finset.sum_congr rfl;intro x hx
      exact ratio_residue (ne_zero_of_mem_nthRootsFinset (one_div_ne_zero (hyper_ne h)) hx) hz _
    · simp only [Finset.sum_const,lifts_card hk h,nsmul_eq_mul];ring
  · rw [vanishes hz h,mul_zero]
def finiteGenus3 (k:ℕ):ℂ:=∑j∈Finset.range k,fibreSum k (Complex.exp (2*Real.pi*I/k)^j)
private theorem gsum {k:ℕ}{b:ℂ}(hb:b^k=1):∑j∈Finset.range k,b^j=if b=1 then (k:ℂ) else 0:=by
  classical
  split_ifs with h
  · simp [h]
  · rw [geom_sum_eq h,hb,sub_self,zero_div]
private theorem unity_char {k:ℕ}(hk:0<k){w:ℂ}(hw:IsPrimitiveRoot w k):
    ∑j∈Finset.range k,character (w^j)=if k∣2 then 4*(k:ℂ) else 2*(k:ℂ):=by
  classical
  have hne:w≠0:=by intro hh;have H:=hw.pow_eq_one;rw [hh,zero_pow hk.ne'] at H;exact zero_ne_one H
  have hb:(w^2)^k=1:=by rw [←pow_mul, mul_comm, pow_mul,hw.pow_eq_one,one_pow]
  have hi:((w^2)⁻¹)^k=1:=by rw [inv_pow, hb, inv_one]
  have ch (j:ℕ):character (w^j)=(w^2)^j+2+((w^2)⁻¹)^j:=by
    unfold character;rw [inv_pow,←pow_mul,show 2*j=j*2 by omega,pow_mul]
    field_simp [pow_ne_zero j hne] <;>ring
  simp_rw [ch];rw [Finset.sum_add_distrib,Finset.sum_add_distrib,gsum hb,gsum hi,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  by_cases h:k∣2
  · have e: w^2=1:=(hw.pow_eq_one_iff_dvd 2).2 h;simp [e,h];ring
  · have e: w^2≠1:=fun H=>h ((hw.pow_eq_one_iff_dvd 2).1 H);simp [e,inv_eq_one,h];ring
theorem finite_genus_three_all_levels {k:ℕ}(hk:0<k):
    finiteGenus3 k=if k∣2 then 4*(k:ℂ)^6 else 2*(k:ℂ)^6:=by
  classical
  unfold finiteGenus3;simp_rw [fibre_sum hk (pow_ne_zero _ (Complex.exp_ne_zero _))]
  rw [←Finset.mul_sum,unity_char hk (Complex.isPrimitiveRoot_exp k hk.ne')]
  split_ifs <;>ring
#print axioms unique_ratio_label
#print axioms finite_genus_three_all_levels
end AdS4CFT3.Twisted.FiniteBethe

