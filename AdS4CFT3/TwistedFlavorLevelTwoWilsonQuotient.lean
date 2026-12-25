import AdS4CFT3.TwistedFlavorLevelTwoWilsonSpectrum
import Mathlib.LinearAlgebra.Lagrange
/-! # Full localized Wilson evaluation algebra in the equal rank-two fixture
Polynomial insertions coincide on the complete physical Weyl support
exactly modulo W⁵+12W³+48W. Every protected function on the five
isolated vacua has one representative of degree at most four. This
is the semisimple evaluation algebra of localized Wilson functions,
not an assertion about off-shell operators in the microscopic theory. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
open Complex Finset Set Polynomial Abelian Physical DoubleCover

local instance orbitCount :Fintype EqualOrbit:=@Fintype.ofFinite _ (finite_support (by decide:0<2) (phase_nz equal_phase))

def wilsonRelation :Polynomial ℂ:=X^5+12*X^3+48*X
theorem relation_monic :wilsonRelation.Monic:=by
  apply monic_of_natDegree_le_of_coeff_eq_one 5
  · unfold wilsonRelation;compute_degree
  · simp [wilsonRelation,show (12:Polynomial ℂ)=C (12:ℂ) by rw [C_ofNat],show (48:Polynomial ℂ)=C (48:ℂ) by rw [C_ofNat],coeff_X_pow]
theorem relation_degree :wilsonRelation.degree=5:=by
  apply (degree_eq_iff_natDegree_eq relation_monic.ne_zero).mpr;unfold wilsonRelation;compute_degree <;>norm_num
theorem relation_vanishes (o:EqualOrbit):wilsonRelation.eval (W o)=0:=by
  simp only [wilsonRelation,eval_add,eval_pow,eval_X,eval_mul,eval_ofNat]
  linear_combination (actual_two_node_ring_relation o).1

theorem five_node_interpolation (values:EqualOrbit→ℂ):
    ∃!P:Polynomial ℂ,P.degree<5 ∧ ∀q,P.eval (W q)=values q:=by
  let S:Finset EqualOrbit:=univ
  have size:S.card=5:=by
    change (univ:Finset EqualOrbit).card=5
    rw [card_univ,←Nat.card_eq_fintype_card];exact exactly_five_orbits
  have node:Set.InjOn W (↑S:Set EqualOrbit):=actual_wilson_separates.injOn
  refine ⟨Lagrange.interpolate S W values,⟨?_,?_⟩,?_⟩
  · have x:=Lagrange.degree_interpolate_lt values node;rw [size] at x;exact x
  · exact fun q=>Lagrange.eval_interpolate_at_node values node (mem_univ q)
  · intro P p;apply Lagrange.eq_interpolate_of_eval_eq values node
    · rw [size];exact p.1
    · exact fun i _=>p.2 i

theorem genuine_wilson_ideal (P:Polynomial ℂ):
    (∀o:EqualOrbit,P.eval (W o)=0) ↔ wilsonRelation∣P:=by
  constructor
  · intro pos
    apply (modByMonic_eq_zero_iff_dvd relation_monic).mp
    obtain ⟨g,_,uniq⟩:=five_node_interpolation (fun _=>0)
    have rem:(P %ₘ wilsonRelation).degree<5:=by rw [←relation_degree];exact degree_modByMonic_lt P relation_monic
    have rr(o:EqualOrbit):(P %ₘ wilsonRelation).eval (W o)=0:=by
      rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,relation_vanishes,pos,zero_mul,sub_zero]
    exact (uniq _ ⟨rem,rr⟩).trans (uniq 0 ⟨by change (⊥:WithBot ℕ)<((5:ℕ):WithBot ℕ);exact WithBot.bot_lt_coe _,fun _=>eval_zero⟩).symm
  · rintro ⟨f,rfl⟩ o;rw [eval_mul,relation_vanishes,zero_mul]

theorem equal_insertions_iff (P Q:Polynomial ℂ):
    (∀o:EqualOrbit,P.eval (W o)=Q.eval (W o)) ↔ wilsonRelation∣P-Q:=by
  rw [←genuine_wilson_ideal];simp only [eval_sub,sub_eq_zero]

/-- Ring multiplication really is pointwise multiplication on the
physical roots. Surjectivity and the principal kernel therefore
identify the quotient with the entire five-component algebra. -/
def evalOnVacua :Polynomial ℂ→+*(EqualOrbit→ℂ):=RingHom.pi (fun o:EqualOrbit=>Polynomial.evalRingHom (W o))
theorem eval_surjective :Function.Surjective evalOnVacua:=by
  intro f;obtain ⟨p,⟨_,h⟩,_⟩:=five_node_interpolation f;exact ⟨p,_root_.funext h⟩
theorem eval_kernel :RingHom.ker evalOnVacua=Ideal.span ({wilsonRelation}:Set (Polynomial ℂ)):=by
  ext p
  rw [Ideal.mem_span_singleton,RingHom.mem_ker]
  change (fun o:EqualOrbit=>p.eval (W o))=0 ↔ wilsonRelation∣p
  rw [←genuine_wilson_ideal];exact funext_iff

#print axioms five_node_interpolation
#print axioms genuine_wilson_ideal
#print axioms eval_kernel
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
