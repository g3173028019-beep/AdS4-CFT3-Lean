import AdS4CFT3.TwistedABJMReciprocalMagneticPhase
import AdS4CFT3.TwistedABJMGeneralMagneticCoefficientReduction
/-! # Actual compact Ramond flux sign with arbitrary integral lift choices
The half-fugacity signs of the reciprocal pairs are fixed by the
physical chemical potentials (not a chosen square-root sign per
vacuum). On real additive holonomies and chemical potentials the
conjugate Ramond factors have the exact opposite-or-equal sign
deduced from those chemical lifts. For an even projected magnetic
charge, every gauge pair contributes a positive real number times
one fixed phase. All finite sums of the corresponding physical
orbits inherit the phase-coherent norm identity from their universal
weights; there is no new assumption of a generic-phase full sum. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.MagneticLattice
open Finset Complex

def realHalf (v:ℝ):ℂ:=Complex.exp (Complex.I*(v:ℂ)/2)
def physicalPairLift (A:Fin 4→ℝ)(i j:Fin 4):ℂ:=realHalf (A i+A j)

theorem realHalf_ne_zero (v:ℝ):realHalf v≠0:=Complex.exp_ne_zero _
theorem realHalf_norm (v:ℝ):‖realHalf v‖=1:=by
  simp [realHalf,Complex.norm_exp,Complex.mul_re,Complex.div_re]
theorem realHalf_add (u v:ℝ):realHalf (u+v)=realHalf u*realHalf v:=by
  unfold realHalf;rw [Complex.ofReal_add,←Complex.exp_add];congr 1;ring
theorem realHalf_square (v:ℝ):realHalf v^2=Complex.exp (Complex.I*(v:ℂ)):=by
  rw [realHalf,pow_two,←Complex.exp_add];congr 1;ring

theorem real_ramond_matches_half (v:ℝ):ramondWeight (v:ℂ)=halfRamond (realHalf v):=by
  rw [halfRamond,ramondWeight,realHalf_square];rfl

theorem paired_physical_weights (A:Fin 4→ℝ)(v:ℝ)(e₁ e₂:Fin 2)
    (L₁:physicalPairLift A 0 2=(-1:ℂ)^e₁.val)
    (L₂:physicalPairLift A 1 3=(-1:ℂ)^e₂.val)
    (R:∀a,1-Complex.exp (Complex.I*((chirality a:ℂ)*(v:ℂ)+(A a:ℂ)))≠0):
    let u:=realHalf (v+A 0);let w:=realHalf (v+A 1)
    physicalWeight (fun a=>(A a:ℂ)) (v:ℂ)=
      pairedRamondWeights (halfRamond u) (halfRamond w) (-((-1:ℂ)^e₁.val)) (-((-1:ℂ)^e₂.val)):=by
  let u:=realHalf (v+A 0);let w:=realHalf (v+A 1)
  have h₂:realHalf (-v+A 2)=(-1:ℂ)^e₁.val*u⁻¹:=by
    have E:u*realHalf (-v+A 2)=(-1:ℂ)^e₁.val:=by
      unfold u;rw [←realHalf_add,show (v+A 0)+(-v+A 2)=A 0+A 2 by ring];exact L₁
    rw [←E];field_simp [realHalf_ne_zero];exact (div_self (realHalf_ne_zero _)).symm
  have h₃:realHalf (-v+A 3)=(-1:ℂ)^e₂.val*w⁻¹:=by
    have E:w*realHalf (-v+A 3)=(-1:ℂ)^e₂.val:=by
      unfold w;rw [←realHalf_add,show (v+A 1)+(-v+A 3)=A 1+A 3 by ring];exact L₂
    rw [←E];field_simp [realHalf_ne_zero];exact (div_self (realHalf_ne_zero _)).symm
  have uR:1-u^2≠0:=by unfold u;rw [realHalf_square,Complex.ofReal_add];simpa [chirality] using R 0
  have wR:1-w^2≠0:=by unfold w;rw [realHalf_square,Complex.ofReal_add];simpa [chirality] using R 1
  have E:=paired_halfRamond_lift_identity (realHalf_ne_zero (v+A 0)) (realHalf_ne_zero (v+A 1)) uR wR e₁ e₂
  change (![halfRamond u,halfRamond w,halfRamond ((-1:ℂ)^e₁.val*u⁻¹),halfRamond ((-1:ℂ)^e₂.val*w⁻¹)])=
    pairedRamondWeights (halfRamond u) (halfRamond w) (-((-1:ℂ)^e₁.val)) (-((-1:ℂ)^e₂.val)) at E
  change physicalWeight (fun a=>(A a:ℂ)) (v:ℂ)=pairedRamondWeights (halfRamond u) (halfRamond w)
    (-((-1:ℂ)^e₁.val)) (-((-1:ℂ)^e₂.val))
  rw [←E]
  funext a;fin_cases a
  · change ramondWeight ((1:ℂ)*(v:ℂ)+(A 0:ℂ))=halfRamond u
    rw [one_mul,←Complex.ofReal_add,real_ramond_matches_half]
  · change ramondWeight ((1:ℂ)*(v:ℂ)+(A 1:ℂ))=halfRamond w
    rw [one_mul,←Complex.ofReal_add,real_ramond_matches_half]
  · change ramondWeight ((-1:ℂ)*(v:ℂ)+(A 2:ℂ))=halfRamond ((-1:ℂ)^e₁.val*u⁻¹)
    rw [neg_one_mul,←Complex.ofReal_neg,←Complex.ofReal_add,real_ramond_matches_half,h₂]
  · change ramondWeight ((-1:ℂ)*(v:ℂ)+(A 3:ℂ))=halfRamond ((-1:ℂ)^e₂.val*w⁻¹)
    rw [neg_one_mul,←Complex.ofReal_neg,←Complex.ofReal_add,real_ramond_matches_half,h₃]

def physicalMagneticLiftPhase (δ:FluxVector)(e₁ e₂:Fin 2):ℂ:=
  pairedLiftPhase δ (-((-1:ℂ)^e₁.val)) (-((-1:ℂ)^e₂.val))

theorem physical_single_pair_even_flux_phase (A:Fin 4→ℝ)(v:ℝ)(δ:FluxVector)(H:∑a,δ a=0)
    (even:Even (pairedMagneticExponent δ))(e₁ e₂:Fin 2)
    (L₁:physicalPairLift A 0 2=(-1:ℂ)^e₁.val)(L₂:physicalPairLift A 1 3=(-1:ℂ)^e₂.val)
    (R:∀a,1-Complex.exp (Complex.I*((chirality a:ℂ)*(v:ℂ)+(A a:ℂ)))≠0):
    ∃r:ℝ,0<r ∧ fluxResponse (physicalWeight (fun a=>(A a:ℂ)) (v:ℂ)) δ=
      physicalMagneticLiftPhase δ e₁ e₂*(r:ℂ):=by
  rw [paired_physical_weights A v e₁ e₂ L₁ L₂ R]
  refine even_magnetic_pair_factor_has_fixed_phase (realHalf_norm _) (realHalf_norm _) ?_ ?_ δ H even _ _
  · rw [realHalf_square,Complex.ofReal_add];simpa [chirality] using R 0
  · rw [realHalf_square,Complex.ofReal_add];simpa [chirality] using R 1

theorem all_matter_pairs_have_same_extra_phase {N:ℕ}(A:Fin 4→ℝ)(v:Fin N→Fin N→ℝ)(δ:FluxVector)
    (H:∑a,δ a=0)(even:Even (pairedMagneticExponent δ))(e₁ e₂:Fin 2)
    (L₁:physicalPairLift A 0 2=(-1:ℂ)^e₁.val)(L₂:physicalPairLift A 1 3=(-1:ℂ)^e₂.val)
    (R:∀i j a,1-Complex.exp (Complex.I*((chirality a:ℂ)*(v i j:ℂ)+(A a:ℂ)))≠0):
    ∃r:ℝ,0<r ∧
      fluxResponse (productWeights (fun i j=>physicalWeight (fun a=>(A a:ℂ)) (v i j:ℂ))) δ=
        (physicalMagneticLiftPhase δ e₁ e₂)^(N^2)*(r:ℂ):=by
  have Hs(i j:Fin N):=physical_single_pair_even_flux_phase A (v i j) δ H even e₁ e₂ L₁ L₂ (R i j)
  choose r pos eq using Hs
  refine ⟨∏i:Fin N,∏j:Fin N,r i j,prod_pos (fun i _=>prod_pos (fun j _=>pos i j)),?_⟩
  rw [←aggregate_actual_background_character]
  simp only [eq,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←Complex.ofReal_prod,←pow_mul,pow_two]

theorem uniform_phase_finite_sum_norm {Q:Type*}[Fintype Q]
    (f:Q→ℂ)(phase:ℂ)(H:∀q,∃r:ℝ,0≤r ∧ f q=phase*(r:ℂ)):
    ‖∑q:Q,f q‖=∑q:Q,‖f q‖:=by
  choose r pos eq using H
  simp only [eq,←Finset.mul_sum,←Complex.ofReal_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun q _=>pos q)),abs_of_nonneg (pos _)]

/-- The universal handle phase here is the independently established
reciprocal compact physical orbit certificate. The conclusion extends
it to all background shifts of even projected parity. -/
theorem entire_even_projected_flux_sum_no_cancellation {N:ℕ}{Q:Type*}[Fintype Q]
    (base:Q→ℂ)(basePhase:ℂ)(A:Fin 4→ℝ)(v:Q→Fin N→Fin N→ℝ)(δ:FluxVector)
    (H:∑a,δ a=0)(even:Even (pairedMagneticExponent δ))(e₁ e₂:Fin 2)
    (L₁:physicalPairLift A 0 2=(-1:ℂ)^e₁.val)(L₂:physicalPairLift A 1 3=(-1:ℂ)^e₂.val)
    (R:∀q i j a,1-Complex.exp (Complex.I*((chirality a:ℂ)*(v q i j:ℂ)+(A a:ℂ)))≠0)
    (P:∀q,∃r:ℝ,0<r ∧ base q=basePhase*(r:ℂ)):
    let f(q:Q):ℂ:=base q*fluxResponse (productWeights (fun i j=>physicalWeight (fun a=>(A a:ℂ)) (v q i j:ℂ))) δ
    ‖∑q:Q,f q‖=∑q:Q,‖f q‖:=by
  intro f
  apply uniform_phase_finite_sum_norm f (basePhase*physicalMagneticLiftPhase δ e₁ e₂ ^ (N^2))
  intro q
  obtain ⟨r,rp,hr⟩:=P q
  obtain ⟨s,sp,hs⟩:=all_matter_pairs_have_same_extra_phase A (v q) δ H even e₁ e₂ L₁ L₂ (R q)
  refine ⟨r*s,(mul_pos rp sp).le,?_⟩
  unfold f;rw [hr,hs,Complex.ofReal_mul];ring

#print axioms entire_even_projected_flux_sum_no_cancellation
end AdS4CFT3.Twisted.CyclicSector.MagneticLattice

