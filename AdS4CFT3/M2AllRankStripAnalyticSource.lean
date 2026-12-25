import AdS4CFT3.M2TwoMassLaplaceStrip
import AdS4CFT3.M2AllRankMixedChargeContacts
/-! # Genuine holomorphic FI response for every real chiral mass
At rank N the original displaced determinant has a holomorphic Fourier–
Laplace transform for |Im ζ|<1/2. All real-mass contact derivatives and
all electric insertions live in the very same strip. This is a one-complex-
source continuation of the absolutely convergent mirror integrals, not
a claim about the contour of the ABJM path integral at complex masses. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.M2AllRankOrdered
open MassGas Oscillatory QuantumGas MeasureTheory Real Filter
variable {N:ℕ}

def laplacePhase (z:ℂ)(x:Vec N):ℂ:=Complex.exp (z*phaseCharge x)
def stripIntegrand (r s:ℕ)(b:ℝ)(z:ℂ)(x:Vec N):ℂ:=
  laplacePhase z x*(phaseCharge x^r*((minor 1 x*weightedContact s b x:ℝ):ℂ))
def stripObservable (N r s:ℕ)(b:ℝ)(z:ℂ):ℂ:=(N.factorial:ℂ)⁻¹*∫x:Vec N,stripIntegrand r s b z x

theorem real_Cartan_character (ζ:ℝ)(x:Vec N):laplacePhase (ζ:ℂ) x=twist (-ζ) x:=by
  unfold laplacePhase phaseCharge twist char;congr 1;push_cast;ring

theorem eval_real_mixed_source (N r s:ℕ)(ζ b:ℝ):stripObservable N r s b ζ=mixedSource N r s ζ b:=by
  unfold stripObservable mixedSource;congr 1;apply integral_congr_ae
  exact .of_forall (fun x=>by unfold stripIntegrand mixedDensity gasWeight;rw [real_Cartan_character];push_cast;ring)

theorem complex_character_size (z:ℂ)(x:Vec N):‖laplacePhase z x‖=exp (z.im*total x):=by
  rw [laplacePhase,Complex.norm_exp];congr 1;simp [phaseCharge,Complex.mul_re,Complex.mul_im]

theorem entire_integrand_charge_step (r s:ℕ)(b:ℝ)(z:ℂ)(x:Vec N):
    HasDerivAt (fun p:ℂ=>stripIntegrand r s b p x) (stripIntegrand (r+1) s b z x) z:=by
  have h:=((hasDerivAt_id' z).mul_const (phaseCharge x)).cexp
  have q:=h.mul_const (phaseCharge x^r*((minor 1 x*weightedContact s b x:ℝ):ℂ))
  apply q.congr_deriv;simp only [stripIntegrand,laplacePhase,pow_succ];ring

theorem continuous_separated_integrand (r s:ℕ)(b:ℝ)(z:ℂ):Continuous (@stripIntegrand N r s b z):=by
  have h:Continuous (@phaseCharge N):=(Complex.continuous_ofReal.comp (@total_cont N)).neg.mul continuous_const
  unfold stripIntegrand laplacePhase
  exact (Complex.continuous_exp.comp (continuous_const.mul h)).mul ((h.pow r).mul
    (Complex.continuous_ofReal.comp ((continuous_minor (k:=1) (by decide)).mul ((all_order_majorants s).spatial b))))

theorem complex_strip_majorant (r s:ℕ)(t:ℝ):∃C:ℝ,0≤C∧∀z:ℂ,|z.im|≤t→∀b (x:Vec N),
    ‖stripIntegrand r s b z x‖≤(|total x| ^r*(exp (t*|total x|)*minor 1 x))*C:=by
  obtain ⟨C,lo,hi⟩:=(all_order_majorants (N:=N) s).finite
  refine ⟨C,lo,fun z hz b x=>?_⟩
  have m:0≤minor 1 x:=(minor_bounds (k:=1) (by decide) x).1
  have bound:z.im*total x≤t*|total x|:=calc
    _≤|z.im*total x|:=le_abs_self _
    _=|z.im| *|total x|:=abs_mul _ _
    _≤_:=mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  simp only [stripIntegrand,norm_mul,norm_pow,charge_norm,complex_character_size,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg m]
  calc
    _ ≤ exp (t*|total x|)*(|total x| ^r*(minor 1 x*C)):=by gcongr <;>first |exact bound|exact hi b x
    _ = _:=by ring

theorem absolutely_holomorphic_minor_strip (N r s:ℕ)(b:ℝ){z:ℂ}(hz:|z.im|<1/2):
    Integrable (@stripIntegrand N r s b z):=by
  obtain ⟨C,_,hb⟩:=complex_strip_majorant (N:=N) r s |z.im|
  have hi:=(exponential_with_contact_moments (by decide:0<1) N r (abs_nonneg z.im) hz).mul_const C
  exact hi.mono' (continuous_separated_integrand r s b z).aestronglyMeasurable (.of_forall (hb z le_rfl b))

theorem actual_holomorphic_Ward_step (N r s:ℕ)(b:ℝ){z:ℂ}(hz:|z.im|<1/2):
    HasDerivAt (stripObservable N r s b) (stripObservable N (r+1) s b z) z:=by
  let t:ℝ:=(|z.im|+1/2)/2
  have gt:|z.im|<t:=by dsimp [t];linarith
  have lt:t<1/2:=by dsimp [t];linarith
  obtain ⟨C,_,hb⟩:=complex_strip_majorant (N:=N) (r+1) s t
  have U:{p:ℂ| |p.im|<t}∈𝓝 z:=((isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds gt)
  have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun p x=>stripIntegrand r s b p x) (F':=fun p x=>stripIntegrand (r+1) s b p x)
    (s:={p:ℂ| |p.im|<t}) (μ:=volume) (bound:=fun x:Vec N=>(|total x| ^(r+1)*(exp (t*|total x|)*minor 1 x))*C)
    U (.of_forall (fun p=>(continuous_separated_integrand r s b p).aestronglyMeasurable))
    (absolutely_holomorphic_minor_strip N r s b hz) (continuous_separated_integrand (r+1) s b z).aestronglyMeasurable
    (.of_forall (fun x p hp=>hb p (le_of_lt hp) b x))
    ((exponential_with_contact_moments (by decide:0<1) N (r+1) ((abs_nonneg _).trans gt.le) lt).mul_const C)
    (.of_forall (fun x p _=>entire_integrand_charge_step r s b p x))
  exact h.2.const_mul _

theorem all_rank_genuine_holomorphic_partition (N:ℕ)(b:ℝ):
    DifferentiableOn ℂ (stripObservable N 0 0 b) {z:ℂ| |z.im|<1/2} ∧
    ∀ζ:ℝ,stripObservable N 0 0 b ζ=shiftedPartition N ζ b:=by
  exact ⟨fun _ hz=>(actual_holomorphic_Ward_step N 0 0 b hz).differentiableAt.differentiableWithinAt,
    fun ζ=>(eval_real_mixed_source N 0 0 ζ b).trans (original_zero_mixed_grade ζ b)⟩

#print axioms actual_holomorphic_Ward_step
#print axioms all_rank_genuine_holomorphic_partition
end AdS4CFT3.M2AllRankOrdered

