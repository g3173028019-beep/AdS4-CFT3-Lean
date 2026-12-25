import AdS4CFT3.MellinOddKKThirdUniversalPrimary
import AdS4CFT3.MellinMixedKKPositiveEdgeData
/-!
# Rational reconstruction of the mixed 11D edge from the matched cubic CFT jet

Four matched CFT Taylor data (1,2/3,7/15,12/35) determine a unique
monic degree-two orthogonality polynomial. Its reciprocal gives the
denominator of the [1/2] Padé predictor. The positive optical measure
enters only through the separately proved Stieltjes representation and
a fourth *bulk* moment for the residual bound. The argument never fits a
bulk density value at an interior physical charge.
-/
namespace AdS4CFT3.MellinMixedKKPadeMomentMatch
open Real Set Filter MeasureTheory
open scoped Interval Topology
open MellinMixedKKOpticalMoments (coord coord_cont moment)
open MellinMixedKKInwardJets (jet)
open MellinMixedKKPositiveEdgeData (actual_moments)
noncomputable section

def a:ℝ:=10/7
def b:ℝ:=17/35
def poly (u:ℝ):ℝ:=u^2-a*u+b
def den (h:ℝ):ℝ:=1-a*h+b*h^2
def num (h:ℝ):ℝ:=1-16*h/21

/-- Readout from the *CFT* third finite difference rather than introducing
the cubic input as an optical fit parameter. -/
theorem cft_cubic :
  Tendsto (fun n:ℕ=>(MellinOddKKThirdFingerprintContract.finiteCFT n:ℝ)/6) atTop (𝓝 (12/35)) := by
  have E:=MellinOddKKThirdUniversalPrimary.matched.1.div_const 6
  norm_num1 at E
  exact E

theorem five : moment 0=1 ∧ moment 1=2/3 ∧ moment 2=7/15 ∧ moment 3=12/35 ∧ moment 4=83/315 := by
  simpa only [←actual_moments] using
    ⟨MellinMixedKKInwardJets.first_six.1,MellinMixedKKInwardJets.first_six.2.1,
      MellinMixedKKInwardJets.first_six.2.2.1,MellinMixedKKInwardJets.first_six.2.2.2.1,
      MellinMixedKKInwardJets.first_six.2.2.2.2.1⟩

/-- The first four moments uniquely fix the [1/2] rational denominator.
They do not determine an arbitrary probability distribution by themselves. -/
theorem unique_den (A B:ℝ) :
  (moment 2-A*moment 1+B*moment 0=0 ∧ moment 3-A*moment 2+B*moment 1=0)
    ↔ A=a ∧ B=b := by
  obtain ⟨c0,c1,c2,c3,_⟩:=five;rw [c0,c1,c2,c3]
  unfold a b
  constructor
  · rintro ⟨e,f⟩;constructor <;> linarith
  · rintro ⟨rfl,rfl⟩;norm_num

/-- A polynomial functional, evaluated through the already independent
physical moments. Coefficients are in ascending order. -/
def horner : List ℝ→ℝ→ℝ
  | [],_=>0
  | a::v,u=>a+u*horner v u
def applyMom : ℕ→List ℝ→ℝ
  | _,[]=>0
  | k,a::v=>a*moment k+applyMom (k+1) v

theorem horner_cont (v:List ℝ):Continuous (horner v):=by
  induction v with
  | nil=>exact continuous_const
  | cons u v ih=>exact continuous_const.add (continuous_id.mul ih)

theorem response (v:List ℝ) (k:ℕ) :
    (∫t in (0:ℝ)..1,coord t^k*horner v (coord t))=applyMom k v := by
  induction v generalizing k with
  | nil=>simp [horner,applyMom]
  | cons c v ih=>
    have E:(∫t in (0:ℝ)..1,coord t^k*horner (c::v) (coord t))=
      ∫t in (0:ℝ)..1,c*coord t^k+coord t^(k+1)*horner v (coord t):=by
      apply intervalIntegral.integral_congr;intro t _;simp [horner,pow_succ];ring
    have A:IntervalIntegrable (fun t=>c*coord t^k) volume 0 1:=
      ((coord_cont.pow k).intervalIntegrable ..).const_mul _
    have B:IntervalIntegrable (fun t=>coord t^(k+1)*horner v (coord t)) volume 0 1:=
      ((coord_cont.pow _).mul ((horner_cont v).comp coord_cont)).intervalIntegrable ..
    rw [E,intervalIntegral.integral_add A B,intervalIntegral.integral_const_mul,ih]
    rfl

theorem response_zero (v:List ℝ) :
    (∫t in (0:ℝ)..1,horner v (coord t))=applyMom 0 v:=by simpa using response v 0

theorem polynomial_orthogonal :
    (∫t in (0:ℝ)..1,poly (coord t))=0 ∧ (∫t in (0:ℝ)..1,coord t*poly (coord t))=0 := by
  have norm (u:ℝ):poly u=horner [b,-a,1] u:=by simp [poly,horner];ring
  simp only [norm]
  have E:=response [b,-a,1] 1
  obtain ⟨c0,c1,c2,c3,_⟩:=five
  rw [response_zero];simp only [pow_one] at E;rw [E]
  norm_num [applyMom,c0,c1,c2,c3,a,b]

theorem squared_norm : (∫t in (0:ℝ)..1,poly (coord t)^2)=4/11025 := by
  have norm (u:ℝ):poly u^2=horner [b^2,-2*a*b,a^2+2*b,-2*a,1] u:=by simp [poly,horner];ring
  simp only [norm,response_zero]
  obtain ⟨c0,c1,c2,c3,c4⟩:=five
  norm_num [applyMom,c0,c1,c2,c3,c4,a,b]

#print axioms cft_cubic
#print axioms unique_den
#print axioms squared_norm
end
end AdS4CFT3.MellinMixedKKPadeMomentMatch
