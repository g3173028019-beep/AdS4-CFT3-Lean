import AdS4CFT3.MellinOddGravityFirstExcited
import AdS4CFT3.MellinMixedKKAngularLaw
/-! # Odd-charge resolved mixed Einstein | R⁴ cut for arbitrary finite twist

All weights come from two independent tree amplitudes and the free norm.
Two vertex orderings multiply the regular odd OPE contribution by two;
the half-twist monodromy multiplies its dDisc by another two.
The detector coordinate is exactly the previously used finite-shell
(p+1)/(τ+1), tending to the physical internal momentum fraction. No
all-twist positivity or weak-convergence assumption is silently made. -/
namespace AdS4CFT3.MellinOddMixedMeasure
open Real Finset MellinOddKKR4
open MellinEvenKKR4Physical (C₄ freeΓ)
open MellinOddGravitySpectrum (coefficient solve Expansion)
open MellinOddGravityThreshold (G)
open MellinOddKKPhase (xO)
noncomputable section
def g (b:ℕ):ℚ:=(-1)^(b+3)*16*2^(2*b+3)*(2*(b:ℚ)+3)^2*MellinTwistFourOPE.hf (b+1)/MellinEvenKKR4Sum.f (b+1)
def x (m b:ℕ):ℚ:=(2*(b:ℚ)+4)/(2*m+4)
def row (m b:ℕ):ℚ:=g b*solve b (m-b) 0*ov m b/og m b
def moment (m j:ℕ):ℚ:=∑b∈range (m+1),row m b*x m b^j
def observe (m:ℕ)(h:ℝ→ℝ):ℝ:=∑b∈range (m+1),(row m b:ℝ)*h (x m b)
def physical (m:ℕ)(h:ℝ→ℝ):ℝ:=∑b∈range (m+1),
    4*coefficient b (m-b) 0*ope m b/freeΓ (o b) (o m)*h (xO m b)
theorem vertex (b:ℕ):G b=(g b:ℝ):=by
  rw [MellinOddGravityThreshold.rational];unfold g MellinOddKKThreshold.sgn o;push_cast;rfl
theorem coord (m b:ℕ):xO m b=(x m b:ℝ):=by unfold xO x MellinOddKKPhase.nO;push_cast;rfl
theorem each (m b:ℕ)(h:b≤m):
    4*coefficient b (m-b) 0*ope m b/freeΓ (o b) (o m)=2*π^2*C₄ 1*(row m b:ℝ):=by
  unfold row coefficient
  rw [vertex,onorm _ _ h,gnorm _ _ h];push_cast;ring
theorem all (m:ℕ)(h:ℝ→ℝ):physical m h=2*π^2*C₄ 1*observe m h:=by
  unfold physical observe;rw [mul_sum];apply sum_congr rfl;intro b hb
  rw [each _ _ (by have :=mem_range.mp hb;omega),coord];ring
theorem monomial (m j:ℕ):physical m (fun v=>v^j)=2*π^2*C₄ 1*(moment m j:ℝ):=by
  rw [all];unfold observe moment;push_cast;rfl
/-- If the (standard separately stated) scalar block expansions are used,
the two independently normalized boundary trees yield this very measure,
not merely its integral against the constant detector. -/
theorem two_trees (m:ℕ)(h:ℝ→ℝ)(e:ℕ→ℕ→ℕ→ℝ)(v:ℕ→ℕ→ℝ)
    (E:∀b,Expansion b (e b))
    (V:∀b i,MellinOddKKDiagonal.raw b i=MellinOddKKInverse.K (MellinOddKKChu.B (o b))
        (fun u=>MellinOddKKAllOPE.scalar b u*v b u) i):
    (∑b∈range (m+1),4*e b (m-b) 0*v b (m-b)/freeΓ (o b) (o m)*h (xO m b))=
       2*π^2*C₄ 1*observe m h:=by
  rw [←all];unfold physical;apply sum_congr rfl;intro b hb
  have le:b≤m:=by have :=mem_range.mp hb;omega
  rw [MellinOddGravitySpectrum.inferred b _ (E b),MellinOddKKAllOPE.infer_all b _ (V b),Nat.add_sub_of_le le]
/-- Monodromy on each individual channel, not the even-sector logarithm-squared coefficient. -/
theorem branch (m b:ℕ)(h:b≤m)(L:ℂ):
    MellinOneLoopMonodromy.dd (fun t=>((2*coefficient b (m-b) 0*ope m b/freeΓ (o b) (o m):ℝ):ℂ)*mono m t) L=
       ((2*π^2*C₄ 1*(row m b:ℝ):ℝ):ℂ)*mono m L:=by
  rw [odd_disc];have q:=congrArg (fun y:ℝ=>(y:ℂ)) (each m b h);push_cast at q ⊢
  linear_combination (mono m L)*q
#print axioms two_trees
#print axioms branch
end
end AdS4CFT3.MellinOddMixedMeasure
