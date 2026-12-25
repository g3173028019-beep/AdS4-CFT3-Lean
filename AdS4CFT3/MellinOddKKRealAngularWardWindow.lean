import AdS4CFT3.MellinOddKKIntegratedMackParity
/-!
# Full signed real angular Ward jets from the even-spin observations

The actual resolved OPE weights need not be rational or positive.
The four-leg block is rational at a fixed regular charge, but finite
sums with arbitrary *real* weights still obey exactly the angular
crossing relation. The same is true of any real multiple of the
original source, including a zero or negative convention. Thus for a
fixed finite set of ancestors, verifying even jets suffices for both
parities throughout the entire physical angular window.
-/
namespace AdS4CFT3.MellinOddKKRealAngularWardWindow
open Finset
open MellinOddKKChargeReadout (a₀ source₀ block₀)
open MellinOddKKLeadingBarnesSource (reflect)
open MellinOddKKLeadingWardCrossing (w)
noncomputable section

def turn (a:ℚ) (f:ℕ→ℝ) (n:ℕ):ℝ:=∑k∈range (n+1),(w a n k:ℝ)*f k
def source (p:ℚ) (q:ℕ) (A:ℝ) (n:ℕ):ℝ:=A*(source₀ p q n:ℝ)
def report (p:ℚ) (q:ℕ) (I:Finset (ℕ×ℕ)) (W:ℕ→ℕ→ℝ) (n:ℕ):ℝ:=
  ∑x∈I,W x.1 x.2*(block₀ p x.1 (2*x.2) (q-x.1) n:ℝ)

theorem cast_turn (a:ℚ) (f:ℕ→ℚ) (n:ℕ):turn a (fun k=>(f k:ℝ)) n=(reflect a f n:ℝ):=by
  change (∑k∈range (n+1),(w a n k:ℝ)*(f k:ℝ))=(((∑k∈range (n+1),w a n k*f k):ℚ):ℝ)
  push_cast <;> rfl
theorem turn_scaled (a:ℚ) (A:ℝ) (f:ℕ→ℝ) (n:ℕ):turn a (fun k=>A*f k) n=A*turn a f n:=by
  unfold turn;rw [mul_sum];apply sum_congr rfl;intro k _;ring
theorem actual (p:ℚ) (q:ℕ) (A:ℝ) (n:ℕ):turn (a₀ p+q) (source p q A) n=source p q A n:=by
  unfold source;rw [turn_scaled,cast_turn,MellinOddKKAllRadialWardParity.crossed]

theorem resolved {p:ℚ} (hp:1<p) (q n:ℕ) (I:Finset (ℕ×ℕ)) (W:ℕ→ℕ→ℝ)
    (below:∀x∈I,x.1≤q):turn (a₀ p+q) (report p q I W) n=report p q I W n:=by
  unfold turn report;simp only [mul_sum];rw [sum_comm]
  apply sum_congr rfl;intro x hx
  let G:=block₀ p x.1 (2*x.2) (q-x.1)
  calc
    _=W x.1 x.2*turn (a₀ p+q) (fun k=>(G k:ℝ)) n:=by
      unfold turn;rw [mul_sum];apply sum_congr rfl;intro k _;ring
    _=_:=by rw [cast_turn,MellinOddKKIntegratedMackParity.ancestor hp q x.1 x.2 n (below x hx)]

theorem odd_value (a:ℚ) (f:ℕ→ℝ) (j:ℕ) (cross:turn a f (2*j+1)=f (2*j+1)):
    f (2*j+1)=(∑k∈range (2*j+1),(w a (2*j+1) k:ℝ)*f k)/2:=by
  have D:(w a (2*j+1) (2*j+1):ℝ)= -1:=by
    rw [MellinOddKKAllRadialWardParity.diagonal,MellinOddKKAllRadialWardParity.sign_odd];norm_num
  unfold turn at cross;rw [sum_range_succ,D] at cross;linarith

theorem sufficient {p:ℚ} (hp:1<p) (q N:ℕ) (A:ℝ) (I:Finset (ℕ×ℕ)) (W:ℕ→ℕ→ℝ)
    (below:∀x∈I,x.1≤q)
    (data:∀j,2*j≤N→ report p q I W (2*j)=source p q A (2*j))
    (n:ℕ) (lim:n≤N):report p q I W n=source p q A n:=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    by_cases e:n%2=0
    · have C:n=2*(n/2):=by omega
      exact (congrArg (report p q I W) C).trans ((data (n/2) (by omega)).trans (congrArg (source p q A) C.symm))
    · obtain ⟨j,eq⟩:∃j,n=2*j+1:=⟨n/2,by omega⟩
      subst n
      rw [odd_value _ _ j (resolved hp q _ I W below),odd_value _ _ j (actual p q A _)]
      congr 1;apply sum_congr rfl;intro k hk;rw [ih k (mem_range.mp hk) (by have:=mem_range.mp hk;omega)]
#print axioms sufficient
end
end AdS4CFT3.MellinOddKKRealAngularWardWindow
