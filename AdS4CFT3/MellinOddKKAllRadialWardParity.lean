import AdS4CFT3.MellinOddKKLeadingWardCrossing
/-!
# What the even angular source measurements fix at every radial order

The odd-22pp four-leg Ward input is the *actual* half-sum of the two
crossings at every radial depth, not only at the leading pole. Hence
its odd angular Taylor coefficients carry no extra arbitrary data.
Two crossing-symmetric finite jets agreeing at the even positions
agree at the odd positions too. This conclusion does not assume any
Mack primary ansatz, and is valid before division by a Ward head.
-/
namespace AdS4CFT3.MellinOddKKAllRadialWardParity
open Finset
open MellinOddKKChargeReadout (source₀ a₀ U₀)
open MellinOddKKLeadingBarnesSource (reflect symmetric)
open MellinOddKKLeadingWardCrossing (w involution)
open MellinOddKKCompositionQuadrature (poch)

theorem symmetric_fixed (a:ℚ) (f:ℕ→ℚ) (n:ℕ):reflect a (symmetric a f) n=symmetric a f n:=by
  unfold symmetric
  change (∑k∈range (n+1),w a n k*((reflect a f k+f k)/2))=_
  simp only [mul_div_assoc',mul_add]
  rw [←sum_div,sum_add_distrib]
  change (reflect a (reflect a f) n+reflect a f n)/2=_
  rw [involution];ring

theorem actual (p:ℚ) (q:ℕ):source₀ p q=symmetric (a₀ p+q) (U₀ p q):=rfl
theorem crossed (p:ℚ) (q n:ℕ):reflect (a₀ p+q) (source₀ p q) n=source₀ p q n:=by
  rw [actual];apply symmetric_fixed

theorem diagonal (a:ℚ) (n:ℕ):w a n n=(-1)^n:=by simp [w,poch]
theorem split (a:ℚ) (f:ℕ→ℚ) (n:ℕ):
    reflect a f n=(∑k∈range n,w a n k*f k)+(-1:ℚ)^n*f n:=by
  change (∑k∈range (n+1),w a n k*f k)=_
  rw [sum_range_succ,diagonal]
theorem sign_odd (k:ℕ):(-1:ℚ)^(2*k+1) = -1:=by rw [pow_succ,pow_mul];norm_num
theorem odd_moment (a:ℚ) (f:ℕ→ℚ) (j:ℕ) (cross:reflect a f (2*j+1)=f (2*j+1)):
    f (2*j+1)=(∑k∈range (2*j+1),w a (2*j+1) k*f k)/2:=by
  rw [split,sign_odd] at cross;linarith
theorem actual_odd (p:ℚ) (q j:ℕ):source₀ p q (2*j+1)=
    (∑k∈range (2*j+1),w (a₀ p+q) (2*j+1) k*source₀ p q k)/2:=
  odd_moment _ _ j (crossed p q _)

/-- Only the odd rows need be known to respect crossing for uniqueness:
the even equations are not secretly used in the reconstruction. -/
theorem even_complete (a:ℚ) (f g:ℕ→ℚ) (N:ℕ)
    (F:∀j,2*j+1≤N→ reflect a f (2*j+1)=f (2*j+1))
    (G:∀j,2*j+1≤N→ reflect a g (2*j+1)=g (2*j+1))
    (E:∀j,2*j≤N→f (2*j)=g (2*j)) (n:ℕ) (bound:n≤N):f n=g n:=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    by_cases even:n%2=0
    · have eq:n=2*(n/2):=by omega
      exact (congrArg f eq).trans ((E (n/2) (by omega)).trans (congrArg g eq.symm))
    · obtain ⟨j,hj⟩:∃j,n=2*j+1:=⟨n/2,by omega⟩
      subst n
      rw [odd_moment a f j (F j bound),odd_moment a g j (G j bound)]
      congr 1;apply sum_congr rfl;intro k hk;rw [ih k (mem_range.mp hk) (by have:=mem_range.mp hk;omega)]

theorem physical_window (p:ℚ) (q N:ℕ) (candidate:ℕ→ℚ)
    (cross:∀j,2*j+1≤N→ reflect (a₀ p+q) candidate (2*j+1)=candidate (2*j+1))
    (observed:∀j,2*j≤N→candidate (2*j)=source₀ p q (2*j))
    (n:ℕ) (hn:n≤N):candidate n=source₀ p q n:=
  even_complete _ _ _ N cross (fun _ _=>crossed p q _) observed n hn
#print axioms actual_odd
#print axioms physical_window
end AdS4CFT3.MellinOddKKAllRadialWardParity
