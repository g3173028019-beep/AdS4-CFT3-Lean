import AdS4CFT3.MellinOddKKRegularChargeContinuation
/-!
# The actual threshold spin projector is regular across the full KK-charge ray

The Mellin moments used by the descendant solver and the collinear
inverse both have fixed finite extent at fixed physical spin. The
absolute Einstein contour, originally indexed by the physical integer
charge, is compared in its fixed-spin rising-factorial form. No pole
at positive charge or assumption of an interpolating fit is hidden.
-/
namespace AdS4CFT3.MellinOddKKThresholdProjectorRay
open Finset
open MellinOddKKChargeReadout (B₀ a₀ source₀)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKLeadingBarnesSource (incoming reflect)
open MellinOddKKRegularChargeContinuation (Good c ident add mul div pow rising rising_pos finite)

def anti (p:ℚ) (J i:ℕ):ℚ:=(-1)^(J-i)*poch (a₀ p+i) (J-i)^2/
  (((J-i).factorial:ℚ)*poch (2*a₀ p+J+i-1) (J-i))
def project (p:ℚ) (J:ℕ):ℚ:=∑i∈range (J+1),anti p J i*source₀ p 0 i
def ray (p:ℚ) (J:ℕ):ℚ:=((1+(-1:ℚ)^J)/2)*((-1)^J*poch (a₀ p) J/(4^J*poch (B₀ p+1) J))

theorem barnes:Good B₀:=div (add ident (c 3)) (c 2) (by intros;norm_num)
theorem mack:Good a₀:=div (add ident (c 4)) (c 2) (by intros;norm_num)
theorem bPos {p:ℚ} (hp:1<p):0<B₀ p:=by unfold B₀;linarith
theorem aPos {p:ℚ} (hp:1<p):1<a₀ p:=by unfold a₀;linarith
theorem incoming_good (n:ℕ):Good (fun p=>incoming (B₀ p) (a₀ p) n):=by
  apply div (mul barnes (pow (rising mack n) 2))
    (mul (mul (c (n.factorial:ℚ)) (rising (mul (c 2) barnes) n)) (add barnes (c n)))
  intro p hp
  exact mul_pos (mul_pos (by positivity) (rising_pos _ (by positivity [bPos hp])))
    (add_pos_of_pos_of_nonneg (bPos hp) (Nat.cast_nonneg _))

theorem reflected_good (n:ℕ):Good (fun p=>reflect (a₀ p) (incoming (B₀ p) (a₀ p)) n):=by
  apply finite _ _ (n+1);intro i
  exact mul (div (mul (c ((-1:ℚ)^i)) (rising (add mack (c i)) (n-i)))
    (c ((n-i).factorial:ℚ)) (by intros;positivity)) (incoming_good i)
theorem genuine_source (n:ℕ):Good (fun p=>source₀ p 0 n):=by
  have E (p:ℚ):source₀ p 0 n=(reflect (a₀ p) (incoming (B₀ p) (a₀ p)) n+incoming (B₀ p) (a₀ p) n)/2:=
    congrFun (MellinOddKKLeadingBarnesSource.original p) n
  simp only [E];exact div (add (reflected_good n) (incoming_good n)) (c 2) (by intros;norm_num)
theorem inverse_good (J i:ℕ):Good (fun p=>anti p J i):=by
  have vv:Good (fun p=>2*a₀ p+J+i-1):=by
    simpa only [sub_eq_add_neg] using add (add (add (mul (c 2) mack) (c J)) (c i)) (c (-1))
  apply div (mul (c ((-1:ℚ)^(J-i))) (pow (rising (add mack (c i)) (J-i)) 2))
    (mul (c ((J-i).factorial:ℚ)) (rising vv (J-i)))
  intro p hp
  exact mul_pos (by positivity) (rising_pos _ (by linarith [aPos hp,Nat.cast_nonneg (α:=ℚ) J,Nat.cast_nonneg (α:=ℚ) i]))
theorem projected_good (J:ℕ):Good (fun p=>project p J):=
  finite _ (fun i=>mul (inverse_good J i) (genuine_source i)) (J+1)
theorem fixed_spin (J:ℕ):Good (fun p=>ray p J):=by
  apply mul (c ((1+(-1:ℚ)^J)/2))
  apply div (mul (c ((-1:ℚ)^J)) (rising mack J)) (mul (c ((4:ℚ)^J)) (rising (add barnes (c 1)) J))
  intro p hp;exact mul_pos (by positivity) (rising_pos _ (by positivity [bPos hp]))

/-- The only external input is a known physical odd-charge contour
identity. There is no assertion about the off-lattice source at any
one charge, no bound fitted numerically, and no all-spin Mack
primary decomposition smuggled into the hypothesis. -/
theorem regular (J:ℕ) (physical:∀b,project (oddCharge b) J=ray (oddCharge b) J)
    {p:ℚ} (hp:1<p):project p J=ray p J:=
  MellinOddKKRegularChargeContinuation.all_regular (projected_good J) (fixed_spin J) physical hp
#print axioms regular
end AdS4CFT3.MellinOddKKThresholdProjectorRay
