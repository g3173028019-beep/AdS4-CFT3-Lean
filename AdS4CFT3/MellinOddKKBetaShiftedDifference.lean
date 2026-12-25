import AdS4CFT3.MellinOddKKCenteredBetaPairClosed
/-!
# Mixed two-beta difference appearing at an arbitrary Taylor displacement

A live mark at distance h below the maximal marker produces a
first symmetric beta variable and a second beta variable with a
nonnegative integer excess of its first parameter, x−h. No
independent numerical angular projection is introduced. This is
the exact original finite signed difference after factorizing
the common rising denominator.
-/
namespace AdS4CFT3.MellinOddKKBetaShiftedDifference
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKCenteredBetaPair (difference)
noncomputable section

def shifted (u v w:ℚ) (n:ℕ):ℚ:=
  ∑k∈range (n+1),(-1:ℚ)^k*(n.choose k:ℚ)*B u u k 0*B v w (n-k) 0

theorem symmetric (u v:ℚ) (n:ℕ):shifted u v v n=difference u v n:=rfl

theorem even_exact {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    shifted u v v (2*d)=poch (1/2) d*poch (u+v+d) d/
      (4^d*poch (u+1/2) d*poch (v+1/2) d):=by
  rw [symmetric,MellinOddKKCenteredBetaPairClosed.actual hu hv]

theorem tilt_single {v:ℚ} (hv:0<v) (t n:ℕ):
    B (v+t) v n 0=B v v (t+n) 0/B v v t 0:=by
  unfold B
  simp only [poch,mul_one,Nat.add_zero]
  rw [show poch (v+v) (t+n)=poch (v+v) t*poch (v+v+t) n by rw [append],show v+v+(t:ℚ)=v+t+v by ring]
  have P:poch v t≠0:=(positive hv _).ne'
  have Q:poch (v+v) t≠0:=(positive (by positivity) _).ne'
  have R:poch (v+t+v) n≠0:=(positive (by positivity) _).ne'
  -- Splitting the numerator is independent of the split denominator.
  rw [show poch v (t+n)=poch v t*poch (v+t) n by rw [append]]
  field_simp [P,Q,R] <;> ring_nf
  have Q0:poch (v*2) t≠0:=by rw [←show v+v=v*2 by ring];exact Q
  rw [mul_assoc,mul_inv_cancel₀ Q0,mul_one]

theorem tilted {v:ℚ} (hv:0<v) (u:ℚ) (t n:ℕ):
    shifted u (v+t) v n=
      (∑k∈range (n+1),(-1:ℚ)^k*(n.choose k:ℚ)*B u u k 0*
         B v v ((n-k)+t) 0)/B v v t 0:=by
  unfold shifted
  rw [Finset.sum_div]
  apply sum_congr rfl;intro k hk
  rw [tilt_single hv,Nat.add_comm t (n-k)]
  ring

#print axioms tilted
end
end AdS4CFT3.MellinOddKKBetaShiftedDifference
