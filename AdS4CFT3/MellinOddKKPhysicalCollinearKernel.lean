import AdS4CFT3.MellinOddKKPrimaryBarnesOrthogonality
/-!
# Exact absolute collinear column of a normalized primary Mack block

The two factors (−1)^J from the Newton quadrature and the four-leg
normalization cancel. The factorial and both independent 2A rising
denominators are retained, giving unit diagonal and zero below spin.
These algebraic identities do not require a physical input beyond the
finite-basis and rising-difference receipts named in the final bridge.
-/
namespace AdS4CFT3.MellinOddKKPhysicalCollinearKernel
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (head₀ mag₀ newton₀)
open MellinOddKKPrimaryBarnesOrthogonality (fixed origin block_paired true_nodes)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKMixedLegBarnesMoment (RisingBasis)
noncomputable section

def kernel (A:ℚ) (J n:ℕ):ℚ:=
  if J≤n then poch (A+J) (n-J)^2/((n-J).factorial*poch (2*(A+J)) (n-J)) else 0

def opposite (A:ℚ) (n J:ℕ):ℚ:=(-1:ℚ)^J*(n.choose J:ℚ)*poch (A+J) (n-J)

theorem magnitude {A:ℚ} (hA:1/2<A) (J:ℕ):
    mag₀ A J 0*origin A J=(-1:ℚ)^J*poch (2*A) (2*J)/(poch A J)^2:=by
  have Q:poch (2*A+J-1) J≠0:=(positive (by linarith [Nat.cast_nonneg (α:=ℚ) J]) _).ne'
  have U:poch A J≠0:=(positive (by linarith) _).ne'
  have P:(2:ℚ)^J≠0:=by positivity
  unfold mag₀ origin;dsimp only
  simp only [poch,Nat.factorial_zero,Nat.cast_one,Nat.mul_zero,Nat.zero_mul,one_pow,mul_one]
  rw [show (-2:ℚ)^J=(-1:ℚ)^J*2^J by rw [←mul_pow];norm_num]
  field_simp [Q,U,P] <;> ring

theorem normalize {A:ℚ} (hA:1/2<A) (J n:ℕ):
    mag₀ A J 0*(origin A J*fixed A n J*((J.factorial:ℚ)*opposite A n J))=kernel A J n:=by
  rw [show mag₀ A J 0*(origin A J*fixed A n J*((J.factorial:ℚ)*opposite A n J))=
     (mag₀ A J 0*origin A J)*fixed A n J*((J.factorial:ℚ)*opposite A n J) by ring,
    magnitude hA]
  by_cases hj:J≤n
  · rw [kernel,if_pos hj];unfold fixed opposite
    have F:poch A n=poch A J*poch (A+J) (n-J):=by rw [←append,Nat.add_sub_of_le hj]
    have E:poch (2*A) (n+J)=poch (2*A) (2*J)*poch (2*(A+J)) (n-J):=by
      rw [show 2*(A+J)=2*A+((2*J:ℕ):ℚ) by push_cast;ring,←append];congr 1;omega
    have S:(-1:ℚ)^J*(-1)^J=1:=by rw [←mul_pow];norm_num
    rw [F,E,Nat.cast_choose ℚ hj]
    let Z:=poch A J;let V:=poch (A+J) (n-J);let U:=poch (2*A) (2*J)
    let R:=poch (2*(A+J)) (n-J)
    have Z0:Z≠0:=(positive (by linarith) _).ne'
    have U0:U≠0:=(positive (by linarith) _).ne'
    have R0:R≠0:=(positive (by linarith [Nat.cast_nonneg (α:=ℚ) J]) _).ne'
    change ((-1:ℚ)^J*U/Z^2)*((Z*V)*Z/((U*R)*n.factorial))*
      ((J.factorial:ℚ)*((-1:ℚ)^J*((n.factorial:ℚ)/(J.factorial*(n-J).factorial))*V))=
      V^2/((n-J).factorial*R)
    calc
      _ = ((-1:ℚ)^J*(-1)^J)*(V^2/((n-J).factorial*R)) := by
        field_simp [Z0,U0,R0,show (J.factorial:ℚ)≠0 by positivity,
          show ((n-J).factorial:ℚ)≠0 by positivity,show (n.factorial:ℚ)≠0 by positivity] <;> ring
      _ = _ := by rw [S,one_mul]
  · rw [kernel,if_neg hj];simp [opposite,Nat.choose_eq_zero_of_lt (by omega:n<J)]

theorem from_mack (p i J n:ℕ) (basis:RisingBasis J)
    (newt:∀A:ℚ,newton₀ (fun m=>poch (A+m) n) J=opposite A n J):
    let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2
    MellinOddKKIntegerReplay.block p i J 0 n=head₀ p i J*kernel A J n:=by
  let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2
  have hv:1<V:=by unfold V;omega
  have ha:1/2<A:=by unfold A V;push_cast;linarith [Nat.cast_nonneg (α:=ℚ) i,Nat.cast_nonneg (α:=ℚ) p]
  rw [block_paired];simp only [Nat.cast_zero,add_zero]
  rw [true_nodes hv n J basis,newt]
  change (head₀ p i J*mag₀ A J 0)*(origin A J*fixed A n J*((J.factorial:ℚ)*opposite A n J))=_
  rw [mul_assoc,normalize ha]
end
end AdS4CFT3.MellinOddKKPhysicalCollinearKernel
