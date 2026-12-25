import AdS4CFT3.MellinOddKKFourthRadialChargeThreeInverseData
/-!
# General regular intermediate genuine angular inverse

The original normalized projection is determined by the exact
observation numerators at the retained depth. If every observation
is independently calculated from the original marked shell, the
overlapping Pochhammer products cancel analytically for any charge,
depth and intermediate even spin. This is an interface to actual
observation data, not an assumption about the physical spectrum.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularInverse
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
open MellinOddKKFiniteEnvelopeInverse (inverse)
open MellinOddKKClosedCollinearInverse (scalar)
open MellinOddKKFourthRadialChargeThreeInverseData (cancel_ladder)
noncomputable section

def shortTerm (A:ℚ) (d:ℕ) (f:ℚ→ℕ→ℕ→ℚ) (J:ℚ) (r N x:ℕ):ℚ:=
  (-1:ℚ)^(N-x)*(N.choose x:ℚ)*f J r x/
    poch (2*(A+J-d)+x+(N-1:ℕ)) ((2*d-2*r)-(N-1))

def read (A:ℚ) (d:ℕ) (f:ℚ→ℕ→ℕ→ℚ) (J:ℚ) (r k:ℕ):ℚ:=
  let a:=A+J-d;let N:=2*d-2*k
  poch a N^2/((N.factorial:ℚ)*poch (2*a) (2*N-1))*
    ∑x∈range (N+1),shortTerm A d f J r N x

theorem exact {A:ℚ} (hA:0<A) (d u r k:ℕ) (hu:d≤u) (K:k<d) (R:r≤k)
    (f:ℚ→ℕ→ℕ→ℚ)
    (obs:∀x≤2*d-2*k,
       observed (A+r) (2*u-2*r) (d-r) x=
         f (2*u:ℕ) r x/poch (2*(A+(2*u:ℕ)-d)+x) (2*d-2*r)):
    readout (A+r) (2*u-2*r) (d-r) (2*(u-k))=read A d f (2*u:ℕ) r k:=by
  let J:=2*u;let M:=J-2*r;let s:=J-2*d;let N:=2*d-2*k;let L:=2*(u-k)
  let a:ℚ:=A+J-d
  have D:A+(r:ℚ)+((d-r:ℕ):ℚ)=A+d:=by rw [Nat.cast_sub (by omega:r≤d)];ring
  have S:M-2*(d-r)=s:=by unfold M s J;omega
  have E:L-s=N:=by unfold L s J N;omega
  have SP:(s:ℚ)=J-2*(d:ℚ):=by unfold s;rw [Nat.cast_sub (by unfold J;omega)];push_cast;ring
  unfold readout inverse read
  dsimp only
  change (if L<M-2*(d-r) then 0 else if L-(M-2*(d-r))=0 then observed (A+r) M (d-r) 0 else
      scalar (A+(r:ℚ)+↑(d-r)) (M-2*(d-r)) (L-(M-2*(d-r)))*
       ∑x∈range (L-(M-2*(d-r))+1),(-1:ℚ)^(L-(M-2*(d-r))-x)*
          ((L-(M-2*(d-r))).choose x:ℚ)*
          poch (2*(A+(r:ℚ)+↑(d-r)+↑(M-2*(d-r)))+x) (L-(M-2*(d-r))-1)*
          observed (A+r) M (d-r) x)=_
  rw [D,S,ite_eq_right (by unfold L s J;omega),E,ite_eq_right (by unfold N;omega)]
  unfold scalar
  rw [SP,show A+(d:ℚ)+((J:ℚ)-2*d)=a by unfold a;ring]
  congr 1
  apply sum_congr rfl
  intro x hx
  have X:x≤N:=by have:=mem_range.mp hx;omega
  rw [obs x X]
  unfold shortTerm
  have A0:0<2*a+(x:ℚ):=by
    unfold a J
    have U:(d:ℚ)≤u:=by exact_mod_cast hu
    push_cast
    linarith [Nat.cast_nonneg (α:=ℚ) x,Nat.cast_nonneg (α:=ℚ) u]
  change (-1:ℚ)^(N-x)*(N.choose x:ℚ)*poch (2*a+x) (N-1)*
      (f J r x/poch (2*a+x) (2*d-2*r))=_
  rw [mul_assoc,cancel_ladder A0 (2*d-2*r) N (by unfold N;omega)]
  ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKRegularAngularInverse
