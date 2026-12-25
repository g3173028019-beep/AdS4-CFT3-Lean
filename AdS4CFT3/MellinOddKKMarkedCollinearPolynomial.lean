import AdS4CFT3.MellinOddKKPhysicalWardSpinBand
/-!
# The arbitrary marked descendant as a bounded-degree polynomial of Taylor index

For M=J−2r and one surviving column order j, let L=M−j.
After the true Barnes integration, the marked contribution has a
single rational Pochhammer prefactor. Choose a common smallest
spin s≤L and largest spin J≥M. Clearing this shared *physical*
prefactor leaves a polynomial in n−s of degree at most J−s,
where n is the actual Taylor index. This proof uses the exact
opposite Newton coordinate, not a fitted polynomial at n nodes.
-/
namespace AdS4CFT3.MellinOddKKMarkedCollinearPolynomial
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKMarkedBarnesCoefficient (common)
open MellinOddKKBarnesNewtonCoordinates (opposite)
open MellinOddKKDescendantColumnProfile (evaluatedPoch)
noncomputable section

def bare (A:ℚ) (M j k n:ℕ):ℚ:=
  if n<M-j then 0 else common A M j k n*((M-j).factorial*opposite A n (M-j))

def envelope (A:ℚ) (s J n:ℕ):ℚ:=
  poch A n^2/((n-s).factorial*poch (2*A) (J+n))

def rising (a:ℚ) (k:ℕ):ℚ[X]:=(ascPochhammer ℚ k).comp (C a+X)

def mark (A:ℚ) (s J M j k:ℕ):ℚ[X]:=
  C ((-1:ℚ)^(M-j))*descPochhammer ℚ (M-j-s)*
    rising (A+s) (j-k)*rising (2*A+(M-k)+s) (J-(M-k))

theorem exact_bare {A:ℚ} (hA:0<A) (M j k n:ℕ) (hj:j≤M) (hk:k≤j) (hn:M-j≤n):
    bare A M j k n=(-1:ℚ)^(M-j)*poch A n*poch A (n+j-k)/
      (((n-(M-j)).factorial:ℚ)*poch (2*A) (M-k+n)):=by
  let L:=M-j
  have H:poch A L*poch (A+L) (n-L)=poch A n:=by rw [←append,show L+(n-L)=n by omega]
  have C:((n.choose L:ℕ):ℚ)*(L.factorial:ℚ)*((n-L).factorial:ℚ)=n.factorial:=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
  unfold bare;rw [ite_eq_right (by omega)]
  unfold common opposite
  change poch A L*poch A (n+(j-k))/(poch (2*A) (M-k+n)*n.factorial)*
    ((L.factorial:ℚ)*((-1:ℚ)^L*(n.choose L:ℚ)*poch (A+L) (n-L)))=_
  rw [show n+(j-k)=n+j-k by omega]
  calc
    _=(-1:ℚ)^L*(poch A L*poch (A+L) (n-L))*poch A (n+j-k)*
      (((n.choose L:ℚ)*L.factorial)/(n.factorial:ℚ))/(poch (2*A) (M-k+n)):=by ring
    _=_:=by
      rw [H,show ((n.choose L:ℚ)*L.factorial)/(n.factorial:ℚ)=1/((n-L).factorial:ℚ) by
        field_simp (disch:=positivity);exact C]
      ring

theorem degree_rising (a:ℚ) (k:ℕ):(rising a k).natDegree≤k:=by
  unfold rising;apply natDegree_comp_le.trans
  rw [ascPochhammer_natDegree]
  have H:(C a+X:ℚ[X]).natDegree≤1:=(natDegree_add_le ..).trans (by simp)
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left k H

theorem degree (A:ℚ) (s J M j k:ℕ) (sL:s≤M-j) (MJ:M≤J) (jM:j≤M) (kj:k≤j):
    (mark A s J M j k).natDegree≤J-s:=by
  unfold mark
  have H:((C ((-1:ℚ)^(M-j)) * descPochhammer ℚ (M-j-s)):ℚ[X]).natDegree≤M-j-s:=
    (natDegree_C_mul_le ..).trans (by rw [descPochhammer_natDegree])
  have R:=degree_rising (A+s) (j-k)
  have T:=degree_rising (2*A+(M-k)+s) (J-(M-k))
  apply (natDegree_mul_le ..).trans
  have L:(C ((-1:ℚ)^(M-j))*descPochhammer ℚ (M-j-s)*rising (A+s) (j-k)).natDegree≤
      (C ((-1:ℚ)^(M-j))*descPochhammer ℚ (M-j-s)).natDegree+(rising (A+s) (j-k)).natDegree:=natDegree_mul_le
  omega

theorem evaluation (a:ℚ) (k x:ℕ):(rising a k).eval (x:ℚ)=poch (a+x) k:=by
  simp only [rising,eval_comp,eval_add,eval_C,eval_X,evaluatedPoch]

theorem falling {n L s:ℕ} (H:s≤L) (N:L≤n):
    (descPochhammer ℚ (L-s)).eval ((n-s:ℕ):ℚ)*((n-L).factorial:ℚ)=(n-s).factorial:=by
  rw [descPochhammer_eval_eq_descFactorial]
  have Q:=Nat.factorial_mul_descFactorial (show L-s≤n-s by omega)
  rw [show n-s-(L-s)=n-L by omega] at Q
  exact_mod_cast (show (n-s).descFactorial (L-s)*(n-L).factorial=(n-s).factorial by
    rw [Nat.mul_comm];exact Q)

theorem normalized {A:ℚ} (hA:0<A) (s J M j k n:ℕ)
    (sL:s≤M-j) (MJ:M≤J) (jM:j≤M) (kj:k≤j) (sn:s≤n):
    bare A M j k n=envelope A s J n*(mark A s J M j k).eval ((n-s:ℕ):ℚ):=by
  by_cases N:n<M-j
  · unfold bare;rw [ite_eq_left N];symm
    unfold mark;rw [eval_mul,eval_mul,eval_mul,eval_C,descPochhammer_eval_natCast_of_lt (by omega)]
    ring
  · have N':M-j≤n:=by omega
    rw [exact_bare hA M j k n jM kj N']
    unfold mark envelope
    simp only [eval_mul,eval_C,evaluation]
    have F: (descPochhammer ℚ (M-j-s)).eval ((n-s:ℕ):ℚ)=
        ((n-s).factorial:ℚ)/((n-(M-j)).factorial:ℚ):=
      (eq_div_iff (by positivity)).mpr (falling sL N')
    rw [F]
    have A1:poch A (n+j-k)=poch A n*poch (A+n) (j-k):=by
      rw [←append,show n+(j-k)=n+j-k by omega]
    have A2:poch (2*A) (J+n)=poch (2*A) (M-k+n)*poch (2*A+((M-k+n:ℕ):ℚ)) (J-(M-k)):=by
      rw [←append,show M-k+n+(J-(M-k))=J+n by omega]
    rw [A1,A2]
    have N1:A+(s:ℚ)+((n-s:ℕ):ℚ)=A+n:=by rw [Nat.cast_sub sn];ring
    have N2:2*A+((M:ℚ)-k)+s+((n-s:ℕ):ℚ)=2*A+((M-k+n:ℕ):ℚ):=by
      rw [Nat.cast_sub sn,Nat.cast_add,Nat.cast_sub (by omega:k≤M)];ring
    rw [N1,N2]
    have X:poch (2*A+↑(M-k+n)) (J-(M-k))≠0:=(positive (by positivity) _).ne'
    field_simp [X] <;> ring
    have Y:poch (A*2+↑(M-k+n)) (J-(M-k))≠0:=(positive (by positivity) _).ne'
    conv_rhs=>rw [mul_assoc _ (poch (A*2+↑(M-k+n)) (J-(M-k))) _,
      mul_inv_cancel₀ Y,mul_one]

#print axioms normalized
#print axioms degree
end
end AdS4CFT3.MellinOddKKMarkedCollinearPolynomial
