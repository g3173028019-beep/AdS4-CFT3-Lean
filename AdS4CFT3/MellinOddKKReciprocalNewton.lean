import AdS4CFT3.MellinOddKKClosedCollinearInverse
/-!
# Exact reciprocal finite differences in the bare radial source

The radial Ward input is a finite sum of rational denominators c+n.
The collinear projector distributes over these denominators. Their
Newton differences have a closed value for arbitrary angular order:
there is no spin cutoff in this rational part of the source.
-/
namespace AdS4CFT3.MellinOddKKReciprocalNewton
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKBarnesNewtonCoordinates (normalized_difference)
open MellinOddKKChargeReadout (newton₀)
noncomputable section

theorem shift {c:ℚ} (hc:0<c) (n:ℕ):
    1/poch (c+1) (n+1)-1/poch c (n+1)=-(n+1:ℚ)/poch c (n+2):=by
  have L:=append c 1 (n+1)
  rw [show 1+(n+1)=n+2 by omega,show poch c 1=c by simp [poch],Nat.cast_one] at L
  have R:=append c (n+1) 1
  rw [show poch (c+↑(n+1)) 1=c+↑(n+1) by simp [poch],Nat.cast_succ] at R
  have A:poch c (n+2)≠0:=(positive hc _).ne'
  have B:poch c (n+1)≠0:=(positive hc _).ne'
  have C:poch (c+1) (n+1)≠0:=(positive (by linarith) _).ne'
  apply (eq_div_iff A).2
  rw [sub_mul]
  rw [show (1/poch (c+1) (n+1))*poch c (n+2)=c by rw [L];field_simp [C]]
  rw [show (1/poch c (n+1))*poch c (n+2)=c+n+1 by rw [R];field_simp [B] <;> ring]
  ring

theorem iterate_difference {c:ℚ} (hc:0<c) (n:ℕ):
    (fwdDiff (1:ℕ))^[n] (fun m:ℕ=>1/(c+m))=
      fun m:ℕ=>(-1:ℚ)^n*(n.factorial:ℚ)/poch (c+m) (n+1):=by
  induction n with
  | zero=>funext m;simp [poch]
  | succ n ih=>
    rw [Function.iterate_succ_apply',ih];funext m
    unfold fwdDiff
    simp only [Nat.cast_add,Nat.cast_one]
    rw [show c+(m+1:ℚ)=c+m+1 by ring]
    calc
      _=((-1:ℚ)^n*(n.factorial:ℚ))*(1/poch (c+m+1) (n+1)-1/poch (c+m) (n+1)):=by ring
      _=_:=by rw [shift (by positivity) n,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ];ring

theorem reciprocal {c:ℚ} (hc:0<c) (n:ℕ):
    ∑m∈range (n+1),(-1:ℚ)^m*(n.choose m:ℚ)/(c+m)=(n.factorial:ℚ)/poch c (n+1):=by
  have N:=normalized_difference (fun m:ℕ=>1/(c+m)) n
  rw [iterate_difference hc] at N
  simp only [Nat.cast_zero,add_zero] at N
  have E:(-1:ℚ)^n*(-1)^n=1:=by rw [←mul_pow];norm_num
  have A:poch c (n+1)≠0:=(positive hc _).ne'
  have B:(n.factorial:ℚ)≠0:=by positivity
  unfold newton₀ at N
  have C:(∑m∈range (n+1),(-1:ℚ)^m*(n.choose m:ℚ)*(1/(c+m)))=
      ∑m∈range (n+1),(-1:ℚ)^m*(n.choose m:ℚ)/(c+m):=by
    apply sum_congr rfl;intro m hm;ring
  rw [C] at N
  rw [show (-1:ℚ)^n*((-1)^n*(n.factorial:ℚ)/poch c (n+1))/(n.factorial:ℚ)=
      (n.factorial:ℚ)/poch c (n+1)/(n.factorial:ℚ) by
    calc
      _=((-1:ℚ)^n*(-1)^n)*((n.factorial:ℚ)/poch c (n+1))/(n.factorial:ℚ):=by ring
      _=_:=by rw [E,one_mul]] at N
  exact (div_left_inj₀ B).mp N

#print axioms reciprocal
end
end AdS4CFT3.MellinOddKKReciprocalNewton
