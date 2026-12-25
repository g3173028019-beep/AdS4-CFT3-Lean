import AdS4CFT3.MellinEvenKKNewton
/-! # Exact rational arithmetic for CGP conformal descendant integrals

This is a computable instantiation of the same degree-J four-index Mack
formula, not independent numerical input. Cast-compatibility and the
Newton/Barnes quadrature identify the actual line integral at all rational
parameters, including the low spins in the elastic mixing computation. -/
namespace AdS4CFT3.MellinEvenKKMackQ
open Finset Polynomial MellinMackMoments MellinEvenKKMack MellinEvenKKPolyBarnes MellinEvenKKNewton
noncomputable section
def r (x:ℚ):ℕ→ℚ
  | 0=>1
  | n+1=>(x+n)*r x n
theorem cast_r (x:ℚ)(n:ℕ):(r x n:ℂ)=rise (x:ℂ) n:=by
  induction n with
  | zero=>simp [r,rise]
  | succ n ih=>simp [r,rise,ih]
def aQ (h η:ℚ)(J n:ℕ)(K:Idx J):ℚ:=
  let u:=1-(h+η+J)/2;let w:=1-(h-η+J)/2
  let a:=(K 0).val;let b:=(K 1).val;let c:=(K 2).val;let d:=(K 3).val
  (-1:ℚ)^(a+d)*r u (J-n-a-b)*r u (J-n-c-d)*r w (J-n-a-c)*r w (J-n-b-d)/
    ((a.factorial:ℚ)*b.factorial*c.factorial*d.factorial)
def waveQ (h:ℚ)(J n:ℕ):ℚ:=(-1:ℚ)^n*J.factorial/
    (r (h+J-1-n) n*(2:ℚ)^(2*n)*n.factorial*(J-2*n).factorial)
def wQ (h η τ:ℚ)(J n:ℕ):ℚ:=waveQ h J n*(2:ℚ)^(J+2*n)*r ((h+η-J-τ)/2) n*
    r ((h-η-J-τ)/2) n*(J-2*n).factorial/(r (h+η-1) J*r (h-η-1) J)
def fQ {J:ℕ}(τ v:ℚ)(K:Idx J):ℚ:=r (τ/4-v) (K 0).val*r (τ/4+v) (K 1).val*r (τ/4+v) (K 2).val*r (τ/4-v) (K 3).val
def value (h η τ v:ℚ)(J:ℕ):ℚ:=∑n∈range (J/2+1),wQ h η τ J n*∑K∈indices J n,aQ h η J n K*fQ τ v K
theorem ca (h η:ℚ)(J n:ℕ)(K:Idx J):(aQ h η J n K:ℂ)=angular h η J n K:=by
  unfold aQ angular;push_cast;simp only [cast_r];push_cast;rfl
theorem cw (h η τ:ℚ)(J n:ℕ):(wQ h η τ J n:ℂ)=weight h η τ J n:=by
  unfold wQ weight waveQ wave;push_cast;simp only [cast_r];push_cast;rfl
theorem cf {J:ℕ}(τ v:ℚ)(K:Idx J):(fQ τ v K:ℂ)=(form τ K).eval (v:ℂ):=by
  simp only [fQ,form,eval_mul,rising_eval,eval_sub,eval_add,eval_X,eval_C];push_cast;simp only [cast_r];push_cast;rfl
theorem evaluates (h η τ v:ℚ)(J:ℕ):(value h η τ v J:ℂ)=(mack h η τ J).eval (v:ℂ):=by
  unfold value mack
  simp only [Rat.cast_sum,Rat.cast_mul,cw,ca,cf,eval_finsetSum,eval_mul,eval_C]
def projected (b J L:ℕ)(h η τ:ℚ):ℚ:=
  numeric b L (fun i=>value h η τ (-(((b:ℚ)+1)/2)-i) J)
theorem integral (b J L:ℕ)(h η τ:ℚ)(hj:J≤4):
    projection b L (mack h η τ J)=(projected b J L h η τ:ℂ):=by
  apply formula b L _ ((degree ..).trans hj)
  intro i hi
  rw [evaluates];congr 1;unfold MellinEvenKKBarnes.d;push_cast;rfl
#print axioms integral
end
end AdS4CFT3.MellinEvenKKMackQ
