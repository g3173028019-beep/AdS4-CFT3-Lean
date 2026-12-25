import AdS4CFT3.MellinD6MixedCurvature
/-! # The physical Mellin density and Ward equations for every even KK charge

For (S₂,S₂,Sₚ,Sₚ), p=2k+2, the t/u chart shifts by k. The full physical
measure in ACR Eq. (2.17) becomes the identical density times the exact
degree-k rising factorial in the s variable. Clearing its shifts produces
mixed Ward operators whose polynomial degree does not grow with k.
At fixed twist only finitely many even KK first thresholds can occur. -/
namespace AdS4CFT3.MellinEvenKKWard
open MellinWard MellinR4Vertex MellinD6MixedWard MellinD6MixedCurvature MellinMackMoments
noncomputable section
def p (k:ℕ):ℂ:=2*(k:ℂ)+2
def Q (k:ℕ)(s:ℂ):=rise (1-s/2) k
def trans (k:ℕ)(M:Amp)(s t:ℂ):=M s (t+k)
def liftK (k:ℕ)(M:Amp)(s t:ℂ):=times (Q k s) (trans k M s t)
theorem gamma_rise (k:ℕ)(w:ℂ)(nz:∀i:ℕ,i<k→w+i≠0):
    Complex.Gamma (w+k)=rise w k*Complex.Gamma w:=by
  induction k with
  | zero=>simp [rise]
  | succ k ih=>rw [Nat.cast_succ,←add_assoc,Complex.Gamma_add_one _ (nz k (by omega)),
      ih (fun i h=>nz i (by omega)),rise];ring
theorem density (k:ℕ)(s t u:ℂ)(nz:∀i:ℕ,i<k→1-s/2+i≠0):
    Complex.Gamma (p k/2-s/2)*Complex.Gamma (1-s/2)*
      Complex.Gamma (p k/4+1/2-(t+k)/2)^2*Complex.Gamma (p k/4+1/2-(u+k)/2)^2=
    Q k s*MellinWardKinematics.kernel s t u:=by
  rw [show p k/2-s/2=(1-s/2)+k by unfold p;ring,gamma_rise k _ nz,
    show p k/4+1/2-(t+k)/2=1-t/2 by unfold p;ring,show p k/4+1/2-(u+k)/2=1-u/2 by unfold p;ring]
  unfold Q MellinWardKinematics.kernel;ring
theorem conformal_power (k:ℕ)(t:ℂ):(t+k)/2-p k/4-1/2=t/2-1:=by unfold p;ring
theorem rise_shift (k:ℕ)(w:ℂ):w*rise (w+1) k=(w+k)*rise w k:=by
  induction k with
  | zero=>simp [rise]
  | succ k ih=>rw [rise,rise,Nat.cast_succ];linear_combination (w+1+k)*ih
theorem one (k:ℕ)(s:ℂ):(2-s)*Q k (s-2)=(p k-s)*Q k s:=by
  unfold Q p
  rw [show 1-(s-2)/2=1-s/2+1 by ring];linear_combination 2*rise_shift k (1-s/2)
theorem two (k:ℕ)(s:ℂ):(2-s)*(4-s)*Q k (s-4)=(p k-s)*(p k+2-s)*Q k s:=by
  have z:=one k (s-2);rw [show s-2-2=s-4 by ring] at z
  linear_combination (2-s)*z+(p k+2-s)*one k s
theorem diagonal (k:ℕ):rise (-(k:ℂ)) k=(-1)^k*(k.factorial:ℂ):=by
  induction k with
  | zero=>simp [rise]
  | succ n ih=>
    have f:=rise_shift n (-(↑(n+1):ℂ));rw [show -(↑(n+1):ℂ)+1= -(n:ℂ) by push_cast;ring,ih] at f
    rw [rise,Nat.factorial_succ,pow_succ];push_cast at f ⊢;linear_combination -f
theorem threshold (k:ℕ):Q k (p k)=(-1)^k*(k.factorial:ℂ):=by rw [Q,show 1-p k/2= -(k:ℂ) by unfold p;ring,diagonal]
theorem threshold_ne (k:ℕ):Q k (p k)≠0:=by rw [threshold];exact mul_ne_zero (by positivity) (by exact_mod_cast k.factorial_ne_zero)
def pad (k:ℕ)(N:Amp)(s t:ℂ):Quad ℂ:=times ((k:ℂ)+1-s/2) (N s (t+1))
theorem composition (u v:ℂ)(P:Quad ℂ):times u (times v P)=times (u*v) P:=by unfold times;congr 1 <;>ring
/-- Raising the external KK charge and lowering back with the physical
gamma factor gives literally the same two identical-chart Ward equations. -/
theorem lift_pad (k:ℕ)(M:Amp):liftK k (pad k M)=liftK (k+1) M:=by
  funext s t;simp only [liftK,trans,pad,composition,Q,rise,Nat.cast_succ]
  rw [show (t+k)+1=t+(k+1) by ring,show rise (1-s/2) k*(k+1-s/2)=(1-s/2+k)*rise (1-s/2) k by ring]
theorem pad_null (k:ℕ)(M:Amp)(t:ℂ):pad k M (p k) t=⟨0,0,0,0,0,0⟩:=by
  simp [pad,times,show (k:ℂ)+1-p k/2=0 by unfold p;ring]
def n₁ (k:ℕ)(s u:ℂ):=(2-s)*(p k-s)*(u+2)^2
def n₂ (k:ℕ)(s:ℂ):=(2-s)*(4-s)*(p k-s)*(p k+2-s)
def n₃ (k:ℕ)(s t:ℂ):=(2-s)*(p k-s)*(2-t)^2
def B₀ (k:ℕ)(M:Amp)(s t b u:ℂ):=
  den u*a00 s t b (M s t)+n₁ k s u*a10 s t b (M (s-2) t)+n₂ k s*a20 s t b (M (s-4) t)+n₃ k s t*a11 s t b (M (s-2) (t-2))
def B₁ (k:ℕ)(M:Amp)(s t b u:ℂ):=
  den u*b00 s t b (M s t)+n10 t u*b01 s t b (M s (t-2))+n20 t*b02 s t b (M s (t-4))-
    n₁ k s u*a10 s t b (M (s-2) t)-2*n₃ k s t*a11 s t b (M (s-2) (t-2))-n₂ k s*a20 s t b (M (s-4) t)
theorem clear_shift (k:ℕ)(M:Amp)(s t b u:ℂ):
    A₀ (liftK k M) s t b u=Q k s*B₀ k (trans k M) s t b u ∧
    A₁ (liftK k M) s t b u=Q k s*B₁ k (trans k M) s t b u:=by
  have a:n10 s u*Q k (s-2)=Q k s*n₁ k s u:=by unfold n10 n₁;linear_combination (2-s)*(u+2)^2*one k s
  have e:n20 s*Q k (s-4)=Q k s*n₂ k s:=by unfold n20 n₂;linear_combination (2-s)*(4-s)*two k s
  have f:n11 s t*Q k (s-2)=Q k s*n₃ k s t:=by unfold n11 n₃;linear_combination (2-s)*(2-t)^2*one k s
  have L (c:ℂ)(P:Quad ℂ):
      a00 s t b (times c P)=c*a00 s t b P ∧ a10 s t b (times c P)=c*a10 s t b P ∧
      a20 s t b (times c P)=c*a20 s t b P ∧ a11 s t b (times c P)=c*a11 s t b P ∧
      b00 s t b (times c P)=c*b00 s t b P ∧ b01 s t b (times c P)=c*b01 s t b P ∧
      b02 s t b (times c P)=c*b02 s t b P:=by
    simp only [a00,a10,a20,a11,b00,b01,b02,times]
    repeat' apply And.intro
    all_goals ring
  constructor
  · simp only [A₀,liftK,B₀,(L ..).1,(L ..).2.1,(L ..).2.2.1,(L ..).2.2.2.1]
    linear_combination a10 s t b (trans k M (s-2) t)*a+a20 s t b (trans k M (s-4) t)*e+
      a11 s t b (trans k M (s-2) (t-2))*f
  · simp only [A₁,liftK,B₁,(L ..).2.1,(L ..).2.2.1,(L ..).2.2.2.1,(L ..).2.2.2.2.1,
      (L ..).2.2.2.2.2.1,(L ..).2.2.2.2.2.2]
    linear_combination -a10 s t b (trans k M (s-2) t)*a-2*a11 s t b (trans k M (s-2) (t-2))*f-
      a20 s t b (trans k M (s-4) t)*e
/-- The formal polynomial shift vanishes precisely at all lower potential
s-channel double-trace thresholds, with nonzero normalization at the first
common threshold s=p. The lower gamma poles are simple, not new log data. -/
theorem lower_zero (k m:ℕ)(h:m<k):Q k (p m)=0:=by
  unfold Q;rw [show 1-p m/2= -(m:ℂ) by unfold p;ring]
  induction k with
  | zero=>omega
  | succ l ih=>by_cases z:m=l
               · subst l;rw [rise];ring
               · rw [rise,ih (by omega),mul_zero]
#print axioms density
#print axioms clear_shift
#print axioms lower_zero
end
end AdS4CFT3.MellinEvenKKWard
