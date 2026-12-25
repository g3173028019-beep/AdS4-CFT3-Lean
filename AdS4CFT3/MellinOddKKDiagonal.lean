import AdS4CFT3.MellinOddKKChu
/-! # All odd R⁴ scalar primary rows by radial descendant inversion

Input: the five bulk vertices, their genuine residues/angular integrals,
and the standard 3D scalar-block descendant kernel. No primary OPE table
is an input. The inverse transforms an explicit quadratic to the shifted
quartic in t=p+2r. -/
namespace AdS4CFT3.MellinOddKKDiagonal
open Real Finset MellinOddKKR4 MellinOddKKSource MellinOddKKThreshold
open MellinOddKKInverse MellinOddKKChu
noncomputable section
def common (b:ℕ):ℝ:=amp b*(sgn b*π)
def raw (b i:ℕ):ℝ:=common b*Q (o b) i/(i.factorial*Gamma (A (o b)+i))
def t (b i:ℕ):ℝ:=o b+2*i
def result (b r:ℕ):ℝ:=let p:=o b;let T:=t b r;
  common b*a₀ T*Gamma (p+r+5/2)*Gamma ((T+3)/2)/
  (r.factorial*Gamma (T+5/2)*Gamma (T/2+2)*Gamma ((p+3)/2))
theorem hp (b:ℕ):1<o b:=by unfold o;linarith [Nat.cast_nonneg (α:=ℝ) b]
theorem pref (b r:ℕ):(-1:ℝ)^r*Gamma (1-(A (o b)+r))*Gamma (A (o b)+r)=sgn b*π:=by
  induction r with
  | zero=>simpa [A,show 1-(o b/2+2)= -1-o b/2 by ring] using reflection b
  | succ r ih=>
    have pos:0<A (o b)+r:=by unfold A;linarith [hp b,Nat.cast_nonneg (α:=ℝ) r]
    have e:1-(A (o b)+(r+1))= -(A (o b)+r):=by ring
    have bck:=Gamma_add_one (neg_ne_zero.mpr pos.ne')
    rw [show -(A (o b)+r)+1=1-(A (o b)+r) by ring] at bck
    rw [←ih,bck,Nat.cast_succ,e,←add_assoc,Gamma_add_one pos.ne',pow_succ];ring
theorem measured_all (b r n:ℕ):measured b (r+2) n=(raw b r*angular b (r+2) n:ℝ):=by
  rw [direct];apply congrArg ((↑):ℝ→ℂ)
  have q:0<A (o b)+r:=by unfold A;linarith [hp b,Nat.cast_nonneg (α:=ℝ) r]
  have e:1-a b (r+2)=1-(A (o b)+r):=by unfold a A;push_cast;ring
  rw [e,Nat.cast_add,Nat.cast_ofNat,source_pol,Nat.factorial_succ,Nat.factorial_succ,pow_add];push_cast
  unfold raw common;rw [←pref b r]
  field_simp [(Gamma_pos_of_pos q).ne',show (r:ℝ)+1≠0 by positivity,
    show (r:ℝ)+1+1≠0 by positivity] <;>ring
theorem to_sum (b r:ℕ):L (B (o b)) (raw b) r=
    common b/(r.factorial*Gamma (B (o b)+2*r-1))*MellinOddKKChu.sum r (B (o b)+r-1) (A (o b)) (fun i=>Q (o b) i):=by
  unfold L MellinOddKKChu.sum;rw [mul_sum]
  apply sum_congr rfl;intro i hi;have h:i≤r:=by have :=mem_range.mp hi;omega
  rw [Nat.cast_choose ℝ h];unfold l raw seq
  rw [show B (o b)+i+r-1=B (o b)+r-1+i by ring]
  field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _):((r.factorial:ℝ)≠0))] <;>ring
theorem diagonal (b r:ℕ):L (B (o b)) (raw b) r=result b r:=by
  rw [to_sum,transformed _ (hp b)];unfold result MellinOddKKChu.val t B A
  rw [show o b+7/2+r-1=o b+r+5/2 by ring,
    show o b+r+5/2-(o b/2+2)+1=(o b+2*r+3)/2 by ring,
    show o b+r+5/2-(o b/2+2)-r+1=(o b+3)/2 by ring,
    show o b+7/2+2*r-1=o b+2*r+5/2 by ring,show o b/2+2+r=(o b+2*r)/2+2 by ring]
  ring
/-- f contains primary-scalar coefficients in the angular Barnes
normalization. Standard block expansion is the named hypothesis. -/
theorem inferred (b:ℕ)(f:ℕ→ℝ)(rows:∀i,raw b i=K (B (o b)) f i)(r:ℕ):f r=result b r:=by
  rw [←diagonal,show raw b=K (B (o b)) f by funext i;exact rows i]
  exact (inverse _ (by unfold B;linarith [hp b]) f r).symm
#print axioms measured_all
#print axioms inferred
end
end AdS4CFT3.MellinOddKKDiagonal
