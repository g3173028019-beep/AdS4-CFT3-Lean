import AdS4CFT3.MellinEvenKKSource
/-! # Master contact-block transform of the same finite-radius Witten diagram

The integral transform itself is parity-independent. At a physical even
charge its source is the bulk log coefficient and the block weight is
halved by the anomalous-dimension derivative; the sign is (−1)^(p/2).
General real labels below parametrize a mathematical transform, not
fractional-charge CFT states. -/
namespace AdS4CFT3.MellinKKContactTransform
open Real Finset MellinOddKKChu MellinOddKKInverse MellinOddKKAllOPE
open MellinOddKKSource MellinEvenKKR4Physical
noncomputable section
def common (p k s:ℝ):ℝ:=(64/3)*C₄ k*(p^2-1)*s/Gamma (p/2)
def raw (p k s:ℝ)(i:ℕ):ℝ:=common p k s*Q p i/(i.factorial*Gamma (A p+i))
def T (p:ℝ)(i:ℕ):ℝ:=p+2*i
def out (p k s:ℝ)(r:ℕ):ℝ:=let t:=T p r;
  common p k s*a₀ t*Gamma (p+r+5/2)*Gamma ((t+3)/2)/
    (r.factorial*Gamma (t+5/2)*Gamma (A t)*Gamma ((p+3)/2))
theorem inverted (p k s:ℝ)(hp:1<p)(r:ℕ):L (B p) (raw p k s) r=out p k s r:=by
  have u:L (B p) (raw p k s) r=common p k s/(r.factorial*Gamma (B p+2*r-1))*
      MellinOddKKChu.sum r (B p+r-1) (A p) (fun i=>Q p i):=by
    unfold L MellinOddKKChu.sum;rw [mul_sum];apply sum_congr rfl;intro i hi
    rw [Nat.cast_choose ℝ (show i≤r by have :=mem_range.mp hi;omega)];unfold l raw seq
    rw [show B p+i+r-1=B p+r-1+i by ring]
    field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _):((r.factorial:ℝ)≠0))] <;>ring
  rw [u,transformed _ hp];unfold out MellinOddKKChu.val T B A
  rw [show p+7/2+r-1=p+r+5/2 by ring,show p+r+5/2-(p/2+2)+1=(p+2*r+3)/2 by ring,
    show p+r+5/2-(p/2+2)-r+1=(p+3)/2 by ring,show p+7/2+2*r-1=p+2*r+5/2 by ring,
    show p/2+2+r=(p+2*r)/2+2 by ring];ring
def scalar (t:ℝ):ℝ:=(2/3)*(t-1)*Gamma ((t+3)/2)/(dy t*sqrt π*Gamma (A t)^3)
def vertex (p k s:ℝ)(r:ℕ):ℝ:=let t:=T p r;
    256*s*C₄ k*dy p*dy t*(t+1)*Gamma (A t)*Gamma (A t+2)*
      Gamma (p+r+5/2)/(Gamma (p-1)*Gamma (t+5/2)*r.factorial)
theorem reduced (p k s:ℝ)(hp:1<p)(r:ℕ):let t:=T p r;out p k s r=
    (64/3)*C₄ k*s*dy p*a₀ t*Gamma (p+r+5/2)*Gamma ((t+3)/2)/
      (sqrt π*Gamma (p-1)*r.factorial*Gamma (t+5/2)*Gamma (A t)):=by
  dsimp only;unfold out common;dsimp only
  calc
    _=(64/3)*C₄ k*s*((p^2-1)/(Gamma (p/2)*Gamma ((p+3)/2)))*
      a₀ (T p r)*Gamma (p+r+5/2)*Gamma ((T p r+3)/2)/(r.factorial*Gamma (T p r+5/2)*Gamma (A (T p r))):=by ring
    _=_:=by rw [pnorm _ hp];ring
theorem transform (p k s:ℝ)(hp:1<p)(r:ℕ):
    L (B p) (raw p k s) r=scalar (T p r)/2*vertex p k s r:=by
  have g:1<T p r:=by unfold T;linarith [Nat.cast_nonneg (α:=ℝ) r]
  have h:0<A (T p r):=by unfold A;linarith
  have plus:Gamma (A (T p r)+2)=((T p r+6)*(T p r+4)/4)*Gamma (A (T p r)):=by
    rw [show A (T p r)+2=(A (T p r)+1)+1 by ring,Gamma_add_one (by positivity),Gamma_add_one h.ne'];unfold A;ring
  rw [inverted _ _ _ hp,reduced _ _ _ hp];unfold scalar vertex a₀;dsimp only;rw [plus]
  field_simp [(dpos _).ne',(Gamma_pos_of_pos h).ne'] <;>ring
theorem positive_scalar (t:ℝ)(ht:1<t):0<scalar t:=by
  unfold scalar
  exact div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr ht)) (Gamma_pos_of_pos (by linarith)))
    (mul_pos (mul_pos (dpos _) (sqrt_pos.mpr pi_pos)) (pow_pos (Gamma_pos_of_pos (show 0<A t by unfold A;linarith)) _))
#print axioms transform
end
end AdS4CFT3.MellinKKContactTransform
