import AdS4CFT3.MellinOddMixedLoop
/-! # Closed radial inversion of the complete odd mixed absorptive part

Rather than using individual twist-degenerate eigenvalues, invert the
single surviving [0040] scalar pole tower of the complete R|R⁴ one-loop
Mellin amplitude. A quartic in the radial index turns into the eighth
degree factored polynomial in the physical twist. The output is the total
mixed unmixing sum, *not* any one of its ≥2 summands at twist ≥5. -/
namespace AdS4CFT3.MellinOddMixedInversion
open Real Finset MellinOddKKSource MellinOddKKThreshold MellinOddKKInverse MellinOddKKChu
open MellinOddMixedLoop MellinEvenKKR4Physical
noncomputable section
def c (s:ℝ):Fin 5→ℝ:=![11200*s^4-33320*s^3+46940*s^2-33010*s+9261,
    -44800*s^3+32760*s^2-38720*s+8190,67200*s^2+34440*s+25380,-44800*s-33880,11200]
theorem poly_basis (i s:ℝ):quart (2*i+7)=∑j:Fin 5,c s j*rising j.val (s+i):=by
  norm_num [c,quart,Fin.sum_univ_succ,rising];ring
def S (r:ℕ):ℝ:=11/2+r
def H:ℝ:=3/2
def mult (r j:ℕ):ℝ:=rising j (S r)*rising j ((r:ℝ)+5)/rising j 5
def PB (r:ℝ):ℝ:=(r+1)*(r+2)^2*(2*r+7)^2*(2*r+9)*(10*r^2+55*r+63)/12
theorem split (r:ℕ)(s H:ℝ)(hs:0<s):
    MellinOddKKChu.sum r s H (fun i=>quart (2*(i:ℝ)+7))=
    ∑j:Fin 5,c s j*MellinOddKKChu.sum r (s+j.val) H 1:=by
  unfold MellinOddKKChu.sum
  simp only [mul_sum,sum_comm (s:=univ) (t:=range (r+1)),Pi.one_apply,mul_one]
  apply sum_congr rfl;intro i _
  rw [poly_basis (i:ℝ) s,mul_sum]
  apply sum_congr rfl;intro j _
  unfold seq;rw [show s+(j.val:ℝ)+i=s+i+j.val by ring,positive_shift (by positivity:0<s+i)]
  ring
theorem vals (r j:ℕ):val r (S r+j) H=val r (S r) H*mult r j:=by
  induction j with
  | zero=>simp [mult,rising]
  | succ j ih=>
    have k:0<S r+j:=by unfold S;positivity
    have v:S r+j-H-r+1=5+j:=by unfold S H;ring
    have e:S r+j-H+1=(r:ℝ)+5+j:=by unfold S H;ring
    rw [Nat.cast_succ,←add_assoc,raise r (S r+j) H k (by rw [v];positivity) (by rw [e];positivity),ih,v,e]
    unfold mult;rw [rising,rising,rising]
    simp only [div_eq_mul_inv,mul_inv_rev];rw [show (5:ℝ)+j=j+5 by ring]
    ring
theorem transformed (r:ℕ):MellinOddKKChu.sum r (S r) H (fun i=>quart (2*(i:ℝ)+7))=val r (S r) H*PB r:=by
  have hs:0<S r:=by unfold S;positivity
  rw [split _ _ _ hs]
  have v (j:Fin 5):MellinOddKKChu.sum r (S r+j.val) H 1=val r (S r) H*mult r j.val:=by
    rw [base _ _ _ (by positivity) (by norm_num [H]) (by unfold S H;linarith [Nat.cast_nonneg (α:=ℝ) j.val]),vals]
  simp only [v];norm_num [c,Fin.sum_univ_succ,mult,PB,rising,S];ring
def constant:ℝ:=3*C₄ 1*524288/315*sqrt π
def raw (i:ℕ):ℝ:=3*C₄ 1*row i
theorem factored (i:ℕ):raw i=constant*quart (2*(i:ℝ)+7)/(i.factorial*Gamma (H+i)):=by
  have ga:Gamma (H+i)=(MellinTwistFourOPE.hf (i+1):ℝ)*sqrt π:=gh (i+1) (by unfold H;push_cast;ring)
  have h:0<(MellinTwistFourOPE.hf (i+1):ℝ):=by exact_mod_cast MellinEvenKKR4Sum.hp (i+1)
  have nn:0≤(i:ℝ):=Nat.cast_nonneg _
  have f:(i+3).factorial=(i+3)*((i+2)*((i+1)*i.factorial)):=by rw [Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
  have a:(MellinTwistFourOPE.hf (i+3):ℝ)=((i:ℝ)+5/2)*((i:ℝ)+3/2)*(MellinTwistFourOPE.hf (i+1):ℝ):=by
    rw [MellinDescendantWeights.hf_succ (i+2),MellinDescendantWeights.hf_succ (i+1)];push_cast;ring
  unfold raw row constant;rw [ga,f,a,show E (i+3)=2*(i:ℝ)+7 by unfold E;push_cast;ring]
  unfold poly;push_cast
  field_simp [h.ne',(sqrt_pos.mpr pi_pos).ne',show (i.factorial:ℝ)≠0 by exact_mod_cast i.factorial_ne_zero,
    show (i:ℝ)+3≠0 by positivity,show (i:ℝ)+2≠0 by positivity,show (i:ℝ)+1≠0 by positivity,
    show (i:ℝ)+5/2≠0 by positivity,show (i:ℝ)+3/2≠0 by positivity] <;>ring
def packed (r:ℕ):ℝ:=constant/(r.factorial*Gamma (13/2+2*r-1))*val r (S r) H*PB r
theorem closed (r:ℕ):L (13/2) raw r=packed r:=by
  have conv:L (13/2) raw r=constant/(r.factorial*Gamma (13/2+2*r-1))*
     MellinOddKKChu.sum r (S r) H (fun i=>quart (2*(i:ℝ)+7)):=by
    unfold L MellinOddKKChu.sum;rw [mul_sum]
    apply sum_congr rfl;intro i hi
    have e:i≤r:=by have :=mem_range.mp hi;omega
    rw [Nat.cast_choose ℝ e,factored];unfold l seq S
    rw [show 13/2+(i:ℝ)+r-1=11/2+r+i by ring]
    field_simp [show (r.factorial:ℝ)≠0 by exact_mod_cast r.factorial_ne_zero] <;>ring
  rw [conv,transformed];unfold packed;ring
def mixed (r:ℕ):ℝ:=packed r/MellinOddKKAllOPE.scalar 0 r
theorem scpos (r:ℕ):0<MellinOddKKAllOPE.scalar 0 r:=by
  unfold MellinOddKKAllOPE.scalar MellinOddKKDiagonal.t A
  have w:=wt (0+r);have p:0<MellinOddKKR4.o 0:=by norm_num [MellinOddKKR4.o]
  positivity
theorem inferred (f:ℕ→ℝ)(expansion:∀m,raw m=K (13/2) (fun r=>MellinOddKKAllOPE.scalar 0 r*f r) m)(r:ℕ):
    f r=mixed r:=by
  have z:=closed r
  rw [show raw=K (13/2) (fun r=>MellinOddKKAllOPE.scalar 0 r*f r) by funext m;exact expansion m,
    inverse _ (by norm_num)] at z
  unfold mixed;apply (eq_div_iff (scpos r).ne').2;linear_combination z
#print axioms inferred
end
end AdS4CFT3.MellinOddMixedInversion
