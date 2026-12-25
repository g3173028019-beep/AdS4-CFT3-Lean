import AdS4CFT3.MellinEvenMixedLoop
/-! # Separate finite-radius master transforms of the even R|R⁴ highest log

The digamma and hypergeometric pieces carry respectively a cubic and a
quartic, with different radial Gamma shifts. The Selberg/Barnes angular
source is independent of t after [0040] projection. Resolve the complete
triangular scalar descendant tower, without guessing OPE eigenvalues. -/
namespace AdS4CFT3.MellinEvenMixedInversion
open Real Finset MellinOddKKSource MellinOddKKThreshold MellinOddKKInverse MellinOddKKChu
open MellinOddMixedLoop MellinEvenMixedLoop MellinEvenKKR4Physical
noncomputable section
def p (b:Bool)(i:ℝ):ℝ:=if b then quart (2*i+6) else J (2*i+6)
def c (b:Bool)(s:ℝ):Fin 5→ℝ:=if b then
  ![11200*s^4-10920*s^3+13760*s^2-5460*s+1026,-44800*s^3-34440*s^2-39560*s-8580,
    67200*s^2+101640*s+59400,-44800*s-56280,11200]
  else ![-2520*s^3+8960*s^2-9160*s+2592,7560*s^2-10360*s+2720,1400-7560*s,2520,0]
def S (r:ℕ):ℝ:=9/2+r
def H (b:Bool):ℝ:=if b then 1/2 else 3
def L₀ (b:Bool):ℝ:=11/2-H b
def multi (b:Bool)(r j:ℕ):ℝ:=rising j (S r)*rising j ((r:ℝ)+L₀ b)/rising j (L₀ b)
def baseP (T:ℝ):ℝ:=(T-1)*(T+1)^2*(T+4)^2*(T+6)
def physP (b:Bool)(r:ℕ):ℝ:=let T:=ch r;baseP T*(if b then (5*T^2+25*T+6)/192 else 1)
def C (b:Bool):ℝ:=3*C₄ 1/(2*π^2)*(if b then 524288/315*sqrt π else 1024/105)
def raw (b:Bool)(i:ℕ):ℝ:=C b*p b i/(i.factorial*Gamma (H b+i))
theorem lpos (b:Bool):0<L₀ b:=by cases b <;>norm_num [L₀,H]
theorem hp (b:Bool):0<H b:=by cases b <;>norm_num [H]
theorem source_poly (b:Bool)(i s:ℝ):p b i=∑j:Fin 5,c b s j*rising j.val (s+i):=by
  cases b <;>norm_num [c,p,J,quart,Fin.sum_univ_succ,rising] <;>ring
theorem split (b:Bool)(r:ℕ)(s h:ℝ)(hs:0<s):
    MellinOddKKChu.sum r s h (fun i=>p b i)=∑j:Fin 5,c b s j*MellinOddKKChu.sum r (s+j.val) h 1:=by
  unfold MellinOddKKChu.sum;simp only [mul_sum,sum_comm (s:=univ) (t:=range (r+1)),Pi.one_apply,mul_one]
  apply sum_congr rfl;intro i _;rw [source_poly b (i:ℝ) s,mul_sum];apply sum_congr rfl;intro j _
  unfold seq;rw [show s+(j.val:ℝ)+i=s+i+j.val by ring,positive_shift (by positivity:0<s+i)];ring
theorem vals (b:Bool)(r j:ℕ):val r (S r+j) (H b)=val r (S r) (H b)*multi b r j:=by
  induction j with
  | zero=>simp [multi,rising]
  | succ j ih=>
    have k:0<S r+j:=by unfold S;positivity
    have v:S r+j-H b-r+1=L₀ b+j:=by unfold S L₀;ring
    have e:S r+j-H b+1=(r:ℝ)+L₀ b+j:=by unfold S L₀;ring
    have g:=lpos b
    rw [Nat.cast_succ,←add_assoc,raise r (S r+j) (H b) k (by rw [v];positivity) (by rw [e];positivity),ih,v,e]
    unfold multi;rw [rising,rising,rising]
    simp only [div_eq_mul_inv,mul_inv_rev];rw [show L₀ b+j=j+L₀ b by ring];ring
theorem transform (b:Bool)(r:ℕ):MellinOddKKChu.sum r (S r) (H b) (fun i=>p b i)=val r (S r) (H b)*physP b r:=by
  have hs:0<S r:=by unfold S;positivity
  rw [split _ _ _ _ hs]
  have v (j:Fin 5):MellinOddKKChu.sum r (S r+j.val) (H b) 1=val r (S r) (H b)*multi b r j.val:=by
    rw [base _ _ _ (by positivity) (hp b) (by
      rw [show S r+j.val-H b-r+1=L₀ b+j.val by unfold S L₀;ring];positivity [lpos b]),vals]
  simp only [v];cases b <;>norm_num [c,Fin.sum_univ_succ,multi,physP,baseP,ch,rising,S,L₀,H] <;>ring
theorem factored (i:ℕ):MellinEvenMixedLoop.row i=raw false i+raw true i:=by
  have g₀:Gamma (H false+i)=((i+2).factorial:ℝ):=by
    rw [show H false+i=((i+2:ℕ):ℝ)+1 by unfold H;push_cast;ring,Gamma_nat_eq_factorial]
  have g₁:Gamma (H true+i)=(MellinTwistFourOPE.hf i:ℝ)*sqrt π:=gh i (by norm_num [H];ring)
  have f:(i+2).factorial=(i+2)*((i+1)*i.factorial):=by rw [Nat.factorial_succ,Nat.factorial_succ]
  have a:(MellinTwistFourOPE.hf (i+3):ℝ)=((i:ℝ)+5/2)*((i:ℝ)+3/2)*((i:ℝ)+1/2)*(MellinTwistFourOPE.hf i:ℝ):=by
    rw [MellinDescendantWeights.hf_succ (i+2),MellinDescendantWeights.hf_succ (i+1),MellinDescendantWeights.hf_succ i];push_cast;ring
  have h:0<(MellinTwistFourOPE.hf i:ℝ):=by exact_mod_cast MellinEvenKKR4Sum.hp i
  unfold MellinEvenMixedLoop.row MellinEvenMixedLoop.radial coeff raw
  rw [show 2*poly (MellinEvenMixedLoop.E (i+2))*MellinFlatPoleMaster.w (i+2)=poly (MellinEvenMixedLoop.E (i+2))*(2*MellinFlatPoleMaster.w (i+2)) by ring,
    wfac,g₀,g₁,show MellinEvenMixedLoop.E (i+2)=2*(i:ℝ)+6 by unfold MellinEvenMixedLoop.E;push_cast;ring,f,a]
  simp only [C,p,Bool.false_eq_true,ite_false,ite_true]
  unfold poly HC;push_cast
  field_simp [h.ne',(sqrt_pos.mpr pi_pos).ne',pi_ne_zero,show (i.factorial:ℝ)≠0 by exact_mod_cast i.factorial_ne_zero,
    show (i:ℝ)+2≠0 by positivity,show (i:ℝ)+1≠0 by positivity,
    show (i:ℝ)+5/2≠0 by positivity,show (i:ℝ)+3/2≠0 by positivity,show (i:ℝ)+1/2≠0 by positivity] <;>ring
def packed (b:Bool)(r:ℕ):ℝ:=C b/(r.factorial*Gamma (11/2+2*r-1))*val r (S r) (H b)*physP b r
theorem closed (b:Bool)(r:ℕ):L (11/2) (raw b) r=packed b r:=by
  have conv:L (11/2) (raw b) r=C b/(r.factorial*Gamma (11/2+2*r-1))*
     MellinOddKKChu.sum r (S r) (H b) (fun i=>p b i):=by
    unfold L MellinOddKKChu.sum;rw [mul_sum];apply sum_congr rfl;intro i hi
    have e:i≤r:=by have :=mem_range.mp hi;omega
    rw [Nat.cast_choose ℝ e];unfold l raw seq S
    rw [show 11/2+(i:ℝ)+r-1=9/2+r+i by ring]
    field_simp [show (r.factorial:ℝ)≠0 by exact_mod_cast r.factorial_ne_zero] <;>ring
  rw [conv,transform];unfold packed;ring
def scale (r:ℕ):ℝ:=MellinKKContactTransform.scalar (ch r)
def log2 (r:ℕ):ℝ:=(packed false r+packed true r)/scale r
theorem positive_scale (r:ℕ):0<scale r:=MellinKKContactTransform.positive_scalar _ (MellinEvenKKFromBulk.hp r)
theorem inferred (f:ℕ→ℝ)(expansion:∀m,MellinEvenMixedLoop.row m=K (11/2) (fun r=>scale r*f r) m)(r:ℕ):
    f r=log2 r:=by
  have l:L (11/2) MellinEvenMixedLoop.row r=packed false r+packed true r:=by
    rw [←closed false,←closed true];unfold L;simp only [factored,mul_add,sum_add_distrib]
  rw [show MellinEvenMixedLoop.row=K (11/2) (fun i=>scale i*f i) by funext m;exact expansion m,
    inverse _ (by norm_num)] at l
  unfold log2;apply (eq_div_iff (positive_scale r).ne').2;linear_combination l
#print axioms factored
#print axioms inferred
end
end AdS4CFT3.MellinEvenMixedInversion
