import AdS4CFT3.MellinOddKKPhase
import AdS4CFT3.MellinKKPhaseAbsolute
/-! # Absolute odd-versus-even cut: finite ratio before the common flat limit

The two rows have different Gamma parities. We compare consecutive twists
using only their actual positive charge sums, separate the factors, and
derive their high-energy equality from the Wallis product. No continuation
of a nonexistent p=2 odd GFFT operator is used. -/
namespace AdS4CFT3.MellinOddKKRadial
open Real Filter Finset MellinOddKKR4 MellinOddKKPhase MellinEvenKKR4Sum
open MellinEvenKKConvolution MellinTwistFourOPE
open scoped Topology
noncomputable section
def V (m:ℕ):ℚ:=2*(2*(m:ℚ)+4)*H (m+2)*H (m+4)/((2*(m:ℚ)+3)*(2*m+9/2))
def G (m:ℕ):ℚ:=((m:ℚ)+1/2)*(2*m+5)/((m+4)*(2*m+9/2))
def B (m:ℕ):ℚ:=(2*(m:ℚ)+9)/(2*m+1)
theorem v (m:ℕ):vO m=V m*vHead m:=by
  unfold vO V vHead H
  rw [show 2*m+13=(2*m+12)+1 by omega,pow_succ,MellinDescendantWeights.hf_succ (2*m+4)]
  change _=((2*(2*(m:ℚ)+4)*(hf (m+3)/f (m+2))*(hf (m+5)/f (m+4)))/_)*_
  push_cast;field_simp [(fp _).ne',(hp _).ne',show 2*(m:ℚ)+3≠0 by positivity,
    show 2*(m:ℚ)+9/2≠0 by positivity,show 2*(m:ℚ)+4+1/2≠0 by positivity] <;>ring
theorem g (m:ℕ):gO m=G m*gHead m:=by
  unfold gO G gHead
  rw [MellinDescendantWeights.hf_succ m,MellinDescendantWeights.hf_succ (2*m+4),
    MellinKKPhaseGrowth.fs (2*m+4),MellinKKPhaseGrowth.fs (m+3)]
  push_cast;field_simp [(fp _).ne',(hp _).ne',show (m:ℚ)+4≠0 by positivity,
    show 2*(m:ℚ)+9/2≠0 by positivity,show 2*(m:ℚ)+4+1/2≠0 by positivity,
    show (m:ℚ)+3+1≠0 by positivity] <;>ring
theorem w (m:ℕ):massO m=(B m:ℝ)*(weight m:ℝ):=by
  unfold massO closed nO B weight;push_cast
  field_simp [show 2*(m:ℝ)+1≠0 by positivity] <;>ring
def ratio (m:ℕ):ℝ:=π^2*(V m:ℝ)^2/(G m:ℝ)*(B m:ℝ)
theorem weights (m:ℕ):
    π^2*((vO m)^2/gO m:ℚ)*massO m=ratio m*(factor m:ℝ)*(weight m:ℝ):=by
  rw [v,g,w];unfold ratio factor;push_cast
  simp only [div_eq_mul_inv,mul_inv_rev];ring
def r (a b:ℝ)(m:ℕ):ℝ:=((m:ℝ)+a)/(m+b)
theorem linear_ratio (a b:ℝ)(hb:0<b):Tendsto (r a b) atTop (𝓝 1):=by
  have den:Tendsto (fun m:ℕ=>(m:ℝ)+b) atTop atTop:=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=b))
  have e (m:ℕ):r a b m=1+(a-b)/((m:ℝ)+b):=by unfold r;field_simp [(by positivity:(m:ℝ)+b≠0)];ring
  simp only [show r a b=(fun m:ℕ=>1+(a-b)/((m:ℝ)+b)) by funext m;exact e m]
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=a-b)).div_atTop den)
theorem Hpos (m:ℕ):0<(H m:ℝ):=by
  have h:0<H m:=by unfold H;have :=hp (m+1);positivity
  exact_mod_cast h
theorem Hshift (j:ℕ):Tendsto (fun m=>(H (m+j):ℝ)/(H m:ℝ)) atTop (𝓝 1):=by
  induction j with
  | zero=>simpa only [Nat.add_zero,div_self (Hpos _).ne'] using (tendsto_const_nhds (α:=ℕ) (f:=atTop) (x:=(1:ℝ)))
  | succ j ih=>
    have e (m:ℕ):(H (m+(j+1)):ℝ)/(H m:ℝ)=r ((j:ℝ)+3/2) (j+1) m*((H (m+j):ℝ)/(H m:ℝ)):=by
      have u:=congrArg (fun t:ℚ=>(t:ℝ)) (Hsucc (m+j));push_cast at u
      unfold r;field_simp [(show (m:ℝ)+(j+1)≠0 by positivity),(Hpos m).ne']
      rw [←Nat.add_assoc]
      nlinarith only [u]
    simp only [e];simpa using (linear_ratio ((j:ℝ)+3/2) ((j:ℝ)+1) (by positivity)).mul ih
theorem Hbase:Tendsto (fun m=>(H m:ℝ)^2/((m:ℝ)+1)) atTop (𝓝 (1/π)):=by
  have e (m:ℕ):(H m:ℝ)^2/((m:ℝ)+1)=r (1/2) 1 m/(2*Wallis.W m):=by
    unfold r;field_simp [(Wallis.W_pos m).ne',show (m:ℝ)+1≠0 by positivity]
    nlinarith only [MellinKKPhaseGrowth.W m]
  simp only [e];have h:=(linear_ratio (1/2) 1 (by norm_num)).div
    ((tendsto_const_nhds (x:=(2:ℝ))).mul Wallis.tendsto_W_nhds_pi_div_two) (by positivity:2*(π/2)≠0)
  change Tendsto (fun m:ℕ=>r (1/2) 1 m/(2*Wallis.W m)) atTop (𝓝 (1/(2*(π/2)))) at h
  rw [show (2:ℝ)*(π/2)=π by ring] at h;exact h
theorem Vlim:Tendsto (fun m=>(V m:ℝ)) atTop (𝓝 (1/π)):=by
  have e (m:ℕ):(V m:ℝ)=r 2 (3/2) m*r 1 (9/4) m*((H (m+2):ℝ)/(H m:ℝ))*
      ((H (m+4):ℝ)/(H m:ℝ))*((H m:ℝ)^2/((m:ℝ)+1)):=by
    unfold V r;push_cast;field_simp [(Hpos m).ne',show (m:ℝ)+1≠0 by positivity,
      show (m:ℝ)+3/2≠0 by positivity,show (m:ℝ)+9/4≠0 by positivity,
      show 2*(m:ℝ)+3≠0 by positivity,show 2*(m:ℝ)+9/2≠0 by positivity] <;>ring
  simp only [e];simpa using (((((linear_ratio 2 (3/2) (by norm_num)).mul (linear_ratio 1 (9/4) (by norm_num))).mul (Hshift 2)).mul (Hshift 4)).mul Hbase)
theorem Glim:Tendsto (fun m=>(G m:ℝ)) atTop (𝓝 1):=by
  have e (m:ℕ):(G m:ℝ)=r (1/2) 4 m*r (5/2) (9/4) m:=by
    unfold G r;push_cast;field_simp [show (m:ℝ)+4≠0 by positivity,show (m:ℝ)+9/4≠0 by positivity,
      show 2*(m:ℝ)+9/2≠0 by positivity] <;>ring
  simp only [e];simpa using (linear_ratio (1/2) 4 (by norm_num)).mul (linear_ratio (5/2) (9/4) (by norm_num))
theorem Blim:Tendsto (fun m=>(B m:ℝ)) atTop (𝓝 1):=by
  have e (m:ℕ):(B m:ℝ)=r (9/2) (1/2) m:=by
    unfold B r;push_cast;field_simp [show (m:ℝ)+1/2≠0 by positivity,show 2*(m:ℝ)+1≠0 by positivity] <;>ring
  simp only [e];exact linear_ratio (9/2) (1/2) (by norm_num)
theorem matched:Tendsto ratio atTop (𝓝 1):=by
  have h:=(((tendsto_const_nhds (x:=π^2)).mul (Vlim.pow 2)).div Glim (by norm_num:(1:ℝ)≠0)).mul Blim
  change Tendsto ratio atTop (𝓝 (π^2*(1/π)^2/1*1)) at h
  rw [show π^2*(1/π)^2/1*1=1 by field_simp [pi_pos.ne']] at h;exact h
#print axioms weights
#print axioms matched
end
end AdS4CFT3.MellinOddKKRadial
