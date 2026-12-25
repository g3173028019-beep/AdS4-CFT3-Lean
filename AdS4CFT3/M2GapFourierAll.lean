import AdS4CFT3.M2RankThreeMixed
/-! # All sech-power leg transforms from rational-polynomial Mellin recurrences -/
namespace AdS4CFT3.M2GapFourierAll
noncomputable section
open MeasureTheory M2RankThreeFourier M2RankThreeMeasure M2RankThreeMixed
open Polynomial Complex
abbrev RP:=Polynomial ℚ
abbrev CP:=RP×RP
def pe (q:ℝ):RP→+*ℝ:=Polynomial.eval₂RingHom (algebraMap ℚ ℝ) q
@[simp] lemma pc (q:ℝ) (s:ℚ):pe q (C s)=(s:ℝ):=by simp [pe]
@[simp] lemma px (q:ℝ):pe q X=q:=by simp [pe]
def ze (q:ℝ) (r:CP):ℂ:=(pe q r.1:ℂ)+(pe q r.2:ℂ)*I
def cpMul (a b:CP):CP:=(a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
lemma cmul (q:ℝ) (a b:CP):ze q (cpMul a b)=ze q a*ze q b:=by
  simp only [ze,cpMul,map_sub,map_mul,map_add,ofReal_sub,ofReal_mul,ofReal_add]
  linear_combination -(pe q a.2:ℂ)*(pe q b.2:ℂ)*Complex.I_sq
def vPair:CP:=(C (1/2),X)
lemma z_v (q:ℝ):ze q vPair=vp q:=by norm_num [ze,vPair,vp];ring
def stair (m:ℕ):CP:=(C (1/((m:ℚ)*(m+1)))*(C ((m:ℚ)^2-1/4)+X^2),-C (1/((m:ℚ)*(m+1)))*X)
lemma z_stair (n:ℕ) (q:ℝ):ze q (stair (n+1))=
    ((((n+1:ℕ):ℂ)^2-vp q^2)/(((n+1:ℕ):ℂ)*((n+2:ℕ):ℂ))):=by
  simp only [ze,stair,map_mul,map_pow,map_add,map_neg,pc,px,vp]
  push_cast
  have h1:(n:ℂ)+1≠0:=by exact_mod_cast (show n+1≠0 by omega)
  have h2:(n:ℂ)+2≠0:=by exact_mod_cast (show n+2≠0 by omega)
  have h2':(n:ℂ)+1+1≠0:=by convert h2 using 1 <;>ring
  have E:(1/2+I*(q:ℂ))^2=(1/4-(q:ℂ)^2)+(q:ℂ)*I:=by linear_combination (q:ℂ)^2*Complex.I_sq
  rw [E];field_simp [h1,h2,h2'] <;>ring
/-- n indexes the (n+1)-st bilateral hyperbolic moment. -/
def ladderP:ℕ→CP
| 0=>(1,0)
| 1=>vPair
| n+2=>cpMul (stair (n+1)) (ladderP n)
def base (n:ℕ) (q:ℝ):ℂ:=(Cc q:ℂ)+(((-1:ℝ)^n*Ss q:ℝ):ℂ)*I
def ip (n:ℕ) (q:ℝ):ℂ:=∫x:ℝ,ker (n+1) (vp q) x
lemma ip_step (n:ℕ) (q:ℝ):ip (n+2) q=
    ((((n+1:ℕ):ℂ)^2-vp q^2)/(((n+1:ℕ):ℂ)*((n+2:ℕ):ℂ)))*ip n q:=by
  have ha:A (n+1) (vp q)≠0:=by
    intro h;have r:=congrArg Complex.re h;push_cast [A,vpRe] at r;norm_num [A,vpRe] at r;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hb:B (n+1) (vp q)≠0:=by
    intro h;have r:=congrArg Complex.re h;push_cast [B,vpRe] at r;norm_num [B,vpRe] at r;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hg1:Gamma (((n+1:ℕ):ℂ))=(n.factorial:ℂ):=by push_cast;exact Complex.Gamma_nat_eq_factorial n
  have hg3:Gamma (((n+1+2:ℕ):ℂ))=((n+2).factorial:ℂ):=by convert Complex.Gamma_nat_eq_factorial (n+2) using 1 <;>push_cast <;>ring
  change (∫x:ℝ,ker ((n+1)+2) (vp q) x)=_*∫x:ℝ,ker (n+1) (vp q) x
  rw [bilateral_beta (by rw [vpRe];push_cast;rw [abs_of_pos (by norm_num:0<(1/2:ℝ))];linarith [Nat.cast_nonneg (α:=ℝ) n]),
    stepAB ha hb,bilateral_beta (by rw [vpRe];push_cast;rw [abs_of_pos (by norm_num:0<(1/2:ℝ))];linarith [Nat.cast_nonneg (α:=ℝ) n]),hg3,hg1,
    Nat.factorial_succ (n+1),Nat.factorial_succ n,pow_add]
  have hn:((n.factorial:ℕ):ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have h1:(n:ℂ)+1≠0:=by exact_mod_cast (show n+1≠0 by omega)
  have h2:(n:ℂ)+2≠0:=by exact_mod_cast (show n+2≠0 by omega)
  have h2':(n:ℂ)+1+1≠0:=by convert h2 using 1 <;>ring
  push_cast;field_simp [h1,h2,h2',hn] <;>ring
theorem all_bilateral (n:ℕ) (q:ℝ):ip n q=(rr q:ℂ)*ze q (ladderP n)*base n q:=by
  induction n using Nat.twoStepInduction with
  | zero=>unfold ip;rw [first (by rw [vpRe];norm_num),dnform];simp [base,ladderP,ze]
  | one=>
    unfold ip;rw [second (by rw [vpRe];norm_num) (by simpa using neReal q 0 (by norm_num)),
      show (Real.pi:ℂ)*vp q/Complex.sin (Real.pi*vp q/2)=vp q*((Real.pi:ℂ)/Complex.sin (Real.pi*vp q/2)) by ring,dsform]
    rw [ladderP,z_v];simp [base];ring
  | more n ih _=>
    rw [ip_step,ih,ladderP,cmul,z_stair]
    simp [base,pow_add];ring
def ccP (n:ℕ):RP:=(ladderP n).1
def ssP (n:ℕ):RP:= -(C ((-1:ℚ)^n))*(ladderP n).2
lemma projected (n:ℕ) (q:ℝ):L (n+1) q=
    rr q*(pe q (ccP n)*Cc q+pe q (ssP n)*Ss q):=by
  have he:=congrArg Complex.re (all_bilateral n q)
  change L (n+1) q=_ at he
  have ec:((-1:ℂ)^n)=(((-1:ℝ)^n:ℝ):ℂ):=by push_cast;rfl
  have hr:((-1:ℂ)^n).re=(-1:ℝ)^n:=by rw [ec];rfl
  have hi:((-1:ℂ)^n).im=0:=by rw [ec];rfl
  rw [he];simp [base,ze,ccP,ssP,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,hr,hi];ring
def legP (n:ℕ):CP:=(C 2*(ccP n-ccP (n+1)),C 2*(ssP n-ssP (n+1)))
def numerator (n:ℕ) (q:ℝ):ℝ:=pe q (legP n).1*Cc q+pe q (legP n).2*Ss q
theorem transform (n:ℕ) (q:ℝ):F (leg n) q=((rr q*numerator n q:ℝ):ℂ):=by
  have he:leg n=(fun x=>mid n x-mid (n+2) x):=by funext x;rw [same];unfold leg g mid;ring
  rw [he,gap];apply congrArg Complex.ofReal
  rw [projected,show n+2=(n+1)+1 from rfl,projected];simp [numerator,legP];ring
#print axioms all_bilateral
#print axioms transform
end
end AdS4CFT3.M2GapFourierAll

