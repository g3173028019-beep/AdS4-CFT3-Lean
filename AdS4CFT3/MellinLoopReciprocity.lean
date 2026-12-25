import AdS4CFT3.MellinLoopTail
import AdS4CFT3.MellinAngularRemainder
/-! # Conformal-spin reciprocity of the R|R⁴ inversion, with signed error
Using s=J²=n(n+1), all approximants are rational functions of s, with no
independent odd powers of J. At every chosen truncation order there is a
convergent finite-spin inequality directly against the physical integral. -/
namespace AdS4CFT3.MellinLoopReciprocity
open Real MeasureTheory Set Filter Finset
open MellinInversionSequence (P)
open MellinAngularRemainder (A expQ)
open MellinCrossedChannels (a₃ b₃)
noncomputable section
def J (n:ℕ):ℚ:=(n:ℚ)*(n+1)
def D (s:ℚ):ℕ→ℚ
  | 0=>s
  | m+1=>(s-((m:ℚ)+1)*(m+2))*D s m
def F (s:ℚ)(m:ℕ):ℚ:=(m.factorial:ℚ)^2/D s m
theorem gap (n m:ℕ)(hm:m+1<n):0<J n-((m:ℚ)+1)*(m+2):=by
  have h0:(m:ℚ)+1<n:=by exact_mod_cast hm
  have h:0<(n:ℚ)-m-1:=by linarith
  unfold J;rw [show (n:ℚ)*(n+1)-(m+1)*(m+2)=(n-m-1)*(n+m+2) by ring];positivity
theorem D_pos (n m:ℕ)(hm:m<n):0<D (J n) m:=by
  induction m with
  | zero=>
    unfold D J
    have h:0<(n:ℚ):=by exact_mod_cast hm
    positivity
  | succ m ih=>exact mul_pos (gap n m hm) (ih (by omega))
theorem raising (n m:ℕ)(hm:m+1<n):(J n-((m:ℚ)+1)*(m+2))*P n (m+1)=((m:ℚ)+1)^2*P n m:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show m+2≤n by omega)
  have h0:=MellinPureMoment.exact_moment m (k+1);rw [show m+(k+1)+1=m+2+k by omega] at h0
  have h1:=MellinPureMoment.exact_moment (m+1) k;rw [show m+1+k+1=m+2+k by omega] at h1
  rw [h0,h1,show 2*(m+1)+k+2=(2*m+(k+1)+2)+1 by omega,Nat.factorial_succ (2*m+(k+1)+2),Nat.factorial_succ m,Nat.factorial_succ k]
  unfold J;push_cast;field_simp [Nat.factorial_ne_zero] <;>ring
theorem pure (n m:ℕ)(hm:m<n):P n m=F (J n) m:=by
  induction m with
  | zero=>
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have h:=MellinLoopTail.rising 0 k;simpa [F,J,D,Nat.ascFactorial,mul_comm,mul_left_comm,mul_assoc] using h
  | succ m ih=>
    have e:=raising n m hm;rw [ih (by omega)] at e;unfold F at e ⊢
    apply (eq_div_iff (D_pos n (m+1) hm).ne').2
    rw [D,Nat.factorial_succ];push_cast;field_simp [(D_pos n m (by omega)).ne'] at e
    linear_combination e
def series (s:ℚ)(m k:ℕ):ℕ→ℚ
  | 0=>0
  | K+1=>F s m/(2*(k:ℚ)+1)-series s (m+1) (k+1) K
theorem rational (n m k K:ℕ)(hm:m+K<n):expQ n m k K=series (J n) m k K:=by
  induction K generalizing m k with
  |zero=>rfl
  |succ K ih=>rw [expQ,series,pure n m (by omega),ih _ _ (by omega)]
def approx (s:ℚ)(K:ℕ):ℚ:=∑i:Fin 7,(a₃ i*F s i.val+9*b₃ i*series s (i.val+1) 0 K)
def err (s:ℚ)(K:ℕ):ℚ:=∑i:Fin 7,9*b₃ i*F s (i.val+1+K)/(2*(K:ℚ)+1)
theorem bpos (i:Fin 7):0≤b₃ i:=by fin_cases i <;>decide
theorem enclosure (j K:ℕ)(hj:K≤j):let n:=j+8
    0≤(-1:ℝ)^K*(MellinLoopAsymptotic.M n-(approx (J n) K:ℝ)) ∧
    (-1:ℝ)^K*(MellinLoopAsymptotic.M n-(approx (J n) K:ℝ))≤(err (J n) K:ℝ):=by
  dsimp only
  let n:=j+8
  let R (i:Fin 7):ℝ:=9*(b₃ i:ℝ)*((-1:ℝ)^K*(A n (i.val+1) 0-(expQ n (i.val+1) 0 K:ℝ)))
  have hh (i:Fin 7):i.val+1+K<n:=by dsimp [n];omega
  have row (i:Fin 7):0≤R i ∧ R i≤(9*b₃ i*F (J n) (i.val+1+K)/(2*(K:ℚ)+1):ℚ):=by
    have b:=MellinAngularRemainder.signed n (i.val+1) 0 K (hh i);simp only [Nat.zero_add] at b
    have bp:0≤(b₃ i:ℝ):=by exact_mod_cast bpos i
    constructor
    · exact mul_nonneg (by positivity) b.1
    · unfold R;push_cast;rw [←pure _ _ (hh i)];convert! mul_le_mul_of_nonneg_left b.2 (show 0≤9*(b₃ i:ℝ) by positivity) using 1;ring
  have eq:(-1:ℝ)^K*(MellinLoopAsymptotic.M n-(approx (J n) K:ℝ))=∑i:Fin 7,R i:=by
    rw [MellinLoopTail.crossed];unfold approx;push_cast;rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl;intro i _;unfold R MellinLoopTail.ang
    rw [MellinAngularRemainder.identity n (i.val+1) (by dsimp [n];omega),←pure n i.val (by dsimp [n];omega),←rational n (i.val+1) 0 K (hh i)];ring
  rw [eq];constructor
  · exact sum_nonneg (fun i _=>(row i).1)
  · unfold err;push_cast;apply sum_le_sum;intro i _;have h:=(row i).2;push_cast at h;exact h
def magR (s:ℚ):ℚ:=12288*(4*s-3)*(4*s+1)/(s*(s-2))
theorem mag (j:ℕ):MellinLoopRegge.mag j=magR (J (j+2)):=by
  unfold MellinLoopRegge.mag magR J;push_cast
  rw [show ((j:ℚ)+2)*(j+2+1)-2=(j+1)*(j+4) by ring];field_simp <;>ring
theorem physical (j K:ℕ)(hj:K≤j):let n:=j+8;let s:=J n
    ∃e:ℝ,0≤e ∧ e≤(err s K:ℝ) ∧ MellinLongLoop.shift (j+6)=
      -MellinLoopAsymptotic.C*(magR s:ℝ)*((approx s K:ℝ)+(-1)^K*e):=by
  dsimp only;obtain ⟨p,b⟩:=enclosure j K hj
  refine ⟨_,p,b,?_⟩;rw [MellinLoopAsymptotic.physical _ (by omega),mag,mul_assoc,mul_assoc]
  have sg:((-1:ℝ)^K)*(-1)^K=1:=by rw [←mul_pow];norm_num
  congr 2;rw [←mul_assoc,sg,one_mul];ring
#print axioms pure
#print axioms physical
end
end AdS4CFT3.MellinLoopReciprocity
