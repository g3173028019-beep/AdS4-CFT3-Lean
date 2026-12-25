import AdS4CFT3.MellinOddGravityBarnes
import AdS4CFT3.MellinOddGravityGauss
/-! # Fully summed crossed supergravity propagator at the odd KK threshold

Both summation orders are justified by absolute convergence. No OPE row
or hypergeometric summation is assumed: the inner gauge-independent radial
weight follows from the Gauss telescoper, and the outer Barnes descendant
series telescopes with an independently bounded remainder. -/
namespace AdS4CFT3.MellinOddGravityTower
open Real Filter Finset MellinOddGravityBarnes MellinOddGravityResolvent MellinOddKKThreshold
open MellinTwistFourOPE MellinEvenKKR4Sum
open scoped Topology
noncomputable section
def tailR (x y:ℝ)(n:ℕ):ℝ:=Gamma (x+n)/Gamma (y-1+n)
theorem tail_zero {x y:ℝ}(hx:0<x)(hy:x+2≤y):
    Tendsto (tailR x y) atTop (𝓝 0):=by
  have k:0<y-1:=by linarith
  have hd:Tendsto (fun n:ℕ=>x+(n:ℝ)) atTop atTop:=by
    simpa [add_comm] using (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=x))
  have v:Tendsto (fun n:ℕ=>Gamma x*x/(x+n)/Gamma (y-1)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=Gamma x*x)).div_atTop hd |>.div_const (Gamma (y-1))
  apply squeeze_zero (fun n=>by unfold tailR;positivity) (fun n=>?_) v
  unfold tailR;rw [positive_shift k n]
  rw [←div_div]
  exact div_le_div_of_nonneg_right (tail hx (by linarith:x+1≤y-1) n) (Gamma_pos_of_pos k).le
def ratio (x y:ℝ)(n:ℕ):ℝ:=Gamma (x+n)/Gamma (y+n)
theorem simple {x y:ℝ}(hx:0<x)(hy:x+2≤y):
    HasSum (ratio x y) (tailR x y 0/(y-x-1)):=by
  have gap:0<y-x-1:=by linarith
  have s (n:ℕ):ratio x y n=(tailR x y n-tailR x y (n+1))/(y-x-1):=by
    have yp:0<y-1+n:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
    unfold ratio tailR;push_cast
    rw [show x+((n:ℝ)+1)=(x+n)+1 by ring,show y-1+((n:ℝ)+1)=y+n by ring,
      show y+(n:ℝ)=(y-1+n)+1 by ring,Gamma_add_one (by positivity:x+(n:ℝ)≠0),Gamma_add_one yp.ne']
    field_simp [gap.ne',(Gamma_pos_of_pos yp).ne',yp.ne'] <;>ring
  have f (N:ℕ):∑n∈range N,ratio x y n=(tailR x y 0-tailR x y N)/(y-x-1):=by
    induction N with
    | zero=>simp
    | succ n ih=>rw [sum_range_succ,ih,s n];ring
  have yy:0<y:=by linarith
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n=>by unfold ratio;positivity) _).2
  simp only [f];simpa using ((tendsto_const_nhds (x:=tailR x y 0)).sub (tail_zero hx hy)).div_const (y-x-1)
def B (b:ℕ):ℝ:=(b:ℝ)+3
def a (b:ℕ):ℝ:=B b+1/2
def A (b:ℕ):ℝ:=a b/2
def x (b m:ℕ):ℝ:=B b+m
def w (b m:ℕ):ℝ:=(hf m:ℝ)^2/((f m:ℝ)*Gamma (x b m))
def C (b n:ℕ):ℝ:=Gamma (a b+n)^2*Gamma (a b)^2/Gamma (2*a b+n)
def F (b n m:ℕ):ℝ:=w b m*coef (A b) (A b) (A b) (A b) (x b m) n
def measured (b m:ℕ):ℂ:=(w b m:ℂ)*BarnesFirst.B (U (A b) (A b) (A b) (A b) (x b m) 0)
def answer (b:ℕ):ℝ:=2*Gamma (a b)^2*Gamma (B b)/Gamma (2*a b)
theorem pp (b:ℕ):0<A b:=by unfold A a B;positivity
theorem dist (b m:ℕ):A b+1≤x b m:=by unfold A a B x;unfold B;linarith [Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) m]
theorem wn (b m:ℕ):0≤w b m:=by
  have fm:0<(f m:ℝ):=by exact_mod_cast fp m
  unfold w x B;positivity
theorem nonnegF (b n m:ℕ):0≤F b n m:=
  mul_nonneg (wn b m) (pos (pp b) (pp b) (pp b) (pp b) (dist b m) n).le
theorem term (b n m:ℕ):F b n m=C b n*(MellinOddGravityGauss.a (b+n+2+1) m:ℝ):=by
  have val:BarnesFirst.val (A b+n) (A b) (A b) (A b)=C b n:=by
    unfold BarnesFirst.val C A
    rw [show a b/2+n+a b/2=a b+n by ring,show a b/2+a b/2=a b by ring,
      show a b+n+a b/2+a b/2=2*a b+n by ring];ring
  have hp:0<x b m:=by unfold x B;positivity
  have gs:=positive_shift hp (n+1)
  have e:x b m+(n+1:ℕ)=((m+(b+n+2+1):ℕ):ℝ)+1:=by unfold x B;push_cast;ring
  rw [e,Gamma_nat_eq_factorial] at gs
  have fac (n:ℕ):(f n:ℝ)=(n.factorial:ℝ):=by unfold f;push_cast;rfl
  unfold F w coef MellinOddGravityGauss.a;rw [val];push_cast;rw [fac (m+(b+n+2+1)),gs]
  simp only [div_eq_mul_inv,mul_inv_rev];ring
theorem column (b n:ℕ):HasSum (F b n) (Gamma (a b)^2*ratio (B b) (2*a b) n):=by
  have h:HasSum (F b n) (C b n*MellinOddGravityGauss.S (b+n+2)):=by
    exact ((MellinOddGravityGauss.gauss (b+n+2)).mul_left (C b n)).congr_fun (fun m=>term b n m)
  convert h using 1
  unfold C MellinOddGravityGauss.S ratio
  rw [show ((b+n+2:ℕ):ℝ)+1=B b+n by unfold B;push_cast;ring,
    show ((b+n+2:ℕ):ℝ)+3/2=a b+n by unfold a B;push_cast;ring]
  have u:0<a b+n:=by unfold a B;positivity
  field_simp [(Gamma_pos_of_pos u).ne'] <;>ring
theorem outer (b:ℕ):HasSum (fun n=>Gamma (a b)^2*ratio (B b) (2*a b) n) (answer b):=by
  have bb:0<B b:=by unfold B;positivity
  have hy:B b+2≤2*a b:=by unfold a B;linarith [Nat.cast_nonneg (α:=ℝ) b]
  have h:=(simple bb hy).mul_left (Gamma (a b)^2)
  convert h using 1
  unfold answer tailR;simp only [Nat.cast_zero,add_zero]
  have u:0<2*a b-1:=by unfold a B;linarith [Nat.cast_nonneg (α:=ℝ) b]
  have gu:0<Gamma (2*a b-1):=Gamma_pos_of_pos u
  have gg:Gamma (2*a b)=(2*a b-1)*Gamma (2*a b-1):=by
    conv_lhs=>rw [show 2*a b=(2*a b-1)+1 by ring,Gamma_add_one u.ne']
  rw [gg,show 2*a b-B b-1=(2*a b-1)/2 by unfold a;ring]
  field_simp [u.ne',gu.ne'] <;>ring
theorem tower (b:ℕ):HasSum (measured b) (answer b:ℂ):=by
  have cc (n:ℕ):(∑'m,F b n m)=Gamma (a b)^2*ratio (B b) (2*a b) n:=(column b n).tsum_eq
  have comb:Summable (Function.uncurry (F b)):=by
    apply (summable_prod_of_nonneg (f:=Function.uncurry (F b)) (fun p=>nonnegF b p.1 p.2)).2
    exact ⟨fun n=>(column b n).summable,by simpa only [Function.uncurry_apply_pair,cc] using (outer b).summable⟩
  have ts:(∑'m,∑'n,F b n m)=answer b:=by rw [comb.tsum_comm];simp only [cc];exact (outer b).tsum_eq
  have r:HasSum (fun m=>∑'n,F b n m) (answer b):=ts ▸ comb.prod_symm.prod.hasSum
  have id (m:ℕ):measured b m=((∑'n,F b n m:ℝ):ℂ):=by
    unfold measured F;rw [(measure (pp b) (pp b) (pp b) (pp b) (dist b m)).2,tsum_mul_left,Complex.ofReal_mul]
  exact (Complex.ofRealCLM.hasSum r).congr_fun (fun m=>by simpa using id m)
#print axioms tower
end
end AdS4CFT3.MellinOddGravityTower
