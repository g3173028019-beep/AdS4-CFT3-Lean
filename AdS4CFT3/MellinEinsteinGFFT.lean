import AdS4CFT3.MellinLongLoop
/-! # Physical GFFT spin–twist derivative in the Einstein one-loop subtraction
The Gamma normalization at general dimension and spin must not be frozen.
Along (τ,ℓ)=(2−2s,j+s) the nonconstant Gamma factors cancel to a finite
rising-product ratio; differentiating that ratio removes all Euler/log 2
conventions. -/
namespace AdS4CFT3.MellinEinsteinGFFT
open Real Finset Filter Set MellinTwistFourOPE
open scoped Topology
noncomputable section
def norm (t x:ℝ):ℝ:=(2*x+1)*sqrt π/8*(Gamma (t+x+3)/Gamma (t+x+5/2))*
    (Gamma ((t-1)/2)/Gamma (t/2))*(Gamma (x+t/2)/Gamma (x+(t+1)/2))
theorem integer (j:ℕ):norm 2 j=(a2 j:ℝ):=by
  unfold norm a2;norm_num only [show ((2:ℝ)-1)/2=1/2 by norm_num,show (2:ℝ)/2=1 by norm_num,
    show ((2:ℝ)+1)/2=3/2 by norm_num,Gamma_one_half_eq,Gamma_one,div_one]
  rw [show 2+(j:ℝ)+3=((j+4:ℕ):ℝ)+1 by push_cast;ring,show 2+(j:ℝ)+5/2=((j+4:ℕ):ℝ)+1/2 by push_cast;ring,
    show (j:ℝ)+3/2=((j+1:ℕ):ℝ)+1/2 by push_cast;ring,Gamma_nat_eq_factorial (j+4),Gamma_nat_eq_factorial j,halfG (j+4),halfG (j+1)]
  push_cast;field_simp [(MellinProtectedTower.hf_pos (j+4)).ne',(MellinProtectedTower.hf_pos (j+1)).ne',(sqrt_pos.mpr pi_pos).ne'] <;>ring
def prod (a:ℝ)(n:ℕ)(s:ℝ):=∏i∈range n,(a+i-s)
def S (a:ℝ)(n:ℕ):=∑i∈range n,1/(a+i)
theorem prod_pos {a s:ℝ}(h:s<a)(n:ℕ):0<prod a n s:=by
  unfold prod;apply Finset.prod_pos;intro i _;have p:0≤(i:ℝ):=Nat.cast_nonneg i;linarith
theorem factor (a s:ℝ)(n:ℕ)(h:s<a):Gamma (a+n-s)=Gamma (a-s)*prod a n s:=by
  induction n with
  | zero=>simp [prod]
  | succ n ih=>
    have nz:a+n-s≠0:=by have h0:0≤(n:ℝ):=Nat.cast_nonneg n;linarith
    unfold prod at *;rw [prod_range_succ];push_cast
    rw [show a+((n:ℝ)+1)-s=(a+n-s)+1 by ring,Gamma_add_one nz,ih];ring
theorem prodD (a:ℝ)(n:ℕ)(ha:0<a):HasDerivAt (prod a n) (-prod a n 0*S a n) 0:=by
  induction n with
  | zero=>rw [show prod a 0=(fun _=>1) by funext;simp [prod],show S a 0=0 by simp [S]];simpa using (hasDerivAt_const (0:ℝ) (1:ℝ))
  | succ n ih=>
    have p:0<a+n:=by positivity
    have d:=ih.mul ((hasDerivAt_id (0:ℝ)).const_sub (a+n))
    convert! d using 1
    · funext y;unfold prod;rw [prod_range_succ];rfl
    · unfold prod S;rw [prod_range_succ,sum_range_succ];simp only [sub_zero,id_eq];field_simp [p.ne'] <;>ring
def k (j:ℕ):ℝ:=sqrt π/8*(Gamma ((j:ℝ)+1)/Gamma ((j:ℝ)+3/2))
def diag (j:ℕ)(s:ℝ):=norm (2-2*s) (j+s)
def ratio (j:ℕ)(s:ℝ):=k j*(2*((j:ℝ)+s)+1)*(prod 1 (j+4) s/prod (1/2) (j+4) s)
theorem structural (j:ℕ){s:ℝ}(hs:s<1/2):diag j s=ratio j s:=by
  have h1:s<1:=by linarith
  have g1:0<Gamma (1-s):=Gamma_pos_of_pos (by linarith)
  have g2:0<Gamma (1/2-s):=Gamma_pos_of_pos (by linarith)
  unfold diag norm ratio k
  rw [show 2-2*s+(j+s)+3=1+((j+4:ℕ):ℝ)-s by push_cast;ring,
    show 2-2*s+(j+s)+5/2=1/2+((j+4:ℕ):ℝ)-s by push_cast;ring,
    show (2-2*s-1)/2=1/2-s by ring,show (2-2*s)/2=1-s by ring,
    show (j+s)+(1-s)=(j:ℝ)+1 by ring,show (j+s)+(2-2*s+1)/2=(j:ℝ)+3/2 by ring,factor 1 s (j+4) h1,factor (1/2) s (j+4) hs]
  have pd:=prod_pos hs (j+4)
  generalize e1:Gamma (1-s)=u at g1 ⊢;generalize e2:Gamma (1/2-s)=v at g2 ⊢
  generalize ep:prod (1/2) (j+4) s=d at pd ⊢;field_simp [g1.ne',g2.ne',pd.ne'] <;>ring
def logSlope (j:ℕ):ℚ:=1/(2*(j:ℚ)+1)+
    (∑i∈range (j+4),(1/(1/2+(i:ℚ))-1/(1+i:ℚ)))/2
theorem relation (j:ℕ):(logSlope j:ℝ)=1/(2*(j:ℝ)+1)+(S (1/2) (j+4)-S 1 (j+4))/2:=by
  unfold logSlope S;push_cast;rw [sum_sub_distrib]
theorem slope (j:ℕ):HasDerivAt (diag j) (2*(a2 j:ℝ)*(logSlope j:ℝ)) 0:=by
  have p:=prod_pos (by norm_num:(0:ℝ)<1/2) (j+4);have p':=prod_pos (by norm_num:(0:ℝ)<1) (j+4)
  have u:=(((hasDerivAt_id (0:ℝ)).const_add (j:ℝ)).const_mul 2).add_const 1
  have d:=(u.const_mul (k j)).mul ((prodD 1 (j+4) (by norm_num)).div (prodD (1/2) (j+4) (by norm_num)) p.ne')
  have e:diag j=ᶠ[𝓝 0] ratio j:=by filter_upwards [gt_mem_nhds (by norm_num:(0:ℝ)<1/2)] with s hs;exact structural j hs
  apply HasDerivAt.congr_of_eventuallyEq (f:=ratio j) _ e
  have c: k j*(2*(j:ℝ)+1)*(prod 1 (j+4) 0/prod (1/2) (j+4) 0)=(a2 j:ℝ):=by
    have h:=structural j (s:=0) (by norm_num);simpa [diag,ratio,integer] using h.symm
  rw [←c,relation];convert! d using 1
  simp only [id_eq,Pi.div_apply,Pi.mul_apply,add_zero,mul_one];field_simp [p.ne',p'.ne'] <;>ring
#print axioms slope
end
end AdS4CFT3.MellinEinsteinGFFT
