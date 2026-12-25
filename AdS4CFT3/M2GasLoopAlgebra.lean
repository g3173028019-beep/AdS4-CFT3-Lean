import AdS4CFT3.M2AdjointMoment
/-! # Finite-color hyperbolic loop equation for one adjoint and one framing -/
namespace AdS4CFT3.M2GasLoopAlgebra
noncomputable section
open Real Finset M2RankThreeMeasure
open scoped BigOperators
abbrev Cfg (n:ℕ):=Fin n→ℝ
variable {n:ℕ}
def tij (z:Cfg n) (i j:Fin n):ℝ:=tanh (z i-z j)
def sij (z:Cfg n) (i j:Fin n):ℝ:=S (z i-z j)
def kij (z:Cfg n) (i j:Fin n):ℝ:=(sinh (z i-z j)*cosh (z i-z j))⁻¹
lemma Tswap (z:Cfg n) (i j:Fin n):tij z j i= -tij z i j:=by simp only [tij,←neg_sub (z i) (z j),tanh_neg]
lemma Sswap (z:Cfg n) (i j:Fin n):sij z j i=sij z i j:=by simp only [sij,S,←neg_sub (z i) (z j),cosh_neg]
lemma Kswap (z:Cfg n) (i j:Fin n):kij z j i= -kij z i j:=by unfold kij;rw [show z j-z i= -(z i-z j) by ring,sinh_neg,cosh_neg,neg_mul,inv_neg]
@[simp] lemma Tdiag (z:Cfg n) (i:Fin n):tij z i i=0:=by simp [tij]
@[simp] lemma Sdiag (z:Cfg n) (i:Fin n):sij z i i=1:=by simp [sij,S]
@[simp] lemma Kdiag (z:Cfg n) (i:Fin n):kij z i i=0:=by simp [kij]
lemma tanh_difference (x y v:ℝ):tanh (x-v)-tanh (y-v)=sinh (x-y)*S (x-v)*S (y-v):=by
  rw [show x-y=(x-v)-(y-v) by ring,sinh_sub]
  simp only [tanh_eq_sinh_div_cosh,S];field_simp [(cosh_pos _).ne'] <;>ring
lemma harm_cross (x y v:ℝ) (h:x≠y):
    (sinh (x-y)*cosh (x-y))⁻¹*(tanh (x-v)-tanh (y-v))=S (x-y)*S (x-v)*S (y-v):=by
  rw [tanh_difference];unfold S
  have hz:sinh (x-y)≠0:=by simpa using sub_ne_zero.mpr h
  field_simp [hz,(cosh_pos _).ne']
lemma Kc (z:Cfg n) (h:Function.Injective z) (i j:Fin n) (v:ℝ):kij z i j*(tanh (z i-v)-tanh (z j-v))=
    if i=j then 0 else sij z i j*S (z i-v)*S (z j-v):=by
  by_cases eq:i=j
  · subst i;simp
  · rw [if_neg eq];exact harm_cross _ _ _ (h.ne eq)
lemma origin (x y:ℝ):(tanh x-tanh y)*tanh (x-y)=1-tanh x*tanh y-S (x-y)*S x*S y:=by
  have t:=M2AdjointMoment.addition y (x-y)
  rw [show y+(x-y)=x by ring] at t;linear_combination t
lemma triple (z:Cfg n) (i j k:Fin n):sij z i j*sij z i k*sij z j k=
      1-(tij z i j*tij z i k+tij z j i*tij z j k+tij z k i*tij z k j):=by
  have h:=M2AdjointMoment.addition (z i-z j) (z j-z k);rw [show z i-z j+(z j-z k)=z i-z k by ring] at h
  rw [Tswap z i j,Tswap z i k,Tswap z j k];unfold tij sij;linear_combination h
def grid (f:Fin n→Fin n→ℝ):ℝ:=∑i,∑j,f i j
def row (f:Fin n→Fin n→ℝ) (i:Fin n):ℝ:=∑j,f i j
def off (f:Fin n→Fin n→ℝ):ℝ:=grid (fun i j=>if i=j then 0 else f i j)
lemma grid_flip (f:Fin n→Fin n→ℝ):grid (fun i j=>f j i)=grid f:=Finset.sum_comm
lemma grid_add (f g:Fin n→Fin n→ℝ):grid (fun i j=>f i j+g i j)=grid f+grid g:=by simp [grid,Finset.sum_add_distrib]
lemma grid_sub (f g:Fin n→Fin n→ℝ):grid (fun i j=>f i j-g i j)=grid f-grid g:=by simp [grid,Finset.sum_sub_distrib]
lemma grid_neg (f:Fin n→Fin n→ℝ):grid (fun i j=> -f i j)= -grid f:=by simp [grid,Finset.sum_neg_distrib]
lemma grid_row (f:Fin n→Fin n→ℝ) (a:Fin n→ℝ):
    grid (fun i j=>f i j*a i)=∑i,row f i*a i:=by simp [grid,row,Finset.sum_mul]
lemma anti_sum {f:Fin n→Fin n→ℝ} (hf:∀i j,f j i= -f i j):grid f=0:=by
  have h:=grid_flip f
  have e:grid (fun i j=>f j i)= -grid f:=(congrArg grid (funext fun i=>funext fun j=>hf i j)).trans (grid_neg f)
  linarith
lemma paired_sum {f:Fin n→Fin n→ℝ} (hf:∀i j,f j i= -f i j) (a:Fin n→ℝ):
    2*(∑i,(row f i)*a i)=grid (fun i j=>f i j*(a i-a j)):=by
  have h:=grid_flip (fun i j=>f i j*a j)
  change grid (fun i j=>f j i*a i)=grid (fun i j=>f i j*a j) at h
  have eq(i j:Fin n):f j i*a i= -(f i j*a i):=by rw [hf];ring
  have flip:grid (fun i j=>f j i*a i)= -(∑i,row f i*a i):=by
    rw [congrArg grid (funext fun i=>funext fun j=>eq i j),grid_neg,grid_row]
  simp only [mul_sub,grid_sub,grid_row];linarith
lemma off_eq (f:Fin n→Fin n→ℝ):off f=grid f-∑i,f i i:=by
  have eq(i j:Fin n):(if i=j then 0 else f i j)=f i j-(if i=j then f i j else 0):=by split_ifs <;>ring
  simp only [off,eq,grid_sub];simp [grid]
lemma off_one:off (n:=n) (fun _ _=>1)=(n:ℝ)*((n:ℝ)-1):=by rw [off_eq];simp [grid];ring
def t (z:Cfg n) (i:Fin n):ℝ:=tanh (z i)
def s (z:Cfg n) (i:Fin n):ℝ:=S (z i)
def proc (z:Cfg n):ℝ:=off (fun i j=>sij z i j * s z i*s z j)
def prodT (z:Cfg n):ℝ:=off (fun i j=>t z i*t z j)
lemma off_sub (f g:Fin n→Fin n→ℝ):off (fun i j=>f i j-g i j)=off f-off g:=by
  simp only [off_eq,grid_sub,Finset.sum_sub_distrib];ring
lemma t_origin (z:Cfg n):2*(∑i,row (tij z) i*t z i)=(n:ℝ)*((n:ℝ)-1)-prodT z-proc z:=by
  rw [paired_sum (Tswap z)]
  have e (i j:Fin n):tij z i j*(t z i-t z j)=(if i=j then 0 else 1-t z i*t z j-sij z i j*s z i*s z j):=by
    by_cases h:i=j
    · subst i;simp
    · rw [if_neg h,mul_comm];exact origin _ _
  simp_rw [e];change off (fun i j=>1-t z i*t z j-sij z i j*s z i*s z j)=_
  rw [off_sub,off_sub,off_one];rfl
lemma k_origin (z:Cfg n) (hz:Function.Injective z):
    2*(∑i,row (kij z) i*t z i)=proc z:=by
  rw [paired_sum (Kswap z)]
  exact congrArg grid (funext fun i=>funext fun j=>by simpa only [sub_zero,t,s,proc] using Kc z hz i j 0)
def plus (z:Cfg n):ℝ:=off (fun i j=>sij z i j^2)
def triOff (z:Cfg n):ℝ:=off (fun i j=>∑k,sij z i j*sij z i k*sij z j k)
def gram (z:Cfg n):Matrix (Fin n) (Fin n) ℝ:=sij z
def cubic (z:Cfg n):ℝ:=(gram z^3).trace
lemma spectral (z:Cfg n):cubic z=grid (fun i j=>∑k,sij z i j*sij z i k*sij z j k):=by
  unfold cubic;rw [show (3:ℕ)=2+1 from rfl,pow_succ,sq,Matrix.trace]
  simp only [Matrix.diag,Matrix.mul_apply,Finset.sum_mul,grid]
  unfold gram
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _
  rw [Sswap z j k,Sswap z i j];ring
lemma off_spectral (z:Cfg n):triOff z=cubic z-(plus z+n):=by
  rw [triOff,off_eq,←spectral,plus,off_eq]
  simp only [Sdiag,one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  simp [grid,←sq]
lemma k_relative (z:Cfg n) (hz:Function.Injective z):2*(∑i,row (kij z) i*row (tij z) i)=triOff z:=by
  rw [paired_sum (Kswap z)];unfold triOff off;apply congrArg grid;funext i j
  unfold row;rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  by_cases h:i=j
  · subst i;simp
  · rw [if_neg h];apply sum_congr rfl;intro k _
    simpa only [tij,if_neg h,sij] using Kc z hz i j (z k)
lemma framed_pair (z:Cfg n):
    (∑i,((∑j,t z j)-t z i)*t z i)=prodT z:=by
  rw [prodT,off_eq]
  simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,grid];apply congrArg (fun v:ℝ=>v-∑i,t z i*t z i)
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
def flow (z:Cfg n) (i:Fin n):ℝ:=row (tij z) i+((∑j,t z j)-t z i)/2
def diagonal (z:Cfg n) (i:Fin n):ℝ:=∑j,if i=j then 0 else sij z i j^2
def score (z:Cfg n) (i:Fin n):ℝ:= -t z i+2*row (kij z) i
/-- Gauge and framing pieces exactly cancel after the antisymmetric edge summations. -/
theorem local_loop (z:Cfg n) (hz:Function.Injective z):
    (∑i,(diagonal z i+flow z i*score z i))=cubic z-(n:ℝ)*((n:ℝ)+1)/2:=by
  let U:=∑j,t z j
  have e (i:Fin n):diagonal z i+flow z i*score z i=
      diagonal z i-row (tij z) i*t z i-((U-t z i)*t z i)/2+
      2*(row (kij z) i*row (tij z) i)+U*row (kij z) i-row (kij z) i*t z i:=by unfold flow score;dsimp [U];ring
  have a:=t_origin z;have b:=k_origin z hz;have c:=k_relative z hz
  rw [off_spectral] at c
  have d:(∑i,row (kij z) i)=0:=anti_sum (Kswap z)
  have t0:(∑i,diagonal z i)=plus z:=rfl
  simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div,t0,d,mul_zero,add_zero]
  change _-_-((∑i,((∑j,t z j)-t z i)*t z i)/2)+2*_-_ =_
  rw [framed_pair];linarith
lemma triple_row (z:Cfg n):cubic z=(n:ℝ)^3-3*(∑i,(row (tij z) i)^2):=by
  rw [spectral];unfold grid
  have s₁: (∑i,∑j,∑k,tij z i j*tij z i k)=∑i,(row (tij z) i)^2:=by
    simp only [←Finset.mul_sum,←Finset.sum_mul,row,sq]
  have s₂: (∑i,∑j,∑k,tij z j i*tij z j k)=∑i,(row (tij z) i)^2:=by rw [Finset.sum_comm];exact s₁
  have s₃: (∑i,∑j,∑k,tij z k i*tij z k j)=∑i,(row (tij z) i)^2:=by
    have e (i:Fin n):(∑j,∑k,tij z k i*tij z k j)=∑k,∑j,tij z k i*tij z k j:=Finset.sum_comm
    simp_rw [e];rw [Finset.sum_comm];exact s₁
  simp only [triple,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,s₁,s₂,s₃];ring
#print axioms local_loop
#print axioms triple_row
end
end AdS4CFT3.M2GasLoopAlgebra
