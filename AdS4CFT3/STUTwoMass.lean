import AdS4CFT3.STUFamilyAction
/-! # Explicit two-source regular branch, real and mixed
The roots are positive real numbers on both domains. Only finite-dimensional
rational identities are used; neither the saddle nor the thermodynamic
limit is analytically continued. -/
noncomputable section
namespace AdS4CFT3.STU.Two
open Real Filter Set
open scoped Topology
def U (m n:ℂ) (a b:ℝ) : ℂ := (m*b+n*a)/((a+b:ℝ):ℂ)
def V (m n:ℂ) (a b:ℝ) : ℂ := (m*b-n*a)/((a+b:ℝ):ℂ)
def qval (a b:ℝ) := (a-b)/(a+b)
def pval (a b:ℝ) := -(qval a b)^2
def amps (u v:ℂ) : Triple := ![Complex.I*u,Complex.I*v,u*v]
lemma domain {a b:ℝ} (ha:0<a) (hb:0<b) :
    |qval a b|<1 ∧ -1<pval a b ∧ pval a b≤0 := by
  have H:0<a+b:=by positivity
  have h:|qval a b|<1:=by rw [qval,abs_lt];constructor
                                    <;> first | apply (lt_div_iff₀ H).mpr <;> linarith | apply (div_lt_iff₀ H).mpr <;> linarith
  refine ⟨h,?_,neg_nonpos.mpr (sq_nonneg _)⟩
  have hs:|qval a b|^2<1:=pow_lt_one₀ (abs_nonneg _) h (by decide)
  rw [sq_abs] at hs;unfold pval;linarith
lemma inverse {m n:ℂ} {a b:ℝ} (ha:0<a) (hb:0<b)
    (hm:(a:ℂ)^2=1+m^2) (hn:(b:ℂ)^2=1+n^2) :
    let u:=U m n a b;let v:=V m n a b; let q:ℂ:=(qval a b:ℝ)
    u*v=q ∧ u+v=m*(1-q) ∧ u-v=n*(1+q) := by
  have h:0<a+b:=by positivity
  have hc:(a:ℂ)+(b:ℂ)≠0:=by exact_mod_cast h.ne'
  dsimp only;unfold U V qval;push_cast
  refine ⟨?_,?_,?_⟩
  · field_simp [hc]
    linear_combination (-(b:ℂ)^2)*hm+((a:ℂ)^2)*hn
  · field_simp [hc] <;> ring
  · field_simp [hc] <;> ring
lemma amps_product (u v:ℂ) : tri (amps u v)= -(u*v)^2 := by
  simp [tri,amps];ring_nf <;> simp [Complex.I_sq] <;> ring
lemma charges {u v m n:ℂ} {q:ℝ} (hq:|q|<1) (huv:u*v=(q:ℂ))
    (hm:u+v=m*(1-(q:ℂ))) (hn:u-v=n*(1+(q:ℂ))) :
    boundaryCharge (-q^2) (amps u v)= ![Complex.I*(m+n)/4,Complex.I*(m-n)/4,0] := by
  have ho:|q|^2<1:=pow_lt_one₀ (abs_nonneg _) hq (by decide)
  rw [sq_abs] at ho;have hq':1-q^2≠0:=by linarith
  have hc:1-(q:ℂ)^2≠0:=by exact_mod_cast hq'
  have h₁:(m+n)*(1-(q:ℂ)^2)=2*u*(1+v^2) := by
    calc _=m*(1-(q:ℂ))*(1+q)+n*(1+(q:ℂ))*(1-q):=by ring
         _=_:=by rw [←hm,←hn,←huv];ring
  have h₂:(m-n)*(1-(q:ℂ)^2)=2*v*(1+u^2) := by
    calc _=m*(1-(q:ℂ))*(1+q)-n*(1+(q:ℂ))*(1-q):=by ring
         _=_:=by rw [←hm,←hn,←huv];ring
  funext i;fin_cases i <;> norm_num [boundaryCharge,scal,dual,cof,amps,A,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_pow,
    Complex.ofReal_ofNat,Complex.ofReal_one,Complex.I_sq,←sub_eq_add_neg]
  · field_simp [hc];linear_combination (-8)*h₁
  · field_simp [hc];linear_combination (-8)*h₂
  all_goals ring_nf <;> simp [Complex.I_sq] <;> ring
lemma amplitudes_action {u v m:ℂ} {a b:ℝ} (ha:0<a) (hb:0<b) (hm:(a:ℂ)^2=1+m^2)
    (huv:u*v=(qval a b:ℝ)) (hplus:u+v=m*(1-(qval a b:ℝ))) :
    alternate (pval a b) (amps u v)=((a*b:ℝ):ℂ) := by
  let q:=qval a b
  have dom:=domain ha hb;have h0:1+(pval a b)≠0:=by linarith [dom.2.1]
  have hc:1+(pval a b:ℂ)≠0:=by exact_mod_cast h0
  have hp:tri (amps u v)=(pval a b:ℂ):=by rw [amps_product,huv];push_cast [pval];rfl
  have hs:(a:ℂ)*(1-(q:ℂ))=(b:ℂ)*(1+(q:ℂ)):=by
    have h:0<a+b:=by positivity
    have hh:(a:ℂ)+(b:ℂ)≠0:=by exact_mod_cast h.ne'
    unfold q qval;push_cast;field_simp [hh] <;> ring
  have prod:(1+u^2)*(1+v^2)=((a*b:ℝ):ℂ)*(1-(q:ℂ)^2) := by
    calc _=(1-(u*v))^2+(u+v)^2:=by ring
         _=(1-(q:ℂ))^2*(a:ℂ)^2:=by rw [huv,hplus,hm];change _=(1-(qval a b:ℂ))^2*(1+m^2);ring
         _=_:=by push_cast;linear_combination ((a:ℂ)*(1-(q:ℂ)))*hs
  rw [family_action dom.2.1 hp,Fin.prod_univ_three]
  change (1-(Complex.I*u)^2)*(1-(Complex.I*v)^2)*(1-(u*v)^2)/(1+(pval a b:ℂ))^2=_
  rw [mul_pow Complex.I,mul_pow Complex.I,Complex.I_sq,neg_one_mul,neg_one_mul,sub_neg_eq_add,sub_neg_eq_add,huv]
  have hpc:(pval a b:ℂ)= -(q:ℂ)^2:=by simp [pval,q]
  rw [prod];apply (div_eq_iff (pow_ne_zero 2 hc)).mpr;rw [hpc];change ((a*b:ℝ):ℂ)*(1-(q:ℂ)^2)*(1-(q:ℂ)^2)=((a*b:ℝ):ℂ)*(1+ -(q:ℂ)^2)^2;ring
end AdS4CFT3.STU.Two
