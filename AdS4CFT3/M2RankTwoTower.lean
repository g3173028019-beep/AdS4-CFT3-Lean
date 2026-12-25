import AdS4CFT3.M2RankTwoStress
import AdS4CFT3.MesonExtremalOPE
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Choose.Central
/-! # All-spin microscopic rank-two extremal tower
The two labeled null Wick words are integrated against the actual level-one mirror
measure, and compared with the independent A₁ shift-algebra trace. -/
namespace AdS4CFT3.M2RankTwoTower
noncomputable section
open M2RankTwoMoments M2RankTwoWick M2RankTwoStress M2PlanarGraph Real MeasureTheory Finset
open scoped BigOperators

/-- Multiplicities of the labeled z,b,c fields in a monomial of (z²+2bc)^j.
On the right side slots 1 and 2 mean c and b respectively, since the propagator
reverses matrix indices. Both have multiplicity l. -/
def runs (j l:ℕ) : Fin 3→ℕ := ![2*(j-l),l,l]
abbrev Slots (f:Fin 3→ℕ) := Σ i:Fin 3,Fin (f i)
abbrev Matching (f g:Fin 3→ℕ) := {e:Slots f≃Slots g // ∀x,(e x).1=x.1}
def atFiber (f:Fin 3→ℕ) (i:Fin 3) : Fin (f i)≃{x:Slots f // x.1=i} where
  toFun k:=⟨⟨i,k⟩,rfl⟩
  invFun x:=Fin.cast (congrArg f x.2) x.1.2
  left_inv _:=rfl
  right_inv :=by rintro ⟨⟨j,x⟩,h⟩;cases h;rfl
def split {f g:Fin 3→ℕ} (e:Matching f g) (i:Fin 3) : Fin (f i)≃Fin (g i) :=
  ((atFiber f i).trans (e.1.subtypeEquiv (fun x=>by rw [e.2 x]))).trans (atFiber g i).symm
def assemble {f g:Fin 3→ℕ} (e:∀i,Fin (f i)≃Fin (g i)) : Matching f g :=
  ⟨Equiv.sigmaCongrRight e,fun _=>rfl⟩
lemma split_mk {f g:Fin 3→ℕ} (e:Matching f g) (i:Fin 3) (k:Fin (f i)) :
    (⟨i,split e i k⟩:Slots g)=e.1 ⟨i,k⟩ := by
  have hg: (e.1 ⟨i,k⟩).1=i:=e.2 _
  change (⟨i,Fin.cast (congrArg g hg) (e.1 ⟨i,k⟩).2⟩:Slots g)=e.1 ⟨i,k⟩
  generalize e.1 ⟨i,k⟩ = z at *;rcases z with ⟨j,z⟩;cases hg;rfl
def splitEquiv (f g:Fin 3→ℕ) : Matching f g≃(∀i,Fin (f i)≃Fin (g i)) where
  toFun:=split
  invFun:=assemble
  left_inv e:=by apply Subtype.ext;apply Equiv.ext;rintro ⟨i,k⟩;exact split_mk e i k
  right_inv e:=by funext i;ext k;rfl
lemma card_matching (j l r:ℕ) :
    Nat.card (Matching (runs j l) (runs j r))=
      if l=r then (2*(j-l)).factorial*l.factorial^2 else 0 := by
  classical
  rw [Nat.card_congr (splitEquiv _ _)]
  split_ifs with h
  · subst r;simp only [Nat.card_eq_fintype_card,Fintype.card_pi,Fintype.card_perm,Fintype.card_fin,Fin.prod_univ_succ,runs]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.cons_val_succ,mul_one,Finset.prod_empty];ring
  · have emp:IsEmpty (∀i,Fin (runs j l i) ≃ Fin (runs j r i)) := ⟨fun e=>h (Fin.equiv_iff_eq.mp ⟨e 1⟩)⟩
    simp
def propag (h:ℝ) : Fin 3→ℝ := ![1,1+h,1-h]
lemma weight (h:ℝ) (j l:ℕ) : (∏ x:Slots (runs j l),propag h x.1)=(1-h^2)^l := by
  rw [Fintype.prod_sigma];simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp [runs,propag,Fin.prod_univ_succ,←mul_pow,show (1+h)*(1-h)=1-h^2 by ring]
def coeffWord (j l:ℕ) : ℝ := (j.choose l:ℝ)*2^l
lemma stress_power (j:ℕ) (z b c:ℝ) :
    (z^2+2*b*c)^j=∑ l∈range (j+1),coeffWord j l*z^(2*(j-l))*b^l*c^l := by
  rw [add_comm,add_pow]
  apply sum_congr rfl;intro l _;unfold coeffWord;rw [pow_mul];ring
/-- Enumerates all labeled pair contractions of the two actual monomials.
Different flavor counts force a genuinely empty space of bijections. -/
def wickPower (j:ℕ) (h:ℝ) := ∑ l∈range (j+1),∑ r∈range (j+1),
    coeffWord j l*coeffWord j r * (Nat.card (Matching (runs j l) (runs j r)):ℝ) *
      ∏ x:Slots (runs j l),propag h x.1
def coeffNorm (j l:ℕ):ℝ := coeffWord j l^2*((2*(j-l)).factorial:ℝ)*(l.factorial:ℝ)^2
theorem fixed_norm (j:ℕ) (h:ℝ) : wickPower j h=∑ l∈range (j+1),coeffNorm j l*(1-h^2)^l := by
  unfold wickPower;apply sum_congr rfl;intro l hl;rw [sum_eq_single l]
  · rw [card_matching,if_pos rfl,weight];push_cast;unfold coeffNorm;ring
  · intro r _ hr;rw [card_matching,if_neg (Ne.symm hr)];simp
  · exact fun hn=>(hn hl).elim


open PowerSeries
open scoped PowerSeries
def cbin (n:ℕ):ℝ:=n.centralBinom
lemma crec (n:ℕ) : ((n:ℝ)+1)*cbin (n+1)=2*(2*(n:ℝ)+1)*cbin n := by unfold cbin;exact_mod_cast Nat.succ_mul_centralBinom_succ n
@[simp] lemma cbin0 : cbin 0=1 := by norm_num [cbin,Nat.centralBinom]
def seriesC : PowerSeries ℝ := PowerSeries.mk cbin
def seriesD : PowerSeries ℝ := PowerSeries.mk (fun n=>cbin n/(2*(n:ℝ)+1))
def seriesL := seriesC*seriesD
abbrev Xr : PowerSeries ℝ := PowerSeries.X
abbrev der : Derivation ℝ (PowerSeries ℝ) (PowerSeries ℝ) := PowerSeries.derivative
@[simp] lemma coeffC (n:ℕ) : coeff n seriesC=cbin n := coeff_mk _ _
@[simp] lemma coeffD (n:ℕ) : coeff n seriesD=cbin n/(2*(n:ℝ)+1) := coeff_mk _ _
lemma Xsucc (f:PowerSeries ℝ) (n:ℕ) : coeff (n+1) (Xr*f)=coeff n f := by
  simpa only [pow_one,mul_comm Xr] using coeff_mul_X_pow f 1 n
lemma Xzero (f:PowerSeries ℝ) : coeff 0 (Xr*f)=0 := by simp [coeff_zero_eq_constantCoeff_apply]
lemma odeC : (1-4*Xr)*der seriesC=2*seriesC := by
  rw [sub_mul,one_mul,mul_assoc];ext n
  cases n with
  | zero => simp only [map_sub,coeff_ofNat_mul,Xzero,coeff_derivative,coeffC];norm_num [cbin,Nat.centralBinom]
  | succ n =>
    simp [map_sub,Xsucc,der,coeff_derivative]
    have h:=crec (n+1);push_cast at h;linarith
lemma odeD : 2*Xr*der seriesD+seriesD=seriesC := by
  rw [mul_assoc];ext n;cases n with
  | zero => simp only [map_add,coeff_ofNat_mul,Xzero,coeffD,coeffC];norm_num
  | succ n =>
    simp [Xsucc,coeff_derivative,der];field_simp <;> ring
lemma squaredC : (1-4*Xr)*seriesC^2=1 := by
  apply PowerSeries.derivative.ext
  · have hpow : der (seriesC^2)=2*seriesC*der seriesC := by simp [pow_two,Derivation.leibniz,mul_comm];ring
    have h4 : der 4=0 := der.map_natCast 4
    have h0 : der (1-4*Xr)= -4 := by simp [Xr,Derivation.leibniz,h4,der,show PowerSeries.derivative (4:PowerSeries ℝ)=0 from h4]
    change der ((1-4*Xr)*seriesC^2)=der 1
    rw [Derivation.leibniz, hpow,h0,Derivation.map_one_eq_zero]
    change (1-4*Xr)*(2*seriesC*der seriesC)+seriesC^2*(-4)=0
    linear_combination 2*seriesC*odeC
  · simp [seriesC,coeff_zero_eq_constantCoeff_apply,cbin,Nat.centralBinom]
/-- Cauchy product of the central-binomial series with its integrated even rescaling:
a formal ODE, not an invocation of a conjectured hypergeometric identity. -/
lemma odeL : 2*Xr*(1-4*Xr)*der seriesL+(1-8*Xr)*seriesL=1 := by
  unfold seriesL;rw [Derivation.leibniz]
  change 2*Xr*(1-4*Xr)*(seriesC*der seriesD+seriesD*der seriesC)+(1-8*Xr)*(seriesC*seriesD)=1
  linear_combination 2*Xr*seriesD*odeC+(1-4*Xr)*seriesC*odeD+squaredC
lemma eulerCoeff (f:PowerSeries ℝ) (n:ℕ) : coeff n (Xr*der f)=(n:ℝ)*coeff n f := by
  cases n with
  | zero => simp [Xzero]
  | succ n => rw [Xsucc,coeff_derivative];push_cast;ring
lemma conv_rec (n:ℕ) : (2*(n:ℝ)+3)*coeff (n+1) seriesL=8*((n:ℝ)+1)*coeff n seriesL := by
  let f:=seriesL
  have alg : 2*Xr*(1-4*Xr)*der f+(1-8*Xr)*f =
    2*(Xr*der f)-8*(Xr*(Xr*der f))+f-8*(Xr*f) := by ring
  have h:=congrArg (coeff (n+1)) odeL
  rw [alg] at h
  simp [map_add,map_sub,Xsucc,eulerCoeff,coeff_derivative,der] at h
  linarith
lemma conv_zero : coeff 0 seriesL=1 := by simp [seriesL,coeff_mul]
lemma conv_formula (n:ℕ) :
    coeff n seriesL=16^n*(n.factorial:ℝ)^2/((2*n+1).factorial:ℝ) := by
  induction n with
  | zero=>simp [conv_zero]
  | succ n ih=>
    apply mul_left_cancel₀ (by positivity : (2*(n:ℝ)+3)≠0)
    rw [conv_rec,ih,show 2*(n+1)+1=((2*n+1)+1)+1 by omega,
      Nat.factorial_succ ((2*n+1)+1),Nat.factorial_succ (2*n+1),Nat.factorial_succ n,pow_succ (16:ℝ)]
    push_cast;field_simp;ring


lemma odd_closed (l:ℕ) : J (2*l+1)=cbin l/4^l := by
  induction l with
  | zero=>simpa [J] using K_mass
  | succ l ih=>
    have hr:=odd_recurrence (2*l)
    rw [ih] at hr
    have hc:=crec l
    rw [show 2*(l+1)+1=2*l+3 by omega,pow_succ]
    push_cast at hr
    have h4 : (4:ℝ)^l≠0 := by positivity
    field_simp [h4] at hr ⊢
    have h:=congrArg (fun r:ℝ=>4*r) hr
    apply mul_left_cancel₀ (by positivity : (l:ℝ)+1≠0)
    nlinarith
lemma normalized_moment (l:ℕ) : moment l/moment 0=cbin l/(4^l*(2*(l:ℝ)+1)) := by
  rw [mirror_moment l,first_moments.1,odd_closed];push_cast;field_simp [pi_ne_zero] <;> ring
lemma coeffNorm_eq {j l:ℕ} (h:l≤j) : coeffNorm j l=(j.factorial:ℝ)^2*cbin (j-l)*4^l := by
  have fs : (j.choose l:ℝ)*(l.factorial:ℝ)*((j-l).factorial:ℝ)=j.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have fc (a:ℕ) : cbin a*(a.factorial:ℝ)^2=(2*a).factorial := by
    have hh:=Nat.choose_mul_factorial_mul_factorial (by omega : a≤2*a)
    rw [show 2*a-a=a by omega] at hh;unfold cbin Nat.centralBinom;rw [pow_two,←mul_assoc];exact_mod_cast hh
  have e:(4:ℝ)^l=(2^l)^2 := by rw [show (4:ℝ)=2*2 by norm_num,mul_pow,pow_two]
  unfold coeffNorm coeffWord;rw [←fs,←fc,e];ring
theorem average_as_series (j:ℕ) : average (wickPower j)=(j.factorial:ℝ)^2*coeff j seriesL := by
  have e (z:ℝ×ℝ) : density z*wickPower j (H (z.1-z.2))=∑ l∈range (j+1),coeffNorm j l*integrand l z := by
    rw [fixed_norm,mul_sum];apply sum_congr rfl;intro l _
    unfold integrand;rw [show 1-H (z.1-z.2)^2=K (z.1-z.2)^2 by linarith [pit (z.1-z.2)],←pow_mul];ring
  unfold M2RankTwoWick.average;simp_rw [e];rw [integral_finsetSum _ (fun l _=>(integrand_int l).const_mul _)]
  simp_rw [integral_const_mul];change (∑l∈range (j+1),coeffNorm j l*moment l)/moment 0=_
  rw [sum_div,seriesL,mul_comm seriesC,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun x y=>coeff x seriesD*coeff y seriesC),mul_sum]
  apply sum_congr rfl;intro l hl
  rw [mul_div_assoc,normalized_moment,coeffNorm_eq (by simpa using (mem_range.mp hl : l<j+1)),coeffD,coeffC]
  field_simp <;> ring
/-- Actual finite-rank protected norm of the highest-flavor-spin stress power, with all matrix
eigenvalues integrated. The unscaled tensor field T uses unit elementary propagator here. -/
theorem microscopic_norm (j:ℕ) : average (wickPower j)=16^j*(j.factorial:ℝ)^4/((2*j+1).factorial:ℝ) := by
  rw [average_as_series,conv_formula];ring
/-- Normalizing the relative bilinear by 1/4 (hence its spin-j squared norm by 16⁻ʲ)
gives the independently constructed trace in the interacting A₁ quantized algebra. -/
theorem shift_norm_match (j:ℕ) : average (wickPower j)/16^j=MesonExtremalOPE.N 0 j := by
  rw [microscopic_norm,MesonExtremalOPE.interacting_norm];field_simp <;> ring
theorem extremal_match (j k:ℕ) :
    average (wickPower (j+k))/(average (wickPower j)*average (wickPower k))=MesonExtremalOPE.extremal 0 j k^2 := by
  rw [MesonExtremalOPE.extremal_sq (by norm_num : |(0:ℝ)|<1)]
  have h (n:ℕ) : average (wickPower n)=MesonExtremalOPE.N 0 n*16^n := (div_eq_iff (by positivity)).mp (shift_norm_match n)
  rw [h,h j,h k,pow_add];field_simp <;> ring
#print axioms microscopic_norm
#print axioms extremal_match


/-- The three vertex degree equations force *all* source-source contractions away, even
before one specializes to identical highest-weight spinors at the two sources. -/
theorem extremal_edges {j k p q r:ℕ} (h₀:p+q=2*j) (h₁:p+r=2*k) (h₂:q+r=2*(j+k)) :
    p=0 ∧ q=2*j ∧ r=2*k := by omega
def act (j:ℕ) (f:ℕ→ℝ) (t:ℕ) := ∑l∈range (j+1),coeffWord j l*f (t+l)
lemma act_rec (j:ℕ) (f:ℕ→ℝ) (t:ℕ) : act (j+1) f t=act j f t+2*act j f (t+1) := by
  have q:=Finset.sum_choose_succ_mul (fun i (_:ℕ)=>(2:ℝ)^i*f (t+i)) j
  unfold act coeffWord;rw [mul_sum]
  simp_rw [mul_assoc] at q ⊢
  convert q using 1
  congr 1;apply sum_congr rfl;intro i _
  rw [pow_succ,show t+(i+1)=t+1+i by omega];ring
lemma act_zero (f:ℕ→ℝ) (t:ℕ) : act 0 f t=f t := by simp [act,coeffWord]
lemma act_fuse (j k:ℕ) (f:ℕ→ℝ) (t:ℕ) : act j (act k f) t=act (j+k) f t := by
  induction j generalizing t with
  | zero=>simp [act_zero]
  | succ j ih=>rw [act_rec,ih,ih,Nat.succ_add,act_rec]
lemma runs_add {j k a b:ℕ} (ha:a≤j) (hb:b≤k) :
    (fun i=>runs j a i+runs k b i)=runs (j+k) (a+b) := by
  funext i;fin_cases i <;> simp [runs] <;> omega
/-- One quadratic-power sink. The common source type counts every labeled slot, without
dividing by the permutations of repeated fields at either source. -/
def against (j:ℕ) (h:ℝ) (f:Fin 3→ℕ) := ∑r∈range (j+1),
    coeffWord j r*(Nat.card (Matching f (runs j r)):ℝ)*(∏x:Slots f,propag h x.1)
lemma power_against (j:ℕ) (h:ℝ) : wickPower j h=act j (fun l=>against j h (runs j l)) 0 := by
  unfold wickPower act;apply sum_congr rfl;intro l _
  rw [zero_add];unfold against;rw [mul_sum];apply sum_congr rfl;intro r _
  rw [weight h j l];ring
/-- Explicit full extremal three-point Wick sum, with two possibly unequal source powers
and a third sink. A finite color class with sources of size a and b has a+b labeled slots. -/
def wickThree (j k:ℕ) (h:ℝ) := ∑a∈range (j+1),coeffWord j a*
    (∑ b∈range (k+1),coeffWord k b*against (j+k) h (fun i=>runs j a i+runs k b i))
theorem microscopic_extremal_fixed (j k:ℕ) (h:ℝ) : wickThree j k h=wickPower (j+k) h := by
  rw [power_against,←act_fuse j k]
  unfold wickThree act;simp only [zero_add];apply sum_congr rfl;intro a ha;congr 1
  apply sum_congr rfl;intro b hb
  rw [runs_add (by simpa using (mem_range.mp ha : a<j+1)) (by simpa using (mem_range.mp hb : b<k+1))]
theorem microscopic_extremal_three (j k:ℕ) : M2RankTwoWick.average (wickThree j k)=
    16^(j+k)*((j+k).factorial:ℝ)^4/((2*(j+k)+1).factorial:ℝ) := by
  rw [funext (microscopic_extremal_fixed j k),microscopic_norm]
/-- The genuine three-point function, divided by all three measured two-point norms,
coincides with the unit-normalized interacting quantized-algebra OPE for every spin pair. -/
theorem full_extremal_comparison (j k:ℕ) :
    M2RankTwoWick.average (wickThree j k)^2/(M2RankTwoWick.average (wickPower j)*
      M2RankTwoWick.average (wickPower k)*M2RankTwoWick.average (wickPower (j+k))) =
      MesonExtremalOPE.extremal 0 j k^2 := by
  rw [funext (microscopic_extremal_fixed j k),←extremal_match j k]
  have hn:M2RankTwoWick.average (wickPower (j+k))≠0:=by rw [microscopic_norm];positivity
  field_simp [hn]
#print axioms full_extremal_comparison

end
end AdS4CFT3.M2RankTwoTower
