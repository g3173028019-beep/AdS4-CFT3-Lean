import AdS4CFT3.MesonWeylInvariant
import Mathlib.Analysis.Real.Pi.Wallis

/-! # Exact extremal flavor-spin OPEs in the protected A₁ sector
The spin j is protected SU(2) flavor spin, not spacetime spin. We derive its ordered
highest/lowest norm from cyclicity and the realized Casimir, and then normalize actual
extremal products. Compare arXiv:1601.05378 §5 (hs[λ] structure constants). -/
namespace AdS4CFT3.MesonExtremalOPE
noncomputable section
open MesonShiftTrace MesonTraceAlgebra MesonPBW MesonReduction Polynomial
open scoped Polynomial BigOperators
abbrev HO (l : ℝ):physical l:=(model l).H
abbrev EO (l : ℝ):physical l:=(model l).E
abbrev FO (l : ℝ):physical l:=(model l).F
abbrev tr (l : ℝ):physical l →ₗ[ℝ] ℝ := (model l).tr

def chain (l : ℝ) (j : ℕ) := EO l^j*FO l^j
def B (l : ℝ) (j : ℕ) := tr l (chain l j)
def h1 (l : ℝ) (j : ℕ) := tr l (HO l*chain l j)
def h2 (l : ℝ) (j : ℕ) := tr l (HO l^2*chain l j)
def openWord (l : ℝ) (j : ℕ) := EO l^(j+1)*FO l^j

/-- The shifted oscillator gives the full power commutator, with its exact normalization. -/
theorem pow_comm (l : ℝ) (j : ℕ) : FO l*EO l^(j+1)-EO l^(j+1)*FO l =
    (-(j+1:ℝ)) • ((HO l-algebraMap ℝ (physical l) (j:ℝ))*EO l^j) := by
  apply Subtype.ext
  change F l*E^(j+1)-E^(j+1)*F l=
    (-(j+1:ℝ)) • ((H-algebraMap ℝ Ops (j:ℝ))*E^j)
  rw [pow_E,pow_E,F,H,scalar_term,term_sub,Algebra.smul_def,scalar_term,
    term_mul,term_mul,term_mul,term_mul]
  push_cast
  simp only [zero_add,translate_zero,one_mul,show translate (1:ℤ) 1=1 by simp [translate],
    show translate (0:ℤ) 1=1 by simp [translate],mul_one]
  rw [show (1:ℤ)+ -((j:ℤ)+1)= -(j:ℤ) by omega,
      show -((j:ℤ)+1)+1= -(j:ℤ) by omega,term_sub]
  apply congrArg (term (-(j:ℤ)));apply Polynomial.funext;intro x
  norm_num [translate,quad,minus,eval_comp] <;> push_cast <;> ring

section Formal
variable {A : Type*} [Ring A] [Algebra ℝ A] {c : ℝ} (T : TraceData A c)
def Xj (j : ℕ) := T.E^j*T.F^j
def Bj (j : ℕ) := T.tr (Xj T j)
def Aj (j : ℕ) := T.tr (T.H*Xj T j)
def Cj (j : ℕ) := T.tr (T.H^2*Xj T j)
def Uj (j : ℕ) := T.E^(j+1)*T.F^j
def PowerComm (j : ℕ) : Prop := T.F*T.E^(j+1)-T.E^(j+1)*T.F =
    (-(j+1:ℝ)) • ((T.H-algebraMap ℝ A (j:ℝ))*T.E^j)
theorem open_comm (j : ℕ) (hp : PowerComm T j) :
    T.F*Uj T j-Uj T j*T.F=
    (-(j+1:ℝ)) • ((T.H-algebraMap ℝ (A) (j:ℝ))*Xj T j) := by
  calc _=(T.F*T.E^(j+1)-T.E^(j+1)*T.F)*T.F^j := by
         rw [sub_mul];simp only [Uj,mul_assoc,←pow_succ,←pow_succ']
       _=_ := by rw [hp,smul_mul_assoc,mul_assoc];rfl

theorem tr_sub (a b : A) : T.tr (a-b)=T.tr a-T.tr b := by
  apply eq_sub_of_add_eq;rw [←map_add];exact congrArg (T.tr) (sub_add_cancel a b)
theorem tr_scalar (r : ℝ) (v : A) : T.tr (r • v)=r*T.tr v := map_smul _ _ _
theorem tr_comm (a b : A) : T.tr (a*b-b*a)=0 := by
  rw [tr_sub,T.cyclic,sub_self]
theorem tr_shifted (j : ℕ) :
    T.tr ((T.H-algebraMap ℝ (A) (j:ℝ))*Xj T j)=Aj T j-(j:ℝ)*Bj T j := by
  rw [sub_mul,tr_sub,←Algebra.smul_def,tr_scalar];rfl

theorem one_H_insertion (j : ℕ) (hp : PowerComm T j) : Aj T j=(j:ℝ)*Bj T j := by
  have h:=tr_comm T (T.F) (Uj T j)
  rw [open_comm T j hp,tr_scalar,tr_shifted] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (by positivity)))

theorem fh_comm : T.F*T.H-T.H*T.F=(2:ℝ) • T.F := by
  rw [T.hF,Algebra.smul_def,map_ofNat];noncomm_ring

theorem tr_shifted_H (j : ℕ) :
    T.tr (((T.H-algebraMap ℝ (A) (j:ℝ))*Xj T j)*T.H)=Cj T j-(j:ℝ)*Aj T j := by
  rw [T.cyclic]
  rw [←mul_assoc,mul_sub,sub_mul,tr_sub,←Algebra.commutes (j:ℝ) T.H, mul_assoc (algebraMap ℝ (A) (j:ℝ)),
      ←Algebra.smul_def,tr_scalar];simp only [Cj,Aj,pow_two]

theorem two_H_insertions (j : ℕ) (hp : PowerComm T j) :
    (2:ℝ)*Bj T (j+1)=(j+1:ℝ)*(Cj T j-(j:ℝ)*Aj T j) := by
  have q:=tr_comm T (T.F) (Uj T j*T.H)
  have eq : T.F*(Uj T j*T.H)-(Uj T j*T.H)*T.F =
      (T.F*Uj T j-Uj T j*T.F)*T.H+
      Uj T j*(T.F*T.H-T.H*T.F) := by noncomm_ring
  rw [eq,open_comm T j hp,fh_comm,smul_mul_assoc,mul_smul_comm,map_add,tr_scalar,tr_scalar,tr_shifted_H] at q
  have op : Uj T j*T.F=Xj T (j+1) := by simp only [Uj,Xj,mul_assoc,pow_succ (T.F) j]
  rw [op] at q
  change 2*T.tr (Xj T (j+1))=_;linarith [q]

theorem tr_two (x : A) : T.tr (2*x)=2*T.tr x := by
  simpa only [nsmul_eq_mul,Nat.cast_ofNat] using map_nsmul (T.tr) 2 x
theorem tr_four (x : A) : T.tr (4*x)=4*T.tr x := by
  simpa only [nsmul_eq_mul,Nat.cast_ofNat] using map_nsmul (T.tr) 4 x

theorem casimir_insertion (j : ℕ) :
    Cj T j+2*Aj T j+4*Bj T (j+1)=c*Bj T j := by
  have q:=congrArg (fun z : A=>T.tr (z*Xj T j)) T.casimir
  have cy : T.tr ((T.F*T.E)*Xj T j)=Bj T (j+1) := by
    rw [mul_assoc,T.cyclic];unfold Bj Xj
    rw [pow_succ' T.E j,pow_succ T.F j];simp only [mul_assoc]
  change T.tr ((T.H^2+2*T.H+4*(T.F*T.E))*Xj T j)=
    T.tr (algebraMap ℝ (A) c*Xj T j) at q
  rw [add_mul,add_mul,map_add,map_add,mul_assoc (2:A),mul_assoc (4:A),
    tr_two,tr_four,cy,←Algebra.smul_def,tr_scalar] at q
  exact q

end Formal

theorem norm_rec (l : ℝ) (j : ℕ) :
    (4*(j:ℝ)+6)*B l (j+1)=(j+1:ℝ)*(l^2-(j+1:ℝ)^2)*B l j := by
  let T:=model l
  have hp : PowerComm T j:=pow_comm l j
  have h:=two_H_insertions T j hp
  have c:=casimir_insertion T j
  rw [one_H_insertion T j hp] at h c
  change (4*(j:ℝ)+6)*Bj T (j+1)=(j+1:ℝ)*(l^2-(j+1:ℝ)^2)*Bj T j
  linear_combination h+((j:ℝ)+1)*c

/-- Positive highest and lowest weight norm convention (the real split raising/lowering
pair contributes one minus sign per holomorphic generator). -/
def N (l : ℝ) (j : ℕ) : ℝ := (-1:ℝ)^j*B l j

@[simp] theorem B_zero (l : ℝ) : B l 0=1 := by simp [B,chain,(model l).unit,tr]
@[simp] theorem N_zero (l : ℝ) : N l 0=1 := by simp [N]

theorem N_rec (l : ℝ) (j : ℕ) :
    (4*(j:ℝ)+6)*N l (j+1)=(j+1:ℝ)*((j+1:ℝ)^2-l^2)*N l j := by
  simp only [N,pow_succ (-1:ℝ) j]
  linear_combination -((-1:ℝ)^j)*norm_rec l j

def normFormula (l : ℝ) (j : ℕ) : ℝ :=
  ((j.factorial:ℝ)^2 / ((2*j+1).factorial:ℝ))*
    ∏ i ∈ Finset.range j, ((i+1:ℝ)^2-l^2)

theorem formula_rec (l : ℝ) (j : ℕ) :
    (4*(j:ℝ)+6)*normFormula l (j+1)=
    (j+1:ℝ)*((j+1:ℝ)^2-l^2)*normFormula l j := by
  unfold normFormula
  rw [show 2*(j+1)+1=(2*j+1+1)+1 by omega,Nat.factorial_succ (2*j+1+1),
    Nat.factorial_succ (2*j+1),Nat.factorial_succ j,Finset.prod_range_succ]
  push_cast
  have hz : ((2*j+1).factorial:ℝ)≠0 := by positivity
  field_simp <;> ring

/-- All extremal two-point norms, for arbitrary real central parameter and flavor spin. -/
theorem all_spin (l : ℝ) (j : ℕ) : N l j=normFormula l j := by
  induction j with
  | zero => norm_num [normFormula]
  | succ j ih =>
    apply mul_left_cancel₀ (by positivity : (4*(j:ℝ)+6)≠0)
    rw [N_rec,formula_rec,ih]

theorem N_pos {l : ℝ} (hl : |l|<1) (j : ℕ) : 0<N l j := by
  rw [all_spin,normFormula]
  apply mul_pos (by positivity)
  apply Finset.prod_pos;intro i _
  obtain ⟨ha,hb⟩:=abs_lt.mp hl
  have hc:=mul_pos (by linarith : 0<1-l) (by linarith : 0<1+l)
  nlinarith [sq_nonneg (i:ℝ),Nat.cast_nonneg (α:=ℝ) i]

theorem prod_successor_sq (j : ℕ) :
    (∏ i ∈ Finset.range j,(i+1:ℝ)^2)=(j.factorial:ℝ)^2 := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [Finset.prod_range_succ,ih,Nat.factorial_succ];push_cast;ring

theorem interacting_norm (j : ℕ) : N 0 j=(j.factorial:ℝ)^4 / ((2*j+1).factorial:ℝ) := by
  rw [all_spin,normFormula];simp only [zero_pow (by decide : 2≠0),sub_zero,prod_successor_sq];ring

theorem free_norm (j : ℕ) : N (1/2) j=((2*j).factorial:ℝ) / 16^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    apply mul_left_cancel₀ (by positivity : (4*(j:ℝ)+6)≠0)
    rw [N_rec,ih,show 2*(j+1)=(2*j+1)+1 by omega,Nat.factorial_succ (2*j+1),
      Nat.factorial_succ (2*j),pow_succ];push_cast;ring


def highest (l : ℝ) (j : ℕ) : physical l := (Real.sqrt (N l j))⁻¹ • EO l^j
def lowest (l : ℝ) (j : ℕ) : physical l := ((-1:ℝ)^j/Real.sqrt (N l j)) • FO l^j
def extremal (l : ℝ) (a b : ℕ) : ℝ :=
  Real.sqrt (N l (a+b))/(Real.sqrt (N l a)*Real.sqrt (N l b))

theorem unit_two {l : ℝ} (hl : |l|<1) (j : ℕ) :
    tr l (highest l j*lowest l j)=1 := by
  calc _=N l j/(Real.sqrt (N l j))^2 := by
         simp only [highest,lowest,smul_mul_assoc,mul_smul_comm,smul_smul,tr_scalar]
         change _ * B l j=( (-1:ℝ)^j*B l j)/(Real.sqrt (N l j))^2;ring
       _=1 := by rw [Real.sq_sqrt (N_pos hl j).le,div_self (N_pos hl j).ne']

theorem unit_product {l : ℝ} (hl : |l|<1) (a b : ℕ) :
    highest l a*highest l b=extremal l a b • highest l (a+b) := by
  simp only [highest,smul_mul_assoc,mul_smul_comm,smul_smul,←pow_add]
  apply congrArg (fun w : ℝ => w • EO l^(a+b))
  unfold extremal;field_simp [(Real.sqrt_pos.mpr (N_pos hl (a+b))).ne']

theorem extremal_three {l : ℝ} (hl : |l|<1) (a b : ℕ) :
    tr l (highest l a*highest l b*lowest l (a+b))=extremal l a b := by
  rw [unit_product hl,smul_mul_assoc,tr_scalar,unit_two hl,mul_one]

theorem extremal_sq {l : ℝ} (hl : |l|<1) (a b : ℕ) :
    extremal l a b ^ 2=N l (a+b)/(N l a*N l b) := by
  rw [extremal,div_pow,mul_pow,Real.sq_sqrt (N_pos hl _).le,
    Real.sq_sqrt (N_pos hl _).le,Real.sq_sqrt (N_pos hl _).le]

/-- Exact interacting A₁ all-spin extremal OPE, in unit two-point normalization. -/
theorem interacting_extremal (a b : ℕ) :
    extremal 0 a b ^ 2=
      ((a+b).factorial:ℝ)^4*((2*a+1).factorial:ℝ)*((2*b+1).factorial:ℝ)/
        (((2*(a+b)+1).factorial:ℝ)*(a.factorial:ℝ)^4*(b.factorial:ℝ)^4) := by
  rw [extremal_sq (by norm_num),interacting_norm,interacting_norm,interacting_norm]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_pow];ring

/-- Exact free-even hypermultiplet extremal OPE for every pair of flavor spins. -/
theorem free_extremal (a b : ℕ) : extremal (1/2) a b ^ 2=
    ((2*(a+b)).choose (2*a):ℝ) := by
  rw [extremal_sq (by norm_num),free_norm,free_norm,free_norm]
  have hc := Nat.choose_mul_factorial_mul_factorial (show 2*a≤2*(a+b) by omega)
  rw [show 2*(a+b)-2*a=2*b by omega] at hc
  have hd : ((2*(a+b)).choose (2*a):ℝ)*((2*a).factorial:ℝ)*((2*b).factorial:ℝ)=
      ((2*(a+b)).factorial:ℝ) := by exact_mod_cast hc
  rw [pow_add,←hd];field_simp

theorem reduced_extremal (a b : ℕ) :
    redTrace 0 (shiftToReduced 0 (highest 0 a)*shiftToReduced 0 (highest 0 b)*
      shiftToReduced 0 (lowest 0 (a+b)))=extremal 0 a b := by
  rw [← map_mul,← map_mul]
  change tr 0 ((shiftToReduced 0).symm (shiftToReduced 0 _))=_
  rw [AlgEquiv.symm_apply_apply];exact extremal_three (by norm_num) _ _


/-- The two physically distinguished norms differ by *precisely* a Wallis partial product. -/
theorem norm_ratio_wallis (j : ℕ) : N 0 j/N (1/2) j=Real.Wallis.W j := by
  rw [interacting_norm,free_norm,Real.Wallis.W_eq_factorial_ratio,
    Nat.factorial_succ (2*j),pow_mul]
  push_cast
  norm_num
  field_simp <;> ring

theorem ope_ratio (a b : ℕ) : extremal 0 a b^2 / extremal (1/2) a b^2 =
    Real.Wallis.W (a+b)/(Real.Wallis.W a*Real.Wallis.W b) := by
  rw [extremal_sq (by norm_num),extremal_sq (by norm_num),
    ← norm_ratio_wallis,← norm_ratio_wallis,← norm_ratio_wallis]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring

open Filter Topology
/-- Simultaneously large *flavor charges* along arbitrary cofinal paths. At fixed rank
the ratio of interacting/free squared normalized extremal OPEs tends to 2/π, not one. -/
theorem large_charges_ratio {ι : Type*} {F : Filter ι} (a b : ι→ℕ)
    (ha : Tendsto a F atTop) (hb : Tendsto b F atTop) :
    Tendsto (fun i=>extremal 0 (a i) (b i)^2 / extremal (1/2) (a i) (b i)^2)
      F (𝓝 (2/Real.pi)) := by
  have hs : Tendsto (fun i => a i+b i) F atTop :=
    tendsto_atTop_mono (fun i=>Nat.le_add_right (a i) (b i)) ha
  have w:=Real.Wallis.tendsto_W_nhds_pi_div_two
  have q:=(w.comp hs).div ((w.comp ha).mul (w.comp hb)) (by positivity)
  have eq : Real.pi/2/(Real.pi/2*(Real.pi/2))=2/Real.pi := by field_simp [Real.pi_ne_zero] <;> ring
  rw [eq] at q
  apply q.congr';filter_upwards with i
  exact (ope_ratio _ _).symm

/-- Fixed second spin: the large-charge limit retains its exact finite-spin normalization. -/
theorem one_large_charge (b : ℕ) :
    Tendsto (fun a=>extremal 0 a b^2/extremal (1/2) a b^2) atTop (𝓝 ((Real.Wallis.W b)⁻¹)) := by
  have w:=Real.Wallis.tendsto_W_nhds_pi_div_two
  have q:=(w.comp (tendsto_add_atTop_nat b)).div (w.mul_const (Real.Wallis.W b))
    (mul_ne_zero (by positivity) (Real.Wallis.W_pos b).ne')
  have eq : Real.pi/2/(Real.pi/2*Real.Wallis.W b)=(Real.Wallis.W b)⁻¹ := by
    field_simp [Real.pi_ne_zero,(Real.Wallis.W_pos b).ne']
  rw [eq] at q
  apply q.congr';filter_upwards with i
  exact (ope_ratio _ _).symm

def wStep (n : ℕ) : ℝ := 1+1/((2*n+1:ℝ)*(2*n+3:ℝ))

theorem wallis_step (n : ℕ) : Real.Wallis.W (n+1)=Real.Wallis.W n*wStep n := by
  rw [Real.Wallis.W_succ,wStep];congr 1;field_simp <;> ring

theorem step_decreases (a b : ℕ) (ha : 0<a) : wStep (a+b)<wStep b := by
  have h : (0:ℝ)<a := by exact_mod_cast ha
  unfold wStep;apply add_lt_add_right
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  nlinarith [mul_pos h (by positivity : 0 < (4*(a:ℝ)+8*(b:ℝ)+8))]

theorem wallis_strict_sub (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    Real.Wallis.W (a+b)<Real.Wallis.W a*Real.Wallis.W b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hprev : Real.Wallis.W (a+b)≤Real.Wallis.W a*Real.Wallis.W b := by
      cases b with
      | zero => simp [Real.Wallis.W]
      | succ b => exact (ih (by omega)).le
    rw [←Nat.add_assoc,wallis_step,wallis_step b,←mul_assoc]
    calc _ < Real.Wallis.W (a+b)*wStep b :=
           mul_lt_mul_of_pos_left (step_decreases a b ha) (Real.Wallis.W_pos _)
         _ ≤ _ := mul_le_mul_of_nonneg_right hprev (by unfold wStep;positivity)

theorem interacting_strictly_below_free {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    extremal 0 a b^2<extremal (1/2) a b^2 := by
  have hp : 0<extremal (1/2) a b^2 := by
    rw [extremal_sq (by norm_num)]
    exact div_pos (N_pos (by norm_num) _) (mul_pos (N_pos (by norm_num) _) (N_pos (by norm_num) _))
  apply (div_lt_one hp).mp;rw [ope_ratio]
  exact (div_lt_one (mul_pos (Real.Wallis.W_pos _) (Real.Wallis.W_pos _))).mpr
    (wallis_strict_sub a b ha hb)


open MeasureTheory
open scoped ComplexConjugate

def hyperMon (j : ℕ) (z : ℂ) : ℂ := z^(2*j)/(4:ℂ)^j

theorem hyperMon_mul (a b : ℕ) (z : ℂ) : hyperMon a z*hyperMon b z=hyperMon (a+b) z := by
  simp only [hyperMon,Nat.mul_add,pow_add,div_eq_mul_inv,mul_inv_rev];ring

/-- Direct independent complex-Gaussian integral of the free even hyper modes. -/
theorem gaussian_free_norm (j : ℕ) :
    (∫ z : ℂ, ‖hyperMon j z‖^2 ∂MesonGaussian.standard)=N (1/2) j := by
  have he (z : ℂ) : ‖hyperMon j z‖^2=(16^j:ℝ)⁻¹ * ‖z‖^(2*(2*j)) := by
    simp only [hyperMon,norm_div,norm_pow,div_pow]
    rw [show ‖(4:ℂ)‖=(4:ℝ) by norm_num,←pow_mul,←pow_mul,
      Nat.mul_comm (2*j) 2,Nat.mul_comm j 2,pow_mul (4:ℝ) 2]
    norm_num;ring
  simp_rw [he];rw [integral_const_mul,MesonGaussian.even_moment,free_norm];ring

/-- Exact Gaussian-normalized chiral overlap agrees with the free oscillator three-point
(after independently integrating, not postulating a state/operator identification). -/
theorem gaussian_free_extremal (a b : ℕ) :
    (∫ z : ℂ, hyperMon a z*hyperMon b z*conj (hyperMon (a+b) z) ∂MesonGaussian.standard) /
      (Real.sqrt (N (1/2) a)*Real.sqrt (N (1/2) b)*Real.sqrt (N (1/2) (a+b)) : ℝ)
    = (extremal (1/2) a b : ℂ) := by
  simp_rw [hyperMon_mul,Complex.mul_conj',←Complex.ofReal_pow]
  rw [integral_complex_ofReal,gaussian_free_norm]
  have p:=N_pos (by norm_num : |(1/2:ℝ)|<1) (a+b)
  have eq : N (1/2) (a+b) /
      (Real.sqrt (N (1/2) a)*Real.sqrt (N (1/2) b)*Real.sqrt (N (1/2) (a+b)))=extremal (1/2) a b := by
    unfold extremal
    nth_rw 1 [← Real.sq_sqrt p.le]
    field_simp [(Real.sqrt_pos.mpr p).ne'] <;> ring
  exact_mod_cast eq

end
end AdS4CFT3.MesonExtremalOPE
#print axioms AdS4CFT3.MesonExtremalOPE.all_spin
#print axioms AdS4CFT3.MesonExtremalOPE.reduced_extremal
#print axioms AdS4CFT3.MesonExtremalOPE.interacting_strictly_below_free
#print axioms AdS4CFT3.MesonExtremalOPE.large_charges_ratio
#print axioms AdS4CFT3.MesonExtremalOPE.gaussian_free_extremal

