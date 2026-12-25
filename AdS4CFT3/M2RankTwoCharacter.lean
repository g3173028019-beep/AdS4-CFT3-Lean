import AdS4CFT3.M2RankTwoChannels
import AdS4CFT3.MesonRacah
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Derivation.Lie

/-! # Casimir character of the exact finite two-M2 mirror three-source generator
All group and enveloping-algebra generators use [H,E]=2E, [E,F]=H,
and C=H²+2H+4FE. The relative mirror operator is T/4. -/
namespace AdS4CFT3.M2RankTwoCharacter
noncomputable section
open M2RankTwoNonextremal MesonPolarization M2RankTwoTower PowerSeries Finset
open scoped BigOperators
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ
def nil (p : Spinor) : Mat2 := !![-p.1*p.2,p.1^2; -p.2^2,p.1*p.2]
def flow (t : ℝ) (p : Spinor) : Mat2 := 1+t • nil p
def cw (G : Mat2) : ℝ := (2-G.trace)/4
def source (p q r:Spinor) (t u v:ℝ) : Data := ⟨t/4,u/4,v/4,skew p q,skew p r,skew q r⟩
theorem nil_sq (p:Spinor) : nil p*nil p=0 := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [nil,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
theorem flow_det (p:Spinor) (t:ℝ) : (flow t p).det=1 := by
  simp [flow,nil,Matrix.det_fin_two];ring
theorem three_group_coordinate (p q r:Spinor) (t u v z:ℝ) :
    cw (flow (z*t) p*flow (z*u) q*flow (z*v) r)=
    z^2*M2RankTwoNonextremal.u (source p q r t u v)+
    z^3*M2RankTwoNonextremal.v (source p q r t u v) := by
  simp [cw,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,flow,nil,source,
    M2RankTwoNonextremal.u,M2RankTwoNonextremal.v,skew];ring
theorem universal_zero : universal 0=1 := by norm_num [universal]
theorem universal_succ (m:ℕ) : (2*(m:ℝ)+3)*universal (m+1)=2*((m:ℝ)+1)*universal m := by
  unfold universal
  rw [show 2*(m+1)+1=(2*m+1+1)+1 by omega,Nat.factorial_succ (2*m+1+1),
      Nat.factorial_succ (2*m+1),Nat.factorial_succ m,pow_succ]
  push_cast
  have hn:(0:ℝ)<((2*m+1).factorial:ℝ):=by positivity
  field_simp <;> ring
def radialC (f:PS) : PS :=
    xx*(xx*der (der f))-xx*der (der f)+cx 3*(xx*der f)-cx (3/2)*der f
theorem radial_coeff (f:PS) (n:ℕ) : coeff n (radialC f)+coeff n f=
    ((n:ℝ)+1)^2*coeff n f-(((n:ℝ)+1)*(2*n+3)/2)*coeff (n+1) f := by
  cases n with
  | zero =>
    simp only [radialC,map_add,map_sub,coeff_C_mul,Xzero,coeff_derivative,Nat.cast_zero,Nat.cast_one] <;> ring
  | succ n =>
    cases n with
    | zero => simp [radialC,Xsucc,Xzero,coeff_C_mul,coeff_derivative] <;> ring
    | succ m =>
      simp only [radialC,map_sub,map_add,coeff_C_mul,Xsucc,coeff_derivative,Nat.cast_succ] <;> ring
theorem character_casimir : radialC theoretical= -theoretical := by
  ext n
  have h:=radial_coeff theoretical n
  have hr:= universal_succ n
  simp only [theoretical,coeff_mk] at h ⊢
  rw [map_neg]
  simp only [coeff_mk]
  nlinarith [congrArg (fun a:ℝ=>((n:ℝ)+1)*a) hr]
theorem normalized_character_unique (f:PS) (hn:coeff 0 f=1) (hc:radialC f= -f) :
    f=theoretical := by
  ext n
  rw [theoretical,coeff_mk]
  induction n with
  | zero => rw [hn,universal_zero]
  | succ n ih =>
    have h:=radial_coeff f n
    rw [hc,map_neg,neg_add_cancel,ih] at h
    have hr:= universal_succ n
    have hp:0<(2*(n:ℝ)+3)*((n:ℝ)+1):=by positivity
    apply (mul_left_cancel₀ hp.ne' : ∀ {a b : ℝ}, _= _ → a=b)
    nlinarith [congrArg (fun a:ℝ=>((n:ℝ)+1)*a) hr]

open MesonShiftTrace (Letter)
open MesonShiftTrace.Letter
abbrev P := MvPolynomial (Fin 4) ℝ
abbrev z (i:Fin 4) : P := MvPolynomial.X i
abbrev DP := Derivation ℝ P P
def lvec : Letter→Fin 4→P
  | .e => ![0,z 0,0,z 2]
  | .f => ![z 1,0,z 3,0]
  | .h => ![z 0,-z 1,z 2,-z 3]
def rvec : Letter→Fin 4→P
  | .e => ![z 2,z 3,0,0]
  | .f => ![0,0,z 0,z 1]
  | .h => ![z 0,z 1,-z 2,-z 3]
def dl (i:Letter) : DP := MvPolynomial.mkDerivation ℝ (lvec i)
def dr (i:Letter) : DP := MvPolynomial.mkDerivation ℝ (rvec i)
@[simp] lemma dlz (i:Letter) (j:Fin 4) : dl i (z j)=lvec i j := MvPolynomial.mkDerivation_X _ _ _
@[simp] lemma drz (i:Letter) (j:Fin 4) : dr i (z j)=rvec i j := MvPolynomial.mkDerivation_X _ _ _
local macro "coord_tac" : tactic => `(tactic|
  simp [z,dl,dr,lvec,rvec,MvPolynomial.mkDerivation_X,Derivation.commutator_apply] <;> ring)
theorem left_relations : ⁅dl h,dl e⁆=2 • dl e ∧ ⁅dl h,dl f⁆= -(2 • dl f) ∧ ⁅dl e,dl f⁆=dl h := by
  refine ⟨?_,?_,?_⟩ <;> apply MvPolynomial.derivation_ext <;> intro i <;> fin_cases i <;> coord_tac
theorem invariant_commute (i j:Letter) : Commute (dl i).toLinearMap (dr j).toLinearMap := by
  have hs:⁅dl i,dr j⁆=0 := by
    apply MvPolynomial.derivation_ext;intro t;cases i <;> cases j <;> fin_cases t <;> coord_tac
  apply LinearMap.ext;intro p
  exact sub_eq_zero.mp (show dl i (dr j p)-dr j (dl i p)=0 by
    simpa only [←Derivation.commutator_apply,hs,Derivation.zero_apply])
def evalI : P→ₐ[ℝ] ℝ := MvPolynomial.aeval ![1,0,0,1]
theorem equal_at_identity (i:Letter) (p:P) : evalI (dl i p)=evalI (dr i p) := by
  have hy (v:Fin 4) : evalI (dl i (z v))=evalI (dr i (z v)) := by
    cases i <;> fin_cases v <;> simp [evalI,dl,dr,lvec,rvec,z,MvPolynomial.mkDerivation_X]
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add p q hp hq => simp [hp,hq]
  | mul_X p v ih => simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul];rw [ih,hy]
/-- Integer trace coordinate, four times the normalized radial source. -/
def pw : P := 2-(z 0+z 3)
def detP : P := z 0*z 3-z 1*z 2
lemma eval_pw : evalI pw=0 := by norm_num [evalI,pw,z]
lemma eval_det : evalI detP=1 := by norm_num [evalI,detP,z]
lemma dl_det (i:Letter) : dl i detP=0 := by
  cases i <;> simp [detP,Derivation.leibniz,smul_eq_mul,lvec] <;> ring
@[simp] lemma Dtwo (D:DP):D 2=0 := D.map_natCast 2
lemma radial_lr (i:Letter) : dl i pw=dr i pw := by
  cases i <;> simp [pw,MvPolynomial.derivation_C_mul,MvPolynomial.derivation_C,lvec,rvec]
lemma radial_lr_pow (i:Letter) (m:ℕ) : dl i (pw^m)=dr i (pw^m) := by
  simp only [Derivation.leibniz_pow,radial_lr]
def jetOp : List Letter→Module.End ℝ P
  | []=>1
  | i::w=>(dl i).toLinearMap*jetOp w
@[simp] lemma jet_nil (p:P) : jetOp [] p=p := rfl
@[simp] lemma jet_cons (i:Letter) (w:List Letter) (p:P) : jetOp (i::w) p=dl i (jetOp w p) := rfl
lemma jet_append (u v:List Letter) : jetOp (u++v)=jetOp u*jetOp v := by
  induction u with
  | nil => simp [jetOp]
  | cons i u ih => simpa only [List.cons_append,jetOp,ih,mul_assoc]
lemma jet_dr (w:List Letter) (i:Letter) : Commute (jetOp w) (dr i).toLinearMap := by
  induction w with
  | nil => exact Commute.one_left _
  | cons j w ih => exact (invariant_commute j i).mul_left ih
lemma cyclic_monomial (i:Letter) (w:List Letter) (m:ℕ) :
    evalI (jetOp (i::w) (pw^m))=evalI (jetOp (w++[i]) (pw^m)) := by
  rw [jet_cons,equal_at_identity,jet_append]
  change evalI (((dr i).toLinearMap*jetOp w) (pw^m))=evalI (jetOp w (dl i (pw^m)))
  rw [←(jet_dr w i).eq]
  exact congrArg (fun x=>evalI (jetOp w x)) (radial_lr_pow i m).symm

open scoped Polynomial
def atW : ℝ[X]→ₐ[ℝ]P := Polynomial.aeval pw
lemma chain (D:DP) (x:P) (a:ℝ[X]) : D (Polynomial.aeval x a)=Polynomial.aeval x a.derivative*D x := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq,add_mul]
  | monomial n r =>
    cases n with
    | zero => simp [Polynomial.aeval_monomial,MvPolynomial.algebraMap_eq,MvPolynomial.derivation_C]
    | succ n =>
      simp only [Polynomial.aeval_monomial,Polynomial.derivative_monomial,Nat.succ_sub_one,
        MvPolynomial.algebraMap_eq,Derivation.leibniz,MvPolynomial.derivation_C,Derivation.leibniz_pow,
        smul_eq_mul,nsmul_eq_mul,map_mul,map_natCast,mul_zero,add_zero] <;> ring
def casOp (p:P) : P := dl h (dl h p)+2*dl h p+4*dl f (dl e p)
def radialP (a:ℝ[X]) : ℝ[X] := Polynomial.X*(Polynomial.X-4)*a.derivative.derivative+
  (3*Polynomial.X-6)*a.derivative+a
lemma cas_weight :
    dl h pw * dl h pw+4*dl f pw*dl e pw =
      pw*(pw-4)-4*(detP-1) ∧
    casOp pw=3*pw-6 := by
  constructor <;>
    simp [casOp,pw,detP,Derivation.leibniz,smul_eq_mul,MvPolynomial.derivation_C,lvec,
      MvPolynomial.derivation_C_mul] <;>
    ring
theorem cas_radial (a:ℝ[X]) : casOp (atW a)+atW a=
    atW (radialP a) -(detP-1)*(4*atW a.derivative.derivative) := by
  have hc (i:Letter) (b:ℝ[X]):dl i (atW b)=atW b.derivative*dl i pw:=chain _ _ _
  have step (i j:Letter) : dl i (dl j (atW a)) =
      atW a.derivative.derivative*dl i pw*dl j pw + atW a.derivative*dl i (dl j pw):=by
    rw [hc,Derivation.leibniz,hc];simp only [smul_eq_mul];ring
  have hm:=cas_weight.1
  have hn:=cas_weight.2
  unfold casOp at hn ⊢
  rw [step,step,hc]
  simp only [atW,radialP,map_add,map_sub,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,
    map_one,map_ofNat,MvPolynomial.algebraMap_eq] at *
  linear_combination (Polynomial.aeval pw a.derivative.derivative)*hm+(Polynomial.aeval pw a.derivative)*hn

def beta (n:ℕ) : ℝ := universal n /4^n
lemma beta_zero : beta 0=1 := by simp [beta,universal_zero]
lemma beta_step (n:ℕ) : 2*(2*(n:ℝ)+3)*beta (n+1)=((n:ℝ)+1)*beta n := by
  unfold beta;rw [pow_succ];field_simp
  linear_combination 2*universal_succ n
def cut : ℕ→ℝ[X]
  | 0=>1
  | n+1=>cut n+Polynomial.C (beta (n+1))*Polynomial.X^(n+1)
lemma radialP_add (p q:ℝ[X]) : radialP (p+q)=radialP p+radialP q := by
  simp [radialP,mul_add];ring
lemma radial_monom (n:ℕ) (a:ℝ) : radialP (Polynomial.C a*Polynomial.X^(n+1)) =
    Polynomial.C (((n:ℝ)+2)^2*a)*Polynomial.X^(n+1)-
    Polynomial.C (2*((n:ℝ)+1)*(2*n+3)*a)*Polynomial.X^n := by
  cases n with
  | zero => norm_num [radialP,Polynomial.derivative_C_mul_X_pow,map_ofNat] <;> ring
  | succ n =>
    simp only [radialP,Polynomial.derivative_C_mul_X_pow,Nat.succ_sub_one]
    simp only [Nat.cast_succ,
      map_add,map_mul,map_pow,map_natCast,map_one,map_ofNat,pow_succ] <;> ring
theorem cut_residual (n:ℕ) : radialP (cut n)=Polynomial.C (((n:ℝ)+1)^2*beta n)*Polynomial.X^n := by
  induction n with
  | zero => simp [cut,radialP,beta_zero]
  | succ n ih =>
    have h : ((n:ℝ)+1)^2*beta n = 2*((n:ℝ)+1)*(2*n+3)*beta (n+1) := by
      linear_combination -((n:ℝ)+1)*beta_step n
    rw [cut,radialP_add,ih,radial_monom,h]
    push_cast;ring
lemma jet_dvd (w:List Letter) (n:ℕ) (hn:w.length≤n) (p:P) :
    pw^(n-w.length) ∣ jetOp w (pw^n*p) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hw:w.length<n:=by simp only [List.length_cons] at hn;omega
    obtain ⟨a,ha⟩:=ih (Nat.le_of_lt hw)
    obtain ⟨k,hk⟩:∃k, n-w.length=k+1:=by exact Nat.exists_eq_succ_of_ne_zero (by omega)
    have he:n-(i::w).length=k:=by simp only [List.length_cons];omega
    rw [jet_cons,ha,hk,he]
    refine ⟨pw*dl i a+((k:ℕ)+1:ℕ)*dl i pw*a,?_⟩
    rw [Derivation.leibniz,Derivation.leibniz_pow]
    simp only [Nat.succ_sub_one,Nat.cast_succ,nsmul_eq_mul,
      smul_eq_mul,pow_succ] <;> ring
lemma jet_vanish (w:List Letter) (n:ℕ) (hn:w.length<n) (p:P) :
    evalI (jetOp w (pw^n*p))=0 := by
  obtain ⟨a,ha⟩:=jet_dvd w n hn.le p
  rw [ha,map_mul,map_pow,eval_pw,zero_pow (by omega),zero_mul]
lemma jet_det (w:List Letter) (p:P) :
    jetOp w ((detP-1)*p)=(detP-1)*jetOp w p := by
  induction w with
  | nil=>rfl
  | cons i w ih=>simp [ih,Derivation.leibniz,smul_eq_mul,dl_det]
def atCut (w:List Letter) (n:ℕ) : ℝ := evalI (jetOp w (atW (cut n)))
def tau (w:List Letter) : ℝ := atCut w w.length
lemma cut_stable (w:List Letter) (n:ℕ) (hn:w.length≤n) : atCut w n=tau w := by
  induction n,hn using Nat.le_induction with
  | base=>rfl
  | succ n hn ih=>
    unfold atCut at ih ⊢
    rw [cut,map_add,map_add,map_add,ih,add_eq_left]
    simpa only [atW,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,map_pow,mul_comm (algebraMap ℝ P _)]
      using jet_vanish w (n+1) (by omega) (algebraMap ℝ P (beta (n+1)))
lemma unit_tau : tau []=1 := by simp [tau,atCut,cut]
lemma tau_rotate (i:Letter) (w:List Letter) : tau (i::w)=tau (w++[i]) := by
  simp only [tau,atCut,List.length_append,List.length_cons,List.length_singleton]
  rw [jet_cons,equal_at_identity,jet_append]
  let p:=atW (cut (w.length+1))
  change evalI (((dr i).toLinearMap*jetOp w) p)=evalI (jetOp w (dl i p))
  rw [←(jet_dr w i).eq]
  apply congrArg fun x=>evalI (jetOp w x)
  change dr i (Polynomial.aeval pw _)=dl i (Polynomial.aeval pw _)
  rw [chain,chain,radial_lr]
lemma tau_cyclic (u v:List Letter) : tau (u++v)=tau (v++u) := by
  induction u generalizing v with
  | nil=>simp
  | cons a u ih=>rw [List.cons_append,tau_rotate,List.append_assoc,ih];simp

/-- The same *unit-normalized* Casimir character generates the actual integrated
mirror correlator with each relative field T rescaled by 1/4. -/
theorem mirror_character_generator (p q r:Spinor) (t u v:ℝ) (f:PS)
    (hu:coeff 0 f=1) (hc:radialC f= -f) :
    actual (source p q r t u v)=compose (source p q r t u v) f := by
  rw [normalized_character_unique f hu hc,exact_three_generator]

abbrev Word := List Letter
def rule {V:Type*} [AddCommGroup V] (g:Word→V) (i:Fin 4) : V :=
  ![g [h,e]-g [e,h]-2 • g [e],g [h,f]-g [f,h]+2 • g [f],
    g [e,f]-g [f,e]-g [h],g [h,h]+2 • g [h]+4 • g [f,e]+g []] i
lemma rule_map {A B:Type*} [AddCommGroup A] [AddCommGroup B] (L:A→+B) (g:Word→A) (i:Fin 4) :
    rule (fun w=>L (g w)) i=L (rule g i) := by
  fin_cases i <;> simp [rule]
lemma rule_differential (p:P) (i:Fin 4) :
    rule (fun w=>jetOp w p) i = if i=3 then casOp p+p else 0 := by
  obtain ⟨he,hf,ef⟩ :=left_relations
  have l1:=congrArg (fun d:DP=>d p) he
  have l2:=congrArg (fun d:DP=>d p) hf
  have l3:=congrArg (fun d:DP=>d p) ef
  simp only [Derivation.commutator_apply,Derivation.smul_apply,Derivation.neg_apply] at l1 l2 l3
  fin_cases i
  · change dl h (dl e p)-dl e (dl h p)-2 • dl e p=0
    rw [l1,sub_self]
  · change dl h (dl f p)-dl f (dl h p)+2 • dl f p=0
    rw [l2,neg_add_cancel]
  · change dl e (dl f p)-dl f (dl e p)-dl h p=0
    rw [l3,sub_self]
  · change dl h (dl h p)+2 • dl h p+4 • dl f (dl e p)+p=casOp p+p
    simp [casOp,nsmul_eq_mul]
lemma rule_short {A:Type*} [AddCommGroup A] {g gg:Word→A}
    (eq:∀w:Word,w.length≤2→g w=gg w) (i:Fin 4) : rule g i=rule gg i := by
  fin_cases i <;> simp [rule,eq [] (by decide),eq [h] (by decide),eq [e] (by decide),eq [f] (by decide),
    eq [h,e] (by decide),eq [e,h] (by decide),eq [h,f] (by decide),eq [f,h] (by decide),
    eq [e,f] (by decide),eq [f,e] (by decide),eq [h,h] (by decide)]
set_option maxHeartbeats 700000 in
lemma tau_tail (u:Word) (i:Fin 4) : rule (fun w=>tau (u++w)) i=0 := by
  let n:=u.length+2
  let L:=evalI.toLinearMap.comp (jetOp u)
  have s (w:Word) (hw:w.length≤2) : tau (u++w)=L (jetOp w (atW (cut n))) := by
    rw [←cut_stable (u++w) n (by simp [n];omega),atCut,jet_append];rfl
  rw [rule_short s];change rule (fun w=>L.toAddMonoidHom (jetOp w (atW (cut n)))) i=0
  rw [rule_map,rule_differential]
  split_ifs with h
  · rw [cas_radial,cut_residual]
    change evalI (jetOp u (atW (Polynomial.C _*Polynomial.X^n) -(detP-1)*_))=0
    rw [map_sub,map_sub,jet_det]
    have dz (p:P):evalI ((detP-1)*p)=0:=by rw [map_mul,map_sub,eval_det,map_one,sub_self,zero_mul]
    rw [dz,sub_zero]
    let a:=((n:ℝ)+1)^2*beta n
    have hz:=jet_vanish u n (by dsimp [n];omega) (algebraMap ℝ P a)
    change evalI (jetOp u (atW (Polynomial.C a*Polynomial.X^n)))=0
    rw [map_mul]
    rw [show atW (Polynomial.C a)=algebraMap ℝ P a from Polynomial.aeval_C _ _,
      show atW (Polynomial.X^n)=pw^n by simp [atW],mul_comm]
    exact hz
  · exact map_zero _
def law (g:Word→ℝ) (u v:Word) (i:Fin 4) := rule (fun w=>g (u++w++v)) i
theorem tau_law (u v:Word) (i:Fin 4) : law tau u v i=0 := by
  unfold law
  have eq (w:Word):tau (u++w++v)=tau ((v++u)++w):=by rw [tau_cyclic (u++w) v,List.append_assoc]
  simp only [eq];exact tau_tail _ _
def states : Submodule ℝ (Word→ℝ) where
  carrier:={g | ∀u v i, law g u v i=0}
  zero_mem':=by intro u v i;fin_cases i <;> simp [law,rule]
  add_mem':=by
    intro x y hx hy u v i
    specialize hx u v i;specialize hy u v i
    fin_cases i <;> simp [law,rule,two_nsmul,Pi.add_apply,nsmul_eq_mul] at * <;> linarith
  smul_mem':=by
    intro a x hx u v i
    specialize hx u v i
    fin_cases i <;> simp [law,rule,Pi.smul_apply,nsmul_eq_mul,smul_eq_mul] at * <;>
      linear_combination a*hx
def vac : states := ⟨tau,tau_law⟩
def shift (i:Letter) : Module.End ℝ states where
  toFun x:=⟨fun w=>x.val (w++[i]),by
    intro u v j
    have hs:=x.property u (v++[i]) j
    simpa only [law,List.append_assoc] using hs⟩
  map_add' x y:=rfl
  map_smul' a x:=rfl
def reprWord (w:Word) : Module.End ℝ states := (w.map shift).prod
lemma repr_eval (w:Word) (s:states) (u:Word) :
    (reprWord w s).val u=s.val (u++w) := by
  induction w generalizing u with
  | nil=>simp [reprWord]
  | cons a w ih=>
    change (reprWord w s).val (u++[a])=_
    rw [ih,List.append_assoc];rfl
lemma shift_rel : MesonPBW.Relations 0 shift := by
  constructor
  all_goals
    apply LinearMap.ext;intro s;apply Subtype.ext;funext u
  all_goals
    first | have hs:=s.property u [] 0 | skip
  case hE => 
    simp [law,rule,nsmul_eq_mul] at hs
    simp [Module.End.mul_apply,shift,Module.End.ofNat_apply,two_nsmul,List.append_assoc];linarith
  case hF =>
    have ht:=s.property u [] 1
    simp [law,rule,nsmul_eq_mul] at ht
    simp [Module.End.mul_apply,shift,Module.End.ofNat_apply,two_nsmul,List.append_assoc];linarith
  case eF =>
    have ht:=s.property u [] 2
    simp [law,rule,nsmul_eq_mul] at ht
    simp [Module.End.mul_apply,shift,List.append_assoc];linarith
  case central =>
    have ht:=s.property u [] 3
    simp [law,rule,nsmul_eq_mul] at ht
    simp [pow_two,Module.End.mul_apply,Module.End.ofNat_apply,Module.algebraMap_end_apply,
      nsmul_eq_mul,smul_eq_mul,shift,List.append_assoc];linarith

open MesonExtremalOPE MesonPBW MesonReduction MesonShiftTrace MesonPolarization
def act : physical 0 →ₐ[ℝ] Module.End ℝ states := (universal_property shift_rel).exists.choose
lemma act_gen (i:Letter) : act (physicalGen 0 i)=shift i := (universal_property shift_rel).exists.choose_spec i
def character : physical 0→ₗ[ℝ]ℝ where
  toFun a:=(act a vac).val []
  map_add' a b:=by rw [map_add];rfl
  map_smul' k a:=by rw [map_smul];rfl
def packet (w:Word) : physical 0 := (w.map (physicalGen 0)).prod
lemma packet_append (v w:Word) : packet (v++w)=packet v*packet w := by simp [packet]
lemma act_packet (w:Word) : act (packet w)=reprWord w := by
  induction w with
  | nil=>simp [packet,reprWord]
  | cons i w ih=>change act (physicalGen 0 i*packet w)=shift i*reprWord w
                 rw [map_mul,act_gen,ih]
lemma character_packet (w:Word) : character (packet w)=tau w := by
  change (act (packet w) vac).val []=_
  rw [act_packet,repr_eval];rfl
set_option maxHeartbeats 550000 in
lemma linear_word_ext {M:Type*} [AddCommMonoid M] [Module ℝ M] (F G:physical 0→ₗ[ℝ] M)
    (agree:∀w,F (packet w)=G (packet w)) (a:physical 0) : F a=G a := by
  have ha:a∈Algebra.adjoin ℝ (Set.range (physicalGen 0)):=by rw [physical_generated];trivial
  change a∈(Algebra.adjoin ℝ (Set.range (physicalGen 0))).toSubmodule at ha
  rw [Algebra.adjoin_eq_span] at ha
  induction ha using Submodule.span_induction with
  | mem s hs=>obtain ⟨w,rfl⟩:=closure_words (physicalGen 0) (v:=s) hs;exact agree w
  | zero=>rw [map_zero,map_zero]
  | add x y _ _ hx hy=>rw [map_add,map_add,hx,hy]
  | smul r x _ hx=>rw [map_smul,map_smul,hx]
set_option maxHeartbeats 650000 in
lemma character_trace : IsTrace character := by
  constructor
  · simpa [packet] using (character_packet []).trans unit_tau
  · intro a b
    refine linear_word_ext (character.comp (LinearMap.mulRight ℝ b)) (character.comp (LinearMap.mulLeft ℝ b)) ?_ a
    intro u
    refine linear_word_ext (character.comp (LinearMap.mulLeft ℝ (packet u))) (character.comp (LinearMap.mulRight ℝ (packet u))) ?_ b
    intro v
    change character (packet u*packet v)=character (packet v*packet u)
    rw [←packet_append,←packet_append,character_packet,character_packet,tau_cyclic]
theorem canonical_character_word (w:Word) : tr 0 (packet w)=tau w := by
  change (model 0).tr (packet w)=tau w
  rw [←unique_model_trace character character_trace,character_packet]
def polarD (p:Spinor) : Module.End ℝ P := form (fun a=>(dl a).toLinearMap) p
def jetPolar (ps:List Spinor) : Module.End ℝ P := (ps.map polarD).prod
lemma word_polar_eval (u:Word) (ps:List Spinor) (n:ℕ) (hn:u.length+ps.length≤n) :
    tr 0 (packet u*ordered 0 ps)=evalI (jetOp u (jetPolar ps (atW (cut n)))) := by
  induction ps generalizing u with
  | nil =>
    simp only [ordered,List.map_nil,List.prod_nil,mul_one,canonical_character_word]
    exact (cut_stable u n (by simpa using hn)).symm
  | cons p ps ih =>
    have I (a:Letter):tr 0 ((packet u*physicalGen 0 a)*ordered 0 ps)=
        evalI (jetOp u (dl a (jetPolar ps (atW (cut n))))) := by
      have hlen:(u++[a]).length+ps.length≤n:=by simp at hn ⊢;omega
      simpa only [packet,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,jet_append,
        Module.End.mul_apply,jet_cons,jet_nil] using ih (u++[a]) hlen
    simp only [ordered,List.map_cons,List.prod_cons]
    change tr 0 (packet u*(wave 0 p*ordered 0 ps))=evalI (jetOp u (polarD p (jetPolar ps (atW (cut n)))))
    let A:physical 0→ₗ[ℝ] ℝ := (tr 0).comp ((LinearMap.mulRight ℝ (ordered 0 ps)).comp (LinearMap.mulLeft ℝ (packet u)))
    have J (a:Letter):A (physicalGen 0 a)=evalI (jetOp u (dl a (jetPolar ps (atW (cut n))))) := I a
    rw [←mul_assoc]
    change A (form (physicalGen 0) p)=_
    simp only [polarD,form,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,J]
    have subA (x y:physical 0):A (x-y)=A x-A y:=by
      apply eq_sub_of_add_eq;rw [←map_add];exact congrArg A (sub_add_cancel x y)
    rw [subA,subA,map_smul,map_smul,map_smul,J e,J h,J f];rfl
theorem all_word_canonical (ps:List Spinor) (n:ℕ) (hn:ps.length≤n) :
    tr 0 (ordered 0 ps)=evalI (jetPolar ps (atW (cut n))) := by
  simpa [packet] using word_polar_eval [] ps n (by simpa using hn)
#print axioms canonical_character_word
#print axioms all_word_canonical
end
end AdS4CFT3.M2RankTwoCharacter
