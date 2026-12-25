import AdS4CFT3.M2OrderedTransfer
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Arbitrary ordered protected correlators at two M2 branes
The observable below is the integral of a labeled Wick polynomial, not a coefficient
defined by an enveloping-algebra or matrix-determinant answer. -/
namespace AdS4CFT3.M2OrderedChannels
noncomputable section
open Finset MvPolynomial GaussianWickQuadratic
open M2OrderedTransfer (Site cov weight microF W)
open M2RankTwoChannels (dif dif_lin dif_domain polar_power avg_dif)
open M2RankTwoNonextremal (integrably radial radial_averaged average_sum)
open MesonPolarization (Spinor)
open scoped BigOperators Polynomial
variable {n:ℕ}
abbrev Source (n:ℕ):=Fin n→ℝ
abbrev Mp (n:ℕ):=MvPolynomial (Fin n) ℝ
abbrev Exp (n:ℕ):=Fin n→₀ℕ
def site (i:Fin n) : P (Site n) := X (i,(0:Fin 3))^2+2*X (i,(1:Fin 3))*X (i,(2:Fin 3))
def linearSrc (t:Source n):P (Site n):=∑i,C (t i)*site i
def src : Source n→+P (Site n) where
  toFun:=linearSrc
  map_zero':=by simp [linearSrc]
  map_add' x y:=by simp [linearSrc,add_mul,Finset.sum_add_distrib]
def axis (i:Fin n) : Source n:=Pi.single i 1
lemma src_axis (i:Fin n):src (axis i)=site i:=by
  change (∑j,C (axis i j)*site j)=site i
  rw [sum_eq_single i];simp [axis]
  · intro j _ h;simp [axis,h]
  · simp
lemma quadWeight (t:Source n):quad (weight t)=src t:=by
  unfold quad
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three]
  change _=∑i,C (t i)*site i
  apply sum_congr rfl;intro i _
  simp [weight,M2RankTwoNonextremal.dual,site,mul_ite,ite_mul,Finset.sum_add_distrib,apply_ite,pow_two] <;> ring
def obs (p:Fin n→Spinor) (labels:List (Fin n)):ℝ:=
  M2RankTwoWick.average (fun h=>wick (cov p h) labels.length (labels.map site).prod)
def rays (w:List (Fin n)) := w.map axis
lemma fixed_dif (p:Fin n→Spinor) (w:List (Fin n)) (h:ℝ) :
    dif (rays w) (fun t=>PowerSeries.coeff w.length (microF p t h)) 0=
    wick (cov p h) w.length (w.map site).prod:=by
  let L : P (Site n)→ₗ[ℝ]ℝ := (w.length.factorial:ℝ)⁻¹ • wick (cov p h) w.length
  have eq (t:Source n):PowerSeries.coeff w.length (microF p t h)=L ((src t)^w.length):=by
    simp only [microF,gaussianSeries,PowerSeries.coeff_mk,genCoeff,quadWeight,L,LinearMap.smul_apply,
      smul_eq_mul,div_eq_inv_mul]
  rw [funext eq]
  change dif _ (fun t=>L.toAddMonoidHom ((src t)^w.length)) 0=_
  rw [dif_lin L.toAddMonoidHom,show (fun t:Source n=>(src t)^w.length)=
    (fun t:Source n=>(fun z:P (Site n)=>z^w.length) (src t)) from rfl,dif_domain src (rays w) (fun z:P (Site n)=>z^w.length) 0,map_zero]
  have len:w.length=((rays w).map src).length:=by simp [rays]
  rw [polar_power _ w.length len.le,if_pos len]
  have prod:((rays w).map src).prod=(w.map site).prod:=by simp [rays,List.map_map,Function.comp_def,src_axis]
  rw [prod];change (w.length.factorial:ℝ)⁻¹*wick _ _ ((w.length.factorial:P (Site n))*_)=_
  rw [show (w.length.factorial:P (Site n))=C (w.length.factorial:ℝ) by simp,wick_Cmul]
  field_simp
lemma eval_int (p:Fin n→Spinor) (t:Source n) (k:ℕ) :
    integrably (fun h=>PowerSeries.coeff k (microF p t h)):=by
  have eq (h:ℝ):PowerSeries.coeff k (microF p t h)=∑m∈range (k+1),
      PowerSeries.coeff k (W p t^m)*PowerSeries.coeff m (radial (M2RankTwoNonextremal.s h)):=by
    rw [M2OrderedTransfer.fixed_all_sites,M2OrderedTransfer.plug_finite]
    apply sum_congr rfl;intro _ _;unfold M2RankTwoNonextremal.s;ring
  simp_rw [eq];exact (average_sum _ _ _ (fun m _=>(radial_averaged m).1)).1
theorem labeled_extraction (p:Fin n→Spinor) (w:List (Fin n)) : obs p w=
    dif (rays w) (fun t=>PowerSeries.coeff w.length (M2OrderedTransfer.actual p t)) 0 := by
  unfold obs;simp_rw [←fixed_dif]
  rw [(avg_dif _ _ (fun t=>eval_int p t w.length) _).2]
  simp [M2OrderedTransfer.actual,PowerSeries.coeff_mk]

def deg (x:Exp n):ℕ:=∑i,x i
def mult (x:Exp n):ℝ:=Nat.multinomial univ (fun i=>x i)
def fac (x:Exp n):ℝ:=∏i,((x i).factorial:ℝ)
def tm (t:Source n) (x:Fin n→ℕ):ℝ:=∏i,t i^x i
def lab : {n:ℕ}→Exp n→List (Fin n)
  | 0,_=>[]
  | m+1,x=>List.replicate (x 0) 0++(lab (x.tail:Exp m)).map Fin.succ
lemma lab_len (x:Exp n):(lab x).length=deg x:=by
  induction n with
  | zero=>simp [lab,deg]
  | succ n ih=>simp [lab,ih,deg,Fin.sum_univ_succ,Finsupp.tail_apply]
lemma lab_prod {A:Type*} [CommMonoid A] (x:Exp n) (f:Fin n→A) :
    ((lab x).map f).prod=∏i,f i^x i := by
  induction n with
  | zero=>simp [lab]
  | succ n ih=>simp [lab,List.map_map,ih,Fin.prod_univ_succ,Function.comp_def,Finsupp.tail_apply]
def symbol : Source n→+Mp n where
  toFun t:=∑i,C (t i)*X i
  map_zero':=by simp
  map_add' a b:=by simp [add_mul,Finset.sum_add_distrib]
lemma symbol_axis (i:Fin n):symbol (axis i)=X i := by
  change (∑j,C (axis i j)*X j)=X i
  rw [sum_eq_single i];simp [axis]
  · intro j _ h;simp [axis,h]
  · simp
lemma ind_univ (x:Fin n→ℕ) : Finsupp.indicator (univ:Finset (Fin n)) (fun i _=>x i)=
    Finsupp.equivFunOnFinite.symm x :=by ext i;simp
lemma symbol_term (e:Exp n) (x:Fin n→ℕ) (t:Source n):
    (((Nat.multinomial univ x:Mp n)*∏i,(C (t i)*X i)^x i)).coeff e=
    if (fun i=>e i)=x then mult e*tm t x else 0 := by
  rw [show (Nat.multinomial univ x:Mp n)=C (Nat.multinomial univ x:ℝ) by simp]
  simp only [mul_pow,Finset.prod_mul_distrib,←map_pow,←map_prod,←mul_assoc,←map_mul,coeff_C_mul,
    coeff_prod_X_pow,ind_univ]
  have eq : e=Finsupp.equivFunOnFinite.symm x ↔ (fun i=>e i)=x:=by
    constructor
    · rintro rfl;rfl
    · rintro rfl;exact (Finsupp.equivFunOnFinite.symm_apply_apply e).symm
  simp only [eq];split_ifs with hh
  · subst x;simp [mult,tm]
  · simp
lemma symbol_coeff (e:Exp n) (d:ℕ) (t:Source n): (symbol t^d).coeff e=
    if deg e=d then mult e*tm t e else 0:=by
  change ((∑i,C (t i)*X i:Mp n)^d).coeff e=_
  rw [Finset.sum_pow_eq_sum_piAntidiag (univ:Finset (Fin n)) (fun i : Fin n=> (C (t i)*X i:Mp n)) d]
  simp only [coeff_sum,symbol_term]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_piAntidiag,deg];rfl
lemma mono_polar (y e:Exp n) (hdeg:deg e=deg y) :
    mult e*dif (rays (lab y)) (fun t=>tm t e) 0 =
      if e=y then ((deg y).factorial:ℝ) else 0 := by
  let L:=MvPolynomial.lcoeff ℝ e
  have eq (t:Source n):L ((symbol t)^deg y)=mult e*tm t e:=by exact (symbol_coeff e _ _).trans (if_pos hdeg)
  let m:ℝ→+ℝ:=(AddMonoidHom.mulLeft (mult e))
  change m (dif _ _ 0)=_
  rw [←dif_lin m]
  change dif _ (fun t=>mult e*tm t e) 0=_
  rw [←funext eq]
  change dif _ (fun t=>L.toAddMonoidHom ((symbol t)^deg y)) 0=_
  rw [dif_lin,show (fun t:Source n=>(symbol t)^deg y)=(fun t=>(fun a:Mp n=>a^deg y) (symbol t)) from rfl,
    dif_domain symbol (rays (lab y)) (fun a:Mp n=>a^deg y) 0,map_zero]
  have hn:deg y=((rays (lab y)).map symbol).length:=by simp [rays,lab_len]
  rw [polar_power _ _ hn.le,if_pos hn]
  have pr:((rays (lab y)).map symbol).prod=∏i,(X i:Mp n)^y i :=by
    simpa only [rays,List.map_map,Function.comp_def,symbol_axis] using lab_prod y (fun i=>X (R:=ℝ) i)
  rw [pr];change (((deg y).factorial:Mp n)*_).coeff e=_
  rw [show ((deg y).factorial:Mp n)=C ((deg y).factorial:ℝ) by simp,coeff_C_mul,coeff_prod_X_pow,
    ind_univ,show Finsupp.equivFunOnFinite.symm (⇑y)=y from Finsupp.equivFunOnFinite.symm_apply_apply y];split_ifs <;> simp

abbrev PSR:=PowerSeries ℝ
abbrev Cx:=PowerSeries.C (R:=ℝ)
abbrev Xx:PSR:=PowerSeries.X
lemma mono_full (e:Exp n) (a:ℝ):monomial e a=C a*∏i,(X i:Mp n)^e i :=by
  rw [prod_X_pow,ind_univ,show Finsupp.equivFunOnFinite.symm (⇑e)=e from
    Finsupp.equivFunOnFinite.symm_apply_apply e,C_mul_monomial,mul_one]
def ray (t:Source n) : Mp n→ₐ[ℝ]PSR := MvPolynomial.aeval (fun i=>Cx (t i)*Xx)
lemma ray_mono (t:Source n) (e:Exp n) (a:ℝ) :
    ray t (monomial e a)=Cx (a*tm t e)*Xx^(deg e) := by
  rw [mono_full];simp only [ray,map_mul,map_prod,map_pow,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
    mul_pow,Finset.prod_mul_distrib,tm,deg]
  rw [←Finset.prod_pow_eq_pow_sum];simp [map_prod,map_pow,mul_assoc]
lemma fac_mult (y:Exp n):fac y*mult y=(deg y).factorial := by
  unfold fac mult deg;exact_mod_cast Nat.multinomial_spec univ (fun i=>y i)
lemma mono_extract (y e:Exp n) (h:deg e=deg y):
    dif (rays (lab y)) (fun t=>tm t e) 0=if e=y then fac y else 0 := by
  have hM:=mono_polar y e h
  have hp:mult e≠0:=by unfold mult;exact_mod_cast (Nat.multinomial_pos univ (fun i=>e i)).ne'
  split_ifs with he
  · subst e;rw [if_pos rfl,←fac_mult,mul_comm (fac y)] at hM;exact mul_left_cancel₀ hp hM
  · rw [if_neg he] at hM;exact (mul_eq_zero.mp hM).resolve_left hp
lemma dif_c {A:Type*} [Add A] (v:List A) (a:ℝ) (f:A→ℝ) (t:A):
    dif v (fun s=>a*f s) t=a*dif v f t:=dif_lin (AddMonoidHom.mulLeft a) v f t
lemma dif_z {A:Type*} [Add A] (v:List A) (t:A):dif v (fun _=>0: A→ℝ) t=0:=by
  induction v with | nil=>rfl | cons i w ih=>simpa [dif] using ih
theorem ray_extraction (e:Exp n) (a:Mp n) :
    dif (rays (lab e)) (fun t=>PowerSeries.coeff (deg e) (ray t a)) 0 =
    fac e*a.coeff e := by
  induction a using MvPolynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add,MvPolynomial.coeff_add,mul_add]
    have h (l:List (Source n)) (u v:Source n→ℝ)(t:Source n):
        dif l (fun s=>u s+v s) t=dif l u t+dif l v t:=by
      induction l generalizing u v with
      | nil=>rfl
      | cons i l ih=>simp only [dif,show (fun y=>u (y+i)+v (y+i)-(u y+v y))=
            (fun y=>(u (y+i)-u y)+(v (y+i)-v y)) from funext fun y=>by ring,ih]
    rw [h,ha,hb]
  | monomial k r=>
    simp only [ray_mono,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,coeff_monomial]
    by_cases hz:deg e=deg k
    · simp only [if_pos hz,mul_one];rw [dif_c,mono_extract e k hz.symm]
      by_cases he:e=k
      · subst k;simp [mul_comm]
      · simp [he,Ne.symm he]
    · have hne:e≠k:=fun h=>hz (congrArg deg h)
      simp only [if_neg hz,if_neg hne,mul_zero,dif_z]

open M2OrderedTransfer (spin_factor group)
open M2RankTwoCharacter (cut pw atW)
open M2RankTwoNonextremal (theoretical universal)
def paramG (p:Fin n→Spinor) : Matrix (Fin 2) (Fin 2) (Mp n):=
  group (fun i=>spin_factor (C (p i).1,C (p i).2) (4*X i))
def paramW (p:Fin n→Spinor) : Mp n := 2-(paramG p).trace
def charP (p:Fin n→Spinor) (d:ℕ):Mp n:=Polynomial.aeval (paramW p) (cut d)
lemma ray_matrix (p:Fin n→Spinor) (t:Source n):
    (ray t).toRingHom.mapMatrix (paramG p)=
      M2OrderedTransfer.group2 (M2OrderedTransfer.pspin p) (M2OrderedTransfer.ptime t) := by
  unfold paramG M2OrderedTransfer.group2 M2OrderedTransfer.transfer
  rw [M2OrderedTransfer.group_map]
  congr 1;funext i;rw [M2OrderedTransfer.atom_spin]
  apply Matrix.ext;intro a b;fin_cases a <;> fin_cases b <;>
    simp [Matrix.map_apply,spin_factor,M2OrderedTransfer.ptime,M2OrderedTransfer.pspin,ray,map_ofNat] <;> ring <;> simp
lemma ray_W (p:Fin n→Spinor) (t:Source n):ray t (paramW p)=4*W p t := by
  unfold paramW;rw [map_sub,AddMonoidHom.map_trace]
  change _-((ray t).toRingHom.mapMatrix _).trace=_
  rw [ray_matrix,W,←mul_assoc,show (4:PSR)*M2OrderedTransfer.Cx (1/4:ℝ)=1 from
    by rw [←map_ofNat Cx 4,←map_mul];norm_num,one_mul,map_ofNat]
lemma class_ray (p:Fin n→Spinor) (t:Source n) (d:ℕ) :
    PowerSeries.coeff d (M2OrderedTransfer.actual p t) = PowerSeries.coeff d (ray t (charP p d)) := by
  rw [M2OrderedTransfer.actual_all_sites,M2OrderedTransfer.plug_finite,charP,
    M2RankTwoCharacterMatch.cut_sum,map_sum,map_sum,map_sum]
  apply sum_congr rfl;intro m _
  simp only [theoretical,PowerSeries.coeff_mk,M2RankTwoCharacterMatch.pc,M2RankTwoCharacterMatch.px,
    map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,AlgHom.commutes,ray_W]
  have hm:Cx (M2RankTwoCharacter.beta m)*(4:PSR)^m=Cx (universal m) := by
    rw [←map_ofNat Cx 4,←map_pow,←map_mul];congr 1;unfold M2RankTwoCharacter.beta;field_simp
  change _=PowerSeries.coeff d (Cx _*(4*W p t)^m)
  rw [mul_pow (4:PSR) (W p t) m,←mul_assoc,hm,PowerSeries.coeff_C_mul]
/-- Genuine microscopic expectation for arbitrary ordered sites and arbitrary local
positive or zero integer powers, extracted from a *finite* SL₂ character polynomial. -/
theorem microscopic_coefficient (p:Fin n→Spinor) (e:Exp n):
    obs p (lab e)=fac e*(charP p (deg e)).coeff e := by
  rw [labeled_extraction,lab_len];simp_rw [class_ray];exact ray_extraction e _

open M2RankTwoCharacter (P DP z dl dr lvec rvec drz evalI polarD jetPolar)
open MesonShiftTrace.Letter
open M2RankTwoCharacterMatch (pc px scale)
def rDir (p:Spinor) : DP:=p.1^2 • dr e-(p.1*p.2) • dr h-p.2^2 • dr f
def rVel (p:Spinor) (i:Fin 4) : P:=rDir p (z i)
section LeftJets

variable {R:Type*} [CommRing R] [Algebra ℝ R]
def lStep (g:P→ₐ[ℝ]R) (p:Spinor) : P→ₐ[ℝ]R[X] :=
  MvPolynomial.aeval (fun i=>pc (g (z i))+pc (g (rVel p i))*px)
lemma lStep_z (g:P→ₐ[ℝ]R) (p:Spinor) (i:Fin 4) : lStep g p (z i)=pc (g (z i))+pc (g (rVel p i))*px :=
  MvPolynomial.aeval_X _ _
lemma left_velocity (g:P→ₐ[ℝ]R) (p:Spinor) (i:Fin 4) : lStep g p (rVel p i)=pc (g (rVel p i)) := by
  fin_cases i <;>
    simp only [rVel,rDir,Derivation.smul_apply,Derivation.sub_apply,drz,rvec,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons,map_sub,map_smul,map_neg,map_zero,zero_smul,smul_zero,lStep_z] <;>
    simp [lStep_z,rVel,rDir,rvec,Algebra.smul_def,pc,px,IsScalarTower.algebraMap_eq ℝ R R[X]] <;> ring
lemma left_zero (g:P→ₐ[ℝ]R) (p:Spinor) (a:P) : (lStep g p a).coeff 0=g a := by
  induction a using MvPolynomial.induction_on with
  | C x=>simp [lStep,IsScalarTower.algebraMap_eq ℝ R R[X],Polynomial.algebraMap_eq]
  | add x y hx hy=>simp [hx,hy]
  | mul_X x i hx=>rw [map_mul,Polynomial.mul_coeff_zero,hx,lStep_z,map_mul];simp [pc,px]
lemma left_transport (g:P→ₐ[ℝ]R) (p:Spinor) (a:P): (lStep g p a).derivative=lStep g p (rDir p a) := by
  induction a using MvPolynomial.induction_on with
  | C x=>simp [lStep,IsScalarTower.algebraMap_eq ℝ R R[X],Polynomial.algebraMap_eq,MvPolynomial.derivation_C]
  | add x y hx hy=>simp [hx,hy]
  | mul_X x i hx=>
    have hz:(lStep g p (z i)).derivative=lStep g p (rDir p (z i)) := by
      rw [←show rVel p i=rDir p (z i) from rfl,left_velocity,lStep_z]
      simp [pc,px]
    rw [map_mul,Polynomial.derivative_mul,hx,hz,Derivation.leibniz]
    simp only [smul_eq_mul,map_add,map_mul];ring
lemma left_jet (g:P→ₐ[ℝ]R) (p:Spinor) (n:ℕ) (a:P) :
    (n.factorial:R)*(lStep g p a).coeff n=g (((rDir p).toLinearMap^n) a) := by
  induction n generalizing a with
  | zero=>simp [left_zero]
  | succ n ih=>
    have h:=ih (rDir p a)
    rw [←left_transport,Polynomial.coeff_derivative] at h
    rw [Nat.factorial_succ,pow_succ,Module.End.mul_apply]
    push_cast at *;linear_combination h

end LeftJets
def lookup {R:Type*} (M:Matrix (Fin 2) (Fin 2) R) : Fin 4→R := ![M 0 0,M 0 1,M 1 0,M 1 1]
def groupPull (p:Fin n→Spinor):P→ₐ[ℝ]Mp n:=MvPolynomial.aeval (lookup (paramG p))
lemma group_z (p:Fin n→Spinor)(i:Fin 4):groupPull p (z i)=lookup (paramG p) i:=MvPolynomial.aeval_X _ _
lemma group_atW (p:Fin n→Spinor) (a:ℝ[X]):
    groupPull p (atW a)=Polynomial.aeval (paramW p) a :=by
  have h:groupPull p pw=paramW p:=by simp [pw,paramW,group_z,lookup,map_ofNat,Matrix.trace,Matrix.diag,Fin.sum_univ_two]
  induction a using Polynomial.induction_on' with
  | add a b ha hb=>simp [ha,hb]
  | monomial k r=>simp only [atW,Polynomial.aeval_monomial,map_mul,map_pow,AlgHom.commutes,h]
lemma group_first (p:Fin (n+1)→Spinor):
    (MvPolynomial.finSuccEquiv ℝ n).toRingEquiv.toRingHom.mapMatrix (paramG p)=
      (1+spin_factor (pc (C (p 0).1:Mp n),pc (C (p 0).2:Mp n)) (4*px))*
        ((paramG (fun i=>p i.succ)).map pc) :=by
  let F:Mp (n+1)→+*(Mp n)[X]:=(finSuccEquiv ℝ n).toRingEquiv.toRingHom
  have fC (r:ℝ):F (C r)=pc (C r):=(finSuccEquiv ℝ n).commutes r
  have f0:F (X (0:Fin (n+1)))=px:=finSuccEquiv_X_zero
  have fS (i:Fin n):F (X i.succ)=pc (X i):=finSuccEquiv_X_succ
  have spinR {A B:Type} [CommRing A] [CommRing B] (g:A→+*B) (q:M2OrderedTransfer.V2 A) (t:A):
      g.mapMatrix (spin_factor q t)=spin_factor (g q.1,g q.2) (g t):=by
    apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> simp [spin_factor]
  change F.mapMatrix (group (fun i=>spin_factor (C (p i).1,C (p i).2) (4*X i)))=_
  rw [group,map_mul,map_add,map_one,spinR F (C (p 0).1,C (p 0).2) (4*X 0),fC,fC,map_mul,map_ofNat,f0]
  congr 1
  change F.mapMatrix (group _)=pc.mapMatrix (paramG (fun i=>p i.succ))
  rw [M2OrderedTransfer.group_map,paramG,M2OrderedTransfer.group_map]
  congr 1;funext i;rw [spinR F _ _,spinR pc _ _,fC,fC,map_mul,map_mul,map_ofNat,map_ofNat,fS]
lemma peel (p:Fin (n+1)→Spinor):
    (finSuccEquiv ℝ n).toAlgHom.comp (groupPull p)=lStep (groupPull (fun i=>p i.succ)) (scale (p 0)):=by
  apply MvPolynomial.algHom_ext;intro i
  change finSuccEquiv ℝ n (groupPull p (z i))=lStep _ _ (z i)
  rw [group_z,lStep_z]
  have fm:=group_first p
  have fm' (i j:Fin 2):finSuccEquiv ℝ n ((paramG p) i j)=
      ((1+spin_factor (pc (C (p 0).1:Mp n),pc (C (p 0).2:Mp n)) (4*px))*
      ((paramG (fun i=>p i.succ)).map pc)) i j := congrArg (fun M=>M i j) fm
  fin_cases i <;> simp [lookup,fm',rVel,rDir,rvec,scale,group_z,Matrix.mul_apply,
    Fin.sum_univ_two,Matrix.map_apply,spin_factor,Algebra.smul_def,pc,px,map_ofNat,
    IsScalarTower.algebraMap_eq ℝ (Mp n) (Mp n)[X],MvPolynomial.algebraMap_eq] <;> ring

def rJet (ps:List Spinor) : Module.End ℝ P:=(ps.reverse.map (fun p=>(rDir p).toLinearMap)).prod
lemma zero_group (p:Fin 0→Spinor) (a:P):groupPull p a=C (evalI a) := by
  have eq:groupPull p=(Algebra.ofId ℝ (Mp 0)).comp evalI := by
    apply MvPolynomial.algHom_ext;intro i
    change groupPull p (z i)=C (evalI (z i));rw [group_z]
    fin_cases i <;> simp [paramG,group,lookup,evalI,z]
  rw [eq];rfl
lemma coeff_pull (p:Fin n→Spinor) (e:Exp n) (a:P) :
    fac e*(groupPull p a).coeff e=evalI (rJet ((lab e).map (fun i=>scale (p i))) a) := by
  induction n generalizing a with
  | zero =>
    have he:e=0:=Subsingleton.elim _ _
    rw [zero_group,he];simp [fac,lab,rJet,MvPolynomial.coeff_C]
  | succ n ih=>
    let k:=e 0
    let u:=e.tail
    let v:=fun i:Fin n=>p i.succ
    let b:=((rDir (scale (p 0))).toLinearMap^k) a
    have pe:(finSuccEquiv ℝ n (groupPull p a)).coeff k=(lStep (groupPull v) (scale (p 0)) a).coeff k:=
      congrArg (fun f:P→ₐ[ℝ](Mp n)[X]=>(f a).coeff k) (peel p)
    have h1:=left_jet (groupPull v) (scale (p 0)) k a
    rw [←pe,show (k.factorial:Mp n)=C (k.factorial:ℝ) by simp] at h1
    have hc:=congrArg (fun f:Mp n=>f.coeff u) h1
    change (C (k.factorial:ℝ)*(finSuccEquiv ℝ n (groupPull p a)).coeff k).coeff u=(groupPull v b).coeff u at hc
    rw [coeff_C_mul,finSuccEquiv_coeff_coeff,show u.cons k=e from Finsupp.cons_tail e] at hc
    have ff:fac e=(k.factorial:ℝ)*fac u:=by simp [fac,k,u,Fin.prod_univ_succ,Finsupp.tail_apply]
    rw [ff,mul_comm (k.factorial:ℝ),mul_assoc,hc,ih v u b]
    simp only [rJet,lab,List.map_append,List.map_replicate,List.map_map,List.reverse_append,
      List.reverse_replicate,List.prod_append,List.prod_replicate,Module.End.mul_apply]
    rfl
lemma LR_at (p:Spinor) (a:P):evalI (polarD p a)=evalI (rDir p a):=by
  simp only [polarD,MesonPolarization.form,rDir,LinearMap.smul_apply,LinearMap.sub_apply,
    Derivation.smul_apply,Derivation.sub_apply,map_sub,map_smul]
  simp only [Derivation.coeFn_coe,M2RankTwoCharacter.equal_at_identity]
lemma LR (p q:Spinor):(Commute (polarD p) (rDir q).toLinearMap):=by
  change Commute (p.1^2 • (dl e).toLinearMap-(p.1*p.2) • (dl h).toLinearMap-p.2^2 • (dl f).toLinearMap)
    (q.1^2 • (dr e).toLinearMap-(q.1*q.2) • (dr h).toLinearMap-q.2^2 • (dr f).toLinearMap)
  have H (i:MesonShiftTrace.Letter):Commute (dl i).toLinearMap
      (q.1^2 • (dr e).toLinearMap-(q.1*q.2) • (dr h).toLinearMap-q.2^2 • (dr f).toLinearMap) :=
    (((M2RankTwoCharacter.invariant_commute i e).smul_right _).sub_right
      ((M2RankTwoCharacter.invariant_commute i h).smul_right _)).sub_right
      ((M2RankTwoCharacter.invariant_commute i f).smul_right _)
  exact (((H e).smul_left _).sub_left ((H h).smul_left _)).sub_left ((H f).smul_left _)
lemma jets_LR (ps:List Spinor) (q:Spinor):Commute (jetPolar ps) (rDir q).toLinearMap:=by
  induction ps with
  | nil=>exact Commute.one_left _
  | cons p ps ih=>exact (LR p q).mul_left ih
lemma reverse_left (ps:List Spinor) (a:P):evalI (jetPolar ps a)=evalI (rJet ps a):=by
  induction ps generalizing a with
  | nil=>rfl
  | cons p ps ih=>
    change evalI (polarD p (jetPolar ps a))=evalI (rJet (p::ps) a)
    rw [LR_at]
    have ch:rDir p (jetPolar ps a)=jetPolar ps (rDir p a):=LinearMap.congr_fun (jets_LR ps p).eq.symm a
    rw [ch,ih];simp [rJet,List.reverse_cons,Module.End.mul_apply]
lemma scaling (ps:List Spinor) : jetPolar (ps.map scale)=(4^ps.length:ℝ) • jetPolar ps:=by
  induction ps with
  | nil=>simp [jetPolar]
  | cons p ps ih=>
    change polarD (scale p)*jetPolar (ps.map scale)=4^(ps.length+1) • (polarD p*jetPolar ps)
    have hs:polarD (scale p)=(4:ℝ) • polarD p:=by exact M2RankTwoCharacterMatch.scale_dir p
    rw [hs,ih,smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ];rw [mul_comm]
/-- All finite-rank two-M2 relative protected observables with any finite number of
ordered sites and arbitrary multiplicities equal the independently defined cyclic
trace. Four per T is the physical-to-algebra generator normalization. -/
theorem all_ordered_correlators (p:Fin n→Spinor) (e:Exp n):
    obs p (lab e)/4^(deg e)=MesonExtremalOPE.tr 0 (MesonPolarization.ordered 0 ((lab e).map p)):=by
  rw [microscopic_coefficient]
  have hc:charP p (deg e)=groupPull p (atW (cut (deg e))):=(group_atW p _).symm
  rw [hc,coeff_pull,←reverse_left,show (List.map (fun i=>scale (p i)) (lab e))=((lab e).map p).map scale
       by simp [List.map_map,Function.comp_def],scaling,LinearMap.smul_apply,map_smul,smul_eq_mul,List.length_map,lab_len]
  rw [←M2RankTwoCharacter.all_word_canonical _ _ (by simp [lab_len])]
  field_simp
#print axioms all_ordered_correlators
#print axioms microscopic_coefficient
end
end AdS4CFT3.M2OrderedChannels
