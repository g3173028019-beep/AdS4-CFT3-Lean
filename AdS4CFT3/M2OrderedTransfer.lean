import AdS4CFT3.M2RankTwoCharacterMatch
import AdS4CFT3.GaussianWickDeterminant
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Arbitrarily many ordered insertions: exact Volterra-to-transfer determinant
For an ordered covariance of semiseparable form, the two triangular chambers
differ by a rank-d matrix. A telescoping product gives a d×d determinant without
inverting any covariance, source, principal minor, or formal parameter. -/
namespace AdS4CFT3.M2OrderedTransfer
noncomputable section
open Matrix Finset
open scoped BigOperators Matrix
section Telescoping
variable {A:Type*} [Ring A]
def group : {n:ℕ}→(Fin n→A)→A
  | 0,_=>1
  | _+1,f=>(1+f 0)*group (fun i=>f i.succ)
def tail : {n:ℕ}→(Fin n→A)→Fin n→A
  | 0,_,i=>Fin.elim0 i
  | _+1,f,i=>Fin.cases (group (fun j=>f j.succ)) (tail (fun j=>f j.succ)) i
@[simp] lemma tail_zero {n:ℕ} (f:Fin (n+1)→A) : tail f 0=group (fun j=>f j.succ):=rfl
@[simp] lemma tail_succ {n:ℕ} (f:Fin (n+1)→A) (i:Fin n) :
    tail f i.succ=tail (fun j=>f j.succ) i:=rfl
lemma group_sum {n:ℕ} (f:Fin n→A) : group f=1+∑i,f i*tail f i := by
  induction n with
  | zero=>simp [group]
  | succ n ih=>
    rw [group,Fin.sum_univ_succ]
    simp only [tail_zero,tail_succ,add_mul,one_mul]
    have eq:=ih (fun j=>f j.succ)
    rw [add_comm (group _) _,eq] <;> abel
lemma tail_sum {n:ℕ} (f:Fin n→A) (i:Fin n) :
    tail f i=1+∑j,if i<j then f j*tail f j else 0 := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    refine Fin.cases ?_ (fun k=>?_) i
    · rw [Fin.sum_univ_succ]
      simp only [tail_zero,lt_irrefl,ite_false,Fin.succ_pos,ite_true,zero_add,tail_succ]
      exact group_sum _
    · rw [Fin.sum_univ_succ]
      simpa only [tail_succ,Fin.not_lt_zero,ite_false,zero_add,Fin.succ_lt_succ_iff] using
        ih (fun j=>f j.succ) k
end Telescoping
section Matrix
variable {R I:Type*} [CommRing R] [Fintype I] [DecidableEq I] {n:ℕ}
def atom (P:Matrix (Fin n) I R) (Q:Matrix I (Fin n) R) (j:Fin n) := vecMulVec (Qᵀ j) (P j)
def upper (M:Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  fun i j=>if i<j then M i j else 0
def sol (P:Matrix (Fin n) I R) (Q:Matrix I (Fin n) R) : Matrix (Fin n) I R :=
  fun i=>P i ᵥ* tail (atom P Q) i
def transfer (P:Matrix (Fin n) I R) (Q:Matrix I (Fin n) R) := group (atom P Q)
lemma Xsum (P:Matrix (Fin n) I R) (Q:Matrix I (Fin n) R) (i:Fin n) :
    sol P Q i=P i+∑j,if i<j then (P*Q) i j • sol P Q j else 0 := by
  change P i ᵥ* tail (atom P Q) i=_
  rw [tail_sum,vecMul_add,vecMul_one,vecMul_sum]
  congr 1;apply sum_congr rfl;intro j _
  split_ifs with h
  · simp only [atom,←vecMul_vecMul,vecMul_vecMulVec,smul_vecMul]
    rfl
  · simp
lemma triangular_system (P:Matrix (Fin n) I R) (Q:Matrix I (Fin n) R) :
    (1-upper (P*Q))*sol P Q=P := by
  rw [Matrix.sub_mul,Matrix.one_mul];apply sub_eq_iff_eq_add.mpr
  ext i b
  have h:=congrFun (Xsum P Q i) b
  simpa [Matrix.add_apply,Matrix.mul_apply,upper,Finset.sum_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,ite_mul,ite_apply] using h
lemma transfer_system (P:Matrix (Fin n) I R) (Q:Matrix I (Fin n) R) :
    Q*sol P Q=transfer P Q-1 := by
  rw [transfer,group_sum,add_sub_cancel_left]
  ext a b
  simp only [Matrix.mul_apply,Matrix.sum_apply,atom,vecMulVec_mul,vecMulVec_apply,
    Matrix.transpose_apply,sol]
lemma det_unitriangular (M:Matrix (Fin n) (Fin n) R) : (1-upper M).det=1 := by
  have hm:(1-upper M).IsUpperTriangular:=by
    intro i j hj;change j < i at hj;simp [upper,Matrix.one_apply,hj.ne',not_lt_of_gt hj]
  rw [Matrix.det_of_isUpperTriangular hm]
  simp [upper]
theorem ordered_determinant (P:Matrix (Fin n) I R) (Q:Matrix I (Fin n) R) (b:R) :
    (1-upper (P*Q)+b • (P*Q)).det=(1+b • (transfer P Q-1)).det := by
  have fact: (1-upper (P*Q))*(1+(b • sol P Q)*Q)=1-upper (P*Q)+b • (P*Q):=by
    rw [mul_add,mul_one,←Matrix.mul_assoc,Matrix.mul_smul,triangular_system,Matrix.smul_mul]
  rw [←fact,Matrix.det_mul,det_unitriangular,one_mul,Matrix.det_one_add_mul_comm,
    Matrix.mul_smul,transfer_system]
end Matrix

section Spin
variable {R:Type*} [CommRing R] {n:ℕ}
abbrev V2 (R:Type*) := R×R
def bracket (p q:V2 R):R:=p.1*q.2-p.2*q.1
def rows (p:Fin n→V2 R) : Matrix (Fin n) (Fin 2) R := fun i=>![-(p i).2,(p i).1]
def cols (p:Fin n→V2 R) (t:Fin n→R) : Matrix (Fin 2) (Fin n) R := fun a i=>t i* ![(p i).1,(p i).2] a
def kernel (p:Fin n→V2 R) (t:Fin n→R) (b:R) : Matrix (Fin n) (Fin n) R := fun i j=>
  if i<j then (1-b)*t j*bracket (p i) (p j) else (-b)*t j*bracket (p i) (p j)
def group2 (p:Fin n→V2 R) (t:Fin n→R) := transfer (rows p) (cols p t)
lemma coupling (p:Fin n→V2 R) (t:Fin n→R) (i j:Fin n) :
    (rows p*cols p t) i j=t j*bracket (p i) (p j) := by
  simp [Matrix.mul_apply,Fin.sum_univ_two,rows,cols,bracket];ring
def spin_factor (p:V2 R) (x:R) : Matrix (Fin 2) (Fin 2) R :=
  !![-x*p.1*p.2,x*p.1^2; -x*p.2^2,x*p.1*p.2]
lemma atom_spin (p:Fin n→V2 R) (t:Fin n→R) (i:Fin n) :
    atom (rows p) (cols p t) i=spin_factor (p i) (t i) := by
  ext a b;fin_cases a <;> fin_cases b <;>
    simp [atom,rows,cols,spin_factor,Matrix.vecMulVec_apply] <;> ring
lemma unit_factor (p:V2 R) (t:R) : (1+spin_factor p t).det=1 := by
  simp [spin_factor,Matrix.det_fin_two];ring
lemma group_det {F:Type*} [Fintype F] [DecidableEq F] (v:Fin n→Matrix F F R)
    (ok:∀i,(1+v i).det=1) : (group v).det=1 := by
  induction n with
  | zero=>simp [group]
  | succ n ih=>rw [group,Matrix.det_mul,ok 0,one_mul,ih _ (fun i=>ok i.succ)]
lemma group2_det (p:Fin n→V2 R) (t:Fin n→R) : (group2 p t).det=1 :=
  group_det _ (fun i=>by rw [atom_spin,unit_factor])
lemma chord (G:Matrix (Fin 2) (Fin 2) R) (b:R) (hg:G.det=1) :
    (1+b • (G-1)).det=1-b*(1-b)*(2-G.trace) := by
  simp [Matrix.det_fin_two,Matrix.trace,Matrix.diag,Fin.sum_univ_two] at *
  linear_combination b^2*hg
/-- Chamber asymmetry enters the determinant only through b(1-b), even with
arbitrarily many ordered sites. At b=(1-h)/2, this is (1-h²)/4. -/
theorem spinor_kernel_det (p:Fin n→V2 R) (t:Fin n→R) (b:R) :
    (1-kernel p t b).det=1-b*(1-b)*(2-(group2 p t).trace) := by
  have eq:1-kernel p t b=1-upper (rows p*cols p t)+b • (rows p*cols p t) := by
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,upper,coupling,kernel]
    split_ifs <;> ring
  rw [eq,ordered_determinant];exact chord _ _ (group2_det p t)
end Spin

open MesonPolarization (Spinor skew)
open M2RankTwoNonextremal (dual charge)
open GaussianWickQuadratic (gaussianSeries)
open GaussianWickDeterminant (pencil liftM)
abbrev PSR:=PowerSeries ℝ
abbrev Cx:=PowerSeries.C (R:=ℝ)
abbrev Xx:PSR:=PowerSeries.X
variable {n:ℕ}
abbrev Site (n:ℕ):=Fin n×Fin 3
def off (p:Fin n→Spinor) (h:ℝ) (i j:Fin n) :=
  if i<j then (1+h)*skew (p i) (p j) else (h-1)*skew (p i) (p j)
theorem off_flip (p:Fin n→Spinor) (h:ℝ) (i j:Fin n) : off p (-h) j i=off p h i j := by
  rcases lt_trichotomy i j with ht|rfl|ht
  · rw [off,if_neg (not_lt_of_gt ht),off,if_pos ht];unfold skew;ring
  · simp [off,skew,mul_comm]
  · rw [off,if_pos ht,off,if_neg (not_lt_of_gt ht)];unfold skew;ring
def cov (p:Fin n→Spinor) (h:ℝ) : Matrix (Site n) (Site n) ℝ := fun x y=>
  if y.2=dual x.2 then off p (charge x.2*h) x.1 y.1 else 0
def weight (t:Fin n→ℝ) : Matrix (Site n) (Site n) ℝ := fun x y=>
  if x.1=y.1 ∧ y.2=dual x.2 then t x.1 else 0
lemma sym_cov (p:Fin n→Spinor) (h:ℝ) : (cov p h).IsSymm := by
  apply Matrix.ext;rintro ⟨i,a⟩ ⟨j,b⟩
  change cov p h (j,b) (i,a)=cov p h (i,a) (j,b)
  fin_cases a <;> fin_cases b <;> norm_num [cov,dual,charge] <;>
  first | simpa using off_flip p h i j | simpa using off_flip p (-h) i j | simpa using off_flip p 0 i j
lemma sym_weight (t:Fin n→ℝ) : (weight t).IsSymm := by
  apply Matrix.ext;rintro ⟨i,a⟩ ⟨j,b⟩
  change weight t (j,b) (i,a)=weight t (i,a) (j,b)
  fin_cases a <;> fin_cases b <;> by_cases e:i=j <;> simp_all [weight,dual,eq_comm]
def bk (p:Fin n→Spinor) (t:Fin n→ℝ) (h:ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j=>2*off p h i j*t j
lemma wick_blocks (p:Fin n→Spinor) (t:Fin n→ℝ) (h:ℝ) :
    GaussianWickQuadratic.transfer (cov p h) (weight t)=
      Matrix.blockDiagonal (fun a=>bk p t (charge a*h)) := by
  apply Matrix.ext;rintro ⟨i,a⟩ ⟨j,b⟩
  simp only [GaussianWickQuadratic.transfer,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;> simp [cov,weight,bk,dual,charge,Fin.sum_univ_three,
    Matrix.blockDiagonal_apply',Finset.mul_sum,mul_ite,ite_mul,Finset.sum_ite_eq',and_comm] <;> ring
def pspin (p:Fin n→Spinor) (i:Fin n):V2 PSR:=(Cx (p i).1,Cx (p i).2)
def ptime (t:Fin n→ℝ) (i:Fin n):PSR:=Cx 4*(Xx*Cx (t i))
def W (p:Fin n→Spinor) (t:Fin n→ℝ) := Cx (1/4:ℝ)*(2-(group2 (pspin p) (ptime t)).trace)
lemma pbr (p:Fin n→Spinor) (i j:Fin n):
    bracket (pspin p i) (pspin p j)=Cx (skew (p i) (p j)) := by simp [pspin,bracket,skew]
lemma pencil_bk (p:Fin n→Spinor) (t:Fin n→ℝ) (h:ℝ):
    pencil (bk p t h)=1-kernel (pspin p) (ptime t) (Cx ((1-h)/2)) := by
  have fw:(1-Cx ((1-h)/2))*Cx 4=Cx (2*(1+h)) := by
    rw [←map_one Cx,←map_sub,←map_mul];congr 1;ring
  have bw:(-Cx ((1-h)/2))*Cx 4=Cx (2*(h-1)) := by rw [←map_neg,←map_mul];congr 1;ring
  apply Matrix.ext;intro i j
  simp only [pencil,GaussianWickDeterminant.liftM,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,kernel,pbr,ptime,bk,off]
  apply congrArg (fun z:PSR=>(1:Matrix (Fin n) (Fin n) PSR) i j-z)
  split_ifs
  · simp only [map_mul] at fw ⊢
    linear_combination -(Xx*Cx (t j)*Cx (skew (p i) (p j)))*fw
  · simp only [map_mul] at bw ⊢
    linear_combination -(Xx*Cx (t j)*Cx (skew (p i) (p j)))*bw
lemma determinant_bk (p:Fin n→Spinor) (t:Fin n→ℝ) (h:ℝ) :
    (pencil (bk p t h)).det=1-Cx (1-h^2)*W p t := by
  rw [pencil_bk,spinor_kernel_det,W]
  have eq:Cx ((1-h)/2)*(1-Cx ((1-h)/2))=Cx (1-h^2)*Cx (1/4:ℝ):=by
    rw [←map_one Cx,←map_sub,←map_mul,←map_mul];congr 1;ring
  rw [eq,mul_assoc]
lemma block_pencil {ι:Type*} [Fintype ι] [DecidableEq ι] (B:ι→Matrix (Fin n) (Fin n) ℝ) :
    pencil (Matrix.blockDiagonal B)=Matrix.blockDiagonal (fun i=>pencil (B i)) := by
  apply Matrix.ext;rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases h:a=b
  · subst b;simp [pencil,GaussianWickDeterminant.liftM,Matrix.blockDiagonal_apply',Matrix.one_apply]
  · simp [pencil,GaussianWickDeterminant.liftM,Matrix.blockDiagonal_apply',Matrix.one_apply,h]
def microF (p:Fin n→Spinor) (t:Fin n→ℝ) (h:ℝ) : PSR := gaussianSeries (cov p h) (weight t)
theorem all_site_square (p:Fin n→Spinor) (t:Fin n→ℝ) (h:ℝ) :
    microF p t h^2*(1-W p t)*(1-Cx (1-h^2)*W p t)^2=1 := by
  have hh:=GaussianWickDeterminant.gaussian_wick_determinant (cov p h) (weight t) (sym_cov p h) (sym_weight t)
  rw [wick_blocks,block_pencil,Matrix.det_blockDiagonal,Fin.prod_univ_three] at hh
  simp only [determinant_bk] at hh
  norm_num [charge] at hh
  simp only [microF,map_sub,map_one,map_pow]
  linear_combination hh

open PowerSeries
open M2RankTwoNonextremal (radial theoretical universal radial_square rad_const radial_averaged average_sum)
lemma group_map {A B:Type*} [Ring A] [Ring B] (F:A→+*B) (u:Fin n→A) :
    F (group u)=group (fun i=>F (u i)) := by
  induction n with
  | zero=>simp [group]
  | succ n ih=>rw [group,map_mul,map_add,map_one,ih,group]
lemma group_zero {A:Type*} [Ring A] (k:ℕ):group (fun _:Fin k=>(0:A))=1 := by
  induction k with | zero=>rfl | succ k ih=>simp [group,ih]
lemma W_const (p:Fin n→Spinor) (t:Fin n→ℝ):constantCoeff (W p t)=0 := by
  have G : (constantCoeff (R:=ℝ)).mapMatrix (group2 (pspin p) (ptime t))=(1:Matrix (Fin 2) (Fin 2) ℝ):=by
    unfold group2 transfer
    rw [group_map]
    convert group_zero (A:=Matrix (Fin 2) (Fin 2) ℝ) n using 2
    funext i
    rw [atom_spin];ext a b;fin_cases a <;> fin_cases b <;> simp [spin_factor,ptime,Xx]
  rw [W,map_mul,map_sub,AddMonoidHom.map_trace]
  change _ * (_ - ((constantCoeff.mapMatrix (group2 (pspin p) (ptime t))):Matrix (Fin 2) (Fin 2) ℝ).trace)=0
  rw [G];norm_num [map_ofNat]
def plug (p:Fin n→Spinor) (t:Fin n→ℝ) : PSR→ₐ[ℝ]PSR :=
  PowerSeries.substAlgHom (R:=ℝ) (HasSubst.of_constantCoeff_zero' (W_const p t))
lemma plug_x (p:Fin n→Spinor) (t:Fin n→ℝ) : plug p t Xx=W p t:=PowerSeries.substAlgHom_X _
lemma plug_c (p:Fin n→Spinor) (t:Fin n→ℝ) (x:ℝ) : plug p t (Cx x)=Cx x:=(plug p t).commutes x
lemma plug_zero (p:Fin n→Spinor) (t:Fin n→ℝ) (f:PSR):constantCoeff (plug p t f)=constantCoeff f:=by
  rw [plug,coe_substAlgHom,PowerSeries.constantCoeff_eq]
  simpa using PowerSeries.constantCoeff_subst_of_constantCoeff_zero (W_const p t) f
theorem fixed_all_sites (p:Fin n→Spinor) (t:Fin n→ℝ) (h:ℝ) :
    microF p t h=plug p t (radial (1-h^2)):=by
  have hM:=all_site_square p t h
  have hp:=congrArg (plug p t) (radial_square (1-h^2))
  simp only [map_mul,map_sub,map_pow,map_one,plug_x,plug_c] at hp
  have m0:constantCoeff (microF p t h)=1:=GaussianWickDeterminant.gaussian_unit _ _
  have q0:constantCoeff (plug p t (radial (1-h^2)))=1:=by rw [plug_zero,rad_const]
  have hn:(1-W p t)*(1-Cx (1-h^2)*W p t)^2≠0:=by
    intro hz;have hh:=congrArg constantCoeff hz;simp [W_const] at hh
  have hs:microF p t h^2=plug p t (radial (1-h^2))^2:=by
    apply mul_right_cancel₀ hn
    rw [←mul_assoc,hM,←mul_assoc];simp only [map_sub,map_one,map_pow];exact hp.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with eq|eq
  · exact eq
  · have hh:=congrArg constantCoeff eq;rw [m0,map_neg,q0] at hh;norm_num at hh
lemma plug_finite (p:Fin n→Spinor) (t:Fin n→ℝ) (a:PSR) (d:ℕ) :
    coeff d (plug p t a)=∑m∈range (d+1),coeff m a*coeff d (W p t^m) := by
  rw [plug,coe_substAlgHom,coeff_subst' (HasSubst.of_constantCoeff_zero' (W_const p t))]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro m hm;by_contra hn;have hd:d<m:=by simpa using hn
  have hx:Xx∣W p t:= PowerSeries.X_dvd_iff.mpr (W_const p t)
  have hz:=PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hx m) d hd
  exact hm (by simp [hz])
def actual (p:Fin n→Spinor) (t:Fin n→ℝ) : PSR :=
  PowerSeries.mk (fun d=>M2RankTwoWick.average (fun h=>coeff d (microF p t h)))
theorem actual_all_sites (p:Fin n→Spinor) (t:Fin n→ℝ) : actual p t=plug p t theoretical := by
  ext d;rw [actual,coeff_mk,plug_finite];simp only [theoretical,coeff_mk]
  have eq (h:ℝ):coeff d (microF p t h)=∑m∈range (d+1),
      coeff d (W p t^m)*coeff m (radial (M2RankTwoNonextremal.s h)):=by
    rw [fixed_all_sites,plug_finite]
    apply sum_congr rfl;intro m _;unfold M2RankTwoNonextremal.s;ring
  simp_rw [eq]
  rw [(average_sum _ _ _ (fun m _=>(radial_averaged m).1)).2]
  simp_rw [(radial_averaged _).2];apply sum_congr rfl;intro m _;ring
#print axioms all_site_square
#print axioms actual_all_sites
end
end AdS4CFT3.M2OrderedTransfer
