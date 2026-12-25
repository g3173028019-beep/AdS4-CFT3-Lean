import AdS4CFT3.M2RankThreeStress
import AdS4CFT3.M2FlavorRotation
/-! # Independently normalized finite-three-brane (2,3,3) protected Ward coupling -/
namespace AdS4CFT3.M2RankThreeCoupling
noncomputable section
open M2MatrixWard M2CubicPrimitive M2FiniteCenter M2GaugeKMS M2FlavorRotation Finset MesonPolarization
open Real MeasureTheory
open scoped BigOperators
variable {N:ℕ}
def dg (x:Op N) (c:Color N):Op N:=if c.1=c.2 then x else 0
def td (A:Color N→Op N):Op N:=∑i,A (i,i)
def rem (z:Config N) (p:Spinor) (c:Color N):Op N:=rmat z p c.1 c.2
def lost (z:Config N) (p:Spinor):Op N:=scale N • cm (left z) p
lemma project (z:Config N) (p:Spinor):rem z p=M z p-dg (lost z p):=by
  funext c;by_cases hc:c.1=c.2 <;>simp [rem,rmat,remF,dg,lost,factor,field,M,hc]
lemma left_sub (A B C:Color N→Op N):bil (A-B) C=bil A C-bil B C:=by simp [bil,sub_mul,sum_sub_distrib]
lemma right_sub (A B C:Color N→Op N):bil A (B-C)=bil A B-bil A C:=by simp [bil,mul_sub,sum_sub_distrib]
lemma left_diag (A:Color N→Op N) (x:Op N):bil (dg x) A=x*td A:=by
  simp [bil,dg,td,Fintype.sum_prod_type,ite_mul,Finset.mul_sum]
lemma right_diag (A:Color N→Op N) (x:Op N):bil A (dg x)=td A*x:=by
  simp [bil,dg,td,Fintype.sum_prod_type,mul_ite,Finset.sum_mul]
lemma td_diag (x:Op N):td (dg x)=(N:ℕ) • x:=by simp [td,dg]
lemma subtract_trace (A B:Color N→Op N) (x y:Op N):
    bil A B-bil (A-dg x) (B-dg y)=td A*y+x*td B-(N:ℕ) • (x*y):=by
  rw [left_sub,right_sub,right_sub,left_diag,right_diag,right_diag,td_diag,smul_mul_assoc];abel
lemma center_cube [NeZero N] (z:Config N) (p q:Spinor) (d:ℕ):Commute (cm (left z) p) (trR z q d):=by
  have h(k:ℕ) (i j:Fin N):Commute (cm (left z) p) ((rmat z q^k) i j):=by
    induction k generalizing i j with
    | zero=>rw [pow_zero,Matrix.one_apply];split_ifs;exact Commute.one_right _;exact Commute.zero_right _
    | succ k ih=>rw [pow_succ,Matrix.mul_apply];apply Commute.sum_right;intro c _
                 exact (ih _ _).mul_right (center_relative_commute z p (field q (c,j)))
  apply Commute.sum_right;intro i _;exact h _ _ _
lemma trace_cm [NeZero N] (z:Config N) (p:Spinor):td (M z p)=sqrt (N:ℝ) • cm (left z) p:=by
  have hn:0<(N:ℝ):=by exact_mod_cast NeZero.pos N
  rw [trace_mask,smul_smul,scale,mul_inv_cancel₀ (sqrt_pos.2 hn).ne',one_smul];rfl
lemma diff_comm [NeZero N] (z:Config N) (p q r:Spinor) (d:ℕ):
    Commute (bil (M z p) (M z q)-bil (rem z p) (rem z q)) (trR z r d):=by
  rw [project,project,subtract_trace,trace_cm,trace_cm,lost,lost]
  have hp:=center_cube z p r d;have hq:=center_cube z q r d
  exact (((hp.smul_left _).mul_left (hq.smul_left _)).add_left
    ((hp.smul_left _).mul_left (hq.smul_left _))).sub_left (((hp.smul_left _).mul_left (hq.smul_left _)).smul_left _)
def Hrel (z:Config N):Op N:=cross (rem z e0) (rem z e1)
lemma Cartan_difference [NeZero N] (z:Config N) (q:Spinor) (d:ℕ):
    Commute (cartan z-Hrel z) (trR z q d):=by
  rw [full_cross,Hrel]
  have he:cross (M z e0) (M z e1)-cross (rem z e0) (rem z e1)=(-1/4:ℝ) •
    ((bil (M z e0) (M z e1)-bil (rem z e0) (rem z e1))+(bil (M z e1) (M z e0)-bil (rem z e1) (rem z e0))):=by unfold cross;module
  rw [he];exact ((diff_comm z e0 e1 q d).add_left (diff_comm z e1 e0 q d)).smul_left _
lemma Hrotate [NeZero N] (z:Config N):Linked (Hrel z) (-Hrel z):=by
  apply link_cross
  · intro c;simpa only [rem,rot_ud] using lrem z e0 c.1 c.2
  · intro c;have ht:=lrem z e1 c.1 c.2
    rw [rot_du,rneg] at ht;exact ht
lemma Hmem [NeZero N] (z:Config N):Hrel z∈LA z:=by
  have b(p q:Spinor):bil (rem z p) (rem z q)∈LA z:=by
    apply (LA z).sum_mem;intro c _;exact (LA z).mul_mem (rel_entry z p c.1 c.2).1 (rel_entry z q c.2 c.1).1
  exact (LA z).smul_mem ((LA z).add_mem (b _ _) (b _ _)) _
theorem current_ordered [NeZero N] (z:Config N):
    vacuum (Hrel z*trR z e0 3*trR z e1 3)=(3/2:ℝ)*ev z (pairedBC (primitive N) (primitive N)):=by
  rw [←gram_trace];apply ward_value _ _ (Hrotate _) (Hmem _)
  have h:br (cartan z) (trR z e0 3)=(3:ℝ) • trR z e0 3:=by rw [←cubic_up];exact (cubic_highest z).1
  have he:br (Hrel z) (trR z e0 3)=br (cartan z) (trR z e0 3):=by
    have hh:opCom (trR z e0 3) (cartan z-Hrel z)=0:=sub_eq_zero.mpr (Cartan_difference z e0 3).eq
    rw [map_sub] at hh;exact (sub_eq_zero.mp hh).symm
  exact he.trans h
lemma sc_down (z:Config N) (c:Color N):br (cartan z) (M z e1 c)= -M z e1 c:=by
  have ht (a b d f:Op N):br (a+b-d) f=br a f+br b f-br d f:=by simp only [br_eq,add_mul,sub_mul,mul_add,mul_sub];abel
  rw [cartan,ht,current_field,current_field,current_field,add_fields]
  norm_num [skew,e1] <;>abel
def grade (C:Op N) (s:ℝ) (A:Op N):Prop:=br C A=s • A
lemma gsum (C:Op N) (s:ℝ) {ι:Type*} (I:Finset ι) (a:ι→Op N) (h:∀i∈I,grade C s (a i)):
    grade C s (∑i∈I,a i):=by unfold grade at *;rw [map_sum,Finset.smul_sum];exact sum_congr rfl h
lemma gmul {C A B:Op N} {s t:ℝ} (h:grade C s A) (j:grade C t B):grade C (s+t) (A*B):=by
  unfold grade at *;rw [br_mul,h,j,smul_mul_assoc,mul_smul_comm,add_smul]
lemma grem [NeZero N] (z:Config N) (p:Spinor) (u:ℝ) (h:∀c,grade (cartan z) u (M z p c)) (i j:Fin N):
    grade (cartan z) u (rmat z p i j):=by
  have ht:grade (cartan z) u (mat z p).trace:=gsum _ _ _ _ (fun k _=>h (k,k))
  unfold rmat;rw [relative_mask];unfold grade
  change br (cartan z) (M z p (i,j)-(if i=j then ((N:ℝ)⁻¹) • (mat z p).trace else 0))=u • (M z p (i,j)-(if i=j then ((N:ℝ)⁻¹) • (mat z p).trace else 0))
  rw [map_sub,h,smul_sub];congr 1
  by_cases he:i=j
  · rw [if_pos he,map_smul,ht];exact smul_comm ((N:ℝ)⁻¹) u (mat z p).trace
  · rw [if_neg he,map_zero,smul_zero]
lemma gtr [NeZero N] (z:Config N) (p:Spinor) (u:ℝ) (h:∀c,grade (cartan z) u (M z p c)) (d:ℕ):
    grade (cartan z) ((d:ℝ)*u) (trR z p d):=by
  have hh(k:ℕ) (i j:Fin N):grade (cartan z) ((k:ℝ)*u) ((rmat z p^k) i j):=by
    induction k generalizing i j with
    | zero=>rw [pow_zero,Matrix.one_apply];split_ifs <;>simp [grade,br_eq]
    | succ k ih=>rw [pow_succ,Matrix.mul_apply,Nat.cast_succ,add_mul,one_mul];apply gsum;intro b _
                 exact gmul (ih _ _) (grem z p u h _ _)
  exact gsum _ _ _ _ (fun i _=>hh d i i)
lemma posG [NeZero N] (z:Config N) (d:ℕ):grade (cartan z) (d:ℝ) (trR z e0 d):=by
  simpa only [mul_one] using gtr z e0 1 (fun c=>by rw [grade,one_smul];exact cart_up z c) d
lemma negG [NeZero N] (z:Config N) (d:ℕ):grade (cartan z) (-(d:ℝ)) (trR z e1 d):=by
  simpa only [mul_neg,mul_one] using gtr z e1 (-1) (fun c=>by rw [grade,show (-1:ℝ) • M z e1 c= -M z e1 c from neg_one_smul ℝ (M z e1 c)];exact sc_down z c) d
lemma btest (z:Config N) (p q:Spinor):Test z 1 (bil (M z p) (M z q)):=by
  apply M2GaugeKMS.tsum;intro c _
  have ht:=tmul (raw_entry z p c.1 c.2) (raw_entry z q c.2 c.1)
  rw [wt_mul,wt_diag] at ht;norm_num at ht;exact ht
lemma ctest (z:Config N):Test z 1 (cartan z):=by
  rw [full_cross];exact tsmul (tadd (btest z e0 e1) (btest z e1 e0)) _
lemma null_grade {z:Config N} {Y:Op N} {u:ℝ} (hu:u≠0) (hY:Y∈LA z) (hy:grade (cartan z) u Y):vacuum Y=0:=by
  have h:=congrArg vacuum hy
  change vacuum ((br (cartan z)) Y)=vacuum (u • Y) at h
  rw [br_eq,map_sub,(ctest z).2 Y hY,one_mul,sub_self,map_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hu
lemma pure [NeZero N] (z:Config N) (p:Spinor) {w:ℝ} (hn:w≠0) (h:grade (cartan z) w (trR z p 2)):
    vacuum (trR z p 2*trR z e0 3*trR z e1 3)=0:=by
  have ht:=gmul (gmul h (posG z 3)) (negG z 3)
  rw [show w+(3:ℕ)+ -(3:ℕ) = w by push_cast;ring] at ht
  exact null_grade hn ((LA z).mul_mem ((LA z).mul_mem (cubmem z p 2) (cubmem z e0 3)) (cubmem z e1 3)) ht
lemma tr2 (z:Config N) (p:Spinor):trR z p 2=bil (rem z p) (rem z p):=by
  simp only [trR,pow_two,Matrix.trace,Matrix.diag,Matrix.mul_apply,bil,rem,Fintype.sum_prod_type];rfl
lemma rem_sum [NeZero N] (z:Config N):rem z (1,1)=rem z e0+rem z e1:=by
  have hm:mat z (1,1)=mat z e0+mat z e1:=by apply Matrix.ext;intro i j;exact add_fields z (i,j)
  funext c;unfold rem rmat;rw [relative_mask,Pi.add_apply,relative_mask,relative_mask]
  change M z (1,1) c-(if c.1=c.2 then _ • (mat z (1,1)).trace else 0)=
    (M z e0 c-(if c.1=c.2 then _ • (mat z e0).trace else 0))+
    (M z e1 c-(if c.1=c.2 then _ • (mat z e1).trace else 0))
  rw [add_fields,hm,Matrix.trace_add];split_ifs <;>simp [smul_add,e0,e1] <;>abel
lemma polarized [NeZero N] (z:Config N):trR z (1,1) 2=trR z e0 2+trR z e1 2-(4:ℝ) • Hrel z:=by
  simp_rw [tr2];rw [rem_sum];simp only [Hrel,cross,bil,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib];module
theorem fixed_233 [NeZero N] (z:Config N):
    vacuum (trR z (1,1) 2*trR z e0 3*trR z e1 3)= -6*ev z (pairedBC (primitive N) (primitive N)):=by
  rw [polarized];simp only [sub_mul,add_mul,smul_mul_assoc,map_sub,map_add,map_smul,smul_eq_mul]
  rw [pure z e0 (by norm_num:(2:ℝ)≠0) (posG z 2),pure z e1 (by norm_num:(-2:ℝ)≠0) (negG z 2),current_ordered];ring
def observed233 (n:ℕ):ℝ:=(∫x:Config n,QuantumGas.minor 1 x*
    vacuum (trR (coord x) (1,1) 2*trR (coord x) e0 3*trR (coord x) e1 3))/den n
theorem all_rank_233 (n:ℕ) [NeZero n]:observed233 n= -6*paired (primitive n) (primitive n):=by
  unfold observed233;simp_rw [fixed_233]
  have hx(x:Config n):QuantumGas.minor 1 x*(-6*ev (coord x) (pairedBC (primitive n) (primitive n)))=
       -6*(QuantumGas.minor 1 x*ev (coord x) (pairedBC (primitive n) (primitive n))):=by ring
  simp_rw [hx,integral_const_mul];change (-6*(∫x:Config n,QuantumGas.minor 1 x*ev (coord x) (pairedBC (primitive n) (primitive n))))/den n= -6*((∫x:Config n,QuantumGas.minor 1 x*ev (coord x) (pairedBC (primitive n) (primitive n)))/den n);ring
theorem exact_three:observed233 3= -6*((111-35*π)/(π-3)):=by rw [all_rank_233,M2RankThreeIntegral.exact_cubic_pairing]
theorem normalized_233:observed233 3^2/(paired (rel 3 2) (rel 3 2)*paired (primitive 3) (primitive 3)^2)=
    18*(π-3)/(10*π-31):=by
  rw [all_rank_233]
  have hp:paired (primitive 3) (primitive 3)≠0:=(integrated_positive (exists_from_three 0)).ne'
  rw [M2RankThreeStress.relative_quadratic]
  have h:π-3≠0:=by linarith [pi_gt_three]
  have h':10*π-31≠0:=by linarith [pi_gt_d2]
  field_simp [h,h',hp];ring
#print axioms current_ordered
#print axioms all_rank_233
#print axioms normalized_233
end
end AdS4CFT3.M2RankThreeCoupling

