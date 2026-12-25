import AdS4CFT3.D4VacuumHiggsCoordinates
import AdS4CFT3.D4VacuumHiggsGaugeMetric

/-! # Non-Abelian covariant kinetic energy in the actual Higgs limit

Take the bifundamental connection C±W/v and a vacuum vI plus
seven Hermitian fluctuations in unitary gauge. The exact finite-v
derivative is its leading part plus v⁻¹{W,Z}. At leading order the
gauge-covariant kinetic norm becomes the sum of seven adjoint
covariant-derivative squares plus 4‖W‖²; in particular the mixed
longitudinal term cancels by trace, not by assuming commuting
matrices or by omitting the Goldstone derivative by hand. -/
noncomputable section
namespace AdS4CFT3.D4VacuumHiggsCovariantKinetic
open Matrix Complex Filter Topology
open ABJM (ColorMatrix hilbertSchmidtSq)
open D4VacuumMatterVariation (Field)
open D4VacuumCSTransgression (I3 One)
open D4VacuumEnhancedCommutators (axis comm)
open D4VacuumSevenYangMills (Direction)
open D4VacuumHiggsGaugeMetric (Skew hs len)
abbrev RealFields (n:ℕ):=Direction→ColorMatrix n
def adj {n : ℕ} (C X dX:ColorMatrix n) :=dX+comm C X
def antiComm {n : ℕ} (A B:ColorMatrix n) :=A*B+B*A
def covariant {n : ℕ} (L R : One n) (Y : Field n) (dY : I3→Field n) (m:I3) (a:Fin 4) :=
  dY m a+L m*Y a-Y a*R m
def leading {n : ℕ} (C W : One n) (Z : Field n) (dZ : I3→Field n) (m:I3) (a:Fin 4) :=
  adj (C m) (Z a) (dZ m a)+(2:ℝ) • (W m*axis n a)

theorem exact_D {n : ℕ} {v:ℝ} (v0:v≠0) (C W : One n) (Z : Field n) (dZ : I3→Field n)
    (m:I3) (a:Fin 4) :
    covariant (C+v⁻¹ • W) (C-v⁻¹ • W) (v • axis n+Z) dZ m a=
      leading C W Z dZ m a+v⁻¹ • antiComm (W m) (Z a) := by
  by_cases e:a=0 <;>
    simp only [covariant,leading,adj,antiComm,D4VacuumEnhancedCommutators.comm,Pi.add_apply,
      Pi.sub_apply,Pi.smul_apply,axis,e,ite_true,ite_false,mul_add,add_mul,mul_sub,sub_mul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ v0,mul_inv_cancel₀ v0,one_smul,
      mul_one,one_mul,mul_zero,zero_mul,smul_zero,smul_add] <;> module

theorem adj_herm {n : ℕ} {C X dX:ColorMatrix n} (c:star C= -C) (x:star X=X) (d:star dX=dX) :
    star (adj C X dX)=adj C X dX := by
  simp [adj,D4VacuumEnhancedCommutators.comm,c,x,d];abel

theorem herm_skew_perp {n : ℕ} {A B:ColorMatrix n} (a:star A=A) (b:star B= -B) :
    hs A B=0 := by
  have h:=D4VacuumHiggsGaugeMetric.symm A B
  simp only [hs,a,b,neg_mul,Matrix.trace_neg,Complex.neg_re,Matrix.trace_mul_comm B A] at h
  unfold hs;rw [a];linarith

theorem hs_sum {n : ℕ} (A B:ColorMatrix n) :
    hilbertSchmidtSq (A+B)=hilbertSchmidtSq A+2*hs A B+hilbertSchmidtSq B := by
  have l (D:ColorMatrix n):hs (A+B) D=hs A D+hs B D:=by
    rw [D4VacuumHiggsGaugeMetric.symm _ D,D4VacuumHiggsGaugeMetric.hs_add,
      D4VacuumHiggsGaugeMetric.symm D A,D4VacuumHiggsGaugeMetric.symm D B]
  rw [← D4VacuumHiggsGaugeMetric.self,D4VacuumHiggsGaugeMetric.hs_add,l,l,
    D4VacuumHiggsGaugeMetric.self,D4VacuumHiggsGaugeMetric.self,D4VacuumHiggsGaugeMetric.symm B A];ring

theorem herm_imag_norm {n : ℕ} {A B:ColorMatrix n} (a:star A=A) (b:star B=B) :
    hilbertSchmidtSq (A+I • B)=hilbertSchmidtSq A+hilbertSchmidtSq B := by
  have s:star (I • B)= -(I • B):=by simp [star_smul,b]
  rw [hs_sum,herm_skew_perp a s,D4VacuumHiggsQuadratures.hs_scale];simp

theorem adj_complex {n : ℕ} (C A B dA dB:ColorMatrix n) :
    adj C (A+I • B) (dA+I • dB)=adj C A dA+I • adj C B dB := by
  simp only [adj,D4VacuumEnhancedCommutators.comm,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_sub];abel

def make {n : ℕ} (X:RealFields n) : Field n :=D4VacuumHiggsCoordinates.combine X 0
def tensorNorm {n : ℕ} (J : I3→Field n) :=∑ m,∑ a,hilbertSchmidtSq (J m a)
def adjointKinetic {n : ℕ} (C:One n) (X:RealFields n) (dX:I3→RealFields n) :=
  ∑ m,∑ i,hilbertSchmidtSq (adj (C m) (X i) (dX m i))

theorem norm_leading {n : ℕ} (C W:One n) (X:RealFields n) (dX:I3→RealFields n)
    (c:Skew C) (w:Skew W) (x:∀ i,star (X i)=X i) (d:∀ m i,star (dX m i)=dX m i) :
    tensorNorm (leading C W (make X) (fun m=>make (dX m)))=
      adjointKinetic C X dX+4*len W := by
  have H (m:I3) (i:Direction) := adj_herm (c m) (x i) (d m i)
  have S (m:I3):star ((2:ℝ) • W m)= -((2:ℝ) • W m):=by simp [star_smul,w m]
  have z (m:I3):leading C W (make X) (fun m=>make (dX m)) m 0=
      adj (C m) (X none) (dX m none)+(2:ℝ) • W m:=by
    simp [leading,make,D4VacuumHiggsCoordinates.combine,axis]
  have s (m:I3) (a:Fin 3):leading C W (make X) (fun m=>make (dX m)) m a.succ=
      adj (C m) (X (some (a,false))) (dX m (some (a,false)))+
      I • adj (C m) (X (some (a,true))) (dX m (some (a,true))):=by
    simp [leading,make,D4VacuumHiggsCoordinates.combine,axis,adj_complex]
  simp only [tensorNorm,adjointKinetic,len,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro m _
  rw [D4VacuumEnhancedQuarticAction.four,z,hs_sum,herm_skew_perp (H m none) (S m)]
  simp only [s,herm_imag_norm (H m _) (H m _),Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  have sc:hilbertSchmidtSq ((2:ℝ) • W m)=4*hilbertSchmidtSq (W m):=by
    change hilbertSchmidtSq ((2:ℂ) • W m)=_;rw [D4VacuumHiggsQuadratures.hs_scale];norm_num [Complex.normSq_apply]
  rw [sc]
  have sw (a:Fin 3) : hilbertSchmidtSq (adj (C m) (X (some (a,false))) (dX m (some (a,false))))+
      hilbertSchmidtSq (adj (C m) (X (some (a,true))) (dX m (some (a,true))))=
      hilbertSchmidtSq (adj (C m) (X (some (a,true))) (dX m (some (a,true))))+
      hilbertSchmidtSq (adj (C m) (X (some (a,false))) (dX m (some (a,false)))):=add_comm _ _
  simp only [sw];ring

end AdS4CFT3.D4VacuumHiggsCovariantKinetic
#print axioms AdS4CFT3.D4VacuumHiggsCovariantKinetic.norm_leading
