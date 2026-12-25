import AdS4CFT3.AdSKillingCurrent
/-! The exterior infinitesimal symplectic action covers its actual
Lorentzian vector field, and no infinitesimal spin symmetry acting
trivially on vectors survives. Explicit Clifford projection/inversion
on the genuine four-real-component representation. -/
noncomputable section
namespace AdS4CFT3.AdSSpinInfinitesimal
open Geometry GravitinoClifford AdSSpinConnection AdSSymplectic AdSKillingCurrent Matrix
def comm (A B : RMat) := A*B-B*A
def L (A : RMat) : RMat→ₗ[ℝ]RMat where
  toFun := comm A
  map_add' u v := by simp only [comm,Matrix.mul_add,Matrix.add_mul];abel
  map_smul' r u := by simp only [comm,Matrix.mul_smul,Matrix.smul_mul,smul_sub,RingHom.id_apply]
def R (B : RMat) : RMat→ₗ[ℝ]RMat where
  toFun A := comm A B
  map_add' u v := by simp only [comm,Matrix.mul_add,Matrix.add_mul];abel
  map_smul' r u := by simp only [comm,Matrix.mul_smul,Matrix.smul_mul,smul_sub,RingHom.id_apply]

def proj : RMat→ₗ[ℝ]RMat where
  toFun V:=∑ i,((sign5 i:ℝ)*((V*realMat (G i)).trace/4)) • realMat (G i)
  map_add' u v := by simp only [Matrix.add_mul,Matrix.trace_add,add_div,mul_add,add_smul,Finset.sum_add_distrib]
  map_smul' t u := by simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]
                      apply Finset.sum_congr rfl;intro i _;congr 1;ring

def z (p : Fin 10) (j : Fin 5) : ZMat := bivZ p*G j-G j*bivZ p

private theorem projectorZ : ∀ p j r s, (4:ℤ)*z p j r s=
    ∑ i,sign5 i*(z p j*G i).trace*G i r s := by decide

private theorem inverseZ : ∀ p r s, (4:ℤ)*bivZ p r s=∑ i,sign5 i*(z p i*G i) r s := by decide

private theorem zReal (p : Fin 10) (j : Fin 5) : comm (biv p) (realMat (G j))=realMat (z p j) := by
  unfold comm biv z;rw [←matmap_mul,←matmap_mul];ext r s;simp [real_entries]

private theorem traceReal (A : ZMat) : (realMat A).trace=(A.trace:ℝ) := by
  simp [Matrix.trace,real_entries]

private theorem projected (p : Fin 10) (j : Fin 5) : proj (comm (biv p) (realMat (G j)))=comm (biv p) (realMat (G j)) := by
  rw [zReal];ext r s
  have he:=congrArg (fun k:ℤ=>(k:ℝ)) (projectorZ p j r s);push_cast at he
  simp only [proj,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    ←matmap_mul,traceReal,real_entries]
  calc _=(∑ i,(sign5 i:ℝ)*((z p j*G i).trace:ℝ)*(G i r s:ℝ))/4 := by
         rw [Finset.sum_div];apply Finset.sum_congr rfl;intro i _;ring
       _=_ := by linarith only [he]

private theorem projected_biv (p : Fin 10) (x : Ambient) : proj (comm (biv p) (slash x))=comm (biv p) (slash x) := by
  have he i : proj (L (biv p) (realMat (G i)))=L (biv p) (realMat (G i)) := projected p i
  change proj (L (biv p) (∑ i,x i • realMat (G i)))=L (biv p) (∑ i,x i • realMat (G i))
  simp only [map_sum,map_smul,he]

theorem covers (M : RMat) (hM : IsSymplecticLie M) (x : Ambient) :
    comm M (slash x)=slash (generator M x) := by
  change R (slash x) M=proj (R (slash x) M)
  have he p : proj (R (slash x) (biv p))=R (slash x) (biv p) := projected_biv p x
  rw [←symplectic_expansion M hM];simp only [map_sum,map_smul,he]

def recover : RMat→ₗ[ℝ]RMat where
  toFun M:=∑ i,(sign5 i:ℝ) • (comm M (realMat (G i))*realMat (G i))
  map_add' A B := by
    change (∑ i,(sign5 i:ℝ) • (R _ (A+B)*_))=_
    simp only [map_add,Matrix.add_mul,smul_add,Finset.sum_add_distrib];rfl
  map_smul' t A := by
    change (∑ i,(sign5 i:ℝ) • (R _ (t • A)*_))=_
    simp only [map_smul,Matrix.smul_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl;intro i _;rw [mul_comm (sign5 i:ℝ) t];rfl

private theorem recover_biv (p : Fin 10) : recover (biv p)=(4:ℝ) • biv p := by
  ext r s;have he:=congrArg (fun k:ℤ=>(k:ℝ)) (inverseZ p r s);push_cast at he
  simp only [recover,LinearMap.coe_mk,AddHom.coe_mk,zReal,←matmap_mul,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,real_entries]
  exact he.symm

theorem inverse_spin (M : RMat) (hM : IsSymplecticLie M) : recover M=(4:ℝ) • M := by
  rw [←symplectic_expansion M hM];simp only [map_sum,map_smul,recover_biv,Finset.smul_sum,smul_smul,
    mul_comm (coeff M _) 4]

private theorem slash_unit (i : Fin 5) : slash (Pi.single i 1)=realMat (G i) := by
  simp [slash,Pi.single_apply,ite_smul]

theorem faithful (M : RMat) (hM : IsSymplecticLie M) (hz : generator M=0) : M=0 := by
  have zero i : comm M (realMat (G i))=0 := by
    rw [←slash_unit,covers M hM,hz,LinearMap.zero_apply];simp [slash]
  have he:=inverse_spin M hM
  change (∑ i,(sign5 i:ℝ) • (comm M (realMat (G i))*realMat (G i)))=(4:ℝ) • M at he
  simp only [zero,Matrix.zero_mul,smul_zero,Finset.sum_const_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (by norm_num)

end AdS4CFT3.AdSSpinInfinitesimal
#print axioms AdS4CFT3.AdSSpinInfinitesimal.covers
#print axioms AdS4CFT3.AdSSpinInfinitesimal.faithful
