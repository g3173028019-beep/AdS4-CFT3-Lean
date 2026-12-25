import AdS4CFT3.SphereKillingCurrent
import AdS4CFT3.TrialityTable
import Mathlib.Tactic.NoncommRing

/-! Lie-algebra spin lift from an actual Euclidean skew endomorphism.
The commutator of the lift with Clifford multiplication is Clifford
multiplication by the given endomorphism on vectors. -/
noncomputable section
namespace AdS4CFT3.BivectorLift
open HopfClifford SphereSpinConnection TrialityTable SphereKillingCurrent FockSpinMetric

def unit (i : Axis) : Vec := Pi.single i 1
theorem dot_unit (x : Vec) (i : Axis) : dot x (unit i)=x i := by simp [dot,unit,Pi.single_apply,mul_ite]
theorem slash_unit (i : Axis) : slash (unit i)=gamma i := by
  unfold slash;rw [Finset.sum_eq_single i]
  · simp [unit]
  · intro j _ hj;simp [unit,Pi.single_apply,hj]
  · simp

def cell (p : Plane) (i j : Axis) : ℤ :=
  (if i=a p ∧ j=b p then 1 else 0)-(if i=b p ∧ j=a p then 1 else 0)

private theorem cell_diag : ∀ p i, cell p i i=0 := by decide
private theorem cell_plus : ∀ p q,cell p (a q) (b q)=(if p=q then 1 else 0) := by decide
private theorem cell_minus : ∀ p q,cell p (b q) (a q)=(if p=q then -1 else 0) := by decide

theorem reconstruct (M : Axis→Axis→ℝ) (hs : ∀ i j,M i j= -M j i) (i j : Axis) :
    (∑ p,M (a p) (b p)*(cell p i j:ℝ))=M i j := by
  by_cases hij : i=j
  · subst j;have h:=hs i i;simp only [cell_diag,Int.cast_zero,mul_zero,Finset.sum_const_zero];linarith
  · rcases all_pairs i j hij with ⟨p,rfl,rfl⟩|⟨p,rfl,rfl⟩
    · simp [cell_plus,mul_ite]
    · rw [hs (b p) (a p)];simp [cell_minus,mul_ite]

def generator (p : Plane) : Vec →ₗ[ℝ] Vec where
  toFun x := x (a p) • unit (b p) - x (b p) • unit (a p)
  map_add' x y := by simp only [Pi.add_apply,add_smul];abel
  map_smul' t x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sub,smul_smul]

theorem generator_cell (p : Plane) (i j : Axis) : generator p (unit i) j=(cell p i j:ℝ) := by
  simp only [generator,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    unit,Pi.single_apply,cell,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero]
  split_ifs <;> norm_num <;> grind

theorem unit_expansion (x : Vec) : (∑ i,x i • unit i)=x := by
  funext j;simp [unit,Pi.single_apply,Finset.sum_apply,mul_ite,smul_ite]

theorem decompose (A : Vec→ₗ[ℝ]Vec)
    (hA : ∀ x y,dot (A x) y+dot x (A y)=0) :
    (∑ p,A (unit (a p)) (b p) • generator p)=A := by
  have hsk (i j : Axis) : A (unit i) j= -(A (unit j) i) := by
    have hz:=hA (unit i) (unit j)
    rw [dot_unit,show dot (unit i) (A (unit j))=dot (A (unit j)) (unit i) by simp [dot,mul_comm],dot_unit] at hz;linarith
  have basis (i : Axis) : (∑ p,A (unit (a p)) (b p) • generator p) (unit i)=A (unit i) := by
    funext j
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,generator_cell]
    exact reconstruct (fun k l=>A (unit k) l) hsk i j
  apply LinearMap.ext;intro x;rw [←unit_expansion x];simp only [map_sum,map_smul,basis]

def biv (p : Plane) : EndSpin := gamma (a p)*gamma (b p)
def lift (A : Vec→ₗ[ℝ] Vec) : EndSpin := ∑ p, (-(A (unit (a p)) (b p):ℂ)/2) • biv p

def liftMap : (Vec→ₗ[ℝ]Vec)→ₗ[ℝ]EndSpin where
  toFun := lift
  map_add' A B := by
    simp only [lift,LinearMap.add_apply,Pi.add_apply,Complex.ofReal_add,neg_add,add_div,
      add_smul,Finset.sum_add_distrib]
  map_smul' t A := by
    apply LinearMap.ext;intro w;funext s
    simp only [lift,LinearMap.sum_apply,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,Finset.sum_apply,Complex.ofReal_mul,Complex.real_smul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro p _;ring

private theorem triple (p : Plane) (i : Axis) :
    biv p*gamma i-gamma i*biv p=
    (if b p=i then (2:ℂ) else 0) • gamma (a p) -
    (if a p=i then (2:ℂ) else 0) • gamma (b p) := by
  have rel (x y : Axis) : gamma x*gamma y+gamma y*gamma x=(if x=y then (2:ℂ) else 0) • (1:EndSpin) :=
    clifford_relations x y
  calc _ = gamma (a p)*(gamma (b p)*gamma i+gamma i*gamma (b p)) -
           (gamma (a p)*gamma i+gamma i*gamma (a p))*gamma (b p) := by unfold biv;noncomm_ring
       _ = _ := by rw [rel,rel,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

private theorem slash_sub (x y : Vec) : slash (x-y)=slash x-slash y := by
  apply LinearMap.ext;intro v;funext t
  simp only [slash,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.smul_apply,Finset.sum_apply,
    Pi.smul_apply,Pi.sub_apply,Complex.ofReal_sub,smul_eq_mul,sub_mul,Finset.sum_sub_distrib]

private theorem scale_sub (r : ℂ) (S T : EndSpin) : r • (S-T)=r • S-r • T := by
  apply LinearMap.ext;intro w;funext s
  simp only [LinearMap.smul_apply,LinearMap.sub_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_sub]

theorem covers_plane (p : Plane) (x : Vec) :
    biv p*slash x-slash x*biv p=(-2:ℂ) • slash (generator p x) := by
  change _=(-2:ℂ) • slash (x (a p) • unit (b p)-x (b p) • unit (a p))
  rw [slash_sub,slash_smul,slash_smul,slash_unit,slash_unit]
  unfold slash
  rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  simp only [mul_smul_comm,smul_mul_assoc,←scale_sub,triple]
  simp only [scale_sub,Finset.sum_sub_distrib,smul_smul]
  try simp only [mul_ite,mul_zero,ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  try simp only [scale_sub,smul_smul]
  apply LinearMap.ext;intro v;funext t
  simp only [LinearMap.smul_apply,LinearMap.sub_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul];ring

private theorem slash_sum {ι : Type*} (s : Finset ι) (x : ι→Vec) : slash (∑ i∈s,x i)=∑ i∈s,slash (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [slash]
  | insert i s hi h => simp [hi,h,slash_add]

/-- This verifies the sign and the one-half in the particular geometric
lift, for all eight Clifford generators simultaneously. -/
theorem covers (A : Vec→ₗ[ℝ]Vec) (hA : ∀ x y,dot (A x) y+dot x (A y)=0) (x : Vec) :
    lift A*slash x-slash x*lift A=slash (A x) := by
  have e:=LinearMap.congr_fun (decompose A hA) x
  rw [←e,LinearMap.sum_apply,slash_sum]
  unfold lift
  rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro p _
  rw [smul_mul_assoc,mul_smul_comm,←scale_sub,covers_plane,smul_smul,LinearMap.smul_apply,slash_smul]
  congr 1;ring

theorem current_plane (u v : Spinor) (p : Plane) :
    field u v (unit (a p)) (b p)=h u (biv p v) := by
  have hn : dot (unit (a p)) (unit (b p))=0 := by
    rw [dot_unit];simp [unit,Pi.single_apply,(plane_ne p).symm]
  have hh:=geometric_current u v (unit (a p)) (unit (b p)) hn
  rw [dot_unit] at hh;change raw u v (unit (a p)) (b p)=h u ((gamma (a p)*gamma (b p)) v)
  simpa only [intrinsic,slash_unit] using hh

theorem covers_current (u v : Spinor) (x : Vec) :
    lift (field u v)*slash x-slash x*lift (field u v)=slash (field u v x) :=
  covers (field u v) (field_is_Killing u v) x

end AdS4CFT3.BivectorLift
#print axioms AdS4CFT3.BivectorLift.covers_current
