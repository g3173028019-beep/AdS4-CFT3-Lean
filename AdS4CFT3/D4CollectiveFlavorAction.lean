import AdS4CFT3.D4CollectiveBoundarySymbols
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Change of flavor frame for a one-Goldstino descendant

For a polynomial vector field the marked index transforms by the
flavor matrix while the polynomial argument transforms by its inverse.
Using the same transformation on both indices would not preserve the
flavor Ward constraint. We verify the multivariate chain rule and the
full Jacobian conjugation, not just the action of the center. We also
record the transformation of the two-form primitive: it is this
formula that can be compared to the moving bivector on the brane. -/
noncomputable section
set_option maxHeartbeats 700000
namespace AdS4CFT3.D4CollectiveFlavorAction
open MvPolynomial Matrix
open D4CollectiveSymmetricCore (F P H)
open D4CollectiveDoubleKoszul (x divergence)
open D4CollectiveBoundarySymbols (Symbols entry wedge)
abbrev M := Matrix F F ℂ

def lift (g : M) : Matrix F F P := (C (σ:=F) (R:=ℂ)).mapMatrix g
def mix (g : M) (v : F→P) : F→P := (lift g).mulVec v
def linear (g : M) := mix g x
def sub (g : M) : P →ₐ[ℂ] P := aeval (linear g)

@[simp] theorem lift_entry (g : M) (i j : F) : lift g i j=C (g i j) := rfl

theorem mix_eq (g : M) (v : F→P) (i : F) : mix g v i=∑ j,C (g i j)*v j := rfl

theorem mix_comp (g h : M) (v : F→P) : mix g (mix h v)=mix (g*h) v := by
  simp only [mix,Matrix.mulVec_mulVec,lift,map_mul]

theorem mix_one (v : F→P) : mix 1 v=v := by rw [mix,lift,map_one,Matrix.one_mulVec]

@[simp] theorem sub_C (g : M) (a : ℂ) : sub g (C a)=C a := by simp [sub]
@[simp] theorem sub_X (g : M) (j : F) : sub g (x j)=linear g j := aeval_X _ _

theorem sub_mix (h g : M) (v : F→P) (i : F) :
    sub h (mix g v i)=mix g (fun j=>sub h (v j)) i := by simp [mix_eq]

theorem sub_linear (h g : M) (i : F) : sub h (linear g i)=linear (g*h) i := by
  change sub h (mix g x i)=mix (g*h) x i
  rw [sub_mix]; simp only [sub_X]
  exact congrFun (mix_comp g h x) i

theorem sub_comp (g h : M) (p : P) : sub g (sub h p)=sub (h*g) p := by
  change sub g (aeval (linear h) p)=_
  rw [comp_aeval_apply]
  change aeval (fun j=>sub g (linear h j)) p=_
  simp only [sub_linear]; rfl

theorem sub_one (p : P) : sub 1 p=p := by
  rw [sub,linear,mix_one]; exact aeval_X_left_apply p

theorem homogeneous {d : ℕ} {p : P} (hp : p.IsHomogeneous d) (g : M) :
    (sub g p).IsHomogeneous d := by
  simpa only [sub,one_mul] using hp.aeval (linear g) (n:=1) (fun i=>
    IsHomogeneous.sum _ _ _ (fun j _=>isHomogeneous_C_mul_X (g i j) j))

theorem derivative_linear (h : M) (i j : F) :
    pderiv i (linear h j)=C (h j i) := by
  simp [linear,mix_eq,x,pderiv_C_mul,pderiv_X,Pi.single_apply,mul_ite,eq_comm]

/-- Chain rule valid even for singular substitutions. -/
theorem chain (h : M) (i : F) (p : P) :
    pderiv i (sub h p)=∑ j,sub h (pderiv j p)*C (h j i) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq,add_mul,Finset.sum_add_distrib]
  | mul_X p k ih =>
    have e : sub h (X k)=linear h k := aeval_X _ _
    have delta (j : F) : sub h (pderiv j (X k))=(if k=j then 1 else 0) := by
      by_cases z:k=j <;> simp [pderiv_X,Pi.single_apply,z]
    simp only [map_mul,pderiv_mul,map_add,e,ih,derivative_linear,delta,add_mul,
      Finset.sum_add_distrib,Finset.sum_mul]
    apply congrArg₂ (fun (a b:P)=>a+b)
    · apply Finset.sum_congr rfl; intro j _; ring
    · simp [mul_ite,ite_mul]


def field (g h : M) (v : F→P) := mix g (fun i=>sub h (v i))
def jac (v : F→P) : Matrix F F P := fun i j=>pderiv j (v i)

theorem jac_mix (g : M) (v : F→P) : jac (mix g v)=lift g*jac v := by
  ext i j
  simp [jac,mix_eq,Matrix.mul_apply,pderiv_C_mul]

theorem jac_pull (h : M) (v : F→P) :
    jac (fun j=>sub h (v j))=(jac v).map (sub h)*lift h := by
  apply Matrix.ext; intro i j; exact chain h j (v i)

theorem jac_conjugate (g h : M) (v : F→P) :
    jac (field g h v)=lift g*(jac v).map (sub h)*lift h := by
  rw [field,jac_mix,jac_pull,Matrix.mul_assoc]

theorem transformed_divergence {g h : M} (inverse : h*g=1) (v : F→P) :
    divergence (field g h v)=sub h (divergence v) := by
  change Matrix.trace (jac (field g h v))=_
  rw [jac_conjugate,Matrix.trace_mul_cycle]
  have inv' : lift h*lift g=1 := by rw [lift,lift,← map_mul,inverse,map_one]
  rw [inv',one_mul]
  simp [Matrix.trace,jac,divergence,Matrix.diag]

theorem field_comp (g h j k : M) (v : F→P) :
    field g h (field j k v)=field (g*j) (k*h) v := by
  have c : (fun i=>sub h (field j k v i))=mix j (fun i=>sub (k*h) (v i)) := by
    funext i; simp only [field,sub_mix,sub_comp]
  rw [field,c,mix_comp]; rfl

theorem field_id (v : F→P) : field 1 1 v=v := by
  simp [field,sub_one,mix_one]

theorem stable {d : ℕ} (g h : M) (v : F→H d) (i : F) :
    (field g h (fun j=>(v j).1) i).IsHomogeneous d := by
  rw [field,mix_eq]
  apply (H d).sum_mem; intro j _
  rw [← MvPolynomial.smul_eq_C_mul]
  exact (H d).smul_mem (g i j) (homogeneous (v j).2 h)

def act {d : ℕ} (g h : M) (e : h*g=1) (v : Symbols d) : Symbols d :=
  ⟨(fun i=>⟨_,stable g h v.1 i⟩), by
    apply LinearMap.mem_ker.mpr; apply Subtype.ext
    change divergence (field g h (entry v))=0
    rw [transformed_divergence e,D4CollectiveBoundarySymbols.divergence_zero,map_zero]⟩

@[simp] theorem act_entry {d : ℕ} (g h : M) (e : h*g=1) (v : Symbols d) :
    entry (act g h e v)=field g h (entry v) := rfl

theorem distinguish {d : ℕ} {a b : Symbols d} (h : entry a=entry b) : a=b := by
  apply Subtype.ext; funext i; apply Subtype.ext; exact congrFun h i

theorem act_id {d : ℕ} (v : Symbols d) : act 1 1 (one_mul _) v=v :=
  distinguish (d:=d) (a:=act 1 1 (one_mul _) v) (b:=v) (field_id (entry v))

theorem equivariance_comp {d : ℕ} {g h j k : M} (e : h*g=1) (f : k*j=1)
    (v : Symbols d) :
    act g h e (act j k f v)=act (g*j) (k*h) (by
      calc k*h*(g*j)=k*(h*g)*j := by noncomm_ring
           _ = 1 := by rw [e,mul_one,f]) v :=
  by apply distinguish; simp only [act_entry,field_comp]

end AdS4CFT3.D4CollectiveFlavorAction
#print axioms AdS4CFT3.D4CollectiveFlavorAction.jac_conjugate
#print axioms AdS4CFT3.D4CollectiveFlavorAction.equivariance_comp
