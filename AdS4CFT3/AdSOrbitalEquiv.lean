import AdS4CFT3.AdSOrbitalLie
/-! The actual ambient linear Lorentzian Killing fields are isomorphic
as a real Lie algebra to the symplectic algebra of external spinors. -/
noncomputable section
namespace AdS4CFT3.AdSOrbitalEquiv
open Geometry GravitinoClifford AdSSpinConnection AdSSymplectic AdSKillingCurrent
open AdSSpinInfinitesimal AdSOrbitalLie SpinCommutator Matrix

private theorem addl (x y z : Ambient) : B (x+y) z=B x z+B y z := by simp [B,Pi.add_apply];ring
private theorem addr (x y z : Ambient) : B x (y+z)=B x y+B x z := by rw [B_symmetric x,addl,B_symmetric y x,B_symmetric z x]
private theorem scl (t : ℝ) (x y : Ambient) : B (t • x) y=t*B x y := by simpa only [one_smul,mul_one] using B_smul t 1 x y
private theorem scr (t : ℝ) (x y : Ambient) : B x (t • y)=t*B x y := by rw [B_symmetric,scl,B_symmetric y x]

def lorentz : Submodule ℝ AdSOrbitalLie.Map where
  carrier := {A | Skew A}
  zero_mem' := by intro x y;change B 0 y+B x 0=0;simp [B]
  add_mem' := by
    intro A C hA hC x y
    change B (A x+C x) y+B x (A y+C y)=0
    rw [addl,addr];linarith only [hA x y,hC x y]
  smul_mem' := by
    intro t A hA x y
    change B (t • A x) y+B x (t • A y)=0
    rw [scl,scr,←mul_add,hA x y,mul_zero]

def forward : symplectic→ₗ[ℝ]lorentz where
  toFun M:=⟨generator M.val,infinitesimal_isometry M.val⟩
  map_add' M N := by
    apply Subtype.ext;apply LinearMap.ext;intro x;funext i
    change sign5 i*(((R (slash x) (M.val+N.val))*realMat (G i)).trace/4)=
      (sign5 i:ℝ)*(((R (slash x) M.val)*realMat (G i)).trace/4)+(sign5 i:ℝ)*(((R (slash x) N.val)*realMat (G i)).trace/4)
    rw [map_add,Matrix.add_mul,Matrix.trace_add];ring
  map_smul' t M := by apply Subtype.ext;apply LinearMap.ext;intro x;exact generator_smul t M.val x

def equiv : symplectic≃ₗ[ℝ]lorentz :=
  LinearEquiv.ofBijective forward ⟨fun A B he=>by
    apply Subtype.ext
    exact (spin_inverse A.val A.property).symm.trans ((congrArg spin (congrArg Subtype.val he)).trans (spin_inverse B.val B.property)),
    fun X=>⟨⟨spin X.val,spin_preserves X.val X.property⟩,Subtype.ext (vector_inverse X.val X.property)⟩⟩

theorem inverse_eq (X : lorentz) : (equiv.symm X).val=spin X.val := by
  have e:=congrArg Subtype.val (equiv.apply_symm_apply X)
  exact (spin_inverse (equiv.symm X).val (equiv.symm X).property).symm.trans (congrArg spin e)

theorem bracket_closed (X Y : lorentz) : br X.val Y.val∈lorentz := by
  rw [←vector_inverse X.val X.property,←vector_inverse Y.val Y.property,
    ←brackets _ _ (spin_preserves _ X.property) (spin_preserves _ Y.property)]
  exact infinitesimal_isometry _

theorem intertwines (X Y : lorentz) :
    (equiv.symm ⟨br X.val Y.val,bracket_closed X Y⟩).val=br (equiv.symm X).val (equiv.symm Y).val := by
  rw [inverse_eq,inverse_eq,inverse_eq]
  have hX:=spin_preserves _ X.property;have hY:=spin_preserves _ Y.property
  calc spin (br X.val Y.val)=spin (generator (br (spin X.val) (spin Y.val))) := by
         rw [brackets _ _ hX hY,vector_inverse X.val X.property,vector_inverse Y.val Y.property]
       _=_ := spin_inverse _ (closed_bracket _ _ hX hY)
end AdS4CFT3.AdSOrbitalEquiv
#print axioms AdS4CFT3.AdSOrbitalEquiv.intertwines
