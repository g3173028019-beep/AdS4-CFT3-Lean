import AdS4CFT3.LensFermionDeterminant
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.LinearAlgebra.Eigenspace.Basic
/-! Exact KK pairing on an even graded external Dirac core. This is
the operator identity underlying the index-times-eta rule; paired
eigenvalues are not cancelled merely by an assumed symmetric list.
The external compact spectrum (or a finite cutoff) is kept distinct
from true noncompact AdS boundary conditions. -/
noncomputable section
namespace AdS4CFT3.ChiralProductDirac
open Module
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
structure Core (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  D:E→ₗ[ℂ]E
  grade:E→ₗ[ℂ]E
  herm : D.IsSymmetric
  gradeHerm : grade.IsSymmetric
  invol:∀v,grade (grade v)=v
  anti:∀v,D (grade v)= -(grade (D v))

variable (A:Core E)
def coupled (m:ℂ):E→ₗ[ℂ]E:=A.D+m • A.grade
def pair:E→ₗ[ℂ]E:=A.grade.comp A.D
def kerChiral (e:ℂ):Submodule ℂ E:=A.D.ker ⊓ Module.End.eigenspace A.grade e
def index:ℤ:=(Module.finrank ℂ (kerChiral A 1):ℤ)-Module.finrank ℂ (kerChiral A (-1))
@[simp] theorem coupled_apply (m:ℂ) (v:E):coupled A m v=A.D v+m • A.grade v:=rfl
@[simp] theorem pair_apply (v:E):pair A v=A.grade (A.D v):=rfl

theorem square (m:ℂ) (v:E):coupled A m (coupled A m v)=A.D (A.D v)+m^2 • v:=by
  simp only [coupled_apply,map_add,map_smul,A.anti,A.invol,smul_add,smul_smul];module
theorem anti (m:ℂ) (v:E):coupled A m (pair A v)= -(pair A (coupled A m v)):=by
  simp only [coupled_apply,pair_apply,map_add,map_smul,A.anti,A.invol,map_neg];module
theorem pair_sq (v:E):pair A (pair A v)= -(A.D (A.D v)):=by
  simp only [pair_apply,A.anti,map_neg,A.invol]
theorem square_on {m a:ℂ} {v:E} (h:v∈Module.End.eigenspace (coupled A m) a):
    A.D (A.D v)=(a^2-m^2) • v:=by
  have hv:=Module.End.mem_eigenspace_iff.mp h
  have e:=square A m v;rw [hv,map_smul,hv,smul_smul,←pow_two] at e
  rw [sub_smul];exact eq_sub_of_add_eq e.symm
theorem pair_on {m a:ℂ} {v:E} (h:v∈Module.End.eigenspace (coupled A m) a):
    pair A v∈Module.End.eigenspace (coupled A m) (-a):=by
  rw [Module.End.mem_eigenspace_iff,anti,Module.End.mem_eigenspace_iff.mp h,map_smul,neg_smul]
theorem pair_square_on {m a:ℂ} {v:E} (h:v∈Module.End.eigenspace (coupled A m) a):
    pair A (pair A v)=(m^2-a^2) • v:=by
  rw [pair_sq,square_on A h,←neg_smul,neg_sub]

/-- Explicit inverse for the chiral pairing off the protected line. -/
def pairEquiv (m a:ℂ) (h:a^2≠m^2):Module.End.eigenspace (coupled A m) a≃ₗ[ℂ]Module.End.eigenspace (coupled A m) (-a) where
  toFun v:=⟨pair A v,pair_on A v.property⟩
  invFun w:=⟨(m^2-a^2)⁻¹ • pair A w,(Module.End.eigenspace (coupled A m) a).smul_mem _ (by simpa using pair_on A w.property)⟩
  left_inv v:=by apply Subtype.ext;change (m^2-a^2)⁻¹ • pair A (pair A v)=v;rw [pair_square_on A v.property,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)),one_smul]
  right_inv w:=by apply Subtype.ext;change pair A ((m^2-a^2)⁻¹ • pair A w)=w;rw [map_smul,pair_square_on A w.property,neg_sq,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)),one_smul]
  map_add' v w:=by apply Subtype.ext;exact map_add _ _ _
  map_smul' c v:=by apply Subtype.ext;exact map_smul _ _ _
theorem kernel_sq {v:E} (h:A.D (A.D v)=0):A.D v=0:=by
  have e:=A.herm v (A.D v);rwa [h,inner_zero_right,inner_self_eq_zero] at e

/-- The exceptional eigenspaces are exactly chiral zero modes of the
external operator, not arbitrary low-energy states. -/
theorem exceptional (m e:ℂ) (hm:m≠0) (he:e^2=1):Module.End.eigenspace (coupled A m) (e*m)=kerChiral A e:=by
  ext v;constructor
  · intro h
    have ds:=square_on A h;rw [mul_pow,he,one_mul,sub_self,zero_smul] at ds
    have dz:=kernel_sq A ds
    refine ⟨LinearMap.mem_ker.mpr dz,Module.End.mem_eigenspace_iff.mpr ?_⟩
    have hh:=Module.End.mem_eigenspace_iff.mp h;rw [coupled_apply,dz,zero_add] at hh
    have j:=congrArg (fun x:E=>(m⁻¹:ℂ) • x) hh
    simpa [smul_smul,hm,mul_left_comm,mul_assoc,mul_comm] using j
  · rintro ⟨hd,hg⟩
    rw [Module.End.mem_eigenspace_iff,coupled_apply,LinearMap.mem_ker.mp hd,Module.End.mem_eigenspace_iff.mp hg,zero_add,smul_smul,mul_comm]
def imbalance (m a:ℂ):ℤ:=(Module.finrank ℂ (Module.End.eigenspace (coupled A m) a):ℤ)-Module.finrank ℂ (Module.End.eigenspace (coupled A m) (-a))
theorem off (m a:ℂ) (h:a^2≠m^2):imbalance A m a=0:=by
  simp [imbalance,(pairEquiv A m a h).finrank_eq]
theorem protectedLine (m:ℂ) (h:m≠0):imbalance A m m=index A:=by
  have p:=exceptional A m 1 h (by norm_num);have n:=exceptional A m (-1) h (by norm_num)
  simp only [one_mul,neg_one_mul] at p n;rw [imbalance,p,n,index]
theorem opposite (m a:ℂ):imbalance A m (-a)= -imbalance A m a:=by rw [imbalance,neg_neg,imbalance,neg_sub]
theorem delta (m a:ℂ) (h:m≠0):imbalance A m a=
    (if a=m then index A else 0)-(if a= -m then index A else 0):=by
  have hneg:m≠ -m:=by intro e;apply h;linear_combination e/2
  by_cases ha:a=m
  · subst a;simp [hneg,protectedLine A m h]
  · by_cases h':a= -m
    · subst a;rw [opposite,protectedLine A m h,if_neg (Ne.symm hneg),if_pos rfl,zero_sub]
    · have n:a^2≠m^2:=by intro q;rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with e|e;exact ha e;exact h' e
      rw [off A m a n,if_neg ha,if_neg h',sub_zero]

theorem coupled_herm (m:ℝ):(coupled A (m:ℂ)).IsSymmetric:=by
  intro u v;simp only [coupled_apply,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,A.herm,A.gradeHerm];rw [A.herm u v,A.gradeHerm u v]

/-- An external mass eigenstate has |a|≥|m|, from norm-positivity of
D². This also controls absolute convergence before any signed pairing. -/
theorem gap {m a:ℝ} {v:E} (hv:v∈Module.End.eigenspace (coupled A (m:ℂ)) (a:ℂ)) (hn:v≠0):|m|≤|a|:=by
  have sq:=square_on A hv
  have eq:=A.herm v (A.D v);rw [sq,inner_smul_right] at eq
  have r:=congrArg Complex.re eq
  have c:(a:ℂ)^2-(m:ℂ)^2=(((a^2-m^2:ℝ):ℂ)):=by push_cast;rfl
  have nr (x:E):(inner ℂ x x).re=‖x‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) x).symm
  rw [c,Complex.re_ofReal_mul,nr,nr] at r
  have e:a^2-m^2≥0:=by
    by_contra! n;have z:=mul_neg_of_neg_of_pos n (sq_pos_of_pos (norm_pos_iff.mpr hn));nlinarith [sq_nonneg ‖A.D v‖]
  exact (sq_le_sq).mp (by linarith)
end AdS4CFT3.ChiralProductDirac
#print axioms AdS4CFT3.ChiralProductDirac.pairEquiv
#print axioms AdS4CFT3.ChiralProductDirac.protectedLine
