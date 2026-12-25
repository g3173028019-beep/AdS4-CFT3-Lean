import AdS4CFT3.HopfMetric
import AdS4CFT3.HopfBundle
/-! The coordinate CP¹ in CP³ and the genuine Hopf gauge sections
on it, with the complex (positive RR two-flux) orientation. -/
noncomputable section
namespace AdS4CFT3.HopfProjectiveLine
open Gravity HopfReduction HopfMetric LensCover Complex
open scoped LinearAlgebra.Projectivization ComplexConjugate
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
abbrev E (j:Fin 4):Transverse:=EuclideanSpace.single j 1
def pair (a b:ℂ):Transverse:=a • E 0+b • E 1
theorem pair_0 (a b:ℂ):pair a b 0=a:=by simp [pair,E,PiLp.add_apply,PiLp.smul_apply,PiLp.single_apply]
theorem pair_1 (a b:ℂ):pair a b 1=b:=by simp [pair,E,PiLp.add_apply,PiLp.smul_apply,PiLp.single_apply]
theorem pair_inner (a b c d:ℂ):inner ℂ (pair a b) (pair c d)=conj a*c+conj b*d:=by
  simp [pair,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,E,EuclideanSpace.inner_single_left,PiLp.single_apply];ring
def includeTwo:(ℂ × ℂ)→ₗ[ℂ]Transverse where
  toFun p:=pair p.1 p.2
  map_add' x y:=by simp [pair,add_smul];abel
  map_smul' c x:=by simp [pair,smul_add,smul_smul]
theorem inject:Function.Injective includeTwo:=by
  intro x y h;change pair x.1 x.2=pair y.1 y.2 at h;apply Prod.ext
  · simpa only [pair_0] using congrArg (fun v:Transverse=>v 0) h
  · simpa only [pair_1] using congrArg (fun v:Transverse=>v 1) h
abbrev CP1:=ℙ ℂ (ℂ × ℂ)
def embed:CP1→CP3:=Projectivization.map includeTwo inject
theorem inject_embed:Function.Injective embed:=Projectivization.map_injective includeTwo inject
theorem cont_embed:Continuous embed:=Projectivization.continuous_map inject (by change Continuous (fun z:ℂ × ℂ=>z.1 • E 0+z.2 • E 1);fun_prop)
def c (θ:ℝ):ℂ:=Real.cos (θ/2)
def s (θ:ℝ):ℂ:=Real.sin (θ/2)
def northV (θ φ:ℝ):Transverse:=pair (c θ) (s θ*expz φ)
theorem phase_unit (φ:ℝ):conj (expz φ)*expz φ=1:=by rw [Complex.conj_mul',show ‖expz φ‖=1 from Circle.norm_coe _];norm_num
theorem trig (θ:ℝ):c θ^2+s θ^2=1:=by unfold c s;exact_mod_cast Real.cos_sq_add_sin_sq (θ/2)
theorem north_norm (θ φ:ℝ):‖northV θ φ‖=1:=by
  have H:inner ℂ (northV θ φ) (northV θ φ)=1:=by
    rw [northV,pair_inner,map_mul];simp only [c,s,Complex.conj_ofReal]
    have T:=trig θ;unfold c s at T
    linear_combination (Real.sin (θ/2):ℂ)^2*(phase_unit φ)+T
  have n:=congrArg Complex.re H
  rw [inner_self_eq_norm_sq_to_K] at n
  change ((‖northV θ φ‖:ℂ)^2).re=1 at n;rw [←Complex.ofReal_pow,Complex.ofReal_re] at n
  nlinarith [norm_nonneg (northV θ φ)]
def north (θ φ:ℝ):SevenSphere:=⟨northV θ φ,mem_sphere_zero_iff_norm.mpr (north_norm θ φ)⟩
def south (θ φ:ℝ):SevenSphere:=Circle.exp (-φ) • north θ φ
theorem south_base (θ φ:ℝ):base (south θ φ)=base (north θ φ):=(fiber _ _).2 ⟨Circle.exp (-φ),rfl⟩
theorem transition (k:ℕ) [NeZero k] (θ φ:ℝ):
    projection k (south θ φ)=action k (Circle.exp (-(k:ℝ)*φ)) (projection k (north θ φ)):=by
  rw [show -(k:ℝ)*φ=k • (-φ) by rw [nsmul_eq_mul];ring,Circle.exp_nsmul,action_pow];rfl

theorem north_in_line (θ φ:ℝ):base (north θ φ)∈Set.range embed:=by
  let v:ℂ × ℂ:=(c θ,s θ*expz φ)
  have h:v≠0:=by intro h;exact nonzero (north θ φ) (show includeTwo v=0 by rw [h,map_zero])
  exact ⟨Projectivization.mk ℂ v h,rfl⟩
theorem covers_line (x:CP1):∃θ φ:ℝ,θ∈Set.Icc 0 Real.pi ∧ base (north θ φ)=embed x:=by
  induction x using Projectivization.ind with | h v hv=>
    obtain ⟨a,b⟩:=v
    by_cases ha:a=0
    · subst a
      have hb:b≠0:=by intro eq;exact hv (by simp [eq])
      refine ⟨Real.pi,0,⟨Real.pi_pos.le,le_rfl⟩,?_⟩
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      refine ⟨b⁻¹,?_⟩
      change b⁻¹ • pair 0 b=pair (c Real.pi) (s Real.pi*expz 0)
      simp [c,s,expz,pair,smul_smul,hb]
    · let z:=b/a
      let r:=Real.arctan ‖z‖
      let θ:=2*r
      have ht:θ/2=r:=by dsimp [θ];ring
      have ratio:Real.sin r=Real.cos r*‖z‖:=by dsimp [r];rw [Real.sin_arctan,Real.cos_arctan];ring
      have pol:(‖z‖:ℂ)*expz z.arg=z:=Complex.norm_mul_exp_arg_mul_I z
      refine ⟨θ,z.arg,⟨by dsimp [θ,r];positivity,by dsimp [θ,r];linarith [Real.arctan_lt_pi_div_two ‖z‖]⟩,?_⟩
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      refine ⟨(c θ)/a,?_⟩;change (c θ/a) • pair a b=pair (c θ) (s θ*expz z.arg)
      have w:s θ=c θ*(‖z‖:ℂ):=by dsimp [c,s];rw [ht,ratio,Complex.ofReal_mul]
      rw [w,mul_assoc,pol];simp only [pair,smul_add,smul_smul];dsimp [z];congr 1 <;> congr 1 <;> field_simp [ha]
end AdS4CFT3.HopfProjectiveLine
#print axioms AdS4CFT3.HopfProjectiveLine.covers_line
#print axioms AdS4CFT3.HopfProjectiveLine.transition
