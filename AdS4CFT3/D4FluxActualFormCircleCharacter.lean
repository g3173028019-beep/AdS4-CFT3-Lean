import AdS4CFT3.D4FluxActualFormChargeProjection
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Exact actual null-basis circle and deck characters

Exponentiate the actual integer Hopf generator on its genuine
null tensor basis. This is an honest linear circle action with
the exact group and circle period laws. On each actual charge
eigenspace it acts by exp(i q t); a finite deck eigencondition
is therefore exactly divisibility of that integer charge by k.
In particular this character operation is not a guessed
representation label filter. The next geometric bridge
identifies this action with actual coordinate and coframe
pullback on the real round sphere. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCircleCharacter
open D4FluxAmbientFormOscillator (End)
open D4FluxActualAmbientExteriorForms (Form)
open D4FluxActualNullCoframeTransform (nullTensorBasis)
open D4FluxActualNullFormBasisCharge (tensorWeight null_basis_charge)
open D4FluxActualNullFormGradedShell (Index diagCoeff)
open D4FluxActualFormHopfGenerator (charge charge_mem generator)
open D4FluxActualFormChargeProjection (charged_support charge_map)

def phase (q:ℤ) (t:ℝ):ℂ:=Complex.exp (Complex.I*(q:ℂ)*(t:ℂ))
theorem phase_add_charge (q r:ℤ) (t:ℝ):phase (q+r) t=phase q t*phase r t:=by
  unfold phase
  push_cast
  rw [←Complex.exp_add]
  congr 1
  ring
theorem phase_add_angle (q:ℤ) (t s:ℝ):phase q (t+s)=phase q t*phase q s:=by
  unfold phase
  push_cast
  rw [←Complex.exp_add]
  congr 1
  ring
theorem phase_zero_angle (q:ℤ):phase q 0=1:=by simp [phase]
theorem phase_zero_charge (t:ℝ):phase 0 t=1:=by simp [phase]
theorem phase_circle (q:ℤ):phase q (2*Real.pi)=1:=by
  rw [phase,←Complex.exp_zero,Complex.exp_eq_exp_iff_exists_int]
  refine ⟨q,?_⟩
  push_cast
  ring
theorem phase_period (q:ℤ) (t:ℝ):phase q (t+2*Real.pi)=phase q t:=by
  rw [phase_add_angle,phase_circle,mul_one]
def angle (k:ℕ):ℝ:=2*Real.pi/k
theorem deck_phase_iff {k:ℕ} (hk:0 < k) (q m:ℤ):
    phase q (angle k)=phase m (angle k)↔(k:ℤ)∣q-m:=by
  have hK:(k:ℝ)≠0:=by positivity
  rw [phase,phase,Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨j,h⟩
    have E:=congrArg Complex.im h
    simp [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,angle] at E
    have P:(q:ℝ)-(m:ℝ)=(k:ℝ)*(j:ℝ):=by
      field_simp at E
      linarith [E]
    exact ⟨j,by exact_mod_cast P⟩
  · rintro ⟨j,h⟩
    have E:q=m+(k:ℤ)*j:=by linarith
    refine ⟨j,?_⟩
    rw [E]
    push_cast [angle]
    field_simp
    <;>ring

def circle (t:ℝ):End Form:=nullTensorBasis.constr ℂ fun i=>phase (tensorWeight i.1 i.2) t • nullTensorBasis i
theorem circle_basis (t:ℝ) (i:Index):circle t (nullTensorBasis i)=phase (tensorWeight i.1 i.2) t • nullTensorBasis i:=
  Module.Basis.constr_basis _ _ _ _
theorem circle_coeff (t:ℝ) (T:Form) (i:Index):
    nullTensorBasis.repr (circle t T) i=phase (tensorWeight i.1 i.2) t*nullTensorBasis.repr T i:=
  diagCoeff _ _ (circle_basis t) T i
theorem circle_zero (T:Form):circle 0 T=T:=by
  have E:circle 0=LinearMap.id:=by
    apply nullTensorBasis.ext
    intro i
    rw [circle_basis,phase_zero_angle,one_smul,LinearMap.id_apply]
  exact DFunLike.congr_fun E T
theorem circle_add (t s:ℝ) (T:Form):circle t (circle s T)=circle (t+s) T:=by
  have E:(circle t).comp (circle s)=circle (t+s):=by
    apply nullTensorBasis.ext
    intro i
    simp only [LinearMap.comp_apply,circle_basis,map_smul,smul_smul,phase_add_angle,mul_comm]
  exact DFunLike.congr_fun E T
theorem circle_period (t:ℝ) (T:Form):circle (t+2*Real.pi) T=circle t T:=by
  have E:circle (t+2*Real.pi)=circle t:=by
    apply nullTensorBasis.ext
    intro i
    rw [circle_basis,circle_basis,phase_period]
  exact DFunLike.congr_fun E T
theorem circle_charged (t:ℝ) {q:ℤ} {T:Form} (h:T∈charge q):
    circle t T=phase q t • T:=by
  apply nullTensorBasis.repr.injective
  ext i
  rw [circle_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul]
  by_cases H:tensorWeight i.1 i.2=q
  · rw [H]
  · rw [charged_support h H,mul_zero,mul_zero]
theorem circle_commute (t:ℝ) (L:End Form) (h:∀T,generator (L T)=L (generator T)) (T:Form):
    circle t (L T)=L (circle t T):=by
  have E:(circle t).comp L=L.comp (circle t):=by
    apply nullTensorBasis.ext
    intro i
    simp only [LinearMap.comp_apply,circle_basis,map_smul]
    exact circle_charged t (charge_map h (null_basis_charge i.1 i.2))
  exact DFunLike.congr_fun E T
theorem actual_deck_character {k:ℕ} (hk:0 < k) (m:ℤ) (T:Form):
    circle (angle k) T=phase m (angle k) • T↔
      ∀i:Index,nullTensorBasis.repr T i≠0→(k:ℤ)∣tensorWeight i.1 i.2-m:=by
  constructor
  · intro H i hi
    have E:=congrArg (fun x:Form=>nullTensorBasis.repr x i) H
    change nullTensorBasis.repr (circle (angle k) T) i=
      nullTensorBasis.repr (phase m (angle k) • T) i at E
    rw [circle_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul] at E
    exact (deck_phase_iff hk _ _).mp (mul_right_cancel₀ hi E)
  · intro H
    apply nullTensorBasis.repr.injective
    ext i
    rw [circle_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul]
    by_cases hi:nullTensorBasis.repr T i=0
    · rw [hi,mul_zero,mul_zero]
    · rw [(deck_phase_iff hk _ _).mpr (H i hi)]
end D4FluxActualFormCircleCharacter
#print axioms AdS4CFT3.D4FluxActualFormCircleCharacter.circle_add
#print axioms AdS4CFT3.D4FluxActualFormCircleCharacter.actual_deck_character
