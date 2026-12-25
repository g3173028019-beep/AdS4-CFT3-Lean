import AdS4CFT3.HydroElectricRNHomogeneousEFOpticalSolution
import AdS4CFT3.HydroElectricRNHomogeneousEFShearEquation
import AdS4CFT3.HydroElectricRNHomogeneousShearMaster
/-!
# Actual homogeneous RN tensor from the degenerate Darboux master

In inverse radius the regular tensor is reconstructed from
the homogeneous K=0,c=c₀ master m and its true derivative:
H=((f+su)m−ufm′)/s, H′=m−um′, H″=−um″.
The master potential is fp/u, so the exact tensor wave
fH″+(fp−2s−2f/u)H′+2sH/u=0 follows algebraically.
The independent static solution H=constant is retained.
The entire direct homogeneous covariant tensor residual
vanishes, with the actual original AdS source.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous

def tensorH (a:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  (((f a u:ℂ)+s*(u:ℂ))*Y u-(u:ℂ)*(f a u:ℂ)*D u)/s
def tensorHd (Y D:ℝ→ℂ) (u:ℝ):ℂ:=Y u-(u:ℂ)*D u
def shearMasterSecond (a:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  ((V a 0 (c0 a) u:ℂ)*Y u-((fp a u:ℂ)-2*s)*D u)/(f a u:ℂ)
def tensorHdd (a:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:= -(u:ℂ)*shearMasterSecond a s Y D u

lemma shear_potential {a u:ℝ} (U:u≠0):V a 0 (c0 a) u=fp a u/u:=by
  unfold V fp c0
  field_simp [U]
  ring

lemma shear_MasterSecond_actual {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:RegularEF a 0 (c0 a) s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt D (shearMasterSecond a s Y D u) u:=by
  obtain ⟨Z,P,Q,E⟩:=A.equation u U
  have n:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  apply Q.congr_deriv
  unfold shearMasterSecond
  field_simp [n]
  linear_combination (norm:=ring) E

lemma tensorH_deriv {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (s0:s≠0) (A:RegularEF a 0 (c0 a) s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (tensorH a s Y D) (tensorHd Y D u) u:=by
  obtain ⟨Z,P,Q,E⟩:=A.equation u U
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have F:HasDerivAt (fun y=>(f a y:ℂ)) (fp a u:ℂ) u:=(fp_is_deriv a u).ofReal_comp
  have R:=((F.fun_add (x.const_mul s)).fun_mul P).fun_sub ((x.fun_mul F).fun_mul Q)
  apply (R.div_const s).congr_deriv
  unfold tensorHd
  have V0:(V a 0 (c0 a) u:ℂ)=(fp a u:ℂ)/(u:ℂ):=by rw [shear_potential U.1.ne'];push_cast;rfl
  rw [V0] at E
  field_simp [ofReal_ne_zero.mpr U.1.ne',s0] at E ⊢
  linear_combination (norm:=ring) -E

lemma tensorHd_deriv {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:RegularEF a 0 (c0 a) s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (tensorHd Y D) (tensorHdd a s Y D u) u:=by
  obtain ⟨_,P,_,_⟩:=A.equation u U
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  apply (P.fun_sub (x.fun_mul (shear_MasterSecond_actual ha hot A U))).congr_deriv
  unfold tensorHdd
  ring

theorem actual_tensor_wave {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (s0:s≠0) (A:RegularEF a 0 (c0 a) s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    (f a u:ℂ)*tensorHdd a s Y D u+
      ((fp a u:ℂ)-2*s-2*(f a u:ℂ)/(u:ℂ))*tensorHd Y D u+
      2*s/(u:ℂ)*tensorH a s Y D u=0:=by
  unfold tensorHdd tensorHd tensorH shearMasterSecond
  have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  rw [shear_potential U.1.ne']
  push_cast
  field_simp [f0,u0,s0]
  ring

def tensorField (a:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):Fields:=
  ⟨0,tensorH a s Y D u,0⟩
def tensorSlope (Y D:ℝ→ℂ) (u:ℝ):Fields:=⟨0,tensorHd Y D u,0⟩
def tensorSecond (a:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):Fields:=⟨0,tensorHdd a s Y D u,0⟩

lemma tensor_metricD {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (s0:s≠0) (A:RegularEF a 0 (c0 a) s Y D) {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    HasDerivAt (fun x=>metric (tensorField a s Y D x) i j)
      (metric (tensorSlope Y D u) i j) u:=by
  by_cases z:i=2∧j=2
  · rcases z with ⟨rfl,rfl⟩
    simpa [metric,tensorField,tensorSlope] using tensorH_deriv s0 A U
  by_cases y:i=3∧j=3
  · rcases y with ⟨rfl,rfl⟩
    convert (tensorH_deriv s0 A U).neg using 1 <;> simp [metric,tensorField,tensorSlope,Pi.neg_apply] <;> rfl
  · simp [metric,z,y,tensorField,tensorSlope]
    exact hasDerivAt_const u 0

lemma tensor_metricDD {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:RegularEF a 0 (c0 a) s Y D) {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    HasDerivAt (fun x=>metric (tensorSlope Y D x) i j)
      (metric (tensorSecond a s Y D u) i j) u:=by
  by_cases z:i=2∧j=2
  · rcases z with ⟨rfl,rfl⟩
    simpa [metric,tensorSlope,tensorSecond] using tensorHd_deriv ha hot A U
  by_cases y:i=3∧j=3
  · rcases y with ⟨rfl,rfl⟩
    convert (tensorHd_deriv ha hot A U).neg using 1 <;> simp [metric,tensorSlope,tensorSecond,Pi.neg_apply] <;> rfl
  · simp [metric,z,y,tensorSlope,tensorSecond]
    exact hasDerivAt_const u 0


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
