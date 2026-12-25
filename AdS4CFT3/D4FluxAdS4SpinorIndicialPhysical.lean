import AdS4CFT3.DistantDiskFLMDiracWeyl
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Matrix.Normed

/-! # Actual AdS4 Dirac indicial roots and the spinor norm criterion

At zero boundary momentum on the Poincaré patch, substitute a true
radial monomial z^α u into the massive covariant Dirac residual.
The existing tetrad computation gives the −3/(2L)Γ_z connection.
The derivative and radius factors are retained; radial chirality
Γ_z u=s u gives α=3/2+s μL exactly. The usual constant-time
Dirac inner product density on AdS4 carries z^−3, so the radial
power is square integrable at the boundary iff α>1.
This explicitly distinguishes the two indicial roots from the
normalizable operator branch. -/
noncomputable section
namespace AdS4CFT3.D4FluxAdS4SpinorIndicialPhysical
open DistantDiskFLM.DiracImage (M gamma physical_connection spinConnection)
open scoped Matrix Matrix.Norms.Elementwise
open MeasureTheory

def profile (α:ℝ) (u:M) (z:ℝ):M:=((z^α:ℝ):ℂ) • u
def radialJet (α:ℝ) (u:M) (z:ℝ):M:=((α*z^(α-1):ℝ):ℂ) • u
theorem actual_derivative {z:ℝ} (hz:0<z) (α:ℝ) (u:M):
    HasDerivAt (profile α u) (radialJet α u z) z:=by
  have H:=Real.hasDerivAt_rpow_const (p:=α) (x:=z) (Or.inl hz.ne')
  have P:= (Complex.ofRealCLM : ℝ→L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt z H
  exact P.smul_const u

def residual (L μ α:ℝ) (u:M) (z:ℝ):M:=
  ((z/L:ℝ):ℂ) • (gamma 0*radialJet α u z)+
    (((z/(4*L):ℝ):ℂ) • spinConnection z)*profile α u z-
      ((μ/L:ℝ):ℂ) • profile α u z

theorem radial_factor {L z:ℝ} (hL:0<L) (hz:0<z) (μ α:ℝ) (u:M):
    residual L μ α u z=((z^α/L:ℝ):ℂ) •
      (((α-3/2:ℝ):ℂ) • (gamma 0*u)-(μ:ℂ) • u):=by
  rw [residual,physical_connection hL hz]
  simp only [profile,radialJet,mul_smul_comm,smul_mul_assoc,smul_smul,smul_sub]
  have E:z*z^(α-1)=z^α:=by
    calc
      z*z^(α-1)=z^(1:ℝ)*z^(α-1):=by rw [Real.rpow_one]
      _=z^(1+(α-1)):=(Real.rpow_add hz _ _).symm
      _=z^α:=by congr 1;ring
  have L0:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  have Q:(z:ℂ)*((z^(α-1):ℝ):ℂ)=((z^α:ℝ):ℂ):=by exact_mod_cast E
  ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  push_cast
  field_simp
  -- factor the derivative monomial with its actual power relation
  linear_combination 2*(α:ℂ)*((gamma 0*u) i j)*Q

theorem indicial {L z:ℝ} (hL:0<L) (hz:0<z) (μ α s:ℝ)
    (hs:s=1∨s= -1) {u:M} (hu:u≠0) (hγ:gamma 0*u=(s:ℂ) • u):
    residual L μ α u z=0↔α=3/2+s*μ:=by
  rw [radial_factor hL hz,hγ,smul_smul,←sub_smul]
  have P:((z^α/L:ℝ):ℂ)≠0:=by exact_mod_cast (div_pos (Real.rpow_pos_of_pos hz _) hL).ne'
  simp only [smul_eq_zero,P,false_or,hu,or_false,sub_eq_zero]
  have X:((α-3/2:ℝ):ℂ)*(s:ℂ)=(μ:ℂ)↔(α-3/2)*s=μ:=by
    constructor <;>intro h <;>exact_mod_cast h
  rw [X]
  rcases hs with rfl|rfl <;>constructor <;>intro h <;>linarith

def sourceExponent (μ:ℝ):ℝ:=3/2-|μ|
def responseExponent (μ:ℝ):ℝ:=3/2+|μ|
/-- The radial factor in the physical constant-time spinor norm:
dvol on a spatial Poincaré slice is L³ z⁻³ dz d²x. -/
def normalizable (α:ℝ):Prop:=
  IntegrableOn (fun z:ℝ=>z^(2*α-3)) (Set.Ioo 0 1)

theorem normalizable_iff (α:ℝ):normalizable α↔1<α:=by
  rw [normalizable,intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)]
  constructor <;>intro h <;>linarith
theorem response_normalizable (μ:ℝ):normalizable (responseExponent μ):=by
  rw [normalizable_iff,responseExponent];linarith [abs_nonneg μ]
theorem source_normalizable_iff (μ:ℝ):
    normalizable (sourceExponent μ)↔|μ|<1/2:=by
  rw [normalizable_iff,sourceExponent]
  constructor <;>intro h <;>linarith
theorem only_response {μ:ℝ} (h:1/2≤|μ|):
    normalizable (responseExponent μ)∧¬normalizable (sourceExponent μ):=
  ⟨response_normalizable μ,fun E=>not_lt_of_ge h ((source_normalizable_iff μ).mp E)⟩
end D4FluxAdS4SpinorIndicialPhysical
#print axioms AdS4CFT3.D4FluxAdS4SpinorIndicialPhysical.indicial
#print axioms AdS4CFT3.D4FluxAdS4SpinorIndicialPhysical.only_response
