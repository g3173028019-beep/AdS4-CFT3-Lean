import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Spherical M5 giant in AdS₄×S⁷: canonical momentum and stringy exclusion

Input is the usual probe DBI/Wess–Zumino action on the covering sphere
(k=1), with no worldvolume three-form, flux N, and consistent orientation;
see Grisaru–Myers–Tafjord, hep-th/0008015, eqs. (14)–(20). Write
x=sin θ, v=R₇ φ̇, and divide the dimensionless action by N. We actually
differentiate the action, Legendre transform it and complete the radial
nonnegative square. At x=1 the angular chart degenerates: we identify
only the smooth p=1 endpoint and explicitly exclude other momenta there.
The derived bound is on the *expanded M5 branch*; a point graviton does
not acquire this bound by fiat. -/
noncomputable section
namespace AdS4CFT3.D4FluxM5SphereGiant
open Filter Set
def detFactor (x v:ℝ):ℝ:=1-(1-x^2)*v^2
def lagrangian (x v:ℝ):ℝ:= -x^5*Real.sqrt (detFactor x v)+x^6*v
def momentum (x v:ℝ):ℝ:=x^5*(1-x^2)*v/Real.sqrt (detFactor x v)+x^6
def energy (x v:ℝ):ℝ:=momentum x v*v-lagrangian x v
theorem momentum_is_derivative {x v:ℝ} (T:0<detFactor x v):
    HasDerivAt (lagrangian x) (momentum x v) v := by
  have D:HasDerivAt (detFactor x) (-2*(1-x^2)*v) v := by
    convert (hasDerivAt_const v (1:ℝ)).sub (((hasDerivAt_id v).pow 2).const_mul (1-x^2)) using 1 <;>first | (funext t <;> rfl) | (norm_num <;> ring)
  convert ((D.sqrt T.ne').const_mul (-(x^5))).add ((hasDerivAt_id v).const_mul (x^6)) using 1 <;>first | (funext z;simp [lagrangian]) | (unfold momentum;ring)
theorem legendre {x v:ℝ} (T:0<detFactor x v):energy x v=x^5/Real.sqrt (detFactor x v) := by
  let s:=Real.sqrt (detFactor x v)
  have Z:s≠0:=(Real.sqrt_pos.mpr T).ne'
  have E:s^2=1-(1-x^2)*v^2:=Real.sq_sqrt T.le
  change (x^5*(1-x^2)*v/s+x^6)*v-(-x^5*s+x^6*v)=x^5/s
  field_simp [Z];linear_combination x^5*E
theorem momentum_square {x v:ℝ} (X:0≤x) (C:x<1) (T:0<detFactor x v):
    (energy x v)^2=x^10+(momentum x v-x^6)^2/(1-x^2) := by
  have Z:0<1-x^2:=by nlinarith [mul_pos (sub_pos.mpr C) (by linarith : 0<1+x)]
  let s:=Real.sqrt (detFactor x v)
  have S:s≠0:=(Real.sqrt_pos.mpr T).ne'
  have E:s^2=1-(1-x^2)*v^2:=Real.sq_sqrt T.le
  have I:s^2+(1-x^2)*v^2=1:=by linarith
  rw [legendre T,momentum,add_sub_cancel_right]
  change (x^5/s)^2=x^10+(x^5*(1-x^2)*v/s)^2/(1-x^2)
  calc
    _=x^10*(s^2+(1-x^2)*v^2)/s^2:=by rw [I,mul_one];field_simp [S] <;>ring
    _=_:=by field_simp [S,Z.ne'] <;>ring
def effective (x p:ℝ):ℝ:=Real.sqrt (p^2+x^2/(1-x^2)*(p-x^4)^2)
theorem square_completion {x:ℝ} (X:0≤x) (C:x<1) (p:ℝ):
    x^10+(p-x^6)^2/(1-x^2)=p^2+x^2/(1-x^2)*(p-x^4)^2 := by
  have Z:0<1-x^2:=by nlinarith [mul_pos (sub_pos.mpr C) (by linarith : 0<1+x)]
  field_simp [Z.ne'];ring
theorem on_shell {x v:ℝ} (X:0≤x) (C:x<1) (T:0<detFactor x v):
    effective x (momentum x v)=energy x v := by
  rw [effective,←square_completion X C,←momentum_square X C T,Real.sqrt_sq]
  rw [legendre T];positivity
theorem bound {p x:ℝ} (P:0≤p) (X:0≤x) (C:x<1):p≤effective x p := by
  have Z:0<1-x^2:=by nlinarith [mul_pos (sub_pos.mpr C) (by linarith : 0<1+x)]
  have K:0≤x^2/(1-x^2)*(p-x^4)^2:=by positivity
  calc
    p=Real.sqrt (p^2):=(Real.sqrt_sq P).symm
    _≤effective x p:=Real.sqrt_le_sqrt (le_add_of_nonneg_right K)
theorem saturation {p x:ℝ} (P:0≤p) (X:0≤x) (C:x<1):
    effective x p=p ↔x=0 ∨p=x^4 := by
  have Z:0<1-x^2:=by nlinarith [mul_pos (sub_pos.mpr C) (by linarith : 0<1+x)]
  have K:0≤p^2+x^2/(1-x^2)*(p-x^4)^2:=by positivity
  rw [effective,Real.sqrt_eq_iff_eq_sq K P]
  constructor
  · intro E;have M:x^2/(1-x^2)*(p-x^4)^2=0:=by linarith
    rcases mul_eq_zero.mp M with A|B
    · left;rcases div_eq_zero_iff.mp A with J|J;exact sq_eq_zero_iff.mp J;exact (Z.ne' J).elim
    · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp B))
  · rintro (rfl|rfl) <;>simp
theorem BPS_speed {x:ℝ} (X:0<x):momentum x 1=x^4 ∧energy x 1=x^4 := by
  have D:detFactor x 1=x^2:=by unfold detFactor;ring
  have T:0<detFactor x 1:=by rw [D];positivity
  rw [legendre T,momentum,D,Real.sqrt_sq X.le];constructor <;>field_simp [X.ne'] <;>ring
/-- Domain of a smooth fixed-charge chart at the maximal five-sphere. -/
def regular (x p:ℝ):Prop:=0≤x ∧(x<1 ∨(x=1 ∧p=1))
theorem maximal {N J:ℕ} (K:0<N) {x:ℝ} (X:0<x) (U:x≤1) (B:(J:ℝ)/N=x^4):J≤N := by
  have A:x^4≤(1:ℝ)^4:=pow_le_pow_left₀ X.le U 4
  have P:0<(N:ℝ):=by exact_mod_cast K
  have T:(J:ℝ)≤N:=(div_le_one P).mp (by simpa [←B] using A)
  exact_mod_cast T
theorem expanded_exists {N J:ℕ} (K:0<N) (L:0<J) (B:J≤N):
    ∃x:ℝ,0<x ∧x≤1 ∧x^4=(J:ℝ)/N := by
  let p:ℝ:=(J:ℝ)/N
  have P:0<p:=by dsimp [p];positivity
  have U:p≤1:=by apply (div_le_one (by exact_mod_cast K)).2;exact_mod_cast B
  refine ⟨p^((4:ℝ)⁻¹),Real.rpow_pos_of_pos P _,Real.rpow_le_one P.le U (by positivity),?_⟩
  exact Real.rpow_inv_natCast_pow P.le (by decide:4≠0)
theorem endpoint_path {x:ℝ} (X:0≤x) (C:x<1):
    effective x 1=Real.sqrt (1+x^2*(1-x^2)*(1+x^2)^2) := by
  have Z:0<1-x^2:=by nlinarith [mul_pos (sub_pos.mpr C) (by linarith : 0<1+x)]
  unfold effective;congr 1;field_simp [Z.ne'];ring
theorem continuous_until_maximal:Continuous (fun x:ℝ=>Real.sqrt (1+x^2*(1-x^2)*(1+x^2)^2)):=by fun_prop
theorem endpoint_value:Real.sqrt (1+(1:ℝ)^2*(1-1^2)*(1+1^2)^2)=1:=by norm_num
end AdS4CFT3.D4FluxM5SphereGiant
#print axioms AdS4CFT3.D4FluxM5SphereGiant.saturation
#print axioms AdS4CFT3.D4FluxM5SphereGiant.expanded_exists
