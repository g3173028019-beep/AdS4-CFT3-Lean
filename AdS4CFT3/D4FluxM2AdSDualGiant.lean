import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! # Expanded M2 dual giant and the absence of a row-length cutoff

The probe with vanishing worldvolume gauge field wraps AdS₄'s spatial
S² and travels along an equatorial angle of the covering S⁷. Put
u=r/L_AdS and use R₇=2L_AdS. In units R₇, the DBI/WZ Lagrangian is
K(−u² sqrt(1+u²−v²)+u³), K=sqrt(2N), v=R₇ φ̇.
Derive the Legendre transform, BPS velocity, radius and energy; these
are for the undeformed covering solution, not a claim that the same
normalization holds for a quotient probe with fixed images. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2AdSDualGiant
def timeFactor (u v:ℝ):ℝ:=1+u^2-v^2
def lagrangian (u v:ℝ):ℝ:= -u^2*Real.sqrt (timeFactor u v)+u^3
def momentum (u v:ℝ):ℝ:=u^2*v/Real.sqrt (timeFactor u v)
def energy (u v:ℝ):ℝ:=momentum u v*v-lagrangian u v
theorem derivative {u v:ℝ} (T:0<timeFactor u v):
    HasDerivAt (lagrangian u) (momentum u v) v := by
  have D:HasDerivAt (timeFactor u) (-2*v) v:=by
    convert (hasDerivAt_const v (1+u^2)).sub ((hasDerivAt_id v).pow 2) using 1 <;>first | (funext t <;> rfl) | (norm_num <;> ring)
  convert ((D.sqrt T.ne').const_mul (-(u^2))).add_const (u^3) using 1 <;>first | (funext z;simp [lagrangian]) | (unfold momentum;ring)
theorem legendre {u v:ℝ} (T:0<timeFactor u v):
    energy u v+u^3=u^2*(1+u^2)/Real.sqrt (timeFactor u v) := by
  let s:=Real.sqrt (timeFactor u v)
  have S:s≠0:=(Real.sqrt_pos.mpr T).ne'
  have E:s^2=1+u^2-v^2:=Real.sq_sqrt T.le
  change u^2*v/s*v-(-u^2*s+u^3)+u^3=u^2*(1+u^2)/s
  field_simp [S];linear_combination u^2*E
theorem canonical_square {u v:ℝ} (T:0<timeFactor u v):
    (energy u v+u^3)^2=(1+u^2)*(u^4+(momentum u v)^2) := by
  rw [legendre T,momentum]
  let s:=Real.sqrt (timeFactor u v)
  have S:s≠0:=(Real.sqrt_pos.mpr T).ne'
  have E:s^2=1+u^2-v^2:=Real.sq_sqrt T.le
  change (u^2*(1+u^2)/s)^2=(1+u^2)*(u^4+(u^2*v/s)^2)
  field_simp [S]
  ring_nf
  simp only [E]
  ring
def effective (u p:ℝ):ℝ:=Real.sqrt ((1+u^2)*(u^4+p^2))-u^3
theorem on_shell {u v:ℝ} (T:0<timeFactor u v):effective u (momentum u v)=energy u v := by
  rw [effective,←canonical_square T,Real.sqrt_sq]
  · ring
  · rw [legendre T];positivity
theorem gap (p u:ℝ):(1+u^2)*(u^4+p^2)-(p+u^3)^2=u^2*(u-p)^2 := by ring
theorem bound {p u:ℝ} (P:0≤p) (U:0≤u):p≤effective u p := by
  have L:0≤p+u^3:=by positivity
  have G:(p+u^3)^2≤(1+u^2)*(u^4+p^2):=by nlinarith [gap p u,mul_nonneg (sq_nonneg u) (sq_nonneg (u-p))]
  have Q:=Real.sqrt_le_sqrt G
  rw [Real.sqrt_sq L] at Q
  unfold effective;linarith
theorem saturation {p u:ℝ} (P:0≤p) (U:0≤u):effective u p=p ↔u=0 ∨u=p := by
  have L:0≤p+u^3:=by positivity
  have G:0≤(1+u^2)*(u^4+p^2):=by positivity
  rw [effective,sub_eq_iff_eq_add,Real.sqrt_eq_iff_eq_sq G L,←sub_eq_zero,gap,mul_eq_zero,sq_eq_zero_iff,sq_eq_zero_iff,sub_eq_zero]
theorem angular_velocity {u:ℝ} (U:0<u):momentum u 1=u ∧energy u 1=u := by
  have D:timeFactor u 1=u^2:=by unfold timeFactor;ring
  have T:0<timeFactor u 1:=by rw [D];positivity
  have E:=legendre T;rw [D,Real.sqrt_sq U.le] at E
  constructor
  · rw [momentum,D,Real.sqrt_sq U.le];field_simp <;>ring
  · field_simp [U.ne'] at E <;>nlinarith [E]
/-- K=R₇*vol(S²)*T₂*L_AdS², expressed using l_p and the cover radius. -/
def scale (R lp:ℝ):ℝ:=R*(4*Real.pi)*(R/2)^2/((2*Real.pi)^2*lp^3)
theorem flux_normalization {R lp:ℝ} {N:ℕ} (R₀:0<R) (P:0<lp)
    (F:R^6=32*Real.pi^2*(N:ℝ)*lp^6):scale R lp=Real.sqrt (2*N) := by
  have S:0≤scale R lp:=by unfold scale;positivity
  symm;apply (Real.sqrt_eq_iff_eq_sq (by positivity) S).mpr
  have A:scale R lp=R^3/(4*Real.pi*lp^3):=by unfold scale;field_simp [Real.pi_ne_zero,P.ne'];ring
  rw [A];field_simp [Real.pi_ne_zero,P.ne'];linear_combination -F
theorem expanded_for_each {K:ℝ} (H:0<K) (J:ℕ):∃u:ℝ,0≤u ∧u=(J:ℝ)/K ∧K*effective u ((J:ℝ)/K)=J := by
  let p:ℝ:=J/K;have P:0≤p:=by dsimp [p];positivity
  refine ⟨p,P,rfl,?_⟩
  rw [(saturation P P).mpr (Or.inr rfl)]
  dsimp [p];field_simp
end AdS4CFT3.D4FluxM2AdSDualGiant
#print axioms AdS4CFT3.D4FluxM2AdSDualGiant.saturation
#print axioms AdS4CFT3.D4FluxM2AdSDualGiant.flux_normalization
