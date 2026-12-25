import AdS4CFT3.HopfRRFlux
/-! Classical M/IIA dictionary with all physical inputs displayed.
Geometric circle radius is R/k; Page flux on the eleven-dimensional
lens fixes R. The two length identifications lp³=g_s ell_s³ and
R11=g_s ell_s are external, standard IIA/M normalization inputs.
No quantum correction or equality of quantum partition functions is
used to obtain these parametric regimes or the D0 BPS probe energies. -/
noncomputable section
namespace AdS4CFT3.TypeIIAScales
open Gravity Complex HopfMetric
structure Data (k N:ℕ) where
  R:ℝ
  lp:ℝ
  ls:ℝ
  gs:ℝ
  R_pos:0<R
  ls_pos:0<ls
  gs_pos:0<gs
  kk:R/k=gs*ls
  planck:lp^3=gs*ls^3
  flux:(6/R)*(R^7*unitLensVolume k)=(2*Real.pi*lp)^6*N
theorem g4 {k N:ℕ} [NeZero k] (v:Data k N):
    v.gs^4=32*Real.pi^2*N/(k:ℝ)^5:=by
  have hk:(k:ℝ)≠0:=by exact_mod_cast NeZero.ne k
  have W:=flux_radius_sixth (Nat.pos_of_ne_zero (NeZero.ne k)) v.R_pos v.flux
  have r:v.R=v.gs*v.ls*k:=(div_eq_iff hk).mp v.kk
  have l:v.lp^6=(v.gs*v.ls^3)^2:=by rw [←v.planck];ring
  rw [r,l] at W
  apply (eq_div_iff (pow_ne_zero 5 hk)).2
  apply mul_right_cancel₀ (show (k:ℝ)*v.gs^2*v.ls^6≠0 by exact mul_ne_zero (mul_ne_zero hk (pow_ne_zero _ v.gs_pos.ne')) (pow_ne_zero _ v.ls_pos.ne'))
  linear_combination W
theorem curvature_units {k N:ℕ} [NeZero k] (v:Data k N):
    (v.R/v.ls)^4=32*Real.pi^2*N/k:=by
  have hk:(k:ℝ)≠0:=by exact_mod_cast NeZero.ne k
  have r:v.R=v.gs*v.ls*k:=(div_eq_iff hk).mp v.kk
  rw [r,show v.gs*v.ls*k/v.ls=v.gs*k by field_simp [v.ls_pos.ne'],mul_pow,g4]
  field_simp [hk] <;> ring
theorem string_radius {k N:ℕ} [NeZero k] (v:Data k N):
    (v.R/v.ls)^2=4*Real.pi*Real.sqrt (2*(N:ℝ)/k):=by
  have hk:(0:ℝ)<k:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hs:=Real.sq_sqrt (show 0≤2*(N:ℝ)/k by positivity)
  have eq:((v.R/v.ls)^2)^2=(4*Real.pi*Real.sqrt (2*(N:ℝ)/k))^2:=by
    rw [←pow_mul,show 2*2=4 by decide,curvature_units,mul_pow,hs];ring
  apply (sq_eq_sq₀ (sq_nonneg _) (by positivity)).mp eq
theorem weak_window {k N:ℕ} [NeZero k] (v:Data k N) (ε:ℝ):
    (v.gs^4≤ε ∧ (v.ls/v.R)^4≤ε) ↔
      (32*Real.pi^2*N≤ε*(k:ℝ)^5 ∧ (k:ℝ)≤ε*(32*Real.pi^2*N)):=by
  have hk:(0:ℝ)<k:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hr:0<v.R/v.ls:=div_pos v.R_pos v.ls_pos
  have hN:0<32*Real.pi^2*N:=by
    have h:0<32*Real.pi^2*N/k:=(curvature_units v) ▸ pow_pos hr _
    exact (div_pos_iff.mp h).elim And.left (fun a=>(hk.not_gt a.2).elim)
  rw [g4,div_le_iff₀ (pow_pos hk _),show (v.ls/v.R)^4=((v.R/v.ls)^4)⁻¹ by rw [←inv_pow,inv_div],curvature_units,inv_div,div_le_iff₀ hN]
def D0 (gs ls:ℝ) (n:ℕ):ℝ:=n/(gs*ls)
theorem d0_kk {k N:ℕ} [NeZero k] (v:Data k N) (n:ℕ):
    D0 v.gs v.ls n=(k*n:ℕ)/v.R ∧ D0 v.gs v.ls n*(v.R/2)=((k*n:ℕ):ℝ)/2:=by
  have hk:(k:ℝ)≠0:=by exact_mod_cast NeZero.ne k
  have r:v.R=v.gs*v.ls*k:=(div_eq_iff hk).mp v.kk
  simp only [D0,r,Nat.cast_mul];constructor <;> field_simp [v.gs_pos.ne',v.ls_pos.ne',hk] <;> ring
theorem holomorphic_threshold {k N:ℕ} [NeZero k] (v:Data k N) (n:ℕ):
    D0 v.gs v.ls n*(v.R/2)=((k*n:ℕ):ℝ)/2 ∧
    Module.finrank ℂ (ABJM.homogeneousInvariants k (k*n))=(k*n+3).choose 3:=by
  refine ⟨(d0_kk v n).2,?_⟩
  rw [ABJM.orbifold_holomorphic_hilbert_function,if_pos (dvd_mul_right k n)]
end AdS4CFT3.TypeIIAScales
#print axioms AdS4CFT3.TypeIIAScales.weak_window
#print axioms AdS4CFT3.TypeIIAScales.holomorphic_threshold
