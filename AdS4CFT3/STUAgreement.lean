import AdS4CFT3.STULegendre
import AdS4CFT3.Gravity
/-! # Nonlinear interacting AdS₄/CFT₃ test along the entire physical mass line
The regular Euclidean BPS solution supplies the Legendre-transformed bulk
action; the flux-quantized eleven-dimensional normalization is imported from
the independent gravity calculation. The matrix pressure and condensate came
from the original localized integral, not from this solution. -/
noncomputable section
namespace AdS4CFT3.STU
open Real Filter Set AdS4CFT3.MassGas
open scoped Topology
def action (L G m:ℝ) := (π*L^2/(2*G))*(Jren (rapid m)).re
lemma action_eq (L G m:ℝ) : action L G m=(π*L^2/(2*G))*sqrt (1+m^2) := by rw [action,fixed_mass_action,Complex.ofReal_re]
lemma action_deriv (L G m:ℝ) : HasDerivAt (action L G) ((π*L^2/(2*G))*m/sqrt (1+m^2)) m := by
  have h:=((((hasDerivAt_id' m).fun_pow 2).const_add 1).sqrt (show 1+m^2≠0 by positivity)).const_mul (π*L^2/(2*G))
  rw [show action L G=(fun y=>π*L^2/(2*G)*sqrt (1+y^2)) from funext (action_eq L G)]
  apply h.congr_deriv;dsimp;ring
lemma action_coeff {k n:ℕ} {R ell:ℝ} (hk:0<k) (hn:0<n) (hR:0<R) (he:0<ell)
  (hf:(6/R)*(R^7*Gravity.unitLensVolume k)=(2*π*ell)^6*n) :
  π*(R/2)^2/(2*Gravity.reducedNewton ell R k)=Tilt.rate k*Tilt.size n := by
  rw [Gravity.m2_classical_coefficient hk hR he hf,
    sqrt_mul (show 0≤2*(k:ℝ) by positivity),pow_succ (n:ℝ) 2,sqrt_mul (sq_nonneg _),sqrt_sq (Nat.cast_nonneg n)]
  unfold Tilt.rate Tilt.size;ring

/-- Whole real line, with both fixed-mass derivatives taken at finite rank before the limit.
The equality is asymptotic; no assertion about the subleading free energy is made. -/
theorem nonlinear_dictionary {k:ℕ} (hk:0<k) (m:ℝ) {R:ℕ→ℝ} {ell:ℝ} (he:0<ell)
  (hR:∀n,0<n→0<R n) (hf:∀n,0<n→(6/R n)*(R n^7*Gravity.unitLensVolume k)=(2*π*ell)^6*n) :
  Tendsto (fun n:ℕ=>(MassGas.free k n m-action (R n/2) (Gravity.reducedNewton ell (R n) k) m)/Tilt.size n) atTop (𝓝 0) ∧
  Tendsto (fun n:ℕ=>(deriv (MassGas.free k n) m-deriv (action (R n/2) (Gravity.reducedNewton ell (R n) k)) m)/Tilt.size n) atTop (𝓝 0) := by
  have hA:∀ᶠ n:ℕ in atTop,action (R n/2) (Gravity.reducedNewton ell (R n) k) m/Tilt.size n=Condensate.F k m ∧
      deriv (action (R n/2) (Gravity.reducedNewton ell (R n) k)) m/Tilt.size n=Condensate.G k m := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp:0<(n:ℝ):=by exact_mod_cast hn
    have hs:0<Tilt.size n:=by unfold Tilt.size;positivity
    rw [action_eq,(action_deriv _ _ _).deriv,action_coeff hk hn (hR n hn) he (hf n hn)]
    unfold Condensate.F Condensate.G;constructor <;> field_simp <;> ring
  have h₁:= (Condensate.free_limit hk m).sub ((tendsto_const_nhds (x:=Condensate.F k m)).congr' (hA.mono fun n h=>h.1.symm))
  have h₂: Tendsto (fun n:ℕ=>deriv (MassGas.free k n) m/Tilt.size n) atTop (𝓝 (Condensate.G k m)) := Condensate.physical_derivative_limit hk m
  have h₃:=h₂.sub ((tendsto_const_nhds (x:=Condensate.G k m)).congr' (hA.mono fun n h=>h.2.symm))
  simpa only [sub_self,sub_div] using And.intro h₁ h₃
end AdS4CFT3.STU
