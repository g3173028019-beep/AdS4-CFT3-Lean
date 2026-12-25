import AdS4CFT3.BulkScalarBoundarySymplectic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import AdS4CFT3.BulkScalarLogBFAnomaly

/-!
# Local maximal flux-free scalar boundary conditions for a single mode

Away from degenerate dimensions the UV KG form is a nonzero multiple
of the real area form dα∧dβ. A nonzero linear space of admissible
variations has zero flux iff it is Dirichlet or a full Robin line;
Neumann is Robin slope zero. The result is stated for this two-real-
coefficient local extension problem, not as a classification of
nonlocal boundary dynamics or multi-field self-adjoint extensions.
At BF the logarithmic indicial solution restores the conjugate pair and
the Robin coefficient runs affinely with the subtraction scale.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.ScalarBoundaryPair
open ScalarLogBF

def isotropic (S : Submodule ℝ Coeff) := ∀u∈S,∀v∈S,det u v=0
def dirichlet (S : Submodule ℝ Coeff) := ∀x:Coeff,x∈S ↔ x.1=0
def robin (S : Submodule ℝ Coeff) (k : ℝ) := ∀x:Coeff,x∈S ↔ x.2=k*x.1

theorem boundary_lines (S : Submodule ℝ Coeff) (active : ∃u∈S,u≠0) :
    isotropic S ↔ dirichlet S ∨ ∃k,robin S k := by
  constructor
  · intro iso
    obtain ⟨u,hu,un⟩:=active
    by_cases uz : u.1=0
    · left; have v : u.2≠0 := by
        intro v; apply un; ext <;> simp [uz,v]
      intro x; constructor
      · intro h; have H:=iso u hu x h; unfold det at H
        rw [uz,zero_mul,zero_sub,neg_eq_zero] at H
        exact (mul_eq_zero.mp H).resolve_left v
      · intro h
        have eq : (x.2/u.2) • u=x := by
          apply Prod.ext
          · change (x.2/u.2)*u.1=x.1; rw [uz,h]; ring
          · change x.2/u.2*u.2=x.2; exact div_mul_cancel₀ _ v
        exact eq ▸ S.smul_mem (x.2/u.2) hu
    · right; refine ⟨u.2/u.1,?_⟩; intro x; constructor
      · intro h; have H:=iso u hu x h; unfold det at H; field_simp [uz]; linarith
      · intro h
        have eq : (x.1/u.1) • u=x := by
          apply Prod.ext
          · exact div_mul_cancel₀ _ uz
          · change (x.1/u.1)*u.2=x.2; rw [h]; ring
        exact eq ▸ S.smul_mem (x.1/u.1) hu
  · rintro (H|⟨k,H⟩) u hu v hv
    · simp [det,(H u).mp hu,(H v).mp hv]
    · unfold det; rw [(H u).mp hu,(H v).mp hv]; ring

theorem smooth_reflecting {S : Submodule ℝ Coeff} (iso : isotropic S) (L : ℝ) {p : ℝ} (D : 1/2<p)
    {a b : Coeff} (A : a∈S) (B : b∈S) {u v : ℝ→ℝ} (U : ContDiff ℝ 1 u) (V : ContDiff ℝ 1 v) :
    Tendsto (fun z=>radialFlux L z (actual p a u z) (actual p b v z)) (𝓝[>] 0) (𝓝 0) := by
  simpa [iso a A b B] using smooth_UV_flux L D a b U V

/-- Scaling z -> c z multiplies the two boundary coefficients with
different dimensions. In the open window a generic Robin parameter is
not a conformal fixed boundary condition. -/
def rescaled (p c : ℝ) (a : Coeff) : Coeff := (c^p*a.1,c^(3-p)*a.2)
theorem power_robin_scaling (p k : ℝ) {c : ℝ} (cp : 0<c) (a : Coeff) (H : a.2=k*a.1) :
    (rescaled p c a).2=c^(3-2*p)*k*(rescaled p c a).1 := by
  unfold rescaled; dsimp only []; rw [H]
  have E : c^(3-p)=c^(3-2*p)*c^p := by rw [←rpow_add cp]; congr 1; ring
  rw [E]; ring

theorem running_nonfixed {p : ℝ} (slow : p<3/2) {c : ℝ} (dil : 1<c) {k : ℝ} (nz : k≠0) :
    c^(3-2*p)*k≠k := by
  have growth : 1<c^(3-2*p) := Real.one_lt_rpow dil (by linarith)
  intro h; have H : (c^(3-2*p)-1)*k=0 := by linarith
  exact (sub_ne_zero.mpr growth.ne') ((mul_eq_zero.mp H).resolve_right nz)

def logJet (ell : ℝ) (a : Coeff) (z : ℝ) : Jet :=
  (z*sqrt z*profile a.1 a.2 ell z,sqrt z*((3/2)*profile a.1 a.2 ell z+a.1))

theorem log_jet_actual (ell : ℝ) (a : Coeff) {z : ℝ} (zp : 0<z) :
    HasDerivAt (fun t=>(logJet ell a t).1) (logJet ell a z).2 z := by
  apply (((hasDerivAt_id' z).fun_mul (hasDerivAt_sqrt zp.ne')).fun_mul
    (profile_jet a.1 a.2 ell zp)).congr_deriv
  change _=sqrt z*((3/2)*profile a.1 a.2 ell z+a.1)
  field_simp [zp.ne',(sqrt_pos.mpr zp).ne']; ring_nf; rw [sq_sqrt zp.le]; ring

theorem log_flux (L ell : ℝ) (a b : Coeff) {z : ℝ} (zp : 0<z) :
    radialFlux L z (logJet ell a z) (logJet ell b z)= -L^2*det a b := by
  unfold radialFlux logJet profile det; dsimp only []
  field_simp [zp.ne']; ring_nf; rw [sq_sqrt zp.le]; ring

def renormalize (c : ℝ) (a : Coeff) : Coeff := (a.1,a.2+a.1*log c)

theorem log_coefficient_shift {ell c : ℝ} (lp : 0<ell) (cp : 0<c) (a : Coeff) :
    logJet (c*ell) (renormalize c a)=logJet ell a := by
  funext z; unfold renormalize logJet; dsimp only []; rw [profile_rescale _ _ lp cp]

theorem log_scale_symplectic (c : ℝ) (a b : Coeff) : det (renormalize c a) (renormalize c b)=det a b := by
  unfold det renormalize; dsimp only []; ring

theorem log_robin_runs (k c : ℝ) (a : Coeff) (H : a.2=k*a.1) :
    (renormalize c a).2=(k+log c)*(renormalize c a).1 := by
  unfold renormalize; dsimp only []; rw [H]; ring

theorem log_no_fixed_finite {c : ℝ} (cp : 0<c) (C : c≠1) (k : ℝ) : k+log c≠k := by
  intro h
  have H : log c=0 := by linarith
  exact C (eq_one_of_pos_of_log_eq_zero cp H)

#print axioms boundary_lines
#print axioms log_flux
end AdS4CFT3.ScalarBoundaryPair
