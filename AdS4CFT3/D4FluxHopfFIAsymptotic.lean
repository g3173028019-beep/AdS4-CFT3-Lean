import AdS4CFT3.D4FluxHopfCurrentNormalization

/-! # Comparing independent current normalizations at fixed level and large rank

Separate the 11d flux computation from the boundary input: an unsmeared
finite-rank FI Hessian with a proved limit. At each rank the Planck length
and internal sphere radius may differ. The only hypothesis about them is
their genuine M2 flux equation (and positivity). The normalized difference
goes to zero and the unscaled *ratio* goes to one; no equality of finite
rank current correlation functions, or a rate for the subleading error,
is claimed. -/
noncomputable section
namespace AdS4CFT3.D4FluxHopfFIAsymptotic
open Real Filter Gravity
open scoped Topology
open D4FluxHopfCurrentNormalization (tau CJ totalInv)
def growth (n:ℕ):ℝ:=(n:ℝ)*sqrt n
def tauLeading (k:ℕ):ℝ:=16*sqrt (2*(k:ℝ))/(3*π*(k:ℝ)^2)
def bulk (k:ℕ) (R ell:ℕ→ℝ) (n:ℕ):ℝ:=tau (totalInv (reducedNewton (ell n) (R n) k) (R n) k)
def position (k:ℕ) (R ell:ℕ→ℝ) (n:ℕ):ℝ:=CJ (totalInv (reducedNewton (ell n) (R n) k) (R n) k)
structure backgrounds (k:ℕ) (R ell:ℕ→ℝ):Prop where
  radius:∀n,0<n→0<R n
  planck:∀n,0<n→0<ell n
  flux:∀n,0<n→(6/R n)*((R n)^7*unitLensVolume k)=(2*π*ell n)^6*n
theorem root_factor (k N:ℕ):sqrt (2*(k:ℝ)*(N:ℝ)^3)=sqrt (2*(k:ℝ))*growth N :=by
  have p:0≤(N:ℝ):=by positivity
  rw [sqrt_mul (by positivity:0≤2*(k:ℝ)),show (N:ℝ)^3=(N:ℝ)^2*N by ring,sqrt_mul (sq_nonneg _),sqrt_sq p];rfl
theorem classical {k:ℕ} (K:0<k) {R ell:ℕ→ℝ} (H:backgrounds k R ell) (n:ℕ) (N:0<n):
    bulk k R ell n=tauLeading k*growth n :=by
  rw [bulk,(D4FluxHopfCurrentNormalization.two_point K (H.radius n N) (H.planck n N) (H.flux n N)).2,root_factor]
  unfold tauLeading;ring
theorem nonzero_growth (n:ℕ)(N:0<n):growth n≠0:=by unfold growth;positivity
theorem positive_leading {k:ℕ} (K:0<k):0<tauLeading k:=by unfold tauLeading;positivity
theorem bulk_limit {k:ℕ} (K:0<k) {R ell:ℕ→ℝ} (H:backgrounds k R ell):
    Tendsto (fun n=>bulk k R ell n/growth n) atTop (𝓝 (tauLeading k)) :=by
  apply tendsto_const_nhds.congr';filter_upwards [eventually_gt_atTop 0] with n N
  rw [classical K H n N,mul_div_cancel_right₀ _ (nonzero_growth n N)]
theorem match_tau {k:ℕ} (K:0<k) {R ell:ℕ→ℝ} (H:backgrounds k R ell) (FI:ℕ→ℝ)
    (ward:Tendsto (fun n=>FI n/growth n) atTop (𝓝 (tauLeading k))):
    Tendsto (fun n=>(FI n-bulk k R ell n)/growth n) atTop (𝓝 0) ∧
    Tendsto (fun n=>FI n/bulk k R ell n) atTop (𝓝 1) :=by
  have B:=bulk_limit K H
  constructor
  · simpa only [sub_div,sub_self] using ward.sub B
  · have h:=(ward.div B (positive_leading K).ne')
    rw [div_self (positive_leading K).ne'] at h
    apply h.congr';filter_upwards [eventually_gt_atTop 0] with n N
    exact div_div_div_cancel_right₀ (nonzero_growth n N) _ _
theorem match_position {k:ℕ} (K:0<k) {R ell:ℕ→ℝ} (H:backgrounds k R ell) (J:ℕ→ℝ)
    (ward:Tendsto (fun n=>(4*π^2*J n)/growth n) atTop (𝓝 (tauLeading k))):
    Tendsto (fun n=>(J n-position k R ell n)/growth n) atTop (𝓝 0) ∧
    Tendsto (fun n=>J n/position k R ell n) atTop (𝓝 1) :=by
  have h:=match_tau K H (fun n=>4*π^2*J n) ward
  constructor
  · have l:=h.1.div_const (4*π^2);rw [zero_div] at l
    apply l.congr;intro n;unfold bulk tau position
    have p:=pi_ne_zero
    field_simp <;>ring
  · apply h.2.congr;intro n;unfold bulk tau position
    exact mul_div_mul_left _ _ (by positivity)
end AdS4CFT3.D4FluxHopfFIAsymptotic
#print axioms AdS4CFT3.D4FluxHopfFIAsymptotic.match_position
