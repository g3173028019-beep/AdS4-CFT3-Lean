import AdS4CFT3.ThermalHairPolarExteriorPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# A uniform ultraviolet remainder follows from the genuine geometric rates

The limiting five-by-five BF Jordan generator is independent of
frequency. The exact normalized Euler generator is rational in seven
real-background coefficients and quadratic in z. Its derivative at the
AdS point, together with the physical O(1/r) geometry, gives a common
O(1/r) bound in operator norm for all z in a bounded disk. No uniform
asymptotic solution estimates are assumed. The two scalar rows exclude
the undamped conformal boundary metric component identically.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Asymptotics
open scoped Topology

/-- (1/r,D,S/r²,Z/r,rφ′,V′,V″). -/
abbrev Geo := Fin 7→ℂ
def ads : Geo:=![0,1,1,2,0,0,-(9/4)]
def unJordan (y : Cell) : Cell:=pack (y 0) (y 1) (y 2-y 0/2) (y 3) (y 4-(3/2)*y 3)
def jordan (y : Cell) : Cell:=pack (y 0) (y 1) (y 2+y 0/2) (y 3) (y 4+(3/2)*y 3)
def damp (y : Cell) : Cell:=pack (-y 0) (-2*y 1) 0 (-(3/2)*y 3+y 4) (-(3/2)*y 4)

def eulerC (q : Geo) (γ lam z : ℂ) (u : Cell) :=
  ((2*z^2*q 0^2/q 2+q 1*(lam+2)*q 0^2)*u 2+
    (q 2*(1-γ*q 4^2)-lam*q 1*q 0^2/2)*u 0-z*q 0*u 1-
    (2*γ*q 1*q 5-4*γ*q 2*q 4)*u 3+2*γ*q 4*u 4)/q 3
def euler (q : Geo) (γ lam z : ℂ) (u : Cell) : Cell :=
  let C:=eulerC q γ lam z u
  pack (z*q 0/q 2*u 1+2*C+4*γ*q 4*u 3-q 3/q 2*u 0)
    (z*q 0/q 2*(u 0+2*u 2)-q 3/q 2*u 1) C (u 4/q 2)
    ((z^2*q 0^2/q 2+q 1*(lam*q 0^2+q 6)+4*γ*q 2*q 4^2)*u 3-(q 4*q 3-q 1*q 5)*u 0-3*u 4)
def residual (q : Geo) (γ lam z : ℂ) (y : Cell) : Cell :=
  jordan (euler q γ lam z (unJordan y))-damp y

set_option maxHeartbeats 850000 in
theorem ultraviolet_fixed (γ lam z : ℂ) (y : Cell) : residual ads γ lam z y=0 := by
  funext i;fin_cases i <;> dsimp [residual,ads,jordan,unJordan,euler,eulerC,damp,pack] <;> ring

set_option maxHeartbeats 850000 in
theorem scalar_screen (q : Geo) (γ lam z : ℂ) (y : Cell) :
    residual q γ lam z y 3=residual q γ lam z (pack (y 0) 0 0 (y 3) (y 4)) 3 ∧
    residual q γ lam z y 4=residual q γ lam z (pack (y 0) 0 0 (y 3) (y 4)) 4 := by
  constructor <;> simp [residual,euler,jordan,unJordan,damp,pack]

def normalized (r d s Z p b u : ℂ) : Geo := ![r⁻¹,d,s/r^2,Z/r,r*p,b,u]
def unscale (r : ℂ) (v : Cell) : Cell:=pack (v 0) (v 1) (v 2) (v 3) (r^3*v 4)
def jetScale (r : ℂ) (w dw : Cell) : Cell:=
  pack (r*dw 0) (r*dw 1) (r*dw 2) (r*dw 3) (dw 4/r^2-3*w 4/r^3)

set_option maxHeartbeats 1100000 in
theorem genuine_euler_remainder {r s Z : ℂ} (rn : r≠0) (sn : s≠0) (nz : Z≠0) (d p B U γ lam z : ℂ) (y : Cell) :
    let w:=unscale r (unJordan y)
    jordan (jetScale r w (polynomialVelocity r d s Z p B U γ lam z w))-damp y=
      residual (normalized r d s Z p B U) γ lam z y := by
  funext i;fin_cases i <;> dsimp [jetScale,unscale,unJordan,jordan,damp,normalized,residual,euler,eulerC,pack,polynomialVelocity,hamiltonLoad] <;>
    field_simp [rn,sn,nz] <;> ring

def resLinear (q : Geo) (γ lam z : ℂ) : Cell→ₗ[ℂ]Cell where
  toFun:=residual q γ lam z
  map_add' v w:=by funext i;fin_cases i <;> dsimp [residual,euler,eulerC,unJordan,jordan,damp,pack] <;> ring
  map_smul' c v:=by funext i;fin_cases i <;> dsimp [residual,euler,eulerC,unJordan,jordan,damp,pack] <;> ring

theorem sampled_remainder (q : Geo) (γ lam z : ℂ) (y : Cell) :
    residual q γ lam z y=∑i : Fin 3,weights z i • residual q γ lam (samplePt i) y := by
  rw [Fin.sum_univ_three];funext i;fin_cases i <;> dsimp [residual,euler,eulerC,jordan,unJordan,damp,pack,weights,samplePt] <;> ring

theorem geometry_differential (γ lam z : ℂ) (v : Cell) : DifferentiableAt ℂ (fun q=>residual q γ lam z v) ads := by
  have p2:ads 2≠0:=by norm_num [ads]
  have p3:ads 3≠0:=by norm_num [ads]
  apply differentiableAt_pi.mpr;intro i;fin_cases i <;> dsimp [residual,euler,eulerC,jordan,unJordan,damp,pack] <;>
    fun_prop (disch:=first | assumption | norm_num [ads])

theorem single_column_tail (γ lam z : ℂ) (v : Cell) {q : ℝ→Geo} (limit : Tendsto q atTop (𝓝 ads))
    {K : ℝ} (k : 0≤K) (rate : ∀ᶠ r in atTop,‖q r-ads‖≤K/r) :
    ∃ M : ℝ,0≤M ∧ ∀ᶠ r in atTop,‖residual (q r) γ lam z v‖≤M/r := by
  obtain ⟨L,lp,s⟩:=Asymptotics.isBigO_iff'.mp (geometry_differential γ lam z v).isBigO_sub
  refine ⟨L*K,mul_nonneg lp.le k,?_⟩
  filter_upwards [limit.eventually s,rate] with r h e
  have zero:=ultraviolet_fixed γ lam z v
  simp only [zero,sub_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_left e lp.le).trans_eq (by ring))

set_option maxHeartbeats 1000000 in
theorem five_column_bound (L : Cell→ₗ[ℂ]Cell) (B : Fin 5→ℝ) {r : ℝ} (rp : 0<r)
    (bp : ∀i,0≤B i) (row : ∀i : Fin 5,‖L (Pi.single i 1)‖≤B i/r) (v : Cell) :
    ‖L v‖≤((∑i : Fin 5,B i)/r)*‖v‖ := by
  have e:(∑i : Fin 5,v i • Pi.single i (1:ℂ):Cell)=v:=by funext j;simp [Pi.single_apply]
  have dec:L v=∑i : Fin 5,v i • L (Pi.single i 1):=by
    simpa only [map_sum,map_smul] using (congrArg (fun w : Cell=>L w) e).symm
  calc ‖L v‖=‖∑i : Fin 5,v i • L (Pi.single i 1)‖:=congrArg norm dec
       _≤∑i : Fin 5,‖v i • L (Pi.single i 1)‖:=norm_sum_le ..
       _≤∑i : Fin 5,(B i/r)*‖v‖:=by
         apply Finset.sum_le_sum;intro i _
         rw [norm_smul,mul_comm]
         exact mul_le_mul (row i) (norm_le_pi_norm v i) (norm_nonneg _) (div_nonneg (bp i) rp.le)
       _= _:=by simp [div_eq_mul_inv,Finset.sum_mul]

theorem all_column_tail (γ lam z : ℂ) {q : ℝ→Geo} (limit : Tendsto q atTop (𝓝 ads))
    {K : ℝ} (k : 0≤K) (rate : ∀ᶠ r in atTop,‖q r-ads‖≤K/r) :
    ∃ M : ℝ,0≤M ∧ ∀ᶠ r in atTop,∀v : Cell,‖residual (q r) γ lam z v‖≤(M/r)*‖v‖ := by
  choose B bp h using fun i : Fin 5=>single_column_tail γ lam z (Pi.single i 1) limit k rate
  refine ⟨∑i : Fin 5,B i,Finset.sum_nonneg (fun i _=>bp i),?_⟩
  filter_upwards [Filter.eventually_all.mpr h,eventually_gt_atTop (0:ℝ)] with r row rp;intro v
  exact five_column_bound (resLinear (q r) γ lam z) B rp bp row v

theorem true_uv_common_envelope (γ lam : ℂ) {q : ℝ→Geo} (limit : Tendsto q atTop (𝓝 ads))
    {K : ℝ} (k : 0≤K) (rate : ∀ᶠ r in atTop,‖q r-ads‖≤K/r) (T : ℝ) :
    ∃ M : ℝ,0≤M ∧ ∀ᶠ r in atTop,∀z : ℂ,‖z‖≤T → ∀v : Cell,‖residual (q r) γ lam z v‖≤(M/r)*‖v‖ := by
  let f:=fun z r v=>residual (q r) γ lam z v
  have point (i : Fin 3) : ∃M : ℝ,0≤M ∧ ∀ᶠ r in atTop,∀v : Cell,‖f (samplePt i) r v‖≤M*r⁻¹*‖v‖:=by
    obtain ⟨M,m,w⟩:=all_column_tail γ lam (samplePt i) limit k rate
    exact ⟨M,m,w.mono (fun r hr v=>by simpa [f,div_eq_mul_inv] using hr v)⟩
  obtain ⟨M,m,w⟩:=uniform_tail_of_three (s:=fun r : ℝ=>r⁻¹) T f (fun z r v=>sampled_remainder (q r) γ lam z v)
    ((eventually_ge_atTop (0:ℝ)).mono (fun _ h=>inv_nonneg.mpr h)) point
  exact ⟨M,m,w.mono (fun r hr z h v=>by simpa [f,div_eq_mul_inv] using hr z h v)⟩

#print axioms genuine_euler_remainder
#print axioms true_uv_common_envelope
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
