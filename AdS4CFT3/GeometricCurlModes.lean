import AdS4CFT3.RoundCoframe
import AdS4CFT3.VectorAngular
/-! # True exterior curl acting on S³ angular one-form fields
The body-frame components are realized by actual one-forms, not by a prescribed
ladder matrix. Negative ⋆d orientation makes invariant forms have eigenvalue 2. -/
noncomputable section
namespace AdS4CFT3.OneLoop.Frame
open Complex Matrix
def vectorBasis : Fin 3 → Fin 3 → ℂ :=
  ![![1,-I,0],![0,0,1],![-1,-I,0]]
def polarCart (t : Fin 3) (f : H → ℂ) (j : Fin 3) (q : H) : ℂ := vectorBasis t j*f q
def polarForm (t : Fin 3) (f : H → ℂ) := fromCart (polarCart t f)
def basisMix (a b c : ℂ) : Fin 3 → ℂ := ![a-c,-I*(a+c),b]
private theorem E_const (c : ℂ) {f:H → ℂ} {q:H} (hf:DifferentiableAt ℝ f q) (i:Fin 3) :
    E i (fun p => c*f p) q=c*E i f q := by
  unfold E;rw [(hf.hasFDerivAt.const_mul c).fderiv];simp
theorem polar_curl (t : Fin 3) {q : H} (hq : ‖q‖=1) {f:H → ℂ} (hf : DifferentiableAt ℝ f q) :
    geoCurl (polarForm t f) q=cartCurl (fun j => vectorBasis t j*f q)
      (fun i j => vectorBasis t j*E i f q) := by
  have hq0 : q≠0 := by intro e;simp [e] at hq
  unfold polarForm polarCart
  rw [fromCart_curl (A:=fun j p => vectorBasis t j*f p) hq0 (fun j => hf.const_mul (vectorBasis t j))]
  simp only [E_const _ hf]
theorem mode_diff (x y:ℂ) (r s : ℕ) (q:H) : DifferentiableAt ℝ (mode x y r s) q :=
  ((aCL x y).differentiableAt.pow r).mul ((bCL x y).differentiableAt.pow s)
theorem curl_on_modes (x y : ℂ) (r s : ℕ) {q : H} (hq : ‖q‖=1) :
    let f:=mode x y r s
    let lo:=(r:ℂ)*mode x y (r-1) (s+1) q
    let hi:=(s:ℂ)*mode x y (r+1) (s-1) q
    geoCurl (polarForm 0 f) q=basisMix ((2-(r:ℂ)+s)*f q) (2*lo) 0 ∧
    geoCurl (polarForm 1 f) q=basisMix hi (2*f q) lo ∧
    geoCurl (polarForm 2 f) q=basisMix 0 (2*hi) ((2+(r:ℂ)-s)*f q) := by
  dsimp only
  obtain ⟨hx,hy,hz⟩:=mode_ladders x y r s q
  simp only [polar_curl _ hq (mode_diff ..)]
  constructor
  · funext j;fin_cases j <;> simp [cartCurl,vectorBasis,basisMix,hx,hy,hz] <;>
      ring_nf <;> simp [I_sq] <;> ring
  constructor
  · funext j;fin_cases j <;> simp [cartCurl,vectorBasis,basisMix,hx,hy,hz] <;>
      ring_nf <;> simp [I_sq] <;> ring
  · funext j;fin_cases j <;> simp [cartCurl,vectorBasis,basisMix,hx,hy,hz] <;>
      ring_nf <;> simp [I_sq] <;> ring
#print axioms curl_on_modes
end AdS4CFT3.OneLoop.Frame
