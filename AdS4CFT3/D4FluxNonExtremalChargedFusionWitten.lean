import AdS4CFT3.D4FluxChargedFusionTriangle
import AdS4CFT3.D4FluxChargedQuadrupoleTower

/-! # Full leading normalized three-point coupling at the first charged KK fusion edge

For the three polarized fields Xₐ, Y_b and V†_(a+b), both independent
positive charges are allowed whenever k|a and k|b. Standard quantization
is valid for a,b≥2, odd as well as even. The interaction is non-extremal:
at the contact integral the three triangle exponents are a/2,b/2,1.
Inputs are the quadratic and cubic BZ 11d coefficients and the usual
AdS₄ separated-point contact formula. Combine them with the independently
computed lens wave integrals. Γ((a+b)/2) cancels against the normalized
outgoing leg, so the expression has no spurious contact poles. -/
noncomputable section
namespace AdS4CFT3.D4FluxNonExtremalChargedFusionWitten
open Real Gravity
open D4FluxChargedFusionTriangle (cin cout unitAngular in_pos out_pos unit_squared)
open D4FluxChargedQuadrupoleTower (piVol kernel kernel_pos)
open D4FluxKKTraceFluxScalarMixing (kinetic active)
def dim (a:ℝ):ℝ:=a/2+1
def out (a b:ℝ):ℝ:=(a+b)/2
def vertex (a b:ℝ):ℝ:=
  let x:=dim a
  let y:=dim b
  let t:=out a b
  let s:=x+y+t
  6*((y+t-x)/(2*x+2))*((x+t-y)/(2*y+2))*((x+y-t)/(2*t+2))*
    (s+2)*(s^2-1)*(s^2-9)
theorem triangle (a b:ℝ):
    dim a+dim b-out a b=2 ∧out a b+dim a-dim b=a ∧out a b+dim b-dim a=b :=by
  unfold dim out;exact ⟨by ring,by ring,by ring⟩
theorem triangle_strict {a b:ℝ} (A:2≤a) (B:2≤b):
    0<vertex a b ∧2≤dim a ∧2≤dim b ∧2≤out a b:=by
  have X:2≤dim a:=by unfold dim;linarith
  have Y:2≤dim b:=by unfold dim;linarith
  have T:2≤out a b:=by unfold out;linarith
  have P:0<dim b+out a b-dim a:=by rw [add_comm (dim b), (triangle a b).2.2];linarith
  have Q:0<dim a+out a b-dim b:=by rw [add_comm (dim a), (triangle a b).2.1];linarith
  have S:0<dim a+dim b-out a b:=by rw [(triangle a b).1];norm_num
  let d:=dim a+dim b+out a b
  have H:6≤d:=by dsimp [d];linarith
  have square:36≤d^2:=by nlinarith [mul_nonneg (show 0≤d-6 by linarith) (show 0≤d+6 by linarith)]
  refine ⟨?_,X,Y,T⟩;change 0<6*_*_*_*(d+2)*(d^2-1)*(d^2-9)
  have p:0<d^2-1:=by linarith
  have q:0<d^2-9:=by linarith
  positivity
def radial (a b:ℝ):ℝ:=piVol/2 * Gamma (out a b-1/2)*Gamma (a/2)*Gamma (b/2)/
    (Gamma (dim a)*Gamma (dim b)*Gamma (out a b))
theorem gamma {a b:ℝ} (A:2≤a) (B:2≤b):
    kernel (out a b)*radial a b=(2*out a b-3)/(a*b) :=by
  have T:= (triangle_strict A B).2.2.2
  have U:0<out a b-3/2:=by linarith
  have X:0<a/2:=by linarith
  have Y:0<b/2:=by linarith
  have a0:Gamma (a/2)≠0:=(Gamma_pos_of_pos X).ne'
  have b0:Gamma (b/2)≠0:=(Gamma_pos_of_pos Y).ne'
  have t0:Gamma (out a b)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have m0:Gamma (out a b-3/2)≠0:=(Gamma_pos_of_pos U).ne'
  have W:piVol≠0:=(rpow_pos_of_pos pi_pos _).ne'
  have shift:Gamma (out a b-1/2)=(out a b-3/2)*Gamma (out a b-3/2):=by
    rw [show out a b-1/2=(out a b-3/2)+1 by ring,Gamma_add_one U.ne']
  rw [kernel,radial,dim,dim,Gamma_add_one X.ne',Gamma_add_one Y.ne',shift]
  generalize hM:Gamma (out a b-3/2)=m at m0 ⊢
  field_simp [a0,b0,t0,m0,W,(show a≠0 by linarith),(show b≠0 by linarith)] <;>ring
def leg (P K w d:ℝ):ℝ:=kernel d/sqrt (P*K*w*(2*d-3)*kernel d)
theorem leg_sq {P K w d:ℝ} (p:0<P) (q:0<K) (h:0<w) (D:2≤d):
    leg P K w d^2=kernel d/(P*K*w*(2*d-3)) :=by
  have c:=kernel_pos D;have l:0<2*d-3:=by linarith
  rw [leg,div_pow,sq_sqrt (by positivity)];field_simp [p.ne',q.ne',h.ne',l.ne',c.ne'] <;>ring
def coefficient (P:ℝ) (a b:ℕ):ℝ:=
  2*P*vertex a b*cin (a+b)*leg P (kinetic (a+2)) (cin a) (dim a)*
    leg P (kinetic (b+2)) (cin b) (dim b)*leg P (kinetic (a+b)) (cout (a+b)) (out a b)*radial a b
def reduced (a b:ℕ):ℝ:=
  4*(vertex a b)^2*(unitAngular a b)^2*kernel (dim a)*kernel (dim b)*(2*out a b-3)/
    (((a:ℝ)*b)^2*kinetic (a+2)*kinetic (b+2)*kinetic (a+b)*
      (2*dim a-3)*(2*dim b-3)*kernel (out a b))
theorem squared {P:ℝ} (H:0<P) {a b:ℕ} (A:2≤a) (B:2≤b):
    coefficient P a b^2=reduced a b/P :=by
  have A':2≤(a:ℝ):=by exact_mod_cast A
  have B':2≤(b:ℝ):=by exact_mod_cast B
  obtain ⟨_,X,Y,T⟩:=triangle_strict A' B'
  have K:0<kinetic (a+2):=(active _).mpr (by omega)
  have J:0<kinetic (b+2):=(active _).mpr (by omega)
  have L:0<kinetic (a+b):=(active _).mpr (by omega)
  have cx:=kernel_pos X;have cy:=kernel_pos Y;have ct:=kernel_pos T
  have lx:0<2*dim a-3:=by linarith
  have ly:0<2*dim b-3:=by linarith
  have lt:0<2*out a b-3:=by linarith
  have h:radial a b=((2*out a b-3)/((a:ℝ)*b))/kernel (out a b):=by
    apply (eq_div_iff ct.ne').mpr;rw [mul_comm,gamma A' B']
  unfold coefficient reduced
  simp only [mul_pow,leg_sq H K (in_pos a) X,leg_sq H J (in_pos b) Y,leg_sq H L (out_pos _) T,
    unit_squared,h,div_pow]
  field_simp [H.ne',K.ne',J.ne',L.ne',(in_pos a).ne',(in_pos b).ne',(out_pos _).ne',
    lx.ne',ly.ne',lt.ne',ct.ne',(show (a:ℝ)≠0 by linarith),(show (b:ℝ)≠0 by linarith)] <;>ring
theorem quantized {N k a b:ℕ} (K:0<k) (Npos:0<N) (A:2≤a) (B:2≤b)
    {R ell:ℝ} (r:0<R) (e:0<ell) (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N):
    coefficient (D4FluxChargedQuadrupoleCubic.actionScale (R/2) (reducedNewton ell R k)) a b^2=
      2*π*reduced a b/(81*sqrt (2*(k:ℝ)*(N:ℝ)^3)) :=by
  rw [D4FluxChargedQuadrupoleCubic.scale_flux K r e F,squared (by positivity) A B]
  have S:0<sqrt (2*(k:ℝ)*(N:ℝ)^3):=by positivity
  field_simp [pi_ne_zero,S.ne'] <;>ring
end AdS4CFT3.D4FluxNonExtremalChargedFusionWitten
#print axioms AdS4CFT3.D4FluxNonExtremalChargedFusionWitten.gamma
#print axioms AdS4CFT3.D4FluxNonExtremalChargedFusionWitten.quantized
