import AdS4CFT3.TwistedQuadrature
/-! # Evaluating the full leading magnetic-index functional
The asymptotic field-theory input is (2.88) of arXiv:1511.04085, the
continuum expression *before* the saddle integral. We retain both endpoint
Y integrals from the Bethe Jacobian. Dropping those terms would give an
incorrect nonsymmetric function. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Charges
def gp (s π' x:ℝ):ℝ:=x^2/2-s*π'*x+π'^2/3
def bulkKernel (D n:Charges)(v:ℝ):ℝ:=2*Real.pi^2/3+
  (n.a-1)*gp (-1) Real.pi (v-D.a)+(n.b-1)*gp (-1) Real.pi (v-D.b)+
  (n.c-1)*gp 1 Real.pi (v+D.c)+(n.d-1)*gp 1 Real.pi (v+D.d)
def lin (D n:Charges):ℝ:=(n.a-1)*(Real.pi-D.a)+(n.b-1)*(Real.pi-D.b)+
  (n.c-1)*(D.c-Real.pi)+(n.d-1)*(D.d-Real.pi)
def con (D n:Charges):ℝ:=bulkKernel D n 0
theorem kernel_density_polynomial (D n:Charges)(hn:n.sum=2)(r w:ℝ)(hr:r≠0):
    r^2*bulkKernel D n (w/r) = -w^2+lin D n*r*w+con D n*r^2:=by
  have hd:n.d=2-n.a-n.b-n.c:=by unfold sum at hn;linarith
  unfold con bulkKernel gp lin;rw [hd];field_simp [hr] <;>ring
/-- This polynomial moment representation is equivalent to the original
ρ²-weighted kernel by kernel_density_polynomial. Each moment is a weighted
integral over all three physical eigenvalue intervals. -/
def onShell (D n:Charges)(μ:ℝ):ℝ:=
  -(-ww D μ+lin D n*rwMom D μ+con D n*rr D μ+n.a*rtMom D μ+n.c*ltMom D μ)
def weighted (D n:Charges):ℝ:=n.a/D.a+n.b/D.b+n.c/D.c+n.d/D.d
set_option maxHeartbeats 3500000 in
theorem index_before_normalization {D n:Charges}(H:D.positive)(hs:D.sum=2*Real.pi)
    (hn:n.sum=2)(μ:ℝ):onShell D n μ= -(μ^3/(6*D.prod))*weighted D n:=by
  have hpi:Real.pi=D.sum/2:=by linarith
  have hflux:n.d=2-n.a-n.b-n.c:=by unfold sum at hn;linarith
  obtain ⟨ha,hb,hc,hd⟩:=H
  have HP:D.positive:=⟨ha,hb,hc,hd⟩
  let K:=boxDen D
  have hK:K≠0:=by dsimp [K,boxDen];positivity
  obtain ⟨hA,hB,hC⟩:=forms_scaled HP μ
  obtain ⟨hL,hR⟩:=tails_scaled HP μ
  have A:Aform D μ=μ^3*(D.a*D.b*(D.a+D.d))/K:=(eq_div_iff hK).2 (by simpa [K,mul_comm] using hA)
  have B:Bform D μ=μ^3*(D.a*D.c*(D.b+D.d))/K:=(eq_div_iff hK).2 (by simpa [K,mul_comm] using hB)
  have C:Cform D μ=μ^3*(D.c*D.d*(D.b+D.c))/K:=(eq_div_iff hK).2 (by simpa [K,mul_comm] using hC)
  have YL:ltMom D μ=μ^3*D.a*D.b^2*(D.a+D.c)*(D.a+D.d)*(D.d-D.c)/(6*D.c*K):=
    (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hc.ne') hK)).2 (by rw [mul_comm];exact hL)
  have YR:rtMom D μ=μ^3*D.c*D.d^2*(D.a+D.c)*(D.b+D.c)*(D.b-D.a)/(6*D.a*K):=
    (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hK)).2 (by rw [mul_comm];exact hR)
  rw [onShell,ww_eval,rw_eval,rr_eval,A,B,C,YR,YL]
  unfold lin con bulkKernel gp weighted Charges.prod;rw [hpi,hflux];unfold sum
  field_simp [ha.ne',hb.ne',hc.ne',hd.ne',hK];dsimp only [K,boxDen];ring
def leadingIndex (D n:Charges)(N:ℕ):ℝ:= (N:ℝ)*Real.sqrt N*onShell D n (Real.sqrt (2*D.prod))
theorem twisted_index {D n:Charges}(H:D.positive)(hs:D.sum=2*Real.pi)(hn:n.sum=2)(N:ℕ):
    leadingIndex D n N= -(N:ℝ)*Real.sqrt N/3*Real.sqrt (2*D.prod)*weighted D n:=by
  have hp:0<D.prod:=by obtain ⟨ha,hb,hc,hd⟩:=H;unfold prod;positivity
  unfold leadingIndex;rw [index_before_normalization H hs hn]
  rw [show Real.sqrt (2*D.prod)^3=(2*D.prod)*Real.sqrt (2*D.prod) by
    rw [pow_succ,Real.sq_sqrt (by positivity)]]
  field_simp [hp.ne'] <;>ring
#print axioms index_before_normalization
#print axioms twisted_index
end AdS4CFT3.Twisted
