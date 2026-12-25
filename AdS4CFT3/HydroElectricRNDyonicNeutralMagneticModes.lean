import AdS4CFT3.HydroElectricRNDyonicMHDSpectral
/-!
# Exact factorization of the neutral magnetic hydrodynamic system

At zero background electric density and chemical potential the charge
perturbation couples to transverse, not longitudinal, momentum. The
two charge/shear relaxation rates of first-order MHD can be solved
without a formal small-k ansatz. Stable real roots for large q here are
properties of that truncated constitutive equation only.
-/
noncomputable section
set_option maxHeartbeats 330000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MHD
namespace Neutral
open Data

def shearBlock (a:Data) (q d m y:ℝ):Prop:=
  (d*a.chi-q*a.sig)*m+q*a.sig*a.b*y=0 ∧
  -(a.b*a.sig)*m+(a.eta*q-a.w*d+a.sig*a.b^2)*y=0

def soundBlock (a:Data) (q d t x:ℝ):Prop:=
  d*a.eT*t+q*a.w*x=0 ∧
  a.s*t+(a.eta*q-a.w*d+a.sig*a.b^2)*x=0

theorem decouple (a:Data) (ne:a.n=0) (mu:a.μ=0) (crossN:a.nT=0) (crossE:a.eM=0)
    {q:ℝ} (qp:q≠0) (D t m x y:ℝ):
    a.system q D t m x y ↔ soundBlock a q (q*D) t x ∧ shearBlock a q (q*D) m y:=by
  unfold system soundBlock shearBlock de dn dp jx jy grad friction
  simp only [ne,mu,crossN,crossE,zero_mul,zero_div,sub_zero,add_zero,zero_add]
  constructor
  · rintro ⟨E,C,X,Y⟩;exact ⟨⟨by linear_combination (norm:=ring) q*E,by linear_combination (norm:=ring) X⟩,
      ⟨by linear_combination (norm:=ring) q*C,by linear_combination (norm:=ring) Y⟩⟩
  · rintro ⟨⟨E,X⟩,⟨C,Y⟩⟩;refine ⟨?_,?_,by linear_combination (norm:=ring) X,by linear_combination (norm:=ring) Y⟩
    · apply (mul_eq_zero.mp (show q*_=0 by linear_combination (norm:=ring) E)).resolve_left qp
    · apply (mul_eq_zero.mp (show q*_=0 by linear_combination (norm:=ring) C)).resolve_left qp

def W (a:Data):ℝ:=a.w*a.chi
def gap (a:Data):ℝ:=a.sig*a.b^2*a.chi
def sumRate (a:Data) (q:ℝ):ℝ:=gap a+(a.chi*a.eta+a.sig*a.w)*q
def productRate (a:Data) (q:ℝ):ℝ:=a.sig*a.eta*q^2
def shearPoly (a:Data) (q d:ℝ):ℝ:=W a*d^2-sumRate a q*d+productRate a q
def soundPoly (a:Data) (q d:ℝ):ℝ:=a.w*a.eT*d^2-a.eT*(a.eta*q+a.sig*a.b^2)*d+a.w*a.s*q

theorem modes_as_roots (a:Data) (q d:ℝ):
    ((∃t x:ℝ,(t≠0 ∨ x≠0) ∧ soundBlock a q d t x) ↔soundPoly a q d=0) ∧
    ((∃m y:ℝ,(m≠0 ∨ y≠0) ∧ shearBlock a q d m y) ↔shearPoly a q d=0):=by
  unfold shearBlock soundBlock
  rw [kernel₂,kernel₂]
  unfold soundPoly shearPoly W sumRate gap productRate
  constructor <;>constructor <;>intro h <;>linear_combination (norm:=ring) -h

def dis (a:Data) (q:ℝ):ℝ:=(sumRate a q)^2-4*W a*productRate a q
def fast (a:Data) (q:ℝ):ℝ:=(sumRate a q+Real.sqrt (dis a q))/(2*W a)
def slow (a:Data) (q:ℝ):ℝ:=2*productRate a q/(sumRate a q+Real.sqrt (dis a q))

theorem factor_discriminant (a:Data) (q:ℝ):
    dis a q=(gap a)^2+2*gap a*(a.chi*a.eta+a.sig*a.w)*q+(a.chi*a.eta-a.sig*a.w)^2*q^2:=by
  unfold dis sumRate productRate gap W;ring

theorem exact_two_rates (a:Data) (wp:0<a.w) (sp:0<a.sig) (cp:0<a.chi) (ep:0<a.eta)
    (bp:a.b≠0) {q:ℝ} (qp:0≤q):
    0≤slow a q ∧ slow a q<fast a q ∧
    (∀d:ℝ,shearPoly a q d=0 ↔ d=slow a q ∨ d=fast a q):=by
  let A:=sumRate a q;let Q:=W a;let P:=productRate a q;let s:=Real.sqrt (dis a q)
  have Qp:0<Q:=mul_pos wp cp
  have gp:0<gap a:=mul_pos (mul_pos sp (sq_pos_of_ne_zero bp)) cp
  have Ap:0<A:=add_pos_of_pos_of_nonneg gp (mul_nonneg (add_nonneg (mul_pos cp ep).le (mul_pos sp wp).le) qp)
  have Pp:0≤P:=mul_nonneg (mul_pos sp ep).le (sq_nonneg _)
  have disc:0<dis a q:=by rw [factor_discriminant];positivity
  have sq:s^2=A^2-4*Q*P:=Real.sq_sqrt disc.le
  have lp:0<s:=Real.sqrt_pos.mpr disc
  have den:0<A+s:=add_pos Ap lp
  have conjugate:slow a q=(A-s)/(2*Q):=by
    change 2*P/(A+s)=_;field_simp [den.ne',Qp.ne'];linear_combination (norm:=ring) sq
  have f:fast a q=(A+s)/(2*Q):=rfl
  change 0≤2*P/(A+s) ∧ _;refine ⟨div_nonneg (by positivity) den.le,?_,?_⟩
  · rw [conjugate,f];apply div_lt_div_of_pos_right _ (by positivity);linarith
  · intro d
    have split:shearPoly a q d=Q*(d-slow a q)*(d-fast a q):=by
      change Q*d^2-A*d+P=_
      rw [conjugate,f];field_simp [Qp.ne'];linear_combination (norm:=ring) sq
    rw [split];simp [Qp.ne',sub_eq_zero]

theorem quartic_limit (a:Data) (wp:0<a.w) (sp:0<a.sig) (cp:0<a.chi) (ep:0<a.eta) (bp:a.b≠0):
    Tendsto (fun q=>slow a q/q^2) (𝓝[>] (0:ℝ)) (𝓝 (a.eta/(a.b^2*a.chi))) ∧
    Tendsto (fast a) (𝓝[>] (0:ℝ)) (𝓝 (a.sig*a.b^2/a.w)):=by
  let F:=fun q=>2*a.sig*a.eta/(sumRate a q+Real.sqrt (dis a q))
  have g:0<gap a:=mul_pos (mul_pos sp (sq_pos_of_ne_zero bp)) cp
  have d:dis a 0=(gap a)^2:=by simp [dis,sumRate,productRate]
  have z:0<sumRate a 0+Real.sqrt (dis a 0):=by rw [d,Real.sqrt_sq g.le];simp [sumRate];linarith
  have G:Continuous (sumRate a):=by unfold sumRate;fun_prop
  have D:Continuous (dis a):=by unfold dis productRate;fun_prop
  have C:ContinuousAt F 0:=continuousAt_const.div (G.continuousAt.add D.sqrt.continuousAt) z.ne'
  have H:ContinuousAt (fast a) 0:=(G.continuousAt.add D.sqrt.continuousAt).div_const _
  have v:F 0=a.eta/(a.b^2*a.chi):=by unfold F;rw [d,Real.sqrt_sq g.le];unfold sumRate gap;field_simp [bp,cp.ne',sp.ne'] <;>ring
  have u:fast a 0=a.sig*a.b^2/a.w:=by unfold fast;rw [d,Real.sqrt_sq g.le];unfold sumRate gap W;field_simp [wp.ne',cp.ne'] <;>ring
  have L:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)));rw [v] at L
  exact ⟨L.congr' (by filter_upwards [self_mem_nhdsWithin] with q h
                      unfold F slow productRate;field_simp [(show 0<q from h).ne'] <;>ring),
    u ▸ H.tendsto.mono_left nhdsWithin_le_nhds⟩

end Neutral
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MHD
