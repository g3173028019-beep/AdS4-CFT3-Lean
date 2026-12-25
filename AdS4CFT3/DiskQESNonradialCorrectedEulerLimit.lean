import AdS4CFT3.DiskQESNonradialDivergenceCore

/-!
# True cubic residual with the next graph correction inserted

For h=εh₀+ε³h₃, each scaled linear current is A₀+ε²A₃.
The corresponding geometric K and its spatial derivative need
only have their actual limits K₀,K₀'. Differentiate the exact
nonlinear current before subtracting its leading Euler term.
The corrected residual coefficient is A₃'−(A₀'K₀+A₀K₀')/2.
Together with the explicit n/3n harmonic Green inversion this
tests a genuine perturbative quantum-extremality correction.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES

def correctedCurrent (eps : ℝ) (A B : ℝ→ℝ) (Q : ℝ→ℝ→ℝ) (x : ℝ) :=
  currentProfile eps (fun x=>A x+eps^2*B x) (Q eps) x

theorem corrected_current_d {A B : ℝ→ℝ} {Q : ℝ→ℝ→ℝ} {a b x eps k : ℝ}
    (HA : HasDerivAt A a x) (HB : HasDerivAt B b x)
    (HQ : HasDerivAt (Q eps) k x) (N : 0≤Q eps x) :
    HasDerivAt (correctedCurrent eps A B Q)
      (eps*(a+eps^2*b)/sqrt (1+eps^2*Q eps x)-
      eps^3*(A x+eps^2*B x)*k/(2*(sqrt (1+eps^2*Q eps x))^3)) x :=
  actual_current_spatial_derivative (HA.fun_add (HB.const_mul (eps^2))) HQ N eps

theorem corrected_cubic_limit {A B : ℝ→ℝ} {Q : ℝ→ℝ→ℝ} {qD : ℝ→ℝ}
    {a b x q0 k0 : ℝ}
    (HA : HasDerivAt A a x) (HB : HasDerivAt B b x)
    (HQ : ∀eps:ℝ,HasDerivAt (Q eps) (qD eps) x)
    (N : ∀eps:ℝ,0≤Q eps x)
    (LQ : Tendsto (fun eps:ℝ=>Q eps x) (𝓝[≠] (0:ℝ)) (𝓝 q0))
    (LK : Tendsto qD (𝓝[≠] (0:ℝ)) (𝓝 k0)) :
    Tendsto (fun eps:ℝ=>(deriv (correctedCurrent eps A B Q) x-eps*a)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (b-(a*q0+A x*k0)/2)) := by
  let d:=fun eps:ℝ=>sqrt (1+eps^2*Q eps x)
  have L0 : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have L1 : Tendsto (fun eps:ℝ=>eps^2*Q eps x) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa using (L0.pow 2).mul LQ
  have D : Tendsto d (𝓝[≠] (0:ℝ)) (𝓝 1) := by
    have H:=continuous_sqrt.continuousAt.tendsto.comp (L1.const_add 1)
    simpa [d,Function.comp_def] using H
  have E1 : Tendsto (fun eps=> -a*Q eps x/(d eps*(1+d eps))) (𝓝[≠] (0:ℝ)) (𝓝 (-(a*q0)/2)) := by
    have R:=(LQ.const_mul (-a)).div (D.mul (D.const_add 1)) (by norm_num)
    rw [show -a*q0/(1*(1+1))= -(a*q0)/2 by ring] at R
    exact R.congr (fun _=>rfl)
  have E2 : Tendsto (fun eps=>b/d eps) (𝓝[≠] (0:ℝ)) (𝓝 b) := by
    have R:=(tendsto_const_nhds (x:=b)).div D one_ne_zero
    rw [div_one] at R
    exact R.congr (fun _=>rfl)
  have E3 : Tendsto (fun eps=> (A x+eps^2*B x)*qD eps/(2*(d eps)^3)) (𝓝[≠] (0:ℝ)) (𝓝 (A x*k0/2)) := by
    have H : Tendsto (fun eps:ℝ=>A x+eps^2*B x) (𝓝[≠] (0:ℝ)) (𝓝 (A x)) := by
      simpa using ((L0.pow 2).mul_const (B x)).const_add (A x)
    have R:=(H.mul LK).div ((D.pow 3).const_mul 2) (by norm_num)
    rw [show A x*k0/(2*(1:ℝ)^3)=A x*k0/2 by ring] at R
    exact R.congr (fun _=>rfl)
  have E:=(E1.add E2).sub E3
  rw [show -(a*q0)/2+b-A x*k0/2=b-(a*q0+A x*k0)/2 by ring] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with eps Z
  have O : eps≠0:=by simpa using Z
  have D0 : 0<d eps := sqrt_pos.mpr (by have H:=N eps; positivity)
  have D2 : (d eps)^2=1+eps^2*Q eps x:=sq_sqrt (by have H:=N eps; positivity)
  rw [(corrected_current_d HA HB (HQ eps) (N eps)).deriv]
  change -a*Q eps x/(d eps*(1+d eps))+b/d eps-
    (A x+eps^2*B x)*qD eps/(2*(d eps)^3)=
    (eps*(a+eps^2*b)/d eps-eps^3*(A x+eps^2*B x)*qD eps/(2*(d eps)^3)-eps*a)/eps^3
  field_simp [O,D0.ne',(by positivity : 1+d eps≠0)]
  linear_combination 2*a*(d eps)^2*D2

#print axioms corrected_current_d
#print axioms corrected_cubic_limit
end AdS4CFT3.DiskQES
