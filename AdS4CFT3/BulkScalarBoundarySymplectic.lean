import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-!
# Genuine KG symplectic flux of the two AdS₄ boundary coefficients

For radial normal z the densitized antisymmetrized current is
L²(φ∂zψ−ψ∂zφ)/z², not simply a Wronskian of the rescaled modes.
Each mode below includes its actual derivative. The two indicial
powers Δ,3−Δ leave one finite canonically conjugate boundary pair.
For 1/2<Δ<3/2 even independent smooth O(z^(Δ+2)) remainders in
both solutions do not affect this limit.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.ScalarBoundaryPair

abbrev Coeff := ℝ×ℝ
abbrev Jet := ℝ×ℝ
def det (a b : Coeff) := a.1*b.2-a.2*b.1
def radialFlux (L z : ℝ) (u v : Jet) := L^2/z^2*(u.1*v.2-v.1*u.2)
def powerJet (p A Ap z : ℝ) : Jet := (z^p*A,z^p/z*(p*A+z*Ap))
def indicial (p : ℝ) (a : Coeff) (z : ℝ) : Jet := powerJet p a.1 0 z+powerJet (3-p) a.2 0 z
def remainder (p : ℝ) (w : ℝ→ℝ) (z : ℝ) := powerJet (p+2) (w z) (deriv w z) z
def actual (p : ℝ) (a : Coeff) (w : ℝ→ℝ) (z : ℝ) := indicial p a z+remainder p w z

theorem power_jet_actual (p : ℝ) {w : ℝ→ℝ} {v z : ℝ} (D : HasDerivAt w v z) (Z : 0<z) :
    HasDerivAt (fun t=>t^p*w t) (powerJet p (w z) v z).2 z := by
  apply ((Real.hasDerivAt_rpow_const (p:=p) (Or.inl Z.ne')).fun_mul D).congr_deriv
  rw [rpow_sub Z p 1,rpow_one]; unfold powerJet; dsimp only []; field_simp [Z.ne'] <;> ring

theorem total_jet_actual (p : ℝ) (a : Coeff) {w : ℝ→ℝ} (C : ContDiff ℝ 1 w) {z : ℝ} (Z : 0<z) :
    HasDerivAt (fun t=>(actual p a w t).1) (actual p a w z).2 z :=
  ((power_jet_actual p (hasDerivAt_const z a.1) Z).fun_add
    (power_jet_actual (3-p) (hasDerivAt_const z a.2) Z)).fun_add
    (power_jet_actual (p+2) (C.differentiable one_ne_zero z).hasDerivAt Z)

theorem flux_left_sum (L z : ℝ) (u v w : Jet) :
    radialFlux L z (u+v) w=radialFlux L z u w+radialFlux L z v w := by
  simp [radialFlux]; ring

theorem flux_right_sum (L z : ℝ) (u v w : Jet) :
    radialFlux L z u (v+w)=radialFlux L z u v+radialFlux L z u w := by
  simp [radialFlux]; ring

theorem flux_swap (L z : ℝ) (u v : Jet) : radialFlux L z u v= -radialFlux L z v u := by
  unfold radialFlux; ring

theorem power_flux (L p q A Ap B Bp : ℝ) {z : ℝ} (Z : 0<z) :
    radialFlux L z (powerJet p A Ap z) (powerJet q B Bp z)=
      L^2*((q-p)*A*B*z^(p+q-3)+(A*Bp-B*Ap)*z^(p+q-2)) := by
  unfold radialFlux powerJet; dsimp only []
  rw [rpow_sub Z,rpow_sub Z,rpow_add Z,show z^(3:ℝ)=z^3 from rpow_natCast z 3,rpow_two]
  field_simp [Z.ne']; ring

theorem indicial_flux (L p : ℝ) (a b : Coeff) {z : ℝ} (Z : 0<z) :
    radialFlux L z (indicial p a z) (indicial p b z)=L^2*(3-2*p)*det a b := by
  unfold indicial
  rw [flux_left_sum,flux_right_sum,flux_right_sum]
  simp_rw [power_flux _ _ _ _ _ _ _ Z]
  rw [show p+(3-p)-3=0 by ring,show 3-p+p-3=0 by ring,rpow_zero]
  unfold det; ring

theorem negligible_cross (L p q : ℝ) (gap : 3<p+q) {u v up vp : ℝ→ℝ}
    (uC : ContinuousAt u 0) (vC : ContinuousAt v 0) (uP : ContinuousAt up 0) (vP : ContinuousAt vp 0) :
    Tendsto (fun z=>radialFlux L z (powerJet p (u z) (up z) z) (powerJet q (v z) (vp z) z))
      (𝓝[>] 0) (𝓝 0) := by
  have g : 0<p+q-3 := by linarith
  have h : 0<p+q-2 := by linarith
  have F : ContinuousAt (fun z:ℝ=>L^2*((q-p)*u z*v z*z^(p+q-3)+(u z*vp z-v z*up z)*z^(p+q-2))) 0 :=
    ((((uC.const_mul (q-p)).mul vC).mul ((continuous_rpow_const g.le).continuousAt)).add
      (((uC.mul vP).sub (vC.mul uP)).mul (continuous_rpow_const h.le).continuousAt)).const_mul (L^2)
  have K:=F.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  simp only [zero_rpow g.ne',zero_rpow h.ne',mul_zero,add_zero] at K
  apply K.congr'; filter_upwards [self_mem_nhdsWithin] with z Z
  exact (power_flux L p q _ _ _ _ Z).symm

theorem leading_against_remainder (L : ℝ) {p : ℝ} (D : 1/2<p) (a : Coeff) {v : ℝ→ℝ} (C : ContDiff ℝ 1 v) :
    Tendsto (fun z=>radialFlux L z (indicial p a z) (remainder p v z)) (𝓝[>] 0) (𝓝 0) := by
  have A:=negligible_cross L p (p+2) (by linarith) (continuousAt_const (y:=a.1)) C.continuous.continuousAt
    (continuousAt_const (y:=(0:ℝ))) (C.continuous_deriv (by norm_num)).continuousAt
  have B:=negligible_cross L (3-p) (p+2) (by linarith) (continuousAt_const (y:=a.2)) C.continuous.continuousAt
    (continuousAt_const (y:=(0:ℝ))) (C.continuous_deriv (by norm_num)).continuousAt
  simpa only [indicial,flux_left_sum,remainder,add_zero] using A.add B

theorem smooth_UV_flux (L : ℝ) {p : ℝ} (D : 1/2<p) (a b : Coeff)
    {u v : ℝ→ℝ} (U : ContDiff ℝ 1 u) (V : ContDiff ℝ 1 v) :
    Tendsto (fun z=>radialFlux L z (actual p a u z) (actual p b v z))
      (𝓝[>] 0) (𝓝 (L^2*(3-2*p)*det a b)) := by
  have A:=leading_against_remainder L D a V
  have B:=(leading_against_remainder L D b U).neg
  have H:=negligible_cross L (p+2) (p+2) (by linarith) U.continuous.continuousAt V.continuous.continuousAt
    (U.continuous_deriv (by norm_num)).continuousAt (V.continuous_deriv (by norm_num)).continuousAt
  have E:=(tendsto_const_nhds (x:=L^2*(3-2*p)*det a b)).add A |>.add (B.add H)
  simp only [neg_zero,add_zero] at E
  apply E.congr'; filter_upwards [self_mem_nhdsWithin] with z Z
  unfold actual; rw [flux_left_sum,flux_right_sum,flux_right_sum,indicial_flux L p a b Z,
    flux_swap L z (remainder p u z) (indicial p b z)]
  rfl

#print axioms smooth_UV_flux
end AdS4CFT3.ScalarBoundaryPair
