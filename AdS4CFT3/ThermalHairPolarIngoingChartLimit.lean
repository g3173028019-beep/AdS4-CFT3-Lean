import AdS4CFT3.ThermalHairPolarIngoingSchur
import AdS4CFT3.ThermalHairPolarPositiveRedshift

/-!
# Only the two physical slow traces survive in the horizon metric

In the resolved polar Schur chart the fast inputs Y and u=v′ occur with
S² in X and S in c′. The coefficient functions themselves are bounded at
the horizon. This is the small factor needed by a true ingoing integral
construction; simply counting a polynomial's indicial roots is insufficient.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Set Filter
open scoped Topology

def xFast (r d s Z p γ lam z Y u : ℂ) :=
  ((Z+2*z)*(-lam*d*Y/(2*r^2))+
    2*z*((lam*d/(2*r^2)-z/r)*Y+2*γ*p*u))/determinant r d s Z p γ lam z
def bFast (r d s Z p γ lam z Y u : ℂ) :=
  (bCoef r p γ*s*(-lam*d*Y/(2*r^2))+
    xCoef r d lam z*((lam*d/(2*r^2)-z/r)*Y+2*γ*p*u))/determinant r d s Z p γ lam z

theorem fast_inputs_are_suppressed (r d s Z p V γ lam z c v Y u : ℂ) :
    solvedX r d s Z p V γ lam z c v Y u=
      solvedX r d s Z p V γ lam z c v 0 0+s^2*xFast r d s Z p γ lam z Y u ∧
    solvedB r d s Z p V γ lam z c v Y u=
      solvedB r d s Z p V γ lam z c v 0 0+s*bFast r d s Z p γ lam z Y u := by
  unfold solvedX solvedB xFast bFast xDrive bDrive
  constructor <;> ring

def chartDet (γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) :=
  determinant r (D r) (S r) (qOrbitSlope D S r) (deriv φ r:ℝ) γ lam z

theorem actual_chart_limit {g γ R k d p : ℝ} {D S φ τ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (G : Shear.ArealData R k d D S τ) (dp : 0<d)
    (ph : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p)) (lam : ℝ) (z : ℂ) :
    Tendsto (chartDet γ lam D S φ z) (𝓝[>]R) (𝓝 (determinant R d 0 k p γ lam z)) := by
  have ir:Tendsto (fun x : ℝ=>x) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have cx:=Complex.continuous_ofReal.tendsto R |>.comp ir
  have cd:=Complex.continuous_ofReal.tendsto d |>.comp G.optical.tip
  have cp:=Complex.continuous_ofReal.tendsto p |>.comp ph
  have cs:Tendsto (fun x=>(S x:ℂ)) (𝓝[>]R) (𝓝 0):=by simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp G.tip_zero
  have t:=G.radialTip.add (((lapse_tip A G.optical.tip ph).div G.optical.tip dp.ne').mul G.tip_zero)
  have T:Tendsto (qOrbitSlope D S) (𝓝[>]R) (𝓝 k):=by
    change Tendsto (fun x=>deriv S x+(deriv D x/D x)*S x) _ _
    simpa using t
  have cz:=Complex.continuous_ofReal.tendsto k |>.comp T
  have rn:=Complex.ofReal_ne_zero.mpr A.radius.ne'
  have X:Tendsto (fun x : ℝ=>xCoef x (D x) lam z) (𝓝[>]R) (𝓝 (xCoef R d lam z)) :=
    ((cd.const_mul (lam:ℂ)).div ((cx.pow 2).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero 2 rn))).add
      (tendsto_const_nhds.div cx rn)
  have B:Tendsto (fun x : ℝ=>bCoef x (deriv φ x:ℝ) γ) (𝓝[>]R) (𝓝 (bCoef R p γ)) :=
    (tendsto_const_nhds.sub (((cx.pow 2).const_mul (γ:ℂ)).mul (cp.pow 2))).div (cx.pow 2) (pow_ne_zero 2 rn)
  exact (X.mul (cz.add_const (2*z))).sub (((cs.const_mul (2*z)).mul B))

theorem true_chart_nonsingular {g γ R k d p : ℝ} {D S φ τ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (G : Shear.ArealData R k d D S τ) (dp : 0<d)
    (ph : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p)) {lam : ℝ} (lp : 0<lam) {z : ℂ} (hz : 0≤z.re) :
    ∃ b>R,∀ x∈Ioc R b,chartDet γ lam D S φ z x≠0 := by
  have non:=determinant_tip A.radius dp G.optical.nonextreme lp p γ hz
  exact mem_nhdsGT_iff_exists_Ioc_subset.mp ((actual_chart_limit A G dp ph lam z).eventually_ne non)

#print axioms true_chart_nonsingular
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
