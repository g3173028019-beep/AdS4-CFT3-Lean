import AdS4CFT3.HydroElectricRNDyonicEquilibriumPressure
/-!
# Exact radial magnetization densities on the dyonic plane

In the regular gauge A_t(h)=0, two distinct radial primitives are
needed: M'=-B/r² and M_Q'=B A_t/r². In particular the heat subtraction
is not the product of the boundary chemical potential with M. This
normalization sets the horizon values to zero and fixes the finite
magnetic and energy magnetization terms at the boundary.
-/
noncomputable section
set_option maxHeartbeats 310000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Flow

def distance (h r:ℝ):ℝ:=h⁻¹-r⁻¹
def potential (h n r:ℝ):ℝ:=n*distance h r
def M (h b r:ℝ):ℝ:=-b*distance h r
def MQ (h n b r:ℝ):ℝ:=b*n/2*(distance h r)^2
def thermalM (h n b:ℝ):ℝ:=b*n/(2*h^2)
def energyM (h n b:ℝ):ℝ:= -b*n/(2*h^2)

theorem derived_contact {r:ℝ} (rp:0<r) (h n b:ℝ):
    HasDerivAt (potential h n) (n/r^2) r ∧ HasDerivAt (M h b) (-b/r^2) r ∧
    HasDerivAt (MQ h n b) (b*potential h n r/r^2) r:=by
  have D:HasDerivAt (distance h) (1/r^2) r:=by
    apply ((hasDerivAt_const r h⁻¹).fun_sub ((hasDerivAt_id' r).inv rp.ne')).congr_deriv;ring
  exact ⟨(D.const_mul n).congr_deriv (by ring),(D.const_mul (-b)).congr_deriv (by ring),
    ((D.fun_pow 2).const_mul (b*n/2)).congr_deriv (by unfold potential;ring)⟩

theorem anchors (h n b:ℝ):potential h n h=0 ∧ M h b h=0 ∧ MQ h n b h=0:=by simp [potential,M,MQ,distance]
theorem boundary_contacts {h:ℝ} (hp:0<h) (n b:ℝ):
    Tendsto (potential h n) atTop (𝓝 (chemical h n)) ∧
    Tendsto (M h b) atTop (𝓝 (magnetization h b)) ∧
    Tendsto (MQ h n b) atTop (𝓝 (thermalM h n b)) ∧
    energyM h n b=thermalM h n b+chemical h n*magnetization h b:=by
  have D:Tendsto (distance h) atTop (𝓝 h⁻¹):=by
    change Tendsto (fun r:ℝ=>h⁻¹-r⁻¹) atTop (𝓝 h⁻¹)
    simpa only [sub_zero] using (tendsto_const_nhds (x:=h⁻¹)).sub (tendsto_inv_atTop_zero (𝕜:=ℝ))
  refine ⟨?_,?_,?_,?_⟩
  · change Tendsto (fun r=>n*distance h r) atTop (𝓝 (n/h))
    simpa only [div_eq_mul_inv] using D.const_mul n
  · change Tendsto (fun r=>-b*distance h r) atTop (𝓝 (-b/h))
    simpa only [div_eq_mul_inv] using D.const_mul (-b)
  · have K:thermalM h n b=b*n/2*(h⁻¹)^2:=by unfold thermalM;field_simp [hp.ne'] <;>ring
    rw [K];exact (D.pow 2).const_mul _
  · unfold energyM thermalM chemical magnetization;field_simp [hp.ne'] <;>ring

theorem integrated_work {h r:ℝ} (hp:0<h) (hr:h≤r) (n b:ℝ):
    (∫x in h..r,-b/x^2)=M h b r ∧ (∫x in h..r,b*potential h n x/x^2)=MQ h n b r:=by
  have f (x:ℝ) (hx:x∈Ι h r):0<x:=by rw [uIoc_of_le hr] at hx;exact hp.trans hx.1
  have g (x:ℝ) (hx:x∈[[h,r]]):0<x:=by rw [uIcc_of_le hr] at hx;exact hp.trans_le hx.1
  have c:ContinuousOn (fun x:ℝ=> -b/x^2) (Icc h r):=by
    apply continuousOn_const.div (continuousOn_id.pow 2);intro x hx;exact pow_ne_zero 2 (hp.trans_le hx.1).ne'
  have p:ContinuousOn (potential h n) (Icc h r):=fun x hx=>(derived_contact (hp.trans_le hx.1) h n b).1.continuousAt.continuousWithinAt
  have q:ContinuousOn (fun x:ℝ=>b*potential h n x/x^2) (Icc h r):=(continuousOn_const.mul p).div (continuousOn_id.pow 2) (fun x hx=>pow_ne_zero 2 (hp.trans_le hx.1).ne')
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=h) (b:=r) (f:=M h b)
    (fun x hx=>(derived_contact (g x hx) h n b).2.1) (c.intervalIntegrable_of_Icc hr)
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=h) (b:=r) (f:=MQ h n b)
    (fun x hx=>(derived_contact (g x hx) h n b).2.2) (q.intervalIntegrable_of_Icc hr)
  simpa only [(anchors h n b).2.1,(anchors h n b).2.2,sub_zero] using And.intro I J

theorem radial_cancellation (h n b r:ℝ):2*MQ h n b r+potential h n r*M h b r=0:=by
  unfold MQ potential M;ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Flow
