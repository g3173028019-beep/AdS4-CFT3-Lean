import AdS4CFT3.HydroElectricRNDyonicEnergyRenormalization
/-!
# Physical charge circle, temperature, and chaos point at arbitrary radius

The local dyonic theorem is at fixed *dimensionless* charge a=3/5, not
at a fixed dimensional magnetic field. In the repository's
Einstein–Maxwell normalization the dimensional locus is
n²+B²=(12/5) r_h⁴. Restoring the holographic radial scale gives
k_*²=−4πTr_h and −iω_*=2πT on that locus at every r_h>0. The
purely magnetic endpoint is included and never divides by n.
-/
noncomputable section
open Complex Real Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
open Longitudinal.MagneticCrossing

def chargeParameter (h n b:ℝ):ℝ:=(n^2+b^2)/(4*h^4)
def angularCos (n b:ℝ):ℝ:=n/Real.sqrt (n^2+b^2)
def angularSin (n b:ℝ):ℝ:=b/Real.sqrt (n^2+b^2)
def hawking (h n b:ℝ):ℝ:=(3*h-(n^2+b^2)/(4*h^3))/(4*Real.pi)
def dimensionless (h:ℝ) (q:Param):Param:=(q.1/(h:ℂ)^2,q.2/(h:ℂ))
def dimensionful (h:ℝ) (q:Param):Param:=((h:ℂ)^2*q.1,(h:ℂ)*q.2)
def physicalStar (h n b:ℝ):Param:=
  (((-4*Real.pi*hawking h n b*h:ℝ):ℂ),((2*Real.pi*hawking h n b:ℝ):ℂ))

theorem circle {h n b:ℝ} (h0:0<h):
    chargeParameter h n b=3/5 ↔ n^2+b^2=12/5*h^4:=by
  unfold chargeParameter;constructor <;> intro e <;> field_simp [h0.ne'] at e ⊢ <;> linarith

theorem physical_angles {h n b:ℝ} (h0:0<h) (a:chargeParameter h n b=3/5):
    0<n^2+b^2 ∧ (angularCos n b)^2+(angularSin n b)^2=1:=by
  have eq:=(circle h0).mp a
  have p:0<n^2+b^2:=eq ▸ (by positivity)
  have s:Real.sqrt (n^2+b^2)≠0:=(Real.sqrt_pos.mpr p).ne'
  refine ⟨p,?_⟩;unfold angularCos angularSin;field_simp [s];rw [Real.sq_sqrt p.le]

theorem temperature_slice {h n b:ℝ} (h0:0<h) (a:chargeParameter h n b=3/5):
    hawking h n b=3*h/(5*Real.pi) ∧ 0<hawking h n b:=by
  have eq:=(circle h0).mp a
  have T:hawking h n b=3*h/(5*Real.pi):=by
    unfold hawking;rw [eq];field_simp [h0.ne',Real.pi_ne_zero];ring
  exact ⟨T,T ▸ div_pos (by positivity) (by positivity)⟩

theorem scaling {h:ℝ} (hp:0<h) (q:Param):
    dimensionful h (dimensionless h q)=q ∧ dimensionless h (dimensionful h q)=q:=by
  have z:=Complex.ofReal_ne_zero.mpr hp.ne'
  constructor <;> apply Prod.ext <;> dsimp [dimensionful,dimensionless] <;> field_simp [z]

theorem physical_star {h n b:ℝ} (hp:0<h) (a:chargeParameter h n b=3/5):
    physicalStar h n b=dimensionful h star:=by
  obtain ⟨T,_⟩:=temperature_slice hp a
  apply Prod.ext <;> dsimp [dimensionful,star,C,SeedMoment.χ,physicalStar] <;> rw [T] <;>
    push_cast <;> field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring

theorem restore_radius {F:Param→Param} (G:Normal F star) {h n b:ℝ} (hp:0<h) (a:chargeParameter h n b=3/5):
    Nonempty (Normal (F ∘ dimensionless h) (physicalStar h n b)):=by
  have H:=physical_star hp a
  have eq:dimensionless h (physicalStar h n b)=star:=by rw [H,(scaling hp star).2]
  have dim (p:Param):AnalyticAt ℂ (dimensionless h) p:=
    analyticAt_fst.div_const.prod analyticAt_snd.div_const
  have red (p:Param):AnalyticAt ℂ (dimensionful h) p:=
    (analyticAt_const.fun_mul analyticAt_fst).prod (analyticAt_const.fun_mul analyticAt_snd)
  have lim:Tendsto (dimensionless h) (𝓝 (physicalStar h n b)) (𝓝 star):=by
    simpa only [eq] using (dim (physicalStar h n b)).continuousAt.tendsto
  refine ⟨⟨dimensionful h ∘ G.inverse,?_,?_,(eq ▸ G.analytic).comp (dim _),
     (red _).comp G.inverseAnalytic,?_,?_⟩⟩
  · change F (dimensionless h _)=0;rw [eq,G.central]
  · change dimensionful h (G.inverse 0)=_;rw [G.base,H]
  · filter_upwards [lim.eventually G.leftInv] with q l
    change dimensionful h (G.inverse (F (dimensionless h q)))=q;rw [l,(scaling hp q).1]
  · filter_upwards [G.rightInv] with y r
    change F (dimensionless h (dimensionful h (G.inverse y)))=y
    rw [(scaling hp _).2,r]

theorem physical_charge_circle {h n b γ:ℝ} (hp:0<h) (a:chargeParameter h n b=3/5) (gam:0<γ):
    Nonempty (Normal (measured γ (angularCos n b) (angularSin n b) ∘ dimensionless h)
      (physicalStar h n b)):=by
  obtain ⟨_,unit⟩:=physical_angles hp a
  obtain ⟨G⟩:=physical_crossing gam unit
  exact restore_radius G hp a

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
