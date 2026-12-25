import AdS4CFT3.HydroElectricRNViscousStressOrbit
import AdS4CFT3.HydroElectricRNViscousLengthChart

/-!
# Finite stationary planar stress front in physical Cartesian distance

The sign and lower bound of the laboratory length density come from compactness
of the subluminal velocity segment and strict positivity of the constitutive
viscosity: existence of a good coordinate is not a separate physical postulate.
The result allows any continuous positive viscosity along this stress orbit.
Electric charge conservation needs an additional constitutive equation.
-/
noncomputable section
set_option maxHeartbeats 560000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady

/-- The inverse cube of the Lorentz factor in the expansion scalar. -/
def restFactor (v : ℝ) := (1-v^2)*Real.sqrt (1-v^2)

theorem restFactor_positive {v : ℝ} (vp : 0<v) (vl : v<1) : 0<restFactor v := by
  have p:0<1-v^2 := by nlinarith [mul_pos (sub_pos.mpr vl) (show 0<1+v by positivity)]
  exact mul_pos p (Real.sqrt_pos_of_pos p)

def lengthDensity (A : ℝ) (η : ℝ→ℝ) (v : ℝ) := η v*v/(A*restFactor v)

theorem lengthDensity_compact {A L R : ℝ} {η : ℝ→ℝ} (ap : 0<A) (rp : 0<R) (rl : R<L)
    (lp : L<1) (c : ContinuousOn η (Icc R L)) (pos : ∀v∈Icc R L,0<η v) :
    ContinuousOn (lengthDensity A η) (Icc R L) ∧ ∃h>0,∀v∈Icc R L,h≤lengthDensity A η v := by
  have fp (v:ℝ) (h:v∈Icc R L):0<restFactor v := restFactor_positive (rp.trans_le h.1) (h.2.trans_lt lp)
  have W:ContinuousOn (lengthDensity A η) (Icc R L) := by
    unfold lengthDensity
    exact (c.mul continuousOn_id).div ((continuous_const.mul (show Continuous restFactor by unfold restFactor; fun_prop)).continuousOn)
      (fun v h=>(mul_pos ap (fp v h)).ne')
  obtain ⟨z,hz,M⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr rl.le) W
  exact ⟨W,_,div_pos (mul_pos (pos z hz) (rp.trans_le hz.1)) (mul_pos ap (fp z hz)),fun v h=>M h⟩

/-- An actual global profile, expressed in physical distance x and in
the original stress anisotropy, not just an orbit in thermodynamic space. -/
structure IsStressFront (A B L R : ℝ) (η v : ℝ→ℝ) : Prop where
  interior : ∀x,v x∈Ioo R L
  left : Tendsto v atBot (𝓝 L)
  right : Tendsto v atTop (𝓝 R)
  ode : ∀x,HasDerivAt v (restFactor (v x)*stressAt A B (v x)/η (v x)) x
  flux : ∀x, energyFlux (pressureAt A B (v x)) (stressAt A B (v x)) (v x)=A ∧
    normalFlux (pressureAt A B (v x)) (stressAt A B (v x)) (v x)=B
  compressive : ∀x,stressAt A B (v x)<0

/-- Translation fixes the midpoint at x=0. Properness proves that
both equilibrium end states occur at infinite, rather than finite, x. -/
theorem physical_stress_front {A B L R : ℝ} {η : ℝ→ℝ} (ap : 0<A) (rp : 0<R) (rl : R<L)
    (lp : L<1) (c : ContinuousOn η (Icc R L)) (pos : ∀v∈Icc R L,0<η v)
    (left : stressAt A B L=0) (right : stressAt A B R=0) :
    ∃v:ℝ→ℝ,IsStressFront A B L R η v ∧ v 0=(L+R)/2 := by
  obtain ⟨pr,su⟩:=endpoint_product ap rp rl left right
  obtain ⟨W,H,hp,minW⟩:=lengthDensity_compact ap rp rl lp c pos
  let w:=lengthDensity A η ∘ flow L R
  have f:Continuous (flow L R) := continuous_iff_continuousAt.mpr fun z=>(flow_ode L R z).continuousAt
  have mem (z:ℝ):flow L R z∈Icc R L := Ioo_subset_Icc_self (flow_inside rl z)
  have wc:Continuous w := W.comp_continuous f mem
  obtain ⟨Φ,X,_,inv⟩:=full_length_chart wc hp (fun z=>minW _ (mem z))
  let v:=flow L R ∘ Φ.symm
  obtain ⟨lo,hi⟩:=flow_limits rl
  have z0:Φ (0:ℝ)=0 := by rw [X]; simp [lengthOf]
  refine ⟨v,⟨fun x=>flow_inside rl _,lo.comp Φ.symm.tendsto_atBot,hi.comp Φ.symm.tendsto_atTop,?_,?_,?_⟩,?_⟩
  · intro x; let z:=Φ.symm x; let V:=flow L R z
    obtain ⟨vr,vl⟩:=flow_inside rl z
    have vp:0<V := rp.trans vr; have fp:0<restFactor V := restFactor_positive vp (vl.trans lp)
    have ep:0<η V := pos _ (mem z)
    apply ((flow_ode L R z).comp x (inv x)).congr_deriv
    change (V-L)*(V-R)*(η V*V/(A*restFactor V))⁻¹=restFactor V*stressAt A B V/η V
    rw [stress_factor vp.ne' pr su]; field_simp [ap.ne',vp.ne',fp.ne',ep.ne']
  · intro x; have b:=admissible_orbit ap rp rl lp left right (Φ.symm x); exact ⟨b.1,b.2.1⟩
  · intro x; exact (admissible_orbit ap rp rl lp left right (Φ.symm x)).2.2.1
  · change flow L R (Φ.symm 0)=_; rw [←z0,Φ.symm_apply_apply]; simp [flow,occupation]; ring

/-- The solution decelerates strictly at every finite physical x,
while the negative shear stress is entirely supported in the orbit. -/
theorem decreasing_velocity {A B L R : ℝ} {η v : ℝ→ℝ} (h : IsStressFront A B L R η v)
    (rp : 0<R) (lp : L<1) (pos : ∀z∈Ioo R L,0<η z) : StrictAnti v := by
  apply strictAnti_of_deriv_neg; intro x
  obtain ⟨vr,vl⟩:=h.interior x
  rw [(h.ode x).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (restFactor_positive (rp.trans vr) (vl.trans lp))
    (h.compressive x)) (pos _ (h.interior x))

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady
