import AdS4CFT3.ThermalHairPolarAnalyticAffinePencil
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# A long-interval optical evolution does not require a short coordinate patch

Exponential reweighting turns Volterra integration on any finite
interval into an operator of norm ≤1/σ. This is a proof device in the
regular exterior, not an additional physical damping term. Undoing the
reweighting returns the original first-order metric–scalar equations.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open Filter Set MeasureTheory
open scoped Topology Interval
abbrev V := Fin 5→ℂ
abbrev Traj (a b : ℝ) := C(Icc a b,V)
abbrev Mat := V→L[ℂ]V
abbrev Coeff (a b : ℝ) := C(Icc a b,Mat)

variable {a b σ : ℝ}

def extRad {E : Type*} [TopologicalSpace E] (le : a≤b) (p : C(Icc a b,E)) (t : ℝ) := p (projIcc a b le t)
theorem extRad_cont {E : Type*} [TopologicalSpace E] (h : a≤b) (p : C(Icc a b,E)) :
    Continuous (extRad h p) := p.continuous.comp continuous_projIcc
theorem extRad_at {E : Type*} [TopologicalSpace E] {h : a≤b} (p : C(Icc a b,E)) {x : ℝ} (e : x∈Icc a b) :
    extRad h p x=p ⟨x,e⟩ := by simp [extRad,projIcc_of_mem _ e]

def multExp (σ : ℝ) (f : ℝ→V) (t : ℝ) : V := (Real.exp (σ*t):ℂ) • f t
theorem multExp_cont (σ : ℝ) {f : ℝ→V} (h : Continuous f) : Continuous (multExp σ f) :=
  (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul h

def dampPrimitive (ab : a≤b) (σ : ℝ) (u : Traj a b) : Traj a b :=
  ⟨fun x=>(Real.exp (-σ*(x:ℝ)):ℂ) • ∫ t in a..(x:ℝ),multExp σ (extRad ab u) t,
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))).smul
      ((intervalIntegral.continuous_primitive (multExp_cont σ (extRad_cont ab u)).intervalIntegrable a).comp continuous_subtype_val)⟩

theorem exp_primitive (hn : σ≠0) (a b : ℝ) :
    (∫t in a..b,Real.exp (σ*t))=(Real.exp (σ*b)-Real.exp (σ*a))/σ := by
  have D (t : ℝ) : HasDerivAt (fun y=>Real.exp (σ*y)/σ) (Real.exp (σ*t)) t:=by
    apply ((((hasDerivAt_id t).const_mul σ).exp).div_const σ).congr_deriv
    field_simp [hn];rfl
  have cont:Continuous (fun t : ℝ=>Real.exp (σ*t)):=by fun_prop
  simpa only [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D t) (cont.intervalIntegrable a b)

theorem dampPrimitive_bound (ab : a≤b) (sp : 0<σ) (u : Traj a b) :
    ‖dampPrimitive ab σ u‖≤σ⁻¹*‖u‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (inv_nonneg.mpr sp.le) (norm_nonneg _))).mpr
  intro x
  have K (t : ℝ) : ‖multExp σ (extRad ab u) t‖≤Real.exp (σ*t)*‖u‖:=by
    simp only [multExp,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (Real.exp_pos _).le
  have bound : ‖∫t in a..(x:ℝ),multExp σ (extRad ab u) t‖≤∫t in a..(x:ℝ),Real.exp (σ*t)*‖u‖:=
    intervalIntegral.norm_integral_le_of_norm_le x.2.1 (Filter.Eventually.of_forall (fun t _=>K t))
      ((show Continuous (fun t : ℝ=>Real.exp (σ*t)*‖u‖) by fun_prop).intervalIntegrable ..)
  rw [intervalIntegral.integral_mul_const,exp_primitive sp.ne'] at bound
  have up: (Real.exp (σ*x.val)-Real.exp (σ*a))/σ≤Real.exp (σ*x.val)/σ:=
    div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) sp.le
  have ue:=bound.trans (mul_le_mul_of_nonneg_right up (norm_nonneg _))
  change ‖(Real.exp (-σ*(x:ℝ)):ℂ) • (∫t in a..(x:ℝ),multExp σ (extRad ab u) t)‖≤σ⁻¹*‖u‖
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left ue (Real.exp_pos _).le).trans_eq
  rw [neg_mul,Real.exp_neg]
  field_simp [sp.ne',(Real.exp_pos (σ*x.val)).ne']

theorem dampPrimitive_add (ab : a≤b) (σ : ℝ) (u v : Traj a b) :
    dampPrimitive ab σ (u+v)=dampPrimitive ab σ u+dampPrimitive ab σ v := by
  ext x i
  have f: multExp σ (extRad ab (u+v))=fun r=>multExp σ (extRad ab u) r+multExp σ (extRad ab v) r:=by
    funext t;exact smul_add ..
  change (((Real.exp (-σ*(x:ℝ)):ℂ) • ∫ t in a..(x:ℝ),multExp σ (extRad ab (u+v)) t) i)=_
  rw [f,intervalIntegral.integral_add ((multExp_cont σ (extRad_cont ab u)).intervalIntegrable ..)
    ((multExp_cont σ (extRad_cont ab v)).intervalIntegrable ..),smul_add]
  rfl

theorem dampPrimitive_smul (ab : a≤b) (σ : ℝ) (c : ℂ) (u : Traj a b) :
    dampPrimitive ab σ (c • u)=c • dampPrimitive ab σ u := by
  ext x i
  have f:multExp σ (extRad ab (c • u))=fun t=>c • multExp σ (extRad ab u) t:=by funext t;exact smul_comm (Real.exp (σ*t):ℂ) c (extRad ab u t) 
  change (((Real.exp (-σ*(x:ℝ)):ℂ) • ∫ t in a..(x:ℝ),multExp σ (extRad ab (c • u)) t) i)=_
  rw [f,intervalIntegral.integral_smul,smul_comm _ c];rfl

def dampIntegral (ab : a≤b) (sp : 0<σ) : Traj a b→L[ℂ]Traj a b :=
  (show Traj a b→ₗ[ℂ]Traj a b from
    ⟨⟨dampPrimitive ab σ,dampPrimitive_add ab σ⟩,dampPrimitive_smul ab σ⟩).mkContinuous σ⁻¹ (dampPrimitive_bound ab sp)

theorem dampIntegral_norm (ab : a≤b) (sp : 0<σ) : ‖dampIntegral ab sp‖≤σ⁻¹ :=
  (dampIntegral ab sp).opNorm_le_bound (inv_nonneg.mpr sp.le) (dampPrimitive_bound ab sp)

def weightedValue (ab : a≤b) (σ : ℝ) (u : Traj a b) (r : ℝ) := multExp σ (extRad ab u) r

theorem physical_primitive_jet (ab : a≤b) (sp : 0<σ) (u : Traj a b) {r : ℝ} (er : r∈Ioo a b) :
    HasDerivAt (weightedValue ab σ (dampIntegral ab sp u)) (multExp σ (extRad ab u) r) r := by
  have eq:weightedValue ab σ (dampIntegral ab sp u)=ᶠ[𝓝 r] fun t=>∫y in a..t,multExp σ (extRad ab u) y:=by
    filter_upwards [Ioo_mem_nhds er.1 er.2] with t et
    rw [show weightedValue ab σ (dampIntegral ab sp u) t=(Real.exp (σ*t):ℂ) • extRad ab (dampIntegral ab sp u) t from rfl,
      extRad_at _ (Ioo_subset_Icc_self et)]
    change (Real.exp (σ*t):ℂ) • ((Real.exp (-σ*t):ℂ) • (∫y in a..t,multExp σ (extRad ab u) y))=_
    rw [smul_smul,neg_mul,Real.exp_neg,Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),one_smul]
  have c:=multExp_cont σ (extRad_cont ab u)
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).congr_of_eventuallyEq eq

#print axioms dampIntegral_norm
#print axioms physical_primitive_jet
end AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
