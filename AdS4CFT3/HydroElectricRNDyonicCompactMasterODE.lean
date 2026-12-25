import AdS4CFT3.HydroElectricRNDyonicCompactInfall
/-! ## Strong radial equation in the open exterior

The horizon regular integral equation is differentiated only where
f≠0. No division by a vanishing horizon coefficient is made. The
boundary profile and its first derivative continue to both endpoints.
-/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN
open AdS4CFT3.Planar SeedMoment

def wgt (u:ℝ):ℝ:=aweight u*seed u
def wgtP (u:ℝ):ℝ:=(1-u)*seed u*(SeedMoment.fp u+2*SeedMoment.f u*ratio u-χ)

lemma wgtD {u:ℝ} (hu:u∈Icc (0:ℝ) 1):HasDerivAt wgt (wgtP u) u:=by
  apply ((weightD u).fun_mul (actual_seed hu)).congr_deriv
  have h: aweight u=(1-u)*SeedMoment.f u:=by unfold aweight SeedMoment.f;ring
  have C:=(adjoint hu).1
  unfold wgtP;linear_combination (norm:=ring) seed u*C+2*ratio u*seed u*h

def Pval (p:Param) (t:ℂ) (u:ℝ):ℂ:=DC.lift (speed p t) u
def drval (p:Param) (t:ℂ) (u:ℝ):ℂ:=DC.lift (driving p t) u
def integrated (p:Param) (t:ℂ) (u:ℝ):ℂ:=
  -(∫v in u..1,(1-(v:ℂ))*DC.lift (φ*driving p t) v)

lemma integratedD {u:ℝ} (hu:u∈Icc (0:ℝ) 1) (p:Param) (t:ℂ):
    HasDerivAt (integrated p t) ((1-(u:ℂ))*(seed u:ℂ)*drval p t u) u:=by
  have c:Continuous (fun z:ℝ=>(1-(z:ℂ))*DC.lift (φ*driving p t) z):=
    (continuous_const.sub Complex.continuous_ofReal).mul (DC.liftC _)
  have Der:=intervalIntegral.integral_hasDerivAt_left (a:=u) (b:=(1:ℝ))
    (c.intervalIntegrable ..) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  apply Der.neg.congr_deriv
  change -(-((1-(u:ℂ))*(DC.lift φ u*drval p t u)))=_
  rw [neg_neg,lift_φ hu];ring

lemma liftEq (F:X) {u:ℝ} (hu:u∈Icc (0:ℝ) 1):DC.lift F u=F (Hrange u hu):=by
  unfold DC.lift;congr 1;exact Subtype.ext (DC.clip_val hu)

theorem speed_derivative:∀ᶠp in 𝓝 (0:Param),∀t:ℂ,t^2=p.1 →∀u∈Ioo (0:ℝ) 1,
    HasDerivAt (Pval p t)
      ((drval p t u-((SeedMoment.fp u+2*SeedMoment.f u*ratio u-χ:ℝ):ℂ)*Pval p t u)/(SeedMoment.f u:ℂ)) u:=by
  filter_upwards [exterior] with p eq;intro t tt u hu
  have hc:u∈Icc (0:ℝ) 1:=⟨hu.1.le,hu.2.le⟩
  have non (z:ℝ) (hz:z∈Ioo (0:ℝ) 1):wgt z≠0:=by
    apply mul_ne_zero _ (Real.exp_ne_zero _);unfold aweight
    exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hz.2.ne')) (SeedMoment.positive ⟨hz.1.le,hz.2.le⟩).1.ne'
  have equation (z:ℝ) (hz:z∈Icc (0:ℝ) 1):(wgt z:ℂ)*Pval p t z=integrated p t z:=by
    change _*DC.lift _ z=_
    rw [liftEq _ hz];exact eq t tt (Hrange z hz)
  have nz:=Complex.ofReal_ne_zero.mpr (non u hu)
  have equal:Pval p t=ᶠ[𝓝 u] fun z:ℝ=>integrated p t z/(wgt z:ℂ):=by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with z hz
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (non z hz))).mpr
    rw [mul_comm];exact equation z ⟨hz.1.le,hz.2.le⟩
  have raw:=((integratedD hc p t).fun_div (wgtD hc).ofReal_comp nz).congr_of_eventuallyEq equal
  apply raw.congr_deriv
  rw [←equation u hc]
  have f0:SeedMoment.f u≠0:=mul_ne_zero (sub_ne_zero.mpr hu.2.ne') (SeedMoment.positive hc).1.ne'
  have w:wgt u=(1-u)*seed u*SeedMoment.f u:=by unfold wgt aweight SeedMoment.f;ring
  rw [w];unfold wgtP;push_cast
  field_simp [Complex.ofReal_ne_zero.mpr f0,Complex.ofReal_ne_zero.mpr (show seed u≠0 from Real.exp_ne_zero _),
    sub_ne_zero.mpr (show (1:ℂ)≠(u:ℂ) by exact_mod_cast hu.2.ne')] <;> ring

def y (p:Param) (t:ℂ) (u:ℝ):ℂ:=(seed u:ℂ)*modR p t u
def yp (p:Param) (t:ℂ) (u:ℝ):ℂ:=(ratio u:ℂ)*y p t u+(seed u:ℂ)*Pval p t u
def deltaV (p:Param) (t:ℂ) (u:ℝ):ℂ:=5/12*p.1-t*(u:ℂ)

lemma drval_eq (p:Param) (t:ℂ) {u:ℝ} (hu:u∈Icc (0:ℝ) 1):
    drval p t u=(deltaV p t u+2*p.2*(ratio u:ℂ))*modR p t u+2*p.2*Pval p t u:=by
  change DC.lift _ u=_;rw [liftEq _ hu]
  change ((5/12*p.1)*1+2*p.2*(ratio u:ℂ)-t*(u:ℂ))*relative p t (Hrange u hu)+
    2*p.2*speed p t (Hrange u hu)=_
  rw [relative_eval];unfold Pval;rw [liftEq _ hu];unfold deltaV;dsimp only [Hrange];ring

lemma y_deriv {u:ℝ} (h:u∈Icc (0:ℝ) 1) (p:Param) (t:ℂ):HasDerivAt (y p t) (yp p t u) u:=by
  apply (((actual_seed h).ofReal_comp).fun_mul (relativeD p t u)).congr_deriv
  unfold yp y Pval;push_cast;ring

theorem strong_odd_master:∀ᶠp in 𝓝 (0:Param),∀t:ℂ,t^2=p.1→∀u∈Ioo (0:ℝ) 1,
    ∃z:ℂ,HasDerivAt (y p t) (yp p t u) u ∧ HasDerivAt (yp p t) z u ∧
      (SeedMoment.f u:ℂ)*z+((SeedMoment.fp u:ℂ)-(χ:ℂ)-2*p.2)*yp p t u-
      ((potential u:ℂ)+deltaV p t u)*y p t u=0:=by
  filter_upwards [speed_derivative] with p H;intro t tt u hu
  have hc:u∈Icc (0:ℝ) 1:=⟨hu.1.le,hu.2.le⟩
  let acc:=(drval p t u-((SeedMoment.fp u+2*SeedMoment.f u*ratio u-χ:ℝ):ℂ)*Pval p t u)/(SeedMoment.f u:ℂ)
  have dp:HasDerivAt (Pval p t) acc u:=H t tt u hu
  have dy:=y_deriv hc p t
  have m:=((ratioD hc).ofReal_comp.fun_mul dy).fun_add ((actual_seed hc).ofReal_comp.fun_mul dp)
  refine ⟨_,dy,m,?_⟩
  have f0:SeedMoment.f u≠0:=mul_ne_zero (sub_ne_zero.mpr hu.2.ne') (SeedMoment.positive hc).1.ne'
  have rel:(SeedMoment.f u:ℂ)*acc=drval p t u-((SeedMoment.fp u+2*SeedMoment.f u*ratio u-χ:ℝ):ℂ)*Pval p t u:=by
    unfold acc;field_simp [Complex.ofReal_ne_zero.mpr f0]
  rw [drval_eq p t hc] at rel;push_cast at rel
  have base:=congrArg (fun x:ℝ=>(x:ℂ)) (solves_central hc).2.2
  change ((SeedMoment.f u*((ratioPrime u+ratio u^2)*seed u)+(SeedMoment.fp u-χ)*(ratio u*seed u)-potential u*seed u:ℝ):ℂ)=_ at base
  push_cast at base ⊢;unfold yp y
  linear_combination (norm:=ring) (modR p t u)*base+(seed u:ℂ)*rel

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN
