import AdS4CFT3.HydroElectricRNDyonicSeparatedRoots
import AdS4CFT3.HydroElectricRNDyonicMagneticCrossing
import Mathlib.Analysis.Calculus.Deriv.Prod
/-!
# A boundary crossing criterion for separated RN roots

Inputs are an independently regular spectator Y and transverse UX,
plus transversality of the original active incoming source pair.
The output is the fixed-laboratory-field double-divisor normal form.
The criterion does not assume its own energy correlator or posit
positivity at the imaginary chaos momentum.
-/
noncomputable section
open Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.Separated
open MagneticCrossing

def matrix (p q r s:ℂ):Plane→L[ℂ]Plane:=
  (p • ContinuousLinearMap.fst ℂ ℂ ℂ+q • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
  (r • ContinuousLinearMap.fst ℂ ℂ ℂ+s • ContinuousLinearMap.snd ℂ ℂ ℂ)

lemma inverse_matrix {p q r s:ℂ} (det:p*s-q*r≠0):(matrix p q r s).IsInvertible:=by
  let back:Plane→Plane:=fun v=>((s*v.1-q*v.2)/(p*s-q*r),(-r*v.1+p*v.2)/(p*s-q*r))
  have h:Function.LeftInverse back (matrix p q r s):=by
    intro v;apply Prod.ext
    · change (s*(p*v.1+q*v.2)-q*(r*v.1+s*v.2))/(p*s-q*r)=v.1;apply (div_eq_iff det).mpr;ring
    · change (-r*(p*v.1+q*v.2)+p*(r*v.1+s*v.2))/(p*s-q*r)=v.2;apply (div_eq_iff det).mpr;ring
  have j:Function.RightInverse back (matrix p q r s):=by
    intro v;apply Prod.ext
    · change p*((s*v.1-q*v.2)/(p*s-q*r))+q*((-r*v.1+p*v.2)/(p*s-q*r))=v.1;rw [←mul_div_assoc,←mul_div_assoc,←add_div];apply (div_eq_iff det).mpr;ring
    · change r*((s*v.1-q*v.2)/(p*s-q*r))+s*((-r*v.1+p*v.2)/(p*s-q*r))=v.2;rw [←mul_div_assoc,←mul_div_assoc,←add_div];apply (div_eq_iff det).mpr;ring
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr h.injective)
    (LinearMap.range_eq_top.mpr j.surjective),rfl⟩

def act (p q r s:Plane→ℂ) (f:Plane→Plane) (v:Plane):Plane:=
  (p v*(f v).1+q v*(f v).2,r v*(f v).1+s v*(f v).2)

theorem moving_basis {f:Plane→Plane} {v:Plane} {p q r s:Plane→ℂ} {L:Plane≃L[ℂ]Plane}
    (pa:AnalyticAt ℂ p v) (qa:AnalyticAt ℂ q v) (ra:AnalyticAt ℂ r v) (sa:AnalyticAt ℂ s v)
    (fa:AnalyticAt ℂ f v) (base:HasStrictFDerivAt f (L:Plane→L[ℂ]Plane) v)
    (zero:f v=0) (det:p v*s v-q v*r v≠0):
    Nonempty (Normal (act p q r s f) v):=by
  obtain ⟨M,m⟩:=inverse_matrix det
  have x:=hasStrictFDerivAt_fst.comp v base
  have y:=hasStrictFDerivAt_snd.comp v base
  have H:=((pa.hasStrictFDerivAt.fun_mul x).fun_add (qa.hasStrictFDerivAt.fun_mul y)).prodMk
    ((ra.hasStrictFDerivAt.fun_mul x).fun_add (sa.hasStrictFDerivAt.fun_mul y))
  have a:=analyticAt_fst.comp fa
  have b:=analyticAt_snd.comp fa
  apply normal_of_equiv (d:=L.trans M)
  · exact ((pa.fun_mul a).fun_add (qa.fun_mul b)).prod ((ra.fun_mul a).fun_add (sa.fun_mul b))
  · simp [act,zero]
  · apply H.congr_fderiv;apply ContinuousLinearMap.ext;intro z;apply Prod.ext
    · change _=((M:Plane→L[ℂ]Plane) (L z)).1;rw [m]
      change p v*(L z).1+(f v).1*_+(q v*(L z).2+(f v).2*_)=p v*(L z).1+q v*(L z).2
      rw [zero];simp
    · change _=((M:Plane→L[ℂ]Plane) (L z)).2;rw [m]
      change r v*(L z).1+(f v).1*_+(s v*(L z).2+(f v).2*_)=r v*(L z).1+s v*(L z).2
      rw [zero];simp

structure Data where
  momentum : Plane→ℂ
  activeRoot : Plane→ℂ
  spectatorRoot : Plane→ℂ
  spectatorValue : Plane→ℂ
  admittance : Plane→ℂ
  active : Plane→Plane

def Data.measured (d:Data) (b m:ℂ) (v:Plane):Plane:=
  lab (d.momentum v) (d.activeRoot v) (d.spectatorRoot v) (d.active v).1 (d.active v).2
    (d.spectatorValue v) (d.admittance v) b m

theorem spectator_criterion (d:Data) (v:Plane) {L:Plane≃L[ℂ]Plane}
    (ka:AnalyticAt ℂ d.momentum v) (ca:AnalyticAt ℂ d.activeRoot v)
    (ea:AnalyticAt ℂ d.spectatorRoot v) (ya:AnalyticAt ℂ d.spectatorValue v)
    (xa:AnalyticAt ℂ d.admittance v) (aa:AnalyticAt ℂ d.active v)
    (j:HasStrictFDerivAt d.active (L:Plane→L[ℂ]Plane) v) (z:d.active v=0)
    (kn:d.momentum v≠0) (cn:d.activeRoot v≠0) (gap:d.activeRoot v-d.spectatorRoot v≠0)
    (b m:ℂ) (optical:b+m*d.admittance v*d.spectatorValue v≠0):
    Nonempty (Normal (d.measured b m) v):=by
  let p:=fun t=>P (d.momentum t) (d.activeRoot t) (d.spectatorRoot t) (d.spectatorValue t) (d.admittance t) b m
  let q:=fun t=>Q (d.momentum t) (d.activeRoot t) (d.spectatorRoot t) (d.spectatorValue t) b
  let r:=fun t=>R (d.activeRoot t) (d.spectatorRoot t) (d.admittance t) m
  let s:=fun t=>S (d.activeRoot t) (d.spectatorRoot t) (d.spectatorValue t) (d.admittance t) b m
  have sep:=ca.fun_sub ea
  have ap:AnalyticAt ℂ p v:=(ka.fun_div analyticAt_const (by norm_num)).fun_mul
    (((analyticAt_const.fun_mul ca).fun_div sep gap).fun_add ((analyticAt_const.fun_mul xa).fun_mul ya))
  have aq:AnalyticAt ℂ q v:=((((ka.neg.fun_div analyticAt_const (by norm_num)).fun_mul analyticAt_const).fun_mul ea).fun_mul ya).fun_div sep gap
  have ar:AnalyticAt ℂ r v:=((analyticAt_const.fun_mul xa).fun_mul ea).fun_div sep gap
  have as':AnalyticAt ℂ s v:=analyticAt_const.fun_add
    ((((analyticAt_const.fun_mul xa).fun_mul ca).fun_mul ya).fun_div sep gap)
  have non:p v*s v-q v*r v≠0:=(no_extra gap kn cn _ _ b m).mpr optical
  obtain ⟨G⟩:=moving_basis ap aq ar as' aa j z non
  have eq:d.measured b m=ᶠ[𝓝 v] act p q r s d.active:=by
    filter_upwards [sep.continuousAt.eventually_ne gap] with t diff
    exact source_matrix diff _ _ _ _ _ _ _
  refine ⟨⟨G.inverse,eq.eq_of_nhds.trans G.central,G.base,G.analytic.congr eq.symm,
    G.inverseAnalytic,?_,?_⟩⟩
  · filter_upwards [G.leftInv,eq] with t h e;rw [e];exact h
  · have lim:Tendsto G.inverse (𝓝 0) (𝓝 v):=by simpa only [G.base] using G.inverseAnalytic.continuousAt.tendsto
    filter_upwards [lim.eventually eq,G.rightInv] with t e h;rw [e];exact h

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.Separated
