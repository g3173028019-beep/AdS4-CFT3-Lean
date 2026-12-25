import AdS4CFT3.HorizonRNFlux
/-! # Uniform charged incoming inverse for the seed-reduced radial equation
D is any bounded inverse radial weight. The apparent 1/f divergence is
cancelled by the proved horizon tail bound, not by a near-boundary cutoff. -/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.RN.Kernel
def safe(a:ℝ)(s:ℂ)(W:X)(r:ℝ):=Complex.exp (2*s*(ComplexMode.ext a r:ℂ))*tail a s W r
lemma safe_eq{a u:ℝ}(s:ℂ)(W:X)(h:u∈Icc (0:ℝ) 1):safe a s W u=flux a s W u:=by
 rcases h.2.eq_or_lt with rfl|q
 · simp [safe,flux,tail]
 · simp [safe,flux,up,ComplexMode.ext,show u∈Ico (0:ℝ) 1 from ⟨h.1,q⟩]
lemma tc{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(W:X):Continuous (tail a s W):=DC.tailC (gi ha hs W) 1
lemma safeM{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(W:X):Measurable (safe a s W):=by
 unfold safe;exact (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (ComplexMode.ext_m ha)))).mul (tc ha hs W).measurable
lemma safeC{a u:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(W:X)(hu:u∈Ico (0:ℝ) 1):ContinuousAt (safe a s W) u:=by
 have t:=tc ha hs W;have e:=extC ha hu;unfold safe;fun_prop
def q(a:ℝ)(s:ℂ)(D W:X)(u:ℝ):=DC.lift D u*safe a s W (DC.clip u)/(Planar.f a (DC.clip u):ℂ)
def cost(a:ℝ)(D:X):=‖D‖/ComplexMode.slope a
lemma cost_non{a:ℝ}(ha:a<3)(D:X):0≤cost a D:=div_nonneg (norm_nonneg _) (ComplexMode.slope_pos ha).le
lemma q_eq{a u:ℝ}(s:ℂ)(D W:X)(hu:u∈Icc (0:ℝ) 1):
 q a s D W u=DC.lift D u*flux a s W u/(Planar.f a u:ℂ):=by
 rw[q,DC.clip_val hu,safe_eq s W hu]
lemma qM{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W:X):Measurable (q a s D W):=by
 have r:Measurable (fun u:ℝ=>(DC.clip u:ℝ)):=(continuous_subtype_val.comp DC.clipC).measurable
 have f:Continuous (Planar.f a):=by unfold Planar.f;fun_prop
 exact ((DC.liftC D).measurable.mul ((safeM ha hs W).comp r)).div (Complex.continuous_ofReal.measurable.comp (f.measurable.comp r))
lemma qC{a u:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W:X)(h:u∈Ico (0:ℝ) 1):ContinuousAt (q a s D W) u:=by
 have r:Continuous (fun u:ℝ=>(DC.clip u:ℝ)):=continuous_subtype_val.comp DC.clipC
 have eq: (DC.clip u:ℝ)=u:=DC.clip_val ⟨h.1,h.2.le⟩
 have k:ContinuousAt (fun x:ℝ=>safe a s W (DC.clip x)) u:=(safeC ha hs W (eq.symm ▸ h)).comp (f:=fun x:ℝ=>(DC.clip x:ℝ)) r.continuousAt
 have cf:Continuous (fun x:ℝ=>(Planar.f a (DC.clip x):ℂ)):=by unfold Planar.f;fun_prop
 exact ((DC.liftC D).continuousAt.mul k).div cf.continuousAt (by rw[eq];exact Complex.ofReal_ne_zero.mpr (positive ha h.1 h.2).ne')
lemma qB{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W:X)(u:ℝ):
 ‖q a s D W u‖≤cost a D*‖W‖:=by
 have d:=DC.lift_bound D u
 let r:ℝ:=DC.clip u
 have h:r∈Icc (0:ℝ) 1:=(DC.clip u).property
 have qf:q a s D W u=DC.lift D u*flux a s W r/(Planar.f a r:ℂ):=by unfold q;rw[safe_eq s W (DC.clip u).property]
 rw[qf];rcases h.2.eq_or_lt with e|l
 · rw[e,Planar.f1];simp;exact mul_nonneg (cost_non ha D) (norm_nonneg W)
 · have pp:=positive ha h.1 l;have m:=ComplexMode.slope_pos ha
   have b:=fluxB ha hs W ⟨h.1,l⟩
   rw[norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg pp.le]
   apply (div_le_iff₀ pp).mpr
   calc _ ≤ ‖D‖*(‖W‖*(1-r)):=mul_le_mul d b (norm_nonneg _) (norm_nonneg _)
        _ = (cost a D*‖W‖)*(ComplexMode.slope a*(1-r)):=by unfold cost;field_simp
        _ ≤ _:=mul_le_mul_of_nonneg_left (ComplexMode.lowerf ha ⟨h.1,l⟩) (mul_nonneg (cost_non ha D) (norm_nonneg _))
lemma qi{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W:X)(x y:ℝ):IntervalIntegrable (q a s D W) volume x y:=DC.bounded_int (qM ha hs D W) (qB ha hs D W) x y
def V(a:ℝ)(s:ℂ)(D W:X)(u:ℝ):=∫v in u..1,q a s D W v
lemma VC{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W:X):Continuous (V a s D W):=DC.tailC (qi ha hs D W) 1
lemma VD{a u:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W:X)(hu:u∈Ico (0:ℝ) 1):HasDerivAt (V a s D W) (-(q a s D W u)) u:=
 intervalIntegral.integral_hasDerivAt_left (qi ha hs D W ..) (qM ha hs D W).stronglyMeasurable.stronglyMeasurableAtFilter (qC ha hs D W hu)
lemma VB{a u:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W:X)(hu:u∈Icc (0:ℝ) 1):‖V a s D W u‖≤cost a D*‖W‖:=by
 have b:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=q a s D W) (a:=u) (b:=1) (C:=cost a D*‖W‖) (fun v _=>qB ha hs D W v)
 rw[abs_of_nonneg (sub_nonneg.mpr hu.2)] at b
 exact b.trans (mul_le_of_le_one_right (mul_nonneg (cost_non ha D) (norm_nonneg _)) (by linarith [hu.1]))
lemma Vsub{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W Y:X)(u:ℝ):
 V a s D (W-Y) u=V a s D W u-V a s D Y u:=by
 have sub(v:ℝ):g a s (W-Y) v=g a s W v-g a s Y v:=by
   unfold g atom DC.lift;by_cases h:v=1 <;> simp [h,mul_sub]
 have t(v:ℝ):tail a s (W-Y) v=tail a s W v-tail a s Y v:=by
   unfold tail;simp_rw[sub];exact intervalIntegral.integral_sub (gi ha hs W ..) (gi ha hs Y ..)
 unfold V;rw[←intervalIntegral.integral_sub (qi ha hs D W ..) (qi ha hs D Y ..)]
 apply intervalIntegral.integral_congr;intro v _;unfold q safe;rw[t];ring
end AdS4CFT3.Planar.Hor.RN.Kernel
