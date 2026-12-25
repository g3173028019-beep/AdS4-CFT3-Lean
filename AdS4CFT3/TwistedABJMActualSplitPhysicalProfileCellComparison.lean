import AdS4CFT3.TwistedABJMActualSplitPhysicalCoarseRecovery
import AdS4CFT3.TwistedABJMActualSplitUncenteredContinuumMinimax
/-! # Exact physical uncentered profile cell average upper comparison

Use the real explicit continuum minimax profile density. The
mass in an actual macroscopic interval supplies the trial
occupancy fraction. Cauchy-Schwarz bounds the density-square
coarse term, and pointwise physical angular maximality controls
every possible true cell mean angle. The difference between the
cell reference coordinate and the continuum radial coordinate
costs only a width times mass term. This is the direct
continuum comparison needed for global lattice recovery.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset MeasureTheory
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.FlavorCertificate

theorem actual_split_uncentered_profile_rho_sq_integrable{D:Charges}
    (H:D.positive)(O:D.ordered){k:ℝ}(K:0<k):Integrable (fun t=>(actualSplitUncenteredRho D k t)^2):=by
  have R:Integrable (fun t=>(rho D (price D) t)^2):=
    evalSite_integrable (F:=fun _ r _=>r^2) H O (price_pos H) (by simp) (by unfold continuousTest;fun_prop)
  simp only [actualSplitUncenteredRho,mul_pow]
  exact (R.comp_mul_left' (neg_ne_zero.mpr (Real.sqrt_pos.mpr K).ne')).const_mul _

theorem actual_split_physical_cauchy_interval {u w:ℝ}(w0:0<w){r:ℝ→ℝ}
    (R:Integrable r)(S:Integrable (fun t=>r t^2)):
    (∫t in Set.Ico u (u+w),r t)^2/w≤∫t in Set.Ico u (u+w),r t^2:=by
  let U:=Set.Ico u (u+w)
  let m:=∫t in U,r t
  let c:=m/w
  have cst:IntegrableOn (fun _:ℝ=>c^2) U:=integrableOn_const (hs:=measure_Ico_lt_top.ne)
  have sr:Integrable (fun t=>r t^2) (volume.restrict U):=S.integrableOn
  have mr:Integrable (fun t=>2*c*r t) (volume.restrict U):=R.integrableOn.const_mul _
  have Z:Integrable (fun t=>r t^2-2*c*r t) (volume.restrict U):=sr.sub mr
  have sq:0≤∫t in U,(r t^2-2*c*r t+c^2):=setIntegral_nonneg measurableSet_Ico fun t _=>by nlinarith [sq_nonneg (r t-c)]
  rw [integral_add Z cst,integral_sub sr mr,integral_const_mul,setIntegral_const,
    show volume.real U=max w 0 by simp [U,Real.volume_real_Ico],max_eq_left w0.le,smul_eq_mul] at sq
  change 0≤(∫t in U,r t^2)-2*c*m+w*c^2 at sq
  change m^2/w≤_
  have alg:2*c*m-w*c^2=m^2/w:=by dsimp [c];field_simp [w0.ne'] <;>ring
  linarith

theorem actual_split_physical_profile_cell_upper{D:Charges}
    (P:D.positive)(O:D.ordered)(Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k)
    {u w v:ℝ}(w0:0<w)(V:v∈Set.Icc (-D.c) D.a):
    let r:=actualSplitUncenteredRho D k
    let b:=actualSplitUncenteredVoltage D k
    let p:=∫t in Set.Ico u (u+w),r t
    p^2/w*(bethePoly D v/(2*Real.pi))-k/(2*Real.pi)*u*p*v≤
      (∫t in Set.Ico u (u+w),actualSplitContinuumLocal D k t (r t) (b t))+
        k*w*max D.c D.a/(2*Real.pi)*p:=by
  dsimp only
  let r:=actualSplitUncenteredRho D k
  let b:=actualSplitUncenteredVoltage D k
  let U:=Set.Ico u (u+w)
  let p:=∫t in U,r t
  let M:=bethePoly D v/(2*Real.pi)
  let E:=k*w*max D.c D.a/(2*Real.pi)
  let q:=k/(2*Real.pi)
  have R:Integrable r:=actual_split_uncentered_rho_integrable P O K
  have Sq:Integrable (fun t=>r t^2):=actual_split_uncentered_profile_rho_sq_integrable P O K
  have A:Integrable (fun t=>actualSplitContinuumLocal D k t (r t) (b t)):=
    actual_split_uncentered_profile_integrable P O Bal K
  have M0:0≤M:=div_nonneg (actual_split_bethe_poly_nonneg P O Bal V) (by positivity)
  have q0:0≤q:=by unfold q;positivity
  have point(t:ℝ)(ht:t∈U):
      M*(r t)^2+(-q*u*v)*r t≤actualSplitContinuumLocal D k t (r t) (b t)+E*r t:=by
    have T:=actual_split_uncentered_local_angular_ceiling P Bal K t v V
    have r0:0≤r t:=(actual_split_uncentered_profile_angle P K t).1
    have Bu:|t-u|≤w:=abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have Bv:|v|≤max D.c D.a:=abs_le.mpr
      ⟨by linarith [V.1,le_max_left D.c D.a],V.2.trans (le_max_right D.c D.a)⟩
    have B:(t-u)*v≤w*max D.c D.a:=calc
      _≤|(t-u)*v|:=le_abs_self _
      _=|t-u| * |v|:=abs_mul _ _
      _≤_:=mul_le_mul Bu Bv (abs_nonneg _) w0.le
    have C:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left B q0) r0
    have T':M*(r t)^2-q*t*(r t)*v≤actualSplitContinuumLocal D k t (r t) (b t):=by
      change actualSplitContinuumLocal D k t (r t) v≤actualSplitContinuumLocal D k t (r t) (b t) at T
      convert T using 1
      unfold actualSplitContinuumLocal M q
      ring
    have C':q*(t-u)*v*r t≤E*r t:=by
      convert C using 1 <;>simp only [E,q] <;>ring
    nlinarith only [T',C']
  have Int:=setIntegral_mono_on ((Sq.const_mul M).add (R.const_mul (-q*u*v))).integrableOn
    (A.add (R.const_mul E)).integrableOn measurableSet_Ico point
  change (∫t in U,M*(r t)^2+(-q*u*v)*r t)≤∫t in U,actualSplitContinuumLocal D k t (r t) (b t)+E*r t at Int
  rw [integral_add (Sq.const_mul M).integrableOn (R.const_mul (-q*u*v)).integrableOn,
    integral_add A.integrableOn (R.const_mul E).integrableOn,
    integral_const_mul,integral_const_mul,integral_const_mul] at Int
  have C:=mul_le_mul_of_nonneg_left (actual_split_physical_cauchy_interval (u:=u) w0 R Sq) M0
  change M*(p^2/w)≤_ at C
  change _≤_ at Int
  change p^2/w*(bethePoly D v/(2*Real.pi))-k/(2*Real.pi)*u*p*v≤
    (∫t in U,actualSplitContinuumLocal D k t (r t) (b t))+E*p
  simp only [M,q] at C Int
  nlinarith only [C,Int]

#print axioms actual_split_physical_profile_cell_upper
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
