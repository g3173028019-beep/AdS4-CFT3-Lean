import AdS4CFT3.HydroElectricRNShearUVVariationalPaths
import AdS4CFT3.HydroElectricRNShearUVMoments
/-!
# Regular trial fields and dual fields for the charged Euclidean action

The fixed matching radii lie strictly outside the horizon. We cut off
the exponentially small vacuum tail with a linear ramp, hence no
assumed continuation of an AdS vacuum mode through the RN horizon.
Normalization at the UV cutoff is the exact vacuum value. Both
comparisons use the same admissible class and the same boundary source.
-/
noncomputable section
set_option maxHeartbeats 270000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

def b : ℝ:=1/4
def c : ℝ:=1/2
def hat (x:ℝ):ℝ:=2-4*x
def ramp (t x:ℝ):ℝ:=t*hat x
def rampD (t _x:ℝ):ℝ:=-4*t

theorem hat_ends : hat b=1 ∧ hat c=0:=by norm_num [hat,b,c]
theorem ramp_ends (t:ℝ):ramp t b=t ∧ ramp t c=0:=by simp [ramp,hat_ends]
theorem ramp_slope (t x:ℝ):HasDerivAt (ramp t) (rampD t x) x:=by
  apply ((((hasDerivAt_id' x).const_mul 4).const_sub 2).const_mul t).congr_deriv
  unfold rampD;ring

theorem native_continuity (a k:ℝ):
    Continuous (Tensor.black a) ∧ Continuous (vac k) ∧ Continuous (vacD k) :=by
  unfold Tensor.black vac vacD decay;exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

theorem positive_slab {a l u:ℝ} (an:0≤a) (hot:a<3) (lp:0<l) (uh:u≤c) {x:ℝ}
    (hx:x∈Icc l u):0<Tensor.black a x ∧ 0<x:=by
  have z:=lp.trans_le hx.1
  exact ⟨lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (half_outside an hot z.le (hx.2.trans uh)).1,z⟩

theorem density_continuous {a k l u:ℝ} {y d:ℝ→ℝ} (an:0≤a) (hot:a<3)
    (lp:0<l) (uh:u≤c) (cy:ContinuousOn y (Icc l u)) (cd:ContinuousOn d (Icc l u)):
    ContinuousOn (density a k y d) (Icc l u) :=by
  have f:ContinuousOn (Tensor.black a) (Icc l u):=(native_continuity a k).1.continuousOn
  have R:ContinuousOn (fun x:ℝ=>x^2) (Icc l u):=continuousOn_id.pow 2
  unfold density energy
  exact ((f.mul (cd.pow 2)).add ((continuousOn_const.mul (cy.pow 2)).div f
    (fun _ h=>(positive_slab an hot lp uh h).1.ne'))).div R
      (fun _ h=>pow_ne_zero 2 (positive_slab an hot lp uh h).2.ne')

theorem dual_continuous {a k l u:ℝ} {p q:ℝ→ℝ} (an:0≤a) (hot:a<3)
    (lp:0<l) (uh:u≤c) (cp:ContinuousOn p (Icc l u)) (cq:ContinuousOn q (Icc l u)):
    ContinuousOn (costate a k p q) (Icc l u) :=by
  have f:ContinuousOn (Tensor.black a) (Icc l u):=(native_continuity a k).1.continuousOn
  have R:ContinuousOn (fun x:ℝ=>x^2) (Icc l u):=continuousOn_id.pow 2
  unfold costate dual
  exact (((R.mul (cp.pow 2)).div f (fun _ h=>(positive_slab an hot lp uh h).1.ne')).add
    (((f.mul R).mul (cq.pow 2)).div_const _))

def vacuumPiece {a l u:ℝ} (k:ℝ) (an:0≤a) (hot:a<3) (lp:0<l) (lu:l≤u) (uh:u≤c):Piece a k l u where
  y:=vac k
  d:=vacD k
  cy:=(native_continuity a k).2.1.continuousOn
  cd:=(native_continuity a k).2.2.continuousOn
  slope:=fun x hx=>(vacuum_derivatives k x (lp.trans hx.1)).1
  finite:=(density_continuous an hot lp uh (native_continuity a k).2.1.continuousOn
    (native_continuity a k).2.2.continuousOn).intervalIntegrable_of_Icc lu

def linearPiece {a:ℝ} (k t:ℝ) (an:0≤a) (hot:a<3):Piece a k b c where
  y:=ramp t
  d:=rampD t
  cy:=by unfold ramp hat;fun_prop
  cd:=continuousOn_const
  slope:=fun x _=>ramp_slope t x
  finite:=by
    have Y:Continuous (ramp t):=by unfold ramp hat;fun_prop
    exact (density_continuous an hot (by norm_num [b]) (le_refl c) Y.continuousOn
      (continuousOn_const (c:=-4*t))).intervalIntegrable_of_Icc (by norm_num [b,c])

def zeroPiece (a k l u:ℝ):Piece a k l u where
  y:=fun _=>0
  d:=fun _=>0
  cy:=continuousOn_const
  cd:=continuousOn_const
  slope:=fun x _=>hasDerivAt_const x 0
  finite:=by
    change IntervalIntegrable (fun x:ℝ=>(Tensor.black a x*0^2+k^2*0^2/Tensor.black a x)/x^2) volume l u
    simpa only [zero_pow (by decide : 2≠0),mul_zero,zero_div,add_zero] using (intervalIntegrable_const (a:=l) (b:=u) (c:=(0:ℝ)) (μ:=volume))

def vacuumCalibration {a l u:ℝ} (k:ℝ) (an:0≤a) (hot:a<3) (lp:0<l) (uh:u≤c):
    Calibration a k l u:=by
  have P:ContinuousOn (flux k) (Icc l u):=by
    have A:Continuous (fun z:ℝ=> -k^2*Real.exp (-k*z)):=by fun_prop
    exact A.continuousOn.div continuousOn_id (fun _ h=>(lp.trans_le h.1).ne')
  have Q:ContinuousOn (fluxD k) (Icc l u):=by
    unfold fluxD;exact (continuousOn_const.mul (native_continuity a k).2.1.continuousOn).div
      (continuousOn_id.pow 2) (fun _ h=>pow_ne_zero 2 (lp.trans_le h.1).ne')
  exact ⟨flux k,fluxD k,P,Q,fun x h=>(vacuum_derivatives k x (lp.trans h.1)).2.1,
    fun _ h=>positive_slab an hot lp uh ⟨h.1.le,h.2.le⟩,dual_continuous an hot lp uh P Q⟩

def linearCalibration {a:ℝ} (k t:ℝ) (an:0≤a) (hot:a<3):Calibration a k b c:=by
  have P:Continuous (ramp t):=by unfold ramp hat;fun_prop
  have bp:0<b:=by norm_num [b]
  exact ⟨ramp t,rampD t,P.continuousOn,continuousOn_const,fun x _=>ramp_slope t x,
    fun _ h=>positive_slab an hot bp (le_refl c) ⟨h.1.le,h.2.le⟩,
    dual_continuous an hot bp (le_refl c) P.continuousOn continuousOn_const⟩

def candidates (a k δ:ℝ):Set ℝ:={E|∃v w e g t,
  Chain a k δ (vac k δ) b v e ∧ Chain a k b v c w g ∧ Chain a k c w 1 0 t ∧ E=e+g+t}
def value (a k δ:ℝ):ℝ:=sInf (candidates a k δ)
def renormalized (a k δ:ℝ):ℝ:=value a k δ+flux k δ*vac k δ
def trialCost (a k:ℝ):ℝ:=∫x in b..c,density a k (ramp (vac k b)) (rampD (vac k b)) x
def dualCost (a k:ℝ):ℝ:=∫x in b..c,costate a k (ramp (flux k b)) (rampD (flux k b)) x

theorem vacuum_competitor {a k δ:ℝ} (an:0≤a) (hot:a<3) (dp:0<δ) (db:δ≤b):
    (∫x in δ..b,density a k (vac k) (vacD k) x)+trialCost a k∈candidates a k δ:=by
  have hb:b≤c:=by norm_num [b,c]
  have f:=Chain.single db (vacuumPiece k an hot dp db hb)
  change Chain a k δ (vac k δ) b (vac k b) (∫x in δ..b,density a k (vac k) (vacD k) x) at f
  have r:=Chain.single hb (linearPiece k (vac k b) an hot)
  change Chain a k b (ramp (vac k b) b) c (ramp (vac k b) c) (trialCost a k) at r
  rw [(ramp_ends _).1,(ramp_ends _).2] at r
  have z:=Chain.single (show c≤1 by norm_num [c]) (zeroPiece a k c 1)
  change Chain a k c 0 1 0 (∫x in c..1,density a k (fun _=>0) (fun _=>0) x) at z
  simp [density,energy] at z
  exact ⟨_,_,_,_,_,f,r,z,by ring⟩

theorem positive_candidates {a k δ:ℝ} (hot:a<3) (dp:0<δ) (db:δ≤b):
    ∀E∈candidates a k δ,0≤E:=by
  rintro _ ⟨v,w,e,g,t,A,B,C,rfl⟩
  have all:=A.glue (B.glue C)
  have h:=all.positive (fun _ hx=>(Tensor.black_positive hot ⟨(dp.trans hx.1).le,hx.2⟩).le)
  linarith only [h]

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
