import AdS4CFT3.HydroElectricRNFiniteKPolarSpectrum
import AdS4CFT3.HydroElectricRNDyonicLongitudinalTraces
/-!
# Actual all-real-k longitudinal energy and electric-density response

Use the established EJL invariant UV source/density rows in the
project's dimensionless convention. Unlike the earlier reference
charge calculation, the two ratios are now the actual globally
solved polar Robin responses at every 0<a<3, K>0, and Re s≥0.
The independent metric and electric sources determine both
physical master amplitudes and both CFT densities. The source
dictionary (EJL trace rows) is explicit physical input here.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

lemma root_product {a K:ℝ} (ha:0≤a) (K0:0≤K):
    rootP a K*rootM a K= -4*a*K:=by
  have q:=Real.sq_sqrt (show 0≤(c0 a)^2+16*a*K by positivity)
  unfold rootP rootM
  nlinarith

lemma root_signs {a K:ℝ} (ha:0<a) (K0:0<K):
    0<rootP a K ∧ rootM a K<0:=by
  have p:0<c0 a:=by unfold c0;linarith
  have P:=p.trans_le (roots_order ha.le K0.le).2.1
  have e:=root_product ha.le K0.le
  have n:rootP a K*rootM a K<0:=by rw [e];nlinarith [mul_pos ha K0]
  exact ⟨P,neg_of_mul_neg_right n P.le⟩

def polarPlus {a K:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K) (causal:0≤s.re):ℂ:=
  unitY ha hot K0 (roots ha K0.le).1 causal 0
def polarMinus {a K:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K) (causal:0≤s.re):ℂ:=
  unitY ha hot K0 (roots ha K0.le).2 causal 0

def densityResponse {a K:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (causal:0≤s.re) (ν:ℝ):Readout:=
  Longitudinal.response (a:ℂ) (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)
    (polarPlus ha hot K0 causal) (polarMinus ha hot K0 causal)

def sourcePlus (a K ν:ℝ) (h z:ℂ):ℂ:=(K:ℂ)*(-(rootP a K:ℂ)*h/8-(ν:ℂ)*z)
def sourceMinus (a K ν:ℝ) (h z:ℂ):ℂ:=(K:ℂ)*(-(rootM a K:ℂ)*h/8-(ν:ℂ)*z)

set_option maxHeartbeats 500000 in
theorem actual_longitudinal_traces {a K ν:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (K0:0<K)
    (ν0:ν≠0) (causal:0≤s.re) (h z:ℂ):
    let R:=densityResponse ha.le hot K0 causal ν
    traceRow (a:ℂ) (K:ℂ) (ν:ℂ) (rootP a K:ℂ) h z (R.energy h z) (R.charge h z)
      (polarPlus ha.le hot K0 causal) 1 (sourcePlus a K ν h z) ∧
    traceRow (a:ℂ) (K:ℂ) (ν:ℂ) (rootM a K:ℂ) h z (R.energy h z) (R.charge h z)
      (polarMinus ha.le hot K0 causal) 1 (sourceMinus a K ν h z):=by
  dsimp [densityResponse,sourcePlus,sourceMinus]
  have cne:(rootP a K:ℂ)≠(rootM a K:ℂ):=by exact_mod_cast (roots_order ha.le K0.le).2.2.ne'
  simpa using (amplitudes (a:=(a:ℂ)) (K:=(K:ℂ)) (ν:=(ν:ℂ))
    (c:=(rootP a K:ℂ)) (e:=(rootM a K:ℂ))
    (A:=polarPlus ha.le hot K0 causal) (B:=polarMinus ha.le hot K0 causal)
    (D:=1) (F:=1) (ofReal_ne_zero.mpr K0.ne') (ofReal_ne_zero.mpr ν0) cne one_ne_zero one_ne_zero h z)

theorem actual_two_master_sources {a K ν:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (K0:0<K)
    (ν0:ν≠0) (causal:0≤s.re) (h z:ℂ):
    let R:=densityResponse ha.le hot K0 causal ν
    ∃Y D X Q:ℝ→ℂ,
      Regular a K (rootP a K) s Y D ∧ Regular a K (rootM a K) s X Q ∧
      robin K (rootP a K) s Y D=sourcePlus a K ν h z ∧
      robin K (rootM a K) s X Q=sourceMinus a K ν h z ∧
      Y 0= -(3/4:ℂ)*(rootP a K:ℂ)*R.energy h z-(ν:ℂ)*(K:ℂ)*R.charge h z+(a:ℂ)*h/2 ∧
      X 0= -(3/4:ℂ)*(rootM a K:ℂ)*R.energy h z-(ν:ℂ)*(K:ℂ)*R.charge h z+(a:ℂ)*h/2:=by
  dsimp only
  have A:=unit_spec ha.le hot K0 (roots ha.le K0.le).1 causal
  have B:=unit_spec ha.le hot K0 (roots ha.le K0.le).2 causal
  have T:=actual_longitudinal_traces ha hot K0 ν0 causal h z
  let Y:=fun u=>sourcePlus a K ν h z*unitY ha.le hot K0 (roots ha.le K0.le).1 causal u
  let D:=fun u=>sourcePlus a K ν h z*unitD ha.le hot K0 (roots ha.le K0.le).1 causal u
  let X:=fun u=>sourceMinus a K ν h z*unitY ha.le hot K0 (roots ha.le K0.le).2 causal u
  let Q:=fun u=>sourceMinus a K ν h z*unitD ha.le hot K0 (roots ha.le K0.le).2 causal u
  refine ⟨Y,D,X,Q,A.1.scale _,B.1.scale _,?_,?_,T.1.1,T.2.1⟩
  · unfold Y D;rw [robin_scale,A.2.1,mul_one]
  · unfold X Q;rw [robin_scale,B.2.1,mul_one]

/-- Given the physical EJL UV rows and true ingoing polar master
solutions, the readouts cannot be independently adjusted. -/
theorem longitudinal_readout_unique {a K ν:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (K0:0<K)
    (ν0:ν≠0) (causal:0≤s.re) (h z E J:ℂ) {Y D X Q:ℝ→ℂ}
    (A:Regular a K (rootP a K) s Y D) (B:Regular a K (rootM a K) s X Q)
    (yr:robin K (rootP a K) s Y D=sourcePlus a K ν h z)
    (xr:robin K (rootM a K) s X Q=sourceMinus a K ν h z)
    (yt:Y 0= -(3/4:ℂ)*(rootP a K:ℂ)*E-(ν:ℂ)*(K:ℂ)*J+(a:ℂ)*h/2)
    (xt:X 0= -(3/4:ℂ)*(rootM a K:ℂ)*E-(ν:ℂ)*(K:ℂ)*J+(a:ℂ)*h/2):
    E=(densityResponse ha.le hot K0 causal ν).energy h z ∧
    J=(densityResponse ha.le hot K0 causal ν).charge h z:=by
  have y:=response_actual ha.le hot K0 (roots ha.le K0.le).1 causal A
  have x:=response_actual ha.le hot K0 (roots ha.le K0.le).2 causal B
  rw [yr] at y;rw [xr] at x
  have eqY:Y 0=sourcePlus a K ν h z*polarPlus ha.le hot K0 causal:=by
    unfold response at y;unfold polarPlus;linear_combination -y
  have eqX:X 0=sourceMinus a K ν h z*polarMinus ha.le hot K0 causal:=by
    unfold response at x;unfold polarMinus;linear_combination -x
  have r:traceRow (a:ℂ) (K:ℂ) (ν:ℂ) (rootP a K:ℂ) h z E J
    (polarPlus ha.le hot K0 causal) 1 (sourcePlus a K ν h z):=by
    refine ⟨eqY.symm.trans yt,?_⟩
    simp [sourcePlus]
  have t:traceRow (a:ℂ) (K:ℂ) (ν:ℂ) (rootM a K:ℂ) h z E J
    (polarMinus ha.le hot K0 causal) 1 (sourceMinus a K ν h z):=by
    refine ⟨eqX.symm.trans xt,?_⟩
    simp [sourceMinus]
  have cne:(rootP a K:ℂ)≠(rootM a K:ℂ):=by exact_mod_cast (roots_order ha.le K0.le).2.2.ne'
  simpa [densityResponse] using unique_readout (ofReal_ne_zero.mpr K0.ne') (ofReal_ne_zero.mpr ν0)
    cne one_ne_zero one_ne_zero r t

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
