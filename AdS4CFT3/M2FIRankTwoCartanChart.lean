import AdS4CFT3.MassGasCanonical
import AdS4CFT3.M2FIRankTwoIntrinsicKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Notation
/-! # Pushforward of the original, FI-twisted two-eigenvalue Cartan functional
Unlike a vacuum partition reparametrization, this theorem transports
every bounded continuous relative-eigenvalue insertion through the
literal weighted determinant. The Weyl factor and Jacobian cancel;
the residual density normalization is 1/(2(4π)²). -/
noncomputable section
namespace AdS4CFT3.M2FIRankTwo
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology
def gap (x:Vec 2):ℝ:=(x 0-x 1)/2
def place (s t:ℝ):Vec 2:=![s+t,s-t]
def densityScale:ℝ:=(2*(4*π)^2)⁻¹
def density (s t:ℝ):ℝ:=tanh t^2/(cosh s+cosh t)
def insert (ζ:ℝ)(F:ℝ→ℝ):ℂ:=((2:ℕ).factorial:ℂ)⁻¹*
  ∫x:Vec 2,twist (-ζ) x*(minor 1 x:ℂ)*(F (gap x):ℂ)

theorem place_gap (s t:ℝ):gap (place s t)=t:=by simp [gap,place] <;>ring

theorem place_phase (ζ s t:ℝ):twist (-ζ) (place s t)=char (-2*ζ) s:=by
  unfold twist char;congr 3;simp [total,Fin.sum_univ_two,place];ring

theorem place_density (s t:ℝ):minor 1 (place s t)=densityScale*density s t:=by
  have visited (f:Fin 2→Fin 2→ℝ):pairProd f=f 0 1:=by simp [pairProd,Finset.prod_filter,Fin.prod_univ_two]
  rw [minor_eq_reduced (by decide),reducedIntegrand,visited,Fin.prod_univ_two]
  change weight 1 (s+t)*weight 1 (s-t)*tanh (((s-t)-(s+t))/(2*(1:ℕ)))^2=_
  rw [show ((s-t)-(s+t))/(2*(1:ℕ))= -t by push_cast;ring,tanh_neg,neg_sq]
  let u:ℝ:=(s+t)/2
  let v:ℝ:=(s-t)/2
  have ev:cosh s+cosh t=2*cosh u*cosh v:=by
    calc _=cosh (u+v)+cosh (u-v):=by congr 2 <;>dsimp [u,v] <;>ring
         _=_:=by rw [cosh_add,cosh_sub];ring
  unfold density densityScale weight boltz;rw [ev];push_cast
  change _ = (2*(4*π)^2)⁻¹*(tanh t^2/(2*cosh u*cosh v))
  dsimp [u,v];ring

def linearChart:Vec 2→ₗ[ℝ]Vec 2:=Matrix.toLin' !![1,1;1,-1]
theorem chart_det:LinearMap.det linearChart= -2:=by
  rw [linearChart,LinearMap.det_toLin',Matrix.det_fin_two];norm_num

theorem cartan_jacobian {F:Vec 2→ℂ}(int:Integrable F)(cont:Continuous F):
    ((2:ℕ).factorial:ℂ)⁻¹*(∫x:Vec 2,F x)=∫s:ℝ,∫t:ℝ,F (place s t):=by
  let e:=MeasurableEquiv.finTwoArrow (α:=ℝ)
  have hp:=MeasurePreserving.symm MeasurableEquiv.finTwoArrow (volume_preserving_finTwoArrow ℝ)
  have chart(p:ℝ×ℝ):linearChart (e.symm p)=place p.1 p.2:=by
    rcases p with ⟨s,t⟩;change linearChart ![s,t]=_
    ext i;fin_cases i <;>simp [linearChart,place,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>ring
  have mapVol:volume.map linearChart=ENNReal.ofReal (1/2:ℝ) • volume:=by
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (show LinearMap.det linearChart≠0 by rw [chart_det];norm_num),
      chart_det];norm_num
  have im:Integrable F (volume.map linearChart):=by rw [mapVol];exact int.smul_measure ENNReal.ofReal_ne_top
  have cm:=linearChart.continuous_of_finiteDimensional.measurable.aemeasurable (μ:=volume)
  have ip:=hp.integrable_comp_of_integrable ((integrable_map_measure im.aestronglyMeasurable cm).mp im)
  have fn:(F ∘ linearChart) ∘ e.symm=(fun p:ℝ×ℝ=>F (place p.1 p.2)):=by
    funext p;exact congrArg F (chart p)
  change Integrable ((F ∘ linearChart) ∘ e.symm) at ip
  rw [fn] at ip
  have swap:=integral_prod (fun p:ℝ×ℝ=>F (place p.1 p.2)) ip
  rw [←swap]
  change _=∫p:ℝ×ℝ,F (place p.1 p.2)
  have h1:(∫p:ℝ×ℝ,F (place p.1 p.2))=∫x:Vec 2,F (linearChart x):=by
    calc _=∫p:ℝ×ℝ,(F ∘ linearChart) (MeasurableEquiv.finTwoArrow.symm p):=
              integral_congr_ae (.of_forall fun p=>(congrArg F (chart p)).symm)
         _=_:=hp.integral_comp' (F ∘ linearChart)
  rw [h1]
  rw [←integral_map cm cont.aestronglyMeasurable,mapVol,integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num),Complex.real_smul]
  norm_num [Nat.factorial] <;>ring

theorem integrable_bounded_probe (ζ:ℝ)(F:ℝ→ℝ)(c:Continuous F){B:ℝ}(h:∀t,|F t|≤B):
    Integrable (fun x:Vec 2=>twist (-ζ) x*(minor 1 x:ℂ)*(F (gap x):ℂ)):=by
  have cg:Continuous gap:=((continuous_apply 0).sub (continuous_apply 1)).div_const 2
  have cf:=((twist_cont (n:=2) (-ζ)).mul (Complex.continuous_ofReal.comp (continuous_minor
    (k:=1) (by decide)))).mul (Complex.continuous_ofReal.comp (c.comp cg))
  apply ((minor_integrable (n:=2) (k:=1) (by decide)).mul_const B).mono' cf.aestronglyMeasurable
  apply Eventually.of_forall;intro x
  change ‖twist (-ζ) x*(minor 1 x:ℂ)*(F (gap x):ℂ)‖ ≤ minor 1 x*B
  simp only [norm_mul,twist_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (minor_bounds (k:=1) (by decide) x).1]
  exact mul_le_mul_of_nonneg_left (h _) (minor_bounds (k:=1) (by decide) x).1

theorem cartan_probe_pushforward (ζ:ℝ)(F:ℝ→ℝ)(c:Continuous F){B:ℝ}(h:∀t,|F t|≤B):
    insert ζ F=(densityScale:ℂ)*(∫s:ℝ,char (-2*ζ) s*((∫t:ℝ,density s t*F t:ℝ):ℂ)):=by
  have cg:Continuous gap:=((continuous_apply 0).sub (continuous_apply 1)).div_const 2
  have cf:=((twist_cont (n:=2) (-ζ)).mul (Complex.continuous_ofReal.comp (continuous_minor
    (k:=1) (by decide)))).mul (Complex.continuous_ofReal.comp (c.comp cg))
  rw [insert,cartan_jacobian (integrable_bounded_probe ζ F c h) cf]
  have point (s t:ℝ):
      twist (-ζ) (place s t)*(minor 1 (place s t):ℂ)*(F (gap (place s t)):ℂ)=
      (densityScale:ℂ)*(char (-2*ζ) s*((density s t*F t:ℝ):ℂ)):=by
    rw [place_phase,place_density,place_gap];push_cast;ring
  simp_rw [point,integral_const_mul,integral_complex_ofReal]

#print axioms cartan_probe_pushforward
end AdS4CFT3.M2FIRankTwo
