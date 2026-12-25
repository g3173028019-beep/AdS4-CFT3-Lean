import AdS4CFT3.PlanarComplexInterchange
import AdS4CFT3.PlanarComplexResolvent
/-! # Analytic continuation of the *actual* retarded electric Kubo quotient
The inverse problem is solved in the continuous-profile space, then uniquely
identified with real-frequency incoming data, rather than postulated. -/
noncomputable section
namespace AdS4CFT3.Planar.ComplexMode
open Complex Filter Set DC
open scoped Topology
lemma ratio_small {a:ℝ}(ht:a<3){w:ℝ}(ws:|w|≤radius a/2):‖(w:ℂ)/(radius a:ℂ)‖≤1/2:=by
  rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rad_pos ht)]
  apply (div_le_iff₀ (rad_pos ht)).2;linarith
lemma bulk_real {a w:ℝ}(ha:0≤a)(ht:a<3)(ws:|w|≤radius a/2)(Y:Space)(u:Dom):
    bulk ha ht w Y u=V a w Y u:=by
  have h:=series_sum (E:=EndRad) (M:=MX ha ht) (G:=2*gain a) (rad_pos ht) (mxBound ha ht) (z:=(w:ℂ)) (by simpa [Real.norm_eq_abs] using ws)
  have e:=((ContinuousMap.evalCLM ℂ u : Space→L[ℂ]ℂ).hasSum ((ContinuousLinearMap.apply ℂ Space Y).hasSum h))
  have em(n:ℕ):MX ha ht n Y u=outer a n Y u:=rfl
  have k:HasSum (fun n:ℕ=>((w:ℂ)/(radius a:ℂ))^n*outer a n Y u) (bulk ha ht w Y u):=by
    simpa only [bulk,map_smul,ContinuousLinearMap.apply_apply,ContinuousMap.evalCLM_apply,smul_eq_mul,em] using e
  exact k.unique (outer_sum ha ht u.property (ratio_small ht ws) Y)
lemma uv_real {a w:ℝ}(ha:0≤a)(ht:a<3)(ws:|w|≤radius a/2)(Y:Space):
    UV ha ht w Y=tail a w Y 0:=by
  have h:=series_sum (E:=EndFlux) (M:=JX ha ht) (G:=2*gain a) (rad_pos ht) (jxBound ha ht) (z:=(w:ℂ)) (by simpa [Real.norm_eq_abs] using ws)
  have ej(n:ℕ):JX ha ht n Y=inner a n Y 0:=rfl
  have e:HasSum (fun n:ℕ=>((w:ℂ)/(radius a:ℂ))^n*inner a n Y 0) (UV ha ht w Y):=by
    simpa only [UV,map_smul,ContinuousLinearMap.apply_apply,smul_eq_mul,ej] using (ContinuousLinearMap.apply ℂ ℂ Y).hasSum h
  have k:=inner_sum ha ht (ratio_small ht ws) Y 0;rw [true_inner ha ht w Y 0,real_flux ha ht w Y] at k
  exact e.unique k
theorem agrees {a:ℝ}(ha:0≤a)(ht:a<3):∀ᶠ w:ℝ in 𝓝 0,reg ha ht (w:ℂ)=absorb ha ht w:=by
  have z:Tendsto (fun w:ℝ=>(w:ℂ)) (𝓝 0) (𝓝 0):=by simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)) |>.tendsto
  have ab:Tendsto (fun w:ℝ=>|w|) (𝓝 0) (𝓝 0):=by simpa only [abs_zero] using continuous_abs.continuousAt (x:=(0:ℝ)) |>.tendsto
  filter_upwards [z (resolvent_eq ha ht),ab.eventually_lt_const (DC.radius_pos ha ht),ab.eventually_lt_const (show 0<radius a/2 by have:=rad_pos ht;positivity)] with w e r s
  let Y:=sol ha ht (w:ℂ)
  have y:Y=DC.mode ha ht w:=by
    apply DC.fixed_unique ha ht r
    ext u;have f:=congrArg (fun H:Space=>H u) e
    change Y u+(2*I*(w:ℂ))*(bulk ha ht w Y u)=1 at f
    rw [bulk_real ha ht s.le] at f
    change 1-2*I*w*V a w Y u=Y u;linear_combination (norm:=ring) -f
  change 1+2*(UV ha ht w Y)/(Y (clip 0))=_
  rw [uv_real ha ht s.le,y];rfl
theorem physical_germ {a:ℝ}(ha:0≤a)(ht:a<3):
    AnalyticAt ℂ (reg ha ht) 0 ∧ reg ha ht 0=(h a:ℂ)^2 ∧ ∀ᶠ w:ℝ in 𝓝 0,reg ha ht (w:ℂ)=absorb ha ht w:=by
  have z:Tendsto (fun w:ℝ=>(w:ℂ)) (𝓝 0) (𝓝 0):=by simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)) |>.tendsto
  have r:=(reg_holomorphic ha ht).continuousAt.tendsto.comp z
  have e:(fun w:ℝ=>reg ha ht (w:ℂ))=ᶠ[𝓝 0] absorb ha ht:=agrees ha ht
  exact ⟨reg_holomorphic ha ht,tendsto_nhds_unique r ((regular_limit ha ht).congr' e.symm),agrees ha ht⟩
end AdS4CFT3.Planar.ComplexMode
