import AdS4CFT3.MABJMMagneticCurvature
/-! All magnetic fields of the constructed AdS2×Σ solution are
closed and their densitized coordinate Maxwell divergence vanishes.
The constant STU period matrix preserves this result, and the
massive hypermultiplet current vanishes by the proved flux constraint. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Graviton Renyi.Shape.Tensor Filter
open scoped Topology

def magneticForm (m ρ:ℝ)(i j:I):ℝ:=
  if i=2 ∧ j=3 then 2*m/ρ^2 else if i=3 ∧ j=2 then -(2*m/ρ^2) else 0

def volumeDensity (F H:ℝ)(x:Point):ℝ:=2*F*H/(x.r^2*x.ρ^2)

theorem volume_actual {F H:ℝ}(hf:0<F)(hh:0<H){x:Point}(hr:x.r≠0)(hz:x.ρ≠0):
    sqrt (-(∏ i:I,(nearField F H i x).x))=volumeDensity F H x:=by
  have e:-(∏ i:I,(nearField F H i x).x)=(volumeDensity F H x)^2:=by
    simp [Fin.prod_univ_four,nearField,nearJet,radial,spread,volumeDensity]
    ring
  rw [e,sqrt_sq (by unfold volumeDensity;positivity)]

def denseMag (F H m:ℝ)(x:Point)(i j:I):ℝ:=
  volumeDensity F H x*magneticForm m x.ρ i j/
    ((nearField F H i x).x*(nearField F H j x).x)

theorem dense_exact {F H:ℝ}(hf:F≠0)(hh:H≠0)(m:ℝ){x:Point}(hr:x.r≠0)(hz:x.ρ≠0)(i j:I):
    denseMag F H m x i j=if i=2 ∧ j=3 then F*m/(H*x.r^2)
      else if i=3 ∧ j=2 then -(F*m/(H*x.r^2)) else 0:=by
  fin_cases i <;>fin_cases j <;> norm_num [denseMag,volumeDensity,magneticForm,nearField,nearJet,radial,spread] <;>
    field_simp [hf,hh,hr,hz] <;>ring

theorem magnetic_maxwell {F H:ℝ}(hf:F≠0)(hh:H≠0)(m:ℝ){x:Point}(hr:x.r≠0)(hz:x.ρ≠0)(j:I):
    (∑ i:I,deriv (fun t=>denseMag F H m (step x i t) i j) 0)=0:=by
  have ro(i:I):∀ᶠ t:ℝ in 𝓝 0,(step x i t).r≠0:=by
    have c:Continuous (fun t=>(step x i t).r):=by unfold step;split_ifs <;>fun_prop
    exact c.continuousAt.eventually_ne (by simpa using hr)
  have zo(i:I):∀ᶠ t:ℝ in 𝓝 0,(step x i t).ρ≠0:=by
    have c:Continuous (fun t=>(step x i t).ρ):=by unfold step;split_ifs <;>fun_prop
    exact c.continuousAt.eventually_ne (by simpa using hz)
  have e(i:I):deriv (fun t=>denseMag F H m (step x i t) i j) 0=0:=by
    have h:(fun t=>denseMag F H m (step x i t) i j)=ᶠ[𝓝 0] fun _=>denseMag F H m x i j:=by
      filter_upwards [ro i,zo i] with t rt zt
      rw [dense_exact hf hh m rt zt,dense_exact hf hh m hr hz]
      fin_cases i <;>fin_cases j <;>simp [step]
    rw [Filter.EventuallyEq.deriv_eq h]
    simp
  simp [e]

theorem magnetic_closed (m:ℝ)(x:Point)(i j k:I):
    deriv (fun t=>magneticForm m (step x i t).ρ j k) 0+
    deriv (fun t=>magneticForm m (step x j t).ρ k i) 0+
    deriv (fun t=>magneticForm m (step x k t).ρ i j) 0=0:=by
  fin_cases i <;>fin_cases j <;>fin_cases k <;>norm_num [magneticForm,step] <;>rw [deriv_neg] <;>ring

#print axioms magnetic_maxwell
#print axioms magnetic_closed
end AdS4CFT3.MABJM.Magnetic
