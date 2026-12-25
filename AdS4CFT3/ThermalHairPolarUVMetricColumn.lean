import AdS4CFT3.ThermalHairPolarUVOperatorTail

/-!
# Subtracting the undamped conformal source in the gravitational equations

On the original radial operator the metric-source column in H and in
C+H/2 starts at order r⁻², while J starts at 2z/r. The λ+2 here is
the actual compact negative-curvature shift. These cancellations isolate
normal gravitational tails without imposing a Dirichlet boundary condition.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Hamilton Set Filter
open scoped Topology

def sourceOnly (m : ℂ) : Vec := ![0,0,m,0,0]
def noSource (y : Vec) : Vec := ![y 0,y 1,0,y 3,y 4]

theorem split_source (y : Vec) : noSource y+sourceOnly (y 2)=y := by
  funext j;fin_cases j <;> simp [noSource,sourceOnly]

def curvedColumn (lam : ℝ) (D S : ℝ→ℝ) (z : ℂ) (r : ℝ) :=
  2*(2*z^2/((S r:ℂ)/(r:ℂ)^2)+(D r:ℂ)*((lam:ℂ)+2))/((qOrbitSlope D S r:ℂ)/(r:ℂ))

theorem exact_source_column {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (p : R<r) (n : 0<qOrbitSlope D S r) (z m : ℂ) :
    let E:=remainder g γ lam D S φ z r (sourceOnly m)
    (r:ℂ)^2*E 0=curvedColumn lam D S z r*m ∧
    (r:ℂ)*E 1=2*z*m/((S r:ℂ)/(r:ℂ)^2) ∧
    (r:ℂ)^2*E 2=curvedColumn lam D S z r*m ∧ E 3=0 ∧ E 4=0 := by
  have rn:=Complex.ofReal_ne_zero.mpr (A.radius.trans p).ne'
  have sn:=Complex.ofReal_ne_zero.mpr (A.speed r p).ne'
  have en:=Complex.ofReal_ne_zero.mpr n.ne'
  dsimp [remainder,radiusLinear,eulerLinear,jordanLinear,restoreLinear,dampLinear,sourceOnly,curvedColumn,
    euler,slope,jordan,restore,damp] <;> push_cast
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp [rn,sn,en] <;> ring

theorem metric_column_limit {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (B : Rates D S φ) (z : ℂ) :
    Tendsto (curvedColumn lam D S z) atTop (𝓝 (2*z^2+(lam:ℂ)+2)) := by
  have s:Tendsto (fun r : ℝ=>(S r:ℂ)/(r:ℂ)^2) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1:ℝ)).comp B.speed
  have n:Tendsto (fun r : ℝ=>(qOrbitSlope D S r:ℂ)/(r:ℂ)) atTop (𝓝 2):=by
    simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_ofNat] using
      (Complex.continuous_ofReal.tendsto (2:ℝ)).comp B.redshift
  have d:Tendsto (fun r=>(D r:ℂ)) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto (1:ℝ)).comp B.lapse
  have H:=((((tendsto_const_nhds (x:=2*z^2)).div s one_ne_zero).add (d.mul_const ((lam:ℂ)+2))).const_mul 2).div n (by norm_num)
  convert H using 1 <;> first | rfl | ring

theorem no_source_bound {r K : ℝ} (rp : 0<r) (k : 0≤K) (y : Vec)
    (B : ∀ i : Fin 5,i≠2 → ‖y i‖≤K/r^(3/4:ℝ)) : ‖noSource y‖≤K/r^(3/4:ℝ):=by
  have n:=div_nonneg k (Real.rpow_nonneg rp.le (3/4:ℝ));apply (pi_norm_le_iff_of_nonneg n).mpr
  intro i;fin_cases i
  · exact B 0 (by decide)
  · exact B 1 (by decide)
  · simpa [noSource] using n
  · exact B 3 (by decide)
  · exact B 4 (by decide)

#print axioms exact_source_column
#print axioms metric_column_limit
end AdS4CFT3.Scalar.Thermal.Polar.UV
