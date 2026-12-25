import AdS4CFT3.ThermalCFTTransform

/-! Geometry of the independent Rindler-cylinder integral: an actual
hyperbolic Laplace eigenfunction and the flat Weyl chart differential. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter
open scoped Topology
noncomputable section

lemma waveHeight_second (p:ℂ){y:ℝ}(hy:0<y):deriv (deriv (posPower p)) y=p*(p-1)*posPower p y/(y:ℂ)^2:=by
  have E:deriv (posPower p) =ᶠ[𝓝 y] fun t:ℝ=>p*posPower p t/(t:ℂ):=by filter_upwards [Ioi_mem_nhds hy] with t ht;exact (posPower_deriv p ht).deriv
  have D:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 y:=by simpa only[id_eq,Complex.ofReal_one] using (hasDerivAt_id y).ofReal_comp
  have Q:=((posPower_deriv p hy).const_mul p).div D (Complex.ofReal_ne_zero.mpr hy.ne')
  change HasDerivAt (fun t:ℝ=>p*posPower p t/(t:ℂ)) _ y at Q
  rw[E.deriv_eq,Q.deriv];field_simp[Complex.ofReal_ne_zero.mpr hy.ne'] <;> ring

def halfPlaneLaplace (F:ℝ→ℝ→ℂ)(x y:ℝ):ℂ:=(y:ℂ)^2*(deriv (deriv (fun x=>F x y)) x+deriv (deriv (fun y=>F x y)) y)

/-- The boundary eigenvalue λ is obtained by differentiating the same
horocyclic generalized eigenfunction that enters the Fourier integral. -/
theorem horocycle_eigenfunction (xi x:ℝ){y:ℝ}(hy:0<y):
    halfPlaneLaplace (fun _ h=>posPower (horoExp xi) h) x y= -(angularSpec xi:ℂ)*posPower (horoExp xi) y:=by
  have E:horoExp xi*(horoExp xi-1)= -(angularSpec xi:ℂ):=by unfold horoExp angularSpec;push_cast;linear_combination ((xi:ℂ)^2)*Complex.I_sq
  unfold halfPlaneLaplace;simp only[deriv_const',deriv_zero,zero_add,waveHeight_second _ hy,E];field_simp [Complex.ofReal_ne_zero.mpr hy.ne']

/-- Flat polar embedding (x,y cos θ,y sin θ): calculate the y,θ velocity
components along every actual linear path, before carrying out the Weyl rescaling. -/
theorem polar_velocity (θ y dy dt:ℝ):
  HasDerivAt (fun u:ℝ=>(y+dy*u)*Real.cos (θ+dt*u)) (dy*Real.cos θ-y*Real.sin θ*dt) 0 ∧
  HasDerivAt (fun u:ℝ=>(y+dy*u)*Real.sin (θ+dt*u)) (dy*Real.sin θ+y*Real.cos θ*dt) 0:=by
  have D(z k:ℝ):HasDerivAt (fun u:ℝ=>z+k*u) k 0:=by simpa only[id_eq,mul_one] using (((hasDerivAt_id (0:ℝ)).const_mul k).const_add z)
  constructor
  · apply ((D y dy).fun_mul (D θ dt).cos).congr_deriv;simp;ring
  · apply ((D y dy).fun_mul (D θ dt).sin).congr_deriv;simp;ring

theorem polar_weyl_metric (θ dx dy dt:ℝ){y:ℝ}(hy:0<y):
  (dx^2+(dy*Real.cos θ-y*Real.sin θ*dt)^2+(dy*Real.sin θ+y*Real.cos θ*dt)^2)/y^2=dt^2+(dx^2+dy^2)/y^2:=by
  field_simp [hy.ne'];linear_combination (dy^2+y^2*dt^2)*(Real.sin_sq_add_cos_sq θ)

#print axioms horocycle_eigenfunction
end
end AdS4CFT3.Scalar.Thermal
