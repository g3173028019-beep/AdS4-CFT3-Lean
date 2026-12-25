import AdS4CFT3.ThermalHairPolarFluxConservation

/-!
# Finite metric part of the polar symplectic flux at the AdS boundary

The r term from the two cross time–area currents cancels only between
opposite frequencies. The remaining z² term and the λ/2 curvature term
are both essential in comparing with the mixed Brown–York pressure.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter
open scoped Topology

structure MetricTrace (z : ℂ) (w : ℝ→Cell) (m h j : ℂ) : Prop where
  angular : Tendsto (fun r=>w r 2) atTop (𝓝 m)
  lapse : Tendsto (fun r : ℝ=>(r:ℂ)*w r 0) atTop (𝓝 h)
  shift : Tendsto (fun r : ℝ=>(r:ℂ)*w r 1) atTop (𝓝 (2*z*m))
  size : Tendsto (fun r : ℝ=>(r:ℂ)*(w r 2-m)) atTop (𝓝 (-h/2))
  current : Tendsto (fun r : ℝ=>(r:ℂ)^2*w r 1-2*z*(r:ℂ)*m) atTop (𝓝 j)

structure MetricInfinity (d s Z p : ℝ→ℂ) : Prop where
  speed : Tendsto (fun r : ℝ=>s r/(r:ℂ)^2) atTop (𝓝 1)
  lapse : Tendsto d atTop (𝓝 1)
  scalarGradient : Tendsto (fun r : ℝ=>(r:ℂ)^2*p r) atTop (𝓝 0)
  compactCurvature : Tendsto (fun r : ℝ=>((r:ℂ)^2*Z r/2-(r:ℂ)*s r)/(r:ℂ)) atTop (𝓝 1)

def gravityCut (r d s Z p γ lam z : ℂ) (w y : Cell) :=
  polarForm (r^2*Z/2-r*s) (γ*r^2*s*p) (-lam*d*s/(4*z)) (z*r^2) 0 w y

def gravityLimit (lam z m h j n k l : ℂ) :=
  (1+lam/2+z^2)*(h*n-m*k)+z*(j*n+m*l)

/-- The opposite sign of the second Fourier frequency is indispensable
in subtracting the two linear-in-r contributions. -/
theorem opposite_shift_cut {z m h j n k l : ℂ} {w y : ℝ→Cell}
    (W : MetricTrace z w m h j) (Y : MetricTrace (-z) y n k l) :
    Tendsto (fun r : ℝ=>(r:ℂ)^2*(w r 1*y r 2+w r 2*y r 1)) atTop
      (𝓝 (j*n+m*l+z*(h*n-m*k))) := by
  have T:=(((W.current.mul Y.angular).add (W.angular.mul Y.current)).add
    ((Y.size.const_mul (2*z*m)).sub (W.size.const_mul (2*z*n))))
  apply (show Tendsto (fun r : ℝ=>((r:ℂ)^2*w r 1-2*z*(r:ℂ)*m)*y r 2+
    w r 2*((r:ℂ)^2*y r 1-2*(-z)*(r:ℂ)*n)+
    (2*z*m)*((r:ℂ)*(y r 2-n))-(2*z*n)*((r:ℂ)*(w r 2-m))) atTop
      (𝓝 (j*n+m*l+z*(h*n-m*k))) by
    convert T using 1 <;> first | (funext r;ring) | ring).congr'
  filter_upwards with r;ring

theorem uv_gravity_pair {d s Z p : ℝ→ℂ} (G : MetricInfinity d s Z p) {γ lam z m h j n k l : ℂ}
    (nz : z≠0) {w y : ℝ→Cell} (W : MetricTrace z w m h j) (Y : MetricTrace (-z) y n k l)
    (v : Tendsto (fun r : ℝ=>(r:ℂ)*w r 3) atTop (𝓝 0)) (u : Tendsto (fun r : ℝ=>(r:ℂ)*y r 3) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ=>gravityCut r (d r) (s r) (Z r) (p r) γ lam z (w r) (y r)) atTop
      (𝓝 (gravityLimit lam z m h j n k l)) := by
  let a:=fun r : ℝ=>((r:ℂ)^2*Z r/2-(r:ℂ)*s r)/(r:ℂ)
  let b:=fun r : ℝ=>γ*((r:ℂ)^2*p r)*(s r/(r:ℂ)^2)
  let c:=fun r : ℝ=> -lam*d r*(s r/(r:ℂ)^2)/(4*z)
  have A:=G.compactCurvature.mul ((W.lapse.mul Y.angular).sub (W.angular.mul Y.lapse))
  have B:=(((G.scalarGradient.const_mul γ).mul G.speed).mul ((W.lapse.mul u).sub (v.mul Y.lapse)))
  have C:=((((G.lapse.const_mul (-lam)).mul G.speed).div_const (4*z)).mul ((W.lapse.mul Y.shift).add (W.shift.mul Y.lapse)))
  have E:=(opposite_shift_cut W Y).const_mul z
  apply (show Tendsto (fun r : ℝ=>a r*(((r:ℂ)*w r 0)*y r 2-w r 2*((r:ℂ)*y r 0))+
    b r*(((r:ℂ)*w r 0)*((r:ℂ)*y r 3)-((r:ℂ)*w r 3)*((r:ℂ)*y r 0))+
    c r*(((r:ℂ)*w r 0)*((r:ℂ)*y r 1)+((r:ℂ)*w r 1)*((r:ℂ)*y r 0))+
    z*((r:ℂ)^2*(w r 1*y r 2+w r 2*y r 1))) atTop (𝓝 (gravityLimit lam z m h j n k l)) by
    convert ((A.add B).add C).add E using 1 <;> first | rfl | (dsimp [gravityLimit];field_simp [nz] <;> ring)).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r nr
  dsimp [gravityCut,polarForm,alt,symm,a,b,c]
  field_simp [Complex.ofReal_ne_zero.mpr nr,nz] <;> ring

theorem zero_metric_drive (lam z h j k l : ℂ) : gravityLimit lam z 0 h j 0 k l=0 := by
  dsimp [gravityLimit];ring

#print axioms uv_gravity_pair
end AdS4CFT3.Scalar.Thermal.Polar.Flux
