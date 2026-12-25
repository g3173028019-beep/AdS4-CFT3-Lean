import AdS4CFT3.HydroElectricRNFiniteKExtremalStaticLabPotentialGraph
/-!
# Exact nonzero-frequency to potential-coordinate chart

For arbitrary frequency parameter s≠0 at nonzero k, write
the original and lab electric sources as E_x=ik a_t,
E_y=−s a_y, and use the genuine contact-subtracted density
and corrected transverse metric-current coefficient.
The very same Hodge inverse source graph is then the
static-potential algebra for coefficients l=densityElectric,
u=G_AA, v=−subtracted densityMetric, Z=G_YA/2−μ/k.
There is no division by s in the potential-coordinate
equations themselves. This makes the exact true Euclidean
limit of the whole metric-driven normal matrix meaningful.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab

theorem dynamic_potential_chart_exact {k:ℝ} (hk:k≠0) {s l u v z:ℂ} (s0:s≠0)
    {c b:ℝ} (D:labDen l u c b≠0) (h g atLab ay:ℂ):
    let q:=I*(k:ℂ)
    let L:=-s*l
    let U:=u/(-s)
    let V:=-s*v/q
    let x:=extStaticOrigAt k l u v z c b h g atLab ay
    let y:=extStaticOrigAy k l u v z c b h g atLab ay
    labDen L U c b=labDen l u c b∧
    dualMetricOrigX L U V z c b h g (q*atLab) (-s*ay)=q*x∧
    dualMetricOrigY L U V z c b h g (q*atLab) (-s*ay)= -s*y:=by
  let q:=I*(k:ℂ)
  let L:=-s*l
  let U:=u/(-s)
  let V:=-s*v/q
  let x:=extStaticOrigAt k l u v z c b h g atLab ay
  let y:=extStaticOrigAy k l u v z c b h g atLab ay
  have q0:q≠0:=mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hk)
  have K:((k^2:ℝ):ℂ)= -q^2:=by unfold q;push_cast;rw [mul_pow,I_sq];ring
  have E:L*U=l*u:=by unfold L U;field_simp [s0] <;>ring
  have den:labDen L U c b=labDen l u c b:=by unfold labDen;rw [mul_assoc ((b:ℂ)^2),E];ring
  have d:labDen L U c b≠0:=by rw [den];exact D
  obtain ⟨A,B⟩:=ext_static_potential_source_inverse (v:=v) (z:=z) hk D h g atLab ay
  have A':(c:ℂ)*x+(b:ℂ)*(u*y+z*g)/q=atLab:=A
  have B':(c:ℂ)*y+(b:ℂ)*(k^2:ℝ)*l/q*x=ay+(b:ℂ)*v/q*h:=B
  have UY:U*(-s*y)=u*y:=by unfold U;field_simp [s0] <;>ring
  have X:(c:ℂ)*(q*x)+(b:ℂ)*(U*(-s*y)+z*g)=q*atLab:=by
    rw [UY]
    calc
      _ = q*((c:ℂ)*x+(b:ℂ)*(u*y+z*g)/q):=by field_simp [q0]
      _ = _ :=by rw [A']
  have Y:(c:ℂ)*(-s*y)-(b:ℂ)*(L*(q*x)+V*h)= -s*ay:=by
    calc
      _ = (-s)*((c:ℂ)*y+(b:ℂ)*(k^2:ℝ)*l/q*x-(b:ℂ)*v/q*h):=by unfold L V;rw [K];field_simp [q0] <;>ring
      _ = _ :=by rw [B'];ring
  obtain ⟨a,b'⟩:=dual_metric_lab_unique d h g (q*atLab) (-s*ay) (q*x) (-s*y) X Y
  exact ⟨den,a.symm,b'.symm⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
