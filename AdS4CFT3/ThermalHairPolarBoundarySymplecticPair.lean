import AdS4CFT3.ThermalHairPolarRobinStressAction

/-!
# The polar source–momentum two-form before a bulk flux argument

There are two angular directions. If δg_ij=2m g_ij, the local boundary
volume varies by 2m. Thus the momentum conjugate to a scalar source is
a density, and its linear variation includes the equilibrium expectation
times 2m. Omitting this term gives a false failure of Legendre covariance
for a metric–scalar pair. No conservation or positivity of a bulk
symplectic current is asserted in this boundary calculation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV.Ensemble

structure StressDrive where
  metric : ℂ
  pressure : ℂ
  alpha : ℂ
  beta : ℂ

def dirichletPair (γ : ℝ) (B : ℂ) (x y : StressDrive) :=
  2*(x.pressure*y.metric-y.pressure*x.metric)+2*(γ:ℂ)*
    ((x.beta+2*B*x.metric)*y.alpha-(y.beta+2*B*y.metric)*x.alpha)

def robinPair (γ : ℝ) (κ A B : ℂ) (x y : StressDrive) :=
  2*((x.pressure+localVariation γ κ A B x.alpha x.beta)*y.metric-
    (y.pressure+localVariation γ κ A B y.alpha y.beta)*x.metric)+2*(γ:ℂ)*
    ((x.alpha+2*A*x.metric)*source κ y.alpha y.beta-(y.alpha+2*A*y.metric)*source κ x.alpha x.beta)

theorem same_boundary_pair (γ : ℝ) (κ A B : ℂ) (x y : StressDrive) :
    robinPair γ κ A B x y=dirichletPair γ B x y := by
  dsimp [robinPair,dirichletPair,localVariation,source];ring

theorem scaling_boundary_pair (γ : ℝ) (A B ℓ : ℂ) (x y : StressDrive) :
    let shifted:=fun u : StressDrive=>{u with beta:=u.beta+ℓ*u.alpha,pressure:=u.pressure+2*(γ:ℂ)*ℓ*A*u.alpha}
    dirichletPair γ (B+ℓ*A) (shifted x) (shifted y)=dirichletPair γ B x y := by
  dsimp [dirichletPair];ring

theorem fixed_source_plane_isotropic (γ : ℝ) (κ A B : ℂ) (x y : StressDrive)
    (mx : x.metric=0) (my : y.metric=0) (jx : source κ x.alpha x.beta=0) (jy : source κ y.alpha y.beta=0) :
    dirichletPair γ B x y=0 := by
  rw [←same_boundary_pair γ κ A B,robinPair,mx,my,jx,jy];ring

#print axioms same_boundary_pair
#print axioms fixed_source_plane_isotropic
end AdS4CFT3.Scalar.Thermal.Polar.UV.Ensemble

