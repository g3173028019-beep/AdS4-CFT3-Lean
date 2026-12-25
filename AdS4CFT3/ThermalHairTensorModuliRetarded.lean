import AdS4CFT3.ThermalHairTensorModuliTransfer

/-!
# Canonical tensor susceptibility and absorption

For the metric-source modulus, the *canonical* stress response is
subtracted by z² f(r) times the leading metric deformation, f′=r²/S.
A homogeneous real change of f is a real contact term on the real
frequency axis. The sign of the absorptive part below corresponds to
time dependence exp(z t); the overall gravitational action prefactor
is not reinstated here.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open Filter Set
open scoped Topology
variable {R k D0 : ℝ} {D S τ : ℝ→ℝ} {z : ℂ}

theorem boundary_continuous (G : Shear.ArealData R k D0 D S τ) (U : Shear.AdSEnd R D S)
    (pos : ∀ r,R<r → 0≤D r) (p : 0≤z.re) (nz : z≠0) :
    Tendsto (susceptibility G) (𝓝[Jost.retardedDomain]z) (𝓝 (susceptibility G z)) := by
  rw [response_dictionary G nz]
  have h:=((continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds).mul (Shear.retarded_shear_edge G U 0 pos p nz)
  apply h.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds nz)] with w wn using
    (response_dictionary G wn).symm

theorem canonical_absorption (G : Shear.ArealData R k D0 D S τ) (U : Shear.AdSEnd R D S)
    (pos : ∀ r,R<r → 0≤D r) (p : z.re=0) (w : z.im≠0) :
    (susceptibility G z).im=R^2*z.im/Complex.normSq (source G z) := by
  have nz:z≠0:=fun e=>w (by simp [e])
  have raw:=Shear.dissipative_susceptibility G U 0 pos p w
  let j:=Shear.sourceCurve G 0 z
  let c:=Shear.incomingSusceptibility G 0 z
  change -c.im=z.im/(R^2*Complex.normSq j) at raw
  have r0:=G.optical.radius.ne'
  have j0:j≠0:=Shear.nonzero_boundary_drive G U 0 p.ge nz pos
  have jn:=Complex.normSq_eq_zero.not.mpr j0
  have xnorm:Complex.normSq z=z.im^2:=by rw [Complex.normSq_apply,p];ring
  have y:Complex.normSq (source G z)=(R^4/z.im^2)*Complex.normSq j:=by
    unfold source
    rw [Complex.normSq_mul,Complex.normSq_div,←Complex.ofReal_pow,Complex.normSq_ofReal,xnorm]
    dsimp [j];ring
  rw [response_dictionary G nz,y]
  change (z^2*c).im=_
  rw [pow_two,Complex.mul_im,Complex.mul_re,Complex.mul_im,p]
  field_simp [r0,w,jn] at raw ⊢
  linear_combination (norm:=ring) z.im^2*raw

/-- A real local shift c changes the finite response by −c z²H₀.
For oscillatory frequencies this is real and changes no absorption. -/
theorem absorption_scheme (chi z : ℂ) (b : ℝ) (Z : z.re=0) :
    (chi-(b:ℂ)*z^2).im=chi.im := by
  simp [pow_two,Complex.mul_im,Z]

theorem absorption_positive (G : Shear.ArealData R k D0 D S τ) (U : Shear.AdSEnd R D S)
    (pos : ∀ r,R<r → 0≤D r) (p : z.re=0) (w : 0<z.im) : 0<(susceptibility G z).im := by
  have nz:z≠0:=fun n=>w.ne' (by simp [n])
  rw [canonical_absorption G U pos p w.ne']
  exact div_pos (mul_pos (sq_pos_of_pos G.optical.radius) w)
    (Complex.normSq_pos.mpr (tensor_readout G U pos p.ge nz).2.1)

#print axioms canonical_absorption
end AdS4CFT3.Scalar.Thermal.TensorModuli
