import AdS4CFT3.WilsonThermalPhase
/-! Restore M2 tension, actual compact Hopf circumference, AdS radius
and horizon length. This yields the ABJM classical short-distance
potential coefficient and dimensionless thermal screening range. -/
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set Filter MeasureTheory Gravity LensCover
open scoped Topology

def effectiveTension (p:SevenSphere)(R ell:ℝ)(k:ℕ):ℝ:=
  Wilson.tension ell*Wilson.wrappedLength p R k*(R/2)^2

theorem effective_tension {k N:ℕ}{R ell:ℝ}(p:SevenSphere)
    (hk:0<k)(hR:0<R)(hl:0<ell)
    (hf:(6/R)*(R^7*unitLensVolume k)=(2*Real.pi*ell)^6*N):
    effectiveTension p R ell k=sqrt (2*(N:ℝ)/k)/2:=by
  have A:=@Wilson.cutoff_subtraction p R ell 1 (1/2) hR.le (by norm_num) (by norm_num) k
  have B:=@Wilson.m2_action k N R ell 1 (1/2) p hk hR hl (by norm_num) (by norm_num) hf
  rw [A] at B
  have k0:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  unfold effectiveTension
  rw [Wilson.wrapped_length p hR.le]
  unfold Wilson.tension Wilson.circleRadius
  have e:Wilson.tension ell*(2*Real.pi*(R/k))*(R/2)^2=R^3/(8*Real.pi*k*ell^3):=by
    unfold Wilson.tension
    field_simp [Real.pi_ne_zero,k0,hl.ne'];ring
  unfold Wilson.tension at e
  rw [e]
  field_simp [Real.pi_ne_zero,k0,hl.ne'] at B ⊢
  nlinarith

def physicalWidth (zh Z:ℝ):ℝ:=zh*width Z
def physicalPotential (A zh Z:ℝ):ℝ:=A/zh*screenedPotential Z
def physicalBlack (zh z:ℝ):ℝ:=1-(z/zh)^3
def temperature (zh:ℝ):ℝ:=3/(4*Real.pi*zh)

theorem black_horizon {zh:ℝ}(hz:0<zh):
    HasDerivAt (physicalBlack zh) (-3/zh) zh:=by
  unfold physicalBlack
  convert (((hasDerivAt_id' zh).div_const zh).pow 3).const_sub 1 using 1
  norm_num [hz.ne'];ring

theorem temperature_from_surface_gravity {zh:ℝ}(hz:0<zh):
    -(deriv (physicalBlack zh) zh)/(4*Real.pi)=temperature zh:=by
  rw [(black_horizon hz).deriv]
  unfold temperature;ring

theorem shortDistance (A zh:ℝ)(h:0<zh):
    Tendsto (fun Z=>physicalWidth zh Z*physicalPotential A zh Z) (𝓝[>]0) (𝓝 (-4*A*StripRT.widthConstant^2)):=by
  have W:Tendsto width (𝓝[>]0) (𝓝 0):=by
    have h0:=width_continuous 0 (by norm_num : (0:ℝ)∈Icc 0 1)
    have h1:=h0.tendsto.mono_left near_zero_le
    rwa [width_endpoints.1] at h1
  have H:=(connected_uv.add (W.const_mul (2:ℝ))).const_mul A
  rw [mul_zero,add_zero] at H
  have e:A*(-4*StripRT.widthConstant^2)= -4*A*StripRT.widthConstant^2:=by ring
  rw [e] at H
  apply H.congr'
  exact Eventually.of_forall (fun Z=>by
    change A*(width Z*potential Z+2*width Z)=physicalWidth zh Z*physicalPotential A zh Z
    unfold physicalWidth physicalPotential screenedPotential
    field_simp [h.ne'] <;>ring)

theorem shortDistance_abjm {k N:ℕ}{R ell zh:ℝ}(p:SevenSphere)
    (hk:0<k)(hR:0<R)(hl:0<ell)(hzh:0<zh)
    (hf:(6/R)*(R^7*unitLensVolume k)=(2*Real.pi*ell)^6*N):
    Tendsto (fun Z=>physicalWidth zh Z*physicalPotential (effectiveTension p R ell k) zh Z) (𝓝[>]0)
      (𝓝 (-2*sqrt (2*(N:ℝ)/k)*StripRT.widthConstant^2)):=by
  have h:=shortDistance (effectiveTension p R ell k) zh hzh
  rw [effective_tension p hk hR hl hf] at h ⊢
  convert h using 1 <;>ring

theorem dimensionless_screening_bound:
    ∃ c:ℝ,0<c ∧ ∀ zh>0,∀Z∈Icc (0:ℝ) 1,temperature zh*physicalWidth zh Z≤c:=by
  obtain ⟨z,hz,p,M⟩:=maximal_connected_separation
  refine ⟨3/(4*Real.pi)*width z,by positivity,?_⟩
  intro zh hzh Z hZ
  have e:temperature zh*physicalWidth zh Z=3/(4*Real.pi)*width Z:=by
    unfold temperature physicalWidth
    field_simp [hzh.ne',Real.pi_ne_zero]
  rw [e]
  exact mul_le_mul_of_nonneg_left (M Z hZ) (by positivity)

#print axioms effective_tension
#print axioms shortDistance_abjm
#print axioms dimensionless_screening_bound
end AdS4CFT3.WilsonThermal
