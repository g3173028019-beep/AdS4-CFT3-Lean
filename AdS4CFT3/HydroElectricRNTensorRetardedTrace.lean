import AdS4CFT3.HydroElectricRNTensorRadialWave
/-!
# UV logarithmic momentum and the retarded tensor relaxation coefficient

The Schwarzschild logarithmic momentum equals the corresponding EF momentum
divided by the actual radial field; the ingoing phase cancels. Removing
the universal λ² times radius divergence leaves an ordinary boundary limit.
In particular there is no need to assume a finite source, a missing contact
term or a second-order UV expansion of some unspecified field.
-/
noncomputable section
set_option maxHeartbeats 330000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Trace
open Kernel Germ Radial

def canonical (a:ℝ) (V:X) (l:ℂ) (u:ℝ) :=
  (-(Tensor.black a u:ℂ)*velocity V l u+l*field V l u)/((u:ℂ)^2*field V l u)-l^2/(u:ℂ)

/-- The regularized expression including the source normalization. The
−ℓ³ contact comes from dividing the UV divergence by the EF field. -/
def regular (a:ℝ) (V:X) (l:ℂ) (u:ℝ) :=
  (l*((1+(a:ℂ))*(u:ℂ)-(a:ℂ)*(u:ℂ)^2)-(Tensor.black a u:ℂ)*DC.lift V u+
    l*(u:ℂ)*inner V u-l^3-l^2*(u:ℂ)^2*inner V u)/field V l u

theorem canonical_regular {a:ℝ} (V:X) (l:ℂ) {u:ℝ} (nz:u≠0) (source:field V l u≠0) :
    canonical a V l u=regular a V l u := by
  let Y:=field V l u;let T:=inner V u;let W:=DC.lift V u
  have eq:Y=1+l*(u:ℂ)+(u:ℂ)^3*T:=by unfold Y field;rw [inner_primitive]
  have yn:Y≠0:=source;have un:(u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr nz
  let f:ℂ:=(Tensor.black a u:ℝ)
  have ident:f=1-(1+(a:ℂ))*(u:ℂ)^3+(a:ℂ)*(u:ℂ)^4:=by unfold f Tensor.black;push_cast;rfl
  change (-f*(l+(u:ℂ)^2*W)+l*Y)/((u:ℂ)^2*Y)-l^2/(u:ℂ)=
    (l*((1+(a:ℂ))*(u:ℂ)-(a:ℂ)*(u:ℂ)^2)-f*W+l*(u:ℂ)*T-l^3-l^2*(u:ℂ)^2*T)/Y
  field_simp [un,yn];rw [ident,eq];ring

theorem source_zero (V:X) (l:ℂ):field V l 0=1:=by simp [field,primitive]

theorem canonical_limit (a:ℝ) (V:X) (l:ℂ) :
    Tendsto (canonical a V l) (𝓝[>] (0:ℝ)) (𝓝 (-DC.lift V 0-l^3)) := by
  have c:Continuous (field V l):=continuous_iff_continuousAt.mpr fun u=>(field_derivative V l u).continuousAt
  have b:Continuous (fun u:ℝ=>((Tensor.black a u:ℝ):ℂ)):=by unfold Tensor.black;fun_prop
  have f:=DC.liftC V;have g:=inner_cont V
  have reg:ContinuousAt (regular a V l) 0:=by unfold regular;fun_prop (disch := simp [source_zero])
  have v:regular a V l 0= -DC.lift V 0-l^3:=by simp [regular,Tensor.black,source_zero]
  have src:∀ᶠ u in 𝓝[>] (0:ℝ),field V l u≠0:=
    (c.continuousAt.eventually_ne (by simp [source_zero])).filter_mono nhdsWithin_le_nhds
  have pos:∀ᶠ u in 𝓝[>] (0:ℝ),u∈Ioi (0:ℝ):=self_mem_nhdsWithin
  have H:Tendsto (regular a V l) (𝓝[>] (0:ℝ)) (𝓝 (regular a V l 0)):=reg.continuousWithinAt.tendsto
  rw [v] at H;apply H.congr';filter_upwards [src,pos] with u s p;exact (canonical_regular V l p.ne' s).symm

def response {a:ℝ} (hot:a<3) (l:ℂ) := -DC.lift (slope hot l) 0-l^3
def relaxation {a:ℝ} (hot:a<3):ℂ:=DC.lift (op hot (seed hot)) 0

theorem true_shear_limit {a:ℝ} (hot:a<3) (l:ℂ) :
    Tendsto (canonical a (slope hot l) l) (𝓝[>] (0:ℝ)) (𝓝 (response hot l)):=canonical_limit .. 

theorem seed_zero {a:ℝ} (hot:a<3):DC.lift (seed hot) 0= -1 := by
  have c: (DC.clip 0:ℝ)=0:=DC.clip_val (by simp)
  change -(1-(a:ℂ)*((DC.clip 0:ℝ):ℂ))/((Tensor.regularizer a (DC.clip 0):ℝ):ℂ)= -1
  rw [c];norm_num [Tensor.regularizer]

theorem true_relaxation_error {a:ℝ} (hot:a<3) {l:ℂ} (small:‖l‖*cost hot≤1/2) :
    ‖response hot l-(l-l^2*relaxation hot)‖≤(1+2*‖seed hot‖*(cost hot)^2)*‖l‖^3 := by
  let E:X:=slope hot l-(l • seed hot+l^2 • op hot (seed hot))
  have H:=uniform_cubic hot small
  have v:response hot l-(l-l^2*relaxation hot)= -DC.lift E 0-l^3:=by
    change -DC.lift (slope hot l) 0-l^3-(l-l^2*relaxation hot)=
      -(DC.lift (slope hot l) 0-(l*DC.lift (seed hot) 0+l^2*relaxation hot))-l^3
    rw [seed_zero];ring
  rw [v];calc _≤‖-DC.lift E 0‖+‖l^3‖:=norm_sub_le ..
              _≤2*‖seed hot‖*(cost hot)^2*‖l‖^3+‖l‖^3:=by rw [norm_neg,norm_pow];exact add_le_add ((DC.lift_bound E 0).trans H) le_rfl
              _=_:=by ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Trace
