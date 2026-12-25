import AdS4CFT3.HydroElectricRNStandardTensorEinstein
/-!
# The renormalized zeroth-gradient Brown--York stress of the planar RN brane

The blackening and its true derivative enter different eigenvalues of the
mixed extrinsic curvature. Applying the AdS₄ flat-boundary counterterm
before taking the limit produces energy 2m and pressure m, including
at nonzero density. Finite-radius pressures are not identified with m.
-/
noncomputable section
set_option maxHeartbeats 235000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Equilibrium

def f (m n z:ℝ) := 1-m*z^3+n^2*z^4/4
def s (m n z:ℝ) := Real.sqrt (f m n z)
def numerator (m n z:ℝ) := 1+m*z^3/2-n^2*z^4/4
def kTime (m n z:ℝ) := numerator m n z/s m n z
def kSpace (m n z:ℝ) := s m n z
def traceK (m n z:ℝ) := kTime m n z+2*kSpace m n z
def energy (m n z:ℝ) := 2/z^3*(kTime m n z-traceK m n z+2)
def pressure (m n z:ℝ) := -2/z^3*(kSpace m n z-traceK m n z+2)

theorem unscaled_lapse {r:ℝ} (rn:r≠0) (m n:ℝ) :
    r^2*f m n (1/r)=r^2-m/r+n^2/(4*r^2) := by unfold f;field_simp [rn]

theorem time_curvature {r:ℝ} (rp:0<r) {m n:ℝ} (fp:0<f m n (1/r)) :
    kTime m n (1/r)=(2*r+m/r^2-n^2/(2*r^3))/(2*Real.sqrt (r^2*f m n (1/r))) := by
  rw [Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq rp.le]
  unfold kTime numerator s;field_simp [rp.ne',(Real.sqrt_pos_of_pos fp).ne'];ring

theorem space_curvature {r:ℝ} (rp:0<r) (m n:ℝ) :
    kSpace m n (1/r)=Real.sqrt (r^2*f m n (1/r))/r := by
  rw [Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq rp.le];unfold kSpace s;field_simp [rp.ne']

def massTail (m n z:ℝ) := m-n^2*z/4

theorem redshift_defect {m n z:ℝ} (fp:0<f m n z) :
    1-s m n z=z^3*massTail m n z/(1+s m n z) := by
  have norm:(s m n z)^2=f m n z:=Real.sq_sqrt fp.le
  have den:0<1+s m n z:=by unfold s;positivity
  apply (eq_div_iff den.ne').mpr;unfold massTail f at *;nlinarith only [norm]

def finiteEnergy (m n z:ℝ) := 4*massTail m n z/(1+s m n z)
def finitePressure (m n z:ℝ) :=
  (2*z^3*(massTail m n z)^2/(1+s m n z)^2+m-n^2*z/2)/s m n z

theorem renormalized_energy {m n z:ℝ} (zn:z≠0) (fp:0<f m n z) :
    energy m n z=finiteEnergy m n z := by
  have E:=redshift_defect fp;have p:0<1+s m n z:=by unfold s;positivity
  unfold energy traceK finiteEnergy kSpace
  field_simp [zn,p.ne'] at E ⊢;linear_combination (norm:=ring) 4*E

theorem renormalized_pressure {m n z:ℝ} (zn:z≠0) (fp:0<f m n z) :
    pressure m n z=finitePressure m n z := by
  let S:=s m n z;let M:=massTail m n z
  have sp:0<S:=Real.sqrt_pos_of_pos fp;have den:1+S≠0:=by positivity
  have E:1-S=z^3*M/(1+S):=redshift_defect fp
  have norm:S^2=f m n z:=Real.sq_sqrt fp.le
  have sq:(1-S)^2=z^6*M^2/(1+S)^2:=by rw [E,div_pow,mul_pow];ring
  have H: S+numerator m n z/S-2=((1-S)^2+m*z^3/2-n^2*z^4/4)/S:=by
    unfold numerator;field_simp [sp.ne'];ring
  unfold pressure traceK kTime kSpace finitePressure
  change -2/z^3*(S-(numerator m n z/S+2*S)+2)= _/S
  rw [show S-(numerator m n z/S+2*S)+2= -(S+numerator m n z/S-2) by ring,H,sq]
  change -2/z^3*(-((z^6*M^2/(1+S)^2+m*z^3/2-n^2*z^4/4)/S))=(2*z^3*M^2/(1+S)^2+m-n^2*z/2)/S
  field_simp [zn,sp.ne',den];ring

theorem cutoff_limit (m n:ℝ) :
    Tendsto (energy m n) (𝓝[>] (0:ℝ)) (𝓝 (2*m)) ∧
    Tendsto (pressure m n) (𝓝[>] (0:ℝ)) (𝓝 m) := by
  have sc:Continuous (s m n):=by unfold s f;fun_prop
  have mc:Continuous (massTail m n):=by unfold massTail;fun_prop
  have f0:f m n 0=1:=by simp [f]
  have S:s m n 0=1:=by simp [s,f0]
  have P:∀ᶠ z in 𝓝[>] (0:ℝ),0<f m n z:=by
    have fc:Continuous (f m n):=by unfold f;fun_prop
    have T:Tendsto (f m n) (𝓝[>] (0:ℝ)) (𝓝 1):=f0 ▸ ((fc.tendsto 0).mono_left nhdsWithin_le_nhds)
    exact T (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))
  have ec:ContinuousAt (finiteEnergy m n) 0:=by unfold finiteEnergy;fun_prop (disch := simp [S])
  have pc:ContinuousAt (finitePressure m n) 0:=by unfold finitePressure;fun_prop (disch := simp [S])
  have h0:∀ᶠ z in 𝓝[>] (0:ℝ), z∈Ioi (0:ℝ):=self_mem_nhdsWithin
  have h:∀ᶠ z in 𝓝[>] (0:ℝ),z≠0:=h0.mono fun z hz=>hz.ne'
  constructor
  · have E:=ec.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
    rw [show finiteEnergy m n 0=2*m by unfold finiteEnergy massTail;rw [S];ring] at E
    exact E.congr' (P.and h|>.mono fun z hz=>(renormalized_energy hz.2 hz.1).symm)
  · have E:=pc.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
    rw [show finitePressure m n 0=m by unfold finitePressure;rw [S];ring] at E
    exact E.congr' (P.and h|>.mono fun z hz=>(renormalized_pressure hz.2 hz.1).symm)

end AdS4CFT3.Planar.Hydro.FluidGravity.Equilibrium
