import AdS4CFT3.HydroElectricRNModalDivision

/-!
# From the two charged radial sheets to a fifth-order matrix measurement

The first and second measured matrices suffice to combine every source.
Odd inverse-frequency coefficients are multiples of the leading matrix;
the fourth is proportional to the second. The fifth odd coefficient is
the first one sensitive to isothermal charge bias in absorption.
-/
noncomputable section
set_option maxHeartbeats 490000
open Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Transfer

def matrixJet (U V k e : ℝ) (t : ℂ) :=
  (U:ℂ)*t+(V:ℂ)*t^2-((k*U/2:ℝ):ℂ)*t^3-((3*k*V/4:ℝ):ℂ)*t^4+((e*U:ℝ):ℂ)*t^5

/-- The sheet eigenvector data only enter via two identities previously
measured as continuum and subleading source matrices. -/
theorem combine_jets {x y k m n U V : ℝ} (a : ℝ) (t : ℂ)
    (uv : x*(-k)-y*(-k)=U) (sv : x*(-m)-y*(-n)=V) :
    (x:ℂ)*masterJet a k m t-(y:ℂ)*masterJet a k n t=
      matrixJet U V k (3*k^2/8+a) t := by
  rw [←uv,←sv]; unfold masterJet matrixJet; push_cast; ring

theorem combine_limits {ι : Type*} {l : Filter ι} {x y k m n U V : ℝ} (a : ℝ)
    {t L R : ι → ℂ} (uv : x*(-k)-y*(-k)=U) (sv : x*(-m)-y*(-n)=V)
    (ll : Tendsto (fun i=>(L i-masterJet a k m (t i))/(t i)^5) l (𝓝 0))
    (rl : Tendsto (fun i=>(R i-masterJet a k n (t i))/(t i)^5) l (𝓝 0)) :
    Tendsto (fun i=>((x:ℂ)*L i-(y:ℂ)*R i-matrixJet U V k (3*k^2/8+a) (t i))/(t i)^5) l (𝓝 0) := by
  have z:=(ll.const_mul (x:ℂ)).sub (rl.const_mul (y:ℂ))
  simp only [mul_zero,sub_zero] at z; apply z.congr; intro i
  rw [← combine_jets a _ uv sv]; ring

/-- Return to fixed *physical* momentum and frequency. This pole
rescaling keeps the source normalization rT, not just dimensional weight. -/
theorem dimensional_scaling {r : ℝ} (rp : r≠0) (Q T K U V : ℝ) (t : ℂ) :
    ((r*T:ℝ):ℂ)*matrixJet U V ((K/r)^2) (3*((K/r)^2)^2/8+Q^2) ((r:ℂ)*t)=
      matrixJet (r^2*T*U) (r^3*T*V) (K^2) (3*K^4/8+(2*Q*r^2)^2/4) t := by
  unfold matrixJet; push_cast; field_simp [rp]; ring

def edge (t : ℝ) := Complex.I*(t:ℂ)

/-- Isolate the dissipative part on the physical retarded boundary. -/
theorem absorbed_jet (U V k e t : ℝ) :
    (matrixJet U V k e (edge t)).im=U*t+(k*U/2)*t^3+(e*U)*t^5 := by
  simp [matrixJet,edge,pow_succ,Complex.mul_im,Complex.mul_re]

theorem dispersive_jet (U V k e t : ℝ) :
    (matrixJet U V k e (edge t)).re= -V*t^2-(3*k*V/4)*t^4 := by
  simp [matrixJet,edge,pow_succ,Complex.mul_im,Complex.mul_re]

theorem normalized_edge_real (z : ℂ) (ω : ℝ) :
    (z/(edge ω⁻¹)^5).re=ω^5*z.im := by
  have c:(edge ω⁻¹)^5=Complex.I*((ω:ℂ)⁻¹)^5 := by
    unfold edge; rw [mul_pow,Complex.ofReal_inv]; norm_num [pow_succ,Complex.I_sq]
  rw [c,div_eq_mul_inv,mul_inv_rev,←inv_pow,inv_inv,Complex.inv_I,←Complex.ofReal_pow]
  simp [Complex.mul_re,Complex.mul_im]; simp only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]; ring

/-- The UV measurement is a subtracted ordinary limit; no infinite
frequency extrapolation across a contour or separate contact term. -/
theorem absorbed_limit {U V k e : ℝ} {Y : ℝ → ℂ}
    (z : Tendsto (fun ω=>(Y ω-matrixJet U V k e (edge ω⁻¹))/(edge ω⁻¹)^5) atTop (𝓝 0)) :
    Tendsto (fun ω:ℝ=>ω^4*(ω*(Y ω).im-U-(k*U/2)/ω^2)) atTop (𝓝 (e*U)) := by
  have re:=Complex.continuous_re.continuousAt.tendsto.comp z
  have v:=re.add_const (e*U)
  simp only [Complex.zero_re,zero_add] at v
  apply v.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with ω p
  change ((Y ω-matrixJet U V k e (edge ω⁻¹))/(edge ω⁻¹)^5).re+e*U=_
  rw [normalized_edge_real,Complex.sub_im,absorbed_jet]
  field_simp [p.ne']; ring

/-- The real part gives another separately observable UV combination.
The same complex remainder implies an extra little-o beyond the fourth
order: the fifth coefficient is invisible in the dispersive component. -/
theorem normalized_edge_imaginary (z : ℂ) (ω : ℝ) :
    (z/(edge ω⁻¹)^5).im= -(ω^5*z.re) := by
  have v:=normalized_edge_real (Complex.I*z) ω
  rw [mul_div_assoc,Complex.mul_re,Complex.I_re,zero_mul,Complex.I_im,one_mul,zero_sub,
    Complex.mul_im,Complex.I_re,zero_mul,Complex.I_im,one_mul,zero_add] at v
  linarith

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Transfer
