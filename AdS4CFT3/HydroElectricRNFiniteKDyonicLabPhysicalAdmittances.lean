import AdS4CFT3.HydroElectricRNFiniteKPolarLongitudinalSpectrum
import AdS4CFT3.HydroElectricRNFiniteKLabMatrix
/-!
# Actual finite-k electric-representative longitudinal and transverse admittances

At r_h=L=1 the EJL normalization is μ_E²=a; z=−ik E_x and
the spatial normalized longitudinal current has its explicit
metric Ward contact. The purely electric density matrix
comes from the true polar Robin solutions; the transverse
current matrix comes from the true axial Dirichlet solutions.
At each nonzero real ω both admittances have strictly positive
real part, enabling genuine finite-B laboratory source inversion.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
open Polar

def laplace (ω:ℝ):ℂ:= -I*(ω:ℂ)
lemma causal (ω:ℝ):0≤(laplace ω).re:=by simp [laplace,Complex.mul_re]
lemma laplace_ne {ω:ℝ} (w:ω≠0):laplace ω≠0:=mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr w)

def readout {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (μ ω:ℝ):Readout:=
  densityResponse ha.le hot (sq_pos_of_ne_zero hk) (causal ω) μ

def L {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (μ ω:ℝ):ℂ:=
  -(laplace ω)*(readout ha hot hk μ ω).densityElectric
def U {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (ω:ℝ):ℂ:=
  AA a (k^2) (plusResponse (K:=k^2) ha.le hot (causal ω)) (minusResponse (K:=k^2) ha.le hot (causal ω))/(-laplace ω)
def V {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (μ ω:ℝ):ℂ:=
  -(ω/k:ℝ)*(readout ha hot hk μ ω).densityMetric+(μ*ω/(2*k*k^2):ℝ)
def W {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (μ ω:ℝ):ℂ:=
  (-I*(k:ℂ))*(readout ha hot hk μ ω).energyElectric

lemma physical_longitudinal_currents {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0)
    (μ ω:ℝ) (h E:ℂ):
    let R:=readout ha hot hk μ ω
    R.energy h (-I*(k:ℂ)*E)=W ha hot hk μ ω*E+R.energyMetric*h ∧
    -(ω/k:ℝ)*R.charge h (-I*(k:ℂ)*E)+(μ*ω/(2*k*k^2):ℝ)*h=
      L ha hot hk μ ω*E+V ha hot hk μ ω*h:=by
  dsimp [Readout.energy,Readout.charge,W,L,V,laplace]
  push_cast
  constructor
  · ring
  · field_simp [ofReal_ne_zero.mpr hk] <;>ring

lemma root_response_weights {a K:ℝ} (ha:0<a) (K0:0<K) (P M:ℂ):
    AA a K P M=(weightP (rootP a K) (rootM a K):ℝ)*P+
      (weightM (rootP a K) (rootM a K):ℝ)*M:=by
  have d:(delta a K:ℂ)≠0:=ofReal_ne_zero.mpr (delta_pos ha.le K0.le).ne'
  have e:(rootP a K:ℂ)-(rootM a K:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast (roots_order ha.le K0.le).2.2.ne')
  unfold AA weightP weightM delta at *
  push_cast at *
  field_simp [e] <;>ring

lemma weight_pos {a K:ℝ} (ha:0<a) (K0:0<K):
    0<weightP (rootP a K) (rootM a K) ∧ 0<weightM (rootP a K) (rootM a K):=by
  have p:=root_signs ha K0
  have d:0<rootP a K-rootM a K:=by linarith [p.1,p.2]
  exact ⟨div_pos (neg_pos.mpr p.2) d,div_pos p.1 d⟩

lemma division_i_re (G:ℂ) {ω:ℝ} (h:ω≠0):
    (G/(I*(ω:ℂ))).re=G.im/ω:=by
  have d:(ω:ℂ)≠0:=ofReal_ne_zero.mpr h
  have e:G/(I*(ω:ℂ))=(-I*G)/(ω:ℂ):=by
    apply (eq_div_iff d).mpr
    have i:I*(ω:ℂ)≠0:=mul_ne_zero I_ne_zero d
    field_simp [i]
    rw [I_sq];ring
  rw [e,Complex.div_ofReal_re]
  simp [Complex.mul_re]

theorem transverse_passive {a k ω:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (ω0:ω≠0):
    0<(U ha hot hk ω).re:=by
  have K0:=sq_pos_of_ne_zero hk
  have weights:=weight_pos ha K0
  have P:=AdS4CFT3.Planar.Hydro.FiniteKStability.positive_absorption ha.le hot K0 (roots ha.le K0.le).1 ω0
  have M:=AdS4CFT3.Planar.Hydro.FiniteKStability.positive_absorption ha.le hot K0 (roots ha.le K0.le).2 ω0
  let s:=laplace ω
  have e:s=-(ω:ℂ)*I:=by unfold s laplace;ring
  have p:0<(plusResponse (K:=k^2) ha.le hot (causal ω)).im/ω:=by
    unfold plusResponse;simpa [laplace,mul_comm] using P
  have m:0<(minusResponse (K:=k^2) ha.le hot (causal ω)).im/ω:=by
    unfold minusResponse;simpa [laplace,mul_comm] using M
  unfold U
  rw [show -laplace ω=I*(ω:ℂ) by unfold laplace;ring,division_i_re _ ω0,
    root_response_weights ha K0]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  rw [add_div,mul_div_assoc,mul_div_assoc]
  exact add_pos (mul_pos weights.1 p) (mul_pos weights.2 m)

lemma densityElectric_weights {a K ν:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (K0:0<K) (C:0≤s.re):
    (densityResponse ha.le hot K0 C ν).densityElectric=
      (weightP (rootP a K) (rootM a K):ℝ)*polarPlus ha.le hot K0 C+
        (weightM (rootP a K) (rootM a K):ℝ)*polarMinus ha.le hot K0 C:=by
  have d:(rootP a K:ℂ)-(rootM a K:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast (roots_order ha.le K0.le).2.2.ne')
  unfold densityResponse AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response weightP weightM
  push_cast;field_simp [d] <;>ring

theorem longitudinal_passive {a k ω:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (ω0:ω≠0) (μ:ℝ):
    0<(L ha hot hk μ ω).re:=by
  have K0:=sq_pos_of_ne_zero hk
  have weights:=weight_pos ha K0
  have P:=Polar.positive_absorption ha.le hot K0 (roots ha.le K0.le).1 ω0
  have M:=Polar.positive_absorption ha.le hot K0 (roots ha.le K0.le).2 ω0
  have p:0< -(polarPlus ha.le hot K0 (causal ω)).im/ω:=by simpa [polarPlus,Polar.response,laplace] using P
  have m:0< -(polarMinus ha.le hot K0 (causal ω)).im/ω:=by simpa [polarMinus,Polar.response,laplace] using M
  have pn:0< -ω*(polarPlus ha.le hot K0 (causal ω)).im:=by
    have z:=mul_pos (sq_pos_of_ne_zero ω0) p
    field_simp [ω0] at z ⊢
    nlinarith
  have mn:0< -ω*(polarMinus ha.le hot K0 (causal ω)).im:=by
    have z:=mul_pos (sq_pos_of_ne_zero ω0) m
    field_simp [ω0] at z ⊢
    nlinarith
  unfold L readout
  rw [densityElectric_weights ha hot K0 (causal ω)]
  unfold laplace
  simp only [neg_mul,neg_neg,Complex.mul_re,Complex.mul_im,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,I_re,I_im,zero_mul,mul_zero,zero_sub,
    mul_one,one_mul,add_zero,zero_add]
  have e:=add_pos (mul_pos weights.1 pn) (mul_pos weights.2 mn)
  unfold laplace at e
  convert e using 1 <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
