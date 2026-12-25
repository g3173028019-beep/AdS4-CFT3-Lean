import AdS4CFT3.HydroElectricRNFiniteKPolarStaticSign
import AdS4CFT3.HydroElectricRNFiniteKMixedStaticEnergy
import AdS4CFT3.HydroElectricRNFiniteKDyonicCausalGraph
/-!
# True static all-angle source chart in boundary gauge potentials

At ω=0 the magnetic and electric perturbations are described by
a_t,a_y, not by division by frequency. For k≠0 the two independent
boundary inductions are B⁰=ik a_y and Bʸ=−ik a_t.
In the EJL electric representative (μ_E²=a), z=K a_t and
J⁰=−π_t+μ_E h/(2K) with the standard density Ward contact,
while Jʸ=G_AA a_y. The static polar Robin and mixed axial
Dirichlet energy identities fix both static coefficients
strictly negative and real. Their product is strictly positive,
so the exact static all-angle determinant is positive.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def staticReadout {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (μ:ℝ):Readout:=
  densityResponse ha.le hot (sq_pos_of_ne_zero hk) (s:=0) (by simp) μ
def staticL {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (μ:ℝ):ℂ:=
  (staticReadout ha hot hk μ).densityElectric
def staticU {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0):ℂ:=
  AA a (k^2) (plusResponse (K:=k^2) (s:=0) ha.le hot (by simp))
    (minusResponse (K:=k^2) (s:=0) ha.le hot (by simp))
def staticV {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (μ:ℝ):ℂ:=
  -(staticReadout ha hot hk μ).densityMetric+(μ/(2*k^2):ℝ)
def staticW {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (μ:ℝ):ℂ:=
  (k^2:ℝ)*(staticReadout ha hot hk μ).energyElectric
def staticT {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (μ:ℝ):ℂ:=
  (staticReadout ha hot hk μ).energyMetric

lemma static_density_negative {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (μ:ℝ):
    (staticL ha hot hk μ).re<0 ∧ (staticL ha hot hk μ).im=0:=by
  have K0:=sq_pos_of_ne_zero hk
  let C:0≤(0:ℂ).re:=by simp
  have P:=Polar.static_response_pos ha.le hot K0 (roots ha.le K0.le).1
  have M:=Polar.static_response_pos ha.le hot K0 (roots ha.le K0.le).2
  have Pr:=Polar.static_response_real ha.le hot K0 (roots ha.le K0.le).1
  have Mr:=Polar.static_response_real ha.le hot K0 (roots ha.le K0.le).2
  have weights:=weight_pos ha K0
  unfold staticL staticReadout
  rw [densityElectric_weights ha hot K0 C]
  have p:(polarPlus ha.le hot K0 C).re<0:=by
    unfold Polar.response at P
    rw [Complex.neg_re] at P
    exact neg_pos.mp P
  have m:(polarMinus ha.le hot K0 C).re<0:=by
    unfold Polar.response at M
    rw [Complex.neg_re] at M
    exact neg_pos.mp M
  have pr:(polarPlus ha.le hot K0 C).im=0:=by
    unfold Polar.response at Pr
    rw [Complex.neg_im,neg_eq_zero] at Pr;exact Pr
  have mr:(polarMinus ha.le hot K0 C).im=0:=by
    unfold Polar.response at Mr
    rw [Complex.neg_im,neg_eq_zero] at Mr;exact Mr
  constructor
  · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact add_neg (mul_neg_of_pos_of_neg weights.1 p) (mul_neg_of_pos_of_neg weights.2 m)
  · simp [Complex.add_im,Complex.mul_im,pr,mr]

lemma static_transverse_negative {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0):
    (staticU ha hot hk).re<0 ∧ (staticU ha hot hk).im=0:=
  ⟨transverse_static_negative ha.le hot (sq_pos_of_ne_zero hk),
    transverse_static_real ha.le hot (sq_pos_of_ne_zero hk)⟩

theorem static_den_positive {a k C S:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0)
    (μ:ℝ) (angle:C^2+S^2=1):
    0<(den (staticL ha hot hk μ) (staticU ha hot hk) C S).re ∧
    (den (staticL ha hot hk μ) (staticU ha hot hk) C S).im=0:=by
  obtain ⟨l,li⟩:=static_density_negative ha hot hk μ
  obtain ⟨u,ui⟩:=static_transverse_negative ha hot hk
  have p:=mul_pos_of_neg_of_neg l u
  unfold den
  have C0:0≤C^2:=sq_nonneg C
  have S0:0≤S^2:=sq_nonneg S
  constructor
  · simp [pow_two,Complex.add_re,Complex.mul_re,Complex.mul_im,li,ui]
    by_cases c0:C=0
    · have S1:S^2=1:=by rw [c0,zero_pow (by norm_num:2≠0),zero_add] at angle;exact angle
      have sP:0<S^2:=by linarith
      nlinarith only [mul_pos sP p,c0,S1]
    · have cP:0<C^2:=sq_pos_of_ne_zero c0
      nlinarith only [cP,mul_nonneg S0 p.le]
  · simp [pow_two,Complex.add_im,Complex.mul_im,Complex.mul_re,li,ui]

theorem static_den_ne {a k C S:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0)
    (μ:ℝ) (angle:C^2+S^2=1):
    den (staticL ha hot hk μ) (staticU ha hot hk) C S≠0:=by
  intro e;have p:=(static_den_positive ha hot hk μ angle).1
  rw [e,Complex.zero_re] at p;exact lt_irrefl _ p

lemma physical_static_ensemble {a k μ:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0)
    (rn:μ^2=a) (h t y:ℂ):
    let R:=staticReadout ha hot hk μ;
    -R.charge h ((k^2:ℝ)*t)+(μ/(2*k^2):ℝ)*h= -(k^2:ℝ)*staticL ha hot hk μ*t+staticV ha hot hk μ*h ∧
    R.energy h ((k^2:ℝ)*t)=staticW ha hot hk μ*t+staticT ha hot hk μ*h:=by
  dsimp [Readout.energy,Readout.charge,staticL,staticV,staticW,staticT]
  constructor <;>ring

/-- Static Hodge source graph in scalar potential and transverse
vector potential. J₀ is the physical density (not π_t itself).
B⁰=ik y and Bʸ=−ik x. E is the energy readout. -/
structure StaticGraph (k:ℝ) (l u v w t:ℂ) (C S:ℝ)
    (atLab ayLab h x y J₀ Jy E:ℂ):Prop where
  sourceT : (C:ℂ)*x+(S:ℂ)*u/(I*k)*y=atLab
  sourceY : (C:ℂ)*y+(S:ℂ)*(k^2:ℝ)*l/(I*k)*x=ayLab+(S:ℂ)*v/(I*k)*h
  density : J₀=(C:ℂ)*(-(k^2:ℝ)*l*x+v*h)+(S:ℂ)*I*k*y
  transverse : Jy=(C:ℂ)*u*y-(S:ℂ)*I*k*x
  energy : E=w*x+t*h

def staticX (k:ℝ) (l u v:ℂ) (C S:ℝ) (atLab ayLab h:ℂ):ℂ:=
  ((C:ℂ)*atLab-(S:ℂ)*u/(I*k)*(ayLab+(S:ℂ)*v/(I*k)*h))/den l u C S
def staticY (k:ℝ) (l u v:ℂ) (C S:ℝ) (atLab ayLab h:ℂ):ℂ:=
  (-((S:ℂ)*(k^2:ℝ)*l/(I*k))*atLab+(C:ℂ)*(ayLab+(S:ℂ)*v/(I*k)*h))/den l u C S

lemma static_source_det {k:ℝ} (hk:k≠0) (l u:ℂ) (C S:ℝ):
    (C:ℂ)^2-((S:ℂ)*u/(I*k))*((S:ℂ)*(k^2:ℝ)*l/(I*k))=den l u C S:=by
  have n:(I*(k:ℂ))≠0:=mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hk)
  unfold den
  push_cast;field_simp [n,ofReal_ne_zero.mpr hk]
  ring_nf;rw [I_sq];ring

theorem static_inverse_source {k:ℝ} (hk:k≠0) {l u v:ℂ} {C S:ℝ}
    (d:den l u C S≠0) (atLab ayLab h:ℂ):
    (C:ℂ)*staticX k l u v C S atLab ayLab h+(S:ℂ)*u/(I*k)*staticY k l u v C S atLab ayLab h=atLab ∧
    (C:ℂ)*staticY k l u v C S atLab ayLab h+(S:ℂ)*(k^2:ℝ)*l/(I*k)*staticX k l u v C S atLab ayLab h=
      ayLab+(S:ℂ)*v/(I*k)*h:=by
  let A:ℂ:=(S:ℂ)*u/(I*k)
  let B:ℂ:=(S:ℂ)*(k^2:ℝ)*l/(I*k)
  let b:=ayLab+(S:ℂ)*v/(I*k)*h
  have e:(C:ℂ)^2-A*B=den l u C S:=static_source_det hk l u C S
  unfold staticX staticY
  change (C:ℂ)*(((C:ℂ)*atLab-A*b)/den l u C S)+A*((-B*atLab+(C:ℂ)*b)/den l u C S)=atLab ∧
    (C:ℂ)*((-B*atLab+(C:ℂ)*b)/den l u C S)+B*(((C:ℂ)*atLab-A*b)/den l u C S)=b
  constructor
  · field_simp [d];linear_combination (norm:=ring) atLab*e
  · field_simp [d];linear_combination (norm:=ring) b*e

theorem static_unique_source {k:ℝ} (hk:k≠0) {l u v:ℂ} {C S:ℝ} (d:den l u C S≠0)
    {atLab ayLab h x y:ℂ}
    (X:(C:ℂ)*x+(S:ℂ)*u/(I*k)*y=atLab)
    (Y:(C:ℂ)*y+(S:ℂ)*(k^2:ℝ)*l/(I*k)*x=ayLab+(S:ℂ)*v/(I*k)*h):
    x=staticX k l u v C S atLab ayLab h ∧ y=staticY k l u v C S atLab ayLab h:=by
  let A:ℂ:=(S:ℂ)*u/(I*k)
  let B:ℂ:=(S:ℂ)*(k^2:ℝ)*l/(I*k)
  let b:=ayLab+(S:ℂ)*v/(I*k)*h
  have e:(C:ℂ)^2-A*B=den l u C S:=static_source_det hk l u C S
  change (C:ℂ)*x+A*y=atLab at X
  change (C:ℂ)*y+B*x=b at Y
  unfold staticX staticY
  change x=((C:ℂ)*atLab-A*b)/den l u C S ∧ y=(-B*atLab+(C:ℂ)*b)/den l u C S
  constructor
  · apply (eq_div_iff d).mpr
    rw [←e]
    linear_combination (norm:=ring) (C:ℂ)*X-A*Y
  · apply (eq_div_iff d).mpr
    rw [←e]
    linear_combination (norm:=ring) (C:ℂ)*Y-B*X

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
