import AdS4CFT3.HydroElectricRNFiniteKExtremalStaticLabSigns
import AdS4CFT3.HydroElectricRNFiniteKExtremalDualMetricLabGraph
/-!
# The genuine static dyonic chart in independent gauge potentials

At zero frequency do not divide by s. Independent scalar
and transverse vector potentials give B⁰=ik a_y,
Bʸ=−ik a_t, with the actual static canonical density and
magnetic-potential responses. The source inversion is
solved with both scalar metric and transverse invariant
metric drives. Its determinant is the strictly positive
one verified from the genuine extremal static radial
solutions, not an ansatz continued from ω≠0.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab

def extStaticMixA (k:ℝ) (u:ℂ) (b:ℝ):ℂ:=(b:ℂ)*u/(I*(k:ℂ))
def extStaticMixB (k:ℝ) (l:ℂ) (b:ℝ):ℂ:=(b:ℂ)*(k^2:ℝ)*l/(I*(k:ℂ))
def extStaticAtShift (k:ℝ) (z:ℂ) (b:ℝ) (g atLab:ℂ):ℂ:=atLab-(b:ℂ)*z/(I*(k:ℂ))*g
def extStaticAyShift (k:ℝ) (v:ℂ) (b:ℝ) (h ay:ℂ):ℂ:=ay+(b:ℂ)*v/(I*(k:ℂ))*h
def extStaticOrigAt (k:ℝ) (l u v z:ℂ) (c b:ℝ) (h g atLab ay:ℂ):ℂ:=
  ((c:ℂ)*extStaticAtShift k z b g atLab-extStaticMixA k u b*extStaticAyShift k v b h ay)/labDen l u c b
def extStaticOrigAy (k:ℝ) (l u v z:ℂ) (c b:ℝ) (h g atLab ay:ℂ):ℂ:=
  (-extStaticMixB k l b*extStaticAtShift k z b g atLab+(c:ℂ)*extStaticAyShift k v b h ay)/labDen l u c b

lemma extStaticPotentialDet {k:ℝ} (hk:k≠0) (l u:ℂ) (c b:ℝ):
    (c:ℂ)^2-extStaticMixA k u b*extStaticMixB k l b=labDen l u c b:=by
  have k0:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  have i0:I*(k:ℂ)≠0:=mul_ne_zero I_ne_zero k0
  unfold extStaticMixA extStaticMixB labDen
  push_cast
  field_simp [k0,i0]
  ring_nf
  rw [I_sq]
  ring

theorem ext_static_potential_source_inverse {k:ℝ} (hk:k≠0) {l u v z:ℂ} {c b:ℝ}
    (d:labDen l u c b≠0) (h g atLab ay:ℂ):
    let x:=extStaticOrigAt k l u v z c b h g atLab ay
    let y:=extStaticOrigAy k l u v z c b h g atLab ay
    (c:ℂ)*x+(b:ℂ)*(u*y+z*g)/(I*(k:ℂ))=atLab∧
    (c:ℂ)*y+(b:ℂ)*(k^2:ℝ)*l/(I*(k:ℂ))*x=ay+(b:ℂ)*v/(I*(k:ℂ))*h:=by
  let A:=extStaticMixA k u b
  let B:=extStaticMixB k l b
  let X:=extStaticAtShift k z b g atLab
  let Y:=extStaticAyShift k v b h ay
  let x:=extStaticOrigAt k l u v z c b h g atLab ay
  let y:=extStaticOrigAy k l u v z c b h g atLab ay
  have E:(c:ℂ)^2-A*B=labDen l u c b:=extStaticPotentialDet hk l u c b
  have H:(c:ℂ)*x+A*y=X:=by
    unfold x y extStaticOrigAt extStaticOrigAy
    change (c:ℂ)*(((c:ℂ)*X-A*Y)/labDen l u c b)+A*((-B*X+(c:ℂ)*Y)/labDen l u c b)=X
    field_simp [d]
    linear_combination (norm:=ring) X*E
  have J:(c:ℂ)*y+B*x=Y:=by
    unfold x y extStaticOrigAt extStaticOrigAy
    change (c:ℂ)*((-B*X+(c:ℂ)*Y)/labDen l u c b)+B*(((c:ℂ)*X-A*Y)/labDen l u c b)=Y
    field_simp [d]
    linear_combination (norm:=ring) Y*E
  change (c:ℂ)*x+(b:ℂ)*(u*y+z*g)/(I*(k:ℂ))=atLab∧
    (c:ℂ)*y+(b:ℂ)*(k^2:ℝ)*l/(I*(k:ℂ))*x=ay+(b:ℂ)*v/(I*(k:ℂ))*h
  refine ⟨?_,J⟩
  unfold A X extStaticAtShift extStaticMixA at H
  linear_combination (norm:=ring) H

theorem ext_static_potential_source_unique {k:ℝ} (hk:k≠0) {l u v z:ℂ} {c b:ℝ}
    (d:labDen l u c b≠0) {h g atLab ay x y:ℂ}
    (H:(c:ℂ)*x+(b:ℂ)*(u*y+z*g)/(I*(k:ℂ))=atLab)
    (J:(c:ℂ)*y+(b:ℂ)*(k^2:ℝ)*l/(I*(k:ℂ))*x=ay+(b:ℂ)*v/(I*(k:ℂ))*h):
    x=extStaticOrigAt k l u v z c b h g atLab ay∧y=extStaticOrigAy k l u v z c b h g atLab ay:=by
  let A:=extStaticMixA k u b
  let B:=extStaticMixB k l b
  let X:=extStaticAtShift k z b g atLab
  let Y:=extStaticAyShift k v b h ay
  have E:(c:ℂ)^2-A*B=labDen l u c b:=extStaticPotentialDet hk l u c b
  have X0:(c:ℂ)*x+A*y=X:=by
    unfold A X extStaticMixA extStaticAtShift
    linear_combination (norm:=ring) H
  have Y0:(c:ℂ)*y+B*x=Y:=J
  unfold extStaticOrigAt extStaticOrigAy
  constructor <;>apply (eq_div_iff d).mpr
  · change x*labDen l u c b=(c:ℂ)*X-A*Y
    linear_combination (norm:=ring) (c:ℂ)*X0-A*Y0-x*E
  · change y*labDen l u c b= -B*X+(c:ℂ)*Y
    linear_combination (norm:=ring) (c:ℂ)*Y0-B*X0-y*E

def extStaticHall (k:ℝ) (l u:ℂ) (c b:ℝ):ℂ:=
  (I*(k:ℂ))*labHall l u c b
def extStaticLabDensity (k:ℝ) (l u v z:ℂ) (c b:ℝ) (h g atLab ay:ℂ):ℂ:=
  -(k^2:ℝ)*l/labDen l u c b*atLab+extStaticHall k l u c b*ay+
    (c:ℂ)*v/labDen l u c b*h+(k^2:ℝ)*(b:ℂ)*l*z/((I*(k:ℂ))*labDen l u c b)*g
def extStaticLabCurrent (k:ℝ) (l u v z:ℂ) (c b:ℝ) (h g atLab ay:ℂ):ℂ:=
  u/labDen l u c b*ay-extStaticHall k l u c b*atLab+
    (b:ℂ)*u*v/((I*(k:ℂ))*labDen l u c b)*h+(c:ℂ)*z/labDen l u c b*g
def extStaticLabEnergy (k:ℝ) (l u v z w t:ℂ) (c b:ℝ) (h g atLab ay:ℂ):ℂ:=
  (c:ℂ)*w/labDen l u c b*atLab-(b:ℂ)*u*w/((I*(k:ℂ))*labDen l u c b)*ay+
    (t+(b:ℂ)^2*u*v*w/((k^2:ℝ)*labDen l u c b))*h-
      (c:ℂ)*(b:ℂ)*w*z/((I*(k:ℂ))*labDen l u c b)*g
def extStaticLabShear (k:ℝ) (l u v z m n:ℂ) (c b:ℝ) (h g atLab ay:ℂ):ℂ:=
  -(b:ℂ)*(k^2:ℝ)*l*n/((I*(k:ℂ))*labDen l u c b)*atLab+
    (c:ℂ)*n/labDen l u c b*ay+(c:ℂ)*(b:ℂ)*n*v/((I*(k:ℂ))*labDen l u c b)*h+
      (m-(b:ℂ)^2*l*n*z/labDen l u c b)*g

theorem ext_static_dual_normal_readout {k:ℝ} (hk:k≠0) {l u v z w t m n:ℂ} {c b:ℝ}
    (d:labDen l u c b≠0) (angle:c^2+b^2=1) (h g atLab ay:ℂ):
    let x:=extStaticOrigAt k l u v z c b h g atLab ay
    let y:=extStaticOrigAy k l u v z c b h g atLab ay
    (c:ℂ)*(-(k^2:ℝ)*l*x+v*h)+(b:ℂ)*I*(k:ℂ)*y=extStaticLabDensity k l u v z c b h g atLab ay∧
    (c:ℂ)*(u*y+z*g)-(b:ℂ)*I*(k:ℂ)*x=extStaticLabCurrent k l u v z c b h g atLab ay∧
    w*x+t*h=extStaticLabEnergy k l u v z w t c b h g atLab ay∧
    m*g+n*y=extStaticLabShear k l u v z m n c b h g atLab ay:=by
  let q:=I*(k:ℂ)
  have q0:q≠0:=mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hk)
  have K:((k^2:ℝ):ℂ)= -q^2:=by
    unfold q
    push_cast
    rw [mul_pow,I_sq]
    ring
  let x:=extStaticOrigAt k l u v z c b h g atLab ay
  let y:=extStaticOrigAy k l u v z c b h g atLab ay
  obtain ⟨A,B⟩:=ext_static_potential_source_inverse hk d h g atLab ay
  have A':(c:ℂ)*x+(b:ℂ)*(u*y+z*g)/q=atLab:=A
  have B':(c:ℂ)*y+(b:ℂ)*(k^2:ℝ)*l/q*x=ay+(b:ℂ)*v/q*h:=B
  have a:(c:ℂ)*(q*x)+(b:ℂ)*(u*y+z*g)=q*atLab:=by
    calc
      _ = q*((c:ℂ)*x+(b:ℂ)*(u*y+z*g)/q) :=by field_simp [q0]
      _ = _ :=by rw [A']
  have b':(c:ℂ)*y-(b:ℂ)*(l*(q*x)+(v/q)*h)=ay:=by
    calc
      _ = ((c:ℂ)*y+(b:ℂ)*(k^2:ℝ)*l/q*x)-(b:ℂ)*v/q*h :=by rw [K];field_simp [q0] <;>ring
      _ = _ :=by rw [B'];ring
  obtain ⟨XX,YY⟩:=dual_metric_lab_unique d h g (q*atLab) ay (q*x) y a b'
  obtain ⟨_,_,Jx,Jy,E,S⟩:=dual_metric_lab_source_graph (V:=v/q) (Z:=z) (W:=w/q)
    (T:=t) (M:=m) (N:=n) angle d h g (q*atLab) ay
  rw [←XX,←YY] at Jx Jy
  rw [←XX] at E
  rw [←YY] at S
  change (c:ℂ)*(-(k^2:ℝ)*l*x+v*h)+(b:ℂ)*I*(k:ℂ)*y=extStaticLabDensity k l u v z c b h g atLab ay∧
    (c:ℂ)*(u*y+z*g)-(b:ℂ)*I*(k:ℂ)*x=extStaticLabCurrent k l u v z c b h g atLab ay∧
    w*x+t*h=extStaticLabEnergy k l u v z w t c b h g atLab ay∧
    m*g+n*y=extStaticLabShear k l u v z m n c b h g atLab ay
  rw [show (b:ℂ)*I*(k:ℂ)*y=(b:ℂ)*q*y by unfold q;ring,
    show (b:ℂ)*I*(k:ℂ)*x=(b:ℂ)*q*x by unfold q;ring]
  have qK:q^2≠0:=pow_ne_zero 2 q0
  have kK:((k^2:ℝ):ℂ)≠0:=by rw[K];exact neg_ne_zero.mpr qK
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ = q*((c:ℂ)*(l*(q*x)+(v/q)*h)+(b:ℂ)*y):=by rw [K];field_simp [q0] <;>ring
      _ = _ :=by
        rw [Jx]
        unfold extStaticLabDensity extStaticHall
        change _= -(k^2:ℝ)*l/labDen l u c b*atLab+q*labHall l u c b*ay+
          (c:ℂ)*v/labDen l u c b*h+(k^2:ℝ)*(b:ℂ)*l*z/(q*labDen l u c b)*g
        rw [K]
        field_simp [q0,d] <;>ring
  · calc
      _ = (c:ℂ)*(u*y+z*g)-(b:ℂ)*(q*x):=by ring
      _ = _ :=by
        rw [Jy]
        unfold extStaticLabCurrent extStaticHall
        change _=u/labDen l u c b*ay-q*labHall l u c b*atLab+
          (b:ℂ)*u*v/(q*labDen l u c b)*h+(c:ℂ)*z/labDen l u c b*g
        ring
  · calc
      _ = (w/q)*(q*x)+t*h:=by field_simp [q0]
      _ = _ :=by
        rw [E]
        unfold extStaticLabEnergy
        change _=(c:ℂ)*w/labDen l u c b*atLab-(b:ℂ)*u*w/(q*labDen l u c b)*ay+
          (t+(b:ℂ)^2*u*v*w/((k^2:ℝ)*labDen l u c b))*h-
          (c:ℂ)*(b:ℂ)*w*z/(q*labDen l u c b)*g
        rw [K]
        field_simp [q0,d] <;>ring
  · rw [S]
    unfold extStaticLabShear
    change _= -(b:ℂ)*(k^2:ℝ)*l*n/(q*labDen l u c b)*atLab+
      (c:ℂ)*n/labDen l u c b*ay+(c:ℂ)*(b:ℂ)*n*v/(q*labDen l u c b)*h+
      (m-(b:ℂ)^2*l*n*z/labDen l u c b)*g
    rw [K]
    field_simp [q0,d] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
