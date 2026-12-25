import AdS4CFT3.HydroElectricRNFiniteKDyonicStaticLabResponse
/-!
# Frequency-regular all-angle laboratory source graph

Use temporal gauge potential a_t and transverse a_y as the two
gauge-invariant source coordinates at k≠0 (longitudinal a_x
fixed zero). For nonzero s, E_x=ik a_t and E_y=−s a_y.
The dynamic longitudinal/transverse admittances contain
−s and 1/(−s), but their product equals D_E G_AA exactly.
The potential-coordinate source graph is regular at s=0;
its coefficients are the same actual density and transverse
current responses used in the true static graph.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

lemma EJL_temporal_potential {a μ k:ℝ} (ha:0<a) (rep:μ^2=a) (t:ℂ):
    (a:ℂ)*((k/μ:ℝ):ℂ)*(((k/μ:ℝ):ℂ)*t)=(k^2:ℝ)*t:=by
  have m:μ≠0:=by intro z;rw [z,zero_pow (by norm_num:2≠0)] at rep;linarith
  have n:(μ:ℂ)≠0:=ofReal_ne_zero.mpr m
  have E:(μ:ℂ)^2=(a:ℂ):=by exact_mod_cast rep
  push_cast
  field_simp [n]
  linear_combination (norm:=ring) -(k:ℂ)^2*t*E

def potentialL {a k:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (hk:k≠0)
    (H:0≤s.re) (μ:ℝ):ℂ:=
  (densityResponse ha.le hot (sq_pos_of_ne_zero hk) H μ).densityElectric
def potentialU {a k:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (hk:k≠0)
    (H:0≤s.re):ℂ:=
  AA a (k^2) (plusResponse (K:=k^2) ha.le hot H) (minusResponse (K:=k^2) ha.le hot H)
def potentialV {a k:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (hk:k≠0)
    (H:0≤s.re) (μ:ℝ):ℂ:=
  -(densityResponse ha.le hot (sq_pos_of_ne_zero hk) H μ).densityMetric+(μ/(2*k^2):ℝ)
def potentialW {a k:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (hk:k≠0)
    (H:0≤s.re) (μ:ℝ):ℂ:=
  (k^2:ℝ)*(densityResponse ha.le hot (sq_pos_of_ne_zero hk) H μ).energyElectric
def potentialT {a k:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (hk:k≠0)
    (H:0≤s.re) (μ:ℝ):ℂ:=
  (densityResponse ha.le hot (sq_pos_of_ne_zero hk) H μ).energyMetric

theorem exact_conversion {a k μ:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (hk:k≠0) (H:0≤s.re):
    causalL ha hot (sq_pos_of_ne_zero hk) H μ= -s*potentialL ha hot hk H μ ∧
    causalU ha hot (sq_pos_of_ne_zero hk) H=potentialU ha hot hk H/(-s) ∧
    causalV ha hot hk H μ=I*s/(k:ℂ)*potentialV ha hot hk H μ ∧
    causalW ha hot hk H μ*(I*(k:ℂ))=potentialW ha hot hk H μ ∧
    causalT ha hot hk H μ=potentialT ha hot hk H μ:=by
  refine ⟨rfl,rfl,?_,?_,rfl⟩
  · unfold causalV potentialV
    push_cast
    field_simp [ofReal_ne_zero.mpr hk] <;>ring
  · unfold causalW potentialW
    push_cast
    ring_nf;rw [I_sq];ring

theorem exact_den_cancellation {a k μ C S:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (hk:k≠0)
    (H:0≤s.re) (sn:s≠0):
    den (causalL ha hot (sq_pos_of_ne_zero hk) H μ)
      (causalU ha hot (sq_pos_of_ne_zero hk) H) C S=
    den (potentialL ha hot hk H μ) (potentialU ha hot hk H) C S:=by
  obtain ⟨L,U,_,_,_⟩:=exact_conversion (μ:=μ) ha hot hk H
  rw [L,U]
  unfold den
  field_simp [sn] <;>ring

theorem potential_den_ne {a k μ C S:ℝ} {s:ℂ}
    (ha:0<a) (hot:a<3) (hk:k≠0) (H:0≤s.re) (angle:C^2+S^2=1):
    den (potentialL ha hot hk H μ) (potentialU ha hot hk H) C S≠0:=by
  by_cases sn:s=0
  · subst s
    exact static_den_ne ha hot hk μ angle
  · rw [←exact_den_cancellation ha hot hk H sn]
    exact all_closed_nonzero_admittances ha hot hk H sn angle

/-- Exact algebraic source-chart equivalence. The abstract
readout coefficients prevent any assumption about the solution
used to generate the true response. -/
theorem potential_graph_algebra {k:ℝ} {s:ℂ} (hk:k≠0) (sn:s≠0)
    (l u v w t:ℂ) (C S:ℝ) (tLab yLab h x y J₀ Jy E:ℂ):
    StaticGraph k l u v w t C S tLab yLab h x y J₀ Jy E ↔
    RotatedGraph (-s*l) (u/(-s)) (I*s/(k:ℂ)*v) (w/(I*k)) t
      C S (I*(k:ℂ)*tLab) (-s*yLab) h (I*(k:ℂ)*x) (-s*y)
      (I*s/(k:ℂ)*J₀) Jy E:=by
  let q:ℂ:=I*(k:ℂ)
  let β:ℂ:=I*s/(k:ℂ)
  have k0:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  have q0:q≠0:=mul_ne_zero I_ne_zero k0
  have b0:β≠0:=div_ne_zero (mul_ne_zero I_ne_zero sn) k0
  have qs:q^2= -(k^2:ℝ):=by unfold q;push_cast;rw [mul_pow,I_sq];ring
  have bb:β*q= -s:=by unfold β q;field_simp [k0];ring_nf;rw [I_sq]
  have bK:β*(k^2:ℝ)=s*q:=by unfold β q;push_cast;field_simp [k0]
  have jy:(u/(-s))*(-s*y)=u*y:=by field_simp [sn]
  have Xrel:(C:ℂ)*(q*x)+(S:ℂ)*(u/(-s))*(-s*y)=q*((C:ℂ)*x+(S:ℂ)*u/q*y):=by
    rw [mul_assoc (S:ℂ),jy];field_simp [q0] <;>ring
  have Yrel:(C:ℂ)*(-s*y)-(S:ℂ)*(-s*l*(q*x)+β*v*h)=
      -s*((C:ℂ)*y+(S:ℂ)*(k^2:ℝ)*l/q*x-(S:ℂ)*v/q*h):=by
    field_simp [q0]
    linear_combination (norm:=ring) (S:ℂ)*s*l*x*qs-(S:ℂ)*v*h*bb
  have Jrel:(C:ℂ)*(-s*l*(q*x)+β*v*h)+(S:ℂ)*(-s*y)=
      β*((C:ℂ)*(-(k^2:ℝ)*l*x+v*h)+(S:ℂ)*q*y):=by
    linear_combination (norm:=ring) (C:ℂ)*l*x*bK-(S:ℂ)*y*bb
  have Wrel:(w/q)*(q*x)+t*h=w*x+t*h:=by field_simp [q0]
  constructor
  · intro A
    refine ⟨?_,?_,?_,?_,?_⟩
    · change (C:ℂ)*(q*x)+(S:ℂ)*(u/(-s))*(-s*y)=q*tLab
      rw [Xrel,A.sourceT]
    · change (C:ℂ)*(-s*y)-(S:ℂ)*(-s*l*(q*x)+β*v*h)= -s*yLab
      rw [Yrel,A.sourceY];ring
    · change β*J₀=(C:ℂ)*(-s*l*(q*x)+β*v*h)+(S:ℂ)*(-s*y)
      rw [Jrel,A.density];unfold q;ring
    · rw [A.transverse]
      rw [mul_assoc (C:ℂ) (u/(-s)) (-s*y),jy]
      ring
    · rw [A.energy]
      exact Wrel.symm
  · intro A
    refine ⟨?_,?_,?_,?_,?_⟩
    · have e:=A.sourceX
      change (C:ℂ)*(q*x)+(S:ℂ)*(u/(-s))*(-s*y)=q*tLab at e
      rw [Xrel] at e
      exact mul_left_cancel₀ q0 e
    · have e:=A.sourceY
      change (C:ℂ)*(-s*y)-(S:ℂ)*(-s*l*(q*x)+β*v*h)= -s*yLab at e
      rw [Yrel] at e
      have j:=mul_left_cancel₀ (neg_ne_zero.mpr sn) e
      change (C:ℂ)*y+(S:ℂ)*(k^2:ℝ)*l/q*x=yLab+(S:ℂ)*v/q*h
      linear_combination (norm:=ring) j
    · have e:=A.currentX
      change β*J₀=(C:ℂ)*(-s*l*(q*x)+β*v*h)+(S:ℂ)*(-s*y) at e
      rw [Jrel] at e
      have e':=mul_left_cancel₀ b0 e
      simpa [q,mul_assoc] using e'
    · have e:=A.currentY
      change Jy=(C:ℂ)*(u/(-s))*(-s*y)-(S:ℂ)*(q*x) at e
      rw [mul_assoc (C:ℂ) (u/(-s)) (-s*y),jy] at e
      simpa [q,mul_assoc] using e
    · have e:=A.energy
      change E=(w/q)*(q*x)+t*h at e
      rw [Wrel] at e
      exact e

theorem graph_equivalence {a k μ C S:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (hk:k≠0)
    (H:0≤s.re) (sn:s≠0) {tLab yLab h x y J₀ Jy E:ℂ}:
    StaticGraph k (potentialL ha hot hk H μ) (potentialU ha hot hk H)
      (potentialV ha hot hk H μ) (potentialW ha hot hk H μ) (potentialT ha hot hk H μ)
      C S tLab yLab h x y J₀ Jy E ↔
    RotatedGraph (causalL ha hot (sq_pos_of_ne_zero hk) H μ)
      (causalU ha hot (sq_pos_of_ne_zero hk) H) (causalV ha hot hk H μ)
      (causalW ha hot hk H μ) (causalT ha hot hk H μ)
      C S (I*(k:ℂ)*tLab) (-s*yLab) h (I*(k:ℂ)*x) (-s*y)
      (I*s/(k:ℂ)*J₀) Jy E:=by
  obtain ⟨L,U,V,W,T⟩:=exact_conversion (μ:=μ) ha hot hk H
  have q0:I*(k:ℂ)≠0:=mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hk)
  have W':causalW ha hot hk H μ=potentialW ha hot hk H μ/(I*k):=(eq_div_iff q0).mpr W
  rw [L,U,V,W',T]
  exact potential_graph_algebra hk sn _ _ _ _ _ C S tLab yLab h x y J₀ Jy E

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
