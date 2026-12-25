import AdS4CFT3.HydroElectricRNFiniteKDyonicLabPhysicalAdmittances
/-!
# All-angle finite-k laboratory electromagnetic source inversion

The established orientation of the Hodge-induced boundary
source rotation is J' = C J+S B, B' = C B−S J, with
B=(E_y,−E_x). Supply the actual pure-electric longitudinal
and transverse admittances and the actual metric Ward row
rather than a reference-charge or hydrodynamic ansatz.
At every nonzero real ω,k and every physical charge angle
the determinant is nonzero by true spectral passivity.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab

def den (l u:ℂ) (C S:ℝ):ℂ:=(C:ℂ)^2+(S:ℂ)^2*l*u

theorem passive_den {l u:ℂ} (lp:0<l.re) (up:0<u.re) {C S:ℝ} (angle:C^2+S^2=1):
    den l u C S≠0:=by
  have l0:l≠0:=fun h=>by rw [h] at lp;exact (not_lt_of_ge le_rfl) lp
  by_cases s0:S=0
  · have c0:C≠0:=by intro e;rw [e,s0] at angle;norm_num at angle
    simpa [den,s0] using (pow_ne_zero 2 (ofReal_ne_zero.mpr c0):((C:ℂ)^2)≠0)
  · intro h
    have s:(S:ℂ)≠0:=ofReal_ne_zero.mpr s0
    have E:u= -((C^2/S^2:ℝ):ℂ)*l⁻¹:=by
      unfold den at h
      push_cast
      field_simp [s,l0] at h ⊢
      linear_combination (norm:=ring) h
    have v:=congrArg Complex.re E
    simp only [Complex.neg_re,Complex.neg_im,neg_zero,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,Complex.inv_re] at v
    have k:0≤C^2/S^2:=by positivity
    have r:0≤l.re/Complex.normSq l:=div_nonneg lp.le (Complex.normSq_nonneg l)
    nlinarith only [v,up,mul_nonneg k r]

def actualDen {a k:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (μ ω C S:ℝ):ℂ:=
  den (L ha hot hk μ ω) (U ha hot hk ω) C S

theorem actual_den_ne {a k μ ω C S:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0) (ω0:ω≠0)
    (angle:C^2+S^2=1):
    actualDen ha hot hk μ ω C S≠0:=
  passive_den (longitudinal_passive ha hot hk ω0 μ) (transverse_passive ha hot hk ω0) angle

/-- Explicit laboratory source/response graph obtained from the
componentwise Maxwell Hodge law. Ex,Ey denote *rotated* applied
electric fields; x,y are the pure-electric representative sources. -/
structure RotatedGraph (l u v w t:ℂ) (C S:ℝ) (Ex Ey h x y Jx Jy E:ℂ):Prop where
  sourceX : (C:ℂ)*x+(S:ℂ)*u*y=Ex
  sourceY : (C:ℂ)*y-(S:ℂ)*(l*x+v*h)=Ey
  currentX : Jx=(C:ℂ)*(l*x+v*h)+(S:ℂ)*y
  currentY : Jy=(C:ℂ)*u*y-(S:ℂ)*x
  energy : E=w*x+t*h

def origX (l u v:ℂ) (C S:ℝ) (Ex Ey h:ℂ):ℂ:=
  ((C:ℂ)*Ex-(S:ℂ)*u*(Ey+(S:ℂ)*v*h))/den l u C S
def origY (l u v:ℂ) (C S:ℝ) (Ex Ey h:ℂ):ℂ:=
  ((S:ℂ)*l*Ex+(C:ℂ)*(Ey+(S:ℂ)*v*h))/den l u C S
def Hall (l u:ℂ) (C S:ℝ):ℂ:=(C:ℂ)*(S:ℂ)*(1-l*u)/den l u C S
def labJx (l u v:ℂ) (C S:ℝ) (Ex Ey h:ℂ):ℂ:=
  l/den l u C S*Ex+Hall l u C S*Ey+(C:ℂ)*v/den l u C S*h
def labJy (l u v:ℂ) (C S:ℝ) (Ex Ey h:ℂ):ℂ:=
  u/den l u C S*Ey-Hall l u C S*Ex+(S:ℂ)*u*v/den l u C S*h
def labEnergy (l u v w t:ℂ) (C S:ℝ) (Ex Ey h:ℂ):ℂ:=
  (C:ℂ)*w/den l u C S*Ex-(S:ℂ)*u*w/den l u C S*Ey+
    (t-(S:ℂ)^2*w*u*v/den l u C S)*h

theorem inverse_source {l u v:ℂ} {C S:ℝ} (d:den l u C S≠0) (Ex Ey h:ℂ):
    (C:ℂ)*origX l u v C S Ex Ey h+(S:ℂ)*u*origY l u v C S Ex Ey h=Ex ∧
    (C:ℂ)*origY l u v C S Ex Ey h-(S:ℂ)*(l*origX l u v C S Ex Ey h+v*h)=Ey:=by
  unfold origX origY
  constructor <;>field_simp [d] <;>unfold den <;>ring

theorem unique_source {l u v:ℂ} {C S:ℝ} (d:den l u C S≠0)
    {Ex Ey h x y:ℂ} (X:(C:ℂ)*x+(S:ℂ)*u*y=Ex)
    (Y:(C:ℂ)*y-(S:ℂ)*(l*x+v*h)=Ey):
    x=origX l u v C S Ex Ey h ∧ y=origY l u v C S Ex Ey h:=by
  unfold origX origY
  constructor
  · apply (eq_div_iff d).mpr
    unfold den
    linear_combination (norm:=ring) (C:ℂ)*X-(S:ℂ)*u*Y
  · apply (eq_div_iff d).mpr
    unfold den
    linear_combination (norm:=ring) (S:ℂ)*l*X+(C:ℂ)*Y

theorem actual_graph {l u v w t:ℂ} {C S:ℝ} (d:den l u C S≠0)
    (angle:C^2+S^2=1) (Ex Ey h:ℂ):
    RotatedGraph l u v w t C S Ex Ey h (origX l u v C S Ex Ey h) (origY l u v C S Ex Ey h)
      (labJx l u v C S Ex Ey h) (labJy l u v C S Ex Ey h) (labEnergy l u v w t C S Ex Ey h):=by
  have unit: (C:ℂ)^2+(S:ℂ)^2=1:=by exact_mod_cast angle
  obtain ⟨X,Y⟩:=inverse_source d Ex Ey h
  refine ⟨X,Y,?_,?_,?_⟩
  · unfold labJx Hall origX origY;field_simp [d];try unfold den
    linear_combination (norm:=ring) -(l*Ex+(C:ℂ)*v*h)*unit
  · unfold labJy Hall origX origY;field_simp [d];try unfold den
    linear_combination (norm:=ring) -(u*Ey+(S:ℂ)*u*v*h)*unit
  · unfold labEnergy origX;field_simp [d] <;>ring

theorem unique_rotated_graph {l u v w t:ℂ} {C S:ℝ} (d:den l u C S≠0)
    (angle:C^2+S^2=1) (Ex Ey h x y Jx Jy E:ℂ):
    RotatedGraph l u v w t C S Ex Ey h x y Jx Jy E ↔
      x=origX l u v C S Ex Ey h ∧ y=origY l u v C S Ex Ey h ∧
      Jx=labJx l u v C S Ex Ey h ∧ Jy=labJy l u v C S Ex Ey h ∧
      E=labEnergy l u v w t C S Ex Ey h:=by
  have A:=actual_graph (v:=v) (w:=w) (t:=t) d angle Ex Ey h
  constructor
  · intro B
    obtain ⟨X,Y⟩:=unique_source d B.sourceX B.sourceY
    refine ⟨X,Y,?_,?_,?_⟩
    · rw [B.currentX,X,Y,←A.currentX]
    · rw [B.currentY,X,Y,←A.currentY]
    · rw [B.energy,X,←A.energy]
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩;exact A

theorem physical_all_angle_graph {a k μ ω C S:ℝ} (ha:0<a) (hot:a<3)
    (hk:k≠0) (ω0:ω≠0) (angle:C^2+S^2=1) (Ex Ey h:ℂ):
    let l:=L ha hot hk μ ω
    let u:=U ha hot hk ω
    let v:=V ha hot hk μ ω
    let w:=W ha hot hk μ ω
    let t:=(readout ha hot hk μ ω).energyMetric
    ∃x y Jx Jy E:ℂ,RotatedGraph l u v w t C S Ex Ey h x y Jx Jy E ∧
      ∀x' y' Jx' Jy' E':ℂ,RotatedGraph l u v w t C S Ex Ey h x' y' Jx' Jy' E'→
        x'=x ∧ y'=y ∧ Jx'=Jx ∧ Jy'=Jy ∧ E'=E:=by
  dsimp only
  let l:=L ha hot hk μ ω
  let u:=U ha hot hk ω
  let v:=V ha hot hk μ ω
  let w:=W ha hot hk μ ω
  let t:=(readout ha hot hk μ ω).energyMetric
  have D:den l u C S≠0:=actual_den_ne ha hot hk ω0 angle
  refine ⟨_,_,_,_,_,actual_graph (v:=v) (w:=w) (t:=t) D angle Ex Ey h,?_⟩
  intro x y Jx Jy E G
  exact (unique_rotated_graph D angle Ex Ey h x y Jx Jy E).mp G

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
