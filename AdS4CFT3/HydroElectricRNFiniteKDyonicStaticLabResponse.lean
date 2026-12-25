import AdS4CFT3.HydroElectricRNFiniteKDyonicStaticPotentialGraph
/-!
# Exact static all-angle laboratory density, transverse current and energy

The true static source chart tracks a_t and a_y independently, with
the physical density Ward contact. Solving its nondegenerate
Hodge-rotated graph gives the static density susceptibility,
transverse magnetic response, mixed Hall-like derivative, and
fixed-electromagnetic-source metric energy correction. These are
static potential derivatives, not the s→0 conductivity expression.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab

def staticHall (k:ℝ) (l u:ℂ) (C S:ℝ):ℂ:=
  (C:ℂ)*(S:ℂ)*I*k*(1-l*u)/den l u C S
def staticLabDensity (k:ℝ) (l u v:ℂ) (C S:ℝ) (atLab ayLab h:ℂ):ℂ:=
  -(k^2:ℝ)*l/den l u C S*atLab+staticHall k l u C S*ayLab+(C:ℂ)*v/den l u C S*h
def staticLabCurrent (k:ℝ) (l u v:ℂ) (C S:ℝ) (atLab ayLab h:ℂ):ℂ:=
  u/den l u C S*ayLab-staticHall k l u C S*atLab+(S:ℂ)*u*v/((I*k)*den l u C S)*h
def staticLabEnergy (k:ℝ) (l u v w t:ℂ) (C S:ℝ) (atLab ayLab h:ℂ):ℂ:=
  (C:ℂ)*w/den l u C S*atLab-(S:ℂ)*u*w/((I*k)*den l u C S)*ayLab+
    (t+(S:ℂ)^2*u*v*w/((k^2:ℝ)*den l u C S))*h

theorem actual_static_graph {k:ℝ} (hk:k≠0) {l u v w t:ℂ} {C S:ℝ}
    (d:den l u C S≠0) (angle:C^2+S^2=1) (atLab ayLab h:ℂ):
    StaticGraph k l u v w t C S atLab ayLab h (staticX k l u v C S atLab ayLab h)
      (staticY k l u v C S atLab ayLab h)
      (staticLabDensity k l u v C S atLab ayLab h)
      (staticLabCurrent k l u v C S atLab ayLab h)
      (staticLabEnergy k l u v w t C S atLab ayLab h):=by
  obtain ⟨X,Y⟩:=static_inverse_source hk d atLab ayLab h
  have n:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  have q:(I*(k:ℂ))≠0:=mul_ne_zero I_ne_zero n
  have ang:(C:ℂ)^2+(S:ℂ)^2=1:=by exact_mod_cast angle
  refine ⟨X,Y,?_,?_,?_⟩
  · unfold staticLabDensity staticX staticY staticHall
    push_cast;field_simp [q,n,d]
    try unfold den
    ring_nf
    rw [I_sq,show I^3= -I by rw [pow_succ,I_sq];ring]
    linear_combination (norm:=ring) (-(k:ℂ)^2*l*atLab+(C:ℂ)*v*h)*ang
  · unfold staticLabCurrent staticX staticY staticHall
    push_cast;field_simp [q,n,d]
    try unfold den
    ring_nf
    rw [I_sq]
    linear_combination (norm:=ring) -(u*ayLab*I*(k:ℂ)+(S:ℂ)*u*v*h)*ang
  · unfold staticLabEnergy staticX
    push_cast;field_simp [q,n,d]
    ring_nf
    rw [I_sq];ring

theorem unique_static_graph {k:ℝ} (hk:k≠0) {l u v w t:ℂ} {C S:ℝ}
    (d:den l u C S≠0) (angle:C^2+S^2=1) (atLab ayLab h x y J₀ Jy E:ℂ):
    StaticGraph k l u v w t C S atLab ayLab h x y J₀ Jy E ↔
      x=staticX k l u v C S atLab ayLab h ∧ y=staticY k l u v C S atLab ayLab h ∧
      J₀=staticLabDensity k l u v C S atLab ayLab h ∧
      Jy=staticLabCurrent k l u v C S atLab ayLab h ∧
      E=staticLabEnergy k l u v w t C S atLab ayLab h:=by
  have A:=actual_static_graph (v:=v) (w:=w) (t:=t) hk d angle atLab ayLab h
  constructor
  · intro B
    obtain ⟨X,Y⟩:=static_unique_source hk d B.sourceT B.sourceY
    refine ⟨X,Y,?_,?_,?_⟩
    · rw [B.density,X,Y,←A.density]
    · rw [B.transverse,X,Y,←A.transverse]
    · rw [B.energy,X,←A.energy]
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩;exact A

theorem static_all_angle_lab {a k μ C S:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0)
    (angle:C^2+S^2=1) (atLab ayLab h:ℂ):
    let l:=staticL ha hot hk μ
    let u:=staticU ha hot hk
    let v:=staticV ha hot hk μ
    let w:=staticW ha hot hk μ
    let t:=staticT ha hot hk μ
    ∃x y J₀ Jy E:ℂ,StaticGraph k l u v w t C S atLab ayLab h x y J₀ Jy E ∧
      ∀x' y' J₀' Jy' E':ℂ,StaticGraph k l u v w t C S atLab ayLab h x' y' J₀' Jy' E'→
        x'=x ∧ y'=y ∧ J₀'=J₀ ∧ Jy'=Jy ∧ E'=E:=by
  dsimp only
  let l:=staticL ha hot hk μ
  let u:=staticU ha hot hk
  let v:=staticV ha hot hk μ
  let w:=staticW ha hot hk μ
  let t:=staticT ha hot hk μ
  have d:den l u C S≠0:=static_den_ne ha hot hk μ angle
  refine ⟨_,_,_,_,_,actual_static_graph (v:=v) (w:=w) (t:=t) hk d angle atLab ayLab h,?_⟩
  intro x y J₀ Jy E B
  exact (unique_static_graph hk d angle atLab ayLab h x y J₀ Jy E).mp B

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
