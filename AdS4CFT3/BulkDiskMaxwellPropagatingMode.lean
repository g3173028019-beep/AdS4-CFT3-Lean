import AdS4CFT3.BulkDiskMaxwellFourierMode

/-!
# Propagating normalizable transverse Maxwell modes in Lorentzian AdS₄

For p²=ω²−k²≥0 the radial transfer is sin(pz)/p, not the static
sinh transfer. A_y=a cos(ωt−kx+θ) sin(pz)/p has no Dirichlet source.
All electric, magnetic and radial components are kept. The p=0
null wave is defined by its finite radial limit. The plane mode is
not a globally finite-norm wavepacket.
-/
noncomputable section
open Real Set Filter
open scoped BigOperators
namespace AdS4CFT3.BulkDiskModular.Maxwell.Propagating

def radial (p z : ℝ) := if p=0 then z else sin (p*z)/p
def phase (ω k θ t x : ℝ) := ω*t-k*x+θ
def potential (a ω k p θ : ℝ) (X : Vec) := a*(cos (phase ω k θ (X 0) (X 1))*radial p (X 3))
def dt (a ω k p θ : ℝ) (X : Vec) := -a*ω*sin (phase ω k θ (X 0) (X 1))*radial p (X 3)
def dx (a ω k p θ : ℝ) (X : Vec) := a*k*sin (phase ω k θ (X 0) (X 1))*radial p (X 3)
def dz (a ω k p θ : ℝ) (X : Vec) := a*cos (phase ω k θ (X 0) (X 1))*cos (p*(X 3))
def gradient (a ω k p θ : ℝ) (X U : Vec) :=
  dt a ω k p θ X*U 0+dx a ω k p θ X*U 1+dz a ω k p θ X*U 3
def field (a ω k p θ : ℝ) (X U V : Vec) :=
  gradient a ω k p θ X U*(V 2)-gradient a ω k p θ X V*(U 2)
def strength (a ω k p θ : ℝ) (X : Vec) (i j : Fin 4) := field a ω k p θ X (frame i) (frame j)

theorem radial_identity (p z : ℝ) : p*radial p z=sin (p*z) := by
  by_cases P:p=0
  · simp [P]
  · unfold radial; rw [if_neg P]; field_simp [P]

theorem radial_d (p z : ℝ) : HasDerivAt (radial p) (cos (p*z)) z := by
  by_cases P:p=0
  · subst p; unfold radial; simp only [if_pos rfl,zero_mul,cos_zero]; exact hasDerivAt_id' z
  · unfold radial; simp only [if_neg P]; apply (((hasDerivAt_id' z).const_mul p).sin.div_const p).congr_deriv
    field_simp [P]

theorem radial_second (p z : ℝ) : HasDerivAt (fun w=>cos (p*w)) (-p^2*radial p z) z := by
  apply ((hasDerivAt_id' z).const_mul p).cos.congr_deriv
  rw [show -p^2*radial p z= -p*(p*radial p z) by ring,radial_identity]; ring

theorem potential_d (a ω k p θ : ℝ) (X U : Vec) :
    HasDerivAt (fun s=>potential a ω k p θ (line X U s)) (gradient a ω k p θ X U) 0 := by
  have I:=affine_jet X U
  have T:=(((I 0).const_mul ω).fun_sub ((I 1).const_mul k)).add_const θ
  have H:=(radial_d p (X 3)).comp_of_eq 0 (I 3) (by simp [line])
  unfold potential phase; apply ((T.cos.fun_mul H).const_mul a).congr_deriv
  simp [line,phase,gradient,dt,dx,dz]; ring

theorem boundary_source (a ω k p θ t x y : ℝ) : potential a ω k p θ (v4 t x y 0)=0 := by simp [potential,radial,v4]

theorem boundary_current (a ω k p θ t x y : ℝ) :
    strength a ω k p θ (v4 t x y 0) 3 2=a*cos (phase ω k θ t x) := by
  simp [strength,field,gradient,dt,dx,dz,frame,v4]

theorem maxwell_equation {ω k p : ℝ} (disp : p^2=ω^2-k^2) (a θ t x y z : ℝ) :
    -(deriv (fun t=>dt a ω k p θ (v4 t x y z)) t)+
      deriv (fun x=>dx a ω k p θ (v4 t x y z)) x+
      deriv (fun z=>dz a ω k p θ (v4 t x y z)) z=0 := by
  have T:=(((hasDerivAt_id' t).const_mul ω).sub_const (k*x)).add_const θ
  have X:=(((hasDerivAt_id' x).const_mul k).const_sub (ω*t)).add_const θ
  have D₀:=(T.sin.const_mul (-a*ω)).mul_const (radial p z)
  have D₁:=(X.sin.const_mul (a*k)).mul_const (radial p z)
  have D₂:=(radial_second p z).const_mul (a*cos (phase ω k θ t x))
  change -(deriv (fun t=> -a*ω*sin (ω*t-k*x+θ)*radial p z) t)+
    deriv (fun x=>a*k*sin (ω*t-k*x+θ)*radial p z) x+
    deriv (fun z=>a*cos (phase ω k θ t x)*cos (p*z)) z=0
  rw [D₀.deriv,D₁.deriv,D₂.deriv]; unfold phase; rw [show -p^2= -(ω^2-k^2) by rw [disp]]; ring

def localSq (a ω k p θ : ℝ) (X : Vec) := (dt a ω k p θ X)^2+(dx a ω k p θ X)^2+(dz a ω k p θ X)^2

theorem pair_sum {ω k p : ℝ} (disp : p^2=ω^2-k^2) (a θ : ℝ) (X : Vec) :
    localSq a ω k p θ X+localSq a ω k p (θ+π/2) X=
      a^2*(1+2*k^2*(radial p (X 3))^2) := by
  unfold localSq dt dx dz
  rw [show phase ω k (θ+π/2) (X 0) (X 1)=phase ω k θ (X 0) (X 1)+π/2 by unfold phase; ring,
    sin_add_pi_div_two,cos_add_pi_div_two]
  let h:=radial p (X 3)
  have S:=sin_sq_add_cos_sq (phase ω k θ (X 0) (X 1))
  have Z:=sin_sq_add_cos_sq (p*(X 3)); rw [←radial_identity p (X 3)] at Z
  have D : ω^2=k^2+p^2 := by linarith only [disp]
  linear_combination (norm:=ring_nf)
    a^2*((ω^2+k^2)*(radial p (X 3))^2+cos (p*(X 3))^2)*S+a^2*Z+
    a^2*(radial p (X 3))^2*D

#print axioms maxwell_equation
#print axioms pair_sum
end AdS4CFT3.BulkDiskModular.Maxwell.Propagating
