import AdS4CFT3.ThermalHairPolarSpectralMatrix

/-!
# Exact determinant of the coupled polar absorption form

The metric–scalar horizon mixing changes the individual diagonal and
off-diagonal entries, but not the two-channel determinant. Passing to
two linearly independent boundary drives contributes the inverse squared
modulus of their source determinant. This is stronger than entrywise
positivity, and involves the compact curvature factor λ(λ+2).
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Complex
open scoped ComplexConjugate

def portGram (a b : ℝ) (x₁ y₁ x₂ y₂ : ℂ) :=
  (a:ℂ)*x₁*conj x₂+(b:ℂ)*y₁*conj y₂

theorem hermitian_port (a b : ℝ) (x y q p : ℂ) :
    conj (portGram a b x y q p)=portGram a b q p x y := by
  dsimp [portGram];simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_conj];ring

theorem determinant_port (a b : ℝ) (x y q p : ℂ) :
    portGram a b x y x y*portGram a b q p q p-portGram a b x y q p*portGram a b q p x y=
      (a:ℂ)*(b:ℂ)*((Complex.normSq (x*p-y*q):ℝ):ℂ) := by
  rw [←Complex.mul_conj];dsimp [portGram]
  simp only [map_sub,map_mul];ring

def horizonWeight (R d lam : ℝ) := d^2*lam*(lam+2)/(4*R^4)
def horizonDet (t u : Advanced) := t.size*u.matter-t.matter*u.size

theorem horizon_as_port (R d p γ lam : ℝ) (z : ℂ) (t u : Advanced) :
    complexHorizonGram R d p γ lam z t u=
    portGram γ (horizonWeight R d lam) (t.matter+(p:ℂ)*chi R d lam z*t.size) (t.size/gap R d lam z)
      (u.matter+(p:ℂ)*chi R d lam z*u.size) (u.size/gap R d lam z) := by
  dsimp [complexHorizonGram,portGram,horizonWeight,angularWeight];push_cast;ring

theorem area_scalar_wedge (p c g : ℂ) (t u : Advanced) :
    (t.matter+p*c*t.size)*(u.size/g)-(t.size/g)*(u.matter+p*c*u.size)= -(horizonDet t u/g) := by
  dsimp [horizonDet];ring

theorem horizon_gram_determinant (R d p γ lam : ℝ) (z : ℂ) (t u : Advanced) :
    complexHorizonGram R d p γ lam z t t*complexHorizonGram R d p γ lam z u u-
      complexHorizonGram R d p γ lam z t u*complexHorizonGram R d p γ lam z u t=
    ((γ*horizonWeight R d lam*Complex.normSq (horizonDet t u)/Complex.normSq (gap R d lam z):ℝ):ℂ) := by
  simp only [horizon_as_port,determinant_port,area_scalar_wedge,Complex.normSq_neg,Complex.normSq_div]
  push_cast;ring

theorem horizon_gram_det_pos {R d p γ lam : ℝ} (rp : 0<R) (dp : 0<d) (gp : 0<γ) (lp : 0<lam)
    {z : ℂ} (iz : z.re=0) {t u : Advanced} (indep : horizonDet t u≠0) :
    0<(complexHorizonGram R d p γ lam z t t*complexHorizonGram R d p γ lam z u u-
       complexHorizonGram R d p γ lam z t u*complexHorizonGram R d p γ lam z u t).re := by
  rw [horizon_gram_determinant,Complex.ofReal_re]
  have j:=Complex.normSq_pos.mpr (gap_real rp dp lp iz)
  have i:=Complex.normSq_pos.mpr indep
  dsimp [horizonWeight];positivity

theorem unit_source_inverse_area {M N A B : ℂ} {t u : Advanced}
    (m1 : M*t.size+N*t.matter=1) (a1 : A*t.size+B*t.matter=0)
    (m2 : M*u.size+N*u.matter=0) (a2 : A*u.size+B*u.matter=1) :
    (M*B-N*A)*horizonDet t u=1 := by
  calc _=(M*t.size+N*t.matter)*(A*u.size+B*u.matter)-(M*u.size+N*u.matter)*(A*t.size+B*t.matter):=by dsimp [horizonDet];ring
       _=1:=by rw [m1,a2,m2,a1];ring

theorem normalized_horizon_determinant {M N A B : ℂ} {t u : Advanced}
    (m1 : M*t.size+N*t.matter=1) (a1 : A*t.size+B*t.matter=0)
    (m2 : M*u.size+N*u.matter=0) (a2 : A*u.size+B*u.matter=1)
    (R d p γ lam : ℝ) (z : ℂ) :
    complexHorizonGram R d p γ lam z t t*complexHorizonGram R d p γ lam z u u-
      complexHorizonGram R d p γ lam z t u*complexHorizonGram R d p γ lam z u t=
    ((γ*horizonWeight R d lam/(Complex.normSq (M*B-N*A)*Complex.normSq (gap R d lam z)):ℝ):ℂ) := by
  have E:=unit_source_inverse_area m1 a1 m2 a2
  have n:M*B-N*A≠0:=by intro h;rw [h,zero_mul] at E;exact zero_ne_one E
  have d':horizonDet t u=(M*B-N*A)⁻¹:=by
    apply mul_left_cancel₀ n;rw [E,mul_inv_cancel₀ n]
  rw [horizon_gram_determinant,d',Complex.normSq_inv]
  congr 1;ring

def normalizedDissipation (G : BoundaryColumn → ℂ × ℂ) (J : BoundaryColumn → ℂ × ℂ) (z : ℂ) (a b : BoundaryColumn) :=
  -(sesqui (G a) (J b)-conj (sesqui (G b) (J a)))/(2*z)

theorem TracedMode.absorption_entry {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (lp : 0<lam) {z : ℂ} (iz : z.re=0) (nz : z≠0)
    {A B : BoundaryColumn} {w y : ℝ→Cell} {a e : ℝ→Advanced} {t u : Advanced}
    (U : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z A.m A.h A.j A.α A.β w a t)
    (V : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z B.m B.h B.j B.α B.β y e u)
    (A₀ κ : ℝ) :
    normalizedDissipation (mixedResponse γ lam A₀ κ z) (mixedSources κ) z A B=
      (R:ℂ)^2*complexHorizonGram R d₀ p₀ γ lam z t u := by
  dsimp only [normalizedDissipation];rw [U.mixed_dissipative_pair G lp iz nz V A₀ κ];field_simp [nz] <;> ring

#print axioms normalized_horizon_determinant
#print axioms TracedMode.absorption_entry
end AdS4CFT3.Scalar.Thermal.Polar.Flux
