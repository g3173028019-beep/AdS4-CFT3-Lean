import AdS4CFT3.HydroElectricRNFiniteKMixedSolution
/-!
# Physical Schwarzschild pair and the metric-source invariant

Transform the genuinely solved regular fields, not a former
complex-frequency source ansatz. For Y the symmetric invariant shear
momentum and A the transverse Maxwell potential, the Schwarzschild
canonical pair obeys the charged vector-channel equations. The
physical metric source invariant is Z=fY−u fY′. Its derivative is
exactly the k h_ty + ω h_xy derivative required by the constraints.
-/
noncomputable section
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

structure MixedSch (a K m:ℝ) (s:ℂ) (Y P A Q:ℝ→ℂ):Prop where
  fieldY : ∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (P u/(f a u:ℂ)) u
  fieldA : ∀u∈Ioo (0:ℝ) 1,HasDerivAt A (Q u/(f a u:ℂ)) u
  momY : ∀u∈Ioo (0:ℝ) 1,HasDerivAt P
      ((s^2/(f a u:ℂ)+(mixY a K u:ℂ))*Y u-(m*u:ℝ)*A u) u
  momA : ∀u∈Ioo (0:ℝ) 1,HasDerivAt Q
      ((s^2/(f a u:ℂ)+(mixA a K u:ℂ))*A u-(m*u:ℝ)*Y u) u

theorem mixedSchwarz {a K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (M:MixedEF a K m s Y DY A DA):
    MixedSch a K m s (fieldSch a s Y) (momSch a s Y DY) (fieldSch a s A) (momSch a s A DA):=by
  constructor
  · intro u U
    obtain ⟨_,_,dY,_,_,_,_,_⟩:=M.equation u U
    apply ((phaseD ha hot ⟨U.1.le,U.2⟩ s).fun_mul dY).congr_deriv
    have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
    unfold momSch preMomentum;push_cast;field_simp [f0] <;>ring
  · intro u U
    obtain ⟨_,_,_,dA,_,_,_,_⟩:=M.equation u U
    apply ((phaseD ha hot ⟨U.1.le,U.2⟩ s).fun_mul dA).congr_deriv
    have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
    unfold momSch preMomentum;push_cast;field_simp [f0] <;>ring
  · intro u U
    obtain ⟨q,r,dy,da,dP,dQ,e,j⟩:=M.equation u U
    have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
    have B:HasDerivAt (preMomentum a s Y DY)
      (s*DY u+(mixY a K u:ℂ)*Y u-(m*u:ℝ)*A u) u:=by
      apply (((fp_is_deriv a u).ofReal_comp.fun_mul dP).fun_sub (dy.const_mul s)).congr_deriv
      linear_combination (norm:=ring) e
    apply ((phaseD ha hot ⟨U.1.le,U.2⟩ s).fun_mul B).congr_deriv
    unfold preMomentum fieldSch;push_cast;field_simp [f0] <;> ring
  · intro u U
    obtain ⟨q,r,dy,da,dP,dQ,e,j⟩:=M.equation u U
    have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
    have B:HasDerivAt (preMomentum a s A DA)
      (s*DA u+(mixA a K u:ℂ)*A u-(m*u:ℝ)*Y u) u:=by
      apply (((fp_is_deriv a u).ofReal_comp.fun_mul dQ).fun_sub (da.const_mul s)).congr_deriv
      linear_combination (norm:=ring) j
    apply ((phaseD ha hot ⟨U.1.le,U.2⟩ s).fun_mul B).congr_deriv
    unfold preMomentum fieldSch;push_cast;field_simp [f0] <;> ring

def ω (s:ℂ):ℂ:=I*s
def Z (a:ℝ) (Y P:ℝ→ℂ) (u:ℝ):ℂ:=(f a u:ℂ)*Y u-(u:ℂ)*P u
def timeSlope (k n:ℝ) (Y A:ℝ→ℂ) (u:ℝ):ℂ:= -(k*u:ℝ)*Y u+(n*u^2:ℝ)*A u
def spaceSlope (a:ℝ) (s:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  ω s*(u:ℂ)*Y u/(f a u:ℂ)
lemma omega_sq (s:ℂ):(ω s)^2= -s^2:=by unfold ω;rw [mul_pow,I_sq];ring

theorem invariant_deriv {a k n u:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (S:MixedSch a (k^2) (k*n) s Y P A Q)
    (U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (Z a Y P) ((k:ℂ)*timeSlope k n Y A u+ω s*spaceSlope a s Y u) u:=by
  have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  apply (((fp_is_deriv a u).ofReal_comp.fun_mul (S.fieldY u U)).fun_sub
    ((hasDerivAt_id' u).ofReal_comp.fun_mul (S.momY u U))).congr_deriv
  unfold timeSlope spaceSlope mixY V fp c0
  push_cast;field_simp [f0]
  rw [omega_sq];ring

theorem constraint_relation {a k n u:ℝ} {s:ℂ} {Y A:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (U:u∈Ioo (0:ℝ) 1):
    ω s*(timeSlope k n Y A u-(n*u^2:ℝ)*A u)+
    (k:ℂ)*(f a u:ℂ)*spaceSlope a s Y u=0:=by
  have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  unfold timeSlope spaceSlope;push_cast;field_simp [f0] <;>ring

theorem maxwell_equation {a k n u:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (charge:n^2=4*a) (S:MixedSch a (k^2) (k*n) s Y P A Q)
    (U:u∈Ioo (0:ℝ) 1):
    HasDerivAt Q (((k^2:ℝ)-((ω s)^2)/(f a u:ℂ))*A u+(n:ℂ)*timeSlope k n Y A u) u:=by
  apply (S.momA u U).congr_deriv
  rw [omega_sq]
  have ch:=congrArg (fun x:ℝ=>(x:ℂ)) charge
  unfold mixA V timeSlope
  push_cast at ch ⊢
  linear_combination (norm:=ring) -(u:ℂ)^2*A u*ch

theorem metric_time_momentum {a k n u:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (S:MixedSch a (k^2) (k*n) s Y P A Q)
    (U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun v=>timeSlope k n Y A v/((v:ℂ)^2)-(n:ℂ)*A v)
      ((k:ℂ)*Z a Y P u/((u:ℂ)^2*(f a u:ℂ))) u:=by
  have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have E: (fun v=>timeSlope k n Y A v/((v:ℂ)^2)-(n:ℂ)*A v)=ᶠ[𝓝 u] fun v=> -(k:ℂ)*Y v/(v:ℂ):=by
    filter_upwards [Ioi_mem_nhds U.1] with v V
    have v0:(v:ℂ)≠0:=ofReal_ne_zero.mpr V.ne'
    unfold timeSlope;push_cast;field_simp [v0]<;>ring
  apply ((((S.fieldY u U).const_mul (-(k:ℂ))).fun_div (hasDerivAt_id' u).ofReal_comp u0).congr_of_eventuallyEq E).congr_deriv
  unfold Z;field_simp [f0,u0] <;> simp only [Complex.ofReal_one,mul_one] <;>ring

theorem metric_space_momentum {a k n u:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (S:MixedSch a (k^2) (k*n) s Y P A Q)
    (U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun v=>(f a v:ℂ)*spaceSlope a s Y v/(v:ℂ)^2)
      (-ω s*Z a Y P u/((u:ℂ)^2*(f a u:ℂ))) u:=by
  have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have E:(fun v=>(f a v:ℂ)*spaceSlope a s Y v/(v:ℂ)^2)=ᶠ[𝓝 u] fun v=>ω s*Y v/(v:ℂ):=by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
    have v0:(v:ℂ)≠0:=ofReal_ne_zero.mpr V.1.ne'
    have fv:(f a v:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨V.1.le,V.2⟩).ne'
    unfold spaceSlope;field_simp [v0,fv] <;>ring
  apply ((((S.fieldY u U).const_mul (ω s)).fun_div (hasDerivAt_id' u).ofReal_comp u0).congr_of_eventuallyEq E).congr_deriv
  unfold Z;field_simp [f0,u0] <;> simp only [Complex.ofReal_one,mul_one] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability
