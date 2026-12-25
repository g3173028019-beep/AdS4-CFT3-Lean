import AdS4CFT3.BulkDiskScalarStress

/-!
# Homogeneous Dirichlet Maxwell currents in the AdS₄ ball

Take A_z=0 and A_μ=z(-e,jₓ,jᵧ); the boundary gauge source vanishes.
Every such constant normalizable mode solves the Maxwell equation
in the conformally flat Poincaré patch. The holographic current and
stress normalization follow the action −∫√−g F²/(4g₄²); a fixed
boundary magnetic field Fₓᵧ would be a different (sourced) problem.
All statements here are local; no globally finite-energy uniform
boundary state is presumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.BulkDiskModular.Maxwell

structure Mode where
  e : ℝ
  jx : ℝ
  jy : ℝ

def cov (j : Mode) (U : Vec) := -j.e*U 0+j.jx*U 1+j.jy*U 2
def frame (i : Fin 4) (k : Fin 4) : ℝ := if k=i then 1 else 0
def sign (i : Fin 4) : ℝ := if i=0 then -1 else 1
def potential (j : Mode) (z : ℝ) (i:Fin 4) := z*cov j (frame i)
def field (j : Mode) (U V : Vec) := U 3*cov j V-V 3*cov j U
def component (j : Mode) (i k : Fin 4) := field j (frame i) (frame k)
def fiber (j : Mode) (U : Vec) : Vec := fun i=>field j U (frame i)
def fluxSquare (j : Mode) := -j.e^2+j.jx^2+j.jy^2
def energySquare (j : Mode) := j.e^2+j.jx^2+j.jy^2

def fieldNorm (L z : ℝ) (j : Mode) :=
  (z^2/L^2)^2*∑i : Fin 4,∑k : Fin 4,sign i*sign k*(component j i k)^2

def densitized (L z : ℝ) (j : Mode) (i k : Fin 4) :=
  (L^4/z^4)*(z^2/L^2)^2*(sign i*sign k*component j i k)

def tensor (L g2 : ℝ) (j : Mode) (X U V : Vec) :=
  (1/g2)*((X 3)^2/L^2*mink (fiber j U) (fiber j V)-metric L X U V/4*fieldNorm L (X 3) j)

theorem no_boundary_source (j : Mode) (i : Fin 4) : potential j 0 i=0 := by simp [potential]
theorem actual_field (j : Mode) (i k : Fin 4) (z : ℝ) :
    (if i=3 then deriv (fun w=>potential j w k) z else 0)-
    (if k=3 then deriv (fun w=>potential j w i) z else 0)=component j i k := by
  have D (v : Fin 4) : deriv (fun w=>potential j w v) z=cov j (frame v) := by
    simpa only [potential,one_mul] using ((hasDerivAt_id' z).mul_const (cov j (frame v))).deriv
  rw [D,D]; unfold component field frame
  by_cases I:i=3 <;> by_cases K:k=3 <;> simp [I,K,eq_comm]

theorem conserved_flux {L z : ℝ} (lp : 0<L) (Z : 0<z) (j : Mode) (i k : Fin 4) :
    densitized L z j i k=sign i*sign k*component j i k := by
  unfold densitized; field_simp [lp.ne',Z.ne'] <;> ring

theorem source_free {L z : ℝ} (lp : 0<L) (Z : 0<z) (j : Mode) (k : Fin 4) :
    deriv (fun w=>densitized L w j 3 k) z=0 := by
  have E : (fun w=>densitized L w j 3 k)=ᶠ[𝓝 z] (fun _=>sign 3*sign k*component j 3 k) := by
    filter_upwards [Ioi_mem_nhds Z] with w W using conserved_flux lp W j 3 k
  rw [E.deriv_eq,deriv_const]

theorem boundary_current {L z : ℝ} (lp : 0<L) (Z : 0<z) (j : Mode) (g2 : ℝ) :
    densitized L z j 3 0/g2=j.e/g2 ∧ densitized L z j 3 1/g2=j.jx/g2 ∧
    densitized L z j 3 2/g2=j.jy/g2 := by
  simp only [conserved_flux lp Z]; simp [component,field,cov,frame,sign]

theorem norm_contracted (L z : ℝ) (j : Mode) :
    fieldNorm L z j=2*(z^2/L^2)^2*fluxSquare j := by
  unfold fieldNorm fluxSquare
  simp [Fin.sum_univ_four,component,field,cov,sign,frame]; ring

theorem time_tensor {L z : ℝ} (lp : 0<L) (Z : 0<z) (j : Mode) (g2 u v x y : ℝ) :
    tensor L g2 j (v4 0 x y z) (v4 u 0 0 0) (v4 v 0 0 0)=z^2/(2*g2*L^2)*u*v*energySquare j := by
  unfold tensor; rw [norm_contracted]; unfold fiber field cov metric mink fluxSquare energySquare v4 frame
  simp
  by_cases G:g2=0
  · simp [G]
  · field_simp [lp.ne',Z.ne',G] <;> ring

theorem invariant_ball_readout (j : Mode) : energySquare j=2*j.e^2+fluxSquare j := by unfold energySquare fluxSquare; ring
theorem positive_density (j : Mode) : 0≤energySquare j := by unfold energySquare; positivity
theorem absent_mode (j : Mode) : energySquare j=0 ↔ j.e=0 ∧ j.jx=0 ∧ j.jy=0 := by
  unfold energySquare; constructor
  · intro H; exact ⟨by nlinarith only [H,sq_nonneg j.jx,sq_nonneg j.jy],by nlinarith only [H,sq_nonneg j.e,sq_nonneg j.jy],
      by nlinarith only [H,sq_nonneg j.e,sq_nonneg j.jx]⟩
  · rintro ⟨E,X,Y⟩; simp [E,X,Y]

#print axioms actual_field
#print axioms source_free
#print axioms time_tensor
end AdS4CFT3.BulkDiskModular.Maxwell
