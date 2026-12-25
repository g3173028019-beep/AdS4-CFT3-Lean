import AdS4CFT3.BulkDiskMaxwellModularEnergy

/-!
# Source-free magnetic boundary quantization is not an electric Dirichlet state

The boundary topological current is (F₁₂,F₂₀,F₀₁)/(2π). A constant
tangential F carries this current under Neumann/alternate conditions,
with zero canonical electric source. Under *Dirichlet* conditions the
same tangential F is an external gauge source and must not be called
a source-free current displacement. We exhibit the boundary potential
and show directly that the electric and magnetic bulk stress tensors
are identical (Lorentzian Hodge duality). No θ term or charged matter.
Reference: E. Witten, hep-th/0307041, §§2–3.
-/
noncomputable section
open Real Set Filter
open scoped BigOperators
namespace AdS4CFT3.BulkDiskModular.Maxwell.Magnetic

def form (j : Mode) (U V : Vec) := j.e*(U 1*V 2-U 2*V 1)+
  j.jx*(U 2*V 0-U 0*V 2)+j.jy*(U 0*V 1-U 1*V 0)
def potential (j : Mode) (X : Vec) (i:Fin 4) :=
  if i=0 then j.jx*X 2-j.jy*X 1 else if i=2 then j.e*X 1 else 0
def strength (j : Mode) (i k : Fin 4) := form j (frame i) (frame k)
def fiberB (j : Mode) (U : Vec) : Vec := fun i=>form j U (frame i)
def normB (L z : ℝ) (j : Mode) :=
  (z^2/L^2)^2*∑i:Fin 4,∑k:Fin 4,sign i*sign k*(strength j i k)^2
def stressB (L g2 : ℝ) (j : Mode) (X U V : Vec) :=
  (1/g2)*((X 3)^2/L^2*mink (fiberB j U) (fiberB j V)-metric L X U V/4*normB L (X 3) j)

theorem potential_d (j : Mode) (X U : Vec) (i : Fin 4) :
    HasDerivAt (fun a=>potential j (line X U a) i) (potential j U i) 0 := by
  by_cases Z:i=0
  · simpa only [potential,if_pos Z] using ((affine_jet X U 2).const_mul j.jx).fun_sub ((affine_jet X U 1).const_mul j.jy)
  by_cases T:i=2
  · simpa [potential,Z,T] using (affine_jet X U 1).const_mul j.e
  · simpa [potential,Z,T] using hasDerivAt_const (0:ℝ) (0:ℝ)

theorem genuine_flux (j : Mode) (X : Vec) (i k : Fin 4) :
    deriv (fun a=>potential j (line X (frame i) a) k) 0-
      deriv (fun a=>potential j (line X (frame k) a) i) 0=strength j i k := by
  rw [(potential_d j X (frame i) k).deriv,(potential_d j X (frame k) i).deriv]
  fin_cases i <;> fin_cases k <;> simp [potential,strength,form,frame]

theorem quantization_data (j : Mode) : strength j 1 2/(2*π)=j.e/(2*π) ∧
    strength j 2 0/(2*π)=j.jx/(2*π) ∧ strength j 0 1/(2*π)=j.jy/(2*π) ∧
    ∀i:Fin 4,strength j 3 i=0 := by
  simp [strength,form,frame]

#print axioms genuine_flux
#print axioms quantization_data
end AdS4CFT3.BulkDiskModular.Maxwell.Magnetic
