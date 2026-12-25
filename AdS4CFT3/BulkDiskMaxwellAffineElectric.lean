import AdS4CFT3.BulkDiskMaxwellModularEnergy

/-!
# A nonuniform CFT₃ electric density: actual normalizable Maxwell field

For a static affine density q(x,y)=a+bx+cy, A_t=−zq(x,y) solves
the four-dimensional equations exactly, with zero boundary Dirichlet
source. In particular F_xt and F_yt are *not* zero: dropping them
would give a wrong disk gradient coefficient. The solution is local
to the wedge, not an infinitely extended finite-energy state.
-/
noncomputable section
open Real Set Filter
open scoped BigOperators
namespace AdS4CFT3.BulkDiskModular.Maxwell.Affine

structure Profile where
  a : ℝ
  b : ℝ
  c : ℝ

def charge (p : Profile) (x y : ℝ) := p.a+p.b*x+p.c*y
def slopeSq (p : Profile) := p.b^2+p.c^2
def electrostatic (p : Profile) (X : Vec) := -(X 3)*charge p (X 1) (X 2)
def electric (p : Profile) (X U : Vec) := X 3*(p.b*U 1+p.c*U 2)+charge p (X 1) (X 2)*U 3
def fieldA (p : Profile) (X U V : Vec) := U 0*electric p X V-V 0*electric p X U
def strength (p : Profile) (X : Vec) (i k : Fin 4) := fieldA p X (frame i) (frame k)
def normA (L : ℝ) (p : Profile) (X : Vec) := ((X 3)^2/L^2)^2*
  ∑i:Fin 4,∑k:Fin 4,sign i*sign k*strength p X i k^2

def energyD (p : Profile) (x y z : ℝ) := (charge p x y)^2+z^2*slopeSq p

theorem actual_potential (p : Profile) (X U : Vec) :
    HasDerivAt (fun s=>electrostatic p (line X U s)) (-(electric p X U)) 0 := by
  have d:=affine_jet X U
  have v:=((d 1).const_mul p.b).const_add p.a |>.fun_add ((d 2).const_mul p.c)
  apply ((d 3).neg.fun_mul v).congr_deriv
  simp [line,electric,charge]; ring

theorem no_source (p : Profile) (x y t : ℝ) : electrostatic p (v4 t x y 0)=0 := by simp [electrostatic,v4]

theorem physical_components (p : Profile) (X : Vec) :
    strength p X 3 0= -charge p (X 1) (X 2) ∧ strength p X 1 0= -(X 3)*p.b ∧ strength p X 2 0= -(X 3)*p.c := by
  simp [strength,fieldA,electric,frame]

theorem source_free (p : Profile) (X : Vec) (k : Fin 4) :
    (∑i:Fin 4,deriv (fun s=>sign i*sign k*strength p (line X (frame i) s) i k) 0)=0 := by
  fin_cases k <;> simp [Fin.sum_univ_four,strength,fieldA,electric,charge,sign,frame,line]

theorem contracted (p : Profile) (L : ℝ) (X : Vec) :
    normA L p X= -2*((X 3)^2/L^2)^2*energyD p (X 1) (X 2) (X 3) := by
  simp [normA,Fin.sum_univ_four,sign,strength,fieldA,electric,frame,energyD,slopeSq]; ring

def tensorA (L g2 : ℝ) (p : Profile) (X U V : Vec) := (1/g2)*
  ((X 3)^2/L^2*mink (fun i=>fieldA p X U (frame i)) (fun i=>fieldA p X V (frame i))-
    metric L X U V/4*normA L p X)

theorem static_stress {L z : ℝ} (LP : 0<L) (Z : 0<z) (g2 : ℝ) (p : Profile) (x y u v : ℝ) :
    tensorA L g2 p (v4 0 x y z) (v4 u 0 0 0) (v4 v 0 0 0)=
      z^2/(2*g2*L^2)*u*v*energyD p x y z := by
  unfold tensorA; rw [contracted]; unfold metric mink fieldA electric v4 frame energyD slopeSq
  simp; by_cases g:g2=0
  · simp [g]
  · field_simp [g,LP.ne',Z.ne'] <;> ring

#print axioms actual_potential
#print axioms source_free
#print axioms static_stress
end AdS4CFT3.BulkDiskModular.Maxwell.Affine
