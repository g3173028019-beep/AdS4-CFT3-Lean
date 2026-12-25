import AdS4CFT3.D4FluxTwoOccupiedHarmonicReduction
import AdS4CFT3.D4FluxVectorHelicities

/-! # Signed vector spectrum on an edge joining unequal occupied GNO sites

Keep both gauge nodes in the original color frame and the true radial CS
constraint. Arbitrary positive occupancies contribute to the off-diagonal
entries of the gauge mass matrix, but the physical frequency labels depend
only on the magnetic difference on this common one-flavor branch. In the
ordinary shell the six color/helicity amplitudes have four possible
signed frequencies; at the threshold the missing helicity leaves two;
the exceptional vector has no scalar gauge partner. This reduces the
standard linearized CS equation, not the full interacting Hilbert space. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoOccupiedVectorSpectrum
open Matrix Complex
open D4FluxCSVectorPencil (Node plus minus cpencil threshold)
open D4FluxTwoOccupiedHarmonicReduction (Ang scalar Pole Res)
open D4FluxTwoOccupiedGauge (kappa)
open D4FluxEdgeHiggsCancellation (oneFlavor)
open D4FluxRotatingGauss (Gauss)
def angular (j q ω:ℝ):Ang 3:=!![(ω:ℂ),0,(plus j q:ℂ);
    0,(ω:ℂ),(minus j q:ℂ);(plus j q:ℂ),-(minus j q:ℂ),0]
def helicity:Ang 3:=!![1,0,0;0,-1,0;0,0,-1]
def edge (q ω:ℝ):Ang 2:=!![(ω:ℂ),(plus q q:ℂ);(plus q q:ℂ),0]
def edgeSign:Ang 2:=!![1,0;0,-1]
def bottom (ω:ℝ):Ang 1:=fun _ _=>(ω:ℂ)
def bottomSign:Ang 1:=fun _ _=>1
theorem bulk_id (c:Node) (j q ω:ℝ):
    scalar (angular j q ω) helicity ((c.sgn*q:ℝ):ℂ)=cpencil c j q ω := by
  ext i l;fin_cases i <;>fin_cases l <;>cases c <;>
    simp [D4FluxTwoOccupiedHarmonicReduction.scalar,angular,helicity,cpencil,D4FluxCSVectorPencil.pencil,Node.sgn] <;>ring
theorem edge_id (c:Node) (q ω:ℝ):
    scalar (edge q ω) edgeSign ((c.sgn*q:ℝ):ℂ)=(threshold c q ω).map Complex.ofReal := by
  ext i l;fin_cases i <;>fin_cases l <;>cases c <;>
    simp [D4FluxTwoOccupiedHarmonicReduction.scalar,edge,edgeSign,threshold,Node.sgn] <;>ring
theorem ordinary {a b k q j:ℝ} (h:a^2≠b^2) (mass:kappa k a b=q) (positive:0<q)
    (regular:q<j) (ω:ℝ) :
    Pole (angular j q ω) helicity k a b ↔
      ω=j ∨ ω= -(j+1) ∨ ω= -j ∨ ω=j+1 := by
  rw [D4FluxTwoOccupiedHarmonicReduction.separated h,mass]
  have L:=bulk_id Node.left j q ω;have R:=bulk_id Node.right j q ω
  simp only [Node.sgn,one_mul,neg_mul] at L R
  rw [L,R];change D4FluxCSVectorPencil.Oscillator .left j q ω ∨ D4FluxCSVectorPencil.Oscillator .right j q ω ↔ _
  rw [D4FluxCSVectorPencil.paired _ positive regular,D4FluxCSVectorPencil.paired _ positive regular]
  simp [Node.sgn,or_assoc]
theorem boundary {a b k q:ℝ} (h:a^2≠b^2) (mass:kappa k a b=q) (positive:0<q) (ω:ℝ):
    Pole (edge q ω) edgeSign k a b ↔ ω= -(q+1) ∨ ω=q+1 := by
  rw [D4FluxTwoOccupiedHarmonicReduction.separated h,mass]
  have L:=edge_id Node.left q ω;have R:=edge_id Node.right q ω
  simp only [Node.sgn,one_mul,neg_mul] at L R
  rw [L,R];change D4FluxCSVectorPencil.Resonance .left q ω ∨ D4FluxCSVectorPencil.Resonance .right q ω ↔ _
  rw [D4FluxCSVectorPencil.threshold_root _ positive,D4FluxCSVectorPencil.threshold_root _ positive];simp [Node.sgn]
private theorem singlet (ω q:ℝ):Res (scalar (bottom ω) bottomSign (q:ℂ)) ↔ ω= -q := by
  rw [Res,Matrix.exists_mulVec_eq_zero_iff,Matrix.det_fin_one]
  simp [D4FluxTwoOccupiedHarmonicReduction.scalar,bottom,bottomSign,←Complex.ofReal_add,add_eq_zero_iff_eq_neg]
theorem isolated {a b k q:ℝ} (h:a^2≠b^2) (mass:kappa k a b=q) (ω:ℝ):
    Pole (bottom ω) bottomSign k a b ↔ ω= -q ∨ ω=q := by
  rw [D4FluxTwoOccupiedHarmonicReduction.separated h,mass,singlet,singlet,neg_neg]
theorem gno {k a b:ℝ} (hk:0<k) {m n m' n':ℤ} {t j:ℝ}
    (A:Gauss k (oneFlavor a) m m' t) (B:Gauss k (oneFlavor b) n n' t) (ordered:n<m)
    (regular:((m-n:ℤ):ℝ)/2<j) (ω:ℝ) :
    Pole (angular j (((m-n:ℤ):ℝ)/2) ω) helicity k a b ↔
      ω=j ∨ ω= -(j+1) ∨ ω= -j ∨ ω=j+1 := by
  obtain ⟨q,_,_⟩:=D4FluxTwoOccupiedGauge.gauss_mass hk.ne' A B
  have diff:0<((m-n:ℤ):ℝ):=by exact_mod_cast sub_pos.mpr ordered
  have qp:0<((m-n:ℤ):ℝ)/2:=by positivity
  have n:a^2≠b^2:=by intro e;rw [kappa,e,sub_self,zero_div] at q;linarith
  exact ordinary n q qp regular ω
end AdS4CFT3.D4FluxTwoOccupiedVectorSpectrum
#print axioms AdS4CFT3.D4FluxTwoOccupiedVectorSpectrum.gno
#print axioms AdS4CFT3.D4FluxTwoOccupiedVectorSpectrum.boundary
