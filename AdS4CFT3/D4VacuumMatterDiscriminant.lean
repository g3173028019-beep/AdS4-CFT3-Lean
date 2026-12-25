import AdS4CFT3.D4VacuumGramContractions
import AdS4CFT3.D4CollectiveHopfGap

/-! # The off-diagonal scalar mass discriminant from the sextic action

For a pair of colors let G consist of the two infinitesimal gauge
polarizations and let x be the full pair of matter fluctuations,
including the conjugate of the reverse matrix entry. The exact 2Υ
norm equals six times the Gram determinant of [G₁,G₂,x]. In the
orthogonal complement of the gauge orbit the answer is therefore
six times the Berenstein--Trancanelli discriminant times ‖x‖².
The factor six uses the archive's *unnormalized* potential; CS
couplings and the conformal sphere mass are not part of this theorem. -/
noncomputable section
namespace AdS4CFT3.D4VacuumMatterDiscriminant
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumPairKernel (Pair Out top both)
open D4VacuumFlavorMetric
open D4VacuumGramContractions
open D4CollectiveHiggsGram (radius gap overlap star_norm)

def total (A B a b : V) := dot A a+dot B b
def discr (A B a b : V) := (total A B a b)^2-4*dot A b*dot a B
def pOne (B a u w : V) := dot B u-dot a w
def pTwo (A b u w : V) := -dot A u+dot b w

set_option maxHeartbeats 1500000 in
/-- Polarized equality for independent primal and dual fields. No
conjugacy assumption is needed for this polynomial identity. -/
theorem polarized (A B a b U W u w : V) :
    tri (proj (pack a b A B U W)) (proj (pack A B a b u w))+
    tri (proj (pack B A b a W U)) (proj (pack b a B A w u))=
    6*(discr A B a b*(dot U u+dot W w)-
    (total A B a b*(pOne b A U W*pOne B a u w+pTwo a B U W*pTwo A b u w)+
    2*dot a B*pOne b A U W*pTwo A b u w+2*dot A b*pTwo a B U W*pOne B a u w)) := by
  rw [metric (pack_alt _ _ _ _ _ _) (pack_alt _ _ _ _ _ _),metric (pack_alt _ _ _ _ _ _) (pack_alt _ _ _ _ _ _)]
  simp only [tr_pack]
  simp only [pack,tri_add_left,tri_add,rect_metric,dot_add_left,dot_sub_left,
    dot_scale_left,dot_add,dot_sub,dot_scale,discr,total,pOne,pTwo,dot_sym]
  ring

theorem top_pack (a b : V) (x : Pair) :
    top a b x=pack (star a) (star b) a b x.1 x.2 := rfl

theorem bottom_pack (a b : V) (x : Pair) :
    (both a b x).2=pack b a (star b) (star a) x.2 x.1 := by simp [both,top_pack]

def energy (a b : V) (x : Pair) := absSq (proj (top a b x))+absSq (proj ((both a b x).2))
def lengthSq (x : Pair) := radius x.1+radius x.2
def leftOverlap (a b : V) (x : Pair) := pOne (star b) a x.1 x.2
def rightOverlap (a b : V) (x : Pair) := pTwo (star a) b x.1 x.2
def Horizontal (a b : V) (x : Pair) := leftOverlap a b x=0 ∧ rightOverlap a b x=0

theorem dot_star (a b : V) : star (dot a b)=dot (star a) (star b) := by simp [dot]
theorem dot_norm (a : V) : dot (star a) a=(radius a:ℂ) :=
  D4CollectiveHopfGap.self_overlap a
theorem dot_overlap (a b : V) : dot (star a) b=overlap a b := rfl
theorem dot_reverse (a b : V) : dot a (star b)=star (overlap a b) := by
  rw [← dot_overlap,dot_star,star_star]

theorem discr_physical (a b : V) : discr (star a) (star b) a b=(gap a b:ℂ) := by
  simp only [discr,total,dot_norm,dot_overlap,dot_reverse,gap,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_ofNat,star_norm];ring

theorem cert (a b : V) (x : Pair) :
    (energy a b x:ℂ)=
    6*((gap a b:ℂ)*(lengthSq x:ℂ)-
    ((radius a+radius b:ℝ)*(star (leftOverlap a b x)*leftOverlap a b x+
      star (rightOverlap a b x)*rightOverlap a b x)+
    2*star (overlap a b)*star (leftOverlap a b x)*rightOverlap a b x+
    2*overlap a b*star (rightOverlap a b x)*leftOverlap a b x)) := by
  rw [energy,Complex.ofReal_add,size_eq,size_eq,← star_proj,← star_proj,top_pack,bottom_pack,
    star_pack,star_pack]
  simp only [star_star]
  rw [polarized,discr_physical]
  simp only [total,leftOverlap,rightOverlap,pOne,pTwo,star_sub,star_add,star_neg,dot_star,
    star_star,dot_norm,dot_overlap,dot_reverse,lengthSq,Complex.ofReal_add]

/-- At all radii, including degeneracies, the scalar matter
quadratic form has a common eigenvalue on the true gauge-orthogonal
subspace of two four-vector fluctuations. -/
theorem horizontal_mass {a b : V} {x : Pair} (h : Horizontal a b x) :
    energy a b x=6*gap a b*lengthSq x := by
  apply Complex.ofReal_injective
  rw [cert,h.1,h.2];simp;ring

end AdS4CFT3.D4VacuumMatterDiscriminant
#print axioms AdS4CFT3.D4VacuumMatterDiscriminant.polarized
#print axioms AdS4CFT3.D4VacuumMatterDiscriminant.horizontal_mass
