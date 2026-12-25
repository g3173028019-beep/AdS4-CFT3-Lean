import AdS4CFT3.D4FluxRotatingGauss
import AdS4CFT3.D4FluxMagneticLaplacian

/-! # CS Gauss law and the scalar charged-mode cancellation

At fixed GNO charges the *microscopic* non-diagonal Higgs mass splits into
the magnetic charge squared and a residual angular Gram determinant.
The first term cancels the monopole subtraction in the actual horizontal
Laplacian. In the one-flavor half-BPS background there is no residual. In a
general flavor background we only assert an equality of the scalar
quadratic form: other dynamical polarizations may mix. -/
noncomputable section
namespace AdS4CFT3.D4FluxEdgeHiggsCancellation
open Complex
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumPairKernel (Pair)
open D4CollectiveHiggsGram (gap radius minor wedgeSq)
open D4VacuumMatterDiscriminant (Horizontal lengthSq)
open D4FluxRotatingGauss (Gauss)
open D4FluxMagneticLaplacian (eigenvalue magnetic jmag)
open D4VacuumCFTSphereFrequency (integrated normalized_mass)

def mSq (k:ℝ) (a b:V):ℝ:=gap a b/(4*k^2)
def excess (k:ℝ) (a b:V):ℝ:=wedgeSq a b/(2*k^2)
def Q (k j:ℝ) (p:ℤ) (a b:V) (x:Pair):ℝ:=
  (eigenvalue j (magnetic p)+(1/4:ℝ))*lengthSq x+integrated k a b x

theorem mass_split {k:ℝ} (hk:k≠0) {a b:V} {i i' j j':ℤ} {t:ℝ}
    (g:Gauss k a i i' t) (h:Gauss k b j j' t) :
    mSq k a b=(magnetic (i-j))^2+excess k a b := by
  obtain ⟨a1,_⟩:=(D4FluxRotatingGauss.bridge hk ..).mp g
  obtain ⟨a2,_⟩:=(D4FluxRotatingGauss.bridge hk ..).mp h
  rw [mSq,D4CollectiveHiggsGram.radial_angular,a1,a2]
  unfold magnetic excess;push_cast;field_simp [hk];ring

theorem quadratic {k:ℝ} (hk:k≠0) {a b:V} {i i' j j':ℤ} {t:ℝ}
    (g:Gauss k a i i' t) (h:Gauss k b j j' t) (l:ℝ) {x:Pair}
    (X:Horizontal a b x) :
    Q k l (i-j) a b x=((l+1/2)^2+excess k a b)*lengthSq x := by
  rw [Q,normalized_mass hk X]
  change (eigenvalue l (magnetic (i-j))+1/4)*lengthSq x+mSq k a b*lengthSq x=_
  rw [mass_split hk g h];unfold eigenvalue;ring

theorem angular_nonnegative (k:ℝ) (a b:V) : 0≤excess k a b := by
  unfold excess;positivity [D4CollectiveHiggsGram.wedge_nonnegative a b]
theorem angular_zero {k:ℝ} (hk:k≠0) (a b:V) :
    excess k a b=0 ↔ ∀i j,minor a b i j=0 := by
  unfold excess;rw [div_eq_zero_iff,D4CollectiveHiggsGram.wedge_zero]
  simp [hk]
theorem no_angular_excess {k:ℝ} (hk:k≠0) {a b:V} (ha:a≠0) :
    excess k a b=0 ↔ ∃z:ℂ,b=z • a := by
  constructor
  · intro z
    have w:=(D4CollectiveHiggsGram.wedge_zero a b).mpr ((angular_zero hk a b).mp z)
    obtain ⟨c,u⟩:=D4CollectiveHiggsGram.flat_directions ha w
    exact ⟨c,funext u⟩
  · rintro ⟨c,rfl⟩;apply (angular_zero hk ..).mpr;intro i j;simp [minor];ring

theorem unshifted_iff {k:ℝ} (hk:k≠0) {a b:V} {i i' j j':ℤ} {t:ℝ}
    (g:Gauss k a i i' t) (h:Gauss k b j j' t) (l:ℝ) {x:Pair}
    (X:Horizontal a b x) (nx:x≠0) :
    Q k l (i-j) a b x=(l+1/2)^2*lengthSq x ↔ ∀s d,minor a b s d=0 := by
  have len:lengthSq x≠0:=fun z=>nx ((D4VacuumHorizontalSplit.length_zero x).mp z)
  rw [quadratic hk g h l X,← angular_zero hk,add_mul,add_eq_left,mul_eq_zero]
  simp [len]

/-- A fixed flavor of the diagonal condensate; phases can vary by color. -/
def oneFlavor (z:ℂ):V:=fun a=>if a=0 then z else 0
def Transverse (x:Pair):Prop:=x.1 0=0 ∧ x.2 0=0
theorem radius_flavor (z:ℂ) : radius (oneFlavor z)=normSq z := by
  simp [radius,oneFlavor,Fin.sum_univ_four]
theorem common (z w:ℂ) : wedgeSq (oneFlavor z) (oneFlavor w)=0 := by
  apply (D4CollectiveHiggsGram.wedge_zero ..).mpr;intro i j
  by_cases e:i=0 <;> by_cases v:j=0 <;> simp [minor,oneFlavor,e,v]
theorem transverse {x:Pair} (X:Transverse x) (z w:ℂ) :
    Horizontal (oneFlavor z) (oneFlavor w) x := by
  obtain ⟨l,r⟩:=X;constructor <;>
    simp [D4VacuumMatterDiscriminant.leftOverlap,D4VacuumMatterDiscriminant.rightOverlap,
      D4VacuumMatterDiscriminant.pOne,D4VacuumMatterDiscriminant.pTwo,D4VacuumFlavorMetric.dot,
      oneFlavor,Fin.sum_univ_four,l,r]
theorem common_mass {k:ℝ} (hk:k≠0) {z w:ℂ} {i i' j j':ℤ} {t:ℝ}
    (g:Gauss k (oneFlavor z) i i' t) (h:Gauss k (oneFlavor w) j j' t) :
    mSq k (oneFlavor z) (oneFlavor w)=(magnetic (i-j))^2 := by
  rw [mass_split hk g h,excess,common,zero_div,add_zero]
theorem transverse_tower {k:ℝ} (hk:k≠0) {z w:ℂ} {i i' j j':ℤ} {τ:ℝ}
    (g:Gauss k (oneFlavor z) i i' τ) (h:Gauss k (oneFlavor w) j j' τ)
    (n:ℕ) {x:Pair} (X:Transverse x) :
    Q k (jmag (i-j) n) (i-j) (oneFlavor z) (oneFlavor w) x=
      (jmag (i-j) n+1/2)^2*lengthSq x := by
  rw [quadratic hk g h _ (transverse X z w),excess,common,zero_div,add_zero]

end AdS4CFT3.D4FluxEdgeHiggsCancellation
#print axioms AdS4CFT3.D4FluxEdgeHiggsCancellation.transverse_tower
#print axioms AdS4CFT3.D4FluxEdgeHiggsCancellation.unshifted_iff
