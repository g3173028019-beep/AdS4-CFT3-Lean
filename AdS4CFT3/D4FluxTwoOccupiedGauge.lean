import AdS4CFT3.D4CollectiveHiggsPencil
import AdS4CFT3.D4FluxEdgeHiggsCancellation

/-! # Gauging away two longitudinal letters between two occupied monopole sites

On a common one-flavor half-BPS ray choose positive real amplitudes a,b
by constant color phases. The two off-diagonal scalar entries are not
independent after taking a single anti-Hermitian gauge generator; two
gauge nodes provide precisely the needed two complex parameters when
a²≠b². At coincident occupied radii a common gauge line remains and the
map is not surjective. The subsequent double-node vector calculation
uses the signed kinetic matrix derived from the actual archived
bifundamental norm, not the eigenvalues of the positive mass matrix. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoOccupiedGauge
open Matrix Complex
open D4FluxEdgeHiggsCancellation (oneFlavor radius_flavor)
open D4CollectiveHiggsPencil (pencil tangent)
open D4FluxRotatingGauss (Gauss)
abbrev Pair := Prod ℂ ℂ
def orbit (a b:ℝ) (v:Pair):Pair:=((b:ℂ)*v.1-(a:ℂ)*v.2,-(a:ℂ)*v.1+(b:ℂ)*v.2)
def undo (a b:ℝ) (z:Pair):Pair:=(((b:ℂ)*z.1+(a:ℂ)*z.2)/((b:ℂ)^2-(a:ℂ)^2),((a:ℂ)*z.1+(b:ℂ)*z.2)/((b:ℂ)^2-(a:ℂ)^2))
def boost (a b:ℝ) (z:Pair):Pair:=((a:ℂ)*z.1+(b:ℂ)*z.2,(b:ℂ)*z.1+(a:ℂ)*z.2)
def unboost (a b:ℝ) (z:Pair):Pair:=(((a:ℂ)*z.1-(b:ℂ)*z.2)/((a:ℂ)^2-(b:ℂ)^2),(-(b:ℂ)*z.1+(a:ℂ)*z.2)/((a:ℂ)^2-(b:ℂ)^2))
def csMetric (z:Pair):ℝ:=normSq z.1-normSq z.2
def kappa (k a b:ℝ):ℝ:=(a^2-b^2)/(2*k)
def mix (k a b:ℝ) (v:Pair):Pair:=
  ((((a:ℂ)^2+(b:ℂ)^2)*v.1-2*(a:ℂ)*(b:ℂ)*v.2)/(2*(k:ℂ)),(2*(a:ℂ)*(b:ℂ)*v.1-((a:ℂ)^2+(b:ℂ)^2)*v.2)/(2*(k:ℂ)))
theorem orbit_actual (a b:ℝ) (v:Pair):
    let T:=tangent (oneFlavor a) (oneFlavor b) v.1 v.2 0
    (T 0 1,star (T 1 0))=orbit a b v := by
  dsimp only;rw [D4CollectiveHiggsPencil.tangent_block]
  apply Prod.ext <;> simp [oneFlavor,orbit] <;> ring
private theorem nz {a b:ℝ} (h:a^2≠b^2):((a:ℂ)^2-(b:ℂ)^2)≠0 := by
  have c:((a^2-b^2:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h)
  simpa only [Complex.ofReal_sub,Complex.ofReal_pow] using c
theorem unique_gauge {a b:ℝ} (h:a^2≠b^2) (v z:Pair):orbit a b v=z ↔ v=undo a b z := by
  have n:=nz h.symm
  have left (p:Pair):undo a b (orbit a b p)=p:=by
    apply Prod.ext <;> dsimp [undo,orbit] <;> field_simp [n] <;>ring
  have right (p:Pair):orbit a b (undo a b p)=p:=by
    apply Prod.ext <;> dsimp [undo,orbit] <;> field_simp [n] <;>ring
  constructor
  · intro e;rw [←e,left]
  · intro e;rw [e,right]
theorem coincident {a:ℝ} (h:a≠0) (z:Pair) :
    (∃v,orbit a a v=z) ↔ z.2= -z.1 := by
  constructor
  · rintro ⟨v,rfl⟩;dsimp [orbit];ring
  · intro e;refine ⟨(z.1/a,0),?_⟩
    apply Prod.ext <;>dsimp [orbit] <;> try rw [e]
    all_goals field_simp [Complex.ofReal_ne_zero.mpr h] <;>ring
theorem inverse_boost {a b:ℝ} (h:a^2≠b^2) (p:Pair):
    unboost a b (boost a b p)=p ∧ boost a b (unboost a b p)=p := by
  constructor <;>apply Prod.ext <;>dsimp [unboost,boost] <;>field_simp [nz h] <;>ring
theorem cs_isometry (a b:ℝ) (z:Pair):
    csMetric (boost a b z)=(a^2-b^2)*csMetric z := by
  unfold csMetric boost;simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im];ring
theorem intertwine (k a b:ℝ) (z:Pair):
    mix k a b (boost a b z)=boost a b (((kappa k a b:ℝ):ℂ)*z.1,-((kappa k a b:ℝ):ℂ)*z.2) := by
  apply Prod.ext <;>dsimp [mix,boost,kappa] <;>push_cast <;>ring
theorem kinematic_mass (k a b:ℝ) (v:Pair):
    let P:=pencil (oneFlavor a) (oneFlavor b)
    let g:=P.mulVec ![v.1,v.2]
    (g 0/(2*(k:ℂ)),g 1/(2*(k:ℂ)))=mix k a b v := by
  dsimp only;rw [D4CollectiveHiggsPencil.pencil_block];apply Prod.ext <;>
    simp [mix,D4CollectiveHiggsPencil.total,radius_flavor,Complex.normSq_ofReal,
      D4CollectiveHiggsGram.overlap,oneFlavor,Fin.sum_univ_four,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>ring
theorem gauss_mass {k a b:ℝ} (hk:k≠0) {m n m' n':ℤ} {t:ℝ}
    (A:Gauss k (oneFlavor a) m m' t) (B:Gauss k (oneFlavor b) n n' t) :
    kappa k a b=((m-n:ℤ):ℝ)/2 ∧ m=m' ∧ n=n' := by
  obtain ⟨L,l⟩:=(D4FluxRotatingGauss.bridge hk ..).mp A
  obtain ⟨R,r⟩:=(D4FluxRotatingGauss.bridge hk ..).mp B
  rw [radius_flavor,Complex.normSq_ofReal,←sq] at L R
  refine ⟨?_,l,r⟩;unfold kappa;rw [L,R];push_cast;field_simp [hk]
end AdS4CFT3.D4FluxTwoOccupiedGauge
#print axioms AdS4CFT3.D4FluxTwoOccupiedGauge.kinematic_mass
#print axioms AdS4CFT3.D4FluxTwoOccupiedGauge.gauss_mass
