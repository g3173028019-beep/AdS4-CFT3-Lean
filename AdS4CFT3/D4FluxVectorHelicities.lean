import AdS4CFT3.D4FluxCSVectorPencil
import AdS4CFT3.D4FluxMagneticLaplacian

/-! # Deriving the three Chern–Simons helicity regimes from Hopf sections

In the unit quaternion frame the tangential components of a vector live
on bundles with weights p−2 and p+2; the radial component lives on p.
This is the spin-one change of local frame, not three copies of the scalar
harmonic. We solve the actual Hopf weights, prove when each polarization
exists, and relate the angular mixing coefficients of the CS pencil to
the differential monopole ladders. In particular j=q−1 has no scalar
potential for a gauge transformation, and the missing branch at j=q is
not obtained by formal continuation of a determinant to the edge. -/
noncomputable section
namespace AdS4CFT3.D4FluxVectorHelicities
open OneLoop.Frame OneLoop.MatrixModes MonopoleHopf MonopoleHorizontal
open D4FluxMagneticLaplacian D4FluxCSVectorPencil

def Supports (w:ℤ) (l:ℕ):Prop:=∃r s:ℕ,r+s=l ∧ (r:ℤ)-s=w
theorem shell (w:ℤ) (l:ℕ) : Supports w l ↔ ∃n:ℕ,l=total w n := by
  constructor
  · rintro ⟨r,s,e,f⟩
    obtain ⟨n,⟨h,g⟩,_⟩:=all_levels w f
    refine ⟨n,?_⟩;rw [← (labels w n).2,h,g,e]
  · rintro ⟨n,rfl⟩;exact ⟨up w n,down w n,(labels w n).2,(labels w n).1⟩
theorem bundle_sections {w:ℤ} {l:ℕ} (h:Supports w l) :
    ∃r:Fin (l+1), (∀m:Fin (l+1),Charged w (physicalY m r)) ∧
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun m:Fin (l+1)=>Y l (r,m))))=l+1 := by
  obtain ⟨n,rfl⟩:=(shell w l).mp h
  exact ⟨slot w n,fun m=>(continuous_modes w n m).1,spectator_rank ..⟩

def positive (p l:ℕ):Prop:=Supports ((p:ℤ)-2) l
def radial (p l:ℕ):Prop:=Supports (p:ℤ) l
def negative (p l:ℕ):Prop:=Supports ((p:ℤ)+2) l
theorem regular (p d:ℕ) : let l:=p+2*(d+1)
    positive p l ∧ radial p l ∧ negative p l := by
  dsimp only
  refine ⟨⟨p+d,d+2,by omega,by omega⟩,⟨p+d+1,d+1,by omega,by omega⟩,
    ⟨p+d+2,d,by omega,by omega⟩⟩
theorem threshold (p:ℕ) (hp:0<p) :
    positive p p ∧ radial p p ∧ ¬negative p p := by
  refine ⟨⟨p-1,1,by omega,by omega⟩,⟨p,0,by omega,by omega⟩,?_⟩
  rintro ⟨r,s,e,w⟩;omega
theorem exceptional (p:ℕ) (hp:2≤p) : let l:=p-2
    positive p l ∧ ¬radial p l ∧ ¬negative p l := by
  dsimp only;refine ⟨⟨p-2,0,by omega,by omega⟩,?_,?_⟩ <;> rintro ⟨r,s,e,w⟩ <;> omega
theorem all_vector_shells (p l:ℕ) (hp:0<p) :
    positive p l ∨ radial p l ∨ negative p l ↔
    (2≤p ∧ l=p-2) ∨ l=p ∨ ∃d:ℕ,l=p+2*(d+1) := by
  constructor
  · intro z
    rcases z with ⟨r,s,e,w⟩|⟨r,s,e,w⟩|⟨r,s,e,w⟩ <;>
      first | (left;constructor <;> omega) | (
        by_cases H:l<p
        · left;constructor <;> omega
        · by_cases T:l=p
          · exact Or.inr (Or.inl T)
          · right;right;refine ⟨(l-p)/2-1,?_⟩;omega)
  · rintro (⟨a,rfl⟩|rfl|⟨d,rfl⟩)
    · exact Or.inl (exceptional p a).1
    · exact Or.inl (D4FluxVectorHelicities.threshold _ hp).1
    · exact Or.inl (regular p d).1
theorem no_scalar_gauge_parameter (p:ℕ) (hp:2≤p) :
    ¬∃n:ℕ,total (p:ℤ) n=p-2 := by
  rintro ⟨n,e⟩
  exact (exceptional p hp).2.1 ((shell _ _).mpr ⟨n,e.symm⟩)

/-- The *squares* of the normed shift coefficients come from lower/raise
    followed by their partners on the concrete Hopf polynomials, fixing
    which helicity vanishes at j=q. -/
theorem lowering_norm (r s:ℕ) :
    2*plusSq (spin r s) (magnetic ((r:ℤ)-s))=(r:ℝ)*((s:ℝ)+1) := by
  unfold plusSq spin magnetic;push_cast;ring
theorem raising_norm (r s:ℕ) :
    2*minusSq (spin r s) (magnetic ((r:ℤ)-s))=(s:ℝ)*((r:ℝ)+1) := by
  unfold minusSq spin magnetic;push_cast;ring
theorem angular_couplings {N:ℕ} (w:Fin N→ℂ) (r s:ℕ) (a:H) :
    raise (lower (poly w r s)) a=
      ((2*plusSq (spin r s) (magnetic ((r:ℤ)-s)):ℝ):ℂ)*poly w r s a ∧
    lower (raise (poly w r s)) a=
      ((2*minusSq (spin r s) (magnetic ((r:ℤ)-s)):ℝ):ℂ)*poly w r s a := by
  rw [up_down,down_up,lowering_norm,raising_norm];push_cast;exact ⟨rfl,rfl⟩

/-- The mode at the isolated lower shell cannot be the image of any
    same-spin scalar gauge parameter. Its vector multiplicity is n−1,
    distinct from the n+1 lowest scalar multiplicity. -/
theorem exceptional_multiplet (p:ℕ) (hp:2≤p) (c:Node) (ω:ℝ) :
    (Exceptional c ((p:ℝ)/2) ω ↔ ω= -c.sgn*((p:ℝ)/2)) ∧
    (¬radial p (p-2)) ∧ ∃ r:Fin (p-2+1),
      (∀m:Fin (p-2+1),Charged ((p:ℤ)-2) (physicalY m r)) ∧
      Module.finrank ℂ (Submodule.span ℂ (Set.range (fun m:Fin (p-2+1)=>Y (p-2) (r,m))))=p-1 := by
  have X:=exceptional p hp
  obtain ⟨r,a,b⟩:=bundle_sections X.1
  refine ⟨exceptional_root ..,X.2.1,r,a,b.trans ?_⟩;omega

end AdS4CFT3.D4FluxVectorHelicities
#print axioms AdS4CFT3.D4FluxVectorHelicities.exceptional_multiplet
#print axioms AdS4CFT3.D4FluxVectorHelicities.all_vector_shells
