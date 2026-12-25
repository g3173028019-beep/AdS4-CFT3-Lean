import AdS4CFT3.D4FluxRaritaHopfPolynomialSlash
import AdS4CFT3.D4FluxRaritaCubicFischerSplit

/-! # The actual three Fischer components preserve every lens charge

Both the null Dirac and dual slash have already been intertwined
with their original Cartesian versions. Thus the exact extraction
maps of the cubic-monogenic Fischer decomposition commute with
the physical Hopf charge restriction. This is the required
charge-refined replacement of the unrefined SO(8) dimension formula;
it uses the actual charge on each coefficient and holds for any
predicate on the integer weights, not just a particular quotient. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfPolynomialFischer
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaHopfPolynomialDirac
open D4FluxRaritaHopfPolynomialCharge
open D4FluxRaritaHopfPolynomialSlash
open D4FluxRaritaWeylCliffordAlgebra (D slash radius2 slash_square)
open D4FluxRaritaPolynomialGrades (mono hom)
open D4FluxRaritaTangencyPreimages (a)
open D4FluxRaritaCubicFischerSplit

theorem selected_smul (P:ℤ→Prop) (f:F) (h:selected P f) (r:ℂ):selected P (r • f):=by
  intro c b e H
  apply h c b e
  intro Z;apply H
  simp [Pi.smul_apply,MvPolynomial.coeff_smul,Z]
theorem selected_sub (P:ℤ→Prop) (f g:F) (hf:selected P f) (hg:selected P g):
    selected P (f-g):=by
  intro c b e H
  by_contra N
  have zf:(f c b).coeff e=0:=by by_contra Hf;exact N (hf c b e Hf)
  have zg:(g c b).coeff e=0:=by by_contra Hg;exact N (hg c b e Hg)
  apply H
  simp [Pi.sub_apply,MvPolynomial.coeff_sub,zf,zg]

def nullRadius (f:F):F:=nullSlash (nullSlash f)
theorem radius_intertwiner (f:F):radius2 actual (liftSubst f)=liftSubst (nullRadius f):=by
  rw [←slash_square,slash_intertwiner,slash_intertwiner,nullRadius]
def nullC (d:ℂ) (f:F):F:=(2*a d)⁻¹ • nullD (nullD f)
def nullRest (d:ℂ) (f:F):F:=f-nullRadius (nullC d f)
def nullB (d:ℂ) (f:F):F:=(8+2*d)⁻¹ • nullD (nullRest d f)
def nullA (d:ℂ) (f:F):F:=nullRest d f-nullSlash (nullB d f)
theorem C_intertwiner (d:ℂ) (f:F):Cpart actual d (liftSubst f)=liftSubst (nullC d f):=by
  simp only [Cpart,D_intertwiner,nullC,map_smul]
theorem rest_intertwiner (d:ℂ) (f:F):rest actual d (liftSubst f)=liftSubst (nullRest d f):=by
  simp only [rest,C_intertwiner,radius_intertwiner,nullRest,map_sub]
theorem B_intertwiner (d:ℂ) (f:F):Bpart actual d (liftSubst f)=liftSubst (nullB d f):=by
  simp only [Bpart,rest_intertwiner,D_intertwiner,nullB,map_smul]
theorem A_intertwiner (d:ℂ) (f:F):Apart actual d (liftSubst f)=liftSubst (nullA d f):=by
  simp only [Apart,rest_intertwiner,B_intertwiner,slash_intertwiner,nullA,map_sub]
theorem C_selected (P:ℤ→Prop) (d:ℂ) (f:F) (h:selected P f):selected P (nullC d f):=
  selected_smul P _ (D_preserves P _ (D_preserves P _ h)) _
theorem rest_selected (P:ℤ→Prop) (d:ℂ) (f:F) (h:selected P f):selected P (nullRest d f):=
  selected_sub P _ _ h (slash_preserves P _ (slash_preserves P _ (C_selected P d f h)))
theorem B_selected (P:ℤ→Prop) (d:ℂ) (f:F) (h:selected P f):selected P (nullB d f):=
  selected_smul P _ (D_preserves P _ (rest_selected P d f h)) _
theorem A_selected (P:ℤ→Prop) (d:ℂ) (f:F) (h:selected P f):selected P (nullA d f):=
  selected_sub P _ _ (rest_selected P d f h) (slash_preserves P _ (B_selected P d f h))

theorem decomposition (P:ℤ→Prop) (d:ℂ) (f:F) (h:selected P f)
    (hh:hom actual (d+1) (liftSubst f)) (hz:nullD (nullD (nullD f))=0)
    (hd:a d≠0) (h8:8+2*d≠0):
    mono actual (d+1) (liftSubst (nullA d f)) ∧
      mono actual d (liftSubst (nullB d f)) ∧
      mono actual (d-1) (liftSubst (nullC d f)) ∧
      selected P (nullA d f) ∧selected P (nullB d f) ∧selected P (nullC d f) ∧
      nullA d f+nullSlash (nullB d f)+nullRadius (nullC d f)=f:=by
  have H:D actual (D actual (D actual (liftSubst f)))=0:=by
    simp only [D_intertwiner,hz,map_zero]
  refine ⟨?_,?_,?_,A_selected P d f h,B_selected P d f h,C_selected P d f h,?_⟩
  · rw [←A_intertwiner];exact A_mono actual d _ hh H hd h8
  · rw [←B_intertwiner];exact B_mono actual d _ hh H hd
  · rw [←C_intertwiner];exact C_mono actual d _ hh H
  · apply lift_injective
    simp only [map_add,←A_intertwiner,←slash_intertwiner,←B_intertwiner,
      ←radius_intertwiner,←C_intertwiner,reconstruction]
end AdS4CFT3.D4FluxRaritaHopfPolynomialFischer
#print axioms AdS4CFT3.D4FluxRaritaHopfPolynomialFischer.decomposition
