import AdS4CFT3.D4FluxGNOStackBifundamental

/-! # Mixed-sign GNO dressings under the full nonabelian block stabilizer

The standard bare CS electric character at levels (k,−k) is the
inverse k m_c-th power of det(U_c) det(V_c)⁻¹ in each matching flux
block. Actual matrix letters in the two orientations give determinants
of rectangular-tile diagonal restrictions. Their product neutralizes
the bare charge exactly when d_c−e_c=k m_c independently at every
occupied block, not merely after summing all weights. The gauge test
does not assume negative flux also lies on the specific positive rotating
half-BPS saddle. It does not classify non-determinantal insertions. -/
noncomputable section
namespace AdS4CFT3.D4FluxStackDeterminantDressing
open Matrix Complex
open ABJM (UN ColorMatrix bifundamental)
open D4MixedBlockLayout (Layout)
open D4FluxGNOStackStabilizer (Groups assembled)
open D4FluxGNOStackBifundamental (tile character char_ne weight)
open D4FluxOccupiedLineCharacter (localized)
def charProd {N:ℕ} (P:Layout N) (v:Fin P.count→ℤ) (U V:Groups P):ℂ:=
  ∏c,character (U c) (V c)^(v c)
def matter {N:ℕ} (P:Layout N) (d e:Fin P.count→ℕ) (A B:ColorMatrix N):ℂ:=
  ∏c,((tile P c c A).det)^(d c)*((tile P c c B).det)^(e c)
def bare {N:ℕ} (P:Layout N) (q:Fin P.count→ℤ) (U V:Groups P) (T:ℂ):ℂ:=
  charProd P (fun c=> -q c) U V*T
theorem inverse_char {n:ℕ} (U V:UN n):character V U=(character U V)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left;unfold character
  calc
    _=(star U.val.det*U.val.det)*(star V.val.det*V.val.det):=by ring
    _=_:=by rw [D4FluxGNOStackBifundamental.det_unit U,D4FluxGNOStackBifundamental.det_unit V,one_mul]
theorem local_phase {n:ℕ} (j:Fin n) (z:Circle):
    character (localized j z) 1=(z:ℂ) := by
  change (diagonal (fun i:Fin n=>(((if i=j then z else 1):Circle):ℂ))).det*star (1:ColorMatrix n).det=(z:ℂ)
  rw [det_diagonal,det_one,star_one,mul_one,Finset.prod_eq_single j]
  · simp
  · intro i _ ne;simp [ne]
  · simp
theorem character_separates {N:ℕ} (P:Layout N) (rank:∀c,0<P.rank c) (v:Fin P.count→ℤ) :
    (∀U V:Groups P,charProd P v U V=1) ↔ ∀c,v c=0 := by
  constructor
  · intro tr c;apply D4VacuumPhysicalEdgeDressing.faithful_int;intro z
    let phases:Fin P.count→Circle:=fun i=>if i=c then z else 1
    let U:Groups P:=fun i=>localized (⟨0,rank i⟩:Fin (P.rank i)) (phases i)
    have E:=tr U (fun _=>1);unfold charProd at E
    change (∏i,character (localized (⟨0,rank i⟩:Fin (P.rank i)) (phases i)) 1^(v i))=1 at E
    simp only [local_phase] at E
    rw [Finset.prod_eq_single c] at E
    · apply Subtype.ext
      simpa [phases,←Circle.coe_zpow] using E
    · intro b _ ne;simp [phases,ne]
    · simp
  · intro H U V;simp [charProd,H]
theorem weight_matter {N:ℕ} (P:Layout N) (d e:Fin P.count→ℕ) (A B:ColorMatrix N) (U V:Groups P) :
    matter P d e (bifundamental (assembled P U,assembled P V) A)
      (bifundamental (assembled P V,assembled P U) B)=
    charProd P (fun c=>(d c:ℤ)-e c) U V*matter P d e A B := by
  unfold matter charProd;rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl;intro c _
  rw [weight,weight,inverse_char (U c) (V c),zpow_sub₀ (char_ne (U c) (V c))]
  simp only [zpow_natCast,mul_pow,inv_pow,div_eq_mul_inv];ring
theorem char_add {N:ℕ} (P:Layout N) (q r:Fin P.count→ℤ) (U V:Groups P):
    charProd P (fun i=>q i+r i) U V=charProd P q U V*charProd P r U V := by
  unfold charProd;rw [←Finset.prod_mul_distrib];apply Finset.prod_congr rfl
  intro c _;exact zpow_add₀ (char_ne (U c) (V c)) _ _
def residual {N:ℕ} (P:Layout N) (q:Fin P.count→ℤ) (d e:Fin P.count→ℕ) (A B:ColorMatrix N)
    (U V:Groups P) (T:ℂ):ℂ:=bare P q U V T*matter P d e (bifundamental (assembled P U,assembled P V) A)
    (bifundamental (assembled P V,assembled P U) B)
theorem covariance {N:ℕ} (P:Layout N) (q:Fin P.count→ℤ) (d e:Fin P.count→ℕ)
    (A B:ColorMatrix N) (U V:Groups P) (T:ℂ):
    residual P q d e A B U V T=charProd P (fun c=> -q c+((d c:ℤ)-e c)) U V*(T*matter P d e A B):=by
  rw [residual,bare,weight_matter,char_add];ring
theorem cancels {N:ℕ} (P:Layout N) (rank:∀c,0<P.rank c) (q:Fin P.count→ℤ) (d e:Fin P.count→ℕ)
    (A B:ColorMatrix N) (T:ℂ) (nz:T*matter P d e A B≠0):
    (∀U V:Groups P,residual P q d e A B U V T=T*matter P d e A B) ↔
      ∀c,(d c:ℤ)-(e c:ℤ)=q c := by
  constructor
  · intro H
    have Z:∀U V:Groups P,charProd P (fun c=> -q c+((d c:ℤ)-e c)) U V=1:=by
      intro U V;apply mul_right_cancel₀ nz
      rw [←covariance,one_mul,H]
    intro c;have z:=(character_separates P rank _).mp Z c;omega
  · intro H U V;rw [covariance];simp [charProd,H]
end AdS4CFT3.D4FluxStackDeterminantDressing
#print axioms AdS4CFT3.D4FluxStackDeterminantDressing.cancels
