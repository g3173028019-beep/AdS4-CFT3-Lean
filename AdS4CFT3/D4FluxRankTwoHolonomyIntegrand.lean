import AdS4CFT3.D4FluxIndexHaarProjection
import AdS4CFT3.D4FluxRankTwoGroundCharacter

/-! # Rank-two ABJM: deriving the four color-neutrality constraints

Before integrating the torus, a matter oscillator sees βⱼ−αᵢ,
an adjoint root sees an angular difference within its own node,
and m and m̃ carry opposite Chern–Simons signs. Here the signed
monomial of *all* these phases is integrated, so balancing an
occupation table is a consequence of Fourier orthogonality, not a
postulated constraint on the index. -/
noncomputable section
namespace AdS4CFT3.D4FluxRankTwoHolonomyIntegrand
open MeasureTheory
open RankOneBF (T μ ch ch_neg)
open D4FluxIndexHaarProjection (Weight Holonomy character probability mean char_add atom at_atom edge at_edge)
open D4FluxRankTwoGroundTransport
abbrev C:=Fin 4
def cs (k s d h:ℤ):Weight C:=atom 0 (k*lf s d h 0)+atom 1 (k*lf s d h 1)+
    atom 2 (-k*rf s d h 0)+atom 3 (-k*rf s d h 1)
def adj (r:RootTerms):Weight C:=edge 1 0 (bit r.lp)+edge 0 1 (bit r.lm)+edge 3 2 (bit r.rp)+edge 2 3 (bit r.rm)
def matter (t:Matter):Weight C:=edge 2 0 t.a+edge 3 0 t.b+edge 2 1 t.c+edge 3 1 t.f
def charge (k s d h:ℤ) (r:RootTerms) (t:Matter):Weight C:=cs k s d h+adj r+matter t
def raw (k s d h:ℤ) (r:RootTerms) (t:Matter) (x:Holonomy C):ℂ:=
  (ch (k*lf s d h 0) (x 0)*ch (k*lf s d h 1) (x 1)*ch (-k*rf s d h 0) (x 2)*ch (-k*rf s d h 1) (x 3))*
  (ch (bit r.lp) (x 1-x 0)*ch (bit r.lm) (x 0-x 1)*ch (bit r.rp) (x 3-x 2)*ch (bit r.rm) (x 2-x 3))*
  (ch t.a (x 2-x 0)*ch t.b (x 3-x 0)*ch t.c (x 2-x 1)*ch t.f (x 3-x 1))
theorem expanded (k s d h:ℤ) (r:RootTerms) (t:Matter) (x:Holonomy C):
    character (charge k s d h r t) x=raw k s d h r t x := by
  simp only [charge,cs,adj,matter,raw,char_add,at_atom,at_edge]
theorem zero_iff (k s d h:ℤ) (r:RootTerms) (t:Matter):
    charge k s d h r t=0 ↔ balanced k s d h r t := by
  have values (i:C):charge k s d h r t i=
      ![k*lf s d h 0-netL r-t.a-t.b,k*lf s d h 1+netL r-t.c-t.f,
        -k*rf s d h 0-netR r+t.a+t.c,-k*rf s d h 1+netR r+t.b+t.f] i:=by
    fin_cases i <;>simp [charge,cs,adj,matter,edge,atom,Pi.single_apply,netL,netR] <;>ring
  have four (a b c d:ℤ):(![a,b,c,d]:C→ℤ)=0 ↔ a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
    constructor
    · intro Z;exact ⟨congrFun Z 0,congrFun Z 1,congrFun Z 2,congrFun Z 3⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩;funext i;fin_cases i <;>rfl
  rw [funext values,four,balanced];simp only [neg_mul]
  constructor <;>rintro ⟨a,b,c,d⟩ <;>exact ⟨by omega,by omega,by omega,by omega⟩
instance (k s d h:ℤ) (r:RootTerms) (t:Matter):Decidable (balanced k s d h r t):=by unfold balanced;infer_instance
theorem integral (k s d h:ℤ) (r:RootTerms) (t:Matter):
    (∫x,raw k s d h r t x ∂probability C)=if balanced k s d h r t then 1 else 0 := by
  classical
  simp_rw [←expanded];rw [mean];simp only [zero_iff]
end AdS4CFT3.D4FluxRankTwoHolonomyIntegrand
#print axioms AdS4CFT3.D4FluxRankTwoHolonomyIntegrand.integral
