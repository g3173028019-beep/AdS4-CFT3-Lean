import AdS4CFT3.DibaryonExcitedMatch
/-! Mere formal flavor functions are not needed as witnesses for the
open-word map: the separating matrices already solve the *full classical
ABJM sextic* vacuum equations. Gauge-charged sections are still kept as
such, not confused with invariant functions on the moduli quotient. -/
noncomputable section
namespace AdS4CFT3.DibaryonVacuumWords
open DibaryonExcitedMatch DibaryonOpenWords DibaryonWordLift ProjectiveBiform ProjectiveRealForm ProjectiveBochner
def tuple {N:ℕ} (z:Data N):Fin 4→ABJM.ColorMatrix N:=Fin.cases z.1 z.2
def vacuum (N:ℕ):= {z:Data N //ABJM.normalizedPotential (tuple z)=0}
theorem flat (N:ℕ) (x:Flavor→ℂ):ABJM.normalizedPotential (tuple (sample N x))=0:=by
  let a:Fin 4→ℂ:=Fin.cases 1 x
  have M:tuple (sample N x)=fun f=>Matrix.diagonal fun _:Fin N=>a f:=by
    funext f;refine Fin.cases ?_ (fun i=>?_) f
    · change (1:ABJM.ColorMatrix N)=Matrix.diagonal (fun _=>1);rw [Matrix.diagonal_one]
    · change x i • (1:ABJM.ColorMatrix N)=Matrix.diagonal (fun _=>x i)
      apply Matrix.ext;intro k l;by_cases h:k=l <;> simp [Matrix.one_apply,Matrix.diagonal_apply,h]
  rw [M];exact ABJM.diagonal_vacuum (fun _=>a)
def restrict (N j:ℕ):Harm j→ₗ[ℂ](vacuum N→ℂ) where
  toFun P:=fun z=>boundary N j P z.val
  map_add' p q:=by ext z;exact congrFun ((boundary N j).map_add p q) z.val
  map_smul' c p:=by ext z;exact congrFun ((boundary N j).map_smul c p) z.val
theorem faithful {N:ℕ} (hN:0<N) (j:ℕ):Function.Injective (restrict N j):=by
  intro P Q h;apply Subtype.ext;apply Subtype.ext;apply mixedEval_injective 2;funext x
  have H:=congrFun h (⟨sample N x,flat N x⟩:vacuum N)
  change boundary N j P (sample N x)=boundary N j Q (sample N x) at H
  rw [restriction,restriction] at H
  exact mul_left_cancel₀ (show (N:ℂ)≠0 by exact_mod_cast hN.ne') H
end AdS4CFT3.DibaryonVacuumWords
#print axioms AdS4CFT3.DibaryonVacuumWords.flat
#print axioms AdS4CFT3.DibaryonVacuumWords.faithful
