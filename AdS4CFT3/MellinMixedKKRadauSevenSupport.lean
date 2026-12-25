import AdS4CFT3.MellinMixedKKRadauSevenWeights
/-!
# The two physical four-node supports for the seven optical moments

The lower Radau rule includes y=1/2 and the upper includes y=1. Each
has three additional real angular coordinates isolated in disjoint
rational intervals by sign changes. No numerical integration or
unproved choice of a root is used, and no complex node is admitted.
-/
namespace AdS4CFT3.MellinMixedKKRadauSevenSupport
open Set
noncomputable section
inductive End where | lower | upper deriving DecidableEq
def edge : End→ℝ | .lower=>1/2 | .upper=>1
def cubic : End→ℝ→ℝ
  | .lower,y=>429*y^3-990*y^2+747*y-184
  | .upper,y=>429*y^3-891*y^2+603*y-133
def A : End→ℝ | .lower=>2409/2 | .upper=>1320
def B : End→ℝ | .lower=>1242 | .upper=>1494
def C : End→ℝ | .lower=>1115/2 | .upper=>736
def D : End→ℝ | .lower=>92 | .upper=>133
def quartic (s:End) (y:ℝ) : ℝ := 429*y^4-A s*y^3+B s*y^2-C s*y+D s

theorem split (s:End) (y:ℝ):quartic s y=(y-edge s)*cubic s y := by
  cases s <;> unfold quartic A B C D cubic edge <;> ring

structure Nodes (s:End) where
  v:Fin 4→ℝ
  injective:Function.Injective v
  angular:∀i,v i∈Icc (1/2:ℝ) 1
  zero:∀i,quartic s (v i)=0

theorem lower_nodes : Nonempty (Nodes .lower) := by
  have cont:Continuous (cubic .lower):=by unfold cubic;fun_prop
  obtain ⟨a,aB,aR⟩:=intermediate_value_Icc (show (582/1000:ℝ)≤583/1000 by norm_num) cont.continuousOn
    (show 0∈Icc (cubic .lower (582/1000)) (cubic .lower (583/1000)) by constructor <;> norm_num [cubic])
  obtain ⟨b,bB,bR⟩:=intermediate_value_Icc' (show (774/1000:ℝ)≤775/1000 by norm_num) cont.continuousOn
    (show 0∈Icc (cubic .lower (775/1000)) (cubic .lower (774/1000)) by constructor <;> norm_num [cubic])
  obtain ⟨c,cB,cR⟩:=intermediate_value_Icc (show (950/1000:ℝ)≤951/1000 by norm_num) cont.continuousOn
    (show 0∈Icc (cubic .lower (950/1000)) (cubic .lower (951/1000)) by constructor <;> norm_num [cubic])
  let v:Fin 4→ℝ:=![1/2,a,b,c]
  have sep (i j:Fin 4) (E:v i=v j):i=j := by
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [v] at E;linarith only [E,aB.1,aB.2,bB.1,bB.2,cB.1,cB.2])
  refine ⟨⟨v,sep,?_,?_⟩⟩
  · intro i;fin_cases i <;> simp [v] <;> constructor <;> linarith only [aB.1,aB.2,bB.1,bB.2,cB.1,cB.2]
  · intro i;rw [split];fin_cases i <;> simp [v,edge,aR,bR,cR]
theorem upper_nodes : Nonempty (Nodes .upper) := by
  have cont:Continuous (cubic .upper):=by unfold cubic;fun_prop
  obtain ⟨a,aB,aR⟩:=intermediate_value_Icc (show (521/1000:ℝ)≤522/1000 by norm_num) cont.continuousOn
    (show 0∈Icc (cubic .upper (521/1000)) (cubic .upper (522/1000)) by constructor <;> norm_num [cubic])
  obtain ⟨b,bB,bR⟩:=intermediate_value_Icc' (show (675/1000:ℝ)≤676/1000 by norm_num) cont.continuousOn
    (show 0∈Icc (cubic .upper (676/1000)) (cubic .upper (675/1000)) by constructor <;> norm_num [cubic])
  obtain ⟨c,cB,cR⟩:=intermediate_value_Icc (show (879/1000:ℝ)≤880/1000 by norm_num) cont.continuousOn
    (show 0∈Icc (cubic .upper (879/1000)) (cubic .upper (880/1000)) by constructor <;> norm_num [cubic])
  let v:Fin 4→ℝ:=![1,a,b,c]
  have sep (i j:Fin 4) (E:v i=v j):i=j := by
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [v] at E;linarith only [E,aB.1,aB.2,bB.1,bB.2,cB.1,cB.2])
  refine ⟨⟨v,sep,?_,?_⟩⟩
  · intro i;fin_cases i <;> simp [v] <;> constructor <;> linarith only [aB.1,aB.2,bB.1,bB.2,cB.1,cB.2]
  · intro i;rw [split];fin_cases i <;> simp [v,edge,aR,bR,cR]
theorem exists_nodes (s:End) : Nonempty (Nodes s) := by cases s <;> first | exact lower_nodes | exact upper_nodes
#print axioms exists_nodes
end
end AdS4CFT3.MellinMixedKKRadauSevenSupport
