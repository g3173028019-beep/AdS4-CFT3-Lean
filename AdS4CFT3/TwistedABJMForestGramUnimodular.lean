import AdS4CFT3.TwistedABJMForestSignedGram
/-! # Exact unimodularity of the genuine signed forest edge Gram
Each alternating path has cross block I−shift. Its determinant
is one, and swapping the two edge families turns the signed Gram
into a block diagonal matrix. Therefore the local signed Gram
determinant has square one in either orientation. The global
determinant factors over the actual component fibers, including
empty-edge isolated vertices. This removes the last abstract
matrix coefficient from the compact forest weight. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Complex Finset Matrix

theorem local_chain_gram_det_square(m:ℕ):
    (OddChain.incidenceDifference m*OddChain.incidenceSum m).det^2=1:=by
  rw [OddChain.edge_gram_blocks]
  let A:=OddChain.crossGram m
  let G:=Matrix.fromBlocks 0 A Aᵀ 0
  let W:=Matrix.fromBlocks (0:Matrix (Fin m) (Fin m) ℂ) (1:Matrix (Fin m) (Fin m) ℂ) (1:Matrix (Fin m) (Fin m) ℂ) (0:Matrix (Fin m) (Fin m) ℂ)
  have WW:W*W=1:=by
    unfold W
    rw [Matrix.fromBlocks_multiply]
    simp
  have GW:G*W=Matrix.fromBlocks A 0 0 Aᵀ:=by
    unfold G W
    rw [Matrix.fromBlocks_multiply]
    simp
  have E:W.det*W.det=1:=by
    rw [←det_mul,WW,det_one]
  have F:G.det*W.det=1:=by
    rw [←det_mul,GW,det_fromBlocks_zero₂₁,det_transpose]
    unfold A
    rw [OddChain.crossGram_det,mul_one]
  change G.det^2=1
  calc
    _=G.det^2*(W.det*W.det):=by rw [E,mul_one]
    _=(G.det*W.det)^2:=by ring
    _=1:=by rw [F,one_pow]

namespace Shape
variable {C:Type*}[Fintype C](S:Shape C)

theorem localGram_det_square(c:C):(S.localGram c).det^2=1:=by
  unfold localGram
  by_cases H:S.excess c=.left
  · simp only [if_pos H]
    exact local_chain_gram_det_square _
  · simp only [if_neg H,det_neg,mul_pow,←pow_mul]
    rw [show Fintype.card (OddChain.ChainEdges (S.halfLength c))*2=2*Fintype.card (OddChain.ChainEdges (S.halfLength c)) by omega,
      pow_mul,show (-1:ℂ)^2=1 by norm_num,one_pow,one_mul]
    exact local_chain_gram_det_square _

def componentNumber(c:C):Fin (Fintype.card C):=Fintype.equivFin C c
def blockNumber(e:S.EdgeVertices):Fin (Fintype.card C):=componentNumber e.1

theorem gram_block_triangular:Matrix.BlockTriangular S.signedGram S.blockNumber:=by
  intro i j H
  apply S.gram_cross_components_zero
  intro E
  have Z:S.blockNumber i=S.blockNumber j:=congrArg componentNumber E
  exact (ne_of_lt H) Z.symm

def edgeFiberEquiv(c:C):OddChain.ChainEdges (S.halfLength c)≃{e:S.EdgeVertices//S.blockNumber e=componentNumber c} where
  toFun j:=⟨⟨c,j⟩,rfl⟩
  invFun e:=by
    have H:e.val.1=c:=(Fintype.equivFin C).injective e.property
    exact H ▸ e.val.2
  left_inv j:=rfl
  right_inv e:=by
    rcases e with ⟨⟨d,j⟩,h⟩
    have H:d=c:=(Fintype.equivFin C).injective h
    subst d
    rfl

theorem block_det_eq_local(c:C):(S.signedGram.toSquareBlock S.blockNumber (componentNumber c)).det=(S.localGram c).det:=by
  have E:(S.signedGram.toSquareBlock S.blockNumber (componentNumber c)).submatrix
      (S.edgeFiberEquiv c) (S.edgeFiberEquiv c)=S.localGram c:=by
    ext i j
    change S.signedGram ⟨c,i⟩ ⟨c,j⟩=S.localGram c i j
    exact S.signedGram_local_entry c i j
  rw [←E,det_submatrix_equiv_self]

theorem forest_gram_det_factors:S.signedGram.det=∏c:C,(S.localGram c).det:=by
  rw [S.gram_block_triangular.det_fintype]
  have H:=Equiv.prod_comp (Fintype.equivFin C)
    (fun q:Fin (Fintype.card C)=>(S.signedGram.toSquareBlock S.blockNumber q).det)
  rw [←H]
  apply prod_congr rfl;intro c hc
  exact S.block_det_eq_local c

theorem forest_gram_det_square:S.signedGram.det^2=1:=by
  rw [S.forest_gram_det_factors,←prod_pow]
  simp only [S.localGram_det_square,prod_const,one_pow]

#print axioms forest_gram_det_factors
#print axioms forest_gram_det_square
end Shape
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

