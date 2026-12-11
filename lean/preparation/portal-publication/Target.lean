import Mathlib

/-- Incidence lists for a finite multigraph. Orientations only record endpoints.
Distinct edge IDs can share endpoints, and the two endpoints may coincide. -/
structure GangulyForestCycleObstruction.Graph (V E : Type*) where
  source : E → V
  target : E → V

abbrev GangulyForestCycleObstruction.Marking (E : Type*) := E → Option Bool

/-- The spanning subgraph forgets the signs and retains each selected edge ID. -/
def GangulyForestCycleObstruction.selected {E : Type*} [Fintype E]
    (s : GangulyForestCycleObstruction.Marking E) : Finset E :=
  Finset.univ.filter fun e => (s e).isSome

/-- Two vertices are in the same component exactly if no cut separates them. -/
def GangulyForestCycleObstruction.Joined {V E : Type*}
    (G : GangulyForestCycleObstruction.Graph V E) (S : Finset E) (v w : V) : Prop :=
  ∀ side : V → Bool,
    (∀ e ∈ S, side (G.source e) = side (G.target e)) → side v = side w

instance GangulyForestCycleObstruction.joinedDecidable {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyForestCycleObstruction.Graph V E) (S : Finset E) (v w : V) :
    Decidable (GangulyForestCycleObstruction.Joined G S v w) := by
  unfold GangulyForestCycleObstruction.Joined
  infer_instance

def GangulyForestCycleObstruction.componentVertices {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyForestCycleObstruction.Graph V E) (S : Finset E) (v : V) : Finset V :=
  Finset.univ.filter (GangulyForestCycleObstruction.Joined G S v)

def GangulyForestCycleObstruction.componentEdges {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyForestCycleObstruction.Graph V E) (S : Finset E) (v : V) : Finset E :=
  S.filter fun e => GangulyForestCycleObstruction.Joined G S v (G.source e)

def GangulyForestCycleObstruction.incidentVertices {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyForestCycleObstruction.Graph V E) (S : Finset E) : Finset V :=
  Finset.univ.filter fun v => ∃ e ∈ S, G.source e = v ∨ G.target e = v

def GangulyForestCycleObstruction.degree {V E : Type*} [DecidableEq V]
    (G : GangulyForestCycleObstruction.Graph V E) (S : Finset E) (v : V) : ℕ :=
  (S.filter fun e => G.source e = v).card + (S.filter fun e => G.target e = v).card

def GangulyForestCycleObstruction.IsCycle {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyForestCycleObstruction.Graph V E) (S : Finset E) : Prop :=
  S.Nonempty ∧
    (∀ v ∈ GangulyForestCycleObstruction.incidentVertices G S,
      GangulyForestCycleObstruction.degree G S v = 2) ∧
    (∀ v ∈ GangulyForestCycleObstruction.incidentVertices G S,
      ∀ w ∈ GangulyForestCycleObstruction.incidentVertices G S,
        GangulyForestCycleObstruction.Joined G S v w)

instance GangulyForestCycleObstruction.cycleDecidable {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyForestCycleObstruction.Graph V E) (S : Finset E) :
    Decidable (GangulyForestCycleObstruction.IsCycle G S) := by
  unfold GangulyForestCycleObstruction.IsCycle
  infer_instance

def GangulyForestCycleObstruction.componentCycles {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyForestCycleObstruction.Graph V E) (S : Finset E) (v : V) :
    Finset (Finset E) :=
  (GangulyForestCycleObstruction.componentEdges G S v).powerset.filter
    (GangulyForestCycleObstruction.IsCycle G)

def GangulyForestCycleObstruction.Good {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : GangulyForestCycleObstruction.Graph V E)
    (s : GangulyForestCycleObstruction.Marking E) (v : V) : Prop :=
  let S := GangulyForestCycleObstruction.selected s
  let C := GangulyForestCycleObstruction.componentCycles G S v
  let nv := (GangulyForestCycleObstruction.componentVertices G S v).card
  let ne := (GangulyForestCycleObstruction.componentEdges G S v).card
  (ne + 1 = nv ∧ C = ∅) ∨
    (ne = nv ∧ C.card = 1 ∧ ∀ cycle ∈ C, (cycle.filter fun e => s e = some true).card % 2 = 1)

def GangulyForestCycleObstruction.Chow {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : GangulyForestCycleObstruction.Graph V E)
    (s : GangulyForestCycleObstruction.Marking E) : Prop :=
  ∀ v, GangulyForestCycleObstruction.Good G s v

/-- The rank of the graphical symplectic matroid is the largest good size. -/
def GangulyForestCycleObstruction.ChowRank {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : GangulyForestCycleObstruction.Graph V E) (k : ℕ) : Prop :=
  (∃ s : GangulyForestCycleObstruction.Marking E,
    GangulyForestCycleObstruction.Chow G s ∧ (GangulyForestCycleObstruction.selected s).card = k) ∧
    ∀ s : GangulyForestCycleObstruction.Marking E,
      GangulyForestCycleObstruction.Chow G s → (GangulyForestCycleObstruction.selected s).card ≤ k

/-- Assemble the signed subset from distinct edge IDs and their chosen marks. -/
def GangulyForestCycleObstruction.fromColumns {E : Type*} [DecidableEq E] {k : ℕ}
    (e : Fin k → E) (m : Fin k → Bool) : GangulyForestCycleObstruction.Marking E :=
  fun a =>
    if ∃ i, e i = a ∧ m i = true then some true
    else if ∃ i, e i = a then some false
    else none

abbrev GangulyForestCycleObstruction.PairedMatrix {E : Type*} (F : Type*) (k : ℕ) :=
  Matrix (Fin k) (E × Bool) F

def GangulyForestCycleObstruction.selectedMatrix {E : Type*} (F : Type*) {k : ℕ}
    (H : GangulyForestCycleObstruction.PairedMatrix (E := E) F k)
    (e : Fin k → E) (m : Fin k → Bool) : Matrix (Fin k) (Fin k) F :=
  fun r i => H r (e i, m i)

/-- The entries of XZᵀ - ZXᵀ vanish. -/
def GangulyForestCycleObstruction.Isotropic {E : Type*} [Fintype E] (F : Type*) [Field F] {k : ℕ}
    (H : GangulyForestCycleObstruction.PairedMatrix (E := E) F k) : Prop :=
  ∀ i j, ((Finset.univ : Finset E).sum fun e =>
    H i (e, false) * H j (e, true) - H i (e, true) * H j (e, false)) = 0

/-- Definition 2.9, with admissible column sets listed in an arbitrary order. -/
structure GangulyForestCycleObstruction.Represents {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (F : Type*) [Field F]
    (G : GangulyForestCycleObstruction.Graph V E) (k : ℕ)
    (H : GangulyForestCycleObstruction.PairedMatrix (E := E) F k) : Prop where
  rowRank : LinearIndependent F H
  isotropic : GangulyForestCycleObstruction.Isotropic F H
  bases : ∀ (e : Fin k → E) (m : Fin k → Bool), Function.Injective e →
    ((GangulyForestCycleObstruction.selectedMatrix F H e m).det ≠ 0 ↔
      GangulyForestCycleObstruction.Chow G (GangulyForestCycleObstruction.fromColumns e m))

def GangulyForestCycleObstruction.Representable {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (F : Type*) [Field F]
    (G : GangulyForestCycleObstruction.Graph V E) : Prop :=
  ∃ k, GangulyForestCycleObstruction.ChowRank G k ∧
    ∃ H : GangulyForestCycleObstruction.PairedMatrix (E := E) F k,
      GangulyForestCycleObstruction.Represents F G k H

def GangulyForestCycleObstruction.IsForest {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyForestCycleObstruction.Graph V E) (P : Finset E) : Prop :=
  ∀ C : Finset E, C ⊆ P → ¬ GangulyForestCycleObstruction.IsCycle G C

/-- The vertices of the contraction are labelled by a surjective component map.
Only the identifiers of uncontracted edges remain. -/
def GangulyForestCycleObstruction.contract {V W E : Type*}
    (G : GangulyForestCycleObstruction.Graph V E) (P : Finset E) (q : V → W) :
    GangulyForestCycleObstruction.Graph W { e : E // e ∉ P } :=
  ⟨fun e => q (G.source e.val), fun e => q (G.target e.val)⟩

def GangulyForestCycleObstruction.IsLinkingCycle {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyForestCycleObstruction.Graph V E) (C₁ C₂ Q : Finset E) : Prop :=
  GangulyForestCycleObstruction.IsCycle G Q ∧ ¬ Disjoint Q C₁ ∧ ¬ Disjoint Q C₂

def GangulyForestCycleObstruction.IsRigidPair {V E : Type*} [Fintype V] [DecidableEq V]
    (G : GangulyForestCycleObstruction.Graph V E) (C₁ C₂ : Finset E) : Prop :=
  let V₁ := GangulyForestCycleObstruction.incidentVertices G C₁
  let V₂ := GangulyForestCycleObstruction.incidentVertices G C₂
  let inCore (v : V) : Prop := ∀ Q : Finset E,
    GangulyForestCycleObstruction.IsLinkingCycle G C₁ C₂ Q →
      v ∈ GangulyForestCycleObstruction.incidentVertices G Q
  GangulyForestCycleObstruction.IsCycle G C₁ ∧
    GangulyForestCycleObstruction.IsCycle G C₂ ∧
    (C₁.card = 2 ∨ C₁.card = 3) ∧ (C₂.card = 2 ∨ C₂.card = 3) ∧
    Disjoint V₁ V₂ ∧
    (∃ Q : Finset E, GangulyForestCycleObstruction.IsLinkingCycle G C₁ C₂ Q) ∧
    ((∀ v, inCore v → v ∈ V₁) ∨ (∀ v, inCore v → v ∈ V₂))

/-- The second sentence of Ganguly's Question Nine Point One. -/
def wishpool_target_prop : Prop :=
  ∀ (K : Type*) [Field K] [CharP K 2], Nonempty (Fin 8 ↪ K) →
    ∀ (n m : ℕ) (G : GangulyForestCycleObstruction.Graph (Fin n) (Fin m)),
      ¬ GangulyForestCycleObstruction.Representable K G →
        ∃ (P : Finset (Fin m)), GangulyForestCycleObstruction.IsForest G P ∧
          ∃ (k : ℕ) (q : Fin n → Fin k),
            Function.Surjective q ∧
              (∀ v w, q v = q w ↔ GangulyForestCycleObstruction.Joined G P v w) ∧
              (∃ C₁ C₂, GangulyForestCycleObstruction.IsRigidPair
                (GangulyForestCycleObstruction.contract G P q) C₁ C₂)
