(*           (J3, the model side of the ASan top:           item 3; r1           , from the 10-30 trial in e1/envuni):
   the side-2 obligations of DslSpec.RSimD (the two-sided lockstep runner) when side 1 is Part D's plain program
   (Spec.PState over mallocng) and side 2 is the ASan program (DUA.ModelA.PStateA over the ASan allocator model).
   STATEMENTS ONLY, as Definitions of Props over two parameters, side 2's ownership [OWN_A] and its capacity premise
   [RXcap_A] (their instance: DUA/OwnA):
   - [RXP_A]: EquivD.RXP with OWN_A on side 2. OWN_A takes the owned blocks WITH their request sizes (the triples' third
     component), so a capacity argument can count them;
   - [own_a_laws]: what RSimD's HXget / HXset / HXperm / HXmodels need of OWN_A (mallocng's: EquivD.OWN_minv / OWN_fds);
   - [malloc_pairQ_A_stmt] / [free_pair_A_stmt]: RSimD's HM / HF at this instance. HM carries RXcap_A, in the form
                  ruled for RSimD (10-30       , `HM : .. -> RXcap X n -> ..`); the RSimD edit itself is note j3plan's.
   With these, every arm lockstep fact Part D proves through the generic <arm>_R theorems instantiates at side 2. *)
From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe Stdio StepB KEv RSim PTotal AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ModelX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require Import PhiPA.
Import ListNotations.
Open Scope Z_scope.

Section PairA. Context {rc : runConstT}.
Variable RESV : list (Z * Z).
(** side 2's ownership of live ASan blocks (each with its request size), over the ASan program state and the kernel
    model *)
Variable OWN_A : list (aptr * Z) -> PStateA -> Model -> Prop.
(** side 2's capacity premise for a malloc of [n] bytes while the paired blocks [X] are live (RSimD's RXcap) *)
Variable RXcap_A : list (bptr * aptr * Z) -> Z -> Prop.

Definition triple_A : Type := (bptr * aptr * Z)%type.
Definition pXA (X : list triple_A) : list bptr := map (fun b => fst (fst b)) X.
Definition qXA (X : list triple_A) : list (aptr * Z) := map (fun b => (snd (fst b), snd b)) X.

(** THE relation between allocator calls (EquivD.RXP's shape): each side owns its projection of the paired blocks,
    the stdout models agree, the fd tables and file systems agree *)
Definition RXP_A (X : list triple_A) : PState -> Model -> PStateA -> Model -> Prop := fun s1 mo1 s2 mo2 =>
  OWN (pXA X) (fun _ _ => True) s1 mo1 /\ OWN_A (qXA X) s2 mo2
  /\ ps_so s1 = psa_so s2 /\ m_fds mo1 = m_fds mo2 /\ m_fsys mo1 = m_fsys mo2.
(*                        m_fsys (image and working folder), as EquivD.RXP: RSimD's models law asks it *)

(** the three laws of OWN_A that RSimD's relation laws need *)
Definition own_a_laws : Prop :=
  (forall X s mo, OWN_A X s mo -> minv (ModelX.strip mo) /\ m_halted mo = None)
  /\ (forall X s mo v, OWN_A X s mo -> OWN_A X (set_so_psa v s) mo)
  /\ (forall X Y s mo, Permutation X Y -> OWN_A X s mo -> OWN_A Y s mo).

#[local] Notation rsimPA := (rsim nstep nstep nexit nexit PhiP PhiPA).

(** RSimD's HM at this instance: under the capacity premise a malloc pair is never refused on either side and joins X *)
Definition malloc_pairQ_A_stmt : Prop :=
  forall X n, 0 <= n <= REQMAXD -> RXcap_A X n -> rsimPA (RXP_A X) (raw_malloc n) (amallocD RESV n) (QM RXP_A X n).

(** RSimD's HF at this instance: a free of a paired block on both sides drops it from X *)
Definition free_pair_A_stmt : Prop :=
  forall X p q n, rsimPA (RXP_A ((p, q, n) :: X)) (raw_free p) (afreeD q) (fun _ _ => RXP_A X).
End PairA.
