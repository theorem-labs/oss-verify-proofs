(*        (seat of             )           , A LABELLED TRIAL in F/trial/tc2 (the dsk_blk carrier for the driver's
   arm 4;             's word B2, step 1): the image-free keep statement the lifts will take as their SECOND keep
   premise: the MIRROR of BudLift.bud_keep for [BlkDef.dblk]. [blk_keep PS k]: arm k's MODEL program keeps dblk,
   given the per-stream facts [PS] the memory relation provides AND the budget the arm has at its entry (the lift
   holds both conjuncts of bud_pre; the arms whose block-boundary row needs the slot's dsk_rdi walk under the
   budget's own precondition: BlkKeepPs). There is no frame arithmetic: the post is dblk itself.
   A NEW standalone text; no existing text is touched. No open proof and no assumed statement. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export BlkDef.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

(** two model-level facts about every leaf, as one (edition 2 of this text: for the lifts, which conjoin the budget's
    keep and dblk's to the machine post by BudLift.implM_tall_and; the proof is BudKeepC.tall_and's) *)
Lemma tall_and2 : forall {R} (P Q : R -> Prop) (t : itree node (exc R)),
  tall P t -> tall Q t -> tall (fun r => P r /\ Q r) t.
Proof. induction t as [[|r]|n k IH]; cbn; intros HP HQ; auto. Qed.

Section BlkLift.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.

  (** arm k's MODEL program keeps dblk ([PS]: fun _ => True for every arm but params, set-dictionary, push, reset) *)
  Definition blk_keep (PS : DS -> Prop) (k : N) : Prop :=
    forall (d : DS) (s : PState) (B : Z), BUD_F <= B -> dinv d -> PS d -> dbud B d -> dblk d ->
      tall (fun p : (Z * DS) * PState => dblk (snd (fst p)))
           (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) k d s).
End BlkLift.
