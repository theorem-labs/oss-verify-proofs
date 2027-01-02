(*        (seat of             )           , A LABELLED TRIAL in F/trial/tc2 (the dsk_blk carrier for the driver's
   arm 4;             's word B2, step 1): the model-level tools for [BlkDef.dblk] over the D-programs: the MIRROR of
   BudKeepD's three dbud lemmas (dbud_hrel, dbud_set, KR_dbud), with BudKeepD's own logic reused as it stands ([dT],
   [hrel], [KH], [KR] are not about the budget).
   - [dblk_hrel]: a state whose def payloads all come from d keeps d's dblk;
   - [dblk_set]: filing an entry keeps dblk when a def payload it files has dsk_blk;
   - [dblk_set_nondef]: filing a non-def entry (or clearing a slot) keeps dblk;
   - [KR_dblk]: a KR program keeps dblk.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD DslZlibD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export BlkDef.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section BlkLogic.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).

  (** every def payload of d' is one of d: d' keeps d's dblk *)
  Lemma dblk_hrel : forall (d d' : DS), dblk d -> hrel d d' -> dblk d'.
  Proof. intros d d' H R i z ds E. destruct (R i z ds E) as [j Ej]. exact (H j z ds Ej). Qed.

  (** filing an entry: a def payload it files has dsk_blk *)
  Lemma dblk_set : forall (d : DS) i e, dblk d ->
    (forall z ds, h_p e = Some (ZO_def z ds) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk ds) ->
    dblk (sd_h d (set_nthN i (d_h d) e)).
  Proof.
    intros d i e H He j z ds Hs. destruct d. cbn in Hs.
    destruct (nthN_set_nthN_cases d_h i j e h_empty) as [E|E]; rewrite E in Hs; [exact (He z ds Hs)| exact (H j z ds Hs)].
  Qed.

  (** filing a non-def entry (or clearing a slot) *)
  Lemma dblk_set_nondef : forall (d : DS) i e, dblk d -> (forall z ds, h_p e <> Some (ZO_def z ds)) ->
    dblk (sd_h d (set_nthN i (d_h d) e)).
  Proof.
    intros d i e H Ne. apply dblk_set; [exact H|]. intros z ds E. exfalso. exact (Ne z ds E).
  Qed.

  (** a KR program keeps dblk *)
  Lemma KR_dblk : forall {A} (m : MD A), KR m -> dT dblk m (fun _ => dblk).
  Proof.
    intros A m H. apply dT_at. intros d0 B0. eapply dT_conseq; [exact (H d0)| intros d ->; apply hrel_refl|].
    intros a d R. exact (dblk_hrel d0 d B0 R).
  Qed.
End BlkLogic.
