(* seat P (           , on loan to             )             AN ORIG TWIN, A DRAFT, NEVER COMPILED: the staged form-A text                            re-pathed by tool (names moved under Orig: 4) *)
(*        (seat of             )           , A LABELLED TRIAL in F/trial/tc2 (the dsk_blk carrier for the driver's
   arm 4;             's word B2, step 1): BlkLift.blk_keep at THE instance (z_stepD_allP / zkillD_defP /
   zkillD_infP), for EVERY arm: the MIRROR of BudConc.
   - [blk_keep_nd]: the arms that file no def stream (BudConc.bud_nd: info, compress, uncompress, the inflate arms,
     end, checksum, mutate 27), by the budget's own KR_op lemmas and BlkKeepD.KR_dblk;
   - [blk_keep_df]: the deflate arms that need no stream fact for dblk: def_new 3, tune 5, getdict 7, header 8,
     prime 9, query 11, copy 12 (BlkKeepOps);
   - [blk_keep_13], [blk_keep_push], [blk_keep_params], [blk_keep_setdict]: the arms whose block-boundary row needs
     the slot's dsk_rdi: with the stream facts [PSd] (BlkKeepPs). Set-dictionary 6 is one of them here, where the
     budget keeps it with no stream fact.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslZlibD ZArmsD ZArmsGen ArmSpec VmRep BudKeepD BudKeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudKeepB BudKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudConc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BlkKeepPs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export BlkLift.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

(** a KR program keeps dblk *)
Lemma tall_of_KR_blk : forall (m : MD PState bptr zt zobj Z) d s, KR m -> dblk d ->
  tall (fun p : (Z * DS) * PState => dblk (snd (fst p))) (m d s).
Proof. intros m d s H KD. exact (KR_dblk m H d s KD). Qed.

(** the arms that file no def stream *)
Theorem blk_keep_nd : forall zsd zsi k, bud_nd k = true ->
  blk_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi (fun _ => True) k.
Proof.
  intros zsd zsi k Hk d s B _ _ _ _ KD. apply tall_of_KR_blk; [| exact KD].
  cbn [dtD_step zlib_targetDP zlib_targetD z_stepD].
  destruct (N.eqb_spec k 27) as [->|N27].
  - cbn -[op_mutateD]. unfold zkillD_defP, zkillD_infP.
    rewrite <- (op_mutate_hand raw_malloc raw_free ps_so set_so_ps). exact (KR_op27 raw_malloc raw_free ps_so set_so_ps).
  - unfold z_stepD_allP.
    destruct k as [|p]; [exact (KR_op0 raw_malloc raw_free ps_so set_so_ps)|].
    repeat (destruct p as [p|p|]; try discriminate Hk);
      first [ exact (KR_op1 raw_malloc raw_free ps_so set_so_ps) | exact (KR_op2 raw_malloc raw_free ps_so set_so_ps)
            | exact (KR_op14 raw_malloc raw_free ps_so set_so_ps) | exact (KR_op15 raw_malloc raw_free ps_so set_so_ps)
            | exact (KR_op16 raw_malloc raw_free ps_so set_so_ps) | exact (KR_op17 raw_malloc raw_free ps_so set_so_ps)
            | exact (KR_op18 raw_malloc raw_free ps_so set_so_ps) | exact (KR_op19 raw_malloc raw_free ps_so set_so_ps)
            | exact (KR_op20 raw_malloc raw_free ps_so set_so_ps) | exact (KR_op21 raw_malloc raw_free ps_so set_so_ps)
            | exact (KR_op22 raw_malloc raw_free ps_so set_so_ps) | exact (KR_op23 raw_malloc raw_free ps_so set_so_ps)
            | exact (KR_op24 raw_malloc raw_free ps_so set_so_ps) | exact (KR_op25 raw_malloc raw_free ps_so set_so_ps)
            | exact (KR_op26 raw_malloc raw_free ps_so set_so_ps) | (exfalso; apply N27; reflexivity) ].
Qed.

(** arm 27 alone (the spine's mutate lift) *)
Theorem blk_keep_mut : forall zsd zsi, blk_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi (fun _ => True) 27%N.
Proof. intros zsd zsi. apply blk_keep_nd. reflexivity. Qed.

(** the deflate arms that need no stream fact for dblk (BlkKeepOps): def_new, tune, getdict, header, prime, query,
    copy. Set-dictionary (6) is NOT one of them (its row needs dsk_rdi): blk_keep_setdict below *)
Definition blk_df (k : N) : bool :=
  match k with
  | 3%N | 5%N | 7%N | 8%N | 9%N | 11%N | 12%N => true
  | _ => false
  end.

Theorem blk_keep_df : forall zsd zsi k, blk_df k = true ->
  blk_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi (fun _ => True) k.
Proof.
  intros zsd zsi k Hk d s B _ _ _ _ KD.
  cbn [dtD_step zlib_targetDP zlib_targetD z_stepD].
  destruct (N.eqb_spec k 27) as [->|N27]; [discriminate Hk|]. unfold z_stepD_allP.
  destruct k as [|p]; [discriminate Hk|].
  repeat (destruct p as [p|p|]; try discriminate Hk);
    first [ exact (kk_op3 raw_malloc raw_free ps_so set_so_ps d s KD)
          | exact (kk_op5 raw_malloc raw_free ps_so set_so_ps d s KD)
          | exact (kk_op7 raw_malloc raw_free ps_so set_so_ps d s KD)
          | exact (kk_op8 raw_malloc raw_free ps_so set_so_ps d s KD)
          | exact (kk_op9 raw_malloc raw_free ps_so set_so_ps d s KD)
          | exact (kk_op11 raw_malloc raw_free ps_so set_so_ps d s KD)
          | exact (kk_op12 raw_malloc raw_free ps_so set_so_ps d s KD) ].
Qed.

(** reset 13: with the stream facts [PSd] (BlkKeepPs.kk_op13) *)
Theorem blk_keep_13 : forall zsd zsi, blk_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi PSd 13%N.
Proof.
  intros zsd zsi d s B HB DI PS BD KD.
  change (dtD_step (zlib_targetDP z_stepD_allP zkillD_defP zkillD_infP zsd zsi) 13%N d s)
    with (z_stepD_all raw_malloc raw_free ps_so set_so_ps 13%N d s).
  apply (kk_op13 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
Qed.

(** push 10 *)
Theorem blk_keep_push : forall zsd zsi, blk_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi PSd 10%N.
Proof.
  intros zsd zsi d s B HB DI PS BD KD.
  change (dtD_step (zlib_targetDP z_stepD_allP zkillD_defP zkillD_infP zsd zsi) 10%N d s)
    with (z_stepD_all raw_malloc raw_free ps_so set_so_ps 10%N d s).
  apply (kk_op10 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
Qed.

(** params 4: THE ARM THE CARRIER IS FOR *)
Theorem blk_keep_params : forall zsd zsi, blk_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi PSd 4%N.
Proof.
  intros zsd zsi d s B HB DI PS BD KD.
  change (dtD_step (zlib_targetDP z_stepD_allP zkillD_defP zkillD_infP zsd zsi) 4%N d s)
    with (z_stepD_all raw_malloc raw_free ps_so set_so_ps 4%N d s).
  apply (kk_op4 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
Qed.

(** set-dictionary 6 *)
Theorem blk_keep_setdict : forall zsd zsi, blk_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi PSd 6%N.
Proof.
  intros zsd zsi d s B HB DI PS BD KD.
  change (dtD_step (zlib_targetDP z_stepD_allP zkillD_defP zkillD_infP zsd zsi) 6%N d s)
    with (z_stepD_all raw_malloc raw_free ps_so set_so_ps 6%N d s).
  apply (kk_op6 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
Qed.
