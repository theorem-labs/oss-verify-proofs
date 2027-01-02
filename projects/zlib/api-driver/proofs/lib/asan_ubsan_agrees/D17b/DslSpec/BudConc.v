(*         (C, the arm budget;                    ): BudLift.bud_keep at THE instance (ZArmsModel's ZSTEP / ZKD / ZKI =
   z_stepD_allP / zkillD_defP / zkillD_infP; the serializers do not enter) for the arms that file no def stream
   (the BudKeepA.KR_op lemmas): info, compress, uncompress, the inflate arms 14 .. 24, end, checksum and mutate (k = 27, the
   spine's op_mutateD with the concrete destructors). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudKeepD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudKeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudKeepB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export BudLift.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

(** a KR program keeps every budget, one frame up *)
Lemma tall_of_KR : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj Z) d s B, KR m -> dbud B d ->
  tall (fun p : (Z * DS) * PState => dbud (B + BUD_W) (snd (fst p))) (m d s).
Proof.
  intros m d s B H BD. eapply tall_mono; [exact (KR_dbud m B H d s BD)|]. cbn. intros p Hp.
  eapply dbud_mono; [exact Hp| unfold BUD_W; lia].
Qed.

(** the arms that file no def stream *)
Definition bud_nd (k : N) : bool :=
  match k with
  | 0%N | 1%N | 2%N | 14%N | 15%N | 16%N | 17%N | 18%N | 19%N | 20%N | 21%N | 22%N | 23%N | 24%N | 25%N | 26%N
  | 27%N => true
  | _ => false
  end.

Theorem bud_keep_nd : forall zsd zsi k, bud_nd k = true ->
  bud_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi (fun _ => True) k.
Proof.
  intros zsd zsi k Hk d s B _ _ _ BD. apply tall_of_KR; [| exact BD].
  cbn [dtD_step zlib_targetDP zlib_targetD z_stepD].
  destruct (N.eqb_spec k 27) as [->|N27].
  - cbn -[op_mutateD]. unfold zkillD_defP, zkillD_infP.
    rewrite <- (op_mutate_hand raw_malloc raw_free ps_so set_so_ps). exact (KR_op27 raw_malloc raw_free ps_so set_so_ps).
  - unfold z_stepD_allP.
    destruct k as [|p]; [exact (KR_op0 raw_malloc raw_free ps_so set_so_ps)|].
    (*                        (               , P2 base speed;          's lead; proof-only): each case's arm number is a
       literal in its goal; dispatch on it (the first [...] tried the exact's in order, each failure a conversion) *)
    repeat (destruct p as [p|p|]; try discriminate Hk);
      lazymatch goal with
      | |- context [Npos 1] => exact (KR_op1 raw_malloc raw_free ps_so set_so_ps)
      | |- context [Npos 2] => exact (KR_op2 raw_malloc raw_free ps_so set_so_ps)
      | |- context [Npos 14] => exact (KR_op14 raw_malloc raw_free ps_so set_so_ps)
      | |- context [Npos 15] => exact (KR_op15 raw_malloc raw_free ps_so set_so_ps)
      | |- context [Npos 16] => exact (KR_op16 raw_malloc raw_free ps_so set_so_ps)
      | |- context [Npos 17] => exact (KR_op17 raw_malloc raw_free ps_so set_so_ps)
      | |- context [Npos 18] => exact (KR_op18 raw_malloc raw_free ps_so set_so_ps)
      | |- context [Npos 19] => exact (KR_op19 raw_malloc raw_free ps_so set_so_ps)
      | |- context [Npos 20] => exact (KR_op20 raw_malloc raw_free ps_so set_so_ps)
      | |- context [Npos 21] => exact (KR_op21 raw_malloc raw_free ps_so set_so_ps)
      | |- context [Npos 22] => exact (KR_op22 raw_malloc raw_free ps_so set_so_ps)
      | |- context [Npos 23] => exact (KR_op23 raw_malloc raw_free ps_so set_so_ps)
      | |- context [Npos 24] => exact (KR_op24 raw_malloc raw_free ps_so set_so_ps)
      | |- context [Npos 25] => exact (KR_op25 raw_malloc raw_free ps_so set_so_ps)
      | |- context [Npos 26] => exact (KR_op26 raw_malloc raw_free ps_so set_so_ps)
      | |- _ => exfalso; apply N27; reflexivity
      end.
Qed.

(** arm 27 alone (the spine's mutate lift) *)
Theorem bud_keep_mut : forall zsd zsi, bud_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi (fun _ => True) 27%N.
Proof. intros zsd zsi. apply bud_keep_nd. reflexivity. Qed.

(** the deflate arms that need no stream fact (BudKeepB): def_new, tune, setdict, getdict, header, prime, query, copy.
    zlib 1.4 (      ,           ): reset (13) is no longer one of them: 1.4's deflateResetKeep sets block_start to the
    unsigned-word read of strstart, so its measure is 0 only for a stream whose strstart is a u32, a stream fact
    ([PSd], as push and params; bud_keep_13 below) *)
Definition bud_df (k : N) : bool :=
  match k with
  | 3%N | 5%N | 6%N | 7%N | 8%N | 9%N | 11%N | 12%N => true
  | _ => false
  end.

Theorem bud_keep_df : forall zsd zsi k, bud_df k = true ->
  bud_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi (fun _ => True) k.
Proof.
  intros zsd zsi k Hk d s B HB _ _ BD.
  assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
  cbn [dtD_step zlib_targetDP zlib_targetD z_stepD].
  destruct (N.eqb_spec k 27) as [->|N27]; [discriminate Hk|]. unfold z_stepD_allP.
  destruct k as [|p]; [discriminate Hk|].
  (*                        (               , P2 base speed;          's lead; proof-only): dispatch on the case's arm
     number (the first [...] tried the exact's in order, each failure a conversion: 11.9 s cold) *)
  repeat (destruct p as [p|p|]; try discriminate Hk);
    lazymatch goal with
    | |- context [Npos 3] => exact (kb_op3 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    | |- context [Npos 5] => exact (kb_op5 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    | |- context [Npos 6] => exact (kb_op6 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    | |- context [Npos 7] => exact (kb_op7 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    | |- context [Npos 8] => exact (kb_op8 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    | |- context [Npos 9] => exact (kb_op9 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    | |- context [Npos 11] => exact (kb_op11 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    | |- context [Npos 12] => exact (kb_op12 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    end.
Qed.

(** arm 13 alone (A13's lift).  zlib 1.4 (      ,           ): with the stream facts [PSd] (BudKeepC.kb_op13), where
    1.3.1 needed none; its citers pass the memory relation's PSd (ZdBudLiftU.MPS_U / ZdBudLiftP.MPS_P) as push does *)
Theorem bud_keep_13 : forall zsd zsi, bud_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi PSd 13%N.
Proof.
  intros zsd zsi d s B HB DI PS BD.
  change (dtD_step (zlib_targetDP z_stepD_allP zkillD_defP zkillD_infP zsd zsi) 13%N d s)
    with (z_stepD_all raw_malloc raw_free ps_so set_so_ps 13%N d s).
  apply (kb_op13 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]].
Qed.

(** push (BudKeepC): every def slot's stream has its facts ([PSd], from the memory relation); the byte facts come
    from dinv *)
Theorem bud_keep_push : forall zsd zsi, bud_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi PSd 10%N.
Proof.
  intros zsd zsi d s B HB DI PS BD.
  change (dtD_step (zlib_targetDP z_stepD_allP zkillD_defP zkillD_infP zsd zsi) 10%N d s)
    with (z_stepD_all raw_malloc raw_free ps_so set_so_ps 10%N d s).
  apply (kb_op10 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]].
Qed.

(** params (BudKeepC): the same facts *)
Theorem bud_keep_params : forall zsd zsi, bud_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi PSd 4%N.
Proof.
  intros zsd zsi d s B HB DI PS BD.
  change (dtD_step (zlib_targetDP z_stepD_allP zkillD_defP zkillD_infP zsd zsi) 4%N d s)
    with (z_stepD_all raw_malloc raw_free ps_so set_so_ps 4%N d s).
  apply (kb_op4 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]].
Qed.
