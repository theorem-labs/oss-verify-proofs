(*              (Part D, RDI partial un-hold:          ,                    ), DRAFT until srep_def r16 is cut:
   deflateCopy and the drafted RDI. A successful copy is the source with its five block ids replaced by the granted ones
   (unit-d's ZdDeqCopyU.dcpy; the run's relation is its DEQ_deflateCopy). FRAME: every other field equal; the four array
   ids are Some, which the RDI's cf_blk* conjuncts ask. The rdi_core corollary follows once        's DU/Zd/ZdRdiU.v
   names the groups. Model-level, image free. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface DeflateState Deflate DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqCopyU.
Local Open Scope Z_scope.

(** FRAME: the state with the five block ids zeroed; the copy changes nothing else *)
Definition copy_rest (s : deflate_state) : deflate_state :=
  set_pending_buf_blk (set_head_blk (set_prev_blk (set_window_blk (set_self_blk s 0%N) None) None) None) None.

Lemma copy_frame : forall s b0 bw bp bh bb, copy_rest (ZdDeqCopyU.dcpy s b0 bw bp bh bb) = copy_rest s.
Proof. intros [] b0 bw bp bh bb. reflexivity. Qed.

(** the written fields: the granted ids, so the four array blocks are present *)
Lemma copy_written : forall s b0 bw bp bh bb,
  let d := ZdDeqCopyU.dcpy s b0 bw bp bh bb in
  ds_self_blk d = b0 /\ ds_window_blk d = Some bw /\ ds_prev_blk d = Some bp /\ ds_head_blk d = Some bh
  /\ ds_pending_buf_blk d = Some bb.
Proof. intros s b0 bw bp bh bb d. unfold d, ZdDeqCopyU.dcpy. destruct s; cbn. repeat split. Qed.

Corollary copy_blks : forall s b0 bw bp bh bb,
  let d := ZdDeqCopyU.dcpy s b0 bw bp bh bb in
  ds_window_blk d <> None /\ ds_prev_blk d <> None /\ ds_head_blk d <> None /\ ds_pending_buf_blk d <> None.
Proof.
  intros s b0 bw bp bh bb d. destruct (copy_written s b0 bw bp bh bb) as (_ & E1 & E2 & E3 & E4).
  fold d in E1, E2, E3, E4. rewrite E1, E2, E3, E4. repeat split; discriminate.
Qed.

(** the frame at today's dinvR (none of its 41 fields reads a block id) and dcfg (its cf_blk* hold of Some ids), for
    whichever weakening the RDI takes *)
Lemma dinvR_copy : forall rm hb fz s b0 bw bp bh bb, dinvR rm hb fz s -> dinvR rm hb fz (ZdDeqCopyU.dcpy s b0 bw bp bh bb).
Proof. intros rm hb fz s b0 bw bp bh bb H. destruct H; constructor; try assumption;
  [ eapply DeflateInvKeep.cty_K; [eassumption | reflexivity ..]
  | match goal with Hs : exists syms, dsyms syms _ /\ _ |- _ =>
      destruct Hs as (syms & DS & COV); exists syms; split; [destruct DS; constructor; assumption | exact COV] end ].
Qed.

Lemma dcfg_copy : forall s b0 bw bp bh bb, dcfg s -> dcfg (ZdDeqCopyU.dcpy s b0 bw bp bh bb).
Proof.
  intros s b0 bw bp bh bb H. destruct (copy_blks s b0 bw bp bh bb) as (B1 & B2 & B3 & B4).
  destruct H; constructor; assumption.
Qed.
