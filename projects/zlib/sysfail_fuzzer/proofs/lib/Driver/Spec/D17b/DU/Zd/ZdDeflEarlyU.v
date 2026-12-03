(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState DeflateGz DeflateDeq RefDeflateRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateHdrpDef RefDeflatePost DeflateDeqCore RefDeflateEnd1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflSlow6_1_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflPostU.

Ltac scbn := cbn [ds_status ds_pending ds_pending_out ds_wrap ds_level ds_bi_valid ds_bi_buf ds_strstart ds_lookahead
  ds_window_size ds_high_water ds_insert ds_pending_buf_size ds_w_bits ds_hash_bits ds_strategy ds_last_flush
  ds_nice_match ds_match_available ds_matches ds_block_start ds_sym_next ds_lit_bufsize ds_gzhead ds_gzindex ds_window
  ds_pending_buf ds_prev ds_head ds_w_size ds_hash_size ds_w_mask ds_hash_mask ds_hash_shift ds_strm set_strm
  set_gzhead].

Local Open Scope Z_scope.

Lemma set_strm_twice : forall s a b, set_strm (set_strm s a) b = set_strm s b.
Proof. intros s a b. destruct s; reflexivity. Qed.

Definition erc (st f : Z) : Z :=
  if Z_BLOCK <? f then Z_STREAM_ERROR
  else if (st =? FINISH_STATE) && negb (f =? Z_FINISH) then Z_STREAM_ERROR else Z_BUF_ERROR.

Definition est (c : cstrm) (st f : Z) : cstrm :=
  if Z_BLOCK <? f then c else cset_msg c (MSG_ERR (erc st f)).

Lemma DEQs_set_strm : forall s1 s2 c, ZdDeqU.DEQs s1 s2 -> ZdDeqU.DEQs (set_strm s1 c) (set_strm s2 c).
Proof.
  intros s1 s2 c (DR & HZ & R).
  split; [exact (DeflateDeqCore.set_strm_relh 0 s1 s2 c DR)|].
   
  split; [exact (ZdHzNewU.HZ14_by s1 s2 _ _ HZ eq_refl eq_refl)|].
  unfold ZdDeqU.dcells in *. scbn. exact R.
Qed.

Lemma core_status : forall s1 s2, dcoreq s2 = dcoreq s1 -> ds_status s2 = ds_status s1.
Proof.
  

  intros s1 s2 E. do 44 apply (f_equal fst) in E. exact E.
Qed.
