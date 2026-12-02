(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRel.
Local Open Scope Z_scope.

Section Gzu.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Lemma gzu_in_avail_set_x : forall (v : gzx) (g : G), in_avail (set_x v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_mode : forall (v : Z) (g : G), in_avail (set_mode v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_fd : forall (v : Z) (g : G), in_avail (set_fd v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_size : forall (v : Z) (g : G), in_avail (set_size v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_want : forall (v : Z) (g : G), in_avail (set_want v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_out : forall (v : gzbuf ptr) (g : G), in_avail (set_out v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_direct : forall (v : Z) (g : G), in_avail (set_direct v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_how : forall (v : Z) (g : G), in_avail (set_how v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_start : forall (v : Z) (g : G), in_avail (set_start v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_eof : forall (v : Z) (g : G), in_avail (set_eof v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_past : forall (v : Z) (g : G), in_avail (set_past v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_level : forall (v : Z) (g : G), in_avail (set_level v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_strategy : forall (v : Z) (g : G), in_avail (set_strategy v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_reset : forall (v : Z) (g : G), in_avail (set_reset v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_skip : forall (v : Z) (g : G), in_avail (set_skip v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_seek : forall (v : Z) (g : G), in_avail (set_seek v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_err : forall (v : Z) (g : G), in_avail (set_err v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_msg : forall (v : option (ptr * list Z)) (g : G), in_avail (set_msg v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_have : forall (v : Z) (g : G), in_avail (set_have v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_xnext : forall (v : Z) (g : G), in_avail (set_xnext v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_pos : forall (v : Z) (g : G), in_avail (set_pos v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_nout : forall (v : Z) (g : G), in_avail (set_nout v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_aout : forall (v : Z) (g : G), in_avail (set_aout v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_z : forall (v : gz_z DS IS) (g : G), in_avail (set_z v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_outb : forall (v : list Z) (g : G), in_avail (set_outb v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_out_put : forall (v : list Z) (g : G), in_avail (out_put v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_x : forall (v : gzx) (g : G), in_off (set_x v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_mode : forall (v : Z) (g : G), in_off (set_mode v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_fd : forall (v : Z) (g : G), in_off (set_fd v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_size : forall (v : Z) (g : G), in_off (set_size v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_want : forall (v : Z) (g : G), in_off (set_want v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_out : forall (v : gzbuf ptr) (g : G), in_off (set_out v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_direct : forall (v : Z) (g : G), in_off (set_direct v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_how : forall (v : Z) (g : G), in_off (set_how v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_start : forall (v : Z) (g : G), in_off (set_start v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_eof : forall (v : Z) (g : G), in_off (set_eof v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_past : forall (v : Z) (g : G), in_off (set_past v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_level : forall (v : Z) (g : G), in_off (set_level v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_strategy : forall (v : Z) (g : G), in_off (set_strategy v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_reset : forall (v : Z) (g : G), in_off (set_reset v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_skip : forall (v : Z) (g : G), in_off (set_skip v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_seek : forall (v : Z) (g : G), in_off (set_seek v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_err : forall (v : Z) (g : G), in_off (set_err v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_msg : forall (v : option (ptr * list Z)) (g : G), in_off (set_msg v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_have : forall (v : Z) (g : G), in_off (set_have v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_xnext : forall (v : Z) (g : G), in_off (set_xnext v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_pos : forall (v : Z) (g : G), in_off (set_pos v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_nout : forall (v : Z) (g : G), in_off (set_nout v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_aout : forall (v : Z) (g : G), in_off (set_aout v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_z : forall (v : gz_z DS IS) (g : G), in_off (set_z v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_outb : forall (v : list Z) (g : G), in_off (set_outb v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_out_put : forall (v : list Z) (g : G), in_off (out_put v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_x : forall (v : gzx) (g : G), in_end (set_x v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_mode : forall (v : Z) (g : G), in_end (set_mode v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_fd : forall (v : Z) (g : G), in_end (set_fd v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_size : forall (v : Z) (g : G), in_end (set_size v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_want : forall (v : Z) (g : G), in_end (set_want v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_out : forall (v : gzbuf ptr) (g : G), in_end (set_out v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_direct : forall (v : Z) (g : G), in_end (set_direct v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_how : forall (v : Z) (g : G), in_end (set_how v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_start : forall (v : Z) (g : G), in_end (set_start v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_eof : forall (v : Z) (g : G), in_end (set_eof v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_past : forall (v : Z) (g : G), in_end (set_past v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_level : forall (v : Z) (g : G), in_end (set_level v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_strategy : forall (v : Z) (g : G), in_end (set_strategy v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_reset : forall (v : Z) (g : G), in_end (set_reset v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_skip : forall (v : Z) (g : G), in_end (set_skip v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_seek : forall (v : Z) (g : G), in_end (set_seek v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_err : forall (v : Z) (g : G), in_end (set_err v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_msg : forall (v : option (ptr * list Z)) (g : G), in_end (set_msg v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_have : forall (v : Z) (g : G), in_end (set_have v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_xnext : forall (v : Z) (g : G), in_end (set_xnext v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_pos : forall (v : Z) (g : G), in_end (set_pos v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_nout : forall (v : Z) (g : G), in_end (set_nout v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_aout : forall (v : Z) (g : G), in_end (set_aout v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_z : forall (v : gz_z DS IS) (g : G), in_end (set_z v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_outb : forall (v : list Z) (g : G), in_end (set_outb v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_out_put : forall (v : list Z) (g : G), in_end (out_put v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_x : forall (v : gzx) (g : G), in_user (set_x v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_mode : forall (v : Z) (g : G), in_user (set_mode v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_fd : forall (v : Z) (g : G), in_user (set_fd v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_size : forall (v : Z) (g : G), in_user (set_size v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_want : forall (v : Z) (g : G), in_user (set_want v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_out : forall (v : gzbuf ptr) (g : G), in_user (set_out v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_direct : forall (v : Z) (g : G), in_user (set_direct v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_how : forall (v : Z) (g : G), in_user (set_how v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_start : forall (v : Z) (g : G), in_user (set_start v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_eof : forall (v : Z) (g : G), in_user (set_eof v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_past : forall (v : Z) (g : G), in_user (set_past v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_level : forall (v : Z) (g : G), in_user (set_level v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_strategy : forall (v : Z) (g : G), in_user (set_strategy v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_reset : forall (v : Z) (g : G), in_user (set_reset v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_skip : forall (v : Z) (g : G), in_user (set_skip v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_seek : forall (v : Z) (g : G), in_user (set_seek v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_err : forall (v : Z) (g : G), in_user (set_err v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_msg : forall (v : option (ptr * list Z)) (g : G), in_user (set_msg v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_have : forall (v : Z) (g : G), in_user (set_have v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_xnext : forall (v : Z) (g : G), in_user (set_xnext v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_pos : forall (v : Z) (g : G), in_user (set_pos v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_nout : forall (v : Z) (g : G), in_user (set_nout v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_aout : forall (v : Z) (g : G), in_user (set_aout v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_z : forall (v : gz_z DS IS) (g : G), in_user (set_z v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_outb : forall (v : list Z) (g : G), in_user (set_outb v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_out_put : forall (v : list Z) (g : G), in_user (out_put v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_ain : forall (v : Z) (g : G), in_user (set_ain v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_inb : forall (v : list Z) (g : G), in_user (set_inb v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_in : forall (v : gzbuf ptr) (g : G), in_user (set_in v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_src_in : forall o (g : G), in_user (set_src (SrcIn o) g) = false. Proof. reflexivity. Qed.
Lemma gzu_in_user_src_user : forall bs o (g : G), in_user (set_src (SrcUser bs o) g) = true. Proof. reflexivity. Qed.
Lemma gzu_in_user_in_advance : forall (k : Z) (g : G), in_user (in_advance k g) = in_user g.
Proof. intros k g. unfold in_user, in_advance. destruct (s_src (g_strm g)); reflexivity. Qed.
Lemma gzu_ssig_set_x : forall (v : gzx) (g : G), ssig (set_x v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_mode : forall (v : Z) (g : G), ssig (set_mode v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_fd : forall (v : Z) (g : G), ssig (set_fd v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_size : forall (v : Z) (g : G), ssig (set_size v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_want : forall (v : Z) (g : G), ssig (set_want v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_out : forall (v : gzbuf ptr) (g : G), ssig (set_out v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_direct : forall (v : Z) (g : G), ssig (set_direct v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_how : forall (v : Z) (g : G), ssig (set_how v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_start : forall (v : Z) (g : G), ssig (set_start v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_eof : forall (v : Z) (g : G), ssig (set_eof v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_past : forall (v : Z) (g : G), ssig (set_past v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_level : forall (v : Z) (g : G), ssig (set_level v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_strategy : forall (v : Z) (g : G), ssig (set_strategy v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_reset : forall (v : Z) (g : G), ssig (set_reset v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_skip : forall (v : Z) (g : G), ssig (set_skip v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_seek : forall (v : Z) (g : G), ssig (set_seek v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_err : forall (v : Z) (g : G), ssig (set_err v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_msg : forall (v : option (ptr * list Z)) (g : G), ssig (set_msg v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_have : forall (v : Z) (g : G), ssig (set_have v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_xnext : forall (v : Z) (g : G), ssig (set_xnext v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_pos : forall (v : Z) (g : G), ssig (set_pos v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_nout : forall (v : Z) (g : G), ssig (set_nout v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_aout : forall (v : Z) (g : G), ssig (set_aout v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_z : forall (v : gz_z DS IS) (g : G), ssig (set_z v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_outb : forall (v : list Z) (g : G), ssig (set_outb v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_out_put : forall (v : list Z) (g : G), ssig (out_put v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_inb : forall (v : list Z) (g : G), ssig (set_inb v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_in : forall (v : gzbuf ptr) (g : G), ssig (set_in v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_ain : forall v (g : G), ssig (set_ain v g) = (soff g + v, ubuf g). Proof. reflexivity. Qed.
Lemma gzu_ssig_in_advance : forall (k : Z) (g : G), ssig (in_advance k g) = ssig g.
Proof. intros k g. unfold ssig, ubuf, soff, in_advance. destruct (s_src (g_strm g)); cbn; f_equal; lia. Qed.
Lemma gzu_soff_set_x : forall (v : gzx) (g : G), soff (set_x v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_mode : forall (v : Z) (g : G), soff (set_mode v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_fd : forall (v : Z) (g : G), soff (set_fd v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_size : forall (v : Z) (g : G), soff (set_size v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_want : forall (v : Z) (g : G), soff (set_want v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_out : forall (v : gzbuf ptr) (g : G), soff (set_out v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_direct : forall (v : Z) (g : G), soff (set_direct v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_how : forall (v : Z) (g : G), soff (set_how v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_start : forall (v : Z) (g : G), soff (set_start v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_eof : forall (v : Z) (g : G), soff (set_eof v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_past : forall (v : Z) (g : G), soff (set_past v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_level : forall (v : Z) (g : G), soff (set_level v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_strategy : forall (v : Z) (g : G), soff (set_strategy v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_reset : forall (v : Z) (g : G), soff (set_reset v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_skip : forall (v : Z) (g : G), soff (set_skip v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_seek : forall (v : Z) (g : G), soff (set_seek v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_err : forall (v : Z) (g : G), soff (set_err v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_msg : forall (v : option (ptr * list Z)) (g : G), soff (set_msg v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_have : forall (v : Z) (g : G), soff (set_have v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_xnext : forall (v : Z) (g : G), soff (set_xnext v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_pos : forall (v : Z) (g : G), soff (set_pos v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_nout : forall (v : Z) (g : G), soff (set_nout v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_aout : forall (v : Z) (g : G), soff (set_aout v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_z : forall (v : gz_z DS IS) (g : G), soff (set_z v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_outb : forall (v : list Z) (g : G), soff (set_outb v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_out_put : forall (v : list Z) (g : G), soff (out_put v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_ain : forall (v : Z) (g : G), soff (set_ain v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_inb : forall (v : list Z) (g : G), soff (set_inb v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_in : forall (v : gzbuf ptr) (g : G), soff (set_in v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_in_advance : forall (k : Z) (g : G), soff (in_advance k g) = soff g + k.
Proof. intros k g. unfold soff, in_advance. destruct (s_src (g_strm g)); reflexivity. Qed.
Lemma gzu_in_avail_set_again : forall (v : Z) (g : G), in_avail (set_again v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_junk : forall (v : Z) (g : G), in_avail (set_junk v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_avail_set_skip14 : forall (v : Z) (g : G), in_avail (set_skip14 v g) = in_avail g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_again : forall (v : Z) (g : G), in_off (set_again v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_junk : forall (v : Z) (g : G), in_off (set_junk v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_off_set_skip14 : forall (v : Z) (g : G), in_off (set_skip14 v g) = in_off g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_again : forall (v : Z) (g : G), in_end (set_again v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_junk : forall (v : Z) (g : G), in_end (set_junk v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_end_set_skip14 : forall (v : Z) (g : G), in_end (set_skip14 v g) = in_end g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_again : forall (v : Z) (g : G), in_user (set_again v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_junk : forall (v : Z) (g : G), in_user (set_junk v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_in_user_set_skip14 : forall (v : Z) (g : G), in_user (set_skip14 v g) = in_user g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_again : forall (v : Z) (g : G), ssig (set_again v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_junk : forall (v : Z) (g : G), ssig (set_junk v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_ssig_set_skip14 : forall (v : Z) (g : G), ssig (set_skip14 v g) = ssig g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_again : forall (v : Z) (g : G), soff (set_again v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_junk : forall (v : Z) (g : G), soff (set_junk v g) = soff g. Proof. reflexivity. Qed.
Lemma gzu_soff_set_skip14 : forall (v : Z) (g : G), soff (set_skip14 v g) = soff g. Proof. reflexivity. Qed.

End Gzu.
Create HintDb gzu.
#[global] Hint Rewrite @gzu_in_avail_set_x @gzu_in_avail_set_mode @gzu_in_avail_set_fd @gzu_in_avail_set_size @gzu_in_avail_set_want @gzu_in_avail_set_out @gzu_in_avail_set_direct @gzu_in_avail_set_how @gzu_in_avail_set_start @gzu_in_avail_set_eof @gzu_in_avail_set_past @gzu_in_avail_set_level @gzu_in_avail_set_strategy @gzu_in_avail_set_reset @gzu_in_avail_set_skip @gzu_in_avail_set_seek @gzu_in_avail_set_err @gzu_in_avail_set_msg @gzu_in_avail_set_have @gzu_in_avail_set_xnext @gzu_in_avail_set_pos @gzu_in_avail_set_nout @gzu_in_avail_set_aout @gzu_in_avail_set_z @gzu_in_avail_set_outb @gzu_in_avail_out_put @gzu_in_off_set_x @gzu_in_off_set_mode @gzu_in_off_set_fd @gzu_in_off_set_size @gzu_in_off_set_want @gzu_in_off_set_out @gzu_in_off_set_direct @gzu_in_off_set_how @gzu_in_off_set_start @gzu_in_off_set_eof @gzu_in_off_set_past @gzu_in_off_set_level @gzu_in_off_set_strategy @gzu_in_off_set_reset @gzu_in_off_set_skip @gzu_in_off_set_seek @gzu_in_off_set_err @gzu_in_off_set_msg @gzu_in_off_set_have @gzu_in_off_set_xnext @gzu_in_off_set_pos @gzu_in_off_set_nout @gzu_in_off_set_aout @gzu_in_off_set_z @gzu_in_off_set_outb @gzu_in_off_out_put @gzu_in_end_set_x @gzu_in_end_set_mode @gzu_in_end_set_fd @gzu_in_end_set_size @gzu_in_end_set_want @gzu_in_end_set_out @gzu_in_end_set_direct @gzu_in_end_set_how @gzu_in_end_set_start @gzu_in_end_set_eof @gzu_in_end_set_past @gzu_in_end_set_level @gzu_in_end_set_strategy @gzu_in_end_set_reset @gzu_in_end_set_skip @gzu_in_end_set_seek @gzu_in_end_set_err @gzu_in_end_set_msg @gzu_in_end_set_have @gzu_in_end_set_xnext @gzu_in_end_set_pos @gzu_in_end_set_nout @gzu_in_end_set_aout @gzu_in_end_set_z @gzu_in_end_set_outb @gzu_in_end_out_put : gzu.
Create HintDb gzv.
#[global] Hint Rewrite @gzu_in_user_set_x @gzu_in_user_set_mode @gzu_in_user_set_fd @gzu_in_user_set_size @gzu_in_user_set_want @gzu_in_user_set_out @gzu_in_user_set_direct @gzu_in_user_set_how @gzu_in_user_set_start @gzu_in_user_set_eof @gzu_in_user_set_past @gzu_in_user_set_level @gzu_in_user_set_strategy @gzu_in_user_set_reset @gzu_in_user_set_skip @gzu_in_user_set_seek @gzu_in_user_set_err @gzu_in_user_set_msg @gzu_in_user_set_have @gzu_in_user_set_xnext @gzu_in_user_set_pos @gzu_in_user_set_nout @gzu_in_user_set_aout @gzu_in_user_set_z @gzu_in_user_set_outb @gzu_in_user_out_put @gzu_in_user_set_ain @gzu_in_user_set_inb @gzu_in_user_set_in @gzu_in_user_src_in @gzu_in_user_src_user @gzu_in_user_in_advance @gzu_ssig_set_x @gzu_ssig_set_mode @gzu_ssig_set_fd @gzu_ssig_set_size @gzu_ssig_set_want @gzu_ssig_set_out @gzu_ssig_set_direct @gzu_ssig_set_how @gzu_ssig_set_start @gzu_ssig_set_eof @gzu_ssig_set_past @gzu_ssig_set_level @gzu_ssig_set_strategy @gzu_ssig_set_reset @gzu_ssig_set_skip @gzu_ssig_set_seek @gzu_ssig_set_err @gzu_ssig_set_msg @gzu_ssig_set_have @gzu_ssig_set_xnext @gzu_ssig_set_pos @gzu_ssig_set_nout @gzu_ssig_set_aout @gzu_ssig_set_z @gzu_ssig_set_outb @gzu_ssig_out_put @gzu_ssig_set_inb @gzu_ssig_set_in @gzu_ssig_set_ain @gzu_ssig_in_advance @gzu_soff_set_x @gzu_soff_set_mode @gzu_soff_set_fd @gzu_soff_set_size @gzu_soff_set_want @gzu_soff_set_out @gzu_soff_set_direct @gzu_soff_set_how @gzu_soff_set_start @gzu_soff_set_eof @gzu_soff_set_past @gzu_soff_set_level @gzu_soff_set_strategy @gzu_soff_set_reset @gzu_soff_set_skip @gzu_soff_set_seek @gzu_soff_set_err @gzu_soff_set_msg @gzu_soff_set_have @gzu_soff_set_xnext @gzu_soff_set_pos @gzu_soff_set_nout @gzu_soff_set_aout @gzu_soff_set_z @gzu_soff_set_outb @gzu_soff_out_put @gzu_soff_set_ain @gzu_soff_set_inb @gzu_soff_set_in @gzu_soff_in_advance : gzv.

#[global] Hint Rewrite @gzu_in_avail_set_again @gzu_in_avail_set_junk @gzu_in_avail_set_skip14 @gzu_in_off_set_again @gzu_in_off_set_junk @gzu_in_off_set_skip14 @gzu_in_end_set_again @gzu_in_end_set_junk @gzu_in_end_set_skip14 : gzu.

#[global] Hint Rewrite @gzu_in_user_set_again @gzu_in_user_set_junk @gzu_in_user_set_skip14 @gzu_ssig_set_again @gzu_ssig_set_junk @gzu_ssig_set_skip14 @gzu_soff_set_again @gzu_soff_set_junk @gzu_soff_set_skip14 : gzv.
