(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateState Api14 Inflate InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysReach.    
Import ListNotations.
Open Scope Z_scope.

 
Ltac rk_eq := cbn in *; congruence.
Lemma gz_runkeep_md : forall {A} md md' (out : A -> gzst) m, gz_runkeep md out m -> md = md' -> gz_runkeep md' out m.
Proof. intros A md md' out m H E. subst md'. exact H. Qed.
 
Ltac rk_use L := eapply gz_runkeep_md; [apply L | try rk_eq].
Ltac rk_ret := apply gz_runkeep_ret; rk_eq.

 
Lemma in_adv_mode : forall g ext k, gz_mode (fst (in_adv g ext k)) = gz_mode g.
Proof. intros. reflexivity. Qed.
Lemma defl_step_mode : forall g ext flush, gz_mode (fst (fst (fst (defl_step g ext flush)))) = gz_mode g.
Proof.
  intros g ext flush. unfold defl_step, in_adv. destruct (gz_strm g); try reflexivity.
  match goal with |- context [let '(_, _) := ?x in _] => destruct x end. reflexivity.
Qed.
Lemma reset_strm_mode : forall g, gz_mode (reset_strm g) = gz_mode g.
Proof.
  intros g. unfold reset_strm. destruct (gz_strm g); try reflexivity.
  match goal with |- context [let '(_, _) := ?x in _] => destruct x end. reflexivity.
Qed.

 
 
 
Lemma gz_sysreach_try_free : forall o, gz_sysreach (fun hk => Deflate.try_free (ZHooksS.gh_z hk) o).
Proof. intros o. unfold Deflate.try_free. destruct o; [apply gz_sysreach_zfree | apply gz_sysreach_ret]. Qed.

Lemma gz_sysreach_end_core : forall s, gz_sysreach (fun hk => Deflate.deflateEnd_core (ZHooksS.gh_z hk) s).
Proof.
  intros s. unfold Deflate.deflateEnd_core. cbv zeta.
  repeat (apply gz_sysreach_bind; [first [apply gz_sysreach_try_free | apply gz_sysreach_zfree] | intros _]).
  apply gz_sysreach_ret.
Qed.

Lemma gz_sysreach_deflateEnd : forall ds zc, gz_sysreach (fun hk => Deflate.deflateEnd_m (ZHooksS.gh_z hk) ds zc).
Proof.
  intros ds zc. unfold Deflate.deflateEnd_m.
  match goal with |- context [if ?c then _ else _] => destruct c end; [apply gz_sysreach_ret|].
  apply gz_sysreach_bind; [apply gz_sysreach_end_core | intros ?; apply gz_sysreach_ret].
Qed.

Lemma gz_sysreach_inflateEnd : forall st zc, gz_sysreach (fun hk => Inflate.inflateEnd_m (ZHooksS.gh_z hk) st zc).
Proof.
  intros st zc. unfold Inflate.inflateEnd_m.
  match goal with |- context [if ?c then _ else _] => destruct c end; [apply gz_sysreach_ret|].
  apply gz_sysreach_bind; [| intros _].
  { destruct (InflateState.is_window_blk st); [apply gz_sysreach_zfree | apply gz_sysreach_ret]. }
  apply gz_sysreach_bind; [apply gz_sysreach_zfree | intros ?; apply gz_sysreach_ret].
Qed.

Lemma gz_sysreach_dinit14 : forall zc level strategy,
  gz_sysreach (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk) zc level 8 31 8 strategy).
Proof.
  intros zc level strategy. unfold Api14.deflateInit2_14_m.
  match goal with |- context [if ?c then _ else _] => destruct c end; [apply gz_sysreach_ret|].
  unfold Api14.dinit14_body.
  apply gz_sysreach_bind; [apply gz_sysreach_zalloc|].
  intros r0. destruct r0 as [[b0 f0]|]; [| apply gz_sysreach_ret].
  unfold Api14.dinit14_k1.
  apply gz_sysreach_bind; [apply gz_sysreach_zalloc|]. intros rw. unfold Api14.dinit14_k2.
  apply gz_sysreach_bind; [apply gz_sysreach_zalloc|]. intros rp. unfold Api14.dinit14_k3.
  apply gz_sysreach_bind; [apply gz_sysreach_zalloc|]. intros rh. unfold Api14.dinit14_k4.
  apply gz_sysreach_bind; [apply gz_sysreach_zalloc|]. intros rb. unfold Api14.dinit14_k5.
  repeat match goal with
         | |- context [DeflateState.ds_window_blk ?s] => destruct (DeflateState.ds_window_blk s)
         | |- context [DeflateState.ds_prev_blk ?s] => destruct (DeflateState.ds_prev_blk s)
         | |- context [DeflateState.ds_head_blk ?s] => destruct (DeflateState.ds_head_blk s)
         | |- context [DeflateState.ds_pending_buf_blk ?s] => destruct (DeflateState.ds_pending_buf_blk s)
         end;
    try (destruct (Api14.deflateReset14 _); apply gz_sysreach_ret);
    (apply gz_sysreach_bind; [apply gz_sysreach_end_core | intros ?; apply gz_sysreach_ret]).
Qed.

 
Lemma gz_sysreach_gz_msg_free_h : forall g, gz_sysreach (fun hk => GzErrorS.gz_msg_free_h hk g).
Proof. intros g. unfold GzErrorS.gz_msg_free_h. destruct (gz_msg_freed g); [apply gz_sysreach_free | apply gz_sysreach_ret]. Qed.

 
 
 
Lemma gz_runkeep_write0 : forall g bs, gz_runkeep (gz_mode g) snd (fun hk => write0 hk g bs).
Proof.
  intros g bs. unfold write0.
  apply gz_runkeep_bind_const; [apply gz_sysreach_set_errno | intros _].
  apply gz_runkeep_bind_const; [apply gz_sysreach_write | intros r].
  rk_ret.
Qed.

Lemma gz_runkeep_wr_direct : forall fuel g ext,
  gz_runkeep (gz_mode g) (fun r => snd (fst r)) (fun hk => wr_direct hk fuel g ext).
Proof.
  induction fuel as [|f IH]; intros g ext; cbn [wr_direct]; [rk_ret|].
  destruct (gz_avail_in g =? 0); [rk_ret|].
  apply (gz_runkeep_bind _ snd); [apply gz_runkeep_write0|].
  intros [r g1] M1. cbn [snd] in M1. destruct (r <? 0); [rk_ret|].
  pose proof (in_adv_mode g1 ext r) as M2. destruct (in_adv g1 ext r) as [g2 e2]. cbn [fst] in M2.
  rk_use IH.
Qed.

Lemma gz_runkeep_wr_out : forall fuel g, gz_runkeep (gz_mode g) snd (fun hk => wr_out hk fuel g).
Proof.
  induction fuel as [|f IH]; intros g; cbn [wr_out]; [rk_ret|].
  destruct (gz_next g <? ptr_off (gz_next_out g)); [| rk_ret].
  apply (gz_runkeep_bind _ snd); [apply gz_runkeep_write0|].
  intros [r g1] M1. cbn [snd] in M1. destruct (r <? 0); [rk_ret|].
  rk_use IH.
Qed.

Lemma gz_runkeep_dloop : forall fuel g ext flush ret,
  gz_runkeep (gz_mode g) (fun r => snd (fst r)) (fun hk => dloop hk fuel g ext flush ret).
Proof.
  induction fuel as [|f IH]; intros g ext flush ret; cbn [dloop]; [rk_ret|].
  apply (gz_runkeep_bind _ snd).
  { destruct (_ || _); [apply gz_runkeep_wr_out | rk_ret]. }
  intros [ok g1] M1. cbn [snd] in M1. destruct (negb ok); [rk_ret|].
  match goal with |- context [defl_step ?gg ext flush] => set (g2 := gg) end.
  assert (M2 : gz_mode g2 = gz_mode g) by (unfold g2; destruct (gz_avail_out g1 =? 0); exact M1).
  pose proof (defl_step_mode g2 ext flush) as M3. destruct (defl_step g2 ext flush) as [[[g3 e3] rc] made].
  cbn [fst] in M3. clearbody g2.
  destruct (rc =? ZW_STREAM_ERROR); [rk_ret|].
  destruct (made =? 0); [rk_ret|].
  rk_use IH.
Qed.

Lemma gz_runkeep_werr : forall se g,
  gz_runkeep (gz_mode g) (fun g' => g') (fun hk => werr hk (GzErrorS.gz_error_h hk) se g).
Proof.
  intros se g. unfold werr.
  apply gz_runkeep_bind_const; [apply gz_sysreach_errno | intros e].
  rk_use gz_runkeep_gz_error_h. destruct (e =? EAGAIN_W); reflexivity.
Qed.

Lemma gz_runkeep_gz_init_m : forall g, gz_runkeep (gz_mode g) snd (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g).
Proof.
  intros g. unfold gz_init_m. cbv zeta.
  assert (ER : forall msg, gz_runkeep (gz_mode g) snd
                 (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_MEM_ERROR msg) (fun g1 => ZIface.sret (-1, g1)))).
  { intros msg. apply (gz_runkeep_bind _ (fun g' => g')); [apply gz_runkeep_gz_error_h|].
    intros g1 M1. rk_ret. }
  apply gz_runkeep_bind_const; [apply gz_sysreach_malloc | intros ri].
  destruct ri as [[bi fi]|]; [| apply ER].
  destruct (negb (gz_direct g =? 0)); [rk_ret|].
  apply gz_runkeep_bind_const; [apply gz_sysreach_malloc | intros ro].
  destruct ro as [[bo fo]|].
  2:{ apply gz_runkeep_bind_const; [apply gz_sysreach_free | intros _]. apply ER. }
  apply gz_runkeep_bind_const; [apply gz_sysreach_dinit14 | intros [od zr]].
  destruct od as [ds|].
  - destruct (zr_rc zr =? Z_OK); [rk_ret|].
    apply gz_runkeep_bind_const; [apply gz_sysreach_free | intros _].
    apply gz_runkeep_bind_const; [apply gz_sysreach_free | intros _]. apply ER.
  - apply gz_runkeep_bind_const; [apply gz_sysreach_free | intros _].
    apply gz_runkeep_bind_const; [apply gz_sysreach_free | intros _]. apply ER.
Qed.

Lemma gz_runkeep_gz_comp_tail : forall se g ext flush,
  gz_runkeep (gz_mode g) (fun r => snd (fst r)) (fun hk => gz_comp_tail hk (GzErrorS.gz_error_h hk) se g ext flush).
Proof.
  intros se g ext flush. unfold gz_comp_tail.
  destruct (_ && _ && _); [rk_ret|].
  set (g1 := if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)).
  assert (M1 : gz_mode g1 = gz_mode g)
    by (unfold g1; destruct (gz_reset g =? 0); [reflexivity | exact (reset_strm_mode g)]).
  clearbody g1.
  apply (gz_runkeep_bind _ (fun cg => snd (fst cg))); [rk_use gz_runkeep_dloop|].
  intros [[co g2] e2] M2. cbn [fst snd] in M2.
  destruct co as [|ret|].
  - destruct (flush =? ZW_FINISH); rk_ret.
  - apply gz_runkeep_bind_const; [apply gz_sysreach_errno | intros e].
    apply (gz_runkeep_bind _ (fun g' => g')).
    + rk_use gz_runkeep_gz_error_h.
      destruct (e =? EAGAIN_W), (flush =? ZW_FINISH); try destruct (ret =? ZW_STREAM_END); exact M2.
    + intros g4 M4. rk_ret.
  - apply (gz_runkeep_bind _ (fun g' => g')); [rk_use gz_runkeep_gz_error_h|].
    intros g4 M4. rk_ret.
Qed.

Lemma gz_runkeep_gz_comp_x : forall se g ext flush,
  gz_runkeep (gz_mode g) (fun r => snd (fst r)) (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) se g ext flush).
Proof.
  intros se g ext flush. unfold gz_comp_x.
  apply (gz_runkeep_bind _ snd).
  { destruct (gz_size g =? 0); [apply gz_runkeep_gz_init_m | rk_ret]. }
  intros [r0 g1] M1. cbn [fst snd] in M1. cbv zeta.
  destruct (r0 =? -1); [rk_ret|].
  destruct (negb (gz_direct g1 =? 0)).
  - apply (gz_runkeep_bind _ (fun og => snd (fst og))); [rk_use gz_runkeep_wr_direct|].
    intros [[ok g2] e2] M2. cbn [fst snd] in M2. destruct ok; [rk_ret|].
    apply (gz_runkeep_bind _ (fun g' => g')); [rk_use gz_runkeep_werr|].
    intros g3 M3. rk_ret.
  - destruct (gz_finish g1 =? 0); [rk_use gz_runkeep_gz_comp_tail|].
    destruct (_ && _); [rk_use gz_runkeep_gz_comp_tail|].
    apply (gz_runkeep_bind _ (fun rf => snd (fst rf))); [rk_use gz_runkeep_gz_comp_tail|].
    intros [[r1 g3] e3] M3. cbn [fst snd] in M3.
    destruct (r1 =? -1); [rk_ret|].
    rk_use gz_runkeep_gz_comp_tail.
Qed.

Lemma gz_runkeep_gz_comp_m : forall se g flush,
  gz_runkeep (gz_mode g) snd (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) se g flush).
Proof.
  intros se g flush. unfold gz_comp_m.
  apply (gz_runkeep_bind _ (fun r => snd (fst r))); [apply gz_runkeep_gz_comp_x|].
  intros [[r g1] e] M. rk_ret.
Qed.

Lemma gz_runkeep_zero_loop : forall se fuel first g,
  gz_runkeep (gz_mode g) snd (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) se fuel first g).
Proof.
  intros se. induction fuel as [|f IH]; intros first g; cbn [zero_loop]; [rk_ret|]. cbv zeta.
  destruct first;
    (apply (gz_runkeep_bind _ snd); [rk_use gz_runkeep_gz_comp_m|];
     intros [r g2] M2; cbn [snd] in M2;
     destruct (r =? -1); [rk_ret|];
     destruct (gz_skip _ =? 0); [rk_ret|];
     rk_use IH).
Qed.

Lemma gz_runkeep_gz_zero_m : forall se g,
  gz_runkeep (gz_mode g) snd (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) se g).
Proof.
  intros se g. unfold gz_zero_m.
  apply (gz_runkeep_bind _ snd).
  { destruct (gz_size g =? 0); [apply gz_runkeep_gz_init_m | rk_ret]. }
  intros [r0 g1] M1. cbn [fst snd] in M1.
  destruct (r0 =? -1); [rk_ret|].
  apply (gz_runkeep_bind _ snd).
  { destruct (gz_avail_in g1 =? 0); [rk_ret | rk_use gz_runkeep_gz_comp_m]. }
  intros [r1 g2] M2. cbn [snd] in M2.
  destruct (r1 =? -1); [rk_ret|].
  rk_use gz_runkeep_zero_loop.
Qed.

Lemma gz_runkeep_wbuf_loop : forall se fuel g src len put,
  gz_runkeep (gz_mode g) snd (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) se fuel g src len put).
Proof.
  intros se. induction fuel as [|f IH]; intros g src len put; cbn [wbuf_loop]; [rk_ret|]. cbv zeta.
  destruct (gz_avail_in g =? 0);
    (destruct (_ =? 0); [rk_ret|];
     apply (gz_runkeep_bind _ snd); [rk_use gz_runkeep_gz_comp_m|];
     intros [r g2] M2; cbn [snd] in M2;
     destruct (r =? -1); [rk_ret|];
     rk_use IH).
Qed.

Lemma gz_runkeep_wdir_loop : forall se fuel g src len put,
  gz_runkeep (gz_mode g) snd (fun hk => wdir_loop hk (GzErrorS.gz_error_h hk) se fuel g src len put).
Proof.
  intros se. induction fuel as [|f IH]; intros g src len put; cbn [wdir_loop]; [rk_ret|]. cbv zeta.
  apply (gz_runkeep_bind _ (fun r => snd (fst r))); [rk_use gz_runkeep_gz_comp_x|].
  intros [[r g2] s2] M2. cbn [fst snd] in M2.
  destruct (r =? -1); [rk_ret|].
  destruct (_ =? 0); [rk_ret|].
  rk_use IH.
Qed.

Lemma gz_runkeep_gz_write_m : forall se g a src len,
  gz_runkeep (gz_mode g) snd (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) se g a src len).
Proof.
  intros se g a src len. unfold gz_write_m.
  destruct (len =? 0); [rk_ret|].
  apply (gz_runkeep_bind _ snd).
  { destruct (gz_size g =? 0); [apply gz_runkeep_gz_init_m | rk_ret]. }
  intros [r0 g1] M1. cbn [fst snd] in M1.
  destruct (r0 =? -1); [rk_ret|].
  apply (gz_runkeep_bind _ snd).
  { destruct (gz_skip g1 =? 0); [rk_ret | rk_use gz_runkeep_gz_zero_m]. }
  intros [r1 g2] M2. cbn [snd] in M2.
  destruct (r1 =? -1); [rk_ret|].
  destruct (len <? gz_size g2); [rk_use gz_runkeep_wbuf_loop|].
  apply (gz_runkeep_bind _ snd).
  { destruct (gz_avail_in g2 =? 0); [rk_ret | rk_use gz_runkeep_gz_comp_m]. }
  intros [r2 g3] M3. cbn [snd] in M3.
  destruct (r2 =? -1); [rk_ret|].
  rk_use gz_runkeep_wdir_loop.
Qed.

Lemma gz_runkeep_gzwrite_m : forall se g a src len,
  gz_runkeep (gz_mode g) snd (fun hk => gzwrite_m hk (GzErrorS.gz_error_h hk) se g a src len).
Proof.
  intros se g a src len. unfold gzwrite_m.
  destruct (_ || _); [rk_ret|].
  apply (gz_runkeep_bind _ (fun g' => g')); [apply gz_runkeep_gz_error_h|].
  intros g1 M1.
  destruct (2147483648 <=? len).
  - apply (gz_runkeep_bind _ (fun g' => g')); [rk_use gz_runkeep_gz_error_h|].
    intros g2 M2. rk_ret.
  - rk_use gz_runkeep_gz_write_m.
Qed.

 
 
 
Lemma gz_sysreach_gzc_strm_end : forall s, gz_sysreach (fun hk => GzCloseM.gzc_strm_end hk s).
Proof.
  intros s. unfold GzCloseM.gzc_strm_end. destruct s;
    first [ apply gz_sysreach_bind; [apply gz_sysreach_deflateEnd | intros ?; apply gz_sysreach_ret]
          | apply gz_sysreach_bind; [apply gz_sysreach_inflateEnd | intros ?; apply gz_sysreach_ret]
          | apply gz_sysreach_ret ].
Qed.

Lemma gz_sysreach_gzc_free_buf : forall o, gz_sysreach (fun hk => GzCloseM.gzc_free_buf hk o).
Proof. intros o. unfold GzCloseM.gzc_free_buf. destruct o as [[b s]|]; [apply gz_sysreach_free | apply gz_sysreach_ret]. Qed.

 
Ltac gzc_tail :=
  apply gz_sysreach_bind; [apply gz_sysreach_gz_msg_free_h | intros _];
  apply gz_sysreach_bind; [apply gz_sysreach_free | intros _];
  apply gz_sysreach_bind; [apply gz_sysreach_close | intros ?];
  apply gz_sysreach_bind; [apply gz_sysreach_free | intros _]; apply gz_sysreach_ret.

Lemma gz_sysreach_gzclose_r : forall g, gz_sysreach (fun hk => GzCloseM.gzclose_r_m hk g).
Proof.
  intros g. unfold GzCloseM.gzclose_r_m.
  apply gz_sysreach_bind; [| intros _; gzc_tail].
  destruct (gz_size g =? 0); [apply gz_sysreach_ret|].
  apply gz_sysreach_bind; [apply gz_sysreach_gzc_strm_end | intros _].
  apply gz_sysreach_bind; [apply gz_sysreach_gzc_free_buf | intros _]. apply gz_sysreach_gzc_free_buf.
Qed.

Lemma gz_sysreach_gzclose_w : forall g, gz_sysreach (fun hk => GzCloseM.gzclose_w_m hk g).
Proof.
  intros g. unfold GzCloseM.gzclose_w_m, GzCloseM.gzc_zero, GzCloseM.gzc_comp.
  apply gz_sysreach_bind; [| intros [ret0 g1]].
  { destruct (gz_skip g =? 0); [apply gz_sysreach_ret|].
    apply gz_sysreach_bind; [eapply gz_runkeep_sysreach; apply gz_runkeep_gz_zero_m | intros ?; apply gz_sysreach_ret]. }
  apply gz_sysreach_bind; [eapply gz_runkeep_sysreach; apply gz_runkeep_gz_comp_m | intros [c g2]].
  cbv zeta.
  apply gz_sysreach_bind; [| intros _; gzc_tail].
  destruct (gz_size g2 =? 0); [apply gz_sysreach_ret|].
  apply gz_sysreach_bind; [| intros _; apply gz_sysreach_gzc_free_buf].
  destruct (gz_direct g2 =? 0); [| apply gz_sysreach_ret].
  apply gz_sysreach_bind; [apply gz_sysreach_gzc_strm_end | intros _; apply gz_sysreach_gzc_free_buf].
Qed.

 
Lemma gz_sysreach_gzclose : forall g, gz_sysreach (fun hk => GzCloseM.gzclose_m hk g).
Proof.
  intros g. unfold GzCloseM.gzclose_m.
  destruct (gz_mode g =? GZ_READ); [apply gz_sysreach_gzclose_r|].
  destruct (gz_mode g =? GZ_WRITE); [apply gz_sysreach_gzclose_w | apply gz_sysreach_ret].
Qed.
