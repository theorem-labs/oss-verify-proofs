(*         P2-E13: J6U/InflHdComM.v ported to the plain image by renames (                  ), then P patches. *)
(* E13 remainder (          ): NAME / COMMENT with a gz_header, the model. hname_like on the state with its head H <> 0,
   case by case: the flag clear (the buffer pointer := NULL), no input (leave), and the scan with the buffer stores
   (scan_store with dostore = true; state->length := the scan's length, then E12's cm_s1 / cm_r1). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
Import ListNotations.
Local Open Scope Z_scope.

Lemma ih_length : forall s h v, iset_length (iset_head s h) v = iset_head (iset_length s v) h.
Proof. intros [] h v; reflexivity. Qed.
Lemma ih_check_c : forall s h v, iset_check (iset_head s h) v = iset_head (iset_check s v) h.
Proof. intros [] h v; reflexivity. Qed.
Lemma ih_is_length : forall s h, is_length (iset_head s h) = is_length s. Proof. intros [] h; reflexivity. Qed.
Lemma hcrc_on_head : forall s h, hcrc_on (iset_head s h) = hcrc_on s. Proof. intros [] h; reflexivity. Qed.
Lemma hcrc_on_length : forall s v, hcrc_on (iset_length s v) = hcrc_on s. Proof. intros [] v; reflexivity. Qed.
Lemma is_check_length : forall s v, is_check (iset_length s v) = is_check s. Proof. intros [] v; reflexivity. Qed.

(** E12's cm_s1 commutes with the head *)
Lemma cm_s1_head : forall s c r copy h, cm_s1 (iset_head s h) c r copy = iset_head (cm_s1 s c r copy) h.
Proof. intros s c r copy h. unfold cm_s1. rewrite hcrc_on_head. destruct (hcrc_on s); [| reflexivity]. destruct s; reflexivity. Qed.

Section M.
  Variables (s : inflate_state) (c : icall) (r : iregs) (g : gz_header) (H : Z).
  Hypothesis HH : H <> 0.
  Let HB : (H =? 0) = false. Proof. apply Z.eqb_neq. exact HH. Qed.
  Variables (flag : Z) (getb : gz_header -> option (list Z)) (getmax : gz_header -> Z)
            (setb : gz_header -> option (list Z) -> gz_header).

  Lemma hname_like_skip_h : Z.land (is_flags s) flag = 0 ->
    hname_like flag getb getmax setb (mkW (iset_head s H) c r, g) = HRun true (mkW (iset_head s H) c r, setb g None).
  Proof.
    intros Hf. unfold hname_like, hbind, hgs, hret, head_upd. hred.
    rewrite Hf. cbn [Z.eqb negb]. cbv beta iota. hred. rewrite HB. reflexivity.
  Qed.

  Lemma hname_like_dry_h : Z.land (is_flags s) flag <> 0 -> ir_have r = 0 ->
    hname_like flag getb getmax setb (mkW (iset_head s H) c r, g) = HRun false (mkW (iset_head s H) c r, g).
  Proof.
    intros Hf Hh. unfold hname_like, hbind, hgs, hgr, hret. hred.
    rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb]. cbv beta iota. hred. rewrite Hh. reflexivity.
  Qed.

  Lemma hname_like_scan_h : forall copy len len' buf', Z.land (is_flags s) flag <> 0 -> ir_have r <> 0 ->
    scan_store (ic_input c) (ir_next r) (ir_have r) true (is_length s) (getb g) (getmax g) = (copy, len, len', buf') ->
    hname_like flag getb getmax setb (mkW (iset_head s H) c r, g)
    = HRun (len =? 0) (whd (mkW (cm_s1 (iset_length s len') c r copy) c (cm_r1 r copy)) H, setb g buf').
  Proof.
    intros copy len len' buf' Hf Hh Hsc.
    unfold hname_like, hbind, hgs, hgr, hgw, hgh, hret, head_upd, hus, hur, hlift. hred.
    rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb]. cbv beta iota.
    hred. rewrite (proj2 (Z.eqb_neq _ _) Hh). cbv beta iota. hred.
    rewrite HB. cbn [negb]. rewrite ih_is_length, Hsc. cbv beta iota. hred. rewrite HB. cbv beta iota.
    rewrite us_eq. cbv beta iota. rewrite ih_length.
    unfold cm_s1, cm_r1, whd. cbn [w_s w_c w_r]. rewrite !hcrc_on_head, !hcrc_on_length.
    destruct (hcrc_on s).
    - unfold crc_input. cbn [w_s w_c w_r]. cbv beta iota. unfold wset_s. cbn [w_s w_c w_r].
      rewrite ur_eq. cbv beta iota. rewrite ih_check_c, ih_check, is_check_length.
      destruct (negb (len =? 0)) eqn:E; cbv beta iota.
      + apply Bool.negb_true_iff in E. rewrite E. reflexivity.
      + apply Bool.negb_false_iff in E. rewrite E. reflexivity.
    - rewrite ur_eq. cbv beta iota.
      destruct (negb (len =? 0)) eqn:E; cbv beta iota.
      + apply Bool.negb_true_iff in E. rewrite E. reflexivity.
      + apply Bool.negb_false_iff in E. rewrite E. reflexivity.
  Qed.
End M.

Section C.
  Variables (s : inflate_state) (c : icall) (r : iregs) (g : gz_header) (H : Z).
  Hypothesis HH : H <> 0.

  Lemma harm_COMMENT_skip_h : Z.land (is_flags s) 4096 = 0 ->
    harm_COMMENT (mkW (iset_head s H) c r, g) = harm_HCRC (mkW (iset_head (iset_mode s HCRC) H) c r, gzh_set_comment g None).
  Proof.
    intros Hf. unfold harm_COMMENT at 1. unfold hbind at 1.
    rewrite (hname_like_skip_h s c r g H HH 4096 gzh_comment gzh_comm_max gzh_set_comment Hf). cbv beta iota.
    unfold hbind, hlift. rewrite set_mode_eq. cbv beta iota. rewrite ih_mode. reflexivity.
  Qed.

  Lemma harm_COMMENT_dry_h : Z.land (is_flags s) 4096 <> 0 -> ir_have r = 0 ->
    harm_COMMENT (mkW (iset_head s H) c r, g) = HLeave (whd (mkW s c r) H, g).
  Proof.
    intros Hf Hh. unfold harm_COMMENT at 1. unfold hbind at 1.
    rewrite (hname_like_dry_h s c r g H 4096 gzh_comment gzh_comm_max gzh_set_comment Hf Hh). reflexivity.
  Qed.

  Lemma harm_COMMENT_scan_h : forall copy len len' buf', Z.land (is_flags s) 4096 <> 0 -> ir_have r <> 0 ->
    scan_store (ic_input c) (ir_next r) (ir_have r) true (is_length s) (gzh_comment g) (gzh_comm_max g) = (copy, len, len', buf') ->
    harm_COMMENT (mkW (iset_head s H) c r, g)
    = if negb (len =? 0) then HLeave (whd (mkW (cm_s1 (iset_length s len') c r copy) c (cm_r1 r copy)) H, gzh_set_comment g buf')
      else harm_HCRC (mkW (iset_head (iset_mode (cm_s1 (iset_length s len') c r copy) HCRC) H) c (cm_r1 r copy),
                      gzh_set_comment g buf').
  Proof.
    intros copy len len' buf' Hf Hh Hsc. unfold harm_COMMENT at 1. unfold hbind at 1.
    rewrite (hname_like_scan_h s c r g H HH 4096 gzh_comment gzh_comm_max gzh_set_comment copy len len' buf' Hf Hh Hsc).
    destruct (len =? 0); cbn [negb]; cbv beta iota; [| reflexivity].
    unfold hbind, hlift, whd. cbn [w_s w_c w_r]. rewrite set_mode_eq. cbv beta iota. rewrite ih_mode. reflexivity.
  Qed.
End C.
