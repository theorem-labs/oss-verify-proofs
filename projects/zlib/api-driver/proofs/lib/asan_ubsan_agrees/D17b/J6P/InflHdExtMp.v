(*         P2-E13: J6U/InflHdExtM.v ported to the plain image by renames (                  ), then P patches. *)
(*           (E13 remainder,           's piece of                  ): EXTRA with a gz_header, the model. harm_EXTRA on
   the state with its head H <> 0 is arm_EXTRA's result (InflGzExtM's three cases) with the head kept. When bytes are
   taken (copy <> 0) and the header has an extra buffer with len = extra_len - length below extra_max, the buffer gets
   the bytes (inflate.c:740-747): ex_g. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExtMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
Import ListNotations.
Local Open Scope Z_scope.

(** the header after taking copy bytes at next (C's zmemcpy into head->extra + len) *)
Definition ex_n (s : inflate_state) (copy : Z) (g : gz_header) : Z :=
  let len := wrap32 (gzh_extra_len g - is_length s) in
  if gzh_extra_max g <? wrap32 (len + copy) then gzh_extra_max g - len else copy.
Definition ex_g (s : inflate_state) (c : icall) (r : iregs) (copy : Z) (g : gz_header) : gz_header :=
  match gzh_extra g with
  | Some l =>
      let len := wrap32 (gzh_extra_len g - is_length s) in
      if len <? gzh_extra_max g
      then gzh_set_extra g (Some (buf_upd l len (arr_slice (ic_input c) (ir_next r) (ex_n s copy g))))
      else g
  | None => g
  end.

Lemma exh_ih_length : forall s h, is_length (iset_head s h) = is_length s. Proof. intros [] h; reflexivity. Qed.
Lemma exh_ih_length_set : forall s h v, iset_length (iset_head s h) v = iset_head (iset_length s v) h.
Proof. intros [] h v; reflexivity. Qed.
Lemma exh_hcrc_on_head : forall s h, hcrc_on (iset_head s h) = hcrc_on s.
Proof. intros [] h; reflexivity. Qed.

(** one round: beta / iota / zeta, the iw projections, the head-oblivious reads *)
Ltac exh_xstep := cbv beta iota zeta; cbn [fst snd w_s w_c w_r];
  rewrite ?ih_flags, ?exh_ih_length, ?ih_head, ?exh_hcrc_on_head, ?ih_check; cbv beta iota zeta.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section M.
  Variables (s : inflate_state) (c : icall) (r : iregs) (g : gz_header) (H : Z).
  Hypothesis HH : H <> 0.
  Let HB : (H =? 0) = false. Proof. apply Z.eqb_neq. exact HH. Qed.

  Lemma harm_EXTRA_skip_h : Z.land (is_flags s) 1024 = 0 ->
    harm_EXTRA (mkW (iset_head s H) c r, g) = harm_NAME (mkW (iset_head (iset_mode (iset_length s 0) NAME) H) c r, g).
  Proof.
    intros Hf. unfold harm_EXTRA, hus, hur, hbind, hgs, hret, hlift. exh_xstep.
    rewrite Hf. cbn [Z.eqb negb]. exh_xstep.
    rewrite us_eq. exh_xstep. rewrite set_mode_eq. exh_xstep. rewrite exh_ih_length_set, ih_mode. reflexivity.
  Qed.

  Lemma harm_EXTRA_zero_h : Z.land (is_flags s) 1024 <> 0 -> ex_copy s r = 0 ->
    harm_EXTRA (mkW (iset_head s H) c r, g)
    = if negb (is_length s =? 0) then HLeave (mkW (iset_head s H) c r, g)
      else harm_NAME (mkW (iset_head (iset_mode (iset_length s 0) NAME) H) c r, g).
  Proof.
    intros Hf Hc. unfold ex_copy in Hc. unfold harm_EXTRA, hus, hur, hbind, hgs, hgr, hret, hleave, hlift. exh_xstep.
    rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb]. exh_xstep. rewrite Hc. cbn [Z.eqb negb]. exh_xstep.
    destruct (negb (is_length s =? 0)); exh_xstep; [reflexivity|].
    rewrite us_eq. exh_xstep. rewrite set_mode_eq. exh_xstep. rewrite exh_ih_length_set, ih_mode. reflexivity.
  Qed.

  Lemma harm_EXTRA_copy_h : Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 ->
    harm_EXTRA (mkW (iset_head s H) c r, g)
    = if negb (is_length (ex_s1 s c r (ex_copy s r)) =? 0)
      then HLeave (mkW (iset_head (ex_s1 s c r (ex_copy s r)) H) c (cm_r1 r (ex_copy s r)), ex_g s c r (ex_copy s r) g)
      else harm_NAME (mkW (iset_head (iset_mode (iset_length (ex_s1 s c r (ex_copy s r)) 0) NAME) H) c (cm_r1 r (ex_copy s r)),
                      ex_g s c r (ex_copy s r) g).
  Proof.
    intros Hf Hc. unfold ex_copy in *.
    unfold harm_EXTRA, hus, hur, hbind, hgs, hgr, hgh, hgw, hret, hleave, hlift, head_upd. exh_xstep.
    rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb]. exh_xstep.
    rewrite (proj2 (Z.eqb_neq _ _) Hc). cbn [negb]. exh_xstep.
    rewrite HB. cbn [negb]. exh_xstep.
    unfold ex_s1, cm_s1, cm_r1, ex_g, ex_n. exh_xstep.
    destruct (gzh_extra g) as [l|]; [destruct (wrap32 (gzh_extra_len g - is_length s) <? gzh_extra_max g)|];
      exh_xstep; rewrite ?HB; exh_xstep;
      (destruct (hcrc_on s); exh_xstep;
       [unfold crc_input, wset_s; exh_xstep; rewrite check_head|];
       rewrite ur_eq; exh_xstep; rewrite us_eq; exh_xstep; rewrite ?exh_ih_length, exh_ih_length_set; exh_xstep;
       (destruct (negb (is_length _ =? 0)); exh_xstep; [reflexivity|];
        rewrite us_eq; exh_xstep; rewrite set_mode_eq; exh_xstep; rewrite exh_ih_length_set, ih_mode; reflexivity)).
  Qed.
End M.
End FXG.
