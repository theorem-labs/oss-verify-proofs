(*         P2-E13: J6U/InflHdHcrcM.v ported to the plain image by renames (                  ), then P patches. *)
(* E13 remainder (          ): HCRC with a gz_header, the model. harm_HCRC on the state with its head H <> 0 is
   arm_HCRC's result with the head kept, plus the header stores hcrc := (flags >> 9) & 1 and done := 1 on its two
   ARun paths (FHCRC clear, or the check passes / is off). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
Import ListNotations.
Local Open Scope Z_scope.

Definition hcrc_g (s : inflate_state) (g : gz_header) : gz_header :=
  gzh_set_done (gzh_set_hcrc g (Z.land (Z.shiftr (is_flags s) 9) 1)) 1.

(** the head field and the others *)
Lemma ih_head : forall s h, is_head (iset_head s h) = h. Proof. intros [] h; reflexivity. Qed.
Lemma ih_flags : forall s h, is_flags (iset_head s h) = is_flags s. Proof. intros [] h; reflexivity. Qed.
Lemma ih_wrap : forall s h, is_wrap (iset_head s h) = is_wrap s. Proof. intros [] h; reflexivity. Qed.
Lemma ih_check : forall s h, is_check (iset_head s h) = is_check s. Proof. intros [] h; reflexivity. Qed.
Lemma ih_mode_check : forall s h v m, iset_mode (iset_check (iset_head s h) v) m = iset_head (iset_mode (iset_check s v) m) h.
Proof. intros [] h v m; reflexivity. Qed.
Lemma ih_mode : forall s h m, iset_mode (iset_head s h) m = iset_head (iset_mode s m) h.
Proof. intros [] h m; reflexivity. Qed.

Lemma NEEDBITS_whd : forall n s c r w1 H, NEEDBITS n (mkW s c r) = ARun tt w1 ->
  NEEDBITS n (mkW (iset_head s H) c r) = ARun tt (whd w1 H).
Proof.
  intros n s c r w1 H E. unfold NEEDBITS. change (mkW (iset_head s H) c r) with (whd (mkW s c r) H).
  rewrite (hob_NEEDBITS_k 8 n (mkW s c r) H). unfold NEEDBITS in E. rewrite E. reflexivity.
Qed.
Lemma NEEDBITS_whd_leave : forall n s c r w1 H, NEEDBITS n (mkW s c r) = ALeave w1 ->
  NEEDBITS n (mkW (iset_head s H) c r) = ALeave (whd w1 H).
Proof.
  intros n s c r w1 H E. unfold NEEDBITS. change (mkW (iset_head s H) c r) with (whd (mkW s c r) H).
  rewrite (hob_NEEDBITS_k 8 n (mkW s c r) H). unfold NEEDBITS in E. rewrite E. reflexivity.
Qed.

Ltac hred := cbn [fst snd w_s w_c w_r]; rewrite ?ih_head, ?ih_flags, ?ih_wrap, ?ih_check; cbv beta iota.

Section M.
  Variables (s : inflate_state) (c : icall) (r : iregs) (g : gz_header) (H : Z).
  Hypothesis HH : H <> 0.
  Let HB : (H =? 0) = false. Proof. apply Z.eqb_neq. exact HH. Qed.

  Lemma harm_HCRC_skip_h : Z.land (is_flags s) 512 = 0 ->
    harm_HCRC (mkW (iset_head s H) c r, g)
    = HRun tt (whd (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r) H, hcrc_g s g).
  Proof.
    intros Hf. unfold harm_HCRC, hbind, hgs, hret, head_upd, hlift. hred.
    rewrite Hf. cbn [Z.eqb negb]. cbv beta iota. hred. rewrite HB. cbv beta iota.
    rewrite set_adler_check_eq. cbv beta iota. rewrite set_mode_eq. unfold hcrc_g, whd. cbn [w_s w_c w_r].
    rewrite ih_mode_check. reflexivity.
  Qed.

  Lemma harm_HCRC_ok_h : forall r1, Z.land (is_flags s) 512 <> 0 ->
    NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
    (Z.land (is_wrap s) 4 = 0 \/ ir_hold r1 = Z.land (is_check s) 65535) ->
    harm_HCRC (mkW (iset_head s H) c r, g)
    = HRun tt (whd (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) (irset_bits (irset_hold r1 0) 0)) H,
               hcrc_g s g).
  Proof.
    intros r1 Hf HN Hok. pose proof (NEEDBITS_whd 16 s c r _ H HN) as HN'. unfold whd in HN'. cbn [w_s w_c w_r] in HN'.
    unfold harm_HCRC, hbind, hgs, hret, head_upd, hlift. hred.
    rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb]. cbv beta iota. rewrite HN'. cbv beta iota.
    rewrite HOLD_eq.
    cbv beta iota. hred.
    assert (Hc : negb (Z.land (is_wrap s) 4 =? 0) && negb (ir_hold r1 =? Z.land (is_check s) 65535) = false).
    { destruct Hok as [E | E]; [rewrite E; reflexivity | rewrite E, Z.eqb_refl; apply Bool.andb_false_r]. }
    rewrite Hc. cbv beta iota. rewrite INITBITS_eq. cbv beta iota. hred. rewrite HB. cbv beta iota.
    rewrite set_adler_check_eq. cbv beta iota. rewrite set_mode_eq. unfold hcrc_g, whd. cbn [w_s w_c w_r].
    rewrite ih_mode_check. reflexivity.
  Qed.

  Lemma harm_HCRC_bad_h : forall r1, Z.land (is_flags s) 512 <> 0 ->
    NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
    Z.land (is_wrap s) 4 <> 0 -> ir_hold r1 <> Z.land (is_check s) 65535 ->
    harm_HCRC (mkW (iset_head s H) c r, g)
    = HRun tt (whd (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1) H, g).
  Proof.
    intros r1 Hf HN Hw Hk. pose proof (NEEDBITS_whd 16 s c r _ H HN) as HN'. unfold whd in HN'. cbn [w_s w_c w_r] in HN'.
    unfold harm_HCRC, hbind, hgs, hret, head_upd, hlift. hred.
    rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb]. cbv beta iota. rewrite HN'. cbv beta iota. rewrite HOLD_eq.
    cbv beta iota. hred.
    rewrite (proj2 (Z.eqb_neq _ _) Hw), (proj2 (Z.eqb_neq _ _) Hk). cbn [negb andb]. cbv beta iota.
    rewrite go_bad_eq. unfold whd. cbn [w_s w_c w_r]. rewrite ih_mode. reflexivity.
  Qed.

  Lemma harm_HCRC_leave_h : forall w1, Z.land (is_flags s) 512 <> 0 -> NEEDBITS 16 (mkW s c r) = ALeave w1 ->
    harm_HCRC (mkW (iset_head s H) c r, g) = HLeave (whd w1 H, g).
  Proof.
    intros w1 Hf HN. pose proof (NEEDBITS_whd_leave 16 s c r _ H HN) as HN'. cbn [whd w_s w_c w_r] in HN'.
    unfold harm_HCRC, hbind, hgs, hret, head_upd, hlift. hred.
    rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb]. cbv beta iota. rewrite HN'. reflexivity.
  Qed.
End M.
