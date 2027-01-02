(*         P2-D 2026-10-30: the plain-image (P) twin of J6U/InflGzFlM.v (md5 924e840d), by rename (                  --pname --mod FlGen6u=J6P.FlGen6p --mod FlInf6u=J6P.FlInf6p --mod IS6=DP.Zi.IS6P --mod InfcClPinvU=J6P.InfcClPinvP --mod InfcLlU=J6P.InfcLlP --mod InffastClPinvU=J6P.InffastClPinvP). NEW. *)
(*        (E12, 2026-10-30): the model of FLAGS (InflateArms.arm_FLAGS), case by case. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmLib6p.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** flags := hold *)
Definition fl_s1 (s : inflate_state) (hold : Z) : inflate_state := iset_flags s (swrap32 hold).
(** then the header crc over hold's two bytes when it is on *)
Definition fl_s2 (s : inflate_state) (hold : Z) : inflate_state :=
  if hcrc_on (fl_s1 s hold)
  then iset_check (fl_s1 s hold) (icrc32_upd (is_check s) [wrap8 hold; wrap8 (Z.shiftr hold 8)])
  else fl_s1 s hold.

Lemma arm_FLAGS_bad1 : forall s c r r1,
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> Z.land (swrap32 (ir_hold r1)) 255 <> Z_DEFLATED ->
  arm_FLAGS (mkW s c r) = ARun tt (mkW (iset_mode (fl_s1 s (ir_hold r1)) BAD) (icset_msg c MSG_unknown_compression_method) r1).
Proof.
  intros s c r r1 HN Hm. unfold arm_FLAGS. rewrite abind_run, HN. cbv beta iota.
  mstep1 HOLD_eq. mstep1 us_eq. rewrite abind_run, gs_eq. cbv beta iota.
  change (is_flags (iset_flags s (swrap32 (ir_hold r1)))) with (swrap32 (ir_hold r1)).
  rewrite (proj2 (Z.eqb_neq _ _) Hm). cbn [negb]. rewrite go_bad_eq. reflexivity.
Qed.

Lemma arm_FLAGS_bad2 : forall s c r r1,
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> Z.land (swrap32 (ir_hold r1)) 255 = Z_DEFLATED ->
  Z.land (swrap32 (ir_hold r1)) 57344 <> 0 ->
  arm_FLAGS (mkW s c r) = ARun tt (mkW (iset_mode (fl_s1 s (ir_hold r1)) BAD) (icset_msg c MSG_unknown_header_flags_set) r1).
Proof.
  intros s c r r1 HN Hm Hf. unfold arm_FLAGS. rewrite abind_run, HN. cbv beta iota.
  mstep1 HOLD_eq. mstep1 us_eq. rewrite abind_run, gs_eq. cbv beta iota.
  change (is_flags (iset_flags s (swrap32 (ir_hold r1)))) with (swrap32 (ir_hold r1)).
  rewrite (proj2 (Z.eqb_eq _ _) Hm), (proj2 (Z.eqb_neq _ _) Hf). cbn [negb]. rewrite go_bad_eq. reflexivity.
Qed.

Lemma arm_FLAGS_run : forall s c r r1,
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> Z.land (swrap32 (ir_hold r1)) 255 = Z_DEFLATED ->
  Z.land (swrap32 (ir_hold r1)) 57344 = 0 ->
  arm_FLAGS (mkW s c r) = arm_TIME (mkW (iset_mode (fl_s2 s (ir_hold r1)) TIME) c (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros s c r r1 HN Hm Hf. unfold arm_FLAGS. rewrite abind_run, HN. cbv beta iota.
  mstep1 HOLD_eq. mstep1 us_eq. rewrite abind_run, gs_eq. cbv beta iota.
  change (is_flags (iset_flags s (swrap32 (ir_hold r1)))) with (swrap32 (ir_hold r1)).
  rewrite (proj2 (Z.eqb_eq _ _) Hm), (proj2 (Z.eqb_eq _ _) Hf). cbn [negb].
  unfold fl_s2, fl_s1. destruct (hcrc_on (iset_flags s (swrap32 (ir_hold r1)))).
  - unfold CRC2. mstep1 us_eq. mstep1 INITBITS_eq. mstep1 set_mode_eq. reflexivity.
  - mstep1 (@aret_eq unit). mstep1 INITBITS_eq. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_FLAGS_leave : forall s c r w1,
  NEEDBITS 16 (mkW s c r) = ALeave w1 -> arm_FLAGS (mkW s c r) = ALeave w1.
Proof. intros s c r w1 HN. unfold arm_FLAGS. rewrite abind_run, HN. reflexivity. Qed.
End FXG.
