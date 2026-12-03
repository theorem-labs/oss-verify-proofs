(*         P2-D             the plain-image (P) twin of                  (md5         ), by rename (                                FlGen6u=J6P.FlGen6p       FlInf6u=J6P.FlInf6p       IS6=DP.Zi.IS6P       InfcClPinvU=J6P.InfcClPinvP       InfcLlU=J6P.InfcLlP       InffastClPinvU=J6P.InffastClPinvP). NEW. *)
(*        (E12,           ): the model of EXLEN (InflateArms.arm_EXLEN), case by case. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the state after EXLEN's field: length := hold, then the header crc over its two bytes when it is on *)
Definition el_s1 (s : inflate_state) (hold : Z) : inflate_state :=
  if hcrc_on s
  then iset_check (iset_length s (wrap32 hold)) (icrc32_upd (is_check (iset_length s (wrap32 hold))) [wrap8 hold; wrap8 (Z.shiftr hold 8)])
  else iset_length s (wrap32 hold).

Lemma arm_EXLEN_skip_run : forall s c r, Z.land (is_flags s) 1024 = 0 ->
  arm_EXLEN (mkW s c r) = arm_EXTRA (mkW (iset_mode s EXTRA) c r).
Proof.
  intros s c r Hf. unfold arm_EXLEN. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite Hf. cbn [Z.eqb negb]. rewrite abind_run, aret_eq. cbv beta iota. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_EXLEN_run : forall s c r r1, Z.land (is_flags s) 1024 <> 0 ->
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_EXLEN (mkW s c r) = arm_EXTRA (mkW (iset_mode (el_s1 s (ir_hold r1)) EXTRA) c (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros s c r r1 Hf HN. unfold arm_EXLEN. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, HN. cbv beta iota. mstep1 HOLD_eq. mstep1 us_eq. unfold el_s1.
  destruct (hcrc_on s).
  - unfold CRC2. mstep1 us_eq. rewrite INITBITS_eq. cbv beta iota. mstep1 set_mode_eq. reflexivity.
  - mstep1 (@aret_eq unit). rewrite INITBITS_eq. cbv beta iota. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_EXLEN_leave : forall s c r w1, Z.land (is_flags s) 1024 <> 0 ->
  NEEDBITS 16 (mkW s c r) = ALeave w1 -> arm_EXLEN (mkW s c r) = ALeave w1.
Proof.
  intros s c r w1 Hf HN. unfold arm_EXLEN. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, HN. reflexivity.
Qed.
End FXG.
