(*         P2-D             the plain-image (P) twin of                 (md5         ), by rename (                                FlGen6u=J6P.FlGen6p       FlInf6u=J6P.FlInf6p       IS6=DP.Zi.IS6P       InfcClPinvU=J6P.InfcClPinvP       InfcLlU=J6P.InfcLlP       InffastClPinvU=J6P.InffastClPinvP). NEW. *)
(*        (E12,           ): the model of TIME (InflateArms.arm_TIME), case by case. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the state after TIME's field: the header crc over hold's four bytes when it is on *)
Definition tm_s1 (s : inflate_state) (hold : Z) : inflate_state :=
  if hcrc_on s
  then iset_check s (icrc32_upd (is_check s) [wrap8 hold; wrap8 (Z.shiftr hold 8); wrap8 (Z.shiftr hold 16); wrap8 (Z.shiftr hold 24)])
  else s.

Lemma arm_TIME_run : forall s c r r1,
  NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_TIME (mkW s c r) = arm_OS (mkW (iset_mode (tm_s1 s (ir_hold r1)) OS) c (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros s c r r1 HN. unfold arm_TIME. rewrite abind_run, HN. cbv beta iota.
  mstep1 HOLD_eq. rewrite abind_run, gs_eq. cbv beta iota. unfold tm_s1.
  destruct (hcrc_on s).
  - unfold CRC4. mstep1 us_eq. mstep1 INITBITS_eq. mstep1 set_mode_eq. reflexivity.
  - mstep1 (@aret_eq unit). mstep1 INITBITS_eq. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_TIME_leave : forall s c r w1,
  NEEDBITS 32 (mkW s c r) = ALeave w1 -> arm_TIME (mkW s c r) = ALeave w1.
Proof. intros s c r w1 HN. unfold arm_TIME. rewrite abind_run, HN. reflexivity. Qed.
End FXG.
