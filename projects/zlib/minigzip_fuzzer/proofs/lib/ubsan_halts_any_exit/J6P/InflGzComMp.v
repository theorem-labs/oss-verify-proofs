(*         P2-D 2026-10-30: the plain-image (P) twin of J6U/InflGzComM.v (md5 01798f64), by rename (                  --pname --mod FlGen6u=J6P.FlGen6p --mod FlInf6u=J6P.FlInf6p --mod IS6=DP.Zi.IS6P --mod InfcClPinvU=J6P.InfcClPinvP --mod InfcLlU=J6P.InfcLlP --mod InffastClPinvU=J6P.InffastClPinvP). NEW. *)
(*        (E12, 2026-10-30): the model of COMMENT (InflateArms.arm_COMMENT = name_like 4096, then HCRC or leave), case by case. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmLib6p.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** the state after the scan: check updated when the header crc is on; have -= copy, next += copy *)
Definition cm_s1 (s : inflate_state) (c : icall) (r : iregs) (copy : Z) : inflate_state :=
  if hcrc_on s then iset_check s (icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) copy)) else s.
Definition cm_r1 (r : iregs) (copy : Z) : iregs :=
  irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy).

Lemma arm_COMMENT_skip_run : forall s c r, Z.land (is_flags s) 4096 = 0 ->
  arm_COMMENT (mkW s c r) = arm_HCRC (mkW (iset_mode s HCRC) c r).
Proof.
  intros s c r Hf. unfold arm_COMMENT, name_like. rewrite abind_run, abind_run, gs_eq. cbv beta iota.
  rewrite Hf. cbn [Z.eqb negb]. rewrite aret_eq. cbv beta iota. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_COMMENT_dry_run : forall s c r, Z.land (is_flags s) 4096 <> 0 -> ir_have r = 0 ->
  arm_COMMENT (mkW s c r) = ALeave (mkW s c r).
Proof.
  intros s c r Hf Hh. unfold arm_COMMENT, name_like. rewrite abind_run, abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, gr_eq. cbv beta iota. rewrite Hh. cbn [Z.eqb]. rewrite aret_eq. cbv beta iota. reflexivity.
Qed.

Lemma arm_COMMENT_scan_run : forall s c r copy len, Z.land (is_flags s) 4096 <> 0 -> ir_have r <> 0 ->
  scan_zero (ic_input c) (ir_next r) (ir_have r) = (copy, len) ->
  arm_COMMENT (mkW s c r)
  = if negb (len =? 0) then ALeave (mkW (cm_s1 s c r copy) c (cm_r1 r copy))
    else arm_HCRC (mkW (iset_mode (cm_s1 s c r copy) HCRC) c (cm_r1 r copy)).
Proof.
  intros s c r copy len Hf Hh Hsz. unfold arm_COMMENT, name_like. rewrite abind_run, abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, gr_eq. cbv beta iota. rewrite (proj2 (Z.eqb_neq _ _) Hh).
  rewrite abind_run. unfold aget at 1. cbv beta iota. change (w_c (mkW s c r)) with c.
  rewrite Hsz. cbv beta iota. unfold cm_s1, cm_r1.
  destruct (hcrc_on s).
  - rewrite abind_run. unfold crc_input at 1. cbv beta iota. unfold wset_s. cbn [w_s w_c w_r].
    mstep1 ur_eq. unfold wset_r. cbn [w_s w_c w_r].
    destruct (negb (len =? 0)); rewrite aret_eq; cbv beta iota; [reflexivity | mstep1 set_mode_eq; reflexivity].
  - rewrite abind_run, aret_eq. cbv beta iota. mstep1 ur_eq.
    destruct (negb (len =? 0)); rewrite aret_eq; cbv beta iota; [reflexivity | mstep1 set_mode_eq; reflexivity].
Qed.
End FXG.
