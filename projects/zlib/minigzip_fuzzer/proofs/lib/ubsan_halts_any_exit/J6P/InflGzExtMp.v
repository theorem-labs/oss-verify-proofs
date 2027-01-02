(*         P2-D 2026-10-30: the plain-image (P) twin of J6U/InflGzExtM.v (md5 1a6307eb), by rename (                  --pname --mod FlGen6u=J6P.FlGen6p --mod FlInf6u=J6P.FlInf6p --mod IS6=DP.Zi.IS6P --mod InfcClPinvU=J6P.InfcClPinvP --mod InfcLlU=J6P.InfcLlP --mod InffastClPinvU=J6P.InffastClPinvP). NEW. *)
(*        (E12, 2026-10-30): the model of EXTRA (InflateArms.arm_EXTRA), case by case: FEXTRA clear; FEXTRA set with
   nothing to take (copy = min(have, length) = 0); FEXTRA set taking copy bytes. cm_s1 / cm_r1 are InflGzComM's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmLib6p InflGzComMp.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Definition ex_copy (s : inflate_state) (r : iregs) : Z := if ir_have r <? is_length s then ir_have r else is_length s.
(** the state after taking copy bytes: the header crc over them (cm_s1), length -= copy *)
Definition ex_s1 (s : inflate_state) (c : icall) (r : iregs) (copy : Z) : inflate_state :=
  iset_length (cm_s1 s c r copy) (wrap32 (is_length (cm_s1 s c r copy) - copy)).
Lemma ex_s1_length : forall s c r copy, is_length (ex_s1 s c r copy) = wrap32 (is_length s - copy).
Proof. intros s c r copy. unfold ex_s1, cm_s1. destruct (hcrc_on s); reflexivity. Qed.

Lemma arm_EXTRA_skip_run : forall s c r, Z.land (is_flags s) 1024 = 0 ->
  arm_EXTRA (mkW s c r) = arm_NAME (mkW (iset_mode (iset_length s 0) NAME) c r).
Proof.
  intros s c r Hf. unfold arm_EXTRA. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite Hf. cbn [Z.eqb negb]. rewrite abind_run, aret_eq. cbv beta iota. mstep1 us_eq. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_EXTRA_zero_run : forall s c r, Z.land (is_flags s) 1024 <> 0 -> ex_copy s r = 0 ->
  arm_EXTRA (mkW s c r)
  = if negb (is_length s =? 0) then ALeave (mkW s c r) else arm_NAME (mkW (iset_mode (iset_length s 0) NAME) c r).
Proof.
  intros s c r Hf Hc. unfold arm_EXTRA. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, gr_eq. cbv beta iota. unfold ex_copy in Hc. rewrite Hc. cbn [Z.eqb negb].
  rewrite abind_run, aret_eq. cbv beta iota. mstep1 (@gs_eq inflate_state).
  destruct (negb (is_length s =? 0)); rewrite aret_eq; cbv beta iota; [reflexivity | mstep1 us_eq; mstep1 set_mode_eq; reflexivity].
Qed.

Lemma arm_EXTRA_copy_run : forall s c r, Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 ->
  arm_EXTRA (mkW s c r)
  = if negb (is_length (ex_s1 s c r (ex_copy s r)) =? 0) then ALeave (mkW (ex_s1 s c r (ex_copy s r)) c (cm_r1 r (ex_copy s r)))
    else arm_NAME (mkW (iset_mode (iset_length (ex_s1 s c r (ex_copy s r)) 0) NAME) c (cm_r1 r (ex_copy s r))).
Proof.
  intros s c r Hf Hc. unfold arm_EXTRA. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, gr_eq. cbv beta iota. fold (ex_copy s r). rewrite (proj2 (Z.eqb_neq _ _) Hc). cbn [negb].
  unfold ex_s1, cm_s1, cm_r1.
  destruct (hcrc_on s).
  - rewrite abind_run, abind_run. unfold crc_input at 1. cbv beta iota. unfold wset_s. cbn [w_s w_c w_r].
    mstep1 ur_eq. unfold wset_r. cbn [w_s w_c w_r]. rewrite us_eq. cbv beta iota. mstep1 (@gs_eq inflate_state).
    match goal with |- context [if negb (?x =? 0) then aret false else aret true] => destruct (negb (x =? 0)) end;
      rewrite aret_eq; cbv beta iota; [reflexivity | mstep1 us_eq; mstep1 set_mode_eq; reflexivity].
  - rewrite abind_run, abind_run, aret_eq. cbv beta iota. mstep1 ur_eq. rewrite us_eq. cbv beta iota. mstep1 (@gs_eq inflate_state).
    match goal with |- context [if negb (?x =? 0) then aret false else aret true] => destruct (negb (x =? 0)) end;
      rewrite aret_eq; cbv beta iota; [reflexivity | mstep1 us_eq; mstep1 set_mode_eq; reflexivity].
Qed.
End FXG.
