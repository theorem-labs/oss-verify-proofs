(*                        (claim AU_A15 owner2;            ,     ): the pure facts the AU arm-15 proof (Pf/AU_A15_proof)
   composes with, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_lib.
   -     local copies, each cited: vnote_dA_mf / vnote_dA_dinv (         's Pf/AU_A21_lib.v         , the note's D-state step
     against A_ksiteS.mfA and dinv); the renderer lengths and the line's length / bytes (11-15       Both DUA/Sp/A_resetA.v
     l.120-150, udigits_aux_lengthR .. reset_line_bytesR; choice_zR l.93).
   - NEW: mfA_trans15 / mfA_arm_frame15 / mfA_sd_h15 (composing the arm's call frames into ArmSpecA.arm_frame).
   - the note's line, dsl.c fa6ddf48 l.1245 "inf_reset which=%u wb=%d rc=%d\n": the format is the shared
     Common/PrintfL/Printf_zfmts.ZF_inf_reset_which, the renderer fact the shared DU/Sp/U_zlines.zline_inf_reset (both in      ),
     the AU pin's string AddrAU.d___str__57 (PenvA's row; my walk's AU15_FMT). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DState VmRepA ArmSpecA DslMonad DslPrimD DslRunD DslZlibD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** the arm's call frames                                              *)
(* ===================================================================== *)

(** two call frames make one (their ticks and output add up) *)
Lemma mfA_trans15 : forall a b (d d1 d2 : DS), 0 <= a -> 0 <= b ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA a d d1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA b d1 d2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA (a + b) d d2.
Proof.
  intros a b d d1 d2 A0 B0 A B. destruct A, B.
  constructor; try congruence; try lia.
  - destruct mfa_out as [n1 E1], mfa_out0 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - destruct mfa_arena as [n1 E1], mfa_arena0 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
Qed.

(** a call frame of at most 64 ticks is an arm frame (ARM_TICKS_MAX = ARM_NOTES_MAX = 64) *)
Lemma mfA_arm_frame15 : forall k (d d' : DS), 0 <= k <= 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k d d' -> arm_frame d d'.
Proof.
  intros k d d' K A. destruct A.
  constructor; try congruence; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; try lia; assumption.
Qed.

(** a handle-table store (the op's hstore) is an empty frame *)
Lemma mfA_sd_h15 : forall (d : DS) h, d_pc d <= d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 0 d (sd_h d h).
Proof.
  intros d h PC. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(* ===================================================================== *)
(** **      the note's D-state step (         's Pf/AU_A21_lib.v)          *)
(* ===================================================================== *)
Lemma vnote_dA_mf : forall l (d : DS), zlength l <= 239 -> d_pc d <= d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 1 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l d).
Proof.
  intros l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.

Lemma vnote_dA_dinv : forall l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d ->
  dinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l d).
Proof.
  intros l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia.
Qed.

(* ===================================================================== *)
(** **      the note's line (11-15 Both DUA/Sp/A_resetA.v l.93, 120-150)  *)
(* ===================================================================== *)
Lemma choice_zR : forall b n, 0 <= b -> (0 < n)%N -> Z.of_N (Z.to_N b mod n) = b mod Z.of_N n.
Proof. intros b n B N0. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

Lemma udigits_aux_lengthR : forall f v, (List.length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux List.length]; [lia|].
  destruct (v =? 0); cbn [List.length]; [lia|]. rewrite length_app. cbn [List.length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthR : forall v, (1 <= List.length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [List.length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [List.length]. pose proof (udigits_aux_lengthR 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthR : forall v, (1 <= List.length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthR (- v)). pose proof (udecZ_lengthR v). destruct (v <? 0); cbn [List.length]; lia. Qed.

(** the model's line (Op15_r2.op_inf_reset_r2's note) *)
Definition reset_line_r2A (w : N) (b r : Z) : list Z :=
  DslBytes.s "inf_reset which="%string ++ udecN w ++ DslBytes.s " wb="%string ++ sdecZ b
    ++ DslBytes.s " rc="%string ++ sdecZ r ++ DslZlib.nl.

Lemma reset_line_lenR : forall (w : N) b r, 1 <= zlength (reset_line_r2A w b r) <= 239.
Proof.
  intros w b r. unfold reset_line_r2A, zlength, DslZlib.nl, udecN. cbv delta [DslBytes.byte].
  pose proof (udecZ_lengthR (Z.of_N w)) as L1. pose proof (sdecZ_lengthR b) as L2.
  pose proof (sdecZ_lengthR r) as L3. cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ (Z.of_N w)). generalize dependent (sdecZ b). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.

Lemma reset_line_bytesR : forall (w : N) b r, Forall (fun ch => 0 <= ch < 256) (reset_line_r2A w b r).
Proof.
  intros w b r. unfold reset_line_r2A, DslZlib.nl, udecN.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

(** the renderer: dsl.c's format with which (%u), wb (%d), rc (%d) gives the model's line (DU/Sp/U_zlines.zline_inf_reset) *)
Lemma line_inf_resetA : forall (w : N) b r, Z.of_N w < 2^32 -> -2^31 <= b < 2^31 -> -2^31 <= r < 2^31 ->
  renders OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_reset_which [PA_u (Z.of_N w); PA_i b; PA_i r]
    (reset_line_r2A w b r).
Proof.
  intros w b r W B R. unfold reset_line_r2A, udecN, DslZlib.nl.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.U_zlines.zline_inf_reset; lia.
Qed.

(** the format is PenvA's row at AddrAU.d___str__57 (my walk's AU15_FMT; the pin's 31 bytes + NUL) *)
Lemma fmt_static_inf_resetA :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.fmt_staticA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__57
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_reset_which = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fp_calls_inf_resetA : forall u b r,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.fp_calls
    (List.length OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_reset_which)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_reset_which [PA_u u; PA_i b; PA_i r] = [].
Proof. intros u b r. vm_compute. reflexivity. Qed.
