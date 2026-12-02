(*                      (claim AU_A21): the pure facts the AU arm-21 proof composes with (    local copies, each cited):
   the note's D-state step (sites/au/note_siteA_r2.vnote_dA) against A_ksiteS.mfA and ArmSpecA.dinv / arm_frame (this seat's
   U_A21_proof.v vnote_d_mf / vnote_d_dinv, 11-15 D17b/DP/Sp/PA_model.v:172,183, over the ASan D-state), the composition of two
   mfA 1 frames into an arm frame, and the note's line (dsl.c fa6ddf48 l.1395; this seat's U_A21_proof.v line facts). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DState VmRepA ArmSpecA DslMonad DslPrimD DslRunD DslZlibD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).

(** the note's D-state step is one mfA frame (U_A21_proof.v vnote_d_mf, ASan D-state, fold = true) *)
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

(** dinv rides through the note (U_A21_proof.v vnote_d_dinv, ASan D-state, fold = true) *)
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

(** two one-call frames (want_inf's mfA 1, the note's mfA 1) make an arm frame *)
Lemma arm_frame_mfA2 : forall (d d1 d4 : DS),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 1 d d1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 1 d1 d4 ->
  arm_frame d d4.
Proof.
  intros d d1 d4 A B. destruct A, B.
  constructor; try congruence; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; try lia.
  - destruct mfa_out as [n1 E1], mfa_out0 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - destruct mfa_arena as [n1 E1], mfa_arena0 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
Qed.

(** one call frame (want_inf's mfA 1) is an arm frame *)
Lemma arm_frame_mfA1 : forall (d d1 : DS),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 1 d d1 -> arm_frame d d1.
Proof.
  intros d d1 A. destruct A.
  constructor; try congruence; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; try lia; assumption.
Qed.

(** ---- the note's line (U_A21_proof.v l.233-293) ---- *)
Lemma udigits_aux_lengthA : forall f v, (List.length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux List.length]; [lia|].
  destruct (v =? 0); cbn [List.length]; [lia|]. rewrite length_app. cbn [List.length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthA : forall v, (1 <= List.length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [List.length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [List.length]. pose proof (udigits_aux_lengthA 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthA : forall v, (1 <= List.length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthA (- v)). pose proof (udecZ_lengthA v). destruct (v <? 0); cbn [List.length]; lia. Qed.

Definition FMT_inf_query_markA : list Z := str "inf_query mark=%ld" ++ [10; 0].
Definition query_line_r2A (mark : Z) : list Z := s"inf_query mark=" ++ sdecZ mark ++ nl.

Lemma line_inf_query_markA : forall mark, -2^63 <= mark < 2^63 ->
  renders FMT_inf_query_markA [PA_li mark] (query_line_r2A mark).
Proof. intros mark R. unfold FMT_inf_query_markA, query_line_r2A, nl. pp_line. Qed.

Lemma query_line_r2A_len : forall mark, 1 <= zlength (query_line_r2A mark) <= 239.
Proof.
  intros mark. unfold query_line_r2A, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_lengthA mark) as L1. cbv delta [DslBytes.byte] in L1.
  generalize dependent (sdecZ mark). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma query_line_r2A_bytes : forall mark, Forall (fun ch => 0 <= ch < 256) (query_line_r2A mark).
Proof.
  intros. unfold query_line_r2A, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** the format is PenvA's row at AddrAU.d___str__65 (the pin's 19 bytes + NUL) *)
Lemma fmt_static_inf_queryA :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.fmt_staticA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__65 FMT_inf_query_markA = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fp_calls_inf_queryA : forall mark,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.fp_calls (List.length FMT_inf_query_markA) FMT_inf_query_markA [PA_li mark] = [].
Proof. intros mark. vm_compute. reflexivity. Qed.
