(* pc-inflate U5 P4c/P5 port, 2026-11-04: the J6U (minigzip-ubsan) twin of InflArmN6p.v (md5 ea78e6e2), made by          's
   token map, then fixed by hand where the build says so. *)
(* g-residue (HNE-2 plain P4c, 2026-11-02; pc-inflate 17:53Z item 2 and 18:54Z): the plain arm statements with NPA w at
   the arm's entry as their FIRST premise, word for word             's J6A/InflArmN6a shape. gzio calls inflate with
   next_in at its buffer's start, so the 4 bytes below it are not the pad (InflCtx6's lm_in is cells4: [I0 + 4,
   I0 + NI) only). An arm reads at next' >= next >= 4; LEN's fast path also takes the plain record w0, which
   inflate_fast's contract reads at I0 + 4 with no pad. The loop (InflLoop6) keeps spec/zmodel/InflateNoUnder.NU with
   nu_dispatch and gives each arm NPA_of_NU; a fall-through into another arm's code gets NPA by NPA_c.
   - arm_stmtN / arm_stmt0N: InflCtx6's arm_stmt / arm_stmt0 with NPA;
   - the lifts: every old form gives its N-form (an arm that reads no input keeps its proof), and arm_stmtN gives
     arm_stmt0N. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateNoUnder InflateNoUnderMid.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require Import InflInvC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflRod6 InflCtx6.
Import ListNotations.
Local Open Scope Z_scope.

(** ** What an arm takes at its entry: next past the pad, and the record is a padded one (its input carries the 4-byte
    pad, so LEN's fast path can call inflate_fast's contract at the plain record with base I0 + 4) *)
Definition NPA (w : iw) : Prop := 4 <= ir_next (w_r w) /\ exists w0, w = wpad w0.

(** the loop's NU gives it *)
Lemma NPA_of_NU : forall NI NO WN TOT0 w, InflateNoUnder.NU NI NO WN TOT0 w -> NPA w.
Proof.
  intros NI NO WN TOT0 w H. split; [exact (proj1 (InflateNoUnder.nu_next _ _ _ _ _ H))|].
  destruct H as (w0 & E & _). exists w0. exact E.
Qed.

(** a record inside an arm (any state and C locals, the same icall) is padded too: for a fall-through into another
    arm's code (CODELENS -> LEN_), whose statement is then applied at the record reached so far *)
Lemma NPA_c : forall s c r s' r', NPA (mkW s c r) -> 4 <= ir_next r' -> NPA (mkW s' c r').
Proof.
  intros s c r s' r' (_ & w0 & E) N4. split; [exact N4|].
  destruct w0 as [s0 c0 r0]. unfold wpad in E. cbn [w_s w_c w_r] in E. injection E as Es Ec Er. clear Es Er.
  exists (mkW s' c0 (irset_in (irset_next r' (ir_next r' - 4)) (ir_in r' - 4))).
  unfold wpad. cbn [w_s w_c w_r]. rewrite Ec. f_equal.
  destruct r' as [q0 q1 q2 q3 q4 q5 q6 q7 q8]. unfold irset_in, irset_next.
  cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret]. f_equal; lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** ** The N-forms *)
Definition arm_stmtN (m : Z) : Prop :=
  forall (v : icv) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    ictx v ->
    is_mode (w_s w) = m ->
    ENTRY v w R M ->
    pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (arm6_pc m)) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v w M (dispatch ivar_ref (cv_flush v) w) R' M' pc'.

Definition arm_stmt0N (m : Z) : Prop :=
  forall (v : icv) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    cv_hd v = 0 ->
    ictx v ->
    is_mode (w_s w) = m ->
    ENTRY v w R M ->
    pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (arm6_pc m)) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v w M (dispatch ivar_ref (cv_flush v) w) R' M' pc'.

(** ** An arm that reads no input keeps its old proof *)
Lemma arm_stmtN_of : forall m, arm_stmt m -> arm_stmtN m.
Proof. intros m H v w R M _. exact (H v w R M). Qed.
Lemma arm_stmt0N_of : forall m, arm_stmt0 m -> arm_stmt0N m.
Proof. intros m H v w R M _. exact (H v w R M). Qed.

(** ** The N-form along the old lift *)
Lemma arm_stmt0N_of_N : forall m, arm_stmtN m -> arm_stmt0N m.
Proof. intros m H v w R M N4 _. exact (H v w R M N4). Qed.

(** ** The NU-forms (            's arm_stmtANU / arm_stmtA0THNU shape, pc-inflate's (A) 19:18Z): LEN's fast path
    calls inflate_fast's contract at the plain record w0 of NU, which needs pinv of w0; LEN, LEN_ and the arms that fall
    through into LEN_ (CODELENS, LENLENS, TABLE) take NU itself. The loop hands every arm NU; an NPA arm lifts. *)
Definition NUv (v : icv) (w : iw) : Prop := InflateNoUnder.NU (cv_NI v - 4) (cv_NO v) (cv_WN v) (cv_TOT0 v) w.

Lemma NPA_of_NUv : forall v w, NUv v w -> NPA w.
Proof. intros v w H. exact (NPA_of_NU _ _ _ _ w H). Qed.

Definition arm_stmtNU (m : Z) : Prop :=
  forall (v : icv) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NUv v w ->
    ictx v ->
    is_mode (w_s w) = m ->
    ENTRY v w R M ->
    pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (arm6_pc m)) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v w M (dispatch ivar_ref (cv_flush v) w) R' M' pc'.

Definition arm_stmt0NU (m : Z) : Prop :=
  forall (v : icv) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NUv v w ->
    cv_hd v = 0 ->
    ictx v ->
    is_mode (w_s w) = m ->
    ENTRY v w R M ->
    pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (arm6_pc m)) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v w M (dispatch ivar_ref (cv_flush v) w) R' M' pc'.

(** NU at a record a walk reaches inside one dispatch with the same icall and r up to ret (CODELENS -> LEN_,
    LENLENS -> CODELENS), from NU at some record of that icall and r, the new record's pinvc, and bits < 8
    (            's InflateNoUnderMid.NU_c) *)
Lemma nu_ret_mode : forall v s c r s', NUv v (mkW s c r) ->
  pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s' c (irset_ret r 0)) -> ir_bits r < 8 ->
  NUv v (mkW s' c (irset_ret r 0)).
Proof.
  intros v s c r s' HN HP B8. unfold NUv in *.
  pose proof (InflateNoUnder.nu_next _ _ _ _ _ HN) as [N4 _]. cbn [w_r] in N4.
  apply (InflateNoUnderMid.NU_c _ _ _ _ s c r); [exact HN | exact HP | destruct r; exact N4 |].
  apply InflateNoUnderMid.binv_bits8. destruct r; exact B8.
Qed.

Lemma arm_stmt0NU_of_N : forall m, arm_stmt0N m -> arm_stmt0NU m.
Proof. intros m H v w R M HN. exact (H v w R M (NPA_of_NUv v w HN)). Qed.
Lemma arm_stmt0NU_of_NU : forall m, arm_stmtNU m -> arm_stmt0NU m.
Proof. intros m H v w R M HN _. exact (H v w R M HN). Qed.

End FXG.
