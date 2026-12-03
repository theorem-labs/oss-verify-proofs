(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflHdSA.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition arm_stmtAT (m : Z) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    Ck6aStmt.ck_tabs_shz0 M ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

Definition arm_stmtA0T (m : Z) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    Ck6aStmt.ck_tabs_shz0 M ->
    ca_hd v = 0 ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

Definition harm_stmtAT (m : Z) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte) (hb : hbufsA)
         (g : gz_header),
    Ck6aStmt.ck_tabs_shz0 M ->
    ictxA v -> IAFP v RNG -> ca_hd v <> 0 -> hctxA v RNG hb g ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    hrepA6 M (ca_hd v) hb g ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ harm_postA v w hb g M (dispatch_h ivar_16 (ca_flush v) (whd w (ca_hd v), g)) R' M' pc'.

Lemma arm_stmtAT_of : forall m, arm_stmtA m -> arm_stmtAT m.
Proof. intros m H v RNG w R M _. exact (H v RNG w R M). Qed.

Lemma arm_stmtA0T_of : forall m, arm_stmtA0 m -> arm_stmtA0T m.
Proof. intros m H v RNG w R M _. exact (H v RNG w R M). Qed.

Lemma arm_stmtA0T_of_T : forall m, arm_stmtAT m -> arm_stmtA0T m.
Proof. intros m H v RNG w R M TB _. exact (H v RNG w R M TB). Qed.

Lemma harm_stmtAT_of : forall m, harm_stmtA m -> harm_stmtAT m.
Proof. intros m H v RNG w R M hb g _. exact (H v RNG w R M hb g). Qed.

Definition loop_stmtAT : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    (forall (p : Z) (M2 : word -> option byte), p <= ca_NO v -> MFRAMEA v (ir_put (w_r w)) p M M2 ->
       Ck6aStmt.ck_tabs_shz0 M2) ->
    ca_hd v = 0 ->
    ictxA v -> IAFP v RNG ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    let '(stop, w') := inf_loop ivar_16 (ca_flush v) w in
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm (is_mode (w_s w)))) M s6a_rom) (mkst R' (zw (stop_pcA stop)) M' s6a_rom)
      /\ loop_postA v w stop w' R' M'
      /\ MFRAMEA v (ir_put (w_r w)) (ir_put (w_r w')) M M'.

Definition hloop_stmtAT : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte) (hb : hbufsA)
         (g : gz_header),
    (forall (p : Z) (M2 : word -> option byte), p <= ca_NO v -> MFRAMEAH v hb g (ir_put (w_r w)) p M M2 ->
       Ck6aStmt.ck_tabs_shz0 M2) ->
    ictxA v -> IAFP v RNG -> ca_hd v <> 0 -> hctxA v RNG hb g -> ZiHdKept.hfit g ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    hrepA6 M (ca_hd v) hb g ->
    let '(stop, x') := inf_loop_h ivar_16 (ca_flush v) (whd w (ca_hd v), g) in
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm (is_mode (w_s w)))) M s6a_rom)
        (mkst R' (zw (stop_pcA stop)) M' s6a_rom)
      /\ hdl_postA v w hb g stop x' R' M'
      /\ MFRAMEAH v hb (snd x') (ir_put (w_r w)) (ir_put (w_r (fst x'))) M M'.

Lemma loop_stmtAT_of : loop_stmtA -> loop_stmtAT.
Proof. intros H v RNG w R M _. exact (H v RNG w R M). Qed.

Lemma hloop_stmtAT_of : hloop_stmtA -> hloop_stmtAT.
Proof. intros H v RNG w R M hb g _. exact (H v RNG w R M hb g). Qed.

Lemma pinvc_put_noA : forall NI NO WN TOT0 w, pinvc NI NO WN TOT0 w -> ir_put (w_r w) <= NO.
Proof.
  intros NI NO WN TOT0 [s c r] (_ & LR & _). apply LRNGq_iff in LR. destruct LR as (_ & _ & RI & _).
  destruct RI as (_ & _ & _ & P1 & L1 & PL & _). cbn [w_r]. lia.
Qed.
End FXG.
