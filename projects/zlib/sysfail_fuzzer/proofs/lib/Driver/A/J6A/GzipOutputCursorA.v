(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputTablesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputArmsA.
Import ListNotations.
Local Open Scope Z_scope.



Definition NPA (w : iw) : Prop := 4 <= ir_next (w_r w).    



Lemma NPA_c : forall s c r s' r', NPA (mkW s c r) -> 4 <= ir_next r' -> NPA (mkW s' c r').
Proof. intros s c r s' r' _ N0. unfold NPA. cbn [w_r]. exact N0. Qed.

 



Ltac a7nb :=
  cbn [w_r ir_next irset_bits irset_hold irset_next irset_in irset_ret];
  first [ assumption
        | repeat match goal with
                 | H : ?T |- _ =>
                     match type of T with
                     | Prop => lazymatch eval hnf in T with _ /\ _ => destruct H as [? ?] end
                     end
                 end;
          cbn [w_r ir_next irset_bits irset_hold irset_next irset_in irset_ret] in *; lia ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition arm_stmtAN (m : Z) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

Definition arm_stmtA0N (m : Z) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    ca_hd v = 0 ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

Definition arm_stmtATN (m : Z) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    Ck6aStmt.ck_tabs_shz0 M ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

Definition arm_stmtA0TN (m : Z) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    Ck6aStmt.ck_tabs_shz0 M ->
    ca_hd v = 0 ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

Definition arm_stmtA_HN (m : Z) (HP : icvA -> footprint -> (word -> option byte) -> Prop) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    HP v RNG M ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'
      /\ HP v RNG M'.

Definition arm_stmtA_WN (m : Z) (HP : icvA -> footprint -> (word -> option byte) -> Prop) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    GzipOutputArmsA.ENTRYA_W v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    HP v RNG M ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'
      /\ HP v RNG M'.

Definition arm_stmtA0THN (HP : icvA -> footprint -> (word -> option byte) -> Prop) (m : Z) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    Ck6aStmt.ck_tabs_shz0 M -> HP v RNG M ->
    ca_hd v = 0 ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

 
Lemma arm_stmtAN_of : forall m, arm_stmtA m -> arm_stmtAN m.
Proof. intros m H v RNG w R M _. exact (H v RNG w R M). Qed.
Lemma arm_stmtA0N_of : forall m, arm_stmtA0 m -> arm_stmtA0N m.
Proof. intros m H v RNG w R M _. exact (H v RNG w R M). Qed.
Lemma arm_stmtATN_of : forall m, arm_stmtAT m -> arm_stmtATN m.
Proof. intros m H v RNG w R M _. exact (H v RNG w R M). Qed.
Lemma arm_stmtA0TN_of : forall m, arm_stmtA0T m -> arm_stmtA0TN m.
Proof. intros m H v RNG w R M _. exact (H v RNG w R M). Qed.
Lemma arm_stmtA_HN_of : forall m HP, GzipOutputArmsA.arm_stmtA_H m HP -> arm_stmtA_HN m HP.
Proof. intros m HP H v RNG w R M _. exact (H v RNG w R M). Qed.
Lemma arm_stmtA_WN_of : forall m HP, GzipOutputArmsA.arm_stmtA_W m HP -> arm_stmtA_WN m HP.
Proof. intros m HP H v RNG w R M _. exact (H v RNG w R M). Qed.

 
Lemma arm_stmtA0N_of_N : forall m, arm_stmtAN m -> arm_stmtA0N m.
Proof. intros m H v RNG w R M N4 _. exact (H v RNG w R M N4). Qed.
Lemma arm_stmtATN_of_N : forall m, arm_stmtAN m -> arm_stmtATN m.
Proof. intros m H v RNG w R M N4 _. exact (H v RNG w R M N4). Qed.
Lemma arm_stmtA0TN_of_A0N : forall m, arm_stmtA0N m -> arm_stmtA0TN m.
Proof. intros m H v RNG w R M N4 _. exact (H v RNG w R M N4). Qed.
Lemma arm_stmtA0TN_of_TN : forall m, arm_stmtATN m -> arm_stmtA0TN m.
Proof. intros m H v RNG w R M N4 TB _. exact (H v RNG w R M N4 TB). Qed.
Lemma arm_stmtA0THN_of_TN : forall HP m, arm_stmtA0TN m -> arm_stmtA0THN HP m.
Proof. intros HP m H v RNG w R M N4 KT _ H0. exact (H v RNG w R M N4 KT H0). Qed.
Lemma arm_stmtA_HN_of_WN : forall m HP, arm_stmtA_WN m HP -> arm_stmtA_HN m HP.
Proof.
  intros m HP H v RNG w R M Np C FP Hm HE Hp HH.
  exact (H v RNG w R M Np C FP Hm (GzipOutputArmsA.ENTRYA_W_of v w R M HE) Hp HH).
Qed.
Lemma arm_stmtA0THN_of_HN : forall HP m, arm_stmtA_HN m HP -> arm_stmtA0THN HP m.
Proof.
  intros HP m H v RNG w R M N4 _ HH _ C FP Hm HE Hp.
  destruct (H v RNG w R M N4 C FP Hm HE Hp HH) as (R' & M' & pc' & MS & P & _).
  exists R', M', pc'. split; [exact MS | exact P].
Qed.



End FXG.
