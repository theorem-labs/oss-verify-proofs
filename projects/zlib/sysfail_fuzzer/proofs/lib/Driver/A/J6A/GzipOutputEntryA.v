(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflFr6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputCursorA.    
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section W.
  Variable v : icvA.
  Local Abbreviation S := (ca_S v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

   
  Definition ENTRYA_L (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    LMEMA v w M /\ LXA v w /\ LFIXA v R /\ LVARSA v w R /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).

  Lemma ENTRYA_L_of : forall w R M, ENTRYA v w R M -> ENTRYA_L w R M.
  Proof.
    intros w R M (HM & HX & (HF & HV & _) & C504 & _). split; [exact HM|]. split; [exact HX|].
    split; [exact HF|]. split; [exact HV | exact C504].
  Qed.
  

  Definition LFIXA7 (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (ca_CSP v) /\ getr R 8 = zw (ca_sp v) /\ getr R 9 = zw FA /\ getr R 18 = zw (ca_ZP v)
    /\ getr R 21 = zw SHB /\ getr R 25 = zw (ca_NF v) /\ getr R 24 = zw (shadow_of (ca_NF v))
    /\ getr R 1 = zw (S + 8) /\ getr R 30 = zw (shadow_of (S + 8))
    /\ getr R 31 = zw (S + 108) /\ getr R 28 = zw (S + 28)
    /\ getr R 3 = getr (ca_R0 v) 3 /\ getr R 4 = getr (ca_R0 v) 4 /\ getr R 10 = zw (ca_FK v).
  Definition ENTRYA_L7 (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    LMEMA v w M /\ LXA v w /\ LFIXA7 R /\ LVARSA v w R /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).

  Lemma LFIXA7_of : forall R, LFIXA v R -> LFIXA7 R.
  Proof.
    intros R (A2 & A8 & A9 & A18 & A25 & A23 & A20 & A1 & A30 & A31 & A28 & A7 & A3 & A4 & A10).
    repeat split; assumption.
  Qed.

  Lemma ENTRYA_L7_of : forall w R M, ENTRYA_L w R M -> ENTRYA_L7 w R M.
  Proof.
    intros w R M (HM & HX & HF & HV & C504). split; [exact HM|]. split; [exact HX|].
    split; [exact (LFIXA7_of R HF)|]. split; [exact HV | exact C504].
  Qed.
End W.

Section Stmts.
  Definition arm_stmtA_L (m : Z) : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      ictxA v -> IAFP v RNG ->
      is_mode (w_s w) = m ->
      ENTRYA_L v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'
        /\ res_frameN v w M (dispatch ivar_16 (ca_flush v) w) M'.

  Lemma arm_stmtA_of_L : forall m, arm_stmtA_L m -> arm_stmtA m.
  Proof.
    intros m H v RNG w R M C FP Hm HE Hp.
    destruct (H v RNG w R M C FP Hm (ENTRYA_L_of v w R M HE) Hp) as (R' & M' & pc' & MS & P & _).
    exists R', M', pc'. split; [exact MS | exact P].
  Qed.
   
  Definition arm_stmtA_LN (m : Z) : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      GzipOutputCursorA.NPA w ->
      ictxA v -> IAFP v RNG ->
      is_mode (w_s w) = m ->
      ENTRYA_L v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'
        /\ res_frameN v w M (dispatch ivar_16 (ca_flush v) w) M'.

  Lemma arm_stmtAN_of_LN : forall m, arm_stmtA_LN m -> GzipOutputCursorA.arm_stmtAN m.
  Proof.
    intros m H v RNG w R M NUw C FP Hm HE Hp.
    destruct (H v RNG w R M NUw C FP Hm (ENTRYA_L_of v w R M HE) Hp) as (R' & M' & pc' & MS & P & _).
    exists R', M', pc'. split; [exact MS | exact P].
  Qed.

  

  Definition arm_stmtA_L7 (m : Z) : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      ictxA v -> IAFP v RNG ->
      is_mode (w_s w) = m ->
      ENTRYA_L7 v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'
        /\ res_frameN v w M (dispatch ivar_16 (ca_flush v) w) M'.

  Lemma arm_stmtA_L_of_L7 : forall m, arm_stmtA_L7 m -> arm_stmtA_L m.
  Proof.
    intros m H v RNG w R M C FP Hm HE Hp. exact (H v RNG w R M C FP Hm (ENTRYA_L7_of v w R M HE) Hp).
  Qed.
End Stmts.
End FXG.
