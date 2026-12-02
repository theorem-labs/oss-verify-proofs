(*                      (claim                               ;                C2; api r2         , ASan pin         ,
   lps         ): D17b/DUA/Tr2/Sp/RelroCellsA.v = the r2 port of         D17b/DUA/Sp/RelroCellsA.v (replay 0), 11-15 names
   kept.                          (stdout -> AddrAU.d_stdout) +              (8 From lines); by hand: the .got slot that
   holds &stdout, 11-15's NOSYM literal, is r2's AddrAU.a_dsl_vnote_v_4 (= ArmStmtA.A_GOT_STDOUT, ".got datum = &stdout").
   ExitA.ro_cells_relroA is          's r2 ExitA (d73c8712). The instance proofs of RelroLawsA.got_std_lawA /
   stdc_lawA (           RA-2: C3 discharges asan_lawsA_r2's GOTSTD / STDC rows with them). *)
(* S17 (         ,           , the D2 rebase): every image constant in this file is set 17's, moved from set 16 by
                     over the measured s16 -> s17 bands (.rodata +0, code +0x30 / +0x44 / +0x1d4 around dsl_step's
   D2 change and dslp_params_d2, .init/.fini_array +0x1d0, the rest of RELRO and all data +0x1c0, shadows with them;
   checked: ASAN_GLOBALS_A and UDESCS_A equal the s17 ELF's tables, artcells' static cells the s17 ELF's .data).
   'set-16' / 's16' in the comments below name the build they were first written for. *)
(*           (ASan layer, r1           , defect relro2       ,            H35): the instance proofs of
   RelroLawsA.got_std_lawA / stdc_lawA, the true forms of ACI_GOTSTD / ACI_STDC. The RELRO page is in the rw- segment
   seg2, so at a memory with no byte there (DeflPremA.relro_noneA) the spec's mrd and wview read the segment: the .got
   slot [a1115] holds &stdout and musl's `stdout` const [a1115] holds &__stdout_FILE, and both are writable views.
   r1: the two definitions moved to RelroLawsA (statement only), so the 30 files that cite them do not import ExitA.
   Proofs only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ExitA RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StdioFilesA.
Import ListNotations.
Open Scope Z_scope.

Notation mem := (word -> option byte).

(** a RELRO byte is writable at such a memory: the rw- segment backs it *)
Lemma relro_wview8A : forall (m : mem) A, DeflPremA.relro_noneA m -> (A = AddrAU.a_dsl_vnote_v_4 \/ A = AddrAU.d_stdout) ->
  forall i, 0 <= i < 8 -> wview psegs m (wa (A + i)) <> None.
Proof.
  intros m A HR HA i Hi. unfold wview.
  rewrite (HR (A + i)) by (unfold ABase.ARELRO_LO, ABase.ARELRO_HI; lia).
  assert (Ei : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
  destruct HA as [ -> | -> ];
    destruct Ei as [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | -> ]]]]]]]; vm_compute; discriminate.
Qed.

Lemma got_std_lawA_ok : RelroLawsA.got_std_lawA.
Proof.
  intros m HR. unfold ArmStmtA.A_GOT_STDOUT, ArmStmtA.A_STDOUT_CONST. split.
  - apply ExitA.ro_cells_relroA; [exact HR| | | cbn; tauto| vm_compute; reflexivity];
      unfold ABase.ARELRO_LO, ABase.ARELRO_HI; cbn; lia.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi.
    apply relro_wview8A; [exact HR| left; reflexivity| lia].
Qed.

Lemma stdc_lawA_ok : RelroLawsA.stdc_lawA.
Proof.
  intros m HR. unfold ArmStmtA.A_STDOUT_CONST. split.
  - apply ExitA.ro_cells_relroA; [exact HR| | | cbn; tauto| vm_compute; reflexivity];
      unfold ABase.ARELRO_LO, ABase.ARELRO_HI; cbn; lia.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi.
    apply relro_wview8A; [exact HR| right; reflexivity| lia].
Qed.
