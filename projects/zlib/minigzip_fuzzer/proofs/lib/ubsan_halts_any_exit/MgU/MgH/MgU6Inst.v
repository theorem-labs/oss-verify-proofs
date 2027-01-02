(** * MgU.MgH.MgU6Inst — U6_PREM's instance at minigzip's UBSan image MU, from every field's theorem (       , TL 07:00Z
      item 1, 2026-11-04)

    U6 (MgU/MgH/MgUPrem) states at rme's MU zrd [GzZrdU.gr_zrdU], pc-inflate's [IInstRUi.zriUI gaddr] and        's MU
    table [GzStackTableMU.gzio_stack_of_mu] (       's u6_zrd_switch).  Field by field:
    - up_strlen              's MgU/GzInst/GzBridgesTWU [br_strlenW] (any callee table);
    - up_gzopen       rme's GzU/UGzOpenP [gzopen_ok_u] at the instance ([u6_gzopen]); its callees: malloc / free
                      (       's GzOblMgRd), strlen / snprintf "%s" (GzBridgesTWU), and OPEN / LSEEK at MU: section
                      hypotheses [HOPEN] / [HLSEEK] of [u6_inst], discharged in [u6_prem_of_infl] by        's
                      MgU/GzInst/GzOpenLseekMUI;
    - up_gzopen_ro    rme's MgU/MgH/MgU6Ro [u6_gzopen_ro] (GzU/UGzOpenRoP at the instance), from HOPEN / HLSEEK;
    - up_zrd_keep / up_zrdE_keep / up_zrd_frame, up_zri_keep / up_zri_frame: MgUPremLaws (GzZrdU's / IInstRUi's laws);
    - up_gz_write / up_gzclose_wr:        's MgU/GzInst/GzOblMgEUI (rme's GzOblMgEU with its five callees proved);
    - up_gzerror_w / up_gzerror_wfin / up_gzerror_r: rme's MgU/GzInst/GzOblMgEUT (no premise);
    - up_gzclose_rd:        's MgU/GzInst/GzOblMgRdT, with gz_error at MU from rme's GzOblMgEU ([u6_gz_error] / 2)
      and inflate from        's GzOblMgRdI;
    - up_gzread:        's GzOblMgRdI [gu_gzread_mu_i]; inflate's twelve model statements (pc-inflate's IInflSpecU
      boundary list) are NAMED PREMISES here [FFOKc .. ASKWB].
    No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzEnvW GzLawsW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require GzStackTableMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzZrdU GzOblMgEU GzOblMgEUT GzOblMgEUI GzOblMgRd GzOblMgRdT
  GzOblMgRdI GzBridgesTWU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UCallees UGzOpenP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstRUi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require InflA_LenF InflA_Cl3 InflA_ClS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require InflInvC InflCallC InflWb0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require MgFu MgUPrem MgUPremLaws MgU6Ro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzOpenLseekMUI.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require MgInfl12U.
Import ListNotations.
Open Scope Z_scope.

Section U6Inst.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The open MU callees of gzopen (no MU bridge yet). *)
Hypothesis HOPEN : forall vs, UCallees.open_cspec (gr_opsMg vs) MgU.GzInst.GzOblMgEU.gr_csMgU gaddr genvW gframeW.
Hypothesis HLSEEK : forall vs, UCallees.lseek_cspec (gr_opsMg vs) MgU.GzInst.GzOblMgEU.gr_csMgU gaddr genvW gframeW.
(** pc-inflate's twelve model statements (IInflSpecU's boundary list). *)
Hypothesis FFOKc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_LenF.ffok_stmt.
Hypothesis FASTOKc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_LenF.fastok_stmt.
Hypothesis CLPINVc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_Cl3.InflA_Codelens7.cl_pinv_stmt.
Hypothesis CBC : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_Cl3.InflA_Codelens10.cb_c_stmt.
Hypothesis LL1C : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_ClS.InflA_LenlensS.ll1_stepc_stmt.
Hypothesis LL2C : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_ClS.InflA_LenlensS.ll2c_stmt.
Hypothesis DISPATCH : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflInvC.dispatch_okc_stmt.
Hypothesis ENTRYC : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflCallC.entryc_stmt.
Hypothesis PADC : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.Infl6C.padc14_stmt.
Hypothesis RCC : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflCallC.rcc_stmt.
Hypothesis POSTC : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflCallC.postc_stmt.
Hypothesis ASKWB : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflWb0.askwb_stmt.

Local Ltac num := first [ apply Z.leb_le; vm_compute; reflexivity
                        | intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity ].

(** gzopen at the instance (rme's UBSan walk). *)
Lemma u6_gzopen : forall vs, gzopen_stmt usegs (gr_opsMg vs) gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr
  MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW.
Proof.
  intro vs.
  eapply GzU.UGzOpenP.gzopen_ok_u with (cstack_of := MgU.GzInst.GzOblMgEU.gr_csMgU) (client := gclientW).
  all: first [ solve [intros; reflexivity] | exact gW_owned_align | exact gW_env_laws | exact gW_heap_below
             | exact (MgU.GzInst.GzOblMgRd.gu_malloc vs) | exact (MgU.GzInst.GzOblMgRd.gu_free vs)
             | exact (MgU.GzInst.GzBridgesTWU.br_strlenW _)
             | (apply MgU.GzInst.GzBridgesTWU.br_snprintf1W; num)
             | exact (HOPEN vs) | exact (HLSEEK vs) | num ].
Qed.

(** gz_error, both forms, at MU (rme's GzOblMgEU, with        's strlen / snprintf "%s%s%s" at MU). *)
Local Ltac eu vs :=
  first [ exact MgU.GzInst.GzOblMgEUT.mu_stk_nn | exact MgU.GzInst.GzOblMgEUT.mu_wr_budgets_mu
        | exact MgU.GzInst.GzOblMgEUI.gu_strlen_mu | exact MgU.GzInst.GzOblMgEUI.gu_snprintf3_mu
        | exact MgU.GzInst.GzOblMgEUI.gu_memset_mu | exact MgU.GzInst.GzOblMgEUI.gu_memcpy_mu
        | exact (MgU.GzInst.GzOblMgEUI.gu_write_mu vs) ].

Lemma u6_gz_error : forall vs, gz_error_stmt usegs (gr_opsMg vs) gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr
  genvW gframeW.
Proof. intro vs. eapply (MgU.GzInst.GzOblMgEU.gu_gz_error vs). all: eu vs. Qed.

Lemma u6_gz_error2 : forall vs, gz_error_stmt2 usegs (gr_opsMg vs) gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr
  genvW gframeW.
Proof. intro vs. eapply (MgU.GzInst.GzOblMgEU.gu_gz_error2 vs). all: eu vs. Qed.

(** inflate at the instance (       's GzOblMgRdI, pc-inflate's IInflSpecU with its twelve premises). *)
Lemma u6_inflate : forall vs, MgU.GzR.GzReadCallsG.inflate_specN usegs (gr_opsMg vs) (gr_xs XInflate) gaddr
  (IInstRUi.zriUI gaddr) gr_i_tin gr_i_tout gr_iblocks genvW gframeW gclientW.
Proof.
  intro vs.
  exact (MgU.GzInst.GzOblMgRdI.gu_inflate vs FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ASKWB).
Qed.

Local Ltac rd vs :=
  first [ exact MgU.GzInst.GzZrdU.grU_zrd_frame | exact MgU.GzInst.GzZrdU.grU_zrd_keep
        | exact (u6_gz_error vs) | exact (u6_gz_error2 vs) | exact (u6_inflate vs) ].

(** U6's record at the instance. *)
Lemma u6_inst : MgU.MgH.MgUPrem.u6_prem CE__ RN__.
Proof.
  (*        2026-11-12 (zlib 1.4): an eleventh argument, gz_error's second form (MgUPrem's up_gz_error2) *)
  refine (MgU.MgH.MgUPremLaws.mk_u6_prem _ _ _ _ _ _ _ _ _ _ _).
  - exact (fun cstk => MgU.GzInst.GzBridgesTWU.br_strlenW cstk).
  - exact u6_gzopen.
  - exact (MgU.MgH.MgU6Ro.u6_gzopen_ro HOPEN HLSEEK).
  - exact (fun vs gf => MgU.GzInst.GzOblMgEUI.gu_gz_write_mu_i vs gf).
  - exact (fun vs => u6_gz_error2 vs).
  - exact (fun vs gf => MgU.GzInst.GzOblMgEUI.gu_gzclose_wr_mu_i vs gf).
  - exact (fun vs => MgU.GzInst.GzOblMgEUT.gu_gzerror_w_mu vs).
  - exact (fun vs => MgU.GzInst.GzOblMgEUT.gu_gzerror_wfin_mu vs).
  - intros vs gf. eapply (MgU.GzInst.GzOblMgRdT.gu_gzclose_rd_mu vs gf). all: rd vs.
  - intros vs gf. eapply (MgU.GzInst.GzOblMgRdI.gu_gzread_mu_i vs FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC
                            PADC RCC POSTC ASKWB gf). all: rd vs.
  - exact (fun vs => MgU.GzInst.GzOblMgEUT.gu_gzerror_r_mu vs).
Qed.

End U6Inst.

(** U6_PREM from its named premises: OPEN / LSEEK at MU, the rodata gzopen at MU, and inflate's twelve statements. *)
Theorem u6_prem_of_open : forall
  (HOPEN : forall (CE__ : Ceiling) (RN__ : RunRnd) vs,
             UCallees.open_cspec (gr_opsMg vs) MgU.GzInst.GzOblMgEU.gr_csMgU gaddr genvW gframeW)
  (HLSEEK : forall (CE__ : Ceiling) (RN__ : RunRnd) vs,
              UCallees.lseek_cspec (gr_opsMg vs) MgU.GzInst.GzOblMgEU.gr_csMgU gaddr genvW gframeW),
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_LenF.ffok_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_LenF.fastok_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_Cl3.InflA_Codelens10.cb_c_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_ClS.InflA_LenlensS.ll2c_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflInvC.dispatch_okc_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflCallC.entryc_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.Infl6C.padc14_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflCallC.rcc_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflCallC.postc_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflWb0.askwb_stmt ->
  MgU.MgH.MgUPrem.U6_PREM.
Proof.
  intros HOPEN HLSEEK F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6 CE RN.
  exact (@u6_inst CE RN (HOPEN CE RN) (HLSEEK CE RN) F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6).
Qed.

(** OPEN / LSEEK at MU are        's MgU/GzInst/GzOpenLseekMUI [gu_open_mu] / [gu_lseek_mu]: U6_PREM from inflate's twelve
    model statements alone. *)
Theorem u6_prem_of_infl :
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_LenF.ffok_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_LenF.fastok_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_Cl3.InflA_Codelens10.cb_c_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_ClS.InflA_LenlensS.ll2c_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflInvC.dispatch_okc_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflCallC.entryc_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.Infl6C.padc14_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflCallC.rcc_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflCallC.postc_stmt ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflWb0.askwb_stmt ->
  MgU.MgH.MgUPrem.U6_PREM.
Proof.
  exact (u6_prem_of_open (fun CE RN => @MgU.GzInst.GzOpenLseekMUI.gu_open_mu CE RN)
                         (fun CE RN => @MgU.GzInst.GzOpenLseekMUI.gu_lseek_mu CE RN)).
Qed.

(** inflate's twelve model statements are        's MgU/MgH/MgInfl12U [mu_ffokc] .. [mu_askwb] (closed): U6_PREM with no
    premise. *)
Theorem u6_prem_closed : MgU.MgH.MgUPrem.U6_PREM.
Proof.
  exact (u6_prem_of_infl MgU.MgH.MgInfl12U.mu_ffokc MgU.MgH.MgInfl12U.mu_fastokc MgU.MgH.MgInfl12U.mu_clpinvc
           MgU.MgH.MgInfl12U.mu_cbc MgU.MgH.MgInfl12U.mu_ll1c MgU.MgH.MgInfl12U.mu_ll2c MgU.MgH.MgInfl12U.mu_dispatch
           MgU.MgH.MgInfl12U.mu_entryc MgU.MgH.MgInfl12U.mu_padc MgU.MgH.MgInfl12U.mu_rcc MgU.MgH.MgInfl12U.mu_postc
           MgU.MgH.MgInfl12U.mu_askwb).
Qed.
