(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap DslZlibS StrError GzReadM GzReadRun GzStateS GzEAKeepLoad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS kill_stmtS GzCloseS DPSImg AddrPS RMalloc_iface SchedRepS
  RMallocTree RMallocRep GzSetparamsS GzCallConcP GzRdOpsP GzReadP GzReadPW2 GzRocDS GzqStmtPSK GzWriteSc GzPutStmtPS
  GzWriteDS GzFlushPS5K.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require dcopy_call_siteS deflate_push_siteOS deflateReset_siteOS
  inflateInit2_siteOS inflateInit__siteOS keep_cur_defO_stmtS want_def_site_stmtOS LibRepCurDef_r2 gzgets_siteP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AsmArmsP_0008 AsmArmsP_02 AsmArmsP_0916 AsmArmsP_1724
  AsmArmsP_2557 AsmArmsP_3758 AsmArmsP_3951 AsmArmsP_4042 AsmArmsP_4355 AsmArmsP_44 AsmArmsP_45 AsmArmsP_47 AsmArmsP_49
  AsmArmsP_5051 AsmArmsP_33 AsmArmsP_3536 AsmArmsP_39 AsmArmsP_46 KeepCurDefBindP AsmClosersP AsmGlueP49 AsmGlueP38
  AsmClosersP2 AsmClosersP3 AsmSitesP AsmCloserGzsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCloseTopP_c G_putc_Cinst GzOpenTopP.
Open Scope Z_scope.

 
Lemma asm_arm_cases : forall k : N, (k < 59)%N -> List.In k (List.map N.of_nat (List.seq 0%nat 59%nat)).
Proof.
  intros k Hk. apply List.in_map_iff. exists (N.to_nat k). split.
  - apply N2Nat.id.
  - apply List.in_seq. lia.
Qed.

Section ComposeP.
   
  Hypothesis ARM48 : forall (rc : runConstT),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_A48.S_A48_stmt ZS KD KI KG SD SI SG SF LIBP HPP.

   
  #[local] Ltac cglue rc := lazymatch goal with
    | |- forall _ : runConstT, _ => exact (fun r : runConstT => @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCloseTopP_c.gzclose_top_c r)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.kill_stmtS.KILL_S_stmt] =>
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0008.asm_kill_P;
        exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCloseTopP_c.gzclose_top_c rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_def_site_stmtOS.want_def_site_stmtOS_stmt] =>
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0008.asm_wd_P;
        exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCloseTopP_c.gzclose_top_c rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_r_mis_spec_s_stmt] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP.cl_gzclose_r_mis rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_w_mis_spec_s_stmt] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP.cl_gzclose_w_mis rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_r_spec_s_stmt] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP.cl_gzclose_r rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_w_spec_s_stmt] =>
        exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCloseTopP_c.gzclose_w_inst_c rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_spec_s_stmt] =>
        exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCloseTopP_c.gzclose_top_c rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.dcopy_call_siteS.dcopy_call_siteS_stmt] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmSitesP.st_dc rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflate_push_siteOS.deflate_push_siteOS_stmt] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmSitesP.st_dpush rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateReset_siteOS.deflateReset_siteOS_body] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmSitesP.st_dres rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflateInit2_siteOS.inflateInit2_siteOS_stmt] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmSitesP.st_init2 rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflateInit__siteOS.inflateInit__siteOS_stmt] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmSitesP.st_init_ rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.keep_cur_defO_stmtS.keep_cur_defO_stmtS_stmt] =>
        exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.KeepCurDefBindP.keep_cur_defO_bound rc
                 (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCloseTopP_c.gzclose_top_c rc))
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2.LibRepCur_def_cells_r2_stmt] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP.cl_lrc_cells rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2.LibRepCur_def_frame_r2_stmt] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP.cl_lrc_frame rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzSetparamsS.gzsetparams_stmtP] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP2.cl_gzsp rc)
    | |- 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmGlueP38.SP38_P <= _ =>
        exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP2.cl_gzsp_le
    | |- 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmGlueP49.DF49_P <= _ =>
        exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmGlueP49.hdf_49_P
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRdOpsP.gzfread_stmtWRK] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP3.cl_gzfr rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadP.rep] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP2.cl_gzrf rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadPW2.gz_read_stmtPW2] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP.cl_gzread rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRdOpsP.gzungetc_stmtWRK] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP.cl_gzu rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.gzgets_siteP.gzgets_siteP_stmt] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmCloserGzsP.cl_gzs rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzqStmtPSK.gzdirect_stmtPSK] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP.cl_gzd rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteSc.gzwrite_stmtPc] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP.cl_gzw rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzPutStmtPS.gzfwrite_stmtPS] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP.cl_gzfw rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzPutStmtPS.gzputs_stmtPS] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmClosersP.cl_gzputs rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzPutStmtPS.gzputc_stmtPS] =>
        exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.G_putc_Cinst.gzputc_closerP rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_3536.H_GZOPEN_T] =>
        exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzOpenTopP.gzopen_spec_s_Ptop rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzFlushPS5K.gzflush_spec_s5K_stmt] =>
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmGlueP49.gzfl_49_P rc)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_A48.S_A48_stmt] => exact (ARM48 rc)
    end.

   
  #[local] Ltac pick rc k := lazymatch k with
    | 0%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0008.arm_0_P
    | 1%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0008.arm_1_P
    | 2%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_02.arm_2_P
    | 3%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0008.arm_3_P
    | 4%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0008.arm_4_P
    | 5%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0008.arm_5_P
    | 6%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0008.arm_6_P
    | 7%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0008.arm_7_P
    | 8%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0008.arm_8_P
    | 9%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0916.arm_9_P
    | 10%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0916.arm_10_P
    | 11%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0916.arm_11_P
    | 12%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0916.arm_12_P
    | 13%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0916.arm_13_P
    | 14%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0916.arm_14_P
    | 15%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0916.arm_15_P
    | 16%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0916.arm_16_P
    | 17%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_1724.arm_17_P
    | 18%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_1724.arm_18_P
    | 19%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_1724.arm_19_P
    | 20%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_1724.arm_20_P
    | 21%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_1724.arm_21_P
    | 22%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_1724.arm_22_P
    | 23%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_1724.arm_23_P
    | 24%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_1724.arm_24_P
    | 25%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_2557.arm_25_P
    | 26%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_2557.arm_26_P
    | 28%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_2557.arm_28_P
    | 29%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_2557.arm_29_P
    | 30%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_2557.arm_30_P
    | 31%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_2557.arm_31_P
    | 32%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_2557.arm_32_P
    | 33%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_33.arm_33_P
    | 34%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_2557.arm_34_P
    | 35%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_3536.arm_35_P
    | 36%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_3536.arm_36_P
    | 37%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_3758.arm_37_P
    | 38%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_3758.arm_38_P
                with (SP38 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmGlueP38.SP38_P)
    | 39%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_39.arm_39_P
    | 40%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_4042.arm_40_P
    | 41%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_4042.arm_41_P
    | 42%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_4042.arm_42_P
    | 43%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_4355.arm_43_P
    | 44%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_44.arm_44_P
    | 45%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_45.arm_45_P
    | 46%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_46.arm_46_P
    | 47%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_47.arm_47_P
    | 48%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_3951.arm_48_P
    | 49%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_49.arm_49_P
                with (DF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmGlueP49.DF49_P)
    | 50%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_5051.arm_50_P
    | 51%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_5051.arm_51_P
    | 52%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_3758.arm_52_P
    | 53%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_3758.arm_53_P
    | 54%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_3758.arm_54_P
    | 55%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_4355.arm_55_P
    | 56%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_3758.arm_56_P
    | 57%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_2557.arm_57_P
    | 58%N => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_3758.arm_58_P
    end.

   
  Lemma arms_P : forall (rc : runConstT) k, (k < 59)%N -> k <> 27%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP k.
  Proof.
    intros rc k Hk H27.
    pose proof (asm_arm_cases k Hk) as Hin. vm_compute in Hin.
    repeat match type of Hin with
           | _ \/ _ => destruct Hin as [<- | Hin]
           | False => destruct Hin
           end.
    all: lazymatch goal with
         | |- ?F ?k => let k' := eval vm_compute in k in change (F k');
                       first [ exfalso; apply H27; reflexivity | pick rc k' ]
         end.
    all: cglue rc.
    Unshelve. all: exact rc.
  Qed.

   
  Lemma arm27_P : forall (rc : runConstT),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 27%N.
  Proof.
    intros rc. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_2557.arm_27_P.
    all: cglue rc.
    Unshelve. all: exact rc.
  Qed.

   
  Lemma kill_P : forall (rc : runConstT), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.kill_stmtS.KILL_S_stmt KD KI KG LIBP HPP.
  Proof.
    intros rc. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_0008.asm_kill_P.
    all: cglue rc.
    Unshelve. all: exact rc.
  Qed.
End ComposeP.
