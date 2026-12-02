(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres PA_fr_lib PA_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepGrant_r2 dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_zsite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require keep_capS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require keep_siteOS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require anote_siteLS anote_sitePxS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_vnote PA_model P_mut_lib P_serwin P_fr_note P_fr_mut2 P_tr_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines Printf_zfmts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Common.PrintfL Require Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_fr_core.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A27_W3 S_A27_W4 S_A27_G1.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section S27G3.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_ARENA : LR_ARENA_lawS librep.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis ANOTE : anote_sitePxS.anote_sitePxS_stmt.
  Hypothesis HPUT : hput_siteS_stmt zkill_def zkill_inf zkill_gz gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
   
  Hypothesis FILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    pend_lawsS zkill_def zkill_inf zkill_gz gz_defrep gz_infrep gz_rhinv gz_whinv librep hp (keep_capS.keep_viewS librep bs pv)
      kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).

   
  Lemma s27_post_ok : forall F (d d' : DS) st (m m' : mem) (sv : list word) (loc' : list byte)
      (gp tp y1 t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    MemInvS librep hp F d' st m' ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 232 loc'] ->
    presS F (winArmS F) m m' -> arm_frame d d' -> frm0 fc ->
    arm_postS librep hp F 27 d m sv gp tp (DSL_OK, d') st
      (MS (mkR y1 (wz (ac_sp F - S_DS_FRAME)) gp tp t0 t1 t2 s0 (wz DSL_OK) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz S_DEPI) fc None m' (seg_rom psegsS)).
  Proof using.
    intros until fc. intros MI SV LC PR AF FRM.
    unfold arm_postS.
    exists y1, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR, fc, m', loc'.
    split; [reflexivity|]. split; [exact FRM|]. split; [unfold DSL_OK; lia|].
    split; [exact MI|]. split; [exact SV|]. split; [exact LC|]. split; [exact PR| exact AF].
  Qed.

   
  Lemma fr27_join : forall (m : mem) A loc (sv : list word), rw_cells psegsS m A [CB 232 loc] ->
    rw_cells psegsS m (A + S_DS_SAVES_OFF) (map C8 sv) -> rw_cells psegsS m A (CB 232 loc :: map C8 sv).
  Proof using.
    intros m A loc sv B S. change (CB 232 loc :: map C8 sv) with ([CB 232 loc] ++ map C8 sv).
    apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact B| exact S].
  Qed.
  Lemma fr27_split : forall (m : mem) A loc (sv : list word), rw_cells psegsS m A (CB 232 loc :: map C8 sv) ->
    rw_cells psegsS m A [CB 232 loc] /\ rw_cells psegsS m (A + S_DS_SAVES_OFF) (map C8 sv).
  Proof using.
    intros m A loc sv FRM. change (CB 232 loc :: map C8 sv) with ([CB 232 loc] ++ map C8 sv) in FRM.
    exact (proj1 (rw_cells_app psegsS _ _ _ _) FRM).
  Qed.

  

  Lemma xk_noteW27 : forall F, sactx_ok F -> forall a, ExitKitP.exit_kit_cellsP a -> outside (anote_siteLS.noteW_S F) a.
  Proof using.
    intros F AOK a Ha. pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL.
    pose proof (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & H2 & H3 & H4 & H5).
    unfold anote_siteLS.noteW_S, S_V_OFF, S_DS_FRAME, ARM_STACK_S, RDriver_iface.PRELRO_LO in *. cbn [outside].
    clear - H1 H4 H5 ALO ALS AL AAB. repeat split; lia.
  Qed.
  Lemma xk_c3_27 : forall F (A n : Z), sactx_ok F -> rblock_range A (16 + n) -> 0 <= n ->
    forall a, ExitKitP.exit_kit_cellsP a -> outside [(A + 16, A + 16 + n); (ac_sp F + S_V_OFF + 168, ac_sp F + S_V_OFF + 176)] a.
  Proof using.
    intros F A n AOK BR N0 a Ha. pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL.
    pose proof BR as (B1 & B2 & B3 & B4 & B5).
    pose proof (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _ & _ & _ & _).
    unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S, RDriver_iface.PRELRO_LO in *. cbn [outside].
    clear - H1 B5 N0 ALO ALS AL AAB. repeat split; lia.
  Qed.
  Lemma xk_rpres27 : forall F (LB : list block) (SP : Z) (m m' : mem), sactx_ok F ->
    rpres LB SP (vwin_al (ac_sp F + S_V_OFF)) m m' -> ExitKitP.exit_kitP m -> ExitKitP.exit_kitP m'.
  Proof using.
    intros F LB SP m m' AOK RP K. apply (ExitKitP.exit_kitP_frame m m' K).
    intros a Ha HC. pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL.
    pose proof (ExitKitP.exit_kit_cells_imgP a HC) as (H1 & _ & H3 & _ & _).
    apply RP; [exact Ha| right; left; split; [unfold RDriver_iface.PRELRO_LO in H1; lia| exact H3]|].
    unfold vwin_al, S_V_OFF, S_DS_FRAME, ARM_STACK_S, RDriver_iface.PRELRO_LO in *. clear - H1 ALO ALS AL AAB. lia.
  Qed.

   
   
   
  Lemma s27_tail_hput : forall F (d0 : DS) (m0 : mem) (sv : list word) (loc : list byte) (d6 dR : DS) st (mR : mem) (cR : vmc)
      (LA LBL : list block) (p : bptr) (A kind newn : Z) (copy : list Z) (k : Z)
      (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> frm0 fc ->
    AINV librep hp F dR st mR cR ((p, A, 16 + newn) :: LA) LBL ->
    librep mR d6 (pws cR) LA LBL ->
    d_arena dR = (p, 16 + newn) :: d_arena d6 -> d_h dR = d_h d6 -> d_t dR = d_t d6 -> d_blocks dR = d_blocks d6 ->
    rw_cells psegsS mR (A + 16) [CB (Z.to_nat newn) (to_bytes copy)] -> zlength copy = newn -> 1 <= newn <= 65536 ->
    Forall (fun b => 0 <= b < 256) copy ->
    (forall j, (j < 16)%N -> h_p (nthN j (d_h dR) h_empty) <> None -> nthN j (pws cR) 0 <> A + 16) ->
    (kind = K_RAW \/ kind = K_ZBUF) ->
    rw_cells psegsS mR (ac_sp F - S_DS_FRAME) [CB 232 loc] ->
    rw_cells psegsS mR (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) -> length sv = 13%nat ->
    presS F (winArmS F) m0 mR -> dinv dR -> mf k d0 dR -> 0 <= k -> 239 * (k + 15) <= ARM_OUT_MAX ->
    ExitKitP.exit_kitP mR -> d_alloc_n dR + (1 + GzCloseM.GZCLOSE_TICKS_S) < 2^31 ->
    implM psegsS (bindD (DslPrimD.dsl_hput DslZlib.Lz (DslZlibDS.z_killS zkill_def zkill_inf zkill_gz) kind
                          (Some (DslZlibS.obj_of_kind kind copy)) newn) (fun _ => retD DSL_OK) dR) st
      (arm_postS librep hp F 27 d0 m0 sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR x1 (wz (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (ac_sp F + S_V_OFF)) x9 x10 x11 x12 x13 x14
               x15 x16 x17 (wz kind) x19 x20 (wz newn) x22 x23 (wz (A + 16)) x25 x26 x27 x28 x29 x30 x31)
          FR (wz S27_RA_REPORT) fc None mR (seg_rom psegsS)).
  Proof using FILE HPUT.
    intros until fc. intros AOK FRM0 AI OLD EAR EH ET EB CPY CL NR CBY HW KO LC SV SVL PR DI MF K0 KB XK TK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct AI as (V & REL & WF & CH & SC & HP & CB6 & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23 & ASTR).
    assert (INb : In (p, A, 16 + newn) (ac_lb F ++ ((p, A, 16 + newn) :: LA) ++ LBL)) by (apply in_or_app; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb) as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbn [blk_addr blk_size fst snd] in BA1, BA2, BA3, BA4, BA5.
     
    assert (VIEW : keep_capS.keep_viewS librep copy (A + 16) mR dR (pws cR) ((p, A, 16 + newn) :: LA) LBL).
    { split; [| split].
      - exists p, A, (16 + newn), LA, d6. split; [reflexivity|]. split; [exact EAR|]. split; [exact EH|]. split; [exact ET|].
        split; [exact EB| exact OLD].
      - pose proof (rw_cells_bytes_at _ _ _ _ CPY) as X. cbn [cells_bytes cbytes app] in X. rewrite app_nil_r in X. exact X.
      - exists p, A, (16 + newn), LA. split; [reflexivity|]. split; [reflexivity|].
        split; [rewrite CL; lia|]. split; [rewrite CL; lia|]. split; [| exact HW].
        intros a Ha. rewrite CL in Ha. split.
        + clear - BA5 Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.PDSL_STATICS. lia.
        + intros (b & Hb & Hr). apply In_lib_arena in Hb.
          assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (keep_siteOS_proof.fresh_apartS st (ac_lb F) LA LBL (p, A, 16 + newn) b mR HP HbL) as D.
          cbn [blk_addr blk_size fst snd] in D. clear - Hr D Ha. lia. }
    assert (MC : MemInvSc (keep_capS.keep_viewS librep copy (A + 16)) hp F dR st mR cR).
    { exists ((p, A, 16 + newn) :: LA), LBL.
      split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH|]. split; [exact SC|]. split; [exact HP|].
      split; [exact CB6|]. split; [exact VIEW|]. split; [exact AEF|]. split; [exact SO|]. split; [exact PAY|]. split; [exact CFG|].
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR|]. split; [exact UP|]. split; [exact UR|].
      split; [exact SYS|]. split; [exact SB|]. split; [exact MEMI|]. split; [exact ST|]. split; [exact AUX|]. split; [exact G23| exact ASTR]. }
    pose proof (fr27_join mR (ac_sp F - S_DS_FRAME) loc sv LC SV) as FR0.
    assert (FSZ : Z.of_nat (cells_size (CB 232%nat loc :: map C8 sv)) = 336).
    { cbn [cells_size csize]. rewrite cells_size_mapC8, SVL. reflexivity. }
    assert (HBO : hbytes_ok (hput_eS kind (DslZlibS.obj_of_kind kind copy) (Z.of_N (lengthN copy)))).
    { intros bs1 Hb. destruct (keep_siteOS_proof.obj_of_kind_casesS kind copy KO) as [[_ E]|[_ E]]; rewrite E in Hb; cbn in Hb.
      all: destruct Hb as [Hb|Hb]; inversion Hb; subst; exact CBY. }
    assert (HD : HPUT_DEPTH_S <= ARM_STACK_S) by (vm_compute; discriminate).
    assert (ELN : Z.of_N (lengthN copy) = newn) by (rewrite lengthN_length; unfold zlength in CL; lia).
     
    apply implM_prefix'.
    eapply (s27_w8 _ mR FR fc x1 (wz (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (ac_sp F + S_V_OFF)) x9 x10 x11 x12
              x13 x14 x15 x16 x17 (wz kind) x19 x20 (wz newn) x22 x23 (wz (A + 16)) x25 x26 x27 x28 x29 x30 x31).
    apply evt_done.
    rewrite <- ELN.
    eapply implMD_bind.
    { eapply (HPUT (keep_capS.keep_viewS librep copy (A + 16)) F dR st mR cR kind (DslZlibS.obj_of_kind kind copy) (A + 16)
                (Z.of_N (lengthN copy)) (ac_sp F - S_DS_FRAME) (CB 232%nat loc :: map C8 sv)).
       
      all: first
        [ exact (FILE kind copy (A + 16) KO ltac:(clear - BA1 BA4 AH NR; lia))| exact AOK| exact MC| exact DI| exact FR0
        | exact FRM0 | exact HBO
        | (rewrite FSZ; unfold S_DS_FRAME; lia)
        | (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity)
        | (unfold ARM_STACK_S in *; clear - ALS HD; lia)
        | (destruct (keep_siteOS_proof.obj_of_kind_casesS kind copy KO) as [[-> E]|[-> E]]; rewrite E; reflexivity)
        | (intros g Hg; destruct (keep_siteOS_proof.obj_of_kind_casesS kind copy KO) as [[-> E]|[-> E]]; rewrite E in Hg; discriminate Hg)
        | (rewrite ELN; lia)
        | (unfold S27_RA_HPUT; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity)
        | exact (proj2 (proj2 XK))
        | exact TK
        | (unfold GzCloseM.GZCLOSE_TICKS_S, ArmSpec.GZCLOSE_TICKS_S in *; clear - TK; lia)
        | lia ]. }
    cbv beta. intros slot d2 st2 ms2 PO2.
    destruct PO2 as (ra4 & u0 & u1 & u2 & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & u3 & u4 & u5 & u6 & FR4 & fc4 & m4 & dk & c4
                     & -> & FRM04 & MC4 & FRc4 & PR34 & Eslot & KFG & DIK & Ed2 & DI2 & SLT & PWv).
    apply implMD_ret.
    rewrite (ret_pc_even S27_RA_HPUT) by (unfold S27_RA_HPUT; cbn; lia).
    eapply s27_w9.
    apply evt_done.
    destruct (fr27_split m4 (ac_sp F - S_DS_FRAME) loc sv FRc4) as [LC4 SV4].
    change (Z_to_bv 64 0) with (wz DSL_OK).
    eapply (s27_post_ok F d0 d2 st2 m0 m4 sv loc); [exists c4; exact MC4| exact SV4| exact LC4| | | exact FRM04].
    - eapply presS_trans; [exact PR|]. eapply presS_mono; [intros a Ha; left; exact Ha| exact PR34].
    -  
      assert (PCR : d_pc dR <= d_fe dR) by (pose proof (mf_pc _ _ _ MF); pose proof (mf_fe _ _ _ MF); lia).
      pose proof (keep_siteOS_proof.u8DS_mfK dR PCR) as M2.
      set (d1u := snd (u8DS dR)) in *.
      assert (PC1 : d_pc d1u <= d_fe d1u) by (rewrite (mf_fe _ _ _ M2); exact (proj2 (mf_pc _ _ _ M2))).
      assert (M3' : mf 0 d1u (hclr slot d1u)) by (unfold hclr; apply keep_siteOS_proof.sd_h_mfK; apply mf_refl; [lia| exact PC1]).
      pose proof (keep_siteOS_proof.kill_gz_mfK (hclr slot d1u) dk KFG PC1) as M3.
      rewrite Ed2.
      assert (MT : mf (k + (0 + (0 + GzCloseM.GZCLOSE_TICKS_S))) d0 dk).
      { eapply mf_trans; [exact MF| | exact K0| unfold GzCloseM.GZCLOSE_TICKS_S; lia].
        eapply mf_trans; [exact M2| | lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia].
        eapply mf_trans; [exact M3'| exact M3| lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia]. }
      eapply mf_arm_frame; [apply keep_siteOS_proof.sd_h_mfK; exact MT|].
      unfold GzCloseM.GZCLOSE_TICKS_S. clear - KB. lia.
  Qed.

   
   
   
  Lemma lr_noteW27 : forall F st (L LA LBL : list block) (m m' : mem) (d : DS) ps,
    sactx_ok F -> librep m d ps LA LBL -> RHEAP st (ac_lb F ++ L ++ LBL) m -> (forall b, In b LA -> In b L) ->
    arena_blocks_of d LA -> munch (anote_siteLS.noteW_S F) m m' -> librep m' d ps LA LBL.
  Proof using LR_FRAME.
    intros F st L LA LBL m m' d ps AOK LRx HP SUB ABO MU.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    apply (LR_FRAME m m' d ps LA LBL LRx); [| exact ABO]. intros a Ha. apply MU.
    assert (R : (0 < a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a)) \/ (PLIB_W_LO <= a < PLIB_W_HI)).
    { destruct Ha as [Ha|[Ha|Ha]]; [left| left| right; exact Ha].
      - destruct Ha as (b & Hb & Hr).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb))
          as (R1 & _ & _ & R4 & R5). lia.
      - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb. apply SUB in Hb.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
          as (R1 & _ & _ & R4 & R5). lia. }
    unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia.
    unfold anote_siteLS.noteW_S, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *. cbn [outside].
    clear - R ALO ALS AL AAB. repeat split; lia.
  Qed.

   
   
   
  Lemma s27_tail_report : forall F (d0 : DS) (m0 : mem) (sv : list word) (loc : list byte) (d6 dN : DS) st (mN : mem) (cN : vmc)
      (LA LBL : list block) (p : bptr) (A kind newn : Z) (copy : list Z) (k : Z)
      (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> frm0 fc ->
    AINV librep hp F dN st mN cN ((p, A, 16 + newn) :: LA) LBL ->
    librep mN d6 (pws cN) LA LBL ->
    d_arena dN = (p, 16 + newn) :: d_arena d6 -> d_h dN = d_h d6 -> d_t dN = d_t d6 -> d_blocks dN = d_blocks d6 ->
    rw_cells psegsS mN (A + 16) [CB (Z.to_nat newn) (to_bytes copy)] -> zlength copy = newn -> 1 <= newn <= 65536 ->
    Forall (fun b => 0 <= b < 256) copy ->
    (forall j, (j < 16)%N -> h_p (nthN j (d_h dN) h_empty) <> None -> nthN j (pws cN) 0 <> A + 16) ->
    (kind = K_RAW \/ kind = K_ZBUF) ->
    rw_cells psegsS mN (ac_sp F - S_DS_FRAME) [CB 232 loc] ->
    rw_cells psegsS mN (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) -> length sv = 13%nat ->
    presS F (winArmS F) m0 mN -> dinv dN -> mf k d0 dN -> 0 <= k -> 239 * (k + 1 + 15) <= ARM_OUT_MAX ->
    d_out_bytes dN + 239 < 2^63 ->
    ExitKitP.exit_kitP mN -> d_alloc_n dN + (1 + GzCloseM.GZCLOSE_TICKS_S) < 2^31 ->
    implM psegsS (bindD (DslZlibDS.zreport ps_so set_so_ps (DslBytes.s "  out"%string) 0 copy)
                    (fun _ => bindD (DslPrimD.dsl_hput DslZlib.Lz (DslZlibDS.z_killS zkill_def zkill_inf zkill_gz) kind
                                      (Some (DslZlibS.obj_of_kind kind copy)) newn) (fun _ => retD DSL_OK)) dN) st
      (arm_postS librep hp F 27 d0 m0 sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR x1 (wz (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (ac_sp F + S_V_OFF)) x9 x10 x11 x12 x13 x14
               x15 x16 x17 (wz kind) x19 x20 (wz newn) x22 x23 (wz (A + 16)) x25 x26 x27 x28 x29 x30 x31)
          FR (wz S27_RA_NOTE) fc None mN (seg_rom psegsS)).
  Proof using ANOTE FILE HPUT LR_FRAME LR_VM TW zstepS zser_def zser_inf zser_gz zser_fd.
    intros until fc. intros AOK FRM0 AI OLD EAR EH ET EB CPY CL NR CBY HW KO LC SV SVL PR DI MF K0 KB OB XK TK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof AI as (V & REL & WF & CH & SC & HP & CB6 & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23 & ASTR).
    assert (INb : In (p, A, 16 + newn) (ac_lb F ++ ((p, A, 16 + newn) :: LA) ++ LBL)) by (apply in_or_app; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb) as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbn [blk_addr blk_size fst snd] in BA1, BA2, BA3, BA4, BA5.
    assert (SPDB : 0 <= ac_sp F - S_DS_FRAME <= 2^64) by (unfold ARM_STACK_S, S_DS_FRAME, S_TR_FRAME in *; clear - ALO ALS AL AAB AB47; lia).
    assert (ELN : Z.of_N (lengthN copy) = newn) by (rewrite lengthN_length; unfold zlength in CL; lia).
    pose proof (P_serwin.fnv64_rangeL copy) as FNR.
    pose proof (xk_noteW27 F AOK) as XW.
     
    apply implM_prefix'.
    eapply (s27_w7 _ mN FR fc x1 (wz (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (ac_sp F + S_V_OFF)) x9 x10 x11 x12
              x13 x14 x15 x16 x17 (wz kind) x19 x20 (wz newn) x22 x23 (wz (A + 16)) x25 x26 x27 x28 x29 x30 x31).
    change (Z_to_bv 64 AddrPS.f_dsl_report) with (Z_to_bv 64 P_mut_lib.P_DSL_REPORT).
    unfold wz. replace (Z_to_bv 64 newn) with (Z_to_bv 64 (zlength copy)) by (rewrite CL; reflexivity).
    eapply (P_mut_lib.tr_report _ (ac_sp F + S_V_OFF) S_STR_OUT 0 (A + 16) copy mN FR fc);
      [ exact (proj1 (u8arr_of_rw_cells _ _ _ _ _ ltac:(rewrite <- CL in CPY; unfold zlength in CPY; rewrite Nat2Z.id in CPY; exact CPY)))
      | exact CBY | clear - BA1; lia | rewrite CL; clear - BA4 AH NR; lia | lia | exact MEMI |].
    intros y5 y17. apply evt_done.
    unfold DslZlibDS.zreport, DslPrimD.dsl_report, DslPrimD.dsl_note.
    eapply implMD_bind.
    { eapply (ANOTE zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp LR_FRAME LR_VM TW
                true F dN st mN cN ((p, A, 16 + newn) :: LA) LBL Printf_fmts.FMT_report (report_line (DslBytes.s "  out"%string) 0 copy)
                [Printf_model.PA_s (DslBytes.s "  out"%string); Printf_model.PA_i 0; Printf_model.PA_lu (Z.of_N (lengthN copy));
                 Printf_model.PA_lu (DslBytes.fnv64 copy)] P_mut_lib.P_FMT_REPORT []);
        [ exact AOK | exact AI | vm_compute; reflexivity | | | vm_compute; reflexivity | | | cbn [u64s map app]; apply bytes_at_nil; exact SPDB
        | (cbv; discriminate) | exact OB | exact FRM0 ].
      - assert (ZC0 : 0 <= zlength copy < 2^64) by (rewrite CL; lia).
        assert (SR0 : 0 <= S_STR_OUT < 2^64) by (unfold S_STR_OUT; lia).
        cbn [Pf_iface.args_static Pf_iface.arg_static app]. rewrite !unsigned_lit by first [exact ZC0| exact SR0| exact FNR| lia].
        split; [vm_compute; reflexivity|]. split; [split; [lia| reflexivity]|].
        split; [split; [lia| rewrite ELN, CL; reflexivity]|]. split; [split; [exact FNR| reflexivity]| exact I].
      - unfold report_line. apply Printf_lines.line_report; [unfold zlength; cbn [length DslBytes.s]; lia| lia| rewrite ELN; lia| exact FNR].
      - unfold report_line, zlength. rewrite !length_app. cbn [length DslBytes.s].
        match goal with |- context [@length ?T1 (?u (@lengthN ?T2 copy))] =>
          pose proof (P_fr_note.udecN_length (@lengthN T2 copy) : (1 <= @length T1 (u (@lengthN T2 copy)) <= 24)%nat) as L1 end.
        match goal with |- context [@length ?T1 (?h (?f copy))] =>
          pose proof (P_fr_note.hex16_length (f copy) : @length T1 (h (f copy)) = 16%nat) as L2 end.
        match goal with |- context [@length ?T1 (?sd 0%Z)] =>
          pose proof (PA_model.sdecZ_length 0%Z : (1 <= @length T1 (sd 0%Z) <= 25)%nat) as L3 end.
        lia.
      - unfold report_line.
        repeat first [ apply bytes_ok_app | apply bytes_ok_s | apply bytes_ok_sdecZ | apply bytes_ok_udecN | apply bytes_ok_hex16
                     | (apply bytes_ok_cons; [lia|]) | apply bytes_ok_nil ]. }
    cbv beta. intros [] dR stR msR PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FRR & fcR & mR & -> & FRMR & AIR & MUR & WMR & HEQR & EDR).
    cbn [snd] in AIR, EDR.
    rewrite (ret_pc_even S27_RA_REPORT) by (unfold S27_RA_REPORT; cbn; lia).
    set (l2 := firstn 239 (report_line (DslBytes.s "  out"%string) 0 copy)) in *.
    assert (LL2 : zlength l2 <= 239) by (unfold zlength; subst l2; rewrite length_firstn; lia).
    pose proof (PA_model.vnote_d_same true l2 dN) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
    set (cR := P_vnote.vnote_vmc_f true l2 cN (zlength l2) (P_vnote.vnote_emitted cN (zlength l2))) in *.
    assert (PWR : pws cR = pws cN) by (subst cR; destruct cN; reflexivity).
    assert (PCN : d_pc dN <= d_fe dN) by (pose proof (mf_pc _ _ _ MF); pose proof (mf_fe _ _ _ MF); lia).
    rewrite CL.
    assert (ABO6 : arena_blocks_of d6 LA).
    { assert (ABO : arena_blocks_of dN ((p, A, 16 + newn) :: LA)) by (eapply arena_chain_blocks_of; exact CH).
      unfold arena_blocks_of in ABO |- *. rewrite EAR in ABO. cbn [map] in ABO. apply (f_equal (@tl _)) in ABO. cbn [tl] in ABO. exact ABO. }
    assert (CSZ : Z.of_nat (cells_size [CB (Z.to_nat newn) (to_bytes copy)]) = newn) by (cbn [cells_size csize]; lia).
    eapply (s27_tail_hput F d0 m0 sv loc d6 dR stR mR cR LA LBL p A kind newn copy (k + 1));
      [ exact AOK | exact FRMR | exact AIR | | rewrite EDR, Q1; exact EAR | rewrite EDR, Q2; exact EH | rewrite EDR, Q3; exact ET
      | rewrite EDR, Q4; exact EB | | exact CL | exact NR | exact CBY | | exact KO | | | exact SVL | | | | lia | exact KB
      | exact (ExitKitP.exit_kitP_munch _ mN mR MUR WMR XW XK) | rewrite EDR, Q8; exact TK ].
    - rewrite PWR. eapply (lr_noteW27 F st ((p, A, 16 + newn) :: LA) LA LBL mN mR d6 (pws cN));
        [ exact AOK | exact OLD | exact HP | intros b Hb; right; exact Hb | exact ABO6 | exact MUR ].
    - eapply rw_cells_transport; [exact CPY| exact MUR| exact WMR|]. rewrite CSZ.
      unfold anote_siteLS.noteW_S, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *. cbn [disjoint_from].
      clear - BA1 BA4 BA5 ALO ALS AL NR. repeat split; lia.
    - intros j Hj Hn. rewrite PWR. apply (HW j Hj). rewrite EDR, Q2 in Hn. exact Hn.
    - eapply rw_cells_transport; [exact LC| exact MUR| exact WMR|].
      unfold anote_siteLS.noteW_S, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *. cbn [disjoint_from cells_size csize].
      clear - ALO ALS AL AAB. repeat split; lia.
    - eapply rw_cells_transport; [exact SV| exact MUR| exact WMR|].
      unfold anote_siteLS.noteW_S, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *. rewrite cells_size_mapC8, SVL. cbn [disjoint_from].
      clear - ALO ALS AL AAB. repeat split; lia.
    - eapply presS_trans; [exact PR|]. eapply (P_fr_core.presS_arm_of_note F st _ mN mR HP AOK MUR WMR).
    - rewrite EDR. apply PA_model.vnote_d_dinv; [exact LL2| exact OB| exact DI].
    - rewrite EDR. eapply mf_trans; [exact MF| apply PA_model.vnote_d_mf; [exact LL2| exact PCN]| exact K0| lia].
  Qed.

   
   
   
  Definition mut_line27 (kf : bool) (mode : N) (sn off lenr mask : Z) : list Z :=
    DslBytes.s "mutate kind="%string ++ (if kf then DslBytes.s "zbuf"%string else DslBytes.s "raw"%string)
      ++ DslBytes.s " mode="%string ++ udecZ (Z.of_N mode) ++ DslBytes.s " src="%string ++ udecZ sn
      ++ DslBytes.s " off="%string ++ udecZ off ++ DslBytes.s " len="%string ++ udecZ (if (mode =? 2)%N then lenr else 0)
      ++ DslBytes.s " mask="%string ++ DslZlib.hex2 mask ++ [10].

  Lemma s27_tail_note : forall F (d0 : DS) (m0 : mem) (sv : list word) (loc : list byte) (d6 dM : DS) st (mM : mem) (cM : vmc)
      (LA LBL : list block) (p : bptr) (A kind newn : Z) (copy : list Z) (k : Z) (kf : bool) (mode : N) (sn off lenr mask : Z)
      (line : list Z)
      (x5 x6 x7 x9 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> frm0 fc ->
    AINV librep hp F dM st mM cM ((p, A, 16 + newn) :: LA) LBL ->
    librep mM d6 (pws cM) LA LBL ->
    d_arena dM = (p, 16 + newn) :: d_arena d6 -> d_h dM = d_h d6 -> d_t dM = d_t d6 -> d_blocks dM = d_blocks d6 ->
    rw_cells psegsS mM (A + 16) [CB (Z.to_nat newn) (to_bytes copy)] -> zlength copy = newn -> 1 <= newn <= 65536 ->
    Forall (fun b => 0 <= b < 256) copy ->
    (forall j, (j < 16)%N -> h_p (nthN j (d_h dM) h_empty) <> None -> nthN j (pws cM) 0 <> A + 16) ->
    kind = Z.b2z kf + 1 -> (mode < 3)%N -> 0 < sn <= 65536 -> 0 <= off < sn -> 0 <= lenr <= 65536 -> 1 <= mask < 256 ->
    line = mut_line27 kf mode sn off lenr mask ->
    rw_cells psegsS mM (ac_sp F - S_DS_FRAME) [CB 232 loc] ->
    rw_cells psegsS mM (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) -> length sv = 13%nat ->
    presS F (winArmS F) m0 mM -> dinv dM -> mf k d0 dM -> 0 <= k -> 239 * (k + 1 + 1 + 15) <= ARM_OUT_MAX ->
    d_out_bytes dM + 478 < 2^63 ->
    ExitKitP.exit_kitP mM -> d_alloc_n dM + (1 + GzCloseM.GZCLOSE_TICKS_S) < 2^31 ->
    implM psegsS (bindD (DslZlibDS.znote ps_so set_so_ps line)
                    (fun _ => bindD (DslZlibDS.zreport ps_so set_so_ps (DslBytes.s "  out"%string) 0 copy)
                       (fun _ => bindD (DslPrimD.dsl_hput DslZlib.Lz (DslZlibDS.z_killS zkill_def zkill_inf zkill_gz) kind
                                          (Some (DslZlibS.obj_of_kind kind copy)) newn) (fun _ => retD DSL_OK))) dM) st
      (arm_postS librep hp F 27 d0 m0 sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR (wz S27_RA_NOTE) (wz (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (ac_sp F + S_V_OFF)) x9
               (wz (ac_sp F + S_V_OFF)) (wz S_FMT_MUTATE) (wz (P_tr_M.str_of_kf (Z.b2z kf))) (wz (Z.of_N mode)) (wz sn) (wz off)
               (wz (if Z.of_N mode =? 2 then lenr else 0)) (wz mask)
               (wz kind) x19 x20 (wz newn) x22 x23 (wz (A + 16)) x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrPS.f_dsl_note) fc None mM (seg_rom psegsS)).
  Proof using ANOTE FILE HPUT LR_FRAME LR_VM TW zstepS zser_def zser_inf zser_gz zser_fd.
    intros until fc. intros AOK FRM0 AI OLD EAR EH ET EB CPY CL NR CBY HW KD MR SNR OFR LRR MKR EL LC SV SVL PR DI MF K0 KB OB XK TK.
    pose proof (xk_noteW27 F AOK) as XW.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof AI as (V & REL & WF & CH & SC & HP & CB6 & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23 & ASTR).
    assert (INb : In (p, A, 16 + newn) (ac_lb F ++ ((p, A, 16 + newn) :: LA) ++ LBL)) by (apply in_or_app; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb) as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbn [blk_addr blk_size fst snd] in BA1, BA2, BA3, BA4, BA5.
    assert (SPDB : 0 <= ac_sp F - S_DS_FRAME <= 2^64) by (unfold ARM_STACK_S, S_DS_FRAME, S_TR_FRAME in *; clear - ALO ALS AL AAB AB47; lia).
    assert (EM2 : (Z.of_N mode =? 2) = (mode =? 2)%N)
      by (destruct (N.eqb_spec mode 2); destruct (Z.eqb_spec (Z.of_N mode) 2); first [reflexivity| lia]).
    rewrite EM2.
    assert (LZR : 0 <= (if (mode =? 2)%N then lenr else 0) <= 65536) by (destruct (mode =? 2)%N; lia).
    assert (KO : kind = K_RAW \/ kind = K_ZBUF) by (subst kind; destruct kf; cbn; [right| left]; reflexivity).
    unfold DslZlibDS.znote, DslPrimD.dsl_note.
    eapply implMD_bind.
    { eapply (ANOTE zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp LR_FRAME LR_VM TW
                true F dM st mM cM ((p, A, 16 + newn) :: LA) LBL Printf_zfmts.ZF_mutate_kind line
                [Printf_model.PA_s (if kf then DslBytes.s "zbuf"%string else DslBytes.s "raw"%string); Printf_model.PA_u (Z.of_N mode);
                 Printf_model.PA_lu sn; Printf_model.PA_lu off; Printf_model.PA_lu (if (mode =? 2)%N then lenr else 0);
                 Printf_model.PA_u mask] S_FMT_MUTATE []);
        [ exact AOK | exact AI | vm_compute; reflexivity | | | vm_compute; reflexivity | | | cbn [u64s map app]; apply bytes_at_nil; exact SPDB
        | (cbv; discriminate) | clear - OB; lia | exact FRM0 ].
      - cbn [Pf_iface.args_static Pf_iface.arg_static app]. unfold P_tr_M.str_of_kf, P_tr_M.P_STR_RAW, P_tr_M.P_STR_ZBUF.
        clear - MR SNR OFR LZR MKR.
        destruct kf; cbn [Z.b2z Z.eqb]; rewrite !unsigned_lit by lia;
          (split; [vm_compute; reflexivity|]); (split; [split; [lia| apply Z.mod_small; lia]|]); (split; [lia|]); (split; [lia|]);
          (split; [lia|]); (split; [split; [lia| apply Z.mod_small; lia]| exact I]).
      - rewrite EL. unfold mut_line27. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Common.PrintfL.Printf_zconvs.zline_mutate; try lia. destruct kf; unfold zlength; cbn [length DslBytes.s]; lia.
      - rewrite EL. unfold mut_line27.
        remember (DslZlib.hex2 mask) as HX eqn:EHX.
        assert (L5 : (2 <= length HX <= 22)%nat) by (rewrite EHX; exact (P_fr_mut2.hexw_length 2 mask)).
        clear EHX. unfold zlength. rewrite !length_app.
        pose proof (PA_model.udecZ_length (Z.of_N mode)) as L1. pose proof (PA_model.udecZ_length sn) as L2.
        pose proof (PA_model.udecZ_length off) as L3. pose proof (PA_model.udecZ_length (if (mode =? 2)%N then lenr else 0%Z)) as L4.
        cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5 |- *.
        destruct kf; cbn [length DslBytes.s]; lia.
      - rewrite EL. unfold mut_line27.
        repeat first [ exact (P_fr_mut2.bytes_ok_hexw 2 mask) | apply bytes_ok_app | apply bytes_ok_s | apply bytes_ok_udecZ
                     | (apply bytes_ok_cons; [lia|]) | apply bytes_ok_nil | (destruct kf; apply bytes_ok_s) ]. }
    cbv beta. intros [] dN stN msN PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FRN & fcN & mN & -> & FRMN & AIN & MUN & WMN & HEQN & EDN).
    cbn [snd] in AIN, EDN.
    rewrite (ret_pc_even S27_RA_NOTE) by (unfold S27_RA_NOTE; cbn; lia).
    set (l1 := firstn 239 line) in *.
    assert (LL1 : zlength l1 <= 239) by (unfold zlength; subst l1; rewrite length_firstn; lia).
    pose proof (PA_model.vnote_d_same true l1 dM) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
    set (cN := P_vnote.vnote_vmc_f true l1 cM (zlength l1) (P_vnote.vnote_emitted cM (zlength l1))) in *.
    assert (PWN : pws cN = pws cM) by (subst cN; destruct cM; reflexivity).
    assert (PCM : d_pc dM <= d_fe dM) by (pose proof (mf_pc _ _ _ MF); pose proof (mf_fe _ _ _ MF); lia).
    assert (MFN : mf 1 dM dN) by (rewrite EDN; apply PA_model.vnote_d_mf; [exact LL1| exact PCM]).
    assert (ABO6 : arena_blocks_of d6 LA).
    { assert (ABO : arena_blocks_of dM ((p, A, 16 + newn) :: LA)) by (eapply arena_chain_blocks_of; exact CH).
      unfold arena_blocks_of in ABO |- *. rewrite EAR in ABO. cbn [map] in ABO. apply (f_equal (@tl _)) in ABO. cbn [tl] in ABO. exact ABO. }
    assert (CSZ : Z.of_nat (cells_size [CB (Z.to_nat newn) (to_bytes copy)]) = newn) by (cbn [cells_size csize]; lia).
    eapply (s27_tail_report F d0 m0 sv loc d6 dN stN mN cN LA LBL p A kind newn copy (k + 1));
      [ exact AOK | exact FRMN | exact AIN | | rewrite EDN, Q1; exact EAR | rewrite EDN, Q2; exact EH | rewrite EDN, Q3; exact ET
      | rewrite EDN, Q4; exact EB | | exact CL | exact NR | exact CBY | | exact KO | | | exact SVL | | | | lia | exact KB |
      | exact (ExitKitP.exit_kitP_munch _ mM mN MUN WMN XW XK) | rewrite EDN, Q8; exact TK ].
    - rewrite PWN. eapply (lr_noteW27 F st ((p, A, 16 + newn) :: LA) LA LBL mM mN d6 (pws cM));
        [ exact AOK | exact OLD | exact HP | intros b Hb; right; exact Hb | exact ABO6 | exact MUN ].
    - eapply rw_cells_transport; [exact CPY| exact MUN| exact WMN|]. rewrite CSZ.
      unfold anote_siteLS.noteW_S, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *. cbn [disjoint_from].
      clear - BA1 BA4 BA5 ALO ALS AL NR. repeat split; lia.
    - intros j Hj Hn. rewrite PWN. apply (HW j Hj). rewrite EDN, Q2 in Hn. exact Hn.
    - eapply rw_cells_transport; [exact LC| exact MUN| exact WMN|].
      unfold anote_siteLS.noteW_S, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *. cbn [disjoint_from cells_size csize].
      clear - ALO ALS AL AAB. repeat split; lia.
    - eapply rw_cells_transport; [exact SV| exact MUN| exact WMN|].
      unfold anote_siteLS.noteW_S, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *. rewrite cells_size_mapC8, SVL. cbn [disjoint_from].
      clear - ALO ALS AL AAB. repeat split; lia.
    - eapply presS_trans; [exact PR|]. eapply (P_fr_core.presS_arm_of_note F st _ mM mN HP AOK MUN WMN).
    - rewrite EDN. apply PA_model.vnote_d_dinv; [exact LL1| clear - OB; lia| exact DI].
    - eapply mf_trans; [exact MF| exact MFN| exact K0| lia].
    - pose proof (mf_out_bytes _ _ _ MFN) as OBN. clear - OB OBN. lia.
  Qed.

   
   
   
  Lemma presS_c3_27 : forall F st (L : list block) (p : bptr) (A n : Z) (m m' : mem),
    sactx_ok F -> RHEAP st (ac_lb F ++ ((p, A, 16 + n) :: L)) m -> 0 <= n ->
    munch [(A + 16, A + 16 + n); (ac_sp F + S_V_OFF + 168, ac_sp F + S_V_OFF + 176)] m m' -> wmono psegsS m m' ->
    presS F (winArmS F) m m'.
  Proof using.
    intros F st L p A n m m' AOK HP N0 MU WM a Ha HC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (INbL : In (p, A, 16 + n) (ac_lb F ++ ((p, A, 16 + n) :: L))) by (apply in_or_app; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    cbn [blk_addr blk_size fst snd] in Q1, Q2, Q3, Q4, Q5.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn [outside].
    unfold pclientS, winArmS, winVS, winDS, plib_wS, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI, S_V_OFF, S_DS_FRAME,
      S_DS_SAVES_OFF, ARM_STACK_S in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - split; [lia|]. split; [| exact I]. intros X. apply H2. left. lia.
    - destruct HC as (b' & Hb' & Hr').
      pose proof (keep_siteOS_proof.fresh_apartS st (ac_lb F) L [] (p, A, 16 + n) b' m
                    ltac:(rewrite app_nil_r; exact HP) ltac:(apply in_or_app; left; exact Hb')) as D.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb')) as (R1 & _ & _ & R4 & _).
      cbn [blk_addr blk_size fst snd] in D. split; [lia|]. split; [lia| exact I].
    - split; [lia|]. split; [lia| exact I].
  Qed.

   
   
   
  Lemma s27_grant_note : forall F (d0 : DS) (m0 : mem) (sv : list word) (loc : list byte) (d6 dM : DS) (st6 st : PState) (m2 m3 mM : mem)
      (c6 cM : vmc) (LA LBL : list block) (p : bptr) (A kind newn : Z) (copy : list Z) (k : Z) (kf : bool) (mode : N)
      (sn off lenr mask : Z) (line : list Z)
      (x5 x6 x7 x9 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> frm0 fc ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d6) <= ac_pay F ->
    ac_pay F + zlength (d_prog d6) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    zsite_common F st6 st d6 LA LBL (ac_sp F - S_DS_FRAME) m2 m3 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d6))) ->
    arena_chain psegsS m3 A (d_arena (zgrant d6 p (16 + newn))) ((p, A, 16 + newn) :: LA) ->
    scratch_ok m3 (zgrant d6 p (16 + newn)) ((p, A, 16 + newn) :: LA) ->
    RHEAP st (ac_lb F ++ ((p, A, 16 + newn) :: LA) ++ LBL) m3 -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
    rblock_range A (16 + newn) ->
    TrampSysStmtS.sys_cells m3 (DslZlibS.zt_sys (d_t d6)) -> sbufs_cellsS m3 ->
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d6) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d6) g) /\ astr_okS m2) ->
    librep m3 d6 (pws c6) LA LBL ->
    munch [(A + 16, A + 16 + newn); (ac_sp F + S_V_OFF + 168, ac_sp F + S_V_OFF + 176)] m3 mM -> wmono psegsS m3 mM ->
    mem_inv psegsS mM -> stk psegsS mM (ac_lo F) (ac_sp F) ->
    VAT psegsS mM (ac_sp F + S_V_OFF) cM -> vm_rel hp (ac_pay F) (ac_cfg F) dM cM -> vm_wf dM -> mv_arena cM = A -> mv_h cM = mv_h c6 ->
    d_arena dM = (p, 16 + newn) :: d_arena d6 -> d_h dM = d_h d6 -> d_t dM = d_t d6 -> d_blocks dM = d_blocks d6 ->
    d_prog dM = d_prog d6 -> d_cfg dM = d_cfg d6 -> d_sched32 dM = d_sched32 d6 -> d_alloc_n dM = d_alloc_n d6 -> d_steps dM = d_steps d6 ->
    rw_cells psegsS mM (A + 16) [CB (Z.to_nat newn) (to_bytes copy)] -> zlength copy = newn -> 1 <= newn <= 65536 ->
    Forall (fun b => 0 <= b < 256) copy ->
    (forall j, (j < 16)%N -> h_p (nthN j (d_h d6) h_empty) <> None -> nthN j (pws c6) 0 <> A + 16) ->
    kind = Z.b2z kf + 1 -> (mode < 3)%N -> 0 < sn <= 65536 -> 0 <= off < sn -> 0 <= lenr <= 65536 -> 1 <= mask < 256 ->
    line = mut_line27 kf mode sn off lenr mask ->
    rw_cells psegsS mM (ac_sp F - S_DS_FRAME) [CB 232 loc] ->
    rw_cells psegsS mM (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) -> length sv = 13%nat ->
    presS F (winArmS F) m0 m3 -> dinv dM -> mf k d0 dM -> 0 <= k -> 239 * (k + 1 + 1 + 15) <= ARM_OUT_MAX ->
    d_out_bytes dM + 478 < 2^63 ->
    ExitKitP.exit_kitP mM -> d_alloc_n dM + (1 + GzCloseM.GZCLOSE_TICKS_S) < 2^31 ->
    implM psegsS (bindD (DslZlibDS.znote ps_so set_so_ps line)
                    (fun _ => bindD (DslZlibDS.zreport ps_so set_so_ps (DslBytes.s "  out"%string) 0 copy)
                       (fun _ => bindD (DslPrimD.dsl_hput DslZlib.Lz (DslZlibDS.z_killS zkill_def zkill_inf zkill_gz) kind
                                          (Some (DslZlibS.obj_of_kind kind copy)) newn) (fun _ => retD DSL_OK))) dM) st
      (arm_postS librep hp F 27 d0 m0 sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR (wz S27_RA_NOTE) (wz (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (ac_sp F + S_V_OFF)) x9
               (wz (ac_sp F + S_V_OFF)) (wz S_FMT_MUTATE) (wz (P_tr_M.str_of_kf (Z.b2z kf))) (wz (Z.of_N mode)) (wz sn) (wz off)
               (wz (if Z.of_N mode =? 2 then lenr else 0)) (wz mask)
               (wz kind) x19 x20 (wz newn) x22 x23 (wz (A + 16)) x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrPS.f_dsl_note) fc None mM (seg_rom psegsS)).
  Proof using ANOTE FILE HPUT LR_ARENA LR_FRAME LR_VM TW zstepS zser_def zser_inf zser_gz zser_fd.
    intros until fc.
    intros AOK FRM0 IB1 IB2 IB3 ZC CH3 SC3 HP3 CB3 BR SYS3 SB3 G23 LR3 MU WM MIM STM VM RELM WFM EAR EHV EA EH ET EB EP EC ES EN EST
           CPY CL NR CBY HW KD MR SNR OFR LRR MKR EL LC SV SVL PR DI MF K0 KB OB XK TK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    destruct G23 as [G23 ASTR2].
     
    assert (ASTR3 : astr_okS m3).
    { pose proof ZC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RPZ).
      pose proof ASTR2 as (saK & CK & AOKK). exists saK. split; [| exact AOKK].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres_rw_cells; [exact RPZ| exact CK| |];
        replace (Z.of_nat (cells_size [CB 40001 saK])) with 40001 by (vm_compute; reflexivity).
      - unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; unfold S_SC_ASTR; cbn; lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zinl_mallocO_r2.vwin_al, S_SC_ASTR, S_V_OFF; cbn; intros;
        unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
    assert (NL : MemInvScNL hp F dM st mM cM ((p, A, 16 + newn) :: LA) LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t dM)))).
    { eapply (PA_zsite.minvc_close_growP_NL hp F d6 dM st6 st m2 m3 mM
                [(A + 16, A + 16 + newn); (ac_sp F + S_V_OFF + 168, ac_sp F + S_V_OFF + 176)] c6 cM LA LBL p A newn (ac_sp F - S_DS_FRAME));
        first [ exact AOK| exact IB1| exact IB2| exact IB3| exact ZC| exact CH3| exact SC3| exact HP3| exact CB3| exact BR| exact SYS3
              | exact SB3| exact (conj G23 ASTR3)| exact MU| exact WM| exact MIM| exact STM| exact VM| exact RELM| exact WFM| exact EAR| exact EHV
              | exact EA| exact EH| exact ET| exact EB| exact EP| exact EC| exact ES| exact EN| exact EST| idtac ].
      all: try (unfold S_DS_FRAME; lia).
      all: try lia.
      unfold PA_zsite.wgrow, VSIZE. constructor; [cbn; right; right; lia|]. constructor; [cbn; right; left; lia| constructor]. }
     
    assert (ABO6 : arena_blocks_of d6 LA).
    { pose proof NL as (_ & _ & _ & CHM & _). assert (ABO : arena_blocks_of dM ((p, A, 16 + newn) :: LA)) by (eapply arena_chain_blocks_of; exact CHM).
      unfold arena_blocks_of in ABO |- *. rewrite EA in ABO. cbn [map] in ABO. apply (f_equal (@tl _)) in ABO. cbn [tl] in ABO. exact ABO. }
    assert (OLD : librep mM d6 (pws cM) LA LBL).
    { unfold pws. rewrite EHV. fold (pws c6).
      apply (LR_FRAME m3 mM d6 (pws c6) LA LBL LR3); [| exact ABO6].
      intros a Ha. apply MU.
      assert (R : (0 <= a < ATOP /\ (a < A \/ A + (16 + newn) <= a)) \/ (PLIB_W_LO <= a < PLIB_W_HI)).
      { destruct Ha as [Ha|[Ha|Ha]]; [left| left| right; exact Ha].
        - destruct Ha as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
          pose proof (keep_siteOS_proof.fresh_apartS st (ac_lb F) LA LBL (p, A, 16 + newn) b m3 HP3 HbL) as D.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb))
            as (R1 & _ & _ & R4 & _). cbn [blk_addr blk_size fst snd] in D. lia.
        - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
          assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (keep_siteOS_proof.fresh_apartS st (ac_lb F) LA LBL (p, A, 16 + newn) b m3 HP3 HbL) as D.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; right; apply in_or_app; left; right; exact Hb))
            as (R1 & _ & _ & R4 & _). cbn [blk_addr blk_size fst snd] in D. lia. }
      unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. cbn [outside].
      unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *. clear - R ALO ALS AL AAB BA4 BA5. repeat split; lia. }
    assert (LRM : librep mM dM (pws cM) ((p, A, 16 + newn) :: LA) LBL)
      by (apply (LR_ARENA mM dM (pws cM) LA LBL d6 p A (16 + newn)); [exact EA| exact EH| exact ET| exact EB| exact OLD]).
    assert (AIM : AINV librep hp F dM st mM cM ((p, A, 16 + newn) :: LA) LBL).
    { destruct NL as (V & REL & WF & CH & SC & HP & CB6 & AEF & SO & PAY & CFG & I1 & I2 & I3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ & ASTRM).
      unfold AINV.
      split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH|]. split; [exact SC|]. split; [exact HP|].
      split; [exact CB6|]. split; [exact LRM|]. split; [exact AEF|]. split; [exact SO|]. split; [exact PAY|]. split; [exact CFG|].
      split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact ERR|]. split; [exact UP|]. split; [exact UR|].
      split; [exact SYS|]. split; [exact SB|]. split; [exact MEMI|]. split; [exact ST|]. split; [exact AUX|]. split; [exact GZ| exact ASTRM]. }
    eapply (s27_tail_note F d0 m0 sv loc d6 dM st mM cM LA LBL p A kind newn copy k kf mode sn off lenr mask line);
      [ exact AOK | exact FRM0 | exact AIM | exact OLD | exact EA | exact EH | exact ET | exact EB | exact CPY | exact CL | exact NR
      | exact CBY | | exact KD | exact MR | exact SNR | exact OFR | exact LRR | exact MKR | exact EL | exact LC | exact SV | exact SVL
      | | exact DI | exact MF | exact K0 | exact KB | exact OB | exact XK | exact TK ].
    - intros j Hj Hn. unfold pws. rewrite EHV. fold (pws c6). apply (HW j Hj). rewrite <- EH. exact Hn.
    - eapply presS_trans; [exact PR|].
      eapply (presS_c3_27 F st (LA ++ LBL) p A newn m3 mM AOK ltac:(exact HP3) ltac:(lia) MU WM).
  Qed.
End S27G3.
