(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc Deflate DeflateState InflateState.
Import -(notations) ZIface ZApiMisc Deflate DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.Ops Require Op0_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u32 U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_strlenA A_nsiteS A_hsiteS A_hsiteSA A_vop_libA A_zallocA ShadowKitA ShzArithA
  ASpPresSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmIcptKitSA A_rkzsiteS ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import zinfo_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_A00.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A00_walk SAU_A00_calls SAU_A00_kit SAU_A00_seg SAU_A00_note SAU_A00_u32
  SAU_A00_cb SAU_A00_mf SAU_A00_u32seg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.
Local Notation wz z := (Z_to_bv 64 z).

Section Arm0SA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.

   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

   
  Hypothesis Z0S : zstepS 0%N
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_info_r2 psa_so set_so_psa.
   
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt librep hp AI.
  Hypothesis REPORT00 : A_rkzsiteS.report_siteA_stmt librep hp AI.
   
  Hypothesis CBOUND :
    forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (Q : machine_state -> Prop) (n : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^20 ->
    (forall (y11 y12 y13 : word),
       evtF psegsAUS RNG Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (compressBound_m n)) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
               x28 x29 x30 x31)
          F (Z_to_bv 64 AddrAUS.f_compressBound) fc None m (seg_rom psegsAUS)).

  Lemma sa0_core : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA)
      (lo mid : list byte) (sv : list word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m ->
    length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
    arm_roomA d ->
    gp = wz (ac_gp F) -> tp = wz RATP_A -> frm0 fc ->
    implMDA RNG
      (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
                   zser_def zser_inf zser_gz zser_fd) 0%N d) s
      (fun r s' RNG' ms' => fpk (ac_L F) RNG RNG' /\ arm_postSAU librep hp AI F FB 0%N d m sv gp tp r s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
          FR (wz (SAU_ARM_ENTRY 0)) fc None m (seg_rom psegsAUS)).
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF Z0S NOTE REPORT00 CBOUND.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
           AOK ESP FBK FP (c & MC) LSV FRM DFK ROOM EGP ETP FC0.
    subst gp tp.
    destruct ROOM as ((RM1 & RM2 & RM3) & PLP).
    destruct (proj1 (MemInvAc_iff librep hp AI (arm_ctxA F FB) RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & REL & WF & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold SAU_DS_FRAME in ESPn.
    destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK FBK) as (AOKs & SMF0 & SMF3 & _).
    assert (PLPn : 0 < Z.of_nat (length (d_prog d))) by exact PLP.
    destruct (SAU_A15_lib.arm_vop_ctx_ofSA librep hp AI F FB RNG d s m c AOK FBK FP MC PLPn) as (VC & _ & _).
    destruct VC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & PCFE & _).
    destruct (u32_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (UV & _ & _ & _).
    set (P := to_bytes (d_prog d)) in *.
    assert (URG : 0 <= U_u32.u32_val c P < 2^32).
    { pose proof (U_u32.u32_bounds (mv_frame_end c) P (mv_pc c) PCFE) as (X & _). unfold U_u32.u32_val. exact X. }
     
    assert (MF04 : mfSA 0 d (snd (A_vop_libA.u32DSA d))) by exact (u32DSA_mfA0 d RM1).
     
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
                        zser_def zser_inf zser_gz zser_fd) 0%N d) with (zstepS 0%N d).
    rewrite Z0S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_info_r2.
    eapply (A_hsiteSA.implMDA_run_bind RNG DslPrimD.dsl_u32 A_vop_libA.u32DSA); [intros st0; apply A_vop_libA.dsl_u32_evalSA|].
    cbv beta zeta. rewrite UV.
    set (U := U_u32.u32_val c P) in *.
    set (d4 := snd (A_vop_libA.u32DSA d)) in *.
    replace (Z.land U 1048575) with (U mod 2^20)
      by (change 1048575 with (Z.ones 20); rewrite Z.land_ones by lia; reflexivity).
     
    apply A_zallocA.implMDA_prefix.
    unfold arm_regsSAU. rewrite <- sa0_entry_arm.
    apply sa0_h1.
    eapply (sa0_u32A librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF _ F FB RNG d s m c LA LBL errv lo mid sv FR fc);
      [exact AOK| exact ESP| exact FBK| exact FP| exact MO| exact PLP| exact LSV| exact FRM| exact DFK|].
    intros m1 y1 y11 y12 y13 y14 y15 y16 y17 MC1 FRM1 DFK1 PR01.
    fold P in MC1. fold U. fold d4 in MC1.
    set (c4 := set_pc c (U_u32.u32_pc c P)) in *.
     
    apply (sa0_h2 (cbound00_ofSA CBOUND) _ RNG U); [exact URG|].
    intros y5 y6 y7 z14 z15 z16 z17 y28 y29 y30 y31.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
     
    set (l1 := Op0_r2.info_line_r2 (U mod 2^20)).
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply info_line_r2_lenA).
    assert (OB4 : d_out_bytes d4 + 239 < 2^63).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_out_bytesA _ _ _ MF04) as Xa.
      unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. lia. }
    apply A_hsiteSA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { eapply (sa0_noteA librep hp AI NOTE F FB RNG d4 s m1 c4 U FR fc);
        [exact AOK| exact ESP| exact FBK| exact FP| exact MC1| exact OB4| exact FC0]. }
    cbv beta. intros [[] d5'] st5 RNG5 ms5 (FPK5 & PO5).
    destruct (ArmNoteRetSA.arm_note_retSA librep hp AI F FB RNG RNG5 d4 c4 _ m1 lo mid sv _ _ _ _ _ _ _ _ _ _ _ _ _ _ st5 ms5
                AOK ESP FBK FP FPK5 LSV FRM1 DFK1 PO5)
      as (o5 & o6 & o7 & p10 & p11 & p12 & p13 & p14 & p15 & p16 & p17 & o28 & o29 & o30 & o31 & FR5 & fc5 & m5 & -> & FC5
          & Ed5 & MC5 & FRM5 & DFK5 & PR15 & FP5).
    cbn [fst snd] in Ed5, MC5 |- *. subst d5'. fold l1 in MC5 |- *.
    set (d5 := A_nsiteS.vnote_dA true l1 d4) in *.
    match type of MC5 with MemInvAc _ _ _ _ _ _ _ _ ?cx => set (c5 := cx) in * end.
    assert (MF05 : mfSA 1 d d5).
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA 0 1 _ _ _ MF04
               (ArmNoteRetSA.mf_vnoteA l1 d4 (proj2 LL1) ltac:(clear - LL1; lia) (mf_pcfeA0 _ _ _ MF04))
               ltac:(lia) ltac:(lia)). }
    assert (OB5 : d_out_bytes d5 + 239 < 2^63).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_out_bytesA _ _ _ MF05) as Xa.
      unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. lia. }
     
    assert (ERN : ret_pc (wz SA0_RET_NOTE) = wz SA0_RET_NOTE)
      by (unfold ret_pc, SA0_RET_NOTE; apply bv_eq; vm_compute; reflexivity).
    rewrite ERN.
    apply A_zallocA.implMDA_prefix.
    destruct (proj1 (MemInvAc_iff librep hp AI (arm_ctxA F FB) RNG5 d5 st5 m5 c5) MC5) as (LA5 & LBL5 & errv5 & MO5).
    eapply (sa0_strlenA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF _ F FB RNG5 d5 st5 m5 c5 LA5 LBL5 errv5
              lo mid sv FR5 fc5);
      [exact AOK| exact ESP| exact FBK| exact FP5| exact MO5| exact LSV| exact FRM5| exact DFK5|].
    intros m6 q5 q6 q7 q15 q16 q17 q28 q29 q30 q31 MC6 FRM6 DFK6 PR56.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
     
    destruct (proj1 (MemInvAc_iff librep hp AI (arm_ctxA F FB) RNG5 d5 st5 m6 c5) MC6) as (LA6 & LBL6 & errv6 & MO6).
    pose proof MO6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI6 & _ & _ & _ & _ & _ & _ & GLOB6 & _).
    destruct (zver_romA0 m6 MI6) as (BA6 & NN6 & FBY6).
    destruct GLOB6 as (GTAB6 & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_okA m6 SAU_ZVERSION (zlength zlibVersion_m + 1)
                GTAB6 zver_rowA0 zver_nrelroA0) as (SHZ6 & _).
    pose proof zver_lenA0 as ZL.
    pose proof FP5 as (FSTK5 & FSTKS5 & FIMG5 & FIMGS5 & _).
    apply A_hsiteSA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { eapply (REPORT00 (arm_ctxA F FB) RNG5 d5 st5 m6 c5 (DslBytes.s "  version"%string) zlibVersion_m SA0_STRV SAU_ZVERSION 0
                (ac_s1 F)).
      - exact AOKs.
      - exact FP5.
      - exact MC6.
      - exact SMF0.
      - exact SMF3.
      - cbn [arm_ctxA push_fkA ac_sp]. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      - cbn [arm_ctxA push_fkA ac_sp]. lia.
      - clear - A32 ESPn. Z.div_mod_to_equations. lia.
      - vm_compute; reflexivity.
      - vm_compute; lia.
      - lia.
      - exact FBY6.
      - unfold u8ro, F_fmt_fp_lib.zb.
        exact (proj1 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app psegsAUS _ _ _ _) BA6)).
      - unfold SAU_ZVERSION. lia.
      - rewrite ZL. unfold SAU_ZVERSION. lia.
      - rewrite ZL. unfold SAU_ZVERSION. lia.
      - left. cbn [arm_ctxA push_fkA ac_lo]. rewrite ZL. unfold SAU_ZVERSION. lia.
      - intros _. rewrite ZL. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMG5| unfold SAU_ZVERSION; lia| unfold SAU_ZVERSION; lia].
      - intros _. rewrite ZL. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMGS5| |];
          rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div by (unfold SAU_ZVERSION; lia);
          unfold SHB, SAU_ZVERSION; Z.div_mod_to_equations; lia.
      - intros _. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.shz_sub m6 SAU_ZVERSION (zlength zlibVersion_m + 1));
          [exact SHZ6| unfold SAU_ZVERSION; lia| lia| rewrite ZL; lia| lia].
      - exact OB5.
      - exact FC5. }
    cbv beta. intros [[] d7'] st7 RNG7 ms7 (FPK7 & PO7).
    destruct (ArmNoteRetSA.arm_note_retSA librep hp AI F FB RNG5 RNG7 d5 c5 _ m6 lo mid sv _ _ _ _ _ _ _ _ _ _ _ _ _ _ st7 ms7
                AOK ESP FBK FP5 FPK7 LSV FRM6 DFK6 PO7)
      as (r5 & r6 & r7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & r28 & r29 & r30 & r31 & FR7 & fc7 & m7 & -> & FC7
          & Ed7 & MC7 & FRM7 & DFK7 & PR67 & FP7).
    cbn [fst snd] in Ed7, MC7 |- *. subst d7'.
    match type of MC7 with context [A_nsiteS.vnote_dA true ?l d5] => set (l2 := l) in * end.
    assert (LL2 : zlength l2 <= 239) by (subst l2; unfold zlength; rewrite length_firstn; lia).
    set (d7 := A_nsiteS.vnote_dA true l2 d5) in *.
    assert (MF07 : mfSA 2 d d7).
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA 1 1 _ _ _ MF05
               (ArmNoteRetSA.mf_vnoteA l2 d5 LL2 ltac:(unfold zlength; lia) (mf_pcfeA0 _ _ _ MF05))
               ltac:(lia) ltac:(lia)). }
     
    assert (ERR : ret_pc (wz SA0_RET_REPORT) = wz SA0_RET_REPORT)
      by (unfold ret_pc, SA0_RET_REPORT; apply bv_eq; vm_compute; reflexivity).
    rewrite ERR.
    apply A_hsiteSA.implMDA_retD'.
    apply sa0_c7.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans; [exact FPK5| exact FPK7]. }
    eapply (ArmFrameKitSA.arm_exitSA librep hp AI F FB 0%N d d7 m m7 sv (wz (ac_gp F)) (wz RATP_A) 0 st7 RNG7 lo mid).
    - exact FC7.
    - lia.
    - eexists; exact MC7.
    - exact FRM7.
    - exact DFK7.
    - eapply ASpPresSAU.presFA_trans; [exact PR01|].
      eapply ASpPresSAU.presFA_trans; [exact PR15|].
      eapply ASpPresSAU.presFA_trans; [exact PR56| exact PR67].
    - exact (mf_arm_frameA0 2 d d7 MF07 ltac:(lia)).
  Qed.

   
  Theorem SA_A00_arm :
    arm_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI 0%N.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF Z0S NOTE REPORT00 CBOUND.
    unfold arm_stmtSAU. intros. eapply sa0_core; eassumption.
  Qed.

  Theorem SA_A00_armx :
    arm_stmtSAUx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 0%N.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF Z0S NOTE REPORT00 CBOUND.
    apply arm_stmtSAUx_of. exact SA_A00_arm.
  Qed.

   
  Theorem SAU_A00_proof :
    SAU_A00.SA_A00_stmt RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF Z0S NOTE REPORT00 CBOUND.
    unfold SAU_A00.SA_A00_stmt. exact SA_A00_armx.
  Qed.
End Arm0SA.
