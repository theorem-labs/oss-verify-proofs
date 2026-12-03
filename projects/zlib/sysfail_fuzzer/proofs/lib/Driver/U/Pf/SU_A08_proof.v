(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14 GzHeader.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BlkDef BlkWantS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiSymLoU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_hnO PA_model U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU cstr_siteG_SU U_take_SU F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require want_def_site_stmtOSU deflateReset_siteOSU note_siteGSU hset_siteA_r2
     minvc_reframe_hSU LibRepCurDef_r2 zalloc_siteA_r2 dsl_flag_spec_r2 HdNewTU dsethdr_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A08_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A08.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmBudKSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require cstr_siteO_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A08_G SU_A08_R SU_A08_E SU_A08_N SU_A08_C SU_A08_T.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A08_stages.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepPin_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).


Lemma rw_cells_nil8SU : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma cells_size_map_C8_8SU : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.
Definition al16S8 (x : Z) : Prop := x mod 16 = 0.
 
Definition al8S8 (x : Z) : Prop := x mod 8 = 0.
Lemma rc_okZ_eq8SU : forall r, ZArmsD.rc_okZ r = (if r =? 0 then 0 else 1).
Proof. intros r. unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.



Lemma hn_test8SU : forall h, 0 <= h ->
  (negb (Z.land h DEF_USED =? 0) && (15 <? WB_OF h))%bool = (negb (Z.land h 256 =? 0) && negb (Z.land h 240 <? 80))%bool.
Proof.
  intros h Hh. unfold DEF_USED, WB_OF, WB_BIAS. f_equal.
  replace (Z.land h 240) with (Z.land (Z.land h 255) 240) by (rewrite <- Z.land_assoc; reflexivity).
  pose proof (land_lt_pow2U8 h 255 8 Hh ltac:(lia) ltac:(lia)) as B.
  set (b := Z.land h 255) in *. clearbody b.
  pose proof (byte_cases (fun b => Bool.eqb (15 <? b - 64) (negb (Z.land b 240 <? 80))) ltac:(vm_compute; reflexivity) b
                ltac:(lia)) as E.
  apply Bool.eqb_prop in E. exact E.
Qed.

 
Lemma nthN_set_nthN_same8SU : forall {A} i (l : list A) v dflt, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) dflt = v.
Proof. intros A i l v dflt H. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact H. Qed.
Lemma set_nth_twice8SU : forall {A} (l : list A) i a b, set_nth i (set_nth i l a) b = set_nth i l b.
Proof. intros A l. induction l as [|x l IH]; intros i a b; [destruct i; reflexivity|]. destruct i; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma set_nthN_twice8SU : forall {A} i (l : list A) a b, set_nthN i (set_nthN i l a) b = set_nthN i l b.
Proof. intros. rewrite !set_nthN_set_nth. apply set_nth_twice8SU. Qed.
Lemma sd_h_twice8SU : forall (d : DS) h1 h2, sd_h (sd_h d h1) h2 = sd_h d h2.
Proof. intros [] h1 h2. reflexivity. Qed.
Lemma d_h_sd_h8SU : forall (d : DS) h, d_h (sd_h d h) = h.
Proof. intros [] h. reflexivity. Qed.

 
Lemma wb_nib8SU : forall h, 0 <= h -> Z.land h 240 < 80 -> WB_OF h <= 15.
Proof.
  intros h Hh H. unfold WB_OF, WB_BIAS.
  replace (Z.land h 240) with (Z.land (Z.land h 255) 240) in H by (rewrite <- Z.land_assoc; reflexivity).
  pose proof (land_lt_pow2U8 h 255 8 Hh ltac:(lia) ltac:(lia)) as B.
  set (b := Z.land h 255) in *. clearbody b.
  pose proof (byte_cases (fun b => Bool.eqb (Z.land b 240 <? 80) (b <? 80)) ltac:(vm_compute; reflexivity) b ltac:(lia)) as E.
  apply Bool.eqb_prop in E. apply Z.ltb_lt in H. rewrite E in H. apply Z.ltb_lt in H. lia.
Qed.
 
Lemma land_m257_used8SU : forall h, Z.land (Z.land h (Z.lnot DEF_USED)) DEF_USED = 0.
Proof. intros h. unfold DEF_USED. rewrite <- Z.land_assoc. change (Z.land (Z.lnot 256) 256) with 0. apply Z.land_0_r. Qed.

 
Lemma z_to_bv_mod64_8SU : forall r, Z_to_bv 64 (r mod 2^64) = Z_to_bv 64 r.
Proof.
  intros r. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  apply Zmod_mod.
Qed.

Section Arm8SU.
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
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable GZCLOSE_STACK_SU : Z.
   
  Variable srep_def  : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep      : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp       : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.
  Hypothesis LR_DEF_HN_CLEAR : LibRepDef_r2.LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LibRepDef_r2.LR_WORDS_APART_stmt librep.
  Hypothesis LibRepCur_def_cnt_r2 : LibRepCurDef_r2.LibRepCur_def_cnt_r2_stmt librep hp.
  Hypothesis LibRepCur_def_align_r2 : LibRepCurDef_r2.LibRepCur_def_align_r2_stmt librep hp.
   
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_ARENA : LR_ARENA_lawSU librep.
  Hypothesis LR_SLOT_DEFHDR : HdNewTU.LR_SLOT_DEFHDR_B_lawSU trep tfp srep_def librep.
  Hypothesis TREP_FP : HdNewTU.TREP_FP_T trep tfp.
  Hypothesis SLOTW : HdNewTU.SLOTW_T librep.
   
  Hypothesis Z8S : zstepS 8%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_header raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK8S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 8%N.
  Hypothesis BKK8S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 8%N.
   
  Hypothesis KILL_SU : kill_stmtSU.KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT_SU : hput_siteSU.hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.towrite_stmt.
   
  Hypothesis want_def_site_stmtOSU : want_def_site_stmtOSU.want_def_site_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv
                                       librep hp GZCLOSE_STACK_SU.
  Hypothesis deflateReset_siteOSU : deflateReset_siteOSU.deflateReset_siteOSU_stmt librep hp.
  Hypothesis hset_siteA_r2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.hset_siteA_r2.hset_siteA_r2_stmt hp.
  Hypothesis minvc_reframe_hSU : minvc_reframe_hSU.minvc_reframe_hSU_stmt librep hp.
  Hypothesis note_siteGSU : note_siteGSU.note_siteGSU_stmt.
  

  Hypothesis ZALLOC : forall librep' : mem -> DS -> list Z -> list block -> list block -> Prop,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2.zalloc_siteA_r2_stmt librep' hp.
  Hypothesis RME : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocE.rmalloc_stmt_e.
  

  Hypothesis CSTR : forall librep' : mem -> DS -> list Z -> list block -> list block -> Prop,
    LR_FRAME_lawSU librep' -> LR_VM_lawSU librep' -> LR_ARENA_lawSU librep' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.cstr_siteO_SU.cstr_siteO_SU_stmt librep' hp.
  Hypothesis SETH : dsethdr_siteOSU.dsethdr_siteOSU_stmt librep hp srep_def trep tfp.

   
  Lemma su8_T : su8_T_stmt librep hp.
  Proof using LR_ARENA LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_SLOT_DEFHDR LR_VM LR_ZSTRM LR_ZTINV SETH SLOTW TREP_FP TW note_siteGSU.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A08_T.su8_T_of librep hp srep_def trep tfp LR_FRAME LR_VM LR_BLKS
             LR_ZTINV LR_HP_SOME LR_HP_NZ LR_ZSTRM LR_ARENA LR_SLOT_DEFHDR TREP_FP SLOTW TW note_siteGSU SETH).
  Qed.

   
  Lemma su8_G : su8_G_stmt librep hp.
  Proof using CSTR LR_ARENA LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_SLOT_DEFHDR LR_VM LR_ZSTRM LR_ZTINV RME SETH SLOTW TREP_FP TW ZALLOC note_siteGSU.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A08_G.su8_G_of_R librep hp LR_FRAME LR_VM LR_ARENA TW RME ZALLOC
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A08_R.su8_R_of_E librep hp LR_FRAME
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A08_E.su8_E_of_N librep hp LR_FRAME ZALLOC RME TW
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A08_N.su8_N_of_C librep hp LR_FRAME ZALLOC CSTR
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A08_C.su8_C_of_T librep hp LR_FRAME ZALLOC CSTR su8_T))))).
  Qed.

   
  Theorem su8_core : ArmBudKSU.arm_stmtSUxK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 8%N.
  Proof using CSTR GZS_LE HPUT_SU KILL_SU LR_ARENA LR_BLKS LR_DEF_HN_CLEAR LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_SLOT_DEFHDR LR_VM LR_WORDS_APART LR_ZSTRM LR_ZTINV RME SETH SLOTW TREP_FP TW Z8S ZALLOC deflateReset_siteOSU hset_siteA_r2 minvc_reframe_hSU note_siteGSU want_def_site_stmtOSU.
    unfold ArmBudKSU.arm_stmtSUxK.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM _ GZR XK BLK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (WD : want_def_site_stmtOSU.WD_DEPTH_SU GZCLOSE_STACK_SU <= 20608).
    { pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G.
      unfold want_def_site_stmtOSU.WD_DEPTH_SU, want_def_site_stmtOSU.WD_FRAME_SU, hput_siteSU.HPUT_DEPTH_SU, kill_stmtSU.KILL_STACK_SU.
      lazymatch goal with |- context [Z.max SU_VNOTE_DEPTH ?e] =>
        assert (CV : (Z.max SU_VNOTE_DEPTH e <=? 16384) = true) by (vm_compute; reflexivity) end.
      apply Z.leb_le in CV. lia. }
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 8%N d) with (zstepS 8%N d).
    rewrite Z8S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_header.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps)
      with want_def_site_stmtOSU.want_def_mPSU.
    rewrite <- su8_entry_arm. unfold wz in *.
    pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    assert (RD0 : (deflateReset_siteOSU.DEFLATERESET_DEPTH_SU <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in RD0.
    assert (ND : (SU_VNOTE_DEPTH <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : al16S8 (ac_sp F - 352)) by (unfold al16S8; rewrite Zminus_mod, A16; reflexivity).
    assert (SPD8 : al8S8 (ac_sp F - 352)) by (unfold al8S8; clear - A16; Z.div_mod_to_equations; lia).
    assert (HN8 : al8S8 (ac_sp F - 352 + 128)) by (unfold al8S8; clear - A16; Z.div_mod_to_equations; lia).
    assert (V8 : al8S8 (ac_sp F + SU_V_OFF)) by (unfold al8S8, SU_V_OFF; clear - A16; Z.div_mod_to_equations; lia).
    clear A16.
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZB).
    lazymatch type of GZB with _ /\ _ => destruct GZB as [GZB ASTRm] | _ => idtac end.
     
    pose proof (rw_cells_split_CB psegsUS m (ac_sp F - 352) [] 248 loc [] [128; 8; 112]%nat LOC eq_refl) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (CB 128 ?a :: CB 8 ?b :: CB 112 ?e :: _) =>
      set (l0 := a) in LS; set (lh := b) in LS; set (l2 := e) in LS end.
    pose proof (rw_cells_cb_wordsSU m (ac_sp F - 352) [CB 128 l0] 1 lh [CB 112 l2] LS) as LW.
    cbn [zcells zjunks app map firstn skipn] in LW.
    set (w128 := zjunk _) in LW.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 128 l0] _) LW) as [LC0 LW1]. cbn [cells_size csize Nat.add] in LW1.
    change (Z.of_nat 128) with 128 in LW1.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [C8 (Z_to_bv 64 w128)] _) LW1) as [N0 LC2]. cbn [cells_size csize Nat.add] in LC2.
    change (Z.of_nat 8) with 8 in LC2.
    clear LS LW LW1.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su8_s0 _ (ac_sp F - 352) (Z_to_bv 64 w128) m FR fc); [lia| lia| exact SPD8| exact MEMI| exact N0|].
    intros m1 MU1 WM1 MI1 N1. apply evt_done.
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F)).
    { eapply (SU_A15_lib.stk_store_cellSU m m1 (ac_lo F) (ac_sp F) (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 0)]
                [(ac_sp F - 352 + 128, ac_sp F - 352 + 136)]);
        [exact ST| lia| cbn; lia| exact MU1| exact WM1| cbn; split; [lia| exact I]| cbn; split; [lia| exact I]| exact N1]. }
    assert (V1 : VAT psegsUS m1 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V0| exact MU1| exact WM1| rewrite vcells_size; cbn; split; [lia| exact I]]. }
    destruct (SU_A15_lib.s15_minv_storeSU librep hp LR_FRAME LR_VM F d d st m m1 c c (ac_sp F - 352 + 128) (ac_sp F - 352 + 136)
                AOK MC MU1 WM1 MI1 ST1 ltac:(unfold SU_DS_FRAME; lia) ltac:(lia) V1 REL WF eq_refl eq_refl
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [MC1 PR01].
    assert (LC01 : rw_cells psegsUS m1 (ac_sp F - 352) [CB 128 l0]).
    { eapply rw_cells_transport; [exact LC0| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    assert (LC21 : rw_cells psegsUS m1 (ac_sp F - 352 + 128 + 8) [CB 112 l2]).
    { eapply rw_cells_transport; [exact LC2| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    assert (SV1 : rw_cells psegsUS m1 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SV| exact MU1| exact WM1| rewrite cells_size_map_C8_8SU, LSV; unfold SU_DS_FRAME, SU_DS_SAVES_OFF; cbn; split; [lia| exact I]]. }
     
    eapply implMD_bind.
    { eapply (BudLift.implM_tall_and psegsUS _ _ _
                (fun p : (option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh * DS) * PState =>
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk (snd (fst p))
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkWantS.WK (fst (fst p)))).
      - eapply (want_def_site_stmtOSU KILL_SU HPUT_SU LR_HP_NZ LR_FA_READY F (ac_sp F - 352) [] d st m1 c (ac_sp F - 352 + 128)).
        + exact AOK.
        + exact MC1.
        + apply rw_cells_nil8SU; lia.
        + unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        + exact SPD16.
        + unfold SU_DS_FRAME; lia.
        + lia.
        + exact DI.
        + lia.
        + unfold want_def_site_stmtOSU.ZD_TICKS_SU; lia.
        + lia.
        + right. unfold SU_DS_FRAME, SU_DS_SAVES_OFF. cbn [cells_size Z.of_nat].
          split; [lia|]. split; [lia|]. split; [lia|]. split; [exact HN8|]. eexists; exact N1.
        + exact FRM.
        + exact (LocalePresSU.LOCALE_OK_presSU F _ m m1 PR01 (proj2 (proj2 XK))).
        + unfold GzCloseM.GZCLOSE_TICKS_S; clear - RM2; lia.
      - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkWantS.dT_want_def_blk raw_malloc raw_free ps_so set_so_ps
                 d st BLK). }
    cbv beta. intros w d2 st2 ms2 [PO2 [BLK2 WK2]]. cbn [fst snd] in BLK2, WK2.
    destruct PO2 as (q0 & q1 & q2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FRM2 & MC2 & FC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even SU8_RET_WD) by (unfold SU8_RET_WD; cbn; lia).
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    assert (KEEP2 : forall A cs, rw_cells psegsUS m1 A cs -> ac_sp F - 352 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
                      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ want_def_site_stmtOSU.hnWinOSU F (ac_sp F - 352 + 128) a) ->
                      rw_cells psegsUS m2 A cs).
    { intros A cs H HA HB HW. eapply PA_hnO.rw_cells_presSU_keepO; [exact H| exact PR2| unfold SU_DS_FRAME; lia| exact HB| exact HW]. }
    assert (LC02 : rw_cells psegsUS m2 (ac_sp F - 352) [CB 128 l0]).
    { apply KEEP2; [exact LC01| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVSU in X; lia. }
    assert (LC22 : rw_cells psegsUS m2 (ac_sp F - 352 + 128 + 8) [CB 112 l2]).
    { apply KEEP2; [exact LC21| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVSU in X; lia. }
    assert (SV2 : rw_cells psegsUS m2 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)).
    { apply KEEP2; [exact SV1| unfold SU_DS_FRAME, SU_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_8SU, LSV; unfold SU_DS_FRAME, SU_DS_SAVES_OFF; lia|].
      intros a Ha [X|[_ X]]; rewrite cells_size_map_C8_8SU, LSV in Ha; unfold SU_DS_FRAME, SU_DS_SAVES_OFF in Ha; unfold winVSU in X; lia. }
    assert (PR02 : presSU F (SU_A15_lib.W15SU F) m m2).
    { eapply PA_fr_lib.presSU_trans.
      - eapply SU_A15_lib.presSU_mono; [| exact PR01]. intros a Ha. right. unfold SU_DS_FRAME. cbv beta in Ha. lia.
      - eapply SU_A15_lib.presSU_mono; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; unfold SU_DS_FRAME; lia]. }
    destruct w as [[[[slot hnv] z] ds]|].
    -  
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in W'E. unfold wz in W'E. subst w'. subst pv.
      pose proof WK2 as DBK. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkWantS.WK] in DBK.
      apply PA_fr_lib.implM_prefix'.
      eapply (su8_s1 _ (ac_sp F - 352) (nthN slot (pws c2) 0) hnv m2 FR2 fc2);
        [lia| lia| lia| exact HNR| exact N2| intros PZ; lia| |].
      +  
        intros _ HT y10 y11. apply evt_done. cbn beta iota zeta.
        rewrite (hn_test8SU hnv ltac:(lia)).
        assert (TF : (negb (Z.land hnv 256 =? 0) && negb (Z.land hnv 240 <? 80))%bool = false).
        { destruct HT as [E|E]; [rewrite E; reflexivity|]. rewrite (proj2 (Z.ltb_lt _ _) E), andb_false_r. reflexivity. }
        rewrite TF.
        eapply (SU_A15_lib.implMD_run_bindSU _ (fun d0 : DS => (Some (ds, z, hnv, 0), d0))); [intros st0; reflexivity|].
        cbn beta iota.
        lazymatch goal with |- implM _ ?P _ _ _ => change P with (HT8.hdr_tail8 raw_malloc ps_so set_so_ps slot hnv ds z hnv 0 d2) end.
        assert (MF02 : mf (6 + GzCloseM.GZCLOSE_TICKS_S) d d2) by (gzt; exact MF2).
        eapply (su8_G F d d2 m m2 st2 c2 sv l0 l2 slot hnv ds z hnv 0 (nthN slot (pws c2) 0) FR2 fc2);
          [exact AOK| exact ROOM| exact MC2| exact DI2| exact MF02| exact BLK2| exact SLT| exact NTH| reflexivity| lia| exact HNR
          | left; reflexivity| | exact LSV| exact SV2| exact LC02| exact N2| exact LC22| exact PR02| exact FRM2].
        destruct HT as [E|E]; [left; unfold DEF_USED; exact E| right; apply wb_nib8SU; [lia| exact E]].
      +  
        intros _ U1 W2. apply evt_done. cbn beta iota zeta.
        rewrite (hn_test8SU hnv ltac:(lia)).
        assert (TT : (negb (Z.land hnv 256 =? 0) && negb (Z.land hnv 240 <? 80))%bool = true).
        { apply andb_true_intro. split; apply negb_true_iff; [apply Z.eqb_neq; exact U1| apply Z.ltb_ge; exact W2]. }
        rewrite TT.
        destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:ER. cbn beta iota zeta.
        apply PA_fr_lib.implM_prefix'. eapply evt_cut.
        { eapply (deflateReset_siteOSU F (ac_sp F - 352) [] d2 st2 m2 c2 slot z ds hnv).
          - exact AOK.
          - exact MC2.
          - apply rw_cells_nil8SU; lia.
          - unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
          - exact SPD16.
          - unfold SU_DS_FRAME; lia.
          - lia.
          - exact DI2.
          - exact BLK2.
          - exact SLT.
          - exact NTH.
          - unfold SU8_RET_RESET. vm_compute. reflexivity.
          - exact FRM2. }
        intros ms3 PO3. unfold deflateReset_siteOSU.dreset_postOSU in PO3. rewrite ER in PO3.
        destruct PO3 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & fc3 & m3 & -> & FRM3 & RCR & MC3 & DI3
                         & FC3 & PR23).
        rewrite (ret_pc_even SU8_RET_RESET) by (unfold SU8_RET_RESET; cbn; lia).
        set (d3 := LibRepDef_r2.def_slot_set d2 slot (zr_strm zr) ds' hnv) in *.
        pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CBK3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                           & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZB3).
        lazymatch type of GZB3 with _ /\ _ => destruct GZB3 as [GZB3 ASTRm3] | _ => idtac end.
        assert (HL2 : length (d_h d2) = 16%nat) by exact (vw_h_len _ (di_wf _ DI2)).
        assert (KEEP3 : forall A cs, rw_cells psegsUS m2 A cs -> ac_sp F - 352 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF ->
                          rw_cells psegsUS m3 A cs).
        { intros A cs H HA HB. eapply PA_hnO.rw_cells_presSU_keepO; [exact H| exact PR23| unfold SU_DS_FRAME; lia| lia|].
          intros a Ha X. unfold winVSU in X. lia. }
        assert (N3 : rw_cells psegsUS m3 (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 hnv)]) by (apply KEEP3; [exact N2| lia| cbn; unfold SU_V_OFF; lia]).
        assert (LC03 : rw_cells psegsUS m3 (ac_sp F - 352) [CB 128 l0]) by (apply KEEP3; [exact LC02| lia| cbn; unfold SU_V_OFF; lia]).
        assert (LC23 : rw_cells psegsUS m3 (ac_sp F - 352 + 128 + 8) [CB 112 l2]) by (apply KEEP3; [exact LC22| lia| cbn; unfold SU_V_OFF; lia]).
        assert (SV3 : rw_cells psegsUS m3 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv))
          by (apply KEEP3; [exact SV2| unfold SU_DS_FRAME, SU_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_8SU, LSV; unfold SU_DS_FRAME, SU_DS_SAVES_OFF, SU_V_OFF; lia]).
        assert (PR03 : presSU F (SU_A15_lib.W15SU F) m m3).
        { eapply PA_fr_lib.presSU_trans; [exact PR02|]. eapply SU_A15_lib.presSU_mono; [| exact PR23]. intros a X. left. exact X. }
        assert (MF03 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0) d d3).
        { eapply mf_trans; [exact MF2| unfold d3, LibRepDef_r2.def_slot_set; eapply SU_A15_lib.hstore_mf0SU; exact MF2| gzt; lia| lia]. }
         
        rewrite <- (z_to_bv_mod64_8SU (zr_rc zr)).
        eapply (su8_s2 _ (ac_sp F - 352) (nthN slot (pws c2) 0) (zr_rc zr mod 2^64) hnv m3 FR2 fc3);
          [lia| lia| apply Z.mod_pos_bound; lia| exact HNR| exact N3| |].
        *  
          intros RNZ. apply evt_done.
          destruct (Z.eqb_spec (zr_rc zr) Z_OK) as [E|_].
          { exfalso. unfold Z_OK in E. rewrite E in RNZ. cbn in RNZ. lia. }
          apply SU_A15_lib.implMD_bind_cpsSU.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbn beta.
          apply implMD_ret. apply evt_done. cbn [fst snd].
          change (sd_h d2 (set_nthN slot (d_h d2) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |})) with d3.
          cbn beta iota. apply implMD_ret. apply evt_done.
          destruct (SU_A15_lib.locals_closeSU m3 (ac_sp F - 352) l0 (Z_to_bv 64 hnv) l2 LC03 N3 LC23) as (loc3 & LOC3).
          unfold arm_postSU.
          do 31 eexists. split; [reflexivity|].
          split; [exact FRM3|]. split; [unfold DSL_SKIP; lia|]. split; [eexists; exact MC3|].
          split; [exact SV3|].
          split; [exact LOC3|].
          split.
          { eapply SU_A15_lib.presSU_mono; [exact (SU_A15_lib.W15SU_arm F)| exact PR03]. }
          eapply mf_arm_frame; [exact MF03| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
        *  
          intros RZ0. apply evt_done.
          assert (RZ : zr_rc zr = 0).
          { destruct (Z.eq_dec (zr_rc zr) 0) as [E|E]; [exact E|]. exfalso.
            rewrite Z.mod_small in RZ0 by lia. lia. }
          destruct (Z.eqb_spec (zr_rc zr) Z_OK) as [_|E]; [| exfalso; unfold Z_OK in E; lia].
          set (n4 := Z.land hnv (Z.lnot DEF_USED)).
          set (e4 := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := n4 |}).
          apply SU_A15_lib.implMD_bind_cpsSU.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbn beta.
          apply implMD_ret.
          assert (N4R : 0 <= n4 < 2^64).
          { unfold n4. change (Z.lnot DEF_USED) with (-257).
            assert (E : Z.land hnv (-257) = Z.land hnv (-257) mod 2^64).
            { rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc, (Z.land_comm (-257) (Z.ones 64)), Z.land_assoc.
              rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity. }
            rewrite E. apply Z.mod_pos_bound. lia. }
          pose proof (SU_A15_lib.u8_pre_ofSU hp F d3 st2 m3 c2 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC2 & _ & _ & _).
          assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}).
          { unfold d3, LibRepDef_r2.def_slot_set. rewrite d_h_sd_h8SU. apply nthN_set_nthN_same8SU. rewrite HL2. lia. }
          assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d3) h_empty) = h_kind e4 -> nthN j (pws c2) 0 <> nthN slot (pws c2) 0).
          { intros j Hj Kj. eapply (LR_WORDS_APART m3 d3 (pws c2) LA3 LBL3 j slot LR3); [lia| exact SLT| lia| | | intros (_ & fd & Efd); rewrite NTH3 in Efd; discriminate Efd].
            - assert (INj : In (nthN j (d_h d3) h_empty) (d_h d3)).
              { rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF3). lia. }
              pose proof (proj1 (LR_KINDS m3 d3 (pws c2) LA3 LBL3 LR3) _ INj) as ((KDj & _) & _).
              destruct (KDj Kj) as (zj & dsj & Ej). rewrite Ej. discriminate.
            - rewrite NTH3. discriminate. }
          eapply evt_cut.
          { eapply (hset_siteA_r2 (ac_pay F) (ac_cfg F) d3 c2 slot e4 (ac_sp F + SU_V_OFF) (nthN slot (pws c2) 0) n4 m3 FR2 fc3);
              [ exact V3| exact REL3| exact WF3| exact WFC2| exact V8| lia| unfold VSIZE; lia| exact MEMI3| exact SLT| reflexivity
              | rewrite NTH3; reflexivity| exact FIRST| reflexivity| apply LR_HP_SOME; lia| lia| exact N4R| unfold e4; cbn; unfold K_DEF; lia]. }
          intros ms4 PO4.
          destruct PO4 as (y5 & y6 & y7 & y10 & y15 & y16 & y17 & m4 & -> & MU4 & WM4 & MEMI4 & V4 & REL4 & WFC4 & PWS4).
          set (c4 := VmCells.set_h c2 (set_nth (N.to_nat slot) (mv_h c2) (h_kind e4, nthN slot (pws c2) 0, n4))) in *.
          rewrite (ret_pc_even SU8_RET_HSET) by (unfold SU8_RET_HSET; cbn; lia).
          assert (ED4 : sd_h d3 (set_nthN slot (d_h d3) e4) = sd_h d2 (set_nthN slot (d_h d2) e4)).
          { unfold d3, LibRepDef_r2.def_slot_set. rewrite sd_h_twice8SU, d_h_sd_h8SU, set_nthN_twice8SU. reflexivity. }
          rewrite ED4 in REL4.
          set (d4 := sd_h d2 (set_nthN slot (d_h d2) e4)) in *.
          assert (STS : ds_status ds' = INIT_STATE \/ ds_status ds' = GZIP_STATE).
          { pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as RS. rewrite ER in RS. cbn in RS. apply RS. unfold Z_OK. lia. }
          assert (LR4 : librep m3 d4 (pws c4) LA3 LBL3).
          { rewrite PWS4. rewrite <- ED4.
            exact (LR_DEF_HN_CLEAR m3 d3 (pws c2) LA3 LBL3 slot (zr_strm zr) ds' hnv LR3 SLT NTH3 HNR STS). }
          assert (DI4 : dinv d4) by (unfold d4, e4; apply SU_A15_lib.hstore_dinvSU; [exact DI2| reflexivity| unfold K_DEF; lia| exact N4R]).
          assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F))
            by (eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; split; [unfold SU_V_OFF; lia| exact I]]).
          assert (GZB4 : forall i g, (i < 16)%N -> h_p (nthN i (d_h d4) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d4) g).
          { unfold d4. rewrite d_h_sd_h8SU. intros i g Hi Hg.
            change (d_steps (sd_h d2 (set_nthN slot (d_h d2) e4))) with (d_steps d3).
            eapply (SU_A15_lib.gz_bound_refileSU d2 slot _ e4 (d_steps d3) GzBoundS.gz_runU);
              [rewrite HL2; lia| unfold e4; cbn; intros g' X; discriminate X| | exact Hi| exact Hg].
            intros i' g' Hi' Hg'. apply (GZB3 i' g' Hi'). unfold d3, LibRepDef_r2.def_slot_set. rewrite d_h_sd_h8SU. exact Hg'. }
          assert (MC4 : MemInvSUc librep hp F d4 st2 m4 c4).
          { eapply (minvc_reframe_hSU LR_FRAME LR_VM F d3 d4 st2 m3 m4 [(ac_sp F + SU_V_OFF + 192, ac_sp F + SU_V_OFF + 576)] c2 c4 LA3 LBL3);
              try first [exact V3| exact REL3| exact WF3| exact CH3| exact SCR3| exact HP3| exact CBK3| exact LR4| exact AEF3| exact SO3
                        | exact PAY3| exact CFG3| exact IB13| exact IB23| exact IB33| exact ERR3| exact UP3| exact UR3| exact SYS3| exact SB3
                        | exact AUX3| exact GZB4| exact (conj GZB4 ASTRm3)| exact AOK| exact MU4| exact WM4| exact MEMI4| exact ST4| exact V4| exact REL4
                        | exact (di_wf _ DI4)| reflexivity].
            all: try (repeat constructor; cbn; unfold SU_V_OFF; lia). }
          assert (PR34 : presSU F (winVSU F) m3 m4).
          { eapply (PA_hnO.presSU_storeO F st2 (LA3 ++ LBL3) m3 m4 (winVSU F) (ac_sp F + SU_V_OFF + 192) (ac_sp F + SU_V_OFF + 576));
              [exact HP3| exact AOK| unfold SU_DS_FRAME, SU_V_OFF; lia| exact MU4| exact WM4| intros a Ha; unfold winVSU; lia]. }
          assert (KEEP4 : forall A cs, rw_cells psegsUS m3 A cs -> ac_sp F - 352 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF ->
                            rw_cells psegsUS m4 A cs).
          { intros A cs H HA HB. eapply PA_hnO.rw_cells_presSU_keepO; [exact H| exact PR34| unfold SU_DS_FRAME; lia| lia|].
            intros a Ha X. unfold winVSU in X. lia. }
          assert (N4 : rw_cells psegsUS m4 (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 hnv)]) by (apply KEEP4; [exact N3| lia| cbn; unfold SU_V_OFF; lia]).
          assert (LC04 : rw_cells psegsUS m4 (ac_sp F - 352) [CB 128 l0]) by (apply KEEP4; [exact LC03| lia| cbn; unfold SU_V_OFF; lia]).
          assert (LC24 : rw_cells psegsUS m4 (ac_sp F - 352 + 128 + 8) [CB 112 l2]) by (apply KEEP4; [exact LC23| lia| cbn; unfold SU_V_OFF; lia]).
          assert (SV4 : rw_cells psegsUS m4 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv))
            by (apply KEEP4; [exact SV3| unfold SU_DS_FRAME, SU_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_8SU, LSV; unfold SU_DS_FRAME, SU_DS_SAVES_OFF, SU_V_OFF; lia]).
          assert (PR04 : presSU F (SU_A15_lib.W15SU F) m m4).
          { eapply PA_fr_lib.presSU_trans; [exact PR03|]. eapply SU_A15_lib.presSU_mono; [| exact PR34]. intros a X. left. exact X. }
          assert (MF04 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0) d d4).
          { eapply mf_trans; [exact MF2| unfold d4; eapply SU_A15_lib.hstore_mf0SU; exact MF2| gzt; lia| lia]. }
          assert (BLK4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d4).
          { unfold d4. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkWantS.dblk_set; [exact BLK2|].
            unfold e4. cbn. intros z0 ds0 E0. injection E0 as _ <-.
            pose proof (ZdRdiSymLoU.blk_reset14 ds (mkZCall [] 0 z) DBK) as BR. rewrite ER in BR. exact BR. }
           
          eapply su8_s3. apply evt_done. cbn beta iota.
          lazymatch goal with |- implM _ ?P _ _ _ =>
            change P with (HT8.hdr_tail8 raw_malloc ps_so set_so_ps slot hnv ds' (zr_strm zr) n4 1 d4) end.
          assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := n4 |}).
          { unfold d4. rewrite d_h_sd_h8SU. apply nthN_set_nthN_same8SU. rewrite HL2. lia. }
          assert (MF04' : mf (6 + GzCloseM.GZCLOSE_TICKS_S) d d4) by (rewrite <- (Z.add_0_r (6 + GzCloseM.GZCLOSE_TICKS_S)); exact MF04).
          eapply (su8_G F d d4 m m4 st2 c4 sv l0 l2 slot hnv ds' (zr_strm zr) n4 1 (nthN slot (pws c2) 0) FR2 fc3);
            [exact AOK| exact ROOM| exact MC4| exact DI4| exact MF04'| exact BLK4| exact SLT| exact NTH4| rewrite PWS4; reflexivity
            | lia| exact HNR| right; reflexivity| left; apply land_m257_used8SU| exact LSV| exact SV4| exact LC04| exact N4
            | exact LC24| exact PR04| exact FRM3].
    -  
      rewrite WRES in *.
      apply PA_fr_lib.implM_prefix'.
      eapply (su8_s1 _ (ac_sp F - 352) 0 (bv_unsigned w') m2 FR2 fc2);
        [lia| lia| lia| apply bv_unsigned_in_range| rewrite Z_to_bv_bv_unsigned; exact N2| | intros X; lia| intros X; lia].
      intros _. apply evt_done. cbn beta iota zeta.
      apply implMD_ret. apply evt_done.
      destruct (SU_A15_lib.locals_closeSU m2 (ac_sp F - 352) l0 w' l2 LC02 N2 LC22) as (loc2 & LOC2).
      unfold arm_postSU.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM2|]. split; [unfold DSL_SKIP; lia|]. split; [exists c2; exact MC2|].
      split; [exact SV2|].
      split; [exact LOC2|].
      split.
      { eapply SU_A15_lib.presSU_mono; [exact (SU_A15_lib.W15SU_arm F)| exact PR02]. }
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
  Qed.

   
  Theorem SU_A08_proof : SU_A08.SU_A08_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK8S BKK8S CSTR GZS_LE HPUT_SU KILL_SU LR_ARENA LR_BLKS LR_DEF_HN_CLEAR LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_SLOT_DEFHDR LR_VM LR_WORDS_APART LR_ZSTRM LR_ZTINV RME SETH SLOTW TREP_FP TW Z8S ZALLOC deflateReset_siteOSU hset_siteA_r2 minvc_reframe_hSU note_siteGSU want_def_site_stmtOSU.
    unfold SU_A08.SU_A08_stmt.
    exact (ArmBudKSU.arm_stmtSUxB_ofK0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 8%N
             su8_core BK8S BKK8S).
  Qed.
End Arm8SU.
