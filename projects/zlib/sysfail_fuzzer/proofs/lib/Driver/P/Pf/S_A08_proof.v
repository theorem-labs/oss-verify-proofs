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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift BlkWantS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiSymLoU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_hnO PA_model ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require kill_stmtS hput_siteS flag_siteS u32_siteS P_take_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require want_def_site_stmtOS deflateReset_siteOS note_siteGS minvc_reframe_hS
     zalloc_siteAS HdNewT dsethdr_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import cstr_siteO_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_walk S_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A08.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A08_G S_A08_R S_A08_E S_A08_N S_A08_C S_A08_T.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A08_stages.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A08_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma t8_hsjoinZ : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 1) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_ZA) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T8_HS_JOIN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T8_HS_JOIN, S_T8_ZA in *.
   
  zstep. exact K.
Qed.

Lemma rw_cells_nil8P : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma cells_size_map_C8_8P0 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.
 
Definition al16S8 (x : Z) : Prop := x mod 16 = 0.
Definition al8S8 (x : Z) : Prop := x mod 8 = 0.

Lemma land255_8P : forall h, 0 <= Z.land h 255 < 256.
Proof. intros h. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.

 
Lemma hn_test8P : forall h, 0 <= h ->
  (negb (Z.land h DEF_USED =? 0) && (15 <? WB_OF h))%bool = (negb (Z.land h 256 =? 0) && negb (Z.land h 240 <? 80))%bool.
Proof.
  intros h Hh. unfold DEF_USED, WB_OF, WB_BIAS. f_equal.
  replace (Z.land h 240) with (Z.land (Z.land h 255) 240) by (rewrite <- Z.land_assoc; reflexivity).
  pose proof (land255_8P h) as B.
  set (b := Z.land h 255) in *. clearbody b.
  pose proof (byte_cases (fun b => Bool.eqb (15 <? b - 64) (negb (Z.land b 240 <? 80))) ltac:(vm_compute; reflexivity) b
                ltac:(lia)) as E.
  apply Bool.eqb_prop in E. exact E.
Qed.

 
Lemma wb_nib8P : forall h, 0 <= h -> Z.land h 240 < 80 -> WB_OF h <= 15.
Proof.
  intros h Hh H. unfold WB_OF, WB_BIAS.
  replace (Z.land h 240) with (Z.land (Z.land h 255) 240) in H by (rewrite <- Z.land_assoc; reflexivity).
  pose proof (land255_8P h) as B.
  set (b := Z.land h 255) in *. clearbody b.
  pose proof (byte_cases (fun b => Bool.eqb (Z.land b 240 <? 80) (b <? 80)) ltac:(vm_compute; reflexivity) b ltac:(lia)) as E.
  apply Bool.eqb_prop in E. apply Z.ltb_lt in H. rewrite E in H. apply Z.ltb_lt in H. lia.
Qed.
 
Lemma land_m257_used8P : forall h, Z.land (Z.land h (Z.lnot DEF_USED)) DEF_USED = 0.
Proof. intros h. unfold DEF_USED. rewrite <- Z.land_assoc. change (Z.land (Z.lnot 256) 256) with 0. apply Z.land_0_r. Qed.
 
Lemma hn_clr_eq8P : forall h, 0 <= h < 2^64 -> hn_clr h = Z.land h (Z.lnot DEF_USED).
Proof.
  intros h Hh. unfold hn_clr.
  rewrite <- (Z.mod_small h (2^64)) at 2 by lia.
  rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma land_m257_range8P : forall h, 0 <= h < 2^64 -> 0 <= Z.land h (Z.lnot DEF_USED) < 2^64.
Proof.
  intros h Hh.
  rewrite <- (Z.mod_small h (2^64)) by lia. rewrite <- Z.land_ones by lia.
  rewrite <- Z.land_assoc, (Z.land_comm (Z.ones 64) (Z.lnot DEF_USED)), Z.land_assoc.
  rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

 
Lemma nthN_set_nthN_same8P : forall {A} i (l : list A) v dflt, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) dflt = v.
Proof. intros A i l v dflt H. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact H. Qed.
Lemma set_nth_twice8P : forall {A} (l : list A) i a b, set_nth i (set_nth i l a) b = set_nth i l b.
Proof. intros A l. induction l as [|x l IH]; intros i a b; [destruct i; reflexivity|]. destruct i; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma set_nthN_twice8P : forall {A} i (l : list A) a b, set_nthN i (set_nthN i l a) b = set_nthN i l b.
Proof. intros. rewrite !set_nthN_set_nth. apply set_nth_twice8P. Qed.
Lemma sd_h_twice8P : forall (d : DS) h1 h2, sd_h (sd_h d h1) h2 = sd_h d h2.
Proof. intros [] h1 h2. reflexivity. Qed.
Lemma d_h_sd_h8P : forall (d : DS) h, d_h (sd_h d h) = h.
Proof. intros [] h. reflexivity. Qed.
Lemma d_steps_sd_h8P : forall (d : DS) h, d_steps (sd_h d h) = d_steps d.
Proof. intros [] h. reflexivity. Qed.

Section Arm8S.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.
  Hypothesis LR_DEF_HN_CLEAR : LibRepDef_r2.LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LibRepDef_r2.LR_WORDS_APART_stmt librep.
  Hypothesis LR_SLOT_DEF : LR_SLOT_DEF_lawS librep srep_def.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_ARENA : LR_ARENA_lawS librep.
  Hypothesis LR_SLOT_DEFHDR : HdNewT.LR_SLOT_DEFHDR_B_lawS trep tfp srep_def librep.
  Hypothesis TREP_FP : HdNewT.TREP_FP_T trep tfp.
  Hypothesis SLOTW : HdNewT.SLOTW_T librep.
  Hypothesis ZD2 : ZdStmt2DP.zd_lib2DP srep_def trep.
   
  Hypothesis Z8S : zstepS 8%N = ZArmsGen.op_def_header raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK8S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 8%N.
  Hypothesis BKK8S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 8%N.
   
  Hypothesis KILL : kill_stmtS.KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT : hput_siteS.hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_iface.towrite_stmt.
  Hypothesis RME : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocE.rmalloc_stmt_e.
   
  Hypothesis WD : want_def_site_stmtOS.want_def_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis DRESET : deflateReset_siteOS.deflateReset_siteOS_stmt.
  Hypothesis minvc_reframe_hS : minvc_reframe_hS.minvc_reframe_hS_stmt librep hp.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
  Hypothesis FLAG : flag_siteS.P_dsl_flag_S_stmt.
  Hypothesis U32 : u32_siteS.P_dsl_u32_S_stmt.
  Hypothesis TAKE : P_take_S.P_dsl_take_S_stmt.
  Hypothesis ZALLOC : forall librep' : mem -> DS -> list Z -> list block -> list block -> Prop,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS.zalloc_siteAS_stmt librep' hp.
  Hypothesis CSTR : forall librep', LR_FRAME_lawS librep' -> LR_VM_lawS librep' -> LR_ARENA_lawS librep' -> cstr_siteO_S_stmt librep' hp.
  Hypothesis DSH : dsethdr_siteOS.dsethdr_siteOS_stmt librep hp srep_def trep tfp.

   
  Lemma s8_T : s8_T_stmt librep hp.
  Proof using LR_FRAME LR_VM LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LR_ZSTRM LR_ARENA LR_SLOT_DEFHDR TREP_FP SLOTW TW NOTE DSH.
    exact (S_A08_T.s8_T_of librep hp srep_def trep tfp LR_FRAME LR_VM LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LR_ZSTRM LR_ARENA
             LR_SLOT_DEFHDR TREP_FP SLOTW TW NOTE DSH).
  Qed.

   
  Lemma s8_G : s8_G_stmt librep hp.
  Proof using LR_FRAME LR_VM LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LR_ZSTRM LR_ARENA LR_SLOT_DEFHDR TREP_FP SLOTW TW NOTE DSH
              RME ZALLOC FLAG U32 TAKE CSTR.
    exact (S_A08_G.s8_G_of_R librep hp LR_FRAME LR_VM LR_ARENA TW RME ZALLOC
             (S_A08_R.s8_R_of_E librep hp LR_FRAME FLAG U32
               (S_A08_E.s8_E_of_N librep hp LR_FRAME FLAG TAKE ZALLOC RME TW
                 (S_A08_N.s8_N_of_C librep hp LR_FRAME FLAG ZALLOC CSTR
                   (S_A08_C.s8_C_of_T librep hp LR_FRAME FLAG ZALLOC CSTR s8_T))))).
  Qed.

  

  Definition hdr8_goal : Prop :=
    forall (F : actxS) (d : DS) (s : PState)
           (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (sv : list word) (loc : list byte) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      sactx_ok F -> MemInvS librep hp F d s m -> dinv d -> arm_room d ->
      length sv = 13%nat -> rw_cells psegsS m (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
      rw_cells psegsS m (ac_sp F - S_DS_FRAME) [CB 232 loc] ->
      gp = wz (ac_gp F) -> tp = wz RATP -> frm0 fc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.exit_kitP m ->
      implM psegsS (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 8%N d) s
            (arm_postS librep hp F 8%N d m sv gp tp)
            (MS (mkR ra (wz (ac_sp F - S_DS_FRAME)) gp tp t0 t1 t2 (wz (ac_sp F + S_V_OFF)) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz (S_ARM_ENTRY 8%N)) fc None m (seg_rom psegsS)).

  Theorem hdr8_core : hdr8_goal.
  Proof using LR_FRAME LR_VM LR_KINDS LR_HP_SOME LR_HP_NZ LR_FA_READY LR_DEF_HN_CLEAR LR_WORDS_APART LR_SLOT_DEF LR_ZSTRM LR_BLKS
              LR_ZTINV LR_ARENA LR_SLOT_DEFHDR TREP_FP SLOTW ZD2 Z8S KILL HPUT TW RME WD DRESET minvc_reframe_hS NOTE FLAG U32 TAKE
              ZALLOC CSTR DSH.
    unfold hdr8_goal.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM LSV SV LOC -> -> FRM BLK XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 8%N d) with (zstepS 8%N d).
    rewrite Z8S. unfold ZArmsGen.op_def_header.
    change (ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps) with want_def_site_stmtOS.want_def_mPS.
    rewrite <- S_T8_ENTRY_arm. unfold wz in *.
    pose proof PA_fr_lib.S_V_OFF_val as EVO.
    assert (WDD : (want_def_site_stmtOS.WD_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in WDD.
    assert (RD0 : (deflateReset_siteOS.DEFLATERESET_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in RD0.
    assert (SPD16 : al16S8 (ac_sp F - 336)) by (unfold al16S8; rewrite Zminus_mod, A16; reflexivity).
    assert (HN8 : al8S8 (ac_sp F - 336 + 112)) by (unfold al8S8; clear - A16; Z.div_mod_to_equations; lia).
    clear A16.
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX).
     
    pose proof (rw_cells_split_CB psegsS m (ac_sp F - 336) [] 232 loc [] [112; 8; 112]%nat LOC eq_refl) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (CB 112 ?a :: CB 8 ?b :: CB 112 ?e :: _) =>
      set (l0 := a) in LS; set (lh := b) in LS; set (l2 := e) in LS end.
    pose proof (rw_cells_cb_wordsS m (ac_sp F - 336) [CB 112 l0] 1 lh [CB 112 l2] LS) as LW.
    cbn [zcells zjunks app map firstn skipn] in LW.
    set (w112 := zjunk _) in LW.
    pose proof (proj1 (rw_cells_app psegsS _ _ [CB 112 l0] _) LW) as [LC0 LW1]. cbn [cells_size csize Nat.add] in LW1.
    change (Z.of_nat 112) with 112 in LW1.
    pose proof (proj1 (rw_cells_app psegsS _ _ [C8 (Z_to_bv 64 w112)] _) LW1) as [N0 LC2]. cbn [cells_size csize Nat.add] in LC2.
    change (Z.of_nat 8) with 8 in LC2.
    clear LS LW LW1.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (t8_s0 _ (ac_sp F - 336) (Z_to_bv 64 w112) m FR fc); [clear - AL ALO ARS; lia| clear - ATR AB47; lia| exact MEMI| exact N0|].
    intros m1 N1 MU1 WM1 MI1. apply evt_done.
    assert (XK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.exit_kitP m1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.exit_kitP_munch; [exact MU1| exact WM1| | exact XK].
      intros a Ha. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.exit_kit_cells_imgP a Ha) as (I1 & _).
      cbn; split; [clear - I1 AL ALO ARS; lia| exact I]. }
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply (S_A15_lib.stk_store_cellS m m1 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 0)]
                [(ac_sp F - 336 + 112, ac_sp F - 336 + 120)]);
        [exact ST| clear - ARS; lia| cbn; clear; lia| exact MU1| exact WM1| cbn; split; [clear; lia| exact I]
        | cbn; split; [clear; lia| exact I]| exact N1]. }
    assert (V1 : VAT psegsS m1 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V0| exact MU1| exact WM1| rewrite vcells_size; cbn; split; [clear - EVO; lia| exact I]]. }
    destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d d st m m1 c c (ac_sp F - 336 + 112) (ac_sp F - 336 + 120)
                AOK MC MU1 WM1 MI1 ST1 ltac:(unfold S_DS_FRAME; clear; lia) ltac:(clear - EVO; lia) V1 REL WF eq_refl eq_refl
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [MC1 PR01].
    assert (LC01 : rw_cells psegsS m1 (ac_sp F - 336) [CB 112 l0]).
    { eapply rw_cells_transport; [exact LC0| exact MU1| exact WM1| cbn; split; [clear; lia| exact I]]. }
    assert (LC21 : rw_cells psegsS m1 (ac_sp F - 336 + 112 + 8) [CB 112 l2]).
    { eapply rw_cells_transport; [exact LC2| exact MU1| exact WM1| cbn; split; [clear; lia| exact I]]. }
    assert (SV1 : rw_cells psegsS m1 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SV| exact MU1| exact WM1|].
      rewrite cells_size_map_C8_8P0, LSV; unfold S_DS_SAVES_OFF; cbn; split; [clear; lia| exact I]. }
     
    eapply implMD_bind.
    { eapply (BudLift.implM_tall_and psegsS _ _ _
                (fun p : (option ZArmsGen.defh * DS) * PState =>
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk (snd (fst p))
                   /\ BlkWantS.WK (fst (fst p)))).
      - eapply (WD LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_FA_READY KILL HPUT F (ac_sp F - 336) [] d st m1 c (ac_sp F - 336 + 112)).
        + exact AOK.
        + exact MC1.
        + apply rw_cells_nil8P; clear - AL ALO ARS ATR AB47; lia.
        + unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; clear; lia.
        + exact SPD16.
        + unfold S_DS_FRAME; clear; lia.
        + clear - WDD ARS; lia.
        + exact DI.
        + exact RM1.
        + unfold want_def_site_stmtOS.ZD_TICKS_S; clear - RM2; lia.
        + clear - RM3; lia.
        + right. unfold S_DS_FRAME, S_DS_SAVES_OFF. cbn [cells_size Z.of_nat].
          split; [clear; lia|]. split; [clear; lia|]. split; [clear; lia|]. split; [exact HN8|]. eexists; exact N1.
        + exact FRM.
        + exact (proj2 (proj2 XK1)).
        + unfold GzCloseM.GZCLOSE_TICKS_S; clear - RM2; lia.
      - exact (BlkWantS.dT_want_def_blk raw_malloc raw_free ps_so set_so_ps d st BLK). }
    cbv beta. intros w d2 st2 ms2 [PO2 [BLK2 WK2]]. cbn [fst snd] in BLK2, WK2.
    destruct PO2 as (q0 & q1 & q2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FRM2 & MC2 & FC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even S_T8_RET_WD) by (unfold S_T8_RET_WD; cbn; lia).
    destruct (HNC ltac:(clear - ARS ALO AL; lia)) as (w' & N2 & W'E). clear HNC.
    assert (KEEP2 : forall A cs, rw_cells psegsS m1 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
                      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ want_def_site_stmtOS.hnWinOS F (ac_sp F - 336 + 112) a) ->
                      rw_cells psegsS m2 A cs).
    { intros A cs H HA HB HW. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR2| unfold S_DS_FRAME; clear - HA; lia| exact HB| exact HW]. }
    assert (LC02 : rw_cells psegsS m2 (ac_sp F - 336) [CB 112 l0]).
    { apply KEEP2; [exact LC01| clear; lia| cbn; clear - ATR AB47; lia|].
      intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; clear - Ha X EVO; lia. }
    assert (LC22 : rw_cells psegsS m2 (ac_sp F - 336 + 112 + 8) [CB 112 l2]).
    { apply KEEP2; [exact LC21| clear; lia| cbn; clear - ATR AB47; lia|].
      intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; clear - Ha X EVO; lia. }
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { apply KEEP2; [exact SV1| unfold S_DS_SAVES_OFF; clear; lia
                   | rewrite cells_size_map_C8_8P0, LSV; unfold S_DS_SAVES_OFF; clear - ATR AB47; lia|].
      intros a Ha [X|[_ X]]; rewrite cells_size_map_C8_8P0, LSV in Ha; unfold S_DS_SAVES_OFF in Ha; unfold winVS in X;
        clear - Ha X EVO; lia. }
    assert (PR02 : presS F (S_A15_lib.W15S F) m m2).
    { eapply PA_fr_lib.presS_trans.
      - eapply P_fr_lib.presS_mono; [| exact PR01]. intros a Ha. right. unfold S_DS_FRAME. cbv beta in Ha. clear - Ha. lia.
      - eapply P_fr_lib.presS_mono; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; unfold S_DS_FRAME; clear - X; lia]. }
    destruct w as [[[[slot hnv] z] ds]|].
    -  
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in W'E. unfold wz in W'E. subst w'. subst pv.
      pose proof WK2 as DBK. cbn [BlkWantS.WK] in DBK.
      apply PA_fr_lib.implM_prefix'.
      eapply (t8_s1 _ (ac_sp F - 336) (nthN slot (pws c2) 0) hnv m2 FR2 fc2);
        [clear - PVP; lia| exact HNR| exact N2| intros PZ; exfalso; clear - PZ PVP; lia| |].
      +  
        intros y10 y11 _ HT. apply evt_done. cbn beta iota zeta.
        rewrite (hn_test8P hnv ltac:(clear - HNR; lia)).
        assert (TF : (negb (Z.land hnv 256 =? 0) && negb (Z.land hnv 240 <? 80))%bool = false).
        { destruct HT as [E|E]; [rewrite E; reflexivity|]. rewrite (proj2 (Z.ltb_lt _ _) E), andb_false_r. reflexivity. }
        rewrite TF.
        eapply (S_A15_lib.implMD_run_bindS _ (fun d0 : DS => (Some (ds, z, hnv, 0), d0))); [intros st0; reflexivity|].
        cbn beta iota.
        lazymatch goal with |- implM _ ?P _ _ _ => change P with (HT8.hdr_tail8 raw_malloc ps_so set_so_ps slot hnv ds z hnv 0 d2) end.
        assert (MF02 : mf (6 + GzCloseM.GZCLOSE_TICKS_S) d d2) by (gzt; exact MF2).
        eapply (s8_G F d d2 m m2 st2 c2 sv l0 l2 slot hnv ds z hnv 0 (nthN slot (pws c2) 0) FR2 fc2);
          [exact AOK| exact ROOM| exact MC2| exact DI2| exact MF02| exact BLK2| exact SLT| exact NTH| reflexivity| exact PVP
          | exact HNR| left; reflexivity| | exact LSV| exact SV2| exact LC02| exact N2| exact LC22| exact PR02| exact FRM2].
        destruct HT as [E|E]; [left; unfold DEF_USED; exact E| right; apply wb_nib8P; [clear - HNR; lia| exact E]].
      +  
        intros y11 _ U1 W2. apply evt_done. cbn beta iota zeta.
        rewrite (hn_test8P hnv ltac:(clear - HNR; lia)).
        assert (TT : (negb (Z.land hnv 256 =? 0) && negb (Z.land hnv 240 <? 80))%bool = true).
        { apply andb_true_intro. split; apply negb_true_iff; [apply Z.eqb_neq; exact U1| apply Z.ltb_ge; exact W2]. }
        rewrite TT.
        destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:ER. cbn beta iota zeta.
        apply PA_fr_lib.implM_prefix'. eapply evt_cut.
        { eapply (DRESET librep hp srep_def trep LR_FRAME LR_SLOT_DEF LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LR_ZSTRM ZD2
                    F (ac_sp F - 336) [] d2 st2 m2 c2 slot z ds hnv).
          - exact AOK.
          - exact MC2.
          - apply rw_cells_nil8P; clear - AL ALO ARS ATR AB47; lia.
          - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; clear; lia.
          - exact SPD16.
          - unfold S_DS_FRAME; clear; lia.
          - clear - RD0 ARS; lia.
          - exact DI2.
          - exact BLK2.
          - exact SLT.
          - exact NTH.
          - unfold S_T8_RET_RS. vm_compute. reflexivity.
          - exact FRM2. }
        intros ms3 PO3. unfold deflateReset_siteOS.dreset_postOS in PO3. rewrite ER in PO3.
        destruct PO3 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & fc3 & m3 & -> & FRM3 & RCR & MC3 & DI3
                         & FC3 & PR23).
        rewrite (ret_pc_even S_T8_RET_RS) by (unfold S_T8_RET_RS; cbn; lia).
        set (d3 := LibRepDef_r2.def_slot_set d2 slot (zr_strm zr) ds' hnv) in *.
        pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CBK3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                           & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & _).
        assert (HL2 : length (d_h d2) = 16%nat) by exact (vw_h_len _ (di_wf _ DI2)).
        assert (KEEP3 : forall A cs, rw_cells psegsS m2 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                          rw_cells psegsS m3 A cs).
        { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR23| unfold S_DS_FRAME; clear - HA; lia
                                                                  | clear - HB EVO ATR AB47; lia|].
          intros a Ha X. unfold winVS in X. clear - Ha X HB. lia. }
        assert (N3 : rw_cells psegsS m3 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 hnv)]) by (apply KEEP3; [exact N2| clear; lia| cbn; clear - EVO; lia]).
        assert (LC03 : rw_cells psegsS m3 (ac_sp F - 336) [CB 112 l0]) by (apply KEEP3; [exact LC02| clear; lia| cbn; clear - EVO; lia]).
        assert (LC23 : rw_cells psegsS m3 (ac_sp F - 336 + 112 + 8) [CB 112 l2]) by (apply KEEP3; [exact LC22| clear; lia| cbn; clear - EVO; lia]).
        assert (SV3 : rw_cells psegsS m3 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
          by (apply KEEP3; [exact SV2| unfold S_DS_SAVES_OFF; clear; lia| rewrite cells_size_map_C8_8P0, LSV; unfold S_DS_SAVES_OFF; clear - EVO; lia]).
        assert (PR03 : presS F (S_A15_lib.W15S F) m m3).
        { eapply PA_fr_lib.presS_trans; [exact PR02|]. eapply P_fr_lib.presS_mono; [exact (S_A15_lib.winVS_W15S F)| exact PR23]. }
        assert (MF03 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0) d d3).
        { eapply mf_trans; [exact MF2| unfold d3, LibRepDef_r2.def_slot_set; eapply S_A15_lib.hstore_mf0S; exact MF2| gzt; clear; lia| clear; lia]. }
         
        eapply (t8_rsback _ (ac_sp F - 336) (ac_sp F + S_V_OFF) hnv (zr_rc zr) m3 FR2 fc3);
          [exact RCR| exact HNR| clear - EVO ATR AB47 AL ALO ARS; lia| clear - EVO ATR AB47; lia| exact N3| |].
        *  
          intros RNZ. apply evt_done.
          destruct (Z.eqb_spec (zr_rc zr) Z_OK) as [E|_].
          { exfalso. unfold Z_OK in E. exact (RNZ E). }
          apply S_A15_lib.implMD_bind_cpsS.
          unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbn beta.
          apply implMD_ret. apply evt_done. cbn [fst snd].
          change (sd_h d2 (set_nthN slot (d_h d2) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |})) with d3.
          cbn beta iota. apply implMD_ret. apply evt_done.
          destruct (S_A15_lib.locals_closeS m3 (ac_sp F - 336) l0 (Z_to_bv 64 hnv) l2 LC03 N3 LC23) as (loc3 & LOC3).
          unfold arm_postS.
          do 31 eexists. split; [reflexivity|].
          split; [exact FRM3|]. split; [unfold DSL_SKIP; clear; lia|]. split; [eexists; exact MC3|].
          split; [exact SV3|].
          split; [exact LOC3|].
          split.
          { eapply P_fr_lib.presS_mono; [exact (S_A15_lib.W15S_arm F)| exact PR03]. }
          eapply mf_arm_frame; [exact MF03| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; clear; lia].
        *  
          intros RZ. apply evt_done.
          destruct (Z.eqb_spec (zr_rc zr) Z_OK) as [_|E]; [| exfalso; unfold Z_OK in E; exact (E RZ)].
          set (n4 := Z.land hnv (Z.lnot DEF_USED)).
          set (e4 := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := n4 |}).
          apply S_A15_lib.implMD_bind_cpsS.
          unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbn beta.
          apply implMD_ret.
          assert (N4R : 0 <= n4 < 2^64) by exact (land_m257_range8P hnv HNR).
          pose proof (S_A15_lib.u8_pre_ofS hp F d3 st2 m3 c2 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC2 & _ & _ & _).
          assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}).
          { unfold d3, LibRepDef_r2.def_slot_set. rewrite d_h_sd_h8P. apply nthN_set_nthN_same8P. rewrite HL2. clear - SLT; lia. }
           
          assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d3) h_empty) = h_kind e4 -> nthN j (pws c2) 0 <> nthN slot (pws c2) 0).
          { intros j Hj Kj. eapply (LR_WORDS_APART m3 d3 (pws c2) LA3 LBL3 j slot LR3); [clear - Hj SLT; lia| exact SLT| clear - Hj; lia| | |].
            - assert (INj : In (nthN j (d_h d3) h_empty) (d_h d3)).
              { rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF3). clear - Hj SLT; lia. }
              pose proof (proj1 (LR_KINDS m3 d3 (pws c2) LA3 LBL3 LR3) _ INj) as ((KDj & _) & _).
              destruct (KDj Kj) as (zj & dsj & Ej). rewrite Ej. discriminate.
            - rewrite NTH3. discriminate.
            - intros (_ & fd & Efd). rewrite NTH3 in Efd. cbn in Efd. discriminate Efd. }
          destruct (S_A15_lib.hsetS_rel hp (ac_pay F) (ac_cfg F) d3 c2 slot e4 (nthN slot (pws c2) 0) n4 REL3 WF3 WFC2 SLT
                      eq_refl ltac:(rewrite NTH3; reflexivity) FIRST eq_refl
                      ltac:(apply LR_HP_SOME; exact PVP) ltac:(clear - PVP; lia) N4R ltac:(cbn; unfold K_DEF; clear; lia))
            as (EH & REL4 & WFC4 & PWS4).
          change (h_kind e4) with 3 in EH, REL4, WFC4, PWS4.
           
          rewrite (hn_clr_eq8P hnv HNR). fold n4.
          eapply (t8_hset _ (ac_sp F + S_V_OFF) c2 (nthN slot (pws c2) 0) n4 m3 FR2 fc3);
            [ exact V3 | exact WFC2 | exact MEMI3 | clear - PVP; lia | exact N4R | clear - EVO ATR AB47 AL ALO ARS; lia
            | unfold VSIZE; clear - EVO ATR AB47; lia | ].
          intros y10' y12' y14' m4 MU4 WM4 MI4 V4. rewrite EH in V4.
          set (c4 := S_A15_lib.hset_cS c2 slot 3 (nthN slot (pws c2) 0) n4) in *.
          assert (ED4 : sd_h d3 (set_nthN slot (d_h d3) e4) = sd_h d2 (set_nthN slot (d_h d2) e4)).
          { unfold d3, LibRepDef_r2.def_slot_set. rewrite sd_h_twice8P, d_h_sd_h8P, set_nthN_twice8P. reflexivity. }
          rewrite ED4 in REL4.
          set (d4 := sd_h d2 (set_nthN slot (d_h d2) e4)) in *.
          assert (STS : ds_status ds' = INIT_STATE \/ ds_status ds' = GZIP_STATE).
          { pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as RS. rewrite ER in RS. cbn in RS. apply RS. unfold Z_OK. exact RZ. }
          assert (LR4 : librep m3 d4 (pws c4) LA3 LBL3).
          { rewrite PWS4. rewrite <- ED4.
            exact (LR_DEF_HN_CLEAR m3 d3 (pws c2) LA3 LBL3 slot (zr_strm zr) ds' hnv LR3 SLT NTH3 HNR STS). }
          assert (DI4 : dinv d4) by (unfold d4, e4; apply S_A15_lib.hstore_dinvS; [exact DI2| reflexivity| unfold K_DEF; clear; lia| exact N4R]).
          assert (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F))
            by (eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; split; [unfold S_V_OFF; clear; lia| exact I]]).
          assert (MC4 : MemInvSc librep hp F d4 st2 m4 c4).
          { eapply (minvc_reframe_hS LR_FRAME LR_VM F d3 d4 st2 m3 m4 [(ac_sp F + S_V_OFF + 192, ac_sp F + S_V_OFF + 576)] c2 c4 LA3 LBL3).
            - exact V3.
            - exact REL3.
            - exact WF3.
            - exact CH3.
            - exact SCR3.
            - exact HP3.
            - exact CBK3.
            - exact LR4.
            - exact AEF3.
            - exact SO3.
            - exact PAY3.
            - exact CFG3.
            - exact IB13.
            - exact IB23.
            - exact IB33.
            - exact ERR3.
            - exact UP3.
            - exact UR3.
            - exact SYS3.
            - exact SB3.
            - exact AUX3.
            - pose proof MC2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GZR2).
              lazymatch type of GZR2 with _ /\ _ => destruct GZR2 as [GZR2 _] | _ => idtac end.
              first
                [ (intros j0 g0 J0 HG0; unfold d4 in HG0 |- *; rewrite d_steps_sd_h8P; rewrite d_h_sd_h8P in HG0;
                   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.nthN_set_nthN_cases (d_h d2) slot j0 e4
                               h_empty) as [EJ0|EJ0];
                     rewrite EJ0 in HG0; [unfold e4 in HG0; cbn in HG0; discriminate HG0| exact (GZR2 j0 g0 J0 HG0)])
                | split;
                  [ intros j0 g0 J0 HG0; unfold d4 in HG0 |- *; rewrite d_steps_sd_h8P; rewrite d_h_sd_h8P in HG0;
                    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.nthN_set_nthN_cases (d_h d2) slot j0 e4
                                h_empty) as [EJ0|EJ0];
                      rewrite EJ0 in HG0; [unfold e4 in HG0; cbn in HG0; discriminate HG0| exact (GZR2 j0 g0 J0 HG0)]
                  | pose proof MC3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GZR3m);
                    exact (proj2 GZR3m) ] ].
            - exact AOK.
            - exact MU4.
            - exact WM4.
            - repeat constructor; cbn; unfold S_V_OFF; clear - ARS ALO; lia.
            - exact MI4.
            - exact ST4.
            - exact V4.
            - exact REL4.
            - exact (di_wf _ DI4).
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity. }
          assert (PR34 : presS F (winVS F) m3 m4).
          { eapply (PA_hnO.presS_storeO F st2 (LA3 ++ LBL3) m3 m4 (winVS F) (ac_sp F + S_V_OFF + 192) (ac_sp F + S_V_OFF + 576));
              [exact HP3| exact AOK| unfold S_DS_FRAME, S_V_OFF; clear; lia| exact MU4| exact WM4| intros a Ha; unfold winVS; clear - Ha; lia]. }
          assert (KEEP4 : forall A cs, rw_cells psegsS m3 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF + 192 ->
                            0 <= A -> rw_cells psegsS m4 A cs).
          { intros A cs H HB H0. eapply rw_cells_transport; [exact H| exact MU4| exact WM4| cbn; split; [clear - HB; lia| exact I]]. }
          assert (N4 : rw_cells psegsS m4 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 hnv)])
            by (apply KEEP4; [exact N3| cbn; clear - EVO; lia| clear - AL ALO ARS; lia]).
          assert (LC04 : rw_cells psegsS m4 (ac_sp F - 336) [CB 112 l0])
            by (apply KEEP4; [exact LC03| cbn; clear - EVO; lia| clear - AL ALO ARS; lia]).
          assert (LC24 : rw_cells psegsS m4 (ac_sp F - 336 + 112 + 8) [CB 112 l2])
            by (apply KEEP4; [exact LC23| cbn; clear - EVO; lia| clear - AL ALO ARS; lia]).
          assert (SV4 : rw_cells psegsS m4 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
            by (apply KEEP4; [exact SV3| rewrite cells_size_map_C8_8P0, LSV; unfold S_DS_SAVES_OFF; clear - EVO; lia
                             | unfold S_DS_SAVES_OFF; clear - AL ALO ARS; lia]).
          assert (PR04 : presS F (S_A15_lib.W15S F) m m4).
          { eapply PA_fr_lib.presS_trans; [exact PR03|]. eapply P_fr_lib.presS_mono; [exact (S_A15_lib.winVS_W15S F)| exact PR34]. }
          assert (MF04 : mf (6 + GzCloseM.GZCLOSE_TICKS_S) d d4).
          { rewrite <- (Z.add_0_r (6 + GzCloseM.GZCLOSE_TICKS_S)).
            eapply mf_trans; [exact MF2| unfold d4; eapply S_A15_lib.hstore_mf0S; exact MF2| gzt; clear; lia| clear; lia]. }
          assert (BLK4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d4).
          { unfold d4. apply BlkWantS.dblk_set; [exact BLK2|].
            unfold e4. cbn. intros z0 ds0 E0. injection E0 as _ <-.
            pose proof (ZdRdiSymLoU.blk_reset14 ds (mkZCall [] 0 z) DBK) as BR. rewrite ER in BR. exact BR. }
          assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := n4 |}).
          { unfold d4. rewrite d_h_sd_h8P. apply nthN_set_nthN_same8P. rewrite HL2. clear - SLT; lia. }
           
          apply t8_hsjoinZ. apply evt_done. cbn beta iota.
          lazymatch goal with |- implM _ ?P _ _ _ =>
            change P with (HT8.hdr_tail8 raw_malloc ps_so set_so_ps slot hnv ds' (zr_strm zr) n4 1 d4) end.
          eapply (s8_G F d d4 m m4 st2 c4 sv l0 l2 slot hnv ds' (zr_strm zr) n4 1 (nthN slot (pws c2) 0) FR2 fc3);
            [exact AOK| exact ROOM| exact MC4| exact DI4| exact MF04| exact BLK4| exact SLT| exact NTH4| rewrite PWS4; reflexivity
            | exact PVP| exact HNR| right; reflexivity| left; apply land_m257_used8P| exact LSV| exact SV4| exact LC04| exact N4
            | exact LC24| exact PR04| exact FRM3].
    -  
      rewrite WRES in *.
      apply PA_fr_lib.implM_prefix'.
      eapply (t8_s1 _ (ac_sp F - 336) 0 (bv_unsigned w') m2 FR2 fc2);
        [clear; lia| apply bv_unsigned_in_range| rewrite Z_to_bv_bv_unsigned; exact N2| | intros ? ? X; exfalso; clear - X; lia| intros ? X; exfalso; clear - X; lia].
      intros _. apply evt_done. cbn beta iota zeta.
      apply implMD_ret. apply evt_done.
      destruct (S_A15_lib.locals_closeS m2 (ac_sp F - 336) l0 w' l2 LC02 N2 LC22) as (loc2 & LOC2).
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM2|]. split; [unfold DSL_SKIP; clear; lia|]. split; [exists c2; exact MC2|].
      split; [exact SV2|].
      split; [exact LOC2|].
      split.
      { eapply P_fr_lib.presS_mono; [exact (S_A15_lib.W15S_arm F)| exact PR02]. }
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; clear; lia].
  Qed.

  

  Theorem S_A08_proof : S_A08.S_A08_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp gz_defrep gz_infrep gz_rhinv
    gz_whinv srep_def trep tfp LR_FRAME LR_VM LR_KINDS LR_HP_SOME LR_HP_NZ LR_FA_READY LR_DEF_HN_CLEAR LR_WORDS_APART LR_SLOT_DEF
    LR_ZSTRM LR_BLKS LR_ZTINV LR_ARENA LR_SLOT_DEFHDR TREP_FP SLOTW ZD2 Z8S BK8S BKK8S KILL HPUT TW RME WD DRESET minvc_reframe_hS
    NOTE FLAG U32 TAKE ZALLOC CSTR DSH.
    unfold S_A08.S_A08_stmt, arm_stmtSxB.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
      AOK MI DI AR NB LSV SVC LOC Egp Etp FC FS GR XK BPRE.
    pose proof BPRE as [S1 [BP KP]].
    eapply implM_mono.
    - eapply (BudLift.implM_tall_and psegsS _ _ _
                (fun p : (Z * DS) * PState => dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                                                 /\ dblk (snd (fst p)))).
      + exact (hdr8_core F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
                 AOK MI DI AR LSV SVC LOC Egp Etp FC KP XK).
      + eapply BlkLift.tall_and2.
        * apply (BK8S d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact I| exact BP].
        * apply (BKK8S d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact I| exact BP| exact KP].
    - intros [rcv d'] s' ms' [PO [BD KD]]. split; [exact PO|]. cbn [fst snd] in BD, KD |- *.
      assert (AF : arm_frame d d').
      { unfold arm_postS in PO. repeat match type of PO with ex _ => destruct PO as [? PO] end.
        destruct PO as (_ & _ & _ & _ & _ & _ & _ & AFX). exact AFX. }
      pose proof (af_steps _ _ AF) as ES.
      unfold bud_post. split; [| exact KD]. eapply dbud_mono; [exact BD|]. rewrite ES. unfold BUD_W, BUD_F. lia.
  Qed.
End Arm8S.
