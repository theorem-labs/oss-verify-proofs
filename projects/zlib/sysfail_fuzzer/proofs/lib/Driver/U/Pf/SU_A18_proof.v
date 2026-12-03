(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_hnO PA_model PA_minv PA_zsite USpPres U_u8 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU U_u16_SU U_u16_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require want_inf_site_stmtOSU zalloc_siteA_r2 note_siteGSU HdNewTU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A18_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A18.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmBudKSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A18_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2 LibRepPin_r2 HdNew_r2 infhdr_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition fr18U (lo1 : list byte) (hw : word) (hi1 : list byte) (sv : list word) : list cell :=
  CB 128 lo1 :: C8 hw :: CB 112 hi1 :: map C8 sv.

Lemma fr18U_size : forall lo1 hw hi1 (sv : list word), length sv = 13%nat -> Z.of_nat (cells_size (fr18U lo1 hw hi1 sv)) = SU_DS_FRAME.
Proof. intros lo1 hw hi1 sv L. unfold fr18U, SU_DS_FRAME. cbn [cells_size csize]. rewrite cs_mapC8_18U, L. reflexivity. Qed.

Lemma fr18U_split : forall (m : mem) A lo1 hw hi1 (sv : list word), rw_cells psegsUS m A (fr18U lo1 hw hi1 sv) ->
  rw_cells psegsUS m A [CB 128 lo1] /\ rw_cells psegsUS m (A + 128) [C8 hw] /\ rw_cells psegsUS m (A + 136) [CB 112 hi1]
  /\ rw_cells psegsUS m (A + SU_DS_SAVES_OFF) (map C8 sv).
Proof.
  intros m A lo1 hw hi1 sv H. unfold fr18U, SU_DS_SAVES_OFF in *.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) H) as [H0 R1]. cbn [cells_size csize Nat.add] in R1.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R1) as [H1 R2]. cbn [cells_size csize Nat.add] in R2.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) R2) as [H2 R3]. cbn [cells_size csize Nat.add] in R3.
  split; [exact H0|]. split; [exact H1|].
  split; [eapply rw_cells_addr18U; [| exact H2]; lia| eapply rw_cells_addr18U; [| exact R3]; lia].
Qed.

Lemma fr18U_join : forall (m : mem) A lo1 hw hi1 (sv : list word),
  rw_cells psegsUS m A [CB 128 lo1] -> rw_cells psegsUS m (A + 128) [C8 hw] -> rw_cells psegsUS m (A + 136) [CB 112 hi1] ->
  rw_cells psegsUS m (A + SU_DS_SAVES_OFF) (map C8 sv) -> rw_cells psegsUS m A (fr18U lo1 hw hi1 sv).
Proof.
  intros m A lo1 hw hi1 sv H0 H1 H2 H3. unfold fr18U, SU_DS_SAVES_OFF in *.
  change (CB 128 lo1 :: C8 hw :: CB 112 hi1 :: map C8 sv) with ([CB 128 lo1] ++ [C8 hw] ++ [CB 112 hi1] ++ map C8 sv).
  apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact H0|]. cbn [cells_size csize Nat.add].
  apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [eapply rw_cells_addr18U; [| exact H1]; lia|]. cbn [cells_size csize Nat.add].
  apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [eapply rw_cells_addr18U; [| exact H2]; lia|]. cbn [cells_size csize Nat.add].
  eapply rw_cells_addr18U; [| exact H3]; lia.
Qed.

 
Lemma fr18U_keep : forall (m m' : mem) A lo1 hw hi1 (sv : list word) W,
  rw_cells psegsUS m A (fr18U lo1 hw hi1 sv) -> length sv = 13%nat -> munch W m m' -> wmono psegsUS m m' ->
  disjoint_from W A SU_DS_FRAME -> rw_cells psegsUS m' A (fr18U lo1 hw hi1 sv).
Proof.
  intros m m' A lo1 hw hi1 sv W H L MU WM D. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
  rewrite fr18U_size by exact L. exact D.
Qed.

 
Lemma munch_six18U : forall (m m' : mem) s,
  munch [(s + 24, s + 32); (s + 36, s + 40); (s + 40, s + 48); (s + 48, s + 52); (s + 56, s + 64); (s + 64, s + 68)] m m' ->
  munch [(s, s + 80)] m m'.
Proof. intros m m' s MU x Hx. apply MU. cbn [outside] in *. destruct Hx as [Hx _]. repeat split; try exact I; lia. Qed.

Section Arm18SU.
  Context {rc : runConstT}.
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
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
   
  Variable srep_inf  : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep      : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp       : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_ARENA : LR_ARENA_lawSU librep.
   
  Hypothesis LR_SLOT_INFHDR : LR_SLOT_INFHDR_lawSU librep srep_inf trep tfp.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawSU librep.
  Hypothesis TREPFP : HdNewTU.TREP_FP_T trep tfp.
  Hypothesis SLOTW : HdNewTU.SLOTW_T librep.
  Hypothesis IHDRP : HdNewTU.IHDRP_T trep tfp srep_inf librep.
   
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.towrite_stmt.
  Hypothesis MALLOC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocE.rmalloc_stmt_e.
   
  Hypothesis KILL : kill_stmtSU.KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT : hput_siteSU.hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
   
  Hypothesis Z18S : zstepS 18%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_header raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK18S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 18%N.
  Hypothesis BKK18S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 18%N.
   
  Hypothesis WI : want_inf_site_stmtOSU.want_inf_site_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis ZAL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2.zalloc_siteA_r2_stmt librep hp.
  Hypothesis IHS : infhdr_siteOSU_stmt librep hp srep_inf trep tfp.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.

   
  Lemma SU_A18_of_core :
    ArmBudKSU.arm_stmtSUxK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 18%N ->
    SU_A18.SU_A18_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK18S BKK18S.
    intros CORE. unfold SU_A18.SU_A18_stmt.
    exact (ArmBudKSU.arm_stmtSUxB_ofK0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 18%N
             CORE BK18S BKK18S).
  Qed.

   
  Lemma exit18U : forall F (d d' : DS) (m m' : mem) (sv : list word) (gp tp : word) (st' : PState) (rcv : Z)
      (lo1 hi1 : list byte) (hw : word)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
    frm0 fc' -> 0 <= rcv <= 2 -> MemInvSU librep hp F d' st' m' ->
    rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) (fr18U lo1 hw hi1 sv) ->
    presSU F (winArmSU F) m m' -> arm_frame d d' ->
    arm_postSU librep hp F 18%N d m sv gp tp (rcv, d') st'
      (MS (mkR ra (wz (ac_sp F - SU_DS_FRAME)) gp tp t0 t1 t2 s0 (wz rcv) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6) FR' (wz SU_DEPI) fc' None m' (seg_rom psegsUS)).
  Proof using.
    intros until fc'. intros FC RR MS FRM PR AF.
    destruct (fr18U_split _ _ _ _ _ _ FRM) as (L0 & HN & L2 & SV).
    destruct (SU_A15_lib.locals_closeSU m' (ac_sp F - SU_DS_FRAME) lo1 hw hi1 L0 HN
                ltac:(eapply rw_cells_addr18U; [| exact L2]; lia)) as (loc' & LOC).
    unfold arm_postSU. cbv beta iota.
    exists ra, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR', fc', m', loc'.
    split; [reflexivity|]. split; [exact FC|]. split; [exact RR|]. split; [exact MS|].
    split; [exact SV|]. split; [exact LOC|]. split; [exact PR| exact AF].
  Qed.

   
  Lemma lr_stack18U : forall F st (m m' : mem) (d : DS) ps (LA LBL : list block) W hi,
    suactx_ok F -> librep m d ps LA LBL -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> arena_blocks_of d LA ->
    munch W m m' -> PA_fr_lib.wbelow W (ac_lo F) hi -> librep m' d ps LA LBL.
  Proof using LR_FRAME.
    intros F st m m' d ps LA LBL W hi AOK LR HP ABO MU WB.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (PW : 0 <= PLIB_W_LO /\ PLIB_W_HI <= AddrUS.img_hi /\ AddrUS.img_hi <= ATOP)
      by (clear - AL; unfold PLIB_W_LO, PLIB_W_HI; cbn in *; lia).
    apply (LR_FRAME m m' d ps LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
    assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
    { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
      - destruct Ha as (b & Hb & Hr).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb))
          as (R1 & _ & _ & R4 & _). lia.
      - destruct Ha as (b & Hb & Hr). apply PA_fr_lib.In_lib_arena in Hb.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
          as (R1 & _ & _ & R4 & _). lia. }
    rewrite wa_unsigned by (clear - R PW AL AH; lia). eapply PA_fr_lib.wbelow_outside; [exact WB| clear - R PW AL ALO; lia].
  Qed.

   
   
   
  Lemma zal18U : forall F (d : DS) st (m : mem) c (LA LBL : list block) (n : Z) (frame : list cell)
      (K : bool -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z) (Q : Z * DS -> PState -> machine_state -> Prop)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F ->
    MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) frame -> Z.of_nat (cells_size frame) = SU_DS_FRAME ->
    0 <= n <= 65536 -> frm0 fc ->
    (forall st' (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       MemInvSUcNL hp F d st' m' c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m' d (pws c) LA LBL ->
       rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) frame -> presSU F (winVSU F) m m' ->
       USpPres.rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - SU_DS_FRAME) (vwin_al (ac_sp F + SU_V_OFF)) m m' ->
       implM psegsUS (K false d) st' Q
         (MS (mkR x1 (wz (ac_sp F - SU_DS_FRAME)) x3 (wz RATP) t0 t1 t2 x8 x9 (wz 0) a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    (forall st' (m' : mem) (p : bptr) (A : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       rblock_range A (16 + n) -> d_live d + (16 + n) <= 4194304 ->
       MemInvSUcNL hp F (zgrant d p (16 + n)) st' m' (zalloc_siteA_r2.zgrow_c c A (16 + n)) ((p, A, 16 + n) :: LA) LBL
         (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
       librep m' (zgrant d p (16 + n)) (pws c) ((p, A, 16 + n) :: LA) LBL -> librep m' d (pws c) LA LBL ->
       rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) frame -> presSU F (winVSU F) m m' ->
       USpPres.rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - SU_DS_FRAME) (vwin_al (ac_sp F + SU_V_OFF)) m m' ->
       rw_cells psegsUS m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
       implM psegsUS (K true (zgrant d p (16 + n))) st' Q
         (MS (mkR x1 (wz (ac_sp F - SU_DS_FRAME)) x3 (wz RATP) t0 t1 t2 x8 x9 (wz (A + 16)) a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (bindD (DslPrimD.dsl_zalloc raw_malloc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz (Z.to_N n)) K d) st Q
      (MS (mkR x1 (wz (ac_sp F - SU_DS_FRAME)) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) (wz n) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz U_DSL_ZALLOC) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM LR_ARENA MALLOC TW ZAL.
    intros until x31. intros AOK NL LR FRM FSZ NR FC KF KT.
    destruct NL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX
                    & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_SU, SU_DS_FRAME in *. pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    destruct (stk_split psegsUS m (ac_lo F) (ac_sp F - 352) (ac_sp F) ST ltac:(lia)) as [STL _].
    assert (DEP : ZALLOC_STACK <= 65536) by (unfold ZALLOC_STACK, RMALLOC_STACK; vm_compute; discriminate).
    assert (SPM : (ac_sp F - 352) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    eapply implMD_bind.
    { eapply (ZAL LR_FRAME LR_VM LR_ARENA MALLOC TW F d st m c LA LBL (ac_sp F - 352) n FR fc);
        first [ exact AOK | exact V | exact REL | exact WF | exact CH | exact SCR | exact HP | exact C6B | exact LR | exact AEF
              | exact SO | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP | exact UR | exact SYS
              | exact SB | exact MEMI | exact AUX | exact STL | exact FC | exact SPM | exact NR | (clear - ALS DEP; lia)
              | (unfold SU_DS_FRAME; lia) ]. }
    cbv beta. intros ok d' st' ms' PO.
    unfold zalloc_siteA_r2.zallocA_post in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & ZC & C6B' & CASE).
    destruct ZC as (MI' & ST' & ERR' & AUX' & SOE & AEF' & SO' & PAY' & CFG' & UP' & UR' & SYS' & SB' & FRK & PRV & RP).
    assert (FRM' : rw_cells psegsUS m' (ac_sp F - 352) frame) by (apply FRK; [exact FRM| lia| rewrite FSZ; unfold SU_V_OFF; lia]).
    assert (STU : stk psegsUS m' (ac_sp F - 352) (ac_sp F)).
    { pose proof (stk_of_rw_cells psegsUS m' _ _ FRM') as X. rewrite FSZ in X. replace (ac_sp F - 352 + 352) with (ac_sp F) in X by lia.
      exact X. }
    assert (ST2 : stk psegsUS m' (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact ST'| exact STU| lia]).
    destruct ok.
    - destruct CASE as (p & A & -> & -> & RBR & LIVE & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & ZB2).
      eapply KT; [exact RBR| exact LIVE| | | exact LR2| exact FRM'| exact PRV| exact RP| exact ZB2].
      + first [ exact (conj V2 (conj REL2 (conj WF2 (conj CH2 (conj SCR2 (conj HP2 (conj C6B' (conj AEF' (conj SO' (conj PAY' (conj CFG'
              (conj IB1 (conj IB2 (conj IB3 (conj ERR' (conj UP' (conj UR' (conj SYS' (conj SB' (conj MI' (conj ST2 (conj AUX' G23))))))))))))))))))))))
              | refine (conj V2 (conj REL2 (conj WF2 (conj CH2 (conj SCR2 (conj HP2 (conj C6B' (conj AEF' (conj SO' (conj PAY' (conj CFG'
              (conj IB1 (conj IB2 (conj IB3 (conj ERR' (conj UP' (conj UR' (conj SYS' (conj SB' (conj MI' (conj ST2 (conj AUX' (conj G23 _)))))))))))))))))))))));
                destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK]; unfold SU_SC_ASTR in CK |- *;
                eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells _ _ _ m m');
                [ exact RP
                | exact CK
                | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range; right; left; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
                  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX,
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD,
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP; lia
                | intros a Ha; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity);
                  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al; try (unfold SU_V_OFF); lia ] ].
      + exact (LR_ARENA m' (zgrant d p (16 + n)) (pws c) LA LBL d p A (16 + n) eq_refl eq_refl eq_refl eq_refl LR2).
    - destruct CASE as (-> & -> & V2 & CH2 & SCR2 & HP2 & LR2).
      eapply KF; [| exact LR2| exact FRM'| exact PRV| exact RP].
      first [ exact (conj V2 (conj REL (conj WF (conj CH2 (conj SCR2 (conj HP2 (conj C6B' (conj AEF' (conj SO' (conj PAY' (conj CFG'
            (conj IB1 (conj IB2 (conj IB3 (conj ERR' (conj UP' (conj UR' (conj SYS' (conj SB' (conj MI' (conj ST2 (conj AUX' G23))))))))))))))))))))))
            | refine (conj V2 (conj REL (conj WF (conj CH2 (conj SCR2 (conj HP2 (conj C6B' (conj AEF' (conj SO' (conj PAY' (conj CFG'
            (conj IB1 (conj IB2 (conj IB3 (conj ERR' (conj UP' (conj UR' (conj SYS' (conj SB' (conj MI' (conj ST2 (conj AUX' (conj G23 _)))))))))))))))))))))));
              destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK]; unfold SU_SC_ASTR in CK |- *;
              eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells _ _ _ m m');
              [ exact RP
              | exact CK
              | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range; right; left; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP; lia
              | intros a Ha; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity);
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al; try (unfold SU_V_OFF); lia ] ].
  Qed.

   
   
   
  Lemma bstep18U : forall F (d : DS) st (m : mem) c (LA LBL : list block) (cap : Z) (Q' : machine_state -> Prop)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    0 <= cap <= 65536 ->
    (forall (m1 : mem) (y1 y11 y12 y13 y14 y15 : word),
       0 <= fst (A26D.u16D d) < 65536 ->
       MemInvSUcNL hp F (snd (A26D.u16D d)) st m1 (set_pc c (H_u16.u16_pc c (to_bytes (d_prog d)))) LA LBL
         (Z_to_bv 64 (DslZlibS.zt_errno (d_t (snd (A26D.u16D d))))) ->
       librep m1 (snd (A26D.u16D d)) (pws c) LA LBL ->
       PA_model.dkeep d (snd (A26D.u16D d)) -> PA_model.prstep d (snd (A26D.u16D d)) ->
       munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m m1 ->
       wmono psegsUS m m1 ->
       evt psegsUS Q' (MS (mkR y1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9
                            (Z_to_bv 64 (fst (A26D.u16D d) mod (cap + 1))) y11 y12 y13 y14 y15
                            x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m1 (seg_rom psegsUS))) ->
    evt psegsUS Q' (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9
                         (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 cap) x12 x13 x14 x15
                         x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 U_u16_SU.SU_DSL_BOUNDED) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM.
    intros until x31. intros AOK NL LR CAP K.
    pose proof NL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX
                      & G23).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_SU, SU_DS_FRAME in *. pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    destruct (SU_A15_lib.u8_pre_ofSU hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & F2 & Frest).
    assert (PB : u8ro psegsUS m (mv_prog c) (to_bytes (d_prog d))) by (rewrite F1; unfold u8ro; exact PAY).
    destruct (u16_sim18U hp (ac_pay F) (ac_cfg F) d c REL WF) as (EV & REL1 & WF1 & KP & PS).
    pose proof PRE as (_ & _ & _ & _ & _ & LEpc & _).
    pose proof (H_u16.u16_bounds (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c) LEpc) as [UB _].
    pose proof KP as (KP1 & KP2 & KP3 & KP4 & KP5 & KP6 & KP7 & KP8 & KP9 & _).
    destruct (stk_split psegsUS m (ac_lo F) (ac_sp F - 352) (ac_sp F) ST ltac:(lia)) as [STL STU].
    assert (PLEN : mv_prog c + mv_prog_len c <= ac_lo F).
    { rewrite F1, F2. unfold zlength in *. rewrite ?PA_fr_lib.to_bytes_length. lia. }
    eapply evt_cut.
    { eapply (U_u16_SU_proof.U_dsl_bounded_SU_proof (ac_sp F - 352) (ac_sp F + SU_V_OFF) c (to_bytes (d_prog d)) cap (ac_lo F) m FR fc);
        [exact V| exact PB| exact MEMI| exact PRE| lia| exact STL| lia| lia| exact PLEN]. }
    intros ms1 (y1 & y11 & y12 & y13 & y14 & y15 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1).
    unfold H_bounded.bounded_val. rewrite (cap_clamp18U cap CAP). rewrite <- EV.
    set (W1 := [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - 352 - 32, ac_sp F - 352)]) in *.
    assert (WB1 : PA_fr_lib.wbelow W1 (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold PA_fr_lib.wbelow, W1. repeat constructor; cbn [fst snd]; lia. }
    assert (ST1' : stk psegsUS m1 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact ST1| | lia].
      eapply stk_transport_disjoint; [exact STU| exact MU1| exact WM1|]. unfold W1. cbn [disjoint_from]. split; [lia| split; [lia| exact I]]. }
    apply (K m1 y1 y11 y12 y13 y14 y15); [rewrite EV; unfold H_u16.u16_val; lia| | | exact KP| exact PS| exact MU1| exact WM1].
    - eapply (minvnl_reframe18U hp F d (snd (A26D.u16D d)) st m m1 W1 c); [exact AOK| exact NL| exact MU1| exact WM1| exact WB1| exact MI1| exact ST1'
        | exact V1| exact REL1| exact WF1| reflexivity| reflexivity| exact KP6| exact KP4| exact KP5| exact KP7| exact KP1| exact KP2| exact KP8| exact KP9
        | exact (prstep_steps18U _ _ PS)].
    - apply (LR_VM m1 d (snd (A26D.u16D d)) (pws c) LA LBL); [| exact KP4| exact KP5| exact KP7| exact KP6].
      eapply (lr_stack18U F st m m1 d (pws c) LA LBL W1 (ac_sp F + SU_V_OFF + 648)); [exact AOK| exact LR| exact HP| | exact MU1| exact WB1].
      eapply PA_fr_lib.arena_chain_blocks_of. exact CH.
  Qed.

   
  Lemma presSU_w18U : forall F st (L : list block) (m m' : mem),
    suactx_ok F -> RHEAP st (ac_lb F ++ L) m ->
    munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m m' ->
    wmono psegsUS m m' -> presSU F (winArmSU F) m m'.
  Proof using.
    intros F st L m m' AOK HP MU WM a Ha HC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_SU, SU_DS_FRAME in *. pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    assert (IMGT : AddrUS.img_hi <= ATOP) by (clear - AL; cbn; lia).
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn [outside].
    unfold pclientSU, GLOBALS_TOP, PRELRO_LO, SU_DS_FRAME in HC.
    destruct HC as [[H1 H2]|[HC|[HC _]]].
    - assert (NV : ~ (ac_sp F + SU_V_OFF <= a < ac_sp F + SU_V_OFF + 648)) by (intros X; apply H2; left; exact X).
      split; [lia| split; [lia| exact I]].
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      split; [lia| split; [lia| exact I]].
    - split; [lia| split; [lia| exact I]].
  Qed.

   
  Lemma frame_stack18U : forall F st (m m' : mem) (LA LBL : list block) W hi,
    suactx_ok F -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> munch W m m' -> PA_fr_lib.wbelow W (ac_lo F) hi ->
    forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a).
  Proof using.
    intros F st m m' LA LBL W hi AOK HP MU WB a Ha.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (PW : 0 <= PLIB_W_LO /\ PLIB_W_HI <= AddrUS.img_hi /\ AddrUS.img_hi <= ATOP)
      by (clear - AL; unfold PLIB_W_LO, PLIB_W_HI; cbn in *; lia).
    apply MU.
    assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
    { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
      - destruct Ha as (b & Hb & Hr).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb))
          as (R1 & _ & _ & R4 & _). lia.
      - destruct Ha as (b & Hb & Hr). apply PA_fr_lib.In_lib_arena in Hb.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
          as (R1 & _ & _ & R4 & _). lia. }
    rewrite wa_unsigned by (clear - R PW AL AH; lia). eapply PA_fr_lib.wbelow_outside; [exact WB| clear - R PW AL ALO; lia].
  Qed.

   
  Lemma reads18U : forall F (d : DS) st (m : mem) c (LA LBL : list block)
      (K : N -> N -> N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z) (Q : Z * DS -> PState -> machine_state -> Prop)
      (FR : bvmap 5 word) (fc : bv 32)
      (x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    (forall (m' : mem) (d' : DS) (c' : vmc) (u1 u2 u3 : Z) (y1 y11 y12 y13 y14 y15 : word),
       0 <= u1 < 65536 -> 0 <= u2 < 65536 -> 0 <= u3 < 65536 ->
       MemInvSUcNL hp F d' st m' c' LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d'))) -> librep m' d' (pws c') LA LBL ->
       pws c' = pws c -> mv_arena c' = mv_arena c -> PA_model.dkeep d d' -> PA_model.prstep d d' ->
       munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m m' ->
       wmono psegsUS m m' ->
       implM psegsUS (K (Z.to_N (u1 mod 257)) (Z.to_N (u2 mod 129)) (Z.to_N (u3 mod 129)) d') st Q
         (MS (mkR y1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (u1 mod 257))
                  (Z_to_bv 64 (u3 mod 129)) y11 y12 y13 y14 y15 x16 x17 x18 x19 x20 x21 (Z_to_bv 64 (u2 mod 129)) x23 x24 x25 x26 x27
                  x28 x29 x30 x31) FR (Z_to_bv 64 SU18_RET_B3) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (bindD (DslPrimD.dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz 256)
                    (fun em => bindD (DslPrimD.dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz 128)
                    (fun nm => bindD (DslPrimD.dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz 128) (fun cm => K em nm cm))) d) st Q
      (MS (mkR (Z_to_bv 64 SU18_RET_B1) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 256) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
               x28 x29 x30 x31) FR (Z_to_bv 64 SU18_BOUNDED) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM.
    intros until x31. intros AOK NL LR KC.
    eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz 256) (A26D.boundedD 256));
      [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz 128) (A26D.boundedD 128));
      [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz 128) (A26D.boundedD 128));
      [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    rewrite !bounded_val18U by lia. cbn [fst snd].
    change (256 + 1)%N with 257%N. change (128 + 1)%N with 129%N.
    apply PA_fr_lib.implM_prefix'.
    unfold SU18_BOUNDED. change AddrUS.f_dsl_bounded with U_u16_SU.SU_DSL_BOUNDED.
     
    eapply (bstep18U F d st m c LA LBL 256); [exact AOK| exact NL| exact LR| lia|].
    intros m1 z1 z11 z12 z13 z14 z15 UB1 NL1 LR1 KP1 PS1 MU1 WM1.
    rewrite (ret_pc_even SU18_RET_B1) by (unfold SU18_RET_B1; cbn; lia).
    eapply su18_s3. unfold SU18_BOUNDED. change AddrUS.f_dsl_bounded with U_u16_SU.SU_DSL_BOUNDED.
     
    eapply (bstep18U F _ st m1 _ LA LBL 128); [exact AOK| exact NL1| exact LR1| lia|].
    intros m2 w1 w11 w12 w13 w14 w15 UB2 NL2 LR2 KP2 PS2 MU2 WM2.
    rewrite (ret_pc_even SU18_RET_B2) by (unfold SU18_RET_B2; cbn; lia).
    eapply su18_s4. unfold SU18_BOUNDED. change AddrUS.f_dsl_bounded with U_u16_SU.SU_DSL_BOUNDED.
     
    eapply (bstep18U F _ st m2 _ LA LBL 128); [exact AOK| exact NL2| exact LR2| lia|].
    intros m3 q1 q11 q12 q13 q14 q15 UB3 NL3 LR3 KP3 PS3 MU3 WM3.
    rewrite (ret_pc_even SU18_RET_B3) by (unfold SU18_RET_B3; cbn; lia).
    apply evt_done.
    rewrite !N_mod_to18U by lia.
    eapply KC; [exact UB1| exact UB2| exact UB3| exact NL3| exact LR3| reflexivity| reflexivity| | | |].
    - eapply PA_model.dkeep_trans; [exact KP1| eapply PA_model.dkeep_trans; [exact KP2| exact KP3]].
    - eapply prstep_trans18U; [exact PS1| eapply prstep_trans18U; [exact PS2| exact PS3]].
    - intros x Hx. rewrite (MU3 x Hx), (MU2 x Hx), (MU1 x Hx). reflexivity.
    - intros x Hx. apply WM3, WM2, WM1. exact Hx.
  Qed.

   
   
   
   
  Lemma optE18U : forall F (d : DS) st (m : mem) c (LA LBL : list block) (frame : list cell) (e u : Z)
      (K : bool -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z) (Q : Z * DS -> PState -> machine_state -> Prop)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) frame -> Z.of_nat (cells_size frame) = SU_DS_FRAME ->
    0 <= u < 2^64 -> 0 <= e < 257 -> frm0 fc ->
    (forall (ok : bool) (d' : DS) st' (m' : mem) c' (LA' : list block) (pe : Z)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       MemInvSUcNL hp F d' st' m' c' LA' LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d'))) -> librep m' d' (pws c') LA' LBL ->
       rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) frame -> presSU F (winVSU F) m m' ->
       (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
       (forall A0 cs, rw_cells psegsUS m A0 cs ->
          (exists b, In b LA /\ blk_addr b <= A0 /\ A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b) -> rw_cells psegsUS m' A0 cs) ->
       (ok = false -> d' = d /\ c' = c /\ LA' = LA /\ pe = 0) ->
       (ok = true -> exists (p : bptr) (A : Z), d' = zgrant d p (16 + e) /\ c' = zalloc_siteA_r2.zgrow_c c A (16 + e)
                      /\ LA' = (p, A, 16 + e) :: LA /\ pe = A + 16 /\ rblock_range A (16 + e) /\ d_live d + (16 + e) <= 4194304
                      /\ rw_cells psegsUS m' (A + 16) [CB (Z.to_nat e) (repeat (Z_to_bv 8 0) (Z.to_nat e))] /\ e <> 0) ->
       0 <= pe < 2^64 ->
       implM psegsUS (K ok d') st' Q
         (MS (mkR y1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) x3 (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 e) y10
                  y11 y12 y13 y14 y15 y16 y17 x18 x19 (Z_to_bv 64 pe) x21 x22 (Z_to_bv 64 u) x24 x25 x26 x27
                  y28 y29 y30 y31) FR (Z_to_bv 64 SU18_NJ) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (bindD (if (Z.to_N e =? 0)%N then ret false else DslPrimD.dsl_zalloc raw_malloc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz (Z.to_N e)) K d) st Q
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 e) (Z_to_bv 64 u)
               x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
               x28 x29 x30 x31) FR (Z_to_bv 64 SU18_RET_B3) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM LR_ARENA MALLOC TW ZAL.
    intros until x31. intros AOK NL LR FRM FSZ UR ER FC K'.
    apply PA_fr_lib.implM_prefix'.
    eapply (su18_s5 _ e); [lia| |].
    - intros E0. apply evt_done. subst e. change ((Z.to_N 0 =? 0)%N) with true. cbv iota.
      apply implMD_ret_bind18U.
      eapply (K' false d st m c LA 0 x1 x5 x6 x7 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31);
        [exact NL| exact LR| exact FRM| apply PA_fr_lib.presSU_refl| intros a _; reflexivity| intros A0 cs H _; exact H
        | intros _; repeat split; reflexivity| intros X; discriminate X| lia].
    - intros EN0. apply evt_done.
      replace ((Z.to_N e =? 0)%N) with false by (symmetry; apply N.eqb_neq; lia). cbv iota.
      unfold SU18_ZALLOC. change AddrUS.f_dsl_zalloc with U_DSL_ZALLOC.
      eapply (zal18U F d st m c LA LBL e frame K Q FR fc); [exact AOK| exact NL| exact LR| exact FRM| exact FSZ| lia| exact FC| |].
      + intros st' m' k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 NL' LR' FRM' PRV RP.
        pose proof (rpres_facts18U F st m m' LA LBL (ac_sp F - SU_DS_FRAME) AOK (nl_heap18U hp _ _ _ _ _ _ _ _ NL) ltac:(lia)
                      ltac:(pose proof AOK as (_ & _ & ALS & _); unfold ARM_STACK_SU in ALS; lia) RP) as [FRL BKT].
        apply PA_fr_lib.implM_prefix'.
        rewrite (ret_pc_even SU18_RET_ZE) by (unfold SU18_RET_ZE; cbn; lia).
        eapply su18_s6. apply evt_done.
        eapply (K' false d st' m' c LA 0); [exact NL'| exact LR'| exact FRM'| exact PRV| exact FRL| exact BKT
          | intros _; repeat split; reflexivity| intros X; discriminate X| lia].
      + intros st' m' p A k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 RBR LIVE NL' LR' LRo FRM' PRV RP ZB.
        pose proof (rpres_facts18U F st m m' LA LBL (ac_sp F - SU_DS_FRAME) AOK (nl_heap18U hp _ _ _ _ _ _ _ _ NL) ltac:(lia)
                      ltac:(pose proof AOK as (_ & _ & ALS & _); unfold ARM_STACK_SU in ALS; lia) RP) as [FRL BKT].
        pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5). pose proof ATOP_hi as AH.
        apply PA_fr_lib.implM_prefix'.
        rewrite (ret_pc_even SU18_RET_ZE) by (unfold SU18_RET_ZE; cbn; lia).
        eapply su18_s6. apply evt_done.
        eapply (K' true (zgrant d p (16 + e)) st' m' (zalloc_siteA_r2.zgrow_c c A (16 + e)) ((p, A, 16 + e) :: LA) (A + 16));
          [exact NL'| exact LR'| exact FRM'| exact PRV| exact FRL| exact BKT| intros X; discriminate X| | lia].
        intros _. exists p, A. repeat (split; [reflexivity|]). split; [exact RBR|]. split; [exact LIVE|]. split; [exact ZB| exact EN0].
  Qed.

   
  Lemma optN18U : forall F (d : DS) st (m : mem) c (LA LBL : list block) (frame : list cell) (nm : Z)
      (K : bool -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z) (Q : Z * DS -> PState -> machine_state -> Prop)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) frame -> Z.of_nat (cells_size frame) = SU_DS_FRAME ->
    0 <= nm < 129 -> frm0 fc ->
    (forall (ok : bool) (d' : DS) st' (m' : mem) c' (LA' : list block) (pn : Z)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       MemInvSUcNL hp F d' st' m' c' LA' LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d'))) -> librep m' d' (pws c') LA' LBL ->
       rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) frame -> presSU F (winVSU F) m m' ->
       (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
       (forall A0 cs, rw_cells psegsUS m A0 cs ->
          (exists b, In b LA /\ blk_addr b <= A0 /\ A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b) -> rw_cells psegsUS m' A0 cs) ->
       (ok = false -> d' = d /\ c' = c /\ LA' = LA /\ pn = 0) ->
       (ok = true -> exists (p : bptr) (A : Z), d' = zgrant d p (16 + nm) /\ c' = zalloc_siteA_r2.zgrow_c c A (16 + nm)
                      /\ LA' = (p, A, 16 + nm) :: LA /\ pn = A + 16 /\ rblock_range A (16 + nm) /\ d_live d + (16 + nm) <= 4194304
                      /\ rw_cells psegsUS m' (A + 16) [CB (Z.to_nat nm) (repeat (Z_to_bv 8 0) (Z.to_nat nm))] /\ nm <> 0) ->
       0 <= pn < 2^64 ->
       implM psegsUS (K ok d') st' Q
         (MS (mkR y1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) x3 (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9 y10
                  y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 (Z_to_bv 64 pn) (Z_to_bv 64 nm) x23 x24 x25 x26 x27
                  y28 y29 y30 y31) FR (Z_to_bv 64 SU18_CJ) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (bindD (if (Z.to_N nm =? 0)%N then ret false else DslPrimD.dsl_zalloc raw_malloc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz (Z.to_N nm)) K d) st Q
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9 x10
               x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (Z_to_bv 64 nm) x23 x24 x25 x26 x27
               x28 x29 x30 x31) FR (Z_to_bv 64 SU18_NJ) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM LR_ARENA MALLOC TW ZAL.
    intros until x31. intros AOK NL LR FRM FSZ NR FC K'.
    apply PA_fr_lib.implM_prefix'.
    eapply (su18_s7 _ nm); [lia| |].
    - intros E0. apply evt_done. subst nm. change ((Z.to_N 0 =? 0)%N) with true. cbv iota.
      apply implMD_ret_bind18U.
      eapply (K' false d st m c LA 0 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31);
        [exact NL| exact LR| exact FRM| apply PA_fr_lib.presSU_refl| intros a _; reflexivity| intros A0 cs H _; exact H
        | intros _; repeat split; reflexivity| intros X; discriminate X| lia].
    - intros EN0. apply evt_done.
      replace ((Z.to_N nm =? 0)%N) with false by (symmetry; apply N.eqb_neq; lia). cbv iota.
      unfold SU18_ZALLOC. change AddrUS.f_dsl_zalloc with U_DSL_ZALLOC.
      eapply (zal18U F d st m c LA LBL nm frame K Q FR fc); [exact AOK| exact NL| exact LR| exact FRM| exact FSZ| lia| exact FC| |].
      + intros st' m' k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 NL' LR' FRM' PRV RP.
        pose proof (rpres_facts18U F st m m' LA LBL (ac_sp F - SU_DS_FRAME) AOK (nl_heap18U hp _ _ _ _ _ _ _ _ NL) ltac:(lia)
                      ltac:(pose proof AOK as (_ & _ & ALS & _); unfold ARM_STACK_SU in ALS; lia) RP) as [FRL BKT].
        apply PA_fr_lib.implM_prefix'.
        rewrite (ret_pc_even SU18_RET_ZN) by (unfold SU18_RET_ZN; cbn; lia).
        eapply su18_s8. apply evt_done.
        eapply (K' false d st' m' c LA 0); [exact NL'| exact LR'| exact FRM'| exact PRV| exact FRL| exact BKT
          | intros _; repeat split; reflexivity| intros X; discriminate X| lia].
      + intros st' m' p A k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 RBR LIVE NL' LR' LRo FRM' PRV RP ZB.
        pose proof (rpres_facts18U F st m m' LA LBL (ac_sp F - SU_DS_FRAME) AOK (nl_heap18U hp _ _ _ _ _ _ _ _ NL) ltac:(lia)
                      ltac:(pose proof AOK as (_ & _ & ALS & _); unfold ARM_STACK_SU in ALS; lia) RP) as [FRL BKT].
        pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5). pose proof ATOP_hi as AH.
        apply PA_fr_lib.implM_prefix'.
        rewrite (ret_pc_even SU18_RET_ZN) by (unfold SU18_RET_ZN; cbn; lia).
        eapply su18_s8. apply evt_done.
        eapply (K' true (zgrant d p (16 + nm)) st' m' (zalloc_siteA_r2.zgrow_c c A (16 + nm)) ((p, A, 16 + nm) :: LA) (A + 16));
          [exact NL'| exact LR'| exact FRM'| exact PRV| exact FRL| exact BKT| intros X; discriminate X| | lia].
        intros _. exists p, A. repeat (split; [reflexivity|]). split; [exact RBR|]. split; [exact LIVE|]. split; [exact ZB| exact EN0].
  Qed.

   
  Lemma optC18U : forall F (d : DS) st (m : mem) c (LA LBL : list block) (frame : list cell) (cm : Z)
      (K : bool -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z) (Q : Z * DS -> PState -> machine_state -> Prop)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) frame -> Z.of_nat (cells_size frame) = SU_DS_FRAME ->
    0 <= cm < 129 -> frm0 fc ->
    (forall (ok : bool) (d' : DS) st' (m' : mem) c' (LA' : list block) (pc : Z)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       MemInvSUcNL hp F d' st' m' c' LA' LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d'))) -> librep m' d' (pws c') LA' LBL ->
       rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) frame -> presSU F (winVSU F) m m' ->
       (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
       (forall A0 cs, rw_cells psegsUS m A0 cs ->
          (exists b, In b LA /\ blk_addr b <= A0 /\ A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b) -> rw_cells psegsUS m' A0 cs) ->
       (ok = false -> d' = d /\ c' = c /\ LA' = LA /\ pc = 0) ->
       (ok = true -> exists (p : bptr) (A : Z), d' = zgrant d p (16 + cm) /\ c' = zalloc_siteA_r2.zgrow_c c A (16 + cm)
                      /\ LA' = (p, A, 16 + cm) :: LA /\ pc = A + 16 /\ rblock_range A (16 + cm) /\ d_live d + (16 + cm) <= 4194304
                      /\ rw_cells psegsUS m' (A + 16) [CB (Z.to_nat cm) (repeat (Z_to_bv 8 0) (Z.to_nat cm))] /\ cm <> 0) ->
       0 <= pc < 2^64 ->
       implM psegsUS (K ok d') st' Q
         (MS (mkR y1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) x3 (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9 y10
                  y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 (Z_to_bv 64 cm) (Z_to_bv 64 pc) x25 x26 x27
                  y28 y29 y30 y31) FR (Z_to_bv 64 SU18_HJ) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (bindD (if (Z.to_N cm =? 0)%N then ret false else DslPrimD.dsl_zalloc raw_malloc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz (Z.to_N cm)) K d) st Q
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9 x10
               x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 cm) x24 x25 x26 x27
               x28 x29 x30 x31) FR (Z_to_bv 64 SU18_CJ) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM LR_ARENA MALLOC TW ZAL.
    intros until x31. intros AOK NL LR FRM FSZ CR FC K'.
    apply PA_fr_lib.implM_prefix'.
    eapply (su18_s9 _ cm); [lia| |].
    - intros E0. apply evt_done. subst cm. change ((Z.to_N 0 =? 0)%N) with true. cbv iota.
      apply implMD_ret_bind18U.
      eapply (K' false d st m c LA 0 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31);
        [exact NL| exact LR| exact FRM| apply PA_fr_lib.presSU_refl| intros a _; reflexivity| intros A0 cs H _; exact H
        | intros _; repeat split; reflexivity| intros X; discriminate X| lia].
    - intros EN0. apply evt_done.
      replace ((Z.to_N cm =? 0)%N) with false by (symmetry; apply N.eqb_neq; lia). cbv iota.
      unfold SU18_ZALLOC. change AddrUS.f_dsl_zalloc with U_DSL_ZALLOC.
      eapply (zal18U F d st m c LA LBL cm frame K Q FR fc); [exact AOK| exact NL| exact LR| exact FRM| exact FSZ| lia| exact FC| |].
      + intros st' m' k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 NL' LR' FRM' PRV RP.
        pose proof (rpres_facts18U F st m m' LA LBL (ac_sp F - SU_DS_FRAME) AOK (nl_heap18U hp _ _ _ _ _ _ _ _ NL) ltac:(lia)
                      ltac:(pose proof AOK as (_ & _ & ALS & _); unfold ARM_STACK_SU in ALS; lia) RP) as [FRL BKT].
        apply PA_fr_lib.implM_prefix'.
        rewrite (ret_pc_even SU18_RET_ZC) by (unfold SU18_RET_ZC; cbn; lia).
        eapply su18_s10. apply evt_done.
        eapply (K' false d st' m' c LA 0); [exact NL'| exact LR'| exact FRM'| exact PRV| exact FRL| exact BKT
          | intros _; repeat split; reflexivity| intros X; discriminate X| lia].
      + intros st' m' p A k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 RBR LIVE NL' LR' LRo FRM' PRV RP ZB.
        pose proof (rpres_facts18U F st m m' LA LBL (ac_sp F - SU_DS_FRAME) AOK (nl_heap18U hp _ _ _ _ _ _ _ _ NL) ltac:(lia)
                      ltac:(pose proof AOK as (_ & _ & ALS & _); unfold ARM_STACK_SU in ALS; lia) RP) as [FRL BKT].
        pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5). pose proof ATOP_hi as AH.
        apply PA_fr_lib.implM_prefix'.
        rewrite (ret_pc_even SU18_RET_ZC) by (unfold SU18_RET_ZC; cbn; lia).
        eapply su18_s10. apply evt_done.
        eapply (K' true (zgrant d p (16 + cm)) st' m' (zalloc_siteA_r2.zgrow_c c A (16 + cm)) ((p, A, 16 + cm) :: LA) (A + 16));
          [exact NL'| exact LR'| exact FRM'| exact PRV| exact FRL| exact BKT| intros X; discriminate X| | lia].
        intros _. exists p, A. repeat (split; [reflexivity|]). split; [exact RBR|]. split; [exact LIVE|]. split; [exact ZB| exact EN0].
  Qed.

   
   
   
  Lemma note_tail18U : forall F (d : DS) (m : mem) (sv : list word) (lo1 hi1 : list byte) (hnv : Z)
      (P : mem -> DS -> list Z -> list block -> list block -> Prop) (D : DS) (st : PState) (m11 : mem) (c : vmc)
      (hid h pe pn pc emx nmx cmx rcv : Z) (g : gz_header)
      (t0 t1 t2 x9 a1 a2 a3 a4 a5 a6 a7 x19 x26 x27 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> length sv = 13%nat -> arm_room d ->
    LR_FRAME_lawSU P -> LR_VM_lawSU P -> (forall m0 d0 ps LA LBL, P m0 d0 ps LA LBL -> librep m0 d0 ps LA LBL) ->
    infhdr_ihdr_law librep P D hid h pe pn pc g ->
    gzh_extra_max g = emx -> gzh_name_max g = nmx -> gzh_comm_max g = cmx ->
    MemInvSUc P hp F D st m11 c -> mf (1 + GzCloseM.GZCLOSE_TICKS_S) d D ->
    rw_cells psegsUS m11 (ac_sp F - SU_DS_FRAME) (fr18U lo1 (Z_to_bv 64 hnv) hi1 sv) ->
    presSU F (winArmSU F) m m11 ->
    -2^31 <= rcv < 2^31 -> frm0 fc ->
    0 <= emx < 2^32 -> 0 <= nmx < 2^32 -> 0 <= cmx < 2^32 -> 0 <= h < 2^64 -> 0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 ->
    0 <= hnv < 2^64 ->
    implM psegsUS (bindD (znote ps_so set_so_ps (hdr_line18U (WB_OF hnv) emx nmx cmx rcv))
                   (fun _ => if rcv =? Z_OK then bindD DslPrimD.tget (fun t => bindD (DslPrimD.tput (zt_set_ihdr t hid)) (fun _ => ret DSL_OK))
                             else ret DSL_LIBERR) D) st
      (arm_postSU librep hp F 18%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR (Z_to_bv 64 SU18_RET_IGH) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 h) x19 (Z_to_bv 64 pe) (Z_to_bv 64 pn) (Z_to_bv 64 emx) (Z_to_bv 64 nmx) (Z_to_bv 64 pc) (Z_to_bv 64 cmx)
               x26 x27 t3 t4 t5 t6) FR (Z_to_bv 64 SU18_RET_IGH) fc None m11 (seg_rom psegsUS)).
  Proof using NOTE TW.
    intros until fc. intros AOK LSV ROOM LRFP LRVP PL LAW EE EN EC MC MFD FRM PR RCR FC EXR NXR CXR HR PER PNR PCR HNR.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *. pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    assert (IMGT : AddrUS.img_hi <= ATOP) by (clear - AL; cbn; lia).
    assert (SPD16 : (ac_sp F - 352) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (SPD8 : (ac_sp F - 352) mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    pose proof (fr18U_size lo1 (Z_to_bv 64 hnv) hi1 sv LSV) as FSZ. unfold SU_DS_FRAME in FSZ.
    destruct (fr18U_split _ _ _ _ _ _ FRM) as (L0 & HN & L2 & SV).
    assert (PCD : d_pc D <= d_fe D) by exact (PA_model.mf_pcfe _ _ _ MFD).
    assert (OBD : d_out_bytes D + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MFD) as OBm. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. gzt. clear - OBm RM3. lia. }
    assert (ND : (SU_VNOTE_DEPTH <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su18_s12 _ (ac_sp F - 352) hnv rcv m11 FR fc); [lia| lia| exact SPD8| exact HNR| exact HN|].
    apply evt_done.
    rewrite wb_eq18U.
    eapply implMD_bind.
    { eapply (NOTE P hp LRFP LRVP TW F (ac_sp F - 352) D st m11 c ZF_inf_header_wb _
                [PA_i (WB_OF hnv); PA_u emx; PA_u nmx; PA_u cmx; PA_i rcv] SU18_FMT [] (fr18U lo1 (Z_to_bv 64 hnv) hi1 sv)).
      - exact AOK.
      - exact MC.
      - exact FRM.
      - rewrite FSZ; unfold SU_DS_FRAME; lia.
      - exact SPD16.
      - unfold SU_DS_FRAME; lia.
      - lia.
      - cbn [u64s map app]; apply bytes_at_nil; lia.
      - vm_compute; reflexivity.
      - cbn [Pf_iface.args_static app].
        split; [apply SU_A15_lib.arg_i_ofSU; apply wb_range18U|].
        split; [apply SU_A15_lib.arg_u_ofSU; exact EXR|].
        split; [apply SU_A15_lib.arg_u_ofSU; exact NXR|].
        split; [apply SU_A15_lib.arg_u_ofSU; exact CXR|].
        split; [apply SU_A15_lib.arg_i_ofSU; exact RCR| exact I].
      - apply zline_inf_header18U; [apply wb_range18U| exact EXR| exact NXR| exact CXR| exact RCR].
      - vm_compute; reflexivity.
      - apply hdr_line18U_len.
      - apply hdr_line18U_bytes.
      - unfold zlength; cbn [Datatypes.length]; lia.
      - exact OBD.
      - exact FC. }
    cbv beta. intros [] D1 st1 ms1 PO1.
    destruct PO1 as (o0 & o1 & o2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & o3 & o4 & o5 & o6 & FR1 & fc1 & m12 & -> & FC1 & ED1 & MC1
                     & FRM1 & PR1 & MU1 & WM1).
    cbn [snd] in ED1, MC1. subst D1.
    pose proof (hdr_line18U_len (WB_OF hnv) emx nmx cmx rcv) as LL1.
    pose proof (PA_model.vnote_d_same true (hdr_line18U (WB_OF hnv) emx nmx cmx rcv) D) as (VA & VH & VT & VB & _).
    pose proof (PA_model.vnote_d_mf true _ D (proj2 LL1) PCD) as MFN.
    pose proof (mf_trans _ _ _ _ _ MFD MFN ltac:(gzt; lia) ltac:(lia)) as MF1.
    set (D1 := PA_model.vnote_d true (hdr_line18U (WB_OF hnv) emx nmx cmx rcv) D) in *.
    rewrite (ret_pc_even SU18_RET_NOTE) by (unfold SU18_RET_NOTE; cbn; lia).
    destruct (proj1 (MemInvSUc_NL P hp F D1 st1 m12 _) MC1) as (LA1 & LBL1 & NL1 & LR1).
    pose proof (nl_mem_inv18U hp _ _ _ _ _ _ _ _ NL1) as MEMI1.
    destruct (ihdr_cells18U m12) as (w40 & w48 & w56 & w64 & w72 & w76 & w80 & w84 & IHC).
    assert (PR012 : presSU F (winArmSU F) m m12).
    { eapply PA_fr_lib.presSU_trans; [exact PR| eapply SU_A15_lib.presSU_mono; [| exact PR1]; intros a X; left; exact X]. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su18_s13 _ (Z_to_bv 64 rcv) w40 w48 w56 w64 w72 w76 w80 w84 m12 FR1 fc1); [exact MEMI1| exact IHC| |].
    - intros RN. apply evt_done.
      assert (RNZ : rcv <> 0) by (intros E; apply RN; rewrite E; reflexivity).
      rewrite (proj2 (Z.eqb_neq rcv Z_OK) ltac:(unfold Z_OK; exact RNZ)).
      apply implMD_ret. apply evt_done.
      eapply exit18U; [exact FC1| unfold DSL_LIBERR; lia| | exact FRM1| exact PR012| ].
      + eexists. apply (proj2 (MemInvSUc_NL librep hp F D1 st1 m12 _)). exists LA1, LBL1. split; [exact NL1| exact (PL _ _ _ _ _ LR1)].
      + eapply mf_arm_frame; [exact MF1| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
    - intros m13 y10 R0 IHW MU13 WM13 MI13. apply evt_done.
      assert (RZ : rcv = 0).
      { rewrite Z_to_bv_unsigned in R0. unfold bv_wrap, bv_modulus in R0. change (2 ^ Z.of_N 64) with (2^64) in R0.
        clear - R0 RCR. Z.div_mod_to_equations. lia. }
      subst rcv. change (0 =? Z_OK) with true. cbv iota.
      unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply PA_fr_lib.implMD_modify_bind.
      cbv beta. apply implMD_ret. apply evt_done.
      assert (IHW' : rw_cells psegsUS m13 AddrUS.d_ihdr (infhdr_rec_cells h pe pn pc g)) by (unfold infhdr_rec_cells; rewrite EE, EN, EC; exact IHW).
      pose proof (nl_heap18U hp _ _ _ _ _ _ _ _ NL1) as HP1.
      pose proof (minvnl_recstore18U hp F D1 st1 m12 m13 _ LA1 LBL1 _ hid AOK NL1 MU13 WM13 MI13) as NL13.
      pose proof (LAW st1 m12 m13 D1 _ (ac_lb F) LA1 LBL1 LR1 VH VT VB VA HP1 IHW' MU13 WM13) as LR13.
      assert (FRM13 : rw_cells psegsUS m13 (ac_sp F - 352) (fr18U lo1 (Z_to_bv 64 hnv) hi1 sv)).
      { eapply fr18U_keep; [exact FRM1| exact LSV| exact MU13| exact WM13|]. cbn [disjoint_from]. split; [| exact I].
        pose proof ihdr_apart18U as (RI1 & RI2 & _). unfold SU_DS_FRAME. clear - ALO ALS AL IMGT RI1 RI2. lia. }
      eapply exit18U; [exact FC1| unfold DSL_OK; lia| | exact FRM13| | ].
      + eexists. apply (proj2 (MemInvSUc_NL librep hp F _ st1 m13 _)). exists LA1, LBL1. split; [exact NL13| exact LR13].
      + eapply PA_fr_lib.presSU_trans; [exact PR012| eapply (presSU_rec18U F st1 (LA1 ++ LBL1)); [exact AOK| exact HP1| exact MU13| exact WM13]].
      + eapply mf_arm_frame; [eapply mf_trans; [exact MF1| eapply mf_sd_t18U; exact MF1| gzt; lia| lia]| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
  Qed.

   
   
   
  Lemma mf_plus0_18U : forall k (d d1 d2 : DS), mf k d d1 -> mf 0 d1 d2 -> 0 <= k -> mf k d d2.
  Proof using. intros k d d1 d2 M1 M2 K0. replace k with (k + 0) by lia. eapply mf_trans; [exact M1| exact M2| exact K0| lia]. Qed.

  Lemma head_ne18U : forall st (LB LA LBL : list block) (m : mem) x y, RHEAP st (LB ++ (x :: LA) ++ LBL) m -> In y LA -> x <> y.
  Proof using.
    intros st LB LA LBL m x y HP Hy E. subst y.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [app map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
    apply NI. rewrite map_app. apply in_or_app. left. apply in_map. exact Hy.
  Qed.

   
  Lemma lr_blkstore18U : forall F st (m m' : mem) (b : DS) ps (pre LA0 LBL : list block) (hb : block) l h,
    suactx_ok F -> librep m b ps LA0 LBL -> RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m -> arena_blocks_of b LA0 ->
    In hb pre -> blk_size hb = 96 -> blk_addr hb + 16 <= l -> h <= blk_addr hb + 96 ->
    munch [(l, h)] m m' -> librep m' b ps LA0 LBL.
  Proof using LR_FRAME.
    intros F st m m' b ps pre LA0 LBL hb l h AOK LR HP ABO HB HBS L1 H1 MU.
    pose proof ATOP_hi as AH.
    assert (PW : 0 <= AddrUS.img_lo /\ AddrUS.img_lo <= PLIB_W_LO /\ PLIB_W_HI <= AddrUS.img_hi /\ AddrUS.img_hi <= 2^64)
      by (unfold PLIB_W_LO, PLIB_W_HI; cbn; lia).
    assert (HBL : In hb (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact HB).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HBL) as (R1 & R2 & R3 & R4 & R5). rewrite HBS in R3, R4, R5.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (APART : forall b', In b' (LA0 ++ LBL) -> forall a, blk_addr b' <= a < blk_addr b' + blk_size b' -> ~ (l <= a < h)).
    { intros b' Hb' a Ha Hin.
      assert (Hb'L : In b' (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; rewrite <- app_assoc; apply in_or_app; right; exact Hb').
      assert (NI : blk_id hb <> blk_id b').
      { replace (ac_lb F ++ (pre ++ LA0) ++ LBL) with ((ac_lb F ++ pre) ++ (LA0 ++ LBL)) in ND by (rewrite <- !app_assoc; reflexivity).
        exact (PA_minv.nodup_map_split blk_id (ac_lb F ++ pre) (LA0 ++ LBL) hb b' ND ltac:(apply in_or_app; right; exact HB) Hb'). }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HBL Hb'L NI) as DJ. rewrite HBS in DJ.
      clear - DJ Ha Hin L1 H1. lia. }
    apply (LR_FRAME m m' b ps LA0 LBL LR); [| exact ABO]. intros a Ha. apply MU.
    destruct Ha as [Ha|[Ha|Ha]].
    - destruct Ha as (b' & Hb' & Hr).
      assert (Hb'L : In b' (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb').
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb'L) as (S1 & _ & _ & S4 & _).
      rewrite wa_unsigned by (clear - Hr S1 S4 AH; lia). cbn [outside]. split; [| exact I].
      apply (APART b'); [apply in_or_app; right; exact Hb'| exact Hr].
    - destruct Ha as (b' & Hb' & Hr). apply PA_fr_lib.In_lib_arena in Hb'.
      assert (Hb'L : In b' (ac_lb F ++ (pre ++ LA0) ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; exact Hb').
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb'L) as (S1 & _ & _ & S4 & _).
      rewrite wa_unsigned by (clear - Hr S1 S4 AH; lia). cbn [outside]. split; [| exact I].
      apply (APART b'); [apply in_or_app; left; exact Hb'| exact Hr].
    - rewrite wa_unsigned by (clear - Ha PW; lia). cbn [outside]. split; [| exact I]. clear - Ha PW R5 L1 H1. lia.
  Qed.

   
  Lemma blk_keep18U : forall st (LB : list block) (m m' : mem) (hb b : block) l h A0 cs,
    RHEAP st LB m -> In hb LB -> In b LB -> b <> hb -> blk_addr hb <= l -> h <= blk_addr hb + blk_size hb ->
    munch [(l, h)] m m' -> wmono psegsUS m m' -> blk_addr b <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b ->
    rw_cells psegsUS m A0 cs -> rw_cells psegsUS m' A0 cs.
  Proof using.
    intros st LB m m' hb b l h A0 cs HP Hhb Hb NE L1 H1 MU WM B1 B2 H.
    assert (NI : blk_id b <> blk_id hb).
    { intros E. apply NE. exact (PA_minv.nodup_map_inj blk_id _ b hb (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) Hb Hhb E). }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb Hhb NI) as DJ.
    eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I]. clear - DJ B1 B2 L1 H1. lia.
  Qed.
   
  Theorem infhdr_SU : ArmBudKSU.arm_stmtSUxK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 18%N.
  Proof using GZS_LE HPUT IHDRP IHS KILL LR_ARENA LR_BLKS LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_SLOT_INFHDR LR_VM
              LR_ZSTRM LR_ZTINV MALLOC NOTE SLOTW TREPFP TW WI Z18S ZAL.
    unfold ArmBudKSU.arm_stmtSUxK.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM _ GZR XK BLK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (WD : want_inf_site_stmtOSU.WI_DEPTH_SU GZCLOSE_STACK_SU <= 65536).
    { pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G.
      unfold want_inf_site_stmtOSU.WI_DEPTH_SU, want_inf_site_stmtOSU.WI_FRAME_SU, hput_siteSU.HPUT_DEPTH_SU, kill_stmtSU.KILL_STACK_SU.
      lazymatch goal with |- context [Z.max SU_VNOTE_DEPTH ?e] =>
        assert (CV : (Z.max SU_VNOTE_DEPTH e <=? 16384) = true) by (vm_compute; reflexivity) end.
      apply Z.leb_le in CV. lia. }
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 18%N d) with (zstepS 18%N d).
    rewrite Z18S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_header.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps)
      with want_inf_site_stmtOSU.want_inf_mPSU.
    rewrite <- su18_entry_arm. unfold wz in *.
    pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    assert (IMGT : AddrUS.img_hi <= ATOP) by (clear - AL; cbn; lia).
    assert (SPD16 : (ac_sp F - 352) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (SPD8 : (ac_sp F - 352) mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (HN8 : (ac_sp F - 352 + 128) mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZB).
     
    pose proof (rw_cells_split_CB psegsUS m (ac_sp F - 352) [] 248 loc [] [128; 8; 112]%nat LOC eq_refl) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (CB 128 ?a :: CB 8 ?b :: CB 112 ?e :: _) =>
      set (lo1 := a) in LS; set (lh := b) in LS; set (hi1 := e) in LS end.
    pose proof (rw_cells_cb_wordsSU m (ac_sp F - 352) [CB 128 lo1] 1 lh [CB 112 hi1] LS) as LW.
    cbn [zcells zjunks app map firstn skipn] in LW.
    set (w128 := zjunk _) in LW.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 128 lo1] _) LW) as [LC0 LW1]. cbn [cells_size csize Nat.add] in LW1.
    change (Z.of_nat 128) with 128 in LW1.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [C8 (Z_to_bv 64 w128)] _) LW1) as [N0 LC2]. cbn [cells_size csize Nat.add] in LC2.
    change (Z.of_nat 8) with 8 in LC2.
    clear LS LW LW1.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su18_s0 _ (ac_sp F - 352) (Z_to_bv 64 w128) m FR fc); [lia| lia| exact SPD8| exact MEMI| exact N0|].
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
    assert (LC01 : rw_cells psegsUS m1 (ac_sp F - 352) [CB 128 lo1]).
    { eapply rw_cells_transport; [exact LC0| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    assert (LC21 : rw_cells psegsUS m1 (ac_sp F - 352 + 128 + 8) [CB 112 hi1]).
    { eapply rw_cells_transport; [exact LC2| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    assert (SV1 : rw_cells psegsUS m1 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SV| exact MU1| exact WM1| rewrite cs_mapC8_18U, LSV; unfold SU_DS_FRAME, SU_DS_SAVES_OFF; cbn; split; [lia| exact I]]. }
     
    eapply implMD_bind.
    { eapply (WI KILL HPUT LR_HP_NZ LR_FA_READY F (ac_sp F - 352) [] d st m1 c (ac_sp F - 352 + 128)).
      - exact AOK.
      - exact MC1.
      - apply rw_cells_nil18U; lia.
      - unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - unfold SU_DS_FRAME; lia.
      - lia.
      - exact DI.
      - lia.
      - unfold want_inf_site_stmtOSU.ZI_TICKS_SU; lia.
      - lia.
      - right. unfold SU_DS_FRAME, SU_DS_SAVES_OFF. cbn [cells_size Z.of_nat].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [exact HN8|]. eexists; exact N1.
      - exact FRM.
      - exact (LocalePresSU.LOCALE_OK_presSU F _ m m1 PR01 (proj2 (proj2 XK))).
      - unfold GzCloseM.GZCLOSE_TICKS_S; clear - RM2; lia. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (q0 & q1 & q2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FC2 & MC2 & FRN2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even SU18_RET_WI) by (unfold SU18_RET_WI; cbn; lia).
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    assert (KEEP2 : forall A cs, rw_cells psegsUS m1 A cs -> ac_sp F - 352 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
                      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ want_inf_site_stmtOSU.hnWinOSU_i F (ac_sp F - 352 + 128) a) ->
                      rw_cells psegsUS m2 A cs).
    { intros A cs H HA HB HW. eapply PA_hnO.rw_cells_presSU_keepO; [exact H| exact PR2| unfold SU_DS_FRAME; lia| exact HB| exact HW]. }
    assert (LC02 : rw_cells psegsUS m2 (ac_sp F - 352) [CB 128 lo1]).
    { apply KEEP2; [exact LC01| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVSU in X; lia. }
    assert (LC22 : rw_cells psegsUS m2 (ac_sp F - 352 + 136) [CB 112 hi1]).
    { apply KEEP2; [replace (ac_sp F - 352 + 136) with (ac_sp F - 352 + 128 + 8) by lia; exact LC21| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; cbn in Ha; unfold winVSU in X; lia. }
    assert (SV2 : rw_cells psegsUS m2 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)).
    { apply KEEP2; [exact SV1| unfold SU_DS_FRAME, SU_DS_SAVES_OFF; lia| rewrite cs_mapC8_18U, LSV; unfold SU_DS_FRAME, SU_DS_SAVES_OFF; lia|].
      intros a Ha [X|[_ X]]; rewrite cs_mapC8_18U, LSV in Ha; unfold SU_DS_FRAME, SU_DS_SAVES_OFF in Ha; unfold winVSU in X; lia. }
    assert (PR02 : presSU F (winArmSU F) m m2).
    { eapply PA_fr_lib.presSU_trans.
      - eapply SU_A15_lib.presSU_mono; [| exact PR01]. intros a Ha. apply SU_A15_lib.W15SU_arm. right. unfold SU_DS_FRAME. cbv beta in Ha. lia.
      - eapply SU_A15_lib.presSU_mono; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; unfold winDSU, SU_DS_FRAME, SU_DS_SAVES_OFF; lia]. }
    assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia]).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su18_s1 _ pv m2 FR2 fc2); [exact PVR| |].
    -  
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done.
      eapply (exit18U F d d2 m m2 sv _ _ st2 2 lo1 hi1 w'); [exact FC2| lia| exists c2; exact MC2| | exact PR02| exact AF2].
      apply fr18U_join; [exact LC02| exact N2| exact LC22| exact SV2].
    -  
      intros PNZ.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbn beta iota in W'E. unfold wz in W'E. subst w'.
      apply evt_done. cbn beta iota zeta.
      assert (FRA2 : rw_cells psegsUS m2 (ac_sp F - 352) (fr18U lo1 (Z_to_bv 64 hnv) hi1 sv)) by (apply fr18U_join; assumption).
      pose proof (fr18U_size lo1 (Z_to_bv 64 hnv) hi1 sv LSV) as FSZ.
      destruct (proj1 (MemInvSUc_NL librep hp F d2 st2 m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
      assert (PC2 : d_pc d2 <= d_fe d2) by exact (PA_model.mf_pcfe _ _ _ MF2).
      assert (L4 : (4 <= length LA2)%nat).
      { pose proof NL2 as (_ & _ & _ & _ & SCRn & _).
        destruct SCRn as (_ & _ & _ & _ & LA0' & sp1 & sp2 & sp3 & sp4 & sA1 & sA2 & sA3 & sA4 & sj1 & sj2 & sj3 & ELA' & _).
        rewrite ELA', length_app. cbn [length]. lia. }
      assert (ABO2 : arena_blocks_of d2 LA2) by (eapply PA_fr_lib.arena_chain_blocks_of; exact (nl_chain18U hp _ _ _ _ _ _ _ _ NL2)).
      change SIZEOF_gz_header with (Z.to_N 80).
      unfold SU18_ZALLOC. change AddrUS.f_dsl_zalloc with U_DSL_ZALLOC.
      eapply (zal18U F d2 st2 m2 c2 LA2 LBL2 80 (fr18U lo1 (Z_to_bv 64 hnv) hi1 sv));
        [exact AOK| exact NL2| exact LR2| exact FRA2| exact FSZ| lia| exact FC2| |].
      +  
        intros st3 m3 k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 NL3 LR3 FRA3 PRV3 RP3.
        cbv beta. cbn [negb]. apply implMD_ret.
        rewrite (ret_pc_even SU18_RET_ZA1) by (unfold SU18_RET_ZA1; cbn; lia).
        eapply (su18_s2 _ 0 m3 FR2 fc2); [lia| | intros X; exfalso; apply X; reflexivity].
        intros _. apply evt_done.
        eapply exit18U; [exact FC2| unfold DSL_SKIP; lia| | exact FRA3| | exact AF2].
        * exists c2. apply (proj2 (MemInvSUc_NL librep hp F d2 st3 m3 c2)). exists LA2, LBL2. split; [exact NL3| exact LR3].
        * eapply PA_fr_lib.presSU_trans; [exact PR02| eapply SU_A15_lib.presSU_mono; [| exact PRV3]; intros a X; left; exact X].
      +  
        intros st3 m3 pH Ahd k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 RBR3 LIVE3 NL3 LR3 LRo3 FRA3 PRV3 RP3 ZB3.
        cbv beta. cbn [negb].
        pose proof RBR3 as (BH1 & BH2 & BH3 & BH4 & BH5).
        set (hb := (pH, Ahd, 16 + 80)) in *.
        assert (EHB : blk_addr hb = Ahd /\ blk_size hb = 96) by (unfold hb; split; reflexivity).
        pose proof (nl_heap18U hp _ _ _ _ _ _ _ _ NL3) as HP3.
        assert (NH : ~ In hb LA2) by (intros X; exact (head_ne18U _ _ _ _ _ _ _ HP3 X eq_refl)).
        pose proof (pin_arena librep LA2 d2 m3 (zgrant d2 pH (16 + 80)) (pws c2) LA2 LBL2 d2 pH Ahd (16 + 80)
                      eq_refl eq_refl eq_refl eq_refl (pin_open librep m3 d2 (pws c2) LA2 LBL2 LRo3)) as PIN3.
        assert (DI3 : dinv (zgrant d2 pH (16 + 80))) by (apply PA_zsite.zgrant_dinv; [exact DI2| lia| exact LIVE3]).
        assert (MF3 : mf (1 + GzCloseM.GZCLOSE_TICKS_S) d (zgrant d2 pH (16 + 80))).
        { eapply mf_plus0_18U; [exact MF2| apply zgrant_mf18U; exact PC2| gzt; lia]. }
        assert (PC3 : d_pc (zgrant d2 pH (16 + 80)) <= d_fe (zgrant d2 pH (16 + 80))) by exact PC2.
        assert (PR03 : presSU F (winArmSU F) m m3).
        { eapply PA_fr_lib.presSU_trans; [exact PR02| eapply SU_A15_lib.presSU_mono; [| exact PRV3]; intros a X; left; exact X]. }
        apply PA_fr_lib.implM_prefix'.
        rewrite (ret_pc_even SU18_RET_ZA1) by (unfold SU18_RET_ZA1; cbn; lia).
        eapply (su18_s2 _ (Ahd + 16) m3 FR2 fc2); [lia| intros X; exfalso; lia|].
        intros _. apply evt_done.
        eapply (reads18U F (zgrant d2 pH (16 + 80)) st3 m3 (zalloc_siteA_r2.zgrow_c c2 Ahd (16 + 80)) (hb :: LA2) LBL2);
          [exact AOK| exact NL3| exact LR3|].
        intros m6 d6 c6 ua ub uc r1' r11 r12 r13 r14 r15 UA UB UC NL6 LR6 PWS6 AR6 KP6 PS6 MU36 WM36.
        set (W36 := [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)]) in *.
        assert (WB36 : PA_fr_lib.wbelow W36 (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
        { unfold PA_fr_lib.wbelow, W36. repeat constructor; cbn [fst snd]; unfold SU_DS_FRAME; lia. }
        assert (FRA6 : rw_cells psegsUS m6 (ac_sp F - 352) (fr18U lo1 (Z_to_bv 64 hnv) hi1 sv)).
        { eapply fr18U_keep; [exact FRA3| exact LSV| exact MU36| exact WM36|]. unfold W36. cbn [disjoint_from].
          unfold SU_DS_FRAME. split; [lia| split; [lia| exact I]]. }
        assert (HZ6 : rw_cells psegsUS m6 (Ahd + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]).
        { eapply rw_cells_transport; [exact ZB3| exact MU36| exact WM36|].
          change (Z.of_nat (cells_size [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))])) with 80.
          unfold W36. cbn [disjoint_from]. unfold SU_DS_FRAME. split; [lia| split; [lia| exact I]]. }
        pose proof KP6 as (K6P & K6C & K6FE & K6H & K6T & K6A & K6B & _).
        assert (PIN6 : librepPin librep LA2 d2 m6 d6 (pws c6) (hb :: LA2) LBL2).
        { rewrite PWS6. apply (pin_vm librep LA2 d2 m6 (zgrant d2 pH (16 + 80))); [| exact K6H| exact K6T| exact K6B| exact K6A].
          eapply (pin_frame librep LA2 d2 LR_FRAME m3 m6); [exact PIN3| | eapply PA_fr_lib.arena_chain_blocks_of; exact (nl_chain18U hp _ _ _ _ _ _ _ _ NL3)].
          exact (frame_stack18U F st3 m3 m6 (hb :: LA2) LBL2 _ _ AOK HP3 MU36 WB36). }
        assert (DI6 : dinv d6) by exact (PA_model.prstep_dinv _ _ PS6 PC3 DI3).
        assert (MF6 : mf (1 + GzCloseM.GZCLOSE_TICKS_S) d d6) by (eapply mf_plus0_18U; [exact MF3| exact (PA_model.prstep_mf _ _ PS6 PC3)| gzt; lia]).
        assert (PC6 : d_pc d6 <= d_fe d6) by exact (PA_model.mf_pcfe _ _ _ MF6).
        assert (PR06 : presSU F (winArmSU F) m m6).
        { eapply PA_fr_lib.presSU_trans; [exact PR03| exact (presSU_w18U F st3 (hb :: LA2 ++ LBL2) m3 m6 AOK HP3 MU36 WM36)]. }
        cbv beta.
         
        eapply (optE18U F d6 st3 m6 c6 _ LBL2 (fr18U lo1 (Z_to_bv 64 hnv) hi1 sv) (ua mod 257) (uc mod 129));
          [exact AOK| exact NL6| exact LR6| exact FRA6| exact FSZ| pose proof (Z.mod_pos_bound uc 129 ltac:(lia)); lia
          | pose proof (Z.mod_pos_bound ua 257 ltac:(lia)); lia| exact FC2|].
        intros eok d7 st7 m7 c7 LA7 pe e1 e5 e6 e7 e10 e11 e12 e13 e14 e15 e16 e17 e28 e29 e30 e31
               NL7 LR7 FRA7 PRV7 FRL7 BKT7 EF7 ET7 PER7.
        assert (S7 : exists eb : block, librepPin librep LA2 d2 m7 d7 (pws c7) LA7 LBL2 /\ dinv d7 /\ mf (1 + GzCloseM.GZCLOSE_TICKS_S) d d7
                   /\ (forall x, In x (hb :: LA2) -> In x LA7) /\ pws c7 = pws c6 /\ d_h d7 = d_h d6
                   /\ (eok = true -> LA7 = eb :: hb :: LA2 /\ pe = blk_addr eb + 16 /\ blk_size eb = 16 + ua mod 257
                        /\ rw_cells psegsUS m7 pe [CB (Z.to_nat (ua mod 257)) (repeat (Z_to_bv 8 0) (Z.to_nat (ua mod 257)))] /\ ua mod 257 <> 0 /\ 0 < pe)
                   /\ (eok = false -> pe = 0)).
        { pose proof (pin_frame librep LA2 d2 LR_FRAME m6 m7 d6 (pws c6) (hb :: LA2) LBL2 PIN6 FRL7
                        ltac:(eapply PA_fr_lib.arena_chain_blocks_of; exact (nl_chain18U hp _ _ _ _ _ _ _ _ NL6))) as PIN67.
          destruct eok.
          - destruct (ET7 eq_refl) as (p & A & -> & -> & -> & -> & RBR & LIVE & ZB & EN).
            exists (p, A, 16 + ua mod 257).
            split; [exact (pin_arena librep LA2 d2 m7 (zgrant d6 p (16 + ua mod 257)) (pws c6) (hb :: LA2) LBL2 d6 p A (16 + ua mod 257) eq_refl eq_refl eq_refl eq_refl PIN67)|].
            split; [apply PA_zsite.zgrant_dinv; [exact DI6| pose proof (Z.mod_pos_bound ua 257 ltac:(lia)); lia| exact LIVE]|].
            split; [eapply mf_plus0_18U; [exact MF6| apply zgrant_mf18U; exact PC6| gzt; lia]|].
            split; [intros x Hx; right; exact Hx|]. split; [reflexivity|]. split; [reflexivity|].
            split; [intros _; split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [exact ZB| split; [exact EN| destruct RBR as [RB1 _]; lia]]]]]|].
            intros X; discriminate X.
          - destruct (EF7 eq_refl) as (-> & -> & -> & ->). exists hb.
            split; [exact PIN67|]. split; [exact DI6|]. split; [exact MF6|]. split; [intros x Hx; exact Hx|].
            split; [reflexivity|]. split; [reflexivity|]. split; [intros X; discriminate X| intros _; reflexivity]. }
        destruct S7 as (eb & PIN7 & DI7 & MF7 & INC7 & PWS7 & DH7 & EBT & EBF).
        assert (PC7 : d_pc d7 <= d_fe d7) by exact (PA_model.mf_pcfe _ _ _ MF7).
        assert (HZ7 : rw_cells psegsUS m7 (Ahd + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]).
        { apply (BKT7 _ _ HZ6). exists hb. split; [left; reflexivity|]. pose proof EHB.
          change (Z.of_nat (cells_size [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))])) with 80. lia. }
        assert (PR07 : presSU F (winArmSU F) m m7).
        { eapply PA_fr_lib.presSU_trans; [exact PR06| eapply SU_A15_lib.presSU_mono; [| exact PRV7]; intros a X; left; exact X]. }
        cbv beta.
         
        eapply (optN18U F d7 st7 m7 c7 LA7 LBL2 (fr18U lo1 (Z_to_bv 64 hnv) hi1 sv) (ub mod 129));
          [exact AOK| exact NL7| exact LR7| exact FRA7| exact FSZ| pose proof (Z.mod_pos_bound ub 129 ltac:(lia)); lia| exact FC2|].
        intros nok d8 st8 m8 c8 LA8 pn n1 n5 n6 n7 n10 n11 n12 n13 n14 n15 n16 n17 n28 n29 n30 n31
               NL8 LR8 FRA8 PRV8 FRL8 BKT8 NF8 NT8 PNR8.
        assert (S8 : exists nb : block, librepPin librep LA2 d2 m8 d8 (pws c8) LA8 LBL2 /\ dinv d8 /\ mf (1 + GzCloseM.GZCLOSE_TICKS_S) d d8
                   /\ (forall x, In x LA7 -> In x LA8) /\ pws c8 = pws c7 /\ d_h d8 = d_h d7
                   /\ (nok = true -> LA8 = nb :: LA7 /\ pn = blk_addr nb + 16 /\ blk_size nb = 16 + ub mod 129
                        /\ rw_cells psegsUS m8 pn [CB (Z.to_nat (ub mod 129)) (repeat (Z_to_bv 8 0) (Z.to_nat (ub mod 129)))] /\ ub mod 129 <> 0 /\ 0 < pn)
                   /\ (nok = false -> pn = 0)).
        { pose proof (pin_frame librep LA2 d2 LR_FRAME m7 m8 d7 (pws c7) LA7 LBL2 PIN7 FRL8
                        ltac:(eapply PA_fr_lib.arena_chain_blocks_of; exact (nl_chain18U hp _ _ _ _ _ _ _ _ NL7))) as PIN78.
          destruct nok.
          - destruct (NT8 eq_refl) as (p & A & -> & -> & -> & -> & RBR & LIVE & ZB & EN).
            exists (p, A, 16 + ub mod 129).
            split; [exact (pin_arena librep LA2 d2 m8 (zgrant d7 p (16 + ub mod 129)) (pws c7) LA7 LBL2 d7 p A (16 + ub mod 129) eq_refl eq_refl eq_refl eq_refl PIN78)|].
            split; [apply PA_zsite.zgrant_dinv; [exact DI7| pose proof (Z.mod_pos_bound ub 129 ltac:(lia)); lia| exact LIVE]|].
            split; [eapply mf_plus0_18U; [exact MF7| apply zgrant_mf18U; exact PC7| gzt; lia]|].
            split; [intros x Hx; right; exact Hx|]. split; [reflexivity|]. split; [reflexivity|].
            split; [intros _; split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [exact ZB| split; [exact EN| destruct RBR as [RB1 _]; lia]]]]]|].
            intros X; discriminate X.
          - destruct (NF8 eq_refl) as (-> & -> & -> & ->). exists hb.
            split; [exact PIN78|]. split; [exact DI7|]. split; [exact MF7|]. split; [intros x Hx; exact Hx|].
            split; [reflexivity|]. split; [reflexivity|]. split; [intros X; discriminate X| intros _; reflexivity]. }
        destruct S8 as (nb & PIN8 & DI8 & MF8 & INC8 & PWS8 & DH8 & NBT & NBF).
        assert (PC8 : d_pc d8 <= d_fe d8) by exact (PA_model.mf_pcfe _ _ _ MF8).
        assert (HZ8 : rw_cells psegsUS m8 (Ahd + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]).
        { apply (BKT8 _ _ HZ7). exists hb. split; [apply INC7; left; reflexivity|]. pose proof EHB.
          change (Z.of_nat (cells_size [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))])) with 80. lia. }
        assert (EZ8 : eok = true -> rw_cells psegsUS m8 pe [CB (Z.to_nat (ua mod 257)) (repeat (Z_to_bv 8 0) (Z.to_nat (ua mod 257)))]).
        { intros E. destruct (EBT E) as (ELA7 & EPE & EBS & EZ & _). apply (BKT8 _ _ EZ). exists eb.
          split; [rewrite ELA7; left; reflexivity|]. rewrite EPE, EBS.
          cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (pose proof (Z.mod_pos_bound ua 257 ltac:(lia)); lia). lia. }
        assert (PR08 : presSU F (winArmSU F) m m8).
        { eapply PA_fr_lib.presSU_trans; [exact PR07| eapply SU_A15_lib.presSU_mono; [| exact PRV8]; intros a X; left; exact X]. }
        cbv beta.
         
        eapply (optC18U F d8 st8 m8 c8 LA8 LBL2 (fr18U lo1 (Z_to_bv 64 hnv) hi1 sv) (uc mod 129));
          [exact AOK| exact NL8| exact LR8| exact FRA8| exact FSZ| pose proof (Z.mod_pos_bound uc 129 ltac:(lia)); lia| exact FC2|].
        intros cok d9 st9 m9 c9 LA9 pc c1' c5 c6' c7' c10 c11 c12 c13 c14 c15 c16 c17 c28 c29 c30 c31
               NL9 LR9 FRA9 PRV9 FRL9 BKT9 CF9 CT9 PCR9.
        assert (S9 : exists cb : block, librepPin librep LA2 d2 m9 d9 (pws c9) LA9 LBL2 /\ dinv d9 /\ mf (1 + GzCloseM.GZCLOSE_TICKS_S) d d9
                   /\ (forall x, In x LA8 -> In x LA9) /\ pws c9 = pws c8 /\ d_h d9 = d_h d8
                   /\ (cok = true -> LA9 = cb :: LA8 /\ pc = blk_addr cb + 16 /\ blk_size cb = 16 + uc mod 129
                        /\ rw_cells psegsUS m9 pc [CB (Z.to_nat (uc mod 129)) (repeat (Z_to_bv 8 0) (Z.to_nat (uc mod 129)))] /\ uc mod 129 <> 0 /\ 0 < pc)
                   /\ (cok = false -> pc = 0)).
        { pose proof (pin_frame librep LA2 d2 LR_FRAME m8 m9 d8 (pws c8) LA8 LBL2 PIN8 FRL9
                        ltac:(eapply PA_fr_lib.arena_chain_blocks_of; exact (nl_chain18U hp _ _ _ _ _ _ _ _ NL8))) as PIN89.
          destruct cok.
          - destruct (CT9 eq_refl) as (p & A & -> & -> & -> & -> & RBR & LIVE & ZB & EN).
            exists (p, A, 16 + uc mod 129).
            split; [exact (pin_arena librep LA2 d2 m9 (zgrant d8 p (16 + uc mod 129)) (pws c8) LA8 LBL2 d8 p A (16 + uc mod 129) eq_refl eq_refl eq_refl eq_refl PIN89)|].
            split; [apply PA_zsite.zgrant_dinv; [exact DI8| pose proof (Z.mod_pos_bound uc 129 ltac:(lia)); lia| exact LIVE]|].
            split; [eapply mf_plus0_18U; [exact MF8| apply zgrant_mf18U; exact PC8| gzt; lia]|].
            split; [intros x Hx; right; exact Hx|]. split; [reflexivity|]. split; [reflexivity|].
            split; [intros _; split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [exact ZB| split; [exact EN| destruct RBR as [RB1 _]; lia]]]]]|].
            intros X; discriminate X.
          - destruct (CF9 eq_refl) as (-> & -> & -> & ->). exists hb.
            split; [exact PIN89|]. split; [exact DI8|]. split; [exact MF8|]. split; [intros x Hx; exact Hx|].
            split; [reflexivity|]. split; [reflexivity|]. split; [intros X; discriminate X| intros _; reflexivity]. }
        destruct S9 as (cb & PIN9 & DI9 & MF9 & INC9 & PWS9 & DH9 & CBT & CBF).
        assert (HZ9 : rw_cells psegsUS m9 (Ahd + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]).
        { apply (BKT9 _ _ HZ8). exists hb. split; [apply INC8, INC7; left; reflexivity|]. pose proof EHB.
          change (Z.of_nat (cells_size [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))])) with 80. lia. }
        assert (EZ9 : eok = true -> rw_cells psegsUS m9 pe [CB (Z.to_nat (ua mod 257)) (repeat (Z_to_bv 8 0) (Z.to_nat (ua mod 257)))]).
        { intros E. destruct (EBT E) as (ELA7 & EPE & EBS & _ & _). apply (BKT9 _ _ (EZ8 E)). exists eb.
          split; [apply INC8; rewrite ELA7; left; reflexivity|]. rewrite EPE, EBS.
          cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (pose proof (Z.mod_pos_bound ua 257 ltac:(lia)); lia). lia. }
        assert (NZ9 : nok = true -> rw_cells psegsUS m9 pn [CB (Z.to_nat (ub mod 129)) (repeat (Z_to_bv 8 0) (Z.to_nat (ub mod 129)))]).
        { intros E. destruct (NBT E) as (ELA8 & EPN & NBS & NZ & _). apply (BKT9 _ _ NZ). exists nb.
          split; [rewrite ELA8; left; reflexivity|]. rewrite EPN, NBS.
          cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (pose proof (Z.mod_pos_bound ub 129 ltac:(lia)); lia). lia. }
        assert (PR09 : presSU F (winArmSU F) m m9).
        { eapply PA_fr_lib.presSU_trans; [exact PR08| eapply SU_A15_lib.presSU_mono; [| exact PRV9]; intros a X; left; exact X]. }
        cbv beta.
         
        cbv zeta.
        lazymatch goal with |- implM _ (bindD (ZArmsGen.hd_new ?G) _ _) _ _ _ => set (g := G) end.
        apply implMD_hd_new18U. cbv beta.
        apply implMD_ib_put18U. cbv beta.
        destruct (InflateApi2.inflateGetHeader_m ist (zt_next_hid (d_t d9)) g) as [[ist' rcv] h'] eqn:EGH.
        cbv beta iota.
        apply implMD_hd_put18U. cbv beta.
        unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbv beta.
        lazymatch goal with |- implM _ (bindD _ _ ?D0) _ _ _ => replace D0 with (infhdr_d d9 g slot z ist hnv) end.
        2: { unfold infhdr_d, infhdr_call, infhdr_t2. change (infhdr_hid d9 g) with (zt_next_hid (d_t d9)). rewrite EGH.
             clear - EGH. destruct d9. reflexivity. }
        assert (ERC : infhdr_rc d9 g ist = rcv).
        { unfold infhdr_rc, infhdr_call. change (infhdr_hid d9 g) with (zt_next_hid (d_t d9)). rewrite EGH. reflexivity. }
         
        assert (PWSL9 : nthN slot (pws c9) 0 = pv) by (rewrite PWS9, PWS8, PWS7, PWS6; exact PWSL).
        assert (UAB : 0 <= ua mod 257 < 257) by (apply Z.mod_pos_bound; lia).
        assert (UBB : 0 <= ub mod 129 < 129) by (apply Z.mod_pos_bound; lia).
        assert (UCB : 0 <= uc mod 129 < 129) by (apply Z.mod_pos_bound; lia).
        destruct (hz_cells18U m9 (Ahd + 16) HZ9) as (_ & _ & _ & _ & Z24 & _ & Z36 & Z40 & Z48 & Z56 & Z64 & _ & _).
        apply PA_fr_lib.implM_prefix'.
        eapply (su18_s11 _ (Ahd + 16) pe pn pc (ua mod 257) (ub mod 129) (uc mod 129) _ _ _ _ _ _ m9 FR2 fc2);
          [lia| lia| clear - BH2; Z.div_mod_to_equations; lia| exact (nl_mem_inv18U hp _ _ _ _ _ _ _ _ NL9)| exact PER7| exact PNR8| exact PCR9
          | lia| lia| lia| exact Z24| exact Z36| exact Z40| exact Z48| exact Z56| exact Z64|].
        intros m10 MU10 WM10 MI10 HC24 HC36 HC40 HC48 HC56 HC64 y12.
        pose proof (munch_six18U m9 m10 (Ahd + 16) MU10) as MU10'.
         
        destruct PIN9 as (pre & ELA & EAR & EH & ET & EB & LRb). subst LA9.
        pose proof (nl_heap18U hp _ _ _ _ _ _ _ _ NL9) as HP9.
        assert (HB9 : In hb (pre ++ LA2)) by (apply INC9, INC8, INC7; left; reflexivity).
        assert (HBpre : In hb pre) by (apply in_app_or in HB9; destruct HB9 as [X|X]; [exact X| exfalso; exact (NH X)]).
        assert (HBL9 : In hb (ac_lb F ++ (pre ++ LA2) ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; exact HB9).
        pose proof (minvnl_blkstore18U hp F d9 st9 m9 m10 c9 (pre ++ LA2) LBL2 _ hb (Ahd + 16) (Ahd + 16 + 80) AOK NL9 HB9
                      ltac:(rewrite (proj2 EHB); lia) ltac:(rewrite (proj1 EHB); lia) ltac:(rewrite (proj1 EHB), (proj2 EHB); lia) ltac:(lia)
                      MU10' WM10 MI10) as NL10.
        pose proof (lr_blkstore18U F st9 m9 m10 d2 (pws c9) pre LA2 LBL2 hb (Ahd + 16) (Ahd + 16 + 80) AOK LRb HP9 ABO2 HBpre (proj2 EHB)
                      ltac:(rewrite (proj1 EHB); lia) ltac:(rewrite (proj1 EHB); lia) MU10') as LRb10.
        assert (FRA10 : rw_cells psegsUS m10 (ac_sp F - 352) (fr18U lo1 (Z_to_bv 64 hnv) hi1 sv)).
        { eapply fr18U_keep; [exact FRA9| exact LSV| exact MU10'| exact WM10|]. cbn [disjoint_from]. split; [| exact I].
          unfold SU_DS_FRAME. clear - BH4 ALO ALS AL. lia. }
        assert (PRH : presSU F (winArmSU F) m9 m10).
        { eapply (presSU_blk18U F st9 ((pre ++ LA2) ++ LBL2) hb m9 m10 (winArmSU F) (Ahd + 16) 80);
            [exact AOK| exact HP9| apply in_or_app; left; exact HB9| rewrite (proj1 EHB); lia| rewrite (proj1 EHB), (proj2 EHB); lia
            | exact MU10'| exact WM10]. }
         
        assert (EBF10 : eok = true -> In eb pre /\ pe = blk_addr eb + 16 /\ blk_size eb = 16 + ua mod 257
                          /\ rw_cells psegsUS m10 pe [CB (Z.to_nat (ua mod 257)) (repeat (Z_to_bv 8 0) (Z.to_nat (ua mod 257)))]
                          /\ eb <> hb).
        { intros E. destruct (EBT E) as (ELA7 & EPE & EBS & _ & _ & _).
          pose proof (nl_heap18U hp _ _ _ _ _ _ _ _ NL7) as HP7. rewrite ELA7 in HP7.
          assert (NEH : eb <> hb) by exact (head_ne18U _ _ _ _ _ _ _ HP7 (or_introl eq_refl)).
          assert (EB9 : In eb (pre ++ LA2)) by (apply INC9, INC8; rewrite ELA7; left; reflexivity).
          split; [apply in_app_or in EB9; destruct EB9 as [X|X]; [exact X| exfalso; exact (head_ne18U _ _ _ _ _ _ _ HP7 (or_intror X) eq_refl)]|].
          split; [exact EPE|]. split; [exact EBS|]. split; [| exact NEH].
          eapply (blk_keep18U st9 _ m9 m10 hb eb (Ahd + 16) (Ahd + 16 + 80)); [exact HP9| exact HBL9| apply in_or_app; right; apply in_or_app; left; exact EB9
            | exact NEH| rewrite (proj1 EHB); clear; lia| rewrite (proj1 EHB), (proj2 EHB); clear; lia| exact MU10'| exact WM10| rewrite EPE; clear; lia
            | rewrite EPE, EBS; cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by (clear - UAB UBB UCB; lia); clear; lia| exact (EZ9 E)]. }
        assert (NBF10 : nok = true -> In nb pre /\ pn = blk_addr nb + 16 /\ blk_size nb = 16 + ub mod 129
                          /\ rw_cells psegsUS m10 pn [CB (Z.to_nat (ub mod 129)) (repeat (Z_to_bv 8 0) (Z.to_nat (ub mod 129)))]
                          /\ nb <> hb /\ (eok = true -> nb <> eb)).
        { intros E. destruct (NBT E) as (ELA8 & EPN & NBS & _ & _ & _).
          pose proof (nl_heap18U hp _ _ _ _ _ _ _ _ NL8) as HP8. rewrite ELA8 in HP8.
          assert (NEH : nb <> hb) by exact (head_ne18U _ _ _ _ _ _ _ HP8 (INC7 _ (or_introl eq_refl))).
          assert (NB9 : In nb (pre ++ LA2)) by (apply INC9; rewrite ELA8; left; reflexivity).
          split; [apply in_app_or in NB9; destruct NB9 as [X|X]; [exact X| exfalso; exact (head_ne18U _ _ _ _ _ _ _ HP8 (INC7 _ (or_intror X)) eq_refl)]|].
          split; [exact EPN|]. split; [exact NBS|]. split; [| split; [exact NEH|]].
          - eapply (blk_keep18U st9 _ m9 m10 hb nb (Ahd + 16) (Ahd + 16 + 80)); [exact HP9| exact HBL9| apply in_or_app; right; apply in_or_app; left; exact NB9
              | exact NEH| rewrite (proj1 EHB); clear; lia| rewrite (proj1 EHB), (proj2 EHB); clear; lia| exact MU10'| exact WM10| rewrite EPN; clear; lia
              | rewrite EPN, NBS; cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by (clear - UAB UBB UCB; lia); clear; lia| exact (NZ9 E)].
          - intros E'. destruct (EBT E') as (ELA7 & _). apply (head_ne18U _ _ _ _ _ _ _ HP8). rewrite ELA7. left. reflexivity. }
        assert (CBF10 : cok = true -> In cb pre /\ pc = blk_addr cb + 16 /\ blk_size cb = 16 + uc mod 129
                          /\ rw_cells psegsUS m10 pc [CB (Z.to_nat (uc mod 129)) (repeat (Z_to_bv 8 0) (Z.to_nat (uc mod 129)))]
                          /\ cb <> hb /\ (eok = true -> cb <> eb) /\ (nok = true -> cb <> nb)).
        { intros E. destruct (CBT E) as (ELA9 & EPC & CBS & CZ & _ & _).
          assert (HP9' : RHEAP st9 (ac_lb F ++ (cb :: LA8) ++ LBL2) m9) by (rewrite <- ELA9; exact HP9).
          assert (NEH : cb <> hb) by exact (head_ne18U _ _ _ _ _ _ _ HP9' (INC8 _ (INC7 _ (or_introl eq_refl)))).
          assert (CB9 : In cb (pre ++ LA2)) by (rewrite ELA9; left; reflexivity).
          split; [apply in_app_or in CB9; destruct CB9 as [X|X]; [exact X| exfalso; exact (head_ne18U _ _ _ _ _ _ _ HP9' (INC8 _ (INC7 _ (or_intror X))) eq_refl)]|].
          split; [exact EPC|]. split; [exact CBS|]. split; [| split; [exact NEH| split]].
          - eapply (blk_keep18U st9 _ m9 m10 hb cb (Ahd + 16) (Ahd + 16 + 80)); [exact HP9| exact HBL9| apply in_or_app; right; apply in_or_app; left; exact CB9
              | exact NEH| rewrite (proj1 EHB); clear; lia| rewrite (proj1 EHB), (proj2 EHB); clear; lia| exact MU10'| exact WM10| rewrite EPC; clear; lia
              | rewrite EPC, CBS; cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by (clear - UAB UBB UCB; lia); clear; lia| exact CZ].
          - intros E'. destruct (EBT E') as (ELA7 & _). apply (head_ne18U _ _ _ _ _ _ _ HP9'). apply INC8. rewrite ELA7. left. reflexivity.
          - intros E'. destruct (NBT E') as (ELA8 & _). apply (head_ne18U _ _ _ _ _ _ _ HP9'). rewrite ELA8. left. reflexivity. }
         
        assert (EMX : max18 pe (ua mod 257) = (if eok then Z.of_N (Z.to_N (ua mod 257)) else 0)).
        { unfold max18. apply max_eq18U; [intros E; destruct (EBT E) as (_ & _ & _ & _ & _ & X); exact X| exact EBF| lia]. }
        assert (NMX : max18 pn (ub mod 129) = (if nok then Z.of_N (Z.to_N (ub mod 129)) else 0)).
        { unfold max18. apply max_eq18U; [intros E; destruct (NBT E) as (_ & _ & _ & _ & _ & X); exact X| exact NBF| lia]. }
        assert (CMX : max18 pc (uc mod 129) = (if cok then Z.of_N (Z.to_N (uc mod 129)) else 0)).
        { unfold max18. apply max_eq18U; [intros E; destruct (CBT E) as (_ & _ & _ & _ & _ & X); exact X| exact CBF| lia]. }
        set (emx := max18 pe (ua mod 257)) in *. set (nmx := max18 pn (ub mod 129)) in *. set (cmx := max18 pc (uc mod 129)) in *.
        assert (REX : 0 <= emx < 257) by (rewrite EMX; clear - UAB; destruct eok; lia).
        assert (RNX : 0 <= nmx < 129) by (rewrite NMX; clear - UBB; destruct nok; lia).
        assert (RCX : 0 <= cmx < 129) by (rewrite CMX; clear - UCB; destruct cok; lia).
        assert (GE : gzh_extra_max g = emx) by (rewrite EMX; reflexivity).
        assert (GN : gzh_name_max g = nmx) by (rewrite NMX; reflexivity).
        assert (GC : gzh_comm_max g = cmx) by (rewrite CMX; reflexivity).
        rewrite <- EMX, <- NMX, <- CMX.
        assert (HC10 : hdr_cellsO m10 (blk_addr hb + 16) g pe pn pc).
        { rewrite (proj1 EHB).
          refine (hdr_after18U m9 m10 (Ahd + 16) g pe pn pc eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                    ltac:(clear - BH1; lia) ltac:(clear - BH4 AH; lia) HZ9 MU10 WM10 HC24 _ HC40 _ HC56 _).
          - rewrite GE. exact HC36.
          - rewrite GN. exact HC48.
          - rewrite GC. exact HC64. }
         
        rewrite <- PWSL9.
        pose proof NL10 as (V10 & REL10 & WF10 & CH10 & SCR10 & HP10 & C6B10 & AEF10 & SO10 & PAY10 & CFG10 & IB110 & IB210 & IB310 & ERR10
                            & UP10 & UR10 & SYS10 & SB10 & MEMI10 & ST10 & AUX10 & G2310).
        lazymatch type of G2310 with _ /\ _ => destruct G2310 as [G2310 ASTRm10] | _ => idtac end.
        eapply evt_cut.
        { eapply (IHS F (ac_sp F - 352) d9 d2 st9 m10 c9 LA2 pre LBL2 (fr18U lo1 (Z_to_bv 64 hnv) hi1 sv) g hb eb nb cb pe pn pc slot z ist hnv);
            [ exact LR_SLOT_INFHDR | exact LR_BLKS | exact LR_ZTINV | exact LR_HP_SOME | exact LR_HP_NZ | exact LR_ZSTRM | exact LR_ARENA
            | exact TREPFP | exact SLOTW | exact IHDRP | exact AOK
            | exact V10 | exact REL10 | exact WF10 | exact CH10 | exact SCR10 | exact HP10 | exact C6B10
            | exact EAR | exact EH | exact ET | exact EB | exact LRb10 | exact L4
            | exact AEF10 | exact SO10 | exact PAY10 | exact CFG10 | exact IB110 | exact IB210 | exact IB310 | exact ERR10 | exact UP10 | exact UR10
            | exact SYS10 | exact SB10 | exact MEMI10 | exact ST10 | exact AUX10 | first [exact G2310 | exact (conj G2310 ASTRm10)]
            | exact FRA10
            | rewrite FSZ; unfold SU_DS_FRAME; clear; lia
            | exact SPD16
            | unfold SU_DS_FRAME; clear; lia
            | unfold INFHDR_DEPTH_SU; clear - ALS; lia
            | exact DI9 | exact SLT | rewrite EH; exact NTH | exact HBpre | exact (proj2 EHB)
            | exact HC10
            | unfold hdr_fitsO; rewrite GE, GN, GC; unfold g; cbn [gzh_time gzh_extra_len gzh_text gzh_xflags gzh_os gzh_hcrc gzh_done];
              clear - REX RNX RCX; lia
            | reflexivity
            | apply max_ok18U; [clear - UAB; lia| intros E; destruct (EBT E) as (_ & _ & _ & _ & X & _); exact X]
            | apply max_ok18U; [clear - UBB; lia| intros E; destruct (NBT E) as (_ & _ & _ & _ & X & _); exact X]
            | apply max_ok18U; [clear - UCB; lia| intros E; destruct (CBT E) as (_ & _ & _ & _ & X & _); exact X]
            | apply hbuf_ok18U; [clear - UAB; lia| intros E; destruct (EBF10 E) as (X1 & X2 & X3 & X4 & _);
                                 exact (conj X1 (conj X2 (conj X3 X4)))| exact EBF]
            | apply hbuf_ok18U; [clear - UBB; lia| intros E; destruct (NBF10 E) as (X1 & X2 & X3 & X4 & _);
                                 exact (conj X1 (conj X2 (conj X3 X4)))| exact NBF]
            | apply hbuf_ok18U; [clear - UCB; lia| intros E; destruct (CBF10 E) as (X1 & X2 & X3 & X4 & _);
                                 exact (conj X1 (conj X2 (conj X3 X4)))| exact CBF]
            | unfold g; cbn [gzh_extra]; destruct eok; [intros _; exact (proj2 (proj2 (proj2 (proj2 (EBF10 eq_refl)))))| intros X; exfalso; apply X; reflexivity]
            | unfold g; cbn [gzh_extra gzh_name]; destruct nok; [intros _; destruct (NBF10 eq_refl) as (_ & _ & _ & _ & QN1 & QN2); split; [exact QN1|];
                destruct eok; [intros _; exact (QN2 eq_refl)| intros X; exfalso; apply X; reflexivity]| intros X; exfalso; apply X; reflexivity]
            | unfold g; cbn [gzh_extra gzh_name gzh_comment]; destruct cok;
                [intros _; destruct (CBF10 eq_refl) as (_ & _ & _ & _ & QC1 & QC2 & QC3); split; [exact QC1|]; split;
                   [destruct eok; [intros _; exact (QC2 eq_refl)| intros X; exfalso; apply X; reflexivity]
                   |destruct nok; [intros _; exact (QC3 eq_refl)| intros X; exfalso; apply X; reflexivity]]
                | intros X; exfalso; apply X; reflexivity]
            | unfold SU18_RET_IGH; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
            | exact FC2 ]. }
        cbv beta. intros ms11 PO11. unfold infhdr_postOSU in PO11. rewrite ERC in PO11.
        destruct PO11 as (g0 & g1 & g2 & ga1 & ga2 & ga3 & ga4 & ga5 & ga6 & ga7 & g3 & g4 & g5 & g6 & fc11 & m11 & P & -> & FC11 & RCR
                          & LRFP & LRVP & PL & LAW & HID & MC11 & DI11 & FRA11 & PRV11).
        change (infhdr_hid d9 g) with (zt_next_hid (d_t d9)) in LAW.
        apply evt_done.
        rewrite (ret_pc_even SU18_RET_IGH) by (unfold SU18_RET_IGH; cbn; lia).
        assert (MF11 : mf (1 + GzCloseM.GZCLOSE_TICKS_S) d (infhdr_d d9 g slot z ist hnv))
          by (eapply mf_plus0_18U; [exact MF9| exact (mf_infhdr_d18U _ _ _ g slot z ist hnv MF9)| gzt; lia]).
        assert (PR011 : presSU F (winArmSU F) m m11).
        { eapply PA_fr_lib.presSU_trans; [exact PR09|]. eapply PA_fr_lib.presSU_trans; [exact PRH|].
          eapply SU_A15_lib.presSU_mono; [| exact PRV11]. intros a X; left; exact X. }
        eapply (note_tail18U F d m sv lo1 hi1 hnv P (infhdr_d d9 g slot z ist hnv) st9 m11 c9 (zt_next_hid (d_t d9)) (Ahd + 16) pe pn pc
                  emx nmx cmx rcv g);
          [ exact AOK | exact LSV | exact ROOM | exact LRFP | exact LRVP | exact PL | exact LAW | exact GE | exact GN | exact GC
          | exact MC11 | exact MF11 | exact FRA11 | exact PR011 | exact RCR | exact FC11 | lia | lia | lia
          | lia | exact PER7 | exact PNR8 | exact PCR9 | exact HNR ].
  Qed.

  Theorem SU_A18_proof : SU_A18.SU_A18_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK18S BKK18S GZS_LE HPUT IHDRP IHS KILL LR_ARENA LR_BLKS LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_SLOT_INFHDR
              LR_VM LR_ZSTRM LR_ZTINV MALLOC NOTE SLOTW TREPFP TW WI Z18S ZAL.
    exact (SU_A18_of_core infhdr_SU).
  Qed.
End Arm18SU.
