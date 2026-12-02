(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_u16_u64.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A18_W1 S_A18_W2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A18.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_aflag PA_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A18_W3 S_A18_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2 LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require HdNewT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import want_inf_site_stmtOS zalloc_siteAS infhdr_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition fr18 (lo1 : list byte) (hw : word) (hi1 : list byte) (sv : list word) : list cell :=
  CB 112 lo1 :: C8 hw :: CB 112 hi1 :: map C8 sv.
Section Arm18S.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : (word -> option byte) -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : (word -> option byte) -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : (word -> option byte) -> dstate bptr DslZlibS.zt DslZlibS.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Variable srep_inf : (word -> option byte) -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : (word -> option byte) -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_ARENA : LR_ARENA_lawS librep.
   
  Hypothesis LR_SLOT_INFHDR : LR_SLOT_INFHDR_lawS librep srep_inf trep tfp.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawS librep.
  Hypothesis TREPFP : HdNewT.TREP_FP_T trep tfp.
  Hypothesis SLOTW : HdNewT.SLOTW_T librep.
  Hypothesis IHDRP : HdNewT.IHDRP_T trep tfp srep_inf librep.
   
  Hypothesis TW : towrite_stmt.
  Hypothesis MALLOC : rmalloc_stmt_e.
   
  Hypothesis KILL : KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT : hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
   
  Hypothesis Z18S : zstepS 18%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_header raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK18S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 18%N.
  Hypothesis BKK18S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 18%N.
   
  Hypothesis WI : want_inf_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis ZAL : zalloc_siteAS_stmt librep hp.
  Hypothesis IHS : infhdr_siteOS_stmt librep hp srep_inf trep tfp.
  Hypothesis NOTE : note_siteGS_stmt.

   
  Check (arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 18%N : Prop).
  Check (S_A18.S_A18_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp : Prop).

   
  Lemma S_A18_of_core :
    arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 18%N ->
    S_A18.S_A18_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK18S BKK18S.
    intros CORE. unfold S_A18.S_A18_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 18%N
             CORE BK18S BKK18S).
  Qed.

   
   
  Lemma le8_bytes18 : forall l : list byte, length l = 8%nat -> le8 (Z_to_bv 64 (bytes_le_to_Z l)) = l.
  Proof using. intros l L. rewrite le8_Z_to_bv. rewrite <- L at 1. apply Z_to_le_bytes_to_Z. Qed.
  Lemma rw_cells_cb8_c8_18 : forall m A pre (j : list byte) post,
    rw_cells psegsS m A (pre ++ CB 8 j :: post) -> rw_cells psegsS m A (pre ++ C8 (Z_to_bv 64 (bytes_le_to_Z j)) :: post).
  Proof using.
    intros m A pre j post H.
    assert (L : length j = 8%nat).
    { destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [_ [WJ _]]. exact WJ. }
    eapply rw_cells_recast; [exact H| | |].
    - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
      apply cells_wf_app. split; [exact W1|]. cbn. tauto.
    - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite le8_bytes18 by exact L. reflexivity.
    - rewrite !cells_size_app. cbn [cells_size csize]. lia.
  Qed.

  Lemma cs_mapC8_18 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
  Proof using. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

   
  Lemma rw_cells_presS_keep18 : forall F (Wn : Z -> Prop) m m' A cs,
    rw_cells psegsS m A cs -> presS F Wn m m' -> ac_sp F - S_DS_FRAME <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegsS m' A cs.
  Proof using.
    intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
  Qed.

   
  Lemma presS_mono18 : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presS F W m m' -> presS F W' m m'.
  Proof using.
    intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
  Qed.

   
  Lemma presS_store18 : forall F st (L : list block) m m' (W : Z -> Prop) l h,
    RHEAP st (ac_lb F ++ L) m -> sactx_ok F -> ac_sp F - S_DS_FRAME <= l ->
    munch [(l, h)] m m' -> wmono psegsS m m' -> (forall a, l <= a < h -> W a) ->
    presS F W m m'.
  Proof using.
    intros F st L m m' W l h HP AOK SPL MU WM HW a Ha HC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_S in ALS.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
    unfold pclientS, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - exact (H2 (HW a Hin)).
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
    - lia.
  Qed.


   
   
   
  Lemma fr18_size : forall lo1 hw hi1 (sv : list word), length sv = 13%nat -> Z.of_nat (cells_size (fr18 lo1 hw hi1 sv)) = S_DS_FRAME.
  Proof using. intros lo1 hw hi1 sv L. unfold fr18, S_DS_FRAME. cbn [cells_size csize]. rewrite cs_mapC8_18, L. reflexivity. Qed.

  Lemma fr18_hn : forall (m : mem) A lo1 hw hi1 (sv : list word), rw_cells psegsS m A (fr18 lo1 hw hi1 sv) -> rw_cells psegsS m (A + 112) [C8 hw].
  Proof using.
    intros m A lo1 hw hi1 sv H. unfold fr18 in H.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) H) as [_ R]. cbn [cells_size csize Nat.add] in R.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R) as [X _]. exact X.
  Qed.

   
  Lemma exit18 : forall F (d d' : DS) (m m' : mem) (sv : list word) (gp tp : word) (st' : PState) (rcv : Z)
      (lo1 hi1 : list byte) (hw : word)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
    frm0 fc' -> 0 <= rcv <= 2 -> MemInvS librep hp F d' st' m' ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME) (fr18 lo1 hw hi1 sv) ->
    presS F (winArmS F) m m' -> arm_frame d d' ->
    arm_postS librep hp F 18%N d m sv gp tp (rcv, d') st'
      (MS (mkR ra (wz (ac_sp F - S_DS_FRAME)) gp tp t0 t1 t2 s0 (wz rcv) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6) FR' (wz S_DEPI) fc' None m' (seg_rom psegsS)).
  Proof using.
    intros until fc'. intros FC RR MS FRM PR AF.
    unfold fr18 in FRM.
    change (CB 112 lo1 :: C8 hw :: CB 112 hi1 :: map C8 sv) with ([CB 112 lo1; C8 hw; CB 112 hi1] ++ map C8 sv) in FRM.
    pose proof (proj1 (rw_cells_app psegsS _ _ _ _) FRM) as [B3 SV].
    pose proof (rw_cells_merge psegsS m' _ [] [CB 112 lo1; C8 hw; CB 112 hi1] [] ltac:(cbn [app]; exact B3)) as B1.
    cbn [app] in B1.
    unfold arm_postS. cbv beta iota.
    exists ra, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR', fc', m'.
    eexists.
    split; [reflexivity|]. split; [exact FC|]. split; [exact RR|]. split; [exact MS|].
    split; [exact SV|]. split; [exact B1|]. split; [exact PR| exact AF].
  Qed.

   
  Lemma lr_stack18 : forall F st (m m' : mem) (d : DS) ps (LA LBL : list block) W hi,
    sactx_ok F -> librep m d ps LA LBL -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> arena_blocks_of d LA ->
    munch W m m' -> PA_fr_lib.wbelow W (ac_lo F) hi -> librep m' d ps LA LBL.
  Proof using LR_FRAME.
    intros F st m m' d ps LA LBL W hi AOK LR HP ABO MU WB.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (PW : 0 <= PLIB_W_LO /\ PLIB_W_HI <= 1667072) by (clear; unfold PLIB_W_LO, PLIB_W_HI; cbn; lia).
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

   
   
   
  Lemma zal18 : forall F (d : DS) st (m : mem) c (LA LBL : list block) (n : Z) (frame : list cell)
      (K : bool -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z) (Q : Z * DS -> PState -> machine_state -> Prop)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F ->
    MemInvScNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    rw_cells psegsS m (ac_sp F - S_DS_FRAME) frame -> Z.of_nat (cells_size frame) = S_DS_FRAME ->
    0 <= n <= 65536 -> frm0 fc ->
    (forall st' (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       MemInvScNL hp F d st' m' c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m' d (pws c) LA LBL ->
       rw_cells psegsS m' (ac_sp F - S_DS_FRAME) frame -> presS F (winVS F) m m' ->
       rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - S_DS_FRAME) (vwin_al (ac_sp F + S_V_OFF)) m m' ->
       implM psegsS (K false d) st' Q
         (MS (mkR x1 (wz (ac_sp F - S_DS_FRAME)) x3 (wz RATP) t0 t1 t2 x8 x9 (wz 0) a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc None m' (seg_rom psegsS))) ->
    (forall st' (m' : mem) (p : bptr) (A : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       rblock_range A (16 + n) -> d_live d + (16 + n) <= 4194304 ->
       MemInvScNL hp F (zgrant d p (16 + n)) st' m' (zgrow_c c A (16 + n)) ((p, A, 16 + n) :: LA) LBL
         (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
       librep m' (zgrant d p (16 + n)) (pws c) ((p, A, 16 + n) :: LA) LBL -> librep m' d (pws c) LA LBL ->
       rw_cells psegsS m' (ac_sp F - S_DS_FRAME) frame -> presS F (winVS F) m m' ->
       rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - S_DS_FRAME) (vwin_al (ac_sp F + S_V_OFF)) m m' ->
       rw_cells psegsS m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
       implM psegsS (K true (zgrant d p (16 + n))) st' Q
         (MS (mkR x1 (wz (ac_sp F - S_DS_FRAME)) x3 (wz RATP) t0 t1 t2 x8 x9 (wz (A + 16)) a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc None m' (seg_rom psegsS))) ->
    implM psegsS (bindD (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N n)) K d) st Q
      (MS (mkR x1 (wz (ac_sp F - S_DS_FRAME)) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + S_V_OFF)) (wz n) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_ZALLOC) fc None m (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM LR_ARENA MALLOC TW ZAL.
    intros until x31. intros AOK NL LR FRM FSZ NR FC KF KT.
    destruct NL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL.
    unfold ARM_STACK_S, S_DS_FRAME in *.
    destruct (stk_split psegsS m (ac_lo F) (ac_sp F - 336) (ac_sp F) ST ltac:(lia)) as [STL _].
    assert (DEP : P_ZALLOC_STACK <= 65536) by (vm_compute; discriminate).
    assert (SPM : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    eapply implMD_bind.
    { eapply (ZAL LR_FRAME LR_VM LR_ARENA MALLOC TW F d st m c LA LBL (ac_sp F - 336) n FR fc).
      all: first [ exact AOK | exact V | exact REL | exact WF | exact CH | exact SCR | exact HP | exact C6B | exact LR | exact AEF
                 | exact SO | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP | exact UR | exact SYS
                 | exact SB | exact MEMI | exact AUX | exact GZ | exact STL | exact FC | exact SPM | exact NR | (clear - ALS DEP; lia)
                 | (unfold S_DS_FRAME; lia) ]. }
    cbv beta. intros ok d' st' ms' PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & ZC & C6B' & SYS' & SB' & CASE).
    destruct ZC as (MI' & ST' & ERR' & AUX' & SOE & AEF' & SO' & PAY' & CFG' & UP' & UR' & FRK & PRV & RP).
    assert (FRM' : rw_cells psegsS m' (ac_sp F - 336) frame) by (apply FRK; [exact FRM| lia| rewrite FSZ; unfold S_V_OFF; lia]).
    assert (STU : stk psegsS m' (ac_sp F - 336) (ac_sp F)).
    { pose proof (stk_of_rw_cells psegsS m' _ _ FRM') as X. rewrite FSZ in X. replace (ac_sp F - 336 + 336) with (ac_sp F) in X by lia.
      exact X. }
    assert (ST2 : stk psegsS m' (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact ST'| exact STU| lia]).
    destruct ok.
    - destruct CASE as (p & A & -> & -> & RBR & LIVE & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & ZB2).
      eapply KT; [exact RBR| exact LIVE| | | exact LR2| exact FRM'| exact PRV| exact RP| exact ZB2].
      + refine (conj V2 (conj REL2 (conj WF2 (conj CH2 (conj SCR2 (conj HP2 (conj C6B' (conj AEF' (conj SO' (conj PAY' (conj CFG'
              (conj IB1 (conj IB2 (conj IB3 (conj ERR' (conj UP' (conj UR' (conj SYS' (conj SB' (conj MI' (conj ST2 (conj AUX' _)))))))))))))))))))))).
        first [ exact GZ
              | split; [ exact (proj1 GZ)
                       | destruct (proj2 GZ) as (saR1 & CKR1 & AOR1); exists saR1; split; [| exact AOR1]; unfold S_SC_ASTR in CKR1 |- *;
                         eapply rpres_rw_cells;
                             [ exact RP | exact CKR1
                             | match goal with |- context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 by (vm_compute; reflexivity) end; unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; cbn; lia
                             | intros aR1 HaR1; match type of HaR1 with context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 in HaR1 by (vm_compute; reflexivity) end; unfold vwin_al, S_V_OFF in *; cbn in HaR1; lia ] ] ].
      + exact (LR_ARENA m' (zgrant d p (16 + n)) (pws c) LA LBL d p A (16 + n) eq_refl eq_refl eq_refl eq_refl LR2).
    - destruct CASE as (-> & -> & V2 & CH2 & SCR2 & HP2 & LR2).
      eapply KF; [| exact LR2| exact FRM'| exact PRV| exact RP].
      refine (conj V2 (conj REL (conj WF (conj CH2 (conj SCR2 (conj HP2 (conj C6B' (conj AEF' (conj SO' (conj PAY' (conj CFG'
            (conj IB1 (conj IB2 (conj IB3 (conj ERR' (conj UP' (conj UR' (conj SYS' (conj SB' (conj MI' (conj ST2 (conj AUX' _)))))))))))))))))))))).
        first [ exact GZ
              | split; [ exact (proj1 GZ)
                       | destruct (proj2 GZ) as (saR1 & CKR1 & AOR1); exists saR1; split; [| exact AOR1]; unfold S_SC_ASTR in CKR1 |- *;
                         eapply rpres_rw_cells;
                             [ exact RP | exact CKR1
                             | match goal with |- context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 by (vm_compute; reflexivity) end; unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; cbn; lia
                             | intros aR1 HaR1; match type of HaR1 with context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 in HaR1 by (vm_compute; reflexivity) end; unfold vwin_al, S_V_OFF in *; cbn in HaR1; lia ] ] ].
  Qed.

   
   
   
  Lemma u16step18 : forall F (d : DS) st (m : mem) c (LA LBL : list block) (Q' : machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    (forall (m1 : mem) (y11 y12 y13 y14 : word),
       0 <= fst (A26D.u16D d) < 65536 ->
       MemInvScNL hp F (snd (A26D.u16D d)) st m1 (set_pc c (snd (P_u16_u64.u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))))
         LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t (snd (A26D.u16D d))))) ->
       librep m1 (snd (A26D.u16D d)) (pws c) LA LBL ->
       PA_model.dkeep d (snd (A26D.u16D d)) -> PA_model.prstep d (snd (A26D.u16D d)) ->
       munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m m1 -> wmono psegsS m m1 ->
       evt psegsS Q' (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 (Z_to_bv 64 (fst (A26D.u16D d))) y11 y12 y13 y14
                            x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m1 (seg_rom psegsS))) ->
    evt psegsS Q' (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x11 x12 x13 x14
                         x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 S_DSL_U16) fc None m (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM.
    intros until x31. intros AOK NL LR K.
    pose proof NL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (u8_pre_of18 hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & Frest).
    assert (PB : u8ro psegsS m (mv_prog c) (to_bytes (d_prog d))) by (rewrite F1; unfold u8ro; exact PAY).
    assert (OP : P_u16_u64.opnd_pre (ac_sp F + S_V_OFF) c (to_bytes (d_prog d))).
    { pose proof PRE as (WFp & A8p & VPp & VBp & PLp & LEp & FEp & PPp & SEPp).
      refine (conj WFp (conj _ (conj VBp (conj PLp (conj LEp (conj FEp (conj _ SEPp))))))); lia. }
    destruct (u16_sim18 hp (ac_pay F) (ac_cfg F) d c REL WF) as (EV & REL1 & WF1 & KP & PS).
    pose proof PRE as (_ & _ & _ & _ & _ & LEpc & _).
    pose proof (P_u16_u64.u16_bounds (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c) LEpc) as [UB _].
    pose proof KP as (KP1 & KP2 & KP3 & KP4 & KP5 & KP6 & KP7 & KP8 & KP9 & _).
    eapply evt_cut.
    { eapply (P_u16_u64.P_dsl_u16_spec (ac_sp F + S_V_OFF) c (to_bytes (d_prog d)) m FR fc); [exact V| exact PB| exact MEMI| exact OP]. }
    intros ms1 (y11 & y12 & y13 & y14 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
    rewrite <- EV.
    assert (WB1 : PA_fr_lib.wbelow [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] (ac_lo F) (ac_sp F + S_V_OFF + 648)).
    { unfold PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *; lia. }
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [| exact I].
      unfold S_V_OFF. lia. }
    apply (K m1 y11 y12 y13 y14); [rewrite EV; exact UB| | | exact KP| exact PS| exact MU1| exact WM1].
    - eapply (minvnl_reframe18 hp F d (snd (A26D.u16D d)) st m m1 _ c); [exact AOK| exact NL| exact MU1| exact WM1| exact WB1| exact MI1| exact ST1
        | exact V1| exact REL1| exact WF1| reflexivity| reflexivity| exact KP6| exact KP4| exact KP5| exact KP7| exact KP1| exact KP2| exact KP8| exact KP9
        | (unfold A26D.u16D, A26D.u8D; repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity)].
    - apply (LR_VM m1 d (snd (A26D.u16D d)) (pws c) LA LBL); [| exact KP4| exact KP5| exact KP7| exact KP6].
      eapply (lr_stack18 F st m m1 d (pws c) LA LBL _ (ac_sp F + S_V_OFF + 648)); [exact AOK| exact LR| exact HP| | exact MU1| exact WB1].
      eapply PA_fr_lib.arena_chain_blocks_of. exact CH.
  Qed.

   
  Lemma reads18 : forall F (d : DS) st (m : mem) c (LA LBL : list block)
      (K : N -> N -> N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z) (Q : Z * DS -> PState -> machine_state -> Prop)
      (FR : bvmap 5 word) (fc : bv 32)
      (x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    (forall (m' : mem) (d' : DS) (c' : vmc) (u1 u2 u3 : Z) (y11 y12 y13 y14 : word),
       0 <= u1 < 65536 -> 0 <= u2 < 65536 -> 0 <= u3 < 65536 ->
       MemInvScNL hp F d' st m' c' LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d'))) -> librep m' d' (pws c') LA LBL ->
       pws c' = pws c -> mv_arena c' = mv_arena c -> PA_model.dkeep d d' -> PA_model.prstep d d' ->
       munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m m' -> wmono psegsS m m' ->
       implM psegsS (K (Z.to_N (u1 mod 257)) (Z.to_N (u2 mod 129)) (Z.to_N (u3 mod 129)) d') st Q
         (MS (mkR (Z_to_bv 64 S18_RA_U3) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 (u1 mod 257)) (Z_to_bv 64 u3)
                  y11 y12 y13 y14 x15 x16 x17 x18 x19 (Z_to_bv 64 65535) (Z_to_bv 64 (u2 mod 129)) x22 (Z_to_bv 64 142998016075267842)
                  x24 x25 x26 x27 x28 x29 x30 x31)
             FR (Z_to_bv 64 S18_RA_U3) fc None m' (seg_rom psegsS))) ->
    implM psegsS (bindD (DslPrimD.dsl_bounded DslZlib.Lz 256) (fun em => bindD (DslPrimD.dsl_bounded DslZlib.Lz 128)
                    (fun nm => bindD (DslPrimD.dsl_bounded DslZlib.Lz 128) (fun cm => K em nm cm))) d) st Q
      (MS (mkR (Z_to_bv 64 S18_RA_U1) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 (Z_to_bv 64 (ac_sp F + S_V_OFF))
               x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 S_DSL_U16) fc None m (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM.
    intros until x31. intros AOK NL LR KC.
    eapply (implMD_run_bind18 (DslPrimD.dsl_bounded DslZlib.Lz 256) (A26D.boundedD 256)); [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    eapply (implMD_run_bind18 (DslPrimD.dsl_bounded DslZlib.Lz 128) (A26D.boundedD 128)); [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    eapply (implMD_run_bind18 (DslPrimD.dsl_bounded DslZlib.Lz 128) (A26D.boundedD 128)); [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    rewrite !bounded_val18 by lia. cbn [fst snd].
    change (256 + 1)%N with 257%N. change (128 + 1)%N with 129%N.
    apply PA_fr_lib.implM_prefix'.
     
    eapply (u16step18 F d st m c LA LBL); [exact AOK| exact NL| exact LR|].
    intros m1 y11 y12 y13 y14 UB1 NL1 LR1 KP1 PS1 MU1 WM1.
    rewrite (ret_pc_even S18_RA_U1) by (unfold S18_RA_U1; cbn; lia).
    eapply s18_w3; [exact (nl_mem_inv18 hp _ _ _ _ _ _ _ _ NL1)| exact UB1|].
    intros z11 z12.
     
    eapply (u16step18 F _ st m1 _ LA LBL); [exact AOK| exact NL1| exact LR1|].
    intros m2 w11 w12 w13 w14 UB2 NL2 LR2 KP2 PS2 MU2 WM2.
    rewrite (ret_pc_even S18_RA_U2) by (unfold S18_RA_U2; cbn; lia).
    eapply s18_w4; [exact (nl_mem_inv18 hp _ _ _ _ _ _ _ _ NL2)| exact UB2|].
    intros v11 v12.
     
    eapply (u16step18 F _ st m2 _ LA LBL); [exact AOK| exact NL2| exact LR2|].
    intros m3 q11 q12 q13 q14 UB3 NL3 LR3 KP3 PS3 MU3 WM3.
    rewrite (ret_pc_even S18_RA_U3) by (unfold S18_RA_U3; cbn; lia).
    apply evt_done.
    rewrite !N_mod_to18 by lia.
    eapply KC; [exact UB1| exact UB2| exact UB3| exact NL3| exact LR3| reflexivity| reflexivity| | | |].
    - eapply PA_model.dkeep_trans; [exact KP1| eapply PA_model.dkeep_trans; [exact KP2| exact KP3]].
    - eapply prstep_trans18; [exact PS1| eapply prstep_trans18; [exact PS2| exact PS3]].
    - intros x Hx. rewrite (MU3 x Hx), (MU2 x Hx), (MU1 x Hx). reflexivity.
    - intros x Hx. apply WM3, WM2, WM1. exact Hx.
  Qed.

   
   
   
   
  Lemma optE18 : forall F (d : DS) st (m : mem) c (LA LBL : list block) (frame : list cell) (e u : Z)
      (K : bool -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z) (Q : Z * DS -> PState -> machine_state -> Prop)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    rw_cells psegsS m (ac_sp F - S_DS_FRAME) frame -> Z.of_nat (cells_size frame) = S_DS_FRAME ->
    0 <= u < 65536 -> 0 <= e < 257 -> frm0 fc ->
    (forall (ok : bool) (d' : DS) st' (m' : mem) c' (LA' : list block) (pe : Z)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       MemInvScNL hp F d' st' m' c' LA' LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d'))) -> librep m' d' (pws c') LA' LBL ->
       rw_cells psegsS m' (ac_sp F - S_DS_FRAME) frame -> presS F (winVS F) m m' ->
       (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
       (forall A0 cs, rw_cells psegsS m A0 cs ->
          (exists b, In b LA /\ blk_addr b <= A0 /\ A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b) -> rw_cells psegsS m' A0 cs) ->
       (ok = false -> d' = d /\ c' = c /\ LA' = LA /\ pe = 0) ->
       (ok = true -> exists (p : bptr) (A : Z), d' = zgrant d p (16 + e) /\ c' = zgrow_c c A (16 + e) /\ LA' = (p, A, 16 + e) :: LA
                      /\ pe = A + 16 /\ rblock_range A (16 + e) /\ d_live d + (16 + e) <= 4194304
                      /\ rw_cells psegsS m' (A + 16) [CB (Z.to_nat e) (repeat (Z_to_bv 8 0) (Z.to_nat e))] /\ e <> 0) ->
       0 <= pe < 2^64 ->
       implM psegsS (K ok d') st' Q
         (MS (mkR y1 (wz (ac_sp F - S_DS_FRAME)) x3 (wz RATP) y5 y6 y7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 e) y10
                  y11 y12 y13 y14 y15 y16 y17 x18 x19 (Z_to_bv 64 pe) x21 (Z_to_bv 64 u) (Z_to_bv 64 (129 * (u / 129))) x24 x25 x26 x27
                  y28 y29 y30 y31) FR (Z_to_bv 64 S18_J1) fc None m' (seg_rom psegsS))) ->
    implM psegsS (bindD (if (Z.to_N e =? 0)%N then ret false else DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N e)) K d) st Q
      (MS (mkR x1 (wz (ac_sp F - S_DS_FRAME)) x3 (wz RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 e) (Z_to_bv 64 u)
               x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 65535) x21 x22 (Z_to_bv 64 142998016075267842) x24 x25 x26 x27
               x28 x29 x30 x31) FR (Z_to_bv 64 S18_RA_U3) fc None m (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM LR_ARENA MALLOC TW ZAL.
    intros until x31. intros AOK NL LR FRM FSZ UR ER FC K'.
    apply PA_fr_lib.implM_prefix'.
    eapply s18_w5; [exact UR| exact ER| |].
    - intros y10 E0. apply evt_done. subst e. change ((Z.to_N 0 =? 0)%N) with true. cbv iota.
      apply implMD_ret_bind18.
      eapply (K' false d st m c LA 0 x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31);
        [exact NL| exact LR| exact FRM| apply PA_fr_lib.presS_refl| intros a _; reflexivity| intros A0 cs H _; exact H
        | intros _; repeat split; reflexivity| intros X; discriminate X| lia].
    - intros EN0. apply evt_done.
      replace ((Z.to_N e =? 0)%N) with false by (symmetry; apply N.eqb_neq; lia). cbv iota.
      eapply (zal18 F d st m c LA LBL e frame K Q FR fc); [exact AOK| exact NL| exact LR| exact FRM| exact FSZ| lia| exact FC| |].
      + intros st' m' k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 NL' LR' FRM' PRV RP.
        pose proof (rpres_facts18 F st m m' LA LBL AOK (nl_heap18 hp _ _ _ _ _ _ _ _ NL) RP) as [FRL BKT].
        apply PA_fr_lib.implM_prefix'.
        rewrite (ret_pc_even S18_RA_ZE) by (unfold S18_RA_ZE; cbn; lia).
        eapply s18_w6. apply evt_done.
        eapply (K' false d st' m' c LA 0); [exact NL'| exact LR'| exact FRM'| exact PRV| exact FRL| exact BKT
          | intros _; repeat split; reflexivity| intros X; discriminate X| lia].
      + intros st' m' p A k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 RBR LIVE NL' LR' LRo FRM' PRV RP ZB.
        pose proof (rpres_facts18 F st m m' LA LBL AOK (nl_heap18 hp _ _ _ _ _ _ _ _ NL) RP) as [FRL BKT].
        pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5). pose proof (@ATOP_hi rc) as AH.
        apply PA_fr_lib.implM_prefix'.
        rewrite (ret_pc_even S18_RA_ZE) by (unfold S18_RA_ZE; cbn; lia).
        eapply s18_w6. apply evt_done.
        eapply (K' true (zgrant d p (16 + e)) st' m' (zgrow_c c A (16 + e)) ((p, A, 16 + e) :: LA) (A + 16));
          [exact NL'| exact LR'| exact FRM'| exact PRV| exact FRL| exact BKT| intros X; discriminate X| | lia].
        intros _. exists p, A. repeat (split; [reflexivity|]). split; [exact RBR|]. split; [exact LIVE|]. split; [exact ZB| exact EN0].
  Qed.

   
  Lemma optN18 : forall F (d : DS) st (m : mem) c (LA LBL : list block) (frame : list cell) (nm u : Z)
      (K : bool -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z) (Q : Z * DS -> PState -> machine_state -> Prop)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    rw_cells psegsS m (ac_sp F - S_DS_FRAME) frame -> Z.of_nat (cells_size frame) = S_DS_FRAME ->
    0 <= u < 65536 -> 0 <= nm < 129 -> frm0 fc ->
    (forall (ok : bool) (d' : DS) st' (m' : mem) c' (LA' : list block) (pn : Z)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       MemInvScNL hp F d' st' m' c' LA' LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d'))) -> librep m' d' (pws c') LA' LBL ->
       rw_cells psegsS m' (ac_sp F - S_DS_FRAME) frame -> presS F (winVS F) m m' ->
       (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
       (forall A0 cs, rw_cells psegsS m A0 cs ->
          (exists b, In b LA /\ blk_addr b <= A0 /\ A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b) -> rw_cells psegsS m' A0 cs) ->
       (ok = false -> d' = d /\ c' = c /\ LA' = LA /\ pn = 0) ->
       (ok = true -> exists (p : bptr) (A : Z), d' = zgrant d p (16 + nm) /\ c' = zgrow_c c A (16 + nm) /\ LA' = (p, A, 16 + nm) :: LA
                      /\ pn = A + 16 /\ rblock_range A (16 + nm) /\ d_live d + (16 + nm) <= 4194304
                      /\ rw_cells psegsS m' (A + 16) [CB (Z.to_nat nm) (repeat (Z_to_bv 8 0) (Z.to_nat nm))] /\ nm <> 0) ->
       0 <= pn < 2^64 ->
       implM psegsS (K ok d') st' Q
         (MS (mkR y1 (wz (ac_sp F - S_DS_FRAME)) x3 (wz RATP) y5 y6 y7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 y10
                  y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 (Z_to_bv 64 nm) (Z_to_bv 64 pn) (Z_to_bv 64 (129 * (u / 129)))
                  (Z_to_bv 64 (u mod 129)) x25 x26 x27 y28 y29 y30 y31) FR (Z_to_bv 64 S18_J2) fc None m' (seg_rom psegsS))) ->
    implM psegsS (bindD (if (Z.to_N nm =? 0)%N then ret false else DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N nm)) K d) st Q
      (MS (mkR x1 (wz (ac_sp F - S_DS_FRAME)) x3 (wz RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 x10
               x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 nm) (Z_to_bv 64 u) (Z_to_bv 64 (129 * (u / 129))) x24 x25 x26 x27
               x28 x29 x30 x31) FR (Z_to_bv 64 S18_J1) fc None m (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM LR_ARENA MALLOC TW ZAL.
    intros until x31. intros AOK NL LR FRM FSZ UR NR FC K'.
    apply PA_fr_lib.implM_prefix'.
    eapply s18_w7; [exact UR| lia| |].
    - intros E0. apply evt_done. subst nm. change ((Z.to_N 0 =? 0)%N) with true. cbv iota.
      apply implMD_ret_bind18.
      eapply (K' false d st m c LA 0 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31);
        [exact NL| exact LR| exact FRM| apply PA_fr_lib.presS_refl| intros a _; reflexivity| intros A0 cs H _; exact H
        | intros _; repeat split; reflexivity| intros X; discriminate X| lia].
    - intros EN0. apply evt_done.
      replace ((Z.to_N nm =? 0)%N) with false by (symmetry; apply N.eqb_neq; lia). cbv iota.
      eapply (zal18 F d st m c LA LBL nm frame K Q FR fc); [exact AOK| exact NL| exact LR| exact FRM| exact FSZ| lia| exact FC| |].
      + intros st' m' k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 NL' LR' FRM' PRV RP.
        pose proof (rpres_facts18 F st m m' LA LBL AOK (nl_heap18 hp _ _ _ _ _ _ _ _ NL) RP) as [FRL BKT].
        apply PA_fr_lib.implM_prefix'.
        rewrite (ret_pc_even S18_RA_ZN) by (unfold S18_RA_ZN; cbn; lia).
        eapply s18_w8. apply evt_done.
        eapply (K' false d st' m' c LA 0); [exact NL'| exact LR'| exact FRM'| exact PRV| exact FRL| exact BKT
          | intros _; repeat split; reflexivity| intros X; discriminate X| lia].
      + intros st' m' p A k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 RBR LIVE NL' LR' LRo FRM' PRV RP ZB.
        pose proof (rpres_facts18 F st m m' LA LBL AOK (nl_heap18 hp _ _ _ _ _ _ _ _ NL) RP) as [FRL BKT].
        pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5). pose proof (@ATOP_hi rc) as AH.
        apply PA_fr_lib.implM_prefix'.
        rewrite (ret_pc_even S18_RA_ZN) by (unfold S18_RA_ZN; cbn; lia).
        eapply s18_w8. apply evt_done.
        eapply (K' true (zgrant d p (16 + nm)) st' m' (zgrow_c c A (16 + nm)) ((p, A, 16 + nm) :: LA) (A + 16));
          [exact NL'| exact LR'| exact FRM'| exact PRV| exact FRL| exact BKT| intros X; discriminate X| | lia].
        intros _. exists p, A. repeat (split; [reflexivity|]). split; [exact RBR|]. split; [exact LIVE|]. split; [exact ZB| exact EN0].
  Qed.

   
  Lemma optC18 : forall F (d : DS) st (m : mem) c (LA LBL : list block) (frame : list cell) (cm : Z)
      (K : bool -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z) (Q : Z * DS -> PState -> machine_state -> Prop)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    rw_cells psegsS m (ac_sp F - S_DS_FRAME) frame -> Z.of_nat (cells_size frame) = S_DS_FRAME ->
    0 <= cm < 129 -> frm0 fc ->
    (forall (ok : bool) (d' : DS) st' (m' : mem) c' (LA' : list block) (pc : Z)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       MemInvScNL hp F d' st' m' c' LA' LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d'))) -> librep m' d' (pws c') LA' LBL ->
       rw_cells psegsS m' (ac_sp F - S_DS_FRAME) frame -> presS F (winVS F) m m' ->
       (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
       (forall A0 cs, rw_cells psegsS m A0 cs ->
          (exists b, In b LA /\ blk_addr b <= A0 /\ A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b) -> rw_cells psegsS m' A0 cs) ->
       (ok = false -> d' = d /\ c' = c /\ LA' = LA /\ pc = 0) ->
       (ok = true -> exists (p : bptr) (A : Z), d' = zgrant d p (16 + cm) /\ c' = zgrow_c c A (16 + cm) /\ LA' = (p, A, 16 + cm) :: LA
                      /\ pc = A + 16 /\ rblock_range A (16 + cm) /\ d_live d + (16 + cm) <= 4194304
                      /\ rw_cells psegsS m' (A + 16) [CB (Z.to_nat cm) (repeat (Z_to_bv 8 0) (Z.to_nat cm))] /\ cm <> 0) ->
       0 <= pc < 2^64 ->
       implM psegsS (K ok d') st' Q
         (MS (mkR y1 (wz (ac_sp F - S_DS_FRAME)) x3 (wz RATP) y5 y6 y7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 y10
                  y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 (Z_to_bv 64 pc) (Z_to_bv 64 cm) x25 x26 x27 y28 y29 y30 y31)
             FR (Z_to_bv 64 S18_J3) fc None m' (seg_rom psegsS))) ->
    implM psegsS (bindD (if (Z.to_N cm =? 0)%N then ret false else DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N cm)) K d) st Q
      (MS (mkR x1 (wz (ac_sp F - S_DS_FRAME)) x3 (wz RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 x10
               x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 cm) x25 x26 x27
               x28 x29 x30 x31) FR (Z_to_bv 64 S18_J2) fc None m (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM LR_ARENA MALLOC TW ZAL.
    intros until x31. intros AOK NL LR FRM FSZ CR FC K'.
    apply PA_fr_lib.implM_prefix'.
    eapply s18_w9; [lia| |].
    - intros E0. apply evt_done. subst cm. change ((Z.to_N 0 =? 0)%N) with true. cbv iota.
      apply implMD_ret_bind18.
      eapply (K' false d st m c LA 0 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31);
        [exact NL| exact LR| exact FRM| apply PA_fr_lib.presS_refl| intros a _; reflexivity| intros A0 cs H _; exact H
        | intros _; repeat split; reflexivity| intros X; discriminate X| lia].
    - intros EN0. apply evt_done.
      replace ((Z.to_N cm =? 0)%N) with false by (symmetry; apply N.eqb_neq; lia). cbv iota.
      eapply (zal18 F d st m c LA LBL cm frame K Q FR fc); [exact AOK| exact NL| exact LR| exact FRM| exact FSZ| lia| exact FC| |].
      + intros st' m' k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 NL' LR' FRM' PRV RP.
        pose proof (rpres_facts18 F st m m' LA LBL AOK (nl_heap18 hp _ _ _ _ _ _ _ _ NL) RP) as [FRL BKT].
        apply PA_fr_lib.implM_prefix'.
        rewrite (ret_pc_even S18_RA_ZC) by (unfold S18_RA_ZC; cbn; lia).
        eapply s18_w10. apply evt_done.
        eapply (K' false d st' m' c LA 0); [exact NL'| exact LR'| exact FRM'| exact PRV| exact FRL| exact BKT
          | intros _; repeat split; reflexivity| intros X; discriminate X| lia].
      + intros st' m' p A k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 RBR LIVE NL' LR' LRo FRM' PRV RP ZB.
        pose proof (rpres_facts18 F st m m' LA LBL AOK (nl_heap18 hp _ _ _ _ _ _ _ _ NL) RP) as [FRL BKT].
        pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5). pose proof (@ATOP_hi rc) as AH.
        apply PA_fr_lib.implM_prefix'.
        rewrite (ret_pc_even S18_RA_ZC) by (unfold S18_RA_ZC; cbn; lia).
        eapply s18_w10. apply evt_done.
        eapply (K' true (zgrant d p (16 + cm)) st' m' (zgrow_c c A (16 + cm)) ((p, A, 16 + cm) :: LA) (A + 16));
          [exact NL'| exact LR'| exact FRM'| exact PRV| exact FRL| exact BKT| intros X; discriminate X| | lia].
        intros _. exists p, A. repeat (split; [reflexivity|]). split; [exact RBR|]. split; [exact LIVE|]. split; [exact ZB| exact EN0].
  Qed.

   
   
   
  Lemma mf_plus0_18 : forall k (d d1 d2 : DS), mf k d d1 -> mf 0 d1 d2 -> 0 <= k -> mf k d d2.
  Proof using. intros k d d1 d2 M1 M2 K0. replace k with (k + 0) by lia. eapply mf_trans; [exact M1| exact M2| exact K0| lia]. Qed.

   
  Lemma frame_stack18 : forall F st (m m' : mem) (LA LBL : list block) W hi,
    sactx_ok F -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> munch W m m' -> PA_fr_lib.wbelow W (ac_lo F) hi ->
    forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a).
  Proof using.
    intros F st m m' LA LBL W hi AOK HP MU WB a Ha.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (PW : 0 <= PLIB_W_LO /\ PLIB_W_HI <= 1667072) by (clear; unfold PLIB_W_LO, PLIB_W_HI; cbn; lia).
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

  Lemma head_ne18 : forall st (LB LA LBL : list block) (m : mem) x y, RHEAP st (LB ++ (x :: LA) ++ LBL) m -> In y LA -> x <> y.
  Proof using.
    intros st LB LA LBL m x y HP Hy E. subst y.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [app map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
    apply NI. rewrite map_app. apply in_or_app. left. apply in_map. exact Hy.
  Qed.

   
  Lemma lr_blkstore18 : forall F st (m m' : mem) (b : DS) ps (pre LA0 LBL : list block) (hb : block) l h,
    sactx_ok F -> librep m b ps LA0 LBL -> RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m -> arena_blocks_of b LA0 ->
    In hb pre -> blk_size hb = 96 -> blk_addr hb + 16 <= l -> h <= blk_addr hb + 96 ->
    munch [(l, h)] m m' -> librep m' b ps LA0 LBL.
  Proof using LR_FRAME.
    intros F st m m' b ps pre LA0 LBL hb l h AOK LR HP ABO HB HBS L1 H1 MU.
    pose proof (@ATOP_hi rc) as AH. pose proof img_bounds18 as IMG.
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
    - assert (PW : AddrPS.img_lo <= PLIB_W_LO /\ PLIB_W_HI <= AddrPS.img_hi) by (clear; unfold PLIB_W_LO, PLIB_W_HI; cbn; lia).
      rewrite wa_unsigned by (clear - Ha PW IMG; lia). cbn [outside]. split; [| exact I]. clear - Ha PW IMG R5 L1 H1. lia.
  Qed.

   
   
   
  Lemma note_tail18 : forall F (d : DS) (m : mem) (sv : list word) (lo1 hi1 : list byte) (hnv : Z)
      (P : mem -> DS -> list Z -> list block -> list block -> Prop) (D : DS) (st : PState) (m11 : mem) (c : vmc)
      (hid h pe pn pc emx nmx cmx rcv : Z) (g : gz_header)
      (t0 t1 t2 x9 a1 a2 a3 a4 a5 a6 a7 x19 x26 x27 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> length sv = 13%nat -> arm_room d ->
    LR_FRAME_lawS P -> LR_VM_lawS P -> (forall m0 d0 ps LA LBL, P m0 d0 ps LA LBL -> librep m0 d0 ps LA LBL) ->
    infhdr_ihdr_law librep P D hid h pe pn pc g ->
    gzh_extra_max g = emx -> gzh_name_max g = nmx -> gzh_comm_max g = cmx ->
    MemInvSc P hp F D st m11 c -> mf 16 d D ->
    rw_cells psegsS m11 (ac_sp F - S_DS_FRAME) (fr18 lo1 (Z_to_bv 64 hnv) hi1 sv) ->
    presS F (winArmS F) m m11 ->
    -2^31 <= rcv < 2^31 -> frm0 fc ->
    0 <= emx < 2^32 -> 0 <= nmx < 2^32 -> 0 <= cmx < 2^32 -> 0 <= h < 2^64 -> 0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 ->
    implM psegsS (bindD (znote ps_so set_so_ps (hdr_line18 (WB_OF hnv) emx nmx cmx rcv))
                   (fun _ => if rcv =? Z_OK then bindD DslPrimD.tget (fun t => bindD (DslPrimD.tput (zt_set_ihdr t hid)) (fun _ => ret DSL_OK))
                             else ret DSL_LIBERR) D) st
      (arm_postS librep hp F 18%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR (Z_to_bv 64 S18_RA_GH) (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2
               (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 h) x19 (Z_to_bv 64 pe) (Z_to_bv 64 nmx) (Z_to_bv 64 pn) (Z_to_bv 64 pc) (Z_to_bv 64 cmx) (Z_to_bv 64 emx)
               x26 x27 t3 t4 t5 t6) FR (Z_to_bv 64 S18_RA_GH) fc None m11 (seg_rom psegsS)).
  Proof using NOTE TW.
    intros until fc. intros AOK LSV ROOM LRFP LRVP PL LAW EE EN EC MC MFD FRM PR RCR FC EXR NXR CXR HR PER PNR PCR.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    assert (SPDB : 0 <= ac_sp F - S_DS_FRAME <= 2^64) by (unfold ARM_STACK_S, S_DS_FRAME, S_TR_FRAME in *; clear - ALO ALS AL AAB AB47; lia).
    assert (SPD16 : (ac_sp F - S_DS_FRAME) mod 16 = 0) by (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity).
    pose proof (fr18_size lo1 (Z_to_bv 64 hnv) hi1 sv LSV) as FSZ.
    pose proof (fr18_hn _ _ _ _ _ _ FRM) as HN.
    assert (PCD : d_pc D <= d_fe D) by (pose proof (mf_pc _ _ _ MFD); pose proof (mf_fe _ _ _ MFD); lia).
    assert (OBD : d_out_bytes D + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MFD) as OBm. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. clear - OBm RM3. lia. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s18_w12 _ (ac_sp F - S_DS_FRAME) hnv emx nmx cmx (Z_to_bv 64 rcv) m11 FR fc); [lia| lia| lia| exact HN|].
    apply evt_done.
    rewrite wb_eq18.
    eapply implMD_bind.
    { eapply (NOTE P hp LRFP LRVP TW F (ac_sp F - S_DS_FRAME) D st m11 c ZF_inf_header_wb _
                [PA_i (WB_OF hnv); PA_u emx; PA_u nmx; PA_u cmx; PA_i rcv] S_FMT_IHDR [] (fr18 lo1 (Z_to_bv 64 hnv) hi1 sv));
        [ exact AOK | exact MC | exact FRM
        | rewrite FSZ; clear; unfold S_DS_FRAME; lia
        | exact SPD16
        | lia
        | unfold S_VNOTE_DEPTH, ARM_STACK_S, S_DS_FRAME in *; clear - ALS; lia
        | cbn [u64s map app]; apply bytes_at_nil; exact SPDB
        | vm_compute; reflexivity
        | cbn [app Pf_iface.args_static]; split; [apply arg_i_of18; apply wb_range18|]; split; [apply arg_u_of18; exact EXR|];
          split; [apply arg_u_of18; exact NXR|]; split; [apply arg_u_of18; exact CXR|]; split; [apply arg_i_of18; exact RCR| exact I]
        | unfold hdr_line18, nl; apply zline_inf_header18; [apply wb_range18| exact EXR| exact NXR| exact CXR| exact RCR]
        | vm_compute; reflexivity
        | apply hdr_line18_len
        | apply hdr_line18_bytes
        | unfold zlength; cbn [length Z.of_nat]; unfold S_V_OFF, S_DS_FRAME; clear; lia
        | exact OBD
        | exact FC ]. }
    cbv beta. intros [] D1 st1 ms1 PO1.
    destruct PO1 as (o0 & o1 & o2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & o3 & o4 & o5 & o6 & FR1 & fc1 & m12 & -> & FC1 & ED1 & MC1
                     & FRM1 & PR1 & MU1 & WM1).
    cbn [snd] in ED1. subst D1. cbn [snd] in MC1.
    pose proof (hdr_line18_len (WB_OF hnv) emx nmx cmx rcv) as LL1.
    pose proof (PA_model.vnote_d_same true (hdr_line18 (WB_OF hnv) emx nmx cmx rcv) D) as (VA & VH & VT & VB & _).
    assert (MF1 : mf (16 + 1) d (PA_model.vnote_d true (hdr_line18 (WB_OF hnv) emx nmx cmx rcv) D)).
    { eapply mf_trans; [exact MFD| apply PA_model.vnote_d_mf; [clear - LL1; lia| exact PCD]| lia| lia]. }
    set (D1 := PA_model.vnote_d true (hdr_line18 (WB_OF hnv) emx nmx cmx rcv) D) in *.
    rewrite (ret_pc_even S18_RA_NOTE) by (unfold S18_RA_NOTE; cbn; lia).
    destruct (proj1 (MemInvSc_NL P hp F D1 st1 m12 _) MC1) as (LA1 & LBL1 & NL1 & LR1).
    pose proof (nl_mem_inv18 hp _ _ _ _ _ _ _ _ NL1) as MEMI1.
    destruct (ihdr_cells18 m12) as (w40 & w48 & w56 & w64 & w72 & w76 & w80 & w84 & IHC).
    assert (PR012 : presS F (winArmS F) m m12).
    { eapply PA_fr_lib.presS_trans; [exact PR| eapply presS_mono18; [| exact PR1]; intros a X; left; exact X]. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s18_w13 _ h pe pn pc emx nmx cmx (Z_to_bv 64 rcv) w40 w48 w56 w64 w72 w76 w80 w84 m12 FR1 fc1);
      [lia| exact PER| exact PNR| exact PCR| lia| lia| lia| exact MEMI1| exact IHC| |].
    - intros RN. apply evt_done.
      assert (RNZ : rcv <> 0) by (intros E; apply RN; rewrite E; reflexivity).
      rewrite (proj2 (Z.eqb_neq rcv Z_OK) ltac:(unfold Z_OK; exact RNZ)).
      apply implMD_ret. apply evt_done.
      eapply exit18; [exact FC1| unfold DSL_LIBERR; lia| | exact FRM1| exact PR012| ].
      + eexists. apply (proj2 (MemInvSc_NL librep hp F D1 st1 m12 _)). exists LA1, LBL1. split; [exact NL1| exact (PL _ _ _ _ _ LR1)].
      + eapply mf_arm_frame; [exact MF1| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    - intros m13 y10 R0 IHW MU13 WM13 MI13. apply evt_done.
      assert (RZ : rcv = 0).
      { rewrite Z_to_bv_unsigned in R0. unfold bv_wrap, bv_modulus in R0. change (2 ^ Z.of_N 64) with (2^64) in R0.
        clear - R0 RCR. Z.div_mod_to_equations. lia. }
      subst rcv. change (0 =? Z_OK) with true. cbv iota.
      unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply PA_fr_lib.implMD_modify_bind.
      cbv beta. apply implMD_ret. apply evt_done.
      assert (IHW' : rw_cells psegsS m13 AddrPS.d_ihdr (infhdr_rec_cells h pe pn pc g)) by (unfold infhdr_rec_cells; rewrite EE, EN, EC; exact IHW).
      pose proof (nl_heap18 hp _ _ _ _ _ _ _ _ NL1) as HP1.
      pose proof (minvnl_recstore18 hp F D1 st1 m12 m13 _ LA1 LBL1 _ hid AOK NL1 MU13 WM13 MI13) as NL13.
      pose proof (LAW st1 m12 m13 D1 _ (ac_lb F) LA1 LBL1 LR1 VH VT VB VA HP1 IHW' MU13 WM13) as LR13.
      assert (FRM13 : rw_cells psegsS m13 (ac_sp F - S_DS_FRAME) (fr18 lo1 (Z_to_bv 64 hnv) hi1 sv)).
      { eapply rw_cells_transport; [exact FRM1| exact MU13| exact WM13|]. rewrite FSZ. cbn [disjoint_from]. split; [| exact I].
        pose proof img_bounds18 as IMG. assert (RI : AddrPS.d_ihdr + 48 <= AddrPS.img_hi) by (clear; cbn; lia).
        unfold ARM_STACK_S, S_DS_FRAME in *. clear - ALO ALS AL IMG RI. lia. }
      eapply exit18; [exact FC1| unfold DSL_OK; lia| | exact FRM13| | ].
      + eexists. apply (proj2 (MemInvSc_NL librep hp F _ st1 m13 _)). exists LA1, LBL1. split; [exact NL13| exact LR13].
      + eapply PA_fr_lib.presS_trans; [exact PR012| eapply (presS_rec18 F st1 (LA1 ++ LBL1)); [exact AOK| exact HP1| exact MU13| exact WM13]].
      + eapply mf_arm_frame; [eapply mf_trans; [exact MF1| eapply mf_sd_t18; exact MF1| lia| lia]| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Lemma blk_keep18 : forall st (LB : list block) (m m' : mem) (hb b : block) l h A0 cs,
    RHEAP st LB m -> In hb LB -> In b LB -> b <> hb -> blk_addr hb <= l -> h <= blk_addr hb + blk_size hb ->
    munch [(l, h)] m m' -> wmono psegsS m m' -> blk_addr b <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b ->
    rw_cells psegsS m A0 cs -> rw_cells psegsS m' A0 cs.
  Proof using.
    intros st LB m m' hb b l h A0 cs HP Hhb Hb NE L1 H1 MU WM B1 B2 H.
    assert (NI : blk_id b <> blk_id hb).
    { intros E. apply NE. exact (PA_minv.nodup_map_inj blk_id _ b hb (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) Hb Hhb E). }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb Hhb NI) as DJ.
    eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I]. clear - DJ B1 B2 L1 H1. lia.
  Qed.

   
  Lemma max_eq18 : forall (ok : bool) (p e : Z), (ok = true -> 0 < p) -> (ok = false -> p = 0) -> 0 <= e ->
    (if p =? 0 then 0 else e) = (if ok then Z.of_N (Z.to_N e) else 0).
  Proof using.
    intros ok p e T F0 E0. destruct ok.
    - pose proof (T eq_refl) as P. replace (p =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Z2N.id by exact E0. reflexivity.
    - rewrite (F0 eq_refl). reflexivity.
  Qed.

  Lemma max_ok18 : forall (ok : bool) (e : Z), 0 <= e -> (ok = true -> e <> 0) ->
    infhdr_max_ok (if ok then Some (repeatN (Z.to_N e) 0) else None) (if ok then Z.of_N (Z.to_N e) else 0).
  Proof using.
    intros ok e E0 NZ. destruct ok; cbn [infhdr_max_ok]; [| reflexivity].
    pose proof (NZ eq_refl) as N. destruct (zeros_repeatN18 e E0) as [LL _]. rewrite LL, Z2N.id, Z2Nat.id by exact E0. split; [reflexivity| lia].
  Qed.

  Lemma hbuf_ok18 : forall (m : mem) (pre : list block) (ok : bool) (b : block) (e p : Z), 0 <= e <= 256 ->
    (ok = true -> In b pre /\ p = blk_addr b + 16 /\ blk_size b = 16 + e
                  /\ rw_cells psegsS m p [CB (Z.to_nat e) (repeat (Z_to_bv 8 0) (Z.to_nat e))]) ->
    (ok = false -> p = 0) ->
    hbufO m pre (if ok then Some (repeatN (Z.to_N e) 0) else None) b p.
  Proof using.
    intros m pre ok b e p E0 T F0. destruct ok; cbn [hbufO]; [| exact (F0 eq_refl)].
    destruct (T eq_refl) as (IN & EP & BS & Z0). destruct (zeros_repeatN18 e ltac:(lia)) as [LL ML].
    rewrite LL, ML. split; [exact IN|]. split; [exact EP|]. split; [rewrite BS, Z2Nat.id by lia; lia|].
    split; [exact Z0|]. split; [apply bytes_repeatN18| rewrite Z2Nat.id by lia; lia].
  Qed.
   
  Theorem infhdr_S : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 18%N.
  Proof using HPUT IHDRP IHS KILL LR_ARENA LR_BLKS LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_SLOT_INFHDR LR_VM LR_ZSTRM
              LR_ZTINV MALLOC NOTE SLOTW TREPFP TW WI Z18S ZAL.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GR XK.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB
                      & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - S_DS_FRAME) in *.
    assert (ESPD : SPD + S_DS_FRAME = ac_sp F) by (subst SPD; lia).
     
    pose proof (rw_cells_split_CB psegsS m SPD [] 232 loc [] [112; 8; 112]%nat LOC ltac:(reflexivity)) as FS0.
    cbn [mk_CB_cells app] in FS0.
    lazymatch type of FS0 with rw_cells _ _ _ (CB 112 ?b1 :: CB 8 ?b2 :: CB 112 ?b3 :: _) =>
      set (lo1 := b1) in FS0; set (hz := b2) in FS0; set (hi1 := b3) in FS0 end.
    pose proof (rw_cells_cb8_c8_18 m SPD [CB 112 lo1] hz [CB 112 hi1] FS0) as FS0'. cbn [app] in FS0'. clear FS0.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FS0') as [FLO FR1]. cbn [cells_size csize Nat.add] in FR1.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FR1) as [FHN FHI]. cbn [cells_size csize Nat.add] in FHI.
    clear FS0' FR1.
    replace (SPD + Z.of_nat 112) with (SPD + 112) in FHN by lia.
    replace (SPD + Z.of_nat 112 + Z.of_nat 8) with (SPD + 120) in FHI by lia.
     
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 18%N d) with (zstepS 18%N d).
    rewrite Z18S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_header.
    rewrite S18_ENTRY_eq. unfold wz in *.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s18_w0 _ SPD (Z_to_bv 64 (bytes_le_to_Z hz)) m FR fc); [exact FHN| exact MEMI|].
    intros m1 HN1 MU1 WM1 MI1. apply evt_done.
     
    set (W1 := [(SPD + 112, SPD + 120)]) in MU1.
    assert (WB1 : PA_fr_lib.wbelow W1 (ac_lo F) (ac_sp F + S_V_OFF + 648)).
    { subst W1. repeat constructor; cbn; unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *; lia. }
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsS m (ac_lo F) (SPD + 112) (ac_sp F) ST ltac:(unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [SL SR].
      destruct (stk_split psegsS m (SPD + 112) (SPD + 120) (ac_sp F) SR ltac:(unfold S_DS_FRAME in *; lia)) as [_ SR2].
      assert (S1 : stk psegsS m1 (ac_lo F) (SPD + 112)).
      { eapply stk_transport_disjoint; [exact SL| exact MU1| exact WM1|]. subst W1. cbn. lia. }
      assert (S2 : stk psegsS m1 (SPD + 112) (SPD + 120)).
      { pose proof (stk_of_rw_cells psegsS m1 _ _ HN1) as X.
        assert (E8 : SPD + 112 + Z.of_nat (cells_size [C8 (Z_to_bv 64 0)]) = SPD + 120) by (cbn; lia).
        rewrite E8 in X. exact X. }
      assert (S3 : stk psegsS m1 (SPD + 120) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact SR2| exact MU1| exact WM1|]. subst W1. cbn. lia. }
      eapply (stk_merge psegsS m1 _ (SPD + 112)); [exact S1| |unfold S_DS_FRAME, ARM_STACK_S in *; lia].
      eapply (stk_merge psegsS m1 _ (SPD + 120)); [exact S2| exact S3| unfold S_DS_FRAME, ARM_STACK_S in *; lia]. }
    assert (V1 : VAT psegsS m1 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|].
      rewrite vcells_size. subst W1. unfold S_V_OFF, S_DS_FRAME in *. cbn. lia. }
    assert (MC1 : MemInvSc librep hp F d st m1 c).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d st m m1 W1 c c);
        first [ exact AOK | exact MI | exact MU1 | exact WM1 | exact WB1 | exact MI1 | exact ST1 | exact V1 | exact REL | exact WF
              | reflexivity | apply Z.le_refl | lia ]. }
    assert (PR01 : presS F (winArmS F) m m1).
    { eapply (presS_store18 F st (LA ++ LBL) m m1 (winArmS F) (SPD + 112) (SPD + 120)); [exact HP| exact AOK| lia| exact MU1| exact WM1|].
      intros a Ha. right. unfold winDS, S_DS_SAVES_OFF. subst SPD. lia. }
    assert (FLO1 : rw_cells psegsS m1 SPD [CB 112 lo1]).
    { eapply rw_cells_transport; [exact FLO| exact MU1| exact WM1|]. subst W1. cbn. lia. }
    assert (FHI1 : rw_cells psegsS m1 (SPD + 120) [CB 112 hi1]).
    { eapply rw_cells_transport; [exact FHI| exact MU1| exact WM1|]. subst W1. cbn. lia. }
    assert (SVC1 : rw_cells psegsS m1 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SVC| exact MU1| exact WM1|]. subst W1. cbn. unfold S_DS_SAVES_OFF. lia. }
     
    assert (XK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.exit_kitP m1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.exit_kitP_munch; [exact MU1| exact WM1| | exact XK].
      intros a Ha. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.exit_kit_cells_imgP a Ha) as (I1 & _).
      subst W1. cbn; split; [| exact I]. unfold SPD, S_DS_FRAME, ARM_STACK_S in *. clear - I1 AL ALO ALS. lia. }
     
    eapply implMD_bind.
    { assert (WD : WI_DEPTH_S <= ARM_STACK_S) by (vm_compute; discriminate).
      eapply (WI LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_FA_READY KILL HPUT F SPD [CB 112 lo1] d st m1 c (SPD + 112)).
      all: first [ exact AOK | exact MC1 | exact FLO1 | exact DI | exact FC | exact RM1
                 | (right; split; [unfold SPD, S_DS_FRAME in *; lia|
                      split; [unfold SPD, S_DS_SAVES_OFF, S_DS_FRAME in *; lia|
                      split; [cbn [cells_size csize]; lia|
                      split; [unfold SPD, S_DS_FRAME in *; clear - A16; lia| exists (Z_to_bv 64 0); exact HN1]]]])
                 | (cbn [cells_size csize]; unfold SPD, S_DS_FRAME in *; lia)
                 | (unfold SPD, S_DS_FRAME; clear - A16; lia)
                 | (unfold SPD; lia)
                 | (unfold ARM_STACK_S in *; lia)
                 | (unfold ZI_TICKS_S, ARM_TICKS_MAX in *; lia)
                 | (unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia)
                 | exact (proj2 (proj2 XK1))
                 | (unfold GzCloseM.GZCLOSE_TICKS_S; unfold ARM_TICKS_MAX in RM2; clear - RM2; lia)
                 ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & c2 & pv & -> & FC2 & MC2 & FLO2
                     & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even S18_RA_WI) by (unfold S18_RA_WI; cbn; lia).
    destruct (HNC ltac:(unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as (w2 & HN2 & HNV).
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & C6B2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2
                       & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2).
     
    assert (FHI2 : rw_cells psegsS m2 (SPD + 120) [CB 112 hi1]).
    { eapply (rw_cells_presS_keep18 F (hnWinOS_i F (SPD + 112)) m1 m2); [exact FHI1| exact PR2| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
      intros a Ha [X|[_ X]]; [unfold winVS, S_V_OFF in X; cbn in Ha; unfold SPD, S_DS_FRAME in *; lia| cbn in Ha; lia]. }
    assert (SVC2 : rw_cells psegsS m2 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_presS_keep18 F (hnWinOS_i F (SPD + 112)) m1 m2); [exact SVC1| exact PR2| subst SPD; unfold S_DS_SAVES_OFF; lia|
        rewrite cs_mapC8_18, LSV; unfold S_DS_FRAME, S_TR_FRAME, S_DS_SAVES_OFF in *; lia|].
      rewrite cs_mapC8_18, LSV. intros a Ha [X|[_ X]]; [unfold winVS, S_V_OFF in X; unfold SPD, S_DS_FRAME, S_DS_SAVES_OFF in *; lia|
        unfold S_DS_SAVES_OFF in *; lia]. }
    assert (PR12 : presS F (winArmS F) m1 m2).
    { eapply presS_mono18; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; unfold winDS, S_DS_SAVES_OFF; subst SPD; lia]. }
    assert (PR02 : presS F (winArmS F) m m2) by (eapply PA_fr_lib.presS_trans; [exact PR01| exact PR12]).
    assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| vm_compute; discriminate]).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s18_w1 _ pv m2 FR2 fc2); [exact PVR| |].
    -  
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done.
      assert (LB2 : rw_cells psegsS m2 SPD ([] ++ [CB 112 lo1; C8 w2; CB 112 hi1] ++ [])).
      { cbn [app]. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact FLO2|]. cbn [cells_size csize].
        change (Z.of_nat 112) with 112. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact HN2|]. cbn [cells_size csize].
        change (Z.of_nat 8) with 8. replace (SPD + 112 + 8) with (SPD + 120) by lia. exact FHI2. }
      pose proof (rw_cells_merge psegsS m2 _ [] _ [] LB2) as LB2'. cbn [app cells_size csize Nat.add] in LB2'.
      unfold arm_postS. cbv beta iota.
      exists (Z_to_bv 64 S18_RA_WI), u0, u1, u2, (Z_to_bv 64 (ac_sp F + S_V_OFF)), (Z_to_bv 64 pv), q1, q2, q3, q4, q5, q6, q7,
        s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, u3, u4, u5, u6, FR2, fc2, m2.
      eexists.
      split; [unfold wz; reflexivity|].
      split; [exact FC2|].
      split; [unfold DSL_SKIP; lia|].
      split; [exists c2; exact MC2|].
      split; [exact SVC2|].
      split; [exact LB2'|].
      split; [exact PR02|].
      exact AF2.
    -  
      intros PNZ.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbn beta iota in HNV. subst w2.
      apply evt_done. cbn beta iota zeta.
      assert (FRA2 : rw_cells psegsS m2 SPD (fr18 lo1 (Z_to_bv 64 hnv) hi1 sv)).
      { unfold fr18.
        change (CB 112 lo1 :: C8 (Z_to_bv 64 hnv) :: CB 112 hi1 :: map C8 sv)
          with ([CB 112 lo1] ++ [C8 (Z_to_bv 64 hnv)] ++ [CB 112 hi1] ++ map C8 sv).
        apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact FLO2|]. cbn [cells_size csize Nat.add]. change (Z.of_nat 112) with 112.
        apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact HN2|]. cbn [cells_size csize Nat.add]. change (Z.of_nat 8) with 8.
        apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [replace (SPD + 112 + 8) with (SPD + 120) by lia; exact FHI2|].
        cbn [cells_size csize Nat.add]. change (Z.of_nat 112) with 112.
        replace (SPD + 112 + 8 + 112) with (SPD + S_DS_SAVES_OFF) by (unfold S_DS_SAVES_OFF; lia). exact SVC2. }
      pose proof (fr18_size lo1 (Z_to_bv 64 hnv) hi1 sv LSV) as FSZ.
      clear LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 C6B2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2.
      destruct (proj1 (MemInvSc_NL librep hp F d2 st2 m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
      assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
      assert (MF2' : mf 16 d d2) by (unfold GzCloseM.GZCLOSE_TICKS_S in MF2; exact MF2).
      assert (L4 : (4 <= length LA2)%nat).
      { pose proof NL2 as (_ & _ & _ & _ & SCRn & _).
        destruct SCRn as (_ & _ & _ & _ & LA0' & sp1 & sp2 & sp3 & sp4 & sA1 & sA2 & sA3 & sA4 & sj1 & sj2 & sj3 & ELA' & _).
        rewrite ELA', length_app. cbn [length]. lia. }
      assert (ABO2 : arena_blocks_of d2 LA2) by (eapply PA_fr_lib.arena_chain_blocks_of; exact (nl_chain18 hp _ _ _ _ _ _ _ _ NL2)).
      change SIZEOF_gz_header with (Z.to_N 80).
      eapply (zal18 F d2 st2 m2 c2 LA2 LBL2 80 (fr18 lo1 (Z_to_bv 64 hnv) hi1 sv));
        [exact AOK| exact NL2| exact LR2| exact FRA2| exact FSZ| lia| exact FC2| |].
      +  
        intros st3 m3 k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 NL3 LR3 FRA3 PRV3 RP3.
        cbv beta. cbn [negb]. apply implMD_ret.
        rewrite (ret_pc_even S18_RA_ZH) by (unfold S18_RA_ZH; cbn; lia).
        eapply (s18_w2 _ 0 m3 FR2 fc2); [lia| | intros X; exfalso; apply X; reflexivity].
        intros _. apply evt_done.
        eapply exit18; [exact FC2| unfold DSL_SKIP; lia| | exact FRA3| | exact AF2].
        * exists c2. apply (proj2 (MemInvSc_NL librep hp F d2 st3 m3 c2)). exists LA2, LBL2. split; [exact NL3| exact LR3].
        * eapply PA_fr_lib.presS_trans; [exact PR02| eapply presS_mono18; [| exact PRV3]; intros a X; left; exact X].
      +  
        intros st3 m3 pH Ahd k0 k1 k2 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 k6 RBR3 LIVE3 NL3 LR3 LRo3 FRA3 PRV3 RP3 ZB3.
        cbv beta. cbn [negb].
        pose proof RBR3 as (BH1 & BH2 & BH3 & BH4 & BH5).
        set (hb := (pH, Ahd, 16 + 80)) in *.
        assert (EHB : blk_addr hb = Ahd /\ blk_size hb = 96) by (unfold hb; split; reflexivity).
        pose proof (nl_heap18 hp _ _ _ _ _ _ _ _ NL3) as HP3.
        assert (NH : ~ In hb LA2) by (intros X; exact (head_ne18 _ _ _ _ _ _ _ HP3 X eq_refl)).
        pose proof (pin_arena librep LA2 d2 m3 (zgrant d2 pH (16 + 80)) (pws c2) LA2 LBL2 d2 pH Ahd (16 + 80)
                      eq_refl eq_refl eq_refl eq_refl (pin_open librep m3 d2 (pws c2) LA2 LBL2 LRo3)) as PIN3.
        assert (DI3 : dinv (zgrant d2 pH (16 + 80))) by (apply zgrant_dinv18; [exact DI2| lia| exact LIVE3]).
        assert (MF3 : mf 16 d (zgrant d2 pH (16 + 80))) by (eapply mf_plus0_18; [exact MF2'| apply zgrant_mf18; exact PC2| lia]).
        assert (PC3 : d_pc (zgrant d2 pH (16 + 80)) <= d_fe (zgrant d2 pH (16 + 80))) by exact PC2.
        assert (PR03 : presS F (winArmS F) m m3).
        { eapply PA_fr_lib.presS_trans; [exact PR02| eapply presS_mono18; [| exact PRV3]; intros a X; left; exact X]. }
        apply PA_fr_lib.implM_prefix'.
        rewrite (ret_pc_even S18_RA_ZH) by (unfold S18_RA_ZH; cbn; lia).
        eapply (s18_w2 _ (Ahd + 16) m3 FR2 fc2); [lia| intros X; exfalso; lia|].
        intros _. apply evt_done.
        eapply (reads18 F (zgrant d2 pH (16 + 80)) st3 m3 (zgrow_c c2 Ahd (16 + 80)) (hb :: LA2) LBL2);
          [exact AOK| exact NL3| exact LR3|].
        intros m6 d6 c6 ua ub uc r11 r12 r13 r14 UA UB UC NL6 LR6 PWS6 AR6 KP6 PS6 MU36 WM36.
        assert (WB36 : PA_fr_lib.wbelow [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] (ac_lo F) (ac_sp F + S_V_OFF + 648)).
        { unfold PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *; lia. }
        assert (FRA6 : rw_cells psegsS m6 SPD (fr18 lo1 (Z_to_bv 64 hnv) hi1 sv)).
        { eapply rw_cells_transport; [exact FRA3| exact MU36| exact WM36|]. rewrite FSZ. cbn [disjoint_from].
          split; [| exact I]. unfold SPD, S_DS_FRAME, S_V_OFF. lia. }
        assert (HZ6 : rw_cells psegsS m6 (Ahd + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]).
        { eapply rw_cells_transport; [exact ZB3| exact MU36| exact WM36|]. change (Z.of_nat (cells_size [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))])) with 80.
          cbn [disjoint_from]. split; [| exact I]. unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *. clear - BH4 ALO ALS AL. lia. }
        pose proof KP6 as (K6P & K6C & K6FE & K6H & K6T & K6A & K6B & _).
        assert (PIN6 : librepPin librep LA2 d2 m6 d6 (pws c6) (hb :: LA2) LBL2).
        { rewrite PWS6. apply (pin_vm librep LA2 d2 m6 (zgrant d2 pH (16 + 80))); [| exact K6H| exact K6T| exact K6B| exact K6A].
          eapply (pin_frame librep LA2 d2 LR_FRAME m3 m6); [exact PIN3| | eapply PA_fr_lib.arena_chain_blocks_of; exact (nl_chain18 hp _ _ _ _ _ _ _ _ NL3)].
          exact (frame_stack18 F st3 m3 m6 (hb :: LA2) LBL2 _ _ AOK HP3 MU36 WB36). }
        assert (DI6 : dinv d6) by exact (PA_model.prstep_dinv _ _ PS6 PC3 DI3).
        assert (MF6 : mf 16 d d6) by (eapply mf_plus0_18; [exact MF3| exact (PA_model.prstep_mf _ _ PS6 PC3)| lia]).
        assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ MF6); pose proof (mf_fe _ _ _ MF6); lia).
        assert (PR06 : presS F (winArmS F) m m6).
        { eapply PA_fr_lib.presS_trans; [exact PR03|].
          eapply (presS_store18 F st3 (hb :: LA2 ++ LBL2) m3 m6 (winArmS F) (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
            [exact HP3| exact AOK| unfold S_DS_FRAME, S_V_OFF; lia| exact MU36| exact WM36|].
          intros a Ha. left. unfold winVS. clear - Ha. lia. }
        cbv beta.
         
        eapply (optE18 F d6 st3 m6 c6 _ LBL2 (fr18 lo1 (Z_to_bv 64 hnv) hi1 sv) (ua mod 257) uc);
          [exact AOK| exact NL6| exact LR6| exact FRA6| exact FSZ| exact UC| pose proof (Z.mod_pos_bound ua 257 ltac:(lia)); lia| exact FC2|].
        intros eok d7 st7 m7 c7 LA7 pe e1 e5 e6 e7 e10 e11 e12 e13 e14 e15 e16 e17 e28 e29 e30 e31
               NL7 LR7 FRA7 PRV7 FRL7 BKT7 EF7 ET7 PER7.
        assert (S7 : exists eb : block, librepPin librep LA2 d2 m7 d7 (pws c7) LA7 LBL2 /\ dinv d7 /\ mf 16 d d7
                   /\ (forall x, In x (hb :: LA2) -> In x LA7) /\ pws c7 = pws c6 /\ d_h d7 = d_h d6
                   /\ (eok = true -> LA7 = eb :: hb :: LA2 /\ pe = blk_addr eb + 16 /\ blk_size eb = 16 + ua mod 257
                        /\ rw_cells psegsS m7 pe [CB (Z.to_nat (ua mod 257)) (repeat (Z_to_bv 8 0) (Z.to_nat (ua mod 257)))] /\ ua mod 257 <> 0 /\ 0 < pe)
                   /\ (eok = false -> pe = 0)).
        { pose proof (pin_frame librep LA2 d2 LR_FRAME m6 m7 d6 (pws c6) (hb :: LA2) LBL2 PIN6 FRL7
                        ltac:(eapply PA_fr_lib.arena_chain_blocks_of; exact (nl_chain18 hp _ _ _ _ _ _ _ _ NL6))) as PIN67.
          destruct eok.
          - destruct (ET7 eq_refl) as (p & A & -> & -> & -> & -> & RBR & LIVE & ZB & EN).
            exists (p, A, 16 + ua mod 257).
            split; [exact (pin_arena librep LA2 d2 m7 (zgrant d6 p (16 + ua mod 257)) (pws c6) (hb :: LA2) LBL2 d6 p A (16 + ua mod 257) eq_refl eq_refl eq_refl eq_refl PIN67)|].
            split; [apply zgrant_dinv18; [exact DI6| pose proof (Z.mod_pos_bound ua 257 ltac:(lia)); lia| exact LIVE]|].
            split; [eapply mf_plus0_18; [exact MF6| apply zgrant_mf18; exact PC6| lia]|].
            split; [intros x Hx; right; exact Hx|]. split; [reflexivity|]. split; [reflexivity|].
            split; [intros _; split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [exact ZB| split; [exact EN| destruct RBR as [RB1 _]; lia]]]]]|].
            intros X; discriminate X.
          - destruct (EF7 eq_refl) as (-> & -> & -> & ->). exists hb.
            split; [exact PIN67|]. split; [exact DI6|]. split; [exact MF6|]. split; [intros x Hx; exact Hx|].
            split; [reflexivity|]. split; [reflexivity|]. split; [intros X; discriminate X| intros _; reflexivity]. }
        destruct S7 as (eb & PIN7 & DI7 & MF7 & INC7 & PWS7 & DH7 & EBT & EBF).
        assert (PC7 : d_pc d7 <= d_fe d7) by (pose proof (mf_pc _ _ _ MF7); pose proof (mf_fe _ _ _ MF7); lia).
        assert (HZ7 : rw_cells psegsS m7 (Ahd + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]).
        { apply (BKT7 _ _ HZ6). exists hb. split; [left; reflexivity|]. pose proof EHB.
          change (Z.of_nat (cells_size [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))])) with 80. lia. }
        assert (PR07 : presS F (winArmS F) m m7).
        { eapply PA_fr_lib.presS_trans; [exact PR06| eapply presS_mono18; [| exact PRV7]; intros a X; left; exact X]. }
        cbv beta.
         
        eapply (optN18 F d7 st7 m7 c7 LA7 LBL2 (fr18 lo1 (Z_to_bv 64 hnv) hi1 sv) (ub mod 129) uc);
          [exact AOK| exact NL7| exact LR7| exact FRA7| exact FSZ| exact UC| pose proof (Z.mod_pos_bound ub 129 ltac:(lia)); lia| exact FC2|].
        intros nok d8 st8 m8 c8 LA8 pn n1 n5 n6 n7 n10 n11 n12 n13 n14 n15 n16 n17 n28 n29 n30 n31
               NL8 LR8 FRA8 PRV8 FRL8 BKT8 NF8 NT8 PNR8.
        assert (S8 : exists nb : block, librepPin librep LA2 d2 m8 d8 (pws c8) LA8 LBL2 /\ dinv d8 /\ mf 16 d d8
                   /\ (forall x, In x LA7 -> In x LA8) /\ pws c8 = pws c7 /\ d_h d8 = d_h d7
                   /\ (nok = true -> LA8 = nb :: LA7 /\ pn = blk_addr nb + 16 /\ blk_size nb = 16 + ub mod 129
                        /\ rw_cells psegsS m8 pn [CB (Z.to_nat (ub mod 129)) (repeat (Z_to_bv 8 0) (Z.to_nat (ub mod 129)))] /\ ub mod 129 <> 0 /\ 0 < pn)
                   /\ (nok = false -> pn = 0)).
        { pose proof (pin_frame librep LA2 d2 LR_FRAME m7 m8 d7 (pws c7) LA7 LBL2 PIN7 FRL8
                        ltac:(eapply PA_fr_lib.arena_chain_blocks_of; exact (nl_chain18 hp _ _ _ _ _ _ _ _ NL7))) as PIN78.
          destruct nok.
          - destruct (NT8 eq_refl) as (p & A & -> & -> & -> & -> & RBR & LIVE & ZB & EN).
            exists (p, A, 16 + ub mod 129).
            split; [exact (pin_arena librep LA2 d2 m8 (zgrant d7 p (16 + ub mod 129)) (pws c7) LA7 LBL2 d7 p A (16 + ub mod 129) eq_refl eq_refl eq_refl eq_refl PIN78)|].
            split; [apply zgrant_dinv18; [exact DI7| pose proof (Z.mod_pos_bound ub 129 ltac:(lia)); lia| exact LIVE]|].
            split; [eapply mf_plus0_18; [exact MF7| apply zgrant_mf18; exact PC7| lia]|].
            split; [intros x Hx; right; exact Hx|]. split; [reflexivity|]. split; [reflexivity|].
            split; [intros _; split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [exact ZB| split; [exact EN| destruct RBR as [RB1 _]; lia]]]]]|].
            intros X; discriminate X.
          - destruct (NF8 eq_refl) as (-> & -> & -> & ->). exists hb.
            split; [exact PIN78|]. split; [exact DI7|]. split; [exact MF7|]. split; [intros x Hx; exact Hx|].
            split; [reflexivity|]. split; [reflexivity|]. split; [intros X; discriminate X| intros _; reflexivity]. }
        destruct S8 as (nb & PIN8 & DI8 & MF8 & INC8 & PWS8 & DH8 & NBT & NBF).
        assert (PC8 : d_pc d8 <= d_fe d8) by (pose proof (mf_pc _ _ _ MF8); pose proof (mf_fe _ _ _ MF8); lia).
        assert (HZ8 : rw_cells psegsS m8 (Ahd + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]).
        { apply (BKT8 _ _ HZ7). exists hb. split; [apply INC7; left; reflexivity|]. pose proof EHB.
          change (Z.of_nat (cells_size [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))])) with 80. lia. }
        assert (EZ8 : eok = true -> rw_cells psegsS m8 pe [CB (Z.to_nat (ua mod 257)) (repeat (Z_to_bv 8 0) (Z.to_nat (ua mod 257)))]).
        { intros E. destruct (EBT E) as (ELA7 & EPE & EBS & EZ & _). apply (BKT8 _ _ EZ). exists eb.
          split; [rewrite ELA7; left; reflexivity|]. rewrite EPE, EBS.
          cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (pose proof (Z.mod_pos_bound ua 257 ltac:(lia)); lia). lia. }
        assert (PR08 : presS F (winArmS F) m m8).
        { eapply PA_fr_lib.presS_trans; [exact PR07| eapply presS_mono18; [| exact PRV8]; intros a X; left; exact X]. }
        cbv beta.
         
        eapply (optC18 F d8 st8 m8 c8 LA8 LBL2 (fr18 lo1 (Z_to_bv 64 hnv) hi1 sv) (uc mod 129));
          [exact AOK| exact NL8| exact LR8| exact FRA8| exact FSZ| pose proof (Z.mod_pos_bound uc 129 ltac:(lia)); lia| exact FC2|].
        intros cok d9 st9 m9 c9 LA9 pc c1' c5 c6' c7' c10 c11 c12 c13 c14 c15 c16 c17 c28 c29 c30 c31
               NL9 LR9 FRA9 PRV9 FRL9 BKT9 CF9 CT9 PCR9.
        assert (S9 : exists cb : block, librepPin librep LA2 d2 m9 d9 (pws c9) LA9 LBL2 /\ dinv d9 /\ mf 16 d d9
                   /\ (forall x, In x LA8 -> In x LA9) /\ pws c9 = pws c8 /\ d_h d9 = d_h d8
                   /\ (cok = true -> LA9 = cb :: LA8 /\ pc = blk_addr cb + 16 /\ blk_size cb = 16 + uc mod 129
                        /\ rw_cells psegsS m9 pc [CB (Z.to_nat (uc mod 129)) (repeat (Z_to_bv 8 0) (Z.to_nat (uc mod 129)))] /\ uc mod 129 <> 0 /\ 0 < pc)
                   /\ (cok = false -> pc = 0)).
        { pose proof (pin_frame librep LA2 d2 LR_FRAME m8 m9 d8 (pws c8) LA8 LBL2 PIN8 FRL9
                        ltac:(eapply PA_fr_lib.arena_chain_blocks_of; exact (nl_chain18 hp _ _ _ _ _ _ _ _ NL8))) as PIN89.
          destruct cok.
          - destruct (CT9 eq_refl) as (p & A & -> & -> & -> & -> & RBR & LIVE & ZB & EN).
            exists (p, A, 16 + uc mod 129).
            split; [exact (pin_arena librep LA2 d2 m9 (zgrant d8 p (16 + uc mod 129)) (pws c8) LA8 LBL2 d8 p A (16 + uc mod 129) eq_refl eq_refl eq_refl eq_refl PIN89)|].
            split; [apply zgrant_dinv18; [exact DI8| pose proof (Z.mod_pos_bound uc 129 ltac:(lia)); lia| exact LIVE]|].
            split; [eapply mf_plus0_18; [exact MF8| apply zgrant_mf18; exact PC8| lia]|].
            split; [intros x Hx; right; exact Hx|]. split; [reflexivity|]. split; [reflexivity|].
            split; [intros _; split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [exact ZB| split; [exact EN| destruct RBR as [RB1 _]; lia]]]]]|].
            intros X; discriminate X.
          - destruct (CF9 eq_refl) as (-> & -> & -> & ->). exists hb.
            split; [exact PIN89|]. split; [exact DI8|]. split; [exact MF8|]. split; [intros x Hx; exact Hx|].
            split; [reflexivity|]. split; [reflexivity|]. split; [intros X; discriminate X| intros _; reflexivity]. }
        destruct S9 as (cb & PIN9 & DI9 & MF9 & INC9 & PWS9 & DH9 & CBT & CBF).
        assert (HZ9 : rw_cells psegsS m9 (Ahd + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]).
        { apply (BKT9 _ _ HZ8). exists hb. split; [apply INC8, INC7; left; reflexivity|]. pose proof EHB.
          change (Z.of_nat (cells_size [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))])) with 80. lia. }
        assert (EZ9 : eok = true -> rw_cells psegsS m9 pe [CB (Z.to_nat (ua mod 257)) (repeat (Z_to_bv 8 0) (Z.to_nat (ua mod 257)))]).
        { intros E. destruct (EBT E) as (ELA7 & EPE & EBS & _ & _). apply (BKT9 _ _ (EZ8 E)). exists eb.
          split; [apply INC8; rewrite ELA7; left; reflexivity|]. rewrite EPE, EBS.
          cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (pose proof (Z.mod_pos_bound ua 257 ltac:(lia)); lia). lia. }
        assert (NZ9 : nok = true -> rw_cells psegsS m9 pn [CB (Z.to_nat (ub mod 129)) (repeat (Z_to_bv 8 0) (Z.to_nat (ub mod 129)))]).
        { intros E. destruct (NBT E) as (ELA8 & EPN & NBS & NZ & _). apply (BKT9 _ _ NZ). exists nb.
          split; [rewrite ELA8; left; reflexivity|]. rewrite EPN, NBS.
          cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (pose proof (Z.mod_pos_bound ub 129 ltac:(lia)); lia). lia. }
        assert (PR09 : presS F (winArmS F) m m9).
        { eapply PA_fr_lib.presS_trans; [exact PR08| eapply presS_mono18; [| exact PRV9]; intros a X; left; exact X]. }
        cbv beta.
         
        cbv zeta.
        lazymatch goal with |- implM _ (bindD (ZArmsGen.hd_new ?G) _ _) _ _ _ => set (g := G) end.
        apply implMD_hd_new18. cbv beta.
        apply implMD_ib_put18. cbv beta.
        destruct (InflateApi2.inflateGetHeader_m ist (zt_next_hid (d_t d9)) g) as [[ist' rcv] h'] eqn:EGH.
        cbv beta iota.
        apply implMD_hd_put18. cbv beta.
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
        apply PA_fr_lib.implM_prefix'.
        eapply (s18_w11g _ (Ahd + 16) pv pe pn pc (ua mod 257) (ub mod 129) (uc mod 129) m9 FR2 fc2);
          [lia| pose proof (@ATOP_hi rc); lia| lia| exact PER7| exact PNR8| exact PCR9| lia| lia| lia
          | exact (nl_mem_inv18 hp _ _ _ _ _ _ _ _ NL9)| exact HZ9|].
        intros m10 emx nmx cmx EEX ENX ECX HC10 MU10 WM10 MI10.
         
        destruct PIN9 as (pre & ELA & EAR & EH & ET & EB & LRb). subst LA9.
        pose proof (nl_heap18 hp _ _ _ _ _ _ _ _ NL9) as HP9.
        assert (HB9 : In hb (pre ++ LA2)) by (apply INC9, INC8, INC7; left; reflexivity).
        assert (HBpre : In hb pre) by (apply in_app_or in HB9; destruct HB9 as [X|X]; [exact X| exfalso; exact (NH X)]).
        assert (HBL9 : In hb (ac_lb F ++ (pre ++ LA2) ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; exact HB9).
        pose proof (minvnl_blkstore18 hp F d9 st9 m9 m10 c9 (pre ++ LA2) LBL2 _ hb (Ahd + 16) (Ahd + 16 + 80) AOK NL9 HB9 (proj2 EHB)
                      ltac:(rewrite (proj1 EHB); lia) ltac:(rewrite (proj1 EHB); lia) ltac:(lia) MU10 WM10 MI10) as NL10.
        pose proof (lr_blkstore18 F st9 m9 m10 d2 (pws c9) pre LA2 LBL2 hb (Ahd + 16) (Ahd + 16 + 80) AOK LRb HP9 ABO2 HBpre (proj2 EHB)
                      ltac:(rewrite (proj1 EHB); lia) ltac:(rewrite (proj1 EHB); lia) MU10) as LRb10.
        assert (FRA10 : rw_cells psegsS m10 SPD (fr18 lo1 (Z_to_bv 64 hnv) hi1 sv)).
        { eapply rw_cells_transport; [exact FRA9| exact MU10| exact WM10|]. rewrite FSZ. cbn [disjoint_from]. split; [| exact I].
          unfold SPD, ARM_STACK_S, S_DS_FRAME in *. clear - BH4 ALO ALS AL. lia. }
        assert (PRH : presS F (winArmS F) m9 m10).
        { eapply (presS_blk18 F st9 ((pre ++ LA2) ++ LBL2) hb m9 m10 (winArmS F) (Ahd + 16) 80);
            [exact AOK| exact HP9| apply in_or_app; left; exact HB9| rewrite (proj1 EHB); lia| rewrite (proj1 EHB), (proj2 EHB); lia
            | exact MU10| exact WM10]. }
         
        assert (EBF10 : eok = true -> In eb pre /\ pe = blk_addr eb + 16 /\ blk_size eb = 16 + ua mod 257
                          /\ rw_cells psegsS m10 pe [CB (Z.to_nat (ua mod 257)) (repeat (Z_to_bv 8 0) (Z.to_nat (ua mod 257)))]
                          /\ eb <> hb).
        { intros E. destruct (EBT E) as (ELA7 & EPE & EBS & _ & _ & _).
          pose proof (nl_heap18 hp _ _ _ _ _ _ _ _ NL7) as HP7. rewrite ELA7 in HP7.
          assert (NEH : eb <> hb) by exact (head_ne18 _ _ _ _ _ _ _ HP7 (or_introl eq_refl)).
          assert (EB9 : In eb (pre ++ LA2)) by (apply INC9, INC8; rewrite ELA7; left; reflexivity).
          split; [apply in_app_or in EB9; destruct EB9 as [X|X]; [exact X| exfalso; exact (head_ne18 _ _ _ _ _ _ _ HP7 (or_intror X) eq_refl)]|].
          split; [exact EPE|]. split; [exact EBS|]. split; [| exact NEH].
          eapply (blk_keep18 st9 _ m9 m10 hb eb (Ahd + 16) (Ahd + 16 + 80)); [exact HP9| exact HBL9| apply in_or_app; right; apply in_or_app; left; exact EB9
            | exact NEH| rewrite (proj1 EHB); clear; lia| rewrite (proj1 EHB), (proj2 EHB); clear; lia| exact MU10| exact WM10| rewrite EPE; clear; lia
            | rewrite EPE, EBS; cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by (clear - UAB UBB UCB; lia); clear; lia| exact (EZ9 E)]. }
        assert (NBF10 : nok = true -> In nb pre /\ pn = blk_addr nb + 16 /\ blk_size nb = 16 + ub mod 129
                          /\ rw_cells psegsS m10 pn [CB (Z.to_nat (ub mod 129)) (repeat (Z_to_bv 8 0) (Z.to_nat (ub mod 129)))]
                          /\ nb <> hb /\ (eok = true -> nb <> eb)).
        { intros E. destruct (NBT E) as (ELA8 & EPN & NBS & _ & _ & _).
          pose proof (nl_heap18 hp _ _ _ _ _ _ _ _ NL8) as HP8. rewrite ELA8 in HP8.
          assert (NEH : nb <> hb) by exact (head_ne18 _ _ _ _ _ _ _ HP8 (INC7 _ (or_introl eq_refl))).
          assert (NB9 : In nb (pre ++ LA2)) by (apply INC9; rewrite ELA8; left; reflexivity).
          split; [apply in_app_or in NB9; destruct NB9 as [X|X]; [exact X| exfalso; exact (head_ne18 _ _ _ _ _ _ _ HP8 (INC7 _ (or_intror X)) eq_refl)]|].
          split; [exact EPN|]. split; [exact NBS|]. split; [| split; [exact NEH|]].
          - eapply (blk_keep18 st9 _ m9 m10 hb nb (Ahd + 16) (Ahd + 16 + 80)); [exact HP9| exact HBL9| apply in_or_app; right; apply in_or_app; left; exact NB9
              | exact NEH| rewrite (proj1 EHB); clear; lia| rewrite (proj1 EHB), (proj2 EHB); clear; lia| exact MU10| exact WM10| rewrite EPN; clear; lia
              | rewrite EPN, NBS; cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by (clear - UAB UBB UCB; lia); clear; lia| exact (NZ9 E)].
          - intros E'. destruct (EBT E') as (ELA7 & _). apply (head_ne18 _ _ _ _ _ _ _ HP8). rewrite ELA7. left. reflexivity. }
        assert (CBF10 : cok = true -> In cb pre /\ pc = blk_addr cb + 16 /\ blk_size cb = 16 + uc mod 129
                          /\ rw_cells psegsS m10 pc [CB (Z.to_nat (uc mod 129)) (repeat (Z_to_bv 8 0) (Z.to_nat (uc mod 129)))]
                          /\ cb <> hb /\ (eok = true -> cb <> eb) /\ (nok = true -> cb <> nb)).
        { intros E. destruct (CBT E) as (ELA9 & EPC & CBS & CZ & _ & _).
          assert (HP9' : RHEAP st9 (ac_lb F ++ (cb :: LA8) ++ LBL2) m9) by (rewrite <- ELA9; exact HP9).
          assert (NEH : cb <> hb) by exact (head_ne18 _ _ _ _ _ _ _ HP9' (INC8 _ (INC7 _ (or_introl eq_refl)))).
          assert (CB9 : In cb (pre ++ LA2)) by (rewrite ELA9; left; reflexivity).
          split; [apply in_app_or in CB9; destruct CB9 as [X|X]; [exact X| exfalso; exact (head_ne18 _ _ _ _ _ _ _ HP9' (INC8 _ (INC7 _ (or_intror X))) eq_refl)]|].
          split; [exact EPC|]. split; [exact CBS|]. split; [| split; [exact NEH| split]].
          - eapply (blk_keep18 st9 _ m9 m10 hb cb (Ahd + 16) (Ahd + 16 + 80)); [exact HP9| exact HBL9| apply in_or_app; right; apply in_or_app; left; exact CB9
              | exact NEH| rewrite (proj1 EHB); clear; lia| rewrite (proj1 EHB), (proj2 EHB); clear; lia| exact MU10| exact WM10| rewrite EPC; clear; lia
              | rewrite EPC, CBS; cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by (clear - UAB UBB UCB; lia); clear; lia| exact CZ].
          - intros E'. destruct (EBT E') as (ELA7 & _). apply (head_ne18 _ _ _ _ _ _ _ HP9'). apply INC8. rewrite ELA7. left. reflexivity.
          - intros E'. destruct (NBT E') as (ELA8 & _). apply (head_ne18 _ _ _ _ _ _ _ HP9'). rewrite ELA8. left. reflexivity. }
         
        assert (EMX : emx = (if eok then Z.of_N (Z.to_N (ua mod 257)) else 0)).
        { rewrite EEX. apply max_eq18; [intros E; destruct (EBT E) as (_ & _ & _ & _ & _ & X); exact X| exact EBF| lia]. }
        assert (NMX : nmx = (if nok then Z.of_N (Z.to_N (ub mod 129)) else 0)).
        { rewrite ENX. apply max_eq18; [intros E; destruct (NBT E) as (_ & _ & _ & _ & _ & X); exact X| exact NBF| lia]. }
        assert (CMX : cmx = (if cok then Z.of_N (Z.to_N (uc mod 129)) else 0)).
        { rewrite ECX. apply max_eq18; [intros E; destruct (CBT E) as (_ & _ & _ & _ & _ & X); exact X| exact CBF| lia]. }
        assert (REX : 0 <= emx < 257) by (rewrite EEX; destruct (pe =? 0); lia).
        assert (RNX : 0 <= nmx < 129) by (rewrite ENX; destruct (pn =? 0); lia).
        assert (RCX : 0 <= cmx < 129) by (rewrite ECX; destruct (pc =? 0); lia).
        rewrite <- EMX, <- NMX, <- CMX.
        assert (GE : gzh_extra_max g = emx) by (rewrite EMX; reflexivity).
        assert (GN : gzh_name_max g = nmx) by (rewrite NMX; reflexivity).
        assert (GC : gzh_comm_max g = cmx) by (rewrite CMX; reflexivity).
         
        rewrite <- PWSL9.
        pose proof NL10 as (V10 & REL10 & WF10 & CH10 & SCR10 & HP10 & C6B10 & AEF10 & SO10 & PAY10 & CFG10 & IB110 & IB210 & IB310 & ERR10
                            & UP10 & UR10 & SYS10 & SB10 & MEMI10 & ST10 & AUX10 & GZ10).
        eapply evt_cut.
        { eapply (IHS F SPD d9 d2 st9 m10 c9 LA2 pre LBL2 (fr18 lo1 (Z_to_bv 64 hnv) hi1 sv) g hb eb nb cb pe pn pc slot z ist hnv);
            [ exact LR_SLOT_INFHDR | exact LR_BLKS | exact LR_ZTINV | exact LR_HP_SOME | exact LR_HP_NZ | exact LR_ZSTRM | exact LR_ARENA
            | exact TREPFP | exact SLOTW | exact IHDRP | exact AOK
            | exact V10 | exact REL10 | exact WF10 | exact CH10 | exact SCR10 | exact HP10 | exact C6B10
            | exact EAR | exact EH | exact ET | exact EB | exact LRb10 | exact L4
            | exact AEF10 | exact SO10 | exact PAY10 | exact CFG10 | exact IB110 | exact IB210 | exact IB310 | exact ERR10 | exact UP10 | exact UR10
            | exact SYS10 | exact SB10 | exact MEMI10 | exact ST10 | exact AUX10 | exact GZ10
            | exact FRA10
            | rewrite FSZ; unfold SPD, S_DS_FRAME; clear; lia
            | unfold SPD, S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity
            | unfold SPD; clear; lia
            | unfold INFHDR_DEPTH_S, SPD, ARM_STACK_S, S_DS_FRAME in *; clear - ALS; lia
            | exact DI9 | exact SLT | rewrite EH; exact NTH | exact HBpre | exact (proj2 EHB)
            | rewrite (proj1 EHB); apply hdrO_of_hcells18; [reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|];
              rewrite GE, GN, GC; exact HC10
            | unfold hdr_fitsO; rewrite GE, GN, GC; unfold g; cbn [gzh_time gzh_extra_len gzh_text gzh_xflags gzh_os gzh_hcrc gzh_done];
              clear - REX RNX RCX; lia
            | reflexivity
            | apply max_ok18; [clear - UAB; lia| intros E; destruct (EBT E) as (_ & _ & _ & _ & X & _); exact X]
            | apply max_ok18; [clear - UBB; lia| intros E; destruct (NBT E) as (_ & _ & _ & _ & X & _); exact X]
            | apply max_ok18; [clear - UCB; lia| intros E; destruct (CBT E) as (_ & _ & _ & _ & X & _); exact X]
            | apply hbuf_ok18; [clear - UAB; lia| intros E; destruct (EBF10 E) as (X1 & X2 & X3 & X4 & _);
                                 exact (conj X1 (conj X2 (conj X3 X4)))| exact EBF]
            | apply hbuf_ok18; [clear - UBB; lia| intros E; destruct (NBF10 E) as (X1 & X2 & X3 & X4 & _);
                                 exact (conj X1 (conj X2 (conj X3 X4)))| exact NBF]
            | apply hbuf_ok18; [clear - UCB; lia| intros E; destruct (CBF10 E) as (X1 & X2 & X3 & X4 & _);
                                 exact (conj X1 (conj X2 (conj X3 X4)))| exact CBF]
            | unfold g; cbn [gzh_extra]; destruct eok; [intros _; exact (proj2 (proj2 (proj2 (proj2 (EBF10 eq_refl)))))| intros X; exfalso; apply X; reflexivity]
            | unfold g; cbn [gzh_extra gzh_name]; destruct nok; [intros _; destruct (NBF10 eq_refl) as (_ & _ & _ & _ & N1 & N2); split; [exact N1|];
                destruct eok; [intros _; exact (N2 eq_refl)| intros X; exfalso; apply X; reflexivity]| intros X; exfalso; apply X; reflexivity]
            | unfold g; cbn [gzh_extra gzh_name gzh_comment]; destruct cok;
                [intros _; destruct (CBF10 eq_refl) as (_ & _ & _ & _ & C1 & C2 & C3); split; [exact C1|]; split;
                   [destruct eok; [intros _; exact (C2 eq_refl)| intros X; exfalso; apply X; reflexivity]
                   |destruct nok; [intros _; exact (C3 eq_refl)| intros X; exfalso; apply X; reflexivity]]
                | intros X; exfalso; apply X; reflexivity]
            | unfold S18_RA_GH; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
            | exact FC2 ]. }
        cbv beta. intros ms11 PO11. unfold infhdr_postOS in PO11. rewrite ERC in PO11.
        destruct PO11 as (g0 & g1 & g2 & ga1 & ga2 & ga3 & ga4 & ga5 & ga6 & ga7 & g3 & g4 & g5 & g6 & fc11 & m11 & P & -> & FC11 & RCR
                          & LRFP & LRVP & PL & LAW & HID & MC11 & DI11 & FRA11 & PRV11).
        change (infhdr_hid d9 g) with (zt_next_hid (d_t d9)) in LAW.
        apply evt_done.
        rewrite (ret_pc_even S18_RA_GH) by (unfold S18_RA_GH; cbn; lia).
        assert (MF11 : mf 16 d (infhdr_d d9 g slot z ist hnv)) by (eapply mf_plus0_18; [exact MF9| exact (mf_infhdr_d18 _ _ _ g slot z ist hnv MF9)| lia]).
        assert (PR011 : presS F (winArmS F) m m11).
        { eapply PA_fr_lib.presS_trans; [exact PR09|]. eapply PA_fr_lib.presS_trans; [exact PRH|].
          eapply presS_mono18; [| exact PRV11]. intros a X; left; exact X. }
        eapply (note_tail18 F d m sv lo1 hi1 hnv P (infhdr_d d9 g slot z ist hnv) st9 m11 c9 (zt_next_hid (d_t d9)) (Ahd + 16) pe pn pc
                  emx nmx cmx rcv g);
          [ exact AOK | exact LSV | exact ROOM | exact LRFP | exact LRVP | exact PL | exact LAW | exact GE | exact GN | exact GC
          | exact MC11 | exact MF11 | exact FRA11 | exact PR011 | exact RCR | exact FC11 | lia | lia | lia
          | pose proof (@ATOP_hi rc); lia | exact PER7 | exact PNR8 | exact PCR9 ].
  Qed.

  Theorem S_A18_proof : S_A18.S_A18_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK18S BKK18S HPUT IHDRP IHS KILL LR_ARENA LR_BLKS LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_SLOT_INFHDR
              LR_VM LR_ZSTRM LR_ZTINV MALLOC NOTE SLOTW TREPFP TW WI Z18S ZAL.
    exact (S_A18_of_core infhdr_S).
  Qed.
End Arm18S.
