(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_u16_u64 PA_fr_lib PA_model P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A18_H.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A19_W S_A19_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A19.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import want_inf_site_stmtOS inflatePrime_sitePS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition fr19 (loc : list byte) (sv : list word) : list cell := CB 232 loc :: map C8 sv.

Section Arm19S.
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
  Variable hfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.
   
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_SLOT_INF : LR_SLOT_INF_lawS librep srep_inf trep tfp hfp.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawS librep.
   
  Hypothesis TW : towrite_stmt.
   
  Hypothesis KILL : KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT : hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
   
  Hypothesis Z19S : zstepS 19%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_prime raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK19S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 19%N.
  Hypothesis BKK19S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 19%N.
   
  Hypothesis WI : want_inf_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis IPS : inflatePrime_sitePS_stmt librep hp srep_inf trep tfp hfp.
  Hypothesis NOTE : note_siteGS_stmt.

   
  Check (arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 19%N : Prop).
  Check (S_A19.S_A19_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp : Prop).

   
  Lemma S_A19_of_core :
    arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 19%N ->
    S_A19.S_A19_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK19S BKK19S.
    intros CORE. unfold S_A19.S_A19_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 19%N
             CORE BK19S BKK19S).
  Qed.

   
  Lemma cs_mapC8_19 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
  Proof using. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

   
  Lemma presS_mono19 : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presS F W m m' -> presS F W' m m'.
  Proof using.
    intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
  Qed.

   
  Lemma presS_store19 : forall F st (L : list block) m m' (W : Z -> Prop) l h,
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

   
   
   
  Lemma fr19_size : forall loc (sv : list word), length sv = 13%nat -> Z.of_nat (cells_size (fr19 loc sv)) = S_DS_FRAME.
  Proof using. intros loc sv L. unfold fr19, S_DS_FRAME. cbn [cells_size csize]. rewrite cs_mapC8_19, L. reflexivity. Qed.

  Lemma fr19_join : forall (m : mem) A loc (sv : list word), rw_cells psegsS m A [CB 232 loc] ->
    rw_cells psegsS m (A + S_DS_SAVES_OFF) (map C8 sv) -> rw_cells psegsS m A (fr19 loc sv).
  Proof using.
    intros m A loc sv B S. unfold fr19. change (CB 232 loc :: map C8 sv) with ([CB 232 loc] ++ map C8 sv).
    apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact B| exact S].
  Qed.

   
  Lemma exit19 : forall F (d d' : DS) (m m' : mem) (sv : list word) (gp tp : word) (st' : PState) (rcv : Z) (loc : list byte)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
    frm0 fc' -> 0 <= rcv <= 2 -> MemInvS librep hp F d' st' m' ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME) (fr19 loc sv) ->
    presS F (winArmS F) m m' -> arm_frame d d' ->
    arm_postS librep hp F 19%N d m sv gp tp (rcv, d') st'
      (MS (mkR ra (wz (ac_sp F - S_DS_FRAME)) gp tp t0 t1 t2 s0 (wz rcv) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6) FR' (wz S_DEPI) fc' None m' (seg_rom psegsS)).
  Proof using.
    intros until fc'. intros FC RR MS FRM PR AF.
    unfold fr19 in FRM. change (CB 232 loc :: map C8 sv) with ([CB 232 loc] ++ map C8 sv) in FRM.
    pose proof (proj1 (rw_cells_app psegsS _ _ _ _) FRM) as [B1 SV].
    unfold arm_postS. cbv beta iota.
    exists ra, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR', fc', m', loc.
    split; [reflexivity|]. split; [exact FC|]. split; [exact RR|]. split; [exact MS|].
    split; [exact SV|]. split; [exact B1|]. split; [exact PR| exact AF].
  Qed.

   
  Lemma lr_stack19 : forall F st (m m' : mem) (d : DS) ps (LA LBL : list block) W hi,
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

   
   
   
   
  Lemma choice19 : forall F (d : DS) st (m : mem) c (LA LBL : list block) (pv : Z) (Q' : machine_state -> Prop)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    0 <= pv < 2^64 ->
    (forall (m1 : mem) (y11 y12 : word),
       MemInvScNL hp F (snd (A26D.u8D d)) st m1 (set_pc c (P_aflag.u8_pc c)) LA LBL
         (Z_to_bv 64 (DslZlibS.zt_errno (d_t (snd (A26D.u8D d))))) ->
       librep m1 (snd (A26D.u8D d)) (pws c) LA LBL ->
       PA_model.dkeep d (snd (A26D.u8D d)) -> PA_model.prstep d (snd (A26D.u8D d)) -> 0 <= fst (A26D.u8D d) < 256 ->
       munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m m1 -> wmono psegsS m m1 ->
       evt psegsS Q' (MS (mkR (Z_to_bv 64 S19_RA_U16) (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9
                            (Z_to_bv 64 (ac_sp F + S_V_OFF)) y11 y12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv)
                            (Z_to_bv 64 (fst (A26D.u8D d) mod 19 - 1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                       FR (Z_to_bv 64 S_DSL_U16) fc None m1 (seg_rom psegsS))) ->
    evt psegsS Q' (MS (mkR x1 (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 (Z_to_bv 64 pv)
                         x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    FR (Z_to_bv 64 S19_RA_WI) fc None m (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM.
    intros until x31. intros AOK NL LR PVR K.
    pose proof NL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (S_A18_H.u8_pre_of18 hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & F2 & Frest).
    assert (PB : u8ro psegsS m (mv_prog c) (to_bytes (d_prog d))) by (rewrite F1; unfold u8ro; exact PAY).
    pose proof PRE as (_ & _ & _ & _ & PLp & LEp & FEp & _ & _).
    destruct (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (EV & REL1 & WF1 & KP).
    pose proof (PA_model.u8D_prstep d) as PS.
    pose proof (P_aflag.u8_val_range c (to_bytes (d_prog d))) as U8R. rewrite <- EV in U8R.
    pose proof KP as (KP1 & KP2 & KP3 & KP4 & KP5 & KP6 & KP7 & KP8 & KP9 & _).
    pose proof S_A18_H.img_bounds18 as IMG.
    eapply (s19_w1 Q' (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) pv c (to_bytes (d_prog d)) m FR fc);
      [ clear - IMG AL ALO ALS; unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *; lia
      | clear - AAB AB47; unfold S_TR_FRAME, S_V_OFF in *; lia
      | exact V | exact WFC | exact MEMI | exact PB | exact PLp
      | rewrite F1, F2; clear - PTOP AL ALO ALS; unfold zlength, ARM_STACK_S, S_DS_FRAME, S_V_OFF in *; lia
      | exact LEp | exact FEp | exact PVR | ].
    cbv zeta. intros m1 y11 y12 V1 PB1 MU1 WM1 MI1.
    rewrite <- P_aflag.u8_pc_obyte in V1. rewrite <- P_aflag.u8_val_obyte, <- EV.
    assert (WB1 : PA_fr_lib.wbelow [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] (ac_lo F) (ac_sp F + S_V_OFF + 648)).
    { unfold PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *; lia. }
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [| exact I].
      unfold S_V_OFF. lia. }
    apply (K m1 y11 y12); [| | exact KP| exact PS| exact U8R| exact MU1| exact WM1].
    - eapply (S_A18_H.minvnl_reframe18 hp F d (snd (A26D.u8D d)) st m m1 _ c); [exact AOK| exact NL| exact MU1| exact WM1| exact WB1| exact MI1| exact ST1
        | exact V1| exact REL1| exact WF1| reflexivity| reflexivity| exact KP6| exact KP4| exact KP5| exact KP7| exact KP1| exact KP2| exact KP8| exact KP9
        | (unfold A26D.u8D; repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity)].
    - apply (LR_VM m1 d (snd (A26D.u8D d)) (pws c) LA LBL); [| exact KP4| exact KP5| exact KP7| exact KP6].
      eapply (lr_stack19 F st m m1 d (pws c) LA LBL _ (ac_sp F + S_V_OFF + 648)); [exact AOK| exact LR| exact HP| | exact MU1| exact WB1].
      eapply PA_fr_lib.arena_chain_blocks_of. exact CH.
  Qed.

   
  Lemma u16step19 : forall F (d : DS) st (m : mem) c (LA LBL : list block) (Q' : machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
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
    destruct (S_A18_H.u8_pre_of18 hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & Frest).
    assert (PB : u8ro psegsS m (mv_prog c) (to_bytes (d_prog d))) by (rewrite F1; unfold u8ro; exact PAY).
    assert (OP : P_u16_u64.opnd_pre (ac_sp F + S_V_OFF) c (to_bytes (d_prog d))).
    { pose proof PRE as (WFp & A8p & VPp & VBp & PLp & LEp & FEp & PPp & SEPp).
      refine (conj WFp (conj _ (conj VBp (conj PLp (conj LEp (conj FEp (conj _ SEPp))))))); lia. }
    destruct (S_A18_H.u16_sim18 hp (ac_pay F) (ac_cfg F) d c REL WF) as (EV & REL1 & WF1 & KP & PS).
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
    - eapply (S_A18_H.minvnl_reframe18 hp F d (snd (A26D.u16D d)) st m m1 _ c); [exact AOK| exact NL| exact MU1| exact WM1| exact WB1| exact MI1| exact ST1
        | exact V1| exact REL1| exact WF1| reflexivity| reflexivity| exact KP6| exact KP4| exact KP5| exact KP7| exact KP1| exact KP2| exact KP8| exact KP9
        | (unfold A26D.u16D, A26D.u8D; repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity)].
    - apply (LR_VM m1 d (snd (A26D.u16D d)) (pws c) LA LBL); [| exact KP4| exact KP5| exact KP7| exact KP6].
      eapply (lr_stack19 F st m m1 d (pws c) LA LBL _ (ac_sp F + S_V_OFF + 648)); [exact AOK| exact LR| exact HP| | exact MU1| exact WB1].
      eapply PA_fr_lib.arena_chain_blocks_of. exact CH.
  Qed.

   
   
   
  Lemma note_tail19 : forall F (d : DS) (m : mem) (sv : list word) (loc : list byte) (D : DS) (st : PState) (m5 : mem) (c : vmc)
      (bits value rcv : Z) (t0 t1 t2 x9 a1 a2 a3 a4 a5 a6 a7 x18 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> length sv = 13%nat -> arm_room d ->
    MemInvSc librep hp F D st m5 c -> mf 16 d D ->
    rw_cells psegsS m5 (ac_sp F - S_DS_FRAME) (fr19 loc sv) -> presS F (winArmS F) m m5 ->
    -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> -2^31 <= rcv < 2^31 -> frm0 fc ->
    implM psegsS (bindD (znote ps_so set_so_ps (prime_line19 bits value rcv)) (fun _ => ret (ZArmsD.rc_okZ rcv)) D) st
      (arm_postS librep hp F 19%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR (Z_to_bv 64 S19_RA_IPRIME) (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2
               (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7
               x18 (Z_to_bv 64 bits) (Z_to_bv 64 value) x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
          FR (Z_to_bv 64 S19_RA_IPRIME) fc None m5 (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM NOTE TW.
    intros until fc. intros AOK LSV ROOM MC MFD FRM PR BR VR RCR FC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    assert (SPDB : 0 <= ac_sp F - S_DS_FRAME <= 2^64) by (unfold ARM_STACK_S, S_DS_FRAME, S_TR_FRAME in *; clear - ALO ALS AL AAB AB47; lia).
    assert (SPD16 : (ac_sp F - S_DS_FRAME) mod 16 = 0) by (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity).
    pose proof (fr19_size loc sv LSV) as FSZ.
    assert (PCD : d_pc D <= d_fe D) by (pose proof (mf_pc _ _ _ MFD); pose proof (mf_fe _ _ _ MFD); lia).
    assert (OBD : d_out_bytes D + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MFD) as OBm. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. clear - OBm RM3. lia. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s19_w3 _ rcv m5 FR fc).
    apply evt_done.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - S_DS_FRAME) D st m5 c ZF_inf_prime_bits _
                [PA_i bits; PA_i value; PA_i rcv] S_FMT_IPRIME [] (fr19 loc sv));
        [ exact AOK | exact MC | exact FRM
        | rewrite FSZ; clear; unfold S_DS_FRAME; lia
        | exact SPD16
        | lia
        | unfold S_VNOTE_DEPTH, ARM_STACK_S, S_DS_FRAME in *; clear - ALS; lia
        | cbn [u64s map app]; apply bytes_at_nil; exact SPDB
        | vm_compute; reflexivity
        | cbn [app Pf_iface.args_static]; split; [apply S_A18_H.arg_i_of18; exact BR|]; split; [apply S_A18_H.arg_i_of18; exact VR|];
          split; [apply S_A18_H.arg_i_of18; exact RCR| exact I]
        | unfold prime_line19, nl; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp.U_zlines.zline_inf_prime; [exact BR| exact VR| exact RCR]
        | vm_compute; reflexivity
        | apply prime_line19_len
        | apply prime_line19_bytes
        | unfold zlength; cbn [length Z.of_nat]; unfold S_V_OFF, S_DS_FRAME; clear; lia
        | exact OBD
        | exact FC ]. }
    cbv beta. intros [] D1 st1 ms1 PO1.
    destruct PO1 as (o0 & o1 & o2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & o3 & o4 & o5 & o6 & FR1 & fc1 & m6 & -> & FC1 & ED1 & MC1
                     & FRM1 & PR1 & MU1 & WM1).
    cbn [snd] in ED1. subst D1. cbn [snd] in MC1.
    pose proof (prime_line19_len bits value rcv) as LL1.
    assert (MF1 : mf (16 + 1) d (PA_model.vnote_d true (prime_line19 bits value rcv) D)).
    { eapply mf_trans; [exact MFD| apply PA_model.vnote_d_mf; [clear - LL1; lia| exact PCD]| lia| lia]. }
    rewrite (ret_pc_even S19_RA_NOTE) by (unfold S19_RA_NOTE; cbn; lia).
     
    apply implMD_ret.
    eapply (s19_w4 _ rcv m6 FR1 fc1); [exact RCR|].
    apply evt_done.
    rewrite snez_rc_okZ19.
    eapply exit19; [exact FC1| unfold ZArmsD.rc_okZ, DSL_OK, DSL_LIBERR; destruct (rcv =? Z_OK); lia| | exact FRM1| |].
    - eexists. exact MC1.
    - eapply PA_fr_lib.presS_trans; [exact PR| eapply presS_mono19; [| exact PR1]; intros a X; left; exact X].
    - eapply mf_arm_frame; [exact MF1| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
   
   
  Theorem iprime_S : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 19%N.
  Proof using HPUT IPS KILL LR_BLKS LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_SLOT_INF LR_VM LR_ZSTRM LR_ZTINV NOTE TW WI Z19S.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GR XK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - S_DS_FRAME) in *.
    assert (FRM : rw_cells psegsS m SPD (fr19 loc sv)) by (apply fr19_join; [exact LOC| exact SVC]).
    pose proof (fr19_size loc sv LSV) as FSZ.
     
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 19%N d) with (zstepS 19%N d).
    rewrite Z19S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_prime.
    rewrite S19_ENTRY_eq. unfold wz in *.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s19_w0 _ m FR fc).
    apply evt_done.
    eapply implMD_bind.
    { assert (WD : WI_DEPTH_S <= ARM_STACK_S) by (vm_compute; discriminate).
      eapply (WI LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_FA_READY KILL HPUT F SPD (fr19 loc sv) d st m c 0).
      all: first [ exact AOK | exact MI | exact FRM | exact DI | exact FC | exact RM1
                 | (left; reflexivity)
                 | (rewrite FSZ; unfold SPD; lia)
                 | (unfold SPD, S_DS_FRAME; clear - A16; lia)
                 | (unfold SPD; lia)
                 | (unfold ARM_STACK_S in *; lia)
                 | (unfold ZI_TICKS_S, ARM_TICKS_MAX in *; lia)
                 | (unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia)
                 | exact (proj2 (proj2 XK))
                 | (unfold GzCloseM.GZCLOSE_TICKS_S; unfold ARM_TICKS_MAX in RM2; clear - RM2; lia)
                 ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & c2 & pv & -> & FC2 & MC2 & FRM2
                     & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even S19_RA_WI) by (unfold S19_RA_WI; cbn; lia).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (MF2' : mf 16 d d2) by (unfold GzCloseM.GZCLOSE_TICKS_S in MF2; exact MF2).
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (PR02 : presS F (winArmS F) m m2).
    { eapply presS_mono19; [| exact PR2]. intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
    destruct (proj1 (MemInvSc_NL librep hp F d2 st2 m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
    pose proof (S_A18_H.nl_heap18 hp _ _ _ _ _ _ _ _ NL2) as HP2.
     
    eapply (S_A18_H.implMD_run_bind18 (DslPrimD.dsl_choice 19) (A26D.choiceD 19)); [intros st0; apply A26D.dsl_choice_run|].
    rewrite choice_u8_19. cbn [fst snd]. cbv beta.
    eapply (S_A18_H.implMD_run_bind18 DslPrimD.dsl_u16 A26D.u16D); [intros st0; apply A26D.dsl_u16_run|].
    cbv beta.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (choice19 F d2 st2 m2 c2 LA2 LBL2 pv _ FR2 fc2); [exact AOK| exact NL2| exact LR2| exact PVR|].
    intros m3 y11 y12 NL3 LR3 KP3 PS3 U8R MU3 WM3.
    eapply (u16step19 F (snd (A26D.u8D d2)) st2 m3 (set_pc c2 (P_aflag.u8_pc c2)) LA2 LBL2); [exact AOK| exact NL3| exact LR3|].
    intros m4 z11 z12 z13 z14 UB4 NL4 LR4 KP4 PS4 MU4 WM4.
    rewrite (ret_pc_even S19_RA_U16) by (unfold S19_RA_U16; cbn; lia).
    set (d3 := snd (A26D.u8D d2)) in *.
    set (c3 := set_pc c2 (P_aflag.u8_pc c2)) in *.
    set (d4 := snd (A26D.u16D d3)) in *.
    set (c4 := set_pc c3 (snd (P_u16_u64.u16_fun (mv_frame_end c3) (to_bytes (d_prog d3)) (mv_pc c3)))) in *.
     
    assert (PS24 : PA_model.prstep d2 d4) by (eapply S_A18_H.prstep_trans18; [exact PS3| exact PS4]).
    assert (KP24 : PA_model.dkeep d2 d4) by (eapply PA_model.dkeep_trans; [exact KP3| exact KP4]).
    assert (MF4 : mf 16 d d4) by (eapply mf_plus0_19; [exact MF2'| exact (PA_model.prstep_mf _ _ PS24 PC2)| lia]).
    assert (DI4 : dinv d4) by exact (PA_model.prstep_dinv _ _ PS24 PC2 DI2).
    assert (MC4 : MemInvSc librep hp F d4 st2 m4 c4).
    { apply (proj2 (MemInvSc_NL librep hp F d4 st2 m4 c4)). exists LA2, LBL2. split; [exact NL4| exact LR4]. }
    assert (FRM4 : rw_cells psegsS m4 SPD (fr19 loc sv)).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact FRM2| exact MU3| exact WM3|]| exact MU4| exact WM4|];
        rewrite FSZ; cbn [disjoint_from]; (split; [| exact I]); unfold SPD, S_DS_FRAME, S_V_OFF; lia. }
    assert (PR04 : presS F (winArmS F) m m4).
    { eapply PA_fr_lib.presS_trans; [exact PR02|]. eapply PA_fr_lib.presS_trans.
      - eapply (presS_store19 F st2 (LA2 ++ LBL2) m2 m3 (winArmS F) (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [exact HP2| exact AOK| unfold SPD, S_DS_FRAME, S_V_OFF in *; lia| exact MU3| exact WM3|].
        intros a Ha. left. unfold winVS. clear - Ha. lia.
      - eapply (presS_store19 F st2 (LA2 ++ LBL2) m3 m4 (winArmS F) (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [exact (S_A18_H.nl_heap18 hp _ _ _ _ _ _ _ _ NL3)| exact AOK| unfold SPD, S_DS_FRAME, S_V_OFF in *; lia| exact MU4| exact WM4|].
        intros a Ha. left. unfold winVS. clear - Ha. lia. }
    assert (AF4 : arm_frame d d4) by (eapply mf_arm_frame; [exact MF4| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
     
    eapply (s19_w2 _ pv m4 FR2 fc2); [exact PVR| |].
    -  
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done.
      eapply exit19; [exact FC2| unfold DSL_SKIP; lia| | exact FRM4| exact PR04| exact AF4].
      exists c4. exact MC4.
    -  
      intros PNZ.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite (bits_eq19 _ (proj1 U8R)).
      set (bits := fst (A26D.u8D d2) mod 19 - 1) in *.
      set (value := fst (A26D.u16D d3)) in *.
      assert (BTR : -2^31 <= bits < 2^31) by (unfold bits; pose proof (Z.mod_pos_bound (fst (A26D.u8D d2)) 19 ltac:(lia)); lia).
      assert (VR : -2^31 <= value < 2^31) by lia.
      destruct (InflateApi2.inflatePrime_m ist bits value) as [ist' rcv] eqn:EPR.
      cbn beta iota.
      unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbv beta.
      assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}).
      { pose proof KP24 as (_ & _ & _ & EH & _). rewrite EH. exact NTH. }
      assert (PWSL4 : nthN slot (pws c4) 0 = pv) by exact PWSL.
      apply PA_fr_lib.implM_prefix'.
      rewrite <- PWSL4.
      eapply evt_cut.
      { eapply (IPS F SPD d4 st2 m4 c4 slot hnv z ist bits value (fr19 loc sv));
          [ exact LR_SLOT_INF | exact LR_BLKS | exact LR_ZTINV | exact LR_HP_SOME | exact LR_HP_NZ | exact LR_ZSTRM | exact AOK
          | exact MC4 | exact FRM4
          | rewrite FSZ; unfold SPD; lia
          | unfold SPD, S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity
          | unfold SPD; lia
          | unfold IPRIME_DEPTH_S, SPD, ARM_STACK_S, S_DS_FRAME in *; clear - ALS; lia
          | exact DI4 | exact SLT | exact NTH4 | exact BTR | exact VR
          | unfold S19_RA_IPRIME; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
          | exact FC2 ]. }
      cbv beta. intros ms5 PO5. rewrite EPR in PO5.
      destruct PO5 as (y0 & y1 & y2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & y3 & y4 & y5 & y6 & FR5 & fc5 & m5 & -> & FC5 & RC5 & MC5 & FRM5 & PR45).
      apply evt_done.
      rewrite (ret_pc_even S19_RA_IPRIME) by (unfold S19_RA_IPRIME; cbn; lia).
      assert (MF5 : mf 16 d (sd_h d4 (set_nthN slot (d_h d4) {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hnv |})))
        by (eapply mf_plus0_19; [exact MF4| exact (mf_sd_h19 _ _ _ _ MF4)| lia]).
      assert (PR05 : presS F (winArmS F) m m5).
      { eapply PA_fr_lib.presS_trans; [exact PR04| eapply presS_mono19; [| exact PR45]; intros a X; left; exact X]. }
      eapply (note_tail19 F d m sv loc _ st2 m5 c4 bits value rcv);
        [ exact AOK | exact LSV | exact ROOM | exact MC5 | exact MF5 | exact FRM5 | exact PR05 | exact BTR | exact VR | exact RC5 | exact FC5 ].
  Qed.

  Theorem S_A19_proof : S_A19.S_A19_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK19S BKK19S HPUT IPS KILL LR_BLKS LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_SLOT_INF LR_VM LR_ZSTRM
              LR_ZTINV NOTE TW WI Z19S.
    exact (S_A19_of_core iprime_S).
  Qed.
End Arm19S.
