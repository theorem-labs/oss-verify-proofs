(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame Exec MState Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A26_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
 
 
 
 
Lemma ZF26_1_ro : ro_bytes_b psegsUS SU26_FMT1 (zb ZF_checksum_n) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ZF26_2_ro : ro_bytes_b psegsUS SU26_FMT2 (zb ZF_adler_z) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ZF26_3_ro : ro_bytes_b psegsUS SU26_FMT3 (zb ZF_crc_z) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cells_size_map_C8SU26 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; cbn [map cells_size csize length]; [reflexivity| rewrite IH; lia]. Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslRun.
Import -(notations) DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZChecksum ZApiMisc DeflateState InflateState.
Import -(notations) ZIface ZChecksum ZApiMisc DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkTables CkModel CkXt CkMathCrc CkMathAdler CkMultmodp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps CkZAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Common.PrintfL Require Import Printf_zconvs Printf_zlines26.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model A26_model A26_sim H_bounded H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_a26SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_u16_SU U_u16_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require stage_sitePSU stage_consts_r2 note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import CkCallDP_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib SU_A26.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A26_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module UFR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.
Module UMD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.
Module UAM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_model.
Module UAS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_sim.
Module UHB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_bounded.
Module UH16 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.
Module UBD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.U_u16_SU_proof.
Module UPF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.
Module UTW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.
Module URI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.
Module UST := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.stage_sitePSU.
Module USC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.stage_consts_r2.
Module UNG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_siteGSU.
Module U15 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma l26_1_lenSU : forall nz cut a c g,
  1 <= zlength (s"checksum n=" ++ udecZ nz ++ s" cut=" ++ udecZ cut ++ s" adler=" ++ DslZlib.hex8 a ++ s" crc=" ++ DslZlib.hex8 c
                ++ s" agree=" ++ sdecZ g ++ nl) <= 239.
Proof. intros. line_len. Qed.
Lemma l26_2_lenSU : forall az a1 a2 ac,
  1 <= zlength (s"  adler_z=" ++ DslZlib.hex8 az ++ s" a1=" ++ DslZlib.hex8 a1 ++ s" a2=" ++ DslZlib.hex8 a2 ++ s" comb=" ++ DslZlib.hex8 ac ++ nl) <= 239.
Proof. intros. line_len. Qed.
Lemma l26_3_lenSU : forall cz c1 c2 cc gen cg,
  1 <= zlength (s"  crc_z=" ++ DslZlib.hex8 cz ++ s" c1=" ++ DslZlib.hex8 c1 ++ s" c2=" ++ DslZlib.hex8 c2 ++ s" comb=" ++ DslZlib.hex8 cc
                ++ s" gen=" ++ DslZlib.hex8 gen ++ s" op=" ++ DslZlib.hex8 cg ++ nl) <= 239.
Proof. intros. line_len. Qed.

 
Local Ltac lu26 H := split; [clear - H; lia| rewrite unsigned_lit by (clear - H; lia); reflexivity].

 
Lemma SU26_ENTRY_arm : SU26_ENTRY = SU_ARM_ENTRY 26.
Proof. vm_compute. reflexivity. Qed.
Lemma SU26_DEPI_eq : SU26_DEPI = SU_DEPI.
Proof. vm_compute. reflexivity. Qed.
Lemma implM_prefixSU26 : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegsUS (fun ms' => implM psegsUS c st Q ms') ms -> implM psegsUS c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

 
 
 
Section Arm26SU.
  Context {rc : runConstT}.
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

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
   
  Hypothesis TW : UTW.towrite_stmt.
   
  Hypothesis STAGE : UST.stage_sitePSU_stmt librep hp.
  Hypothesis CK : ck_callDP_r2.
  Hypothesis NOTE : UNG.note_siteGSU_stmt.
   
  Hypothesis Z26S : zstepS 26%N = ZArmsGen.op_checksum ps_so set_so_ps.
  Hypothesis BK26S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 26%N.
  Hypothesis BKK26S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 26%N.

   
  Lemma presSU_mono26 : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presSU F W m m' -> presSU F W' m m'.
  Proof.
    intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|]. unfold pclientSU in *.
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, HW, X]| right; exact HC].
  Qed.

   
  Lemma presSU_munch26 : forall F (W : Z -> Prop) (WS : list (Z * Z)) m m',
    munch WS m m' -> wmono psegsUS m m' ->
    (forall a, 0 <= a < 2^64 -> pclientSU F W a -> outside WS a) ->
    presSU F W m m'.
  Proof.
    intros F W WS m m' MU WM HO a Ha HC.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. apply HO; assumption.
  Qed.

  Theorem su26_core : arm_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 26%N.
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp LR_FRAME LR_VM TW STAGE CK NOTE Z26S.
    unfold arm_stmtSU.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK MI DI ROOM NB0 LSV SVC LOC -> -> FRM FS GZR.
    destruct MI as [c MC].
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & STK & AUX & GZB).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold SU_TR_FRAME, ARM_STACK_SU in *.
    pose proof UFR.SU_V_OFF_val as EVO.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    assert (EDF : SU_DS_FRAME = 352) by reflexivity.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + 352 = ac_sp F) by (subst SPD; rewrite EDF; lia).
    assert (SDP : USC.STAGE_DEPTHP <= 65536) by (vm_compute; discriminate).
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) SCC) as [SI8 _].
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
    pose proof (URI.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    assert (SCIN : AddrUS.d_sc_in = PDSL_STATICS + 8) by (unfold PDSL_STATICS; lia).
    rewrite <- SCIN in SI8.
     
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 26%N d) with (zstepS 26%N d).
    rewrite Z26S.
    change (ZArmsGen.op_checksum ps_so set_so_ps) with (ZArmsD.opD_checksum (ptr:=bptr) ps_so set_so_ps).
    rewrite (opD_checksum_split ps_so set_so_ps).
    rewrite <- SU26_ENTRY_arm. unfold wz in *.
     
    unfold DslPrimD.tget. apply UFR.implMD_pure_bind. cbn [fst snd]. rewrite T1. cbn [negb].
     
    apply implM_prefixSU26.
    eapply (su26_s0 _ (A1 + 16) m FR fc); [clear - Y1 Y4 AH; lia| exact MEMI| exact SI8| |].
    { intros D0. exfalso. clear - Y1 D0. lia. }
    intros _. apply evt_done.
     
    eapply implMD_bind.
    eapply (STAGE F d s m c SPD (A1 + 16) 0%nat K_RAW FR fc).
    all: first [ exact AOK | exact MC | exact DI
               | (replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with AddrUS.d_sc_in by (rewrite SCIN; lia); exact SI8)
               | (clear - Y1 Y4 AH; lia) | (left; reflexivity)
               | (clear - A16 ESPD; Z.div_mod_to_equations; lia)
               | (clear - ARS SDP; lia)
               | (clear - EDF ESPD; lia)
               | lia
               | idtac ].
    cbv beta. intros inb d2 st2 ms2 PO2. unfold UST.stageP_postSU in PO2. cbv beta iota in PO2.
    destruct PO2 as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m2 & c2 & -> & -> & MC2
                     & EH2 & EA2 & K12 & MF12 & DI2 & ILEN & IBY & INB2 & MU2 & WM2 & PR12).
    rewrite (ret_pc_even SU26_RET_STAGE) by (unfold SU26_RET_STAGE; cbn; lia).
    unfold wz in *.
    change (Z.of_N (USC.scr_cap 0)) with 8192 in ILEN, MU2.
    pose proof K12 as (J2P & J2C & J2F & J2H & J2T & J2A & J2B & J2S & J2N & J2OB & J2OW & J2DG & J2TE).
     
    assert (LOC2 : rw_cells psegsUS m2 SPD [CB 248 loc]).
    { eapply rw_cells_transport; [exact LOC| exact MU2| exact WM2|]. cbn.
      clear - Y1 Y2 Y3 Y4 Y5 ALO ARS AL AH SDP EVO ESPD. lia. }
    assert (SVC2 : rw_cells psegsUS m2 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SVC| exact MU2| exact WM2|]. rewrite cells_size_map_C8SU26, LSV. cbn. unfold SU_DS_SAVES_OFF.
      clear - Y1 Y2 Y3 Y4 Y5 ALO ARS AL AH SDP EVO ESPD. lia. }
     
    pose proof (rw_cells_split_CB psegsUS m2 SPD [] 248 loc [] [40; 40; 168]%nat LOC2 ltac:(reflexivity)) as LS2.
    cbn [mk_CB_cells app] in LS2.
    lazymatch type of LS2 with rw_cells _ _ _ (CB 40 ?b0 :: CB 40 ?b1 :: CB 168 ?b2 :: _) =>
      set (l0 := b0) in LS2; set (j40 := b1) in LS2; set (l4 := b2) in LS2 end.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) LS2) as [FL0 LS2a]. cbn [cells_size csize Nat.add] in LS2a. clear LS2.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) LS2a) as [J40 FHI]. cbn [cells_size csize Nat.add] in FHI. clear LS2a.
    replace (SPD + Z.of_nat 40) with (SPD + 40) in J40 by lia.
    replace (SPD + Z.of_nat 40 + Z.of_nat 40) with (SPD + 80) in FHI by lia.
     
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CBK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & STK2 & AUX2 & GZB2).
    pose proof (U15.u8_pre_ofSU hp F d2 s m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
     
    eapply (U15.implMD_run_bindSU (DslPrimD.dsl_bounded Lz (lengthN inb)) (A26D.boundedD (lengthN inb))); [intros st0; apply A26D.dsl_bounded_run|].
    pose proof (UAS.bounded_sim hp (ac_pay F) (ac_cfg F) (lengthN inb) d2 c2 REL2 WF2) as (BB & REL3 & WF3 & K23).
    pose proof (UAM.boundedD_prstep (lengthN inb) d2) as PS3.
    destruct (A26D.boundedD (lengthN inb) d2) as [ct d3] eqn:EBD.
    cbn [fst snd] in BB, REL3, WF3, K23, PS3 |- *.
    set (P := to_bytes (d_prog d2)) in *.
    assert (ENZ : Z.of_N (lengthN inb) = zlength inb) by (unfold zlength; rewrite lengthN_length; lia).
    rewrite ENZ in BB |- *.
    set (n := zlength inb) in *.
    set (cut := Z.of_N ct) in *.
    assert (N0 : 0 <= n) by (subst n; unfold zlength; lia).
    assert (NB : n <= 8192) by exact ILEN.
    assert (CUTR : 0 <= cut <= n).
    { rewrite BB. unfold UHB.bounded_val. rewrite UBD.cap_clamp_lt by (clear - NB; lia).
      pose proof (Z.mod_pos_bound (UH16.u16_val c2 P) (n + 1) ltac:(clear - N0; lia)) as X. clear - X. lia. }
     
    assert (SC2 : rw_cells psegsUS m2 AddrUS.d_sc_in [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact SI8| exact MU2| exact WM2|]. rewrite SCIN. unfold PDSL_STATICS in *. cbn.
      clear - Y1 Y2 Y3 Y4 Y5 ALO ARS AL AH SDP EVO ESPD. lia. }
    assert (STD2 : stk psegsUS m2 (ac_lo F) SPD).
    { destruct (stk_split psegsUS m2 (ac_lo F) SPD (ac_sp F) STK2 ltac:(clear - ARS ESPD; lia)) as [SL _]. exact SL. }
    assert (PB2 : u8ro psegsUS m2 (mv_prog c2) P) by (pose proof REL2 as (E21 & _); rewrite E21; unfold u8ro; exact PAY2).
    assert (PLO2 : mv_prog c2 + mv_prog_len c2 <= ac_lo F).
    { pose proof REL2 as (E21 & E22 & _). rewrite E21, E22. clear - PTOP2 ALO. lia. }
     
    apply implM_prefixSU26.
    eapply (su26_s1 _ n m2 FR fc).
    eapply evt_cut.
    { eapply (UBD.U_dsl_bounded_SU_proof SPD (ac_sp F + SU_V_OFF) c2 P n (ac_lo F) m2 FR fc).
      - exact V2.
      - exact PB2.
      - exact MEMI2.
      - exact PRE2.
      - clear - N0 NB. lia.
      - exact STD2.
      - clear - ARS. lia.
      - clear - EVO ESPD. lia.
      - exact PLO2. }
    intros ms3 (z1 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & STD3).
    rewrite (ret_pc_even SU26_RET_BND) by (unfold SU26_RET_BND; cbn; lia).
    rewrite <- BB.
    assert (SC3 : rw_cells psegsUS m3 AddrUS.d_sc_in [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact SC2| exact MU3| exact WM3|]. rewrite SCIN. unfold PDSL_STATICS in *. cbn.
      clear - Y1 Y2 Y3 Y4 Y5 ALO ARS AL AH EVO ESPD. lia. }
    assert (J403 : rw_cells psegsUS m3 (SPD + 40) [CB 40 j40]).
    { eapply rw_cells_transport; [exact J40| exact MU3| exact WM3|]. cbn. clear - EVO ESPD. lia. }
    assert (FL03 : rw_cells psegsUS m3 SPD [CB 40 l0]).
    { eapply rw_cells_transport; [exact FL0| exact MU3| exact WM3|]. cbn. clear - EVO ESPD. lia. }
    assert (FHI3 : rw_cells psegsUS m3 (SPD + 80) [CB 168 l4]).
    { eapply rw_cells_transport; [exact FHI| exact MU3| exact WM3|]. cbn. clear - EVO ESPD. lia. }
    assert (SVC3 : rw_cells psegsUS m3 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SVC2| exact MU3| exact WM3|]. rewrite cells_size_map_C8SU26, LSV. cbn. unfold SU_DS_SAVES_OFF.
      clear - EVO ESPD. lia. }
    assert (LENb : Z.of_nat (length (to_bytes inb)) = n) by (subst n; unfold zlength; rewrite UFR.to_bytes_length; reflexivity).
    assert (BY3 : bytes_at psegsUS m3 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [exact INB2| exact MU3|]. cbn [disjoint_from]. rewrite LENb.
      clear - EVO ESPD ALO ARS AL AH Y1 Y4 NB N0. lia. }
    clear SC2 J40 FL0 FHI SVC2 INB2.
     
    set (staged := to_bytes inb) in *.
    eapply (su26_calls FR fc CK SPD (ac_lo F) (A1 + 16) n staged cut).
    all: try first [ exact LENb | exact CUTR | exact NB
                   | (clear - AL ALO; lia)
                   | (clear - ARS; lia)
                   | (clear - ESPD ATR AB47; lia)
                   | (clear - Y1; lia)
                   | (clear - Y4 ALO ARS; lia) ].
    all: try eassumption.
     
    intros m4 q5 q6 q7 q10 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 vcc vgen vcg Ecc Egen Ecg ST4 MI4 MU4 WM4 CKW4 SC4 BY4.
    unfold ck_wordsSU26 in CKW4.
     
    assert (INBM : map bv_unsigned staged = inb) by (subst staged; apply to_bytes_unsigned; exact IBY).
    assert (FB1 : Forall (fun b => 0 <= b < 256) (zfirstn cut inb)) by (unfold zfirstn; apply bytes_ok_firstn; exact IBY).
    assert (FB2 : Forall (fun b => 0 <= b < 256) (zskipn cut inb)) by (unfold zskipn; apply ByteFacts.bytes_ok_skipn; exact IBY).
    assert (EF1 : map bv_unsigned (firstn (Z.to_nat cut) staged) = zfirstn cut inb) by (unfold zfirstn; rewrite <- firstn_map, INBM; reflexivity).
    assert (EF2 : map bv_unsigned (skipn (Z.to_nat cut) staged) = zskipn cut inb) by (unfold zskipn; rewrite <- skipn_map, INBM; reflexivity).
    assert (EQa : adler32_z_model 1 (map bv_unsigned staged) = adler32_m (adler32_m 0 None) (Some inb))
      by (rewrite INBM; apply adler26_agree; exact IBY).
    assert (EQc : crc32_z_model (A1 + 16) 0 (map bv_unsigned staged) = crc32_m (crc32_m 0 None) (Some inb))
      by (rewrite INBM; apply crc26_agree; exact IBY).
    assert (EQa1 : adler32_z_model 1 (map bv_unsigned (firstn (Z.to_nat cut) staged)) = adler32_m (adler32_m 0 None) (Some (zfirstn cut inb)))
      by (rewrite EF1; apply adler26_agree; exact FB1).
    assert (EQa2 : adler32_z_model 1 (map bv_unsigned (skipn (Z.to_nat cut) staged)) = adler32_m (adler32_m 0 None) (Some (zskipn cut inb)))
      by (rewrite EF2; apply adler26_agree; exact FB2).
    assert (EQc1 : crc32_z_model (A1 + 16) 0 (map bv_unsigned (firstn (Z.to_nat cut) staged)) = crc32_m (crc32_m 0 None) (Some (zfirstn cut inb)))
      by (rewrite EF1; apply crc26_agree; exact FB1).
    assert (EQc2 : crc32_z_model (A1 + 16 + cut) 0 (map bv_unsigned (skipn (Z.to_nat cut) staged)) = crc32_m (crc32_m 0 None) (Some (zskipn cut inb)))
      by (rewrite EF2; apply crc26_agree; exact FB2).
    assert (EQac : adler32_combine_model (adler32_z_model 1 (map bv_unsigned (firstn (Z.to_nat cut) staged)))
                     (adler32_z_model 1 (map bv_unsigned (skipn (Z.to_nat cut) staged))) (n - cut)
                   = adler32_combine_m (adler32_m (adler32_m 0 None) (Some (zfirstn cut inb))) (adler32_m (adler32_m 0 None) (Some (zskipn cut inb))) (n - cut)).
    { rewrite adler32_combine_agree, EQa1, EQa2. reflexivity. }
    pose proof (vA26_ranges (A1 + 16) n staged cut NB CUTR) as (_ & _ & _ & _ & _ & _ & Rg & Gnz).
    assert (Ra : 0 <= adler32_m (adler32_m 0 None) (Some inb) < 2^32) by (rewrite <- EQa; apply adler32_z_model_range; apply bytes_map_unsigned).
    assert (Rc : 0 <= crc32_m (crc32_m 0 None) (Some inb) < 2^32) by (rewrite <- EQc; apply crc32_z_model_range; apply bytes_map_unsigned).
    assert (Ra1 : 0 <= adler32_m (adler32_m 0 None) (Some (zfirstn cut inb)) < 2^32)
      by (rewrite <- EQa1; apply adler32_z_model_range; apply bytes_map_unsigned).
    assert (Ra2 : 0 <= adler32_m (adler32_m 0 None) (Some (zskipn cut inb)) < 2^32)
      by (rewrite <- EQa2; apply adler32_z_model_range; apply bytes_map_unsigned).
    assert (Rc1 : 0 <= crc32_m (crc32_m 0 None) (Some (zfirstn cut inb)) < 2^32)
      by (rewrite <- EQc1; apply crc32_z_model_range; apply bytes_map_unsigned).
    assert (Rc2 : 0 <= crc32_m (crc32_m 0 None) (Some (zskipn cut inb)) < 2^32)
      by (rewrite <- EQc2; apply crc32_z_model_range; apply bytes_map_unsigned).
    assert (Rac : 0 <= adler32_combine_m (adler32_m (adler32_m 0 None) (Some (zfirstn cut inb))) (adler32_m (adler32_m 0 None) (Some (zskipn cut inb))) (n - cut) < 2^32).
    { rewrite <- EQac. apply adler32_combine_model_range;
        (apply adler32_z_model_ok; [exact adler_ok_1| apply bytes_map_unsigned]). }
     
    assert (Evgen : vgen = crc32_combine_gen_m (n - cut)) by (rewrite Egen; apply crc32_combine_gen_agree).
    assert (Evcc : vcc = crc32_combine_m (crc32_m (crc32_m 0 None) (Some (zfirstn cut inb))) (crc32_m (crc32_m 0 None) (Some (zskipn cut inb))) (n - cut))
      by (rewrite Ecc, <- EQc1, <- EQc2; apply crc32_combine_agree; rewrite EQc1; exact Rc1).
    assert (Evcg : vcg = crc32_combine_op_m (crc32_m (crc32_m 0 None) (Some (zfirstn cut inb))) (crc32_m (crc32_m 0 None) (Some (zskipn cut inb)))
                           (crc32_combine_gen_m (n - cut)))
      by (rewrite Ecg, <- EQc1, <- EQc2, <- Evgen; apply crc32_combine_op_agree; [rewrite EQc1; exact Rc1| rewrite Egen; clear - Rg Gnz; lia]).
     
    rewrite EQac, EQa1, EQc1, EQc2, Evcc, Evgen, Evcg.
    rewrite EQa2, EQc, EQa in CKW4.
    set (am := adler32_m (adler32_m 0 None) (Some inb)) in *.
    set (cm := crc32_m (crc32_m 0 None) (Some inb)) in *.
    set (a1m := adler32_m (adler32_m 0 None) (Some (zfirstn cut inb))) in *.
    set (a2m := adler32_m (adler32_m 0 None) (Some (zskipn cut inb))) in *.
    set (c1m := crc32_m (crc32_m 0 None) (Some (zfirstn cut inb))) in *.
    set (c2m := crc32_m (crc32_m 0 None) (Some (zskipn cut inb))) in *.
    set (acm := adler32_combine_m a1m a2m (n - cut)) in *.
    set (genm := crc32_combine_gen_m (n - cut)) in *.
    set (ccm := crc32_combine_m c1m c2m (n - cut)) in *.
    set (cgm := crc32_combine_op_m c1m c2m genm) in *.
     
    assert (Rcc : 0 <= ccm < 2^32).
    { rewrite <- Evcc, Ecc. unfold crc32_combine, crc32_combine64, crc32_combine_op.
      match goal with |- context [if ?cnd then 0 else _] => destruct cnd end; [lia|].
      apply lxor_bound32; [apply multmodp_range; first [ (rewrite EQc1; exact Rc1) | exact Rc1 | (rewrite land_M32; apply Z.mod_pos_bound; lia)]
                          | rewrite land_M32; apply Z.mod_pos_bound; lia]. }
    assert (Rcg : 0 <= cgm < 2^32).
    { rewrite <- Evcg, Ecg. unfold crc32_combine_op.
      match goal with |- context [if ?cnd then 0 else _] => destruct cnd end; [lia|].
      apply lxor_bound32; [apply multmodp_range; first [ (rewrite EQc1; exact Rc1) | exact Rc1 | (rewrite land_M32; apply Z.mod_pos_bound; lia)]
                          | rewrite land_M32; apply Z.mod_pos_bound; lia]. }
    assert (Rgen : 0 <= genm < 2^32) by (rewrite <- Evgen, Egen; exact Rg).
     
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) CKW4) as [W404 W48]. cbn [cells_size csize] in W48.
    replace (SPD + 40 + Z.of_nat 8) with (SPD + 48) in W48 by lia.
     
    assert (FL04 : rw_cells psegsUS m4 SPD [CB 40 l0]).
    { eapply rw_cells_transport; [exact FL03| exact MU4| exact WM4|]. cbn. clear - EVO ESPD. lia. }
    assert (FHI4 : rw_cells psegsUS m4 (SPD + 80) [CB 168 l4]).
    { eapply rw_cells_transport; [exact FHI3| exact MU4| exact WM4|]. cbn. clear - EVO ESPD. lia. }
    assert (SVC4 : rw_cells psegsUS m4 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SVC3| exact MU4| exact WM4|]. rewrite cells_size_map_C8SU26, LSV. cbn. unfold SU_DS_SAVES_OFF.
      clear - EVO ESPD. lia. }
    set (c3 := set_pc c2 (UH16.u16_pc c2 P)) in *.
    assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c3).
    { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4|]. rewrite vcells_size. cbn.
      clear - EVO ESPD. lia. }
    set (W24 := [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_lo F, SPD); (SPD + 40, SPD + 80)]).
    assert (MU24 : munch W24 m2 m4).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU3]| eapply munch_weaken; [| exact MU4]];
        unfold sub_fp, W24; cbn [outside]; intros; clear - ARS EVO ESPD H; lia. }
    assert (WM24 : wmono psegsUS m2 m4) by (eapply wmono_trans; [exact WM3| exact WM4]).
    assert (WB24 : UFR.wbelow W24 (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold UFR.wbelow, W24. repeat constructor; cbn; clear - EVO ESPD ARS; lia. }
    assert (STF4 : stk psegsUS m4 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsUS m2 (ac_lo F) SPD (ac_sp F) STK2 ltac:(clear - ARS ESPD; lia)) as [_ SR2].
      destruct (stk_split psegsUS m2 SPD (SPD + 40) (ac_sp F) SR2 ltac:(clear - ESPD; lia)) as [SA SR3].
      destruct (stk_split psegsUS m2 (SPD + 40) (SPD + 80) (ac_sp F) SR3 ltac:(clear - ESPD; lia)) as [_ SCt].
      assert (SA4 : stk psegsUS m4 SPD (SPD + 40)).
      { eapply stk_transport_disjoint; [exact SA| exact MU24| exact WM24|]. unfold W24. cbn. clear - EVO ESPD. lia. }
      assert (SC4t : stk psegsUS m4 (SPD + 80) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact SCt| exact MU24| exact WM24|]. unfold W24. cbn. clear - EVO ESPD. lia. }
      assert (SB40 : stk psegsUS m4 (SPD + 40) (SPD + 80)).
      { pose proof (stk_of_rw_cells psegsUS m4 _ _ CKW4) as X. cbn [cells_size csize Nat.add] in X.
        replace (SPD + 40 + Z.of_nat 40) with (SPD + 80) in X by lia. exact X. }
      eapply (stk_merge psegsUS m4 _ SPD); [exact ST4| |clear - ARS ESPD; lia].
      eapply (stk_merge psegsUS m4 _ (SPD + 40)); [exact SA4| |clear - ESPD; lia].
      eapply (stk_merge psegsUS m4 _ (SPD + 80)); [exact SB40| exact SC4t| clear - ESPD; lia]. }
    pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    assert (EST3 : d_steps d3 = d_steps d2).
    { destruct PS3 as (pp & rr & EPS & _). rewrite EPS. clear. destruct d2; reflexivity. }
    assert (MC4 : MemInvSUc librep hp F d3 s m4 c3).
    { eapply (UFR.minvc_step librep hp LR_FRAME LR_VM F d2 d3 s m2 m4 W24 c2 c3);
        first [ exact AOK | exact MC2 | exact MU24 | exact WM24 | exact WB24 | exact MI4 | exact STF4 | exact V4 | exact REL3
              | exact WF3 | reflexivity | exact E3A | exact E3H | exact E3T | exact E3B | exact E3P | exact E3C | exact E3S | exact E3N
              | exact EST3 | (clear - EST3; lia) ]. }
     
    pose proof (UMD.mf_pcfe _ _ _ MF12) as PC2.
    pose proof (UMD.prstep_mf _ _ PS3 PC2) as MF23. pose proof (UMD.prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    assert (MF03 : mf 0 d d3).
    { replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact MF12| exact MF23| lia| lia]. }
    pose proof (UMD.mf_pcfe _ _ _ MF03) as PC3.
    assert (OB3 : d_out_bytes d3 + 239 < 2^63)
      by (pose proof (mf_out_bytes _ _ _ MF03) as Xa; clear - Xa RM3; lia).
     
    set (frame := [CB 40 l0; C8 (Z_to_bv 64 a2m); C8 (Z_to_bv 64 cm); C8 (Z_to_bv 64 cm); C8 (Z_to_bv 64 am); C8 (Z_to_bv 64 am);
                   CB 168 l4] ++ map C8 sv).
    assert (FRM4 : rw_cells psegsUS m4 SPD frame).
    { subst frame. apply (proj2 (Startup_kit.rw_cells_app psegsUS _ _ [_; _; _; _; _; _; _] _)). split.
      - apply (proj2 (Startup_kit.rw_cells_app psegsUS _ _ [_] _)). split; [exact FL04|]. cbn [cells_size csize]. change (Z.of_nat 40) with 40.
        apply (proj2 (Startup_kit.rw_cells_app psegsUS _ _ [_; _; _; _; _] _)). split; [exact CKW4|].
        cbn [cells_size csize Nat.add]. replace (SPD + 40 + Z.of_nat 40) with (SPD + 80) by lia. exact FHI4.
      - cbn [cells_size csize Nat.add]. change (Z.of_nat 248) with SU_DS_SAVES_OFF. exact SVC4. }
    assert (FRS : Z.of_nat (cells_size frame) = 352).
    { subst frame. rewrite cells_size_app, cells_size_map_C8SU26, LSV. cbn [cells_size csize Nat.add Nat.mul]. reflexivity. }
    assert (FMS1 : UPF.fmt_static SU26_FMT1 ZF_checksum_n = true) by (unfold UPF.fmt_static; rewrite ZF26_1_ro; vm_compute; reflexivity).
    assert (FMS2 : UPF.fmt_static SU26_FMT2 ZF_adler_z = true) by (unfold UPF.fmt_static; rewrite ZF26_2_ro; vm_compute; reflexivity).
    assert (FMS3 : UPF.fmt_static SU26_FMT3 ZF_crc_z = true) by (unfold UPF.fmt_static; rewrite ZF26_3_ro; vm_compute; reflexivity).
    assert (SVD : ac_lo F + SU_VNOTE_DEPTH <= SPD) by (unfold SU_VNOTE_DEPTH; clear - ARS; lia).
     
     
    eapply (su26_n1 _ SPD n cut am am cm cm acm ccm cgm m4 FR fc).
    all: first [ exact (Z_to_bv 64 0) | exact MI4 | exact W48 | (clear - AL ALO ARS; lia) | (clear - ESPD ATR AB47; lia)
               | (clear - Ra; lia) | (clear - Rc; lia) | (clear - Rac; lia) | (clear - Rcc; lia) | (clear - Rcg; lia)
               | idtac ].
     
    unfold tail26. cbv zeta.
    assert (Rn64 : 0 <= n < 2^64) by (clear - N0 NB; lia).
    assert (Rcut64 : 0 <= cut < 2^64) by (clear - CUTR NB; lia).
    apply evt_done.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d3 s m4 c3 ZF_checksum_n _
                [PA_lu n; PA_lu cut; PA_lu am; PA_lu cm;
                 PA_i (if ((am =? am) && (cm =? cm) && (am =? acm) && (cm =? ccm) && (cm =? cgm))%bool then 1 else 0)]
                SU26_FMT1 [] frame).
      -   exact AOK.
      -   exact MC4.
      -   exact FRM4.
      -   rewrite FRS. clear - EDF ESPD. lia.
      -   clear - A16 ESPD. Z.div_mod_to_equations. lia.
      -   clear - EDF ESPD. lia.
      -   exact SVD.
      -   cbn [u64s map]. apply bytes_at_nil. clear - ESPD ATR AB47 ARS ALO AL. lia.
      -   exact FMS1.
      -   cbn [UPF.args_static UPF.arg_static app].
        split; [lu26 Rn64|]. split; [lu26 Rcut64|]. split; [lu26 Ra|]. split; [lu26 Rc|].
        destruct ((am =? am) && (cm =? cm) && (am =? acm) && (cm =? ccm) && (cm =? cgm))%bool;
          cbn; repeat split; first [lia | reflexivity | exact I | (vm_compute; reflexivity)].
      -  
        apply zline_checksum; [exact Rn64| exact Rcut64| exact Ra| exact Rc|].
        destruct ((am =? am) && (cm =? cm) && (am =? acm) && (cm =? ccm) && (cm =? cgm))%bool; cbn; lia.
      -   vm_compute. reflexivity.
      -   apply l26_1_lenSU.
      -   line_bytes.
      -   unfold zlength. cbn [length Z.of_nat]. clear - EVO ESPD. lia.
      -   exact OB3.
      -   exact FRM. }
    cbv beta. intros [] d5' st5 ms5 PO5. unfold UNG.noteG_postSU in PO5.
    destruct PO5 as (o0 & o1 & o2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & o3 & o4 & o5 & o6 & FR5 & fc5 & m5 & -> & FC5 & Ed5 & MC5
                     & FRc5 & PR5 & MU5 & WM5).
    cbn [snd] in Ed5. subst d5'. cbn [snd] in MC5.
    set (l1 := DslBytes.s "checksum n=" ++ _) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply l26_1_lenSU).
    assert (DI5 : dinv (UMD.vnote_d true l1 d3)) by (apply UMD.vnote_d_dinv; [clear - LL1; lia| exact OB3| exact DI3]).
    assert (MF05 : mf 1 d (UMD.vnote_d true l1 d3)).
    { replace 1 with (0 + 1) by reflexivity. eapply mf_trans; [exact MF03| apply UMD.vnote_d_mf; [clear - LL1; lia| exact PC3]| lia| lia]. }
    set (d5 := UMD.vnote_d true l1 d3) in *.
    match type of MC5 with MemInvSUc _ _ _ _ _ _ ?cx => set (c5 := cx) in * end.
    rewrite (ret_pc_even SU26_RET_N1) by (unfold SU26_RET_N1; cbn; lia).
    unfold wz in *.
    assert (OB5 : d_out_bytes d5 + 239 < 2^63)
      by (pose proof (mf_out_bytes _ _ _ MF05) as Xa; clear - Xa RM3; lia).
    pose proof (UMD.mf_pcfe _ _ _ MF05) as PC5.
    pose proof MC5 as (LA5 & LBL5 & V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & CBK5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35
                       & ERR5 & UP5 & UR5 & SYS5 & SB5 & MEMI5 & STK5 & AUX5 & GZB5).
     
    pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_; _; _; _; _; _; _] _) FRc5)) as F5a.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) F5a) as [_ F5b]. cbn [cells_size csize Nat.add] in F5b.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) F5b) as [W405 _].
    replace (SPD + Z.of_nat 40) with (SPD + 40) in W405 by lia.
    clear F5a F5b.
     
    apply implM_prefixSU26.
    eapply (su26_n2 _ SPD (Z_to_bv 64 a2m) m5 FR5 fc5);
      [ clear - AL ALO ARS; lia | clear - ESPD ATR AB47; lia | exact MEMI5 | exact W405 |].
    apply evt_done.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d5 st5 m5 c5 ZF_adler_z _
                [PA_lu am; PA_lu a1m; PA_lu a2m; PA_lu acm] SU26_FMT2 [] frame).
      -   exact AOK.
      -   exact MC5.
      -   exact FRc5.
      -   rewrite FRS. clear - EDF ESPD. lia.
      -   clear - A16 ESPD. Z.div_mod_to_equations. lia.
      -   clear - EDF ESPD. lia.
      -   exact SVD.
      -   cbn [u64s map]. apply bytes_at_nil. clear - ESPD ATR AB47 ARS ALO AL. lia.
      -   exact FMS2.
      -   cbn [UPF.args_static UPF.arg_static app].
        split; [lu26 Ra|]. split; [lu26 Ra1|]. split; [lu26 Ra2|]. split; [lu26 Rac| try exact I].
      -   apply zline_adler_z; assumption.
      -   vm_compute. reflexivity.
      -   apply l26_2_lenSU.
      -   line_bytes.
      -   unfold zlength. cbn [length Z.of_nat]. clear - EVO ESPD. lia.
      -   exact OB5.
      -   exact FC5. }
    cbv beta. intros [] d6' st6 ms6 PO6. unfold UNG.noteG_postSU in PO6.
    destruct PO6 as (o0' & o1' & o2' & r0' & r1' & r2' & r3' & r4' & r5' & r6' & r7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FC6
                     & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
    cbn [snd] in Ed6. subst d6'. cbn [snd] in MC6.
    set (l2 := DslBytes.s "  adler_z=" ++ _) in *.
    assert (LL2 : 1 <= zlength l2 <= 239) by (subst l2; apply l26_2_lenSU).
    assert (DI6 : dinv (UMD.vnote_d true l2 d5)) by (apply UMD.vnote_d_dinv; [clear - LL2; lia| exact OB5| exact DI5]).
    assert (MF06 : mf 2 d (UMD.vnote_d true l2 d5)).
    { replace 2 with (1 + 1) by reflexivity. eapply mf_trans; [exact MF05| apply UMD.vnote_d_mf; [clear - LL2; lia| exact PC5]| lia| lia]. }
    set (d6 := UMD.vnote_d true l2 d5) in *.
    match type of MC6 with MemInvSUc _ _ _ _ _ _ ?cx => set (c6 := cx) in * end.
    rewrite (ret_pc_even SU26_RET_N2) by (unfold SU26_RET_N2; cbn; lia).
    unfold wz in *.
    assert (OB6 : d_out_bytes d6 + 239 < 2^63)
      by (pose proof (mf_out_bytes _ _ _ MF06) as Xa; clear - Xa RM3; lia).
    pose proof (UMD.mf_pcfe _ _ _ MF06) as PC6.
     
    apply implM_prefixSU26.
    eapply (su26_n3 _ m6 FR6 fc6).
    apply evt_done.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d6 st6 m6 c6 ZF_crc_z _
                [PA_lu cm; PA_lu c1m; PA_lu c2m; PA_lu ccm; PA_lu genm; PA_lu cgm] SU26_FMT3 [] frame).
      -   exact AOK.
      -   exact MC6.
      -   exact FRc6.
      -   rewrite FRS. clear - EDF ESPD. lia.
      -   clear - A16 ESPD. Z.div_mod_to_equations. lia.
      -   clear - EDF ESPD. lia.
      -   exact SVD.
      -   cbn [u64s map]. apply bytes_at_nil. clear - ESPD ATR AB47 ARS ALO AL. lia.
      -   exact FMS3.
      -   cbn [UPF.args_static UPF.arg_static app].
        split; [lu26 Rc|]. split; [lu26 Rc1|]. split; [lu26 Rc2|]. split; [lu26 Rcc|]. split; [lu26 Rgen|]. split; [lu26 Rcg| try exact I].
      -   apply zline_crc_z; try assumption; clear - Rcc Rcg Rgen; lia.
      -   vm_compute. reflexivity.
      -   apply l26_3_lenSU.
      -   line_bytes.
      -   unfold zlength. cbn [length Z.of_nat]. clear - EVO ESPD. lia.
      -   exact OB6.
      -   exact FC6. }
    cbv beta. intros [] d7' st7 ms7 PO7. unfold UNG.noteG_postSU in PO7.
    destruct PO7 as (o0'' & o1'' & o2'' & r0'' & r1'' & r2'' & r3'' & r4'' & r5'' & r6'' & r7'' & o3'' & o4'' & o5'' & o6'' & FR7 & fc7
                     & m7 & -> & FC7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
    cbn [snd] in Ed7. subst d7'. cbn [snd] in MC7.
    set (l3 := DslBytes.s "  crc_z=" ++ _) in *.
    assert (LL3 : 1 <= zlength l3 <= 239) by (subst l3; apply l26_3_lenSU).
    assert (MF07 : mf 3 d (UMD.vnote_d true l3 d6)).
    { replace 3 with (2 + 1) by reflexivity. eapply mf_trans; [exact MF06| apply UMD.vnote_d_mf; [clear - LL3; lia| exact PC6]| lia| lia]. }
    set (d7 := UMD.vnote_d true l3 d6) in *.
    match type of MC7 with MemInvSUc _ _ _ _ _ _ ?cx => set (c7 := cx) in * end.
    rewrite (ret_pc_even SU26_RET_N3) by (unfold SU26_RET_N3; cbn; lia).
    unfold wz in *.
     
    apply implM_prefixSU26.
    eapply (su26_t _ m7 FR7 fc7).
    apply evt_done.
     
    apply implMD_ret.
     
    assert (PR24 : presSU F (winArmSU F) m2 m4).
    { eapply (presSU_munch26 F (winArmSU F) W24 m2 m4); [exact MU24| exact WM24|].
      intros a Ha HC. unfold W24. cbn [outside].
      unfold pclientSU, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
      - unfold winArmSU, winVSU, winDSU in H2.
        repeat split; try exact I; intros X; apply H2;
          first [ (left; clear - X EVO; lia) | (right; unfold SU_DS_SAVES_OFF; clear - X H1 ESPD; lia)
                | (exfalso; clear - X H1 ESPD; lia) ].
      - destruct HC as (b & Hb & Hr).
        pose proof (URI.RHEAP_block_range_proof _ _ _ _ HP2 ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
        destruct b as [[pb ab] sb]. cbn in Hr, Q1, Q4.
        repeat split; try exact I; intros X; clear - X Hr Q4 ALO ARS AL EVO ESPD; lia.
      - repeat split; try exact I; intros X; clear - X HC ALO ARS AL EVO ESPD; unfold PRELRO_LO in *; lia. }
    assert (WIN : forall a, winVSU F a -> winArmSU F a) by (intros a X; left; exact X).
    assert (PRA : presSU F (winArmSU F) m m7).
    { eapply UFR.presSU_trans; [eapply presSU_mono26; [exact WIN| exact PR12]|].
      eapply UFR.presSU_trans; [exact PR24|].
      eapply UFR.presSU_trans; [eapply presSU_mono26; [exact WIN| exact PR5]|].
      eapply UFR.presSU_trans; [eapply presSU_mono26; [exact WIN| exact PR6]| eapply presSU_mono26; [exact WIN| exact PR7]]. }
     
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_; _; _; _; _; _; _] _) FRc7) as [BAND7 SV7].
    cbn [cells_size csize Nat.add] in SV7. change (Z.of_nat 248) with SU_DS_SAVES_OFF in SV7.
    assert (BAND7' : rw_cells psegsUS m7 SPD ([] ++ [CB 40 l0; C8 (Z_to_bv 64 a2m); C8 (Z_to_bv 64 cm); C8 (Z_to_bv 64 cm);
                                                      C8 (Z_to_bv 64 am); C8 (Z_to_bv 64 am); CB 168 l4] ++ []))
      by (cbn [app]; exact BAND7).
    pose proof (rw_cells_merge psegsUS m7 _ [] _ [] BAND7') as LB7. cbn [app cells_size csize Nat.add] in LB7.
    assert (AF7 : arm_frame d d7) by (eapply mf_arm_frame; [exact MF07| vm_compute; discriminate]).
     
    unfold arm_postSU. cbv beta iota zeta. rewrite <- SU26_DEPI_eq. apply evt_done.
    do 27 eexists. exists FR7, fc7, m7. eexists.
    split; [unfold wz, DSL_OK; reflexivity|].
    split; [exact FC7|].
    split; [unfold DSL_OK; lia|].
    split; [exists c7; exact MC7|].
    split; [exact SV7|].
    split; [exact LB7|].
    split; [exact PRA|].
    exact AF7.
  Qed.

   
  Theorem SU_A26_proof : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A26.SU_A26_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp LR_FRAME LR_VM TW STAGE CK NOTE Z26S BK26S BKK26S.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A26.SU_A26_stmt.
    exact (arm_stmtSUxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 26%N
             (arm_stmtSUx_of zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 26%N su26_core)
             BK26S BKK26S).
  Qed.
End Arm26SU.
