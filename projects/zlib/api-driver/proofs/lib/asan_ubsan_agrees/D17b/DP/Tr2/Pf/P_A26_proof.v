(*                       target_run segment P_A26 = ARM 26 (OP_CHECKSUM), api r2          PLAIN (pin            , lps         ).
   THE TOP LEMMA: P_A26_proof : P_A26_stmt (                =                          26),                 11-15
   D17b/DP/Sp/P_cksumO.v (cksum_O, l.154-550 of the w2 plain copy) with the r2 offsets, frame and register roles:
   - the machine pieces: P_A26_W1 (target_run+0x1170 entry, +0x1190 inline dsl_bounded), P_A26_W3 (the twenty calls +0x1c9c ..
     +0x1e00), P_A26_W2 (+0x1e00 agree, the three note argument pieces, +0x1e9c restores -> +0x1f70);
   - the model: P_A26_M (11-15 PA_a26 / PA_mut facts,    );
   - the shared pieces as Section hypotheses (R3 / R5 /     /     /     /    ;                 section 2).
   r2 changes the proof follows: the op index spills to SPF+264 (the hn cell of pscratch; 11-15 SPF+288); the outgoing band is
   [SPF, SPF+80) (11-15 96) and the four call words sit at [SPF+48, SPF+80); V at SPF+520; s6 comes back from band word
   SPF+208 = pk_cfg (ac_k F), equal to ac_cfg F by pactx_ok's 7th conjunct (           C1, RULING R6); the accounting is
         's tail_rc0_s3_r2 at target_run+0x1f70 then acct_from_tailK_r2 (11-15 P_tails_x.tail_201c, P_infO_lib.acct_from_tailK).
   The SKIP branch (target_run+0x117c) is closed by contradiction: scratch_ok gives sc_in = a heap block's payload address.
   HYPOTHESES (each with its 11-15 source, P_cksumO.v of the w2 copy):
   - LR_FRAME, LR_VM (l.150-151: lr_frame_ok / lr_vm_ok from srep_def_frame l.136, srep_inf_frame l.138, trep_frame l.140,
     trep_fp l.142; RULING      the arm_machP fields lr_frame, lr_vm over the free librep);
   - TW (l.145), STAGE (l.146 -> stage_siteP_stmt_r2), CK (l.147 -> CkCallDP_r2.ck_callDP_r2), Z26 (l.148);
   - note_siteG_r2 (l.407 / 449 / 490: A_noteGO.note_siteG), acct_from_tailK_r2 (l.152: P_infO_lib.acct_from_tailK),
     tail_rc0_s3_r2 (l.548: P_tails_x.tail_201c's r2 piece,       );
   - BK26, BKK26 (RULING    ; 11-15 ArmBudP lifted arm_stmtP outside the proof). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZChecksum ZApiMisc Deflate DeflateState InflateState.
Import -(notations) ZIface ZChecksum ZApiMisc Deflate DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkXt CkMathCrc CkMathAdler CkMultmodp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit CkZAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs Printf_zlines26.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD
     ZArmsD ZArmsGen SpinePure ArmKitP BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag PA_fr_lib PA_lib PA_minv PA_model PA_hnO PA_mut PA_a26.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import CkCallDP_r2 note_siteG_r2 acct_tailK_r2 ArmBud_r2 stage_consts_r2 stage_siteP_stmt_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A26_W1 P_A26_W2 P_A26_W3 P_A26_M P_A26_L.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_A26.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** a return address is even and below 2^64: by computation (11-15 P_cksumO.v l.70) *)
Local Ltac retpc26 X := rewrite (ret_pc_even X) by (vm_compute; first [reflexivity| split; [discriminate| reflexivity]]).
(** the two band disjointness facts of PA_minv.pconsts_transport (RULING    ) *)
Local Ltac pdj26 := unfold P_BAND_OFF, P_PRIME_OFF; cbn [disjoint_from]; lia.
(** a note's unsigned register argument as args_static wants it (11-15 l.73) *)
Local Ltac lu26 H := split; [clear - H; lia| rewrite unsigned_lit by (clear - H; lia); reflexivity].


(* ===================================================================== *)
(** ** THE ARM                                                           *)
(* ===================================================================== *)
Section Arm26.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> dstate bptr DslZlib.zt DslZlib.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis TW : towrite_stmt.
  Hypothesis STAGE : stage_siteP_stmt librep hp.
  Hypothesis CK : ck_callDP_r2.
  Hypothesis Z26 : zstepD 26%N = ZArmsGen.op_checksum (ptr:=bptr) ps_so set_so_ps.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis tail_rc0_s3_r2 : tail_rc0_s3_r2_stmt.
  Hypothesis BK26 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 26%N.
  Hypothesis BKK26 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 26%N.

  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** cells at / above SPF outside V ride across a site's [presP F (winVP F)] *)
  Local Ltac keepV26 F m m' H PR :=
    eapply (rw_cells_presP_keepO F (winVP F) m m');
      [exact H| exact PR| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia].

  Theorem cksum_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 26%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    (* the two stack bounds every machine piece asks, once (       no lia over the whole context per piece) *)
    assert (SPLO : AddrP.img_hi <= ac_sp F) by (clear - CE ALO AL AH; lia).
    assert (SPHI64 : ac_sp F + 1328 <= 2^64) by (clear - AAB AB47; lia).
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    destruct PSCR as ((scr & SB0) & (hn & SBH) & (hl & SB1) & (loc & SB2)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SBH, SB1, SB2.
    (* ---- the scratch layer: sc_in is there, its pointer cell, its block ---- *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (proj1 (rw_cells_app psegs _ _ [_] _) SCC)) as SC0.
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    (* ---- the model: op_checksum, split ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 26%N d) with (zstepD 26%N d).
    rewrite Z26.
    change (ZArmsGen.op_checksum (ptr:=bptr) ps_so set_so_ps) with (opD_checksum (ptr:=bptr) ps_so set_so_ps).
    rewrite (opD_checksum_split ps_so set_so_ps).
    unfold arm_regsP. rewrite <- P26_ENTRY_arm. unfold wz in *.
    set (P := to_bytes (d_prog d)) in *.
    (* t <- zget ; sc_in is there: no SKIP *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. rewrite T1. cbn [negb].
    (* the op spill word [SPF + 264, SPF + 272) as a word *)
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 hn [] SBH) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw.
    set (w264 := zjunk _) in SBw. rename SBw into OPC.
    (* ==== target_run+0x1170: the op word saved ; sc_in ; stage_bytes' arguments ==== *)
    apply implM_prefix'.
    eapply (op26_s0_r2 _ (ac_sp F) (A1 + 16) 26 (Z_to_bv 64 w264) m FR fc);
      [exact SPLO| exact SPHI64| clear - B1 B4 AH; lia| exact op26_range| exact MEMI| exact OPC| exact SC0|].
    intros m1 MI1 OPC1 SC1 MU1 WM1. apply evt_done.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1) by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| pdj26| pdj26]).
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (SB11 : rw_cells psegs m1 (ac_sp F + 280) [CB 240 hl]) by (eapply rw_cells_transport; [exact SB1| exact MU1| exact WM1| cbn; lia]).
    assert (SB01 : rw_cells psegs m1 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact SB0| exact MU1| exact WM1| cbn; lia]).
    assert (SB21 : rw_cells psegs m1 (ac_sp F + 1168) [CB 56 loc]) by (eapply rw_cells_transport; [exact SB2| exact MU1| exact WM1| cbn; lia]).
    assert (PR01 : presP F (winArmP F) m m1).
    { eapply (presP_out26 F st LA LBL m m1 _); [exact HP| exact AOK| exact MU1| exact WM1|].
      constructor; [right; left; cbn; lia| constructor]. }
    (* ==== inb <- stage SC_IN K_RAW (the stage site, sp = SPF) ==== *)
    eapply implMD_bind.
    { eapply (STAGE F d st m1 c (ac_sp F) (A1 + 16) 0%nat K_RAW FR fc).
      (* THE STAGE SITE's SIDE GOALS, ONE NAMED BULLET EACH, in the order of stage_siteP_stmt's premises *)
      - (* S1  pactx_ok F *) exact AOK.
      - (* S2  MINVC F d st m c *) exact MC1.
      - (* S3  dinv d *) exact DI.
      - (* S4  BUFFER-INDEX: i < 3 *) lia.
      - (* S5  POINTER-CELL: the statics' cell of buffer i holds D *)
        replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia. exact SC1.
      - (* S6  D-RANGE: 0 <= D < 2^64 *) clear - B1 B4 AH. lia.
      - (* S7  KIND: K_RAW or K_ZBUF *) left. reflexivity.
      - (* S8  SP-LOW: ac_lo F + STAGE_DEPTHP <= sp *) unfold STAGE_DEPTHP. clear - ALO. lia.
      - (* S9  SP-HIGH: sp <= ac_sp F *) lia.
      - (* S10 SP-ALIGN: sp mod 8 = 0 *) clear - A16. Z.div_mod_to_equations. lia. }
    cbv beta. intros inb d2 st2 ms2 PO2. unfold stageP_post in PO2. cbv beta iota in PO2.
    destruct PO2 as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m2 & c2 & -> & -> & MC2 & EH2 & EA2 & K12 & MF12 & DI2
                     & ILEN & IBY & INB2 & MU2 & WM2 & PR12).
    cbv beta.
    retpc26 P26_RET_STAGE.
    change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU2.
    unfold STAGE_DEPTHP in MU2.
    pose proof K12 as (J2P & J2C & J2F & J2H & J2T & J2A & J2B & J2S & J2N & J2OB & J2OW & J2DG & J2TE).
    pose proof (mf_pcfe _ _ _ MF12) as PC2.
    (* the frame cells at m2 *)
    assert (OPC2 : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 26)]) by keepV26 F m1 m2 OPC1 PR12.
    assert (SB12 : rw_cells psegs m2 (ac_sp F + 280) [CB 240 hl]) by keepV26 F m1 m2 SB11 PR12.
    assert (SB02 : rw_cells psegs m2 (ac_sp F) [CB 80 scr]) by keepV26 F m1 m2 SB01 PR12.
    assert (SB22 : rw_cells psegs m2 (ac_sp F + 1168) [CB 56 loc]) by keepV26 F m1 m2 SB21 PR12.
    assert (SC2 : rw_cells psegs m2 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact SC1| exact MU2| exact WM2|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - B1 B2 B3 B4 B5 CE ALO AL AH. lia. }
    (* the outgoing band at m2: [SPF, SPF + 48) | the four words' 32 bytes *)
    pose proof (rw_cells_split_CB psegs m2 (ac_sp F) [] 80 scr [] [48; 32]%nat SB02 ltac:(reflexivity)) as SBo.
    cbn [mk_CB_cells app] in SBo.
    lazymatch type of SBo with rw_cells _ _ _ (CB 48 ?a :: CB 32 ?b :: _) => set (jl := a) in SBo; set (jf := b) in SBo end.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBo) as [LOWB2 FR322]. cbn [cells_size csize Nat.add] in FR322. change (Z.of_nat 48) with 48 in FR322.
    clear SBo.
    (* ---- re-open at m2 ---- *)
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof BAND2 as (af2 & rp2 & PC2c).
    pose proof (u8_pre_ofA hp F d2 st m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (E21 & E22 & E23 & E24 & E25 & Erest2).
    (* ---- the model: ct <- dsl_bounded n ---- *)
    eapply (implMD_run_bind (DslPrimD.dsl_bounded Lz (lengthN inb)) (A26D.boundedD (lengthN inb))); [intros st0; apply A26D.dsl_bounded_run|].
    pose proof (bounded_sim hp (ac_pay F) (ac_cfg F) (lengthN inb) d2 c2 REL2 WF2) as (BB & REL3 & WF3 & K23).
    pose proof (boundedD_prstep (lengthN inb) d2) as PS3.
    pose proof (prstep_mf _ _ PS3 PC2) as MF23. pose proof (prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    destruct (A26D.boundedD (lengthN inb) d2) as [ct d3] eqn:EBD.
    rewrite ?EBD in BB, REL3, WF3, K23, MF23, DI3.
    cbn [fst snd] in BB, REL3, WF3, K23, MF23, DI3 |- *.
    clear PS3.
    assert (ENZ : Z.of_N (lengthN inb) = Z.of_nat (length inb)) by (rewrite lengthN_length; lia).
    rewrite ENZ in BB. rewrite ENZ.
    rewrite J2P in BB, REL3. fold P in BB, REL3.
    assert (NB : Z.of_nat (length inb) <= 8192) by exact ILEN.
    set (n := Z.of_nat (length inb)) in *.
    set (cut := Z.of_N ct) in *.
    assert (N0 : 0 <= n) by (subst n; lia).
    assert (CUTE : cut = u16_val c2 P mod (n + 1)).
    { rewrite BB. unfold bounded_val, cap_clamp, DSL_BUF_MAX.
      replace (65536 <? n) with false by (symmetry; apply Z.ltb_ge; clear - NB; lia). reflexivity. }
    assert (CUTR : 0 <= cut <= n).
    { rewrite CUTE. pose proof (Z.mod_pos_bound (u16_val c2 P) (n + 1) ltac:(clear - N0; lia)) as X. clear - X. lia. }
    assert (MF03 : mf 0 d d3).
    { replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact MF12| exact MF23| lia| lia]. }
    pose proof (mf_pcfe _ _ _ MF03) as PC3.
    assert (OB3 : d_out_bytes d3 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF03) as Xa; clear - Xa RM3; lia).
    pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    (* the heavy combine values travel as variables *)
    remember (crc32_combine_m _ _ _) as vcc eqn:Ecc.
    remember (crc32_combine_gen_m _) as vgen eqn:Egen.
    remember (crc32_combine_op_m _ _ _) as vcg eqn:Ecg.
    (* ---- the staged bytes ; the machine values are the model values ---- *)
    set (staged := to_bytes inb) in *.
    assert (LENn : Z.of_nat (length staged) = n) by (subst staged n; rewrite to_bytes_length; reflexivity).
    assert (INBM : map bv_unsigned staged = inb) by (subst staged; apply to_bytes_unsigned; exact IBY).
    assert (FB1 : Forall (fun b => 0 <= b < 256) (zfirstn cut inb)) by (unfold zfirstn; apply bytes_ok_firstn; exact IBY).
    assert (FB2 : Forall (fun b => 0 <= b < 256) (zskipn cut inb)) by (unfold zskipn; apply ByteFacts.bytes_ok_skipn; exact IBY).
    assert (EF1 : map bv_unsigned (firstn (Z.to_nat cut) staged) = zfirstn cut inb) by (unfold zfirstn; rewrite <- firstn_map, INBM; reflexivity).
    assert (EF2 : map bv_unsigned (skipn (Z.to_nat cut) staged) = zskipn cut inb) by (unfold zskipn; rewrite <- skipn_map, INBM; reflexivity).
    assert (EQa : vA26_a staged = adler32_m (adler32_m 0 None) (Some inb))
      by (unfold vA26_a; rewrite INBM; apply adler26_agree; exact IBY).
    assert (EQc : vA26_c (A1 + 16) staged = crc32_m (crc32_m 0 None) (Some inb))
      by (unfold vA26_c; rewrite INBM; apply crc26_agree; exact IBY).
    assert (EQa1 : vA26_a1 staged cut = adler32_m (adler32_m 0 None) (Some (zfirstn cut inb)))
      by (unfold vA26_a1; rewrite EF1; apply adler26_agree; exact FB1).
    assert (EQa2 : vA26_a2 staged cut = adler32_m (adler32_m 0 None) (Some (zskipn cut inb)))
      by (unfold vA26_a2; rewrite EF2; apply adler26_agree; exact FB2).
    assert (EQc1 : vA26_c1 (A1 + 16) staged cut = crc32_m (crc32_m 0 None) (Some (zfirstn cut inb)))
      by (unfold vA26_c1; rewrite EF1; apply crc26_agree; exact FB1).
    assert (EQc2 : vA26_c2 (A1 + 16) staged cut = crc32_m (crc32_m 0 None) (Some (zskipn cut inb)))
      by (unfold vA26_c2; rewrite EF2; apply crc26_agree; exact FB2).
    assert (EQac : vA26_ac n staged cut
                   = adler32_combine_m (adler32_m (adler32_m 0 None) (Some (zfirstn cut inb))) (adler32_m (adler32_m 0 None) (Some (zskipn cut inb))) (n - cut)).
    { unfold vA26_ac. rewrite adler32_combine_agree, EQa1, EQa2. reflexivity. }
    pose proof (vA26_ranges (A1 + 16) n staged cut NB CUTR) as VR.
    pose proof VR as (Ra & Rc & Ra1 & Ra2 & Rc1 & Rc2 & Rg & Gnz).
    assert (Rac : 0 <= vA26_ac n staged cut < 2^32).
    { unfold vA26_ac. apply adler32_combine_model_range; unfold vA26_a1, vA26_a2;
        (apply adler32_z_model_ok; [exact adler_ok_1| apply bytes_map_unsigned]). }
    (* names for the model values *)
    set (am := adler32_m (adler32_m 0 None) (Some inb)) in *.
    set (cm := crc32_m (crc32_m 0 None) (Some inb)) in *.
    set (a1m := adler32_m (adler32_m 0 None) (Some (zfirstn cut inb))) in *.
    set (a2m := adler32_m (adler32_m 0 None) (Some (zskipn cut inb))) in *.
    set (c1m := crc32_m (crc32_m 0 None) (Some (zfirstn cut inb))) in *.
    set (c2m := crc32_m (crc32_m 0 None) (Some (zskipn cut inb))) in *.
    set (acm := adler32_combine_m a1m a2m (n - cut)) in *.
    assert (Rgen : 0 <= vgen < 2^32 /\ vgen mod 2^32 <> 0) by (rewrite Egen, <- crc32_combine_gen_agree; split; [exact Rg| exact Gnz]).
    (* ==== target_run+0x1190: the inlined dsl_bounded ==== *)
    assert (PB2 : u8ro psegs m2 (mv_prog c2) P) by (rewrite E21; unfold u8ro; subst P; rewrite <- J2P; exact PAY2).
    rewrite J2P in PRE2. fold P in PRE2.
    apply implM_prefix'.
    eapply (op26_s1_r2 _ (ac_sp F) n (ac_k F) af2 rp2 c2 P m2 FR fc);
      [exact SPLO| exact SPHI64| split; [exact N0| exact NB]| exact V2| exact PB2| exact MEMI2| exact PRE2
      | rewrite E21, E22; clear - PTOP2 CE ALO AL; unfold zlength in *; lia| exact PC2c|].
    intros m3 z10 z11 z12 z13 V3 PB3 MI3 MU3 WM3.
    rewrite <- CUTE.
    set (c3 := set_pc c2 (u16_pc c2 P)) in *.
    assert (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]).
    assert (BAND3 : PCONSTS_any F m3) by (eapply pconsts_transport; [exact BAND2| exact MU3| exact WM3| pdj26| pdj26]).
    assert (SC3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact SC2| exact MU3| exact WM3|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
    assert (BY3 : bytes_at psegs m3 (A1 + 16) staged).
    { eapply bytes_at_transport; [exact INB2| exact MU3|]. rewrite LENn. cbn [disjoint_from]. clear - NB B4 CE ALO. lia. }
    assert (LOWB3 : rw_cells psegs m3 (ac_sp F) [CB 48 jl]) by (eapply rw_cells_transport; [exact LOWB2| exact MU3| exact WM3| cbn; lia]).
    assert (FR323 : rw_cells psegs m3 (ac_sp F + 48) [CB 32 jf]) by (eapply rw_cells_transport; [exact FR322| exact MU3| exact WM3| cbn; lia]).
    (* ==== target_run+0x1c9c: the twenty checksum calls ==== *)
    assert (LO' : AddrP.img_hi <= ac_lo F) by (clear - CE AL; lia).
    assert (LOSP' : ac_lo F + 128 <= ac_sp F) by (clear - ALO; lia).
    assert (SPHI' : ac_sp F + 1328 <= 2^47) by (clear - AAB AB47; lia).
    assert (PIN1' : 1 <= A1 + 16) by (clear - B1; lia).
    assert (PINB' : A1 + 16 + 8192 <= ac_lo F) by (clear - B4 CE; lia).
    eapply (calls26_r2 FR fc CK (ac_sp F) (ac_lo F) (A1 + 16) n staged cut LENn LO' LOSP' SPHI' PIN1' PINB' NB CUTR VR _ m3 jl jf);
      [exact ST3| exact MI3| exact LOWB3| exact FR323| exact SC3| exact BY3|].
    intros m4 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 vcc' vgen' vcg' Ecc' Egen' Ecg' ST4 MI4 MU4 WM4 LOWB4 CKW4 SC4 BY4.
    unfold ck_words in CKW4.
    (* the combine values are the model's; their ranges from the cks forms (11-15 l.353-366) *)
    assert (Rcc : 0 <= vcc' < 2^32).
    { rewrite Ecc'. unfold crc32_combine, crc32_combine64, crc32_combine_op.
      match goal with |- context [if ?cnd then 0 else _] => destruct cnd end; [lia|].
      apply lxor_bound32; [apply multmodp_range; first [exact Rc1 | (rewrite land_M32; apply Z.mod_pos_bound; lia)]
                          | rewrite land_M32; apply Z.mod_pos_bound; lia]. }
    assert (Rcg : 0 <= vcg' < 2^32).
    { rewrite Ecg'. unfold crc32_combine_op.
      match goal with |- context [if ?cnd then 0 else _] => destruct cnd end; [lia|].
      apply lxor_bound32; [apply multmodp_range; first [exact Rc1 | (rewrite land_M32; apply Z.mod_pos_bound; lia)]
                          | rewrite land_M32; apply Z.mod_pos_bound; lia]. }
    assert (Evgen : vgen' = vgen) by (rewrite Egen', Egen; apply crc32_combine_gen_agree).
    assert (Evcc : vcc' = vcc) by (rewrite Ecc', Ecc, <- EQc1, <- EQc2; apply crc32_combine_agree; exact Rc1).
    assert (Evcg : vcg' = vcg) by (rewrite Ecg', Ecg, <- EQc1, <- EQc2, Evgen; apply crc32_combine_op_agree; [exact Rc1| clear - Rgen; lia]).
    clear Ecc' Egen' Ecg'. subst vcc' vgen' vcg'.
    (* the machine values renamed to the model's *)
    rewrite EQc, EQa1, EQa2 in CKW4.   (* r2: the four words a2, a1, c, c (no a word; 11-15 had five) *)
    rewrite ?EQa, ?EQa2, ?EQc1, ?EQc2, ?EQac.
    rewrite EQa in Ra. rewrite EQc in Rc. rewrite EQa1 in Ra1. rewrite EQa2 in Ra2. rewrite EQc1 in Rc1. rewrite EQc2 in Rc2. rewrite EQac in Rac.
    (* ==== target_run+0x1e00: the agree word ; the first note's arguments ==== *)
    eapply (op26_agree_r2 _ (ac_sp F) n cut am cm a1m a2m c1m c2m acm vcc vgen vcg m4 FR fc);
      [exact SPLO| exact SPHI64| exact Ra| exact Rc| exact Rac| clear - Rcc; lia| clear - Rcg; lia| exact CKW4|].
    apply evt_done.
    (* ---- the invariant at m4: V's cursor moved (the bounded read), the stack below SPF + 80 written ---- *)
    assert (MU24 : munch [(ac_sp F + 520 + 16, ac_sp F + 520 + 24); (ac_lo F, ac_sp F + 80)] m2 m4).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU3]| eapply munch_weaken; [| exact MU4]];
        unfold sub_fp; cbn [outside]; intros; lia. }
    assert (WM24 : wmono psegs m2 m4) by (eapply wmono_trans; [exact WM3| exact WM4]).
    assert (V4 : VAT psegs m4 (ac_sp F + P_V_OFF) c3).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4| rewrite vcells_size; cbn; lia]. }
    assert (BAND4 : PCONSTS_any F m4) by (eapply pconsts_transport; [exact BAND3| exact MU4| exact WM4| pdj26| pdj26]).
    assert (EAR3 : mv_arena c3 = mv_arena c2) by reflexivity.
    assert (EHV3 : mv_h c3 = mv_h c2) by reflexivity.
    assert (MC4 : MINVC F d3 st m4 c3).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d2 d3 st m2 m4 _ c2 c3 LA2 LBL2 errv2);
        try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB12| exact IB22| exact IB32
                  | exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact BAND4| exact MU24| exact WM24| exact MI4| exact ST4| exact V4| exact REL3| exact WF3
                  | exact E3A| exact E3H| exact E3T| exact E3B| exact E3P| exact E3C| exact E3S| exact E3N| exact EAR3| exact EHV3].
      all: try (eapply arena_chain_blocks_of; exact CH2).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PR24 : presP F (winArmP F) m2 m4).
    { eapply (presP_out26 F st LA2 LBL2 m2 m4 _); [exact HP2| exact AOK| exact MU24| exact WM24|].
      constructor; [right; right; cbn; lia| constructor; [left; cbn; lia| constructor]]. }
    assert (OPC4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 26)]) by (eapply rw_cells_transport; [exact OPC2| exact MU24| exact WM24| cbn; lia]).
    assert (SB14 : rw_cells psegs m4 (ac_sp F + 280) [CB 240 hl]) by (eapply rw_cells_transport; [exact SB12| exact MU24| exact WM24| cbn; lia]).
    assert (SB24 : rw_cells psegs m4 (ac_sp F + 1168) [CB 56 loc]) by (eapply rw_cells_transport; [exact SB22| exact MU24| exact WM24| cbn; lia]).
    (* ---- the three lines ---- *)
    unfold tail26. rewrite !Z.eqb_refl. cbn [andb].
    change (if ((am =? acm) && (cm =? vcc) && (cm =? vcg))%bool then 1 else 0) with (Z.b2z (agree3 am cm acm vcc vcg)).
    assert (Ragree : -2^31 <= Z.b2z (agree3 am cm acm vcc vcg) < 2^31) by (destruct (agree3 am cm acm vcc vcg); cbn; lia).
    assert (Rn64 : 0 <= n < 2^64) by (clear - N0 NB; lia).
    assert (Rcut64 : 0 <= cut < 2^64) by (clear - CUTR NB; lia).
    (* ==== note 1: "checksum n=.. cut=.. adler=.. crc=.. agree=.." ==== *)
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d3 st m4 c3 ZF_checksum_n _
                [PA_lu n; PA_lu cut; PA_lu am; PA_lu cm; PA_i (Z.b2z (agree3 am cm acm vcc vcg))] P26_FMT1 [] []).
      (* THE NOTE SITE's SIDE GOALS (first note), ONE NAMED BULLET EACH, in the order of note_siteG_r2_body's premises *)
      - (* N1  pactx_ok F *) exact AOK.
      - (* N2  MINVC F d st m c *) exact MC4.
      - (* N3  FRAME: the caller's cells from sp to SPF: none *) apply rw_cells_nil17; lia.
      - (* N4  FRAME-SIZE: sp + |frame| = ac_sp F *) cbn; lia.
      - (* N5  SP-ALIGN: sp mod 16 = 0 *) exact A16.
      - (* N6  SP-LOW: ac_lo F + P_VNOTE_DEPTH_r2 <= sp *) unfold P_VNOTE_DEPTH_r2; lia.
      - (* N7  STW-BYTES: no stack word *) cbn [u64s map app]; apply bytes_at_nil; lia.
      - (* N8  FMT: fmt_static A fmt = true *) vm_compute; reflexivity.
      - (* N9  ARGS: args_static (the six argument registers ++ stw) args *)
        cbn [args_static_r2 arg_static_r2 app].
        split; [lu26 Rn64|]. split; [lu26 Rcut64|]. split; [lu26 Ra|]. split; [lu26 Rc|]. split; [| exact I].
        split; [exact Ragree| destruct (agree3 am cm acm vcc vcg); vm_compute; reflexivity].
      - (* N10 RENDERS: renders fmt args line *) apply zline_checksum; assumption.
      - (* N11 FP-CALLS: fp_calls .. = [] *) vm_compute; reflexivity.
      - (* N12 LINE-LEN: 1 <= zlength line <= 239 *) apply l26_1_len.
      - (* N13 LINE-BYTES *) line_bytes.
      - (* N14 STW-TOP: sp + 8 * zlength stw <= ac_sp F + 520 *) unfold zlength; cbn [length Z.of_nat]; lia.
      - (* N15 OUT-ROOM: d_out_bytes d + 239 < 2^63 *) exact OB3.
      - (* N16 frm0 fc *) exact FRM. }
    cbv beta. intros [] d5' st5 ms5 PO5.
    destruct PO5 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR5 & fc5 & m5 & -> & FRM5 & Ed5 & MC5 & FRc5 & PR5 & MU5 & WM5).
    cbn [snd] in Ed5. subst d5'. cbn [snd] in MC5.
    set (l1 := s"checksum n=" ++ _ ++ _) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply l26_1_len).
    assert (DI5 : dinv (vnote_d_r2 true l1 d3)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OB3| exact DI3]).
    assert (MF05 : mf 1 d (vnote_d_r2 true l1 d3)).
    { replace 1 with (0 + 1) by reflexivity. eapply mf_trans; [exact MF03| apply vnote_d_mf; [clear - LL1; lia| exact PC3]| lia| lia]. }
    set (d5 := vnote_d_r2 true l1 d3) in *.
    match type of MC5 with MemInvPc _ _ _ _ _ _ ?cx => set (c5 := cx) in * end.
    retpc26 P26_RET_N1.
    assert (OB5 : d_out_bytes d5 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as Xa; clear - Xa RM3; lia).
    pose proof (mf_pcfe _ _ _ MF05) as PC5.
    assert (CKW5 : rw_cells psegs m5 (ac_sp F + 48) [C8 (Z_to_bv 64 a2m); C8 (Z_to_bv 64 a1m); C8 (Z_to_bv 64 cm); C8 (Z_to_bv 64 cm)])
      by keepV26 F m4 m5 CKW4 PR5.
    (* ==== target_run+0x1e50: the second note's arguments ; note 2: "  adler_z=.. a1=.. a2=.. comb=.." ==== *)
    apply implM_prefix'.
    eapply (op26_n2_r2 _ (ac_sp F) a1m a2m cm m5 FR5 fc5); [exact SPLO| exact SPHI64| exact CKW5|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5 st5 m5 c5 ZF_adler_z _
                [PA_lu am; PA_lu a1m; PA_lu a2m; PA_lu acm] P26_FMT2 [] []).
      - (* N1  pactx_ok F *) exact AOK.
      - (* N2  MINVC F d st m c *) exact MC5.
      - (* N3  FRAME: none *) apply rw_cells_nil17; lia.
      - (* N4  FRAME-SIZE *) cbn; lia.
      - (* N5  SP-ALIGN *) exact A16.
      - (* N6  SP-LOW *) unfold P_VNOTE_DEPTH_r2; lia.
      - (* N7  STW-BYTES: no stack word *) cbn [u64s map app]; apply bytes_at_nil; lia.
      - (* N8  FMT *) vm_compute; reflexivity.
      - (* N9  ARGS *)
        cbn [args_static_r2 arg_static_r2 app].
        split; [lu26 Ra|]. split; [lu26 Ra1|]. split; [lu26 Ra2|]. split; [lu26 Rac| exact I].
      - (* N10 RENDERS *) apply zline_adler_z; assumption.
      - (* N11 FP-CALLS *) vm_compute; reflexivity.
      - (* N12 LINE-LEN *) apply l26_2_len.
      - (* N13 LINE-BYTES *) line_bytes.
      - (* N14 STW-TOP *) unfold zlength; cbn [length Z.of_nat]; lia.
      - (* N15 OUT-ROOM *) exact OB5.
      - (* N16 frm0 fc *) exact FRM5. }
    cbv beta. intros [] d6' st6 ms6 PO6.
    destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
    cbn [snd] in Ed6. subst d6'. cbn [snd] in MC6.
    set (l2 := s"  adler_z=" ++ _ ++ _) in *.
    assert (LL2 : 1 <= zlength l2 <= 239) by (subst l2; apply l26_2_len).
    assert (DI6 : dinv (vnote_d_r2 true l2 d5)) by (apply vnote_d_dinv; [clear - LL2; lia| exact OB5| exact DI5]).
    assert (MF06 : mf 2 d (vnote_d_r2 true l2 d5)).
    { replace 2 with (1 + 1) by reflexivity. eapply mf_trans; [exact MF05| apply vnote_d_mf; [clear - LL2; lia| exact PC5]| lia| lia]. }
    set (d6 := vnote_d_r2 true l2 d5) in *.
    match type of MC6 with MemInvPc _ _ _ _ _ _ ?cx => set (c6 := cx) in * end.
    retpc26 P26_RET_N2.
    assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF06) as Xa; clear - Xa RM3; lia).
    pose proof (mf_pcfe _ _ _ MF06) as PC6.
    (* ==== target_run+0x1e70: the third note's arguments ; note 3: "  crc_z=.. c1=.. c2=.. comb=.. gen=.. op=.." ==== *)
    pose proof MC6 as (LA6 & LBL6 & errv6 & V6 & REL6 & WF6 & BAND6 & _).
    destruct BAND6 as (af6 & rp6 & PC6c).
    apply implM_prefix'.
    eapply (op26_n3_r2 _ (ac_sp F) (ac_k F) af6 rp6 m6 FR6 fc6); [exact SPLO| exact SPHI64| exact PC6c|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c6 ZF_crc_z _
                [PA_lu cm; PA_lu c1m; PA_lu c2m; PA_lu vcc; PA_lu vgen; PA_lu vcg] P26_FMT3 [] []).
      - (* N1  pactx_ok F *) exact AOK.
      - (* N2  MINVC F d st m c *) exact MC6.
      - (* N3  FRAME: none *) apply rw_cells_nil17; lia.
      - (* N4  FRAME-SIZE *) cbn; lia.
      - (* N5  SP-ALIGN *) exact A16.
      - (* N6  SP-LOW *) unfold P_VNOTE_DEPTH_r2; lia.
      - (* N7  STW-BYTES: no stack word *) cbn [u64s map app]; apply bytes_at_nil; lia.
      - (* N8  FMT *) vm_compute; reflexivity.
      - (* N9  ARGS *)
        cbn [args_static_r2 arg_static_r2 app].
        split; [lu26 Rc|]. split; [lu26 Rc1|]. split; [lu26 Rc2|]. split; [lu26 Rcc|]. split; [lu26 Rgen|]. split; [lu26 Rcg| exact I].
      - (* N10 RENDERS *) apply zline_crc_z; try assumption; clear - Rcc Rcg Rgen; lia.
      - (* N11 FP-CALLS *) vm_compute; reflexivity.
      - (* N12 LINE-LEN *) apply l26_3_len.
      - (* N13 LINE-BYTES *) line_bytes.
      - (* N14 STW-TOP *) unfold zlength; cbn [length Z.of_nat]; lia.
      - (* N15 OUT-ROOM *) exact OB6.
      - (* N16 frm0 fc *) exact FRM6. }
    cbv beta. intros [] d7' st7 ms7 PO7.
    destruct PO7 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
    cbn [snd] in Ed7. subst d7'. cbn [snd] in MC7.
    set (l3 := s"  crc_z=" ++ _ ++ _) in *.
    assert (LL3 : 1 <= zlength l3 <= 239) by (subst l3; apply l26_3_len).
    assert (DI7 : dinv (vnote_d_r2 true l3 d6)) by (apply vnote_d_dinv; [clear - LL3; lia| exact OB6| exact DI6]).
    assert (MF07 : mf 3 d (vnote_d_r2 true l3 d6)).
    { replace 3 with (2 + 1) by reflexivity. eapply mf_trans; [exact MF06| apply vnote_d_mf; [clear - LL3; lia| exact PC6]| lia| lia]. }
    set (d7 := vnote_d_r2 true l3 d6) in *.
    match type of MC7 with MemInvPc _ _ _ _ _ _ ?cx => set (c7 := cx) in * end.
    retpc26 P26_RET_N3.
    (* ---- the window from m to m7: inside winArmP ---- *)
    assert (PR47 : presP F (winVP F) m4 m7) by (eapply presP_trans; [exact PR5| eapply presP_trans; [exact PR6| exact PR7]]).
    assert (PRA07 : presP F (winArmP F) m m7).
    { eapply presP_trans; [exact PR01|]. eapply presP_trans; [eapply presP_weakenO; [exact (winVP_arm F)| exact PR12]|].
      eapply presP_trans; [exact PR24| eapply presP_weakenO; [exact (winVP_arm F)| exact PR47]]. }
    (* ---- the four scratch bands at m7 ---- *)
    assert (OPC7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 26)]) by keepV26 F m4 m7 OPC4 PR47.
    assert (SB17 : rw_cells psegs m7 (ac_sp F + 280) [CB 240 hl]) by keepV26 F m4 m7 SB14 PR47.
    assert (SB27 : rw_cells psegs m7 (ac_sp F + 1168) [CB 56 loc]) by keepV26 F m4 m7 SB24 PR47.
    assert (LOWB7 : rw_cells psegs m7 (ac_sp F) [CB 48 jl]) by keepV26 F m4 m7 LOWB4 PR47.
    assert (CKW7 : rw_cells psegs m7 (ac_sp F + 48) [C8 (Z_to_bv 64 a2m); C8 (Z_to_bv 64 a1m); C8 (Z_to_bv 64 cm); C8 (Z_to_bv 64 cm)])
      by keepV26 F m4 m7 CKW4 PR47.
    assert (PSCR7 : pscratch F m7).
    { unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF.
      split; [exact (out_band26 m7 (ac_sp F) jl _ _ _ _ LOWB7 CKW7)|].
      split; [exact (hn_cb8 m7 (ac_sp F + 264) _ OPC7)|]. split; [exists hl; exact SB17| exists loc; exact SB27]. }
    assert (AF7 : arm_frame d d7) by (eapply mf_arm_frame; [exact MF07| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    (* ==== ret DSL_OK ; target_run+0x1e9c: the restores ; the rc 0 digest piece ; the accounting ==== *)
    apply implMD_ret. apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 26%N d d7 m m7 st7 c7 DSL_OK AOK NOK NLE NSK ltac:(unfold DSL_OK; lia) MC7 PSCR7 PRA07 DI7 AF7)
      as (WFC7 & V7' & MEMI7' & SP0 & SPB & PRIME7 & TK).
    pose proof MC7 as (LA7 & LBL7 & errv7 & _ & _ & _ & BAND7 & _).
    destruct BAND7 as (af7 & rp7 & PC7c).
    eapply (op26_s7_r2 _ (ac_sp F) 26 (ac_k F) af7 rp7 m7 FR7 fc7); [exact SPLO| exact SPHI64| exact op26_range| exact PC7c| exact OPC7|].
    rewrite PKC.
    (* the register file is plregs (s4 = SPF + 712, s5 = 1, s6 = cfg, s7 = SPF + 1096, s8 = statics, s9 = basis, s10 = cfg_len) *)
    eapply (tail_rc0_s3_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c7 FR7 fc7 WFC7 m7 26); [lia| exact V7'| exact MEMI7'|].
    eapply TK. exact FRM7.
  Qed.

  (** THE SEGMENT: the xB form by the shared budget lift (RULING    , sites/ArmBud_r2.v) *)
  Theorem P_A26_proof : P_A26_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A26_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 26%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 26%N cksum_core) BK26 BKK26).
  Qed.
End Arm26.
