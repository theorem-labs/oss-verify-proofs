(*                      (claim A_A14, route file of the row's top): r2 port of         D17b/DUA/Sp/A14_infnewA.v (replay 0),
   from           's relabel base e12, by hand for the r2 ASan pin           THE r2 SHAPE: the arm's WALK in continuation
   form, [infnew14_walkA]: from the arm's entry (target_run+0xba4) at the model's ZArmsGen.op_inf_new to three ends given as
   premises, as A14_tlA's KOK / KERR: KSKIP at the SKIP tail target_run+0x2ba0 (the live cap; 11-15: the rc 2 entry), KOK
   at target_run+0x2adc, KERR back from note_msg at target_run+0x38cc. The row's top (Pf/A_A14_proof.v) instantiates the
   ends with A_tr_skipA.arm_skipQA and A_tr_closeA's self-accounting predicates and closes them (11-15: in this file).
   r2 changes, each by the r2 listing: the op index in s4 (no 11-15 park in the frame word 496: a14A_s2 / st496_closeA /
   AFrameWA.ascr_set496 are gone, X stays); the register file ArmStmtA.arm_regsA (s6 = SHB, s10 = V, s7 / s8 / s9 / s11 as
   it fixes them, s8 = the block / the stream inside the walk); the frame words 184 (p_target_run__394), 264, 456, 496
   (A38_kitA.aframe_slots38A r2); the link's p + 80 shadow check before the hooks (its byte from the heap interface's
   ablock_shadow across the memset); H_flag's names through H_flagP (dsl_flag_spec_r2). The 11-15 header follows. *)
(* r2 (      ,                 ,           ; G2, the ORIGINAL (no-patch) ASan image). Nothing here is called
   proved. r0 / r1 were never compiled; this edition's body is the scratch draft-check that built in my trial tree
   (S4Draft14 r5 82239c8d, tag s4d6).
   Orig/DUA/Sp/A14_infnewA.v: THE TOP OF ARM 14 (OP_INF_NEW) OF THE ORIGINAL target_run (dsl_step inlined):
         's statement `ArmStmtAS.arm_stmtAxTS .. 14` (an arm with an inlined dsl_zalloc), AT THE CONCRETE LIBRARY
   REPRESENTATION, IN THE SHAPE OF       's ARM 3 TOP (F/s6/g2/arm3/A3_defnewA.r1.v b4cfbe30 and its zalloc
   piece A3_zaA.r1.v 5dc296d9; read, not Required).
   THE MODEL IS THE PATCHED ARM's (ZArmsGen.op_inf_new).
   BUILT OVER: the contract set r4 (ArmStmtA r4 8a1e23ed, A_tr_closeA r4 b44dc692, ..), A8_axA r4 351d66f7,
   A_copyTA pf-r4 74218dbb, A8_tailA r3 aae190c7, A38_kitA r2c 60767b9b, A4_ubA r1 b61ab580, ATopKitA r4 5e58b3ed,
   AFrameWA r4 b05cc180, A_zinlA pf-r8 040af04a, ASegKitA r7 bd3575fa,       's A14_segA 0460d013 and A14_accA r1
           , and my tail Orig/DUA/Sp/A14_tlA.v          
   THE PATH:
   - a14A_s1: THE FIRST INLINED BYTE READ (the base's low part), closed by A38_kitA.rd8_closeA;
   - a14A_s2: THE OP INDEX IS STORED IN THE FRAME WORD 496: A38_kitA.st496_closeA;
   - THE SECOND READ AND THE INLINED dsl_flag, two machine paths with ONE model path:
       the program not exhausted: a14A_s3 (rd8_closeA), then a14A_s4 (the flag's refill read, FUSED by the
         compiler with the read before it, and the two reservoir stores: A38_kitA.flag_closeA);
       the program exhausted: a14A_s3m: ONE memory change (the reservoir stored as bits 0 / count 7): the read's
         close at the same memory ([u8_exhaustedA]) and the flag's close over that one change;
     both end at target_run + 0x1b50 with s2 = the window bits (ASegKitA.iwb5S; the model's ZArmsGen.iwb_of by
     [iwb_of_iwb5A]) and s3 = the flag; the rest of the walk is stated once ([REST] inside the proof);
   - a14A_cap: the live cap: over 4 MiB -> the model's dsl_zalloc refuses ([zalloc14_refusedA]), SKIP, THE rc 2
     ENTRY (      's arm_rc2QA); else [za14_siteA] (the grant: the malloc, a14A_mal, the memset, a14A_link, over
           's A_zinlA raw layer) and A_zinlA.zinl_siteA: the invariant opened at the grown arena list;
   - a14A_hooks: the stream's two hooks (fa_ready = 1), the invariant closed over the hooks' window
     (A_pendGA.minvc_close_callA_fpk), the fresh z_stream assembled ([fresh14_splitA]);
   - the init call, the note, dsl_hput or note_msg: A14_tlA.new14_tailA, its two ends named HERE: rc 0 at
     target_run + 0x2b94 with       's arm_selfQA, rc 1 at + 0x3b7c with arm_selfQ8A.
   THE WALK's POST IS THE DISJUNCTION arm_rc2QA \/ arm_selfQA (A14_accA.A_ACC0, 0) \/ arm_selfQ8A
   (A14_accA.A_ACC1_14, 1); the two self ends close by A_tr_closeA.implMDA_modifyA, A14_accA.accA_rc0 / accA_rc1,
   acct_digest_rc0A / acct_digest_rc1A and arm_cnt0_evtA / arm_cnt1_evtA.
   RESTATED HERE (            's word through             , after            they stand in a head Section, marked,
   until A38_kitA r3 / AFrameWA brings them): FIVE lemmas of       's A3_defnewA r1, with arm 14's names, each
   marked "FROM A3_defnewA r1 .. TO BE RE-POINTED TO A KIT": [ret_pc_acc1_14A], [zalloc14_refusedA],
   [fresh14_splitA], [aframe_slots14A], [aframe_hi14A]. MINE, "CANDIDATE FOR A KIT": [iwb_of_iwb5A],
   [iwb5A_range], [u8_exhaustedA]. [za14_siteA] is A3_zaA.za3_siteA's statement and lines over arm 14's pieces.
   OVER THE SET (      's rows note         , section 4): this text calls no site of its own (the tail does);
   it reads the frame top at ONE line: za14_siteA's weak premise `S1 + 672 <= al_top L` (marked FRAME-TOP); the
   zalloc entry A_zinlA.zinl_pre_of_minvA takes `sp <= ac_sp F - 32` at sp = ac_s1 F.
   THE FRAME WORDS ASKED BY A FOOTPRINT (the frame's footprint over the set is 672 bytes from ac_s1 F): 168, 264,
   496 (A38_kitA.frame_rngs38A), 472 and 512 (inside za14_siteA, from A_zinlA.zinl_preA's stack range), 512 and
   528 (accA_rc1, from arm_endRA's 672): the highest is 528 + 8 = 536. The frame's last 128 bytes (576 .. 704)
   are named only as CELLS ([aframe_hi14A], for target_run's record kept across the arm: a memory equality).
   THE MODEL's ALLOC-FAILURE LEAF (`dsl_zalloc .. None => unrD`): [za14_siteA] never enters it (the bind's post
   at `None` is False: ImplAKit.implMDA_amalloc asks nothing of the machine at `None`); that the leaf is
   unreachable in the model's run tree is `ModelOKD.model_okD` (Orig/DslSpec/ModelOKD.v          l.132) through
   `ZTopDsl.model_okD_stmt` (Orig/DslSpec/ZTopDsl.v           MOKP / MOKU l.80-81, the limit lemmas l.84-85, the
   trees l.87-95).
   SECTION VARIABLES of [infnew14_A]: RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
   SECTION HYPOTHESES (27): Z14 (the arm family has op_inf_new at index 14), GS_ACI, ACI_DSLC, ACI_ERRNO,
   ACI_GOTSTD, ACI_STDC, ACI_AUXV, ACI_FILE, ACI_BUF, ACI_SSP, ACI_BUFH, ACI_RSEG, HCI, MSETF (the memset), and
   the tail's: HPUT, NSITE_P, NSITE_Q, NMSG_H (the opened sites), TFP, TAR, PI, SDF, SIF, TRF (laws of the
   representation), IW1, IW2 (the two init calls), VERS (the version string). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateCarDef.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_hookStmt A_i2wStmt A_i1wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA RtCellsHeapA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* r2: H_flag's names (dsl_flag_spec_r2) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA ShadowKitA RelroLawsA A_nsiteS A_nsiteSo A_notemsgS ArmKitM1A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_ksiteS A_ksiteA LibRepAP A_hputLS A_pendGA A_pendCloseA A_wisiteA A_copyTA A_copyZA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A8_tailA A_inlrdPA A_tr_closeA ASpPres AFpZoneA ATopKitA ASpKit ASpKitS A4_ubA A38_kitA ASegKitA A_zinlA A14_segA A14_tlA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
(*      (proof only, this file): the tail's model term A14_tlA.inew_kA is op_inf_new's continuation by conversion; unfolding
   it first spares the kernel a slow comparison at each tail call (Qed 4.10 -> 1.34 s u, stub bisection s12 / s14) *)
Local Strategy expand [A14_tlA.inew_kA A14_tlA.inew_line].
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.
Local Notation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
Local Notation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
Local Notation zgrantA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
Local Notation Z8 n := (repeat (Z_to_bv 8 0) n).

(** CANDIDATE FOR A KIT: the model's ZArmsGen.iwb_of at the two choices is the machine's ASegKitA.iwb5S at the two
    bytes (the inflate analog of A3_defnewA's wb_of_wb3) *)
Lemma iwb_of_iwb5A : forall b1 b2, 0 <= b1 < 256 -> 0 <= b2 < 256 ->
  ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N b1 mod 8)) (Z.to_N b2 mod 5) = ASegKitA.iwb5S (Z.land b1 7) (b2 mod 5).
Proof.
  intros b1 b2 R1 R2. unfold ZArmsGen.iwb_of.
  rewrite (ATopKitA.choice_zA b1 8) by lia. change (Z.of_N 8) with 8.
  replace (Z.land b1 7) with (b1 mod 8) by (symmetry; apply (Z.land_ones b1 3); lia).
  assert (E : (Z.to_N b2 mod 5 = Z.to_N (b2 mod 5))%N)
    by (change 5%N with (Z.to_N 5); rewrite <- Z2N.inj_mod by lia; reflexivity).
  rewrite E. pose proof (Z.mod_pos_bound b2 5 ltac:(lia)) as M.
  destruct (Z.eq_dec (b2 mod 5) 0) as [E0|N0]; [rewrite E0; cbn [Z.to_N N.eqb Pos.eqb ASegKitA.iwb5S]; lia|].
  destruct (Z.eq_dec (b2 mod 5) 1) as [E1|N1]; [rewrite E1; cbn [Z.to_N N.eqb Pos.eqb ASegKitA.iwb5S]; lia|].
  destruct (Z.eq_dec (b2 mod 5) 2) as [E2|N2]; [rewrite E2; cbn [Z.to_N N.eqb Pos.eqb ASegKitA.iwb5S]; lia|].
  destruct (Z.eq_dec (b2 mod 5) 3) as [E3|N3]; [rewrite E3; cbn [Z.to_N N.eqb Pos.eqb ASegKitA.iwb5S]; lia|].
  assert (E4 : b2 mod 5 = 4) by lia. rewrite E4. cbn [Z.to_N N.eqb Pos.eqb ASegKitA.iwb5S]. lia.
Qed.

(** CANDIDATE FOR A KIT: the window bits' range (the patched A_infnewA.iwb_rangeNA's content, at iwb5S) *)
Lemma iwb5A_range : forall bs b2, 0 <= bs < 8 -> -15 <= ASegKitA.iwb5S bs (b2 mod 5) <= 47.
Proof.
  intros bs b2 R. pose proof (Z.mod_pos_bound b2 5 ltac:(lia)) as M.
  destruct (Z.eq_dec (b2 mod 5) 0) as [E0|N0]; [rewrite E0; cbn [ASegKitA.iwb5S]; lia|].
  destruct (Z.eq_dec (b2 mod 5) 1) as [E1|N1]; [rewrite E1; cbn [ASegKitA.iwb5S]; lia|].
  destruct (Z.eq_dec (b2 mod 5) 2) as [E2|N2]; [rewrite E2; cbn [ASegKitA.iwb5S]; lia|].
  destruct (Z.eq_dec (b2 mod 5) 3) as [E3|N3]; [rewrite E3; cbn [ASegKitA.iwb5S]; lia|].
  assert (E4 : b2 mod 5 = 4) by lia. rewrite E4. cbn [ASegKitA.iwb5S]. lia.
Qed.

(** CANDIDATE FOR A KIT: a byte read that sees an exhausted program: no change of V's record, the byte is 0 *)
Lemma u8_exhaustedA : forall (c : vmc) (P : list byte), mv_frame_end c <= mv_pc c ->
  set_pc c (u8_pc c) = c /\ u8_val c P = 0.
Proof.
  intros c P H. unfold u8_pc, u8_val.
  replace (mv_pc c <? mv_frame_end c) with false by (symmetry; apply Z.ltb_ge; exact H).
  split; [destruct c; reflexivity| reflexivity].
Qed.

(* r2: 11-15's ret_pc_acc1_14A (the rc 1 piece's address is even) moved to the row's top, which closes that end *)

Section Loc14.
  Context {rc : runConstT}.

  (** FROM A3_defnewA r1 l.164-183 ([zalloc3_refusedA], word for word); TO BE RE-POINTED TO A KIT: the model's
      dsl_zalloc(112) when the live cap is exceeded: nothing is done, the result is (false, d) *)
  Lemma zalloc14_refusedA : forall (RESV : list (Z * Z)) (RNG : footprint) (d : DS) (s : PStateA)
      (Q : bool * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    4194304 < d_live d + 128 -> 0 <= d_live d ->
    Q (false, d) s RNG ms ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N 112) d) s Q ms.
  Proof.
    intros RESV RNG d s Q ms GT L0 HQ.
    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_getD.
    cbv beta zeta.
    destruct (N.ltb_spec 65536 (Z.to_N 112)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 112))) as [LBIG|LOK].
    - cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_retD.
      apply evt_done. exact HQ.
    - exfalso. apply N2Z.inj_le in LOK. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia. cbn in LOK. lia.
  Qed.

  (** FROM A3_defnewA r1 l.187-206 ([fresh3_splitA], word for word); TO BE RE-POINTED TO A KIT: a zeroed 112-byte
      payload in the cell form of A_i2wStmt.fresh_zstreamA *)
  Lemma fresh14_splitA : forall (m : mem) (B : Z),
    rw_cells psegs m B [CB 112 (Z8 112)] ->
    rw_cells psegs m B [CB 64 (Z8 64)]
    /\ rw_cells psegs m (B + 64) [C8 (wz 0); C8 (wz 0)]
    /\ rw_cells psegs m (B + 80) [C8 (wz 0); CB 24 (Z8 24)].
  Proof.
    intros m B H.
    assert (R : rw_cells psegs m B ([CB 64 (Z8 64)] ++ [C8 (wz 0); C8 (wz 0)] ++ [C8 (wz 0); CB 24 (Z8 24)])).
    { eapply InitMem.rw_cells_recast; [exact H| | | reflexivity].
      - cbn. repeat split; first [reflexivity | exact I].
      - ASegKitA.le_bytes_eqS. }
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m B _ _)) in R.
    destruct R as [R1 R2].
    change (Z.of_nat (cells_size [CB 64 (Z8 64)])) with 64 in R2.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (B + 64) _ _)) in R2.
    destruct R2 as [R2 R3].
    change (Z.of_nat (cells_size [C8 (wz 0); C8 (wz 0)])) with 16 in R3.
    replace (B + 64 + 16) with (B + 80) in R3 by lia.
    exact (conj R1 (conj R2 R3)).
  Qed.

  (** FROM A3_defnewA r1 l.210-222 ([aframe_slots3A], with arm 14's constant names); TO BE RE-POINTED TO A KIT
      (AFrameWA). r2: the frame words arm 14 reads on the r2 pin: 184 = p_target_run__394 (the hooks' fa_ready base),
      264 = the live cap constant (ASpFrame.A_ZCAP_80), 496 = &V.arena (r2 ArmStmtA.aflo_cells, words 23, 33, 62);
      the shadow base at 456 is A38_kitA.aframe_slots38A's *)
  Lemma aframe_slots14A : forall F T X hv sn st h2 fsv (m : mem), aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 184) [C8 (wz A14_segA.A14_P394)]
    /\ rw_cells psegs m (ac_s1 F + 264) [C8 (wz A14_segA.A14_CAPC)]
    /\ rw_cells psegs m (ac_s1 F + 496) [C8 (wz (V_A F + 176))].
  Proof.
    intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H.
    pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F)
                                (aflo_cells (ac_fr F) T X) (C8 hv :: afhi_cells sn st h2 fsv)) H)) as H0.
    split; [| split].
    - exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 23 H0)).
    - exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 33 H0)).
    - exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 62 H0)).
  Qed.

  (** FROM A3_defnewA r1 l.226-242 ([aframe_hiA], word for word); TO BE RE-POINTED TO A KIT (AFrameWA): the
      frame's last 128 bytes (target_run's record), whatever the scratch words hold *)
  Lemma aframe_hi14A : forall F T X hv sn st h2 fsv (m : mem), cells_size fsv = 104%nat ->
    aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 576) (afhi_cells sn st h2 fsv)
    /\ Z.of_nat (cells_size (afhi_cells sn st h2 fsv)) = 128.
  Proof.
    intros F T X hv sn st h2 fsv m FSV H. unfold aframeA, aframe_cells in H.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F)
                                (aflo_cells (ac_fr F) T X) (C8 hv :: afhi_cells sn st h2 fsv)) H)) as H1.
    rewrite aflo_cells_size in H1. change (Z.of_nat 568) with 568 in H1.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F + 568)
                                [C8 hv] (afhi_cells sn st h2 fsv)) H1)) as H2.
    change (Z.of_nat (cells_size [C8 hv])) with 8 in H2.
    replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) in H2 by lia.
    split; [exact H2|].
    pose proof (aframe_cells_size (ac_fr F) T X hv sn st h2 fsv FSV) as E.
    unfold aframe_cells in E. rewrite cells_size_app, aflo_cells_size in E. cbn [cells_size csize] in E. lia.
  Qed.
End Loc14.

(** THE GRANT OF ARM 14's INLINED dsl_zalloc(112), FROM THE MALLOC CALL ON, as one statement of the model's
    dsl_zalloc:       's A3_zaA.za3_siteA (r1 5dc296d9) over arm 14's pieces (a14A_mal, a14A_link) and
                            ; the memory side is       's A_zinlA raw layer, cited. THE POST: the model's result
    (true, zgrantA d p 128), A_zinlA.zinl_rawA at the site's sp, the machine at target_run + 0x1be4 (A14_KH)
    with a0 = the block + 80, a3 = SHB, s8 = the block *)
Section Za14A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Variable RESV : list (Z * Z).

  (* r2: the link reloads s6 (the shadow base) and leaves V in s10: the post's s6 = SHB, s8 = the block, s10 = V; a2 .. a7
     are whatever the memset left (the link writes a0 / a1 only) *)
  Definition za14_postA (L : alayout) (RNG : footprint) (S1 vA lo : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x3 x8 x18 x19 x20 x21 x23 x25 x27 : word)
      : bool * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      fp_le RNG RNG'
      /\ exists (p : aptrA) (A : Z) (m' : mem) (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
           r = (true, zgrantA d p 128)
           /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_rawA AI L RNG' S1 vA 112 lo v s s' LB m m' p A
           /\ ms' = MS (mkR ra (wz S1) x3 (wz RATP_A) t0 t1 t2 x8 (wz S1) (wz (A + 80)) a1 a2
                            a3 a4 a5 a6 a7 x18 x19 x20 x21 (wz SHB) x23 (wz A) x25 (wz vA) x27 t3 t4 t5 t6)
                       FR (wz A14_segA.A14_KH) fc None m' (seg_rom psegs).

  Lemma za14_siteA : forall (L : alayout) (RNG : footprint) (S1 vA lo : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x3 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA AI L RNG S1 vA 112 lo v d s LB m ->
    (* FRAME-TOP: the weak form `S1 + 672 <= al_top L` (A3_zaA r1's premise) *)
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> S1 + 672 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    mv_live v + 128 <= 4194304 ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    trrec_okA L m S1 (bv_unsigned x8) ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC :: A14_segA.A14_RET_MAL
          :: (if bv_unsigned x8 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L
              then [A_MAIN_TR_RA] else []))
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N 112) d) s
      (za14_postA L RNG S1 vA lo v d s LB m FR fc x3 x8 x18 x19 x20 x21 x23 x25 x27)
      (MS (mkR (wz A14_segA.A14_RET_MAL) (wz S1) x3 (wz RATP_A) x5 x6 x7 x8 (wz S1) (wz 128) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE S0 S1H S1T LOK2 C496 C456 TR UTR RV.
    pose proof PRE as (V & WF & AL & LIVE & LR & NR & HA & VF & VR & MI & ST & LOA & LOS & SP16 & STOP & RT & SZV & SZS
                       & FSTK & FIMG & FV & FVS).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (RM2 : 4096 <= A14_segA.A14_RET_MAL < 2 ^ 64
                  /\ A14_segA.A14_RET_MAL <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC)
      by (unfold A14_segA.A14_RET_MAL, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; cbn; lia).
    pose proof RM2 as (RM0 & RMP).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (VB : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in VR; lia).
    (* the unwinder's premise of the malloc call *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_unwA L RNG m S1 lo A14_segA.A14_RET_MAL x8
                ltac:(lia) ltac:(lia) TR FSTK UTR) as (S0NE & tr & UNW).
    (* the model's head: getD, then the two caps (both hold) *)
    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_getD.
    cbv beta zeta.
    destruct (N.ltb_spec 65536 (Z.to_N 112)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 112))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    cbv beta iota.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply ASegKitA.aef_malloc_jmpS.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
    change (Z.of_N (16 + Z.to_N 112)) with 128.
    (* malloc(128), through the heap interface *)
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_liftP_bind RNG (amallocD RESV 128) _ d s
              (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                 match r with
                 | Some p => psa_so s' = psa_so s
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
                          (wz A14_segA.A14_RET_MAL) (wz S1) x3 (wz RATP_A) x8 (wz S1) x18 x19 x20 x21 x22 x23 x24 x25
                          (wz vA) x27 FR fc (psa_m s) LB 128 lo m (psa_m s', Some p) RNG' ms'
                 | None => False
                 end)).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_amalloc.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_malloc AI L RNG
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m s) LB 128 lo tr RESV);
          rewrite ?unsigned_lit by lia;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX.
        all: first [ exact HA | exact MI | exact ST | exact RV | exact LOA | exact UNW | exact S0NE | exact SP16
                   | exact RMP | reflexivity
                   | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia])
                   | lia ].
      - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
    (* after malloc: the new block A of 128 bytes *)
    intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction].
    destruct HQ1 as (SOE & LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                     & EMS & MI2 & ST2 & HPR & RR).
    subst ms'. cbn [snd fst] in RR. destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0'.
    cbv beta iota.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_modify_ret.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI2, ST2, BLK.
    rewrite unsigned_lit in HPR, ST2 by lia.
    assert (MAL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA AI L RNG RNG' S1 112 lo s s' LB m m2 p A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA.
      split; [exact LE|]. split; [exact SOE|]. split; [exact MI2|]. split; [exact ST2|].
      split; [exact HPR|]. split; [exact BR|]. split; [exact HA2|]. split; [exists junk2; exact BLK|].
      split; [exact RA| exact RAS]. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA_ok AI L RNG RNG' S1 vA 112 lo v d s s' LB m
                m2 p A PRE MAL) as (AR & MP).
    eapply (A14_segA.a14A_mal FR fc S1 vA _ RNG' m2 A); [lia | intros E; exfalso; lia | intros _].
    (* __asan_memset(A, 0, 128): mmap-port's footprint contract *)
    destruct MP as (MP1 & MP2 & MP3 & MP4 & MP5 & MP6 & MP7 & MP8 & MP9 & MP10 & MP11 & MP12 & MP13 & MP14 & MP15 & MP16
                    & MP17).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (MSETF RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m2 A 0 128);
        rewrite ?unsigned_lit by lia;
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
      all: first [ assumption | reflexivity | (intros _; split; assumption) | (intros _; assumption) | lia ]. }
    intros ms' POST.
    destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & FL & AG & SZ3 & GR
                      & MI3).
    subst ms'.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in SZ3, MI3.
    rewrite unsigned_lit in AG, SZ3 by lia.
    assert (MSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA S1 A (16 + 112) m2 m3).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA.
      split; [exact FL|]. split; [exact AG|]. split; [exact SZ3|]. split; [exact GR| exact MI3]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA_ok AI L RNG RNG' S1 vA 112 lo v d s s' LB
                  m m2 m3 p A PRE MAL MSET) as LP.
    destruct LP as (V3 & MI3' & ST3 & SZV3 & BZ & SAZ & A0 & A16 & ALOB & BV & SB1 & SB2 & SH0 & SHLO & RA3 & RSA3 & RV3
                    & RVS3 & FRK).
    pose proof (A_copyZA.vat_arena_liveA m3 vA v V3) as (CVA3 & CVL3).
    (* the block's two header words, its two shadow bytes *)
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 A [C8 (wz 0)] _) BZ)
      as [BZ0 BZr].
    change (Z.of_nat (cells_size [C8 (wz 0)])) with 8 in BZr.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 (A + 8) [C8 (wz 0)] _)
                  BZr) as [BZ8 _].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_app _ m3 (Z.shiftr A 3 + SHB)
                         [Z_to_bv 8 0] [Z_to_bv 8 0]) SAZ) as [SA0 SA1].
    change (Z.of_nat (length [Z_to_bv 8 0])) with 1 in SA1.
    assert (ESH : Z.shiftr (A + 8) 3 = Z.shiftr A 3 + 1).
    { replace (A + 8) with (A + 8 * 1) by lia. apply shr3_add; [clear - A16; Z.div_mod_to_equations; lia| lia| lia]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
    assert (R496 : rngF RNG' (S1 + 496) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]).
    assert (R456 : rngF RNG' (S1 + 456) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]).
    assert (C496' : rw_cells psegs m3 (S1 + 496) [C8 (wz (vA + 176))])
      by (apply (FRK _ _ C496); [lia| change (Z.of_nat (cells_size [C8 (wz (vA + 176))])) with 8; lia]).
    assert (C456' : rw_cells psegs m3 (S1 + 456) [C8 (wz SHB)])
      by (apply (FRK _ _ C456); [lia| change (Z.of_nat (cells_size [C8 (wz SHB)])) with 8; lia]).
    assert (AMR : amem_rng A 128).
    { pose proof BR as (BK & _ & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
      unfold amem_rng, SHB, HIGHMEM_LO. destruct BK as [[B1 B2]|[B1 B2]]; [left| right]; lia. }
    (* r2: the link checks the shadow byte of the block's word 80 (the first hook's) before it returns: that byte is
       the heap interface's ablock_shadow at the malloc's memory (g = 10 of 16), kept across the memset (agree_out:
       it lies apart from the block and from the memset's stack window), and in the malloc's shadow footprint *)
    pose proof AMR as AMR'. unfold amem_rng, SHB, HIGHMEM_LO in AMR'.
    assert (ESH80 : Z.shiftr (A + 80) 3 + SHB = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A + 10).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - A16. Z.div_mod_to_equations. lia. }
    assert (SH80 : u8ro psegs m3 (Z.shiftr (A + 80) 3 + SHB) [Z_to_bv 8 0]).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2
                    (or_introl eq_refl)) as (_ & _ & _ & _ & ABS & _).
      assert (S2 : u8ro psegs m2 (Z.shiftr (A + 80) 3 + SHB) [Z_to_bv 8 0]).
      { unfold u8ro, bytes_at.
        split; [rewrite ESH80; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia;
                Z.div_mod_to_equations; lia|].
        split; [cbn [length]; rewrite ESH80; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia;
                Z.div_mod_to_equations; lia|].
        intros i Hi. cbn [length] in Hi. assert (I0 : i = 0%nat) by lia. subst i. cbn [nth_error].
        pose proof (ABS 10 ltac:(lia) ltac:(lia)) as E. cbn [Z.mul Z.add Z.leb] in E.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd. rewrite ESH80. change (Z.of_nat 0) with 0. rewrite Z.add_0_r.
        rewrite E. reflexivity. }
      (*       the byte lies apart from the memset's three ranges (the block, the stack window, its shadow), each fact
         over the few bounds it needs *)
      assert (NS1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A + 11 <= A
                    \/ A + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A + 10).
      { clear - AMR'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        destruct AMR' as [[B0 B1]|[B0 B1]]; [right| left]; Z.div_mod_to_equations; lia. }
      assert (NS2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A + 11 <= S1 - 4096).
      { clear - AMR' LOA LOS ALO. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        destruct AMR' as [[B0 B1]|[B0 B1]]; Z.div_mod_to_equations; lia. }
      assert (NS3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A + 11 <= shadow_of (S1 - 4096)).
      { clear - ALOB LOS MP1. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations; lia. }
      unfold u8ro in S2 |- *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_agree; [exact S2| exact AG|].
      intros i Hi HH. cbn [length] in Hi.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.StackA.stk_out OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH.
      rewrite ESH80 in HH.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in HH.
      clear - Hi HH NS1 NS2 NS3. lia. }
    assert (R80 : rngF RNG' (Z.shiftr (A + 80) 3 + SHB) 1).
    { rewrite ESH80. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RAS| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* the link's shadow byte of word 80 lies apart from V's two words it stores first (the header's shadow lies
       apart from V: SB2) *)
    assert (SEPS : Z.shiftr (A + 80) 3 + SHB + 1 <= vA + 176 \/ vA + 192 <= Z.shiftr (A + 80) 3 + SHB).
    { replace (Z.shiftr (A + 80) 3) with (Z.shiftr A 3 + 10).
      - unfold VSIZE in SB2. lia.
      - rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - A16. Z.div_mod_to_equations. lia. }
    (* r2 a14A_link's premise order: the frame word 456 before 496, then the p + 80 shadow byte's facts *)
    eapply (A14_segA.a14A_link FR fc S1 vA _ RNG' m3 A (mv_live v) (wz (mv_arena v)) (wz 0) (wz 0));
      [ exact AMR | lia | exact S0 | lia | lia | lia | exact MI3'
      | exact SA0
      | rewrite ESH; replace (Z.shiftr A 3 + 1 + SHB) with (Z.shiftr A 3 + SHB + 1) by lia; exact SA1
      | exact SH80
      | exact C456' | exact C496' | exact CVA3 | exact CVL3 | exact BZ0 | exact BZ8
      | unfold VSIZE in BV; lia
      | exact SEPS
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| lia| lia]
      | rewrite ESH; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| lia| lia]
      | exact R80
      | exact R456 | exact R496
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RV3| unfold VSIZE; lia| unfold VSIZE; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RV3| unfold VSIZE; lia| unfold VSIZE; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA3| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA3| lia| lia]
      | ].
    intros m' MU WM MI' HC0 HC8 HCV0 HCV8 y11.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    assert (LINK : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA vA 112 v A m3 m').
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA.
      split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split.
      - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' A
                        [C8 (wz (mv_arena v))] [C8 (wz (16 + 112))])).
        split; [exact HC0| change (Z.of_nat (cells_size [C8 (wz (mv_arena v))])) with 8; exact HC8].
      - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' (vA + 176)
                        [C8 (wz A)] [C8 (wz (mv_live v + (16 + 112)))])).
        split; [exact HCV0|]. change (Z.of_nat (cells_size [C8 (wz A)])) with 8.
        replace (vA + 176 + 8) with (vA + 184) by lia. exact HCV8. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA_ok AI L RNG RNG' S1 vA 112 lo v d s s' LB
                  m m2 m3 m' p A PRE MAL MSET LINK LOK2) as RAW.
    unfold za14_postA. cbv beta.
    split; [exact LE|].
    do 18 eexists. split; [reflexivity|]. split; [exact RAW| reflexivity].
  Qed.
End Za14A.


Section InfNew14A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation SD := ZdRepA.srep_defA.
  #[local] Abbreviation SI := ZiRepA.srep_infA.
  #[local] Abbreviation TR := ZtRepA.trepA.
  #[local] Abbreviation TF := ZtRepA.tfpA.
  #[local] Abbreviation LIB := (LibRepA.librepA SD SI TR TF).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  #[local] Abbreviation ZKD := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKI := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation REPF := LibRepFullA.rep_lawsA_full.
  #[local] Abbreviation LQA := (ATopKitA.librepQA SD SI TR TF).

  (* r2: the op equation Z14 is the top's (this walk is stated at the model's ZArmsGen.op_inf_new) *)
  (** the image ranges the closes read *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** the inlined dsl_zalloc's memset *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** the sites and calls the tail cites (A14_tlA's Section hypotheses, word for word) *)
  Hypothesis HPUT : A_hputLS.hput_siteLA_stmt SD SI TR TF hp AI glob_shzA ZKD ZKI.
  Hypothesis NSITE_P : forall o pv n nb,
    A_nsiteS.note_siteA_stmt (A_hputLS.librepPendA SD SI TR TF o pv n nb) hp AI glob_shzA.
  Hypothesis NSITE_Q : forall HA q, A_nsiteS.note_siteA_stmt (LQA HA q) hp AI glob_shzA.
  Hypothesis NMSG_H : forall HA,
    A_notemsgS.note_msg_siteAo_stmt (librepAH SD SI TR TF HA) hp AI glob_shzA.
  Hypothesis TFP : TREP_FP_A TR TF.
  Hypothesis TAR : TREP_ARENA_A TR TF.
  Hypothesis PI : A_hputLS.PEND_INTRO_A SD SI TR TF.
  Hypothesis SDF : SREP_DEF_FRAME_A SD.
  Hypothesis SIF : SREP_INF_FRAME_A SI.
  Hypothesis TRF : TREP_FRAME_A TR TF.
  Hypothesis IW1 : A_i1wStmt.inflateInit_stmtA AI RESV.
  Hypothesis IW2 : A_i2wStmt.inflateInit2_stmtA AI RESV.
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.

  (** THE WALK (r2): from the arm's entry (target_run+0xba4, s4 = the op index 14) at the model's op_inf_new, in arm
      14's own state, to any post Q that holds at the walk's three ends, given as premises as A14_tlA's: KSKIP at the
      SKIP tail (target_run+0x2ba0: the live cap is exceeded, dsl_zalloc refuses) with s4 = 14 and s8 free; KOK at the
      rc 0 accounting piece (target_run+0x2adc) with s4 = 14 and s8 free; KERR back from note_msg at the rc 1 piece
      (target_run+0x38cc) with s3 = 14 and s4, s5, s8 free. Each end holds A_tr_closeA.arm_endRA from the arm's entry
      (the footprint, the closed invariant, the frame, the locals, the preservation, dinv, the model frame). The row's
      top instantiates Q with A_tr_skipA.arm_skipQA and A_tr_closeA's self-accounting predicates (11-15: this text's
      arm_rc2QA / arm_selfQA / arm_selfQ8A disjunction and its closes) *)
  Lemma infnew14_walkA : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (m : mem) (c : vmc)
      (Q : Z * DS -> PStateA -> footprint -> machine_state -> Prop),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvAc LIB hp AI glob_shzA F RNG d s m c ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    dinv d -> arm_roomA d -> d_nbits d = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> frm0 fc ->
    trrec_okA (ac_L F) m (ac_s1 F) (bv_unsigned s0) -> ac_sp F <= bv_unsigned s0 ->
    (forall (RNGe : footprint) (de : DS) (se : PStateA) (me : mem) (FRe : bvmap 5 word) (fce : bv 32)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y28 y29 y30 y31 : word),
       A_tr_closeA.arm_endRA LIB hp AI glob_shzA F RNG d m T X hv sn st h2 fsv de se RNGe me fce ->
       Q (DSL_SKIP, de) se RNGe
         (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
                  y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 (wz 14) y21 (wz SHB) (wz (shadow_of (ac_fr F))) y24
                  (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
             FRe (wz A14_segA.A14_SKIP) fce None me (seg_rom psegs))) ->
    (forall (RNGe : footprint) (de : DS) (se : PStateA) (me : mem) (FRe : bvmap 5 word) (fce : bv 32)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y28 y29 y30 y31 : word),
       A_tr_closeA.arm_endRA LIB hp AI glob_shzA F RNG d m T X hv sn st h2 fsv de se RNGe me fce ->
       Q (DSL_OK, de) se RNGe
         (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
                  y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 (wz 14) y21 (wz SHB) (wz (shadow_of (ac_fr F))) y24
                  (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
             FRe (wz A14_segA.A14_ACC0) fce None me (seg_rom psegs))) ->
    (forall (RNGe : footprint) (de : DS) (se : PStateA) (me : mem) (FRe : bvmap 5 word) (fce : bv 32)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y24 y28 y29 y30 y31 : word),
       A_tr_closeA.arm_endRA LIB hp AI glob_shzA F RNG d m T X hv sn st h2 fsv de se RNGe me fce ->
       Q (DSL_LIBERR, de) se RNGe
         (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
                  y10 y11 y12 y13 y14 y15 y16 y17 y18 (wz 14) y20 y21 (wz SHB) (wz (shadow_of (ac_fr F))) y24
                  (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
             FRe (ret_pc (wz A14_segA.A14_RET_MSG)) fce None me (seg_rom psegs))) ->
    implMDA RNG (ZArmsGen.op_inf_new (amallocD RESV) afreeD psa_so set_so_psa d) s Q
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 14) s5 t3 t4 t5 t6)
          FR (wz (A_ARM_ENTRY 14)) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m c Q
           AOK ESP FP MC FSV AF AK DI [ROOM PLP] NB0 ARS FRM TRm S0B KSKIP KOK KERR.
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold VSIZE in VLO.
    unfold ARM_STACK_A in S1R.   (* r2 layout38A: the 11-15 literal is ARM_STACK_A - 704 *)
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof (vw_cur _ WF) as (_ & PCFE0 & _).
    assert (MF00 : mf 0 d d) by (apply mf_refl; [lia| exact PCFE0]).
    pose proof (ASpPres.presFA_refl AI F (winVA F) m) as PR00.
    assert (S16c : ac_s1 F mod 16 = 0) by (clear - A32 ESPn; Z.div_mod_to_equations; lia).
    assert (DV16 : forall A0 n0, V_A F + 648 <= A0 -> disjoint_from [(V_A F + 16, V_A F + 24)] A0 n0)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [right; lia| exact I]).
    destruct (aframe_hi14A F T X hv sn st h2 fsv m FSV AF) as (FHI0 & FHIsz).
    (* ---- the model: the two choices and the flag ---- *)
    unfold ZArmsGen.op_inf_new.
    apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_choice 8) (A_hsiteA.choiceDA 8));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (EC1 : A_hsiteA.choiceDA 8 d = ((Z.to_N (fst (A_hsiteS.u8DA d)) mod 8)%N, snd (A_hsiteS.u8DA d)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d); reflexivity).
    rewrite EC1. cbn [fst snd].
    set (d1 := snd (A_hsiteS.u8DA d)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_choice 5) (A_hsiteA.choiceDA 5));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (EC2 : A_hsiteA.choiceDA 5 d1 = ((Z.to_N (fst (A_hsiteS.u8DA d1)) mod 5)%N, snd (A_hsiteS.u8DA d1)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d1); reflexivity).
    rewrite EC2. cbn [fst snd].
    set (d2 := snd (A_hsiteS.u8DA d1)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    set (kf := fst (flagD d2)) in *.
    set (d3 := snd (flagD d2)) in *.
    set (P := to_bytes (d_prog d)).
    (* ---- the model's records and values, without any memory (the simulation lemmas the kit closes use) ---- *)
    assert (SIM1 : fst (A_hsiteS.u8DA d) = u8_val c P
                   /\ vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (u8_pc c)) /\ vm_wf d1 /\ A_hsiteA.dkeepA d d1)
      by exact (A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF).
    destruct SIM1 as (UB1 & REL1 & WF1 & KD01).
    set (c1 := set_pc c (u8_pc c)) in *.
    pose proof (proj1 KD01) as EP1.
    assert (SIM2 : fst (A_hsiteS.u8DA d1) = u8_val c1 (to_bytes (d_prog d1))
                   /\ vm_rel hp (ac_pay F) (ac_cfg F) d2 (set_pc c1 (u8_pc c1)) /\ vm_wf d2 /\ A_hsiteA.dkeepA d1 d2)
      by exact (A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) d1 c1 REL1 WF1).
    destruct SIM2 as (UB2 & REL2 & WF2 & KD12).
    set (c2 := set_pc c1 (u8_pc c1)) in *.
    pose proof (proj1 KD12) as EP12.
    assert (EP2 : d_prog d2 = d_prog d) by (rewrite EP12; exact EP1).
    rewrite EP1 in UB2. change (to_bytes (d_prog d)) with P in UB2.
    assert (SIM3 : Z.b2z kf = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_val c2 (to_bytes (d_prog d2))
                   /\ vm_rel hp (ac_pay F) (ac_cfg F) d3
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_vmc c2 (to_bytes (d_prog d2)))
                   /\ vm_wf d3 /\ A_hsiteA.dkeepA d2 d3)
      by exact (flag_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2).
    destruct SIM3 as (FVAL0 & REL3 & WF3 & KD23).
    set (c3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_vmc c2 (to_bytes (d_prog d2))) in *.
    pose proof (dkeepA_trans _ _ _ (dkeepA_trans _ _ _ KD01 KD12) KD23) as KD03.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range c P) as BR1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range c1 P) as BR2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range c2 P) as BR3.
    set (bsm := Z.land (u8_val c P) 7) in *.
    set (wbm := ASegKitA.iwb5S bsm (u8_val c1 P mod 5)) in *.
    set (xf := u8_val c2 P) in *.
    set (flv := Z.land xf 1) in *.
    assert (BSR : 0 <= bsm < 8).
    { unfold bsm.
      replace (Z.land (u8_val c P) 7) with (u8_val c P mod 8) by (symmetry; apply (Z.land_ones (u8_val c P) 3); lia).
      apply Z.mod_pos_bound; lia. }
    assert (EWB : ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N (fst (A_hsiteS.u8DA d)) mod 8)) (Z.to_N (fst (A_hsiteS.u8DA d1)) mod 5)
                  = wbm).
    { unfold wbm, bsm. rewrite UB1, UB2. apply iwb_of_iwb5A; assumption. }
    assert (WBR : -15 <= wbm <= 47) by (unfold wbm; apply iwb5A_range; exact BSR).
    assert (FLR : 0 <= flv <= 1).
    { unfold flv.
      replace (Z.land xf 1) with (xf mod 2) by (symmetry; apply (Z.land_ones xf 1); lia).
      pose proof (Z.mod_pos_bound xf 2 ltac:(lia)). lia. }
    (* the reservoir is empty at the arm's entry, and the reads do not touch it *)
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & _ & _ & _ & ENB).
    assert (NB2 : mv_nbits c2 = 0) by (change (mv_nbits c2) with (mv_nbits c); rewrite ENB; exact NB0).
    assert (EC3 : c3 = set_bits (set_pc c2 (u8_pc c2)) (Z.shiftr xf 1) 7)
      by (unfold c3; rewrite EP2; exact (ASegKitA.flag_vmc_nb0S c2 P NB2)).
    assert (FVAL : Z.b2z kf = flv).
    { etransitivity; [exact FVAL0|]. rewrite EP2. exact (ASegKitA.flag_val_nb0S c2 P NB2). }
    assert (PLP1 : 0 < zlength (d_prog d1)) by (rewrite EP1; exact PLP).
    assert (PLP2 : 0 < zlength (d_prog d2)) by (rewrite EP2; exact PLP).
    (* ==== THE REST OF THE WALK, FROM target_run + 0x1b50 (the inlined dsl_zalloc's head), stated once: the two
       machine paths of the second read and the flag both end there, at the model's d3 and V's record c3 ==== *)
    lazymatch goal with
    | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA _ ?KK _ ?QQ _ =>
        assert (REST : forall (m4 : mem) (y10 y12 y13 y14 y15 y16 y17 : word),
                  MemInvAc LIB hp AI glob_shzA F RNG d3 s m4 c3 ->
                  aframeA F T X hv sn st h2 fsv m4 -> afkA F m4 -> presFA AI F (winVA F) m m4 ->
                  dinv d3 -> mf 0 d d3 ->
                  implMDA RNG KK s QQ
                    (MS (mkR ra (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz (ac_s1 F))
                             y10 (wz bsm) y12 y13 y14 y15 y16 y17
                             (wz wbm) (wz flv) (wz 14) s5 (wz SHB) (wz (shadow_of (ac_fr F))) (wz (ac_fr F + 160))
                             (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) t3 t4 t5 t6)
                        FR (wz A14_segA.A14_ZH) fc None m4 (seg_rom psegs)))
    end.
    { intros m4 y10 y12 y13 y14 y15 y16 y17 MC4 AF4 AK4 PR4 DI3 MF3.
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d3 s m4 c3) MC4) as (LA4 & LBL4 & errv4 & MO4).
      pose proof MO4 as (V4o & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4
                         & SPC4 & MI4o & STK4 & AUX4 & RT4 & SZS4 & SW4 & SZV4 & GLOB4 & VH4 & PEN4).
      pose proof REL4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & ELIVE4 & _).
      pose proof (vw_live _ WF4) as RL4.
      pose proof (A_copyZA.vat_arena_liveA m4 (V_A F) c3 V4o) as (_ & CVL4).
      destruct (aframe_slots14A F T X hv sn st h2 fsv m4 AF4) as (C184_4 & C264_4 & C496_4).
      destruct (A38_kitA.aframe_slots38A F T X hv sn st h2 fsv m4 AF4) as (C456_4 & _).
      destruct (aframe_hi14A F T X hv sn st h2 fsv m4 FSV AF4) as (FHI4 & _).
      (* ==== a14A_cap: the live cap ==== *)
      apply im_prefix.
      eapply (A14_segA.a14A_cap FR fc (ac_s1 F) (V_A F) _ RNG m4 (mv_live c3));
        [ rewrite ELIVE4; clear - RL4; lia
        | clear - S1R; lia | clear - S1R; lia | unfold V_A, A_V_OFF; clear - FBL; lia | clear - VLO S1R; lia
        | exact CVL4 | exact C264_4
        | eapply rng_sub; [exact FV| unfold A_V_SIZE; lia| unfold A_V_SIZE; lia]
        | exact (RSo 264 ltac:(lia) ltac:(lia)) | | ].
      - (* ======== the live cap is exceeded: dsl_zalloc refuses, SKIP, the rc 2 entry ======== *)
        intros GT yd1 yd2 yd3. unfold A14_segA.A14_LIVE, A14_segA.A14_NODE in GT. change (2 ^ 22) with 4194304 in GT.
        apply evt_done. cbv beta iota zeta.
        apply A_hsiteA.implMDA_bindD_cps.
        eapply (zalloc14_refusedA RESV RNG d3 s);
          [ rewrite <- ELIVE4; lia | rewrite <- ELIVE4; clear - RL4 ELIVE4; lia | ].
        cbn [fst snd negb]. cbv beta iota.
        apply A_hsiteA.implMDA_retD'.
        apply evt_done. cbv beta.
        (* r2: the SKIP tail target_run+0x2ba0 (11-15: the rc 2 entry) *)
        eapply KSKIP.
        eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG d d3 s m m4 _ T X hv sn st h2 fsv 0);
          [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le;
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl
          | exact FP | exact ESP | exact AOK | exact MC4 | exact AF4 | exact AK4
          | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR4| exact WVA]
          | exact DI3 | exact MF3 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM ].
      - (* ======== the cap holds: the grant ([za14_siteA]) ======== *)
        intros LE yd2 yd3. unfold A14_segA.A14_LIVE, A14_segA.A14_NODE in LE. change (2 ^ 22) with 4194304 in LE.
        apply evt_done. cbv beta iota zeta.
        destruct (stk_split psegs m4 (ac_lo F) (ac_s1 F) (ac_sp F) STK4 ltac:(unfold ARM_STACK_A in *; lia)) as [STL4 _].
        assert (SZL4 : stk_shz0 psegs m4 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A).
        { unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK.
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m4 (ac_sp F - ARM_STACK_A) ARM_STACK_A);
            [| | | | | exact SZS4]; unfold ARM_STACK_A in *; lia. }
        assert (PRE4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA AI (ac_L F) RNG (ac_s1 F) (V_A F) 112
                         (ac_lo F) c3 d3 s (LBa F LA4 LBL4) m4).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_pre_of_minvA;
            [ exact AOKs | exact FP | exact MO4 | exact STL4
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK, ARM_STACK_A in *; lia
            | lia | exact S16c | exact SZL4 | lia ]. }
        (* target_run's record at m4: the frame's last bytes are the same cells; above the frame, the preservation *)
        assert (TR4 : trrec_okA (ac_L F) m4 (ac_s1 F) (bv_unsigned s0)).
        { apply (ASpKitS.trrec_keep_mrdA (ac_L F) m m4 (ac_s1 F) (bv_unsigned s0) TRm). intros a Ha.
          destruct (Z_lt_le_dec a (ac_sp F)) as [LT|GE].
          - eapply (ATopKitA.rw_cells_same_mrdA m m4 (ac_s1 F + 576) _ FHI0 FHI4). rewrite FHIsz. lia.
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd.
            rewrite (proj1 (PR4 a ltac:(lia) ltac:(left; split; [lia| unfold winVA, V_A, A_V_OFF, A_V_SIZE in *; lia]))).
            reflexivity. }
        apply A_hsiteA.implMDA_bindD_cps.
        eapply im_mono.
        { eapply (za14_siteA AI MSETF RESV (ac_L F) RNG (ac_s1 F) (V_A F) (ac_lo F) c3 d3 s (LBa F LA4 LBL4) m4 FR fc);
            [ exact PRE4 | clear - S1R; lia | clear - S1R; lia
            | (* FRAME-TOP: the weak form, from the contract's conjunct *) clear - TOP ESPn; lia
            | exact LE | exact C496_4 | exact C456_4 | exact TR4
            | destruct (bv_unsigned s0 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F));
              (apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]])
            | exact ARS ]. }
        cbv beta. intros [ok d7] s7 RNG7 ms7 PO7.
        unfold za14_postA in PO7.
        destruct PO7 as (FPLE7 & p & A & m9 & ra9 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                         & EQR & RAW & ->).
        injection EQR as -> ->.
        cbn [fst snd negb]. cbv beta iota.
        assert (GR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_grantA AI LIB hp glob_shzA F d3 s c3 LA4 LBL4
                       m4 (ac_s1 F) 112 errv4 s7 RNG7 m9 p A).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_siteA;
            first [ exact LR_FRAMEc | exact GS_ACI | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC
                  | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact AOKs | exact MO4 | exact FPLE7 | exact RAW
                  | (unfold ARM_STACK_A in *; lia) | lia ]. }
        destruct GR as (ZC & VH9 & BR & LIVE & V9 & REL9 & WF9 & CH9 & SCR9 & HP9 & LR9 & BLK9 & RA9 & RSA9).
        pose proof ZC as (MI9 & STA9 & ERR9 & AUX9 & SOE9 & AEF9 & SO9 & PAY9 & CFG9 & UP9 & RT9 & SZ9 & SW9 & SZV9 & GS9
                          & FRK9 & PR49 & ZP9).
        change (16 + 112) with 128 in *.
        assert (FPK7 : fpk (ac_L F) RNG RNG7)
          by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le; exact FPLE7).
        assert (FP7 : fpA F RNG7)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG7 RNG _ _ m AOKs HP FPK7 FP).
        destruct (A38_kitA.frame_rngs38A F RNG7 AOK ESP FP7) as (RSo7 & RIMG7).
        assert (AF9 : aframeA F T X hv sn st h2 fsv m9).
        { assert (FSZK : Z.of_nat (cells_size (aframe_cells (ac_fr F) T X hv sn st h2 fsv)) = 704)
            by (rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
          unfold aframeA in AF4 |- *. apply (FRK9 _ _ AF4); [lia|].
          rewrite FSZK. clear - S1R. lia. }
        assert (PR9 : presFA AI F (winVA F) m m9) by (eapply (ASpPres.presFA_trans AI F); [exact PR4| exact PR49]).
        assert (AK9 : afkA F m9) by exact (ASpKitS.afk_keepVA AI F m4 m9 AOK PR49 AK4).
        pose proof PEN4 as (PEN4m & PEN4r).
        assert (PEN9mK : forall L' RNG' st' LB', AHEAPa L' RNG' st' LB' m9 ->
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m9).
        { intros L' RNG' st' LB' HP9'. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
          all: first [ exact AOKs | exact ZP9 | exact HP4 | exact HP9' | exact PEN4m | exact ACI_SSP | exact ACI_BUFH | exact ACI_RSEG
                     | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact ACI_DSLC
                     | exact ACI_ERRNO ]. }
        assert (PEN9r : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_rng RNG7)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.penvA_rng_mono; [exact FPLE7| exact PEN4r]).
        pose proof (LibRepA.ll_fa_readyA _ _ LibRepFullA.lib_lawsA_full m9 d3 (pws c3) LA4 LBL4 LR9) as FAR9.
        destruct LR9 as (HA & LX9).
        set (c8 := A_sitesA.zgrowA_c c3 A 128) in *.
        set (d8 := A_zallocA.zgrantA d3 p 128) in *.
        pose proof (A_sitesA.zgrantA_fields d3 p 128) as (EA8 & EH8 & ET8 & EB8 & EPg8 & EC8 & EL8).
        assert (LX9g : librepAx SD SI TR TF m9 d8 (pws c8) ((p, A, 128) :: LA4) LBL4 HA).
        { eapply (LibRepAP.lrx_vmA SD SI TR TF m9 d3 d8); [| exact EH8| exact ET8| exact EB8].
          exact (LibRepAP.lrx_arenaA SD SI TR TF TAR m9 d3 (pws c3) LA4 LBL4 HA (p, A, 128) LX9). }
        assert (MO9 : MemInvAo (librepAH SD SI TR TF HA) hp AI glob_shzA F RNG7 d8 s7 m9 c8
                        ((p, A, 128) :: LA4) LBL4 errv4).
        { split; [exact V9|]. split; [exact REL9|]. split; [exact WF9|]. split; [exact CH9|]. split; [exact SCR9|].
          split; [exact HP9|]. split; [exact LX9g|]. split; [exact AEF9|]. split; [exact SO9|].
          split; [exact PAY9|]. split; [exact CFG9|]. split; [exact IB14|]. split; [exact IB24|]. split; [exact IB34|].
          split; [exact ERR9|]. split; [exact UP9|]. split; [exact MI9|]. split; [exact STA9|]. split; [exact AUX9|].
          split; [exact RT9|]. split; [exact SZ9|]. split; [exact SW9|]. split; [exact SZV9|]. split; [exact GS9|].
          split; [exact VH9|]. split; [exact (PEN9mK _ _ _ _ HP9)| exact PEN9r]. }
        (* ---- the new block: its bounds, its payload's footprint and zero shadow ---- *)
        pose proof BR as (BK & BN0 & BTOP & B16).
        assert (BK' := BK). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK'.
        assert (INQ : In (to_ablock (p, A, 128)) (LBa F ((p, A, 128) :: LA4) LBL4))
          by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
        destruct (A_copyTA.blk_sliceA AI _ _ _ _ _ p A 128 (A + 16) 112 HP9 INQ ltac:(lia)
                    ltac:(replace (A + 16 - A) with 16 by lia; reflexivity) ltac:(reflexivity) ltac:(lia) ltac:(lia))
          as (RQ & RQS & ZQ & BKQ & A16 & ATQ).
        assert (NQ : nshz (A + 16) 112 = 14%nat).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          replace ((A + 16 + 112 - 1) / 8 - (A + 16) / 8 + 1) with 14 by (clear - A16; Z.div_mod_to_equations; lia).
          reflexivity. }
        rewrite NQ in RQS.
        assert (AMR : amem_rng A 128).
        { unfold amem_rng, SHB, HIGHMEM_LO. clear - BK'. destruct BK' as [[B1 B2]|[B1 B2]]; [left| right]; lia. }
        change (Z.to_nat 112) with 112%nat in BLK9.
        destruct (fresh14_splitA m9 (A + 16) BLK9) as (B16c & B80c & B96c).
        replace (A + 16 + 64) with (A + 80) in B80c by lia. replace (A + 16 + 80) with (A + 96) in B96c by lia.
        (* the payload's shadow bytes 8 and 9 (the two hook words') are zero *)
        assert (SHQ : forall k, k = 8 \/ k = 9 -> u8ro psegs m9 (shadow_of (A + 16) + k) [Z_to_bv 8 0]).
        { unfold shz0 in ZQ. rewrite NQ in ZQ.
          change (repeat (Z_to_bv 8 0) 14) with (Z8 8 ++ [Z_to_bv 8 0] ++ [Z_to_bv 8 0] ++ Z8 4) in ZQ.
          pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) ZQ)) as ZR.
          pose proof (proj1 (proj1 (bytes_at_app _ _ _ _ _) ZR)) as ZA.
          pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) ZR)) as ZR2.
          pose proof (proj1 (proj1 (bytes_at_app _ _ _ _ _) ZR2)) as ZB.
          rewrite repeat_length in ZA, ZB. cbn [Z.of_nat Pos.of_succ_nat length Pos.succ] in ZA, ZB.
          intros k [-> | ->]; [exact ZA|]. replace (shadow_of (A + 16) + 9) with (shadow_of (A + 16) + 8 + 1) by lia.
          exact ZB. }
        assert (ESH80 : Z.shiftr (A + 80) 3 + SHB = shadow_of (A + 16) + 8).
        { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - A16. Z.div_mod_to_equations. lia. }
        assert (ESH88 : Z.shiftr (A + 88) 3 + SHB = shadow_of (A + 16) + 9).
        { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - A16. Z.div_mod_to_equations. lia. }
        destruct (aframe_slots14A F T X hv sn st h2 fsv m9 AF9) as (C184_9 & _ & _).
        (* ---- the blocks before the grant: apart from the new block, inside the heap's bounds ---- *)
        assert (OB : forall b, In b (ac_lb F ++ LA4 ++ LBL4) ->
                  (ab3_addr b + ab3_size b <= A \/ A + 128 <= ab3_addr b)
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP).
        { intros b Hb.
          pose proof (A_wisiteA.blk_apart_in2W AI _ _ _ _ (ac_lb F) (LA4 ++ LBL4) (ac_fk F) b (p, A, 128) HP9 Hb) as D1.
          assert (INb : In (to_ablock b) (LBa F ((p, A, 128) :: LA4) LBL4)).
          { apply in_or_app; left; apply in_map. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app;
              [left; exact Hb| right; right; exact Hb]. }
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP9 INb) as (B0 & _ & BB).
          destruct b as [[pb0 Ab0] kb0].
          cbn in B0, BB. unfold ab3_addr, ab3_size in D1 |- *. cbn [fst snd] in D1 |- *.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0 |- *. clear - D1 B0 BB. repeat split; lia. }
        (* ---- the hooks' window (the block's bytes 80 .. 96) misses the library's footprint ---- *)
        assert (OUTH : forall a, 0 <= a < 2^64 ->
                  (in_ablk3 LBL4 a \/ in_ablk3 (lib_arenaA LA4) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
                   \/ (exists a', (in_ablk3 LBL4 a' \/ in_ablk3 (lib_arenaA LA4) a') /\ a = shadow_of a')) ->
                  outside [(A + 80, A + 96)] a).
        { assert (OBL : forall b, In b LBL4 \/ In b (lib_arenaA LA4) -> In b (ac_lb F ++ LA4 ++ LBL4)).
          { intros b [Hb|Hb]; apply in_or_app; right; apply in_or_app; [right; exact Hb| left].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.In_lib_arenaA; exact Hb. }
          intros a Ha HA0.
          destruct HA0 as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
          - pose proof (OB b (OBL b (or_introl Hb))) as (O1 & O2 & O3). cbn [outside].
            clear - O1 Hr. repeat split; try exact I; lia.
          - pose proof (OB b (OBL b (or_intror Hb))) as (O1 & O2 & O3). cbn [outside].
            clear - O1 Hr. repeat split; try exact I; lia.
          - unfold A_DSLC_LO, A_DSLC_HI in Hd. cbn [outside]. clear - Hd BK'. repeat split; try exact I; lia.
          - assert (A' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= a' < ATOP).
            { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)];
                [pose proof (OB b (OBL b (or_introl Hb))) as (_ & O2 & O3)
                | pose proof (OB b (OBL b (or_intror Hb))) as (_ & O2 & O3)]; clear - O2 O3 Hr; lia. }
            assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
            { clear - A' AH. unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *.
              rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
            cbn [outside]. unfold SHB in SB. clear - SB BK'. repeat split; try exact I; lia. }
        pose proof LX9 as (_ & _ & LBR9 & _ & _ & HL9 & _).
        assert (MCC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk_stmt
                        (librepAH SD SI TR TF HA) hp AI glob_shzA)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk (librepAH SD SI TR TF HA) hp AI
                      glob_shzA GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk_stmt in MCC.
        destruct (stk_split psegs m9 (ac_lo F) (ac_s1 F) (ac_sp F) STA9 ltac:(unfold ARM_STACK_A in *; lia)) as [STL9 _].
        destruct VFK as (cf & INF & VSZ).
        (* ---- what the tail takes, after the hooks' stores m9 -> m10 (A3_defnewA r1 l.829-933) ---- *)
        assert (AFTER : forall m10, munch [(A + 80, A + 96)] m9 m10 -> wmono psegs m9 m10 -> mem_inv psegs m10 ->
                  rw_cells psegs m10 (A + 80) [C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook)] ->
                  MemInvAo (librepAH SD SI TR TF HA) hp AI glob_shzA F RNG7 d8 s7 m10 c8 ((p, A, 128) :: LA4) LBL4 errv4
                  /\ librepAx SD SI TR TF m10 d3 (pws c8) LA4 LBL4 HA
                  /\ aframeA F T X hv sn st h2 fsv m10 /\ afkA F m10
                  /\ presFA AI F (winVA F) m m10
                  /\ rw_cells psegs m10 (A + 16) A_i2wStmt.fresh_zstreamA).
        { intros m10 MU10 WM10 MI10 CH10.
          assert (LX10 : librepAx SD SI TR TF m10 d3 (pws c8) LA4 LBL4 HA)
            by (eapply (A_wisiteA.libx_munchW SD SI TR TF REPF); [exact LX9| exact MU10| exact WM10| exact OUTH]).
          assert (HP10 : AHEAPa (ac_L F) RNG7 (psa_m s7) (LBa F ((p, A, 128) :: LA4) LBL4) m10).
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP9| exact MU10| exact WM10|].
            constructor; [| constructor]. cbn [fst snd]. right; left.
            exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A 128).
            split; [exact INQ| cbn; lia]. }
          assert (LX10g : librepAx SD SI TR TF m10 d8 (pws c8) ((p, A, 128) :: LA4) LBL4 HA).
          { eapply (LibRepAP.lrx_vmA SD SI TR TF m10 d3 d8); [| exact EH8| exact ET8| exact EB8].
            exact (LibRepAP.lrx_arenaA SD SI TR TF TAR m10 d3 (pws c8) LA4 LBL4 HA (p, A, 128) LX10). }
          assert (MO10 : MemInvAo (librepAH SD SI TR TF HA) hp AI glob_shzA F RNG7 d8 s7 m10 c8
                           ((p, A, 128) :: LA4) LBL4 errv4).
          { eapply (MCC (librepAH SD SI TR TF HA) F RNG7 RNG7 d8 d8 s7 s7 m9 m10 c8 ((p, A, 128) :: LA4)
                      LBL4 [] errv4 (ac_s1 F) (fun a => A + 80 <= a < A + 96)).
            - exact AOKs.
            - exact MO9.
            - unfold ARM_STACK_A in *. lia.
            - lia.
            - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le.
              apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl.
            - intros a Ha _ NX. split; [apply MU10; rewrite Mem.wa_unsigned by lia; cbn [outside]; split; [exact NX| exact I]
                                       | apply WM10].
            - intros a Xa. left. exists (p, A, 128). split.
              + unfold lib_arenaA. cbn [length]. replace (S (length LA4) - 3)%nat with (S (length LA4 - 3)) by (clear - HL9; lia).
                cbn [firstn]. left. reflexivity.
              + unfold ab3_addr, ab3_size. cbn [fst snd]. cbv beta in Xa. clear - Xa. lia.
            - exact HP10.
            - reflexivity.
            - eapply ATopKitA.aef_cells_munchNA; [exact AEF9| exact MU10| exact WM10|]. constructor; [| constructor].
              cbn [fst]. clear - BK'. lia.
            - exact MI10.
            - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap; [exact HP9| exact HP10| exact RT9].
            - eapply stk_transport_disjoint; [exact STL9| exact MU10| exact WM10|].
              cbn [disjoint_from]. split; [clear - BK' ALO AL ATQ; lia| exact I].
            - exact REL9.
            - exact WF9.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - exact LX10g. }
          assert (DJH : forall A0 n0, A + 128 <= A0 -> disjoint_from [(A + 80, A + 96)] A0 n0)
            by (intros A0 n0 H; cbn [disjoint_from]; split; [right; lia| exact I]).
          assert (AF10 : aframeA F T X hv sn st h2 fsv m10).
          { apply (A4_ubA.aframe_keep4A F T X hv sn st h2 fsv [(A + 80, A + 96)] m9 m10 FSV AF9 MU10 WM10).
            apply DJH. clear - ATQ ALO S1R. lia. }
          assert (PR910 : presFA AI F (winVA F) m9 m10).
          { intros a Ha HC. split; [| apply WM10]. apply MU10. rewrite Mem.wa_unsigned by lia. cbn [outside]. split; [| exact I].
            intros Xa. unfold aclientA in HC.
            destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
            - unfold ARM_STACK_A in *. clear - Xa H1 ATQ ALO AL ALS. lia.
            - pose proof (OB bq ltac:(apply in_or_app; left; exact Hb)) as (O1 & _ & _). clear - Xa Hr O1. lia.
            - assert (INb : In bq (LBa F ((p, A, 128) :: LA4) LBL4)) by (apply in_or_app; right; exact Hb).
              assert (NE : bq <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A 128).
              { intros ->. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP9) as ND.
                unfold LBa in ND. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.nodup_app_disjA;
                  [exact ND| | exact Hb].
                apply in_map_iff. exists (p, A, 128). split; [reflexivity|].
                apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
              destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP9 INb INQ NE)
                as [DJ|DJ]; cbn in DJ; clear - Xa Hr DJ; lia.
            - destruct Hi as (iv & Hiv & Hr).
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI. clear - Xa Hr HI BK'. lia.
            - assert (A47 : 0 <= a' < 2 ^ 47).
              { destruct Ha' as [Y|(bq & Hb & Hr)]; [unfold ARM_STACK_A in *; clear - Y ALO AL ALS; lia|].
                pose proof (FKA _ Hb) as FK.
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
                clear - Hr FK AH. lia. }
              assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
              { clear - A47. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                Z.div_mod_to_equations. lia. }
              unfold SHB in SB. clear - Xa SB BK'. lia. }
          assert (FRESH10 : rw_cells psegs m10 (A + 16) A_i2wStmt.fresh_zstreamA).
          { unfold A_i2wStmt.fresh_zstreamA.
            apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m10 (A + 16)
                            [CB 64 (Z8 64)]
                            [C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook); C8 (wz 0); CB 24 (Z8 24)])).
            split.
            - eapply rw_cells_transport; [exact B16c| exact MU10| exact WM10|].
              change (Z.of_nat (cells_size [CB 64 (Z8 64)])) with 64.
              cbn [disjoint_from]. split; [left; lia| exact I].
            - change (Z.of_nat (cells_size [CB 64 (Z8 64)])) with 64. replace (A + 16 + 64) with (A + 80) by lia.
              apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m10 (A + 80)
                              [C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook)]
                              [C8 (wz 0); CB 24 (Z8 24)])).
              split; [exact CH10|].
              change (Z.of_nat (cells_size [C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook)])) with 16.
              replace (A + 80 + 16) with (A + 96) by lia.
              eapply rw_cells_transport; [exact B96c| exact MU10| exact WM10|].
              cbn [disjoint_from]. split; [right; lia| exact I]. }
          split; [exact MO10|]. split; [exact LX10|]. split; [exact AF10|].
          split; [exact (ASpKitS.afk_keepVA AI F m9 m10 AOK PR910 AK9)|].
          split; [eapply (ASpPres.presFA_trans AI F); [exact PR9| exact PR910]| exact FRESH10]. }
        (* ---- the model's side of the tail ---- *)
        pose proof (mf_pcfe _ _ _ MF3) as PC3.
        assert (MF08 : mf 0 d d8).
        { replace 0 with (0 + 0) by reflexivity.
          eapply mf_trans; [exact MF3| apply ATopKitA.mf_zgrantA; exact PC3| lia| lia]. }
        assert (DI8 : dinv d8) by (apply A_sitesA.zgrantA_dinv; [exact DI3| lia| exact LIVE]).
        assert (PLP8 : 0 < zlength (d_prog d8)).
        { change (d_prog d8) with (d_prog d3). rewrite (proj1 KD03). exact PLP. }
        (* ==== a14A_hooks: the stream's two hooks, then inflateInit_ | inflateInit2_ and the rest:
           A14_tlA.new14_tailA ==== *)
        rewrite EWB.
        apply im_prefix.
        eapply (A14_segA.a14A_hooks FR fc (ac_s1 F) (V_A F) _ RNG7 m9 A flv (wz wbm) (wz 14) (wz 0) (wz 0));
          [ exact AMR | exact FLR | clear - S1R AL; lia | clear - S1R; lia
          | clear - BK'; lia
          | exact MI9
          | rewrite ESH88; exact (SHQ 9 (or_intror eq_refl))
          | exact C184_9 | exact FAR9 | exact B80c
          | rewrite ESH88; eapply rng_sub; [exact RQS| lia| lia]
          | exact (RSo7 184 ltac:(lia) ltac:(lia)) | exact RIMG7
          | eapply rng_sub; [exact RQ| lia| lia]
          | | ].
        + (* plain: inflateInit_ *)
          intros m10 FL1 MU10 WM10 MI10 CH10 yv13.
          destruct (AFTER m10 MU10 WM10 MI10 CH10) as (MO10 & LX10 & AF10 & AK10 & PR10 & FRESH10).
          assert (EKF : kf = true)
            by (destruct kf; [reflexivity| cbn [Z.b2z] in FVAL; rewrite FL1 in FVAL; discriminate FVAL]).
          apply evt_done. rewrite FL1. rewrite EKF. cbv beta iota.
          eapply (A14_tlA.new14_tailA RESV AI glob_shzA ZKD ZKI HPUT NSITE_P NSITE_Q NMSG_H TFP TAR PI SDF SIF TRF GS_ACI
                    ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG HCI IW1 IW2
                    VERS _ F RNG RNG7 d d3 d8 s7 m m10 c8 p A LA4 LBL4 errv4 HA 0 true wbm
                    T X hv sn st h2 fsv s0);
            [ exact AOK | exact ESP | exact FP | exact FPK7 | exact MO10 | exact LX10
            | reflexivity | reflexivity | reflexivity
            | exact DI8 | exact PLP8 | exact MF08 | lia | exact ROOM
            | unfold ARM_TICKS_MAX; lia
            | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR10| exact WVA]
            | exact WBR
            | exact FRESH10 | exact FSV | exact AF10 | exact AK10 | exact FRM | exact ARS
            | exact KOK | exact KERR ].
        + (* the chosen window bits: inflateInit2_ *)
          intros m10 FL0 MU10 WM10 MI10 CH10.
          destruct (AFTER m10 MU10 WM10 MI10 CH10) as (MO10 & LX10 & AF10 & AK10 & PR10 & FRESH10).
          assert (EKF : kf = false)
            by (destruct kf; [cbn [Z.b2z] in FVAL; rewrite FL0 in FVAL; discriminate FVAL| reflexivity]).
          apply evt_done. rewrite FL0. rewrite EKF. cbv beta iota.
          eapply (A14_tlA.new14_tailA RESV AI glob_shzA ZKD ZKI HPUT NSITE_P NSITE_Q NMSG_H TFP TAR PI SDF SIF TRF GS_ACI
                    ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG HCI IW1 IW2
                    VERS _ F RNG RNG7 d d3 d8 s7 m m10 c8 p A LA4 LBL4 errv4 HA 0 false wbm
                    T X hv sn st h2 fsv s0 _ _ _ (wz 0));   (* x13 is not in the inflateInit2_ entry's registers *)
            [ exact AOK | exact ESP | exact FP | exact FPK7 | exact MO10 | exact LX10
            | reflexivity | reflexivity | reflexivity
            | exact DI8 | exact PLP8 | exact MF08 | lia | exact ROOM
            | unfold ARM_TICKS_MAX; lia
            | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR10| exact WVA]
            | exact WBR
            | exact FRESH10 | exact FSV | exact AF10 | exact AK10 | exact FRM | exact ARS
            | exact KOK | exact KERR ]. }
    (* ==== read 1 (a14A_s1: the base's low part), at d / c / m ==== *)
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d s m c LA LBL errv AOKs FP MO0 PLP)
      as (V0 & PB0 & MI0 & PRE0 & PL0 & SZP0 & RV0 & RP0 & FV0 & FP0 & FPS0 & _).
    apply im_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 14%N) with A14_segA.A14_ENTRY.
    eapply (A14_segA.a14A_s1 FR fc (ac_s1 F) (V_A F) _ RNG m c P);
      [ exact V0 | exact PB0 | exact MI0 | exact PRE0 | exact PL0 | exact SZP0 | exact RV0 | exact RP0 | exact FV0
      | exact FP0 | exact FPS0 | ].
    intros m1 ya1 yb1 V1 _ MI1 _ MU01 WM01.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 d d1 s m m1 c LA LBL errv
                T X hv sn st h2 fsv AOK ESP MO0 eq_refl DI MF00 ltac:(lia) FSV AF AK PR00 V1 MI1 MU01 WM01)
      as (_ & MC1 & AF1 & AK1 & PR1 & DI1 & MF1 & _).
    (* r2: no op-index park (11-15's a14A_s2 / st496_closeA): read 2 starts where read 1 left the memory *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d1 s m1 c1) MC1) as (LA1b & LBL1b & errv1b & MO1b).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d1 s m1 c1 LA1b LBL1b errv1b AOKs FP MO1b PLP1)
      as (V1c & PB1c & MI1c & PRE1c & PL1c & SZP1c & RV1c & RP1c & FV1c & FP1c & FPS1c & _).
    rewrite EP1 in PB1c, PRE1c. change (to_bytes (d_prog d)) with P in PB1c, PRE1c.
    change (wz (mv_frame_end c)) with (wz (mv_frame_end c1)).
    assert (FW : Forall (fun iv : Z * Z => V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)
                        [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)])
      by (repeat (apply Forall_cons; [cbn [fst snd]; unfold A_V_SIZE; lia|]); apply Forall_nil).
    destruct (Z_lt_le_dec (mv_pc c1) (mv_frame_end c1)) as [LT|GE].
    - (* ======== the program is not exhausted: a14A_s3 (the second read), then a14A_s4 (the flag) ======== *)
      eapply (A14_segA.a14A_s3 FR fc (ac_s1 F) (V_A F) _ RNG m1 bsm c1 P);
        [ exact V1c | exact PB1c | exact MI1c | exact PRE1c | exact PL1c | exact SZP1c | exact RV1c | exact RP1c | exact FV1c
        | exact FP1c | exact FPS1c | exact BSR | exact LT | ].
      intros m2 ya2 yb2 V2 _ MI2 _ MU12 WM12.
      destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 d1 d2 s m1 m2 c1 LA1b LBL1b errv1b
                  T X hv sn st h2 fsv AOK ESP MO1b eq_refl DI1 MF1 ltac:(lia) FSV AF1 AK1 PR1 V2 MI2 MU12 WM12)
        as (_ & MC2 & AF2 & AK2 & PR2 & DI2 & MF2 & _).
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d2 s m2 c2) MC2) as (LA2 & LBL2 & errv2 & MO2).
      destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d2 s m2 c2 LA2 LBL2 errv2 AOKs FP MO2 PLP2)
        as (V2' & PB2 & MI2' & PRE2 & PL2 & SZP2 & RV2 & RP2 & FV2 & FP2 & FPS2 & _).
      rewrite EP2 in PB2, PRE2. change (to_bytes (d_prog d)) with P in PB2, PRE2.
      (* the fused third read's registers: a4 = the position before the second read, a6 = the position *)
      assert (EPC2 : mv_pc c2 = mv_pc c1 + 1).
      { unfold c2. cbn [mv_pc set_pc]. unfold u8_pc.
        replace (mv_pc c1 <? mv_frame_end c1) with true by (symmetry; apply Z.ltb_lt; exact LT). reflexivity. }
      assert (EA4 : wz (mv_pc c1) = wz (mv_pc c2 - 1)) by (f_equal; lia).
      assert (EA6 : wz (mv_pc c1 + 1) = wz (mv_pc c2)) by (f_equal; lia).
      rewrite EA6, EA4.
      change (wz (mv_frame_end c1)) with (wz (mv_frame_end c2)).
      change (wz (mv_prog c1)) with (wz (mv_prog c2)).
      (* x15 and x16 are not in a14A_s4's entry registers (a5, a6 are the program's base and the position) *)
      eapply (A14_segA.a14A_s4 FR fc (ac_s1 F) (V_A F) _ RNG m2 bsm (u8_val c1 P) c2 P);
        [ exact V2' | exact PB2 | exact MI2' | exact PRE2 | exact PL2 | exact SZP2 | exact RV2 | exact RP2 | exact FV2
        | exact FP2 | exact FPS2 | exact BSR | exact BR2 | ].
      intros m3 ya3 yb3 yc3 yd3 V3 _ MI3 _ MU23 WM23.
      rewrite <- EC3 in V3.
      destruct (A38_kitA.flag_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 d2 s m2 m3 c2 LA2 LBL2 errv2
                  T X hv sn st h2 fsv _ AOK ESP MO2 DI2 MF2 ltac:(lia) FSV AF2 AK2 PR2 FW V3 MI3 MU23 WM23)
        as (_ & MC3 & AF3 & AK3 & PR3 & DI3 & MF3 & _).
      apply evt_done.
      exact (REST m3 _ _ _ _ _ _ _ MC3 AF3 AK3 PR3 DI3 MF3).
    - (* ======== the program is exhausted: both later readers see the end: a14A_s3m, ONE memory change ======== *)
      destruct (u8_exhaustedA c1 P GE) as (XH1 & XV1).
      assert (EC21 : c2 = c1) by (unfold c2; exact XH1).
      assert (GE2 : mv_frame_end c2 <= mv_pc c2) by (rewrite EC21; exact GE).
      destruct (u8_exhaustedA c2 P GE2) as (XH2 & XV2).
      (* the read's close at the same memory *)
      assert (V1d : VAT psegs m1 (V_A F) (set_pc c1 (u8_pc c1))) by (rewrite XH1; exact V1c).
      destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 d1 d2 s m1 m1 c1 LA1b LBL1b errv1b
                  T X hv sn st h2 fsv AOK ESP MO1b eq_refl DI1 MF1 ltac:(lia) FSV AF1 AK1 PR1 V1d MI1c
                  (munch_refl [(V_A F + 16, V_A F + 24)] m1) (wmono_refl psegs m1))
        as (_ & MC2 & AF2 & AK2 & PR2 & DI2 & MF2 & _).
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d2 s m1 c2) MC2) as (LA2 & LBL2 & errv2 & MO2).
      eapply (A14_segA.a14A_s3m FR fc (ac_s1 F) (V_A F) _ RNG m1 bsm c1 P);
        [ exact V1c | exact MI1c | exact PRE1c | exact RV1c | exact FV1c | exact BSR | exact GE | ].
      intros m3 ya3 V3 MI3 MU13 WM13.
      assert (EC31 : set_bits c1 0 7 = c3).
      { rewrite EC3. unfold xf. rewrite XV2, XH2, EC21. reflexivity. }
      rewrite EC31 in V3.
      destruct (A38_kitA.flag_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 d2 s m1 m3 c2 LA2 LBL2 errv2
                  T X hv sn st h2 fsv _ AOK ESP MO2 DI2 MF2 ltac:(lia) FSV AF2 AK2 PR2 FW V3 MI3 MU13 WM13)
        as (_ & MC3 & AF3 & AK3 & PR3 & DI3 & MF3 & _).
      apply evt_done.
      (* the machine's s2 = bs + 8 and s3 = 0 are the model's window bits and flag at two exhausted reads *)
      assert (EWM : wbm = bsm + 8) by (unfold wbm; rewrite XV1; reflexivity).
      assert (EFL : flv = 0) by (unfold flv, xf; rewrite XV2; reflexivity).
      pose proof (REST m3 ya3) as R.
      rewrite EWM, EFL in R.
      eapply R; [ exact MC3 | exact AF3 | exact AK3 | exact PR3 | exact DI3 | exact MF3 ].
  Qed.
End InfNew14A.
