(*                      (api r2         , ASan pin         , lps         ): D17b/DUA/Tr2/Pf/A3_defnewA.v = THE CORE OF ROW
   A_A03 (arm 3, op_def_new) on the r2 ASan target_run: ArmStmtAS.arm_stmtAxTS at k = 3 at the composition's instance
   (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, LibRepA.hpA). Base:            relabel/e11
   D17b/DUA/Tr2/Sp/A3_defnewA.v (the 11-15         D17b/DUA/Sp/A3_defnewA.v r1, replay-free, relabelled and repathed),
   FITTED to r2 by hand over my r2 walk (Pf/A_A03_rows         , Pf/A_A03_reads         ) and my r2 Pf/A3_zaA, Pf/A3_tlA:
   - V in s10; s6 .. s11 are ArmStmtA r2's arm_regsA words; the op index stays in s4 to the hooks' piece, which parks it
     in the frame's scratch word 424 (11-15: a3A_s6a parked it in 496 first);
   - r2's walk has two frame stores of its own among the reads: the level into the scratch word 176 (a3A_s176, after
     the first read) and the strategy into 248 (a3A_s248, before the flag's byte); each is closed by [fstore3A] below
     (A38_kitA.minvc_vwV38 with a stack window, the frame by AFrameWA.aframe_set176A / aframe_set248A);
   - the read of the wrap (a3A_r5) and of the flag's byte (a3A_r6) take the shadow base from the frame word 456;
   - the hooks' piece (a3A_z) also stores the plain flag (word 168) and the op index (word 424): its close takes the
     three windows at once (A_pendGA's call close at sp = s1 + 432, the frame by AFrameWA.aframe_setsA);
   - THE ENDS (r2): rc 0 at target_run+0x2adc with s8 = the stream (A_tr_closeA.arm_selfQ8A; A14_accA.accA_rc0 and
     arm_cnt0_evtA), rc 1 back from note_msg at target_run+0x38cc with s3 = the op index (arm_selfQ3A; accA_rc1 and
     arm_cnt1_evtA), rc 2 when the live cap refuses: r2's SKIP entry target_run+0x2ba0 is reached with s6 = the window
     bits (not SHB), so A_tr_skipA.arm_skipQA does not fit; the walk is my own A_A03_rows.a3A_t2 (it reloads s6 and s8)
     and the close A_tr_closeA.acct_closeA, as A_tr_skipA.arm_skip_evtA does after its walk ([arm3_t2QA] below).
   The base's header follows (its names of 11-15 pieces stand for their r2 fits above).
   r1 (      ,                 ,           ; G2, the ASan ORIGINAL image, zlib 1.4).
   r1 = r0 56a6fe46 (RED at its first build, tag t2t, l.362: `rewrite <- (ret_pc_even ..) by (unfold ..; cbn; lia)`
   gave "No applicable tactic" at `lia`. ROOT CAUSE: with stdpp loaded `cbn` leaves `.. mod 2` unreduced and lia's
   division hook fails in the proof's context; my two-goal       A3_dbg1 without stdpp passed). CURE: the one fact
   `ret_pc (wz + 0x3b7c) = wz + 0x3b7c` is a lemma of its own by computation ([ret_pc_acc1A]), used at its three
   places. Nothing else differs from r0.
   THE TOP OF ARM 3 (OP_DEF_NEW) OF THE ORIGINAL target_run (dsl_step inlined):       's statement
   `ArmStmtAS.arm_stmtAxTS .. 3` (the contract's premises, then exit_kitA, sm_free 2, target_run's record trrec_okA
   and ac_sp F <= s0: an arm with an inlined dsl_zalloc), AT THE CONCRETE LIBRARY REPRESENTATION (the lead's YES of
          for every top of mine whose one reader takes it there). The patched top (DUA/Sp/A_defnewA.defnew_A) has no
   Orig twin; this text takes its theorem's name.
   THE MODEL IS THE PATCHED ARM's (ZArmsGen.op_def_new: no driver check, no refusal but dsl_zalloc's live cap).
   THE PATH (over my Orig/DUA/Sp/A3_segA         , A3_zaA r1, A3_tlA r0):
   - FIVE INLINED PROGRAM BYTE READS (a3A_r1 .. a3A_r5: level, memLevel, strategy, the window bits' low part, the
     wrap), each closed by A38_kitA.rd8_closeA; the wrap's three machine outcomes are one continuation ([a3A_r5w],
     below, over [wb3]) and the model's ZArmsGen.wb_of is [wb3] ([wb_of_wb3]);
   - a3A_s6a: THE OP INDEX IS STORED IN THE FRAME WORD 496: A38_kitA.st496_closeA;
   - THE INLINED dsl_flag: a3A_r6 (the refill's byte) and a3A_c's two reservoir stores are ONE memory change inside
     V's window, closed by A38_kitA.flag_closeA (the reservoir is empty at an arm's entry: A38_kitA.flag_vmc_nb0);
   - a3A_c's live cap: over 4 MiB -> the model's dsl_zalloc refuses ([zalloc3_refusedA]), SKIP, THE rc 2 ENTRY
     (      's arm_rc2QA); else A3_zaA.za3_siteA (the grant) and       's A_zinlA.zinl_siteA: the invariant opened
     at the grown arena list (the lines of       's pilot A12_topA pf-r4 l.402-443);
   - a3A_z: the stream's two hooks (fa_ready = 1: LibRepA.ll_fa_readyA at LibRepFullA.lib_lawsA_full), the invariant
     closed over the hooks' window (A_pendGA.minvc_close_callA_fpk; the patched top's l.671-822, at F in the place
     of its pushed context), the fresh z_stream assembled ([fresh3_splitA]);
   - the init call, the note, dsl_hput or note_msg: A3_tlA.new3_tailA, its two ends named HERE: rc 0 at
     target_run + 0x2b94 with       's arm_selfQA, rc 1 at + 0x3b7c (back from note_msg, s8 = the stream) with
           's arm_selfQ8A (A_tr_closeA r3 e71c1ea6).
   THE WALK's POST IS THE DISJUNCTION arm_rc2QA \/ arm_selfQA (A14_accA.A_ACC0, 0) \/ arm_selfQ8A (A14_accA.A_ACC1_14,
   1). THE CLOSE of the two self ends: the model's accounting step (A_tr_closeA.implMDA_modifyA), THE SHARED
   ACCOUNTING PIECE CITED FROM       's A14_accA r1          (accA_rc0 / accA_rc1; the board         one home; my
   A3_segA's a3A_acc0 / a3A_x are NOT read here), the digest by       's acct_digest_rc0A / acct_digest_rc1A, then
   arm_cnt0_evtA / arm_cnt1_evtA.
   THE CONTRACT's COMING CHANGE (the board         `ac_sp F <= al_top` becomes `ac_sp F - 32 <= al_top`): this text
   reads al_top at ONE line (za3_siteA's weak premise `ac_s1 F + 672 <= al_top`), which both forms give.
   LOCAL: [wb3], [wb_of_wb3], [a3A_r5w] (a one-continuation form of my own segment a3A_r5: for A3_segA's next
   edition), [flag_val_nb0A] (for A38_kitA's next edition), [zalloc3_refusedA], [fresh3_splitA],
   [aframe_slots3A] and [aframe_hiA] (FRAME FACTS: TO BE REPLACED BY       's AFrameWA r3 aframe_wordA / the
   pilot's lines, when AFrameWA r3 is laid in my tree). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_hookStmt A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA RtCellsHeapA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* r2: the flag's record (11-15 D17b/DU/Sp/H_flag) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA ShadowKitA RelroLawsA A_nsiteS A_nsiteSo A_notemsgS ArmKitM1A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_ksiteS A_ksiteA LibRepAP A_hputLS A_pendGA A_pendCloseA A_wisiteA A_copyTA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A8_tailA A_inlrdPA A_tr_tailA A_tr_closeA AFrameWA ASpPres AFpZoneA ATopKitA ASpKit ASpKitS A4_ubA A38_kitA ASegKitA A_zinlA A14_accA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A03_rows A_A03_reads A3_zaA A3_tlA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS.   (*       's: arm_stmtAxTS *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.
Local Notation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
Local Notation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
Local Notation Z8 n := (repeat (Z_to_bv 8 0) n).

(** the machine's window bits from the low part [w] and the wrap byte's residue [j] (a3A_r5's three outcomes) *)
Definition wb3 (w j : Z) : Z := if j =? 1 then - 8 - w else if j =? 2 then w + 24 else w + 8.

(** the model's ZArmsGen.wb_of at the two choices is the machine's [wb3] at the two bytes *)
Lemma wb_of_wb3 : forall b4 b5, 0 <= b4 < 256 -> 0 <= b5 < 256 ->
  ZArmsGen.wb_of (8 + Z.of_N (Z.to_N b4 mod 8)) (Z.to_N b5 mod 3) = wb3 (Z.land b4 7) (b5 mod 3).
Proof.
  intros b4 b5 R4 R5. unfold ZArmsGen.wb_of, wb3.
  rewrite (ATopKitA.choice_zA b4 8) by lia. change (Z.of_N 8) with 8.
  replace (Z.land b4 7) with (b4 mod 8) by (symmetry; apply (Z.land_ones b4 3); lia).
  assert (E : (Z.to_N b5 mod 3 = Z.to_N (b5 mod 3))%N)
    by (change 3%N with (Z.to_N 3); rewrite <- Z2N.inj_mod by lia; reflexivity).
  rewrite E. pose proof (Z.mod_pos_bound b5 3 ltac:(lia)) as M.
  destruct (Z.eq_dec (b5 mod 3) 0) as [E0|N0]; [rewrite E0; cbn [Z.to_N N.eqb Z.eqb Pos.eqb]; lia|].
  destruct (Z.eq_dec (b5 mod 3) 1) as [E1|N1]; [rewrite E1; cbn [Z.to_N N.eqb Z.eqb Pos.eqb]; lia|].
  assert (E2 : b5 mod 3 = 2) by lia. rewrite E2. cbn [Z.to_N N.eqb Z.eqb Pos.eqb]. lia.
Qed.

(** the flag an empty reservoir gives: the refill byte's low bit *)
Lemma flag_val_nb0A : forall (c : vmc) (P : list byte), mv_nbits c = 0 ->
  flag_val c P = Z.land (u8_val c P) 1.
Proof.
  intros c P E.
  unfold flag_val, flag_bits.
  rewrite E. cbn [Z.eqb].
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u32.u8_val_obyte c P). reflexivity.
Qed.

(** the rc 1 accounting piece's address is even: note_msg returns to it as it stands *)
Lemma ret_pc_acc1A : ret_pc (wz A14_accA.A_ACC1_14) = wz A14_accA.A_ACC1_14.
Proof.
  apply ret_pc_even; unfold A14_accA.A_ACC1_14; vm_compute;
    first [reflexivity | (split; [intros HH; discriminate HH| reflexivity])].
Qed.

Section Loc3.
  Context {rc : runConstT}.

  (** [a3A_r5] with its three continuations as one, over [wb3] *)
  Lemma a3A_r5w : forall (FR : bvmap 5 word) (fc : bv 32) (S1 vA : Z)
      (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w : Z) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rngF RNG vA VSIZE ->
    rngF RNG (mv_prog v) (mv_prog_len v) -> rngF RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] -> rngF RNG (S1 + 456) 8 ->
    0 <= w < 8 ->
    (forall (m' : mem) (y10 y12 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> mem_inv psegs m' ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) y12 y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz (wb3 w (u8_val v P mod 3))) x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            FR (wz A_A03_rows.A3_R6) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz w) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (wz A_A03_rows.A3_R5) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS S0 SH VFR C456 R456 WR K.
    eapply (A_A03_reads.a3A_r5 FR fc S1 vA Q RNG m w v P);
      [ exact V | exact PB | exact MI | exact PRE | exact PLP | exact SZP | exact RV | exact RP | exact FV | exact FP
      | exact FPS | exact S0 | exact SH | exact VFR | exact C456 | exact R456 | exact WR | | | ];
      intros E m' y10 y12 y13 V' _ MI' _ MU WM;
      pose proof (K m' y10 y12 y13 V' MI' MU WM) as H; rewrite E in H; exact H.
  Qed.

  (** r2: A STORE INTO target_run's FRAME BELOW THE OUT SLOT (the arm's own scratch words): the opened invariant closes
      at the new memory (A38_kitA.minvc_vwV38 with a stack window, the model and V as they were), the preservation and
      the locals ride along; the frame at the new memory is the caller's to give (AFrameWA's setters) *)
  Lemma fstore3A : forall (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface)
      (glob_shzA : mem -> Prop)
      (GS_ACI : forall m m', glob_shzA m ->
         (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
            m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
            /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
         glob_shzA m')
      (ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                             /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv)
      (ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                            /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv)
      F RNG (d : DS) s (m m' : mem) (c : vmc) LA LBL errv T X X' hv sn st h2 fsv (W : list (Z * Z)),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    MemInvAo (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA
      F RNG d s m c LA LBL errv ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    Forall (fun iv : Z * Z => ac_s1 F <= fst iv /\ snd iv <= ac_s1 F + 568) W ->
    aframeA F T X' hv sn st h2 fsv m' ->
    MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA
      F RNG d s m' c
    /\ presFA AI F (winVA F) m m' /\ afkA F m'.
  Proof.
    intros AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG d s m m' c LA LBL errv T X X' hv sn st h2 fsv W
      AOK ESP MO FSV AF AK MU WM MI' FW AF'.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & _).
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold VSIZE in VLO. unfold ARM_STACK_A in S1R.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM|].
      rewrite vcells_size. apply A4_ubA.disj_ofF4u. eapply Forall_impl; [| exact FW].
      intros [l h] Hlh; cbn in Hlh |- *. unfold VSIZE. clear - Hlh VLO S1R. lia. }
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply (AFrameWA.stk_frame_wA F T X' hv sn st h2 fsv W m m'); [exact FSV| exact ESP| clear - S1R; lia| exact STK
      | exact MU| exact WM| | exact AF'].
      apply A4_ubA.disj_ofF4u. eapply Forall_impl; [| exact FW]. intros [l h] Hlh; cbn in Hlh |- *. lia. }
    destruct (A38_kitA.minvc_vwV38 AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG d d s m m' W c c LA LBL errv MO AOKs MU WM)
      as (MC' & PR).
    { clear - FW S1R ESPn. induction FW as [|[l h] W' H0 _ IH]; [apply warmA_nil|].
      cbn [fst snd] in H0. apply warmA_cons_stk; [lia| lia| exact IH]. }
    { eapply Forall_impl; [| exact FW]. intros [l h] Hlh; cbn in Hlh |- *. right. clear - Hlh S1R ESPn. lia. }
    { exact MI'. }
    { exact ST'. }
    { exact V'. }
    { exact REL. }
    { exact WF. }
    { exact (dkeepA_refl d). }
    { reflexivity. }
    { reflexivity. }
    split; [exact MC'|]. split; [exact PR| exact (ASpKitS.afk_keepVA AI F m m' AOK PR AK)].
  Qed.

  (** the model's dsl_zalloc(112) when the live cap is exceeded: nothing is done, the result is (false, d) *)
  Lemma zalloc3_refusedA : forall (RESV : list (Z * Z)) (RNG : footprint) (d : DS) (s : PStateA)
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

  (** a zeroed 112-byte payload in the cell form of A_i2wStmt.fresh_zstreamA: 64 bytes, the two hook words and
      the opaque word as zero words, 24 bytes *)
  Lemma fresh3_splitA : forall (m : mem) (B : Z),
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

  (** r2: the fixed frame words arm 3 reads: 184 = p_target_run__394 (+ 260 = fa_ready), 264 = the live cap
      constant, 496 = &V.arena (ArmStmtA r2's aflo_cells words 23, 33; A38_kitA.aframe_slots38A) *)
  Lemma aframe_slots3A : forall F T X hv sn st h2 fsv (m : mem), aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 184) [C8 (wz A_A03_rows.A3_FA)]
    /\ rw_cells psegs m (ac_s1 F + 264) [C8 (wz A_A03_rows.A3_CAPC)]
    /\ rw_cells psegs m (ac_s1 F + 496) [C8 (wz (V_A F + 176))].
  Proof.
    intros F T X hv sn st h2 fsv m H.
    split; [| split].
    - exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 23 ltac:(lia) H).
    - exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 33 ltac:(lia) H).
    - destruct (A38_kitA.aframe_slots38A F T X hv sn st h2 fsv m H) as (_ & H496). exact H496.
  Qed.

  (** the frame's last 128 bytes (target_run's saved registers: its record), whatever the scratch words hold.
      LOCAL, TO BE REPLACED BY AFrameWA's *)
  Lemma aframe_hiA : forall F T X hv sn st h2 fsv (m : mem), cells_size fsv = 104%nat ->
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
End Loc3.

Section DefNewA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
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

  (** the arm family has op_def_new at index 3: THE SAME MODEL as the patched arm's *)
  Hypothesis Z3 : zstepD 3%N = ZArmsGen.op_def_new (amallocD RESV) afreeD psa_so set_so_psa.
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
  (** the tail's sites and laws (A3_tlA's Section hypotheses, at the model's destructors) *)
  Hypothesis HPUT : A_hputLS.hput_siteLA_stmt SD SI TR TF hp AI glob_shzA ZKD ZKI.
  Hypothesis NSITE_P : forall o pv n nb,
    A_nsiteS.note_siteA_stmt (A_hputLS.librepPendA SD SI TR TF o pv n nb) hp AI glob_shzA.
  Hypothesis NMSG_H : forall HA,
    A_notemsgS.note_msg_siteAo_stmt (librepAH SD SI TR TF HA) hp AI glob_shzA.
  Hypothesis NSITE_Qd : forall HA q ma, A_nsiteS.note_siteA_stmt (A3_tlA.librepQdA HA q ma) hp AI glob_shzA.
  Hypothesis TFP : TREP_FP_A TR TF.
  Hypothesis TAR : TREP_ARENA_A TR TF.
  Hypothesis PI : A_hputLS.PEND_INTRO_A SD SI TR TF.
  Hypothesis SDF : SREP_DEF_FRAME_A SD.
  Hypothesis SIF : SREP_INF_FRAME_A SI.
  Hypothesis TRF : TREP_FRAME_A TR TF.
  Hypothesis DW2 : A_d2wStmt.deflateInit2_stmtA AI RESV.
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.
  Hypothesis MSTR : forall m, mem_inv psegs m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.shz psegs m AddrA.d_zutil____str__6 20
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m AddrA.d_zutil____str__6 20.

  (** r2: THE rc 2 END of arm 3: the SKIP entry target_run+0x2ba0 with s4 = the op index, s6 and s8 FREE (the walk
      there leaves the window bits in s6; A_A03_rows.a3A_t2 reloads s6 from the frame word 456 and s8 from 520), the
      rc fixed at 2, plus A_tr_closeA.arm_endRA (A_tr_skipA.arm_skipQA with s6 free) *)
  Definition arm3_t2QA (F : actxA) (RNG0 : footprint) (d0 : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word) : Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' =>
      exists (X : ascrA) (hv h2 : word) (m : mem)
             (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
        ms' = MS (mkR ra (wz (ac_s1 F)) gp tp t0 t1 t2 s0 (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (Z.of_N 3)) s5
                      s6 (wz (shadow_of (ac_fr F))) s8 (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) t3 t4 t5 t6)
                 FR (wz A_A03_rows.A3_RC2) fc None m (seg_rom psegs)
        /\ fst p = 2
        /\ A_tr_closeA.arm_endRA LIB hp AI glob_shzA F RNG0 d0 m0 T X hv sn st h2 fsv (snd p) s' RNG' m fc.

  (** its close, as the action: A_tr_skipA.arm_skipQ_closeA / arm_skip_evtA word for word, with my walk
      A_A03_rows.a3A_t2 in the place of A_A16_walk.sdA_skip *)
  Lemma arm3_t2Q_closeA : forall (F : actxA) (RNG0 : footprint) (d : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    forall (rcv : Z) (d4 : DS) (s : PStateA) (RNG : footprint) (ms : machine_state),
      arm3_t2QA F RNG0 d m0 T sn st fsv gp tp s0 (rcv, d4) s RNG ms ->
      ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.accountD (Z.of_N 3) rcv d4) s
        (fun r' s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                               /\ arm_postA LIB hp AI glob_shzA F 3%N T sn st fsv d m0 gp tp s0 r' s' RNG' ms')
        ms.
  Proof.
    intros F RNG0 d m0 T sn st fsv gp tp s0 AOK ESP BOK BLE BSK rcv d4 s RNG ms HQ.
    unfold arm3_t2QA in HQ. cbn [fst snd] in HQ.
    destruct HQ as (X & hv & h2 & m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s5 & s6 & s8
                    & t3 & t4 & t5 & t6 & FR & fc & EMS & RC2 & E).
    subst rcv.
    destruct E as (FPK & RV6 & RS1 & MI & AF & AK & PR & DI & AFR & FC). subst ms.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.accountD. apply A_tr_closeA.implMDA_modifyA.
    destruct MI as (c & MC). apply (MemInvAc_iff LIB hp AI glob_shzA) in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof (ASpKit.minv_wfcA LIB hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RVV
                       & VIM & VAB & _).
    pose proof MO as (V & REL & WF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & STK & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G13 & G14 & G15 & _).
    pose proof (vw_budget _ WF) as WB. pose proof (vw_step_max _ WF) as WSM.
    pose proof (af_n_ok _ _ AFR) as AOKn. pose proof (af_n_liberr _ _ AFR) as ALEn. pose proof (af_n_skip _ _ AFR) as ASKn.
    pose proof (af_budget _ _ AFR) as ABu.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold VSIZE in VLO.
    destruct (A_tr_closeA.aframe_tail_slotsA _ _ _ _ _ _ _ _ _ AF) as (SL384 & SL416 & SL520 & SL528).
    destruct (A38_kitA.aframe_slots38A F T X hv sn st h2 fsv m AF) as (SL456 & _).
    eapply (A_A03_rows.a3A_t2 FR fc (ac_s1 F) (V_A F) _ RNG m (Z.of_N 3) (ac_fr F + 160) c);
      [ exact V | exact WFC | exact MEMI | exact RVV | exact RV6 | lia
      | clear - S1R; lia | clear - S1R; lia | left; unfold VSIZE; clear - VLO S1R; unfold ARM_STACK_A in *; lia
      | exact SL416 | exact SL456 | exact SL520 | exact SL528
      | eapply rng_sub; [exact RS1| lia| unfold A_TRF_SIZE; lia]
      | eapply rng_sub; [exact RS1| lia| unfold A_TRF_SIZE; lia]
      | eapply rng_sub; [exact RS1| lia| unfold A_TRF_SIZE; lia]
      | rewrite G15, ASKn; lia
      | ].
    intros m' y10 y11 y12 V' MU' WM' MI'. apply evt_done.
    assert (B4 : d_n_ok d4 < d_budget d4 /\ d_n_liberr d4 < d_budget d4 /\ d_n_skip d4 < d_budget d4) by lia.
    destruct B4 as (B4a & B4b & B4c).
    (* acct_closeA takes the TailClose laws it uses, in TailClose's order (as A_tr_skipA.arm_skip_evtA) *)
    pose proof (A_tr_closeA.acct_closeA LIB hp AI glob_shzA) as AC.
    first [specialize (AC LR_FRAMEc) | idtac]. first [specialize (AC LR_VM) | idtac].
    first [specialize (AC GS_ACI) | idtac]. first [specialize (AC ACI_FILE) | idtac].
    first [specialize (AC ACI_BUF) | idtac].
    destruct (AC F RNG d4 s m m' c LA LBL errv (Z.of_N 3) 2 T X hv sn st h2 fsv AOK ESP MO AF AK ltac:(lia) B4a B4b B4c
                V' MU' WM' MI') as (MI2 & AF2 & AK2 & PR2).
    split; [exact FPK|].
    unfold arm_postA.
    exists ra, t0, t1, t2, y10, y11, y12, a3, a4, a5, a6, a7, s2, s3, (wz (Z.of_N 3)), s5, t3, t4, t5, t6, X, hv, h2,
           FR, fc, m'.
    split; [reflexivity|]. split; [exact FC|]. split; [exact MI2|]. split; [exact AF2|]. split; [exact AK2|].
    split; [eapply ASpPres.presFA_trans; [exact PR| exact PR2]|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp.ASpPure.fl_relA.
    exists 2, d4. split; [lia|]. split; [exact DI|]. split; [exact AFR| reflexivity].
  Qed.

  (** the grant branch of [defnew_A] (the live cap holds), cut out as a lemma over its goal at the branch bullet
      (the     Qed gate): generated by                 from the       A3_dq7; the facts the core derives from
      AOK / FP / ROOM / ESP / HP at its start are derived again here by the same lines *)
  Lemma defnew_grantA :
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem) (AOK : actx_okA F) (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE) (FP : fpA F RNG) (c : vmc) (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c) (FSV : cells_size fsv = 104%nat) (AF : aframeA F T X hv sn st h2 fsv m) (AK : afkA F m) (DI : dinv d) (ROOM : arm_room d) (PLP : 0 < zlength (d_prog d)) (BOK : d_n_ok d < d_budget d) (BLE : d_n_liberr d < d_budget d) (BSK : d_n_skip d < d_budget d) (NB0 : d_nbits d = 0) (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV) (FRM : frm0 fc) (XKm : exit_kitA m) (SMF2 : FrameOccA.sm_free (ac_L F) (ac_fk F) 2) (TRm : trrec_okA (ac_L F) m (ac_s1 F) (bv_unsigned s0)) (S0B : ac_sp F <= bv_unsigned s0) (LA LBL : list ablk3) (errv : word) (V : VAT psegs m (V_A F) c) (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c) (WF : vm_wf d) (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA) (SCR : scratch_okA m d LA) (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m) (LR : LIB m d (pws c) LA LBL) (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d) (SO : stdout_file m (psa_so s)) (PAY : bytes_at psegs m (ac_pay F) (to_bytes (d_prog d))) (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))) (IB1 : ab3_addr (ac_buf F) <= ac_cfg F) (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F) (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)) (ERR : rw_cells psegs m RERRNO_A [C4 errv]) (SPC : astdout_ptr_cells m) (MI : mem_inv psegs m) (STK : stk psegs m (ac_lo F) (ac_sp F)) (AUX : rauxv_okA m (ac_ab F)) (RTC : RtCellsA.rt_cellsA m) (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A) (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A) (SHZV : shz0 psegs m (V_A F) A_V_SIZE) (GLOB : glob_shzA m) (VHU : vhull_okA RNG m (V_A F)) (PEN : PenvA.penvA RNG m) (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv) (PCFE0 : d_pc d <= d_fe d) (MF00 : mf 0 d d) (PR00 : presFA AI F (winVA F) m m) (S16c : ac_s1 F mod 16 = 0) (DV16 : ∀ A0 n0 : Z, V_A F + 648 <= A0 → disjoint_from [(V_A F + 16, V_A F + 24)] A0 n0) (FHI0 : rw_cells psegs m (ac_s1 F + 576) (afhi_cells sn st h2 fsv)) (FHIsz : Z.of_nat (cells_size (afhi_cells sn st h2 fsv)) = 128),
    let d1 : DS := (u8DA d).2 in
    forall (EC1 : choiceDA 12 d = ((Z.to_N (u8DA d).1 mod 12)%N, d1)),
    let d2 : DS := (u8DA d1).2 in
    forall (EC2 : choiceDA 11 d1 = ((Z.to_N (u8DA d1).1 mod 11)%N, d2)),
    let d3 : DS := (u8DA d2).2 in
    forall (EC3 : choiceDA 6 d2 = ((Z.to_N (u8DA d2).1 mod 6)%N, d3)),
    let d4 : DS := (u8DA d3).2 in
    forall (EC4 : choiceDA 8 d3 = ((Z.to_N (u8DA d3).1 mod 8)%N, d4)),
    let d5 : DS := (u8DA d4).2 in
    forall (EC5 : choiceDA 3 d4 = ((Z.to_N (u8DA d4).1 mod 3)%N, d5)),
    let kf : bool := (flagD d5).1 in
    let d6 : DS := (flagD d5).2 in
    let P : list byte := to_bytes (d_prog d) in
    forall (V0 : VAT psegs m (V_A F) c) (PB0 : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) (MI0 : mem_inv psegs m) (PRE0 : u8_pre (V_A F) c (to_bytes (d_prog d))) (PL0 : 0 < mv_prog_len c) (SZP0 : shz psegs m (mv_prog c) (mv_prog_len c)) (RV0 : amem_rng (V_A F) VSIZE) (RP0 : amem_rng (mv_prog c) (mv_prog_len c)) (FV0 : rngF RNG (V_A F) VSIZE) (FP0 : rngF RNG (mv_prog c) (mv_prog_len c)) (FPS0 : rngF RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))) (m1a : mem) (yb1 yc1 : word),
    let c1 : vmc := set_pc c (u8_pc c) in
    forall (V1 : VAT psegs m1a (V_A F) c1) (MI1 : mem_inv psegs m1a) (MU01 : munch [(V_A F + 16, V_A F + 24)] m m1a) (WM01 : wmono psegs m m1a) (UB1 : (u8DA d).1 = u8_val c P) (MC1a : MemInvAc LIB hp AI glob_shzA F RNG d1 s m1a c1) (AF1a : aframeA F T X hv sn st h2 fsv m1a) (AK1a : afkA F m1a) (PR1a : presFA AI F (winVA F) m m1a) (DI1 : dinv d1) (MF1 : mf 0 d d1) (KD1 : dkeepA d d1) (EP1 : d_prog d1 = d_prog d) (PLP1 : 0 < zlength (d_prog d1)) (LA1a LBL1a : list ablk3) (errv1a : word) (MO1a : MemInvAo LIB hp AI glob_shzA F RNG d1 s m1a c1 LA1a LBL1a errv1a) (m1 : mem) (V1b : VAT psegs m1 (V_A F) c1) (MI1b : mem_inv psegs m1) (MU1b : munch [(ac_s1 F + 176, ac_s1 F + 184)] m1a m1) (WM1b : wmono psegs m1a m1),
    let lvv : Z := u8_val c P mod 12 - 2 in
    forall (C176b : rw_cells psegs m1 (ac_s1 F + 176) [C8 (wz lvv)]),
    let X1 : ascrA := AFrameWA.ascr_set176 X lvv in
    forall (AF1 : aframeA F T X1 hv sn st h2 fsv m1) (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d1 s m1 c1) (PR1b : presFA AI F (winVA F) m1a m1) (AK1 : afkA F m1) (PR1 : presFA AI F (winVA F) m m1) (LA1 LBL1 : list ablk3) (errv1 : word) (MO1 : MemInvAo LIB hp AI glob_shzA F RNG d1 s m1 c1 LA1 LBL1 errv1) (V1' : VAT psegs m1 (V_A F) c1) (PB1 : u8ro psegs m1 (mv_prog c1) (to_bytes (d_prog d))) (MI1' : mem_inv psegs m1) (PRE1 : u8_pre (V_A F) c1 (to_bytes (d_prog d))) (PL1 : 0 < mv_prog_len c1) (SZP1 : shz psegs m1 (mv_prog c1) (mv_prog_len c1)) (RV1 : amem_rng (V_A F) VSIZE) (RP1 : amem_rng (mv_prog c1) (mv_prog_len c1)) (FV1 : rngF RNG (V_A F) VSIZE) (FP1 : rngF RNG (mv_prog c1) (mv_prog_len c1)) (FPS1 : rngF RNG (shadow_of (mv_prog c1)) (Z.of_nat (nshz (mv_prog c1) (mv_prog_len c1)))) (m2 : mem) (ya2 yb2 yc2 : word),
    let c2 : vmc := set_pc c1 (u8_pc c1) in
    forall (V2 : VAT psegs m2 (V_A F) c2) (MI2 : mem_inv psegs m2) (MU12 : munch [(V_A F + 16, V_A F + 24)] m1 m2) (WM12 : wmono psegs m1 m2) (UB2 : (u8DA d1).1 = u8_val c1 P) (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m2 c2) (AF2 : aframeA F T X1 hv sn st h2 fsv m2) (AK2 : afkA F m2) (PR2 : presFA AI F (winVA F) m m2) (DI2 : dinv d2) (MF2 : mf 0 d d2) (K12 : dkeepA d1 d2) (KD2 : dkeepA d d2) (EP2 : d_prog d2 = d_prog d) (PLP2 : 0 < zlength (d_prog d2)) (LA2 LBL2 : list ablk3) (errv2 : word) (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d2 s m2 c2 LA2 LBL2 errv2) (V2' : VAT psegs m2 (V_A F) c2) (PB2 : u8ro psegs m2 (mv_prog c2) (to_bytes (d_prog d))) (MI2' : mem_inv psegs m2) (PRE2 : u8_pre (V_A F) c2 (to_bytes (d_prog d))) (PL2 : 0 < mv_prog_len c2) (SZP2 : shz psegs m2 (mv_prog c2) (mv_prog_len c2)) (RV2 : amem_rng (V_A F) VSIZE) (RP2 : amem_rng (mv_prog c2) (mv_prog_len c2)) (FV2 : rngF RNG (V_A F) VSIZE) (FP2 : rngF RNG (mv_prog c2) (mv_prog_len c2)) (FPS2 : rngF RNG (shadow_of (mv_prog c2)) (Z.of_nat (nshz (mv_prog c2) (mv_prog_len c2)))) (m3 : mem) (ya3 yb3 yc3 : word),
    let c3 : vmc := set_pc c2 (u8_pc c2) in
    forall (V3 : VAT psegs m3 (V_A F) c3) (MI3 : mem_inv psegs m3) (MU23 : munch [(V_A F + 16, V_A F + 24)] m2 m3) (WM23 : wmono psegs m2 m3) (UB3 : (u8DA d2).1 = u8_val c2 P) (MC3 : MemInvAc LIB hp AI glob_shzA F RNG d3 s m3 c3) (AF3 : aframeA F T X1 hv sn st h2 fsv m3) (AK3 : afkA F m3) (PR3 : presFA AI F (winVA F) m m3) (DI3 : dinv d3) (MF3 : mf 0 d d3) (K23 : dkeepA d2 d3) (KD3 : dkeepA d d3) (EP3 : d_prog d3 = d_prog d) (PLP3 : 0 < zlength (d_prog d3)) (LA3 LBL3 : list ablk3) (errv3 : word) (MO3 : MemInvAo LIB hp AI glob_shzA F RNG d3 s m3 c3 LA3 LBL3 errv3) (V3' : VAT psegs m3 (V_A F) c3) (PB3 : u8ro psegs m3 (mv_prog c3) (to_bytes (d_prog d))) (MI3' : mem_inv psegs m3) (PRE3 : u8_pre (V_A F) c3 (to_bytes (d_prog d))) (PL3 : 0 < mv_prog_len c3) (SZP3 : shz psegs m3 (mv_prog c3) (mv_prog_len c3)) (RV3 : amem_rng (V_A F) VSIZE) (RP3 : amem_rng (mv_prog c3) (mv_prog_len c3)) (FV3 : rngF RNG (V_A F) VSIZE) (FP3 : rngF RNG (mv_prog c3) (mv_prog_len c3)) (FPS3 : rngF RNG (shadow_of (mv_prog c3)) (Z.of_nat (nshz (mv_prog c3) (mv_prog_len c3)))) (m4 : mem) (ya4 yb4 yc4 : word),
    let c4 : vmc := set_pc c3 (u8_pc c3) in
    forall (V4 : VAT psegs m4 (V_A F) c4) (MI4 : mem_inv psegs m4) (MU34 : munch [(V_A F + 16, V_A F + 24)] m3 m4) (WM34 : wmono psegs m3 m4) (UB4 : (u8DA d3).1 = u8_val c3 P) (MC4 : MemInvAc LIB hp AI glob_shzA F RNG d4 s m4 c4) (AF4 : aframeA F T X1 hv sn st h2 fsv m4) (AK4 : afkA F m4) (PR4 : presFA AI F (winVA F) m m4) (DI4 : dinv d4) (MF4 : mf 0 d d4) (K34 : dkeepA d3 d4) (KD4 : dkeepA d d4) (EP4 : d_prog d4 = d_prog d) (PLP4 : 0 < zlength (d_prog d4)) (LA4 LBL4 : list ablk3) (errv4 : word) (MO4 : MemInvAo LIB hp AI glob_shzA F RNG d4 s m4 c4 LA4 LBL4 errv4) (V4' : VAT psegs m4 (V_A F) c4) (PB4 : u8ro psegs m4 (mv_prog c4) (to_bytes (d_prog d))) (MI4' : mem_inv psegs m4) (PRE4 : u8_pre (V_A F) c4 (to_bytes (d_prog d))) (PL4 : 0 < mv_prog_len c4) (SZP4 : shz psegs m4 (mv_prog c4) (mv_prog_len c4)) (RV4 : amem_rng (V_A F) VSIZE) (RP4 : amem_rng (mv_prog c4) (mv_prog_len c4)) (FV4 : rngF RNG (V_A F) VSIZE) (FP4 : rngF RNG (mv_prog c4) (mv_prog_len c4)) (FPS4 : rngF RNG (shadow_of (mv_prog c4)) (Z.of_nat (nshz (mv_prog c4) (mv_prog_len c4)))) (WLR : 0 <= Z.land (u8_val c3 P) 7 < 8) (C456_4 : rw_cells psegs m4 (ac_s1 F + 456) [C8 (wz SHB)]) (m5 : mem) (ya5 yb5 yc5 : word),
    let c5 : vmc := set_pc c4 (u8_pc c4) in
    forall (V5 : VAT psegs m5 (V_A F) c5) (MI5 : mem_inv psegs m5) (MU45 : munch [(V_A F + 16, V_A F + 24)] m4 m5) (WM45 : wmono psegs m4 m5) (UB5 : (u8DA d4).1 = u8_val c4 P) (MC5 : MemInvAc LIB hp AI glob_shzA F RNG d5 s m5 c5) (AF5 : aframeA F T X1 hv sn st h2 fsv m5) (AK5 : afkA F m5) (PR5 : presFA AI F (winVA F) m m5) (DI5 : dinv d5) (MF5 : mf 0 d d5) (K45 : dkeepA d4 d5) (KD5 : dkeepA d d5) (EP5 : d_prog d5 = d_prog d) (PLP5 : 0 < zlength (d_prog d5)) (BR1 : 0 <= u8_val c P < 256) (BR2 : 0 <= u8_val c1 P < 256) (BR3 : 0 <= u8_val c2 P < 256) (BR4 : 0 <= u8_val c3 P < 256) (BR5 : 0 <= u8_val c4 P < 256),
    let xf : Z := u8_val c5 P in
    forall (BR6 : 0 <= xf < 256),
    let mlv : Z := u8_val c1 P mod 11 in
    let stv : Z := u8_val c2 P mod 6 in
    let wbv : Z := wb3 (Z.land (u8_val c3 P) 7) (u8_val c4 P mod 3) in
    forall (ELV : -2 + Z.of_N (Z.to_N (u8DA d).1 mod 12) = lvv) (EML : Z.of_N (Z.to_N (u8DA d1).1 mod 11) = mlv) (EST : Z.of_N (Z.to_N (u8DA d2).1 mod 6) = stv) (EWB : ZArmsGen.wb_of (8 + Z.of_N (Z.to_N (u8DA d3).1 mod 8)) (Z.to_N (u8DA d4).1 mod 3) = wbv) (LVR : -2 <= lvv <= 9) (MLR : 0 <= mlv <= 10) (STR : 0 <= stv <= 5) (WBR : -15 <= wbv <= 31) (LA5 LBL5 : list ablk3) (errv5 : word) (MO5 : MemInvAo LIB hp AI glob_shzA F RNG d5 s m5 c5 LA5 LBL5 errv5) (V5' : VAT psegs m5 (V_A F) c5) (MI5' : mem_inv psegs m5) (RV5 : amem_rng (V_A F) VSIZE) (FV5 : rngF RNG (V_A F) VSIZE) (m6 : mem) (V6 : VAT psegs m6 (V_A F) c5) (MI6 : mem_inv psegs m6) (MU56 : munch [(ac_s1 F + 248, ac_s1 F + 256)] m5 m6) (WM56 : wmono psegs m5 m6) (C248' : rw_cells psegs m6 (ac_s1 F + 248) [C8 (wz stv)]),
    let XK : ascrA := AFrameWA.ascr_set248 X1 stv in
    forall (AF6 : aframeA F T XK hv sn st h2 fsv m6) (MC6 : MemInvAc LIB hp AI glob_shzA F RNG d5 s m6 c5) (P56 : presFA AI F (winVA F) m5 m6) (AK6 : afkA F m6) (PR6 : presFA AI F (winVA F) m m6) (LA6 LBL6 : list ablk3) (errv6 : word) (MO6 : MemInvAo LIB hp AI glob_shzA F RNG d5 s m6 c5 LA6 LBL6 errv6) (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5) (WF6 : vm_wf d5) (V6' : VAT psegs m6 (V_A F) c5) (PB6 : u8ro psegs m6 (mv_prog c5) (to_bytes (d_prog d))) (MI6' : mem_inv psegs m6) (PRE6 : u8_pre (V_A F) c5 (to_bytes (d_prog d))) (PL6 : 0 < mv_prog_len c5) (SZP6 : shz psegs m6 (mv_prog c5) (mv_prog_len c5)) (RV6 : amem_rng (V_A F) VSIZE) (RP6 : amem_rng (mv_prog c5) (mv_prog_len c5)) (FV6 : rngF RNG (V_A F) VSIZE) (FP6 : rngF RNG (mv_prog c5) (mv_prog_len c5)) (FPS6 : rngF RNG (shadow_of (mv_prog c5)) (Z.of_nat (nshz (mv_prog c5) (mv_prog_len c5)))) (C456_6 : rw_cells psegs m6 (ac_s1 F + 456) [C8 (wz SHB)]) (m7 : mem) (ya6 yb6 yc6 : word) (V7 : VAT psegs m7 (V_A F) (set_pc c5 (u8_pc c5))) (MI7 : mem_inv psegs m7) (MU67 : munch [(V_A F + 16, V_A F + 24)] m6 m7) (WM67 : wmono psegs m6 m7),
    let c6 : vmc := set_bits (set_pc c5 (u8_pc c5)) (xf ≫ 1) 7 in
    forall (ENB : mv_nbits c = d_nbits d) (NB5 : mv_nbits c5 = 0) (EC6 : flag_vmc c5 (to_bytes (d_prog d5)) = c6) (ELIVE5 : mv_live c5 = d_live d5) (C264_6 : rw_cells psegs m6 (ac_s1 F + 264) [C8 (wz A_A03_rows.A3_CAPC)]) (C264_7 : rw_cells psegs m7 (ac_s1 F + 264) [C8 (wz A_A03_rows.A3_CAPC)]) (FLG : ∀ m8 : mem, VAT psegs m8 (V_A F) c6 → mem_inv psegs m8 → munch [(V_A F + 576, V_A F + 584)] m7 m8 → wmono psegs m7 m8 → Z.b2z kf = Z.land xf 1 ∧ MemInvAc LIB hp AI glob_shzA F RNG d6 s m8 c6 ∧ aframeA F T XK hv sn st h2 fsv m8 ∧ afkA F m8 ∧ presFA AI F (winVA F) m m8 ∧ dinv d6 ∧ mf 0 d d6 ∧ dkeepA d5 d6) (LE : mv_live (set_pc c5 (u8_pc c5)) + 128 <= A_A03_rows.A3_ARENA_CAP) (m8 : mem) (yd2 yd3 yd4 yd5 : word) (V8 : VAT psegs m8 (V_A F) (set_bits (set_pc c5 (u8_pc c5)) (xf ≫ 1) 7)) (MI8 : mem_inv psegs m8) (MU78 : munch [(V_A F + 576, V_A F + 584)] m7 m8) (WM78 : wmono psegs m7 m8),
    evtF psegs RNG (λ ms' : machine_state, implMDA RNG ((ok <- dsl_zalloc (amallocD RESV) Lz SIZEOF_z_stream;; (if negb ok then ret DSL_SKIP else ' (os, zr) <- zliftD (amallocD RESV) afreeD req_fa G0 (λ hk : zhooks zghost, if kf then Deflate.deflateInit2_m hk {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |} (-2 + Z.of_N (Z.to_N (u8DA d).1 mod 12)) Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY else Deflate.deflateInit2_m hk {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |} (-2 + Z.of_N (Z.to_N (u8DA d).1 mod 12)) Z_DEFLATED (if kf then 15 else ZArmsGen.wb_of (8 + Z.of_N (Z.to_N (u8DA d3).1 mod 8)) (Z.to_N (u8DA d4).1 mod 3)) (Z.of_N (Z.to_N (u8DA d1).1 mod 11)) (Z.of_N (Z.to_N (u8DA d2).1 mod 6)));; znote psa_so set_so_psa (DslBytes.s "def_new lvl=" ++ sdecZ (-2 + Z.of_N (Z.to_N (u8DA d).1 mod 12)) ++ DslBytes.s " wb=" ++ sdecZ (if kf then 15 else ZArmsGen.wb_of (8 + Z.of_N (Z.to_N (u8DA d3).1 mod 8)) (Z.to_N (u8DA d4).1 mod 3)) ++ DslBytes.s " ml=" ++ sdecZ (Z.of_N (Z.to_N (u8DA d1).1 mod 11)) ++ DslBytes.s " st=" ++ sdecZ (Z.of_N (Z.to_N (u8DA d2).1 mod 6)) ++ DslBytes.s " plain=" ++ sdecZ (if kf then 1 else 0) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ nl);;; match os with | Some ds => if zr_rc zr =? Z_OK then dsl_hput Lz (z_killD ZKD ZKI) K_DEF (Some (ZO_def (zr_strm zr) ds)) ((if kf then 15 else ZArmsGen.wb_of (8 + Z.of_N (Z.to_N (u8DA d3).1 mod 8)) (Z.to_N (u8DA d4).1 mod 3)) + WB_BIAS);;; ret DSL_OK else ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr);;; ret DSL_LIBERR | None => ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr);;; ret DSL_LIBERR end)) d6) s (λ (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state), arm3_t2QA F RNG d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 p s' RNG' ms'0 ∨ A_tr_closeA.arm_selfQ8A LIB hp AI glob_shzA F RNG 3 d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 A14_accA.A_ACC0 0 p s' RNG' ms'0 ∨ A_tr_closeA.arm_selfQ3A LIB hp AI glob_shzA F RNG 3 d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 A14_accA.A_ACC1_14 1 p s' RNG' ms'0) ms') (MS (mkR (wz A_A03_rows.A3_RET_MAL) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz (ac_s1 F)) (wz 128) yd2 yd3 yd4 yd5 a5 a6 a7 (wz xf) (wz stv) (wz (Z.of_N 3)) (wz mlv) (wz wbv) (wz (shadow_of (ac_fr F))) (wz (ac_fr F + 160)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) t3 t4 t5 t6) FR (wz AddrA.f_tramp_alloc_raw_malloc) fc None m8 (seg_rom psegs)).
  Proof.
    intros F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV AF AK DI ROOM PLP BOK BLE BSK NB0 ARS FRM XKm SMF2 TRm S0B LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN MO0 PCFE0 MF00 PR00 S16c DV16 FHI0 FHIsz d1 EC1 d2 EC2 d3 EC3 d4 EC4 d5 EC5 kf d6 P V0 PB0 MI0 PRE0 PL0 SZP0 RV0 RP0 FV0 FP0 FPS0 m1a yb1 yc1 c1 V1 MI1 MU01 WM01 UB1 MC1a AF1a AK1a PR1a DI1 MF1 KD1 EP1 PLP1 LA1a LBL1a errv1a MO1a m1 V1b MI1b MU1b WM1b lvv C176b X1 AF1 MC1 PR1b AK1 PR1 LA1 LBL1 errv1 MO1 V1' PB1 MI1' PRE1 PL1 SZP1 RV1 RP1 FV1 FP1 FPS1 m2 ya2 yb2 yc2 c2 V2 MI2 MU12 WM12 UB2 MC2 AF2 AK2 PR2 DI2 MF2 K12 KD2 EP2 PLP2 LA2 LBL2 errv2 MO2 V2' PB2 MI2' PRE2 PL2 SZP2 RV2 RP2 FV2 FP2 FPS2 m3 ya3 yb3 yc3 c3 V3 MI3 MU23 WM23 UB3 MC3 AF3 AK3 PR3 DI3 MF3 K23 KD3 EP3 PLP3 LA3 LBL3 errv3 MO3 V3' PB3 MI3' PRE3 PL3 SZP3 RV3 RP3 FV3 FP3 FPS3 m4 ya4 yb4 yc4 c4 V4 MI4 MU34 WM34 UB4 MC4 AF4 AK4 PR4 DI4 MF4 K34 KD4 EP4 PLP4 LA4 LBL4 errv4 MO4 V4' PB4 MI4' PRE4 PL4 SZP4 RV4 RP4 FV4 FP4 FPS4 WLR C456_4 m5 ya5 yb5 yc5 c5 V5 MI5 MU45 WM45 UB5 MC5 AF5 AK5 PR5 DI5 MF5 K45 KD5 EP5 PLP5 BR1 BR2 BR3 BR4 BR5 xf BR6 mlv stv wbv ELV EML EST EWB LVR MLR STR WBR LA5 LBL5 errv5 MO5 V5' MI5' RV5 FV5 m6 V6 MI6 MU56 WM56 C248' XK AF6 MC6 P56 AK6 PR6 LA6 LBL6 errv6 MO6 REL6 WF6 V6' PB6 MI6' PRE6 PL6 SZP6 RV6 RP6 FV6 FP6 FPS6 C456_6 m7 ya6 yb6 yc6 V7 MI7 MU67 WM67 c6 ENB NB5 EC6 ELIVE5 C264_6 C264_7 FLG LE m8 yd2 yd3 yd4 yd5 V8 MI8 MU78 WM78.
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
    pose proof S1R as S1Rn. unfold ARM_STACK_A in S1Rn.
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof (vw_live _ WF6) as RL5.
      destruct (FLG m8 V8 MI8 MU78 WM78) as (FVAL & MC8 & AF8 & AK8 & PR8 & DI6 & MF6 & K56).
      apply evt_done. cbv beta iota zeta.
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d6 s m8 c6) MC8) as (LA8 & LBL8 & errv8 & MO8).
      pose proof MO8 as (V8o & REL8 & WF8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8
                         & SPC8 & MI8o & STK8 & AUX8 & RT8 & SZS8 & SW8 & SZV8 & GLOB8 & VH8 & PEN8).
      destruct (stk_split psegs m8 (ac_lo F) (ac_s1 F) (ac_sp F) STK8 ltac:(unfold ARM_STACK_A in *; lia)) as [STL8 _].
      assert (SZL8 : stk_shz0 psegs m8 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A).
      { unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m8 (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [| | | | | exact SZS8]; unfold ARM_STACK_A in *; lia. }
      assert (PRE8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA AI (ac_L F) RNG (ac_s1 F) (V_A F) 112
                       (ac_lo F) c6 d6 s (LBa F LA8 LBL8) m8).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_pre_of_minvA;
          [ exact AOKs | exact FP | exact MO8 | exact STL8
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK, ARM_STACK_A in *; lia
          | lia | exact S16c | exact SZL8 | lia ]. }
      destruct (aframe_slots3A F T XK hv sn st h2 fsv m8 AF8) as (_ & _ & C496_8).
      destruct (A38_kitA.aframe_slots38A F T XK hv sn st h2 fsv m8 AF8) as (C456_8 & _).
      assert (C176_8 : rw_cells psegs m8 (ac_s1 F + 176) [C8 (wz (ax_176 XK))])
        by exact (AFrameWA.aframe_wordA F T XK hv sn st h2 fsv m8 22 ltac:(lia) AF8).
      destruct (aframe_hiA F T XK hv sn st h2 fsv m8 FSV AF8) as (FHI8 & _).
      (* target_run's record at m8: the frame's last bytes are the same cells; above the frame, the preservation *)
      assert (TR8 : trrec_okA (ac_L F) m8 (ac_s1 F) (bv_unsigned s0)).
      { apply (ASpKitS.trrec_keep_mrdA (ac_L F) m m8 (ac_s1 F) (bv_unsigned s0) TRm). intros a Ha.
        destruct (Z_lt_le_dec a (ac_sp F)) as [LT|GE].
        - eapply (ATopKitA.rw_cells_same_mrdA m m8 (ac_s1 F + 576) _ FHI0 FHI8). rewrite FHIsz. lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd.
          rewrite (proj1 (PR8 a ltac:(lia) ltac:(left; split; [lia| unfold winVA, V_A, A_V_OFF, A_V_SIZE in *; lia]))).
          reflexivity. }
      apply A_hsiteA.implMDA_bindD_cps.
      eapply im_mono.
      { eapply (A3_zaA.za3_siteA AI MSETF RESV (ac_L F) RNG (ac_s1 F) (V_A F) (ac_lo F) c6 d6 s (LBa F LA8 LBL8) m8 FR fc
                  (wz (ax_176 XK)));
          [ exact PRE8 | clear - S1R; lia | clear - S1R; lia | clear - TOP ESPn; lia | exact LE | exact C496_8
          | exact C456_8 | exact C176_8 | exact TR8
          | destruct (bv_unsigned s0 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F));
            (apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]])
          | exact ARS ]. }
      cbv beta. intros [ok d7] s7 RNG7 ms7 PO7.
      unfold A3_zaA.za3_postA in PO7.
      destruct PO7 as (FPLE7 & p & A & m9 & ra9 & t0' & t1' & t2' & a1' & a2' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                       & EQR & RAW & ->).
      injection EQR as -> ->.
      cbn [fst snd negb]. cbv beta iota.
      assert (GR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_grantA AI LIB hp glob_shzA F d6 s c6 LA8 LBL8
                     m8 (ac_s1 F) 112 errv8 s7 RNG7 m9 p A).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_siteA;
          first [ exact LR_FRAMEc | exact GS_ACI | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC
                | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact AOKs | exact MO8 | exact FPLE7 | exact RAW
                | (unfold ARM_STACK_A in *; lia) | lia ]. }
      destruct GR as (ZC & VH9 & BR & LIVE & V9 & REL9 & WF9 & CH9 & SCR9 & HP9 & LR9 & BLK9 & RA9 & RSA9).
      pose proof ZC as (MI9 & STA9 & ERR9 & AUX9 & SOE9 & AEF9 & SO9 & PAY9 & CFG9 & UP9 & RT9 & SZ9 & SW9 & SZV9 & GS9
                        & FRK9 & PR89 & ZP9).
      change (16 + 112) with 128 in *.
      assert (FPK7 : fpk (ac_L F) RNG RNG7)
        by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le; exact FPLE7).
      assert (FP7 : fpA F RNG7)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG7 RNG _ _ m AOKs HP FPK7 FP).
      destruct (A38_kitA.frame_rngs38A F RNG7 AOK ESP FP7) as (RSo7 & RIMG7).
      assert (AF9 : aframeA F T XK hv sn st h2 fsv m9).
      { assert (FSZK : Z.of_nat (cells_size (aframe_cells (ac_fr F) T XK hv sn st h2 fsv)) = 704)
          by (rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
        unfold aframeA in AF8 |- *. apply (FRK9 _ _ AF8); [lia|].
        rewrite FSZK. clear - S1R. lia. }
      assert (PR9 : presFA AI F (winVA F) m m9) by (eapply (ASpPres.presFA_trans AI F); [exact PR8| exact PR89]).
      assert (AK9 : afkA F m9) by exact (ASpKitS.afk_keepVA AI F m8 m9 AOK PR89 AK8).
      pose proof PEN8 as (PEN8m & PEN8r).
      assert (PEN9mK : forall L' RNG' st' LB', AHEAPa L' RNG' st' LB' m9 ->
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m9).
      { intros L' RNG' st' LB' HP9'. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
        all: first [ exact AOKs | exact ZP9 | exact HP8 | exact HP9' | exact PEN8m | exact ACI_SSP | exact ACI_BUFH | exact ACI_RSEG
                   | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact ACI_DSLC
                   | exact ACI_ERRNO ]. }
      assert (PEN9r : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_rng RNG7)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.penvA_rng_mono; [exact FPLE7| exact PEN8r]).
      pose proof (LibRepA.ll_fa_readyA _ _ LibRepFullA.lib_lawsA_full m9 d6 (pws c6) LA8 LBL8 LR9) as FAR9.
      destruct LR9 as (HA & LX9).
      set (c8 := A_sitesA.zgrowA_c c6 A 128) in *.
      set (d8 := A_zallocA.zgrantA d6 p 128) in *.
      pose proof (A_sitesA.zgrantA_fields d6 p 128) as (EA8 & EH8 & ET8 & EB8 & EPg8 & EC8 & EL8).
      assert (LX9g : librepAx SD SI TR TF m9 d8 (pws c8) ((p, A, 128) :: LA8) LBL8 HA).
      { eapply (LibRepAP.lrx_vmA SD SI TR TF m9 d6 d8); [| exact EH8| exact ET8| exact EB8].
        exact (LibRepAP.lrx_arenaA SD SI TR TF TAR m9 d6 (pws c6) LA8 LBL8 HA (p, A, 128) LX9). }
      assert (MO9 : MemInvAo (librepAH SD SI TR TF HA) hp AI glob_shzA F RNG7 d8 s7 m9 c8
                      ((p, A, 128) :: LA8) LBL8 errv8).
      { split; [exact V9|]. split; [exact REL9|]. split; [exact WF9|]. split; [exact CH9|]. split; [exact SCR9|].
        split; [exact HP9|]. split; [exact LX9g|]. split; [exact AEF9|]. split; [exact SO9|].
        split; [exact PAY9|]. split; [exact CFG9|]. split; [exact IB18|]. split; [exact IB28|]. split; [exact IB38|].
        split; [exact ERR9|]. split; [exact UP9|]. split; [exact MI9|]. split; [exact STA9|]. split; [exact AUX9|].
        split; [exact RT9|]. split; [exact SZ9|]. split; [exact SW9|]. split; [exact SZV9|]. split; [exact GS9|].
        split; [exact VH9|]. split; [exact (PEN9mK _ _ _ _ HP9)| exact PEN9r]. }
      (* ---- the new block: its bounds, its payload's footprint and zero shadow ---- *)
      pose proof BR as (BK & BN0 & BTOP & B16).
      assert (BK' := BK). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK'.
      assert (INQ : In (to_ablock (p, A, 128)) (LBa F ((p, A, 128) :: LA8) LBL8))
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
      destruct (fresh3_splitA m9 (A + 16) BLK9) as (B16c & B80c & B96c).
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
      destruct (aframe_slots3A F T XK hv sn st h2 fsv m9 AF9) as (C184_9 & _ & _).
      assert (C168_9 : rw_cells psegs m9 (ac_s1 F + 168) [C8 (wz (ax_168 XK))])
        by exact (AFrameWA.aframe_wordA F T XK hv sn st h2 fsv m9 21 ltac:(lia) AF9).
      assert (C248_9 : rw_cells psegs m9 (ac_s1 F + 248) [C8 (wz (ax_248 XK))])
        by exact (AFrameWA.aframe_wordA F T XK hv sn st h2 fsv m9 31 ltac:(lia) AF9).
      assert (C424_9 : rw_cells psegs m9 (ac_s1 F + 424) [C8 (wz (ax_424 XK))])
        by exact (AFrameWA.aframe_wordA F T XK hv sn st h2 fsv m9 53 ltac:(lia) AF9).
      (* ---- the blocks before the grant: apart from the new block, inside the heap's bounds ---- *)
      assert (OB : forall b, In b (ac_lb F ++ LA8 ++ LBL8) ->
                (ab3_addr b + ab3_size b <= A \/ A + 128 <= ab3_addr b)
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP).
      { intros b Hb.
        pose proof (A_wisiteA.blk_apart_in2W AI _ _ _ _ (ac_lb F) (LA8 ++ LBL8) (ac_fk F) b (p, A, 128) HP9 Hb) as D1.
        assert (INb : In (to_ablock b) (LBa F ((p, A, 128) :: LA8) LBL8)).
        { apply in_or_app; left; apply in_map. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app;
            [left; exact Hb| right; right; exact Hb]. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP9 INb) as (B0 & _ & BB).
        destruct b as [[pb0 Ab0] kb0].
        cbn in B0, BB. unfold ab3_addr, ab3_size in D1 |- *. cbn [fst snd] in D1 |- *.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0 |- *. clear - D1 B0 BB. repeat split; lia. }
      (* ---- the hooks' window (the block's bytes 80 .. 96) misses the library's footprint ---- *)
      assert (OUTH : forall a, 0 <= a < 2^64 ->
                (in_ablk3 LBL8 a \/ in_ablk3 (lib_arenaA LA8) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
                 \/ (exists a', (in_ablk3 LBL8 a' \/ in_ablk3 (lib_arenaA LA8) a') /\ a = shadow_of a')) ->
                outside [(A + 80, A + 96); (ac_s1 F + 168, ac_s1 F + 176); (ac_s1 F + 424, ac_s1 F + 432)] a).
      { assert (OBL : forall b, In b LBL8 \/ In b (lib_arenaA LA8) -> In b (ac_lb F ++ LA8 ++ LBL8)).
        { intros b [Hb|Hb]; apply in_or_app; right; apply in_or_app; [right; exact Hb| left].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.In_lib_arenaA; exact Hb. }
        intros a Ha HA0.
        destruct HA0 as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
        - pose proof (OB b (OBL b (or_introl Hb))) as (O1 & O2 & O3). cbn [outside].
          clear - O1 O3 Hr ALO S1Rn. repeat split; try exact I; lia.
        - pose proof (OB b (OBL b (or_intror Hb))) as (O1 & O2 & O3). cbn [outside].
          clear - O1 O3 Hr ALO S1Rn. repeat split; try exact I; lia.
        - unfold A_DSLC_LO, A_DSLC_HI in Hd. cbn [outside]. clear - Hd BK' ALO S1Rn AL. repeat split; try exact I; lia.
        - assert (A' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= a' < ATOP).
          { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)];
              [pose proof (OB b (OBL b (or_introl Hb))) as (_ & O2 & O3)
              | pose proof (OB b (OBL b (or_intror Hb))) as (_ & O2 & O3)]; clear - O2 O3 Hr; lia. }
          assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
          { clear - A' AH. unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *.
            rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
          cbn [outside]. unfold SHB in SB. clear - SB BK' ALO S1Rn AL. repeat split; try exact I; lia. }
      pose proof LX9 as (_ & _ & LBR9 & _ & _ & HL9 & _).
      assert (MCC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk_stmt
                      (librepAH SD SI TR TF HA) hp AI glob_shzA)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk (librepAH SD SI TR TF HA) hp AI
                    glob_shzA GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk_stmt in MCC.
      destruct (stk_split psegs m9 (ac_lo F) (ac_s1 F) (ac_sp F) STA9 ltac:(unfold ARM_STACK_A in *; lia)) as [STL9 _].
      destruct VFK as (cf & INF & VSZ).
      (* ---- what the tail takes, after a3A_z's stores m9 -> m10 (r2: the hooks, the plain flag at 168 and the op
         index at 424, one memory change) ---- *)
      set (XZ := AFrameWA.ascr_set424 (AFrameWA.ascr_set168 XK (Z.land xf 1)) 3).
      (* r2: every client address of the heap interface at sp = s1 + 432 lies above that sp or below the frame *)
      assert (FRW : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI
                       (LBa F ((p, A, 128) :: LA8) LBL8) (ac_s1 F + 432) a -> ac_s1 F + 432 <= a \/ a < ac_s1 F).
      { intros a HC. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_block,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_fake in HC.
        destruct HC as [[H1 _]|[(iv & Hiv & Hr)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
        - left; exact H1.
        - right. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI. clear - Hr HI FBL ALO S1Rn. lia.
        - right. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _
                               HP9 Hb) as (_ & _ & BB).
          clear - Hr BB ALO S1Rn. lia.
        - right. assert (A47 : a' < 2 ^ 47).
          { destruct Ha' as [Y|[(iv & Hiv & Hr)|(cls & FA & fn & Hb & Hr)]].
            - clear - Y. lia.
            - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI. clear - Hr HI FBL AH. lia.
            - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _
                            HP9 Hb) as (_ & _ & BB).
              cbn in BB. clear - Hr BB AH. lia. }
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - A47 AL ALO S1Rn. Z.div_mod_to_equations. lia. }
      assert (AFTER : forall m10,
                munch [(A + 80, A + 96); (ac_s1 F + 168, ac_s1 F + 176); (ac_s1 F + 424, ac_s1 F + 432)] m9 m10 ->
                wmono psegs m9 m10 -> mem_inv psegs m10 ->
                rw_cells psegs m10 (A + 80) [C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook)] ->
                rw_cells psegs m10 (ac_s1 F + 168) [C8 (wz (Z.land xf 1))] ->
                rw_cells psegs m10 (ac_s1 F + 424) [C8 (wz (Z.of_N 3))] ->
                MemInvAo (librepAH SD SI TR TF HA) hp AI glob_shzA F RNG7 d8 s7 m10 c8 ((p, A, 128) :: LA8) LBL8 errv8
                /\ librepAx SD SI TR TF m10 d6 (pws c8) LA8 LBL8 HA
                /\ aframeA F T XZ hv sn st h2 fsv m10 /\ afkA F m10
                /\ presFA AI F (winVA F) m m10
                /\ rw_cells psegs m10 (A + 16) A_i2wStmt.fresh_zstreamA).
      { intros m10 MU10 WM10 MI10 CH10 C168n C424n.
        (* r2: the frame at m10 first (the two scratch words set, the rest kept) *)
        assert (AF10 : aframeA F T XZ hv sn st h2 fsv m10).
        { eapply (AFrameWA.aframe_setsA F T XK XZ hv sn st h2 fsv _ m9 m10 [(21%nat, Z.land xf 1); (53%nat, 3)]);
            [ exact FSV | exact AF9 | exact MU10 | exact WM10
            | apply List.NoDup_cons; [cbn; lia| apply List.NoDup_cons; [cbn; lia| apply List.NoDup_nil]]
            | apply Forall_cons; [cbn [fst snd]; split; [lia| exact C168n]|];
              apply Forall_cons; [cbn [fst snd]; split; [lia| exact C424n]|]; apply Forall_nil
            | | | reflexivity ].
          - intros i Hi NI. cbn [map fst In] in NI.
            assert (N21 : i <> 21%nat) by (intros E; apply NI; left; symmetry; exact E).
            assert (N53 : i <> 53%nat) by (intros E; apply NI; right; left; symmetry; exact E).
            cbn [disjoint_from]. clear - N21 N53 ATQ ALO S1Rn. repeat split; try exact I; lia.
          - cbn [disjoint_from]. clear - ATQ ALO S1Rn. repeat split; try exact I; lia. }
        assert (LX10 : librepAx SD SI TR TF m10 d6 (pws c8) LA8 LBL8 HA)
          by (eapply (A_wisiteA.libx_munchW SD SI TR TF REPF); [exact LX9| exact MU10| exact WM10| exact OUTH]).
        assert (HP10 : AHEAPa (ac_L F) RNG7 (psa_m s7) (LBa F ((p, A, 128) :: LA8) LBL8) m10).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP9| exact MU10| exact WM10|].
          constructor; [| constructor; [| constructor; [| constructor]]].
          - cbn [fst snd]. right; left.
            exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A 128).
            split; [exact INQ| cbn; lia].
          - cbn [fst snd]. left; left. clear - ALO S1Rn. lia.
          - cbn [fst snd]. left; left. clear - ALO S1Rn. lia. }
        assert (LX10g : librepAx SD SI TR TF m10 d8 (pws c8) ((p, A, 128) :: LA8) LBL8 HA).
        { eapply (LibRepAP.lrx_vmA SD SI TR TF m10 d6 d8); [| exact EH8| exact ET8| exact EB8].
          exact (LibRepAP.lrx_arenaA SD SI TR TF TAR m10 d6 (pws c8) LA8 LBL8 HA (p, A, 128) LX10). }
        assert (MO10 : MemInvAo (librepAH SD SI TR TF HA) hp AI glob_shzA F RNG7 d8 s7 m10 c8
                         ((p, A, 128) :: LA8) LBL8 errv8).
        { eapply (MCC (librepAH SD SI TR TF HA) F RNG7 RNG7 d8 d8 s7 s7 m9 m10 c8 ((p, A, 128) :: LA8)
                    LBL8 [] errv8 (ac_s1 F + 432) (fun a => A + 80 <= a < A + 96)).
          - exact AOKs.
          - exact MO9.
          - clear - S1Rn. lia.
          - clear - ESPn. lia.
          - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le.
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl.
          - (* r2: the frame words lie below sp = s1 + 432; the hooks are X *)
            intros a Ha HC NX. pose proof (FRW a HC) as FA.
            split; [apply MU10; rewrite Mem.wa_unsigned by lia; cbn [outside];
                    split; [exact NX| split; [clear - FA; lia| split; [clear - FA; lia| exact I]]]
                   | apply WM10].
          - intros a Xa. left. exists (p, A, 128). split.
            + unfold lib_arenaA. cbn [length]. replace (S (length LA8) - 3)%nat with (S (length LA8 - 3)) by (clear - HL9; lia).
              cbn [firstn]. left. reflexivity.
            + unfold ab3_addr, ab3_size. cbn [fst snd]. cbv beta in Xa. clear - Xa. lia.
          - exact HP10.
          - reflexivity.
          - eapply ATopKitA.aef_cells_munchNA; [exact AEF9| exact MU10| exact WM10|].
            constructor; [| constructor; [| constructor; [| constructor]]];
              cbn [fst]; clear - BK' ALO AL S1Rn FBL; lia.
          - exact MI10.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap; [exact HP9| exact HP10| exact RT9].
          - (* r2: the stack to sp = s1 + 432, from the frame at m10 *)
            assert (STF : stk psegs m10 (ac_lo F) (ac_sp F)).
            { eapply (AFrameWA.stk_frame_wA F T XZ hv sn st h2 fsv _ m9 m10);
                [exact FSV| exact ESP| clear - S1Rn; lia| exact STA9| exact MU10| exact WM10| | exact AF10].
              cbn [disjoint_from]. clear - BK' ALO AL ATQ S1Rn. repeat split; try exact I; lia. }
            destruct (stk_split psegs m10 (ac_lo F) (ac_s1 F + 432) (ac_sp F) STF ltac:(clear - S1Rn ESPn; lia))
              as [STL10 _].
            exact STL10.
          - exact REL9.
          - exact WF9.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - exact LX10g. }
        assert (PR910 : presFA AI F (winVA F) m9 m10).
        { intros a Ha HC. split; [| apply WM10]. apply MU10. rewrite Mem.wa_unsigned by lia.
          (* r2: the arm's client addresses lie above its frame or below it *)
          assert (FA : a < ac_s1 F \/ ac_sp F <= a).
          { unfold aclientA in HC.
            destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
            - right; exact (proj1 H1).
            - left. pose proof (OB bq ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & O3). clear - Hr O3 ALO S1Rn. lia.
            - left. pose proof (FKA _ Hb) as FK.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
              clear - Hr FK AH AL ALO S1Rn. lia.
            - left. destruct Hi as (iv & Hiv & Hr).
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI. clear - Hr HI FBL ALO S1Rn. lia.
            - left. assert (A47 : 0 <= a' < 2 ^ 47).
              { destruct Ha' as [Y|(bq & Hb & Hr)]; [unfold ARM_STACK_A in *; clear - Y ALO AL ALS; lia|].
                pose proof (FKA _ Hb) as FK.
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
                clear - Hr FK AH. lia. }
              assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
              { clear - A47. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                Z.div_mod_to_equations. lia. }
              unfold SHB in SB. clear - SB AL ALO S1Rn. lia. }
          cbn [outside]. split; [| split; [clear - FA ESPn; lia| split; [clear - FA ESPn; lia| exact I]]].
          intros Xa. unfold aclientA in HC.
          destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
          - unfold ARM_STACK_A in *. clear - Xa H1 ATQ ALO AL ALS. lia.
          - pose proof (OB bq ltac:(apply in_or_app; left; exact Hb)) as (O1 & _ & _). clear - Xa Hr O1. lia.
          - assert (INb : In bq (LBa F ((p, A, 128) :: LA8) LBL8)) by (apply in_or_app; right; exact Hb).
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
            cbn [disjoint_from]. clear - ATQ ALO S1Rn. repeat split; try exact I; lia.
          - change (Z.of_nat (cells_size [CB 64 (Z8 64)])) with 64. replace (A + 16 + 64) with (A + 80) by lia.
            apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m10 (A + 80)
                            [C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook)]
                            [C8 (wz 0); CB 24 (Z8 24)])).
            split; [exact CH10|].
            change (Z.of_nat (cells_size [C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook)])) with 16.
            replace (A + 80 + 16) with (A + 96) by lia.
            eapply rw_cells_transport; [exact B96c| exact MU10| exact WM10|].
            change (Z.of_nat (cells_size [C8 (wz 0); CB 24 (Z8 24)])) with 32.
            cbn [disjoint_from]. clear - ATQ ALO S1Rn. repeat split; try exact I; lia. }
        split; [exact MO10|]. split; [exact LX10|]. split; [exact AF10|].
        split; [exact (ASpKitS.afk_keepVA AI F m9 m10 AOK PR910 AK9)|].
        split; [eapply (ASpPres.presFA_trans AI F); [exact PR9| exact PR910]| exact FRESH10]. }
      (* ---- the model's side of the tail ---- *)
      pose proof (mf_pcfe _ _ _ MF6) as PC6.
      assert (MF08 : mf 0 d d8).
      { replace 0 with (0 + 0) by reflexivity.
        eapply mf_trans; [exact MF6| apply ATopKitA.mf_zgrantA; exact PC6| lia| lia]. }
      assert (DI8 : dinv d8) by (apply A_sitesA.zgrantA_dinv; [exact DI6| lia| exact LIVE]).
      pose proof (dkeepA_trans _ _ _ KD5 K56) as KD6.
      assert (PLP8 : 0 < zlength (d_prog d8)).
      { change (d_prog d8) with (d_prog d6). rewrite (proj1 KD6). exact PLP. }
      assert (XR8 : 0 <= xf < 256) by exact BR6.
      (* ==== a3A_z: the stream's two hooks, then deflateInit_ | deflateInit2_ and the rest: A3_tlA.new3_tailA ==== *)
      rewrite ELV, EML, EST, EWB.
      apply im_prefix.
      eapply (A_A03_rows.a3A_z FR fc (ac_s1 F) (V_A F) _ RNG7 m9 A xf (wz 0) (wz 0) (wz (ax_168 XK)) (wz (ax_424 XK))
                (wz (ax_176 XK)) (wz mlv) (wz stv) (wz wbv) (wz (Z.of_N 3)));
        [ exact AMR | unfold amem_rng, SHB, HIGHMEM_LO; clear - S1Rn AL ALO; lia
        | clear - S1Rn FBL ALO; lia | exact XR8 | clear - ATQ ALO S1Rn; lia | exact MI9
        | rewrite ESH88; exact (SHQ 9 (or_intror eq_refl))
        | exact B80c | exact C168_9 | exact C184_9 | exact C248_9 | exact C424_9 | exact FAR9
        | rewrite ESH88; eapply rng_sub; [exact RQS| lia| lia]
        | eapply rng_sub; [exact RQ| lia| lia]
        | exact (RSo7 168 ltac:(lia) ltac:(lia)) | exact (RSo7 184 ltac:(lia) ltac:(lia))
        | exact (RSo7 248 ltac:(lia) ltac:(lia)) | exact (RSo7 424 ltac:(lia) ltac:(lia))
        | exact RIMG7 | | ].
      + (* the chosen parameters: deflateInit2_ *)
        intros FL0 m10 MU10 WM10 MI10 CH10 C168n C424n.
        destruct (AFTER m10 MU10 WM10 MI10 CH10 C168n C424n) as (MO10 & LX10 & AF10 & AK10 & PR10 & FRESH10).
        assert (EKF : kf = false) by (destruct kf; [cbn in FVAL; rewrite FL0 in FVAL; discriminate FVAL| reflexivity]).
        apply evt_done. try rewrite FL0. rewrite EKF. cbv beta iota.
        eapply (A3_tlA.new3_tailA RESV AI glob_shzA ZKD ZKI HPUT NSITE_P NMSG_H TFP TAR PI SDF SIF TRF GS_ACI ACI_DSLC
                  ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG HCI DW2 VERS MSTR
                  NSITE_Qd _ F RNG RNG7 d d6 d8 s7 m m10 c8 p A LA8 LBL8 errv8 HA 0 false lvv mlv stv wbv
                  T XZ hv sn st h2 fsv s0);
          [ exact AOK | exact ESP | exact FP | exact FPK7 | exact MO10 | exact LX10
          | reflexivity | reflexivity | reflexivity
          | exact DI8 | exact PLP8 | exact MF08 | lia | exact ROOM
          | unfold ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS; lia
          | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR10| exact WVA]
          | exact LVR | exact MLR | exact STR | exact WBR
          | exact FRESH10 | exact FSV | exact AF10 | exact AK10 | reflexivity | exact FL0 | reflexivity
          | exact FRM | exact ARS
          | intros RNGe de se me FRe fce y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y28 y29 y30 y31 ER;
            cbv beta; right; left;
            eapply (A_tr_closeA.arm_selfQ8_introA LIB hp AI glob_shzA F RNG RNGe 3%N A14_accA.A_ACC0 0 d de se T XZ hv sn
                      st h2 fsv m me); exact ER
          | intros RNGe de se me FRe fce y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y24 y28 y29 y30 y31
                   ER;
            cbv beta; right; right;
            change (ret_pc (wz A_A03_rows.A3_RET_MSG)) with (ret_pc (wz A14_accA.A_ACC1_14)); rewrite ret_pc_acc1A;
            eapply (A_tr_closeA.arm_selfQ3_introA LIB hp AI glob_shzA F RNG RNGe 3%N A14_accA.A_ACC1_14 1 d de se T XZ hv
                      sn st h2 fsv m me); exact ER ].
      + (* plain: deflateInit_, walked to deflateInit2_'s entry at (15, 8, 0) *)
        intros FL1 m10 MU10 WM10 MI10 CH10 C168n C424n.
        destruct (AFTER m10 MU10 WM10 MI10 CH10 C168n C424n) as (MO10 & LX10 & AF10 & AK10 & PR10 & FRESH10).
        assert (EKF : kf = true) by (destruct kf; [reflexivity| cbn in FVAL; rewrite FL1 in FVAL; discriminate FVAL]).
        apply evt_done. try rewrite FL1. rewrite EKF. cbv beta iota.
        eapply (A3_tlA.new3_tailA RESV AI glob_shzA ZKD ZKI HPUT NSITE_P NMSG_H TFP TAR PI SDF SIF TRF GS_ACI ACI_DSLC
                  ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG HCI DW2 VERS MSTR
                  NSITE_Qd _ F RNG RNG7 d d6 d8 s7 m m10 c8 p A LA8 LBL8 errv8 HA 0 true lvv mlv stv wbv
                  T XZ hv sn st h2 fsv s0);
          [ exact AOK | exact ESP | exact FP | exact FPK7 | exact MO10 | exact LX10
          | reflexivity | reflexivity | reflexivity
          | exact DI8 | exact PLP8 | exact MF08 | lia | exact ROOM
          | unfold ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS; lia
          | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR10| exact WVA]
          | exact LVR | exact MLR | exact STR | exact WBR
          | exact FRESH10 | exact FSV | exact AF10 | exact AK10 | reflexivity | exact FL1 | reflexivity
          | exact FRM | exact ARS
          | intros RNGe de se me FRe fce y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y28 y29 y30 y31 ER;
            cbv beta; right; left;
            eapply (A_tr_closeA.arm_selfQ8_introA LIB hp AI glob_shzA F RNG RNGe 3%N A14_accA.A_ACC0 0 d de se T XZ hv sn
                      st h2 fsv m me); exact ER
          | intros RNGe de se me FRe fce y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y24 y28 y29 y30 y31
                   ER;
            cbv beta; right; right;
            change (ret_pc (wz A_A03_rows.A3_RET_MSG)) with (ret_pc (wz A14_accA.A_ACC1_14)); rewrite ret_pc_acc1A;
            eapply (A_tr_closeA.arm_selfQ3_introA LIB hp AI glob_shzA F RNG RNGe 3%N A14_accA.A_ACC1_14 1 d de se T XZ hv
                      sn st h2 fsv m me); exact ER ].
  Qed.

  (** THE STATEMENT:       's arm_stmtAxTS at k = 3 *)
  Theorem defnew_A :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf
      LIB hp AI glob_shzA exit_kitA 3%N.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM XKm SMF2 TRm S0B.
    (* ==== the split: the walk to one of its three ends, then the closes ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (fun p s' RNG' ms' =>
                 arm3_t2QA F RNG d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 p s' RNG' ms'
                 \/ A_tr_closeA.arm_selfQ8A LIB hp AI glob_shzA F RNG 3%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                      A14_accA.A_ACC0 0 p s' RNG' ms'
                 \/ A_tr_closeA.arm_selfQ3A LIB hp AI glob_shzA F RNG 3%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                      A14_accA.A_ACC1_14 1 p s' RNG' ms')).
    2: { intros a d' s' RNG' ms' HQ. cbv beta in HQ.
         pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RVc & _).
         destruct (A38_kitA.layout38A F AOK ESP) as (S1Rc & _ & VLOc). unfold VSIZE in VLOc.
         pose proof (@ATOP_lo rc) as ALc.
         destruct HQ as [HQ|[HQ|HQ]].
         - (* r2: the rc 2 entry (the SKIP code, walked by my a3A_t2) *)
           exact (arm3_t2Q_closeA F RNG d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP BOK BLE BSK
                    a d' s' RNG' ms' HQ).
         - (* rc 0: the shared accounting piece at + 0x2adc (A14_accA.accA_rc0), then the rc 0 counter; r2: s8 free *)
           unfold A_tr_closeA.arm_selfQ8A in HQ. cbn [fst snd] in HQ.
           destruct HQ as (Xe & hve & h2e & me & ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7'
                           & s2' & s3' & s5' & s8' & t3' & t4' & t5' & t6' & FRe & fce & -> & -> & E).
           destruct E as (FPK & RV6 & RS1 & MIe & AFe & AKe & PRe & DIe & AFRe & FCe).
           destruct MIe as [ce MCe].
           destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG' d' s' me ce) MCe) as (LAe & LBLe & errve & MOe).
           pose proof (ASpKit.minv_wfcA LIB hp AI glob_shzA F RNG' d' s' me ce LAe LBLe errve AOK MOe) as WFC.
           pose proof MOe as (Ve & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIm & _).
           unfold accountD. apply A_tr_closeA.implMDA_modifyA.
           unfold A_tr_closeA.arm_regs8A.
           eapply (A14_accA.accA_rc0 FRe fce (ac_s1 F) (V_A F) _ RNG' me ce (Z.of_N 3)
                     (A_tr_tailA.acct_digestA (mv_digest ce) (Z.of_N 3) 0));
             [ lia | exact (A_tr_closeA.acct_digest_rc0A (mv_digest ce) (Z.of_N 3)) | exact WFC | exact Ve | exact MIm
             | exact RVc | exact RV6 | ].
           intros m' y10 y11 V' MI' MU' WM'.
           eapply (A_tr_closeA.arm_cnt0_evtA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                     F RNG RNG' 3%N d d' s' ce T Xe hve sn st h2e fsv m me m');
             [ exact AOK | exact ESP | exact FPK | exact RV6 | exact RS1 | exact MCe | exact AFe | exact AKe
             | exact PRe | exact DIe | exact AFRe | reflexivity | exact BOK | exact BLE | exact BSK | exact FCe
             | exact MU' | exact WM' | exact MI' | exact V' ].
         - (* rc 1: the shared accounting piece at + 0x38cc (A14_accA.accA_rc1), then the rc 1 counter; r2: s3 = the
              op index (A_tr_closeA e4's arm_selfQ3A) *)
           unfold A_tr_closeA.arm_selfQ3A in HQ. cbn [fst snd] in HQ.
           destruct HQ as (Xe & hve & h2e & me & ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7'
                           & s2' & s4' & s5' & s8' & t3' & t4' & t5' & t6' & FRe & fce & -> & -> & E).
           destruct E as (FPK & RV6 & RS1 & MIe & AFe & AKe & PRe & DIe & AFRe & FCe).
           destruct MIe as [ce MCe].
           destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG' d' s' me ce) MCe) as (LAe & LBLe & errve & MOe).
           pose proof (ASpKit.minv_wfcA LIB hp AI glob_shzA F RNG' d' s' me ce LAe LBLe errve AOK MOe) as WFC.
           pose proof MOe as (Ve & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIm & _).
           destruct (A_tr_closeA.aframe_tail_slotsA _ _ _ _ _ _ _ _ _ AFe) as (_ & _ & _ & SL528).
           unfold accountD. apply A_tr_closeA.implMDA_modifyA.
           unfold A_tr_closeA.arm_regs8A.
           rewrite <- ret_pc_acc1A.
           eapply (A14_accA.accA_rc1 FRe fce (ac_s1 F) (V_A F) _ RNG' me ce (Z.of_N 3)
                     (A_tr_tailA.acct_digestA (mv_digest ce) (Z.of_N 3) 1));
             [ lia | exact (A_tr_closeA.acct_digest_rc1A (mv_digest ce) (Z.of_N 3)) | exact WFC | exact Ve | exact MIm
             | exact RVc | exact RV6
             | clear - S1Rc ALc; unfold ARM_STACK_A in *; lia | clear - S1Rc; lia
             | left; unfold VSIZE; clear - VLOc S1Rc; unfold ARM_STACK_A in *; lia
             | exact SL528
             | eapply rng_sub; [exact RS1| lia| unfold A_TRF_SIZE; lia]
             | ].
           intros m' y10 V' MI' MU' WM'.
           eapply (A_tr_closeA.arm_cnt1_evtA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                     F RNG RNG' 3%N d d' s' ce T Xe hve sn st h2e fsv m me m');
             [ exact AOK | exact ESP | exact FPK | exact RV6 | exact RS1 | exact MCe | exact AFe | exact AKe
             | exact PRe | exact DIe | exact AFRe | reflexivity | exact BOK | exact BLE | exact BSK | exact FCe
             | exact MU' | exact WM' | exact MI' | exact V' ]. }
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
    pose proof S1R as S1Rn. unfold ARM_STACK_A in S1Rn.
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof (vw_cur _ WF) as (_ & PCFE0 & _).
    assert (MF00 : mf 0 d d) by (apply mf_refl; [lia| exact PCFE0]).
    pose proof (ASpPres.presFA_refl AI F (winVA F) m) as PR00.
    assert (S16c : ac_s1 F mod 16 = 0) by (clear - A32 ESPn; Z.div_mod_to_equations; lia).
    assert (DV16 : forall A0 n0, V_A F + 648 <= A0 -> disjoint_from [(V_A F + 16, V_A F + 24)] A0 n0)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [right; lia| exact I]).
    destruct (aframe_hiA F T X hv sn st h2 fsv m FSV AF) as (FHI0 & FHIsz).
    (* ---- the model: the five choices and the flag ---- *)
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 3%N d) with (zstepD 3%N d).
    rewrite Z3. unfold ZArmsGen.op_def_new.
    apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_choice 12) (A_hsiteA.choiceDA 12));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (EC1 : A_hsiteA.choiceDA 12 d = ((Z.to_N (fst (A_hsiteS.u8DA d)) mod 12)%N, snd (A_hsiteS.u8DA d)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d); reflexivity).
    rewrite EC1. cbn [fst snd].
    set (d1 := snd (A_hsiteS.u8DA d)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_choice 11) (A_hsiteA.choiceDA 11));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (EC2 : A_hsiteA.choiceDA 11 d1 = ((Z.to_N (fst (A_hsiteS.u8DA d1)) mod 11)%N, snd (A_hsiteS.u8DA d1)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d1); reflexivity).
    rewrite EC2. cbn [fst snd].
    set (d2 := snd (A_hsiteS.u8DA d1)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_choice 6) (A_hsiteA.choiceDA 6));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (EC3 : A_hsiteA.choiceDA 6 d2 = ((Z.to_N (fst (A_hsiteS.u8DA d2)) mod 6)%N, snd (A_hsiteS.u8DA d2)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d2); reflexivity).
    rewrite EC3. cbn [fst snd].
    set (d3 := snd (A_hsiteS.u8DA d2)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_choice 8) (A_hsiteA.choiceDA 8));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (EC4 : A_hsiteA.choiceDA 8 d3 = ((Z.to_N (fst (A_hsiteS.u8DA d3)) mod 8)%N, snd (A_hsiteS.u8DA d3)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d3); reflexivity).
    rewrite EC4. cbn [fst snd].
    set (d4 := snd (A_hsiteS.u8DA d3)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_choice 3) (A_hsiteA.choiceDA 3));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (EC5 : A_hsiteA.choiceDA 3 d4 = ((Z.to_N (fst (A_hsiteS.u8DA d4)) mod 3)%N, snd (A_hsiteS.u8DA d4)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d4); reflexivity).
    rewrite EC5. cbn [fst snd].
    set (d5 := snd (A_hsiteS.u8DA d4)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    set (kf := fst (flagD d5)) in *.
    set (d6 := snd (flagD d5)) in *.
    set (P := to_bytes (d_prog d)).
    (* ==== read 1 (a3A_r1: the level), at d / c / m ==== *)
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d s m c LA LBL errv AOKs FP MO0 PLP)
      as (V0 & PB0 & MI0 & PRE0 & PL0 & SZP0 & RV0 & RP0 & FV0 & FP0 & FPS0 & _).
    apply im_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 3%N) with A_A03_rows.A3_ENTRY.
    eapply (A_A03_reads.a3A_r1 FR fc (ac_s1 F) (V_A F) _ RNG m c P);
      [ exact V0 | exact PB0 | exact MI0 | exact PRE0 | exact PL0 | exact SZP0 | exact RV0 | exact RP0 | exact FV0
      | exact FP0 | exact FPS0 | ].
    intros m1a yb1 yc1 V1 _ MI1 _ MU01 WM01.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 d d1 s m m1a c LA LBL errv
                T X hv sn st h2 fsv AOK ESP MO0 eq_refl DI MF00 ltac:(lia) FSV AF AK PR00 V1 MI1 MU01 WM01)
      as (UB1 & MC1a & AF1a & AK1a & PR1a & DI1 & MF1 & KD1).
    set (c1 := set_pc c (u8_pc c)) in *.
    pose proof (proj1 KD1) as EP1.
    assert (PLP1 : 0 < zlength (d_prog d1)) by (rewrite EP1; exact PLP).
    (* ==== r2: a3A_s176, the level parked in the frame's scratch word 176 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d1 s m1a c1) MC1a) as (LA1a & LBL1a & errv1a & MO1a).
    eapply (A_A03_rows.a3A_s176 FR fc (ac_s1 F) (V_A F) _ RNG m1a c1 (wz (ax_176 X)));
      [ exact V1 | exact MI1 | exact RV | exact FV | clear - S1R AL; unfold ARM_STACK_A in *; lia
      | clear - S1R; lia | left; unfold VSIZE; clear - VLO S1R; unfold ARM_STACK_A in *; lia
      | exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m1a 22 ltac:(lia) AF1a)
      | exact (RSo 176 ltac:(lia) ltac:(lia)) | ].
    intros m1 V1b MI1b MU1b WM1b C176b.
    pose proof (AFrameWA.aframe_set176A F T X hv sn st h2 fsv m1a m1 (u8_val c P mod 12 - 2) AF1a MU1b WM1b C176b) as AF1.
    set (X1 := AFrameWA.ascr_set176 X (u8_val c P mod 12 - 2)) in *.
    destruct (fstore3A AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG d1 s m1a m1 c1 LA1a LBL1a errv1a T X X1 hv sn st h2 fsv
                [(ac_s1 F + 176, ac_s1 F + 184)] AOK ESP MO1a FSV AF1a AK1a MU1b WM1b MI1b
                ltac:(constructor; [cbn [fst snd]; lia| constructor]) AF1) as (MC1 & PR1b & AK1).
    assert (PR1 : presFA AI F (winVA F) m m1) by exact (ASpPres.presFA_trans AI F _ _ _ _ PR1a PR1b).
    (* ==== read 2 (a3A_r2: the memory level), at d1 / c1 / m1 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d1 s m1 c1) MC1) as (LA1 & LBL1 & errv1 & MO1).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d1 s m1 c1 LA1 LBL1 errv1 AOKs FP MO1 PLP1)
      as (V1' & PB1 & MI1' & PRE1 & PL1 & SZP1 & RV1 & RP1 & FV1 & FP1 & FPS1 & _).
    rewrite EP1 in PB1, PRE1.
    change (wz (mv_frame_end c)) with (wz (mv_frame_end c1)).
    eapply (A_A03_reads.a3A_r2 FR fc (ac_s1 F) (V_A F) _ RNG m1 c1 P);
      [ exact V1' | exact PB1 | exact MI1' | exact PRE1 | exact PL1 | exact SZP1 | exact RV1 | exact RP1 | exact FV1
      | exact FP1 | exact FPS1 | ].
    intros m2 ya2 yb2 yc2 V2 _ MI2 _ MU12 WM12.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 d1 d2 s m1 m2 c1 LA1 LBL1 errv1
                T X1 hv sn st h2 fsv AOK ESP MO1 eq_refl DI1 MF1 ltac:(lia) FSV AF1 AK1 PR1 V2 MI2 MU12 WM12)
      as (UB2 & MC2 & AF2 & AK2 & PR2 & DI2 & MF2 & K12).
    set (c2 := set_pc c1 (u8_pc c1)) in *.
    assert (KD2 : A_hsiteA.dkeepA d d2) by exact (dkeepA_trans _ _ _ KD1 K12).
    pose proof (proj1 KD2) as EP2.
    assert (PLP2 : 0 < zlength (d_prog d2)) by (rewrite EP2; exact PLP).
    (* ==== read 3 (a3A_r3: the strategy), at d2 / c2 / m2 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d2 s m2 c2) MC2) as (LA2 & LBL2 & errv2 & MO2).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d2 s m2 c2 LA2 LBL2 errv2 AOKs FP MO2 PLP2)
      as (V2' & PB2 & MI2' & PRE2 & PL2 & SZP2 & RV2 & RP2 & FV2 & FP2 & FPS2 & _).
    rewrite EP2 in PB2, PRE2.
    change (wz (mv_frame_end c1)) with (wz (mv_frame_end c2)).
    eapply (A_A03_reads.a3A_r3 FR fc (ac_s1 F) (V_A F) _ RNG m2 c2 P);
      [ exact V2' | exact PB2 | exact MI2' | exact PRE2 | exact PL2 | exact SZP2 | exact RV2 | exact RP2 | exact FV2
      | exact FP2 | exact FPS2 | ].
    intros m3 ya3 yb3 yc3 V3 _ MI3 _ MU23 WM23.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 d2 d3 s m2 m3 c2 LA2 LBL2 errv2
                T X1 hv sn st h2 fsv AOK ESP MO2 eq_refl DI2 MF2 ltac:(lia) FSV AF2 AK2 PR2 V3 MI3 MU23 WM23)
      as (UB3 & MC3 & AF3 & AK3 & PR3 & DI3 & MF3 & K23).
    set (c3 := set_pc c2 (u8_pc c2)) in *.
    assert (KD3 : A_hsiteA.dkeepA d d3) by exact (dkeepA_trans _ _ _ KD2 K23).
    pose proof (proj1 KD3) as EP3.
    assert (PLP3 : 0 < zlength (d_prog d3)) by (rewrite EP3; exact PLP).
    (* ==== read 4 (a3A_r4: the window bits' low part), at d3 / c3 / m3 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d3 s m3 c3) MC3) as (LA3 & LBL3 & errv3 & MO3).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d3 s m3 c3 LA3 LBL3 errv3 AOKs FP MO3 PLP3)
      as (V3' & PB3 & MI3' & PRE3 & PL3 & SZP3 & RV3 & RP3 & FV3 & FP3 & FPS3 & _).
    rewrite EP3 in PB3, PRE3.
    change (wz (mv_frame_end c2)) with (wz (mv_frame_end c3)).
    eapply (A_A03_reads.a3A_r4 FR fc (ac_s1 F) (V_A F) _ RNG m3 c3 P);
      [ exact V3' | exact PB3 | exact MI3' | exact PRE3 | exact PL3 | exact SZP3 | exact RV3 | exact RP3 | exact FV3
      | exact FP3 | exact FPS3 | ].
    intros m4 ya4 yb4 yc4 V4 _ MI4 _ MU34 WM34.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 d3 d4 s m3 m4 c3 LA3 LBL3 errv3
                T X1 hv sn st h2 fsv AOK ESP MO3 eq_refl DI3 MF3 ltac:(lia) FSV AF3 AK3 PR3 V4 MI4 MU34 WM34)
      as (UB4 & MC4 & AF4 & AK4 & PR4 & DI4 & MF4 & K34).
    set (c4 := set_pc c3 (u8_pc c3)) in *.
    assert (KD4 : A_hsiteA.dkeepA d d4) by exact (dkeepA_trans _ _ _ KD3 K34).
    pose proof (proj1 KD4) as EP4.
    assert (PLP4 : 0 < zlength (d_prog d4)) by (rewrite EP4; exact PLP).
    (* ==== read 5 (a3A_r5w: the wrap), at d4 / c4 / m4 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d4 s m4 c4) MC4) as (LA4 & LBL4 & errv4 & MO4).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d4 s m4 c4 LA4 LBL4 errv4 AOKs FP MO4 PLP4)
      as (V4' & PB4 & MI4' & PRE4 & PL4 & SZP4 & RV4 & RP4 & FV4 & FP4 & FPS4 & _).
    rewrite EP4 in PB4, PRE4.
    change (wz (mv_frame_end c3)) with (wz (mv_frame_end c4)).
    assert (WLR : 0 <= Z.land (u8_val c3 P) 7 < 8)
      by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
    destruct (A38_kitA.aframe_slots38A F T X1 hv sn st h2 fsv m4 AF4) as (C456_4 & _).
    eapply (a3A_r5w FR fc (ac_s1 F) (V_A F) _ RNG m4 (Z.land (u8_val c3 P) 7) c4 P);
      [ exact V4' | exact PB4 | exact MI4' | exact PRE4 | exact PL4 | exact SZP4 | exact RV4 | exact RP4 | exact FV4
      | exact FP4 | exact FPS4 | clear - S1R AL; unfold ARM_STACK_A in *; lia | clear - S1R; lia
      | left; unfold VSIZE; clear - VLO S1R; unfold ARM_STACK_A in *; lia
      | exact C456_4 | exact (RSo 456 ltac:(lia) ltac:(lia)) | exact WLR | ].
    intros m5 ya5 yb5 yc5 V5 MI5 MU45 WM45.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 d4 d5 s m4 m5 c4 LA4 LBL4 errv4
                T X1 hv sn st h2 fsv AOK ESP MO4 eq_refl DI4 MF4 ltac:(lia) FSV AF4 AK4 PR4 V5 MI5 MU45 WM45)
      as (UB5 & MC5 & AF5 & AK5 & PR5 & DI5 & MF5 & K45).
    set (c5 := set_pc c4 (u8_pc c4)) in *.
    assert (KD5 : A_hsiteA.dkeepA d d5) by exact (dkeepA_trans _ _ _ KD4 K45).
    pose proof (proj1 KD5) as EP5.
    assert (PLP5 : 0 < zlength (d_prog d5)) by (rewrite EP5; exact PLP).
    (* ---- the model's values as the machine computes them ---- *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range c P) as BR1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range c1 P) as BR2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range c2 P) as BR3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range c3 P) as BR4.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range c4 P) as BR5.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range c5 P) as BR6.
    fold P in UB1. rewrite EP1 in UB2. fold P in UB2. rewrite EP2 in UB3. fold P in UB3.
    rewrite EP3 in UB4. fold P in UB4. rewrite EP4 in UB5. fold P in UB5.
    set (lvv := u8_val c P mod 12 - 2) in *.
    set (mlv := u8_val c1 P mod 11) in *.
    set (stv := u8_val c2 P mod 6) in *.
    set (wbv := wb3 (Z.land (u8_val c3 P) 7) (u8_val c4 P mod 3)) in *.
    assert (ELV : -2 + Z.of_N (Z.to_N (fst (A_hsiteS.u8DA d)) mod 12) = lvv).
    { subst lvv. rewrite UB1. rewrite ATopKitA.choice_zA by lia. change (Z.of_N 12) with 12. lia. }
    assert (EML : Z.of_N (Z.to_N (fst (A_hsiteS.u8DA d1)) mod 11) = mlv).
    { subst mlv. rewrite UB2. rewrite ATopKitA.choice_zA by lia. reflexivity. }
    assert (EST : Z.of_N (Z.to_N (fst (A_hsiteS.u8DA d2)) mod 6) = stv).
    { subst stv. rewrite UB3. rewrite ATopKitA.choice_zA by lia. reflexivity. }
    assert (EWB : ZArmsGen.wb_of (8 + Z.of_N (Z.to_N (fst (A_hsiteS.u8DA d3)) mod 8)) (Z.to_N (fst (A_hsiteS.u8DA d4)) mod 3)
                  = wbv).
    { subst wbv. rewrite UB4, UB5. apply wb_of_wb3; assumption. }
    assert (LVR : -2 <= lvv <= 9)
      by (subst lvv; pose proof (Z.mod_pos_bound (u8_val c P) 12 ltac:(lia)) as Xm; clear - Xm; lia).
    assert (MLR : 0 <= mlv <= 10)
      by (subst mlv; pose proof (Z.mod_pos_bound (u8_val c1 P) 11 ltac:(lia)) as Xm; clear - Xm; lia).
    assert (STR : 0 <= stv <= 5)
      by (subst stv; pose proof (Z.mod_pos_bound (u8_val c2 P) 6 ltac:(lia)) as Xm; clear - Xm; lia).
    assert (WBR : -15 <= wbv <= 31).
    { subst wbv. unfold wb3. clear - WLR.
      destruct (u8_val c4 P mod 3 =? 1); [lia|]. destruct (u8_val c4 P mod 3 =? 2); lia. }
    (* ==== r2: a3A_s248, a0 = the program's position, the strategy parked in the frame's scratch word 248 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d5 s m5 c5) MC5) as (LA5 & LBL5 & errv5 & MO5).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d5 s m5 c5 LA5 LBL5 errv5 AOKs FP MO5 PLP5)
      as (V5' & _ & MI5' & _ & _ & _ & RV5 & _ & FV5 & _).
    eapply (A_A03_rows.a3A_s248 FR fc (ac_s1 F) (V_A F) _ RNG m5 c5 (wz (ax_248 X1)));
      [ exact V5' | exact MI5' | exact RV5 | exact FV5 | clear - S1R AL; unfold ARM_STACK_A in *; lia | clear - S1R; lia
      | left; unfold VSIZE; clear - VLO S1R; unfold ARM_STACK_A in *; lia
      | exact (AFrameWA.aframe_wordA F T X1 hv sn st h2 fsv m5 31 ltac:(lia) AF5)
      | exact (RSo 248 ltac:(lia) ltac:(lia)) | ].
    intros m6 V6 MI6 MU56 WM56 C248'.
    pose proof (AFrameWA.aframe_set248A F T X1 hv sn st h2 fsv m5 m6 stv AF5 MU56 WM56 C248') as AF6.
    set (XK := AFrameWA.ascr_set248 X1 stv) in *.
    destruct (fstore3A AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG d5 s m5 m6 c5 LA5 LBL5 errv5 T X1 XK hv sn st h2 fsv
                [(ac_s1 F + 248, ac_s1 F + 256)] AOK ESP MO5 FSV AF5 AK5 MU56 WM56 MI6
                ltac:(constructor; [cbn [fst snd]; lia| constructor]) AF6) as (MC6 & P56 & AK6).
    assert (PR6 : presFA AI F (winVA F) m m6) by exact (ASpPres.presFA_trans AI F _ _ _ _ PR5 P56).
    change (wz (mv_frame_end c4)) with (wz (mv_frame_end c5)).
    (* ==== the inlined dsl_flag: a3A_r6 (the refill byte), then a3A_c's two reservoir stores ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d5 s m6 c5) MC6) as (LA6 & LBL6 & errv6 & MO6).
    pose proof MO6 as (_ & REL6 & WF6 & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d5 s m6 c5 LA6 LBL6 errv6 AOKs FP MO6 PLP5)
      as (V6' & PB6 & MI6' & PRE6 & PL6 & SZP6 & RV6 & RP6 & FV6 & FP6 & FPS6 & _).
    rewrite EP5 in PB6, PRE6.
    destruct (A38_kitA.aframe_slots38A F T XK hv sn st h2 fsv m6 AF6) as (C456_6 & _).
    eapply (A_A03_reads.a3A_r6 FR fc (ac_s1 F) (V_A F) _ RNG m6 c5 P);
      [ exact V6' | exact PB6 | exact MI6' | exact PRE6 | exact PL6 | exact SZP6 | exact RV6 | exact RP6 | exact FV6
      | exact FP6 | exact FPS6 | clear - S1R AL; unfold ARM_STACK_A in *; lia | clear - S1R; lia
      | left; unfold VSIZE; clear - VLO S1R; unfold ARM_STACK_A in *; lia
      | exact C456_6 | exact (RSo 456 ltac:(lia) ltac:(lia)) | ].
    intros m7 ya6 yb6 yc6 V7 _ MI7 _ MU67 WM67.
    set (xf := u8_val c5 P) in *.
    set (c6 := set_bits (set_pc c5 (u8_pc c5)) (Z.shiftr xf 1) 7).
    (* the reservoir is empty at the arm's entry, and the five reads do not touch it *)
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & _ & _ & _ & ENB).
    assert (NB5 : mv_nbits c5 = 0) by (change (mv_nbits c5) with (mv_nbits c); rewrite ENB; exact NB0).
    assert (EC6 : flag_vmc c5 (to_bytes (d_prog d5)) = c6)
      by (rewrite EP5; exact (A38_kitA.flag_vmc_nb0 c5 P NB5)).
    pose proof REL6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                        & ELIVE5 & _).
    pose proof (vw_live _ WF6) as RL5.
    (* the two frame words the cap and the link read, at the memory before the flag's stores *)
    destruct (aframe_slots3A F T XK hv sn st h2 fsv m6 AF6) as (_ & C264_6 & _).
    assert (C264_7 : rw_cells psegs m7 (ac_s1 F + 264) [C8 (wz A_A03_rows.A3_CAPC)]).
    { eapply rw_cells_transport; [exact C264_6| exact MU67| exact WM67|]. apply DV16. clear - VLO S1Rn. lia. }
    (* the flag's close, for any memory a3A_c leaves *)
    assert (FLG : forall m8, VAT psegs m8 (V_A F) c6 -> mem_inv psegs m8 ->
              munch [(V_A F + 576, V_A F + 584)] m7 m8 -> wmono psegs m7 m8 ->
              Z.b2z kf = Z.land xf 1
              /\ MemInvAc LIB hp AI glob_shzA F RNG d6 s m8 c6
              /\ aframeA F T XK hv sn st h2 fsv m8 /\ afkA F m8 /\ presFA AI F (winVA F) m m8
              /\ dinv d6 /\ mf 0 d d6 /\ A_hsiteA.dkeepA d5 d6).
    { intros m8 V8 MI8 MU78 WM78.
      assert (MU68 : munch [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)] m6 m8).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU67]| eapply munch_weaken; [| exact MU78]];
          unfold sub_fp; cbn [outside]; intros x0 Hx0; tauto. }
      assert (WM68 : wmono psegs m6 m8) by (eapply wmono_trans; [exact WM67| exact WM78]).
      assert (FW : Forall (fun iv : Z * Z => V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)
                          [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)])
        by (repeat (apply Forall_cons; [cbn [fst snd]; unfold A_V_SIZE; lia|]); apply Forall_nil).
      rewrite <- EC6 in V8.
      destruct (A38_kitA.flag_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 d5 s m6 m8 c5 LA6 LBL6 errv6
                  T XK hv sn st h2 fsv _ AOK ESP MO6 DI5 MF5 ltac:(lia) FSV AF6 AK6 PR6 FW V8 MI8 MU68 WM68)
        as (FVAL & MC8 & AF8 & AK8 & PR8 & DI6 & MF6 & K56).
      rewrite EC6 in MC8. rewrite EP5 in FVAL. fold P in FVAL. rewrite (flag_val_nb0A c5 P NB5) in FVAL.
      exact (conj FVAL (conj MC8 (conj AF8 (conj AK8 (conj PR8 (conj DI6 (conj MF6 K56))))))). }
    (* ==== a3A_c: the reservoir stores, then the live cap ==== *)
    eapply (A_A03_rows.a3A_c FR fc (ac_s1 F) (V_A F) _ RNG m7 xf (set_pc c5 (u8_pc c5)));
      [ exact V7 | exact MI7 | exact RV6 | exact FV6 | exact BR6
      | change (mv_live (set_pc c5 (u8_pc c5))) with (mv_live c5); rewrite ELIVE5; clear - RL5; lia
      | clear - S1R AL; unfold ARM_STACK_A in *; lia | clear - S1R; lia
      | left; unfold VSIZE; clear - VLO S1R; unfold ARM_STACK_A in *; lia
      | exact C264_7 | exact (RSo 264 ltac:(lia) ltac:(lia)) | | ].
    - (* ======== the live cap is exceeded: dsl_zalloc refuses, SKIP, the rc 2 entry ======== *)
      intros GT m8 yd1 yd2 yd3 yd4 yd5 V8 MI8 MU78 WM78.
      destruct (FLG m8 V8 MI8 MU78 WM78) as (FVAL & MC8 & AF8 & AK8 & PR8 & DI6 & MF6 & K56).
      pose proof K56 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EL6 & _).
      apply evt_done. cbv beta iota zeta.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply (zalloc3_refusedA RESV RNG d6 s);
        [ rewrite EL6, <- ELIVE5; exact GT | rewrite EL6; clear - RL5; lia | ].
      cbn [fst snd negb]. cbv beta iota.
      apply A_hsiteA.implMDA_retD'.
      apply evt_done. cbv beta. left.
      (* r2: the SKIP entry with s6 = the window bits: arm3_t2QA *)
      unfold arm3_t2QA. cbn [fst snd].
      do 27 eexists. split; [reflexivity|]. split; [reflexivity|].
      eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG d d6 s m m8 _ T XK hv sn st h2 fsv 0);
        [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le;
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl
        | exact FP | exact ESP | exact AOK | exact MC8 | exact AF8 | exact AK8
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR8| exact WVA]
        | exact DI6 | exact MF6 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM ].
    - (* ======== the cap holds: the grant (A3_zaA.za3_siteA) ======== *)
      intros LE m8 yd2 yd3 yd4 yd5 V8 MI8 MU78 WM78.
      exact (defnew_grantA F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV AF AK DI ROOM PLP BOK BLE BSK NB0 ARS FRM XKm SMF2 TRm S0B LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN MO0 PCFE0 MF00 PR00 S16c DV16 FHI0 FHIsz EC1 EC2 EC3 EC4 EC5 V0 PB0 MI0 PRE0 PL0 SZP0 RV0 RP0 FV0 FP0 FPS0 m1a yb1 yc1 V1 MI1 MU01 WM01 UB1 MC1a AF1a AK1a PR1a DI1 MF1 KD1 EP1 PLP1 LA1a LBL1a errv1a MO1a m1 V1b MI1b MU1b WM1b C176b AF1 MC1 PR1b AK1 PR1 LA1 LBL1 errv1 MO1 V1' PB1 MI1' PRE1 PL1 SZP1 RV1 RP1 FV1 FP1 FPS1 m2 ya2 yb2 yc2 V2 MI2 MU12 WM12 UB2 MC2 AF2 AK2 PR2 DI2 MF2 K12 KD2 EP2 PLP2 LA2 LBL2 errv2 MO2 V2' PB2 MI2' PRE2 PL2 SZP2 RV2 RP2 FV2 FP2 FPS2 m3 ya3 yb3 yc3 V3 MI3 MU23 WM23 UB3 MC3 AF3 AK3 PR3 DI3 MF3 K23 KD3 EP3 PLP3 LA3 LBL3 errv3 MO3 V3' PB3 MI3' PRE3 PL3 SZP3 RV3 RP3 FV3 FP3 FPS3 m4 ya4 yb4 yc4 V4 MI4 MU34 WM34 UB4 MC4 AF4 AK4 PR4 DI4 MF4 K34 KD4 EP4 PLP4 LA4 LBL4 errv4 MO4 V4' PB4 MI4' PRE4 PL4 SZP4 RV4 RP4 FV4 FP4 FPS4 WLR C456_4 m5 ya5 yb5 yc5 V5 MI5 MU45 WM45 UB5 MC5 AF5 AK5 PR5 DI5 MF5 K45 KD5 EP5 PLP5 BR1 BR2 BR3 BR4 BR5 BR6 ELV EML EST EWB LVR MLR STR WBR LA5 LBL5 errv5 MO5 V5' MI5' RV5 FV5 m6 V6 MI6 MU56 WM56 C248' AF6 MC6 P56 AK6 PR6 LA6 LBL6 errv6 MO6 REL6 WF6 V6' PB6 MI6' PRE6 PL6 SZP6 RV6 RP6 FV6 FP6 FPS6 C456_6 m7 ya6 yb6 yc6 V7 MI7 MU67 WM67 ENB NB5 EC6 ELIVE5 C264_6 C264_7 FLG LE m8 yd2 yd3 yd4 yd5 V8 MI8 MU78 WM78).
  Qed.
End DefNewA.
