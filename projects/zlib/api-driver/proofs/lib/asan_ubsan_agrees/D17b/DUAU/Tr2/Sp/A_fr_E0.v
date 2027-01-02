(*                        (row AU_S09_E,               row 317; api r2         , ASAN+UBSAN pin                     ,
   lps         ):                           ,                 11-15 ASan+UBSan text                            (            unreplayed edition,
   md5                                 ) by                   k1 (=                          e1 + the            kit path rule): module paths
   only. Image values and forced changes: see the RETARGET notes below this header. *)
(*                             (      ): over                                                              2 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* b6 (                ), seat of               the both twin of                  (template md5         ): the template's proofs over the both walks (my A_tr_E0: the chain node's alignment check; next in s2, &V.arena in s6) and the both fragment statement. THE BOTH release loads no config length, so slots_e0A gives one cell (slot 144). `A mod 8 = 0` (A_tr_E0_body's both premise) comes from the heap interface's block law (AI_block: `A mod 16 = 0`). SECOND EDITION, for ASpFrags edition 2 (        ): the post's s6 is `V_A F + 176` *)
(*            ((e) the ASan spine, r0 DRAFT,           , over ArmStmtA r10 / A_minvA r5): frag_E0, the arena release
   "while (b) { next = *b; free(b); b = next; }" (A_tr_E0's head, body and tail), from EndedA to FreedA. Each free goes
   through the heap interface's AI_free with target_run's own unwinder record (ASpKitE0.aunw_trA), and the invariant
   rides across it by the client view at target_run's sp (ASpKitE0.free_keepA). The image-range hypotheses are
            's H17 names (arm_machA's aci_*A); GS_SPINE is arm_machA's gs_spineA. *)
(*             RETARGET r2 notes (changes after the port; the statement proved is ASpFrags.frag_E0_stmtA, unchanged):
   - the r2 AU release loop (my A_tr_E0 head / body / tail, target_run+0x3b6c .. +0x3ba4): s2 = next, s3 = SHB (slot 392),
     &V.arena reloaded from slot 400 into a0; e0_loopA's and the proof's register lists over lregsA (x18 x19 x20 x22 x25);
     the walks are called in their r2 signatures (no lregs0 recasts);
   - afree_post's callee-saved values are lregsA's (s0 SPE, s1, s2 next, s3 SHB, s4 x20, s5 F + 160, s6 x22, s7 shadow_of F,
     s8 1, s9 x25, s10 V, s11 V + 576);
   - slots_e0A over slot run 4 (s1 + 368: ta_shoff at s1 + 392, ta_varena at s1 + 400), rewritten by slots_ctxA's equalities
     found by name; the spine slots reach s1 + 504 (TOP2); tr_s1_cases at 1024 <= SPE;
   - free_keepA (my ASpKitE0         ) with the AU frame premise ac_sp F + 640 .. 656;
   -     /     (2): the AI_free call's literal-range side goals and its fallback lia clear to the frame facts first. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKitB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKitW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKitE0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_J. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_E0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad VmCells VmRepA ArmSpecA DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.

Section FrE0A.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis GS_SPINE : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.glob_shzS m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO).
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.
  (** PenvA's memory half across an allocator call:          's A_ksiteA.penvA_m_zkeepA (H22), stated as given *)
  Hypothesis PENV_ZK : forall F LB sp m m' L RNG st LB0 L' RNG' st' LB',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zpresA AI LB sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB0 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m'.

  (** the slot the release reads: &V.arena (144) *)
  (*             r2: the AU slots are four runs; the shadow-offset and &V.arena slots are cells 3 and 4 of run 4 (s1 + 368) *)
  Lemma slots_e0A : forall m A s, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A + 368)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 s)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A + 392) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_shoff s))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A + 400) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_varena s))].
  Proof.
    intros m A s H.
    pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 3 H)) as H1. pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 4 H)) as H2.
    unfold slotsA_run4, wcells in H1, H2.
    cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1, H2.
    replace (A + 368 + 24) with (A + 392) in H1 by lia. replace (A + 368 + 32) with (A + 400) in H2 by lia. split; [exact H1| exact H2].
  Qed.

  (** a block's first shadow byte, as a one-byte read fact *)
  Lemma u8ro_byteA : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) x b, m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = Some b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= x -> x + 1 <= 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m x [b].
  Proof.
    intros m x b H H1 H2. unfold u8ro, bytes_at. split; [lia|]. split; [cbn; lia|]. intros [|i] Hi; [| cbn in Hi; lia].
    cbn [nth_error]. rewrite Z.add_0_r. rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia). exact H.
  Qed.

  (** the chain's head is 0 or the first block's address *)
  Lemma arena_head_rangeA : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) head ar LA L RNG st LB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.arena_chain OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m head ar LA ->
    AHEAPa L RNG st LB m -> (forall b, In b LA -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock b) LB) -> 0 <= head < 2^64.
  Proof.
    intros m head [|[b t] ar] [|[[b' A] sz] LA] L RNG st LB CH HP SUB; cbn in CH; try contradiction; [lia|].
    destruct CH as (E1 & E2 & E3 & A0 & _). subst.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (SUB _ (or_introl eq_refl)))
      as (_ & B0 & B). cbn in B0, B. pose proof (@ATOP_hi rc). lia.
  Qed.

  (** the release loop from its body's entry (a0 = the current block, non-NULL) *)
  Lemma e0_loopA : forall ar LA F K SPE RNG (d : DS) st m m0 c head s sv
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.unw_okA F SPE sv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.arena_chain OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m head ar LA -> head <> 0 ->
    AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_pay F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_cfg F) d c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf d -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_arena c < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.statics0A m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.BaseA glob_shzA F d st m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.vhull_okA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.winFA F SPE) m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.free_blocksD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD ar d) st
      (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG RNG'   (* release path *)
         /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32)
                   (m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem),
              ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x20 x22 x25 y28 y29 y30 y31)
                       FR' (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_SUM) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ snd r = d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.FreedA hp AI glob_shzA F RNG' d st' m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m'
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.winFA F SPE) m0 m')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 head) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x20 x22 x25 x28 x29 x30 x31)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_E0.A_TR_E0B0) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    induction ar as [|[p t] ar IH];
      intros LA F K SPE RNG d st m m0 c head s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x25 x28 x29 x30 x31 FR fc
        SP FP UW CH HNZ HP V REL WF AR S0 SZV BASE VHU SPR PR0 FRM.
    { destruct LA; cbn in CH; [exfalso; exact (HNZ CH)| contradiction]. }
    destruct LA as [|[[p' A] sz] LA']; [cbn in CH; contradiction|].
    cbn in CH. destruct CH as (Ep & Et & Eh & A0 & TR & next & CELLS & CH'). subst p' sz head.
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    unfold ARM_STACK_A in ALS.
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
    pose proof UW as (U1 & U2 & U3 & CS & UM & UF).
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0. Z.div_mod_to_equations. lia. }
    set (LB :=map to_ablock (ac_lb F ++ (p, A, t) :: LA') ++ ac_fk F) in *.
    assert (INH : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A t) LB).
    { subst LB. apply in_or_app. left. apply in_map_iff. exists (p, A, t). split; [reflexivity|].
      apply in_or_app. right. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A t HP INH)
      as (NB & (ABK & N0 & ATP & A16) & RA & RSH & ASH & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    assert (SZA : u8ro psegs m (shadow_of A) [Z_to_bv 8 0]).
    { pose proof (ASH 0 ltac:(lia) ltac:(lia)) as SB. rewrite Z.add_0_r, shad_shadow_ofA in SB.
      replace (8 * 0 + 8 <=? t) with true in SB by (symmetry; apply Z.leb_le; lia).
      apply u8ro_byteA; [exact SB| rewrite shadow_of_div; unfold SHB; pose proof (div8_bounds A); lia|
                         rewrite shadow_of_div; unfold SHB; pose proof (div8_bounds A); lia]. }
    assert (RSA : rng RNG (shadow_of A) 1).
    { rewrite <- shad_shadow_ofA. eapply ExecF.rng_sub'; [exact RSH|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen. rewrite ?Z.shiftr_div_pow2 by lia.
      Z.div_mod_to_equations. lia. }
    assert (RA16 : rng RNG A 16) by (eapply ExecF.rng_sub'; [exact RA| lia]).
    assert (NR : 0 <= next < 2^64)
      by (eapply (arena_head_rangeA m next ar LA' (ac_L F) RNG (psa_m st) LB CH' HP);
          intros b Hb; subst LB; apply in_or_app; left; apply in_map; apply in_or_app; right; right; exact Hb).
    (* the walk to free's entry *)
    cbn [free_blocksD].
    apply A_zallocA.implMDA_prefix.
    (* the both image only: the chain node is 8-aligned (UBSan tests it before the load) *)
    assert (AL8 : A mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    apply (A_tr_E0_body RNG _ F SPE A next t m FR fc
             x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x25 x28 x29 x30 x31);
      [lia| lia| exact AL8| exact CELLS| exact RA16| exact SZA| exact RSA| exact MEMI|].
    intros y11. apply ExecF.evtF_done. unfold lregsA.
    (* free(A) through the heap interface *)
    eapply (A_zallocA.implMDA_liftP_bind RNG (afreeD p) _ d st
              (fun (u : unit) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => psa_so s' = psa_so st
                 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.afree_post CI AHEAPa (ac_L F) RNG
                      (Z_to_bv 64 A_TR_FRA0) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A)
                      (Z_to_bv 64 SPE) (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 next) (Z_to_bv 64 SHB)
                      x20 (Z_to_bv 64 (ac_fr F + 160)) x22 (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 1) x25
                      (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (V_A F + 576)) FR fc (psa_m st) LB p (ac_lo F) m (psa_m s') RNG' ms')).
    { apply implMDA_afreeA.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_epost_mono.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_free AI (ac_L F) RNG
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m st) LB p A t (ac_lo F)
                  (atr_unw (ac_L F) (Z_to_bv 64 SPE) (sv1 sv)));
          (*             (    (2)): the literal-range side goals with the empty context first, then the frame facts *)
          rewrite ?unsigned_lit by (unfold A_TR_FRA0; first [ clear; lia
                                    | clear - A32 ALO ALS AAB AB47 ES1 ESP SPE16 LOS SP0 SAB SPA TS AL AH TOPB; lia | lia ]);
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
        all: first [ exact HP | exact INH | exact MEMI | exact STK | reflexivity
                   | (clear - A32 ALO ALS AAB AB47 ES1 ESP SPE16 LOS SP0 SAB SPA TS AL AH TOPB ABK N0 ATP A16 NR; lia)
                   | (eapply aunw_trA; [exact AOK| exact SPR| exact UW| lia| lia| exact SPE16| exact TOPB
                                       | rewrite unsigned_lit by (unfold A_TR_FRA0; lia); exact UF| exact U3
                                       | eapply ExecF.rng_sub'; [exact FP1| lia]])
                   | (unfold A_TR_FRA0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; cbn; lia)
                   | (Z.div_mod_to_equations; lia)
                   | (eapply ExecF.rng_sub'; [exact FP1| lia]) ].
      - cbv beta. intros r RNG' ms' PO. split; [reflexivity| exact PO]. }
    cbv beta. intros [] st1 RNG1 ms1 (SOE & PO).
    destruct PO as (LE & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & EMS & MI1 & ST1 & PRES1 & HP1).
    subst ms1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP) as ND.
    subst LB. rewrite (lb_remove_midA p (ac_lb F) LA' A t (ac_fk F) ND) in PRES1, HP1.
    rewrite (unsigned_lit (ac_sp F)) in ST1, PRES1 by lia.
    destruct (free_keepA AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                F SPE RNG RNG1 d st st1 m m1 s sv c LA' next ar _ AOK FK5 ES1 ltac:(lia) SAB HP
                ltac:(intros b Hb; apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb]; [left| right; exact Hb];
                      rewrite map_app in Hb |- *; apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb];
                      [left; exact Hb| right; right; exact Hb])
                HP1 PRES1 MI1 ST1 SOE V S0 SZV BASE SPR CH' VHU LE
                (PENV_ZK F _ (ac_sp F) m m1 _ _ _ _ _ _ _ _ (actx_okA_site F AOK) (fun a Ha HC _ => PRES1 a Ha HC) HP HP1
                   ltac:(destruct BASE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PEN0);
                         exact PEN0)))
      as (V1 & S01 & SZV1 & BASE1 & SPR1 & CH1 & PR1 & VHU1).
    (* back from free: b = next; test *)
    apply A_zallocA.implMDA_prefix.
    replace (ret_pc (Z_to_bv 64 A_TR_FRA0)) with (Z_to_bv 64 A_TR_FRA0)
      by (symmetry; apply ret_pc_even; [unfold A_TR_FRA0; lia| reflexivity]).
    change (mkR (Z_to_bv 64 A_TR_FRA0) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) t0 t1 t2
                (Z_to_bv 64 SPE) (Z_to_bv 64 (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 next) (Z_to_bv 64 SHB)
                x20 (Z_to_bv 64 (ac_fr F + 160)) x22 (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 1) x25
                (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (V_A F + 576)) t3 t4 t5 t6)
      with (lregsA F SPE (Z_to_bv 64 A_TR_FRA0) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 next) (Z_to_bv 64 SHB)
              x20 x22 x25 t3 t4 t5 t6).
    apply (A_tr_E0_tail RNG1 _ F SPE next m1 FR fc
             (Z_to_bv 64 A_TR_FRA0) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 SHB) x20 x22 x25 t3 t4 t5 t6); [exact NR| |].
    - (* the chain is exhausted *)
      intros ->. apply ExecF.evtF_done.
      destruct ar as [|[b0 tb0] ar']; [| destruct LA' as [|[[b' A'] sz'] LA'']; cbn in CH1; [contradiction| lia]].
      destruct LA' as [|x LA'']; [| cbn in CH1; contradiction]. rewrite app_nil_r in HP1.
      cbn [free_blocksD]. apply A_zallocA.implMDA_retD. apply ExecF.evtF_done.
      split; [exact LE|].
      exists (Z_to_bv 64 A_TR_FRA0), t0, t1, t2, (Z_to_bv 64 0), a1, a2, a3, a4, a5, a6, a7, (Z_to_bv 64 0), t3, t4, t5, t6,
        FR, fc, m1.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR1| eapply presFA_trans; [exact PR0| exact PR1]]].
      exists c. split; [exact V1|]. split; [exact REL|]. split; [exact WF|]. split; [exact AR|]. split; [exact HP1|].
      split; [exact S01|]. split; [exact SZV1|]. split; [exact BASE1| exact VHU1].
    - (* another block *)
      intros NZ. apply ExecF.evtF_done.
      eapply ImplAKit.implMDA_mono.
      { eapply (IH LA' F K SPE RNG1 d st1 m1 m0 c next s sv); try eassumption.
        - (* release path: fpA across the free's fpk, the heap at RNG1 over the context's fake frames *)
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_ok AI F RNG RNG1 RNG1 (psa_m st1) _ m1 AOK HP1 LE FP).
        - eapply presFA_trans; eassumption. }
      cbv beta. intros r st' RNG' ms' (LE2 & REST). split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; eassumption| exact REST].
  Qed.

  Lemma frag_E0_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_E0_stmtA hp AI glob_shzA.
  Proof.
    unfold frag_E0_stmtA.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP EN SPR SLI UW DC DINV FRM.
    destruct EN as (c & LA & V & REL & WF & CH & HP & S0 & SZV & BASE & VHU).
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    unfold ARM_STACK_A in ALS.
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
    assert (AR : 0 <= mv_arena c < 2^64).
    { eapply (arena_head_rangeA m _ _ LA (ac_L F) RNG (psa_m st) _ CH HP). intros b Hb. apply in_or_app. left. apply in_map.
      apply in_or_app. right. exact Hb. }
    assert (WFC : vmc_wf c).
    { pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA [] m (ac_buf F) ltac:(unfold LBa; rewrite app_nil_r; exact HP)
                    ltac:(apply in_or_app; left; exact INB)) as (BK & _ & BB).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
      pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
      eapply (ArmReadA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF); try exact AR;
        [unfold Prelim.zlength in *; lia..| exact (proj1 (ArmReadA.VAT_lengthsA (fun _ _ _ _ _ => True) glob_shzA _ _ _ V))]. }
    assert (TOP2 : ac_s1 F + 504 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z.
      rewrite <- SP0. Z.div_mod_to_equations. lia. }
    (*             r2: the shadow-offset and &V.arena slots (run 4), rewritten by slots_ctxA's equalities found by name *)
    pose proof SPR as (P1 & _). destruct P1 as (_ & _ & _ & R4).
    destruct (slots_e0A _ _ _ R4) as [SLSH SLVA]. clear R4.
    pose proof SLI as (SCX & _). unfold slots_ctxA in SCX.
    repeat match type of SCX with _ /\ _ => let Hc := fresh "Sc" in destruct SCX as [Hc SCX] end.
    repeat match goal with
           | H : ta_shoff s = _ |- _ => rewrite H in SLSH; clear H
           | H : ta_varena s = _ |- _ => rewrite H in SLVA; clear H end.
    unfold arena_releaseD. apply A_zallocA.implMDA_getD.
    apply A_zallocA.implMDA_prefix.
    apply (A_tr_E0_head RNG _ F SPE c m FR fc
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31).
    1: exact VIM.
    1: unfold V_A, A_V_OFF, VSIZE, A_V_SIZE in *; lia.
    1: exact V.
    1: exact WFC.
    1: exact FP6.
    1: exact MEMI.
    1, 2: lia.
    1: eapply ExecF.rng_sub'; [exact FP1| lia].
    1: exact SLSH.
    1: exact SLVA.
    - (* an empty arena *)
      intros E0. apply ExecF.evtF_done. rewrite E0 in CH.
      destruct (d_arena d) as [|[b t] ar] eqn:EA.
      2:{ destruct LA as [|[[b' A] sz] LA']; cbn in CH; [contradiction| lia]. }
      destruct LA as [|x LA']; [| cbn in CH; contradiction]. rewrite app_nil_r in HP.
      cbn [free_blocksD]. apply A_zallocA.implMDA_retD. apply ExecF.evtF_done.
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl|].
      exists x1, x5, x6, x7, (Z_to_bv 64 0), x11, x12, x13, x14, x15, x16, x17, x18, x28, x29, x30, x31,
        FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR| apply presFA_refl]].
      exists c. split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact AR|]. split; [exact HP|].
      split; [exact S0|]. split; [exact SZV|]. split; [exact BASE| exact VHU].
    - (* at least one block *)
      intros N0. apply ExecF.evtF_done.
      (* ASpFrags edition 2 (OLD / NEW row 27): the post's s6 is &V.arena, the loop lemma's own word *)
      eapply (e0_loopA (d_arena d) LA F K SPE RNG d st m m c (mv_arena c) s sv); try eassumption.
      apply presFA_refl.
  Qed.
End FrE0A.
