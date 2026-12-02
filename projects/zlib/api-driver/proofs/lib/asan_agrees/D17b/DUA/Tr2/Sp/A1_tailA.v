(*                      (api r2         , ASan pin         , lps         ; row A_A01): ARM 1's TAIL on the r2 ASan
   target_run, ported from           's e12 base of the 11-15                              (      ): from the note
   (+ 0x4274) to the clamp entry + 0x5660 (A_tr_tailA.A_T_CLAMP: r2's arm 1 jumps there from + 0x42fc), at r2's
   A_tr_closeA.arm_clampQA (no s10 argument: s10 = V on r2). r2's register file there: s4 = rc then the op index
   (restored from s5 at + 0x42f8), s6 = SHB, s7 = SB, s8 = rc_okZ rc, s9 = V + 576, s10 = V, s11 = V + 192
   (ArmStmtA's arm_regs8A); the frame words 208 (&dlen) and 472 (sc_out's auipc base) are aflo words 26 and 59.
   HEAPFK stays a Section hypothesis (             ). The 11-15 header follows. *)
(*        (                ),            (G2, the ASan ORIGINAL image; arm 1 [compress]): Orig/DUA/Sp/A1_tailA.v,
   DRAFT r0, A        NOT THE ROW OWNER's EDITION; UNREAD (the owner tool names            for this rel; arm 1 on the
   original is       's by             's split, its word of                  ). Nothing here is called proved: a
   build in my trial tree F/trial/tp4/tree.

   ARM 1's TAIL FOR THE ORIGINAL, where dsl_step is inlined in target_run: from the note's entry + 0x4560 (where
   A1_callA.a1A_callwalkA's continuation stands: s4 = rc, s3 = the level, s2 = the staged count) to the clamp entry
   + 0x58e8 with       's walk post A_tr_closeA.arm_clampQA (k = 1, r = rc_okZ rc), at the concrete library
   (LibRepA.librepA over ZdRepA / ZiRepA / ZtRepA, as A1_callA and the kit A38_kitA):
   - A1_segA.a1A_s6, the note "compress lvl=%d in=%lu" (NOTE, the opened note site A_nsiteSo);
   - A1_segA.a1A_s7: rc <> 0 (or dlen > 16384, which the call's post excludes) -> A1_segA.a1A_s9, the note
     "  rc=%d dlen=%lu" (NOTE), back at + 0x45e0; rc = 0 -> dsl_report "  out" (REPORT, the opened site A_rsiteSo),
     A1_segA.a1A_s8, keep(V, K_ZBUF, sc_out, dlen) (KEEP), A1_segA.a1A_s8r;
   - [a1A_finA]: A1_segA.a1A_x5e0 (s6 = (rc <> 0); the destLen local's shadow byte poisoned again, closed by the
     kit's A_inllwA.minvc_lwA), the locals joined back into the contract's afkA (A_inllwA.afk_joinA at (0, 8, 0)),
     the memory half of the walk's post by A38_kitA.endR38, then A_tr_closeA.arm_clampQ_introA.
   The sites' context is F itself (no frame of dsl_step); sp = s1 = ac_s1 F; the caller's frame is target_run's own
   (the contract's aframe_cells); the arm's one local is ac_fr F + 32 in target_run's fake frame, its shadow byte
   shadow + 4. The form is       's arm 7 top (A7_getdictA r2: the same tail on the original) and the model-side
   arguments are the patched DUA/Sp/A1_tailA's (       ).
   LOCAL COPIES, each marked where it stands: the two note-line lemmas (the patched DUA/Sp/A1_linesA is not in the
   original-program tree), [slice_any1A] (      's A7_getdictA.slice_any7). *)

(* ---- the two note lines of arm 1's model are 1 .. 239 bytes long and bytes (the patched DUA/Sp/A1_linesA's two
        lemmas, its header and its tactics; BEFORE the image imports, so that the tactics see the names they were
        written over) ---- *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc.
Import -(notations) ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ByteFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A26_linesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A1_modelA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma a1_line1_okA : forall lvl n, 1 <= zlength (A1_modelA.a1A_line1 lvl n) <= 239
  /\ Forall (fun ch => 0 <= ch < 256) (A1_modelA.a1A_line1 lvl n).
Proof. intros. unfold A1_modelA.a1A_line1. split; [line_len26| line_bytes26]. Qed.
Lemma a1_line2_okA : forall rc dl, 1 <= zlength (A1_modelA.a1A_line2 rc dl) <= 239
  /\ Forall (fun ch => 0 <= ch < 256) (A1_modelA.a1A_line2 rc dl).
Proof. intros. unfold A1_modelA.a1A_line2. split; [line_len26| line_bytes26]. Qed.

(* ---- the tail (A1_callA's header) ---- *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameA FrameOccA Callee6a CalleeF6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_zfmts Printf_zlines12.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_hsiteA A_zallocA A_sitesA A_nsiteS A_nsiteSo A_rsiteS A_rsiteSo A_rsiteA A_ksiteS A_ksiteA ArmKitM1A A_copyTA ASpPres AFpZoneA A_tr_closeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inllwA A_libfullA AFrameWA A38_kitA.   (* the kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A1_segA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A1_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).
(* the two zlength definitions in scope (Prelim's, the model's ZIface's), both unfolded for lia *)
Ltac zl1t := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.

Section A1TailA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  (** the image ranges the local write's close reads (A_inllwA.minvc_lwA) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the sites: the note and the report (the opened forms: the invariant at the caller's LA / LBL), keep *)
  Hypothesis NOTE : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis REPORT : A_rsiteSo.report_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis KEEP : A_ksiteS.keep_siteA_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  (** arm 7's allocator law (      's A7_getdictA, the patched tops' words): a live heap block lies apart from the
      fake region. The notes' write set names the whole fake region, so without it the output's bytes in sc_out would
      not survive the note before dsl_report and keep *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m ->
    In (HBa p A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ <= A.

  (** where target_run's fake frame, its locals' shadow and its real frame lie (the facts       's arm 7 top derives
      first: AMB, FSH, SHR, FBL, S1R) *)
  Lemma a1_geomA : forall F, actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    amem_rng (ac_fr F) 512
    /\ (ac_fr F + 480 <= shadow_of (ac_fr F) + 4 \/ shadow_of (ac_fr F) + 60 <= ac_fr F + 32)
    /\ ((ShadowA.shadow_of AddrA.img_hi) <= shadow_of (ac_fr F) /\ shadow_of (ac_fr F) + 64 <= 17594333495296
        /\ shadow_of (ac_fr F) + 64 <= ac_lo F)
    /\ (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP)
    /\ (ac_lo F + (131072 - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F).
  Proof.
    intros F AOK ESP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (SHE : shadow_of (ac_fr F) = ac_fr F / 8 + 2147450880) by (rewrite shadow_of_div; reflexivity).
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    assert (FBL : AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) by (clear - FWIN AL; lia).
    assert (S1R : ac_lo F + (131072 - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
      by (unfold ARM_STACK_A in ALS; clear - ALO ALS AAB AB47 ESPn AL; lia).
    split; [unfold amem_rng, SHB, HIGHMEM_LO; clear - FWIN AL AH; lia|].
    split; [rewrite SHE; clear - FWIN AH; Z.div_mod_to_equations; lia|].
    (* r2 (         ): the relabel names the image top's shadow; open it as SHE opens the frame's *)
    assert (SIH : ShadowA.shadow_of AddrA.img_hi = AddrA.img_hi / 8 + 2147450880) by (rewrite shadow_of_div; reflexivity).
    split; [rewrite SHE, SIH; clear - FBL AL AH ALO; Z.div_mod_to_equations; lia|].
    split; [exact FBL| exact S1R].
  Qed.

  (** the footprint facts the tail's segments ask, at any footprint with fpA: the destLen local, its shadow byte, the
      frame's words 208 (= &dlen) and 472 (= the auipc base of sc_out; r2), the image *)
  Lemma a1_rngsA : forall F RNG, actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    rng RNG (ac_fr F + 32) 8 /\ rng RNG (shadow_of (ac_fr F) + 4) 1
    /\ rng RNG (ac_s1 F + 208) 8 /\ rng RNG (ac_s1 F + 472) 8
    /\ rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
  Proof.
    intros F RNG AOK ESP FP. unfold A_TRF_SIZE in ESP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    unfold ARM_STACK_A in *.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    exact FIMG.
  Qed.

  (** a slice of a live heap block, any length (the empty one included), from a granule-aligned start: its shadow facts
      and footprint as dsl_report takes them. LOCAL COPY of       's A7_getdictA.slice_any7 (r2), word for word *)
  Lemma slice_any1A : forall L RNG st LB (m : mem) p A k P n,
    AHEAPa L RNG st LB m -> In (HBa p A k) LB ->
    A <= P -> P mod 8 = 0 -> 0 <= n -> P + n <= A + k -> P + 8 <= A + k ->
    shz psegs m P n /\ rng RNG P n /\ rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
  Proof.
    intros L RNG st LB m p A k P n HP IN H1 H8 H2 H3 H4.
    assert (P0 : 0 <= P).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & _).
      cbn in B0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
    assert (SHD : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad x = x / 8 + SHB)
      by (intros x; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m p A k P 8 HP IN H1 H4 ltac:(lia)) as (SZ8 & _ & R8 & W8).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in W8. rewrite !SHD in W8.
    destruct (Z.eq_dec n 0) as [->|NZ].
    - destruct SZ8 as (r & SL & U).
      assert (N8 : nshz P 8 = 1%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((P + 8 - 1) / 8) with (P / 8) by (clear - H8 P0; Z.div_mod_to_equations; lia).
        replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
      assert (N0 : nshz P 0 = 0%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((P + 0 - 1) / 8) with (P / 8 - 1) by (clear - H8 P0; Z.div_mod_to_equations; lia).
        replace (P / 8 - 1 - P / 8 + 1) with 0 by lia. reflexivity. }
      unfold shz_bytes in U. rewrite N8 in U. cbn [Nat.pred repeat app] in U.
      assert (R0 : r = 0).
      { unfold shz_last_ok in SL. destruct SL as [SL|SL]; [exact SL| clear - SL H8 P0; Z.div_mod_to_equations; lia]. }
      subst r. split; [| split].
      + exists 0. split; [left; reflexivity|]. unfold shz_bytes. rewrite N0. cbn [Nat.pred repeat app]. exact U.
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R8| lia| lia].
      + rewrite N0. cbn [Z.of_nat]. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact W8| |];
          rewrite shadow_of_div; clear - H8 P0; Z.div_mod_to_equations; lia.
    - destruct (A_ksiteA.blk_factsK AI _ _ _ _ m p A k P n HP IN H1 H3 ltac:(lia)) as (SZn & _ & Rn & Wn).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in Wn. rewrite !SHD in Wn.
      split; [exact SZn|]. split; [exact Rn|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact Wn| |].
      + rewrite shadow_of_div. clear - H8 P0 H2 NZ. Z.div_mod_to_equations. lia.
      + rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (clear - H8 P0 H2 NZ; Z.div_mod_to_equations; lia).
        clear - H8 P0 H2 NZ. Z.div_mod_to_equations. lia.
  Qed.

  (** THE END (+ 0x45e0, from the failure note's return or keep's jump): A1_segA.a1A_x5e0 (s6 = (rc <> 0), the destLen
      local's shadow byte poisoned again), the invariant closed over that one store (the kit's A_inllwA.minvc_lwA), the
      locals joined back into afkA, and the walk's post at the clamp entry (A38_kitA.endR38,       's
      A_tr_closeA.arm_clampQ_introA) *)
  Lemma a1A_finA : forall (F : actxA) (RNG0 RNG : footprint) (m00 m : mem) (d00 d : DS) (s : PStateA) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (r K : Z) (b4 : byte) (dlw : word)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (FR : bvmap 5 word) (fc : bv 32)
      (y1 s0 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> fpk (ac_L F) RNG0 RNG ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    cells_size fsv = 104%nat ->
    rw_cells psegs m (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) ->
    A_inllwA.loc_restA (ac_fr F) 0 8 0 m ->
    rw_cells psegs m (ac_fr F + 32) [C8 dlw] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4) [C1 b4] ->
    presFA AI F (winArmA F) m00 m ->
    -2^31 <= r < 2^31 -> frm0 fc -> dinv d -> mf K d00 d -> 239 * K <= ARM_OUT_MAX ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG
      (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG0 1%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A)
         s0 (rc_okZ r, d) s RNG)
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 (wz r) (wz (Z.of_N 1)) (wz SHB) (wz (Z.shiftr (ac_fr F) 3 + SHB)) x24 (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192))
               x28 x29 x30 x31)
          FR (wz A1_segA.A_A1_X5E0) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m d00 d s c LA LBL errv r K b4 dlw T X hv sn st h2 fsv FR fc
           y1 s0 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x28 x29 x30 x31
           AOK ESP FP FPK MO FSV FRC REST DL SH PR0 RR FRM DI MF KB.
    pose proof A_libfullA.lr_frame_full as LR_FRAMEc.
    pose proof A_libfullA.lr_vm_full as LR_VM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (a1_geomA F AOK ESP) as (AMB & FSH & SHR & FBL & S1R).
    destruct (a1_rngsA F RNG AOK ESP FP) as (RDL & RSH & R192 & R448 & RIMG).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    assert (FSZ : Z.of_nat (cells_size (aframe_cells (ac_fr F) T X hv sn st h2 fsv)) = 704)
      by (rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
    (* ==== a1A_x5e0: snez s6,s4 ; the poison ; j the arm exit ==== *)
    eapply (A1_segA.a1A_x5e0 FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m r b4);
      [ exact RR | exact AMB | exact MI | exact SH | exact RSH | ].
    intros m' MU WM MI' SH'.
    change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in SH'.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* the one store as a local-write piece (A_inllwA.lw_piecesA), and as a piece the rest of the locals rides *)
    assert (FW1 : A_inllwA.lw_piecesA F [(Z.shiftr (ac_fr F) 3 + SHB + 4, Z.shiftr (ac_fr F) 3 + SHB + 5)]).
    { unfold A_inllwA.lw_piecesA, A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, V_A, A_V_OFF.
      apply Forall_cons; [cbn [fst snd]; unfold shadow_of; right; lia| apply Forall_nil]. }
    assert (LW1 : Forall (fun iv : Z * Z =>
                (ac_fr F + A_FK_LOC + Z.of_nat 0 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (0 + 8))
                \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 0 <= fst iv
                    /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 0))
                \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE))
              [(Z.shiftr (ac_fr F) 3 + SHB + 4, Z.shiftr (ac_fr F) 3 + SHB + 5)]).
    { change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)). unfold A_FK_LOC.
      repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
    destruct (A_inllwA.minvc_lwA LIB LibRepA.hpA AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                F RNG d s m m' c LA LBL errv _ AOKs MO MU WM MI' FW1) as [MC' PR'].
    assert (FRC' : rw_cells psegs m' (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv)).
    { eapply rw_cells_transport; [exact FRC| exact MU| exact WM|]. rewrite FSZ.
      apply (A_inllwA.lw_pieces_disjoint F _ _ _ FW1); right; unfold V_A, A_V_OFF, A_FK_LSH_HI; clear - FBL SHR S1R; lia. }
    assert (REST' : A_inllwA.loc_restA (ac_fr F) 0 8 0 m')
      by exact (A_inllwA.loc_rest_lwA F 0 8 0 m m' _ AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) MU LW1 REST).
    assert (DL' : rw_cells psegs m' (ac_fr F + 32) [C8 dlw]).
    { eapply rw_cells_transport; [exact DL| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
      fold (shadow_of (ac_fr F)). clear - FSH. split; [lia| exact I]. }
    assert (AFK' : afkA F m').
    { apply (A_inllwA.afk_joinA F m' 0 8 0 (-8) [C8 dlw]);
        [ unfold A_FK_LOCSZ; lia | reflexivity | reflexivity | exact REST'
        | replace (ac_fr F + A_FK_LOC + Z.of_nat 0) with (ac_fr F + 32) by (unfold A_FK_LOC; lia); exact DL'
        | replace (shadow_of (ac_fr F) + 4 + Z.of_nat 0) with (shadow_of (ac_fr F) + 4) by lia; exact SH' ]. }
    assert (RCK : (if r =? 0 then 0 else 1) = rc_okZ r) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity).
    rewrite RCK.
    eapply (A_tr_closeA.arm_clampQ_introA LIB LibRepA.hpA AI glob_shzA F RNG0 RNG 1%N (rc_okZ r) d00 d s
              T X hv sn st h2 fsv m00 m');
      [ unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (r =? 0); lia |].
    eapply (A38_kitA.endR38 AI glob_shzA F RNG0 RNG d00 d s m00 m' c T X hv sn st h2 fsv K);
      [ exact FPK | exact FP | exact ESP | exact AOK | exact MC' | exact FRC' | exact AFK'
      | eapply (ASpPres.presFA_trans AI F); [exact PR0| exact PR']
      | exact DI | exact MF | exact KB | exact FRM ].
  Qed.

  (** THE TAIL: from the note's entry + 0x4560 (A1_callA.a1A_callwalkA's continuation) at the opened invariant, the
      output's bytes in sc_out's block, the destLen local = |out| with its shadow byte cleared and the rest of the
      locals as the split left them, to the walk's post at the clamp entry *)
  Lemma a1A_tailA : forall (F : actxA) (RNG0 RNG : footprint) (m00 m : mem) (d00 d : DS) (s : PStateA) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (lvl n rcv K : Z) (out : list Z) (p2 : aptrA) (A2 : Z)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (FR : bvmap 5 word) (fc : bv 32)
      (y1 s0 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> fpk (ac_L F) RNG0 RNG ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    (* target_run's frame (the contract's cells), the locals but destLen, destLen = |out|, its shadow byte cleared *)
    cells_size fsv = 104%nat ->
    rw_cells psegs m (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) ->
    A_inllwA.loc_restA (ac_fr F) 0 8 0 m ->
    rw_cells psegs m (ac_fr F + 32) [C8 (wz (zlength out))] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)] ->
    presFA AI F (winArmA F) m00 m ->
    (* the output: in sc_out's block, the pointer cell *)
    In (p2, A2, 16400) LA -> rw_cells psegs m AddrA.d_sc_out [C8 (wz (A2 + 16))] ->
    bytes_at psegs m (A2 + 16) (to_bytes out) -> Forall (fun b => 0 <= b < 256) out -> zlength out <= 16384 ->
    -2^31 <= rcv < 2^31 -> -2^31 <= lvl < 2^31 -> 0 <= n < 2^31 ->
    (* the model *)
    dinv d -> mf K d00 d -> 0 <= K -> 239 * (K + 2) <= ARM_OUT_MAX -> d_out_bytes d + 478 < 2^63 ->
    0 < zlength (d_prog d) -> d_pc d <= d_fe d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> frm0 fc ->
    implMDA RNG (A1_modelA.a1A_tailM RESV lvl n rcv out (zlength out) d) s
      (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG0 1%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A)
         s0)
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               (wz n) (wz lvl) (wz rcv) (wz (Z.of_N 1)) (wz SHB) (wz (Z.shiftr (ac_fr F) 3 + SHB)) x24 (wz (V_A F + 576))
               (wz (V_A F)) (wz (V_A F + 192)) x28 x29 x30 x31)
          FR (wz A1_segA.A_A1_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m d00 d s c LA LBL errv lvl n rcv K out p2 A2 T X hv sn st h2 fsv FR fc
           y1 s0 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x28 x29 x30 x31
           AOK ESP FP FPLE MO FSV FRC REST DL SH PR0 IN2 SCO OUTB OUTR OUTL RCR LVR NR DI MF K0 KB OB PLP PCFE ARS FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ).
    destruct (a1_geomA F AOK ESP) as (AMB & FSH & SHR & FBL & S1R).
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    assert (S0 : 0 <= ac_s1 F) by (clear - S1R; lia).
    assert (S1H : ac_s1 F + 704 <= 2 ^ 47) by (clear - S1R; lia).
    set (frame := aframe_cells (ac_fr F) T X hv sn st h2 fsv) in *.
    assert (FSZ : Z.of_nat (cells_size frame) = 704)
      by (subst frame; rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    (* ---- sc_out's block: a live heap block, apart from the fake region (HEAPFK) and from target_run's fake frame ---- *)
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B2K, B2T. cbn [fst snd] in B2K, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B2K.
    assert (B2L : AddrA.img_hi <= A2 /\ A2 + 16400 <= ATOP) by (clear - B2K AL; lia).
    pose proof (In_LBa_l F LA LBL (p2, A2, 16400) IN2L) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
    pose proof (HEAPFK _ _ _ _ _ _ _ _ HP IN2B) as FK2.
    pose proof (In_LBa_fk F LA LBL _ INF) as INVF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INVF IN2B
                  ltac:(discriminate)) as DV2.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size fst snd] in DV2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & FKL1 & FKL2).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INVF) as (VB0 & _ & VBB).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size fst snd] in VB0, VBB.
    assert (DL0' : 0 <= zlength out) by (zl1t; lia).
    assert (OLe : Z.of_nat (length out) <= 16384) by (zl1t; lia).
    (* what the notes' write set leaves alone: image cells apart from stdout's FILE and buffer; the output's bytes *)
    assert (NWD : forall A0 n0, AddrA.img_lo <= A0 -> A0 + n0 <= AddrA.img_hi -> 0 <= n0 ->
                    A0 + n0 <= RSTDOUT \/ RSTDOUT + 232 <= A0 -> A0 + n0 <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A0 ->
                    disjoint_from (A_nsiteS.noteWA F (ac_s1 F)) A0 n0).
    { intros A0 n0 H1 H2 H3 H4 H5.
      unfold A_nsiteS.noteWA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ.
      cbn [disjoint_from]. rewrite !shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, SHB, V_A, A_V_OFF in *.
      clear - H1 H2 H3 H4 H5 FKL1 FKL2 VB0 AL AH ALO ALS S1R. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (NWB : disjoint_from (A_nsiteS.noteWA F (ac_s1 F)) (A2 + 16) (Z.of_nat (length out))).
    { unfold A_nsiteS.noteWA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
      cbn [disjoint_from]. rewrite !shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, SHB, V_A, A_V_OFF, A_V_SIZE in *.
      clear - FK2 B2K B2L OLe DV2 VB0 FKL1 FKL2 AL AH ALO ALS AAB AB47 FS S1R.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    (* ==== a1A_s6: a0 = V ; a1 = the format ; a2 = the level ; a3 = n ; jal dsl_note ==== *)
    unfold A1_modelA.a1A_tailM.
    apply A_zallocA.implMDA_prefix.
    eapply (A1_segA.a1A_s6 FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m (wz n) (wz lvl)).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* ==== the note "compress lvl=%d in=%lu" (NOTE) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NOTE F RNG d s m c LA LBL errv OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_compress_lvl
                (A1_modelA.a1A_line1 lvl n)
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i lvl;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu n]
                A1_segA.A_FMT_compressA (ac_s1 F) []);
        [ exact AOKs | exact FP | exact MO | exact SMF0 | exact SMF3
        | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; lia
        | vm_compute; reflexivity
        | cbn [A_nsiteS.args_staticA app]; refine (conj _ (conj _ I)); cbn [A_nsiteS.arg_staticA];
          [ split; [exact LVR| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply A_copyTA.mod64_mod32CT]
          | split; [lia| rewrite unsigned_lit by lia; reflexivity] ]
        | unfold A1_modelA.a1A_line1, nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zlines12.zline_compress;
          lia
        | vm_compute; reflexivity
        | exact (proj1 (a1_line1_okA lvl n)) | exact (proj2 (a1_line1_okA lvl n))
        | lia | exact FRM ]. }
    cbv beta. intros [[] d6] sN6 RNG6 ms6 [FPLE6 NP6].
    destruct NP6 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR6 & fc6 & m6 & -> & FRM6
                     & ED6 & MO6 & PR56 & MU56 & WM56 & KP56).
    cbn [snd] in ED6, MO6 |- *. subst d6.
    set (l1 := A1_modelA.a1A_line1 lvl n) in *.
    change (A_nsiteS.vnote_dA true l1 d) with (vnote_d true l1 d) in *.
    set (d6 := vnote_d true l1 d) in *.
    destruct (a1_line1_okA lvl n) as [LL1 LB1]. fold l1 in LL1, LB1.
    assert (MF6 : mf (K + 1) d00 d6).
    { eapply mf_trans; [exact MF| exact (vnote_d_mf true l1 d ltac:(zl1t; lia) PCFE)| lia| lia]. }
    assert (DI6 : dinv d6) by exact (vnote_d_dinv true l1 d ltac:(zl1t; lia) ltac:(lia) DI).
    pose proof (ArmKitM1A.vnote_d_pcfe true l1 d) as (P6e & F6e & O6e).
    change (vnote_d true l1 d) with d6 in P6e, F6e, O6e.
    assert (PC6 : d_pc d6 <= d_fe d6) by (rewrite P6e, F6e; exact PCFE).
    assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (rewrite O6e; zl1t; lia).
    assert (FPLE06 : fpk (ac_L F) RNG0 RNG6)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE| exact FPLE6]).
    assert (FP6 : fpA F RNG6) by exact (AFpZoneA.fpA_fpk AI F RNG RNG6 RNG _ _ m AOKs HP FPLE6 FP).
    destruct (a1_rngsA F RNG6 AOK ESP FP6) as (RDL6 & RSH6 & R192_6 & R448_6 & RIMG6).
    (* ---- at m6: the locals (the note keeps the callers' frames), target_run's frame (at or above sp), sc_out's
            pointer and the output (outside the note's write set) ---- *)
    assert (KX56 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                     m6 (Mem.wa a) = m (Mem.wa a))
      by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m m6 a AOKs PR56 Ha)).
    assert (REST6 : A_inllwA.loc_restA (ac_fr F) 0 8 0 m6)
      by exact (A_inllwA.loc_rest_keepVA AI F 0 8 0 m m6 AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) PR56 REST).
    assert (DL6 : rw_cells psegs m6 (ac_fr F + 32) [C8 (wz (zlength out))]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact DL|]. intros a Ha. apply KX56. left. cbn in Ha. lia. }
    assert (SH6 : rw_cells psegs m6 (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SH|]. intros a Ha. apply KX56. right. cbn in Ha. lia. }
    assert (FRC6 : rw_cells psegs m6 (ac_s1 F) frame).
    { eapply A_hsiteA.rw_cells_agreeA; [exact FRC|]. intros a Ha. rewrite FSZ in Ha. apply KP56. clear - Ha S1R. lia. }
    assert (SCO6 : rw_cells psegs m6 AddrA.d_sc_out [C8 (wz (A2 + 16))]).
    { eapply rw_cells_transport; [exact SCO| exact MU56| exact WM56|]. apply NWD; cbn; lia. }
    assert (OUT6 : bytes_at psegs m6 (A2 + 16) (to_bytes out)).
    { eapply bytes_at_transport; [exact OUTB| exact MU56|]. unfold to_bytes; rewrite length_map. exact NWB. }
    assert (PR06 : presFA AI F (winArmA F) m00 m6).
    { eapply (ASpPres.presFA_trans AI F); [exact PR0|].
      eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR56| exact WVA]. }
    pose proof MO6 as (_ & _ & _ & _ & _ & HP6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI6 & _).
    fold (LBa F LA LBL) in HP6.
    assert (C192_6 : rw_cells psegs m6 (ac_s1 F + 208) [C8 (wz (ac_fr F + 32))])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m6 26%nat ltac:(lia) FRC6).
    assert (C448_6 : rw_cells psegs m6 (ac_s1 F + 472) [C8 (wz A1_segA.A_A1_P51C)])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m6 59%nat ltac:(lia) FRC6).
    (* ==== a1A_s7: rc <> 0 -> + 0x45c4 | (rc = 0, dlen <= 16384) dsl_report(V, "  out", 0, sc_out, dlen) ==== *)
    apply A_zallocA.implMDA_prefix.
    eapply (A1_segA.a1A_s7 FR6 fc6 (ac_s1 F) (V_A F) (ac_fr F) _ RNG6 m6 rcv (zlength out) (A2 + 16));
      [ exact RCR | clear - DL0' OUTL; lia | clear - B2L AH; lia | exact AMB | exact S0 | exact S1H
      | exact DL6 | exact C192_6 | exact C448_6 | exact (proj1 SCO6)
      | exact RDL6 | exact R192_6 | exact R448_6 | exact RIMG6 | | ].
    - (* ======== rc <> Z_OK: the note "  rc=%d dlen=%lu", back at + 0x45e0, the end ======== *)
      intros z10 z14 RF'.
      assert (RN : rcv <> 0) by (destruct RF' as [X0|X0]; [exact X0| exfalso; clear - X0 OUTL; lia]).
      eapply (A1_segA.a1A_s9 FR6 fc6 (ac_s1 F) (V_A F) (ac_fr F) _ RNG6 m6 (zlength out) (wz rcv));
        [ clear - DL0' OUTL; lia | exact AMB | exact S0 | exact S1H | exact DL6 | exact C192_6 | exact RDL6 | exact R192_6 |].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      replace ((rcv =? Z_OK) && (zlength out <=? Z.of_N SC_OUT))%bool with false
        by (symmetry; apply andb_false_intro1; apply Z.eqb_neq; exact RN).
      cbv beta iota.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NOTE F RNG6 d6 sN6 m6 _ LA LBL errv OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_rc
                  (A1_modelA.a1A_line2 rcv (zlength out))
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i rcv;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu (zlength out)]
                  A1_segA.A_FMT_compress_failA (ac_s1 F) []);
          [ exact AOKs | exact FP6 | exact MO6 | exact SMF0 | exact SMF3
          | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
          | clear - A32 ESPn; Z.div_mod_to_equations; lia
          | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [A_nsiteS.args_staticA app]; refine (conj _ (conj _ I)); cbn [A_nsiteS.arg_staticA];
            [ split; [exact RCR| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply A_copyTA.mod64_mod32CT]
            | split; [clear - DL0' OUTL; lia| rewrite unsigned_lit by (clear - DL0' OUTL; lia); reflexivity] ]
          | unfold A1_modelA.a1A_line2, nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zlines12.zline_rc_dlen;
            [exact RCR| clear - DL0' OUTL; lia]
          | vm_compute; reflexivity
          | exact (proj1 (a1_line2_okA rcv (zlength out))) | exact (proj2 (a1_line2_okA rcv (zlength out)))
          | exact OB6 | exact FRM6 ]. }
      cbv beta. intros [[] d7] s7' RNG7 ms7 [FPLE7 NP7].
      destruct NP7 as (r0 & r1 & r2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & r3 & r4 & r5 & r6 & FR7 & fc7 & m7 & -> & FRM7
                       & ED7 & MO7 & PR67 & MU67 & WM67 & KP67).
      cbn [snd] in ED7, MO7 |- *. subst d7.
      set (l2 := A1_modelA.a1A_line2 rcv (zlength out)) in *.
      change (A_nsiteS.vnote_dA true l2 d6) with (vnote_d true l2 d6) in *.
      destruct (a1_line2_okA rcv (zlength out)) as [LL2 LB2]. fold l2 in LL2, LB2.
      apply A_hsiteA.implMDA_retD'.
      replace (ret_pc (wz A1_segA.A_A1_X5E0)) with (wz A1_segA.A_A1_X5E0) by (apply bv_eq; vm_compute; reflexivity).
      assert (FPLE07 : fpk (ac_L F) RNG0 RNG7)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE06| exact FPLE7]).
      assert (FP7 : fpA F RNG7) by exact (AFpZoneA.fpA_fpk AI F RNG6 RNG7 RNG _ _ m AOKs HP FPLE7 FP6).
      assert (KX67 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                       m7 (Mem.wa a) = m6 (Mem.wa a))
        by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m6 m7 a AOKs PR67 Ha)).
      eapply (a1A_finA F RNG0 RNG7 m00 m7 d00 _ s7' _ LA LBL errv rcv (K + 2) (Z_to_bv 8 0) (wz (zlength out))
                T X hv sn st h2 fsv);
        [ exact AOK | exact ESP | exact FP7 | exact FPLE07 | exact MO7 | exact FSV
        | eapply A_hsiteA.rw_cells_agreeA; [exact FRC6|]; intros a Ha; rewrite FSZ in Ha; apply KP67; clear - Ha S1R; lia
        | exact (A_inllwA.loc_rest_keepVA AI F 0 8 0 m6 m7 AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) PR67 REST6)
        | eapply A_hsiteA.rw_cells_agreeA; [exact DL6|]; intros a Ha; apply KX67; left; cbn in Ha; lia
        | eapply A_hsiteA.rw_cells_agreeA; [exact SH6|]; intros a Ha; apply KX67; right; cbn in Ha; lia
        | eapply (ASpPres.presFA_trans AI F); [exact PR06|];
          eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR67| exact WVA]
        | exact RCR | exact FRM7
        | exact (vnote_d_dinv true l2 d6 ltac:(zl1t; lia) OB6 DI6)
        | replace (K + 2) with (K + 1 + 1) by lia;
          eapply mf_trans; [exact MF6| exact (vnote_d_mf true l2 d6 ltac:(zl1t; lia) PC6)| lia| lia]
        | exact KB ].
    - (* ======== rc = Z_OK, dlen <= SC_OUT: dsl_report "  out", keep(V, K_ZBUF, sc_out, dlen), the end ======== *)
      intros R0 DLE. subst rcv. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      replace ((0 =? Z_OK) && (zlength out <=? Z.of_N SC_OUT))%bool with true
        by (symmetry; apply andb_true_intro; split; [reflexivity| apply Z.leb_le; change (Z.of_N SC_OUT) with 16384; exact DLE]).
      cbv beta iota.
      (* the output's slice as dsl_report takes it *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p2 A2 16400 HP6 IN2B)
        as (_ & (_ & _ & _ & A216) & _).
      assert (SA1 : A2 <= A2 + 16) by lia.
      assert (SA2 : (A2 + 16) mod 8 = 0) by (clear - A216; Z.div_mod_to_equations; lia).
      assert (SA4 : A2 + 16 + zlength out <= A2 + 16400) by (clear - OUTL; lia).
      assert (SA5 : A2 + 16 + 8 <= A2 + 16400) by lia.
      destruct (slice_any1A _ _ _ _ m6 _ _ _ (A2 + 16) (zlength out) HP6 IN2B SA1 SA2 DL0' SA4 SA5) as (SZo & Ro & Ros).
      (* ==== dsl_report(V, "  out", 0, sc_out, dlen) (REPORT) ==== *)
      apply A_hsiteA.implMDA_bindD_cps. apply A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (REPORT F RNG6 d6 sN6 m6 _ LA LBL errv (DslBytes.s "  out"%string) out A1_segA.A_W_compressA (A2 + 16) 0
                  (ac_s1 F) (wz 0));
          [ exact AOKs | exact FP6 | exact MO6 | exact SMF0 | exact SMF3
          | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; lia
          | clear - ESPn; lia
          | clear - A32 ESPn; Z.div_mod_to_equations; lia
          | vm_compute; reflexivity
          | vm_compute; discriminate
          | lia
          | rewrite unsigned_lit by lia; reflexivity
          | exact OUTR
          | exact OUT6
          | intros _; exact SZo
          | clear - B2L; lia
          | clear - B2L AH OUTL; lia
          | left; clear - B2L S1R OUTL; lia
          | exact Ro
          | exact Ros
          | exact OB6
          | exact FRM6 ]. }
      cbv beta. intros [[] d7] s7' RNG7 ms7 [FPLE7 NP7].
      destruct NP7 as (r0 & r1 & r2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & r3 & r4 & r5 & r6 & FR7 & fc7 & m7 & -> & FRM7
                       & ED7 & MO7 & PR67 & MU67 & WM67 & KP67).
      cbn [snd] in ED7, MO7 |- *. subst d7.
      set (l2 := report_line (DslBytes.s "  out"%string) 0 out) in *.
      change (A_nsiteS.vnote_dA true l2 d6) with (vnote_d true l2 d6) in *.
      set (d7 := vnote_d true l2 d6) in *.
      pose proof (A_rsiteA.rpt_line_length (DslBytes.s "  out"%string) 0 out ltac:(vm_compute; discriminate)) as LL2.
      fold l2 in LL2.
      assert (MF7 : mf (K + 2) d00 d7).
      { replace (K + 2) with (K + 1 + 1) by lia.
        eapply mf_trans; [exact MF6| exact (vnote_d_mf true l2 d6 ltac:(zl1t; exact (proj2 LL2)) PC6)| lia| lia]. }
      assert (DI7 : dinv d7) by exact (vnote_d_dinv true l2 d6 ltac:(zl1t; exact (proj2 LL2)) OB6 DI6).
      pose proof (ArmKitM1A.vnote_d_pcfe true l2 d6) as (P7e & F7e & _).
      change (vnote_d true l2 d6) with d7 in P7e, F7e.
      assert (PC7 : d_pc d7 <= d_fe d7) by (rewrite P7e, F7e; exact PC6).
      assert (PG7 : d_prog d7 = d_prog d) by (rewrite (mf_prog _ _ _ MF7), (mf_prog _ _ _ MF); reflexivity).
      assert (FPLE07 : fpk (ac_L F) RNG0 RNG7)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE06| exact FPLE7]).
      assert (FP7 : fpA F RNG7) by exact (AFpZoneA.fpA_fpk AI F RNG6 RNG7 RNG _ _ m AOKs HP FPLE7 FP6).
      destruct (a1_rngsA F RNG7 AOK ESP FP7) as (RDL7 & RSH7 & R192_7 & R448_7 & RIMG7).
      (* ---- at m7: the locals, the frame, sc_out's pointer, the output ---- *)
      assert (KX67 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                       m7 (Mem.wa a) = m6 (Mem.wa a))
        by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m6 m7 a AOKs PR67 Ha)).
      assert (REST7 : A_inllwA.loc_restA (ac_fr F) 0 8 0 m7)
        by exact (A_inllwA.loc_rest_keepVA AI F 0 8 0 m6 m7 AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) PR67 REST6).
      assert (DL7 : rw_cells psegs m7 (ac_fr F + 32) [C8 (wz (zlength out))]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact DL6|]. intros a Ha. apply KX67. left. cbn in Ha. lia. }
      assert (SH7 : rw_cells psegs m7 (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact SH6|]. intros a Ha. apply KX67. right. cbn in Ha. lia. }
      assert (FRC7 : rw_cells psegs m7 (ac_s1 F) frame).
      { eapply A_hsiteA.rw_cells_agreeA; [exact FRC6|]. intros a Ha. rewrite FSZ in Ha. apply KP67. clear - Ha S1R. lia. }
      assert (SCO7 : rw_cells psegs m7 AddrA.d_sc_out [C8 (wz (A2 + 16))]).
      { eapply rw_cells_transport; [exact SCO6| exact MU67| exact WM67|]. apply NWD; cbn; lia. }
      assert (OUT7 : bytes_at psegs m7 (A2 + 16) (to_bytes out)).
      { eapply bytes_at_transport; [exact OUT6| exact MU67|]. unfold to_bytes; rewrite length_map. exact NWB. }
      assert (C192_7 : rw_cells psegs m7 (ac_s1 F + 208) [C8 (wz (ac_fr F + 32))])
        by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m7 26%nat ltac:(lia) FRC7).
      (* ==== a1A_s8: keep's arguments ==== *)
      apply A_zallocA.implMDA_prefix.
      eapply (A1_segA.a1A_s8 FR7 fc7 (ac_s1 F) (V_A F) (ac_fr F) _ RNG7 m7 (zlength out) (A2 + 16));
        [ clear - DL0' OUTL; lia | clear - B2L AH; lia | exact AMB | exact S0 | exact S1H | exact DL7 | exact C192_7
        | exact (proj1 SCO7) | exact RDL7 | exact R192_7 | exact RIMG7 |].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      (* ==== keep(V, K_ZBUF, sc_out, dlen) (KEEP) ==== *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (KEEP F RNG7 d7 s7' m7 _ LA LBL errv K_ZBUF out (A2 + 16) (p2, A2, 16400) (ac_s1 F) frame);
          [ exact AOKs | exact FP7 | exact MO7 | exact DI7 | rewrite PG7; exact PLP | exact PC7 | exact ARS | exact FRC7
          | rewrite FSZ; clear - ESPn; lia
          | clear - ESPn; lia
          | clear - A32 ESPn; Z.div_mod_to_equations; lia
          | unfold KILL_STACK_A, ARM_STACK_A in *; lia
          | right; reflexivity
          | exact OUTR
          | clear - DL0' OUTL; lia
          | exact OUT7
          | exact IN2L
          | unfold ab3_addr; cbn [fst snd]; lia
          | unfold ab3_addr, ab3_size; cbn [fst snd]; clear - OUTL; lia
          | unfold A1_segA.A_A1_RET_KEEP; rewrite unsigned_lit by (cbn; lia); reflexivity
          | exact FRM7 ]. }
      cbv beta. intros [[] d8] sN8 RNG8 ms8 [FPLE8 KP8]. cbv beta iota delta [A_ksiteS.keepA_postA] in KP8.
      destruct KP8 as (ra8 & t08 & t18 & t28 & a08 & a18 & a28 & a38 & a48 & a58 & a68 & a78 & t38 & t48 & t58 & t68 & FR8 & fc8
                       & m8 & c8 & -> & FRM8 & MC8 & FRC8 & PR78 & DI8 & MF78 & WR8).
      cbn [snd] in MC8, DI8, MF78 |- *.
      (* ==== ret (rc_okZ 0): a1A_s8r (j + 0x45e0), the end ==== *)
      apply A_hsiteA.implMDA_retD'.
      eapply (A1_segA.a1A_s8r FR8 fc8 (ac_s1 F) (V_A F) (ac_fr F) _ RNG8 m8).
      destruct (proj1 (MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG8 d8 sN8 m8 c8) MC8) as (LA8 & LBL8 & errv8 & MO8).
      assert (FPLE08 : fpk (ac_L F) RNG0 RNG8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE07| exact FPLE8]).
      assert (FP8 : fpA F RNG8) by exact (AFpZoneA.fpA_fpk AI F RNG7 RNG8 RNG _ _ m AOKs HP FPLE8 FP7).
      assert (KX78 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                       m8 (Mem.wa a) = m7 (Mem.wa a))
        by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m7 m8 a AOKs PR78 Ha)).
      eapply (a1A_finA F RNG0 RNG8 m00 m8 d00 d8 sN8 c8 LA8 LBL8 errv8 0 (K + 2) (Z_to_bv 8 0) (wz (zlength out))
                T X hv sn st h2 fsv);
        [ exact AOK | exact ESP | exact FP8 | exact FPLE08 | exact MO8 | exact FSV | exact FRC8
        | exact (A_inllwA.loc_rest_keepVA AI F 0 8 0 m7 m8 AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) PR78 REST7)
        | eapply A_hsiteA.rw_cells_agreeA; [exact DL7|]; intros a Ha; apply KX78; left; cbn in Ha; lia
        | eapply A_hsiteA.rw_cells_agreeA; [exact SH7|]; intros a Ha; apply KX78; right; cbn in Ha; lia
        | eapply (ASpPres.presFA_trans AI F); [exact PR06|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR67| exact WVA]|];
          eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR78| exact WVA]
        | lia | exact FRM8 | exact DI8
        | replace (K + 2) with (K + 2 + 0) by lia;
          eapply mf_trans; [exact MF7| exact (A_libfullA.mf_of_mfA8 _ _ _ MF78)| lia| lia]
        | exact KB ].
  Qed.
End A1TailA.
