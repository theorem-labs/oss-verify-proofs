(* EDITION 2 (                    , SUPERSEDES edition 1         , which       l0bj places; ADDITIVE): the granted
   post also names [mem_inv psegs m1] (the memory after the flag's spill), which the site had (it fed PRE1) and the
   arm's top needs to re-close its phase invariant at m1 (A8_defhdrA.atZ8A). Nothing else changed.
                        (          , row A_A08): THE r2 PORT of D17b/DUA/Tr2/Sp/A8_zaA.v, ARM 8's INLINED dsl_zalloc(80) FOR
   THE gz_header, WHOLE, as one statement of the model's dsl_zalloc, on the r2 ASan pin. Symbol plus offset only.
   ROUTE: the 11-15 Orig/DUA/Sp/A8_zaA.v r0 (      ) through           's relabel e9 (        ); the proof's lines are
   kept, at the r2 segments of A8_segA (this text's own segment lemmas a8A_cap / a8A_mal / a8A_link) and r2's
   A_zinlA (         , the 11-15 statements). WHAT DIFFERS FROM 11-15:
   - V in s10 and s6 = the shadow base (ArmStmtA.arm_regsA), so the site's register file has (wz vA) at s10, (wz SHB)
     at s6, and s11 free; the link reads &V.arena from the frame's word 496 (11-15: 472) and no shadow base word.
   - THE RESET FLAG's SPILL: r2's cap ends with `sd a3,248(s1)` (the flag, a caller-saved register, is kept across
     malloc and memset in the frame's scratch word 248), so the site's memory side starts at the memory m1 AFTER that
     store: [PRE1] gives A_zinlA's zinl_preA and target_run's record there (a top has them from its invariant over
     the one stored word), and the granted post names m1, the store (munch / wmono) and the stored word.
   - the refused cap goes to the shared tail's clamp + 0x5660 (A8_segA.A8_X; 11-15: the arm's end block).
   - vat_arena_liveA: A_copyZA's lemma (        D17b/DUA/Sp/A_copyZA.v l.67-81, word for word), a LOCAL COPY (   )
     while A_copyZA is unplaced. vat_nbitsA: 11-15's own. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a CalleeF6a ImplA ImplAKit Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA A_zinlA ASegKitA ShadowKitA A8_segA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation zgrantA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation rw_app := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app.

Section Za8A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Variable RESV : list (Z * Z).

  (** V's bit-reservoir count out of its record (offset 580) *)
  Lemma vat_nbitsA : forall (m : mem) (vA : Z) (v : vmc), VAT psegs m vA v ->
    rw_cells psegs m (vA + 580) [C4 (wz (mv_nbits v))].
  Proof.
    intros m vA v V. unfold VAT, vcells in V.
    pose proof (proj1 (rw_app psegs m vA (vcells_lo v) _) V) as [_ T].
    rewrite vcells_lo_size in T. change (Z.of_nat 192) with 192 in T.
    change (CB 384 (hbytes (mv_h v)) :: vcells_hi v) with ([CB 384 (hbytes (mv_h v))] ++ vcells_hi v) in T.
    pose proof (proj1 (rw_app psegs m (vA + 192) [CB 384 (hbytes (mv_h v))] (vcells_hi v)) T) as [_ T1].
    change (Z.of_nat (cells_size [CB 384 (hbytes (mv_h v))])) with 384 in T1.
    unfold vcells_hi in T1.
    pose proof (proj1 (rw_app psegs m (vA + 192 + 384) [C4 (wz (mv_bits v))]
                         [C4 (wz (mv_nbits v)); CB 64 (mv_scratch v)]) T1) as [_ T2].
    change (Z.of_nat (cells_size [C4 (wz (mv_bits v))])) with 4 in T2.
    pose proof (proj1 (rw_app psegs m (vA + 192 + 384 + 4) [C4 (wz (mv_nbits v))] [CB 64 (mv_scratch v)]) T2) as [T3 _].
    replace (vA + 192 + 384 + 4) with (vA + 580) in T3 by lia. exact T3.
  Qed.

  (** LOCAL COPY (   ) of         A_copyZA.vat_arena_liveA (l.67-81): V's arena and live words out of its record *)
  Lemma vat_arena_liveA : forall (m : mem) (vA : Z) (v : vmc), VAT psegs m vA v ->
    rw_cells psegs m (vA + 176) [C8 (wz (mv_arena v))] /\ rw_cells psegs m (vA + 184) [C8 (wz (mv_live v))].
  Proof.
    intros m vA v V. unfold VAT, vcells in V.
    pose proof (proj1 (rw_app psegs m vA (vcells_lo v) _) V) as [VLO _].
    pose proof (proj1 (rw_app psegs m vA (firstn 25 (vcells_lo v)) (skipn 25 (vcells_lo v))) VLO) as [_ T].
    change (Z.of_nat (cells_size (firstn 25 (vcells_lo v)))) with 176 in T.
    pose proof (proj1 (rw_app psegs m (vA + 176) [C8 (wz (mv_arena v))] [C8 (wz (mv_live v))]) T) as [T1 T2].
    change (Z.of_nat (cells_size [C8 (wz (mv_arena v))])) with 8 in T2.
    replace (vA + 176 + 8) with (vA + 184) in T2 by lia.
    split; [exact T1| exact T2].
  Qed.

  (** THE POST. [r] = the model's dsl_zalloc result: (false, d) with nothing changed and the machine at the clamp,
      or (true, the granted state) with A_zinlA's raw result FROM [m1] (the memory after the flag's spill to the
      frame's word 248) and the machine at flag 1 *)
  Definition za8_postA (L : alayout) (RNG : footprint) (S1 vA lo : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word)
      : bool * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      (4194304 < mv_live v + 96 /\ r = (false, d) /\ s' = s /\ RNG' = RNG
       /\ exists (y10 y11 y12 : word),
            ms' = MS (mkR x1 (wz S1) x3 (wz RATP_A) x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                          x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                     FR (wz A8_segA.A8_X) fc None m (seg_rom psegs))
      \/ (fp_le RNG RNG'
          /\ exists (p : aptrA) (A : Z) (m1 m' : mem) (pc : Z) (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
               r = (true, zgrantA d p 96)
               /\ munch [(S1 + 248, S1 + 256)] m m1 /\ wmono psegs m m1 /\ rw_cells psegs m1 (S1 + 248) [C8 x13]
               /\ mem_inv psegs m1   (* EDITION 2: the caller re-closes its invariant at m1 *)
               /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_rawA AI L RNG' S1 vA 80 lo v s s' LB m1 m' p A
               /\ ms' = MS (mkR ra (wz S1) x3 (wz RATP_A) t0 t1 t2 x8 (wz S1) (wz (mv_live v + 96)) (wz (mv_nbits v))
                                a2 a3 a4 a5 a6 a7 x18 x19 x20 (wz A) (wz SHB) x23 x24 x25 (wz vA) x27 t3 t4 t5 t6)
                           FR (wz pc) fc None m' (seg_rom psegs)
               /\ ((mv_nbits v = 0 /\ pc = A8_segA.A8_F1) \/ (mv_nbits v <> 0 /\ pc = A8_segA.A8_T1))).

  (** THE SITE: from A_zinlA's raw entry at the site's sp (= s1) at the entry memory [m] (the cap reads V there) and
      at every memory [m1] the flag's spill can leave ([PRE1], with target_run's record there), the frame words the
      site loads (the cap constant at 264, the address of V.arena at 496), the spill's word 248, and the trace's
      row (A_zinlA.zinl_unwA's premises) *)
  Lemma za8_siteA : forall (L : alayout) (RNG : footprint) (S1 vA lo : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32) (w248 : word)
      (x1 x3 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA AI L RNG S1 vA 80 lo v d s LB m ->
    (forall m1 : mem, munch [(S1 + 248, S1 + 256)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
       rw_cells psegs m1 (S1 + 248) [C8 x13] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA AI L RNG S1 vA 80 lo v d s LB m1
       /\ trrec_okA L m1 S1 (bv_unsigned x8)) ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> S1 + 672 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    0 <= mv_nbits v < 2 ^ 31 ->
    rw_cells psegs m (S1 + 264) [C8 (wz A8_segA.A8_CAPC)] ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    rw_cells psegs m (S1 + 248) [C8 w248] ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC :: A8_segA.A8_RET_MAL
          :: (if bv_unsigned x8 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L
              then [A_MAIN_TR_RA] else []))
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N 80) d) s
      (za8_postA L RNG S1 vA lo v d s LB m FR fc x1 x3 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25
         x27 x28 x29 x30 x31)
      (MS (mkR x1 (wz S1) x3 (wz RATP_A) x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz A8_segA.A8_Z) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE PRE1 S0 S1H S1T NBR C264 C496 C248 UTR RV.
    pose proof PRE as (V & WF & AL & LIVE & LR & NR & HA & VF & VR & MI & ST & LOA & LOS & SP16 & STOP & RT & SZV & SZS
                       & FSTK & FIMG & FV & FVS).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (RM2 : 4096 <= A8_segA.A8_RET_MAL < 2 ^ 64
                  /\ A8_segA.A8_RET_MAL <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC)
      by (unfold A8_segA.A8_RET_MAL, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; cbn; lia).
    pose proof RM2 as (RM0 & RMP).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (VB : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in VR; lia).
    assert (R264 : rng RNG (S1 + 264) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    assert (R248 : rng RNG (S1 + 248) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    (* the model's head: getD, then the two caps *)
    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_getD.
    cbv beta zeta.
    destruct (N.ltb_spec 65536 (Z.to_N 80)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 80))) as [LBIG|LOK].
    - (* ======== the live cap refuses: nothing is written ; the clamp ======== *)
      assert (GT : 4194304 < mv_live v + 96).
      { apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
      cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (A8_segA.a8A_cap FR fc S1 vA _ RNG m v w248);
        [ exact V | exact VR | exact FV | lia | exact S0 | exact S1H | exact MI | exact C264 | exact R264
        | exact C248 | exact R248 | | ].
      + intros _ y10 y11 y12.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_retD.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        unfold za8_postA. left.
        split; [exact GT|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        exists y10, y11, y12. reflexivity.
      + intros LE0. exfalso. lia.
    - (* ======== granted ======== *)
      assert (LOK2 : mv_live v + 96 <= 4194304).
      { apply N2Z.inj_le in LOK. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia. cbn in LOK. lia. }
      cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (A8_segA.a8A_cap FR fc S1 vA _ RNG m v w248);
        [ exact V | exact VR | exact FV | lia | exact S0 | exact S1H | exact MI | exact C264 | exact R264
        | exact C248 | exact R248 | | ].
      { intros GT0 y10 y11 y12. exfalso. lia. }
      intros _ y11 y12 m1 MU1 WM1 MI1 C248'.
      (* ---- the site's memory side starts at m1, after the flag's spill ---- *)
      destruct (PRE1 m1 MU1 WM1 MI1 C248') as (PREm & TR).
      clear V WF AL LIVE LR NR HA VF VR MI ST LOA LOS SP16 STOP RT SZV SZS FSTK FIMG FV FVS.
      pose proof PREm as (V & WF & AL & LIVE & LR & NR & HA & VF & VR & MI & ST & LOA & LOS & SP16 & STOP & RT & SZV & SZS
                          & FSTK & FIMG & FV & FVS).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOS.
      assert (C496m1 : rw_cells psegs m1 (S1 + 496) [C8 (wz (vA + 176))]).
      { eapply ShadowKitA.rw_cells_munch; [exact C496| exact MU1|]. intros x Hx. cbn in Hx. cbn [outside]. lia. }
      (* the unwinder's premise of the malloc call *)
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_unwA L RNG m1 S1 lo A8_segA.A8_RET_MAL x8
                  ltac:(lia) ltac:(lia) TR FSTK UTR) as (S0NE & tr & UNW).
      eapply ASegKitA.aef_malloc_jmpS.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
      change (Z.of_N (16 + Z.to_N 80)) with 96.
      (* malloc(96), through the heap interface *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_liftP_bind RNG (amallocD RESV 96) _ d s
                (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                   match r with
                   | Some p => psa_so s' = psa_so s
                       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
                            (wz A8_segA.A8_RET_MAL) (wz S1) x3 (wz RATP_A) x8 (wz S1) x18 x19 x20 x21 (wz SHB) x23 x24 x25
                            (wz vA) x27 FR fc (psa_m s) LB 96 lo m1 (psa_m s', Some p) RNG' ms'
                   | None => False
                   end)).
      { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_amalloc.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
        - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_malloc AI L RNG
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m s) LB 96 lo tr RESV);
            rewrite ?unsigned_lit by lia;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX.
          all: first [ exact HA | exact MI | exact ST | exact RV | exact LOA | exact UNW | exact S0NE | exact SP16
                     | exact RMP | reflexivity
                     | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia])
                     | lia ].
        - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
      (* after malloc: the new block A of 96 bytes *)
      intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction].
      destruct HQ1 as (SOE & LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                       & EMS & MI2 & ST2 & HPR & RR).
      subst ms'. cbn [snd fst] in RR. destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0'.
      cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_modify_ret.
      change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI2, ST2, BLK.
      rewrite unsigned_lit in HPR, ST2 by lia.
      assert (MAL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA AI L RNG RNG' S1 80 lo s s' LB m1 m2 p A).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA.
        split; [exact LE|]. split; [exact SOE|]. split; [exact MI2|]. split; [exact ST2|].
        split; [exact HPR|]. split; [exact BR|]. split; [exact HA2|]. split; [exists junk2; exact BLK|].
        split; [exact RA| exact RAS]. }
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA_ok AI L RNG RNG' S1 vA 80 lo v d s s' LB m1
                  m2 p A PREm MAL) as (AR & MP).
      eapply (A8_segA.a8A_mal FR fc S1 vA _ RNG' m2 A); [lia | intros E; exfalso; lia | intros _].
      (* __asan_memset(A, 0, 96): mmap-port's footprint contract *)
      destruct MP as (MP1 & MP2 & MP3 & MP4 & MP5 & MP6 & MP7 & MP8 & MP9 & MP10 & MP11 & MP12 & MP13 & MP14 & MP15 & MP16
                      & MP17).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
      { eapply (MSETF RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m2 A 0 96);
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
      assert (MSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA S1 A (16 + 80) m2 m3).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA.
        split; [exact FL|]. split; [exact AG|]. split; [exact SZ3|]. split; [exact GR| exact MI3]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA_ok AI L RNG RNG' S1 vA 80 lo v d s s' LB
                    m1 m2 m3 p A PREm MAL MSET) as LP.
      destruct LP as (V3 & MI3' & ST3 & SZV3 & BZ & SAZ & A0 & A16 & ALOB & BV & SB1 & SB2 & SH0 & SHLO & RA3 & RSA3 & RV3
                      & RVS3 & FRK).
      pose proof (vat_arena_liveA m3 vA v V3) as (CVA3 & CVL3).
      pose proof (vat_nbitsA m3 vA v V3) as CNB3.
      (* the block's two header words, its two shadow bytes *)
      pose proof (proj1 (rw_app psegs m3 A [C8 (wz 0)] _) BZ) as [BZ0 BZr].
      change (Z.of_nat (cells_size [C8 (wz 0)])) with 8 in BZr.
      pose proof (proj1 (rw_app psegs m3 (A + 8) [C8 (wz 0)] _) BZr) as [BZ8 _].
      pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_app _ m3 (Z.shiftr A 3 + SHB)
                           [Z_to_bv 8 0] [Z_to_bv 8 0]) SAZ) as [SA0 SA1].
      change (Z.of_nat (length [Z_to_bv 8 0])) with 1 in SA1.
      assert (ESH : Z.shiftr (A + 8) 3 = Z.shiftr A 3 + 1).
      { replace (A + 8) with (A + 8 * 1) by lia. apply shr3_add; [clear - A16; Z.div_mod_to_equations; lia| lia| lia]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
      assert (R496 : rng RNG' (S1 + 496) 8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]).
      assert (C496' : rw_cells psegs m3 (S1 + 496) [C8 (wz (vA + 176))])
        by (apply (FRK _ _ C496m1); [lia| change (Z.of_nat (cells_size [C8 (wz (vA + 176))])) with 8; lia]).
      assert (AMR : amem_rng A 96).
      { pose proof BR as (BK & _ & _ & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
        unfold amem_rng, SHB, HIGHMEM_LO. destruct BK as [[B1 B2]|[B1 B2]]; [left| right]; lia. }
      (*       the premises one sentence each (one bracket list took 1.79 s user in round aw4) *)
      eapply (A8_segA.a8A_link FR fc S1 vA _ RNG' m3 A (mv_live v) (mv_nbits v) (wz (mv_arena v)) (wz 0) (wz 0)).
      1: exact AMR. 1: lia. 1: exact NBR. 1: exact S0. 1: lia. 1: lia. 1: lia. 1: exact MI3'. 1: lia.
      1: exact SA0.
      1: (rewrite ESH; replace (Z.shiftr A 3 + 1 + SHB) with (Z.shiftr A 3 + SHB + 1) by lia; exact SA1).
      1: exact C496'. 1: exact CVA3. 1: exact CVL3. 1: exact CNB3. 1: exact BZ0. 1: exact BZ8.
      1: (unfold VSIZE in BV; lia).
      1: (unfold VSIZE in BV; lia).
      1: (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| lia| lia]).
      1: (rewrite ESH; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| lia| lia]).
      1: exact R496.
      1: (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RV3| unfold VSIZE; lia| unfold VSIZE; lia]).
      1: (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RV3| unfold VSIZE; lia| unfold VSIZE; lia]).
      1: (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RV3| unfold VSIZE; lia| unfold VSIZE; lia]).
      1: (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA3| lia| lia]).
      1: (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA3| lia| lia]).
      all: intros NB m' MU WM MI' HC0 HC8 HCV0 HCV8;
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done;
        assert (LINK : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA vA 80 v A m3 m')
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA;
              split; [exact MU|]; split; [exact WM|]; split; [exact MI'|]; split;
              [ apply (proj2 (rw_app psegs m' A [C8 (wz (mv_arena v))] [C8 (wz (16 + 80))]));
                split; [exact HC0| change (Z.of_nat (cells_size [C8 (wz (mv_arena v))])) with 8; exact HC8]
              | apply (proj2 (rw_app psegs m' (vA + 176) [C8 (wz A)] [C8 (wz (mv_live v + (16 + 80)))]));
                split; [exact HCV0|]; change (Z.of_nat (cells_size [C8 (wz A)])) with 8;
                replace (vA + 176 + 8) with (vA + 184) by lia; exact HCV8 ]);
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA_ok AI L RNG RNG' S1 vA 80 lo v d s s'
                      LB m1 m2 m3 m' p A PREm MAL MSET LINK LOK2) as RAW;
        unfold za8_postA; cbv beta; right;
        (split; [exact LE|]);
        exists p, A, m1, m'; do 15 eexists;
        (split; [reflexivity|]); (split; [exact MU1|]); (split; [exact WM1|]); (split; [exact C248'|]);
        (split; [exact MI1|]);
        (split; [exact RAW|]); (split; [reflexivity|]).
      + left. split; [exact NB| reflexivity].
      + right. split; [exact NB| reflexivity].
  Qed.
End Za8A.
