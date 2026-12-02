(*        (                ),            (G2, the ASan ORIGINAL image; arm 18 [inf_header], MINE). UNREAD. Nothing
   is called proved. DRAFT r1.
   Orig/DUA/Sp/A18_zaA.v: ARM 18's FIRST INLINED dsl_zalloc(80), FOR THE gz_header NODE, WHOLE, as one statement of
   the model's dsl_zalloc: from target_run + 0x151c (A18_segA.A18_CAP) to
   - the arm's last instruction + 0x58e4 when the live cap refuses (nothing written; the model's (false, d)), or
   - the first inlined byte read + 0x15bc (A18_segA.A18_R1) with the 96-byte node granted, zeroed and linked (the
     model's (true, zgrantA d p 96)); s8 = the node (THE SHADOW BASE IS OVERWRITTEN), s2 = the stream; a0 = V's
     cursor and a2 = the program's end (the link is fused with the first read's loads).
   THE PATH (      's Orig/DUA/Sp/A8_zaA.za8_siteA with arm 18's pieces): a18A_cap (the live cap) ; the one jump to
   the interceptor's trampoline (                        ) ; malloc(96) through the heap interface (AI_malloc, the
   unwinder's premise by A_zinlA.zinl_unwA) ; a18A_mal1 (the NULL test, memset's arguments) ; __asan_memset (MSETF) ;
   a18A_link1 (the link's four stores behind their two shadow checks, the shadow base read from frame word 512).
   The memory side is       's A_zinlA raw layer, cited: this text states no memory fact of its own.
   ONE PREMISE MORE THAN ARM 8's SITE: `vA + VSIZE <= S1 \/ S1 + 704 <= vA` (a18A_link1 takes V's whole record and
   asks that it lie apart from target_run's frame; a top has it from A38_kitA.layout38A). ONE LESS: no premise on
   V.nbits (this link does not load it).
   WHAT CAME FROM "THE REFUSAL ENDED THE RUN": the two shadow checks of the link (a18A_link1 walks their report
   branches as not taken: the node's shadow bytes are zero after the memset). Nothing else.
   No watched word. *)
(*                     (row A_A18; r2 ASan pin         ): the e12 base (           relabel/e12 A18_zaA) moved onto
           's r2 walk Tr2/Sp/A18_segA (        ). r2's registers: V in s10, the shadow base in s6 for the whole of
   target_run (not loaded from a frame word: the site's entry has s6 = SHB, s8 is free), the stream copied to s5; the
   link reads ONE frame word, S1+496 = &V.arena (11-15: 472, and the shadow base at 512); the cap constant at S1+264 is
   ASpFrame.A_ZCAP_80. a18A_link1 asks 2^32 <= S1, from zinl_preA's ATOP + 4096 <= lo <= S1 - ZINL_STACK_A. The
   model side (A_zinlA's raw layer, the two caps, malloc, memset) is unchanged. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA A_zinlA A_copyZA ASegKitA A18_segA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ASpFrame.                               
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

Section Za18A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Variable RESV : list (Z * Z).

  (** THE POST. [r] = the model's dsl_zalloc result: (false, d) with nothing changed and the machine at the arm's
      last instruction (s2 = the entry's a0), or (true, the granted state) with A_zinlA's raw result and the machine
      at the first byte read (s8 = the node, a0 = V's cursor, a2 = the program's end) *)
  Definition za18_postA (L : alayout) (RNG : footprint) (S1 vA lo : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word)
      : bool * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      (4194304 < mv_live v + 96 /\ r = (false, d) /\ s' = s /\ RNG' = RNG
       /\ exists (y10 y11 y12 : word),
            ms' = MS (mkR x1 (wz S1) x3 (wz RATP_A) x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                          x18 x19 x20 x10 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                     FR (wz A18_segA.A18_X) fc None m (seg_rom psegs))
      \/ (fp_le RNG RNG'
          /\ exists (p : aptrA) (A : Z) (m' : mem) (ra t0 t1 t2 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
               r = (true, zgrantA d p 96)
               /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_rawA AI L RNG' S1 vA 80 lo v s s' LB m m' p A
               /\ ms' = MS (mkR ra (wz S1) x3 (wz RATP_A) t0 t1 t2 x8 (wz S1) (wz (mv_pc v)) a1 (wz (mv_frame_end v))
                                a3 a4 a5 a6 a7 x18 x19 (wz A) x10 (wz SHB) x23 x24 x25 (wz vA) x27 t3 t4 t5 t6)
                           FR (wz A18_segA.A18_R1) fc None m' (seg_rom psegs)).

  (** THE SITE: from A_zinlA's raw entry at the site's sp (= s1), the two frame words the site loads (the cap
      constant at 264, the address of V.arena at 496), target_run's record at the site's memory and the trace's row
      (A_zinlA.zinl_unwA's premises); a0 = the stream's word (any), s6 = the shadow base, s10 = V *)
  Lemma za18_siteA : forall (L : alayout) (RNG : footprint) (S1 vA lo : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA AI L RNG S1 vA 80 lo v d s LB m ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> S1 + 672 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    rw_cells psegs m (S1 + 264) [C8 (wz ASpFrame.A_ZCAP_80)] ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    trrec_okA L m S1 (bv_unsigned x8) ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC :: A18_segA.A18_RET_MAL1
          :: (if bv_unsigned x8 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L
              then [A_MAIN_TR_RA] else []))
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N 80) d) s
      (za18_postA L RNG S1 vA lo v d s LB m FR fc x1 x3 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25
         x27 x28 x29 x30 x31)
      (MS (mkR x1 (wz S1) x3 (wz RATP_A) x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz A18_segA.A18_CAP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE S0 S1H S1T VFR C264 C496 TR UTR RV.
    pose proof PRE as (V & WF & AL & LIVE & LR & NR & HA & VF & VR & MI & ST & LOA & LOS & SP16 & STOP & RT & SZV & SZS
                       & FSTK & FIMG & FV & FVS).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (RM2 : 4096 <= A18_segA.A18_RET_MAL1 < 2 ^ 64
                  /\ A18_segA.A18_RET_MAL1 <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC)
      by (unfold A18_segA.A18_RET_MAL1, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; cbn; lia).
    pose proof RM2 as (RM0 & RMP).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (S1G : 2 ^ 32 <= S1) by lia.   (* r2 a18A_link1: the frame lies above ATOP + 4096 <= lo <= S1 *)
    assert (VB : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in VR; lia).
    assert (R264 : rng RNG (S1 + 264) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    (* the unwinder's premise of the malloc call *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_unwA L RNG m S1 lo A18_segA.A18_RET_MAL1 x8
                ltac:(lia) ltac:(lia) TR FSTK UTR) as (S0NE & tr & UNW).
    (* the model's head: getD, then the two caps *)
    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_getD.
    cbv beta zeta.
    destruct (N.ltb_spec 65536 (Z.to_N 80)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 80))) as [LBIG|LOK].
    - (* ======== the live cap refuses: nothing is written ; the arm's last instruction ======== *)
      assert (GT : 4194304 < mv_live v + 96).
      { apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
      cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (A18_segA.a18A_cap FR fc S1 vA _ RNG m v x10);
        [ lia | exact S0 | exact S1H | exact VR | exact V | exact C264 | exact FV | exact R264 | | ].
      + intros _ y10 y11 y12.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_retD.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        unfold za18_postA. left.
        split; [exact GT|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        exists y10, y11, y12. reflexivity.
      + intros LE0. exfalso. unfold A18_segA.A18_NODE, A18_segA.A18_LIVE in LE0. lia.
    - (* ======== granted ======== *)
      assert (LOK2 : mv_live v + 96 <= 4194304).
      { apply N2Z.inj_le in LOK. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia. cbn in LOK. lia. }
      cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (A18_segA.a18A_cap FR fc S1 vA _ RNG m v x10);
        [ lia | exact S0 | exact S1H | exact VR | exact V | exact C264 | exact FV | exact R264 | | ].
      { intros GT0 y10 y11 y12. exfalso. unfold A18_segA.A18_NODE, A18_segA.A18_LIVE in GT0. lia. }
      intros _ y11 y12.
      change A18_segA.A18_NODE with 96.
      eapply ASegKitA.aef_malloc_jmpS.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
      change (Z.of_N (16 + Z.to_N 80)) with 96.
      (* malloc(96), through the heap interface *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_liftP_bind RNG (amallocD RESV 96) _ d s
                (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                   match r with
                   | Some p => psa_so s' = psa_so s
                       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
                            (wz A18_segA.A18_RET_MAL1) (wz S1) x3 (wz RATP_A) x8 (wz S1) x18 x19 x20 x10 (wz SHB) x23 x24 x25
                            (wz vA) x27 FR fc (psa_m s) LB 96 lo m (psa_m s', Some p) RNG' ms'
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
      assert (MAL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA AI L RNG RNG' S1 80 lo s s' LB m m2 p A).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA.
        split; [exact LE|]. split; [exact SOE|]. split; [exact MI2|]. split; [exact ST2|].
        split; [exact HPR|]. split; [exact BR|]. split; [exact HA2|]. split; [exists junk2; exact BLK|].
        split; [exact RA| exact RAS]. }
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA_ok AI L RNG RNG' S1 vA 80 lo v d s s' LB m
                  m2 p A PRE MAL) as (AR & MP).
      eapply (A18_segA.a18A_mal1 FR fc S1 vA _ RNG' m2 A); [lia | intros E; exfalso; lia | intros _].
      change A18_segA.A18_NODE with 96.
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
                    m m2 m3 p A PRE MAL MSET) as LP.
      destruct LP as (V3 & MI3' & ST3 & SZV3 & BZ & SAZ & A0 & A16 & ALOB & BV & SB1 & SB2 & SH0 & SHLO & RA3 & RSA3 & RV3
                      & RVS3 & FRK).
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
        by (apply (FRK _ _ C496); [lia| change (Z.of_nat (cells_size [C8 (wz (vA + 176))])) with 8; lia]).
      assert (AMR : amem_rng A 96).
      { pose proof BR as (BK & _ & _ & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
        unfold amem_rng, SHB, HIGHMEM_LO. destruct BK as [[B1 B2]|[B1 B2]]; [left| right]; lia. }
      eapply (A18_segA.a18A_link1 FR fc S1 vA _ RNG' m3 v A (wz 0) (wz 0));
        [ exact AMR | lia | lia | exact S1H | exact VR | exact MI3' | lia | exact VFR
        | unfold VSIZE in BV |- *; lia
        | exact V3
        | exact SA0
        | rewrite ESH; replace (Z.shiftr A 3 + 1 + SHB) with (Z.shiftr A 3 + SHB + 1) by lia; exact SA1
        | exact C496' | exact BZ0 | exact BZ8
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| lia| lia]
        | rewrite ESH; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| lia| lia]
        | exact R496 | exact RV3
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA3| lia| lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA3| lia| lia]
        | ].
      intros m' MU WM MI' HC0 HC8 V' z11.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      pose proof (A_copyZA.vat_arena_liveA m' vA _ V') as (CVA' & CVL').
      assert (LINK : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA vA 80 v A m3 m').
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA.
        split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split.
        - apply (proj2 (rw_app psegs m' A [C8 (wz (mv_arena v))] [C8 (wz (16 + 80))])).
          split; [exact HC0| change (Z.of_nat (cells_size [C8 (wz (mv_arena v))])) with 8; exact HC8].
        - apply (proj2 (rw_app psegs m' (vA + 176) [C8 (wz A)] [C8 (wz (mv_live v + (16 + 80)))])).
          split; [exact CVA'|]. change (Z.of_nat (cells_size [C8 (wz A)])) with 8.
          replace (vA + 176 + 8) with (vA + 184) by lia. exact CVL'. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA_ok AI L RNG RNG' S1 vA 80 lo v d s s'
                    LB m m2 m3 m' p A PRE MAL MSET LINK LOK2) as RAW.
      unfold za18_postA. cbv beta. right.
      split; [exact LE|].
      do 17 eexists. split; [reflexivity|]. split; [exact RAW| reflexivity].
  Qed.
End Za18A.
