(*                      (          , row A_A08): THE r2 PORT of D17b/DUA/Tr2/Sp/A8_zxA.v, THE GRANT OF ARM 8's SECOND
   INLINED dsl_zalloc (the copy of the extra field) on the r2 ASan pin. Symbol plus offset only. Made from relabel e9's
   text (        ) by                        , counted replacements only: V in s10 and s11 free (arm_regsA), s2 = 16 +
   len and s4 = len (11-15: s3, s5), the frame's words 496 (&V.arena; 11-15: 472), 456 (the shadow base; 11-15: 512)
   and 144 (the bytes; 11-15: 152); A_copyZA.vat_arena_liveA by my A8_zaA's local copy (   ); a8A_ex3 / a8A_ex4 from
   A8_segC (my r2 segments are cut in four files). No other line changed. The 11-15 header follows. *)
(* r0 (      ,                 ,           ; G2 piece 3, the ASan ORIGINAL image; arm 8 [def_header], MINE). UNREAD.
                         THE GRANT OF ARM 8's SECOND INLINED dsl_zalloc (the copy of the gz_header's extra field,
   [len] payload bytes, 0 <= len <= 65536), FROM THE MALLOC CALL ON, as one statement of the model's dsl_zalloc. The
   cap stands in one piece with the frame's word 152 (A8_segA.a8A_ex2), so the arm's top walks that piece and closes
   the refused outcome there; THIS text starts where the piece ends on the granted side: the machine at
                       's entry with a0 = 16 + len and ra = target_run + 0x534c, the cap known to hold (my A3_zaA's
   form, the size a variable).
   THE PATH: the one jump to the interceptor's trampoline (                        ) ; malloc(16 + len) through the
   heap interface (AI_malloc, the unwinder's premise by A_zinlA.zinl_unwA) ; a8A_ex3 (the NULL test, memset's
   arguments) ; __asan_memset (MSETF) ; a8A_ex4 (the link behind its two shadow checks ; s6 = the copy ; then h->extra's
   store + 0x53c8 when len = 0, or __asan_memcpy's entry with ra = + 0x53c8).
   The memory side is       's A_zinlA raw layer, cited; V's two words by       's A_copyZA.vat_arena_liveA.
   THE SIZE IS WRITTEN `16 + len` EVERYWHERE IN THE STATEMENT (A_zinlA's form); my segment lemmas say `len + 16`: the
   proof turns the one into the other around a8A_ex4 (replace .. by lia), and a caller does the same once at the entry.
   THE WEAK FORM of the board's        contract change: `S1 + 704 <= 2 ^ 47` and `S1 + 672 <= al_top L`.
   WHAT CAME FROM "THE REFUSAL ENDED THE RUN": the link's two shadow checks (walked as not taken). Nothing else.
   No watched word. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA A_zinlA ASegKitA A8_segA A8_segC A8_zaA.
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

Section Zx8A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Variable RESV : list (Z * Z).

  (** THE POST. [r] = (true, d') of the model's dsl_zalloc: the granted outcome only (the cap holds at the entry).
      The machine: at h->extra's store when len = 0 (a0 = V.live after the grant, a2 = the shadow base), else at
      __asan_memcpy's entry (a0 = the copy, a2 = len, ra = h->extra's store); a1 = the bytes, s3 = 16 + len,
      s5 = len, s6 = the copy *)
  Definition zx8_postA (L : alayout) (RNG : footprint) (S1 vA lo len srcp : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x3 x8 x19 x21 x23 x24 x25 x27 : word)
      : bool * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      fp_le RNG RNG'
      /\ exists (p : aptrA) (A : Z) (m' : mem) (pc : Z) (ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
           r = (true, zgrantA d p (16 + len))
           /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_rawA AI L RNG' S1 vA len lo v s s' LB m m' p A
           /\ ms' = MS (mkR ra (wz S1) x3 (wz RATP_A) t0 t1 t2 x8 (wz S1) a0 (wz srcp) a2 a3 a4 a5 a6 a7
                            (wz (16 + len)) x19 (wz len) x21 (wz (A + 16)) x23 x24 x25 (wz vA) x27 t3 t4 t5 t6)
                       FR (wz pc) fc None m' (seg_rom psegs)
           /\ ((len = 0 /\ pc = A8_segA.A8_XS)
               \/ (len <> 0 /\ pc = AddrA.f___asan_memcpy /\ ra = wz A8_segA.A8_XS /\ a0 = wz (A + 16) /\ a2 = wz len)).

  (** THE SITE's GRANT: from A_zinlA's raw entry at the site's sp (= s1), the cap known to hold, the three frame
      words the link loads (the address of V.arena at 472, the shadow base at 512, the bytes at 152), target_run's
      record at the site's memory and the trace's row (A_zinlA.zinl_unwA's premises) *)
  Lemma zx8_siteA : forall (L : alayout) (RNG : footprint) (S1 vA lo len srcp : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x3 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA AI L RNG S1 vA len lo v d s LB m ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> S1 + 672 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    (vA + 648 <= S1 \/ S1 + 704 <= vA) -> 0 <= srcp < 2 ^ 64 ->
    mv_live v + (16 + len) <= 4194304 ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (S1 + 144) [C8 (wz srcp)] ->
    trrec_okA L m S1 (bv_unsigned x8) ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC :: A8_segA.A8_RET_MAL2
          :: (if bv_unsigned x8 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L
              then [A_MAIN_TR_RA] else []))
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N len) d) s
      (zx8_postA L RNG S1 vA lo len srcp v d s LB m FR fc x3 x8 x19 x21 x23 x24 x25 x27)
      (MS (mkR (wz A8_segA.A8_RET_MAL2) (wz S1) x3 (wz RATP_A) x5 x6 x7 x8 (wz S1) (wz (16 + len)) x11 (wz srcp)
               x13 x14 x15 x16 x17 (wz (16 + len)) x19 (wz len) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE S0 S1H S1T VFR SRR LOK2 C496 C456 C144 TR UTR RV.
    pose proof PRE as (V & WF & AL & LIVE & LR & NR & HA & VF & VR & MI & ST & LOA & LOS & SP16 & STOP & RT & SZV & SZS
                       & FSTK & FIMG & FV & FVS).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (RM2 : 4096 <= A8_segA.A8_RET_MAL2 < 2 ^ 64
                  /\ A8_segA.A8_RET_MAL2 <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC)
      by (unfold A8_segA.A8_RET_MAL2, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; cbn; lia).
    pose proof RM2 as (RM0 & RMP).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (VB : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in VR; lia).
    (* the unwinder's premise of the malloc call *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_unwA L RNG m S1 lo A8_segA.A8_RET_MAL2 x8
                ltac:(lia) ltac:(lia) TR FSTK UTR) as (S0NE & tr & UNW).
    (* the model's head: getD, then the two caps (both hold) *)
    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_getD.
    cbv beta zeta.
    destruct (N.ltb_spec 65536 (Z.to_N len)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N len))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    cbv beta iota.
    replace (Z.of_N (16 + Z.to_N len)) with (16 + len) by (rewrite N2Z.inj_add, Z2N.id by lia; reflexivity).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply ASegKitA.aef_malloc_jmpS.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
    (* malloc(16 + len), through the heap interface *)
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_liftP_bind RNG (amallocD RESV (16 + len)) _ d s
              (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                 match r with
                 | Some p => psa_so s' = psa_so s
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
                          (wz A8_segA.A8_RET_MAL2) (wz S1) x3 (wz RATP_A) x8 (wz S1) (wz (16 + len)) x19 (wz len) x21 x22
                          x23 x24 x25 (wz vA) x27 FR fc (psa_m s) LB (16 + len) lo m (psa_m s', Some p) RNG' ms'
                 | None => False
                 end)).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_amalloc.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_malloc AI L RNG
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m s) LB (16 + len) lo tr RESV);
          rewrite ?unsigned_lit by lia;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX.
        all: first [ exact HA | exact MI | exact ST | exact RV | exact LOA | exact UNW | exact S0NE | exact SP16
                   | exact RMP | reflexivity
                   | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia])
                   | lia ].
      - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
    (* after malloc: the new block A of 16 + len bytes *)
    intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction].
    destruct HQ1 as (SOE & LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                     & EMS & MI2 & ST2 & HPR & RR).
    subst ms'. cbn [snd fst] in RR. destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0'.
    cbv beta iota.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_modify_ret.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI2, ST2, BLK.
    rewrite unsigned_lit in HPR, ST2 by lia.
    assert (MAL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA AI L RNG RNG' S1 len lo s s' LB m m2 p A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA.
      split; [exact LE|]. split; [exact SOE|]. split; [exact MI2|]. split; [exact ST2|].
      split; [exact HPR|]. split; [exact BR|]. split; [exact HA2|]. split; [exists junk2; exact BLK|].
      split; [exact RA| exact RAS]. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA_ok AI L RNG RNG' S1 vA len lo v d s s' LB m
                m2 p A PRE MAL) as (AR & MP).
    eapply (A8_segC.a8A_ex3 FR fc S1 vA _ RNG' m2 A (wz (16 + len))); [lia | intros E; exfalso; lia | intros _].
    (* __asan_memset(A, 0, 16 + len): mmap-port's footprint contract *)
    destruct MP as (MP1 & MP2 & MP3 & MP4 & MP5 & MP6 & MP7 & MP8 & MP9 & MP10 & MP11 & MP12 & MP13 & MP14 & MP15 & MP16
                    & MP17).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (MSETF RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m2 A 0 (16 + len));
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
    assert (MSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA S1 A (16 + len) m2 m3).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA.
      split; [exact FL|]. split; [exact AG|]. split; [exact SZ3|]. split; [exact GR| exact MI3]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA_ok AI L RNG RNG' S1 vA len lo v d s s' LB
                  m m2 m3 p A PRE MAL MSET) as LP.
    destruct LP as (V3 & MI3' & ST3 & SZV3 & BZ & SAZ & A0 & A16 & ALOB & BV & SB1 & SB2 & SH0 & SHLO & RA3 & RSA3 & RV3
                    & RVS3 & FRK).
    pose proof (A8_zaA.vat_arena_liveA m3 vA v V3) as (CVA3 & CVL3).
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
    assert (R456 : rng RNG' (S1 + 456) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]).
    assert (R144 : rng RNG' (S1 + 144) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]).
    assert (C496' : rw_cells psegs m3 (S1 + 496) [C8 (wz (vA + 176))])
      by (apply (FRK _ _ C496); [lia| change (Z.of_nat (cells_size [C8 (wz (vA + 176))])) with 8; lia]).
    assert (C456' : rw_cells psegs m3 (S1 + 456) [C8 (wz SHB)])
      by (apply (FRK _ _ C456); [lia| change (Z.of_nat (cells_size [C8 (wz SHB)])) with 8; lia]).
    assert (C144' : rw_cells psegs m3 (S1 + 144) [C8 (wz srcp)])
      by (apply (FRK _ _ C144); [lia| change (Z.of_nat (cells_size [C8 (wz srcp)])) with 8; lia]).
    assert (AMR : amem_rng A (len + 16)).
    { pose proof BR as (BK & _ & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
      unfold amem_rng, SHB, HIGHMEM_LO. destruct BK as [[B1 B2]|[B1 B2]]; [left| right]; lia. }
    (* my segment lemma says len + 16 *)
    replace (16 + len) with (len + 16) by lia.
    (*       the 30 premises one sentence each (11-15's one bracket list took 2.71 s user in round aw4) *)
    eapply (A8_segC.a8A_ex4 FR fc S1 vA _ RNG' m3 A len (mv_live v) srcp (wz (mv_arena v)) (wz 0) (wz 0)).
    1: exact AMR. 1: exact NR. 1: lia. 1: exact SRR. 1: exact S0. 1: lia. 1: lia. 1: lia. 1: exact VFR.
    1: exact MI3'. 1: lia.
    1: exact SA0.
    1: (rewrite ESH; replace (Z.shiftr A 3 + 1 + SHB) with (Z.shiftr A 3 + SHB + 1) by lia; exact SA1).
    1: exact C496'. 1: exact C456'. 1: exact C144'. 1: exact CVA3. 1: exact CVL3. 1: exact BZ0. 1: exact BZ8.
    1: (unfold VSIZE in BV; lia).
    1: (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| lia| lia]).
    1: (rewrite ESH; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| lia| lia]).
    1: exact R496. 1: exact R456. 1: exact R144.
    1: (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RV3| unfold VSIZE; lia| unfold VSIZE; lia]).
    1: (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RV3| unfold VSIZE; lia| unfold VSIZE; lia]).
    1: (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA3| lia| lia]).
    1: (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA3| lia| lia]).
    all: intros LN m' MU WM MI' HC0 HC8 HCV0 HCV8;
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done;
      replace (len + 16) with (16 + len) in * by lia;
      assert (LINK : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA vA len v A m3 m')
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA;
            split; [exact MU|]; split; [exact WM|]; split; [exact MI'|]; split;
            [ apply (proj2 (rw_app psegs m' A [C8 (wz (mv_arena v))] [C8 (wz (16 + len))]));
              split; [exact HC0| change (Z.of_nat (cells_size [C8 (wz (mv_arena v))])) with 8; exact HC8]
            | apply (proj2 (rw_app psegs m' (vA + 176) [C8 (wz A)] [C8 (wz (mv_live v + (16 + len)))]));
              split; [exact HCV0|]; change (Z.of_nat (cells_size [C8 (wz A)])) with 8;
              replace (vA + 176 + 8) with (vA + 184) by lia; exact HCV8 ]);
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA_ok AI L RNG RNG' S1 vA len lo v d s s'
                    LB m m2 m3 m' p A PRE MAL MSET LINK LOK2) as RAW;
      unfold zx8_postA; cbv beta;
      (split; [exact LE|]);
      do 19 eexists; (split; [reflexivity|]); (split; [exact RAW|]); (split; [reflexivity|]).
    - left. split; [exact LN| reflexivity].
    - right. split; [exact LN|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
  Qed.
End Zx8A.
