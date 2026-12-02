(*        (                ),            (G2, the ASan ORIGINAL image; arm 18 [inf_header], MINE). UNREAD. Nothing
   is called proved. DRAFT r1 = r0 caca2990 + the name's and the comment's grants,
   made from the extra buffer's lines by                              (exact, counted replacements).
   Orig/DUA/Sp/A18_zxA.v: ARM 18's BUFFER GRANTS, each an inlined dsl_zalloc(n) WITH THE CAP KNOWN TO HOLD (the
   arm tests it before the frame stores that precede the call), as one statement of the model's dsl_zalloc: from
   the interceptor's trampoline (                            , ra = the site's return address, a0 = s3 = 16 + n) to
   the next value's reduction, the (16 + n)-byte block granted, zeroed and linked (the model's
   (true, zgrantA d p (16 + n))).
   - [zx18e_siteA]: the extra buffer: malloc ; a18A_mal2 ; __asan_memset ; a18A_link2 -> + 0x55f8 (A18_M2) with
     a4 = the buffer (A + 16), a5 = s6, t0 / a7 back from the frame's words 160 / 224.
   - [zx18n_siteA]: the name buffer: malloc ; a18A_mal3 ; __asan_memset ; a18A_link3 -> + 0x56d4 (A18_M3) with
     a6 = the buffer, a4 = the frame's word 240 (the extra pointer), a5 = s5, t0 / a7 back.
   - [zx18c_siteA]: the comment buffer: malloc ; a18A_mal4 ; __asan_memset ; a18A_link4 -> + 0x57a0 (A18_FILL)
     with s4 = the buffer, a4 / a6 = the frame's words 240 / 224, a5 = s5.
   THE PATTERN:       's Orig/DUA/Sp/A8_zxA.zx8_siteA (its lines, over arm 18's walks). The memory side is       's
   A_zinlA raw layer, cited; the frame's words at malloc's memory are AMalloc_iface.aheap_pres_rw_cells (at or above
   the site's sp).
   WHAT CAME FROM "THE REFUSAL ENDED THE RUN": the two shadow checks of each link (the block's shadow bytes are
   zero after the memset). Nothing else.
   No watched word. *)
(*                     (row A_A18; r2 ASan pin         ): the e12 base (           relabel/e12 A18_zxA) moved onto
           's r2 walk Tr2/Sp/A18_segA (        ). Same three sites, same model side (A_zinlA's raw layer; the two caps
   hold; malloc, memset, link), restated on r2's registers and frame words (the arm's code differs):
   - every block size 16 + n is in s2 (a0 = s2 at the trampoline), the block in s3; V in s10; the frame words parked
     over the calls are S1+160/168/176/248 (11-15: 160/224/240); the link reads &V.arena at S1+496 (11-15: 472);
   - the shadow base: in s6 for the extra buffer's link, from the frame word S1+456 for the name buffer's (s6 then holds
     the % 129 multiplier), in s5 for the comment buffer's;
   - [zx18e_siteA] ends at A18_M2 with s3 = the buffer (A + 16), t0 / a4 / a6 / a7 = the words 168 / 176 / 160 / 248;
     [zx18n_siteA] at A18_M3 with a6 = the buffer, a4 = s8 (em), a2 = the shadow base, t0 / a5 / a7 / s3 = the words
     168 / 160 / 248 / 176; [zx18c_siteA] at A18_FILL with a7 = the buffer, a4 = s6 (em), a5 / a6 / s3 = the words
     160 / 168 / 176.
   The links ask 2^32 <= S1: zinl_preA's ATOP + 4096 <= lo <= S1 - ZINL_STACK_A. *)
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
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation zgrantA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation rw_app := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app.
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation zinl_preA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA.
Local Notation zinl_rawA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_rawA.
Local Notation zinl_malA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA.
Local Notation zinl_msetA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA.
Local Notation zinl_linkA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA.
Local Notation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
Local Notation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U.
Local Notation AMALLOC_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC.
Local Notation keep_cells := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres_rw_cells.

Section Zx18A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Variable RESV : list (Z * Z).

  (** THE EXTRA BUFFER's POST: the granted outcome only; the machine at the second value's reduction: t0 / a4 / a6 / a7 =
      the frame's words 168 / 176 / 160 / 248, s2 = the block's size, s3 = the buffer (A + 16) *)
  Definition zx18e_postA (L : alayout) (RNG : footprint) (S1 vA lo n : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (w160 w168 w176 w248 x3 x8 x20 x21 x23 x24 x25 x27 : word)
      : bool * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      fp_le RNG RNG'
      /\ exists (p : aptrA) (A : Z) (m' : mem) (ra t1 t2 a0 a1 a2 a3 a5 t3 t4 t5 t6 : word),
           r = (true, zgrantA d p (16 + n))
           /\ zinl_rawA AI L RNG' S1 vA n lo v s s' LB m m' p A
           /\ ms' = MS (mkR ra (wz S1) x3 (wz RATP_A) w168 t1 t2 x8 (wz S1) a0 a1 a2 a3 w176 a5 w160 w248
                            (wz (16 + n)) (wz (A + 16)) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 t3 t4 t5 t6)
                       FR (wz A18_segA.A18_M2) fc None m' (seg_rom psegs).

  Lemma zx18e_siteA : forall (L : alayout) (RNG : footprint) (S1 vA lo n : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32) (w160 w168 w176 w248 : word)
      (x3 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    zinl_preA AI L RNG S1 vA n lo v d s LB m ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> S1 + 672 <= al_top L ->
    (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    mv_live v + (16 + n) <= 4194304 ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    rw_cells psegs m (S1 + 160) [C8 w160] -> rw_cells psegs m (S1 + 168) [C8 w168] ->
    rw_cells psegs m (S1 + 176) [C8 w176] -> rw_cells psegs m (S1 + 248) [C8 w248] ->
    trrec_okA L m S1 (bv_unsigned x8) ->
    In (AMALLOC_PC :: A18_segA.A18_RET_MAL2
          :: (if bv_unsigned x8 + 16 <? al_top L then [A_MAIN_TR_RA] else []))
       (al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) s
      (zx18e_postA L RNG S1 vA lo n v d s LB m FR fc w160 w168 w176 w248 x3 x8 x20 x21 x23 x24 x25 x27)
      (MS (mkR (wz A18_segA.A18_RET_MAL2) (wz S1) x3 (wz RATP_A) x5 x6 x7 x8 (wz S1) (wz (16 + n)) x11 x12
               x13 x14 x15 x16 x17 (wz (16 + n)) x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE S0 S1H S1T VFR LOK2 C496 C160 C168 C176 C248 TR UTR RV.
    pose proof PRE as (V & WF & AL & LIVE & LR & NR & HA & VF & VR & MI & ST & LOA & LOS & SP16 & STOP & RT & SZV & SZS
                       & FSTK & FIMG & FV & FVS).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (RM2 : 4096 <= A18_segA.A18_RET_MAL2 < 2 ^ 64 /\ A18_segA.A18_RET_MAL2 <> AMALLOC_PC)
      by (unfold A18_segA.A18_RET_MAL2, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; cbn; lia).
    pose proof RM2 as (RM0 & RMP).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (S1G : 2 ^ 32 <= S1) by lia.
    assert (VB : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in VR; lia).
    (* the unwinder's premise of the malloc call *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_unwA L RNG m S1 lo A18_segA.A18_RET_MAL2 x8
                ltac:(lia) ltac:(lia) TR FSTK UTR) as (S0NE & tr & UNW).
    (* the model's head: getD, then the two caps (both hold) *)
    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_getD.
    cbv beta zeta.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    cbv beta iota.
    replace (Z.of_N (16 + Z.to_N n)) with (16 + n) by (rewrite N2Z.inj_add, Z2N.id by lia; reflexivity).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply ASegKitA.aef_malloc_jmpS.
    apply evt_done. cbv beta.
    (* malloc(16 + n), through the heap interface *)
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_liftP_bind RNG (amallocD RESV (16 + n)) _ d s
              (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                 match r with
                 | Some p => psa_so s' = psa_so s
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
                          (wz A18_segA.A18_RET_MAL2) (wz S1) x3 (wz RATP_A) x8 (wz S1) (wz (16 + n)) x19 x20 x21 (wz SHB)
                          x23 x24 x25 (wz vA) x27 FR fc (psa_m s) LB (16 + n) lo m (psa_m s', Some p) RNG' ms'
                 | None => False
                 end)).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_amalloc.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_malloc AI L RNG
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m s) LB (16 + n) lo tr RESV);
          rewrite ?unsigned_lit by lia;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX.
        all: first [ exact HA | exact MI | exact ST | exact RV | exact LOA | exact UNW | exact S0NE | exact SP16
                   | exact RMP | reflexivity
                   | (eapply rng_sub; [exact FSTK| lia| lia])
                   | lia ].
      - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
    (* after malloc: the new block A of 16 + n bytes *)
    intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction].
    destruct HQ1 as (SOE & LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                     & EMS & MI2 & ST2 & HPR & RR).
    subst ms'. cbn [snd fst] in RR. destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0'.
    cbv beta iota.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_modify_ret.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI2, ST2, BLK.
    rewrite unsigned_lit in HPR, ST2 by lia.
    assert (MAL : zinl_malA AI L RNG RNG' S1 n lo s s' LB m m2 p A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA.
      split; [exact LE|]. split; [exact SOE|]. split; [exact MI2|]. split; [exact ST2|].
      split; [exact HPR|]. split; [exact BR|]. split; [exact HA2|]. split; [exists junk2; exact BLK|].
      split; [exact RA| exact RAS]. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA_ok AI L RNG RNG' S1 vA n lo v d s s' LB m
                m2 p A PRE MAL) as (AR & MP).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
    assert (R160 : rng RNG' (S1 + 160) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    assert (R168 : rng RNG' (S1 + 168) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    assert (R176 : rng RNG' (S1 + 176) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    assert (R248 : rng RNG' (S1 + 248) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    (* the frame's four parked words at malloc's memory *)
    assert (C160m : rw_cells psegs m2 (S1 + 160) [C8 w160]).
    { refine (keep_cells CI LB S1 m m2 (S1 + 160) _ HPR C160 _). left. left.
      change (Z.of_nat (cells_size [C8 w160])) with 8. lia. }
    assert (C168m : rw_cells psegs m2 (S1 + 168) [C8 w168]).
    { refine (keep_cells CI LB S1 m m2 (S1 + 168) _ HPR C168 _). left. left.
      change (Z.of_nat (cells_size [C8 w168])) with 8. lia. }
    assert (C176m : rw_cells psegs m2 (S1 + 176) [C8 w176]).
    { refine (keep_cells CI LB S1 m m2 (S1 + 176) _ HPR C176 _). left. left.
      change (Z.of_nat (cells_size [C8 w176])) with 8. lia. }
    assert (C248m : rw_cells psegs m2 (S1 + 248) [C8 w248]).
    { refine (keep_cells CI LB S1 m m2 (S1 + 248) _ HPR C248 _). left. left.
      change (Z.of_nat (cells_size [C8 w248])) with 8. lia. }
    eapply (A18_segA.a18A_mal2 FR fc S1 vA _ RNG' m2 A w160 w168 w176 w248);
      [ lia | exact C160m | exact C168m | exact C176m | exact C248m | exact MI2 | exact S0 | exact S1H
      | exact R160 | exact R168 | exact R176 | exact R248
      | intros E; exfalso; lia | intros _ ].
    (* __asan_memset(A, 0, 16 + n): mmap-port's footprint contract *)
    destruct MP as (MP1 & MP2 & MP3 & MP4 & MP5 & MP6 & MP7 & MP8 & MP9 & MP10 & MP11 & MP12 & MP13 & MP14 & MP15 & MP16
                    & MP17).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (MSETF RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m2 A 0 (16 + n));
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
    assert (MSET : zinl_msetA S1 A (16 + n) m2 m3).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA.
      split; [exact FL|]. split; [exact AG|]. split; [exact SZ3|]. split; [exact GR| exact MI3]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA_ok AI L RNG RNG' S1 vA n lo v d s s' LB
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
    assert (R496 : rng RNG' (S1 + 496) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    assert (C496' : rw_cells psegs m3 (S1 + 496) [C8 (wz (vA + 176))])
      by (apply (FRK _ _ C496); [lia| change (Z.of_nat (cells_size [C8 (wz (vA + 176))])) with 8; lia]).
    assert (C160' : rw_cells psegs m3 (S1 + 160) [C8 w160])
      by (apply (FRK _ _ C160); [lia| change (Z.of_nat (cells_size [C8 w160])) with 8; lia]).
    assert (C168' : rw_cells psegs m3 (S1 + 168) [C8 w168])
      by (apply (FRK _ _ C168); [lia| change (Z.of_nat (cells_size [C8 w168])) with 8; lia]).
    assert (C176' : rw_cells psegs m3 (S1 + 176) [C8 w176])
      by (apply (FRK _ _ C176); [lia| change (Z.of_nat (cells_size [C8 w176])) with 8; lia]).
    assert (C248' : rw_cells psegs m3 (S1 + 248) [C8 w248])
      by (apply (FRK _ _ C248); [lia| change (Z.of_nat (cells_size [C8 w248])) with 8; lia]).
    assert (AMR : amem_rng A (16 + n)).
    { pose proof BR as (BK & _ & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
      unfold amem_rng, SHB, HIGHMEM_LO. destruct BK as [[B1 B2]|[B1 B2]]; [left| right]; lia. }
    eapply (A18_segA.a18A_link2 FR fc S1 vA _ RNG' m3 v A (16 + n) (wz 0) (wz 0) w160 w168 w176 w248);
      [ lia | exact AMR | lia | lia | exact S1H | exact VR | exact MI3' | lia | exact VFR
      | unfold VSIZE in BV |- *; lia
      | exact V3
      | exact SA0
      | rewrite ESH; replace (Z.shiftr A 3 + 1 + SHB) with (Z.shiftr A 3 + SHB + 1) by lia; exact SA1
      | exact C496' | exact C160' | exact C168' | exact C176' | exact C248' | exact BZ0 | exact BZ8
      | eapply rng_sub; [exact RSA3| lia| lia]
      | rewrite ESH; eapply rng_sub; [exact RSA3| lia| lia]
      | exact R496 | exact R160 | exact R168 | exact R176 | exact R248 | exact RV3
      | eapply rng_sub; [exact RA3| lia| lia]
      | eapply rng_sub; [exact RA3| lia| lia]
      | ].
    intros m' MU WM MI' HC0 HC8 V' z10 z11.
    apply evt_done.
    pose proof (A_copyZA.vat_arena_liveA m' vA _ V') as (CVA' & CVL').
    assert (LINK : zinl_linkA vA n v A m3 m').
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA.
      split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split.
      - apply (proj2 (rw_app psegs m' A [C8 (wz (mv_arena v))] [C8 (wz (16 + n))])).
        split; [exact HC0| change (Z.of_nat (cells_size [C8 (wz (mv_arena v))])) with 8; exact HC8].
      - apply (proj2 (rw_app psegs m' (vA + 176) [C8 (wz A)] [C8 (wz (mv_live v + (16 + n)))])).
        split; [exact CVA'|]. change (Z.of_nat (cells_size [C8 (wz A)])) with 8.
        replace (vA + 176 + 8) with (vA + 184) by lia. exact CVL'. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA_ok AI L RNG RNG' S1 vA n lo v d s s'
                  LB m m2 m3 m' p A PRE MAL MSET LINK LOK2) as RAW.
    unfold zx18e_postA. cbv beta.
    split; [exact LE|].
    do 15 eexists. split; [reflexivity|]. split; [exact RAW| reflexivity].
  Qed.

  (** THE NAME BUFFER's POST: the granted outcome only; the machine at the third value's reduction: a2 = the shadow
      base (from the frame word 456), a4 = s8 (em), a6 = the buffer (A + 16), t0 / a5 / a7 / s3 = the frame's words
      168 / 160 / 248 / 176, s2 = the block's size *)
  Definition zx18n_postA (L : alayout) (RNG : footprint) (S1 vA lo n : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (w160 w168 w176 w248 x3 x8 x20 x21 x22 x23 x24 x25 x27 : word)
      : bool * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      fp_le RNG RNG'
      /\ exists (p : aptrA) (A : Z) (m' : mem) (ra t1 t2 a0 a1 a3 t3 t4 t5 t6 : word),
           r = (true, zgrantA d p (16 + n))
           /\ zinl_rawA AI L RNG' S1 vA n lo v s s' LB m m' p A
           /\ ms' = MS (mkR ra (wz S1) x3 (wz RATP_A) w168 t1 t2 x8 (wz S1) a0 a1 (wz SHB) a3 x24 w160 (wz (A + 16)) w248
                            (wz (16 + n)) w176 x20 x21 x22 x23 x24 x25 (wz vA) x27 t3 t4 t5 t6)
                       FR (wz A18_segA.A18_M3) fc None m' (seg_rom psegs).

  Lemma zx18n_siteA : forall (L : alayout) (RNG : footprint) (S1 vA lo n : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32) (w160 w168 w176 w248 : word)
      (x3 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    zinl_preA AI L RNG S1 vA n lo v d s LB m ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> S1 + 672 <= al_top L ->
    (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    mv_live v + (16 + n) <= 4194304 ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    rw_cells psegs m (S1 + 160) [C8 w160] -> rw_cells psegs m (S1 + 168) [C8 w168] ->
    rw_cells psegs m (S1 + 176) [C8 w176] -> rw_cells psegs m (S1 + 248) [C8 w248] ->
    trrec_okA L m S1 (bv_unsigned x8) ->
    In (AMALLOC_PC :: A18_segA.A18_RET_MAL3
          :: (if bv_unsigned x8 + 16 <? al_top L then [A_MAIN_TR_RA] else []))
       (al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) s
      (zx18n_postA L RNG S1 vA lo n v d s LB m FR fc w160 w168 w176 w248 x3 x8 x20 x21 x22 x23 x24 x25 x27)
      (MS (mkR (wz A18_segA.A18_RET_MAL3) (wz S1) x3 (wz RATP_A) x5 x6 x7 x8 (wz S1) (wz (16 + n)) x11 x12
               x13 x14 x15 x16 x17 (wz (16 + n)) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE S0 S1H S1T VFR LOK2 C456 C496 C160 C168 C176 C248 TR UTR RV.
    pose proof PRE as (V & WF & AL & LIVE & LR & NR & HA & VF & VR & MI & ST & LOA & LOS & SP16 & STOP & RT & SZV & SZS
                       & FSTK & FIMG & FV & FVS).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (RM2 : 4096 <= A18_segA.A18_RET_MAL3 < 2 ^ 64 /\ A18_segA.A18_RET_MAL3 <> AMALLOC_PC)
      by (unfold A18_segA.A18_RET_MAL3, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; cbn; lia).
    pose proof RM2 as (RM0 & RMP).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (S1G : 2 ^ 32 <= S1) by lia.
    assert (VB : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in VR; lia).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_unwA L RNG m S1 lo A18_segA.A18_RET_MAL3 x8
                ltac:(lia) ltac:(lia) TR FSTK UTR) as (S0NE & tr & UNW).
    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_getD.
    cbv beta zeta.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    cbv beta iota.
    replace (Z.of_N (16 + Z.to_N n)) with (16 + n) by (rewrite N2Z.inj_add, Z2N.id by lia; reflexivity).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply ASegKitA.aef_malloc_jmpS.
    apply evt_done. cbv beta.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_liftP_bind RNG (amallocD RESV (16 + n)) _ d s
              (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                 match r with
                 | Some p => psa_so s' = psa_so s
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
                          (wz A18_segA.A18_RET_MAL3) (wz S1) x3 (wz RATP_A) x8 (wz S1) (wz (16 + n)) x19 x20 x21 x22
                          x23 x24 x25 (wz vA) x27 FR fc (psa_m s) LB (16 + n) lo m (psa_m s', Some p) RNG' ms'
                 | None => False
                 end)).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_amalloc.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_malloc AI L RNG
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m s) LB (16 + n) lo tr RESV);
          rewrite ?unsigned_lit by lia;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX.
        all: first [ exact HA | exact MI | exact ST | exact RV | exact LOA | exact UNW | exact S0NE | exact SP16
                   | exact RMP | reflexivity
                   | (eapply rng_sub; [exact FSTK| lia| lia])
                   | lia ].
      - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
    intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction].
    destruct HQ1 as (SOE & LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                     & EMS & MI2 & ST2 & HPR & RR).
    subst ms'. cbn [snd fst] in RR. destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0'.
    cbv beta iota.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_modify_ret.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI2, ST2, BLK.
    rewrite unsigned_lit in HPR, ST2 by lia.
    assert (MAL : zinl_malA AI L RNG RNG' S1 n lo s s' LB m m2 p A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA.
      split; [exact LE|]. split; [exact SOE|]. split; [exact MI2|]. split; [exact ST2|].
      split; [exact HPR|]. split; [exact BR|]. split; [exact HA2|]. split; [exists junk2; exact BLK|].
      split; [exact RA| exact RAS]. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA_ok AI L RNG RNG' S1 vA n lo v d s s' LB m
                m2 p A PRE MAL) as (AR & MP).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
    assert (R160 : rng RNG' (S1 + 160) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    assert (R168 : rng RNG' (S1 + 168) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    assert (R176 : rng RNG' (S1 + 176) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    assert (R248 : rng RNG' (S1 + 248) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    assert (C160m : rw_cells psegs m2 (S1 + 160) [C8 w160]).
    { refine (keep_cells CI LB S1 m m2 (S1 + 160) _ HPR C160 _). left. left.
      change (Z.of_nat (cells_size [C8 w160])) with 8. lia. }
    assert (C168m : rw_cells psegs m2 (S1 + 168) [C8 w168]).
    { refine (keep_cells CI LB S1 m m2 (S1 + 168) _ HPR C168 _). left. left.
      change (Z.of_nat (cells_size [C8 w168])) with 8. lia. }
    assert (C176m : rw_cells psegs m2 (S1 + 176) [C8 w176]).
    { refine (keep_cells CI LB S1 m m2 (S1 + 176) _ HPR C176 _). left. left.
      change (Z.of_nat (cells_size [C8 w176])) with 8. lia. }
    assert (C248m : rw_cells psegs m2 (S1 + 248) [C8 w248]).
    { refine (keep_cells CI LB S1 m m2 (S1 + 248) _ HPR C248 _). left. left.
      change (Z.of_nat (cells_size [C8 w248])) with 8. lia. }
    eapply (A18_segA.a18A_mal3 FR fc S1 vA _ RNG' m2 A w160 w168 w176 w248);
      [ lia | exact C160m | exact C168m | exact C176m | exact C248m | exact MI2 | exact S0 | exact S1H
      | exact R160 | exact R168 | exact R176 | exact R248
      | intros E; exfalso; lia | intros _ ].
    destruct MP as (MP1 & MP2 & MP3 & MP4 & MP5 & MP6 & MP7 & MP8 & MP9 & MP10 & MP11 & MP12 & MP13 & MP14 & MP15 & MP16
                    & MP17).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (MSETF RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m2 A 0 (16 + n));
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
    assert (MSET : zinl_msetA S1 A (16 + n) m2 m3).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA.
      split; [exact FL|]. split; [exact AG|]. split; [exact SZ3|]. split; [exact GR| exact MI3]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA_ok AI L RNG RNG' S1 vA n lo v d s s' LB
                  m m2 m3 p A PRE MAL MSET) as LP.
    destruct LP as (V3 & MI3' & ST3 & SZV3 & BZ & SAZ & A0 & A16 & ALOB & BV & SB1 & SB2 & SH0 & SHLO & RA3 & RSA3 & RV3
                    & RVS3 & FRK).
    pose proof (proj1 (rw_app psegs m3 A [C8 (wz 0)] _) BZ) as [BZ0 BZr].
    change (Z.of_nat (cells_size [C8 (wz 0)])) with 8 in BZr.
    pose proof (proj1 (rw_app psegs m3 (A + 8) [C8 (wz 0)] _) BZr) as [BZ8 _].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_app _ m3 (Z.shiftr A 3 + SHB)
                         [Z_to_bv 8 0] [Z_to_bv 8 0]) SAZ) as [SA0 SA1].
    change (Z.of_nat (length [Z_to_bv 8 0])) with 1 in SA1.
    assert (ESH : Z.shiftr (A + 8) 3 = Z.shiftr A 3 + 1).
    { replace (A + 8) with (A + 8 * 1) by lia. apply shr3_add; [clear - A16; Z.div_mod_to_equations; lia| lia| lia]. }
    assert (R456 : rng RNG' (S1 + 456) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    assert (R496 : rng RNG' (S1 + 496) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    assert (C456' : rw_cells psegs m3 (S1 + 456) [C8 (wz SHB)])
      by (apply (FRK _ _ C456); [lia| change (Z.of_nat (cells_size [C8 (wz SHB)])) with 8; lia]).
    assert (C496' : rw_cells psegs m3 (S1 + 496) [C8 (wz (vA + 176))])
      by (apply (FRK _ _ C496); [lia| change (Z.of_nat (cells_size [C8 (wz (vA + 176))])) with 8; lia]).
    assert (C160' : rw_cells psegs m3 (S1 + 160) [C8 w160])
      by (apply (FRK _ _ C160); [lia| change (Z.of_nat (cells_size [C8 w160])) with 8; lia]).
    assert (C168' : rw_cells psegs m3 (S1 + 168) [C8 w168])
      by (apply (FRK _ _ C168); [lia| change (Z.of_nat (cells_size [C8 w168])) with 8; lia]).
    assert (C176' : rw_cells psegs m3 (S1 + 176) [C8 w176])
      by (apply (FRK _ _ C176); [lia| change (Z.of_nat (cells_size [C8 w176])) with 8; lia]).
    assert (C248' : rw_cells psegs m3 (S1 + 248) [C8 w248])
      by (apply (FRK _ _ C248); [lia| change (Z.of_nat (cells_size [C8 w248])) with 8; lia]).
    assert (AMR : amem_rng A (16 + n)).
    { pose proof BR as (BK & _ & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
      unfold amem_rng, SHB, HIGHMEM_LO. destruct BK as [[B1 B2]|[B1 B2]]; [left| right]; lia. }
    eapply (A18_segA.a18A_link3 FR fc S1 vA _ RNG' m3 v A (16 + n) (wz 0) (wz 0) w160 w168 w176 w248);
      [ lia | exact AMR | lia | lia | exact S1H | exact VR | exact MI3' | lia | exact VFR
      | unfold VSIZE in BV |- *; lia
      | exact V3
      | exact SA0
      | rewrite ESH; replace (Z.shiftr A 3 + 1 + SHB) with (Z.shiftr A 3 + SHB + 1) by lia; exact SA1
      | exact C456' | exact C496' | exact C160' | exact C168' | exact C176' | exact C248' | exact BZ0 | exact BZ8
      | eapply rng_sub; [exact RSA3| lia| lia]
      | rewrite ESH; eapply rng_sub; [exact RSA3| lia| lia]
      | exact R456 | exact R496 | exact R160 | exact R168 | exact R176 | exact R248 | exact RV3
      | eapply rng_sub; [exact RA3| lia| lia]
      | eapply rng_sub; [exact RA3| lia| lia]
      | ].
    intros m' MU WM MI' HC0 HC8 V' z10 z11.
    apply evt_done.
    pose proof (A_copyZA.vat_arena_liveA m' vA _ V') as (CVA' & CVL').
    assert (LINK : zinl_linkA vA n v A m3 m').
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA.
      split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split.
      - apply (proj2 (rw_app psegs m' A [C8 (wz (mv_arena v))] [C8 (wz (16 + n))])).
        split; [exact HC0| change (Z.of_nat (cells_size [C8 (wz (mv_arena v))])) with 8; exact HC8].
      - apply (proj2 (rw_app psegs m' (vA + 176) [C8 (wz A)] [C8 (wz (mv_live v + (16 + n)))])).
        split; [exact CVA'|]. change (Z.of_nat (cells_size [C8 (wz A)])) with 8.
        replace (vA + 176 + 8) with (vA + 184) by lia. exact CVL'. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA_ok AI L RNG RNG' S1 vA n lo v d s s'
                  LB m m2 m3 m' p A PRE MAL MSET LINK LOK2) as RAW.
    unfold zx18n_postA. cbv beta.
    split; [exact LE|].
    do 13 eexists. split; [reflexivity|]. split; [exact RAW| reflexivity].
  Qed.

  (** THE COMMENT BUFFER's POST: the granted outcome only; the machine at the header's fields: a4 = s6 (em), a7 = the
      buffer (A + 16), a5 / a6 / s3 = the frame's words 160 / 168 / 176, s2 = the block's size, s5 = the shadow base *)
  Definition zx18c_postA (L : alayout) (RNG : footprint) (S1 vA lo n : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (w160 w168 w176 x3 x8 x20 x22 x23 x24 x25 x27 : word)
      : bool * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      fp_le RNG RNG'
      /\ exists (p : aptrA) (A : Z) (m' : mem) (ra t0 t1 t2 a0 a1 a2 a3 t3 t4 t5 t6 : word),
           r = (true, zgrantA d p (16 + n))
           /\ zinl_rawA AI L RNG' S1 vA n lo v s s' LB m m' p A
           /\ ms' = MS (mkR ra (wz S1) x3 (wz RATP_A) t0 t1 t2 x8 (wz S1) a0 a1 a2 a3 x22 w160 w168 (wz (A + 16))
                            (wz (16 + n)) w176 x20 (wz SHB) x22 x23 x24 x25 (wz vA) x27 t3 t4 t5 t6)
                       FR (wz A18_segA.A18_FILL) fc None m' (seg_rom psegs).

  Lemma zx18c_siteA : forall (L : alayout) (RNG : footprint) (S1 vA lo n : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32) (w160 w168 w176 : word)
      (x3 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    zinl_preA AI L RNG S1 vA n lo v d s LB m ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> S1 + 672 <= al_top L ->
    (vA + VSIZE <= S1 \/ S1 + 704 <= vA) ->
    mv_live v + (16 + n) <= 4194304 ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    rw_cells psegs m (S1 + 160) [C8 w160] -> rw_cells psegs m (S1 + 168) [C8 w168] ->
    rw_cells psegs m (S1 + 176) [C8 w176] ->
    trrec_okA L m S1 (bv_unsigned x8) ->
    In (AMALLOC_PC :: A18_segA.A18_RET_MAL4
          :: (if bv_unsigned x8 + 16 <? al_top L then [A_MAIN_TR_RA] else []))
       (al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) s
      (zx18c_postA L RNG S1 vA lo n v d s LB m FR fc w160 w168 w176 x3 x8 x20 x22 x23 x24 x25 x27)
      (MS (mkR (wz A18_segA.A18_RET_MAL4) (wz S1) x3 (wz RATP_A) x5 x6 x7 x8 (wz S1) (wz (16 + n)) x11 x12
               x13 x14 x15 x16 x17 (wz (16 + n)) x19 x20 (wz SHB) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE S0 S1H S1T VFR LOK2 C496 C160 C168 C176 TR UTR RV.
    pose proof PRE as (V & WF & AL & LIVE & LR & NR & HA & VF & VR & MI & ST & LOA & LOS & SP16 & STOP & RT & SZV & SZS
                       & FSTK & FIMG & FV & FVS).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (RM2 : 4096 <= A18_segA.A18_RET_MAL4 < 2 ^ 64 /\ A18_segA.A18_RET_MAL4 <> AMALLOC_PC)
      by (unfold A18_segA.A18_RET_MAL4, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; cbn; lia).
    pose proof RM2 as (RM0 & RMP).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (S1G : 2 ^ 32 <= S1) by lia.
    assert (VB : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in VR; lia).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_unwA L RNG m S1 lo A18_segA.A18_RET_MAL4 x8
                ltac:(lia) ltac:(lia) TR FSTK UTR) as (S0NE & tr & UNW).
    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_getD.
    cbv beta zeta.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    cbv beta iota.
    replace (Z.of_N (16 + Z.to_N n)) with (16 + n) by (rewrite N2Z.inj_add, Z2N.id by lia; reflexivity).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply ASegKitA.aef_malloc_jmpS.
    apply evt_done. cbv beta.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_liftP_bind RNG (amallocD RESV (16 + n)) _ d s
              (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                 match r with
                 | Some p => psa_so s' = psa_so s
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
                          (wz A18_segA.A18_RET_MAL4) (wz S1) x3 (wz RATP_A) x8 (wz S1) (wz (16 + n)) x19 x20 (wz SHB) x22
                          x23 x24 x25 (wz vA) x27 FR fc (psa_m s) LB (16 + n) lo m (psa_m s', Some p) RNG' ms'
                 | None => False
                 end)).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_amalloc.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_malloc AI L RNG
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m s) LB (16 + n) lo tr RESV);
          rewrite ?unsigned_lit by lia;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX.
        all: first [ exact HA | exact MI | exact ST | exact RV | exact LOA | exact UNW | exact S0NE | exact SP16
                   | exact RMP | reflexivity
                   | (eapply rng_sub; [exact FSTK| lia| lia])
                   | lia ].
      - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
    intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction].
    destruct HQ1 as (SOE & LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                     & EMS & MI2 & ST2 & HPR & RR).
    subst ms'. cbn [snd fst] in RR. destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0'.
    cbv beta iota.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_modify_ret.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI2, ST2, BLK.
    rewrite unsigned_lit in HPR, ST2 by lia.
    assert (MAL : zinl_malA AI L RNG RNG' S1 n lo s s' LB m m2 p A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA.
      split; [exact LE|]. split; [exact SOE|]. split; [exact MI2|]. split; [exact ST2|].
      split; [exact HPR|]. split; [exact BR|]. split; [exact HA2|]. split; [exists junk2; exact BLK|].
      split; [exact RA| exact RAS]. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA_ok AI L RNG RNG' S1 vA n lo v d s s' LB m
                m2 p A PRE MAL) as (AR & MP).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
    assert (R160 : rng RNG' (S1 + 160) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    assert (R168 : rng RNG' (S1 + 168) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    assert (R176 : rng RNG' (S1 + 176) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    assert (C160m : rw_cells psegs m2 (S1 + 160) [C8 w160]).
    { refine (keep_cells CI LB S1 m m2 (S1 + 160) _ HPR C160 _). left. left.
      change (Z.of_nat (cells_size [C8 w160])) with 8. lia. }
    assert (C168m : rw_cells psegs m2 (S1 + 168) [C8 w168]).
    { refine (keep_cells CI LB S1 m m2 (S1 + 168) _ HPR C168 _). left. left.
      change (Z.of_nat (cells_size [C8 w168])) with 8. lia. }
    assert (C176m : rw_cells psegs m2 (S1 + 176) [C8 w176]).
    { refine (keep_cells CI LB S1 m m2 (S1 + 176) _ HPR C176 _). left. left.
      change (Z.of_nat (cells_size [C8 w176])) with 8. lia. }
    eapply (A18_segA.a18A_mal4 FR fc S1 vA _ RNG' m2 A w160 w168 w176);
      [ lia | exact C160m | exact C168m | exact C176m | exact MI2 | exact S0 | exact S1H
      | exact R160 | exact R168 | exact R176
      | intros E; exfalso; lia | intros _ ].
    destruct MP as (MP1 & MP2 & MP3 & MP4 & MP5 & MP6 & MP7 & MP8 & MP9 & MP10 & MP11 & MP12 & MP13 & MP14 & MP15 & MP16
                    & MP17).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (MSETF RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m2 A 0 (16 + n));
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
    assert (MSET : zinl_msetA S1 A (16 + n) m2 m3).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA.
      split; [exact FL|]. split; [exact AG|]. split; [exact SZ3|]. split; [exact GR| exact MI3]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA_ok AI L RNG RNG' S1 vA n lo v d s s' LB
                  m m2 m3 p A PRE MAL MSET) as LP.
    destruct LP as (V3 & MI3' & ST3 & SZV3 & BZ & SAZ & A0 & A16 & ALOB & BV & SB1 & SB2 & SH0 & SHLO & RA3 & RSA3 & RV3
                    & RVS3 & FRK).
    pose proof (proj1 (rw_app psegs m3 A [C8 (wz 0)] _) BZ) as [BZ0 BZr].
    change (Z.of_nat (cells_size [C8 (wz 0)])) with 8 in BZr.
    pose proof (proj1 (rw_app psegs m3 (A + 8) [C8 (wz 0)] _) BZr) as [BZ8 _].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_app _ m3 (Z.shiftr A 3 + SHB)
                         [Z_to_bv 8 0] [Z_to_bv 8 0]) SAZ) as [SA0 SA1].
    change (Z.of_nat (length [Z_to_bv 8 0])) with 1 in SA1.
    assert (ESH : Z.shiftr (A + 8) 3 = Z.shiftr A 3 + 1).
    { replace (A + 8) with (A + 8 * 1) by lia. apply shr3_add; [clear - A16; Z.div_mod_to_equations; lia| lia| lia]. }
    assert (R496 : rng RNG' (S1 + 496) 8) by (eapply rng_sub; [exact FSTK2| lia| lia]).
    assert (C496' : rw_cells psegs m3 (S1 + 496) [C8 (wz (vA + 176))])
      by (apply (FRK _ _ C496); [lia| change (Z.of_nat (cells_size [C8 (wz (vA + 176))])) with 8; lia]).
    assert (C160' : rw_cells psegs m3 (S1 + 160) [C8 w160])
      by (apply (FRK _ _ C160); [lia| change (Z.of_nat (cells_size [C8 w160])) with 8; lia]).
    assert (C168' : rw_cells psegs m3 (S1 + 168) [C8 w168])
      by (apply (FRK _ _ C168); [lia| change (Z.of_nat (cells_size [C8 w168])) with 8; lia]).
    assert (C176' : rw_cells psegs m3 (S1 + 176) [C8 w176])
      by (apply (FRK _ _ C176); [lia| change (Z.of_nat (cells_size [C8 w176])) with 8; lia]).
    assert (AMR : amem_rng A (16 + n)).
    { pose proof BR as (BK & _ & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
      unfold amem_rng, SHB, HIGHMEM_LO. destruct BK as [[B1 B2]|[B1 B2]]; [left| right]; lia. }
    eapply (A18_segA.a18A_link4 FR fc S1 vA _ RNG' m3 v A (16 + n) (wz 0) (wz 0) w160 w168 w176);
      [ lia | exact AMR | lia | lia | exact S1H | exact VR | exact MI3' | lia | exact VFR
      | unfold VSIZE in BV |- *; lia
      | exact V3
      | exact SA0
      | rewrite ESH; replace (Z.shiftr A 3 + 1 + SHB) with (Z.shiftr A 3 + SHB + 1) by lia; exact SA1
      | exact C496' | exact C160' | exact C168' | exact C176' | exact BZ0 | exact BZ8
      | eapply rng_sub; [exact RSA3| lia| lia]
      | rewrite ESH; eapply rng_sub; [exact RSA3| lia| lia]
      | exact R496 | exact R160 | exact R168 | exact R176 | exact RV3
      | eapply rng_sub; [exact RA3| lia| lia]
      | eapply rng_sub; [exact RA3| lia| lia]
      | ].
    intros m' MU WM MI' HC0 HC8 V' z10 z11.
    apply evt_done.
    pose proof (A_copyZA.vat_arena_liveA m' vA _ V') as (CVA' & CVL').
    assert (LINK : zinl_linkA vA n v A m3 m').
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA.
      split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split.
      - apply (proj2 (rw_app psegs m' A [C8 (wz (mv_arena v))] [C8 (wz (16 + n))])).
        split; [exact HC0| change (Z.of_nat (cells_size [C8 (wz (mv_arena v))])) with 8; exact HC8].
      - apply (proj2 (rw_app psegs m' (vA + 176) [C8 (wz A)] [C8 (wz (mv_live v + (16 + n)))])).
        split; [exact CVA'|]. change (Z.of_nat (cells_size [C8 (wz A)])) with 8.
        replace (vA + 176 + 8) with (vA + 184) by lia. exact CVL'. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA_ok AI L RNG RNG' S1 vA n lo v d s s'
                  LB m m2 m3 m' p A PRE MAL MSET LINK LOK2) as RAW.
    unfold zx18c_postA. cbv beta.
    split; [exact LE|].
    do 15 eexists. split; [reflexivity|]. split; [exact RAW| reflexivity].
  Qed.
End Zx18A.
