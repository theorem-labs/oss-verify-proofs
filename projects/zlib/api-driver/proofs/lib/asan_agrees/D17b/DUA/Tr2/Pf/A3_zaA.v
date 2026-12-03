(*                      (api r2         , ASan pin         , lps         ): D17b/DUA/Tr2/Pf/A3_zaA.v = THE GRANT OF ARM 3's
   INLINED dsl_zalloc(112) on the r2 ASan target_run, for row A_A03's proof. Base:            relabel/e11
   D17b/DUA/Tr2/Sp/A3_zaA.v (the 11-15         D17b/DUA/Sp/A3_zaA.v r1, replay-free, relabelled and repathed), FITTED to
   r2 by hand to my r2 walk rows (Pf/A_A03_rows, published         ):
   - the 11-15 rows A3_segA.a3A_m / a3A_k are replaced by mine (A_A03_rows.a3A_m / a3A_k); V is in s10 on r2 (11-15: s11);
   - r2's a3A_m also sets s3 := s6 (the window bits); r2's a3A_k reads the shadow base from frame word 456 (11-15: 512)
     and &V.arena from frame word 496 (11-15: 472), checks a THIRD shadow byte (the block + 80, the zalloc hook's word),
     and moves s6 := s5 (the memory level), s5 := [S1 + 176] (the level, parked by A_A03_rows.a3A_s176); a1 is not
     fixed at its end;
   - so za3_siteA takes the frame words 496 / 456 / 176 (the last one's value [lvw] a parameter), and its post's register
     file is r2's; the third shadow byte comes from the heap interface's block shadow (AI_block) at malloc's memory,
     carried over memset by its agree_out (as A_zinlA.zinl_msetA_ok does for the first two);
   - the trampoline: r2's                          (tramp_alloc_raw_malloc, then __interceptor_trampoline_malloc).
   THE PATH:                          ; malloc(128) through the heap interface (AI_malloc, the unwinder's premise by
   A_zinlA.zinl_unwA) ; A_A03_rows.a3A_m (the NULL test, memset's arguments) ; __asan_memset (MSETF) ;
   A_A03_rows.a3A_k (the link's four stores behind their three shadow checks) ; the machine at target_run+0x2314
   (A_A03_rows.A3_Z) with a0 = the block + 80, s8 = the block.
   The memory side is A_zinlA's raw layer, cited. THE POST (za3_postA): the model's result (true, A_zallocA.zgrantA d p
   128), A_zinlA.zinl_rawA at the site's sp, the machine at A3_Z. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA A_zinlA A_copyZA ASegKitA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A03_rows.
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

(* a byte outside what __asan_memset changed: the block, its stack window and that window's shadow (A_zinlA's local
   tactic, word for word; a Local Ltac there, so restated here) *)
Local Ltac notin_fr :=
  let HH := fresh "HH" in
  intros HH;
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.StackA.stk_out OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
  unfold shadow_of, nshz, SHB in HH;
  rewrite ?Z2Nat.id in HH by (rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  rewrite ?Z.shiftr_div_pow2 in HH by lia;
  Z.div_mod_to_equations; lia.

Section Za3A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Variable RESV : list (Z * Z).

  (** THE POST. [r] = (true, d') of the model's dsl_zalloc: the granted outcome only (the cap holds at the entry). r2's
      register file at A3_Z: a0 = the block + 80, a3 = the shadow base, s3 = the entry's s6 (the window bits), s5 =
      [lvw] (the level, frame word 176), s6 = the entry's s5 (the memory level), s8 = the block, s10 = V *)
  Definition za3_postA (L : alayout) (RNG : footprint) (S1 vA lo : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (lvw x3 x8 x18 x20 x21 x22 x23 x25 x27 : word)
      : bool * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      fp_le RNG RNG'
      /\ exists (p : aptrA) (A : Z) (m' : mem) (ra t0 t1 t2 a1 a2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
           r = (true, zgrantA d p 128)
           /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_rawA AI L RNG' S1 vA 112 lo v s s' LB m m' p A
           /\ ms' = MS (mkR ra (wz S1) x3 (wz RATP_A) t0 t1 t2 x8 (wz S1) (wz (A + 80)) a1 a2
                            (wz SHB) a4 a5 a6 a7 x18 x22 x20 lvw x21 x23 (wz A) x25 (wz vA) x27 t3 t4 t5 t6)
                       FR (wz A_A03_rows.A3_Z) fc None m' (seg_rom psegs).

  (** THE SITE's GRANT: from A_zinlA's raw entry at the site's sp (= s1), the cap known to hold, the three frame words
      the link loads (the address of V.arena at 496, the shadow base at 456, the level at 176), target_run's record at
      the site's memory and the trace's row (A_zinlA.zinl_unwA's premises) *)
  Lemma za3_siteA : forall (L : alayout) (RNG : footprint) (S1 vA lo : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32) (lvw : word)
      (x3 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA AI L RNG S1 vA 112 lo v d s LB m ->
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> S1 + 672 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    mv_live v + 128 <= 4194304 ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (S1 + 176) [C8 lvw] ->
    trrec_okA L m S1 (bv_unsigned x8) ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC :: A_A03_rows.A3_RET_MAL
          :: (if bv_unsigned x8 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L
              then [A_MAIN_TR_RA] else []))
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N 112) d) s
      (za3_postA L RNG S1 vA lo v d s LB m FR fc lvw x3 x8 x18 x20 x21 x22 x23 x25 x27)
      (MS (mkR (wz A_A03_rows.A3_RET_MAL) (wz S1) x3 (wz RATP_A) x5 x6 x7 x8 (wz S1) (wz 128) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE S0 S1H S1T LOK2 C496 C456 C176 TR UTR RV.
    pose proof PRE as (V & WF & AL & LIVE & LR & NR & HA & VF & VR & MI & ST & LOA & LOS & SP16 & STOP & RT & SZV & SZS
                       & FSTK & FIMG & FV & FVS).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (RM2 : 4096 <= A_A03_rows.A3_RET_MAL < 2 ^ 64
                  /\ A_A03_rows.A3_RET_MAL <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC)
      by (unfold A_A03_rows.A3_RET_MAL, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; cbn; lia).
    pose proof RM2 as (RM0 & RMP).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (VB : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in VR; lia).
    (* the unwinder's premise of the malloc call *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_unwA L RNG m S1 lo A_A03_rows.A3_RET_MAL x8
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
                          (wz A_A03_rows.A3_RET_MAL) (wz S1) x3 (wz RATP_A) x8 (wz S1) x18 x19 x20 x21 x22 x23 x24 x25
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
    (* r2: the block's shadow byte 10 (the zalloc hook's word, the block + 80) at malloc's memory: the heap interface's
       block shadow *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2
                  (or_introl eq_refl)) as (_ & _ & _ & _ & ABS & _).
    pose proof BR as (BK & _ & _ & B16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    assert (AMR : amem_rng A 128).
    { unfold amem_rng, SHB, HIGHMEM_LO. destruct BK as [[B1 B2]|[B1 B2]]; [left| right]; lia. }
    assert (SA10m2 : u8ro psegs m2 (Z.shiftr A 3 + SHB + 10) [Z_to_bv 8 0]).
    { unfold u8ro, bytes_at.
      split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
      split; [cbn [length]; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
      intros i Hi. cbn [length] in Hi. destruct i as [|i]; [|lia]. cbn [nth_error].
      pose proof (ABS 10 ltac:(lia) ltac:(lia)) as E.
      unfold mrd.
      replace (wa (Z.shiftr A 3 + SHB + 10 + Z.of_nat 0))
        with (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A + 10))
        by (f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia).
      rewrite E. reflexivity. }
    eapply (A_A03_rows.a3A_m FR fc S1 vA _ RNG' m2 A); [lia | intros E; exfalso; lia | intros _].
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
    (* the block's two header words, its three shadow bytes *)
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
    assert (ESH80 : Z.shiftr (A + 80) 3 = Z.shiftr A 3 + 10).
    { replace (A + 80) with (A + 8 * 10) by lia. apply shr3_add; [clear - A16; Z.div_mod_to_equations; lia| lia| lia]. }
    (* r2: the third shadow byte, over memset (it wrote the block and its own stack window) *)
    assert (SA10 : u8ro psegs m3 (Z.shiftr (A + 80) 3 + SHB) [Z_to_bv 8 0]).
    { rewrite ESH80. replace (Z.shiftr A 3 + 10 + SHB) with (Z.shiftr A 3 + SHB + 10) by lia.
      unfold u8ro in SA10m2 |- *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_agree; [exact SA10m2| exact AG|].
      intros i Hi. cbn [length] in Hi. assert (I0 : i = 0%nat) by lia. subst i.
      clear - AMR ALOB LOS LOA LO0 AR ALO.
      unfold amem_rng, SHB, HIGHMEM_LO in AMR.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
      notin_fr. }
    assert (R80 : rng RNG' (Z.shiftr (A + 80) 3 + SHB) 1).
    { rewrite ESH80.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RAS| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
    assert (R496 : rng RNG' (S1 + 496) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]).
    assert (R456 : rng RNG' (S1 + 456) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]).
    assert (R176 : rng RNG' (S1 + 176) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]).
    assert (C496' : rw_cells psegs m3 (S1 + 496) [C8 (wz (vA + 176))])
      by (apply (FRK _ _ C496); [lia| change (Z.of_nat (cells_size [C8 (wz (vA + 176))])) with 8; lia]).
    assert (C456' : rw_cells psegs m3 (S1 + 456) [C8 (wz SHB)])
      by (apply (FRK _ _ C456); [lia| change (Z.of_nat (cells_size [C8 (wz SHB)])) with 8; lia]).
    assert (C176' : rw_cells psegs m3 (S1 + 176) [C8 lvw])
      by (apply (FRK _ _ C176); [lia| change (Z.of_nat (cells_size [C8 lvw])) with 8; lia]).
    eapply (A_A03_rows.a3A_k FR fc S1 vA _ RNG' m3 A (mv_live v) (wz (mv_arena v)) (wz 0) (wz 0) lvw);
      [ exact AMR | exact VR | lia | exact S0 | lia | exact MI3' | lia
      | exact SA0
      | rewrite ESH; replace (Z.shiftr A 3 + 1 + SHB) with (Z.shiftr A 3 + SHB + 1) by lia; exact SA1
      | exact SA10
      | exact C496' | exact C456' | exact C176' | exact CVA3 | exact CVL3 | exact BZ0 | exact BZ8
      | unfold VSIZE in BV |- *; lia
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| lia| lia]
      | rewrite ESH; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| lia| lia]
      | exact R80
      | exact R496 | exact R456 | exact R176
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RV3| unfold VSIZE; lia| unfold VSIZE; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RV3| unfold VSIZE; lia| unfold VSIZE; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA3| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA3| lia| lia]
      | ].
    intros m' y11' MU WM MI' HC0 HC8 HCV0 HCV8.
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
    unfold za3_postA. cbv beta.
    split; [exact LE|].
    do 17 eexists. split; [reflexivity|]. split; [exact RAW| reflexivity].
  Qed.
End Za3A.
