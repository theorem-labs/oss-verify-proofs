(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 DRAFT over the
   mover's twin, PORTED TO THE ORIGINAL. A LABELLED       of                      r0 (its statements are with
              for ruling): it proves frag_E0_stmtA and changes no statement. The raw walks are Orig/DUA/Sp/A_tr_E0's;
   the kit is my Orig/DUA/Sp/ASpKitE0 edition.
   WHAT DIFFERS FROM THE TWIN: the frame words the release reads are the contract's 328 (the CONFIG POINTER, loaded
   into s4) and 472 (&V.arena), cut out of the frame cells ([slots_e0A]); the next block rides in s2; free is called
   at sp = s1, so the heap interface's stack premise, its unwinder premise and its client view are at ac_s1 F;
   the frame predicate is [sprivXA]. *)
(*            ((e) the ASan spine, r0 DRAFT,           , over ArmStmtA r10 / A_minvA r5): frag_E0, the arena release
   "while (b) { next = *b; free(b); b = next; }" (A_tr_E0's head, body and tail), from EndedA to FreedA. Each free goes
   through the heap interface's AI_free with target_run's own unwinder record (ASpKitE0.aunw_trA), and the invariant
   rides across it by the client view at target_run's sp (ASpKitE0.free_keepA). The image-range hypotheses are
            's H17 names (arm_machA's aci_*A); GS_SPINE is arm_machA's gs_spineA. *)
(*                        (row A_S09_E,               ;                     ): D17b/DUA/Tr2/Sp/A_fr_E0.v, the r2 ASan proof of
   A_S09_E.frag_E0_stmtA (the Seg text's statement; ASpFrags is no r2 text) from           's             edition of the 11-15        
   D17b/DUA/Sp/A_fr_E0.v (0 replay lines). r2 changes: my r2 walks A_tr_E0_head / _body / _tail (A_tr_E0           the frame
   words 336 = config_len, 392 = 8208 (the NEW s3 load) and 496 = &V.arena, by an r2 slots_e0A over ArmStmtA.aflo_cells; the
   post's s3 = 8208 / s4 = config_len); A_tr_J's r2 lregs0 takes the frame base (FB = ac_fr F); the r2 callee-saved file
   s5 .. s11 = 1, SHB, shadow(fr), fr + 160, V + 576, V, V + 192 (ASpInv.lregsA) in free's call. Every other line is the 11-15 text's. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitE0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_E0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA ArmReadA AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S09_E.   (* r2: the row's fixed statement *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.   (* r2: A_TR_REL / A_TR_SUM, after ArmStmtA as in A_S09_E *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_fr_E0 () := KReplay.lz_vm "##8]I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr28ArmStmtA5atrsA!swpscrA00C9!swT3Lib4Step8rw_cellsC:!td]5DAImg5psegsC!uTk:aflo!tj%K!x115Logic3and01C56Stdlib6ZArith6BinInt1Z3add!yy>Z!yTI1K!yT;4list02I!wBY5Cells4cell00K!sje1C!}#@7Z_to_bv!wcnt_cfg_len!v@B1I!x'<0!t]l7A_V_OFFC<!swa2Sp7ASpKitB>!|#'_takeB!y~<6of_natC!x2_:!t7%sizeC!vL+5Lists7ListDef6first!w3=3nat!{9/!sE71!t';5skipn!v[xskipB".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.

Section FrE0A.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis GS_SPINE : forall m, glob_shzA m -> glob_shzS m /\ shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO).
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** PenvA's memory half across an allocator call:          's A_ksiteA.penvA_m_zkeepA (H22), stated as given *)
  Hypothesis PENV_ZK : forall F LB sp m m' L RNG st LB0 L' RNG' st' LB',
    actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zpresA AI LB sp (V_A F) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB0 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m'.

  (** the frame words the release reads: the config pointer (328) and &V.arena (472) *)
  (** Orig/: over the contract's 71 words (the twin: the patched record's 192 = the config length, 328 = &V.arena) *)
  (* r2: the three words the r2 head reads (ArmStmtA.aflo_cells, 8-byte cells from the frame base): 336 = at_cfg_len (cell 42),
     392 = 8208 (cell 49), 496 = &V.arena = FB + A_V_OFF + 176 (cell 62); the cut as ASpKitW.slots_scA's (rw_cells_takeB / skipB) *)
  Lemma slots_e0A : forall m A FB T X, rw_cells psegs m A (aflo_cells FB T X) ->
    rw_cells psegs m (A + 336) [C8 (Z_to_bv 64 (at_cfg_len T))] /\ rw_cells psegs m (A + 392) [C8 (Z_to_bv 64 8208)]
    /\ rw_cells psegs m (A + 496) [C8 (Z_to_bv 64 (FB + A_V_OFF + 176))].
  Proof.
    ltac2:(KReplay.run1z (kr_t_A_fr_E0 ()) [] "##7Dp%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1S16O1g002;Q10Q11Q!sD'pB1000g002]S17Q17g003;g004Lg005]S18g006bS19f4f3g007jS1:f2f1f0O3O4g009>S1;Q18Q19f5g009YS1<f4g00:6S1=!tr2:TS1>!s4$!s+%!t~$S1?!t^%!s$+2g00;9S1@g00;YS1Ag00<]S1Bg00=aS1CQ16g00>Gf2O1O2!uT$?[S1DQ1AO1!th&@!te+Q1<f4Q!t[0>!s213!tO2!tS$Q1@Q1AQ1BQ!t?$!sg1!sj/5!sb5O1Q!t\-S1E!tZ>!sq%!s%+!tZI<Q1<!wY$@VO2!sv7!vr12!ta5F!w,$AgS1G!te&g00CAS1Hg00CaS1Ig00DiS1JQ!wG$EHS1KQ!s%~!s%Bg00EgS1L!v=6!s$dS1MQ1:f3f2f1O3S1NO!wL%2S1Og00FFS1P!wF$MQ1NO3S1Q!tb$L!z8$FdS1Rf5f4Q1NQ1Mf0O5O5!x^,OQ!v`$!sW'Q1QO3O4f0i202H1pB2120Q1;Q1EQ1FQ!wS+Q1HQ1I!sb-!s%5M!u;3SQ!u0/TQ!u'&!s=%S1U!tR,!t~,S!t~3T!t~3U!t~%!tx'!toN!s%5SO1!s$;S1V!u50W!u5'!s=%S1X!u57V!u53W!u53X!u5/O4O4i211HpB0121i221X!s1$2i231T!s1$3i242FB!s2$4i251A!s1$5i261m!s1$6o").
Qed.

  (** a block's first shadow byte, as a one-byte read fact *)
  Lemma u8ro_byteA : forall (m : mem) x b, m (Mem.wa x) = Some b -> AddrA.img_hi <= x -> x + 1 <= 2^64 -> u8ro psegs m x [b].
  Proof.
    intros m x b H H1 H2. unfold u8ro, bytes_at. split; [lia|]. split; [cbn; lia|]. intros [|i] Hi; [| cbn in Hi; lia].
    cbn [nth_error]. rewrite Z.add_0_r. rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia). exact H.
  Qed.

  (** the chain's head is 0 or the first block's address *)
  Lemma arena_head_rangeA : forall (m : mem) head ar LA L RNG st LB, arena_chain psegs m head ar LA ->
    AHEAPa L RNG st LB m -> (forall b, In b LA -> In (to_ablock b) LB) -> 0 <= head < 2^64.
  Proof.
    intros m head [|[b t] ar] [|[[b' A] sz] LA] L RNG st LB CH HP SUB; cbn in CH; try contradiction; [lia|].
    destruct CH as (E1 & E2 & E3 & A0 & _). subst.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (SUB _ (or_introl eq_refl)))
      as (_ & B0 & B). cbn in B0, B. pose proof (@ATOP_hi rc). lia.
  Qed.

  (** the release loop from its body's entry (a0 = the current block, non-NULL) *)
  Lemma e0_loopA : forall ar LA F K SPE RNG (d : DS) st m m0 c head T sv
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> unw_okA F SPE sv ->
    arena_chain psegs m head ar LA -> head <> 0 ->
    AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m ->
    VAT psegs m (V_A F) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> 0 <= mv_arena c < 2^64 ->
    statics0A m -> shz0 psegs m (V_A F) A_V_SIZE -> BaseA glob_shzA F d st m -> vhull_okA RNG m (V_A F) ->
    sprivXA F SPE T sv m -> presFA AI F (winFA F SPE) m0 m -> frm0 fc ->
    ImplA.implMDA RNG (free_blocksD afreeD ar d) st
      (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'   (* release path *)
         /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32)
                   (m' : mem),
              ms' = MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 x19 x20 y28 y29 y30 y31)
                       FR' (Z_to_bv 64 A_TR_SUM) fc' None m' (seg_rom psegs)
              /\ frm0 fc' /\ snd r = d /\ FreedA hp AI glob_shzA F RNG' d st' m' /\ sprivXA F SPE T sv m'
              /\ presFA AI F (winFA F SPE) m0 m')
      (MS (lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 head) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
          FR (Z_to_bv 64 A_TR_E0B0) fc None m (seg_rom psegs)).
  Proof.
    induction ar as [|[p t] ar IH];
      intros LA F K SPE RNG d st m m0 c head T sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
        SP FP UW CH HNZ HP V REL WF AR S0 SZV BASE VHU SPR PR0 FRM.
    { destruct LA; cbn in CH; [exfalso; exact (HNZ CH)| contradiction]. }
    destruct LA as [|[[p' A] sz] LA']; [cbn in CH; contradiction|].
    cbn in CH. destruct CH as (Ep & Et & Eh & A0 & TR & next & CELLS & CH'). subst p' sz head.
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    assert (TSR : SPE - 720 <= ac_s1 F <= SPE - 704) by lia. clear TS.
    unfold ARM_STACK_A in ALS.
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
    assert (STK1 : stk psegs m (ac_lo F) (ac_s1 F)) by (exact (proj1 (stk_split _ _ _ (ac_s1 F) _ STK ltac:(lia)))).
    pose proof UW as (U1 & U2 & U3 & CS & UM & UF).
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0. Z.div_mod_to_equations. lia. }
    set (LB :=map to_ablock (ac_lb F ++ (p, A, t) :: LA') ++ ac_fk F) in *.
    assert (INH : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A t) LB).
    { subst LB. apply in_or_app. left. apply in_map_iff. exists (p, A, t). split; [reflexivity|].
      apply in_or_app. right. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A t HP INH)
      as (NB & (ABK & N0 & ATP & A16) & RA & RSH & ASH & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK.
    assert (SZA : u8ro psegs m (shadow_of A) [Z_to_bv 8 0]).
    { pose proof (ASH 0 ltac:(lia) ltac:(lia)) as SB. rewrite Z.add_0_r, shad_shadow_ofA in SB.
      replace (8 * 0 + 8 <=? t) with true in SB by (symmetry; apply Z.leb_le; lia).
      apply u8ro_byteA; [exact SB| rewrite shadow_of_div; unfold SHB; pose proof (div8_bounds A); lia|
                         rewrite shadow_of_div; unfold SHB; pose proof (div8_bounds A); lia]. }
    assert (RSA : rng RNG (shadow_of A) 1).
    { rewrite <- shad_shadow_ofA. eapply ExecF.rng_sub'; [exact RSH|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen. rewrite ?Z.shiftr_div_pow2 by lia.
      Z.div_mod_to_equations. lia. }
    assert (RA16 : rng RNG A 16) by (eapply ExecF.rng_sub'; [exact RA| lia]).
    assert (NR : 0 <= next < 2^64)
      by (eapply (arena_head_rangeA m next ar LA' (ac_L F) RNG (psa_m st) LB CH' HP);
          intros b Hb; subst LB; apply in_or_app; left; apply in_map; apply in_or_app; right; right; exact Hb).
    (* the walk to free's entry *)
    cbn [free_blocksD].
    apply A_zallocA.implMDA_prefix.
    change (lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)   (* r2: A_tr_J's lregs0 takes the frame base *)
              x1 x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    apply (A_tr_E0_body RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) A next t m FR fc
             x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31);
      [lia| lia| exact CELLS| exact RA16| exact SZA| exact RSA| exact MEMI|].
    intros y11. apply ExecF.evtF_done. unfold lregs0.
    (* free(A) through the heap interface (Orig/: at sp = s1; the callee-saved file is the original loop's) *)
    eapply (A_zallocA.implMDA_liftP_bind RNG (afreeD p) _ d st
              (fun (u : unit) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => psa_so s' = psa_so st
                 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.afree_post CI AHEAPa (ac_L F) RNG
                      (Z_to_bv 64 A_TR_FRA0) (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A)
                      (Z_to_bv 64 SPE) (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 next) x19 x20
                      (* r2: s5 .. s11 = ASpInv.lregsA's x21 .. x27 *)
                      (Z_to_bv 64 1) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (ac_fr F + 160))
                      (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (V_A F + 192))
                      FR fc (psa_m st) LB p (ac_lo F) m (psa_m s') RNG' ms')).
    { apply implMDA_afreeA.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_free AI (ac_L F) RNG
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m st) LB p A t (ac_lo F)
                  (atr_unw (ac_L F) (Z_to_bv 64 SPE) (sv1 sv)));
          rewrite ?unsigned_lit by (unfold A_TR_FRA0; lia);
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK.
        all: first [ exact HP | exact INH | exact MEMI | exact STK1 | reflexivity | lia
                   | (eapply aunw_trA; [exact AOK| exact SPR| exact UW| exact ESP| lia| lia| exact SPE16| exact TOPB
                                       | rewrite unsigned_lit by (unfold A_TR_FRA0; lia); exact UF| exact U3
                                       | eapply ExecF.rng_sub'; [exact FP1| lia]])
                   | (unfold A_TR_FRA0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; cbn; lia)
                   | (Z.div_mod_to_equations; lia)
                   | (eapply ExecF.rng_sub'; [exact FP1| lia]) ].
      - cbv beta. intros r RNG' ms' PO. split; [reflexivity| exact PO]. }
    cbv beta. intros [] st1 RNG1 ms1 (SOE & PO).
    destruct PO as (LE & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & EMS & MI1 & ST1 & PRES1 & HP1).
    subst ms1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP) as ND.
    subst LB. rewrite (lb_remove_midA p (ac_lb F) LA' A t (ac_fk F) ND) in PRES1, HP1.
    rewrite (unsigned_lit (ac_s1 F)) in ST1, PRES1 by lia.
    destruct (free_keepA AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                F SPE RNG RNG1 d st st1 m m1 T sv c LA' next ar _ AOK FK5 ESP ltac:(lia) SAB HP
                ltac:(intros b Hb; apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb]; [left| right; exact Hb];
                      rewrite map_app in Hb |- *; apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb];
                      [left; exact Hb| right; right; exact Hb])
                HP1 PRES1 MI1 ST1 SOE V S0 SZV BASE SPR CH' VHU LE
                (PENV_ZK F _ (ac_s1 F) m m1 _ _ _ _ _ _ _ _ (actx_okA_site F AOK) (fun a Ha HC _ => PRES1 a Ha HC) HP HP1
                   ltac:(destruct BASE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PEN0);
                         exact PEN0)))
      as (V1 & S01 & SZV1 & BASE1 & SPR1 & CH1 & PR1 & VHU1).
    (* back from free: b = next; test *)
    apply A_zallocA.implMDA_prefix.
    replace (ret_pc (Z_to_bv 64 A_TR_FRA0)) with (Z_to_bv 64 A_TR_FRA0)
      by (symmetry; apply ret_pc_even; [unfold A_TR_FRA0; lia| reflexivity]).
    change (mkR (Z_to_bv 64 A_TR_FRA0) (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) t0 t1 t2
                (Z_to_bv 64 SPE) (Z_to_bv 64 (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 next) x19 x20
                (Z_to_bv 64 1) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (ac_fr F + 160))   (* r2 file *)
                (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (V_A F + 192)) t3 t4 t5 t6)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              (Z_to_bv 64 A_TR_FRA0) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 next) x19 x20 t3 t4 t5 t6).
    apply (A_tr_E0_tail RNG1 _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) next m1 FR fc
             (Z_to_bv 64 A_TR_FRA0) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 t3 t4 t5 t6); [exact NR| |].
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
      { eapply (IH LA' F K SPE RNG1 d st1 m1 m0 c next T sv); try eassumption.
        - (* release path: fpA across the free's fpk, the heap at RNG1 over the context's fake frames *)
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk_ok AI F RNG RNG1 RNG1 (psa_m st1) _ m1 AOK HP1 LE FP).
        - eapply presFA_trans; eassumption. }
      cbv beta. intros r st' RNG' ms' (LE2 & REST). split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; eassumption| exact REST].
  Qed.

  Lemma frag_E0_proofA : A_S09_E.frag_E0_stmtA hp AI glob_shzA.
  Proof.
    unfold A_S09_E.frag_E0_stmtA.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP EN SPR SLI UW DC DINV FRM.
    destruct EN as (c & LA & V & REL & WF & CH & HP & S0 & SZV & BASE & VHU).
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    assert (TSR : SPE - 720 <= ac_s1 F <= SPE - 704) by lia. clear TS.
    destruct (frame_ctxA _ _ _ _ SP FP) as (S1L & S1H & RS1).
    unfold ARM_STACK_A in ALS.
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
    assert (AR : 0 <= mv_arena c < 2^64).
    { eapply (arena_head_rangeA m _ _ LA (ac_L F) RNG (psa_m st) _ CH HP). intros b Hb. apply in_or_app. left. apply in_map.
      apply in_or_app. right. exact Hb. }
    assert (WFC : vmc_wf c).
    { pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA [] m (ac_buf F) ltac:(unfold LBa; rewrite app_nil_r; exact HP)
                    ltac:(apply in_or_app; left; exact INB)) as (BK & _ & BB).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BK.
      pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
      eapply (ArmReadA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF); try exact AR;
        [unfold Prelim.zlength in *; lia..| exact (proj1 (ArmReadA.VAT_lengthsA (fun _ _ _ _ _ => True) glob_shzA _ _ _ V))]. }
    (* the two frame words, cut out of the contract's frame cells *)
    destruct (sprivXA_open _ _ _ _ _ SPR) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF0 & SR0 & AK0).
    pose proof (aframe_loA _ _ _ _ _ _ _ _ _ AF0) as P1.
    destruct (slots_e0A _ _ _ _ _ P1) as (SL336 & SL392 & SL496).   (* r2: three words *)
    pose proof SLI as (_ & _ & _ & ECL & _).   (* r2: at_cfg_len T = zlength (k_cfg K) *)
    rewrite ECL in SL336.
    unfold arena_releaseD. apply A_zallocA.implMDA_getD.
    apply A_zallocA.implMDA_prefix.
    change (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)   (* r2: A_tr_J's lregs0 takes the frame base *)
              x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    change (Z_to_bv 64 A_TR_REL) with (Z_to_bv 64 A_TR_REL0').
    apply (A_tr_E0_head RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (zlength (k_cfg K)) 8208 c m FR fc
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    1: exact VIM.
    1: unfold V_A, A_V_OFF, VSIZE, A_V_SIZE in *; lia.
    1: exact V.
    1: exact WFC.
    1: exact FP6.
    1: exact MEMI.
    1, 2: lia.
    1: exact RS1.
    1: exact SL336.
    1: exact SL392.
    1: exact SL496.
    - (* an empty arena *)
      intros E0. apply ExecF.evtF_done. rewrite E0 in CH.
      destruct (d_arena d) as [|[b t] ar] eqn:EA.
      2:{ destruct LA as [|[[b' A] sz] LA']; cbn in CH; [contradiction| lia]. }
      destruct LA as [|x LA']; [| cbn in CH; contradiction]. rewrite app_nil_r in HP.
      cbn [free_blocksD]. apply A_zallocA.implMDA_retD. apply ExecF.evtF_done.
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_refl|].
      exists x1, x5, x6, x7, (Z_to_bv 64 0), x11, x12, x13, x14, x15, x16, x17, x18, x28, x29, x30, x31,
        FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR| apply presFA_refl]].
      exists c. split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact AR|]. split; [exact HP|].
      split; [exact S0|]. split; [exact SZV|]. split; [exact BASE| exact VHU].
    - (* at least one block *)
      intros N0. apply ExecF.evtF_done.
      eapply (e0_loopA (d_arena d) LA F K SPE RNG d st m m c (mv_arena c) T sv); try eassumption.
      apply presFA_refl.
  Qed.
End FrE0A.
