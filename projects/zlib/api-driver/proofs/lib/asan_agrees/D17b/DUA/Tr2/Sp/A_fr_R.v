(*               (row A_S02_R,               ),             the r2 twin of the 11-15 ASan                    (       ,
   replay-free), from           's e11 base, 11-15 names and statements kept but these FORCED r2 changes: the 11-15
   ASpFrags import is Tr2/Seg/A_SegBase; the malloc entry's register file is r2's (A_tr_J.lregs0 over FB; s5 .. s11 = 1,
   SHB, shadow(FB), FB + 160, V + 576, V, V + 192); A_hclearA.A_rt_pages is a 6-way disjunction (unfolded for lia);
   penvA_m_munchA's r2 windows are computed to numerals.     lines (lia_nd, a constr_eq premise match, one sentence per
   premise) are marked in place. The 11-15 header follows. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 over the mover's
   twin (kept beside as .source), PORTED TO THE ORIGINAL: the two lemmas the repeat head's steps share. They stand
   under a LABELLED       of Orig/DUA/Sp/ASpFrags r0 (frag_R_stmtA; no statement of that text changes).
   WHAT DIFFERS FROM THE TWIN:
   - target_run calls malloc and memset at sp = s1 (the frame BASE): the heap's client view, the unwinder record
     (ASpKitE0.aunw_trA) and the stack premise are at ac_s1 F; a block walk's window (A_tr_R.rblk_ws) has the stack
     piece [s1 - 4096, s1), and its zero shadow joins the stack's by ASpKitG.stk_shz0_join3 (three pieces: below the
     window, the window, the frame);
   - the register file at a malloc entry is the original's (A_tr_J.lregs0): s2, s3, s4 are free words there ([rmregs]);
   - the state between steps is ASpKitR.RstabA over the frame words [T] and sprivXA; a step's keeps are eqon
     (the heap's client view directly; a walk's munch by ASpKitS.eqon_munchA), as ASpKitR.rstab_keepA takes them.
              ((e) the ASan spine, r0 DRAFT,           , over ArmStmtA r10 / A_minvA r5): frag_R, the repeat
   initialisation and dsl_begin (A_tr_R's walks), from RepHeadA to BegunA. Each of dsl_begin's four dsl_zalloc calls is
   inlined in target_run: malloc through the heap interface's AI_malloc with target_run's own unwinder record
   (ASpKitE0.aunw_trA at AMALLOC_PC), then the block walk. r_mallocA is one such malloc (the model's dsl_zalloc up to its
   grant, the spine's state carried by the client view at target_run's sp); r_closeA closes a block walk (RstabA by its
   munch, the heap list by AI_frame and AI_perm, presFA). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitE0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_R. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).

Section FrRA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis MSETR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memset_run6aR.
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
  (** PenvA's memory half across an allocator call:          's A_ksiteA.penvA_m_zkeepA (H22, with its three client
      image ranges ACI_SSP / ACI_BUFH / ACI_RSEG), stated here as given; the glue passes that lemma *)
  Hypothesis PENV_ZK : forall F LB sp m m' L RNG st LB0 L' RNG' st' LB',
    actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zpresA AI LB sp (V_A F) m m' ->
    AHEAPa L RNG st LB0 m -> AHEAPa L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m'.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.

  #[local] Abbreviation RSTAB := (RstabA glob_shzA).
  (*     (             ): lia first without the context's disjunctive facts (each one doubles lia's work; the fake frame's
     LowMem / HighMem case, s1's cases, amem_rng), the full lia only if that fails; and a constr_eq premise match *)
  Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].
  Local Ltac sassum_ce := match goal with H : ?T |- ?G => constr_eq T G; exact H end.
  #[local] Abbreviation KEEP :=(rstab_keepA AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
                                   ACI_FILE ACI_BUF).

  (** Orig/: the lregs0 register file at a malloc entry of dsl_begin: ra, a0 = the request; s2, s3, s4 as the walk
      left them (the block before, a size, the config pointer) *)
  Definition rmregs (F : actxA) (SPE ra t : Z) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y28 y29 y30 y31 : word)
      : bvmap 5 word :=
    lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (wz ra) y5 y6 y7 (wz t) y11 y12 y13
      y14 y15 y16 y17 y18 y19 y20 y28 y29 y30 y31.

  (** one of dsl_begin's mallocs: the model's dsl_zalloc up to its grant, at the malloc entry; the continuation gets the
      spine's state at the return, with the fresh block *)
  Lemma r_mallocA : forall F K SPE RNG (d : DS) st m m0 T sv c LA head armed w1 w2 w3 w4 (n ra : Z)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    spctx_okA F K SPE -> fpA F RNG -> unw_okA F SPE sv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> In ra A_TR_MALLOC_RAS ->
    0 <= n <= 65536 -> 0 <= d_live d -> d_live d + (16 + n) <= 4194304 ->
    RSTAB F SPE RNG d st m T sv LA head armed ->
    (forall b, In b LA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                          /\ 16 <= ab3_size b) ->
    VAT psegs m (V_A F) c ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz w1)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz w2)] ->
    rw_cells psegs m AddrA.d_sc_dict [C8 (wz w3)] -> rw_cells psegs m AddrA.d_sc_win [C8 (wz w4)] ->
    AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m ->
    presFA AI F (winFA F SPE) m0 m ->
    (forall (p : aptrA) (A : Z) (junk : list byte) (st1 : PStateA) (RNG1 : footprint) (m1 : mem)
            (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       fp_le RNG RNG1 -> psa_so st1 = psa_so st ->
       RSTAB F SPE RNG1 d st1 m1 T sv LA head armed ->
       VAT psegs m1 (V_A F) c ->
       rw_cells psegs m1 AddrA.d_sc_in [C8 (wz w1)] -> rw_cells psegs m1 AddrA.d_sc_out [C8 (wz w2)] ->
       rw_cells psegs m1 AddrA.d_sc_dict [C8 (wz w3)] -> rw_cells psegs m1 AddrA.d_sc_win [C8 (wz w4)] ->
       AHEAPa (ac_L F) RNG1 (psa_m st1) (HB p A (16 + n) :: (map to_ablock (ac_lb F ++ LA) ++ ac_fk F)) m1 ->
       rw_cells psegs m1 A [CB (Z.to_nat (16 + n)) junk] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_range A (16 + n) ->
       rng RNG1 A (16 + n) ->
       rng RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen (16 + n + 7)) ->
       presFA AI F (winFA F SPE) m0 m1 -> mem_inv psegs m1 ->
       ExecF.evtF psegs RNG1 (Q1 (true, A_zallocA.zgrantA d p (16 + n)) st1 RNG1)
         (MS (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (wz ra) t0 t1 t2 (wz A)
                     a1 a2 a3 a4 a5 a6 a7 y18 y19 y20 t3 t4 t5 t6)
             FR (wz ra) fc None m1 (seg_rom psegs))) ->
    ImplA.implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) st Q1
      (MS (rmregs F SPE ra (16 + n) y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y28 y29 y30 y31) FR
          (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_SYM) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m m0 T sv c LA head armed w1 w2 w3 w4 n ra y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y28 y29
      y30 y31 FR fc Q1 SP FP UW RSV RAS NR L0 LOK RS BLA V SC1 SC2 SC3 SC4 HP PR0 KC.
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    unfold ARM_STACK_A in ALS.
    pose proof RS as (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR).
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
    pose proof UW as (U1 & U2 & U3 & CS & UM & UF).
    (* Orig/: the stack below the frame base (malloc runs at sp = s1) *)
    pose proof (stk_split _ _ _ (ac_s1 F) _ STK ltac:(lia)) as (STKlo & _).
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0. Z.div_mod_to_equations. lia. }
    assert (RAE : 4096 <= ra /\ ra <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC /\ ra mod 2 = 0 /\ ra < 2^47).
    { unfold A_TR_MALLOC_RAS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC in *.
      destruct RAS as [<-|[<-|[<-|[<-|[]]]]]; cbn; lia. }
    set (LB := map to_ablock (ac_lb F ++ LA) ++ ac_fk F) in *.
    (* the model: getD, the two caps (neither bites), then malloc(16 + n) *)
    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply A_zallocA.implMDA_getD.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK2].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    replace (Z.of_N (16 + Z.to_N n)) with (16 + n) by lia.
    unfold rmregs, lregs0.
    eapply (A_zallocA.implMDA_liftP_bind RNG (amallocD RESV (16 + n)) _ d st
              (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                 match r with
                 | Some p => psa_so s' = psa_so st
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.amalloc_post CI AHEAPa (ac_L F) RNG
                          (wz ra) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) (wz SPE) (wz (ac_s1 F)) y18 y19 y20
                          (wz 1) (wz SHB) (wz (shadow_of (ac_fr F))) (wz (ac_fr F + 160)) (wz (V_A F + 576))
                          (wz (V_A F)) (wz (V_A F + 192))   (* r2 (A_tr_J.lregs0): s5 .. s11 = 1, SHB, shadow(FB), FB + 160, V + 576, V, V + 192 *)
                          FR fc (psa_m st) LB (16 + n) (ac_lo F) m (psa_m s', Some p) RNG' ms'
                 | None => False
                 end)).
    assert (U_ra : bv_unsigned (wz ra) = ra) by (apply unsigned_lit; lia_nd).
    assert (U_s1 : bv_unsigned (wz (ac_s1 F)) = ac_s1 F) by (apply unsigned_lit; lia_nd).
    assert (U_spe : bv_unsigned (wz SPE) = SPE) by (apply unsigned_lit; lia_nd).
    { apply ImplAKit.implMDA_amalloc.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_malloc AI (ac_L F) RNG
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m st) LB (16 + n) (ac_lo F)
                  (atr_unw (ac_L F) (wz SPE) (sv1 sv)) RESV).
        (*     (             ): the malloc contract's premises, one kind of closer per sentence (one 3.6 s list before);
           the register words' unsigned values once, then the general rewrite on what is left *)
        all: rewrite ?U_ra, ?U_s1, ?U_spe.
        all: rewrite ?unsigned_lit by first [ (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; lia_nd)
                                            | (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC in *; lia_nd) ].
        all: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX.
        all: try sassum_ce.
        all: try first [ exact HP | exact MEMI | exact STKlo | exact RSV | reflexivity ].
        all: try (eapply aunw_trA; [exact AOK| exact SPR| exact UW| exact ESP| lia| lia| exact SPE16| exact TOPB
                                   | rewrite unsigned_lit by lia; apply UM; exact RAS| exact U2
                                   | eapply ExecF.rng_sub'; [exact FP1| lia]]).
        all: try (eapply ExecF.rng_sub'; [exact FP1| lia]).
        all: try lia_nd.
        all: try (Z.div_mod_to_equations; lia).
      - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
    (* after malloc: the block A of 16 + n bytes; the grant; the continuation at the return *)
    intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction].
    destruct HQ1 as (SOE & LE & t0 & t1 & t2 & a0' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & EMS & MI1 & ST1
                     & PRES1 & RR).
    subst ms'. cbn [snd] in RR. destruct RR as (A & junk & EA & BR & HA2 & BLK & RA & RAS' & _). subst a0'.
    cbv beta iota. apply A_zallocA.implMDA_modify_ret.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI1, ST1, BLK.
    replace (ret_pc (wz ra)) with (wz ra) by (symmetry; apply ret_pc_even; lia).
    rewrite unsigned_lit in PRES1, ST1 by lia_nd.
    change (sd_arena_calls (sd_live (sd_arena d ((p, 16 + n) :: d_arena d)) (d_live d + (16 + n))) (N.succ (d_arena_calls d)))
      with (A_zallocA.zgrantA d p (16 + n)).
    (* what malloc kept: the client view at target_run's sp, per kind of address *)
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (FK5' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) LB)
      by (subst LB; apply in_or_app; right; exact FK5).
    (* Orig/: the keeps as eqon, straight from the heap's client view at the frame base *)
    assert (EP : forall a, 0 <= a < 2^64 ->
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (ac_s1 F) a -> eqon m m1 a)
      by (intros a Ha HC; exact (PRES1 a Ha HC)).
    assert (ES : forall x, ac_s1 F <= x < 2^47 -> eqon m m1 x) by (intros x Hx; apply EP; [lia| left; lia]).
    assert (EI : forall iv x, In iv CI -> fst iv <= x < snd iv -> eqon m m1 x).
    { intros iv x IN Hx. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in H1.
      apply EP; [lia|]. right. left. exists iv. split; [exact IN| lia]. }
    assert (EF : forall x, ac_fr F <= x < ac_fr F + 2048 -> eqon m m1 x).
    { intros x Hx. apply EP; [lia|]. right. right. left. eexists. split; [exact FK5'|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia. }
    assert (EB : forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> eqon m m1 x).
    { intros b x Hb Hx. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (BB0 & _ & BB1).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size in Hx. cbn [to_ablock fst snd
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BB0.
      apply EP; [lia|]. right. right. left. exists (to_ablock (q, A0, n0)). split; [exact IN| cbn; lia]. }
    assert (EH : forall a', 0 <= a' < 2^47 ->
                 (ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a'
                  \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_fake LB a') -> eqon m m1 (shadow_of a')).
    { intros a' R H. apply EP; [rewrite shadow_of_div; pose proof (div8_bounds a'); unfold SHB; lia|].
      right. right. right. exists a'. split; [exact H| symmetry; apply shad_shadow_ofA]. }
    assert (EHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> eqon m m1 (shadow_of a')).
    { intros a' Ha. apply EH; [lia|]. right. right. exists A_TR_FKC, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC).
      split; [exact FK5'| change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048; lia]. }
    assert (EHS : forall a', ac_s1 F <= a' < 2^47 -> eqon m m1 (shadow_of a')) by (intros a' Ha; apply EH; [lia| left; lia]).
    (* the twin's rd_keep forms, for the cells carried by hand below *)
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> rd_keep m m1 x)
      by (intros iv x IN Hx; apply eqon_rdA; exact (EI iv x IN Hx)).
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> rd_keep m m1 x)
      by (intros x Hx; apply eqon_rdA; exact (EF x Hx)).
    assert (KH : forall a', 0 <= a' < 2^47 ->
                 (ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a'
                  \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_fake LB a') -> rd_keep m m1 (shadow_of a'))
      by (intros a' R H; apply eqon_rdA; exact (EH a' R H)).
    assert (KHI : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
              m1 (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
              /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m1 (Mem.wa (shadow_of a)) <> None)).
    { intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in H1.
      apply PRES1; [rewrite shadow_of_div; pose proof (div8_bounds a); unfold SHB; lia_nd|].
      right. right. right. exists a. split; [right; left; exists iv; split; [exact Hiv| lia]| symmetry; apply shad_shadow_ofA]. }
    (* the spine's state at m1 *)
    assert (RS1 : RSTAB F SPE RNG' d s' m1 T sv LA head armed).
    { eapply (rstab_keepA AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                F SPE RNG RNG' d st s' m m1 T sv LA head armed AOK FK5 ESP ltac:(lia) SAB BLA RS ES
                (fun iv x IN Hx _ => EI iv x IN Hx) (fun x Hx _ => EF x Hx) EB
                EHS EHF KHI MI1 ST1
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HA2 RTC)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HA2)   (* H35 *)
                (PENV_ZK F LB (ac_s1 F) m m1 _ _ _ _ _ _ _ _ (actx_okA_site F AOK) (fun a Ha HC _ => PRES1 a Ha HC) HP HA2 PENV));
        [| | exact SOE| exact LE].
      - unfold stk_shz0, ARM_STACK_A in *. eapply shz0_keepA; [exact SZ0| lia| lia|]. intros a' Ha'. apply KH; [lia_nd| left; lia_nd].
      - unfold stk_shw, ARM_STACK_A in *. eapply shw_keepA; [exact SW| lia| lia|]. intros a' Ha'. apply KH; [lia_nd| left; lia_nd]. }
    assert (VF : V_A F + 648 <= ac_fr F + 2048) by (unfold V_A, A_V_OFF; lia).
    assert (V1 : VAT psegs m1 (V_A F) c).
    { unfold VAT in *. eapply cells_keepA; [exact V|]. intros x Hx. rewrite vcells_size in Hx. unfold VSIZE, V_A, A_V_OFF in *.
      apply KF. lia. }
    assert (KSC : forall A0 w, rw_cells psegs m A0 [C8 w] -> A_DSLC_LO <= A0 -> A0 + 8 <= A_DSLC_HI -> rw_cells psegs m1 A0 [C8 w]).
    { intros A0 w H L1 L2. eapply cells_keepA; [exact H|]. destruct ACI_DSLC as (iv & IN & I1 & I2).
      intros x Hx. apply (KI iv x IN). cbn in Hx. lia. }
    eapply KC; try eassumption.
    all: try (apply KSC; [eassumption| unfold A_DSLC_LO, A_DSLC_HI; lia| unfold A_DSLC_LO, A_DSLC_HI; lia]).
    (* presFA from m0: malloc's client view covers aclientA's *)
    eapply presFA_trans; [exact PR0|].
    intros a Ha HC. unfold aclientA, winFA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - apply PRES1; [exact Ha|]. left. lia_nd.
    - apply PRES1; [exact Ha|]. right. right. left. exists (to_ablock b).
      split; [subst LB; apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb|].
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size in Hr. cbn. cbn in Hr. lia.
    - apply PRES1; [exact Ha|]. right. right. left. exists b. split; [subst LB; apply in_or_app; right; exact Hb| exact Hr].
    - apply PRES1; [exact Ha|]. right. left. exact Hi.
    - assert (A47 : 0 <= a' < 2^47).
      { destruct Ha' as [X|(b & Hb & Hr)]; [lia_nd|]. pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
        first [ (clear - FK Hr; lia) | lia ]. }   (*      the block's range and the address only (10.4 s over the whole context) *)
      destruct Ha' as [X|(b & Hb & Hr)].
      + apply PRES1; [exact Ha|]. right. right. right. exists a'. split; [left; lia_nd| symmetry; apply shad_shadow_ofA].
      + destruct b as [[q|cl0] A0 n0].
        * assert (INb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap q) A0 n0) LB)
            by (subst LB; apply in_or_app; right; exact Hb).
          cbn in Hr.
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ q A0 n0 a' HP INb HA2
                      (or_intror INb) Hr) as [E W]. split; [exact E| intros _; exact W].
        * apply PRES1; [exact Ha|]. right. right. right. exists a'. split; [| symmetry; apply shad_shadow_ofA].
          right. right. exists cl0, A0, n0. split; [subst LB; apply in_or_app; right; exact Hb| cbn in Hr; exact Hr].
  Qed.

  (** a block walk's close: from the state after malloc (the fresh block heads the heap list) and the walk's munch, the
      state with the block granted, linked and zeroed *)
  Lemma r_closeA : forall F SPE RNG (d : DS) st m1 m' m0 T sv c LA armed (p : aptrA) (A t SC : Z),
    actx_okA F ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
          (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) (ac_fk F) ->
    ac_sp F = ac_s1 F + A_TRF_SIZE -> ac_s1 F + 704 <= SPE <= ac_s1 F + 720 -> SPE <= ac_ab F ->
    16 <= t <= 16 + 65536 -> AddrA.d_sc_in <= SC -> SC <= AddrA.d_sc_win ->
    RSTAB F SPE RNG d st m1 T sv LA (mv_arena c) armed ->
    (forall b, In b LA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                          /\ 16 <= ab3_size b) ->
    AHEAPa (ac_L F) RNG (psa_m st) (HB p A t :: (map to_ablock (ac_lb F ++ LA) ++ ac_fk F)) m1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_range A t ->
    presFA AI F (winFA F SPE) m0 m1 ->
    rw_cells psegs m' A [C8 (wz (mv_arena c)); C8 (wz t)] ->
    rw_cells psegs m' (A + 16) [CB (Z.to_nat (t - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (t - 16)))] ->
    munch (rblk_ws A t (V_A F) SC (ac_s1 F)) m1 m' -> wmono psegs m1 m' -> mem_inv psegs m' ->
    stk_shz0 psegs m' (ac_s1 F) 4096 ->
    RSTAB F SPE RNG (A_zallocA.zgrantA d p t) st m' T sv ((p, A, t) :: LA) A armed
    /\ (forall b, In b ((p, A, t) :: LA) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                                           /\ 16 <= ab3_size b)
    /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ (p, A, t) :: LA) ++ ac_fk F) m'
    /\ presFA AI F (winFA F SPE) m0 m'.
  Proof.
    intros F SPE RNG d st m1 m' m0 T sv c LA armed p A t SC AOK FK5 ESP SPR1 SAB T16 SC1 SC2 RS BLA HP1 BR PR0 HD PL MU WM MI'
      SZW.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF, FK5.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof BR as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof RS as (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR).
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
    set (LB := map to_ablock (ac_lb F ++ LA) ++ ac_fk F) in *.
    assert (FK5' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
                         (ac_fr F) 2048) LB) by (subst LB; apply in_or_app; right; exact FK5).
    (* the fresh block is apart from every block of the list, the fake frame included *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP1) as ND.
    inversion ND as [|? ? NIN ND']. subst.
    assert (DJB : forall b, In b LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                         + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b <= A
                                       \/ A + t <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b).
    { intros b Hb. assert (NE : HB p A t <> b) by (intros E; subst b; exact (NIN Hb)).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP1
                    (or_introl eq_refl) (or_intror Hb) NE) as D. cbn in D. lia. }
    pose proof (DJB _ FK5') as DJF. cbn in DJF.
    (* the window's stack shadow piece, as lia sees it *)
    assert (SHW : 2201439137792 <= shadow_of (ac_s1 F - 4096)
                  /\ shadow_of (ac_s1 F - 4096) + Z.of_nat (nshz (ac_s1 F - 4096) 4096) <= shadow_of (ac_s1 F)).
    { unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    destruct SHW as [SHW1 SHW2].
    assert (SHSP : shadow_of (ac_s1 F) < 17594333495296) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
    (* every address outside the window keeps its byte and its writability (Orig/: as eqon) *)
    assert (KO : forall x, 0 <= x < 2^64 -> outside (rblk_ws A t (V_A F) SC (ac_s1 F)) x -> eqon m1 m' x).
    { intros x Hx O. exact (eqon_munchA _ m1 m' x MU WM Hx O). }
    #[local] Ltac ko KO := apply KO; [lia| cbn [rblk_ws outside]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia].
    assert (KS : forall x, ac_s1 F <= x < 2^47 -> eqon m1 m' x) by (intros x Hx; ko KO).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrA.d_sc_in <= x < AddrA.d_sc_win + 8) -> eqon m1 m' x).
    { intros iv x IN Hx NS. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in H1. ko KO. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> ~ (V_A F + 176 <= x < V_A F + 192) -> eqon m1 m' x).
    { intros x Hx NV. ko KO. }
    (* a block of the list (a heap block) is ablk and apart from the fake frame *)
    assert (BLB : forall b, In b (ac_lb F ++ LA) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
              /\ (ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + 2048 <= ab3_addr b)
              /\ (ab3_addr b + ab3_size b <= A \/ A + t <= ab3_addr b)).
    { intros b Hb. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP1 (or_intror IN))
        as (_ & (BK0 & _) & _).
      assert (NE : to_ablock (q, A0, n0) <>
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
                     (ac_fr F) 2048) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP1
                    (or_intror IN) (or_intror FK5') NE) as D. cbn in D.
      pose proof (DJB _ IN) as D2. cbn in D2.
      split; [exact BK0| split; lia]. }
    assert (KB : forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> eqon m1 m' x).
    { intros b x Hb Hx. destruct (BLB b Hb) as (BKb & DF & DA).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKb. ko KO. }
    assert (SHB8 : forall a', 0 <= a' < 2^47 -> 2147450880 <= shadow_of a' < 17594333495296)
      by (intros a' Ha'; rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
    assert (KHS : forall a', ac_s1 F <= a' < 2^47 -> eqon m1 m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      assert (SM : shadow_of (ac_s1 F) <= shadow_of a') by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      apply KO; [lia| cbn [rblk_ws outside]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia]. }
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> eqon m1 m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      assert (SM : shadow_of a' + 1 <= shadow_of (ac_s1 F - 4096)) by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      apply KO; [lia| cbn [rblk_ws outside]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia]. }
    assert (KHI : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
              m' (Mem.wa (shadow_of a)) = m1 (Mem.wa (shadow_of a))
              /\ (wview psegs m1 (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)).
    { intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in H1.
      pose proof (SHB8 a ltac:(lia)) as SB.
      assert (SM : shadow_of a + 1 <= shadow_of (ac_s1 F - 4096)) by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      split; [| apply WM]. apply MU. rewrite Mem.wa_unsigned by lia.
      cbn [rblk_ws outside]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia. }
    (* what the step gives back below the frame base *)
    pose proof (stk_split _ _ _ (ac_s1 F) _ STK ltac:(lia)) as (STKlo & _).
    assert (ST' : stk psegs m' (ac_lo F) (ac_s1 F)) by (eapply stk_wmono_hi; [exact STKlo| exact WM| lia]).
    assert (RT' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m').
    { eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|]. intros x Hx.
      (* r2: A_hclearA.A_rt_pages is a 6-way disjunction (11-15: an interval); unfolded for lia *)
      unfold A_hclearA.A_rt_pages in Hx.
      cbn [rblk_ws outside]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia. }
    assert (SZ0' : stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { (* Orig/: three pieces: below the callee's window, the window [s1 - 4096, s1), the frame [s1, s1 + 704) *)
      rewrite ESP' in SZ0 |- *.
      eapply (stk_shz0_join3 (rblk_ws A t (V_A F) SC (ac_s1 F)) m1 m' (ac_s1 F + 704) (ac_s1 F) 4096);
        [lia| reflexivity| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| unfold ARM_STACK_A; lia
        | unfold ARM_STACK_A; lia| lia| exact SZ0| exact MU| | | exact SZW].
      - replace (ac_s1 F + 704 - ac_s1 F) with 704 by lia. unfold ARM_STACK_A. rewrite nshz_val by lia.
        assert (SM : shadow_of (ac_s1 F + 704 - 131072)
                     + ((ac_s1 F + 704 - 131072 + (131072 - 4096 - 704) - 1) / 8 - (ac_s1 F + 704 - 131072) / 8 + 1)
                     <= shadow_of (ac_s1 F - 4096)) by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
        pose proof (SHB8 (ac_s1 F + 704 - 131072) ltac:(lia)) as SB.
        cbn [rblk_ws disjoint_from]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia.
      - replace (ac_s1 F + 704 - ac_s1 F) with 704 by lia. rewrite nshz_val by lia.
        pose proof (SHB8 (ac_s1 F) ltac:(lia)) as SB.
        assert (SM : shadow_of (ac_s1 F) + ((ac_s1 F + 704 - 1) / 8 - ac_s1 F / 8 + 1) <= 17594333495296)
          by (rewrite !shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
        cbn [rblk_ws disjoint_from]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia. }
    assert (SW' : stk_shw psegs m' (ac_sp F) ARM_STACK_A) by (unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]).
    assert (PEN' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m').
    { (* r2: penvA_m_munchA states its windows by symbol (got_ssp, shad ..): closed terms, computed to numerals first
         (as ASpKitW; k before A, since k contains A); a plain `repeat split` would unfold disjoint_from over the concrete
         window list.      one sentence per premise (all of them in one sentence: 3.6 s) *)
      #[local] Ltac pdj := lazymatch goal with |- disjoint_from _ ?A ?k =>
          let a := eval vm_compute in A in let b := eval vm_compute in k in change k with b; change A with a end;
        cbn [rblk_ws disjoint_from]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia.
      eapply penvA_m_munchA; [exact PENV| exact MU| exact WM| | | | | |].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe.
        split; [pdj|]. split; [pdj|]. split; [pdj|]. split; [pdj|]. split; [pdj|]. split; [pdj|]. split; [pdj|].
        split; [pdj|]. split; [pdj|]. split; [pdj|]. split; [pdj|]. split; [pdj|]. split; [pdj|]. pdj.
      - pdj.
      - pdj.
      - pdj.
      - pdj.
      - pdj. }
    assert (RR' : (forall i, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None)).   (* H35: the RELRO page has no byte at m' (the step writes none of it) *)
    { intros i Hi. pose proof Hi as Hi0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI in Hi0.
      rewrite MU; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP1 i Hi)|].
      rewrite Mem.wa_unsigned by lia. cbn [rblk_ws outside]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia. }
    pose proof (rstab_keepA AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                  F SPE RNG RNG d st st m1 m' T sv LA (mv_arena c) armed AOK FK5 ESP SPR1 SAB BLA RS KS KI KF KB KHS KHF KHI
                  MI' ST' RT' RR' PEN' SZ0' SW' eq_refl (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl RNG))
      as (CH' & PZ' & AR' & ARMC' & FAR' & IH' & SZV' & BASE' & VHU' & SPR').
    pose proof (A_sitesA.zgrantA_fields d p t) as (EAR & _ & _ & _ & _ & _ & _).
    split; [| split; [| split]].
    - (* the new state *)
      split.
      { rewrite EAR. cbn [arena_chain]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. exists (mv_arena c). split; [exact HD| exact CH']. }
      split; [constructor; [cbn [ab3_addr ab3_size fst snd]; exact PL| exact PZ']|].
      split; [exact AR'|]. split; [exact ARMC'|]. split; [exact FAR'|]. split; [exact IH'|]. split; [exact SZV'|].
      split; [exact BASE'|]. split; [exact VHU'| exact SPR'].
    - intros b [<-|Hb]; [| exact (BLA b Hb)]. unfold ab3_addr, ab3_size. cbn [fst snd]. split; [exact BK| lia].
    - (* the heap list: the window's pieces are client ranges, then the fresh block into its place *)
      assert (HP' : AHEAPa (ac_L F) RNG (psa_m st) (HB p A t :: LB) m').
      { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG (psa_m st) _ m1 m'
                  (rblk_ws A t (V_A F) SC (ac_s1 F)) HP1 MU WM _).
        destruct ACI_DSLC as (iv & IN & I1 & I2).
        cbn [rblk_ws].
        constructor; [right; left; exists (HB p A t); split; [left; reflexivity| cbn; lia]|].
        constructor; [left; right; right; exists A_TR_FKC, (ac_fr F), 2048; split; [right; exact FK5'| cbn [fst snd]; unfold V_A, A_V_OFF; lia]|].
        constructor; [left; right; left; exists iv; split; [exact IN| cbn [fst snd]; unfold A_DSLC_LO, A_DSLC_HI in *; lia]|].
        constructor; [left; left; cbn [fst snd]; lia|].
        constructor; [| constructor].
        right; right; left; cbn [fst snd]; unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF;
          rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_perm; [| exact HP'].
      subst LB. rewrite !map_app. cbn [map]. rewrite <- !app_assoc. cbn [app]. apply Permutation_middle.
    - (* presFA: no client address of F is in the window *)
      eapply presFA_trans; [exact PR0|].
      intros a Ha HC. split; [| intros X; apply WM; exact X].
      apply MU. rewrite Mem.wa_unsigned by lia. cbn [rblk_ws outside].
      unfold aclientA, winFA, alib_w in HC. unfold V_A, A_V_OFF in *.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      + repeat split; try exact I; lia.
      + destruct (BLB b ltac:(apply in_or_app; left; exact Hb)) as (BKb & DF & DA).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKb.
        repeat split; try exact I; lia.
      + pose proof (FKA _ Hb) as FKb. assert (INb : In b LB) by (subst LB; apply in_or_app; right; exact Hb).
        pose proof (DJB _ INb) as DB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKb.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in NW.
        repeat split; try exact I.   (*      the window's conjuncts over two lia sentences (1.85 s in one) *)
        1-2: lia.
        all: lia.
      + destruct Hi as (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, A_DSLC_LO, A_DSLC_HI in *.
        repeat split; try exact I; lia.
      + assert (A47 : 0 <= a' < 2^47 /\ (ac_sp F <= a' \/ a' + 131072 <= ac_sp F)).
        { destruct Ha' as [X|(b & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as FK.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK. lia. }
        pose proof (SHB8 a' ltac:(lia)) as SB.
        assert (SM : shadow_of (ac_s1 F) <= shadow_of a' \/ shadow_of a' + 1 <= shadow_of (ac_s1 F - 4096))
          by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
        repeat split; try exact I.   (*      the window's conjuncts over two lia sentences (2.08 s in one) *)
        1-2: lia.
        all: lia.
  Qed.
End FrRA.
