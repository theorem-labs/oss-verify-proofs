(*               (row A_S02_R,               ),             the r2 twin of the 11-15 ASan                     (e11 base),
   11-15 names kept. FORCED r2 changes: ASpFrags -> Tr2/Seg/A_SegBase; the unused A_fr_FL import dropped (           OK
         ); at the malloc entries s4 is the config LENGTH zlength (k_cfg K) and s3 is 8208 / 16400 / 32784 (11-15: the
   config pointer; 8208 / 8208 / 32784); the walks A_tr_R1 .. R3 take (.. V FB CL A ..) and no s3 word (my A_tr_R
           ).     lines (the walk premises by constr_eq, then the closing exacts, the exact list never on the
   continuation; profiled in a private A_fr_R2_DBG) are marked in place. The 11-15 header follows. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 over the mover's
   twin (kept beside as .source), PORTED TO THE ORIGINAL by                                (an ordered list of
   substitutions with counts; the tool's text is the record of every change). It stands under a LABELLED       of
   Orig/DUA/Sp/ASpFrags r0 (frag_R_stmtA; no statement of that text changes).
   WHAT DIFFERS FROM THE TWIN: the frame words are [T : atrsA] and the frame predicate sprivXA (the walk's three
   frame cell lists come from ASpKitF.aframe_loA cut by ASpKitR.aflo_splitA); way (A) (the context's ESP / ES1 in
   the original's order, 704 <= SPE); the callee's stack window and its facts are at the frame BASE ac_s1 F; the
   register file at a malloc entry is the original's ([RentA] names s3's value: 8208 before blocks 1 and 2, 32784
   before blocks 3 and 4; s4 = the config pointer); the walks are Orig/DUA/Sp/A_tr_R's. *)
(*            ((e) the ASan spine, r0 DRAFT,           , over ArmStmtA r10 / A_minvA r5): frag_R_proofA. The model is
   rinitD: the fresh D-state, then z_beginD's four dsl_zalloc calls and the statics' tput. The machine: A_tr_Rpre up
   to the first malloc (r_preA), then per block r_mallocA, the block walk A_tr_Rk and r_closeA (r_stepkA). Between two
   calls the state is RentA: the malloc entry with the spine's RstabA, V's record, the four sc_* cells, the heap list
   and presFA from the fragment's entry. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitE0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_R. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_fr_R. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA ArmReadA ASpKitTD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibDA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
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
Local Notation wz z := (Z_to_bv 64 z).
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).

Section FrR2.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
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
  (** PenvA's memory half across an allocator call:          's A_ksiteA.penvA_m_zkeepA (H22), stated as given *)
  Hypothesis PENV_ZK : forall F LB sp m m' L RNG st LB0 L' RNG' st' LB',
    actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zpresA AI LB sp (V_A F) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB0 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m'.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.

  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation RSTAB := (RstabA glob_shzA).
  (*     (             ): the goal shapes lia is tried on after a walk's apply *)
  Local Ltac zgoal := lazymatch goal with
    | |- _ <= _ => idtac | |- _ < _ => idtac | |- _ <= _ < _ => idtac | |- _ <= _ <= _ => idtac
    | |- _ < _ <= _ => idtac | |- @eq Z _ _ => idtac | |- amem_rng _ _ => idtac end.
  (*     (             ): after a walk lemma's apply, the premises a hypothesis states word for word are closed first by
     a constr_eq (syntactic) match; the `exact` list below tried them by conversion (4 / 14 / 55 s per block) *)
  Local Ltac sassum_ce := match goal with H : ?T |- ?G => constr_eq T G; exact H end.

  Lemma implMDA_put_bindA : forall {B} RNG (d' : DS) (k : unit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj B) (d : DS) s Q ms,
    ImplA.implMDA RNG (k tt d') s Q ms -> ImplA.implMDA RNG (bindD (putD d') k d) s Q ms.
  Proof. intros B RNG d' k d s Q ms H. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKitTD.implMDA_pure_bindA RNG (fun _ => (tt, d')) k d s Q ms H). Qed.

  (** a malloc entry of dsl_begin: ra and the request t in s4; the spine's state with [LA] granted, V's record, the
      sc_* cells, the heap list, presFA from the fragment's entry [m0] *)
  Definition RentA (F : actxA) (K : spconst) (SPE : Z) (T : atrsA) (sv : svregs) (m0 : mem) (RNG0 : footprint)
      (ra t s3v L : Z) (LA : list ablk3) (w1 w2 w3 w4 armed : Z) (d : DS) (st : PStateA) (RNG : footprint)
      (ms : machine_state) : Prop :=
    fp_le RNG0 RNG /\ fpA F RNG /\ d_live d = L
    /\ exists (c : vmc) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
              (m : mem),
      ms = MS (rmregs F SPE ra t y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 (wz s3v) (wz (zlength (k_cfg K))) y28 y29 y30 y31) FR
              (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_SYM) fc None m (seg_rom psegs)
      /\ frm0 fc
      /\ RSTAB F SPE RNG d st m T sv LA (mv_arena c) armed
      /\ (forall b, In b LA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                               /\ 16 <= ab3_size b)
      /\ VAT psegs m (V_A F) c /\ vmc_wf c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ rw_cells psegs m AddrA.d_sc_in [C8 (wz w1)] /\ rw_cells psegs m AddrA.d_sc_out [C8 (wz w2)]
      /\ rw_cells psegs m AddrA.d_sc_dict [C8 (wz w3)] /\ rw_cells psegs m AddrA.d_sc_win [C8 (wz w4)]
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m
      /\ presFA AI F (winFA F SPE) m0 m.

  (** what a block walk asks of malloc's fresh block (A_zallocA's grant path, at the heap's own facts) *)
  Lemma fresh_blockA : forall L RNG st LB m (p : aptrA) A t,
    AHEAPa L RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A t
                       :: LB) m ->
    16 <= t <= 16 + 65536 ->
    shz psegs m A t /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m A t
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG A t
    /\ u8ro psegs m (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 2) /\ rng RNG (Z.shiftr A 3 + SHB) 2
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_range A t.
  Proof.
    intros L RNG st LB m p A t HA T16.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA (or_introl eq_refl))
      as (_ & BR & _ & RAS & ABS & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
    pose proof BR as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in WRW.
    assert (A8 : A mod 8 = 0) by (Z.div_mod_to_equations; lia).
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShzHeapA.shz_of_ablock_any psegs m A t A t ABS ltac:(lia) ltac:(lia) A8
                     ltac:(lia) ltac:(lia) ltac:(lia))|].
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|].
      split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|]. unfold shw. change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
      replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad RLO)
        by (unfold shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia).
      replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen (RHI - RLO)); [exact WRW|].
      unfold nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    split; [exact (A_zallocA.win_shad_rng_blk AI _ _ _ _ _ p A t A t HA (or_introl eq_refl) ltac:(lia) ltac:(lia) ltac:(lia))|].
    split.
    { unfold u8ro, bytes_at.
      split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
      split; [cbn [length repeat]; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
      intros i Hi. cbn [length repeat] in Hi. rewrite nth_error_repeat by lia.
      pose proof (ABS (Z.of_nat i) ltac:(lia) ltac:(lia)) as E.
      replace (8 * Z.of_nat i + 8 <=? t) with true in E by (symmetry; apply Z.leb_le; lia).
      unfold mrd.
      replace (wa (Z.shiftr A 3 + SHB + Z.of_nat i)) with (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A + Z.of_nat i))
        by (f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia).
      rewrite E. reflexivity. }
    split; [| exact BR].
    eapply ExecF.rng_sub; [exact RAS| |];
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
      rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
  Qed.

  Lemma set_arena_wfA : forall v a l, vmc_wf v -> zu64 a -> zu64 l -> vmc_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_arena v a l).
  Proof. intros v a l WF ZA ZL. destruct WF; split; cbn; assumption. Qed.

  (** block 1: malloc(8208), the walk to the second malloc, the close *)
  Lemma r_step1A : forall F K SPE (T : atrsA) sv m0 RNG0 armed (d : DS) st RNG ms
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    spctx_okA F K SPE -> unw_okA F SPE sv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> slots_invA F K T ->
    RentA F K SPE T sv m0 RNG0 A_TR_RM1 8208 8208 0 [] 0 0 0 0 armed d st RNG ms ->
    (forall (p : aptrA) A st' RNG' ms',
       RentA F K SPE T sv m0 RNG0 A_TR_RM2 16400 16400 8208 [(p, A, 8208)] (A + 16) 0 0 0 armed (A_zallocA.zgrantA d p 8208)
             st' RNG' ms' ->
       Q1 (true, A_zallocA.zgrantA d p 8208) st' RNG' ms') ->
    ImplA.implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz DslZlib.SC_IN d) st Q1 ms.
  Proof.
    intros F K SPE T sv m0 RNG0 armed d st RNG ms Q1 SP UW RSV SLI RE KQ.
    destruct RE as (LE0 & FP & DL & c & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y28 & y29 & y30 & y31
                    & FR & fc & m & -> & FRM & RS & BLA & V & WFC & REL & WF & SC1 & SC2 & SC3 & SC4 & HP & PR).
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    unfold ARM_STACK_A in ALS.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
    change DslZlib.SC_IN with (Z.to_N 8192).
    eapply (r_mallocA RESV AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF PENV_ZK
              F K SPE RNG d st m m0 T sv c [] (mv_arena c) armed 0 0 0 0 8192 A_TR_RM1
              y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 (wz 8208) (wz (zlength (k_cfg K))) y28 y29 y30 y31 FR fc Q1 SP FP UW RSV);
      [cbn; tauto| lia| lia| lia| exact RS| exact BLA| exact V| exact SC1| exact SC2| exact SC3| exact SC4| exact HP| exact PR|].
    intros p A junk st1 RNG1 m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 LE1 SOE RS1 V1 S1 S2 S3 S4 HP1 BLK BR RA RAS PR1 MI1.
    (* the block walk's premises *)
    pose proof (fpA_monoA F RNG RNG1 LE1 FP) as FP1. pose proof FP1 as (FS1 & FSS1 & FI1 & FIS1 & FAK1 & FV1 & FVS1 & FFR1 & FFRS1).
    pose proof RS1 as (CH1 & PZ1 & AR1 & ARMC1 & FAR1 & IH1 & SZV1 & BASE1 & VHU1 & SPR1).
    pose proof BASE1 as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                         & GLOBS & SHWD & PENV).
    destruct (sprivXA_open _ _ _ _ _ SPR1) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF0 & _ & _).
    destruct (aflo_splitA _ _ _ _ _ (aframe_loA _ _ _ _ _ _ _ _ _ AF0)) as (SLP & SLR & SLS).
    destruct (frame_ctxA _ _ _ _ SP FP1) as (S1L & S1H & RS1f).
    destruct (fresh_blockA _ _ _ _ _ p A 8208 HP1 ltac:(lia)) as (SZA & AWA & WSA & SAZ & RSA & BR').
    pose proof BR' as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (DJF : A + 8208 <= ac_fr F \/ ac_fr F + 2048 <= A).
    { assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC))
                     (HB p A 8208 :: (map to_ablock (ac_lb F ++ []) ++ ac_fk F)))
        by (right; apply in_or_app; right; exact FK5).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP1
                    (or_introl eq_refl) IN ltac:(discriminate)) as D. cbn in D.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in D. lia. }
    assert (TOP2 : ac_s1 F + 352 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0. Z.div_mod_to_equations. lia. }
    assert (SAS : Z.shiftr A 3 + SHB + 2 <= shadow_of (ac_s1 F - 4096)).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SAL : SHB <= Z.shiftr A 3 + SHB) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SZS : stk_shz0 psegs m1 (ac_s1 F) 4096).
    { unfold stk_shz0, ARM_STACK_A in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia. }
    assert (MAPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m1 (ac_s1 F - 4096) 4096)
      by (eapply A_zallocA.stk_mapped; [exact STK| lia| lia| lia]).
    assert (VF : V_A F + 656 <= ac_fr F + 2048) by (unfold V_A, A_V_OFF; lia).
    apply (A_tr_R1 MSETR RNG1 _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (zlength (k_cfg K)) A
             (Z.shiftr A 3 + SHB) T X0 c (wz (at_rep T)) (wz 0) junk m1 FR fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 y18 t3 t4 t5 t6).
    all: try sassum_ce.
    (*     (             ): the list's non-exact closers first, one kind per sentence (lia only on Z goal shapes);
       the full list below stays as the fallback *)
    all: try first [ reflexivity | (rewrite ELIVE; exact DL) ].
    all: try (eapply ExecF.rng_sub'; [exact FS1| lia]).
    all: try (zgoal; first [ (unfold amem_rng, SHB, HIGHMEM_LO; unfold V_A, A_V_OFF in *; lia)
                           | (unfold V_A, A_V_OFF, HIGHMEM_LO in *; lia) ]).
    all: try first [ exact BLK | exact RA | exact FV1 | exact FI1 ].   (*      the closing exacts first *)
    all: try (lazymatch goal with |- forall _, _ => fail | |- _ => idtac end;   (*      never on the continuation *)
              first [ exact SLP | exact SLR | exact SLS | exact V1 | exact WFC | exact BLK | exact SZA | exact AWA | exact WSA
                   | exact RA | exact SAZ | exact RSA | exact S1 | exact RTC | exact MI1 | exact VIM | exact SZS | exact MAPS | exact SAL | exact S1H | exact RS1f | reflexivity
                   | (rewrite ELIVE; exact DL) | exact FV1 | exact FI1
                   | (eapply ExecF.rng_sub'; [exact FS1| lia])
                   | (unfold amem_rng, SHB, HIGHMEM_LO; unfold V_A, A_V_OFF in *; lia)
                   | (unfold V_A, A_V_OFF, HIGHMEM_LO in *; lia) ]).
    (* the close, and the next malloc entry *)
    intros m' z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 HD PL V' SCn SLP' SLR' SLS' MU WM MI' SZW MAP'.
    apply ExecF.evtF_done.
    destruct (r_closeA AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                F SPE RNG1 d st1 m1 m' m0 T sv c [] armed p A 8208 AddrA.d_sc_in AOK FK5 ESP ltac:(lia) SAB
                ltac:(lia) ltac:(lia) ltac:(lia) RS1 BLA HP1 BR' PR1 HD PL MU WM MI' SZW)
      as (RS2 & BLA2 & HP2 & PR2).
    pose proof (A_sitesA.zgrantA_fields d p 8208) as (_ & _ & _ & _ & _ & _ & ELV).
    assert (SHL : 2147450880 <= shadow_of (ac_s1 F - 4096))
      by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
    assert (KSC : forall A0 w, rw_cells psegs m1 A0 [C8 w] -> AddrA.d_sc_in + 8 <= A0 -> A0 + 8 <= AddrA.d_sc_win + 8 ->
                    rw_cells psegs m' A0 [C8 w]).
    { intros A0 w H L1 L2. eapply rw_cells_munchD; [exact H| exact MU|].
      cbn [rblk_ws disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, A_V_OFF in *.
      repeat split; lia. }
    apply (KQ p A). split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_trans; eassumption|].
    split; [exact FP1|]. split; [rewrite ELV, DL; reflexivity|].
    exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_arena c A 8208), z5, z6, z7, z11, z12, z13, z14, z15, z16, z17, (wz (A + 16)), z28, z29, z30, z31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact RS2|]. split; [exact BLA2|]. split; [exact V'|].
    split; [apply set_arena_wfA; [exact WFC| unfold zu64; lia| unfold zu64; lia]|].
    split.
    { pose proof (A_sitesA.zgrowA_rel hp _ _ d c p A 8208 REL) as R2. unfold A_sitesA.zgrowA_c in R2.
      rewrite ELIVE, DL in R2. exact R2. }
    split; [apply A_sitesA.zgrowA_wf; [exact WF| lia| lia]|].
    split; [exact SCn|]. split; [apply KSC; [exact S2| lia| lia]|].
    split; [apply KSC; [exact S3| lia| lia]|]. split; [apply KSC; [exact S4| lia| lia]|].
    split; [exact HP2| exact PR2].
  Qed.

  (** the four blocks' common close of the sc_* cells the walk does not write *)
  #[local] Ltac ksc MU := eapply rw_cells_munchD; [eassumption| exact MU|];
    cbn [rblk_ws disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, A_V_OFF in *;
    repeat split; lia.

  (** block 2: malloc(16400), the walk to the third malloc, the close *)
  Lemma r_step2A : forall F K SPE (T : atrsA) sv m0 RNG0 armed (d : DS) st RNG ms (p1 : aptrA) A1
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    spctx_okA F K SPE -> unw_okA F SPE sv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> slots_invA F K T ->
    RentA F K SPE T sv m0 RNG0 A_TR_RM2 16400 16400 8208 [(p1, A1, 8208)] (A1 + 16) 0 0 0 armed d st RNG ms ->
    (forall (p : aptrA) A st' RNG' ms',
       RentA F K SPE T sv m0 RNG0 A_TR_RM3 32784 32784 24608 [(p, A, 16400); (p1, A1, 8208)] (A1 + 16) (A + 16) 0 0 armed
             (A_zallocA.zgrantA d p 16400) st' RNG' ms' ->
       Q1 (true, A_zallocA.zgrantA d p 16400) st' RNG' ms') ->
    ImplA.implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz DslZlib.SC_OUT d) st Q1 ms.
  Proof.
    intros F K SPE T sv m0 RNG0 armed d st RNG ms p1 A1 Q1 SP UW RSV SLI RE KQ.
    destruct RE as (LE0 & FP & DL & c & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y28 & y29 & y30 & y31
                    & FR & fc & m & -> & FRM & RS & BLA & V & WFC & REL & WF & SC1 & SC2 & SC3 & SC4 & HP & PR).
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    unfold ARM_STACK_A in ALS.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
    change DslZlib.SC_OUT with (Z.to_N 16384).
    eapply (r_mallocA RESV AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF PENV_ZK
              F K SPE RNG d st m m0 T sv c [(p1, A1, 8208)] (mv_arena c) armed (A1 + 16) 0 0 0 16384 A_TR_RM2
              y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 (wz 16400) (wz (zlength (k_cfg K)))   (* r2: s3 = 16400 here *) y28 y29 y30 y31 FR fc Q1 SP FP UW RSV);
      [cbn; tauto| lia| lia| lia| exact RS| exact BLA| exact V| exact SC1| exact SC2| exact SC3| exact SC4| exact HP| exact PR|].
    intros p A junk st1 RNG1 m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 LE1 SOE RS1 V1 S1 S2 S3 S4 HP1 BLK BR RA RAS PR1 MI1.
    pose proof (fpA_monoA F RNG RNG1 LE1 FP) as FP1. pose proof FP1 as (FS1 & FSS1 & FI1 & FIS1 & FAK1 & FV1 & FVS1 & FFR1 & FFRS1).
    pose proof RS1 as (CH1 & PZ1 & AR1 & ARMC1 & FAR1 & IH1 & SZV1 & BASE1 & VHU1 & SPR1).
    pose proof BASE1 as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                         & GLOBS & SHWD & PENV).
    destruct (sprivXA_open _ _ _ _ _ SPR1) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF0 & _ & _).
    destruct (aflo_splitA _ _ _ _ _ (aframe_loA _ _ _ _ _ _ _ _ _ AF0)) as (SLP & SLR & SLS).
    destruct (frame_ctxA _ _ _ _ SP FP1) as (S1L & S1H & RS1f).
    destruct (fresh_blockA _ _ _ _ _ p A 16400 HP1 ltac:(lia)) as (SZA & AWA & WSA & SAZ & RSA & BR').
    pose proof BR' as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (DJF : A + 16400 <= ac_fr F \/ ac_fr F + 2048 <= A).
    { assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC))
                     (HB p A 16400 :: (map to_ablock (ac_lb F ++ [(p1, A1, 8208)]) ++ ac_fk F)))
        by (right; apply in_or_app; right; exact FK5).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP1
                    (or_introl eq_refl) IN ltac:(discriminate)) as D. cbn in D.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in D. lia. }
    assert (TOP2 : ac_s1 F + 352 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0. Z.div_mod_to_equations. lia. }
    assert (SAS : Z.shiftr A 3 + SHB + 2 <= shadow_of (ac_s1 F - 4096)).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SAL : SHB <= Z.shiftr A 3 + SHB) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SZS : stk_shz0 psegs m1 (ac_s1 F) 4096).
    { unfold stk_shz0, ARM_STACK_A in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia. }
    assert (MAPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m1 (ac_s1 F - 4096) 4096)
      by (eapply A_zallocA.stk_mapped; [exact STK| lia| lia| lia]).
    assert (VF : V_A F + 656 <= ac_fr F + 2048) by (unfold V_A, A_V_OFF; lia).
    apply (A_tr_R2 MSETR RNG1 _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (zlength (k_cfg K)) A
             (Z.shiftr A 3 + SHB) T X0 c (wz (at_rep T)) (wz 0) junk m1 FR fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 y18 t3 t4 t5 t6).   (* r2: no s3 word (A_tr_R2 sets it) *)
    all: try sassum_ce.
    (*     (             ): the list's non-exact closers first, one kind per sentence (lia only on Z goal shapes);
       the full list below stays as the fallback *)
    all: try first [ reflexivity | (rewrite ELIVE; exact DL) ].
    all: try (eapply ExecF.rng_sub'; [exact FS1| lia]).
    all: try (zgoal; first [ (unfold amem_rng, SHB, HIGHMEM_LO; unfold V_A, A_V_OFF in *; lia)
                           | (unfold V_A, A_V_OFF, HIGHMEM_LO in *; lia) ]).
    all: try first [ exact BLK | exact RA | exact FV1 | exact FI1 ].   (*      the closing exacts first *)
    all: try (lazymatch goal with |- forall _, _ => fail | |- _ => idtac end;   (*      never on the continuation *)
              first [ exact SLP | exact SLR | exact SLS | exact V1 | exact WFC | exact BLK | exact SZA | exact AWA | exact WSA
                   | exact RA | exact SAZ | exact RSA | exact S2 | exact RTC | exact MI1 | exact VIM | exact SZS | exact MAPS | exact SAL | exact S1H | exact RS1f | reflexivity
                   | (rewrite ELIVE; exact DL) | exact FV1 | exact FI1
                   | (eapply ExecF.rng_sub'; [exact FS1| lia])
                   | (unfold amem_rng, SHB, HIGHMEM_LO; unfold V_A, A_V_OFF in *; lia)
                   | (unfold V_A, A_V_OFF, HIGHMEM_LO in *; lia) ]).
    intros m' z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 HD PL V' SCn SLP' SLR' SLS' MU WM MI' SZW MAP'.
    apply ExecF.evtF_done.
    destruct (r_closeA AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                F SPE RNG1 d st1 m1 m' m0 T sv c [(p1, A1, 8208)] armed p A 16400 AddrA.d_sc_out AOK FK5 ESP ltac:(lia) SAB
                ltac:(lia) ltac:(lia) ltac:(lia) RS1 BLA HP1 BR' PR1 HD PL MU WM MI' SZW)
      as (RS2 & BLA2 & HP2 & PR2).
    pose proof (A_sitesA.zgrantA_fields d p 16400) as (_ & _ & _ & _ & _ & _ & ELV).
    assert (SHL : 2147450880 <= shadow_of (ac_s1 F - 4096))
      by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
    apply (KQ p A). split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_trans; eassumption|].
    split; [exact FP1|]. split; [rewrite ELV, DL; reflexivity|].
    exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_arena c A 24608), z5, z6, z7, z11, z12, z13, z14, z15, z16, z17, (wz (A + 16)), z28, z29, z30, z31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact RS2|]. split; [exact BLA2|]. split; [exact V'|].
    split; [apply set_arena_wfA; [exact WFC| unfold zu64; lia| unfold zu64; lia]|].
    split.
    { pose proof (A_sitesA.zgrowA_rel hp _ _ d c p A 16400 REL) as R2. unfold A_sitesA.zgrowA_c in R2.
      rewrite ELIVE, DL in R2. exact R2. }
    split; [apply A_sitesA.zgrowA_wf; [exact WF| lia| lia]|].
    split; [ksc MU|]. split; [exact SCn|]. split; [ksc MU|]. split; [ksc MU|].
    split; [exact HP2| exact PR2].
  Qed.

  (** block 3: malloc(32784), the walk to the fourth malloc, the close *)
  Lemma r_step3A : forall F K SPE (T : atrsA) sv m0 RNG0 armed (d : DS) st RNG ms (p1 p2 : aptrA) A1 A2
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    spctx_okA F K SPE -> unw_okA F SPE sv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> slots_invA F K T ->
    RentA F K SPE T sv m0 RNG0 A_TR_RM3 32784 32784 24608 [(p2, A2, 16400); (p1, A1, 8208)] (A1 + 16) (A2 + 16) 0 0 armed d st RNG
          ms ->
    (forall (p : aptrA) A st' RNG' ms',
       RentA F K SPE T sv m0 RNG0 A_TR_RM4 32784 32784 57392 [(p, A, 32784); (p2, A2, 16400); (p1, A1, 8208)] (A1 + 16) (A2 + 16)
             (A + 16) 0 armed (A_zallocA.zgrantA d p 32784) st' RNG' ms' ->
       Q1 (true, A_zallocA.zgrantA d p 32784) st' RNG' ms') ->
    ImplA.implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz DslZlib.SC_DICT d) st Q1 ms.
  Proof.
    intros F K SPE T sv m0 RNG0 armed d st RNG ms p1 p2 A1 A2 Q1 SP UW RSV SLI RE KQ.
    destruct RE as (LE0 & FP & DL & c & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y28 & y29 & y30 & y31
                    & FR & fc & m & -> & FRM & RS & BLA & V & WFC & REL & WF & SC1 & SC2 & SC3 & SC4 & HP & PR).
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    unfold ARM_STACK_A in ALS.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
    change DslZlib.SC_DICT with (Z.to_N 32768).
    eapply (r_mallocA RESV AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF PENV_ZK
              F K SPE RNG d st m m0 T sv c [(p2, A2, 16400); (p1, A1, 8208)] (mv_arena c) armed (A1 + 16) (A2 + 16) 0 0 32768
              A_TR_RM3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 (wz 32784) (wz (zlength (k_cfg K))) y28 y29 y30 y31 FR fc Q1 SP FP UW RSV);
      [cbn; tauto| lia| lia| lia| exact RS| exact BLA| exact V| exact SC1| exact SC2| exact SC3| exact SC4| exact HP| exact PR|].
    intros p A junk st1 RNG1 m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 LE1 SOE RS1 V1 S1 S2 S3 S4 HP1 BLK BR RA RAS PR1 MI1.
    pose proof (fpA_monoA F RNG RNG1 LE1 FP) as FP1. pose proof FP1 as (FS1 & FSS1 & FI1 & FIS1 & FAK1 & FV1 & FVS1 & FFR1 & FFRS1).
    pose proof RS1 as (CH1 & PZ1 & AR1 & ARMC1 & FAR1 & IH1 & SZV1 & BASE1 & VHU1 & SPR1).
    pose proof BASE1 as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                         & GLOBS & SHWD & PENV).
    destruct (sprivXA_open _ _ _ _ _ SPR1) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF0 & _ & _).
    destruct (aflo_splitA _ _ _ _ _ (aframe_loA _ _ _ _ _ _ _ _ _ AF0)) as (SLP & SLR & SLS).
    destruct (frame_ctxA _ _ _ _ SP FP1) as (S1L & S1H & RS1f).
    destruct (fresh_blockA _ _ _ _ _ p A 32784 HP1 ltac:(lia)) as (SZA & AWA & WSA & SAZ & RSA & BR').
    pose proof BR' as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (DJF : A + 32784 <= ac_fr F \/ ac_fr F + 2048 <= A).
    { assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC))
                     (HB p A 32784 :: (map to_ablock (ac_lb F ++ [(p2, A2, 16400); (p1, A1, 8208)]) ++ ac_fk F)))
        by (right; apply in_or_app; right; exact FK5).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP1
                    (or_introl eq_refl) IN ltac:(discriminate)) as D. cbn in D.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in D. lia. }
    assert (TOP2 : ac_s1 F + 352 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0. Z.div_mod_to_equations. lia. }
    assert (SAS : Z.shiftr A 3 + SHB + 2 <= shadow_of (ac_s1 F - 4096)).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SAL : SHB <= Z.shiftr A 3 + SHB) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SZS : stk_shz0 psegs m1 (ac_s1 F) 4096).
    { unfold stk_shz0, ARM_STACK_A in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia. }
    assert (MAPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m1 (ac_s1 F - 4096) 4096)
      by (eapply A_zallocA.stk_mapped; [exact STK| lia| lia| lia]).
    assert (VF : V_A F + 656 <= ac_fr F + 2048) by (unfold V_A, A_V_OFF; lia).
    apply (A_tr_R3 MSETR RNG1 _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (zlength (k_cfg K)) A
             (Z.shiftr A 3 + SHB) T X0 c (wz (at_rep T)) (wz 0) junk m1 FR fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 y18 t3 t4 t5 t6).
    all: try sassum_ce.
    (*     (             ): the list's non-exact closers first, one kind per sentence (lia only on Z goal shapes);
       the full list below stays as the fallback *)
    all: try first [ reflexivity | (rewrite ELIVE; exact DL) ].
    all: try (eapply ExecF.rng_sub'; [exact FS1| lia]).
    all: try (zgoal; first [ (unfold amem_rng, SHB, HIGHMEM_LO; unfold V_A, A_V_OFF in *; lia)
                           | (unfold V_A, A_V_OFF, HIGHMEM_LO in *; lia) ]).
    all: try first [ exact BLK | exact RA | exact FV1 | exact FI1 ].   (*      the closing exacts first *)
    all: try (lazymatch goal with |- forall _, _ => fail | |- _ => idtac end;   (*      never on the continuation *)
              first [ exact SLP | exact SLR | exact SLS | exact V1 | exact WFC | exact BLK | exact SZA | exact AWA | exact WSA
                   | exact RA | exact SAZ | exact RSA | exact S3 | exact RTC | exact MI1 | exact VIM | exact SZS | exact MAPS | exact SAL | exact S1H | exact RS1f | reflexivity
                   | (rewrite ELIVE; exact DL) | exact FV1 | exact FI1
                   | (eapply ExecF.rng_sub'; [exact FS1| lia])
                   | (unfold amem_rng, SHB, HIGHMEM_LO; unfold V_A, A_V_OFF in *; lia)
                   | (unfold V_A, A_V_OFF, HIGHMEM_LO in *; lia) ]).
    intros m' z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 HD PL V' SCn SLP' SLR' SLS' MU WM MI' SZW MAP'.
    apply ExecF.evtF_done.
    destruct (r_closeA AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                F SPE RNG1 d st1 m1 m' m0 T sv c [(p2, A2, 16400); (p1, A1, 8208)] armed p A 32784 AddrA.d_sc_dict AOK FK5 ESP
                ltac:(lia) SAB ltac:(lia) ltac:(lia) ltac:(lia) RS1 BLA HP1 BR' PR1 HD PL MU WM MI' SZW)
      as (RS2 & BLA2 & HP2 & PR2).
    pose proof (A_sitesA.zgrantA_fields d p 32784) as (_ & _ & _ & _ & _ & _ & ELV).
    assert (SHL : 2147450880 <= shadow_of (ac_s1 F - 4096))
      by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
    apply (KQ p A). split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_trans; eassumption|].
    split; [exact FP1|]. split; [rewrite ELV, DL; reflexivity|].
    exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_arena c A 57392), z5, z6, z7, z11, z12, z13, z14, z15, z16, z17, (wz (A + 16)), z28, z29, z30, z31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact RS2|]. split; [exact BLA2|]. split; [exact V'|].
    split; [apply set_arena_wfA; [exact WFC| unfold zu64; lia| unfold zu64; lia]|].
    split.
    { pose proof (A_sitesA.zgrowA_rel hp _ _ d c p A 32784 REL) as R2. unfold A_sitesA.zgrowA_c in R2.
      rewrite ELIVE, DL in R2. exact R2. }
    split; [apply A_sitesA.zgrowA_wf; [exact WF| lia| lia]|].
    split; [ksc MU|]. split; [ksc MU|]. split; [exact SCn|]. split; [ksc MU|].
    split; [exact HP2| exact PR2].
  Qed.

End FrR2.
