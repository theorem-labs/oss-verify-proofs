(*                      (                    ;             ,            directs): D17b/DUA/Tr2/Sp/A_zinlA.v = the 11-15
           D17b/DUA/Sp/A_zinlA.v (replay-free) RETARGETED to the r2 ASan pin          (     same module base name, same lemma
   names and statements, zinl_preA's 22 conjuncts in 11-15 order). Made by           's tools, then one counted rule file:
                 (2 image terms: img_lo, img_hi - img_lo),              (23 From lines, 132 qualified names to the D17b/DUA/Tr2
   vocabulary),              (0 string renames), and                                                 the 11-15 image top
   written in decimal in two proofs (zinl_malA_ok, zinl_msetA_ok) -> AddrA.img_hi (   ); D17b.DUA.ShzHeapA -> D17b.DUA.Tr2.ShzHeapA
   (Require + one qualified name;              does not move it). The text is pc-free: no register
   file, return pc or code address. The 11-15 header follows. *)
(* PROOF FILE r7 = STATEMENT r2: the proved text r6 18fc6963 (statement r1, six lemmas) + ONE definition and ONE
   lemma AT ITS END for the REFUSED outcome (zinl_refuseA, zinl_refusedA). Nothing of r1 is changed.
   PROOF FILE r1: r0 + zinl_msetA_ok (r0 = 9f721a3d built: tz3 rc 0).
   PROOF FILE r0 (      , date -u read          ): the statement r1          with TWO statements proved
   (zinl_unwA, zinl_malA_ok); the other four are still `Definition X_stmt`. SPECULATIVE until           's word on
   the statement. Every definition is r1's, byte for byte.
   STATEMENT DRAFT r1 (r0 8bf5d9d4 +       's two asks for the spine's four sites: zinl_unwA takes ONE conditional
   trace row; zinl_rawA ends with the zero stack shadow below sp. With these        says yes to the raw layer for
   the spine).
   STATEMENT DRAFT r0 (      ,           , date -u read          ; owner by             's        of          ).
   NOT COMPILED, NOT TYPE-CHECKED: every statement below is a `Definition .. : Prop`, to be type-checked in my trial
   tree, frozen by           , and only then proved (each `X_stmt` becomes `Lemma X`).

   Orig/DUA/Sp/A_zinlA.v: THE MEMORY SIDE OF THE INLINED dsl_zalloc ON THE ORIGINAL ASan IMAGE, pc-free.
   In the original, dsl.c's dsl_zalloc(V, n) is INLINED at fifteen places of target_run:
     - the arms' eleven: arm 3 (ra + 0x2290), arm 8 (+ 0x4bc4, + 0x534c), arm 12 (+ 0xd38), arm 14 (+ 0x1b74),
       arm 18 (+ 0x1548, + 0x4ae4, + 0x564c, + 0x5718), arm 23 (+ 0x18d4), arm 27 (+ 0x3d1c)
       (ArmStmtA r3's ATRACES_A rows; owners: 3, 8       ; 12, 27       ; 14, 18, 23       );
     - the spine's four in dsl_begin (ra + 0x5d0, + 0x664, + 0x6f8, + 0x790 = SpineStmtA.A_TR_MALLOC_RAS;       ).
   Each place has its own instructions and registers, so each owner walks its own code. What is THE SAME at all
   fifteen is what the memory looks like around the three steps of that code:
       (1)                     (16 + n)       (the heap interface's AI_malloc)
       (2) __asan_memset(A, 0, 16 + n)        (CalleeF6a.asan_memset_run6aF)
       (3) the link: [A] := V.arena ; [A + 8] := 16 + n ; V.arena := A ; V.live += 16 + n     (four stores)
   This text states that once, with NO machine state, NO pc, NO register and NO op index: the site's sp, V's
   address, the request size n and the heap's block list are parameters.

   TWO LAYERS, as the patched image has them:
     RAW  (the patched A_zallocA.dsl_zalloc_specA's memory content): over the raw pieces VAT / AHEAP / stk / the
          runtime cells. NO context F and no invariant: the spine's four sites (the invariant does not hold yet
          there) and the arms' eleven both stand on it.
     SITE (the patched A_sitesA.zalloc_siteA's memory content): over actx_siteA F and the OPENED invariant
          A_minvA.MemInvAo: what an arm gets back. Its conclusion is word for word what the patched
          zallocA_siteA_post gives in the granted case, without the register file; so       's cut A8_axA can
          re-close `ax8A` from it by the lines of its own ax8A_za (they read the post's memory facts only).
   A site's proof then is: its own cap walk ; AI_malloc (with zinl_unwA for the unwinder premise) ; zinl_malA_ok ;
   its walk to the memset call ; MSETF (premises: zinl_msetpreA) ; zinl_msetA_ok ; its link walk (reads:
   zinl_linkpreA) ; zinl_linkA_ok ; for an arm zinl_siteA. The REFUSED outcome (the live cap) changes no memory and
   needs no lemma here. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a CalleeF6a ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsHeapA Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
#[local] Abbreviation zgrantA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
#[local] Abbreviation zpresA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zpresA.
#[local] Abbreviation v_in_fake := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.v_in_fake.
#[local] Abbreviation zgrowA_c := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrowA_c.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
#[local] Abbreviation shad := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad.
#[local] Abbreviation shlen := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).

(* a byte outside what __asan_memset changed: the block, its stack window and that window's shadow (the Orig twin
   of A_zallocA's local tactic, word for word; a Local Ltac there, so restated here) *)
Local Ltac notin_fr :=
  let HH := fresh "HH" in
  intros HH;
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.StackA.stk_out OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
  unfold shadow_of, nshz, SHB in HH;
  rewrite ?Z2Nat.id in HH by (rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  rewrite ?Z.shiftr_div_pow2 in HH by lia;
  Z.div_mod_to_equations; lia.

(** the stack an inlined dsl_zalloc needs below the site's sp: malloc's and memset's (4096 each, one after the
    other). The patched function took 64 more for its own frame; the inlined code has none *)
Definition ZINL_STACK_A : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK.

Section ZinlA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).

  (* ===================================================================== *)
  (** ** 0. the unwinder premise of AI_malloc at a site inside target_run   *)
  (* ===================================================================== *)
  (**                      tail-jumps to malloc, so malloc returns to the site ([RA]) with s0 = target_run's frame
      pointer: the trace is target_run's record (ArmStmtA.trrec_okA at the site's sp), with and without main's
      return. An arm has the two rows from ATRACES_A (atraces_inA), the spine from its own premises *)
  Lemma zinl_unwA :
    forall (L : alayout) (RNG : footprint) (m : mem) (sp lo RA : Z) (s0 : word),
      0 <= sp < 2 ^ 64 -> 0 <= RA < 2 ^ 64 ->
      trrec_okA L m sp (bv_unsigned s0) ->
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) ->
      (* r1 (      's ask 1): ONE conditional row, the form the spine has (SpineStmtA / ASpInv.unw_okA); an arm
         proves it from its two ATRACES_A rows by the case split *)
      In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC :: RA
            :: (if bv_unsigned s0 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L
                then [A_MAIN_TR_RA] else []))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      bv_unsigned s0 <> sp + 8
      /\ exists tr : list Z,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo
             OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC (wz sp) s0 (wz RA) tr.
  Proof.
    intros L RNG m sp lo RA s0 SPR RAR (T1 & T2 & TM & _) FS IN.
    split; [lia|].
    exists (if bv_unsigned s0 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L
            then [A_MAIN_TR_RA] else []).
    left. rewrite !unsigned_lit by lia.
    split; [exact T1|].
    split; [apply (TM sp OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.UDEPTH);
            [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.UDEPTH; lia]|].
    split; [destruct (bv_unsigned s0 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L); cbn; lia|].
    split; [exact IN| exact FS].
  Qed.

  (* ===================================================================== *)
  (** ** 1. THE RAW LAYER                                                   *)
  (* ===================================================================== *)
  (** the site's entry (A_zallocA.dsl_zalloc_specA's premises, at the site's own sp; [v] = V's cell record,
      [LB] = the heap's block list, [lo] = the run's stack floor) *)
  Definition zinl_preA (L : alayout) (RNG : footprint) (sp vA n lo : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) : Prop :=
    VAT psegs m vA v /\ vmc_wf v /\ vA mod 8 = 0 /\ mv_live v = d_live d /\ 0 <= mv_live v <= 4194304
    /\ 0 <= n <= 65536
    /\ AHEAPa L RNG (psa_m s) LB m /\ v_in_fake LB vA /\ amem_rng vA VSIZE
    /\ mem_inv psegs m /\ stk psegs m lo sp /\ ATOP + 4096 <= lo /\ lo <= sp - ZINL_STACK_A /\ sp mod 16 = 0
    /\ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m
    /\ shz0 psegs m vA VSIZE /\ stk_shz0 psegs m sp ZINL_STACK_A
    /\ rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo)
    /\ rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
    /\ rng RNG vA VSIZE /\ rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)).

  (** (1) after malloc(16 + n): AMalloc_iface.amalloc_post's memory content at the site's sp; [m2] = the memory
      malloc returns, [A] = the block's address (the header; the payload is A + 16), [p] its model pointer *)
  Definition zinl_malA (L : alayout) (RNG RNG' : footprint) (sp n lo : Z) (s s' : PStateA) (LB : list ablock)
      (m m2 : mem) (p : aptrA) (A : Z) : Prop :=
    fp_le RNG RNG' /\ psa_so s' = psa_so s
    /\ mem_inv psegs m2 /\ stk psegs m2 lo sp
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres CI LB sp m m2
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_range A (16 + n)
    /\ AHEAPa L RNG' (psa_m s') (HB p A (16 + n) :: LB) m2
    /\ (exists junk : list byte, rw_cells psegs m2 A [CB (Z.to_nat (16 + n)) junk])
    /\ rng RNG' A (16 + n) /\ rng RNG' (shad A) (shlen (16 + n + 7)).

  (** what CalleeF6a.asan_memset_run6aF asks for __asan_memset(A, 0, t) called at [sp] on [m2] (its premises,
      in its order, without the three register equations) *)
  Definition zinl_msetpreA (RNG' : footprint) (sp A t : Z) (m2 : mem) : Prop :=
    0 <= A /\ 0 <= t /\ A + t < 2 ^ 64
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m2 A t
    /\ shz psegs m2 A t /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m2 A t
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m2 /\ mem_inv psegs m2
    /\ HIGHMEM_LO <= sp - AM_STK /\ sp <= 2 ^ 47
    /\ stk_shz0 psegs m2 sp AM_STK /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m2 (sp - AM_STK) AM_STK
    /\ (A + t <= sp - AM_STK \/ sp <= A)
    /\ rng RNG' AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG' (sp - AM_STK) AM_STK /\ rng RNG' A t
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG' A t.

  (** (2) after __asan_memset(A, 0, t): CalleeF6a.asan_memsetF_post's memory content; [m3] = the memory it returns *)
  Definition zinl_msetA (sp A t : Z) (m2 m3 : mem) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.filled m3 A (A + t) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.ms_bb 0)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.agree_out ((A, t) :: stk_out sp AM_STK) m2 m3
    /\ stk_shz0 psegs m3 sp AM_STK
    /\ (forall x, m2 x <> None -> m3 x <> None)
    /\ mem_inv psegs m3.

  (** what the link's walk reads and writes on [m3]: V's record, the block's zeroed header and its two shadow
      bytes, where the block lies (apart from V, below the stack floor, its shadow apart from it and from V), the
      footprint of all of it, and every cell at or above the site's sp as it was at the entry (the frame words
      the site loads: the cap constant, the address of V.arena, ..) *)
  Definition zinl_linkpreA (RNG' : footprint) (sp vA n lo : Z) (v : vmc) (A : Z) (m m3 : mem) : Prop :=
    VAT psegs m3 vA v /\ mem_inv psegs m3 /\ stk psegs m3 lo sp
    /\ shz0 psegs m3 vA VSIZE
    /\ rw_cells psegs m3 A [C8 (wz 0); C8 (wz 0); CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
    /\ u8ro psegs m3 (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 2)
    /\ 0 < A /\ A mod 16 = 0 /\ A + (16 + n) <= lo
    /\ (vA + VSIZE <= A \/ A + (16 + n) <= vA)
    /\ (Z.shiftr A 3 + SHB + 2 <= A \/ A + (16 + n) <= Z.shiftr A 3 + SHB)
    /\ (Z.shiftr A 3 + SHB + 2 <= vA \/ vA + VSIZE <= Z.shiftr A 3 + SHB)
    /\ 0 <= Z.shiftr A 3 + SHB /\ Z.shiftr A 3 + SHB + 2 <= lo
    /\ rng RNG' A (16 + n) /\ rng RNG' (Z.shiftr A 3 + SHB) 2
    /\ rng RNG' vA VSIZE /\ rng RNG' (shadow_of vA) (Z.of_nat (nshz vA VSIZE))
    /\ (forall A0 cs, rw_cells psegs m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2 ^ 47 ->
          rw_cells psegs m3 A0 cs).

  (** (3) the link's four stores, as the site's walk leaves them: [m'] = the memory after them *)
  Definition zinl_linkA (vA n : Z) (v : vmc) (A : Z) (m3 m' : mem) : Prop :=
    munch [(A, A + 16); (vA + 176, vA + 192)] m3 m' /\ wmono psegs m3 m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' A [C8 (wz (mv_arena v)); C8 (wz (16 + n))]
    /\ rw_cells psegs m' (vA + 176) [C8 (wz A); C8 (wz (mv_live v + (16 + n)))].

  (** THE RAW RESULT: the memory content of A_zallocA.dsl_zalloc_postA's granted case, at the site's sp
      (zpresA: what the site keeps of the heap interface's client view, all but V.arena / V.live) *)
  Definition zinl_rawA (L : alayout) (RNG' : footprint) (sp vA n lo : Z) (v : vmc) (s s' : PStateA)
      (LB : list ablock) (m m' : mem) (p : aptrA) (A : Z) : Prop :=
    mem_inv psegs m' /\ stk psegs m' lo sp /\ psa_so s' = psa_so s
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' /\ shz0 psegs m' vA VSIZE
    /\ zpresA AI LB sp vA m m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_range A (16 + n)
    /\ mv_live v + (16 + n) <= 4194304
    /\ AHEAPa L RNG' (psa_m s') (HB p A (16 + n) :: LB) m'
    /\ rw_cells psegs m' A [C8 (wz (mv_arena v)); C8 (wz (16 + n));
                            CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
    /\ VAT psegs m' vA (set_arena v A (mv_live v + (16 + n)))
    /\ rng RNG' A (16 + n) /\ rng RNG' (shad A) (shlen (16 + n + 7))
    (* r1 (      's ask 2), LAST: the zero stack shadow below the site's sp again (memset's post has it at m3 and
       the link's stores keep it; zpresA says nothing below sp), so a site FOLLOWED BY ANOTHER SITE (the spine's
       four in a row, arms 8 and 18) meets the next zinl_preA *)
    /\ stk_shz0 psegs m' sp ZINL_STACK_A.

  (** after (1): memset's premises hold, and the site's NULL test on malloc's result fails *)
  Lemma zinl_malA_ok :
    forall L RNG RNG' sp vA n lo v (d : DS) s s' LB m m2 p A,
      zinl_preA L RNG sp vA n lo v d s LB m ->
      zinl_malA L RNG RNG' sp n lo s s' LB m m2 p A ->
      0 < A < 2 ^ 47 /\ zinl_msetpreA RNG' sp A (16 + n) m2.
  Proof.
    intros L RNG RNG' sp vA n lo v d s s' LB m m2 p A PRE MAL.
    destruct PRE as (V & WF & AL & LIVE & LR & NR & HA & VF & VR & MI & ST & LOA & LOS & SP16 & STOP & RT & SZV & SZS
                     & FSTK & FIMG & FV & FVS).
    destruct MAL as (LE & SOE & MI2 & ST2 & HPR & BR & HA2 & (junk & BLK) & RA & RAS).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold ZINL_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in *.
    pose proof BR as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2 (or_introl eq_refl))
      as (_ & _ & _ & _ & ABS & WRB & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in WRB, WRW.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (A0 : AddrA.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia).
    assert (A8 : A mod 8 = 0) by (Z.div_mod_to_equations; lia).
    split; [lia|].
    unfold zinl_msetpreA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
    split; [lia|]. split; [lia|]. split; [lia|].
    split.
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.cells_mapped m2 A _ BLK ltac:(lia)) as MAPA.
      cbn [cells_size csize] in MAPA. rewrite Nat.add_0_r, Z2Nat.id in MAPA by lia. exact MAPA. }
    split.
    { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShzHeapA.shz_of_ablock_any psegs m2 A (16 + n) A (16 + n) ABS
               ltac:(lia) ltac:(lia) A8 ltac:(lia) ltac:(lia) ltac:(lia)). }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|].
      split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|]. unfold shw.
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
      replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad RLO)
        by (unfold shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia).
      replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen (RHI - RLO));
        [exact WRW|].
      unfold nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    split.
    { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA2 RT). }
    split; [exact MI2|].
    split; [unfold HIGHMEM_LO; lia|]. split; [lia|].
    split.
    { (* the zero stack shadow below sp is a client range of malloc's keep: the shadow of stack addresses >= ATOP *)
      unfold stk_shz0, shz0, u8ro in SZS |- *.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres_bytes_at CI LB sp m m2 _ _ HPR SZS _).
      rewrite repeat_length. right; right. left.
      unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    split.
    { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.stk_mapped m2 lo sp (sp - 4096) 4096 ST2
               ltac:(lia) ltac:(lia) ltac:(lia)). }
    split; [lia|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FIMG)|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub;
        [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK)| lia| lia]. }
    split; [exact RA|].
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.win_shad_rng_blk AI _ _ _ _ _ p A (16 + n) A (16 + n)
             HA2 (or_introl eq_refl) ltac:(lia) ltac:(lia) ltac:(lia)).
  Qed.

  (** after (2): what the link's walk needs *)
  Lemma zinl_msetA_ok :
    forall L RNG RNG' sp vA n lo v (d : DS) s s' LB m m2 m3 p A,
      zinl_preA L RNG sp vA n lo v d s LB m ->
      zinl_malA L RNG RNG' sp n lo s s' LB m m2 p A ->
      zinl_msetA sp A (16 + n) m2 m3 ->
      zinl_linkpreA RNG' sp vA n lo v A m m3.
  Proof.
    intros L RNG RNG' sp vA n lo v d s s' LB m m2 m3 p A PRE MAL MSET.
    destruct PRE as (V & WF & AL & LIVE & LR & NR & HA & VF & VR & MI & ST & LOA & LOS & SP16 & STOP & RT & SZV & SZS
                     & FSTK & FIMG & FV & FVS).
    destruct MAL as (LE & SOE & MI2 & ST2 & HPR & BR & HA2 & (junk & BLK) & RA & RAS).
    destruct MSET as (FL & AG & SZ3 & GR & MI3).
    unfold zinl_linkpreA.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    destruct VF as (cV & FA & fn & INV & FAV & VFA).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INV) as FB.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FB.
    unfold ZINL_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK, VSIZE in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FB.
    pose proof BR as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2 (or_introl eq_refl))
      as (_ & _ & _ & _ & ABS & WRB & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in WRB, WRW.
    assert (NEV : HB p A (16 + n) <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cV) FA fn) by discriminate.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA2
                  (or_introl eq_refl) (or_intror INV) NEV) as DJV.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in DJV.
    assert (BV : vA + 648 <= A \/ A + (16 + n) <= vA) by lia.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (A0 : AddrA.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia).
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    unfold amem_rng, HIGHMEM_LO, SHB in VR.
    (* V across malloc (a live fake frame is client memory) and across memset (apart from what it wrote) *)
    assert (V2 : VAT psegs m2 vA v).
    { unfold VAT in V |- *.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres_rw_cells CI LB sp m m2 vA _ HPR V _).
      rewrite vcells_size. unfold VSIZE. left. right; right. exists cV, FA, fn. split; [exact INV| lia]. }
    assert (V3 : VAT psegs m3 vA v).
    { unfold VAT in V2 |- *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_agree; [exact V2| exact AG|].
      intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx. notin_fr. }
    assert (ST3 : stk psegs m3 lo sp).
    { destruct ST2 as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
      destruct (S2 a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
      assert (NN : m3 (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
      split.
      - unfold wview. destruct (m3 (wa a)) eqn:E; [discriminate| contradiction].
      - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
        destruct (m3 (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
    (* V's zero shadow: the shadow of a live fake frame is client memory of malloc; memset left it alone *)
    assert (SZV2 : shz0 psegs m2 vA 648).
    { unfold shz0, u8ro in SZV |- *.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres_bytes_at CI LB sp m m2 _ _ HPR SZV _).
      rewrite repeat_length, N81. change (Z.of_nat 81) with 81. right; right. right; right. exists cV, FA, fn.
      split; [exact INV|].
      unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SZV3 : shz0 psegs m3 vA 648).
    { unfold shz0, u8ro in SZV2 |- *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_agree; [exact SZV2| exact AG|].
      intros i Hi. rewrite repeat_length, N81 in Hi. notin_fr. }
    (* the block: zero after memset; its first two shadow bytes zero, before and after *)
    pose proof (wr_at_transport psegs m2 m3 A (16 + n) WRB
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs m2 m3 GR)) as WRB3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.filled_cells m3 A (16 + n) FL WRB3
                  ltac:(lia) ltac:(lia) ltac:(lia)) as FLC.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zero_block_splitA m3 A n ltac:(lia) FLC) as [BH BP].
    assert (BZ : rw_cells psegs m3 A [C8 (wz 0); C8 (wz 0); CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 A
                      [C8 (wz 0); C8 (wz 0)] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
      split; [| cbn [cells_size csize Nat.add]; replace (A + Z.of_nat 16) with (A + 16) by lia; exact BP].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.InitMem.rw_cells_recast; [exact BH| cbn; tauto| reflexivity| reflexivity]. }
    assert (SAZ2 : u8ro psegs m2 (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 2)).
    { unfold u8ro, bytes_at.
      split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
      split; [cbn [length repeat]; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
      intros i Hi. cbn [length repeat] in Hi. rewrite nth_error_repeat by lia.
      pose proof (ABS (Z.of_nat i) ltac:(lia) ltac:(lia)) as E.
      replace (8 * Z.of_nat i + 8 <=? 16 + n) with true in E by (symmetry; apply Z.leb_le; lia).
      unfold mrd.
      replace (wa (Z.shiftr A 3 + SHB + Z.of_nat i))
        with (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A + Z.of_nat i))
        by (f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia).
      rewrite E. reflexivity. }
    assert (SAZ3 : u8ro psegs m3 (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 2)).
    { unfold u8ro in SAZ2 |- *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_agree; [exact SAZ2| exact AG|].
      intros i Hi. rewrite repeat_length in Hi. notin_fr. }
    split; [exact V3|]. split; [exact MI3|]. split; [exact ST3|]. split; [exact SZV3|]. split; [exact BZ|].
    split; [exact SAZ3|].
    split; [lia|]. split; [exact BM16|]. split; [lia|]. split; [exact BV|].
    split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
    split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
    split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
    split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
    split; [exact RA|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RAS| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FV)|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FVS)|].
    intros A0' cs RC H1 H2.
    assert (RC2 : rw_cells psegs m2 A0' cs).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres_rw_cells CI LB sp m m2 A0' cs HPR RC _).
      left. left. lia. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_agree; [exact RC2| exact AG|].
    intros x Hx. notin_fr.
  Qed.

  (** after (3): the raw result *)
  Lemma zinl_linkA_ok :
    forall L RNG RNG' sp vA n lo v (d : DS) s s' LB m m2 m3 m' p A,
      zinl_preA L RNG sp vA n lo v d s LB m ->
      zinl_malA L RNG RNG' sp n lo s s' LB m m2 p A ->
      zinl_msetA sp A (16 + n) m2 m3 ->
      zinl_linkA vA n v A m3 m' ->
      mv_live v + (16 + n) <= 4194304 ->
      zinl_rawA L RNG' sp vA n lo v s s' LB m m' p A.
  Proof.
    intros L RNG RNG' sp vA n lo v d s s' LB m m2 m3 m' p A PRE MAL MSET LINK LIVEB.
    pose proof (zinl_malA_ok L RNG RNG' sp vA n lo v d s s' LB m m2 p A PRE MAL) as (AR & MP).
    pose proof (zinl_msetA_ok L RNG RNG' sp vA n lo v d s s' LB m m2 m3 p A PRE MAL MSET) as LP.
    destruct MP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZW2 & _).
    destruct LP as (V3 & MI3' & ST3 & SZV3 & BZ & SAZ3 & A1 & A16 & ALO' & BV & SAB & SAV & SA0 & SAL & RA' & RSA & FV'
                    & FVS' & KEEP).
    destruct PRE as (V & WF & AL & LIVE & LR & NR & HA & VF & VR & MI & ST & LOA & LOS & SP16 & STOP & RT & SZV & SZS
                     & FSTK & FIMG & FV & FVS).
    destruct MAL as (LE & SOE & MI2 & ST2 & HPR & BR & HA2 & (junk & BLK) & RA & RAS).
    destruct MSET as (FL & AG & SZ3 & GR & MI3).
    destruct LINK as (MU & WM & MI' & CA & CV).
    unfold zinl_rawA.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    destruct VF as (cV & FA & fn & INV & FAV & VFA).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INV) as FB.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FB.
    unfold ZINL_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK, VSIZE in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FB.
    pose proof BR as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    unfold amem_rng, HIGHMEM_LO, SHB in VR.
    (* the heap across memset (its frame: the block, the stack window and that window's shadow) and across the link *)
    assert (HA3 : AHEAPa L RNG' (psa_m s') (HB p A (16 + n) :: LB) m3).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m2 m3
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.fr_ivs ((A, 16 + n) :: stk_out sp 4096)) HA2
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.agree_out_munch _ _ _ AG)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GR) _).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.fr_ivs stk_out fst snd].
      constructor; [right; left; exists (HB p A (16 + n)); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; left; cbn [fst snd]; lia|].
      constructor; [|constructor].
      right; right; left; cbn [fst snd].
      unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (HAf : AHEAPa L RNG' (psa_m s') (HB p A (16 + n) :: LB) m').
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m3 m'
                [(A, A + 16); (vA + 176, vA + 192)] HA3 MU WM _).
      constructor; [right; left; exists (HB p A (16 + n)); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; right; right; exists cV, FA, fn; split; [right; exact INV| cbn [fst snd]; lia]| constructor]. }
    split; [exact MI'|].
    split.
    { destruct ST3 as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
      destruct (S2 a Ha) as (W0 & b & Hb).
      split; [apply WM; exact W0|].
      rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
      rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
      exists b. rewrite <- Hb. apply MU. rewrite wa_unsigned by lia. cbn [outside]. repeat split; try exact I; lia. }
    split; [exact SOE|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAf RT)|].
    split.
    { unfold shz0, u8ro in SZV3 |- *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact SZV3| exact MU|].
      intros i Hi. rewrite repeat_length, N81 in Hi. cbn [outside]. unfold shadow_of, SHB.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    split.
    { (* what the site keeps: malloc's client view, memset's frame, the link's two windows *)
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zpresA. intros a Ha HC NV.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.client_lo AI _ _ _ _ _ _ _ HA HC) as HS.
      destruct (HPR a Ha HC) as [E2 W2].
      assert (NB : ~ (A <= a < A + (16 + n)))
        by (intros HB'; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.blk_not_client AI _ _ _ _ _ _ _ _ sp a
                                 HA2 HB' ltac:(lia) HC)).
      assert (E23 : m3 (wa a) = m2 (wa a)).
      { destruct (Z_lt_le_dec a (shadow_of (sp - 4096))) as [L1|L1];
          [| destruct (Z_lt_le_dec a (shadow_of (sp - 4096) + Z.of_nat (nshz (sp - 4096) 4096))) as [L2|L2]].
        - apply AG. rewrite wa_unsigned by lia.
          cbn [stk_out OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges]. intros [HH|[HH|[HH|[]]]]; lia.
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zero_window_eq; [exact SZW2| exact SZ3| lia| | lia].
          unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
        - apply AG. rewrite wa_unsigned by lia.
          cbn [stk_out OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges]. intros [HH|[HH|[HH|[]]]]; lia. }
      assert (E3f : m' (wa a) = m3 (wa a))
        by (apply MU; rewrite wa_unsigned by lia; cbn [outside]; repeat split; try exact I; lia).
      split; [rewrite E3f, E23, E2; reflexivity|].
      intros W0. apply WM. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GR).
      apply W2. exact W0. }
    split; [exact BR|]. split; [exact LIVEB|]. split; [exact HAf|].
    split.
    { (* the block: the two header words the link wrote, the payload memset zeroed *)
      apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 A
                      [C8 (wz 0); C8 (wz 0)] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])) in BZ.
      destruct BZ as [_ BP3]. cbn [cells_size csize Nat.add] in BP3.
      replace (A + Z.of_nat 16) with (A + 16) in BP3 by lia.
      assert (BP' : rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact BP3| exact MU|].
        intros x Hx. cbn [cells_size csize] in Hx. cbn [outside]. repeat split; try exact I; lia. }
      apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' A
                      [C8 (wz (mv_arena v)); C8 (wz (16 + n))] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
      split; [exact CA|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP'. }
    split.
    { (* V's record: every cell but the arena and live words rides the munch; those two are the link's *)
      pose proof V3 as V3o. vat_open V3o.
      vat_close. unfold set_arena. vmcbn.
      lazymatch type of V3o with rw_cells _ _ _ ?l =>
        change l with (firstn 25 l ++ (firstn 2 (skipn 25 l) ++ skipn 27 l)) in V3o end.
      apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 vA _ _)) in V3o.
      destruct V3o as [VLO VR1].
      apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 _ _ _)) in VR1.
      destruct VR1 as [_ VHI].
      cbn [firstn skipn cells_size csize Nat.add] in VLO, VHI.
      lazymatch goal with |- rw_cells _ _ _ ?l =>
        change l with (firstn 25 l ++ (firstn 2 (skipn 25 l) ++ skipn 27 l)) end.
      apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' vA _ _)).
      cbn [firstn skipn cells_size csize Nat.add].
      split.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact VLO| exact MU|].
        intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. repeat split; try exact I; lia.
      - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' _ _ _)).
        cbn [cells_size csize Nat.add].
        split.
        + replace (vA + Z.of_nat 176) with (vA + 176) by lia. exact CV.
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact VHI| exact MU|].
          intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. repeat split; try exact I; lia. }
    split; [exact RA|]. split; [exact RAS|].
    (* the zero stack shadow below sp: memset left it zero; the link's stores lie apart from it *)
    unfold stk_shz0, shz0, u8ro in SZ3 |- *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact SZ3| exact MU|].
    intros i Hi. rewrite repeat_length in Hi.
    assert (IB : Z.of_nat i < (sp - 4096 + 4096 - 1) / 8 - (sp - 4096) / 8 + 1)
      by (rewrite <- (nshz_val (sp - 4096) 4096) by lia; lia).
    assert (XB : 2147450880 <= shadow_of (sp - 4096) + Z.of_nat i < 17594333495296).
    { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear Hi. Z.div_mod_to_equations. lia. }
    cbn [outside]. repeat split; try exact I; lia.
  Qed.

  (* ===================================================================== *)
  (** ** 2. THE SITE LAYER (an arm: over the opened invariant)              *)
  (* ===================================================================== *)
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable glob_shzA : mem -> Prop.
  (* the proofs take A_sitesA's laws as Section hypotheses, word for word: LR_FRAMEc, LR_ARENA, GS_ACI, ACI_DSLC,
     ACI_ERRNO, ACI_GOTSTD, ACI_STDC, ACI_AUXV, ACI_FILE, ACI_BUF (they are premises of A_sitesA.zkeep_minvA,
     which the site lemma's proof calls). They are not written out in this statement draft *)
  (* PROOF FILE: the laws, word for word from Orig/DUA/Sp/A_sitesA (the ones zkeep_minvA takes) *)
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** an arm's entry gives the raw entry (A_sitesA.zalloc_siteA's first half): [c] = V's record of the opened
      invariant, the block list is A_minvA.LBa F LA LBL *)
  Lemma zinl_pre_of_minvA :
    forall F RNG (d : DS) s m c LA LBL errv (sp n : Z),
      actx_siteA F -> fpA F RNG ->
      MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      stk psegs m (ac_lo F) sp -> ac_lo F + ZINL_STACK_A <= sp -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
      stk_shz0 psegs m sp ZINL_STACK_A ->
      0 <= n <= 65536 ->
      zinl_preA (ac_L F) RNG sp (V_A F) n (ac_lo F) c d s (LBa F LA LBL) m.
  Proof.
    intros F RNG d s m c LA LBL errv sp n AOK FP MI0 ST LOZ SPS SP16 SZS NR.
    assert (LO4 : ATOP + 4096 <= ac_lo F) by (pose proof AOK as (_ & H & _); exact H).
    pose proof MI0 as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                       & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* the cell record is well formed (A_sitesA.zalloc_siteA's lines) *)
    assert (AR : 0 <= mv_arena c < 2^64).
    { clear - CH HP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
      destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
      destruct CH as (_ & _ & -> & A0P & _ & _).
      assert (INA : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap b') A0 sz)
                       (LBa F ((b', A0, sz) :: LA') LBL)).
      { apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|]. apply in_or_app. right.
        apply in_or_app. left. left. reflexivity. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INA)
        as (_ & BS & BB). cbn in BS, BB. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.VAT_lengthsA librep glob_shzA _ _ _ V) as (SL & _).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_live _ WF) as RL.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & ELIVE & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP
                  (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    assert (WFC : vmc_wf c).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF);
        try (unfold Prelim.zlength in *; lia); try exact AR; exact SL. }
    assert (VINF : v_in_fake (LBa F LA LBL) (V_A F)).
    { destruct VFK as (cf & INF & VSZ).
      exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf).
      split; [apply in_or_app; right; exact INF|]. unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    assert (V8 : V_A F mod 8 = 0) by (unfold V_A, A_V_OFF; Z.div_mod_to_equations; lia).
    unfold zinl_preA, ZINL_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in *.
    split; [exact V|]. split; [exact WFC|]. split; [exact V8|].
    split; [first [exact ELIVE | symmetry; exact ELIVE]|].
    split; [lia|]. split; [exact NR|]. split; [exact HP|]. split; [exact VINF|].
    split; [unfold A_V_SIZE, VSIZE in *; exact VR|].
    split; [exact MI|]. split; [exact ST|]. split; [exact LO4|]. split; [lia|]. split; [exact SP16|]. split; [lia|].
    split; [exact RT|]. split; [unfold A_V_SIZE, VSIZE in *; exact SZV|]. split; [exact SZS|].
    split; [exact FSTK|]. split; [exact FIMG|]. split; [unfold A_V_SIZE, VSIZE in *; exact FV|].
    unfold A_V_SIZE, VSIZE in *; exact FVS.
  Qed.

  (** what an arm gets back: A_sitesA.zallocA_siteA_post's granted case without the register file *)
  Definition zinl_grantA (F : actxA) (d : DS) (s : PStateA) (c : vmc) (LA LBL : list ablk3) (m : mem) (sp n : Z)
      (errv : word) (s' : PStateA) (RNG' : footprint) (m' : mem) (p : aptrA) (A : Z) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zsite_commonA AI glob_shzA F s s' d LA LBL sp m m' errv
    /\ vhull_okA RNG' m' (V_A F)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_range A (16 + n) /\ d_live d + (16 + n) <= 4194304
    /\ VAT psegs m' (V_A F) (zgrowA_c c A (16 + n))
    /\ vm_rel hp (ac_pay F) (ac_cfg F) (zgrantA d p (16 + n)) (zgrowA_c c A (16 + n))
    /\ vm_wf (zgrantA d p (16 + n))
    /\ arena_chain psegs m' A (d_arena (zgrantA d p (16 + n))) ((p, A, 16 + n) :: LA)
    /\ scratch_okA m' (zgrantA d p (16 + n)) ((p, A, 16 + n) :: LA)
    /\ AHEAPa (ac_L F) RNG' (psa_m s') (LBa F ((p, A, 16 + n) :: LA) LBL) m'
    /\ librep m' d (pws c) LA LBL
    /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
    /\ rng RNG' A (16 + n) /\ rng RNG' (shad A) (shlen (16 + n + 7)).

  (** THE SITE LEMMA: the raw result at an arm's opened invariant gives the arm's result *)
  Lemma zinl_siteA :
    forall F RNG RNG' (d : DS) s s' m m' c LA LBL errv (sp n : Z) p A,
      actx_siteA F ->
      MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      ac_lo F <= sp -> sp <= ac_sp F -> fp_le RNG RNG' -> 0 <= n <= 65536 ->
      zinl_rawA (ac_L F) RNG' sp (V_A F) n (ac_lo F) c s s' (LBa F LA LBL) m m' p A ->
      zinl_grantA F d s c LA LBL m sp n errv s' RNG' m' p A.
  Proof.
    intros F RNG RNG' d s s' m m' c LA LBL errv sp n p A AOK MI0 SPL SPS FPLE NR RAW.
    destruct RAW as (MI' & ST' & SOE & RT' & SZV' & ZP & BR & LOK & HEAP' & BLK & V' & FA & FAS & SZS').
    pose proof MI0 as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                       & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & ELIVE & _).
    assert (INC : incl (LBa F LA LBL) (HB p A (16 + n) :: LBa F LA LBL)) by (intros x Hx; right; exact Hx).
    (* the outcome-independent keeps: the kept A_sitesA.zkeep_minvA *)
    assert (KEEP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zsite_commonA AI glob_shzA F s s' d LA LBL sp m m' errv
                   /\ vhull_okA RNG' m' (V_A F)
                   /\ arena_chain psegs m' (mv_arena c) (d_arena d) LA /\ scratch_okA m' d LA
                   /\ librep m' d (pws c) LA LBL).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zkeep_minvA)
        with (RNG := RNG) (RNG' := RNG') (LB' := HB p A (16 + n) :: LBa F LA LBL); eassumption. }
    destruct KEEP as (COMMON & VH' & CH' & SCR' & LR').
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' A
                    [C8 (wz (mv_arena c)); C8 (wz (16 + n))]
                    [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])) in BLK.
    destruct BLK as [BH BP]. cbn [cells_size csize Nat.add] in BP. replace (A + Z.of_nat 16) with (A + 16) in BP by lia.
    pose proof BR as (BA1 & BA2 & BA3 & BA4).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BA1.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrantA_fields d p (16 + n))
      as (EA & EH & ET & EB & EP & EC & EL).
    unfold zinl_grantA.
    split; [exact COMMON|]. split; [exact VH'|]. split; [exact BR|].
    split; [first [rewrite <- ELIVE; exact LOK | rewrite ELIVE; exact LOK | lia]|].
    split; [exact V'|].
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrowA_rel; exact REL|].
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrowA_wf;
            [exact WF| lia| first [rewrite <- ELIVE; exact LOK | rewrite ELIVE; exact LOK | lia]]|].
    split.
    { rewrite EA. cbn [arena_chain]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [lia|]. split; [lia|]. exists (mv_arena c). split; [exact BH| exact CH']. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.scratch_okA_grow; [exact SCR'| exact ET]|].
    split.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_perm AI); [| exact HEAP'].
      unfold LBa. rewrite !map_app. cbn [map to_ablock fst snd]. rewrite <- !app_assoc. apply Permutation_middle. }
    split; [exact LR'|].
    split; [exact BP|]. split; [exact FA| exact FAS].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** r2 (ADDED; nothing above changed): THE REFUSED OUTCOME            *)
  (* ------------------------------------------------------------------ *)
  (** The live cap is exceeded: the inlined code jumps away BEFORE the malloc call and has written nothing. What
      an arm has then is the refused case of A_sitesA.zallocA_siteA_post at the SAME memory, footprint and
      program state: the site's keeps hold of m against itself, and V's record, the arena's chain, the scratch
      blocks, the heap and the library stand as they were. (The other machine exit, malloc returning NULL, is not
      an outcome: AI_malloc's post has no NULL case, and zinl_malA_ok gives 0 < A.) *)
  Definition zinl_refuseA (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (c : vmc) (LA LBL : list ablk3)
      (m : mem) (sp : Z) (errv : word) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zsite_commonA AI glob_shzA F s s d LA LBL sp m m errv
    /\ vhull_okA RNG m (V_A F)
    /\ VAT psegs m (V_A F) c
    /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_okA m d LA
    /\ AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m
    /\ librep m d (pws c) LA LBL.

  Lemma zinl_refusedA :
    forall F RNG (d : DS) s m c LA LBL errv (sp : Z),
      actx_siteA F ->
      MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      stk psegs m (ac_lo F) sp -> ac_lo F <= sp -> sp <= ac_sp F ->
      zinl_refuseA F RNG d s c LA LBL m sp errv.
  Proof.
    intros F RNG d s m c LA LBL errv sp AOK MI0 ST SPL SPS.
    pose proof MI0 as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                       & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    assert (ZP : zpresA AI (LBa F LA LBL) sp (V_A F) m m)
      by (intros a Ha HC NV; split; [reflexivity| intros W; exact W]).
    assert (SZV' : shz0 psegs m (V_A F) VSIZE) by (unfold A_V_SIZE, VSIZE in *; exact SZV).
    assert (SOE : psa_so s = psa_so s) by reflexivity.
    assert (FPLE : fp_le RNG RNG) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl).
    assert (INC : incl (LBa F LA LBL) (LBa F LA LBL)) by (intros x Hx; exact Hx).
    assert (KEEP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zsite_commonA AI glob_shzA F s s d LA LBL sp m m errv
                   /\ vhull_okA RNG m (V_A F)
                   /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_okA m d LA
                   /\ librep m d (pws c) LA LBL).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zkeep_minvA)
        with (RNG := RNG) (RNG' := RNG) (LB' := LBa F LA LBL); eassumption. }
    destruct KEEP as (COMMON & VH' & CH' & SCR' & LR').
    unfold zinl_refuseA.
    split; [exact COMMON|]. split; [exact VH'|]. split; [exact V|]. split; [exact CH'|]. split; [exact SCR'|].
    split; [exact HP| exact LR'].
  Qed.
End ZinlA.

(* OPEN POINTS OF THIS STATEMENT DRAFT:
   1. NOT TYPE-CHECKED. Names I wrote from reading the Orig twins in       's trial tree (F/trial/tos4/tree):
      A_zallocA (zgrantA, zpresA, v_in_fake), A_sitesA (zsite_commonA, zgrowA_c: their argument order after the
      Section closes is a guess), AMalloc_iface (aheap_pres, aunw: Section arguments), Callee6a / CalleeF6a,
      E1/MemRel / MemFill. The first type-check settles them.
   2. the image range literal `[a1115] [a1115]` is CalleeF6a's own (its memset premise); the raw entry carries it
      in that form so the site hands it over as it stands.
   3. zinl_linkpreA's list of placement facts is what the PATCHED zalloc walk had in view at its stores (its BV,
      SAB, SAV, SAL); a site whose link walk needs one more says so and the definition grows by a conjunct at its
      END (so a `.. & _` pattern keeps working).
   4. the two-cell forms `[C8 ..; C8 ..]` at A and at V + 176 in zinl_linkA: a site whose walk leaves one-cell
      facts joins them (rw_cells_app); if every site's walk leaves one-cell facts the definition takes that form.
   5. the cap test itself (V.live + 16 + n against 4 MiB, the frame's constant word) is each site's own walk: the
      result `mv_live v + (16 + n) <= 4194304` is a premise of zinl_linkA_ok.
   6. ax8A (      's cut A8_axA): its first conjunct IS MemInvAo over (pre ++ LA2); the site layer stands on
      MemInvAo and actx_siteA, as the patched A_sitesA.zalloc_siteA does, and the cut's own ax8A_za lines turn
      zinl_grantA into the next ax8A. ASKED of        before this is filed. *)
