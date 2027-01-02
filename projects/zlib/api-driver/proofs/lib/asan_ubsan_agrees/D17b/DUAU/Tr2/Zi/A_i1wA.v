(*                      (claim                                   item (1),                      ; route             ): AU
   D17b/DUAU/Tr2/Zi/A_i1wA = the 11-15 Both route of D17b/Both/DUA/Zi/A_i1wA.v (      unreplayed copy, md5         ):
   port_r4 +             (paths only), retarget_r5 +             (byte-identical: no image literal), then     , proof
   text only: the disjointness / outside side goals of tr4, tr3s, outK and the     bullets cut to their arithmetic facts
   with the divisions turned into equations once, before the split (the original order kept as each fallback); crange's
   and AI0's lia on the arithmetic facts (the original as the fallback); edition 5 (the speed-only SUPERSEDES of         ):
   the two shadow-window outside goals one step per sentence. NO STATEMENT CHANGED. The AU inflateInit_ is the
   inlined body (700 bytes / 175 instructions, EQUAL to the 11-15 Both build up to addresses), walked by Zi/B_i1F; the DUA
   r2 template's jump lemma A_iinitF.aiiA_jump_ok has no AU twin. *)
(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_i1wA.v (mmap-port,           ; group I of       's fourth stop line, taken on
               's YES of       ). THE PROOF of A_i1wStmt.inflateInit_stmtA: inflateInit_ on the both image as ONE call
   of the model (inflateInit2_m at DEF_WBITS), the post A_i2wStmt.i2w_postA.
   NOT the conversion's jump:       's draft (                                    9bc62f1b) proves the ASan
   inflateInit_, four instructions and `j inflateInit2_`. On the both image inflateInit_ is its own body (80-byte
   frame, 175 instructions;       's laid B_i1Stmt), so this is a second whole-call proof, A_i2wA's (mmap-port) at
   windowBits 15 over the laid both walks B_i1F (bi1_enter / bi1_za0 / bi1_zaS / bi1_r2), the hooks (A_hookFW) and
   inflateReset2's whole call A_ir2W.air2A_nf_ok:
   - zalloc; NULL -> Z_MEM_ERROR (bi1_za0);
   - else the memset of the state and its first stores (bi1_zaS, A_i2Stmt.ai2_zstate), inflateReset2(strm, 15):
     15 is accepted (its refusal branch is empty), it stores wrap / wbits and runs inflateReset; Z_OK (bi1_r2);
   - the state struct on Z_OK by A_i2wA.init_rep2zA. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateCarDef InflateCarrier.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ir2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_iinitStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require B_i1Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require B_i1F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ir2W. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookFW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_initRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiInitCellA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i1wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2wKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2wKeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2wSrepA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).


(** ** tactics of the whole-call proof (A_i2wA's, local there) *)
(** before `Z.div_mod_to_equations; lia`, drop every hypothesis that is no arithmetic fact *)
Local Ltac arith_only :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch T with
             | @eq Z _ _ => fail
             | @eq nat _ _ => fail
             | @eq N _ _ => fail
             | @eq positive _ _ => fail
             | Z.le _ _ => fail
             | Z.lt _ _ => fail
             | Z.ge _ _ => fail
             | Z.gt _ _ => fail
             | le _ _ => fail
             | lt _ _ => fail
             | _ /\ _ => fail
             | _ \/ _ => fail
             | ~ _ => fail
             | _ => clear H
             end
         end.
(** close a cell goal with a fact at the same address, up to arithmetic *)
Local Ltac at_addr X := match type of X with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?a _ => match goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.
(** a cell carried across a store it misses (tr4: with a shadow range in the store) *)
Local Ltac tr4 X m' MU WM := match type of X with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_4" in
  assert (Y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells sg m' a cs)
    by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
          first [ (arith_only; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; repeat split; try exact I; lia)
                | (rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; arith_only; Z.div_mod_to_equations; lia) ]]) end.
(** a cell carried across a store with a shadow range (tr4's proof, the name _3) *)
Local Ltac tr3s X m' MU WM := match type of X with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_3" in
  assert (Y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells sg m' a cs)
    by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
          first [ (arith_only; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; repeat split; try exact I; lia)
                | (rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; arith_only; Z.div_mod_to_equations; lia) ]]) end.
(** one cell off the head of a cell run; the rest stays under the run's name, at address a *)
Local Ltac ung H F a :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.unglueA in H; destruct H as [F H]; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Z.of_nat Pos.of_succ_nat Pos.succ] in H;
  match type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?x _ => first [constr_eq x a | replace x with a in H by lia] end.
(** a zero block read as typed zero cells *)
Local Ltac zrecast H := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast; [exact H| cbn; repeat split; reflexivity| cbn; reflexivity
                                                           | cbn; reflexivity].
(** a cell run glued from its first cell *)
Local Ltac gl X := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.glueA; [at_addr X| reflexivity| cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Z.of_nat Pos.of_succ_nat Pos.succ]].
(** a store range is a client range of the grown heap: the stack, the grant, the z_stream's block, a stack shadow *)
Local Ltac crange0 b0 Hb0 PB1 PB2 p A :=
  try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
  first [ left; left; lia
        | right; left; exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (32 + 1 * 7176));
          split; [left; reflexivity| cbn; lia]
        | right; left; exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock b0);
          split; [apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hb0| cbn; lia]
        | right; right; left;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
          rewrite !Z.shiftr_div_pow2 by lia; arith_only; Z.div_mod_to_equations; lia ].
(**      (         ): crange0's branches with every lia on the arithmetic facts; crange0 itself as the fallback *)
Local Ltac crangeA b0 Hb0 PB1 PB2 p A :=
  try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
  first [ left; left; arith_only; lia
        | right; left; exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (32 + 1 * 7176));
          split; [left; reflexivity| cbn; arith_only; lia]
        | right; left; exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock b0);
          split; [apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hb0| cbn; arith_only; lia]
        | right; right; left;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
          arith_only; rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia ].
Local Ltac crange b0 Hb0 PB1 PB2 p A := first [ crangeA b0 Hb0 PB1 PB2 p A | crange0 b0 Hb0 PB1 PB2 p A ].
(** an address off every range of a store *)
Local Ltac outK := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside fst snd]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
             first [ (arith_only; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; repeat split; try exact I; lia)
                | (rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; arith_only; Z.div_mod_to_equations; lia) ].

Section I1wA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.

  Theorem inflateInit_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i1wStmt.inflateInit_stmtA AI RESV.
  Proof.
    unfold A_i1wStmt.inflateInit_stmtA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo pv HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM0 U2 U1 VER VSH ZSF
           PV8 PV0 SHZ PVR PVI PVS PVB FSTK FSTKS FIMG FIMGS FPV FPVS.
    (* sp as a number *)
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (spZ := bv_unsigned sp) in *. clearbody spZ. subst sp tp.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS, SZ0.
    unfold A_i2wStmt.ZSTRM_SIZE_A in *.
    (* the model cut at its zalloc *)
    change (fun hk : zhooks zghost => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS)
      with (fun hk : zhooks zghost => sbind (zalloc hk 1 SIZEOF_inflate_state) (fun r => A_i2ModelA.i2k DEF_WBITS r hk)).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.zliftD_splitA (amallocD RESV) afreeD req_fa G0
              (fun hk : zhooks zghost => zalloc hk 1 SIZEOF_inflate_state)
              (fun r (hk : zhooks zghost) => A_i2ModelA.i2k DEF_WBITS r hk)).
    { intros t sc cf b g E. cbn in E. destruct (aef_bit sc (sched_ext cf) t); injection E as <- <-; split; reflexivity. }
    { intros b t sc cf l a g E. cbv beta in E |- *. rewrite A_i2ModelA.i2k_runA in E |- *. injection E as <- <-. cbn.
      rewrite app_nil_r. reflexivity. }
    { intros b t sc cf l N a g _. exact (N _ _ (A_i2ModelA.i2k_runA req_fa G0 DEF_WBITS b t sc cf [])). }
    (* the machine to the zalloc hook *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    apply fresh_splitA in ZSF. destruct ZSF as (ZS0 & ZSW & ZS88).
    destruct VSH as (vk & VSK & VOK & VKR).
    assert (FIMG' : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)) by exact FIMG.
    assert (NZP : Z.of_nat (nshz pv 112) = 14)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia; clear - PV8; Z.div_mod_to_equations; lia).
    assert (FPVS' : rng RNG (shadow_of pv) 14) by (rewrite <- NZP; exact FPVS).
    unfold HIGHMEM_LO in *.
    assert (FVS : rng RNG (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) 1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMGS| |];
        unfold A_i2wStmt.A_ZLIB_VERSION_A, shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia. }
    assert (GEO : B_i1Stmt.bi1_geo spZ lo pv).
    { unfold B_i1Stmt.bi1_geo; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj PVR (conj PVS (conj _ _)))))))));
        unfold B_i1Stmt.I1_BELOW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO; lia. }
    assert (FP0 : B_i1Stmt.bi1_fp RNG spZ pv).
    { unfold B_i1Stmt.bi1_fp; refine (conj FIMG' (conj _ (conj FPV FPVS')));
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| |];
          unfold B_i1Stmt.I1_BELOW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia. }
    eapply (B_i1F.bi1_enter_ok RNG FR fc spZ lo pv _ m A_i2wStmt.A_ZLIB_VERSION_A vk 0 0 AddrAU.f_fa_zalloc_hook
              AddrAU.f_fa_zfree_hook 0);
      [ exact GEO| exact FP0| exact ST| exact MI| exact RT| exact ZSW| exact SHZ| lia| lia| lia| reflexivity| lia| lia
      | unfold A_i2wStmt.A_ZLIB_VERSION_A; lia| exact VER| exact VSK| exact VOK| exact VKR
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG'| unfold A_i2wStmt.A_ZLIB_VERSION_A; lia
                                                                  | unfold A_i2wStmt.A_ZLIB_VERSION_A; lia]
      | exact FVS
      | ].
    intros m1 a4' MU1 WM1 MI1 RT1 ST1 FRM1 ZSW1 SHZ1.
    apply evtF_done.
    (* the zalloc hook: one [zalloc hk 1 7176] of the model *)
    assert (HP1 : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m1).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m1 _ HP MU1 WM1 _).
      constructor; [| constructor; [| constructor]]; cbn [fst snd].
      - left; left; lia.
      - right; left. destruct PVB as (b0 & Hb0 & B1 & B2). exists (to_ablock b0).
        split; [apply in_or_app; left; apply in_map; exact Hb0|].
        destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in B1, B2. cbn in B1, B2 |- *. lia. }
    assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d).
    { eapply aef_cells_munchA; [exact AEF| exact MU1| exact WM1|].
      intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.implMDA_bindD_fwdA.
    { eapply (A_hookFW.zalloc_hookA_ok AI RESV G0 L RNG d s (map to_ablock (LB ++ LBL) ++ FK) m1);
        [ exact HP1| exact RV| exact HCI| exact MI1| exact ST1| exact LOA
        | unfold A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK; lia
        | lia| lia| exact U2| exact U1| exact RT1| exact AEF1| exact SCH| lia| exact CFG| lia| cbv [A_iinitStmt.II_STATE_SIZE SIZEOF_inflate_state]; lia
        | cbv [A_hookStmt.HOOK_HDR_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX SIZEOF_inflate_state A_iinitStmt.II_STATE_SIZE];
          lia
        | exact FSTK| exact FIMG']. }
    intros o d1 st1 RNG1 ms1 HPOST.
    unfold A_hookStmt.zalloc_hook_postA in HPOST. cbv beta iota in HPOST.
    destruct HPOST as (FPLE1 & t0' & t1' & t2' & a1' & a2' & a3' & a4'' & a5'' & a6'' & a7' & t3' & t4' & t5' & t6' & m2 & nb & NL
                       & EMS & ED1 & HNB & HP2 & PSO & HBLK & AEF2 & MI2 & ST2 & RT2 & HPR).
    subst ms1.
    (* the model's continuation: its run under the logging hooks *)
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0
                    (fun hk : zhooks zghost => A_i2ModelA.i2k DEF_WBITS o hk) d1 _ _ RNG1 st1 _ _
                    (A_i2ModelA.i2k_runA req_fa G0 DEF_WBITS o _ _ _ []))).
    cbn [zg_log zg_tick].
    (* the frame across the hook (ten saves at sp - 80); the facts every exit uses *)
    unfold B_i1Stmt.bi1_frame in FRM1.
    assert (FRM2 : rw_cells psegs m2 (spZ - 80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| exact FRM1|]. intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
      split; [left; lia| unfold A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    assert (FP1 : B_i1Stmt.bi1_fp RNG1 spZ pv).
    { destruct FP0 as (Q1 & Q2 & Q3 & Q4).
      exact (conj (ITreeAU2.rng_fp_le _ _ _ _ FPLE1 Q1) (conj (ITreeAU2.rng_fp_le _ _ _ _ FPLE1 Q2)
               (conj (ITreeAU2.rng_fp_le _ _ _ _ FPLE1 Q3) (ITreeAU2.rng_fp_le _ _ _ _ FPLE1 Q4)))). }
    assert (USP : bv_unsigned (wz spZ) = spZ) by (apply unsigned_lit; lia).
    assert (UZA : ret_pc (wz B_i1Stmt.A_I1_RA_ZA) = wz B_i1Stmt.A_I1_RA_ZA)
      by (apply ret_pc_even; unfold B_i1Stmt.A_I1_RA_ZA; lia).
    rewrite UZA.
    (* the client addresses the run keeps, from m to m2 *)
    assert (KEEP2 : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a ->
              ~ A_i2wStmt.i2wX pv a ->
              m2 (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m2 (Mem.wa a) <> None)).
    { intros a Ha HC NX. unfold A_i2wStmt.i2wX, LibRepA.fp_strmA in NX.
      assert (O1 : outside [(spZ - 80, spZ); (pv + 48, pv + 56)] a).
      { destruct (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as [X|X]; cbn [outside fst snd]; repeat split; try exact I; lia. }
      destruct (HPR a Ha (aclient_lowerA AI _ spZ (spZ - 80) a ltac:(lia) HC) ltac:(intros X; apply NX; right; exact X))
        as [E2 W2].
      split; [rewrite E2; exact (munch_keepA _ _ _ _ MU1 Ha O1)| intros X; apply W2, WM1, X]. }
    assert (SZ02 : stk_shz0 psegs m2 spZ (80 + 8192)).
    { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK; [lia| lia| lia| exact SZ0|].
      intros a Ra. pose proof (shadow_clientA AI (map to_ablock (LB ++ LBL) ++ FK) (spZ - 80) a ltac:(lia)) as SC.
      assert (SR : SHB <= shadow_of a < SHB + 2^44) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      destruct (HPR (shadow_of a) ltac:(unfold SHB in SR; lia) SC ltac:(unfold A_hookStmt.hook_XA, PAEF_BLOCK; unfold SHB in SR; lia))
        as [E2 _].
      rewrite E2. apply (munch_keepA _ _ _ _ MU1); [unfold SHB in SR; lia|].
      pose proof PVR as PVR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR'. cbn [outside fst snd]. unfold SHB in SR.
      repeat split; try exact I; lia. }
    (* the fresh z_stream's three pieces at m2 *)
    assert (ZS0_2 : rw_cells psegs m2 pv [CB 48 (repeat (Z_to_bv 8 0) 48)]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| eapply rw_cells_transport; [exact ZS0| exact MU1| exact WM1|]|].
      + cbn [disjoint_from fst snd cells_size csize]. repeat split; try exact I; lia.
      + intros x Hx. cbn [cells_size csize] in Hx. destruct PVB as (b0 & Hb0 & B1 & B2).
        split; [right; right; left; exists (to_ablock b0); split; [apply in_or_app; left; apply in_map; exact Hb0|]|].
        * destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in B1, B2. cbn in B1, B2 |- *. lia.
        * unfold A_hookStmt.hook_XA, PAEF_BLOCK. lia. }
    assert (ZSW_2 : rw_cells psegs m2 (pv + 48) (A_iinitStmt.aii_strm 0 0 AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook 0)).
    { eapply (hpres_rw_cellsA AI); [exact HPR| exact ZSW1|].
      intros x Hx. cbn [cells_size csize A_iinitStmt.aii_strm Nat.add] in Hx. destruct PVB as (b0 & Hb0 & B1 & B2).
      split; [right; right; left; exists (to_ablock b0); split; [apply in_or_app; left; apply in_map; exact Hb0|]|].
      * destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in B1, B2. cbn in B1, B2 |- *. lia.
      * unfold A_hookStmt.hook_XA, PAEF_BLOCK. lia. }
    assert (ZS88_2 : rw_cells psegs m2 (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| eapply rw_cells_transport; [exact ZS88| exact MU1| exact WM1|]|].
      + cbn [disjoint_from fst snd cells_size csize]. repeat split; try exact I; lia.
      + intros x Hx. cbn [cells_size csize] in Hx. destruct PVB as (b0 & Hb0 & B1 & B2).
        split; [right; right; left; exists (to_ablock b0); split; [apply in_or_app; left; apply in_map; exact Hb0|]|].
        * destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in B1, B2. cbn in B1, B2 |- *. lia.
        * unfold A_hookStmt.hook_XA, PAEF_BLOCK. lia. }
    destruct o as [[b gr]|].
    2: {
      (* ===== the zalloc hook DENIED the state: Z_MEM_ERROR ===== *)
      destruct HNB as [-> ->]. cbn [A_i2ModelA.i2k_log A_i2ModelA.i2k_res app rev].
      apply (implMDA_nolog_retA RESV). cbv beta iota.
      eapply (B_i1F.bi1_za0_ok RNG1 FR fc spZ lo pv _ m2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8);
        [exact GEO| exact FP1| exact ST2| exact MI2| exact FRM2| ].
      intros STF.
      unfold A_i2wStmt.i2w_postA. cbv beta iota zeta. rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE1)|].
      do 14 eexists. exists FR, fc, m2, [], [].
      split; [reflexivity|]. split; [exact FRM0|].
      split; [subst d1; reflexivity|].
      split; [subst d1; cbn [d_alloc_n sd_alloc_n]; rewrite m32_smallA by lia; lia|].
      split; [intros b0 []|]. split; [constructor|]. split; [exact I|].
      split; [exact HP2|]. split; [exact PSO|]. split; [exact AEF2|].
      split; [exact MI2|]. split; [exact RT2|]. split; [exact STF|].
      split; [unfold A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; exact SZ02|].
      split; [exact KEEP2|].
      split; [cbv [zr_rc zret0 Z_MEM_ERROR]; lia|].
      split; [cbv [zr_rc zret0 Z_MEM_ERROR Z_OK]; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [| reflexivity].
      apply fresh_splitA. exact (conj ZS0_2 (conj ZSW_2 ZS88_2)). }
    (* ===== the zalloc hook GRANTED the state S = A + 32 ===== *)
    destruct HNB as (EB & p & A & -> & ->).
    destruct (HBLK _ (or_introl eq_refl)) as (HDR & (body & BODY) & FRB & FRBS).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr] in HDR, BODY, FRB, FRBS.
    unfold req_fa in *. cbv [SIZEOF_inflate_state A_iinitStmt.II_STATE_SIZE] in *.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A (32 + 1 * 7176) HP2 (or_introl eq_refl))
      as (NB & (ABK & N0 & ATP & A16) & R1 & R2 & ASH & WRA & CHK & RRG).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    (* the z_stream's block and the grant's are apart *)
    destruct PVB as (b0 & Hb0 & PB1 & PB2).
    assert (APV : pv + 112 <= A \/ A + 7208 <= pv).
    { assert (I1 : In (to_ablock b0) ([OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                                       ++ map to_ablock (LB ++ LBL) ++ FK))
        by (apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hb0).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
      assert (NE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A
                     (32 + 1 * 7176) <> to_ablock b0).
      { assert (ND' : List.NoDup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)
                             :: map to_ablock (LB ++ LBL) ++ FK)) by exact ND.
        apply List.NoDup_cons_iff in ND'. destruct ND' as [NI _]. intros E. apply NI. rewrite E.
        exact (in_or_app _ _ _ (or_introl (in_map _ _ _ Hb0))). }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2 (or_introl eq_refl) I1 NE)
        as DJ.
      destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in PB1, PB2. cbn in DJ, PB1, PB2. lia. }
    (* the state S = A + 32, the grant's 7176 bytes *)
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr]. unfold A_hookStmt.HOOK_HDR_A in *.
    change (Z.to_nat (1 * 7176)) with 7176%nat in BODY.
    assert (LBODY : length body = 7176%nat) by (destruct BODY as [[[W _] _] _]; exact W).
    remember (A + 32) as S eqn:ES.
    pose proof PVR as PVR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR'.
    assert (SHS : shz0 psegs m2 S 7176).
    { eapply (shz0_of_ablockA m2 A (32 + 1 * 7176) S 7176 ASH); lia. }
    (* the z_stream's shadow across the hook: its block's shadow is pinned *)
    assert (SHZ2 : shz0 psegs m2 pv 112).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK; [lia| exact PV8| lia| exact SHZ1|].
      intros a Ha. destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in PB1, PB2. cbn [fst snd] in PB1, PB2.
      exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p0 A0 n0 a HP1
                      (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0)))
                      HP2 (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0)))) ltac:(lia))). }
    (* the state's shadow window for the memset (the whole state), from the grant's block *)
    assert (BWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m2 S 7176
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG1 S 7176).
    { destruct RRG as (RLO & RHI & RL0 & RH0 & RLA & RHA & RRNG & RWR).
      apply (blk_winA RNG1 m2 S 7176 RLO RHI RL0 RH0); [lia| lia| lia| lia| lia| | exact RRNG| exact RWR].
      unfold amem_rng, HIGHMEM_LO, SHB. lia. }
    destruct BWS as [AWS WSS].
    assert (STA : B_i1Stmt.bi1_state RNG1 spZ pv S).
    { unfold B_i1Stmt.bi1_state, B_i1Stmt.I1_BELOW, amem_rng, HIGHMEM_LO, SHB. cbv [A_iinitStmt.II_STATE_SIZE SIZEOF_inflate_state].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ WSS))))))));
        try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia).
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FRB| lia| lia].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FRBS| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia. }
    (* the zero shadow below the frame that bi1_zaS takes *)
    assert (SZH2 : stk_shz0 psegs m2 (spZ - 80) B_i1Stmt.I1_BELOW).
    { unfold stk_shz0, B_i1Stmt.I1_BELOW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (spZ - (80 + 8192)) (80 + 8192));
        [lia| lia| lia| lia| lia| exact SZ02]. }
    (* the z_stream's block after the hook: its shadow window, writability *)
    assert (BLK0 : exists RLO RHI, RLO mod 4096 = 0 /\ RHI mod 4096 = 0 /\ RLO + 64 <= snd (fst b0)
                     /\ snd (fst b0) + snd b0 + 64 <= RHI
                     /\ rng RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad RLO)
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (RHI - RLO))
                     /\ wr_at psegs m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad RLO)
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (RHI - RLO))).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ (fst (fst b0)) (snd (fst b0)) (snd b0)
                    HP2 (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0))))) as (_ & _ & _ & _ & _ & _ & _ & X).
      exact X. }
    assert (WRA0 : wr_at psegs m2 (snd (fst b0)) (snd b0)).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ (fst (fst b0)) (snd (fst b0)) (snd b0)
                    HP2 (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0))))) as (_ & _ & _ & _ & _ & X & _).
      exact X. }
    unfold ab3_addr, ab3_size in PB1, PB2.
    (* the grant is no client address of the caller's heap *)
    assert (NEWX : forall a, A <= a < A + 7208 ->
              ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a).
    { intros a Ha HC. destruct HC as [X|[X|[X|X]]].
      - lia.
      - destruct X as (iv & Hiv & R). pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
      - destruct X as (bb & Hbb & R).
        assert (NE2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p)
                        A (32 + 1 * 7176) <> bb).
        { intros E. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
          assert (ND' : List.NoDup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)
                                   :: map to_ablock (LB ++ LBL) ++ FK)) by exact ND.
          apply List.NoDup_cons_iff in ND'. destruct ND' as [NI _]. apply NI. rewrite E. exact Hbb. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                      (or_introl eq_refl) (or_intror Hbb) NE2) as DJ.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ. lia.
      - destruct X as (a' & Ha' & ->).
        assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [Ha'|[(iv & Hiv & R)|(cls & A1 & n1 & Hin & R)]]; [lia| |].
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as B'.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (B0 & _ & B).
            cbn in B0, B. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Ha.
        rewrite Z.shiftr_div_pow2 in Ha by lia. Z.div_mod_to_equations. lia. }
    (* ===== the memset of the state and its first stores (bi1_zaS): at inflateReset2's entry, windowBits 15 ===== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (B_i1F.bi1_zaS_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
              RNG1 FR fc spZ lo pv S _ m2 0 AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook 0 body
              ra s0 s1 s2 s3 s4 s5 s6 s7 s8);
      [ exact GEO| exact FP1| exact STA| exact ST2| exact MI2| exact RT2| exact SZH2| exact FRM2| exact ZSW_2
      | exact SHZ2| lia| lia| reflexivity| lia| exact BODY| exact LBODY| exact SHS| exact AWS| ].
    intros m3 t0x t1x t2x a3x a4x a5x a6x a7x t3x t4x t5x t6x MU3 WM3 MI3 RT3 ST3 SZH3 FRM3 ZSW3 SHZ3 SC SHS3.
    cbv [A_iinitStmt.II_STATE_SIZE] in MU3, SHS3.
    (* the heap at m3: the memset and the stores wrote client ranges only *)
    assert (HP3 : AHEAPa L RNG1 (psa_m st1)
                    ([OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                     ++ map to_ablock (LB ++ LBL) ++ FK) m3).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 _ HP2 MU3 WM3 _).
      do 4 try (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]). do 4 try (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]). do 4 try (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]). repeat (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]). apply Forall_nil. }
    (* the z_stream's cells at m3 (the memset and the stores do not touch them) *)
    destruct (z48_cellsA m2 pv ZS0_2) as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40).
    destruct (z24_cellsA m2 (pv + 88) ZS88_2) as (Z88 & Z96 & Z104).
    tr3s Z0 m3 MU3 WM3. tr3s Z8 m3 MU3 WM3. tr3s Z16 m3 MU3 WM3. tr3s Z24 m3 MU3 WM3. tr3s Z32 m3 MU3 WM3.
    tr3s Z40 m3 MU3 WM3. tr3s Z88 m3 MU3 WM3. tr3s Z96 m3 MU3 WM3. tr3s Z104 m3 MU3 WM3.
    destruct (aii_cellsA m3 (pv + 48) 0 S AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook 0 ZSW3)
      as (W48 & W56 & W64 & W72 & W80).
    (* the state as bi1_zaS left it (ai2_zstate), cell by cell: the fields inflateReset2 and inflateReset read *)
    pose proof SC as SCf.
    unfold A_i2Stmt.ai2_zstate, A_i2Stmt.ai2_z in SC.
    ung SC F0 (S + 8). ung SC F8 (S + 12). ung SC F12 (S + 16). ung SC F16 (S + 20). ung SC F20 (S + 24).
    ung SC F24 (S + 64). ung SC F64 (S + 68). ung SC F68 (S + 72). ung SC F72 (S + 168). ung SC F168 (S + 808).
    ung SC F808 (S + 1384). ung SC F1384 (S + 4272). ung SC F4272 (S + 7160).
    assert (F12c : rw_cells psegs m3 (S + 12) [C4 (Z_to_bv 64 0)]) by zrecast F12.
    assert (F16c : rw_cells psegs m3 (S + 16) [C4 (Z_to_bv 64 0)]) by zrecast F16.
    assert (F20c : rw_cells psegs m3 (S + 20) [C4 (Z_to_bv 64 0)]) by zrecast F20.
    assert (F64c : rw_cells psegs m3 (S + 64) [C4 (Z_to_bv 64 0)]) by zrecast F64.
    assert (F68c : rw_cells psegs m3 (S + 68) [C4 (Z_to_bv 64 0)]) by zrecast F68.
    assert (F24c : rw_cells psegs m3 (S + 24)
                     [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 12 (repeat (Z_to_bv 8 0) 12);
                      C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]) by zrecast F24.
    assert (F72c : rw_cells psegs m3 (S + 72)
                     [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4);
                      C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 12 (repeat (Z_to_bv 8 0) 12);
                      C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24); C8 (Z_to_bv 64 0)])
      by zrecast F72.
    assert (F7160c : rw_cells psegs m3 (S + 7160)
                       [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 8 (repeat (Z_to_bv 8 0) 8)]) by zrecast SC.
    ung F24c H24 (S + 28). ung F24c H28 (S + 32). ung F24c H32 (S + 36). ung F24c H36 (S + 48).
    ung F72c G72 (S + 76). ung F72c G76 (S + 80). ung F72c G80 (S + 84). ung F72c G84 (S + 88). ung F72c G88 (S + 96).
    ung F72c G96 (S + 104). ung F72c G104 (S + 108). ung F72c G108 (S + 120). ung F72c G120 (S + 128).
    ung F72c G128 (S + 136). ung F72c G136 (S + 160).
    ung F7160c H7160 (S + 7164). ung F7160c H7164 (S + 7168).
    (* inflateReset's memset window on the z_stream's total_out / msg, from the z_stream's block *)
    assert (BWP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m3 (pv + 40) 16
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG1 (pv + 40) 16).
    { destruct BLK0 as (RLO & RHI & RL0 & RH0 & RLA & RHA & RRNG & RWR).
      apply (blk_winA RNG1 m3 (pv + 40) 16 RLO RHI RL0 RH0); [lia| lia| lia| lia| lia| | exact RRNG| ].
      - unfold amem_rng, HIGHMEM_LO, SHB. lia.
      - eapply wr_at_transport; [exact RWR| exact WM3]. }
    (* the stack's zero shadow at m3: the memset's window from bi1_zaS's post *)
    assert (SZ3' : stk_shz0 psegs m3 spZ (80 + 8192)).
    { eapply (stk_shz0_patchA _ m2 m3 spZ (80 + 8192) 80
                (144 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK) SZ02 MU3 SZH3);
        try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; arith_only; Z.div_mod_to_equations; lia).
      intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in Hx. outK. }
    assert (UR2 : ret_pc (wz B_i1Stmt.A_I1_RA_R2) = wz B_i1Stmt.A_I1_RA_R2)
      by (apply ret_pc_even; unfold B_i1Stmt.A_I1_RA_R2; lia).
    (* ===== inflateReset2(strm, 15): accepted; its Z_OK return is the continuation's ===== *)
    eapply evtF_cut; cycle 1.
    { intros ms' HX. exact HX. }
    eapply (A_ir2W.air2A_nf_ok MSETF RNG1 FR fc (spZ - 80) lo pv S DEF_WBITS _ m3
              0 0 0 AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook 0 0 0
              16180 0 0 0 0 0 0 0 0 0 0 0 0 0 0
              0 0 0 0 0 0 0).
    - unfold A_irStmt.airA_geo, amem_rng, HIGHMEM_LO, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
      repeat split; lia.
    - unfold A_irStmt.airA_fp. pose proof FP1 as (FA1 & FA2 & FA3 & FA4).
      pose proof STA as (_ & _ & _ & _ & _ & _ & FA5 & FA6 & _).
      refine (conj FA1 (conj _ (conj FA3 (conj FA4 (conj FA5 FA6))))).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FA2| |];
        unfold B_i1Stmt.I1_BELOW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia.
    - exact ST3.
    - exact MI3.
    - exact RT3.
    - unfold A_ir2Stmt.air2A_cells. split.
      { unfold stk_shz0, B_i1Stmt.I1_BELOW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in SZH3 |- *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m3 (spZ - 80 - (144 + 4096)) (144 + 4096));
          [lia| lia| lia| lia| lia| exact SZH3]. }
      unfold A_irStmt.airA_cells.
      split; [exact Z16_3|].
      split; [gl Z40_3; gl W48; gl W56; gl W64; gl W72; gl W80; at_addr Z88_3|].
      split; [at_addr Z96_3|].
      split; [exact SHZ3|].
      split; [exact (proj1 BWP)|].
      split.
      { unfold A_irkStmt.airk_state0.
        split; [gl F0; gl F8; gl F12c; at_addr F16c|].
        split; [gl H24; gl H28; at_addr H32|].
        split; [at_addr F24c|].
        split; [gl G96; at_addr G104|].
        split; [gl G120; at_addr G128|].
        split; [at_addr F72c| gl H7160; at_addr H7164]. }
      split; [at_addr F20c|].
      split; [gl F64c; gl F68c; gl G72; gl G76; at_addr G80|].
      split; [at_addr G88| exact SHS3].
    - exact (proj2 BWP).
    - lia.
    - lia.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - change DEF_WBITS with 15. lia.
    - lia.
    - intros N. exfalso. apply N. reflexivity.
    - lia.
    - left. reflexivity.
    - (* windowBits 15 is accepted: no refusal *)
      intros NOK. exfalso. apply NOK. apply A_i2ModelA.ir2_okb_iff. reflexivity.
    - (* ===== Z_OK: inflateReset2 stored wrap / wbits and ran inflateReset ===== *)
      intros OK m4 t0y t1y t2y b1 b2 b3 b4 b5 b6 b7 t3y t4y t5y t6y MU4 WM4 MI4 RT4 ST4 SZ4
             (TI4 & TO4 & AD4 & SP4 & AS4 & RQ4 & W644 & W884 & SS4).
      assert (OKB : A_i2ModelA.ir2_okb DEF_WBITS = true) by (apply A_i2ModelA.ir2_okb_iff; exact OK).
      pose proof (ir2_ok_rangesA DEF_WBITS OK) as (WRR & WR).
      (* the stack's zero shadow at m4: inflateReset's window from its post *)
      assert (STK4 : stk_shz0 psegs m4 spZ (80 + 8192)).
      { replace (spZ - 80 - 144) with (spZ - 224) in SZ4 by lia.
        eapply (stk_shz0_patchA _ m3 m4 spZ (80 + 8192) 224
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK SZ3' MU4 SZ4);
          try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; arith_only; Z.div_mod_to_equations; lia).
        intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in Hx. outK. }
      (* the frame across inflateReset2 (its write set has the memset window's shadow) *)
      unfold B_i1Stmt.bi1_frame in FRM3. tr4 FRM3 m4 MU4 WM4.
      rewrite UR2.
      eapply (B_i1F.bi1_r2_ok RNG1 FR fc spZ lo pv _ m4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8);
        [exact GEO| exact FP1| exact ST4| exact MI4| exact FRM3_4|].
      intros STF. cbv beta.
      cbn [A_i2ModelA.i2k_log A_i2ModelA.i2k_res]. rewrite OKB. cbn [app rev].
      apply (implMDA_nolog_retA RESV). cbv beta iota.
      apply evtF_done.
      (* ---- the post ---- *)
      unfold A_i2wStmt.i2w_postA. cbv beta iota zeta. rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE1)|].
      do 14 eexists. exists FR, fc, m4, [(b, (p, 32 + 1 * 7176))], [(p, A, 32 + 1 * 7176)].
      split; [reflexivity|].
      split; [exact FRM0|].
      split; [subst d1; reflexivity|].
      split; [subst d1; cbn [d_alloc_n sd_alloc_n]; rewrite m32_smallA by lia; lia|].
      split.
      { intros b' Hb'. cbn [map fst In] in Hb'. destruct Hb' as [<-|[]]. rewrite EB. subst d1. cbn [d_alloc_n sd_alloc_n].
        rewrite m32_smallA by lia. rewrite Z2N.id by lia. lia. }
      split; [cbn [map fst]; constructor; [intros []| constructor]|].
      split; [cbn; repeat split|].
      split.
      { (* the heap: the grant joins the caller's blocks; the two walks wrote client ranges only *)
        assert (HP4 : AHEAPa L RNG1 (psa_m st1)
                        ([OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                         ++ map to_ablock (LB ++ LBL) ++ FK) m4).
        { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m3 m4 _ HP3 MU4 WM4 _).
          do 4 try (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]). do 4 try (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]). do 4 try (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]). repeat (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]). apply Forall_nil. }
        refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HP4).
        rewrite !map_app. cbn [map app]. rewrite <- !app_assoc. cbn [app]. apply Permutation_middle. }
      split; [exact PSO|].
      split.
      { eapply aef_cells_munchA; [eapply aef_cells_munchA; [exact AEF2| exact MU3| exact WM3|]| exact MU4| exact WM4|].
        - intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK. first [ (arith_only; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; repeat split; try exact I; lia)
                | (rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; arith_only; Z.div_mod_to_equations; lia) ].
        - intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK. first [ (arith_only; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; repeat split; try exact I; lia)
                | (rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; arith_only; Z.div_mod_to_equations; lia) ]. }
      split; [exact MI4|]. split; [exact RT4|]. split; [exact STF|].
      split; [unfold A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; exact STK4|].
      split.
      { (* the caller's client addresses off the z_stream: kept; a shadow byte of the stack window is zero at both
           ends (two callees wrote stack shadow) *)
        intros a Ha HC NX. destruct (KEEP2 a Ha HC NX) as [E2 W2].
        split; [| intros X; apply WM4, WM3, W2, X].
        pose proof (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as SPL.
        assert (NA : ~ (A <= a < A + 7208)) by (intros R; exact (NEWX a R HC)).
        assert (NP : ~ (pv <= a < pv + 112)) by (intros X; apply NX; left; exact X).
        assert (SZ0' : shz0 psegs m (spZ - 8272) 8272) by exact SZ0.
        assert (STK4' : shz0 psegs m4 (spZ - 8272) 8272) by exact STK4.
        destruct (Z_le_gt_dec (shadow_of (spZ - 8272)) a) as [L1|L1];
          [destruct (Z_lt_ge_dec a (shadow_of spZ)) as [L2|L2]|].
        - assert (AI0 : AddrAU.img_hi <= a < 2^64)
            by first [ (arith_only; unfold shadow_of, SHB in L1; rewrite Z.shiftr_div_pow2 in L1 by lia; Z.div_mod_to_equations; lia)
                     | (unfold shadow_of, SHB in L1; rewrite Z.shiftr_div_pow2 in L1 by lia; Z.div_mod_to_equations; lia) ].
          rewrite (shz0_byteA m4 _ _ a STK4'), (shz0_byteA m _ _ a SZ0'); [reflexivity| | exact AI0| | exact AI0];
            rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia;
            unfold shadow_of, SHB in L1, L2 |- *;
            repeat rewrite Z.shiftr_div_pow2 in L1 by lia; repeat rewrite Z.shiftr_div_pow2 in L2 by lia;
            repeat rewrite Z.shiftr_div_pow2 by lia; arith_only; Z.div_mod_to_equations; lia.
        - unfold shadow_of, SHB in L1, L2. rewrite Z.shiftr_div_pow2 in L1 by lia. rewrite Z.shiftr_div_pow2 in L2 by lia.
          transitivity (m3 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU4 Ha)|].
          (*      (edition 5): the outside conjuncts off MU4's 14 ranges on the cut context, 5 / 5 / 4 per sentence *)
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside fst snd].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
          first [ clear - Ha NA NP SPL L1 L2 ES LOA LOH LOS SPT AL AH TOP47 ATP ABK A16 SP16 PV0 PV8 PVI PVS APV PVR' PB1 PB2
                | clear - Ha NA NP SPL L1 ES LOA LOH LOS SPT AL AH TOP47 ATP ABK A16 SP16 PV0 PV8 PVI PVS APV PVR' PB1 PB2 ].
          rewrite ?Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. repeat split; try exact I.
          1-5: lia. 1-5: lia. 1-4: lia.
          transitivity (m2 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU3 Ha); outK| exact E2].
        - unfold shadow_of, SHB in L1. rewrite Z.shiftr_div_pow2 in L1 by lia.
          transitivity (m3 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU4 Ha)|].
          (*      (edition 5): the outside conjuncts off MU4's 14 ranges on the cut context, 5 / 5 / 4 per sentence *)
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside fst snd].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
          first [ clear - Ha NA NP SPL L1 L2 ES LOA LOH LOS SPT AL AH TOP47 ATP ABK A16 SP16 PV0 PV8 PVI PVS APV PVR' PB1 PB2
                | clear - Ha NA NP SPL L1 ES LOA LOH LOS SPT AL AH TOP47 ATP ABK A16 SP16 PV0 PV8 PVI PVS APV PVR' PB1 PB2 ].
          rewrite ?Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. repeat split; try exact I.
          1-5: lia. 1-5: lia. 1-4: lia.
          transitivity (m2 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU3 Ha); outK| exact E2]. }
      split; [cbv [zr_rc zret0 Z_OK]; lia|].
      cbn [zr_rc zr_strm zret0].
      split; [reflexivity|].
      split.
      { cbn [map fst]. unfold LibRepA.inf_blksA. rewrite A_i2ModelA.init_st2A_self, A_i2ModelA.init_st2A_wblk.
        cbn [LibRepA.oblkA app]. apply Permutation_refl. }
      split.
      { (* the stream's representation: the state struct by A_i2wA.init_rep2zA, the z_stream field by field *)
        assert (AG : forall x, S + 36 <= x < S + 48 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
                               \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m4 (Mem.wa x) = m3 (Mem.wa x)).
        { intros x Hx. assert (X0 : 0 <= x < 2^64) by lia. apply (munch_keepA _ _ _ _ MU4 X0); outK. }
        destruct (A_i2wA.init_rep2zA m3 m4 S pv b gr (A_ir2Stmt.ir2_wrap DEF_WBITS) (A_ir2Stmt.ir2_bits DEF_WBITS)
                    ltac:(lia) ltac:(lia) SCf AG ltac:(lia) ltac:(lia) ltac:(lia) AS4 RQ4 W644 W884)
          as (IS1 & IS2 & IS3 & IS4 & IS5).
        unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
        exists (A_i2ModelA.init_st2A gr b (A_ir2Stmt.ir2_wrap DEF_WBITS) (A_ir2Stmt.ir2_bits DEF_WBITS)).
        split; [apply A_i2ModelA.seqr_init2A; lia|].
        exists S, 0, 0. unfold ZiRepA.srep_infA_at_hz.
        split.
        { (* the z_stream: total_out / msg (16 zero bytes), state, the hooks, opaque, data_type from inflateReset's
             post; the words it does not write from m3 *)
          ung TO4 T40 (pv + 56). ung TO4 T56 (pv + 64). ung TO4 T64 (pv + 72). ung TO4 T72 (pv + 80).
          ung TO4 T80 (pv + 88).
          destruct (z16_cellsA m4 (pv + 40) T40) as [T40' T48].
          tr4 Z0_3 m4 MU4 WM4. tr4 Z8_3 m4 MU4 WM4. tr4 Z24_3 m4 MU4 WM4. tr4 Z32_3 m4 MU4 WM4. tr4 Z104_3 m4 MU4 WM4.
          assert (LA : 0 <= Z.land (A_ir2Stmt.ir2_wrap DEF_WBITS) 1 <= 1)
            by (pose proof (Z.land_ones (A_ir2Stmt.ir2_wrap DEF_WBITS) 1 ltac:(lia)) as E; change (Z.ones 1) with 1 in E;
                rewrite E; pose proof (Z.mod_pos_bound (A_ir2Stmt.ir2_wrap DEF_WBITS) (2^1) ltac:(lia)); lia).
          unfold ZRepA.zsrepA. cbn [ZRepA.hka_za ZRepA.hka_zf ZRepA.HKA_FA zs_total_in zs_total_out zs_data_type zs_adler zs_msg].
          unfold A_hookStmt.A_FA_ZALLOC, A_hookStmt.A_FA_ZFREE.
          split; [at_addr T56|]. split; [at_addr T64|]. split; [at_addr T72|]. split; [at_addr T80|].
          split; [at_addr TI4|]. split; [at_addr T40'|]. split; [at_addr TO4|]. split; [at_addr AD4|].
          split; [exists 0; split; [unfold ZiRepA.zmsg_infA; left; split; reflexivity| at_addr T48]|].
          split; [exists (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0);
                  split; [at_addr Z0_3_4| split; [at_addr Z8_3_4| split; [at_addr Z24_3_4| split; [at_addr Z32_3_4| at_addr Z104_3_4]]]]|].
          destruct (A_ir2Stmt.ir2_wrap DEF_WBITS =? 0); repeat split; lia. }
        split; [rewrite A_i2ModelA.init_st2A_head; exact eq_refl|].
        split; [exact IS1|]. split; [exact IS2|]. split; [exact IS3|]. split; [exact IS4|].
        split; [intros H0; exfalso; apply H0; reflexivity|].
        split; [exact IS5|].
        split.
        { unfold ZiRepA.isk_blocksA. rewrite A_i2ModelA.init_st2A_self, A_i2ModelA.init_st2A_wblk. split; [| reflexivity].
          unfold ZRepA.grant_atA. exists (p, A, 32 + 1 * 7176).
          split; [cbn [LibRepA.bmapA app]; rewrite N.eqb_refl; reflexivity|].
          cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA]. cbv [A_hookStmt.HOOK_HDR_A ZiRepA.IS_SIZE_A ISLayout.isl_SIZE]. lia. }
        split.
        { unfold ZiRepA.isk_wrA. cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE].
          split; [| split; [intros H0; exfalso; apply H0; reflexivity|]].
          - eapply wr_at_transport; [eapply wr_at_transport; [| exact WM3]| exact WM4].
            change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with psegs in WRA. destruct WRA as (W0 & W1 & W).
            split; [lia|]. split; [lia|]. intros i Hi. replace (S + i) with (A + (32 + i)) by lia. apply W. lia.
          - eapply wr_at_transport; [eapply wr_at_transport; [| exact WM3]| exact WM4].
            destruct WRA0 as (W0 & W1 & W).
            split; [lia|]. split; [lia|]. intros i Hi. replace (pv + i) with (snd (fst b0) + (pv - snd (fst b0) + i)) by lia.
            apply W. lia. }
        split; [unfold ZiRepA.isk_apartA; cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE];
                split; [lia| intros H0; exfalso; apply H0; reflexivity]|].
        split.
        { unfold ZiRepA.isk_invA. rewrite A_i2ModelA.init_st2A_wblk, A_i2ModelA.init_st2A_wsize.
          cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE].
          split; [lia|]. split; [lia|]. split; [lia|]. split; [unfold amem_rng, HIGHMEM_LO, SHB; lia|].
          split; [lia|]. split; [exact PVR|]. split; [split; intros _; reflexivity|].
          split; [intros H0; exfalso; apply H0; reflexivity|]. split; [left; reflexivity|].
          split; intros H0; exfalso; apply H0; reflexivity. }
        unfold ZiRepA.isk_shA. split; [exact SP4| split; [exact SS4| intros H0; exfalso; apply H0; reflexivity]]. }
      split; [apply A_i2ModelA.init_st2A_head| apply car_init2A; exact OKB].
  Qed.
End I1wA.
