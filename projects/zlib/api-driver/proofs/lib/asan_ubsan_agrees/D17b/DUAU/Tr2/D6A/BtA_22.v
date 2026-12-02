(*                                 (                      ;            row D6A/BtA_2[0-2], writer           ; briefs            
                                 and                 ): an EDITION of             's           port
   zc4/tree D6A/BtA_22.v md5                                  (the Both route and the     notes are below, unchanged).
   My changes, nothing else:
   - comments only: five absolute addresses removed: they were ANOTHER build's listing addresses (          's both-patched.dis), so the 11-15 names the redact note below first gave them were wrong; each point stays as f + offset (BT-METHOD 4);
   - Proof using pins (           ) on dregs_disp and dregs_pk (none) and pk_phaseA (HH ra mem): the sets rocq recorded
     for the port (its .aux context_used), so every statement is SAME (Check @ + Print compare,                 ).
   r17 decscan: no hit. Hand grep of the two 11-15 image bounds: none in code or comments. Replay patterns: none.
   Speed: the port builds in 2.56 s user, slowest sentence 0.41 s (my round a1): no speed edit; no ASan twin carried. *)
(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/BtA_22.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/D6A/BtA_22.v md5                                  (five-pattern guard OK):                                      +
                  , then                +                 (                  ). Dis compare (                  ): build_tree
   (8372 / 8372 bytes) and pqdownheap (1260 / 1260) are EQUAL (symbolic) on the AU r2 pin and the 11-15 Both 17b asan-ubsan
   build; __asan_stack_malloc_1 EQUAL (         's compare). port_r4: defl/both/port-bt*.tsv; retarget_r5 over the      AddrAU.
   Hand edits after the port: none. Symbol plus offset only. *)
(*                                 (           , symbol plus offset only, comments too;             's                          +           , run by            as its copy                                ): 5 absolute address(es) in the comments renamed as the 11-15 Both build's symbol + offset (ELF symbol table, sized symbols only); code unchanged. *)
(*                                    (                   rule;                      ): the 11-15 decimal values retarget_r5 leaves, by AddrAU names in the placed ASan twin's spellings: 1 x the 11-15 image range; 1 x the 11-15 shadow of _dist_code. The u16 bounds `< 65536` stay. *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                          2 border Require(s) re-pointed at the twin's D17b/ texts, 10 line(s) changed; nothing else differs *)
(* BOTH twin (                 , queue rank 20, seat G's offer note-g-bt-offer; template: the ASan text below,
               D6A/BtA_22.v         ): build_tree on the both image, part 22: the pkzip phase as one lemma, composed
   over seat G's LAID both pieces Both/D6A/BtA_2 (7ca5ebfe: c_dispA, c_setupA, c_i1A, c_i1nA, c_i2aA, c_i2A, PKREGS,
   LOC2, the five CLOB lists) and Both/D6A/BtA_3 (5c9c70b9: DREGS), with BtA_1's CI / LOC / L1REGS / P2REGS
   (101ddd24). It runs no instruction of its own; its two stops are the pieces' and are re-read by me on
                                             e786d02d (build_tree = f, that listing's own build_tree start; not the 11-15 Both build): the dispatch's start f + 0x3e0:
   `ld a0,336(s1)` (l.131689) and the d phase's entry f + 0x614: `ld a0,248(s1)` (l.131830; the
   path with heap_len >= 2 leaves the dispatch by its `blt a2,a1,..` (that listing's addresses) and passes `mv s7,a4` at f + 0x610).
   What the both pieces change against the ASan ones, and so this text:
   - the dispatch (c_dispA) WRITES two frame cells (BtA_2.LOC2: the tree's address and &opt_len) and reads the
     state through frame cells, so the memory after it, mb, is the phase's new base: CI mb m' at the end (the ASan
     lemma keeps CI m1 m'), and the facts a later text needs on the base are handed on for mb: the state's zero
     shadow, LOC, LOC2 and the static tree's zero shadow (carried from m1 across the two changes);
   - max_code is in x23 at the d phase's entry on both paths, and DREGS has no frame-base argument;
   - P2REGS has no frame-base argument, L1REGS and CI take sa.
   The other comments are the ASan text's. *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 22: the pkzip phase as one lemma (+0x318 ..
   +0x334): while heap_len < 2 a forced node (BtA_2's blocks) against the model's build_tree_loop2 (U's BuildTree6u_2
   L2); U's BuildTree6u_2c.c_phase. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_2.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (PBL : Z) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word) (sp sa : Z).
Variable (t : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_id).
Variable (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p).
Local Abbreviation T := (S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t).
Local Abbreviation E := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.sd_elems t).
Local Abbreviation U := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.BuildTreeModel.bt_upd ds t).

Hypothesis HH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Local Abbreviation GB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.GB S sa).
Local Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation LOC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.LOC S sa t).
Local Abbreviation L1REGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.L1REGS S sa t).
Local Abbreviation P2REGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.P2REGS S t).
Local Abbreviation LOC2 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_2.LOC2 S sa t).
Local Abbreviation PKREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_2.PKREGS S sa t).
Local Abbreviation DREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_3.DREGS S sa t).

(* the registers the phase may change: the dispatch's, the set-up's and the iteration's three blocks' (BtA_2's
   CLOBDISP, CLOBS, CLOBI1, CLOBI2a, CLOBI2) *)
Definition CLOBPK : list reg := [5; 6; 7; 10; 11; 12; 14; 15; 16; 17; 18; 19; 21; 22; 23; 28; 29; 30; 31]%bv.

Local Ltac fw Hfr := let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [|exact Hr]; reflexivity.

(* the d phase's registers when heap_len >= 2 at once: the dispatch left heap_len in x11 and max_code in x23 *)
Lemma dregs_disp : forall R regs hl mc mc0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hl -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc -> L1REGS regs E mc0 ->
  P2REGS regs ->
  (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_2.CLOBDISP = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r) -> DREGS R hl mc.
Proof using.
  intros R regs hl mc mc0 P11 P23
         (L17 & L16 & L10 & L6 & L7 & L15 & L14 & L5 & L28 & L29 & L30 & L31 & L18 & L19 & L27 & L9 & L1)
         (Q20 & Q25 & Q13 & Q12) Hf.
  unfold BtA_3.DREGS. repeat split; first [assumption | rewrite Hf by reflexivity; assumption].
Qed.

(* ... and after the forced nodes: the iteration's PKREGS, max_code in x23, x20 from the phase's entry *)
Lemma dregs_pk : forall R regs hl mc, PKREGS R hl mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc -> P2REGS regs ->
  (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBPK = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r) -> DREGS R hl mc.
Proof using.
  intros R regs hl mc (K11 & K14 & K21 & KB) K23 (Q20 & Q25 & Q13 & Q12) Hf.
  unfold BtA_2.PKB in KB.
  destruct KB as (B15 & B16 & B10 & B17 & B5 & B7 & B28 & B29 & B30 & B31 & B18 & B1 & B13 & B9 & B27).
  unfold BtA_3.DREGS. repeat split; first [assumption | rewrite Hf by reflexivity; assumption].
Qed.

(** the pkzip phase (both): from the dispatch f + 0x3e0 to the d phase's entry f + 0x614. mb is the memory after the
    dispatch, the base of what follows *)
Lemma pk_phaseA : forall regs m1 m FC DL HP HL HM DP BC OL SL MC mc Fv FBa,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t) (4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_2.slenA t)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (AddrAU.d__dist_code / 2 ^ 3 + 2147450880) 425 ->
  0 <= HL <= E -> (mc = -1 /\ HL = 0 \/ 0 <= mc < E /\ 1 <= HL) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len FC = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len HP = 573 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DP = 573 ->
  0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  L1REGS regs E mc -> P2REGS regs ->
  exists R mb m' FC2 HP2 HL2 DP2 OL2 SL2 mc2,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.L2 t (U FC DL HP HL HM DP BC OL SL MC) mc = (U FC2 DL HP2 HL2 HM DP2 BC OL2 SL2 MC, mc2)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x3e0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x614)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI mb m' (U FC2 DL HP2 HL2 HM DP2 BC OL2 SL2 MC)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mb S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE /\ LOC mb Fv FBa /\ LOC2 mb
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t) (4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_2.slenA t))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE); (sa, 376)] m mb
    /\ DREGS R HL2 mc2
    /\ 2 <= HL2 <= E /\ 0 <= mc2 < E
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len FC2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len HP2 = 573 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DP2 = 573
    /\ 0 <= OL2 < 2 ^ 64 /\ 0 <= SL2 < 2 ^ 64
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBPK = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HH ra mem.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC mc Fv FBa HC HZ HLOC HZT HRI HRT Hhl Hinv LFC LHP LDP ROL RSL
         HR0 HP0.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.elems_range t) as He. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.tsize_elems t) as Hte.
  assert (W64 : forall z, 0 <= wrap64 z < 2 ^ 64) by (intros z; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range).
  assert (FRT : forall (R1 R2 : bvmap 5 word) rs,
            (forall r : reg, reg_in r CLOBPK = false -> getr R1 r = getr rs r) ->
            (forall r : reg, reg_in r CLOBPK = false -> getr R2 r = getr R1 r) ->
            forall r : reg, reg_in r CLOBPK = false -> getr R2 r = getr rs r).
  { intros R1 R2 rs H1 H2 r Hr. rewrite (H2 r Hr). exact (H1 r Hr). }
  (* the dispatch: the new base mb *)
  destruct (BtA_2.c_dispA F mem0 mem S p PBL ds ra sp sa t RNG HH regs m1 m FC DL HP HL HM DP BC OL SL MC mc Fv FBa
              HC HZ HLOC ltac:(lia) Hinv HR0 HP0)
    as (R0 & mb & Hms0 & HCb & HZb & HLb & HL2b & P11 & P21 & P29 & P31 & P23 & AGb & Hfr0).
  (* the static tree's zero shadow, carried from m1 to m (inside CI's ranges) and from m to mb (the dispatch's) *)
  assert (HZTb : STP R6a t <> 0 -> shz0 s6a_segs mb (STP R6a t) (4 * BtA_2.slenA t)).
  { intros Hs. pose proof (BtA_2.STP_rodA t Hs) as (Q1 & Q2 & _). pose proof (HZT Hs) as Z1.
    assert (Hsl : 1 <= BtA_2.slenA t) by (unfold BtA_2.slenA; destruct t; lia).
    pose proof HC as (_ & _ & HAG0 & _).
    assert (Z2 : shz0 s6a_segs m (STP R6a t) (4 * BtA_2.slenA t)).
    { apply (shz0_agree s6a_segs GB m1 m _ _ HAG0); [| exact Z1].
      apply shadow_disj_list; [exact (BtA_1.GB_am F mem0 mem S p PBL ds ra sp sa RNG HH)
                              | unfold amem_rng, SHB; lia | lia]. }
    apply (shz0_agree s6a_segs _ m mb _ _ AGb); [| exact Z2].
    pose proof (bta_amS _ _ _ _ _ _ _ _ _ _ _ HH) as HAS'.
    pose proof (bta_amF _ _ _ _ _ _ _ _ _ _ _ HH) as HAF'.
    pose proof (bta_sa _ _ _ _ _ _ _ _ _ _ _ HH) as Hsa'.
    apply shadow_disj_list; [| unfold amem_rng, SHB; lia | lia].
    apply Forall_cons; [exact HAS'|].
    apply Forall_cons;
      [cbn [fst snd];
       unfold amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a, SHB, HIGHMEM_LO in *; lia|].
    apply Forall_nil. }
  destruct (Z.ltb_spec HL 2) as [Chl|Chl].
  2: { (* heap_len >= 2 already: straight to the d phase *)
    replace (HL <? 2) with false in Hms0, P23 by (symmetry; apply Z.ltb_ge; lia).
    exists R0, mb, mb, FC, HP, HL, DP, OL, SL, mc.
    split; [apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.L2_ge2 S); lia|].
    split; [exact Hms0|]. split; [exact HCb|]. split; [exact HZb|]. split; [exact HLb|]. split; [exact HL2b|].
    split; [exact HZTb|]. split; [exact AGb|].
    split; [exact (dregs_disp R0 regs HL mc mc P11 P23 HR0 HP0 Hfr0)|].
    split; [lia|]. split; [lia|]. split; [exact LFC|]. split; [exact LHP|]. split; [exact LDP|].
    split; [exact ROL|]. split; [exact RSL|]. fw Hfr0. }
  destruct (BtA_2.c_setupA F mem0 mem S p PBL ds ra sp sa t RNG HH R0 regs mb HL mc P11 P21 P29 P31 HR0 HP0 Hfr0)
    as (R1 & Hms1 & HK1 & Hfr1).
  assert (F01 : forall r : reg, reg_in r CLOBPK = false -> getr R1 r = getr regs r)
    by (apply (FRT R0 R1 regs); [fw Hfr0 | fw Hfr1]).
  assert (M01 : mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_build_tree + 0x3e0)) : word) m s6a_rom)
                  (mkst R1 ((waddr! (AddrAU.f_build_tree + 0x45c)) : word) mb s6a_rom)).
  { eapply mstepsF_trans; [|exact Hms1]. replace (HL <? 2) with true in Hms0 by (symmetry; apply Z.ltb_lt; lia).
    exact Hms0. }
  clear Hms0 Hms1 Hfr0 Hfr1 P23.
  destruct (Z.eq_dec HL 1) as [Chl1|Chl1].
  - (* heap_len = 1: one forced node *)
    subst HL. assert (Hmc : 0 <= mc < E) by lia.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.L2_hl1 S ds t DL HM BC MC). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.l2node.
    destruct (BtA_2.c_i1A F mem0 mem S p PBL ds ra sp sa t RNG HH R1 mb mb FC DL HP 1 HM DP BC OL SL MC mc Fv FBa
                HCb HZb HLb ltac:(lia) ltac:(lia) HK1) as (R2 & m2 & Hms2 & HC2 & HI2 & Hfr2).
    destruct (Z.ltb_spec mc 2) as [Cm|Cm].
    + replace (mc <? 2) with true in HC2, HI2 |- * by (symmetry; apply Z.ltb_lt; lia). cbv iota beta in HC2, HI2 |- *.
      destruct (BtA_2.c_i2aA F mem0 mem S p PBL ds ra sp sa t RNG HH R2 mb m2 FC DL (arr_set HP (1 + 1) (mc + 1)) 1 HM
                  DP BC OL SL MC (mc + 1) (mc + 1) HC2 HZb ltac:(lia) ltac:(lia) ltac:(lia) LFC LDP HI2)
        as (R3 & m3 & Hms3 & HC3 & HJ3 & Hfr3).
      destruct (BtA_2.c_i2A F mem0 mem S p PBL ds ra sp sa t RNG HH R3 mb m3 _ DL _ 1 HM _ BC OL SL MC (mc + 1) (mc + 1)
                  Fv FBa HC3 HZb HLb HL2b HZTb HRI HRT ltac:(lia) ltac:(lia) ltac:(lia) ROL RSL HJ3)
        as (R4 & m4 & Hms4 & HC4 & HK4 & H23 & Hfr4).
      change (1 + 1 <? 2) with false in Hms4. cbv iota in Hms4. change (1 + 1) with 2 in HC4, HK4.
      rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.stree_Len_dl t).
      eexists R4, mb, m4, _, _, 2, _, _, _, (mc + 1). split; [reflexivity|].
      split; [eapply mstepsF_trans; [exact M01 | eapply mstepsF_trans; [exact Hms2 | eapply mstepsF_trans; [exact Hms3 | exact Hms4]]]|].
      split; [exact HC4|]. split; [exact HZb|]. split; [exact HLb|]. split; [exact HL2b|].
      split; [exact HZTb|]. split; [exact AGb|].
      assert (F04 : forall r : reg, reg_in r CLOBPK = false -> getr R4 r = getr regs r)
        by (apply (FRT R3 R4 regs); [apply (FRT R2 R3 regs); [apply (FRT R1 R2 regs); [exact F01 | fw Hfr2] | fw Hfr3]
                                    | fw Hfr4]).
      split; [exact (dregs_pk R4 regs 2 (mc + 1) HK4 H23 HP0 F04)|].
      split; [lia|]. split; [lia|]. rewrite !arr_len_set. split; [exact LFC|]. split; [exact LHP|].
      split; [exact LDP|]. split; [apply W64|]. split; [destruct (stree_has t); [apply W64 | exact RSL]|].
      exact F04.
    + replace (mc <? 2) with false in HC2, HI2 |- * by (symmetry; apply Z.ltb_ge; lia). cbv iota beta in HC2, HI2 |- *.
      destruct (BtA_2.c_i2aA F mem0 mem S p PBL ds ra sp sa t RNG HH R2 mb m2 FC DL (arr_set HP (1 + 1) 0) 1 HM
                  DP BC OL SL MC 0 mc HC2 HZb ltac:(lia) ltac:(lia) ltac:(lia) LFC LDP HI2)
        as (R3 & m3 & Hms3 & HC3 & HJ3 & Hfr3).
      destruct (BtA_2.c_i2A F mem0 mem S p PBL ds ra sp sa t RNG HH R3 mb m3 _ DL _ 1 HM _ BC OL SL MC 0 mc
                  Fv FBa HC3 HZb HLb HL2b HZTb HRI HRT ltac:(lia) ltac:(lia) ltac:(lia) ROL RSL HJ3)
        as (R4 & m4 & Hms4 & HC4 & HK4 & H23 & Hfr4).
      change (1 + 1 <? 2) with false in Hms4. cbv iota in Hms4. change (1 + 1) with 2 in HC4, HK4.
      rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.stree_Len_dl t).
      eexists R4, mb, m4, _, _, 2, _, _, _, mc. split; [reflexivity|].
      split; [eapply mstepsF_trans; [exact M01 | eapply mstepsF_trans; [exact Hms2 | eapply mstepsF_trans; [exact Hms3 | exact Hms4]]]|].
      split; [exact HC4|]. split; [exact HZb|]. split; [exact HLb|]. split; [exact HL2b|].
      split; [exact HZTb|]. split; [exact AGb|].
      assert (F04 : forall r : reg, reg_in r CLOBPK = false -> getr R4 r = getr regs r)
        by (apply (FRT R3 R4 regs); [apply (FRT R2 R3 regs); [apply (FRT R1 R2 regs); [exact F01 | fw Hfr2] | fw Hfr3]
                                    | fw Hfr4]).
      split; [exact (dregs_pk R4 regs 2 mc HK4 H23 HP0 F04)|].
      split; [lia|]. split; [lia|]. rewrite !arr_len_set. split; [exact LFC|]. split; [exact LHP|].
      split; [exact LDP|]. split; [apply W64|]. split; [destruct (stree_has t); [apply W64 | exact RSL]|].
      exact F04.
  - (* heap_len = 0: two forced nodes, 0 and 1 *)
    assert (HL = 0) by lia. subst HL. assert (mc = -1) by lia. subst mc.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.L2_hl0 S ds t DL HM BC MC).
    destruct (BtA_2.c_i1nA F mem0 mem S p PBL ds ra sp sa t RNG HH R1 mb mb FC DL HP HM DP BC OL SL MC Fv FBa
                HCb HZb HLb HK1)
      as (R2 & m2 & Hms2 & HC2 & HI2 & Hfr2).
    destruct (BtA_2.c_i2aA F mem0 mem S p PBL ds ra sp sa t RNG HH R2 mb m2 FC DL (arr_set HP 1 0) 0 HM
                DP BC OL SL MC 0 0 HC2 HZb ltac:(lia) ltac:(lia) ltac:(lia) LFC LDP HI2)
      as (R3 & m3 & Hms3 & HC3 & HJ3 & Hfr3).
    destruct (BtA_2.c_i2A F mem0 mem S p PBL ds ra sp sa t RNG HH R3 mb m3 _ DL _ 0 HM _ BC OL SL MC 0 0
                Fv FBa HC3 HZb HLb HL2b HZTb HRI HRT ltac:(lia) ltac:(lia) ltac:(lia) ROL RSL HJ3)
      as (R4 & m4 & Hms4 & HC4 & HK4 & H23 & Hfr4).
    change (0 + 1 <? 2) with true in Hms4. cbv iota in Hms4.
    assert (RSL1 : 0 <= (if stree_has t then wrap64 (SL - arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stree_dl t) 0) else SL) < 2 ^ 64)
      by (destruct (stree_has t); [apply W64 | exact RSL]).
    destruct (BtA_2.c_i1A F mem0 mem S p PBL ds ra sp sa t RNG HH R4 mb m4 _ DL _ 1 HM _ BC _ _ MC 0 Fv FBa
                HC4 HZb HLb ltac:(lia) ltac:(lia) HK4) as (R5 & m5 & Hms5 & HC5 & HI5 & Hfr5).
    change (0 <? 2) with true in HC5, HI5. cbv iota in HC5, HI5. change (0 + 1) with 1 in HC5, HI5.
    destruct (BtA_2.c_i2aA F mem0 mem S p PBL ds ra sp sa t RNG HH R5 mb m5 _ DL _ 1 HM
                _ BC _ _ MC 1 1 HC5 HZb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite arr_len_set; exact LFC)
                ltac:(rewrite arr_len_set; exact LDP) HI5)
      as (R6 & m6 & Hms6 & HC6 & HJ6 & Hfr6).
    destruct (BtA_2.c_i2A F mem0 mem S p PBL ds ra sp sa t RNG HH R6 mb m6 _ DL _ 1 HM _ BC _ _ MC 1 1
                Fv FBa HC6 HZb HLb HL2b HZTb HRI HRT ltac:(lia) ltac:(lia) ltac:(lia) (W64 _) RSL1 HJ6)
      as (R7 & m7 & Hms7 & HC7 & HK7 & H23' & Hfr7).
    change (1 + 1 <? 2) with false in Hms7. cbv iota in Hms7. change (1 + 1) with 2 in HC7, HK7.
    rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.stree_Len_dl t).
    eexists R7, mb, m7, _, _, 2, _, _, _, 1. split; [reflexivity|].
    split.
    { eapply mstepsF_trans; [exact M01|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|].
      exact Hms7. }
    split; [exact HC7|]. split; [exact HZb|]. split; [exact HLb|]. split; [exact HL2b|].
    split; [exact HZTb|]. split; [exact AGb|].
    assert (F07 : forall r : reg, reg_in r CLOBPK = false -> getr R7 r = getr regs r).
    { apply (FRT R6 R7 regs); [|fw Hfr7]. apply (FRT R5 R6 regs); [|fw Hfr6]. apply (FRT R4 R5 regs); [|fw Hfr5].
      apply (FRT R3 R4 regs); [|fw Hfr4]. apply (FRT R2 R3 regs); [|fw Hfr3]. apply (FRT R1 R2 regs); [exact F01 | fw Hfr2]. }
    split; [exact (dregs_pk R7 regs 2 1 HK7 H23' HP0 F07)|].
    split; [lia|]. split; [lia|]. rewrite !arr_len_set. split; [exact LFC|]. split; [exact LHP|].
    split; [exact LDP|]. split; [apply W64|]. split; [destruct (stree_has t); [apply W64 | exact RSL1]|].
    exact F07.
Qed.

End Walk.
End FXG.
