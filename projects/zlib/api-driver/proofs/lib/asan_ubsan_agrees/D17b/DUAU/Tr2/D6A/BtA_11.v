(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/BtA_11.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/D6A/BtA_11.v md5                                  (five-pattern guard OK):                                      +
                  , then                +                 (                  ). Dis compare (                  ): build_tree
   (8372 / 8372 bytes) and pqdownheap (1260 / 1260) are EQUAL (symbolic) on the AU r2 pin and the 11-15 Both 17b asan-ubsan
   build; __asan_stack_malloc_1 EQUAL (         's compare). port_r4: defl/both/port-bt*.tsv; retarget_r5 over the      AddrAU.
   Hand edits after the port: none. Symbol plus offset only. *)
(*                              (           , symbol plus offset only, comments too;             's                    +           , my copy): 7 absolute address(es) in the comments renamed as the 11-15 Both build's symbol + offset (ELF symbol table, sized symbols only); code unchanged. *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                          2 border Require(s) re-pointed at the twin's D17b/ texts, 6 line(s) changed; nothing else differs *)
(* BOTH (                 , queue rank 19;           's ruling                           , option (a)): build_tree
   on the both image, part 11: gen_bitlen's zeroing of bl_count. On ASan this part is ONE CALL,
   __asan_memset(&bl_count, 0, 32) through the CalleeFk6a contract (D6A/BtA_11.v           gm_callA). The both
   build_tree has NO such call (its only non-report calls are __asan_stack_malloc_1 and pqdownheap): bl_count is
   zeroed INLINE by sixteen checked halfword stores, read by me on                                           e786d02d
   (build_tree = 11-15 build_tree+0xe20), l.132253-      , my map                        
   - the entry is f + 0xcb0 = 11-15 build_tree+0x1ad0 `li a0,-3`, the instruction before the first store (seat G's BtA_10 g3A ends
     there: its ruled rows 38-40,                                 99113735); s5 (x21) = &bl_count = S + 2976, s11
     (x27) = the shadow base, s1 (x9) = sa;
   - `sh zero,k(s5)` for k = 0, 2, .. 28 (11-15 build_tree+0x1ad4 .. 11-15 build_tree+0x1d3c) and `sh zero,0(t6)` with t6 = s5 + 30 (11-15 build_tree+0x1d5c); before
     each store but the first: UBSan's pointer check (`bgeu a0,s5`, taken), the element's address and its shadow
     address SPILLED to two frame cells (but for the last element), the shadow byte (`lb`, `bnez` not taken);
   - the exit is f + 0xf40 = 11-15 build_tree+0x1d60 `ld a0,344(s1)`, the next statement.
   The 28 spilled cells (LOCZ) overwrite seven cells of BtA_1's LOC (sa + 216, 224, 232, 248, 264, 320 and, by g3A
   already, 280), two of BtA_3's LOC3 (sa + 192, 200) and one of LOCM (sa + 296): the post's agree_out names the
   written ranges exactly (ZW), so a later text keeps every other cell by it. The invariant restarts on the new
   memory (CI m' m'), as after seat G's dispatch: the frame writes are outside CI's range GB.
   The kit lines (the Section's facts, open_ci, run, cell_tower) are seat G's,                 laid
   Both/D6A/BtA_2.v          by my generator                                 No callee: no stack window, no
   memset hypothesis. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require SymSplitF6a.   (*            speed (proof only):          's open-assert form of symexF (placed, statement-free) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtSepA.   (*            speed (proof only):             's published Bt separation kit          (br_fwd2 / peel / sep_fast) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_2.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac symex_read_hook ::= bt_read_hook.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook.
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

Let HLb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH F S p PBL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges F S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.call_frame F mem S PB PBL sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 511 <= sa <= sp - 480 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_rF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t <= 2904 /\ 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t <= 573 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff_tsize t.

Local Abbreviation GB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.GB S sa).
Local Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation LOC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.LOC S sa t).
Local Abbreviation L1REGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.L1REGS S sa t).
Local Abbreviation P2REGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.P2REGS S t).
Local Abbreviation stF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF t).
Local Abbreviation FB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.FB.
Local Abbreviation tsize_elems := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.elems_range t).
Local Abbreviation toff_mod4 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.toff_mod4 t).

Lemma ci_shz11 : forall m1 m X, CI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Proof using HH RNG ds mem ra. exact (BtA_1.ci_shz F mem0 mem S p PBL ds ra sp sa RNG HH). Qed.
Lemma HRSd11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using F HH HLb PBL ds mem mem0 p ra sa sp. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact (bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH)]. Qed.

(* open the invariant, as BtA_1's open_ci, with the layout's disjunctions folded *)
Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shz11 _ _ _ HC HZ) as HSZ; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in HSZ;
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  clear Hsc Har;
  let HFf := fresh "HFf" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in let Hsp' := fresh "Hsp'" in
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in Hsp', HFf, HfS, HfP;
  let APS := fresh "AP_SP" in assert (APS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz S 5968 PB PBL) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz; lia);
  let APF := fresh "AP_FS" in assert (APF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz (sp - 4608) 4608 S 5968) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz; lia);
  let APP := fresh "AP_FP" in assert (APP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz (sp - 4608) 4608 PB PBL) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz; lia);
  clear HD HfS HfP;
  let BS := fresh "BS" in
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in X; lia);
  let BF := fresh "BF" in
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47) by (pose proof HAF as X; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in X; lia);
  let HAS5 := fresh "HAS5" in assert (HAS5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968) by exact HAS;
  let HAS5' := fresh "HAS5'" in assert (HAS5' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968) by exact HAS;
  let HAF5 := fresh "HAF5" in assert (HAF5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (sp - 4608) 4608) by exact HAF;
  let HRS5 := fresh "HRS5" in assert (HRS5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968) by exact HRS;
  let HRF5 := fresh "HRF5" in assert (HRF5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 4608) 4608) by exact HRF;
  let HRSd := fresh "HRSd" in pose proof HRSd11 as HRSd;
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa'.

Local Ltac run C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.
(*            speed (proof only): bt_run_open = BtTac6a's bt_run with SymSplitF6a.symF_open (symexF's six asserts scs / pins /
   vb / fb / rg / accs left open as goals 1-6); scm = bt_run's own closer match, applied per assert *)
Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => bt_side_closer
  end.
(* speed (proof only): closers picked by the shape of a run's side goal, each with linear side conditions only. k_acc: an
   access by the footprint fact over the address's base; a shadow byte by the client-range bounds first, then the division
   in a context cut to that one fact (and the base's alignment fact when the footprint fact has a plain length). k_sep: a
   shadow-to-shadow separation by one apz fact over the goal's bases. *)
Local Ltac k_zb v := lazymatch v with ?u + _ => k_zb u | ?u - _ => k_zb u | _ => v end.
Local Ltac k_one := first [ (vm_compute; discriminate) | lia ].
Local Ltac k_acc :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?A, _) =>
      lazymatch A with
      | ?X / 2 ^ 3 + _ =>
          let bX := k_zb X in
          match goal with
          | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R (?P / 2 ^ 3 + _) ((?P + ?L - 1) / 2 ^ 3 - ?P / 2 ^ 3 + 1) |- _ =>
              let bP := k_zb P in constr_eq bP bX;
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | k_one | ];
              let HX := fresh "HX" in assert (HX : P <= X /\ X < P + L) by (split; lia);
              clear - HX; Z.div_mod_to_equations; lia
          | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R (?P / 2 ^ 3 + _) ?len |- _ =>
              let bP := k_zb P in constr_eq bP bX;
              match goal with HM : P mod _ = 0 |- _ =>
                eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | k_one | ];
                let HX := fresh "HX" in assert (HX : P <= X /\ X < P + 8 * len) by (split; lia);
                clear - HX HM; Z.div_mod_to_equations; lia
              end
          end
      | _ =>
          let bA := k_zb A in
          match goal with
          | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R ?lo _ |- _ =>
              let bl := k_zb lo in constr_eq bl bA;
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | k_one | split; lia]
          end
      end
  end.
Local Ltac k_mod8 :=
  first [ assumption
        | lazymatch goal with |- ?b mod 8 = 0 =>
            match goal with H : b mod 32 = 0 |- _ => clear - H; Z.div_mod_to_equations; lia end end ].
Local Ltac k_sep_shsh :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + ?c1 <= ?b / 2 ^ 3 + _ \/ ?b / 2 ^ 3 + ?c3 <= ?x / 2 ^ 3 + ?c2 =>
      let bx := k_zb x in
      match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz ?a _ ?b' _ |- _ =>
        constr_eq b' b; let ba := k_zb a in constr_eq ba bx;
        let HH := fresh "HH" in
        assert (HH : x / 2 ^ 3 + c1 <= b / 2 ^ 3 + c2 \/ b / 2 ^ 3 + c3 <= x / 2 ^ 3 + c2)
          by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.shsh_sep _ _ _ _ _ _ _ _ H);
              [slin | k_mod8 | slin | reflexivity | reflexivity]);
        clear - HH; lia
      end
  end.
Local Ltac k_sep := first [ sep_fast | k_sep_shsh ].
Local Ltac k_kit :=
  lazymatch goal with
  | |- _ \/ _ => k_sep
  | |- forall _, _ => intros; bt_nf; first [apply pb_range | apply hv_range | apply wb_range]
  | |- 0 <= _ / 2 ^ 3 + _ /\ _ => sh_top
  | |- (_ /\ _) /\ _ /\ _ => split; [split; blia | split; [lia | sto_fast]]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ _ => cbv beta iota; symex_cbn; bt_nf; bt_vfix; k_acc
  end.
Local Ltac go_k := solve [unfold SymSplitF6a.symF_todo; k_kit].
Local Ltac go_o := SymSplitF6a.symF_go; scm.
(* a goal the run's closers leave for the tactics after the run: the same untagged form, without the failing tries *)
Local Ltac go_s :=
  lazymatch goal with
  | |- SymSplitF6a.symF_todo ?k ?G =>
      change G;
      lazymatch k with
      | 5%nat => cbv beta iota; symex_cbn
      | 4%nat => try (split; [lia|]); try (split; [lia|])
      | _ => idtac
      end
  end.
(* speed (proof only): a forwarded store's side goals by shape: the frame inclusion directly, a separation by the apz
   fact over the goal's bases; the old closer is the fallback. k_rod_tower: the tables' tower with the mapped fact picked
   by the store address's base first. *)
Local Ltac k_oth HFf :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges _ _ _ =>
      first [ solve [eapply sub_franges_mono; [exact HFf | lia | lia]] | bt_oth HFf ]
  | |- _ \/ _ => first [ solve [sep_apz] | bt_oth HFf ]
  | |- _ => bt_oth HFf
  end.
Local Ltac k_rod_tower HRC MS MP MF :=
  apply (trees_rod_clearA_wr _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              lazymatch type of Hx with
              | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia]
              | _ => first [apply MS; lia | apply MP; lia | apply MF; lia]
              end
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac k_rod_step MS MP MF :=
  apply wr_ok_wbytes;
  [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
      rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
      lazymatch type of Hx with
      | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia]
      | _ => first [apply MS; lia | apply MP; lia | apply MF; lia]
      end
    | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ].
Local Ltac bt_run_open C vb fuel dirs rds pins pv stf RNG :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    SymSplitF6a.symF_open s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals stf F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_open C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run_open C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.
(*            speed (proof only): keepZ =             's keep_arith (BtA_1, from            ) that also keeps the apz
   separation facts: every other Prop hypothesis is cleared, so lia and Z.div_mod_to_equations see a small context *)
Local Ltac is_keepZ T :=
  lazymatch T with
  | ?A /\ ?B => is_keepZ A; is_keepZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz _ _ _ _ => idtac
  end.
Local Ltac keepZ :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_keepZ T then fail else clear H
         end.

(* a frame cell's own store is found by its address as written; else the store lies apart; the ASan text's order
   (the same-address lemma first, by lia) is the last resort *)
Local Ltac cell_tower :=
  repeat (first [ lazymatch goal with
                  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?b) _) ?a _ _ =>
                      constr_eq a b; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.cell_write_same_eqmA;
                      [reflexivity | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                  end
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                    first [lia | bt_apz_lia] ]
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.cell_write_same_eqmA;
                  [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ] ]).

(* cell_tower with one more closer for a value under the shadow division *)
Local Ltac cellz_tower :=
  repeat (first [ lazymatch goal with
                  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?b) _) ?a _ _ =>
                      constr_eq a b; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.cell_write_same_eqmA;
                      [reflexivity | lia | cbn; lia
                      | first [ reflexivity | f_equal; lia | f_equal; Z.div_mod_to_equations; lia
                              | Z.div_mod_to_equations; lia ] ]
                  end
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                    first [lia | bt_apz_lia] ] ]).

(* a written range is one of a list's *)
Local Ltac sub_fr := first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_later; sub_fr ].

(* ---------------- the zeroing of bl_count: f + 0xcb0 .. f + 0xf40 ---------------- *)
(* the run's one stop: the instruction after the sixteenth store (11-15 build_tree+0x1d60, l.132417) *)
Definition ZX : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0xf40)).
Definition btCz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [ZX] [].
(* EVar 32 S, 33 sa *)
Definition VBz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63)].
(* the three registers the run reads: s5 = &bl_count, s11 = the shadow base, s1 = sa *)
Definition PPz : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := [(21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2976)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33)].
(* a0 in every block; t6 = &bl_count[15] *)
Definition CLOBZ : list reg := [10; 31]%bv.

(* the ranges the run writes: bl_count, and the 28 frame cells *)
Definition ZW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges :=
  [(S + 2976, 32); (sa + 8, 152); (sa + 192, 16); (sa + 216, 24); (sa + 248, 8); (sa + 264, 8); (sa + 296, 8);
   (sa + 320, 8)].

(* the 28 cells the run spills: for k = 2, 4, .. 28 the address of bl_count's element at byte k and its shadow
   address (the code's own pairs of slots, l.132258-      ) *)
Definition LOCZ (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 320) 8 (S + 2976 + 2)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 248) 8 ((S + 2976 + 2) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 296) 8 (S + 2976 + 4)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 224) 8 ((S + 2976 + 4) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 264) 8 (S + 2976 + 6)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 200) 8 ((S + 2976 + 6) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 232) 8 (S + 2976 + 8)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 152) 8 ((S + 2976 + 8) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 216) 8 (S + 2976 + 10)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 136) 8 ((S + 2976 + 10) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 192) 8 (S + 2976 + 12)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 120) 8 ((S + 2976 + 12) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 144) 8 (S + 2976 + 14)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 104) 8 ((S + 2976 + 14) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 128) 8 (S + 2976 + 16)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 88) 8 ((S + 2976 + 16) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 112) 8 (S + 2976 + 18)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 72) 8 ((S + 2976 + 18) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 96) 8 (S + 2976 + 20)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 56) 8 ((S + 2976 + 20) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 80) 8 (S + 2976 + 22)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 40) 8 ((S + 2976 + 22) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 64) 8 (S + 2976 + 24)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 24) 8 ((S + 2976 + 24) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 48) 8 (S + 2976 + 26)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 16) 8 ((S + 2976 + 26) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 32) 8 (S + 2976 + 28)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 8) 8 ((S + 2976 + 28) / 2 ^ 3 + 2147450880).

(* speed (proof only): the 28 frame cells of gz_postA, as a lemma of their own *)
Lemma gz_loczA : forall m1 m FC DL HP HL HM DP BC OL SL MC,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE ->
  LOCZ ((wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes m (zw (S + 2976)) (Z_to_le_bytes 2 0)) (zw (sa + 320)) (Z_to_le_bytes 8 (S + 2978))) (zw (sa + 248)) (Z_to_le_bytes 8 ((S + 2978) / 2 ^ 3 + 2147450880))) (zw (S + 2978)) (Z_to_le_bytes 2 0)) (zw (sa + 296)) (Z_to_le_bytes 8 (S + 2980))) (zw (sa + 224)) (Z_to_le_bytes 8 ((S + 2980) / 2 ^ 3 + 2147450880))) (zw (S + 2980)) (Z_to_le_bytes 2 0)) (zw (sa + 264)) (Z_to_le_bytes 8 (S + 2982))) (zw (sa + 200)) (Z_to_le_bytes 8 ((S + 2982) / 2 ^ 3 + 2147450880))) (zw (S + 2982)) (Z_to_le_bytes 2 0)) (zw (sa + 232)) (Z_to_le_bytes 8 (S + 2984))) (zw (sa + 152)) (Z_to_le_bytes 8 ((S + 2984) / 2 ^ 3 + 2147450880))) (zw (S + 2984)) (Z_to_le_bytes 2 0)) (zw (sa + 216)) (Z_to_le_bytes 8 (S + 2986))) (zw (sa + 136)) (Z_to_le_bytes 8 ((S + 2986) / 2 ^ 3 + 2147450880))) (zw (S + 2986)) (Z_to_le_bytes 2 0)) (zw (sa + 192)) (Z_to_le_bytes 8 (S + 2988))) (zw (sa + 120)) (Z_to_le_bytes 8 ((S + 2988) / 2 ^ 3 + 2147450880))) (zw (S + 2988)) (Z_to_le_bytes 2 0)) (zw (sa + 144)) (Z_to_le_bytes 8 (S + 2990))) (zw (sa + 104)) (Z_to_le_bytes 8 ((S + 2990) / 2 ^ 3 + 2147450880))) (zw (S + 2990)) (Z_to_le_bytes 2 0)) (zw (sa + 128)) (Z_to_le_bytes 8 (S + 2992))) (zw (sa + 88)) (Z_to_le_bytes 8 ((S + 2992) / 2 ^ 3 + 2147450880))) (zw (S + 2992)) (Z_to_le_bytes 2 0)) (zw (sa + 112)) (Z_to_le_bytes 8 (S + 2994))) (zw (sa + 72)) (Z_to_le_bytes 8 ((S + 2994) / 2 ^ 3 + 2147450880))) (zw (S + 2994)) (Z_to_le_bytes 2 0)) (zw (sa + 96)) (Z_to_le_bytes 8 (S + 2996))) (zw (sa + 56)) (Z_to_le_bytes 8 ((S + 2996) / 2 ^ 3 + 2147450880))) (zw (S + 2996)) (Z_to_le_bytes 2 0)) (zw (sa + 80)) (Z_to_le_bytes 8 (S + 2998))) (zw (sa + 40)) (Z_to_le_bytes 8 ((S + 2998) / 2 ^ 3 + 2147450880))) (zw (S + 2998)) (Z_to_le_bytes 2 0)) (zw (sa + 64)) (Z_to_le_bytes 8 (S + 3000))) (zw (sa + 24)) (Z_to_le_bytes 8 ((S + 3000) / 2 ^ 3 + 2147450880))) (zw (S + 3000)) (Z_to_le_bytes 2 0)) (zw (sa + 48)) (Z_to_le_bytes 8 (S + 3002))) (zw (sa + 16)) (Z_to_le_bytes 8 ((S + 3002) / 2 ^ 3 + 2147450880))) (zw (S + 3002)) (Z_to_le_bytes 2 0)) (zw (sa + 32)) (Z_to_le_bytes 8 (S + 3004))) (zw (sa + 8)) (Z_to_le_bytes 8 ((S + 3004) / 2 ^ 3 + 2147450880))) (zw (S + 3004)) (Z_to_le_bytes 2 0)) (zw (S + 3006)) (Z_to_le_bytes 2 0))).
Proof using HAF HAS HFS HH HLb HRF HRS HS8 Hcf Hsa Htt mem ra.
  intros m1 m FC DL HP HL HM DP BC OL SL MC HC HZ.
  open_ci HC HZ.
  unfold LOCZ.
  repeat match goal with |- _ /\ _ => split end.
  28: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  27: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  26: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  25: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  24: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  23: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  22: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  21: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  20: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  19: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  18: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  17: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  16: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  15: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  14: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  13: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  12: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  11: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  10: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  9: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  8: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  7: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  6: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  5: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  4: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  3: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  2: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
  1: (solve [clear - BS BF Hsa' AP_FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in AP_FS; cellz_tower]).
Qed.

(* speed (proof only): gz_zeroA's part after its run, as a lemma of its own over the memory the run's 44 stores leave *)
Lemma gz_postA : forall m1 m FC DL HP HL HM DP BC OL SL MC,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE ->
  let M := (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes m (zw (S + 2976)) (Z_to_le_bytes 2 0)) (zw (sa + 320)) (Z_to_le_bytes 8 (S + 2978))) (zw (sa + 248)) (Z_to_le_bytes 8 ((S + 2978) / 2 ^ 3 + 2147450880))) (zw (S + 2978)) (Z_to_le_bytes 2 0)) (zw (sa + 296)) (Z_to_le_bytes 8 (S + 2980))) (zw (sa + 224)) (Z_to_le_bytes 8 ((S + 2980) / 2 ^ 3 + 2147450880))) (zw (S + 2980)) (Z_to_le_bytes 2 0)) (zw (sa + 264)) (Z_to_le_bytes 8 (S + 2982))) (zw (sa + 200)) (Z_to_le_bytes 8 ((S + 2982) / 2 ^ 3 + 2147450880))) (zw (S + 2982)) (Z_to_le_bytes 2 0)) (zw (sa + 232)) (Z_to_le_bytes 8 (S + 2984))) (zw (sa + 152)) (Z_to_le_bytes 8 ((S + 2984) / 2 ^ 3 + 2147450880))) (zw (S + 2984)) (Z_to_le_bytes 2 0)) (zw (sa + 216)) (Z_to_le_bytes 8 (S + 2986))) (zw (sa + 136)) (Z_to_le_bytes 8 ((S + 2986) / 2 ^ 3 + 2147450880))) (zw (S + 2986)) (Z_to_le_bytes 2 0)) (zw (sa + 192)) (Z_to_le_bytes 8 (S + 2988))) (zw (sa + 120)) (Z_to_le_bytes 8 ((S + 2988) / 2 ^ 3 + 2147450880))) (zw (S + 2988)) (Z_to_le_bytes 2 0)) (zw (sa + 144)) (Z_to_le_bytes 8 (S + 2990))) (zw (sa + 104)) (Z_to_le_bytes 8 ((S + 2990) / 2 ^ 3 + 2147450880))) (zw (S + 2990)) (Z_to_le_bytes 2 0)) (zw (sa + 128)) (Z_to_le_bytes 8 (S + 2992))) (zw (sa + 88)) (Z_to_le_bytes 8 ((S + 2992) / 2 ^ 3 + 2147450880))) (zw (S + 2992)) (Z_to_le_bytes 2 0)) (zw (sa + 112)) (Z_to_le_bytes 8 (S + 2994))) (zw (sa + 72)) (Z_to_le_bytes 8 ((S + 2994) / 2 ^ 3 + 2147450880))) (zw (S + 2994)) (Z_to_le_bytes 2 0)) (zw (sa + 96)) (Z_to_le_bytes 8 (S + 2996))) (zw (sa + 56)) (Z_to_le_bytes 8 ((S + 2996) / 2 ^ 3 + 2147450880))) (zw (S + 2996)) (Z_to_le_bytes 2 0)) (zw (sa + 80)) (Z_to_le_bytes 8 (S + 2998))) (zw (sa + 40)) (Z_to_le_bytes 8 ((S + 2998) / 2 ^ 3 + 2147450880))) (zw (S + 2998)) (Z_to_le_bytes 2 0)) (zw (sa + 64)) (Z_to_le_bytes 8 (S + 3000))) (zw (sa + 24)) (Z_to_le_bytes 8 ((S + 3000) / 2 ^ 3 + 2147450880))) (zw (S + 3000)) (Z_to_le_bytes 2 0)) (zw (sa + 48)) (Z_to_le_bytes 8 (S + 3002))) (zw (sa + 16)) (Z_to_le_bytes 8 ((S + 3002) / 2 ^ 3 + 2147450880))) (zw (S + 3002)) (Z_to_le_bytes 2 0)) (zw (sa + 32)) (Z_to_le_bytes 8 (S + 3004))) (zw (sa + 8)) (Z_to_le_bytes 8 ((S + 3004) / 2 ^ 3 + 2147450880))) (zw (S + 3004)) (Z_to_le_bytes 2 0)) (zw (S + 3006)) (Z_to_le_bytes 2 0)) in
  CI M M (U FC DL HP HL HM DP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_fill BC 0 16 0) OL SL MC)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE
  /\ LOCZ M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ZW m M.
Proof using HAF HAS HFS HH HLb HRF HRS HS8 Hcf Hsa Htt mem ra.
  intros m1 m FC DL HP HL HM DP BC OL SL MC HC HZ M. subst M.
  pose proof HC as HC0. pose proof HZ as HZ0.
  open_ci HC HZ.
  assert (AGW : Forall (fun r => amem_rng (fst r) (snd r)) ZW).
  { pose proof HAS as X1. pose proof HAF as X2.
    unfold ZW, amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in *.
    repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
  assert (AP_aS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz sa 376 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE)
    by (pose proof AP_FS as K5X; pose proof Hsa' as K5Y; clear - K5X K5Y; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in *; lia).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in AP_aS.
  assert (AP_aP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz sa 376 PB PBL)
    by (pose proof AP_FP as K5X; pose proof Hsa' as K5Y; clear - K5X K5Y; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz in *; lia).
  lazymatch goal with |- CI ?M _ _ /\ _ =>
    let Ma := peel 44%nat M in let Mb := peel 36%nat M in
    br_fwd2 HB Ma Mb [KBlc 0; KOther; KOther; KBlc 1; KOther; KOther; KBlc 2; KOther] ltac:(k_oth HFf) end.
  lazymatch goal with |- CI ?M _ _ /\ _ =>
    let Ma := peel 36%nat M in let Mb := peel 28%nat M in
    match goal with Hc : BR _ _ _ _ _ _ _ _ _ Ma _ |- _ =>
      br_fwd2 Hc Ma Mb [KOther; KBlc 3; KOther; KOther; KBlc 4; KOther; KOther; KBlc 5] ltac:(k_oth HFf) end end.
  lazymatch goal with |- CI ?M _ _ /\ _ =>
    let Ma := peel 28%nat M in let Mb := peel 20%nat M in
    match goal with Hc : BR _ _ _ _ _ _ _ _ _ Ma _ |- _ =>
      br_fwd2 Hc Ma Mb [KOther; KOther; KBlc 6; KOther; KOther; KBlc 7; KOther; KOther] ltac:(k_oth HFf) end end.
  lazymatch goal with |- CI ?M _ _ /\ _ =>
    let Ma := peel 20%nat M in let Mb := peel 12%nat M in
    match goal with Hc : BR _ _ _ _ _ _ _ _ _ Ma _ |- _ =>
      br_fwd2 Hc Ma Mb [KBlc 8; KOther; KOther; KBlc 9; KOther; KOther; KBlc 10; KOther] ltac:(k_oth HFf) end end.
  lazymatch goal with |- CI ?M _ _ /\ _ =>
    let Ma := peel 12%nat M in let Mb := peel 4%nat M in
    match goal with Hc : BR _ _ _ _ _ _ _ _ _ Ma _ |- _ =>
      br_fwd2 Hc Ma Mb [KOther; KBlc 11; KOther; KOther; KBlc 12; KOther; KOther; KBlc 13] ltac:(k_oth HFf) end end.
  lazymatch goal with |- CI ?M _ _ /\ _ =>
    let Ma := peel 4%nat M in
    match goal with Hc : BR _ _ _ _ _ _ _ _ _ Ma _ |- _ =>
      br_fwd2 Hc Ma M [KOther; KOther; KBlc 14; KBlc 15] ltac:(k_oth HFf) end end.
  split.
  { lazymatch goal with
    | |- CI ?M _ _ =>
        lazymatch goal with
        | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
            split; [ first [ exact HB2 | eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity ] | ]
        end
    end.
    split.
    { apply (trees_rod_clearA_wr _ _ HRC).
      do 11 (k_rod_step MS MP MF).
      do 11 (k_rod_step MS MP MF).
      do 11 (k_rod_step MS MP MF).
      repeat (k_rod_step MS MP MF).
      apply wr_ok_refl. }
    split; [ apply agree_out_refl | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ]. }
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 _ ?M _ _ /\ _ =>
      assert (AGM : agree_out ZW m M)
  end.
  { unfold ZW. clear - BS BF Hsa'.
    do 11 (apply agree_out_wbytes; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; sub_fr ]).
    do 11 (apply agree_out_wbytes; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; sub_fr ]).
    do 11 (apply agree_out_wbytes; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; sub_fr ]).
    repeat (apply agree_out_wbytes; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; sub_fr ]).
    apply agree_out_refl. }
  split.
  { apply (shz0_agree s6a_segs _ m _ S dsl_SIZE AGM); [| unfold dsl_SIZE; exact HSZ].
    apply shadow_disj_list; [exact AGW | exact HAS | unfold dsl_SIZE; lia]. }
  split.
  { exact (gz_loczA m1 m FC DL HP HL HM DP BC OL SL MC HC0 HZ0). }
  exact AGM.
Qed.

Lemma gz_zeroA : forall regs m1 m FC DL HP HL HM DP BC OL SL MC,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2976) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0xcb0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0xf40)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m' m' (U FC DL HP HL HM DP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_fill BC 0 16 0) OL SL MC) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE
    /\ LOCZ m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 3006)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ZW m m'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBZ = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HH HLb HRF HRS HS8 Hcf Hsa Htt mem ra.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC HC HZ P21 P27 P9.
  pose proof HC as HC0. pose proof HZ as HZ0.
  open_ci HC HZ.
  assert (AGW : Forall (fun r => amem_rng (fst r) (snd r)) ZW).
  { pose proof HAS as X1. pose proof HAF as X2.
    unfold ZW, amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in *.
    repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
  (run_open btCz VBz 160%nat
      [true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false]
      [RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)]
      PPz [S; sa] FC DL HP DP BC).
  6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
  206-209: go_k.
  204-205: go_o.
  202-203: go_k.
  200-201: go_o.
  198-199: go_k.
  196-197: go_o.
  194-195: go_k.
  192-193: go_o.
  190-191: go_k.
  188-189: go_o.
  186-187: go_k.
  184-185: go_o.
  182-183: go_k.
  180-181: go_o.
  178-179: go_k.
  176-177: go_o.
  174-175: go_k.
  172-173: go_o.
  170-171: go_k.
  168-169: go_o.
  166-167: go_k.
  164-165: go_o.
  162-163: go_k.
  160-161: go_o.
  158-159: go_k.
  156-157: go_o.
  154-155: go_k.
  152-153: go_o.
  146-151: go_k.
  141-145: go_k.
  136-140: go_k.
  131-135: go_k.
  126-130: go_k.
  121-125: go_k.
  116-120: go_k.
  111-115: go_k.
  97-110: go_k.
  92-96: go_k.
  90-91: go_o.
  89: go_k.
  88: go_o.
  83-87: go_k.
  73-82: go_o.
  72: go_k.
  69-71: go_o.
  68: go_k.
  64-67: go_o.
  63: go_k.
  59-62: go_o.
  58: go_k.
  54-57: go_o.
  53: go_k.
  49-52: go_o.
  48: go_k.
  44-47: go_o.
  43: go_k.
  39-42: go_o.
  38: go_k.
  34-37: go_o.
  33: go_k.
  29-32: go_o.
  28: go_k.
  24-27: go_o.
  23: go_k.
  19-22: go_o.
  18: go_k.
  14-17: go_o.
  13: go_k.
  9-12: go_o.
  8: go_k.
  4-7: go_o.
  3: go_k.
  1-2: go_o.
  (*             the fwd block, one sentence per part *)
  (*            speed (proof only): the block after the run in one sentence per part *)
  (*            speed (proof only): the 44 stores forwarded eight per sentence (BtSepA's br_fwd2 stops at the BR fact of
     the chunk below;             's form in BtA_1) *)
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M; split; [exact Hms|]; clear Hms
  end.
  pose proof (gz_postA m1 m FC DL HP HL HM DP BC OL SL MC HC0 HZ0) as HPOST. cbv zeta in HPOST.
  destruct HPOST as (P1 & P2 & P3 & P4).
  split; [exact P1|].
  split; [exact P2|].
  split; [exact P3|].
  split.
  { bt_reg1 HR Hfr. }
  split.
  { exact P4. }
  { bt_fr_weak Hfr. }
Qed.

End Walk.
End FXG.
