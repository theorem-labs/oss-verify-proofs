(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/BtA_17.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/D6A/BtA_17.v md5                                  (five-pattern guard OK):                                      +
                  , then                +                 (                  ). Dis compare (                  ): build_tree
   (8372 / 8372 bytes) and pqdownheap (1260 / 1260) are EQUAL (symbolic) on the AU r2 pin and the 11-15 Both 17b asan-ubsan
   build; __asan_stack_malloc_1 EQUAL (         's compare). port_r4: defl/both/port-bt*.tsv; retarget_r5 over the      AddrAU.
   Hand edits after the port: none. Symbol plus offset only. *)
(*                              (           , symbol plus offset only, comments too;             's                    +           , my copy): 12 absolute address(es) in the comments renamed as the 11-15 Both build's symbol + offset (ELF symbol table, sized symbols only); code unchanged. *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                          2 border Require(s) re-pointed at the twin's D17b/ texts, 9 line(s) changed; nothing else differs *)
(* BOTH (                 , queue rank 27): build_tree on the both image, part 17: gen_bitlen's overflow fix-up,
   phase 2 (the walk down the bit lengths). Template: the ASan D6A/BtA_17.v. Read by me on
                                             e786d02d (build_tree = 11-15 build_tree+0xe20), l.132714-      .
   - the entry, f + 0x13e4 (11-15 compress_block+0x150) .. the level's head f + 0x1414 (11-15 compress_block+0x180): UBSan's two checks on max_length,
     h = 573, 572 (UBSan's index bound), &opt_len and its shadow address from the cell sa + 288; bits is a1
     (max_length, from phase 1's set-up);
   - the level's head: n = bl_count[bits]; 0 -> the latch f + 0x140c (11-15 compress_block+0x178: bits--, the way out f + 0x1544 at
     bits = 0); else the walk's head f + 0x1448 (11-15 compress_block+0x1b4, behind 11-15 compress_block+0x1b0 `mv a5,a3`: a5 = h);
   - one walk step: m = heap[h - 1] (UBSan's checks 11-15 compress_block+0x1b8, 11-15 compress_block+0x1bc); m > max_code: again (11-15 compress_block+0x1e0); else the
     tree's Len: equal to bits -> n--; else opt_len += (bits - Len) * Freq (11-15 compress_block+0x260), Len = bits (11-15 compress_block+0x1a4), n--.
   The kit lines are seat G's (its laid Both/D6A/BtA_2.v 7ca5ebfe); bc_readA, ml_rangeA, nf_in, vclose, blk_finG
   and the compositions are the ASan template's (D6A/BtA_17.v <an 11-15 address>); both copied by
                                   *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtSepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_16.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*            speed (proof only):     step 1, as the placed ASan twin *)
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

Lemma ci_shz17 : forall m1 m X, CI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Proof using HH RNG ds mem ra. exact (BtA_1.ci_shz F mem0 mem S p PBL ds ra sp sa RNG HH). Qed.
Lemma HRSd17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using F HH HLb PBL ds mem mem0 p ra sa sp. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact (bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH)]. Qed.

(* open the invariant, as BtA_1's open_ci, with the layout's disjunctions folded *)
Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shz17 _ _ _ HC HZ) as HSZ; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in HSZ;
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
  let HRSd := fresh "HRSd" in pose proof HRSd17 as HRSd;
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
(* keepZr = keepZ that also keeps the rng footprint facts (the acc hook searches them) *)
Local Ltac is_keepZr T :=
  lazymatch T with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ => idtac
  | _ => is_keepZ T
  end.
Local Ltac keepZr :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_keepZr T then fail else clear H
         end.
(*            speed (proof only): BtTac6a's bt_acc_hook run ONCE in a context cut by keepZr, so each tried rng fact fails
   fast; the old hook (full context) is the fallback, so the hook proves at least what it proved *)
Local Ltac bt_acc_hook_k :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?A, _) =>
      keepZr;
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG _ _ |- _ =>
            eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
            [reflexivity | lia
            | repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end; Z.div_mod_to_equations; lia ] end
      | _ => match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG _ _ |- _ =>
               eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
               [reflexivity | lia | lia] end
      end
  end.
Local Ltac bt_acc_hook_kf := first [ bt_acc_hook_k | bt_acc_hook ].
Local Ltac symexF_acc_hook0 ::= bt_acc_hook_kf.
(*            speed (proof only), hook edition 3: the rng fact is picked by the BASE of the access address first
   (            's BtA_1 order: for a shadow byte the fact whose shadow base occurs in the address, for a client byte the
   fact whose lower bound has the address's base), in a context cut to the Z, apz and rng facts; then any rng fact; the
   earlier hooks stay as the fallback *)
Local Ltac bt2_zbase v := lazymatch v with ?u + _ => bt2_zbase u | ?u - _ => bt2_zbase u | _ => v end.
Local Ltac is_keepZr3 T :=
  lazymatch T with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ => idtac
  | _ => is_keepZ T
  end.
Local Ltac keepZr3 :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_keepZr3 T then fail else clear H
         end.
Local Ltac bt2_div := repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end; Z.div_mod_to_equations; lia.
Local Ltac bt_acc_hook_k3 :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?A, _) =>
      keepZr3;
      lazymatch A with
      | context [?X / 2 ^ 3] =>
          first [ match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (?Y / 2 ^ 3 + _) _ |- _ =>
                    lazymatch X with context [Y] =>
                      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
                      [reflexivity | lia | bt2_div] end end
                | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG _ _ |- _ =>
                    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
                    [reflexivity | lia | bt2_div] end ]
      | _ =>
          let bA := bt2_zbase A in
          first [ match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ?lo _ |- _ =>
                    let bl := bt2_zbase lo in constr_eq bl bA;
                    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
                    [reflexivity | lia | lia] end
                | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG _ _ |- _ =>
                    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
                    [reflexivity | lia | lia] end ]
      end
  end.
Local Ltac bt_acc_hook_k3f := first [ bt_acc_hook_k3 | bt_acc_hook_kf ].
Local Ltac symexF_acc_hook0 ::= bt_acc_hook_k3f.

Local Abbreviation ML := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.sd_max_length t).
Local Abbreviation H1O := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_16.H1O S sa t).
Local Abbreviation GFR := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_12.GFR S sa t).
(* bl_count[i] (the read hook knows the trees' 4-byte strides only) *)
Lemma bc_readA : forall m BC i a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (S + 2976) 2 2 16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get BC) -> 0 <= i < 16 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get BC i < 65536 -> a = S + i * 2 ^ 1 + 2976 ->
  exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) 2 = Some bs /\ bytes_le_to_Z bs = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb BC i.
Proof using sa.
  intros m BC i a Hc Hi Hr ->. unfold pb. rewrite Z.mod_small by exact Hr.
  replace (S + i * 2 ^ 1 + 2976) with (S + 2976 + 2 * i) by lia.
  apply (cells_read_small s6a_segs m (S + 2976) 2 2 16 (arr_get BC) i Hc Hi). cbn. lia.
Qed.
Lemma ml_rangeA : 7 <= ML <= 15.
Proof using. clear - t. destruct t; cbn; unfold MAX_BITS, MAX_BL_BITS; lia. Qed.

Local Ltac nf_in H :=
  let T := type of H in let T' := eval cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF] in T in symex_recast H T'.

(* the side goals over a view of the state (stF): separations, a shadow address's bounds, footprint accesses,
   bl_count's reads *)
Local Ltac vclose :=
  lazymatch goal with
  | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _ |- _ => fail
  | |- _ => bt_nf;
            first [ eapply bc_readA; [eassumption | lia | lia | lia]
                  | bt_vfix; rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia; rewrite ?Z.mod_small by lia;
                    first [ bt_apz_lia | sh_sep | split; bt_div_lia0 | symexF_acc_hook0 ] ]
  end.

Lemma GFR_keep17 : forall m1 m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GB m1 m -> GFR m1 -> GFR m.
Proof using F HH PBL RNG ds mem mem0 p ra sp. exact (BtA_12.GFR_keep F mem0 mem S p PBL ds ra sp sa t RNG HH). Qed.

(* the reads behind an addw (heap[h - 1]): the 32-bit wrap off, then the kit's closer *)
Local Ltac vclose3 :=
  lazymatch goal with
  | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _ |- _ => fail
  | |- _ => bt_nf; rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia; rewrite ?Z.mod_small by lia; bt_side_closer
  end.

(* UBSan's checks in the side goals (never the main goal): the views to the arrays' values, the 32-bit wraps off,
   the comparisons' ifs split, arithmetic *)
Local Ltac ubsq Vh Vd Vf :=
  lazymatch goal with
  | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _ |- _ => fail
  | |- _ => cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; rewrite ?Vh, ?Vd, ?Vf; rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia;
            repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
            first [ lia | cbn; lia | cbn; discriminate | Z.div_mod_to_equations; lia ]
  end.

(* the phase's constant registers (the both image): 572 (UBSan's index bound on h - 1), &opt_len's shadow address,
   &opt_len, &bl_count, the shadow base, sa, &heap, max_code, the tree *)
Definition OB (R : bvmap 5 word) (MC : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 572 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5912) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5912)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2976) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 3008)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw MC /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T.
(* the level's head, f + 0x1414, and the latch, f + 0x140c: bits (a1), h (a3) *)
Definition O3 (R : bvmap 5 word) (MC bits h : Z) : Prop := OB R MC /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw h.
(* the walk's head, f + 0x1448: bits, h (a5), n codes left at this level (a4) *)
Definition I3 (R : bvmap 5 word) (MC bits n h : Z) : Prop :=
  OB R MC /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw h /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n.

Definition OBP : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 572); (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5912)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (6, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5912)); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2976)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3008)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37); (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33)].
Definition O3P : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := OBP ++ [(11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36)].
Definition I3P : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := OBP ++ [(11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38); (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39)].
(* EVar 32 S, 33 T, 34 sa, 35 max_length, 36 h, 37 max_code, 38 bits, 39 n, 40 opt_len *)
Definition VBq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 16); (36%nat, 600); (37%nat, 600); (38%nat, 16);
   (39%nat, 65536); (40%nat, 2 ^ 64)].

Local Ltac oregs HR Hfr := unfold I3, O3, OB; bt_regs_of HR Hfr.
(* a block's end when the invariant carries the arrays' ranges too (U's blk_finG) *)
Local Ltac blk_finG Hms HB HRC HAG MS MP MF HFf ks pure tregs :=
  lazymatch type of Hms with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ split; [bt_ci_tower HB HRC HAG MS MP MF HFf M ks | pure] | tregs ]
  end.

(* the register goals bt_regs_of leaves: the views to the arrays' values, the 32-bit wraps, the shifts' divisions *)
Local Ltac oclose Vh Vd Vf :=
  try (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; rewrite ?Vh, ?Vd, ?Vf; rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia;
       first [ reflexivity | lia | f_equal; lia | f_equal; Z.div_mod_to_equations; lia
             | apply bv_eq; vm_compute; reflexivity ]).
Local Ltac oclose0 :=
  try (rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia;
       first [ reflexivity | lia | f_equal; lia | f_equal; Z.div_mod_to_equations; lia
             | apply bv_eq; vm_compute; reflexivity ]).

Section H2.
Variables (FC HP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (HL HM : Z) (DP BC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (SL MC : Z).
Local Abbreviation W DL OL := (U FC DL HP HL HM DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC i < 65536.
Hypothesis LFC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len FC = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t.
Hypothesis LHP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len HP = 573.
Hypothesis Hmc : 0 <= MC < E.
Hypothesis RBC : forall i, 0 <= i < 16 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get BC i < 65536.
Hypothesis LBC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len BC = 16.

(* the phase's invariant *)
Definition GI2 (m1 m : word -> option byte) (DL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (OL : Z) : Prop :=
  CI m1 m (W DL OL) /\ (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DL i < 65536) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DL = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t
  /\ 0 <= OL < 2 ^ 64.

(* ---------------- the entry, f + 0x13e4 .. f + 0x1414: h = 573, &opt_len and its shadow address ---------------- *)
Definition QO : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1414)).
Definition btCq0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [QO] [].

Lemma q2_entryA : forall regs m1 m DL OL ovf,
  GI2 m1 m DL OL -> GFR m1 -> H1O regs MC ovf ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x13e4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1414)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ O3 R MC ML 573
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [6; 10; 12; 13]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HH HLb HRF Hcf Hmc Hsa Htt mem ra.
  intros regs m1 m DL OL ovf (HC & RDL & LDL & ROL) HG HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (GFR_keep17 m1 m HAG0 HG) as (C344 & C328 & C288 & C336).
  clear HAG0.
  pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsa as Hsa'.
  pose proof Hcf as (Hsp' & _). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in Hsp'.
  assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF.
  pose proof ml_rangeA as Hml.
  pose proof HR0 as ((P10 & P11 & P31 & P12 & P1 & P21 & P27 & P9 & P14 & P24 & P25 & P20) & P26).
  bt_run_open btCq0 VBq 20%nat [false; false] [RVal (EAdd (EVar 32) (ELit 5912))]
      [(14, EVar 35); (9, EVar 34); (27, ELit 2147450880)]
      [S; T; sa; ML; 0; 0; 0; 0; 0] (stF FC DL HP DP BC) RNG.
  6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
  32-34: go_o.
  31: go_k.
  30: go_o.
  25-29: go_k.
  1-24: go_o.
  bt_blk_nomem Hms ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
  all: oclose0.
Qed.

(* ---------------- the level's head, f + 0x1414: n = bl_count[bits]; to the walk when n <> 0 ---------------- *)
Definition QL : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x140c)).
Definition QI : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1448)).
Definition btCq1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [QL; QI] [].

Lemma q2_outerA : forall regs m1 m DL OL bits h,
  GI2 m1 m DL OL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> 1 <= bits <= ML -> 0 <= h <= 573 ->
  O3 regs MC bits h ->
  let n := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get BC bits in
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1414)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if n =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x140c)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1448)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (if n =? 0 then O3 R MC bits h else I3 R MC bits n h)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [14; 15; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HH HLb HRF HRS HS8 Hcf Hmc Hsa Htt LBC RBC mem ra.
  intros regs m1 m DL OL bits h (HC & RDL & LDL & ROL) HZ Hbits Hh HR0.
  open_ci HC HZ.
  pose proof ml_rangeA as Hml.
  pose proof HR0 as ((P10 & P12 & P6 & P21 & P27 & P9 & P20 & P25 & P24) & P11 & P13).
  assert (Vb : pb BC bits = arr_get BC bits)
    by (apply (pb_get BC); [intros q Hq; apply RBC; rewrite <- LBC; exact Hq | rewrite LBC; lia]).
  pose proof (RBC bits ltac:(lia)) as Rb.
  cbv zeta. destruct (Z.eqb_spec (arr_get BC bits) 0) as [Cz|Cz].
  - run_open btCq1 VBq 20%nat [false; false] [RVal (ELit 0); RVal (EApp1 4 (EVar 38))] O3P
        [S; T; 0; ML; h; MC; bits; 0; 0] FC DL HP DP BC.
    6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
    42-43: go_k.
    41: go_o.
    39-40: go_k.
    38: go_o.
    33-37: go_k.
    4-32: go_o.
    3: go_s.
    1-2: go_o.
    all: try vclose.
    all: try ubsq Vb Vb Vb.
    bt_blk_nomem Hms ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
    all: oclose Vb Vb Vb.
  - run_open btCq1 VBq 20%nat [false; true] [RVal (ELit 0); RVal (EApp1 4 (EVar 38))] O3P
        [S; T; 0; ML; h; MC; bits; 0; 0] FC DL HP DP BC.
    6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
    42-43: go_k.
    41: go_o.
    39-40: go_k.
    38: go_o.
    33-37: go_k.
    4-32: go_o.
    3: go_s.
    1-2: go_o.
    all: try vclose.
    all: try ubsq Vb Vb Vb.
    bt_blk_nomem Hms ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
    all: oclose Vb Vb Vb.
Qed.

(* ---------------- the latch, f + 0x140c: bits--, the phase's end at bits = 0 ---------------- *)
Definition QX : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1544)).
Definition btCq2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [QO; QX] [].

Lemma q2_latchA : forall regs m bits h,
  1 <= bits <= ML -> 0 <= h <= 573 -> O3 regs MC bits h ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x140c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if bits - 1 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1544)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1414)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ O3 R MC (bits - 1) h
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using F HH HLb Hmc Hsa Htt PBL ds mem mem0 p ra sp.
  intros regs m bits h Hbits Hh HR0.
  pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsa as Hsa'.
  pose proof ml_rangeA as Hml. pose proof elems_range as He.
  pose proof HR0 as ((P10 & P12 & P6 & P21 & P27 & P9 & P20 & P25 & P24) & P11 & P13).
  destruct (Z.eqb_spec (bits - 1) 0) as [Cb|Cb].
  - bt_run_open btCq2 VBq 10%nat [true] (@nil (option expr)) O3P [S; T; 0; ML; h; MC; bits; 0; 0]
        (stF (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0)) RNG.
    6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
    36: go_k.
    35: go_o.
    30-34: go_k.
    1-29: go_o.
    bt_blk_nomem Hms ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
    all: oclose0.
  - bt_run_open btCq2 VBq 10%nat [false] (@nil (option expr)) O3P [S; T; 0; ML; h; MC; bits; 0; 0]
        (stF (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0)) RNG.
    6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
    36: go_k.
    35: go_o.
    30-34: go_k.
    1-29: go_o.
    bt_blk_nomem Hms ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
    all: oclose0.
Qed.

(* ---------------- one walk step, f + 0x1448: m = heap[--h]; for m <= max_code, Len and opt_len, n-- ---------------- *)
Definition btCq3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [QL; QI] [].

Lemma q2_stepA : forall regs m1 m DL OL bits n h,
  GI2 m1 m DL OL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> 1 <= bits <= ML -> 1 <= h <= 573 -> 1 <= n < 65536 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get HP (h - 1) < 573 ->
  I3 regs MC bits n h ->
  let m_ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get HP (h - 1) in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1448)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if MC <? m_ then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1448)) : word)
                     else if n - 1 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x140c)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1448)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ GI2 m1 m' (if MC <? m_ then DL else if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DL m_ =? bits then DL else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set DL m_ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 bits))
                 (if MC <? m_ then OL else if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DL m_ =? bits then OL
                  else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OL + (bits - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DL m_) * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC m_))
    /\ (if MC <? m_ then I3 R MC bits n (h - 1)
        else if n - 1 =? 0 then O3 R MC bits (h - 1) else I3 R MC bits (n - 1) (h - 1))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 13; 14; 15; 16; 17; 18; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HH HLb HRF HRS HS8 Hcf Hmc Hsa Htt LFC RFC mem ra.
  intros regs m1 m DL OL bits n h (HC & RDL & LDL & ROL) HZ Hbits Hh Hn Rm HR0.
  open_ci HC HZ.
  pose proof ml_rangeA as Hml.
  pose proof HR0 as ((P10 & P12 & P6 & P21 & P27 & P9 & P20 & P25 & P24) & P11 & P15 & P14).
  assert (Vh : hv HP (h - 1) = arr_get HP (h - 1)) by (apply hv_get; lia).
  cbv zeta. set (m_ := arr_get HP (h - 1)) in *.
  destruct (Z.ltb_spec MC m_) as [Cm|Cm].
  - (run_open btCq3 VBq 24%nat [false; false; false; true]
        [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1)))] I3P
        [S; T; 0; ML; h; MC; bits; n; OL] FC DL HP DP BC).
    6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
    45-46: go_s.
    44: go_o.
    43: go_o.
    42: go_k.
    41: go_o.
    36-40: go_k.
    6-35: go_o.
    5: go_s.
    4: go_o.
    3: go_s.
    1-2: go_o.
    4: (try vclose3).
    3: (try vclose3).
    2: (try vclose3).
    1: (try vclose3).
    all: try vclose.
    all: try ubsq Vh Vh Vh.
    exists R, m. split; [exact Hms|].
    split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | split; [exact RDL | split; [exact LDL | exact ROL]]]|].
    split; [oregs HR Hfr | bt_fr_weak Hfr].
    all: oclose Vh Vh Vh.
  - assert (Rm' : 0 <= m_ < tsize t).
    { pose proof tsize_elems as Hte2. pose proof elems_range as He2. lia. }
    assert (Vh' : hv HP (h - 1) = m_) by exact Vh.
    assert (Vd : pb DL m_ = arr_get DL m_)
      by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]).
    assert (Vf : pb FC m_ = arr_get FC m_)
      by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
    assert (Vd' : pb DL (hv HP (h - 1)) = arr_get DL m_) by (rewrite Vh'; exact Vd).
    assert (Vf' : pb FC (hv HP (h - 1)) = arr_get FC m_) by (rewrite Vh'; exact Vf).
    pose proof (RDL m_ Rm') as Rd. pose proof (RFC m_ Rm') as Rf.
    destruct (Z.eqb_spec (arr_get DL m_) bits) as [Ce|Ce]; destruct (Z.eqb_spec (n - 1) 0) as [Cn|Cn].
    + (run_open btCq3 VBq 48%nat [false; false; false; false; false; false; false; true; true]
          [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1))); RVal (ELit 0);
           RVal (EApp1 1 (EApp1 2 (ESub (EVar 36) (ELit 1))))] I3P
          [S; T; 0; ML; h; MC; bits; n; OL] FC DL HP DP BC).
      6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
      56-57: go_k.
      54-55: go_s.
      53: go_o.
      52: go_s.
      51: go_o.
      50: go_o.
      49: go_k.
      48: go_o.
      43-47: go_k.
      12-42: go_o.
      10-11: go_o.
      9: go_o.
      8: go_s.
      6-7: go_o.
      5: go_s.
      4: go_o.
      3: go_s.
      1-2: go_o.
      6: (try vclose3).
      5: (try vclose3).
      4: (try vclose3).
      3: (try vclose3).
      2: (try vclose3).
      1: (try vclose3).
      all: try vclose.
      all: try ubsq Vh' Vd Vf.
      exists R, m. split; [exact Hms|].
      split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | split; [exact RDL | split; [exact LDL | exact ROL]]]|].
      split; [oregs HR Hfr | bt_fr_weak Hfr].
      all: oclose Vh' Vd Vf.
    + (run_open btCq3 VBq 48%nat [false; false; false; false; false; false; false; true; false]
          [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1))); RVal (ELit 0);
           RVal (EApp1 1 (EApp1 2 (ESub (EVar 36) (ELit 1))))] I3P
          [S; T; 0; ML; h; MC; bits; n; OL] FC DL HP DP BC).
      6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
      56-57: go_k.
      54-55: go_s.
      53: go_o.
      52: go_s.
      51: go_o.
      50: go_o.
      49: go_k.
      48: go_o.
      43-47: go_k.
      12-42: go_o.
      9-11: go_o.
      8: go_s.
      6-7: go_o.
      5: go_s.
      4: go_o.
      3: go_s.
      1-2: go_o.
      6: (try vclose3).
      5: (try vclose3).
      4: (try vclose3).
      3: (try vclose3).
      2: (try vclose3).
      1: (try vclose3).
      all: try vclose.
      all: try ubsq Vh' Vd Vf.
      exists R, m. split; [exact Hms|].
      split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | split; [exact RDL | split; [exact LDL | exact ROL]]]|].
      split; [oregs HR Hfr | bt_fr_weak Hfr].
      all: oclose Vh' Vd Vf.
    + (run_open btCq3 VBq 64%nat
          [false; false; false; false; false; false; false; false; false; false; true; true]
          [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1))); RVal (ELit 0);
           RVal (EApp1 1 (EApp1 2 (ESub (EVar 36) (ELit 1)))); RVal (ELit 0); RVal (ELit 0);
           RVal (EApp1 0 (EApp1 2 (ESub (EVar 36) (ELit 1)))); RVal (EVar 40)] I3P
          [S; T; 0; ML; h; MC; bits; n; OL] FC DL HP DP BC).
      6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
      69-77: go_k.
      67-68: go_s.
      66: go_o.
      65: go_k.
      64: go_o.
      63: go_k.
      62: go_s.
      61: go_o.
      60: go_s.
      59: go_o.
      58: go_o.
      57: go_k.
      56: go_o.
      51-55: go_k.
      20-50: go_o.
      19: go_s.
      13-18: go_o.
      10-12: go_o.
      9: go_o.
      8: go_s.
      6-7: go_o.
      5: go_s.
      4: go_o.
      3: go_s.
      1-2: go_o.
      8: (try vclose3).
      7: (try vclose3).
      6: (try vclose3).
      5: (try vclose3).
      4: (try vclose3).
      3: (try vclose3).
      2: (try vclose3).
      1: (try vclose3).
      all: try vclose.
      all: try ubsq Vh' Vd Vf.
      nf_in Hms. rewrite ?Vh, ?Vd, ?Vf in Hms.
      blk_finG Hms HB HRC HAG MS MP MF HFf [KOptW; KDl m_]
        ltac:(split; [intros i Hi; rewrite arr_get_set; destruct (_ && _);
                      [pose proof (wrap16_range bits); lia | apply RDL; exact Hi]
                     | split; [rewrite arr_len_set; exact LDL | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range]])
        ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
      all: try (first [reflexivity | f_equal; lia | f_equal; ring]).
      all: oclose Vh' Vd Vf.
    + (run_open btCq3 VBq 64%nat
          [false; false; false; false; false; false; false; false; false; false; true; false]
          [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1))); RVal (ELit 0);
           RVal (EApp1 1 (EApp1 2 (ESub (EVar 36) (ELit 1)))); RVal (ELit 0); RVal (ELit 0);
           RVal (EApp1 0 (EApp1 2 (ESub (EVar 36) (ELit 1)))); RVal (EVar 40)] I3P
          [S; T; 0; ML; h; MC; bits; n; OL] FC DL HP DP BC).
      6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
      69-77: go_k.
      67-68: go_s.
      66: go_o.
      65: go_k.
      64: go_o.
      63: go_k.
      62: go_s.
      61: go_o.
      60: go_s.
      59: go_o.
      58: go_o.
      57: go_k.
      56: go_o.
      51-55: go_k.
      20-50: go_o.
      19: go_s.
      13-18: go_o.
      10-12: go_o.
      9: go_o.
      8: go_s.
      6-7: go_o.
      5: go_s.
      4: go_o.
      3: go_s.
      1-2: go_o.
      8: (try vclose3).
      7: (try vclose3).
      6: (try vclose3).
      5: (try vclose3).
      4: (try vclose3).
      3: (try vclose3).
      2: (try vclose3).
      1: (try vclose3).
      all: try vclose.
      all: try ubsq Vh' Vd Vf.
      nf_in Hms. rewrite ?Vh, ?Vd, ?Vf in Hms.
      blk_finG Hms HB HRC HAG MS MP MF HFf [KOptW; KDl m_]
        ltac:(split; [intros i Hi; rewrite arr_get_set; destruct (_ && _);
                      [pose proof (wrap16_range bits); lia | apply RDL; exact Hi]
                     | split; [rewrite arr_len_set; exact LDL | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range]])
        ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
      all: try (first [reflexivity | f_equal; lia | f_equal; ring]).
      all: oclose Vh' Vd Vf.
Qed.

(* ---------------- the compositions (U's BuildTree6u_9 i3_loop / h2_loop) ---------------- *)
Definition CLOBQ : list reg := [5; 11; 13; 14; 15; 16; 17; 18; 31]%bv.

Lemma gb3i_ok_SA : forall f X bits n h,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GenBitlenModel.gb3i_ok t MC (Datatypes.S f) X bits n h =
  (if negb (n =? 0) then
     1 <= h <= 573 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.heap_get X (h - 1) < 573
     /\ (let '(X', n', h') := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GenBitlenModel.GB3i t MC X bits n h in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GenBitlenModel.gb3i_ok t MC f X' bits n' h')
   else True).
Proof using. reflexivity. Qed.

Lemma q2_innerA : forall f regs m1 m DL OL bits n h,
  GI2 m1 m DL OL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> 1 <= bits <= ML -> 1 <= n < 65536 -> h <= Z.of_nat f ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GenBitlenModel.gb3i_ok t MC (Datatypes.S f) (W DL OL) bits n h ->
  I3 regs MC bits n h ->
  let '(X', h') := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.gen_bitlen_loop3i (Datatypes.S f) (W DL OL) t MC bits n h in
  exists R m' DL' OL', X' = W DL' OL'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1448)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x140c)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ GI2 m1 m' DL' OL' /\ O3 R MC bits h' /\ 0 <= h' <= 573
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQ = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HH HLb HRF HRS HS8 Hcf Hmc Hsa Htt LFC RFC mem ra.
  induction f as [|f IH]; intros regs m1 m DL OL bits n h HG HZ Hbits Hn Hf HOK HR0.
  - exfalso. rewrite gb3i_ok_SA in HOK.
    replace (negb (n =? 0)) with true in HOK by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia). lia.
  - rewrite GenBitlenModel.GL3i_step. rewrite gb3i_ok_SA in HOK.
    replace (negb (n =? 0)) with true in * by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
    destruct HOK as (Hh & Rm & HOK). rewrite bt_heap_get in Rm.
    rewrite (GenBitlenModel.GB3i_flat t MC ds FC DL HP HL HM DP BC OL SL bits n h) in HOK |- *. cbv zeta in HOK. cbv zeta.
    destruct (q2_stepA regs m1 m DL OL bits n h HG HZ Hbits Hh Hn Rm HR0) as (R1 & m2 & Hms1 & HG1 & HR1 & Hfr1).
    destruct (Z.ltb_spec MC (arr_get HP (h - 1))) as [Cm|Cm].
    + specialize (IH R1 m1 m2 DL OL bits n (h - 1) HG1 HZ Hbits Hn ltac:(lia) HOK HR1).
      destruct (gen_bitlen_loop3i (Datatypes.S f) (W DL OL) t MC bits n (h - 1)) as [X' h'].
      destruct IH as (R2 & m3 & DL' & OL' & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2).
      exists R2, m3, DL', OL'. split; [exact E2|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HG2|]. split; [exact HR2|]. split; [exact Hh2|].
      intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
    + set (DL1 := if arr_get DL (arr_get HP (h - 1)) =? bits then DL
                  else arr_set DL (arr_get HP (h - 1)) (wrap16 bits)) in *.
      set (OL1 := if arr_get DL (arr_get HP (h - 1)) =? bits then OL
                  else wrap64 (OL + (bits - arr_get DL (arr_get HP (h - 1))) * arr_get FC (arr_get HP (h - 1)))) in *.
      assert (EX : (if arr_get DL (arr_get HP (h - 1)) =? bits then (W DL OL, n - 1, h - 1)
                    else (W (arr_set DL (arr_get HP (h - 1)) (wrap16 bits))
                            (wrap64 (OL + (bits - arr_get DL (arr_get HP (h - 1))) * arr_get FC (arr_get HP (h - 1)))),
                          n - 1, h - 1))
                   = (W DL1 OL1, n - 1, h - 1)) by (subst DL1 OL1; destruct (_ =? bits); reflexivity).
      rewrite EX in HOK |- *.
      destruct (Z.eqb_spec (n - 1) 0) as [Cn|Cn].
      * rewrite Cn in *. rewrite GenBitlenModel.GL3i_done.
        exists R1, m2, DL1, OL1. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HG1|].
        split; [exact HR1|]. split; [lia|].
        intros r Hr. apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
      * specialize (IH R1 m1 m2 DL1 OL1 bits (n - 1) (h - 1) HG1 HZ Hbits ltac:(lia) ltac:(lia) HOK HR1).
        destruct (gen_bitlen_loop3i (Datatypes.S f) (W DL1 OL1) t MC bits (n - 1) (h - 1)) as [X' h'].
        destruct IH as (R2 & m3 & DL' & OL' & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2).
        exists R2, m3, DL', OL'. split; [exact E2|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
        split; [exact HG2|]. split; [exact HR2|]. split; [exact Hh2|].
        intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

Lemma q2_loopA : forall f bits regs m1 m DL OL h,
  Z.of_nat f = bits -> GI2 m1 m DL OL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> 1 <= bits <= ML -> 0 <= h <= 573 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GenBitlenModel.gb3_ok t MC f (W DL OL) bits h ->
  O3 regs MC bits h ->
  exists R m' DL' OL' h',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.gen_bitlen_loop3 f (W DL OL) t MC bits h = W DL' OL'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1414)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1544)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ GI2 m1 m' DL' OL' /\ O3 R MC 0 h'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQ = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HH HLb HRF HRS HS8 Hcf Hmc Hsa Htt LBC LFC RBC RFC mem ra.
  induction f as [|f IH]; intros bits regs m1 m DL OL h Hf HG HZ Hbits Hh HOK HR0; [lia|].
  rewrite GenBitlenModel.GL3_step. cbn [gb3_ok] in HOK.
  replace (negb (bits =? 0)) with true in * by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
  rewrite !bt_bl_count_get in HOK |- *.
  destruct HOK as [HOKi HOK].
  pose proof ml_rangeA as Hml. pose proof (RBC bits ltac:(lia)) as Rb.
  destruct (q2_outerA regs m1 m DL OL bits h HG HZ Hbits Hh HR0) as (R1 & Hms1 & HR1 & Hfr1).
  destruct (Z.eqb_spec (arr_get BC bits) 0) as [Cz|Cz].
  - rewrite Cz in *. rewrite GenBitlenModel.GL3i_done in HOK |- *.
    destruct (q2_latchA R1 m bits h Hbits Hh HR1) as (R2 & Hms2 & HR2 & Hfr2).
    destruct (Z.eqb_spec (bits - 1) 0) as [Cb|Cb].
    + replace f with 0%nat by lia. cbn [gen_bitlen_loop3]. rewrite Cb in HR2.
      exists R2, m, DL, OL, h. split; [reflexivity|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HG|]. split; [exact HR2|].
      intros r Hr. rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
    + destruct (IH (bits - 1) R2 m1 m DL OL h ltac:(lia) HG HZ ltac:(lia) Hh HOK HR2)
        as (R3 & m3 & DL' & OL' & h' & E3 & Hms3 & HG3 & HC3 & Hfr3).
      exists R3, m3, DL', OL', h'. split; [exact E3|].
      split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HG3|]. split; [exact HC3|].
      intros r Hr. rewrite (Hfr3 r Hr). rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
  - pose proof (q2_innerA 573 R1 m1 m DL OL bits (arr_get BC bits) h HG HZ Hbits ltac:(lia) ltac:(lia) HOKi HR1) as HI.
    change 574%nat with (Datatypes.S 573) in HOK |- *.
    destruct (gen_bitlen_loop3i (Datatypes.S 573) (W DL OL) t MC bits (arr_get BC bits) h) as [X' h'].
    destruct HI as (R2 & m2 & DL1 & OL1 & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2). subst X'.
    destruct (q2_latchA R2 m2 bits h' Hbits Hh2 HR2) as (R3 & Hms3 & HR3 & Hfr3).
    destruct (Z.eqb_spec (bits - 1) 0) as [Cb|Cb].
    + replace f with 0%nat by lia. cbn [gen_bitlen_loop3]. rewrite Cb in HR3.
      exists R3, m2, DL1, OL1, h'. split; [reflexivity|].
      split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HG2|]. split; [exact HR3|].
      intros r Hr. rewrite (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)), (Hfr2 r Hr).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
    + destruct (IH (bits - 1) R3 m1 m2 DL1 OL1 h' ltac:(lia) HG2 HZ ltac:(lia) Hh2 HOK HR3)
        as (R4 & m4 & DL' & OL' & h'' & E4 & Hms4 & HG4 & HC4 & Hfr4).
      exists R4, m4, DL', OL', h''. split; [exact E4|].
      split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 |
              eapply mstepsF_trans; [exact Hms3 | exact Hms4]]]|].
      split; [exact HG4|]. split; [exact HC4|].
      intros r Hr. rewrite (Hfr4 r Hr), (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)), (Hfr2 r Hr).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

End H2.
End Walk.
End FXG.
