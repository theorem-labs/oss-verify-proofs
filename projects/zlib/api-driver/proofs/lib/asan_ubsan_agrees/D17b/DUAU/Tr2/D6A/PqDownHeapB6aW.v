(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/PqDownHeapB6aW.v by the 11-15 BOTH ROUTE from the unreplayed      
   text D17b/Both/D6A/PqDownHeapB6aW.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                  ):
   build_tree (8372 / 8372 bytes) and pqdownheap (1260 / 1260) are EQUAL (symbolic) on the AU r2 pin and the 11-15 Both 17b
   asan-ubsan build; __asan_stack_malloc_1 EQUAL (         's compare). port_r4: defl/both/port-bt*.tsv; retarget_r5 over the
        AddrAU. Hand edits after the port: none. Symbol plus offset only. *)
(*                                (           , symbol plus offset only, comments too): the one absolute address in the comments (a stale f_pqdownheap value, not the       AddrA's) is dropped; the name stays; code unchanged. *)
(*                                    (                   rule;                      ): the 11-15 decimal values retarget_r5 leaves, by AddrAU names in the placed ASan twin's spellings: 2 x the 11-15 image range. The u16 bounds `< 65536` stay. *)
(*            (shared C5               , rules                ):                                   ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                  2 border Require(s) re-pointed at the twin's D17b/ texts, 18 line(s) changed; nothing else differs *)
(* seat G (           , subagent of           ), the both layer, a NEW text: the WALK of pqdownheap on the both
   image (Both/DUA/AddrA f_pqdownheap; both-patched.dis l.134837-      ), which proves the contract
   Both/D6A/PqDownHeapB6a.pqdownheap_run6aB as it is delivered. The function is build_tree's only callee on this
   image (the ASan image inlines it: D6A/BtA_4 walks the inlined copy; the UBSan image calls it: D6U/BuildTree6u_pq
   and pq2 walk it there). The blocks, as U's: q_proB (the twelve saves, the shadow base re-loaded from its .got
   slot, v = heap[k], j = 2k: the loop's head f + 0x118 or the exit stop f + 0x408), q_hB (the child: sel, through
   smaller(heap[j + 1], heap[j]); to f + 0x244), q_mB (smaller(v, heap[sel]) breaks, else heap[k] = heap[sel] and
   k = sel; to f + 0x118 or f + 0x408), q_xB (heap[k] = v, the twelve re-loads, ret), q_innerB (the fuel loop).
   U's model: BuildTree6u_pq's smal / sel / PQ. The runs' dirs are the branch rows of the filed path tool
               3f31b197 with the cold ranges of the re-made skeleton (g/both/ev/P5-pq-*.tsv); the reads lists are
   written by hand from its FIRST READ rows. What the both code adds to U's: every access of the state is
   shadow-checked (the reads are 0 by the state's shz0); the shadow base comes from the .got slot and the runtime's
   variable (shbase_ok) behind the saves, which lie in HighMem (BTHa's bta_hi); ra is saved and re-loaded. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtSepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require PqDownHeapB6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_pq.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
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
Local Abbreviation U := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.BuildTreeModel.bt_upd ds t).

Hypothesis HH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Let HLb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH F S p PBL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges F S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.call_frame F mem S PB PBL sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 511 <= sa <= sp - 480 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_rI _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_rF _ _ _ _ _ _ _ _ _ _ _ HH.
Let HHI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_hi _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t <= 2904 /\ 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t <= 573 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff_tsize t.

Local Abbreviation GB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.GB S sa).
Local Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation stF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF t).
Local Abbreviation FB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.FB.
Local Abbreviation tsize_elems := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.elems_range t).
Local Abbreviation toff_mod4 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.toff_mod4 t).

Lemma ci_shzB : forall m1 m X, CI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Proof using HH. exact (BtA_1.ci_shz F mem0 mem S p PBL ds ra sp sa RNG HH). Qed.
Lemma HRSdB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HLb. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact (bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH)]. Qed.

(* every tree entry's address is even (UBSan tests the low bit of tree + 4 * node at each access of an entry) *)
Lemma tree_evenB : forall x, 0 <= x -> (S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t + x * 2 ^ 2) mod 2 ^ 1 = 0.
Proof using HS8.
  intros x Hx. pose proof HS8 as H8. pose proof toff_mod4 as H4.
  change (2 ^ 2) with 4. change (2 ^ 1) with 2. clear - H8 H4 Hx. Z.div_mod_to_equations. lia.
Qed.

(* open the invariant, as BtA_2's open_ci, with the layout's disjunctions folded, the image's rng fact and the
   window's place in HighMem *)
Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shzB _ _ _ HC HZ) as HSZ; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in HSZ;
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
  let BH := fresh "BH" in
  assert (BH : 17594333495296 <= sp - 4608) by (pose proof HHI as X; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in X; lia);
  let HAS5 := fresh "HAS5" in assert (HAS5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968) by exact HAS;
  let HAS5' := fresh "HAS5'" in assert (HAS5' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968) by exact HAS;
  let HAF5 := fresh "HAF5" in assert (HAF5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (sp - 4608) 4608) by exact HAF;
  let HRS5 := fresh "HRS5" in assert (HRS5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968) by exact HRS;
  let HRF5 := fresh "HRF5" in assert (HRF5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 4608) 4608) by exact HRF;
  let HRI5 := fresh "HRI5" in assert (HRI5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)) by exact HRI;
  let HRSd := fresh "HRSd" in pose proof HRSdB as HRSd;
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa'.

Local Ltac run C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.

(* q_pack: every Z-arithmetic hypothesis of the context in ONE fact (found by its type), so that a linear side goal
   closes over that fact alone; the whole-context closers stay as the fallback everywhere *)
Local Ltac q_is_ar T :=
  lazymatch T with
  | ?A /\ ?B => q_is_ar A; q_is_ar B
  | ~ ?A => q_is_ar A
  | @eq Z _ _ => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac q_pack :=
  let B0 := fresh "QB" in
  pose proof (mk_bnd _ I) as B0;
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             q_is_ar T;
             match goal with
             | B : bnd_pack ?P |- _ =>
                 lazymatch P with context [T] => fail | _ => idtac end;
                 let B' := fresh "QB" in
                 pose proof (mk_bnd _ (conj H B)) as B'; clear B
             end
         end.
(* a shadow byte of a zero-shadow range reads 0: the range's bounds over the packed fact first *)
Local Ltac q_sh_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + _)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with H : shz0 segs m ?P ?len |- _ => apply (sh0_rd segs m P len x H); clia end
            | match goal with H : StackA.stk_shz0 segs m ?sp ?STK |- _ => apply (stk0_rd segs m sp STK x H); clia end
            | sh_rd ]
  end.
(* an array element's range: over the packed fact, or from the array's range fact with its index goal over the packed
   fact; the text's range closer last *)
Local Ltac q_arr_range :=
  first [ clia
        | match goal with
          | R : forall j, _ -> 0 <= arr_get ?a j < _ |- 0 <= arr_get ?a _ < _ => apply R; clia
          end
        | arr_range_auto ].
(* the read hook: the heap / tree / depth array reads with their index and address goals over the packed fact first *)
Local Ltac q_read_hook :=
  first [ q_sh_rd
        | lazymatch goal with
          | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
              match v with
              | hv ?h ?i =>
                  match goal with H : cells sg m ?P 4 4%nat ?len (arr_get h) |- _ =>
                    eapply (hv_read sg m P len h i a H); [clia | q_arr_range | clia] end
              | pb ?t ?i =>
                  match goal with H : cells sg m ?P 4 2%nat ?len (arr_get t) |- _ =>
                    eapply (pb_read4 sg m P len t i a H); [clia | q_arr_range | clia] end
              | wb ?d ?i =>
                  match goal with H : cells sg m ?P 1 1%nat ?len (arr_get d) |- _ =>
                    eapply (wb_read1 sg m P len d i a H); [clia | q_arr_range | clia] end
              end
          end
        | bt_read_hook ].
Local Ltac symex_read_hook ::= q_read_hook.
(* each access in an rng fact picked by the BASE of its address (a shadow byte: by the divided term), the state's
   shadow range next, any rng fact last; the bounds over the packed fact first *)
Local Ltac q_is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => q_is_arithZ A; q_is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac q_keep_arithZ :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif q_is_arithZ T then fail else clear H
         end.
Local Ltac q_div :=
  first [ match goal with B : bnd_pack _ |- _ => clear - B; unfold bnd_pack in B; Z.div_mod_to_equations; lia end
        | (q_keep_arithZ; repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac q_acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | blia | blia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw ?A, _) =>
      lazymatch A with
      | context [?X / 2 ^ 3] =>
          first [ match goal with H : rng RNG (?Y / 2 ^ 3 + _) _ |- _ =>
                    lazymatch X with context [Y] =>
                      eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | blia | q_div] end end
                | eapply (rng_acc_litZ _ _ _ _ _ _ HRSdB); [reflexivity | blia | q_div]
                | match goal with H : rng RNG _ _ |- _ =>
                    eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | blia | q_div] end ]
      | _ =>
          let bA := zbase A in
          first [ match goal with H : rng RNG ?lo _ |- _ => let bl := zbase lo in constr_eq bl bA; q_acc_by H end
                | match goal with H : rng RNG _ _ |- _ => q_acc_by H end ]
      end
  end.
(* the run with its six side-condition asserts left open (goals 1-6), then closed per conjunct *)
Local Ltac run_open C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    SymSplitF6a.symF_open s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (stF FC DL HP DP BC) F0' RNG
      (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac scmq :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => first [ solve [sep_fast] | bt_side_closer ]
  end.
Local Ltac q_rd := first [ solve [q_sh_rd] | solve [bt_nf; symex_read_auto] ].
Local Ltac q_flag :=
  bt_nf; bt_vfix;
  match goal with B : bnd_pack _ |- _ => clear - B; unfold bnd_pack in B end;
  change (2 ^ 3) with 8 in *; zcond_close.
(* the remaining side conditions: a pointer-overflow bound against the complement of an address; a fact over the
   function environment after its array values are rewritten; a flag test whose comparisons are decided over the packed
   fact (the false outcome first) *)
Local Ltac qclr := match goal with B : bnd_pack _ |- _ => clear - B; unfold bnd_pack in B end.
Local Ltac q_ltb :=
  repeat (cbn [andb orb negb];
          match goal with
          | |- context [?a <? ?b] =>
              first [ rewrite (proj2 (Z.ltb_ge a b)) by lia | rewrite (proj2 (Z.ltb_lt a b)) by lia ]
          end);
  cbn [andb orb negb].
Local Ltac q_flag2 := bt_nf; bt_vfix; qclr; q_ltb; zlit_logic; lia.
Local Ltac q_ar0 :=
  first [ assumption
        | lazymatch goal with
          | |- _ <= Z.lxor _ (-1) mod 2 ^ 64 => bt_nf; bt_vfix; qclr; rewrite lxor_m1_mod64 by lia; lia
          | |- context [stF _ _ _ _ _ _ _] => bt_nf; bt_vfix; first [ assumption | clia ]
          | |- _ => clia
          end
        | q_flag2
        | q_flag ].
Local Ltac q_sh_top := eapply sh_top_bnd; [blia | blia | reflexivity | reflexivity].
Local Ltac q_sto :=
  apply symex_store_ok; [blia | blia | blia |];
  let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
  first [ match goal with W : forall y : word, _ -> ?m y <> None |- ?m' x <> None =>
            apply W; match goal with B : bnd_pack _ |- _ => clear - Hx B; unfold bnd_pack in B; lia end end
        | match goal with W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; lia end ].
Local Ltac go_fastq :=
  lazymatch goal with
  | |- SymSplitF6a.symF_todo 0%nat ?G =>
      lazymatch G with
      | _ \/ _ => first [ solve [unfold SymSplitF6a.symF_todo; sep_fast] | (SymSplitF6a.symF_go; scmq) ]
      | ex _ => first [ solve [unfold SymSplitF6a.symF_todo; q_rd] | (SymSplitF6a.symF_go; scmq) ]
      | _ => first [ solve [unfold SymSplitF6a.symF_todo; q_ar0] | (SymSplitF6a.symF_go; scmq) ]
      end
  | |- SymSplitF6a.symF_todo 2%nat _ =>
      first [ solve [unfold SymSplitF6a.symF_todo; first [ assumption | clia ]] | (SymSplitF6a.symF_go; scmq) ]
  | |- SymSplitF6a.symF_todo 3%nat (forall _, _) =>
      first [ solve [unfold SymSplitF6a.symF_todo; intros; bt_nf;
                     first [apply pb_range | apply hv_range | apply wb_range | (apply Z.mod_pos_bound; blia)]]
            | (SymSplitF6a.symF_go; scmq) ]
  | |- SymSplitF6a.symF_todo 4%nat (0 <= _ / 2 ^ 3 + _ /\ _) =>
      first [ solve [unfold SymSplitF6a.symF_todo; q_sh_top] | (SymSplitF6a.symF_go; scmq) ]
  | |- SymSplitF6a.symF_todo 4%nat ((_ /\ _) /\ _ /\ _) =>
      first [ solve [unfold SymSplitF6a.symF_todo; split; [split; blia | split; [blia | q_sto]]]
            | (SymSplitF6a.symF_go; scmq) ]
  | |- SymSplitF6a.symF_todo 4%nat _ =>
      first [ solve [unfold SymSplitF6a.symF_todo; first [ clia | (split; clia) ]] | (SymSplitF6a.symF_go; scmq) ]
  | |- SymSplitF6a.symF_todo _ _ => SymSplitF6a.symF_go; scmq
  end.

(* a frame cell's own store is found by its address as written; else the store lies apart; the same-address lemma
   by lia is the last resort (BtA_2's tower) *)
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

(* a register that the kit's closer leaves: a shadow address (the division's argument by lia), or a flag of
   UBSan's (compares of known outcome, then literal logic) *)
Local Ltac regfix :=
  try solve [ f_equal; f_equal; f_equal; lia
            | f_equal; bt_nf; bt_vfix;
              rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia;
              repeat (rewrite Z.mod_small by lia);
              ltb_tf; zlit_logic; first [reflexivity | lia] ].

Section Pq.
Variables (FC DL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (HL HM : Z) (DP BC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (OL SL MC : Z).
Local Abbreviation W h := (U FC DL h HL HM DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC i < 65536.
Hypothesis RDP : forall i, 0 <= i < 573 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DP i < 256.
Hypothesis Hhl : 1 <= HL <= 572.
Hypothesis LFC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len FC = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t.
Hypothesis LDP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DP = 573.

(* the call's sp: sa on the fake-frame path, sa - 96 on the real-stack path *)
Variable (SPq : Z).
Hypothesis HSPq : sa - 96 <= SPq <= sa.

Local Abbreviation smal := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.smal FC DP).
Local Abbreviation sel := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.sel FC HL DP).
Local Abbreviation PQ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.PQ t HL).

Local Ltac node h i V R PF PD :=
  assert (R : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t) by (match goal with Hr : PQ h |- _ => apply Hr; lia end);
  assert (V : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreeMem.hv h i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h i) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreeMem.hv_get; lia);
  assert (PF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb FC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h i) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h i))
    by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]);
  assert (PD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb DP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h i) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h i))
    by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).

(* the twelve saves of the prologue (l.134839-      ), by offset from the call's sp: ra, s0 .. s10 of the entry
   registers; the addresses are written as the walk's loads state them *)
Definition PQFB (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SPq + -8) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 1))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SPq + -16) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 8))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SPq + -24) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 9))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SPq + -32) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 18))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SPq + -40) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 19))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SPq + -48) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 20))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SPq + -56) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 21))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SPq + -64) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 22))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SPq + -72) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 23))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SPq + -80) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 24))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SPq + -88) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 25))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SPq + -96) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 26)).

(* a store into the state keeps the saves *)
Lemma PQFB_write : forall m regs0 (a : Z) bs,
  PQFB m regs0 -> S <= a -> a + Z.of_nat (length bs) <= S + 5968 ->
  PQFB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) regs0.
Proof using HLb HSPq Hcf Hsa.
  intros m regs0 a bs HF Ha Hb.
  pose proof Hcf as (Hsp' & _ & _ & HfS & _). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in Hsp', HfS.
  pose proof Hsa as Hsa'. pose proof HSPq as HSPq'. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'.
  unfold PQFB in *.
  repeat match goal with |- _ /\ _ => split end;
    (apply cell_write_other; [ | lia | cbn; lia | lia | lia | cbn; lia ]);
    repeat match type of HF with _ /\ _ => let X := fresh in destruct HF as [X HF]; try exact X end; try exact HF.
Qed.

(* the registers that no trip of the loop changes (l.134851-      ): the shadow base, &heap and its complement,
   &heap_len and its shadow address, v, &depth and its complement, 572, the three flags of UBSan's tests of the
   tree and of &tree[v] (each 1), &tree[v], &depth[v], the shadow address of &tree[v], the tree, sp *)
Definition QBB (R : bvmap 5 word) (v : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 3008) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor (S + 3008) (-1))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5300) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5300) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5308) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor (S + 5308) (-1))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 572 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (T + v * 2 ^ 2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5308 + v)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((T + v * 2 ^ 2) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (SPq - 96).
(* the loop's head, f + 0x118: j, heap_len, k *)
Definition QHB (R : bvmap 5 word) (v j k : Z) : Prop :=
  QBB R v /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw j /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw HL /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw k.
(* behind the selection, f + 0x244: sel, k *)
Definition QMB (R : bvmap 5 word) (v j' k : Z) : Prop :=
  QBB R v /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw j' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw k.
(* the exit stop, f + 0x408: 4 * k', &heap, the shadow base, v, sp *)
Definition QXB (R : bvmap 5 word) (v k' : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (k' * 2 ^ 2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 3008) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (SPq - 96).

Definition QIB : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)).
Definition QSB : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x244)).
Definition QEB : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)).
Definition btCqpB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [QIB; QEB] [].
Definition btCqhB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [QSB] [].
Definition btCqmB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [QIB; QEB] [].
Definition btCqxB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [QIB] [].
(* EVar 32 S, 33 T, 34 j, 35 v, 36 k, 37 HL, 38 the call's sp, 39 sel, 40 .. 51 the twelve saved registers *)
Definition VBqB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 600); (37%nat, 600); (38%nat, 2 ^ 63);
   (39%nat, 600); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64);
   (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64);
   (51%nat, 2 ^ 64)].
Definition PPqpB : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := [(10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32); (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33); (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38)].
Definition PPqbB : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3008)); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3008)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1)));
   (10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5300)); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5300)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (6, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35); (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5308)); (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5308)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1)));
   (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 572); (29, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1);
   (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35) 2)); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5308)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35));
   (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35) 2)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-96)))].
Definition PPqhB : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := PPqbB ++ [(21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37); (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36)].
Definition PPqmB : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := PPqbB ++ [(15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39); (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36)].
Definition PPqxB : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36) 2); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3008)); (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (6, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35);
   (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-96)))].
(* the registers a block may change: the temporaries, the argument registers, and ra, sp, s0 .. s10 (the last
   thirteen come back at the return: pq_runB) *)
Definition CLOBQB : list reg :=
  [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 28; 29; 30; 31]%bv.

(* ---------------- the prologue: f + 0 .. the loop's head (f + 0x118) or the exit stop (f + 0x408) ---------------- *)
(* the prologue's twelve saves: the store-forwarding side goals over the packed fact or the frame window's own
   facts first; the rod / agreement / cell towers with the small context first, the text's towers as the fallback *)
Local Ltac othq HFf :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  lazymatch goal with
  | |- sub_franges _ _ _ => first [ eapply sub_franges_mono; [exact HFf | clia | clia] | bt_oth HFf ]
  | |- _ \/ _ => first [ sep_apz | bt_oth HFf ]
  | |- _ => first [ clia | bt_oth HFf ]
  end.
Local Ltac rod_q HRC MS MP MF :=
  apply (trees_rod_clearA_wr _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              first [ apply MF; match goal with B : bnd_pack _ |- _ => clear - Hx B; unfold bnd_pack in B; lia end
                    | apply MS; lia | apply MP; lia | apply MF; lia ]
            | blia | rewrite ?length_Z_to_le_bytes; cbn; blia ]);
  apply wr_ok_refl.
Local Ltac ag_q HAG :=
  repeat (apply agree_out_wbytes;
          [ | blia | rewrite ?length_Z_to_le_bytes; cbn; blia
            | rewrite ?length_Z_to_le_bytes; unfold BtA_1.GB;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; clia
                    | apply sub_franges_later; apply sub_franges_here; cbn; clia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; clia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; clia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_later;
                      apply sub_franges_here; cbn; clia
                    | apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_later;
                      apply sub_franges_here; cbn; lia ] ]);
  exact HAG.
Local Ltac cell_tower_q :=
  repeat (first [ lazymatch goal with
                  | |- cell _ (wbytes _ (zw ?b) _) ?a _ _ =>
                      constr_eq a b; apply BtA_1.cell_write_same_eqmA;
                      [reflexivity | blia | cbn; blia | first [ reflexivity | f_equal; blia ] ]
                  end
                | apply cell_write_other;
                  [ | clia | cbn; clia | clia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; clia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; clia ] ]);
  first [ assumption | cell_tower ].
Local Ltac pro_fin Hms HB HRC HAG MS MP MF HFf Hfr treg :=
  lazymatch type of Hms with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ bt_ci_tower HB HRC HAG MS MP MF HFf M
                 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.KOther; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.KOther; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.KOther; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.KOther; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.KOther; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.KOther; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.KOther; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.KOther; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.KOther; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.KOther; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.KOther; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.KOther] |];
      split; [ unfold PQFB; repeat split; cell_tower |];
      split; [ treg | bt_fr_weak Hfr ]
  end.

Lemma q_proB_c1 : forall regs m1 m h k,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 -> 1 <= k <= HL ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SPq ->
  (HL < (k * 2)) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if HL <? k * 2 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W h) /\ PQFB m' regs
    /\ (if HL <? k * 2 then QXB R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h k) k else QHB R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h k) (k * 2) k)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h k HC HZ HSB HPQ HLh Hk P10 P11 P12 P2 XC1.
  open_ci HC HZ.
  pose proof HSPq as HSPq'. lazymatch type of AP_FS with apz _ _ S ?n => assert (AP_QS : apz (SPq - 96) 96 S n) by (clear - AP_FS Hsa' HSPq'; unfold apz in *; lia) end. lazymatch type of AP_FP with apz _ _ ?pb ?pbl => assert (AP_QP : apz (SPq - 96) 96 pb pbl) by (clear - AP_FP Hsa' HSPq'; unfold apz in *; lia) end. assert (HAQ : amem_rng (SPq - 96) 96) by (clear - HAF5 Hsa' HSPq'; unfold amem_rng in *; lia). assert (HRQ : rng RNG (SPq - 96) 96) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa' HSPq'; lia).
  destruct (shbase_cells s6a_segs m HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs m (zw (0 + AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs m (zw (0 + AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  node h k Vk Rk PFk PDk.
  pose proof (tree_evenB (arr_get h k) ltac:(lia)) as TEVk.
  destruct (Z.ltb_spec HL (k * 2)) as [Ck|Ck].
  - q_pack.
    run_open btCqpB VBqB 80%nat [false; false; false; false; false; false; true]
              [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0);
               RVal (ELit 0); RVal (EApp1 2 (EVar 36)); RVal (EVar 37)]
              PPqpB [S; T; 0; 0; k; HL; SPq; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL h DP BC.
    6: SymSplitF6a.symF_cut_acc.
    5: SymSplitF6a.symF_cut_sok.
    4: SymSplitF6a.symF_cut_fb.
    3: SymSplitF6a.symF_cut_vb.
    2: SymSplitF6a.symF_cut_pins.
    1: SymSplitF6a.symF_cut_sc.
    101-105: go_fastq.
    87-100: go_fastq.
    83-86: go_fastq.
    79-82: go_fastq.
    47-78: go_fastq.
    1-46: go_fastq.
    lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwdT HB M
      [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther] ltac:(othq HFf) end.
    lazymatch type of Hms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
      lazymatch goal with HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
        exists R, M; split; [exact Hms|]; clear Hms;
        split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity | split; [ | split ] ] | ]
      end end.
    { rod_q HRC MS MP MF. }
    { ag_q HAG. }
    { intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx. }
    split.
    { unfold PQFB. repeat split. 7-12: cell_tower_q. 5-6: cell_tower_q. 3-4: cell_tower_q. 2: cell_tower_q. 1: cell_tower_q. }
    split; [ unfold QXB; repeat split; bt_reg1 HR Hfr; regfix | bt_fr_weak Hfr ].
  - exfalso; clear - Ck XC1; lia.
Qed.

Lemma q_proB_c2 : forall regs m1 m h k,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 -> 1 <= k <= HL ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SPq ->
  ((k * 2) <= HL) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if HL <? k * 2 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W h) /\ PQFB m' regs
    /\ (if HL <? k * 2 then QXB R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h k) k else QHB R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h k) (k * 2) k)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h k HC HZ HSB HPQ HLh Hk P10 P11 P12 P2 XC1.
  open_ci HC HZ.
  pose proof HSPq as HSPq'. lazymatch type of AP_FS with apz _ _ S ?n => assert (AP_QS : apz (SPq - 96) 96 S n) by (clear - AP_FS Hsa' HSPq'; unfold apz in *; lia) end. lazymatch type of AP_FP with apz _ _ ?pb ?pbl => assert (AP_QP : apz (SPq - 96) 96 pb pbl) by (clear - AP_FP Hsa' HSPq'; unfold apz in *; lia) end. assert (HAQ : amem_rng (SPq - 96) 96) by (clear - HAF5 Hsa' HSPq'; unfold amem_rng in *; lia). assert (HRQ : rng RNG (SPq - 96) 96) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa' HSPq'; lia).
  destruct (shbase_cells s6a_segs m HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs m (zw (0 + AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs m (zw (0 + AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  node h k Vk Rk PFk PDk.
  pose proof (tree_evenB (arr_get h k) ltac:(lia)) as TEVk.
  destruct (Z.ltb_spec HL (k * 2)) as [Ck|Ck].
  - exfalso; clear - Ck XC1; lia.
  - q_pack.
    run_open btCqpB VBqB 80%nat [false; false; false; false; false; true]
              [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0);
               RVal (ELit 0); RVal (EApp1 2 (EVar 36)); RVal (EVar 37)]
              PPqpB [S; T; 0; 0; k; HL; SPq; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL h DP BC.
    6: SymSplitF6a.symF_cut_acc.
    5: SymSplitF6a.symF_cut_sok.
    4: SymSplitF6a.symF_cut_fb.
    3: SymSplitF6a.symF_cut_vb.
    2: SymSplitF6a.symF_cut_pins.
    1: SymSplitF6a.symF_cut_sc.
    100-104: go_fastq.
    86-99: go_fastq.
    82-85: go_fastq.
    78-81: go_fastq.
    49-77: go_fastq.
    1-48: go_fastq.
    lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwdT HB M
      [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther] ltac:(othq HFf) end.
    lazymatch type of Hms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
      lazymatch goal with HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
        exists R, M; split; [exact Hms|]; clear Hms;
        split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity | split; [ | split ] ] | ]
      end end.
    { rod_q HRC MS MP MF. }
    { ag_q HAG. }
    { intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx. }
    split.
    { unfold PQFB. repeat split. 7-12: cell_tower_q. 5-6: cell_tower_q. 3-4: cell_tower_q. 2: cell_tower_q. 1: cell_tower_q. }
    split; [ unfold QHB, QBB; repeat split; bt_reg1 HR Hfr; regfix | bt_fr_weak Hfr ].
Qed.

Lemma q_proB : forall regs m1 m h k,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 -> 1 <= k <= HL ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SPq ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if HL <? k * 2 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W h) /\ PQFB m' regs
    /\ (if HL <? k * 2 then QXB R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h k) k else QHB R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h k) (k * 2) k)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h k HC HZ HSB HPQ HLh Hk P10 P11 P12 P2.
  destruct (Z_lt_le_dec HL (k * 2)) as [XC1|XC1].
  { exact (q_proB_c1 regs m1 m h k HC HZ HSB HPQ HLh Hk P10 P11 P12 P2 XC1). }
  { exact (q_proB_c2 regs m1 m h k HC HZ HSB HPQ HLh Hk P10 P11 P12 P2 XC1). }
Qed.

(* ---------------- the selection: f + 0x118 .. f + 0x244, x15 = sel h j ---------------- *)
Local Ltac h_fin Hms HR Hfr :=
  bt_blk_nomem Hms ltac:(split; [unfold QMB, QBB; repeat split; bt_reg1 HR Hfr; regfix | bt_fr_weak Hfr]).

Lemma q_hB_c1 : forall regs m1 m h v j k,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 ->
  QHB regs v j k -> 1 <= k -> j = 2 * k -> j <= HL -> 0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  (j < HL) -> ((arr_get FC (arr_get h (j + 1))) < (arr_get FC (arr_get h j))) ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ QMB R v (sel h j) k
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h v j k HC HZ HPQ HLh HR0 Hk Hjk Hj Hv XC1 XC2.
  open_ci HC HZ.
  pose proof HSPq as HSPq'. lazymatch type of AP_FS with apz _ _ S ?n => assert (AP_QS : apz (SPq - 96) 96 S n) by (clear - AP_FS Hsa' HSPq'; unfold apz in *; lia) end. lazymatch type of AP_FP with apz _ _ ?pb ?pbl => assert (AP_QP : apz (SPq - 96) 96 pb pbl) by (clear - AP_FP Hsa' HSPq'; unfold apz in *; lia) end. assert (HAQ : amem_rng (SPq - 96) 96) by (clear - HAF5 Hsa' HSPq'; unfold amem_rng in *; lia). assert (HRQ : rng RNG (SPq - 96) 96) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa' HSPq'; lia).
  destruct HR0 as ((P5 & P16 & P17 & P10 & P28 & P6 & P31 & P8 & P30 & P29 & P9 & P19 & P12 & P13 & P18 & P11 & P2)
                   & P21 & P22 & P7).
  node h j Vj Rj PFj PDj.
  pose proof (tree_evenB (arr_get h j) ltac:(lia)) as TEVj.
  pose proof (tree_evenB v ltac:(lia)) as TEVv.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.sel.
  destruct (Z.ltb_spec j HL) as [Cj|Cj]; cbn [andb].
  - node h (j + 1) Vj1 Rj1 PFj1 PDj1.
    pose proof (tree_evenB (arr_get h (j + 1)) ltac:(lia)) as TEVj1.
    assert (S2j : stF FC DL h DP BC 2 j = arr_get h j) by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; exact Vj).
    assert (S2j1 : stF FC DL h DP BC 2 (j + 1) = arr_get h (j + 1)) by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; exact Vj1).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.smal.
    destruct (Z.ltb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C1|C1]; cbn [orb].
    + q_pack.
      run_open btCqhB VBqB 90%nat
                [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                 false]
                [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
                 RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
                 RVal (EApp1 0 (EApp1 2 (EVar 34)))]
                PPqhB [S; T; j; v; k; HL; SPq; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL h DP BC.
      6: SymSplitF6a.symF_cut_acc.
      5: SymSplitF6a.symF_cut_sok.
      4: SymSplitF6a.symF_cut_fb.
      3: SymSplitF6a.symF_cut_vb.
      2: SymSplitF6a.symF_cut_pins.
      1: SymSplitF6a.symF_cut_sc.
      101-105: go_fastq.
      82-100: go_fastq.
      23-81: go_fastq.
      15-22: go_fastq.
      8-14: go_fastq.
      1-7: go_fastq.
      h_fin Hms HR Hfr.
    + exfalso; clear - C1 XC2; lia.
  - exfalso; clear - Cj XC1; lia.
Qed.

Lemma q_hB_c2 : forall regs m1 m h v j k,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 ->
  QHB regs v j k -> 1 <= k -> j = 2 * k -> j <= HL -> 0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  (j < HL) -> ((arr_get FC (arr_get h j)) <= (arr_get FC (arr_get h (j + 1)))) -> ((arr_get FC (arr_get h (j + 1))) = (arr_get FC (arr_get h j))) -> ((arr_get DP (arr_get h (j + 1))) <= (arr_get DP (arr_get h j))) ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ QMB R v (sel h j) k
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h v j k HC HZ HPQ HLh HR0 Hk Hjk Hj Hv XC1 XC2 XC3 XC4.
  open_ci HC HZ.
  pose proof HSPq as HSPq'. lazymatch type of AP_FS with apz _ _ S ?n => assert (AP_QS : apz (SPq - 96) 96 S n) by (clear - AP_FS Hsa' HSPq'; unfold apz in *; lia) end. lazymatch type of AP_FP with apz _ _ ?pb ?pbl => assert (AP_QP : apz (SPq - 96) 96 pb pbl) by (clear - AP_FP Hsa' HSPq'; unfold apz in *; lia) end. assert (HAQ : amem_rng (SPq - 96) 96) by (clear - HAF5 Hsa' HSPq'; unfold amem_rng in *; lia). assert (HRQ : rng RNG (SPq - 96) 96) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa' HSPq'; lia).
  destruct HR0 as ((P5 & P16 & P17 & P10 & P28 & P6 & P31 & P8 & P30 & P29 & P9 & P19 & P12 & P13 & P18 & P11 & P2)
                   & P21 & P22 & P7).
  node h j Vj Rj PFj PDj.
  pose proof (tree_evenB (arr_get h j) ltac:(lia)) as TEVj.
  pose proof (tree_evenB v ltac:(lia)) as TEVv.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.sel.
  destruct (Z.ltb_spec j HL) as [Cj|Cj]; cbn [andb].
  - node h (j + 1) Vj1 Rj1 PFj1 PDj1.
    pose proof (tree_evenB (arr_get h (j + 1)) ltac:(lia)) as TEVj1.
    assert (S2j : stF FC DL h DP BC 2 j = arr_get h j) by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; exact Vj).
    assert (S2j1 : stF FC DL h DP BC 2 (j + 1) = arr_get h (j + 1)) by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; exact Vj1).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.smal.
    destruct (Z.ltb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C1|C1]; cbn [orb].
    + exfalso; clear - C1 XC2; lia.
    + destruct (Z.eqb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C2|C2]; cbn [andb].
      * destruct (Z.leb_spec (arr_get DP (arr_get h (j + 1))) (arr_get DP (arr_get h j))) as [C3|C3].
        -- q_pack.
           run_open btCqhB VBqB 110%nat
                     [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                      true; false; false; false; false; false; false; false; true]
                     [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
                      RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
                      RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0);
                      RVal (EApp1 3 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 3 (EApp1 2 (EVar 34)))]
                     PPqhB [S; T; j; v; k; HL; SPq; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL h DP BC.
           6: SymSplitF6a.symF_cut_acc.
           5: SymSplitF6a.symF_cut_sok.
           4: SymSplitF6a.symF_cut_fb.
           3: SymSplitF6a.symF_cut_vb.
           2: SymSplitF6a.symF_cut_pins.
           1: SymSplitF6a.symF_cut_sc.
           121-125: go_fastq.
           117-120: go_fastq.
           105-116: go_fastq.
           35-104: go_fastq.
           28-34: go_fastq.
           15-27: go_fastq.
           8-14: go_fastq.
           1-7: go_fastq.
           h_fin Hms HR Hfr.
        -- exfalso; clear - C3 XC4; lia.
      * exfalso; clear - C2 XC3; lia.
  - exfalso; clear - Cj XC1; lia.
Qed.

Lemma q_hB_c3 : forall regs m1 m h v j k,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 ->
  QHB regs v j k -> 1 <= k -> j = 2 * k -> j <= HL -> 0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  (j < HL) -> ((arr_get FC (arr_get h j)) <= (arr_get FC (arr_get h (j + 1)))) -> ((arr_get FC (arr_get h (j + 1))) = (arr_get FC (arr_get h j))) -> ((arr_get DP (arr_get h (j + 1))) > (arr_get DP (arr_get h j))) ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ QMB R v (sel h j) k
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h v j k HC HZ HPQ HLh HR0 Hk Hjk Hj Hv XC1 XC2 XC3 XC4.
  open_ci HC HZ.
  pose proof HSPq as HSPq'. lazymatch type of AP_FS with apz _ _ S ?n => assert (AP_QS : apz (SPq - 96) 96 S n) by (clear - AP_FS Hsa' HSPq'; unfold apz in *; lia) end. lazymatch type of AP_FP with apz _ _ ?pb ?pbl => assert (AP_QP : apz (SPq - 96) 96 pb pbl) by (clear - AP_FP Hsa' HSPq'; unfold apz in *; lia) end. assert (HAQ : amem_rng (SPq - 96) 96) by (clear - HAF5 Hsa' HSPq'; unfold amem_rng in *; lia). assert (HRQ : rng RNG (SPq - 96) 96) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa' HSPq'; lia).
  destruct HR0 as ((P5 & P16 & P17 & P10 & P28 & P6 & P31 & P8 & P30 & P29 & P9 & P19 & P12 & P13 & P18 & P11 & P2)
                   & P21 & P22 & P7).
  node h j Vj Rj PFj PDj.
  pose proof (tree_evenB (arr_get h j) ltac:(lia)) as TEVj.
  pose proof (tree_evenB v ltac:(lia)) as TEVv.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.sel.
  destruct (Z.ltb_spec j HL) as [Cj|Cj]; cbn [andb].
  - node h (j + 1) Vj1 Rj1 PFj1 PDj1.
    pose proof (tree_evenB (arr_get h (j + 1)) ltac:(lia)) as TEVj1.
    assert (S2j : stF FC DL h DP BC 2 j = arr_get h j) by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; exact Vj).
    assert (S2j1 : stF FC DL h DP BC 2 (j + 1) = arr_get h (j + 1)) by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; exact Vj1).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.smal.
    destruct (Z.ltb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C1|C1]; cbn [orb].
    + exfalso; clear - C1 XC2; lia.
    + destruct (Z.eqb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C2|C2]; cbn [andb].
      * destruct (Z.leb_spec (arr_get DP (arr_get h (j + 1))) (arr_get DP (arr_get h j))) as [C3|C3].
        -- exfalso; clear - C3 XC4; lia.
        -- q_pack.
           run_open btCqhB VBqB 110%nat
                     [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                      true; false; false; false; false; false; false; false; false]
                     [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
                      RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
                      RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0);
                      RVal (EApp1 3 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 3 (EApp1 2 (EVar 34)))]
                     PPqhB [S; T; j; v; k; HL; SPq; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL h DP BC.
           6: SymSplitF6a.symF_cut_acc.
           5: SymSplitF6a.symF_cut_sok.
           4: SymSplitF6a.symF_cut_fb.
           3: SymSplitF6a.symF_cut_vb.
           2: SymSplitF6a.symF_cut_pins.
           1: SymSplitF6a.symF_cut_sc.
           121-125: go_fastq.
           117-120: go_fastq.
           105-116: go_fastq.
           35-104: go_fastq.
           28-34: go_fastq.
           15-27: go_fastq.
           8-14: go_fastq.
           1-7: go_fastq.
           h_fin Hms HR Hfr.
      * exfalso; clear - C2 XC3; lia.
  - exfalso; clear - Cj XC1; lia.
Qed.

Lemma q_hB_c4 : forall regs m1 m h v j k,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 ->
  QHB regs v j k -> 1 <= k -> j = 2 * k -> j <= HL -> 0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  (j < HL) -> ((arr_get FC (arr_get h j)) <= (arr_get FC (arr_get h (j + 1)))) -> ((arr_get FC (arr_get h (j + 1))) <> (arr_get FC (arr_get h j))) ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ QMB R v (sel h j) k
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h v j k HC HZ HPQ HLh HR0 Hk Hjk Hj Hv XC1 XC2 XC3.
  open_ci HC HZ.
  pose proof HSPq as HSPq'. lazymatch type of AP_FS with apz _ _ S ?n => assert (AP_QS : apz (SPq - 96) 96 S n) by (clear - AP_FS Hsa' HSPq'; unfold apz in *; lia) end. lazymatch type of AP_FP with apz _ _ ?pb ?pbl => assert (AP_QP : apz (SPq - 96) 96 pb pbl) by (clear - AP_FP Hsa' HSPq'; unfold apz in *; lia) end. assert (HAQ : amem_rng (SPq - 96) 96) by (clear - HAF5 Hsa' HSPq'; unfold amem_rng in *; lia). assert (HRQ : rng RNG (SPq - 96) 96) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa' HSPq'; lia).
  destruct HR0 as ((P5 & P16 & P17 & P10 & P28 & P6 & P31 & P8 & P30 & P29 & P9 & P19 & P12 & P13 & P18 & P11 & P2)
                   & P21 & P22 & P7).
  node h j Vj Rj PFj PDj.
  pose proof (tree_evenB (arr_get h j) ltac:(lia)) as TEVj.
  pose proof (tree_evenB v ltac:(lia)) as TEVv.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.sel.
  destruct (Z.ltb_spec j HL) as [Cj|Cj]; cbn [andb].
  - node h (j + 1) Vj1 Rj1 PFj1 PDj1.
    pose proof (tree_evenB (arr_get h (j + 1)) ltac:(lia)) as TEVj1.
    assert (S2j : stF FC DL h DP BC 2 j = arr_get h j) by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; exact Vj).
    assert (S2j1 : stF FC DL h DP BC 2 (j + 1) = arr_get h (j + 1)) by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; exact Vj1).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.smal.
    destruct (Z.ltb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C1|C1]; cbn [orb].
    + exfalso; clear - C1 XC2; lia.
    + destruct (Z.eqb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C2|C2]; cbn [andb].
      * exfalso; clear - C2 XC3; lia.
      * q_pack.
        run_open btCqhB VBqB 90%nat
                  [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                   true; true]
                  [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
                   RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
                   RVal (EApp1 0 (EApp1 2 (EVar 34)))]
                  PPqhB [S; T; j; v; k; HL; SPq; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL h DP BC.
        6: SymSplitF6a.symF_cut_acc.
        5: SymSplitF6a.symF_cut_sok.
        4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb.
        2: SymSplitF6a.symF_cut_pins.
        1: SymSplitF6a.symF_cut_sc.
        102-106: go_fastq.
        97-101: go_fastq.
        59-96: go_fastq.
        23-58: go_fastq.
        17-22: go_fastq.
        10-16: go_fastq.
        1-9: go_fastq.
        h_fin Hms HR Hfr.
  - exfalso; clear - Cj XC1; lia.
Qed.

Lemma q_hB_c5 : forall regs m1 m h v j k,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 ->
  QHB regs v j k -> 1 <= k -> j = 2 * k -> j <= HL -> 0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  (HL <= j) ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ QMB R v (sel h j) k
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h v j k HC HZ HPQ HLh HR0 Hk Hjk Hj Hv XC1.
  open_ci HC HZ.
  pose proof HSPq as HSPq'. lazymatch type of AP_FS with apz _ _ S ?n => assert (AP_QS : apz (SPq - 96) 96 S n) by (clear - AP_FS Hsa' HSPq'; unfold apz in *; lia) end. lazymatch type of AP_FP with apz _ _ ?pb ?pbl => assert (AP_QP : apz (SPq - 96) 96 pb pbl) by (clear - AP_FP Hsa' HSPq'; unfold apz in *; lia) end. assert (HAQ : amem_rng (SPq - 96) 96) by (clear - HAF5 Hsa' HSPq'; unfold amem_rng in *; lia). assert (HRQ : rng RNG (SPq - 96) 96) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa' HSPq'; lia).
  destruct HR0 as ((P5 & P16 & P17 & P10 & P28 & P6 & P31 & P8 & P30 & P29 & P9 & P19 & P12 & P13 & P18 & P11 & P2)
                   & P21 & P22 & P7).
  node h j Vj Rj PFj PDj.
  pose proof (tree_evenB (arr_get h j) ltac:(lia)) as TEVj.
  pose proof (tree_evenB v ltac:(lia)) as TEVv.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.sel.
  destruct (Z.ltb_spec j HL) as [Cj|Cj]; cbn [andb].
  - exfalso; clear - Cj XC1; lia.
  - q_pack.
    run_open btCqhB VBqB 20%nat [true] (@nil (option expr)) PPqhB
              [S; T; j; v; k; HL; SPq; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL h DP BC.
    6: SymSplitF6a.symF_cut_acc.
    5: SymSplitF6a.symF_cut_sok.
    4: SymSplitF6a.symF_cut_fb.
    3: SymSplitF6a.symF_cut_vb.
    2: SymSplitF6a.symF_cut_pins.
    1: SymSplitF6a.symF_cut_sc.
    1-68: go_fastq.
    h_fin Hms HR Hfr.
Qed.

Lemma q_hB : forall regs m1 m h v j k,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 ->
  QHB regs v j k -> 1 <= k -> j = 2 * k -> j <= HL -> 0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ QMB R v (sel h j) k
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h v j k HC HZ HPQ HLh HR0 Hk Hjk Hj Hv.
  destruct (Z_lt_le_dec j HL) as [XC1|XC1].
  { destruct (Z_lt_le_dec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [XC2|XC2].
    { exact (q_hB_c1 regs m1 m h v j k HC HZ HPQ HLh HR0 Hk Hjk Hj Hv XC1 XC2). }
    { destruct (Z.eq_dec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [XC3|XC3].
      { destruct (Z_le_gt_dec (arr_get DP (arr_get h (j + 1))) (arr_get DP (arr_get h j))) as [XC4|XC4].
        { exact (q_hB_c2 regs m1 m h v j k HC HZ HPQ HLh HR0 Hk Hjk Hj Hv XC1 XC2 XC3 XC4). }
        { exact (q_hB_c3 regs m1 m h v j k HC HZ HPQ HLh HR0 Hk Hjk Hj Hv XC1 XC2 XC3 XC4). } }
      { exact (q_hB_c4 regs m1 m h v j k HC HZ HPQ HLh HR0 Hk Hjk Hj Hv XC1 XC2 XC3). } } }
  { exact (q_hB_c5 regs m1 m h v j k HC HZ HPQ HLh HR0 Hk Hjk Hj Hv XC1). }
Qed.

(* ---------------- the test and the move: f + 0x244 .. the loop's head or the exit stop ---------------- *)
Local Ltac ceqm := first [ reflexivity | f_equal; bt_nf; bt_vfix; first [reflexivity | lia] ].

(* a break: the memory stays *)
Local Ltac m_brk Hms HR Hfr HB HRC HAG MF HF :=
  lazymatch type of Hms with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] |];
      split; [ exact HF |];
      split; [ unfold QXB; repeat split; bt_reg1 HR Hfr; regfix | bt_fr_weak Hfr ]
  end.
(* a move: heap[k] = heap[sel] *)
Local Ltac m_mov k Hms Hfr HB HRC HAG MS MP MF HFf HF treg :=
  lazymatch type of Hms with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
      br_fwdT HB M [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.KHeap k] ltac:(bt_oth HFf);
      lazymatch goal with
      | HB2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_eqst; [exact HB2|]; clear HB2; st_eqT; ceqm
                          | split; [ bt_rod_tower HRC MS MP MF
                                   | split; [ bt_ag_tower HAG
                                            | intros x Hx; repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows); apply MF; exact Hx ] ] ] |];
          split; [ apply PQFB_write; [exact HF | lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia] |];
          split; [ treg | bt_fr_weak Hfr ]
      end
  end.

Lemma q_mB_c1 : forall regs m1 m h v j' k regs0,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 -> PQFB m regs0 ->
  QMB regs v j' k -> 1 <= k < j' -> j' <= HL -> 0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  ((arr_get FC v) < (arr_get FC (arr_get h j'))) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)
                     else if 2 * j' <=? HL then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then h else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j')))
    /\ PQFB m' regs0
    /\ (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then QXB R v k
        else if 2 * j' <=? HL then QHB R v (2 * j') j' else QXB R v j')
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h v j' k regs0 HC HZ HPQ HLh HF HR0 Hk Hj Hv XC1.
  open_ci HC HZ.
  pose proof HSPq as HSPq'. lazymatch type of AP_FS with apz _ _ S ?n => assert (AP_QS : apz (SPq - 96) 96 S n) by (clear - AP_FS Hsa' HSPq'; unfold apz in *; lia) end. lazymatch type of AP_FP with apz _ _ ?pb ?pbl => assert (AP_QP : apz (SPq - 96) 96 pb pbl) by (clear - AP_FP Hsa' HSPq'; unfold apz in *; lia) end. assert (HAQ : amem_rng (SPq - 96) 96) by (clear - HAF5 Hsa' HSPq'; unfold amem_rng in *; lia). assert (HRQ : rng RNG (SPq - 96) 96) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa' HSPq'; lia).
  destruct HR0 as ((P5 & P16 & P17 & P10 & P28 & P6 & P31 & P8 & P30 & P29 & P9 & P19 & P12 & P13 & P18 & P11 & P2)
                   & P15 & P7).
  node h j' Vj Rj PFj PDj.
  pose proof (tree_evenB (arr_get h j') ltac:(lia)) as TEVj.
  pose proof (tree_evenB v ltac:(lia)) as TEVv.
  assert (S2j : stF FC DL h DP BC 2 j' = arr_get h j') by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; exact Vj).
  assert (PFv : pb FC v = arr_get FC v)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PDv : wb DP v = arr_get DP v)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.smal.
  destruct (Z.ltb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C1|C1]; cbn [orb].
  - (* Freq v < Freq w: break *)
    q_pack.
    run_open btCqmB VBqB 60%nat
              [false; false; false; false; false; false; false; false; false; false; true; false]
              [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 39)); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EVar 39)))]
              PPqmB [S; T; 0; v; k; HL; SPq; j'; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL h DP BC.
    6: SymSplitF6a.symF_cut_acc.
    5: SymSplitF6a.symF_cut_sok.
    4: SymSplitF6a.symF_cut_fb.
    3: SymSplitF6a.symF_cut_vb.
    2: SymSplitF6a.symF_cut_pins.
    1: SymSplitF6a.symF_cut_sc.
    86-96: go_fastq.
    13-85: go_fastq.
    1-12: go_fastq.
    m_brk Hms HR Hfr HB HRC HAG MF HF.
  - exfalso; clear - C1 XC1; lia.
Qed.

Lemma q_mB_c2 : forall regs m1 m h v j' k regs0,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 -> PQFB m regs0 ->
  QMB regs v j' k -> 1 <= k < j' -> j' <= HL -> 0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  ((arr_get FC (arr_get h j')) <= (arr_get FC v)) -> ((arr_get FC v) = (arr_get FC (arr_get h j'))) -> ((arr_get DP v) <= (arr_get DP (arr_get h j'))) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)
                     else if 2 * j' <=? HL then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then h else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j')))
    /\ PQFB m' regs0
    /\ (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then QXB R v k
        else if 2 * j' <=? HL then QHB R v (2 * j') j' else QXB R v j')
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h v j' k regs0 HC HZ HPQ HLh HF HR0 Hk Hj Hv XC1 XC2 XC3.
  open_ci HC HZ.
  pose proof HSPq as HSPq'. lazymatch type of AP_FS with apz _ _ S ?n => assert (AP_QS : apz (SPq - 96) 96 S n) by (clear - AP_FS Hsa' HSPq'; unfold apz in *; lia) end. lazymatch type of AP_FP with apz _ _ ?pb ?pbl => assert (AP_QP : apz (SPq - 96) 96 pb pbl) by (clear - AP_FP Hsa' HSPq'; unfold apz in *; lia) end. assert (HAQ : amem_rng (SPq - 96) 96) by (clear - HAF5 Hsa' HSPq'; unfold amem_rng in *; lia). assert (HRQ : rng RNG (SPq - 96) 96) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa' HSPq'; lia).
  destruct HR0 as ((P5 & P16 & P17 & P10 & P28 & P6 & P31 & P8 & P30 & P29 & P9 & P19 & P12 & P13 & P18 & P11 & P2)
                   & P15 & P7).
  node h j' Vj Rj PFj PDj.
  pose proof (tree_evenB (arr_get h j') ltac:(lia)) as TEVj.
  pose proof (tree_evenB v ltac:(lia)) as TEVv.
  assert (S2j : stF FC DL h DP BC 2 j' = arr_get h j') by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; exact Vj).
  assert (PFv : pb FC v = arr_get FC v)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PDv : wb DP v = arr_get DP v)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.smal.
  destruct (Z.ltb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C1|C1]; cbn [orb].
  - exfalso; clear - C1 XC1; lia.
  - destruct (Z.eqb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C2|C2]; cbn [andb].
    + destruct (Z.leb_spec (arr_get DP v) (arr_get DP (arr_get h j'))) as [C3|C3].
      * (* equal Freq, depth v <= depth w: break *)
        q_pack.
        run_open btCqmB VBqB 80%nat
                  [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                   false; false; false; false; true; true]
                  [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 39)); RVal (ELit 0);
                   RVal (EApp1 0 (EApp1 2 (EVar 39))); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35));
                   RVal (EApp1 3 (EApp1 2 (EVar 39)))]
                  PPqmB [S; T; 0; v; k; HL; SPq; j'; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL h DP BC.
        6: SymSplitF6a.symF_cut_acc.
        5: SymSplitF6a.symF_cut_sok.
        4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb.
        2: SymSplitF6a.symF_cut_pins.
        1: SymSplitF6a.symF_cut_sc.
        109-116: go_fastq.
        76-108: go_fastq.
        22-75: go_fastq.
        1-21: go_fastq.
        m_brk Hms HR Hfr HB HRC HAG MF HF.
      * exfalso; clear - C3 XC3; lia.
    + exfalso; clear - C2 XC2; lia.
Qed.

Lemma q_mB_c3 : forall regs m1 m h v j' k regs0,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 -> PQFB m regs0 ->
  QMB regs v j' k -> 1 <= k < j' -> j' <= HL -> 0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  ((arr_get FC (arr_get h j')) <= (arr_get FC v)) -> ((arr_get FC v) = (arr_get FC (arr_get h j'))) -> ((arr_get DP v) > (arr_get DP (arr_get h j'))) -> ((2 * j') <= HL) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)
                     else if 2 * j' <=? HL then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then h else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j')))
    /\ PQFB m' regs0
    /\ (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then QXB R v k
        else if 2 * j' <=? HL then QHB R v (2 * j') j' else QXB R v j')
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h v j' k regs0 HC HZ HPQ HLh HF HR0 Hk Hj Hv XC1 XC2 XC3 XC4.
  open_ci HC HZ.
  pose proof HSPq as HSPq'. lazymatch type of AP_FS with apz _ _ S ?n => assert (AP_QS : apz (SPq - 96) 96 S n) by (clear - AP_FS Hsa' HSPq'; unfold apz in *; lia) end. lazymatch type of AP_FP with apz _ _ ?pb ?pbl => assert (AP_QP : apz (SPq - 96) 96 pb pbl) by (clear - AP_FP Hsa' HSPq'; unfold apz in *; lia) end. assert (HAQ : amem_rng (SPq - 96) 96) by (clear - HAF5 Hsa' HSPq'; unfold amem_rng in *; lia). assert (HRQ : rng RNG (SPq - 96) 96) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa' HSPq'; lia).
  destruct HR0 as ((P5 & P16 & P17 & P10 & P28 & P6 & P31 & P8 & P30 & P29 & P9 & P19 & P12 & P13 & P18 & P11 & P2)
                   & P15 & P7).
  node h j' Vj Rj PFj PDj.
  pose proof (tree_evenB (arr_get h j') ltac:(lia)) as TEVj.
  pose proof (tree_evenB v ltac:(lia)) as TEVv.
  assert (S2j : stF FC DL h DP BC 2 j' = arr_get h j') by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; exact Vj).
  assert (PFv : pb FC v = arr_get FC v)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PDv : wb DP v = arr_get DP v)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.smal.
  destruct (Z.ltb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C1|C1]; cbn [orb].
  - exfalso; clear - C1 XC1; lia.
  - destruct (Z.eqb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C2|C2]; cbn [andb].
    + destruct (Z.leb_spec (arr_get DP v) (arr_get DP (arr_get h j'))) as [C3|C3].
      * exfalso; clear - C3 XC3; lia.
      * (* equal Freq, depth v > depth w: move *)
        destruct (Z.leb_spec (2 * j') HL) as [C4|C4].
        -- q_pack.
           run_open btCqmB VBqB 100%nat
                     [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                      false; false; false; false; false; false; false; false; true]
                     [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 39)); RVal (ELit 0);
                      RVal (EApp1 0 (EApp1 2 (EVar 39))); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35));
                      RVal (EApp1 3 (EApp1 2 (EVar 39))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37)]
                     PPqmB [S; T; 0; v; k; HL; SPq; j'; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL h DP BC.
           6: SymSplitF6a.symF_cut_acc.
           5: SymSplitF6a.symF_cut_sok.
           4: SymSplitF6a.symF_cut_fb.
           3: SymSplitF6a.symF_cut_vb.
           2: SymSplitF6a.symF_cut_pins.
           1: SymSplitF6a.symF_cut_sc.
           127-133: go_fastq.
           121-126: go_fastq.
           96-120: go_fastq.
           29-95: go_fastq.
           13-28: go_fastq.
           1-12: go_fastq.
           m_mov k Hms Hfr HB HRC HAG MS MP MF HFf HF ltac:(unfold QHB, QBB; repeat split; bt_reg1 HR Hfr; regfix).
        -- exfalso; clear - C4 XC4; lia.
    + exfalso; clear - C2 XC2; lia.
Qed.

Lemma q_mB_c4 : forall regs m1 m h v j' k regs0,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 -> PQFB m regs0 ->
  QMB regs v j' k -> 1 <= k < j' -> j' <= HL -> 0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  ((arr_get FC (arr_get h j')) <= (arr_get FC v)) -> ((arr_get FC v) = (arr_get FC (arr_get h j'))) -> ((arr_get DP v) > (arr_get DP (arr_get h j'))) -> ((2 * j') > HL) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)
                     else if 2 * j' <=? HL then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then h else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j')))
    /\ PQFB m' regs0
    /\ (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then QXB R v k
        else if 2 * j' <=? HL then QHB R v (2 * j') j' else QXB R v j')
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h v j' k regs0 HC HZ HPQ HLh HF HR0 Hk Hj Hv XC1 XC2 XC3 XC4.
  open_ci HC HZ.
  pose proof HSPq as HSPq'. lazymatch type of AP_FS with apz _ _ S ?n => assert (AP_QS : apz (SPq - 96) 96 S n) by (clear - AP_FS Hsa' HSPq'; unfold apz in *; lia) end. lazymatch type of AP_FP with apz _ _ ?pb ?pbl => assert (AP_QP : apz (SPq - 96) 96 pb pbl) by (clear - AP_FP Hsa' HSPq'; unfold apz in *; lia) end. assert (HAQ : amem_rng (SPq - 96) 96) by (clear - HAF5 Hsa' HSPq'; unfold amem_rng in *; lia). assert (HRQ : rng RNG (SPq - 96) 96) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa' HSPq'; lia).
  destruct HR0 as ((P5 & P16 & P17 & P10 & P28 & P6 & P31 & P8 & P30 & P29 & P9 & P19 & P12 & P13 & P18 & P11 & P2)
                   & P15 & P7).
  node h j' Vj Rj PFj PDj.
  pose proof (tree_evenB (arr_get h j') ltac:(lia)) as TEVj.
  pose proof (tree_evenB v ltac:(lia)) as TEVv.
  assert (S2j : stF FC DL h DP BC 2 j' = arr_get h j') by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; exact Vj).
  assert (PFv : pb FC v = arr_get FC v)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PDv : wb DP v = arr_get DP v)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.smal.
  destruct (Z.ltb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C1|C1]; cbn [orb].
  - exfalso; clear - C1 XC1; lia.
  - destruct (Z.eqb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C2|C2]; cbn [andb].
    + destruct (Z.leb_spec (arr_get DP v) (arr_get DP (arr_get h j'))) as [C3|C3].
      * exfalso; clear - C3 XC3; lia.
      * (* equal Freq, depth v > depth w: move *)
        destruct (Z.leb_spec (2 * j') HL) as [C4|C4].
        -- exfalso; clear - C4 XC4; lia.
        -- q_pack.
           run_open btCqmB VBqB 100%nat
                     [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                      false; false; false; false; false; false; false; false; false; false]
                     [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 39)); RVal (ELit 0);
                      RVal (EApp1 0 (EApp1 2 (EVar 39))); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35));
                      RVal (EApp1 3 (EApp1 2 (EVar 39))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37)]
                     PPqmB [S; T; 0; v; k; HL; SPq; j'; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL h DP BC.
           6: SymSplitF6a.symF_cut_acc.
           5: SymSplitF6a.symF_cut_sok.
           4: SymSplitF6a.symF_cut_fb.
           3: SymSplitF6a.symF_cut_vb.
           2: SymSplitF6a.symF_cut_pins.
           1: SymSplitF6a.symF_cut_sc.
           128-134: go_fastq.
           122-127: go_fastq.
           99-121: go_fastq.
           29-98: go_fastq.
           13-28: go_fastq.
           1-12: go_fastq.
           m_mov k Hms Hfr HB HRC HAG MS MP MF HFf HF ltac:(unfold QXB; repeat split; bt_reg1 HR Hfr; regfix).
    + exfalso; clear - C2 XC2; lia.
Qed.

Lemma q_mB_c5 : forall regs m1 m h v j' k regs0,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 -> PQFB m regs0 ->
  QMB regs v j' k -> 1 <= k < j' -> j' <= HL -> 0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  ((arr_get FC (arr_get h j')) <= (arr_get FC v)) -> ((arr_get FC v) <> (arr_get FC (arr_get h j'))) -> ((2 * j') <= HL) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)
                     else if 2 * j' <=? HL then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then h else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j')))
    /\ PQFB m' regs0
    /\ (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then QXB R v k
        else if 2 * j' <=? HL then QHB R v (2 * j') j' else QXB R v j')
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h v j' k regs0 HC HZ HPQ HLh HF HR0 Hk Hj Hv XC1 XC2 XC5.
  open_ci HC HZ.
  pose proof HSPq as HSPq'. lazymatch type of AP_FS with apz _ _ S ?n => assert (AP_QS : apz (SPq - 96) 96 S n) by (clear - AP_FS Hsa' HSPq'; unfold apz in *; lia) end. lazymatch type of AP_FP with apz _ _ ?pb ?pbl => assert (AP_QP : apz (SPq - 96) 96 pb pbl) by (clear - AP_FP Hsa' HSPq'; unfold apz in *; lia) end. assert (HAQ : amem_rng (SPq - 96) 96) by (clear - HAF5 Hsa' HSPq'; unfold amem_rng in *; lia). assert (HRQ : rng RNG (SPq - 96) 96) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa' HSPq'; lia).
  destruct HR0 as ((P5 & P16 & P17 & P10 & P28 & P6 & P31 & P8 & P30 & P29 & P9 & P19 & P12 & P13 & P18 & P11 & P2)
                   & P15 & P7).
  node h j' Vj Rj PFj PDj.
  pose proof (tree_evenB (arr_get h j') ltac:(lia)) as TEVj.
  pose proof (tree_evenB v ltac:(lia)) as TEVv.
  assert (S2j : stF FC DL h DP BC 2 j' = arr_get h j') by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; exact Vj).
  assert (PFv : pb FC v = arr_get FC v)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PDv : wb DP v = arr_get DP v)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.smal.
  destruct (Z.ltb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C1|C1]; cbn [orb].
  - exfalso; clear - C1 XC1; lia.
  - destruct (Z.eqb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C2|C2]; cbn [andb].
    + exfalso; clear - C2 XC2; lia.
    + (* Freq v > Freq w: move *)
      destruct (Z.leb_spec (2 * j') HL) as [C4|C4].
      * q_pack.
        run_open btCqmB VBqB 80%nat
                  [false; false; false; false; false; false; false; false; false; false; false; true; false; false;
                   false; true]
                  [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 39)); RVal (ELit 0);
                   RVal (EApp1 0 (EApp1 2 (EVar 39))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37)]
                  PPqmB [S; T; 0; v; k; HL; SPq; j'; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL h DP BC.
        6: SymSplitF6a.symF_cut_acc.
        5: SymSplitF6a.symF_cut_sok.
        4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb.
        2: SymSplitF6a.symF_cut_pins.
        1: SymSplitF6a.symF_cut_sc.
        108-114: go_fastq.
        101-107: go_fastq.
        55-100: go_fastq.
        13-54: go_fastq.
        1-12: go_fastq.
        m_mov k Hms Hfr HB HRC HAG MS MP MF HFf HF ltac:(unfold QHB, QBB; repeat split; bt_reg1 HR Hfr; regfix).
      * exfalso; clear - C4 XC5; lia.
Qed.

Lemma q_mB_c6 : forall regs m1 m h v j' k regs0,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 -> PQFB m regs0 ->
  QMB regs v j' k -> 1 <= k < j' -> j' <= HL -> 0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  ((arr_get FC (arr_get h j')) <= (arr_get FC v)) -> ((arr_get FC v) <> (arr_get FC (arr_get h j'))) -> ((2 * j') > HL) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)
                     else if 2 * j' <=? HL then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then h else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j')))
    /\ PQFB m' regs0
    /\ (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then QXB R v k
        else if 2 * j' <=? HL then QHB R v (2 * j') j' else QXB R v j')
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h v j' k regs0 HC HZ HPQ HLh HF HR0 Hk Hj Hv XC1 XC2 XC5.
  open_ci HC HZ.
  pose proof HSPq as HSPq'. lazymatch type of AP_FS with apz _ _ S ?n => assert (AP_QS : apz (SPq - 96) 96 S n) by (clear - AP_FS Hsa' HSPq'; unfold apz in *; lia) end. lazymatch type of AP_FP with apz _ _ ?pb ?pbl => assert (AP_QP : apz (SPq - 96) 96 pb pbl) by (clear - AP_FP Hsa' HSPq'; unfold apz in *; lia) end. assert (HAQ : amem_rng (SPq - 96) 96) by (clear - HAF5 Hsa' HSPq'; unfold amem_rng in *; lia). assert (HRQ : rng RNG (SPq - 96) 96) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa' HSPq'; lia).
  destruct HR0 as ((P5 & P16 & P17 & P10 & P28 & P6 & P31 & P8 & P30 & P29 & P9 & P19 & P12 & P13 & P18 & P11 & P2)
                   & P15 & P7).
  node h j' Vj Rj PFj PDj.
  pose proof (tree_evenB (arr_get h j') ltac:(lia)) as TEVj.
  pose proof (tree_evenB v ltac:(lia)) as TEVv.
  assert (S2j : stF FC DL h DP BC 2 j' = arr_get h j') by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; exact Vj).
  assert (PFv : pb FC v = arr_get FC v)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PDv : wb DP v = arr_get DP v)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.smal.
  destruct (Z.ltb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C1|C1]; cbn [orb].
  - exfalso; clear - C1 XC1; lia.
  - destruct (Z.eqb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C2|C2]; cbn [andb].
    + exfalso; clear - C2 XC2; lia.
    + (* Freq v > Freq w: move *)
      destruct (Z.leb_spec (2 * j') HL) as [C4|C4].
      * exfalso; clear - C4 XC5; lia.
      * q_pack.
        run_open btCqmB VBqB 80%nat
                  [false; false; false; false; false; false; false; false; false; false; false; true; false; false;
                   false; false; false]
                  [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 39)); RVal (ELit 0);
                   RVal (EApp1 0 (EApp1 2 (EVar 39))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37)]
                  PPqmB [S; T; 0; v; k; HL; SPq; j'; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL h DP BC.
        6: SymSplitF6a.symF_cut_acc.
        5: SymSplitF6a.symF_cut_sok.
        4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb.
        2: SymSplitF6a.symF_cut_pins.
        1: SymSplitF6a.symF_cut_sc.
        109-115: go_fastq.
        102-108: go_fastq.
        56-101: go_fastq.
        15-55: go_fastq.
        1-14: go_fastq.
        m_mov k Hms Hfr HB HRC HAG MS MP MF HFf HF ltac:(unfold QXB; repeat split; bt_reg1 HR Hfr; regfix).
Qed.

Lemma q_mB : forall regs m1 m h v j' k regs0,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 -> PQFB m regs0 ->
  QMB regs v j' k -> 1 <= k < j' -> j' <= HL -> 0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x244)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)
                     else if 2 * j' <=? HL then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then h else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j')))
    /\ PQFB m' regs0
    /\ (if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h j') then QXB R v k
        else if 2 * j' <=? HL then QHB R v (2 * j') j' else QXB R v j')
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h v j' k regs0 HC HZ HPQ HLh HF HR0 Hk Hj Hv.
  destruct (Z_lt_le_dec (arr_get FC v) (arr_get FC (arr_get h j'))) as [XC1|XC1].
  { exact (q_mB_c1 regs m1 m h v j' k regs0 HC HZ HPQ HLh HF HR0 Hk Hj Hv XC1). }
  { destruct (Z.eq_dec (arr_get FC v) (arr_get FC (arr_get h j'))) as [XC2|XC2].
    { destruct (Z_le_gt_dec (arr_get DP v) (arr_get DP (arr_get h j'))) as [XC3|XC3].
      { exact (q_mB_c2 regs m1 m h v j' k regs0 HC HZ HPQ HLh HF HR0 Hk Hj Hv XC1 XC2 XC3). }
      { destruct (Z_le_gt_dec (2 * j') HL) as [XC4|XC4].
        { exact (q_mB_c3 regs m1 m h v j' k regs0 HC HZ HPQ HLh HF HR0 Hk Hj Hv XC1 XC2 XC3 XC4). }
        { exact (q_mB_c4 regs m1 m h v j' k regs0 HC HZ HPQ HLh HF HR0 Hk Hj Hv XC1 XC2 XC3 XC4). } } }
    { destruct (Z_le_gt_dec (2 * j') HL) as [XC5|XC5].
      { exact (q_mB_c5 regs m1 m h v j' k regs0 HC HZ HPQ HLh HF HR0 Hk Hj Hv XC1 XC2 XC5). }
      { exact (q_mB_c6 regs m1 m h v j' k regs0 HC HZ HPQ HLh HF HR0 Hk Hj Hv XC1 XC2 XC5). } } }
Qed.

(* ---------------- the exit: heap[k'] = v, the twelve re-loads, ret (f + 0x408 .. the caller) ---------------- *)
Lemma q_xB : forall regs m1 m h v k' regs0 (raq : word),
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQFB m regs0 -> QXB regs v k' -> 1 <= k' <= HL ->
  0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 1 = raq -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok raq ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R raq m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h k' v))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SPq /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = raq
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 9 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 18 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 19
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 20 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 21 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 22
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 23 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 24 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 25
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 26
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa.
  intros regs m1 m h v k' regs0 raq HC HZ HF HX Hk Hv P1 Hrq.
  open_ci HC HZ.
  pose proof HSPq as HSPq'. lazymatch type of AP_FS with apz _ _ S ?n => assert (AP_QS : apz (SPq - 96) 96 S n) by (clear - AP_FS Hsa' HSPq'; unfold apz in *; lia) end. lazymatch type of AP_FP with apz _ _ ?pb ?pbl => assert (AP_QP : apz (SPq - 96) 96 pb pbl) by (clear - AP_FP Hsa' HSPq'; unfold apz in *; lia) end. assert (HAQ : amem_rng (SPq - 96) 96) by (clear - HAF5 Hsa' HSPq'; unfold amem_rng in *; lia). assert (HRQ : rng RNG (SPq - 96) 96) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa' HSPq'; lia).
  destruct HX as (P10 & P16 & P5 & P6 & P2).
  destruct HF as (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26).
  rewrite P1 in C1.
  pose proof (u64_range raq) as U1. pose proof (u64_range (getr regs0 8)) as U8.
  pose proof (u64_range (getr regs0 9)) as U9. pose proof (u64_range (getr regs0 18)) as U18.
  pose proof (u64_range (getr regs0 19)) as U19. pose proof (u64_range (getr regs0 20)) as U20.
  pose proof (u64_range (getr regs0 21)) as U21. pose proof (u64_range (getr regs0 22)) as U22.
  pose proof (u64_range (getr regs0 23)) as U23. pose proof (u64_range (getr regs0 24)) as U24.
  pose proof (u64_range (getr regs0 25)) as U25. pose proof (u64_range (getr regs0 26)) as U26.
  (* ret masks bit 0: ret_ok says that leaves the return address *)
  assert (ER : zw (Z.land (bv_unsigned raq) (-2)) = raq)
    by (transitivity (v_jalr raq 0); [unfold v_jalr, jalr_tgtZ; rewrite Z.add_0_r; reflexivity | exact Hrq]).
  clear LFC LDP. q_pack.
  run_open btCqxB VBqB 40%nat [false]
            [RVal (ELit 0); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44);
             RVal (EVar 45); RVal (EVar 46); RVal (EVar 47); RVal (EVar 48); RVal (EVar 49); RVal (EVar 50);
             RVal (EVar 51)]
            PPqxB
            [S; T; 0; v; k'; HL; SPq; 0; bv_unsigned raq; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9);
             bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20);
             bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23);
             bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26)] FC DL h DP BC.
  6: SymSplitF6a.symF_cut_acc.
  5: SymSplitF6a.symF_cut_sok.
  4: SymSplitF6a.symF_cut_fb.
  3: SymSplitF6a.symF_cut_vb.
  2: SymSplitF6a.symF_cut_pins.
  1: SymSplitF6a.symF_cut_sc.
  72-85: go_fastq.
  36-71: go_fastq.
  1-35: go_fastq.
  lazymatch goal with
  | Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      br_fwdT HB M [KHeap k'] ltac:(bt_oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [rewrite <- ER; exact Hms|]; clear Hms;
          split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; ceqm
                          | split; [ bt_rod_tower HRC MS MP MF
                                   | split; [ bt_ag_tower HAG
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ] |];
          repeat match goal with |- _ /\ _ => split end;
          try (let A := fresh "A" in
               lazymatch goal with
               | |- getr ?R ?r = _ =>
                   symex_reg HR r as A; rewrite A; bt_nf;
                   first [ reflexivity | apply zw_u | f_equal; lia ]
               end);
          bt_fr_weak Hfr
      end
  end.
Qed.

(* ---------------- the compositions, as U's pq2 q_inner / pq_run ---------------- *)
Lemma PQ_setB : forall h k w, PQ h -> 0 <= w < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> PQ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h k w).
Proof using.
  intros h k w HP Hw i Hi. rewrite arr_get_set.
  destruct ((k =? i) && arr_inb h k); [exact Hw | apply HP; exact Hi].
Qed.

Lemma sel_rangeB : forall h j, 1 <= j <= HL -> j <= sel h j <= HL /\ sel h j <= j + 1.
Proof using S sa.
  intros h j Hj. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.sel.
  destruct (Z.ltb_spec j HL); cbn [andb]; [destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.smal _ _ _ _)|]; lia.
Qed.

Lemma loop_S_selB : forall f h v k j, j <= HL ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.pqdownheap_loop (Datatypes.S f) (W h) t v k j =
    if smal v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h (sel h j)) then (W h, k)
    else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.pqdownheap_loop f (W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h (sel h j)))) t v (sel h j) (sel h j * 2).
Proof using S sa.
  intros f h v k j Hj. rewrite pqdownheap_loop_S. autorewrite with btupd.
  replace (j <=? HL) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  autorewrite with btupd. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.smaller_W. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.sel.
  destruct ((j <? HL) && smal (arr_get h (j + 1)) (arr_get h j)).
  - destruct (smal v (arr_get h (j + 1))); [reflexivity|]. autorewrite with btupd.
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. reflexivity.
  - destruct (smal v (arr_get h j)); [reflexivity|]. autorewrite with btupd.
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. reflexivity.
Qed.

Lemma q_innerB : forall fuel regs m1 m h v j k regs0,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 -> PQFB m regs0 ->
  QHB regs v j k -> 1 <= k -> j = k * 2 -> j <= HL -> 0 <= v < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  HL < j * 2 ^ Z.of_nat fuel ->
  let '(s', k') := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.pqdownheap_loop fuel (W h) t v k j in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x118)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap + 0x408)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_heap s')) /\ PQ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_heap s') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_heap s') = 573 /\ PQFB m' regs0
    /\ QXB R v k' /\ 1 <= k' <= HL
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  induction fuel as [|f IH]; intros regs m1 m h v j k regs0 HC HZ HPQ HLh HF HRg Hk Hjk Hj Hv Hfuel.
  - exfalso. change (2 ^ Z.of_nat 0) with 1 in Hfuel. lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hfuel by lia.
    rewrite loop_S_selB by lia.
    pose proof (sel_rangeB h j ltac:(lia)) as Hsel.
    destruct (q_hB regs m1 m h v j k HC HZ HPQ HLh HRg Hk ltac:(lia) Hj Hv) as (R1 & Hms1 & HM1 & Hfr1).
    assert (Rw : 0 <= arr_get h (sel h j) < tsize t) by (apply HPQ; lia).
    pose proof (q_mB R1 m1 m h v (sel h j) k regs0 HC HZ HPQ HLh HF HM1 ltac:(lia) ltac:(lia) Hv) as HB.
    destruct (smal v (arr_get h (sel h j))).
    + destruct HB as (R2 & m2 & Hms2 & HC2 & HF2 & HX2 & Hfr2). autorewrite with btupd.
      exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HC2|]. split; [exact HPQ|]. split; [exact HLh|]. split; [exact HF2|]. split; [exact HX2|].
      split; [lia|].
      intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
    + destruct (Z.leb_spec (2 * sel h j) HL) as [C4|C4].
      * destruct HB as (R2 & m2 & Hms2 & HC2 & HF2 & HR2 & Hfr2).
        specialize (IH R2 m1 m2 (arr_set h k (arr_get h (sel h j))) v (2 * sel h j) (sel h j) regs0
                       HC2 HZ (PQ_setB h k _ HPQ Rw) ltac:(rewrite arr_len_set; exact HLh) HF2 HR2
                       ltac:(lia) ltac:(lia) C4 Hv ltac:(nia)).
        replace (sel h j * 2) with (2 * sel h j) by lia.
        destruct (pqdownheap_loop f _ t v (sel h j) (2 * sel h j)) as [s' k'].
        destruct IH as (R3 & m3 & Hms3 & HC3 & HP3 & HL3 & HF3 & HX3 & Hk3 & Hfr3).
        exists R3, m3. split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
        split; [exact HC3|]. split; [exact HP3|]. split; [exact HL3|]. split; [exact HF3|]. split; [exact HX3|].
        split; [exact Hk3|].
        intros r Hr. rewrite (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
      * destruct HB as (R2 & m2 & Hms2 & HC2 & HF2 & HX2 & Hfr2).
        rewrite pqdownheap_loop_out by (autorewrite with btupd; lia). autorewrite with btupd.
        exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
        split; [exact HC2|]. split; [exact (PQ_setB h k _ HPQ Rw)|]. split; [rewrite arr_len_set; exact HLh|].
        split; [exact HF2|]. split; [exact HX2|]. split; [lia|].
        intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

(* the function: the contract's statement over this Section's context *)
Theorem pq_runB : forall regs m1 m h k (raq : word),
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m ->
  PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 -> 1 <= k <= HL ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SPq ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = raq -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok raq ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R raq m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_heap (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.pqdownheap (W h) t k)))
    /\ PQ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_heap (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.pqdownheap (W h) t k)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_heap (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.pqdownheap (W h) t k)) = 573
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SPq
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.PqDownHeapB6a.PQ_CLOBB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HHI HLb HRF HRI HRS HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h k raq HC HZ HSB HPQ HLh Hk P10 P11 P12 P2 P1 Hrq.
  assert (Rv : 0 <= arr_get h k < tsize t) by (apply HPQ; lia).
  assert (FIN : forall R : bvmap 5 word,
            getr R 2 = zw SPq -> getr R 1 = raq ->
            getr R 8 = getr regs 8 -> getr R 9 = getr regs 9 -> getr R 18 = getr regs 18 -> getr R 19 = getr regs 19 ->
            getr R 20 = getr regs 20 -> getr R 21 = getr regs 21 -> getr R 22 = getr regs 22 ->
            getr R 23 = getr regs 23 -> getr R 24 = getr regs 24 -> getr R 25 = getr regs 25 ->
            getr R 26 = getr regs 26 ->
            (forall r : reg, reg_in r CLOBQB = false -> getr R r = getr regs r) ->
            forall r : reg, reg_in r PqDownHeapB6a.PQ_CLOBB = false -> getr R r = getr regs r).
  { intros R W2 W1 W8 W9 W18 W19 W20 W21 W22 W23 W24 W25 W26 Hfr.
    apply (frame_fix R regs 2%bv); [rewrite W2, P2; reflexivity|].
    apply (frame_fix R regs 1%bv); [rewrite W1; symmetry; exact P1|].
    apply (frame_fix R regs 8%bv); [exact W8|]. apply (frame_fix R regs 9%bv); [exact W9|].
    apply (frame_fix R regs 18%bv); [exact W18|]. apply (frame_fix R regs 19%bv); [exact W19|].
    apply (frame_fix R regs 20%bv); [exact W20|]. apply (frame_fix R regs 21%bv); [exact W21|].
    apply (frame_fix R regs 22%bv); [exact W22|]. apply (frame_fix R regs 23%bv); [exact W23|].
    apply (frame_fix R regs 24%bv); [exact W24|]. apply (frame_fix R regs 25%bv); [exact W25|].
    apply (frame_fix R regs 26%bv); [exact W26|].
    intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity. }
  destruct (q_proB regs m1 m h k HC HZ HSB HPQ HLh Hk P10 P11 P12 P2) as (R1 & m2 & Hms1 & HC1 & HF1 & HX1 & Hfr1).
  unfold pqdownheap. autorewrite with btupd. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  destruct (Z.ltb_spec HL (k * 2)) as [Ck|Ck].
  - rewrite pqdownheap_loop_out by (autorewrite with btupd; lia).
    rewrite heap_set_shape, ds_heap_set_heap. autorewrite with btupd.
    destruct (q_xB R1 m1 m2 h (arr_get h k) k regs raq HC1 HZ HF1 HX1 Hk Rv P1 Hrq)
      as (R2 & m3 & Hms2 & HC2 & W2 & W1 & W8 & W9 & W18 & W19 & W20 & W21 & W22 & W23 & W24 & W25 & W26 & Hfr2).
    exists R2, m3. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HC2|].
    split; [exact (PQ_setB h k _ HPQ Rv)|]. split; [rewrite arr_len_set; exact HLh|]. split; [exact W2|].
    apply FIN; try assumption. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - pose proof (q_innerB 32 R1 m1 m2 h (arr_get h k) (k * 2) k regs HC1 HZ HPQ HLh HF1 HX1 ltac:(lia) eq_refl
                  ltac:(lia) Rv ltac:(change (2 ^ Z.of_nat 32) with 4294967296; lia)) as HI.
    destruct (pqdownheap_loop 32 (W h) t (arr_get h k) k (k * 2)) as [s' k'] eqn:EL.
    destruct HI as (R2 & m3 & Hms2 & HC2 & HP2 & HL2 & HF2 & HX2 & Hk2 & Hfr2).
    rewrite heap_set_shape, ds_heap_set_heap.
    destruct (q_xB R2 m1 m3 (ds_heap s') (arr_get h k) k' regs raq HC2 HZ HF2 HX2 Hk2 Rv P1 Hrq)
      as (R3 & m4 & Hms3 & HC3 & W2 & W1 & W8 & W9 & W18 & W19 & W20 & W21 & W22 & W23 & W24 & W25 & W26 & Hfr3).
    exists R3, m4. split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
    split; [exact HC3|]. split; [exact (PQ_setB _ k' _ HP2 Rv)|]. split; [rewrite arr_len_set; exact HL2|].
    split; [exact W2|].
    apply FIN; try assumption. intros r Hr. rewrite (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

End Pq.
End Walk.

(* the contract of Both/D6A/PqDownHeapB6a, discharged: its premise on the tree pointer's evenness is not used (the
   walk has it from BTHa's S mod 8 = 0 and toff_mod4) *)
Theorem pqdownheap_run6aB_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.PqDownHeapB6a.pqdownheap_run6aB.
Proof using.
  unfold PqDownHeapB6a.pqdownheap_run6aB.
  intros F mem0 mem S p PBL ds ra sp sa t RNG FC DL HL HM DP BC OL SL MC regs m1 m h k raq SPq
         HH RFC RDP Hhl LFC LDP HC HZ HSB HPQ HLh Hk Hev HSPq P10 P11 P12 P2 P1 Hrq.
  first [ exact (pq_runB F mem0 mem S p PBL ds ra sp sa t RNG HH FC DL HL HM DP BC OL SL MC RFC RDP Hhl LFC LDP
                   SPq HSPq regs m1 m h k raq HC HZ HSB HPQ HLh Hk P10 P11 P12 P2 P1 Hrq)
        | eapply pq_runB; eassumption ].
Qed.

End FXG.
