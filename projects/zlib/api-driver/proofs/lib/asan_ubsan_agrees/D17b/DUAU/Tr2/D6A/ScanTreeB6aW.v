(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/ScanTreeB6aW.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/D6A/ScanTreeB6aW.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                  ):
   scan_tree (884 / 884 bytes, 221 / 221 instructions) is EQUAL (symbolic) on the AU r2 pin and the 11-15 Both 17b asan-ubsan
   build (         's               ). port_r4 + retarget_r5 over the      AddrAU (                      , r17 bundle); the
   11-15 decimal image range: see the     note below. Hand edits after the port: none. Symbol plus offset only. *)
(*                                    (                   rule;                      ): the 11-15 decimal values retarget_r5 leaves, by AddrAU names in the placed ASan twin's spellings: 2 x the 11-15 image range. The u16 bounds `< 65536` stay. *)
(*                                     SPEED EDITION (proof only; every statement as the          port, every Section lemma
   pinned to that port's Set Suggest Proof Using lists,                               ;            ,                   ).
   119.9 s -> this row's figure: the      euclidean-cleanup line (as the ASan twins); the access hook's shadow branch by the
   new helper lemma sh_in1 (monotone division) before acc_div's div_lia0; every run in the open-assert form (         's
   SymSplitF6a) with the cut goals closed in explicit ranges (per-goal       ,                         ); pro_fin in
   sentences (br_fwdF in two chunks by br_fwdF2 / pk, pro_fin_b, the agree tower, FRM's cells in ranges, SH and the frame);
   updA's Qed split by its two case splits into updA_c1 / updA_c2 / updA_c3 (new names; updA's statement unchanged). *)
(*            (shared C5               , rules                ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                3 border Require(s) re-pointed at the twin's D17b/ texts, 23 line(s) changed; nothing else differs *)
(* seat P (           ,           ; lent to the Both/ layer, row W8p)             scan_tree ON THE BOTH IMAGE, ITS WALK
   (the contract: Both/D6A/ScanTreeB6a.scan_tree_run6aF, edition r3). A NEW text: on the ASan image scan_tree is
   inlined in _tr_flush_block (D6A/TfA_8 .. TfA_10 walk the first copy); on the both image it is a function of its own
   (both-patched.dis l.135154-      , f = Both.DUA.AddrA.f_scan_tree;                                 a stale absolute value dropped, symbol plus offset only). The frame of the walk (a record of
   the contract's premises, the kit of tactics) is modelled on the laid both walk of send_tree (Both/D6A/SendTree6a_1 ..
   _7,       's); the loop's logic on D6A/TfA_8 .. TfA_10 (the same model lemmas of D6U/ScanTree6u and
   D6U/SendTree6u_5), with the tree a parameter t (TL or TD) as in the contract.
   The cut points: f + 0x110 (the loop head, b9df8), + 0x164 (the emit, b9e4c), + 0x240 / + 0x280 (the next counts
   for nextlen <> 0 / = 0, b9f28 / b9f68), + 0x2f0 (the exit and epilogue, b9fd8).
   The lemmas: pro_sA (the prologue with the guard store tree[max_code + 1].Len := 0xffff), h_emitA / h_contA (the
   head), updA (the bl_tree counts' update, the model's ScanTree6u.sc_upd), tnzA / tzA (the next counts), epiA (the
   exit and epilogue), loopA (the induction over the model's scan_tree_loop), scan_tree_runA and
   scan_tree_run6aF_ok (the contract). Each run's directions are the filed path tool's (b4_path5 with the cold
   ranges b9f74-b9fd8 and ba00c-ba05c). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel ScanModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import CompressBlk6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require SendTree6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require ScanTree6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrAlign6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ScanTreeB6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require SymSplitF6a.   (*                             's open-assert symexF, qualified only *)
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                         step 1, as the ASan twins (                  ) *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(* scan_tree_run6aF's premises, one record *)
Record SCHa (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (mem0 mem : word -> option byte) (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (PBL : Z)
       (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word) (sp : Z) (t : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_id) (mc : Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) : Prop := {
  sca_ret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra;
  sca_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH F S p PBL;
  sca_FS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges F S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE;
  sca_fr : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.call_frame F mem S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ScanTreeB6a.SCT_FRAME6a;
  sca_br : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL mem ds;
  sca_t : t = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TL \/ t = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TD;
  sca_mc : 0 <= mc /\ mc + 1 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t;
  sca_len : forall i, 0 <= i <= mc -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.Len ds t i <= 15;
  sca_dl : forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_dl ds t) i < 65536;
  sca_bc : forall i, 0 <= i < 39 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_fc ds) i < 65536;
  sca_ub : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p;
  sca_SB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem;
  sca_SS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE;
  sca_AS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE;
  sca_SPH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ScanTreeB6a.SCT_FRAME6a <= sp;
  sca_SP47 : sp <= 2 ^ 47;
  sca_RI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo);
  sca_RF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ScanTreeB6a.SCT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ScanTreeB6a.SCT_FRAME6a;
  sca_RS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE;
  sca_RSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE)) }.

(* the cut points *)
Definition scCA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [(0%nat, 65536); (1%nat, 65536)] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x110)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x164)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x240));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x280)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x2f0))] [].
(* EVar 32 S, 36 T, 37 max_code, 38 n, 39 curlen, 40 nextlen, 41 count, 42 prevlen mod 2 ^ 64, 43 max_count,
   44 min_count, 45 SP, 48 .. 58 the entry's ra, s0 .. s9 *)
Definition VBC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 17); (36%nat, 2 ^ 63); (37%nat, 600); (38%nat, 600);
   (39%nat, 16); (40%nat, 65536); (41%nat, 200); (42%nat, 2 ^ 64); (43%nat, 200); (44%nat, 10); (45%nat, 2 ^ 63);
   (46%nat, 200); (47%nat, 65536); (48%nat, 2 ^ 64);
   (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 64); (52%nat, 2 ^ 64); (53%nat, 2 ^ 64); (54%nat, 2 ^ 64);
   (55%nat, 2 ^ 64); (56%nat, 2 ^ 64); (57%nat, 2 ^ 64); (58%nat, 2 ^ 64)].

Section Walk.
Variables (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (PBL : Z) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word) (sp : Z).
Variables (t : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_id) (mc : Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p).
Local Abbreviation T := (S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t).
Local Abbreviation SP := (sp - 96).
Local Abbreviation BRm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL).

Hypothesis HH : SCHa F mem0 mem S p PBL ds ra sp t mc RNG.

Let HLb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH F S p PBL := sca_L _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges F S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := sca_FS _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HCF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.call_frame F mem S PB PBL sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ScanTreeB6a.SCT_FRAME6a := sca_fr _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HB0 : BRm mem ds := sca_br _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Ht : t = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TL \/ t = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TD := sca_t _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hmc : 0 <= mc /\ mc + 1 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t := sca_mc _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p := sca_ub _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem := sca_SB _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := sca_SS _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := sca_AS _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSPH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ScanTreeB6a.SCT_FRAME6a <= sp := sca_SPH _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSP47 : sp <= 2 ^ 47 := sca_SP47 _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) := sca_RI _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ScanTreeB6a.SCT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ScanTreeB6a.SCT_FRAME6a := sca_RF _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := sca_RS _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE)) := sca_RSs _ _ _ _ _ _ _ _ _ _ _ _ HH.

Lemma Htt2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t <= 2748 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t <= 573 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t mod 2 = 0 /\ 212 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t.
Proof using Ht. destruct Ht as [-> | ->]; cbn [toff tsize]; (split; [lia | split; [lia | split; [reflexivity | lia]]]). Qed.

Lemma amem_bnd : forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng a n -> 0 <= a /\ a + n <= 2 ^ 47.
Proof using. intros a n H. unfold amem_rng, SHB, HIGHMEM_LO in H. lia. Qed.

(* what the walk writes: the state (the trees); the prologue also its frame *)
Definition GS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := [(S, 5968)].
Definition GSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := [(S, 5968); (SP, 96)].

(* the frame: the eleven saves (ra, s0 .. s9; l.135156-      ) *)
Definition FRM (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 88) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 1))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 80) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 8)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 72) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 9))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 64) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 18)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 56) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 19))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 48) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 20)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 40) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 21))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 32) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 22)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 24) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 23))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 16) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 24)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 8) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 25)).

(* the registers that hold through the loop (l.135171, l.135200-      ): a0 = &bl_tree[REP_3_6], a1 = the tree,
   a2 = max_code, a3 = &bl_tree[REPZ_11_138], a4 = &bl_tree[REPZ_3_10], a6 = the shadow base, t1 = S mod 8 (0 by UBT),
   t2 = 39, t3 = 4, t4 = 9, t5 = -69, t6 = -73, s0 = -65, s1 = &bl_tree, s2 = not s1, s3 = 38, sp *)
Definition KREGS (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2812) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2820)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2816) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 39
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 4 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 9 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 18446744073709551547 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 18446744073709551543
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 18446744073709551551 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2748) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor (S + 2748) (-1))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 38 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP.
Definition KP : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2812)); (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36); (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2820));
   (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2816)); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (6, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 39); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 4); (29, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 9);
   (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 18446744073709551547); (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 18446744073709551543); (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 18446744073709551551);
   (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2748)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2748)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1)));
   (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 38); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 45)].

(* f + 0x110, the loop head: n done (t0), c = Len n the current length (a7), k its count (s8), pl the previous length
   (s6), (mx, mn) in (s5, s7) *)
Definition SH (R : bvmap 5 word) (n pl c k mx mn : Z) : Prop :=
  KREGS R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw k /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pl mod 2 ^ 64)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mx /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mn.

(* the registers a block may change: all but zero, sp, gp, tp and s10, s11 (scan_tree neither saves nor writes the
   last two); the prologue and the epilogue also move sp *)
Definition CLOBI : list reg :=
  [1; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 28; 29; 30; 31]%bv.
Definition CLOBP : list reg := 2%bv :: CLOBI.

(* the table functions of a state X: the tree's lengths, the bl_tree's counts *)
Definition scF (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (f : nat) (x : Z) : Z :=
  match f with 0%nat => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_dl X t) x | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_fc X) x end.

(* the footprint: each object, and the state's shadow in the division form the checks compute *)
Lemma HRF' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 96) 96.
Proof using HRF. exact HRF. Qed.
Lemma HRS' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968.
Proof using HRS. exact HRS. Qed.
Lemma HRSd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HLb HRSs. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRSs]. Qed.
Lemma HAS5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968.
Proof using HAS. exact HAS. Qed.
Lemma HAF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (sp - 96) 96.
Proof using HSP47 HSPH. pose proof HSPH. pose proof HSP47. unfold amem_rng, SHB, HIGHMEM_LO, SCT_FRAME6a in *. lia. Qed.

(*                    a shadow byte of a point of [P, P + n) lies in the state's shadow range (HRSd's form) *)
Lemma sh_in1 : forall P n X c, P <= X -> X <= P + n - 1 ->
  P / 2 ^ 3 + c <= X / 2 ^ 3 + c /\ X / 2 ^ 3 + c + 1 <= P / 2 ^ 3 + c + ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
Proof using. intros P n X c H1 H2. change (2 ^ 3) with 8.
  pose proof (Z.div_le_mono P X 8 ltac:(lia) H1). pose proof (Z.div_le_mono X (P + n - 1) 8 ltac:(lia) H2). lia. Qed.
Local Ltac nf := cbn [scF].
Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac acc_by H := eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac acc_div H := eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
Local Ltac symexF_acc_hook0 ::=
  nf; lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _), _) =>
      first [ eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ HRSd);
                [reflexivity | lia | apply sh_in1; lia]
            | acc_div HRSd ]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [S] => acc_by HRS'
      | _ => acc_by HRI
      end
  end.

Local Ltac zc :=
  change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *;
  repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia);
  first [ lazymatch goal with
          | |- _ mod _ = 0 => keep_mod_facts; Z.to_euclidean_division_equations; lia
          end
        | zcond_close ].

Local Ltac sepA :=
  first [ apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub S 5968 S 5968 _ _ _ HAS5 HAS5); lia
        | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub S 5968 (sp - 96) 96 _ _ _ HAS5 HAF); lia ].

(* a tree or bl_tree halfword through its cells fact *)
Local Ltac sc_read :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb ?tt ?i =>
      match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells sg m ?P 4 2%nat ?len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get tt) |- _ =>
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_read4m sg m P len tt i a H); [lia | lia] end
  end.

Local Ltac side_closer :=
  try solve [ lazymatch goal with
    | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ _ => symexF_acc
    | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (_ / 2 ^ 3 + 2147450880)) 1 = Some bs /\ _ => nf; sh_rd
    | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ _ _ = Some bs /\ _ => first [ nf; sc_read | nf; symex_read_auto ]
    | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ =>
        first [ rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_u; reflexivity
              | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr rs r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ |- _ =>
                  rewrite H; first [ reflexivity | f_equal; nf; lia
                                   | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?b =>
                                       lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                         apply bv_eq; vm_compute; reflexivity end end end ] end ]
    | |- _ / 2 ^ 3 + 2147450881 <= _ \/ _ => sepA
    | |- _ <= _ / 2 ^ 3 + 2147450880 \/ _ => sh_sep
    | |- context [_ / 2 ^ 3] => nf; first [ lia | div_lia0 ]
    | |- _ => first [ assumption
                    | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_u; reflexivity
                    | nf; first [ assumption | lia
                                | repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 64) by lia); lia ]
                    | nf; symex_store_auto
                    | nf; symex_sok_auto
                    | nf; zc
                    | intros; nf; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb_range ]
    end ].

Local Ltac run X fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBC in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF s6a_segs scCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (scF X) F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
(*                    run in the open-assert form; scm = run's own trailing match *)
Local Ltac run_open X fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBC in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    SymSplitF6a.symF_open s6a_segs scCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (scF X) F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.
Local Ltac scm :=
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac kregs HR Hfr :=
  unfold KREGS; repeat split;
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end
                  | match goal with H : Z.land _ _ = 0 |- _ => rewrite H; reflexivity end
                  | idtac ]
          | idtac ]
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | assumption | f_equal; lia | f_equal; f_equal; lia
                  | f_equal; repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); lia
                  | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_u; assumption
                  | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

(* BR across the prologue's frame stores (outside the state and the pending buffer, inside F) *)
Local Ltac oth HFf :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in *; lia | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.sub_franges_mono; [exact HFf | lia | lia] ].
Local Ltac br_fwdF HB M HFf :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs =>
      br_fwdF HB M1 HFf;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a bs H1) as H2;
          specialize (H2 ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf)); clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.
Local Ltac agF_tower :=
  repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
          [ | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia
            | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; unfold GSF;
              first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_later; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia ] ]);
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl.

Definition cnts0 : Z * Z := if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.Len ds t 0 =? 0 then (138, 3) else (7, 4).

(* a store into the tree's Len column (the guard): E1/BitsLib.BR_st_dl at the address the walk computes *)
Lemma BR_st_dl_at : forall m Y i v a,
  BRm m Y -> 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> a = S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t + 4 * i + 2 ->
  BRm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (Z_to_le_bytes 2 v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_tree_dl Y t (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_dl Y t) i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 v))).
Proof using HFS HLb. intros m Y i v a HB Hi ->. apply (BR_st_dl _ _ _ _ F mem0 S p PBL HLb HFS); assumption. Qed.

(* two closed words: by computation; never on a goal that still names the state *)
Local Ltac cfin :=
  lazymatch goal with
  | |- context [ds] => idtac
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?b => apply bv_eq; vm_compute; reflexivity
  end.

(* the prologue's end: BR across the eleven frame stores and the guard store, the agreement, the frame, the head's
   registers *)
Local Ltac pro_fin HB HsubF HR Hfr Hms :=
  lazymatch type of Hms with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
      lazymatch M with
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a1) (Z_to_le_bytes 2 ?v1) =>
          (br_fwdF HB M1 HsubF);
          lazymatch goal with
          | HB1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR _ _ _ _ _ _ _ _ _ M1 _ |- _ =>
              let HB2 := fresh "HBG" in
              pose proof (BR_st_dl_at M1 _ (mc + 1) v1 a1 HB1 ltac:(lia) ltac:(lia)) as HB2;
              exists R, M; split; [exact Hms|]; clear Hms;
              split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_eqst; [exact HB2|] |];
              [ unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_Len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_Dad;
                replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (-1)) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 65535) by (vm_compute; reflexivity); reflexivity
              | split; [agF_tower|];
                  split; [(unfold FRM; repeat split; frame_cells)|];
                  split; [unfold SH; split; [kregs HR Hfr|]; regs_of HR Hfr | fr_weak Hfr] ]
          end
      end
  end.
(*                    pro_fin in sentences: br_fwdF that STOPS at a given inner memory, peel, and pro_fin's tail *)
Local Ltac br_fwdF2 HB Mstop M HFf :=
  tryif constr_eq M Mstop then (let H := fresh "HBR" in pose proof HB as H) else
  lazymatch M with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs =>
      br_fwdF2 HB Mstop M1 HFf;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a bs H1) as H2;
          specialize (H2 ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf)); clear H1
      end
  end.
Local Ltac pk k M :=
  lazymatch k with 0%nat => M | Datatypes.S ?k' => lazymatch M with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 _ _ => pk k' M1 end end.
Local Ltac pro_fin_b HB HsubF HR Hfr Hms :=
  lazymatch type of Hms with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
      lazymatch M with
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a1) (Z_to_le_bytes 2 ?v1) =>
          lazymatch goal with
          | HB1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR _ _ _ _ _ _ _ _ _ M1 _ |- _ =>
              let HB2 := fresh "HBG" in
              pose proof (BR_st_dl_at M1 _ (mc + 1) v1 a1 HB1 ltac:(lia) ltac:(lia)) as HB2;
              exists R, M; split; [exact Hms|]; clear Hms;
              split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_eqst; [exact HB2|] |];
              [ unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_Len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_Dad;
                replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (-1)) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 65535) by (vm_compute; reflexivity); reflexivity
              | idtac ]
          end
      end
  end.

(* ---- the prologue: the frame (ra, s0 .. s9), the tree pointer's 2-alignment tested, the shadow base, Len 0 behind
   its shadow check, max_code + 1 behind UBSan's overflow and pointer tests, the guard store tree[max_code + 1].Len
   := 0xffff behind its shadow check, the loop's registers; to the loop head (f + 0x110) with n = 0, pl = -1,
   c = Len 0, k = 0, (mx, mn) = cnts0 ---- *)
Lemma pro_sA : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  exists R m1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x110)) : word) m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ BRm m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_Len ds t (mc + 1) 65535) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GSF mem m1 /\ FRM m1 regs
    /\ SH R 0 (-1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.Len ds t 0) 0 (fst cnts0) (snd cnts0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBP = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAS HB0 HCF HFS HLb HRF HRI HRS HRSs HSB HSP47 HSPH HSS HUB Hmc Ht.
  intros regs P10 P11 P12 P2.
  pose proof HB0 as HB.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  pose proof (arrays_dl s6a_segs _ _ _ t Har) as TDl.
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP). unfold mapped, SCT_FRAME6a in Hmapf, Hk, HsubF, HdS, HdP.
  unfold dsl_SIZE in HdS.
  pose proof (amem_bnd _ _ HAS5) as BS.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, SCT_FRAME6a in HSPH'.
  pose proof Htt2 as Htt2'. pose proof Hmc as Hmc'.
  assert (HSS' : shz0 s6a_segs mem S 5968) by exact HSS.
  assert (HS8 : S mod 8 = 0) by exact (ubt_S8 _ _ HUB).
  assert (HS8p : S mod 2 ^ 3 = 0) by exact HS8.
  assert (HT2 : T mod 2 = 0)
    by (pose proof Htt2 as (_ & _ & Ht2 & _); exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod2_of_mod8 _ _ HS8 Ht2)).
  assert (HSl : Z.land S 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HS8).
  assert (HTl : Z.land T 1 = 0) by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; exact HT2).
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrAU.a___asan_memcpy_2)) 8
                = Some (Z_to_le_bytes 8 AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrAU.d___asan_shadow_memory_dynamic_address)) 8
                = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof (sca_dl _ _ _ _ _ _ _ _ _ _ _ _ HH 0 ltac:(lia)) as V0.
  assert (E0 : pb (tree_dl ds t) 0 = Len ds t 0) by (unfold Len; apply pb_small; exact V0).
  pose proof (u64_range (getr regs 1)) as U1.
  pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19.
  pose proof (u64_range (getr regs 20)) as U20. pose proof (u64_range (getr regs 21)) as U21.
  pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24. pose proof (u64_range (getr regs 25)) as U25.
  assert (P2' : getr regs 2 = zw (SP + 96)) by (rewrite P2; f_equal; lia).
  unfold cnts0.
  destruct (Z.eqb_spec (Len ds t 0) 0) as [CZ|CZ]; cbn [fst snd].
  - run_open ds 120%nat [false; false; true; false; false; false; false; false]
        [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0);
         RVal (EApp1 0 (ELit 0)); RVal (ELit 0)]
        [(10, EVar 32); (11, EVar 36); (12, EVar 37); (2, EAdd (EVar 45) (ELit 96));
         (1, EVar 48); (8, EVar 49); (9, EVar 50); (18, EVar 51); (19, EVar 52); (20, EVar 53); (21, EVar 54);
         (22, EVar 55); (23, EVar 56); (24, EVar 57); (25, EVar 58)]
        [S; 0; 0; 0; T; mc; 0; 0; 0; 0; 0; 0; 0; SP; 0; 0;
         bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9);
         bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20);
         bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23);
         bv_unsigned (getr regs 24); bv_unsigned (getr regs 25)].
        6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
            96-123: (SymSplitF6a.symF_go; scm).
            92-95: (SymSplitF6a.symF_go; scm).
            88-91: (SymSplitF6a.symF_go; scm).
            25-87: (SymSplitF6a.symF_go; scm).
            6-24: (SymSplitF6a.symF_go; scm).
            1-5: (SymSplitF6a.symF_go; scm).
    (lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst _ _ ?M _) =>
      lazymatch M with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 _ _ => let M6 := pk 6%nat M1 in br_fwdF HB M6 HsubF end end).
    (lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst _ _ ?M _) =>
      lazymatch M with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 _ _ => let M6 := pk 6%nat M1 in
        match goal with H6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR _ _ _ _ _ _ _ _ _ M6 _ |- _ => br_fwdF2 H6 M6 M1 HsubF end end end).
    (pro_fin_b HB HsubF HR Hfr Hms).
    (split; [agF_tower|]).
    split; [unfold FRM; repeat split|].
    (*                    FRM's 11 cells in ranges (      times) *)
    8-11: frame_cells.
    6-7: frame_cells.
    4-5: frame_cells.
    3: frame_cells.
    2: frame_cells.
    1: frame_cells.
    (split; [unfold SH; split; [kregs HR Hfr|]; regs_of HR Hfr | fr_weak Hfr]).
    all: try (lazymatch goal with |- getr ?R ?r = _ =>
                let A := fresh "A" in symex_reg HR r as A; rewrite A; nf; rewrite ?E0, ?CZ; cfin end).
  - assert (HLT : (0 <? Len ds t 0) = true) by (apply Z.ltb_lt; unfold Len in *; lia).
    run_open ds 120%nat [false; false; false; false; false; false; false; false]
        [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0);
         RVal (EApp1 0 (ELit 0)); RVal (ELit 0)]
        [(10, EVar 32); (11, EVar 36); (12, EVar 37); (2, EAdd (EVar 45) (ELit 96));
         (1, EVar 48); (8, EVar 49); (9, EVar 50); (18, EVar 51); (19, EVar 52); (20, EVar 53); (21, EVar 54);
         (22, EVar 55); (23, EVar 56); (24, EVar 57); (25, EVar 58)]
        [S; 0; 0; 0; T; mc; 0; 0; 0; 0; 0; 0; 0; SP; 0; 0;
         bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9);
         bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20);
         bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23);
         bv_unsigned (getr regs 24); bv_unsigned (getr regs 25)].
        6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
            94-123: (SymSplitF6a.symF_go; scm).
            91-93: (SymSplitF6a.symF_go; scm).
            27-90: (SymSplitF6a.symF_go; scm).
            1-26: (SymSplitF6a.symF_go; scm).
    (lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst _ _ ?M _) =>
      lazymatch M with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 _ _ => let M6 := pk 6%nat M1 in br_fwdF HB M6 HsubF end end).
    (lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst _ _ ?M _) =>
      lazymatch M with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 _ _ => let M6 := pk 6%nat M1 in
        match goal with H6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR _ _ _ _ _ _ _ _ _ M6 _ |- _ => br_fwdF2 H6 M6 M1 HsubF end end end).
    (pro_fin_b HB HsubF HR Hfr Hms).
    (split; [agF_tower|]).
    split; [unfold FRM; repeat split|].
    (*                    FRM's 11 cells in ranges (      times) *)
    7-11: frame_cells.
    5-6: frame_cells.
    3-4: frame_cells.
    2: frame_cells.
    1: frame_cells.
    (split; [unfold SH; split; [kregs HR Hfr|]; regs_of HR Hfr | fr_weak Hfr]).
    all: try (lazymatch goal with |- getr ?R ?r = _ =>
                let A := fresh "A" in symex_reg HR r as A; rewrite A; nf; rewrite ?E0, ?HLT; cfin end).
Qed.

(* ---- the loop's register sets behind the head ---- *)
(* f + 0x164, the emit: s4 = c, a7 = nl, s9 = k + 1, s8 = k, t0 = n + 1, (s5, s7) = (mx, mn), s6 = pl *)
Definition SD (R : bvmap 5 word) (n pl c nl k mx mn : Z) : Prop :=
  KREGS R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (n + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw nl /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (k + 1)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw k /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pl mod 2 ^ 64) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mx /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mn.
(* f + 0x240 / f + 0x280, the next counts: s4 = c, a7 = nl, s9 = 0, t0 = n + 1 *)
Definition SG (R : bvmap 5 word) (n c nl : Z) : Prop :=
  KREGS R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (n + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw nl /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0.
Definition HPS : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  KP ++ [(5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39); (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44)].
Definition DPS : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  KP ++ [(5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1)); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1)); (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41);
         (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44)].
Definition GPS : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  KP ++ [(5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1)); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0)].

(* where a block that ends an iteration goes: the exit when n + 1 passes max_code (`blt a2,t0`), else the head *)
Definition SNEXT (n : Z) : word :=
  if n + 1 =? mc + 1 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x2f0)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x110)) : word).

(* the state's shadow bytes, in any memory that agrees with the entry one outside the state and the frame *)
Lemma disj_GSF : forall P len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P len -> 0 < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges GSF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len)).
Proof using HAS HSP47 HSPH.
  intros P len HP Hl x Hx Hin. unfold GSF in Hin. cbn [in_franges] in Hin.
  pose proof HAS5 as HAS'. pose proof HAF as HF.
  destruct Hin as [Hin | [Hin | []]].
  - apply (shadow_rng_apart S 5968 P len HAS' HP Hl x Hx). cbn [in_franges]. left. exact Hin.
  - apply (shadow_rng_apart (sp - 96) 96 P len HF HP Hl x Hx). cbn [in_franges]. left. exact Hin.
Qed.
Lemma SHM_of : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GSF mem m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m S 5968.
Proof using HAS HSP47 HSPH HSS.
  intros m Hag. pose proof HAS5 as HAS'.
  eapply (shz0_agree s6a_segs GSF mem m); [exact Hag | apply disj_GSF; [exact HAS' | lia] | exact HSS].
Qed.

(* the frame's cells across stores into the state *)
Lemma FRM_keep : forall m1 m2 regs0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GS m1 m2 -> FRM m1 regs0 -> FRM m2 regs0.
Proof using HCF HLb HSP47.
  intros m1 m2 regs0 Hag HF. pose proof HCF as (Hk & _ & _ & HdS & HdP). unfold SCT_FRAME6a in *. unfold dsl_SIZE in HdS.
  pose proof HLb as (HS' & HPB' & _). unfold dsl_SIZE in HS'.
  assert (D : forall a, SP <= a -> a + 8 <= sp -> disj_franges GS a (Z.of_nat 8)).
  { intros a H1 H2. unfold GS. apply disj_franges_cons; [cbn; lia|]. apply disj_franges_nil. }
  destruct HF as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
  unfold FRM. repeat split;
    (eapply (cell_agree_out s6a_segs GS m1 m2 _ 8 _ Hag); [apply D; lia | lia | cbn; lia | eassumption]).
Qed.

(* a block's memory: the bounds, the tree's and the bl_tree's cells, the state's zero shadow *)
Local Ltac open_br HB HAG :=
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in MS, MP;
  let TDl := fresh "TDl" in let BLc := fresh "BLc" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreeMem.arrays_dl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ t Har) as TDl; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreeMem.arrays_fc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TB Har) as BLc;
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_fc] in BLc;
  clear Hsc Har;
  let Hmc' := fresh "Hmc'" in pose proof Hmc as Hmc';
  let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof HCF as Hcf'; destruct Hcf' as (_ & _ & _ & HfS & HfP); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ScanTreeB6a.SCT_FRAME6a in HfS, HfP;
  let Htt2' := fresh "Htt2'" in pose proof Htt2 as Htt2';
  let BS := fresh "BS" in pose proof (amem_bnd _ _ HAS5) as BS;
  let HSPH' := fresh "HSPH'" in pose proof HSPH as HSPH'; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ScanTreeB6a.SCT_FRAME6a in HSPH';
  let SHZ := fresh "SHZ" in pose proof (SHM_of _ HAG) as SHZ;
  let HS8 := fresh "HS8" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.ubt_S8 _ _ HUB) as HS8.

Local Ltac kd H := destruct H as (K10 & K11 & K12 & K13 & K14 & K16 & K6 & K7 & K28 & K29 & K30 & K31 & K8 & K9 & K18 & K19 & K2).
Local Ltac hregs H := let HK := fresh "HK" in destruct H as (HK & P5 & P17 & P24 & P22 & P21 & P23); kd HK.
Local Ltac dregs H := let HK := fresh "HK" in destruct H as (HK & P5 & P20 & P17 & P25 & P24 & P22 & P21 & P23); kd HK.
Local Ltac gregs H := let HK := fresh "HK" in destruct H as (HK & P5 & P20 & P17 & P25); kd HK.

(* ---- the loop head (f + 0x110): n + 1 behind UBSan's overflow and pointer tests, nl = Len (n + 1) behind its
   shadow check, count + 1; to the emit (f + 0x164) when the run ends ---- *)
Lemma h_emitA : forall regs m X n pl c k mx mn,
  BRm m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GSF mem m -> SH regs n pl c k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 ->
  0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_dl X t) i < 65536) ->
  (mx <= k + 1 \/ c <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.Len X t (n + 1)) ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x110)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x164)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ SD R n pl c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.Len X t (n + 1)) k mx mn
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAS HCF HLb HRS HRSs HSP47 HSPH HSS HUB Hmc Ht.
  intros regs m X n pl c k mx mn HB HAG HRg Hn Hc Hk Hmx Hmn Hdl Hcase.
  open_br HB HAG. hregs HRg.
  pose proof (Hdl (n + 1) ltac:(lia)) as Vnl.
  assert (Enl : pb (tree_dl X t) (n + 1) = Len X t (n + 1)) by (unfold Len; apply pb_small; exact Vnl).
  pose proof (Z.mod_pos_bound pl (2 ^ 64) ltac:(lia)) as Hplm.
  unfold Len in *.
  destruct (Z_le_gt_dec mx (k + 1)) as [C1|C1].
  - run_open X 40%nat [false; false; false; false; true]
        [RVal (ELit 0); RVal (EApp1 0 (EAdd (EVar 38) (ELit 1)))] HPS
        [S; 0; 0; 0; T; mc; n; c; 0; k; pl mod 2 ^ 64; mx; mn; SP; 0; 0].
        6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
            4-90: (SymSplitF6a.symF_go; scm).
            1-3: (SymSplitF6a.symF_go; scm).
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr].
    unfold SD. split; [kregs HR Hfr|]. regs_of HR Hfr.
  - run_open X 40%nat [false; false; false; false; false; false]
        [RVal (ELit 0); RVal (EApp1 0 (EAdd (EVar 38) (ELit 1)))] HPS
        [S; 0; 0; 0; T; mc; n; c; 0; k; pl mod 2 ^ 64; mx; mn; SP; 0; 0].
        6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
            4-91: (SymSplitF6a.symF_go; scm).
            1-3: (SymSplitF6a.symF_go; scm).
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr].
    unfold SD. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* the same head when the run goes on (count + 1 < max_count and the next length is the same): through the latch
   (f + 0x100: the count kept, the previous length kept) to the head or the exit *)
Lemma h_contA : forall regs m X n pl c k mx mn,
  BRm m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GSF mem m -> SH regs n pl c k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 ->
  0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_dl X t) i < 65536) ->
  k + 1 < mx -> c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.Len X t (n + 1) ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x110)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (SNEXT n) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ SH R (n + 1) pl c (k + 1) mx mn
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAS HCF HLb HRS HRSs HSP47 HSPH HSS HUB Hmc Ht.
  intros regs m X n pl c k mx mn HB HAG HRg Hn Hc Hk Hmx Hmn Hdl C1 Ec.
  open_br HB HAG. hregs HRg.
  pose proof (Hdl (n + 1) ltac:(lia)) as Vnl.
  assert (Enl : pb (tree_dl X t) (n + 1) = Len X t (n + 1)) by (unfold Len; apply pb_small; exact Vnl).
  pose proof (Z.mod_pos_bound pl (2 ^ 64) ltac:(lia)) as Hplm.
  unfold Len in *. unfold SNEXT.
  destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En].
  - run_open X 40%nat [false; false; false; false; false; true; true]
        [RVal (ELit 0); RVal (EApp1 0 (EAdd (EVar 38) (ELit 1)))] HPS
        [S; 0; 0; 0; T; mc; n; c; 0; k; pl mod 2 ^ 64; mx; mn; SP; 0; 0].
        6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
            1-92: (SymSplitF6a.symF_go; scm).
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr].
    unfold SH. split; [kregs HR Hfr|]. regs_of HR Hfr.
  - run_open X 40%nat [false; false; false; false; false; true; false]
        [RVal (ELit 0); RVal (EApp1 0 (EAdd (EVar 38) (ELit 1)))] HPS
        [S; 0; 0; 0; T; mc; n; c; 0; k; pl mod 2 ^ 64; mx; mn; SP; 0; 0].
        6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
            1-92: (SymSplitF6a.symF_go; scm).
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr].
    unfold SH. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* ---- the next counts (f + 0x240 for nextlen <> 0, f + 0x280 for nextlen = 0): count := 0, (mx, mn) from nl and c,
   the previous length := c (the latch f + 0x104); to the head or the exit ---- *)
Definition cntsnz (c nl : Z) : Z * Z := if c =? nl then (6, 3) else (7, 4).

(* a count register: a closed word once the comparison of c and nl is decided: by conversion (no vm_compute: an open
   goal is left open) *)
Local Ltac cnt_reg HR :=
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A;
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    first [ reflexivity | idtac ]
  end.

Lemma tnzA : forall regs m n c nl,
  SG regs n c nl -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 < nl < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x240)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (SNEXT n) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ SH R (n + 1) c nl 0 (fst (cntsnz c nl)) (snd (cntsnz c nl))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb HSP47 HSPH Hmc Ht.
  intros regs m n c nl HG Hn Hc Hnl. gregs HG.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hmc as Hmc'.
  pose proof Htt2 as Htt2'. pose proof HSPH as HSPH'. unfold HIGHMEM_LO, SCT_FRAME6a in HSPH'.
  unfold cntsnz, SNEXT. unfold SH. replace (c mod 2 ^ 64) with c by (symmetry; apply Z.mod_small; lia).
  destruct (Z.eqb_spec c nl) as [Ecn|Ecn]; destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En]; cbn [fst snd].
  - subst c. run ds 20%nat [true] NoReads GPS [S; 0; 0; 0; T; mc; n; nl; nl; 0; 0; 0; 0; SP; 0; 0].
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. split; [kregs HR Hfr|]. regs_of HR Hfr.
    all: try cnt_reg HR.
  - subst c. run ds 20%nat [false] NoReads GPS [S; 0; 0; 0; T; mc; n; nl; nl; 0; 0; 0; 0; SP; 0; 0].
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. split; [kregs HR Hfr|]. regs_of HR Hfr.
    all: try cnt_reg HR.
  - run_open ds 20%nat [true] NoReads GPS [S; 0; 0; 0; T; mc; n; c; nl; 0; 0; 0; 0; SP; 0; 0].
        6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
            1-78: (SymSplitF6a.symF_go; scm).
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. split; [kregs HR Hfr|]. regs_of HR Hfr.
    all: try cnt_reg HR.
  - run_open ds 20%nat [false] NoReads GPS [S; 0; 0; 0; T; mc; n; c; nl; 0; 0; 0; 0; SP; 0; 0].
        6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
            1-78: (SymSplitF6a.symF_go; scm).
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. split; [kregs HR Hfr|]. regs_of HR Hfr.
    all: try cnt_reg HR.
Qed.

Lemma tzA : forall regs m n c,
  SG regs n c 0 -> 0 <= n <= mc -> 0 <= c <= 15 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x280)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (SNEXT n) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ SH R (n + 1) c 0 0 138 3
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb HSP47 HSPH Hmc Ht.
  intros regs m n c HG Hn Hc. gregs HG.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hmc as Hmc'.
  pose proof Htt2 as Htt2'. pose proof HSPH as HSPH'. unfold HIGHMEM_LO, SCT_FRAME6a in HSPH'.
  unfold SNEXT. unfold SH. replace (c mod 2 ^ 64) with c by (symmetry; apply Z.mod_small; lia).
  destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En].
  - run_open ds 20%nat [true] NoReads GPS [S; 0; 0; 0; T; mc; n; c; 0; 0; 0; 0; 0; SP; 0; 0].
        6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
            1-78: (SymSplitF6a.symF_go; scm).
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. split; [kregs HR Hfr|]. regs_of HR Hfr.
  - run_open ds 20%nat [false] NoReads GPS [S; 0; 0; 0; T; mc; n; c; 0; 0; 0; 0; 0; SP; 0; 0].
        6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
            1-78: (SymSplitF6a.symF_go; scm).
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* ---- the exit (f + 0x2f0) and the epilogue: the eleven saves reloaded, ret ---- *)
Let Hret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra := sca_ret _ _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac csave HR :=
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_u | f_equal; lia] end.

Lemma epiA : forall regs m regs0,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> FRM m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 1 = ra ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x2f0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ra /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 9 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 18
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 19 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 20 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 21
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 22 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 23 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 24
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 25 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBP = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb HRF HSP47 HSPH Hmc Hret Ht.
  intros regs m regs0 K2 HF P1.
  destruct HF as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25).
  rewrite P1 in F1.
  unfold cell in F1, F8, F9, F18, F19, F20, F21, F22, F23, F24, F25.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hmc as Hmc'.
  pose proof Htt2 as Htt2'. pose proof HSPH as HSPH'. unfold HIGHMEM_LO, SCT_FRAME6a in HSPH'.
  pose proof (u64_range ra) as U1.
  pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25.
  run_open ds 40%nat (@nil bool)
      [RVal (EVar 48); RVal (EVar 49); RVal (EVar 50); RVal (EVar 51); RVal (EVar 52); RVal (EVar 53); RVal (EVar 54);
       RVal (EVar 55); RVal (EVar 56); RVal (EVar 57); RVal (EVar 58)]
      [(2, EVar 45)]
      [S; 0; 0; 0; T; mc; 0; 0; 0; 0; 0; 0; 0; SP; 0; 0;
       bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9);
       bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20);
       bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23);
       bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25)].
      6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
      3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
        1-80: (SymSplitF6a.symF_go; scm).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      (* ret masks bit 0: ret_ok says that leaves ra *)
      let ER := fresh "ER" in
      assert (ER : zw (Z.land (bv_unsigned ra) (-2)) = ra)
        by (transitivity (v_jalr ra 0); [unfold v_jalr, jalr_tgtZ; rewrite Z.add_0_r; reflexivity | exact Hret]);
      exists R; split; [rewrite <- ER; exact Hms|]; clear Hms;
      repeat split; first [ fr_weak Hfr | csave HR | idtac ]
  end.
Qed.

(* ---- the emit (f + 0x164): the bl_tree counts' update (the model's ScanTree6u.sc_upd), each store behind UBSan's
   alignment / index / pointer tests and its shadow check; to the next counts ---- *)
Lemma wrap16_szwrap16_add : forall x y, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 16 x + y) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (x + y).
Proof using.
  intros x y. rewrite !wrap16_mod'. rewrite <- Zplus_mod_idemp_l, (szwrap_eqm 16 x) by lia. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.
Lemma wrap16_pb_add : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) i y, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb b i + y) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get b i + y).
Proof using. intros b i y. unfold pb. rewrite !wrap16_mod'. change 65536 with (2 ^ 16). rewrite Zplus_mod_idemp_l. reflexivity. Qed.
Lemma wrap16_szpb_add : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) i y, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb b i) + y) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get b i + y).
Proof using. intros b i y. rewrite wrap16_szwrap16_add. apply wrap16_pb_add. Qed.

(* a store into the bl_tree's count column: E1/BitsLib.BR_st_fc at the address the walk computes *)
Lemma BR_st_blfc_at : forall m Y i v a,
  BRm m Y -> 0 <= i < 39 -> a = S + 2748 + 4 * i ->
  BRm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (Z_to_le_bytes 2 v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_tree_fc Y OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_fc Y OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TB) i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 v))).
Proof using HFS HLb.
  intros m Y i v a HB Hi ->. change (S + 2748) with (S + toff TB).
  apply (BR_st_fc _ _ _ _ F mem0 S p PBL HLb HFS); [exact HB | cbn; lia].
Qed.

Definition STGT (nl : Z) : word :=
  if nl =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x280)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x240)) : word).

Local Ltac ag_keep HAG :=
  repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
          [ | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia
            | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; unfold GSF; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia ]);
  exact HAG.
Local Ltac ags_keep :=
  repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
          [ | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia
            | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; unfold GS; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia ]);
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl.
Local Ltac sgregs HR Hfr := split; [| fr_weak Hfr]; unfold SG; split; [kregs HR Hfr|]; regs_of HR Hfr.
Local Ltac upd_fin Hms HR Hfr HB HAG HF i1 i2 :=
  lazymatch type of Hms with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
      lazymatch M with
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a1) (Z_to_le_bytes 2 ?v1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a2) (Z_to_le_bytes 2 ?v2) =>
          let H1 := fresh "HBR" in let H2 := fresh "HBR" in
          pose proof (BR_st_blfc_at M0 _ i1 v1 a1 HB ltac:(lia) ltac:(lia)) as H1;
          pose proof (BR_st_blfc_at _ _ i2 v2 a2 H1 ltac:(lia) ltac:(lia)) as H2; clear H1;
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_eqst; [exact H2|] |];
          [ | split; [ag_keep HAG|]; split; [apply (FRM_keep M0 M _); [ags_keep | exact HF] | sgregs HR Hfr] ]
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a1) (Z_to_le_bytes 2 ?v1) =>
          let H1 := fresh "HBR" in
          pose proof (BR_st_blfc_at M0 _ i1 v1 a1 HB ltac:(lia) ltac:(lia)) as H1;
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_eqst; [exact H1|] |];
          [ | split; [ag_keep HAG|]; split; [apply (FRM_keep M0 M _); [ags_keep | exact HF] | sgregs HR Hfr] ]
      end
  end.
Local Ltac freq_eq :=
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_Freq, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.Freq; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_fc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_tree_fc scF]; dsred;
  repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia);
  repeat first [ reflexivity | lia
               | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get_set_other by lia
               | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 ?a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ?b ?i + ?y) =>
                   replace a with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb b i) + y) by lia; apply wrap16_szpb_add end
               | f_equal ].

(*                    updA's Qed split by its two case splits: the ten runs in three lemmas, updA (statement unchanged) applies them *)
Lemma updA_c1 : forall regs m X regs0 n pl c nl k mx mn,
  BRm m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GSF mem m -> FRM m regs0 -> SD regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 ->
  0 <= nl < 65536 -> 0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 -> (pl = -1 \/ 0 <= pl <= 15) ->
  (forall i, 0 <= i < 39 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_fc X) i < 65536) ->
  k + 1 < mn ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x164)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (STGT nl) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ BRm m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.sc_upd X mn c pl (k + 1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GSF mem m' /\ FRM m' regs0
    /\ SG R n c nl
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAS HCF HFS HLb HRS HRSs HSP47 HSPH HSS HUB Hmc Ht.
  intros regs m X regs0 n pl c nl k mx mn HB HAG HF HSD Hn Hc Hnl Hk Hmx Hmn Hpl Hty Pc1.
  open_br HB HAG. dregs HSD.
  assert (Hplm : pl mod 2 ^ 64 = pl \/ (pl mod 2 ^ 64 = 18446744073709551615 /\ pl = -1)).
  { destruct Hpl as [-> | Hp]; [right; split; reflexivity | left; apply Z.mod_small; lia]. }
  pose proof (Z.mod_pos_bound pl (2 ^ 64) ltac:(lia)) as Hplb.
  assert (HNOT : Z.lxor (S + 2748) (-1) = - (S + 2748) - 1)
    by (rewrite Z.lxor_m1_r; unfold Z.lnot; lia).
  assert (Evc : forall i, 0 <= i < 39 -> pb (ds_bl_tree_fc X) i = arr_get (ds_bl_tree_fc X) i)
    by (intros i Hi; apply pb_small; apply Hty; exact Hi).
  pose proof (Evc c ltac:(lia)) as Evc0. pose proof (Evc 16 ltac:(lia)) as Ev16.
  pose proof (Evc 17 ltac:(lia)) as Ev17. pose proof (Evc 18 ltac:(lia)) as Ev18.
  unfold STGT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.sc_upd. change REP_3_6 with 16. change REPZ_3_10 with 17. change REPZ_11_138 with 18.
  destruct (Z.ltb_spec (k + 1) mn) as [Cm|Cm].
  { destruct (Z.eqb_spec nl 0) as [Enl|Enl].
    - run_open X 40%nat [false; false; false; false; false; false] [RVal (ELit 0); RVal (EApp1 1 (EVar 39))] DPS
          [S; 0; 0; 0; T; mc; n; c; nl; k; pl mod 2 ^ 64; mx; mn; SP; 0; 0].
          6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
          3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
                89-95: (SymSplitF6a.symF_go; scm).
                1-88: (SymSplitF6a.symF_go; scm).
      upd_fin Hms HR Hfr HB HAG HF c c. all: try freq_eq.
    - run_open X 40%nat [false; false; false; false; false; true] [RVal (ELit 0); RVal (EApp1 1 (EVar 39))] DPS
          [S; 0; 0; 0; T; mc; n; c; nl; k; pl mod 2 ^ 64; mx; mn; SP; 0; 0].
          6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
          3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
                89-95: (SymSplitF6a.symF_go; scm).
                1-88: (SymSplitF6a.symF_go; scm).
      upd_fin Hms HR Hfr HB HAG HF c c. all: try freq_eq.
  }
  exfalso; lia.

Qed.

Lemma updA_c2 : forall regs m X regs0 n pl c nl k mx mn,
  BRm m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GSF mem m -> FRM m regs0 -> SD regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 ->
  0 <= nl < 65536 -> 0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 -> (pl = -1 \/ 0 <= pl <= 15) ->
  (forall i, 0 <= i < 39 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_fc X) i < 65536) ->
  mn <= k + 1 -> c = 0 ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x164)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (STGT nl) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ BRm m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.sc_upd X mn c pl (k + 1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GSF mem m' /\ FRM m' regs0
    /\ SG R n c nl
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAS HCF HFS HLb HRS HRSs HSP47 HSPH HSS HUB Hmc Ht.
  intros regs m X regs0 n pl c nl k mx mn HB HAG HF HSD Hn Hc Hnl Hk Hmx Hmn Hpl Hty Pc2a Pc2b.
  open_br HB HAG. dregs HSD.
  assert (Hplm : pl mod 2 ^ 64 = pl \/ (pl mod 2 ^ 64 = 18446744073709551615 /\ pl = -1)).
  { destruct Hpl as [-> | Hp]; [right; split; reflexivity | left; apply Z.mod_small; lia]. }
  pose proof (Z.mod_pos_bound pl (2 ^ 64) ltac:(lia)) as Hplb.
  assert (HNOT : Z.lxor (S + 2748) (-1) = - (S + 2748) - 1)
    by (rewrite Z.lxor_m1_r; unfold Z.lnot; lia).
  assert (Evc : forall i, 0 <= i < 39 -> pb (ds_bl_tree_fc X) i = arr_get (ds_bl_tree_fc X) i)
    by (intros i Hi; apply pb_small; apply Hty; exact Hi).
  pose proof (Evc c ltac:(lia)) as Evc0. pose proof (Evc 16 ltac:(lia)) as Ev16.
  pose proof (Evc 17 ltac:(lia)) as Ev17. pose proof (Evc 18 ltac:(lia)) as Ev18.
  unfold STGT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.sc_upd. change REP_3_6 with 16. change REPZ_3_10 with 17. change REPZ_11_138 with 18.
  destruct (Z.ltb_spec (k + 1) mn) as [Cm|Cm].
  { exfalso; lia. }
  replace (k + 1 <=? 10) with (k <=? 9) by (destruct (Z.leb_spec (k + 1) 10), (Z.leb_spec k 9); try reflexivity; lia).
  destruct (Z.eqb_spec c 0) as [Cz|Cz]; cbn [negb].
  { subst c.
    destruct (Z.leb_spec k 9) as [Kn9|Kn9]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
    - run_open X 40%nat [true; true; false; false; false; false; false] [RVal (ELit 0); RVal (EApp1 1 (ELit 17))] DPS
          [S; 0; 0; 0; T; mc; n; 0; nl; k; pl mod 2 ^ 64; mx; mn; SP; 0; 0].
          6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
          3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
                90-96: (SymSplitF6a.symF_go; scm).
                1-89: (SymSplitF6a.symF_go; scm).
      upd_fin Hms HR Hfr HB HAG HF 17 17. all: try freq_eq.
    - run_open X 40%nat [true; true; false; false; false; false; true] [RVal (ELit 0); RVal (EApp1 1 (ELit 17))] DPS
          [S; 0; 0; 0; T; mc; n; 0; nl; k; pl mod 2 ^ 64; mx; mn; SP; 0; 0].
          6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
          3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
                9-96: (SymSplitF6a.symF_go; scm).
                1-8: (SymSplitF6a.symF_go; scm).
      upd_fin Hms HR Hfr HB HAG HF 17 17. all: try freq_eq.
    - run_open X 40%nat [true; true; true; false; false; false; false] [RVal (ELit 0); RVal (EApp1 1 (ELit 18))] DPS
          [S; 0; 0; 0; T; mc; n; 0; nl; k; pl mod 2 ^ 64; mx; mn; SP; 0; 0].
          6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
          3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
                90-96: (SymSplitF6a.symF_go; scm).
                1-89: (SymSplitF6a.symF_go; scm).
      upd_fin Hms HR Hfr HB HAG HF 18 18. all: try freq_eq.
    - run_open X 40%nat [true; true; true; false; false; false; true] [RVal (ELit 0); RVal (EApp1 1 (ELit 18))] DPS
          [S; 0; 0; 0; T; mc; n; 0; nl; k; pl mod 2 ^ 64; mx; mn; SP; 0; 0].
          6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
          3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
                9-96: (SymSplitF6a.symF_go; scm).
                1-8: (SymSplitF6a.symF_go; scm).
      upd_fin Hms HR Hfr HB HAG HF 18 18. all: try freq_eq.
  }
  exfalso; lia.

Qed.

Lemma updA_c3 : forall regs m X regs0 n pl c nl k mx mn,
  BRm m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GSF mem m -> FRM m regs0 -> SD regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 ->
  0 <= nl < 65536 -> 0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 -> (pl = -1 \/ 0 <= pl <= 15) ->
  (forall i, 0 <= i < 39 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_fc X) i < 65536) ->
  mn <= k + 1 -> c <> 0 ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x164)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (STGT nl) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ BRm m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.sc_upd X mn c pl (k + 1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GSF mem m' /\ FRM m' regs0
    /\ SG R n c nl
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAS HCF HFS HLb HRS HRSs HSP47 HSPH HSS HUB Hmc Ht.
  intros regs m X regs0 n pl c nl k mx mn HB HAG HF HSD Hn Hc Hnl Hk Hmx Hmn Hpl Hty Pc3a Pc3b.
  open_br HB HAG. dregs HSD.
  assert (Hplm : pl mod 2 ^ 64 = pl \/ (pl mod 2 ^ 64 = 18446744073709551615 /\ pl = -1)).
  { destruct Hpl as [-> | Hp]; [right; split; reflexivity | left; apply Z.mod_small; lia]. }
  pose proof (Z.mod_pos_bound pl (2 ^ 64) ltac:(lia)) as Hplb.
  assert (HNOT : Z.lxor (S + 2748) (-1) = - (S + 2748) - 1)
    by (rewrite Z.lxor_m1_r; unfold Z.lnot; lia).
  assert (Evc : forall i, 0 <= i < 39 -> pb (ds_bl_tree_fc X) i = arr_get (ds_bl_tree_fc X) i)
    by (intros i Hi; apply pb_small; apply Hty; exact Hi).
  pose proof (Evc c ltac:(lia)) as Evc0. pose proof (Evc 16 ltac:(lia)) as Ev16.
  pose proof (Evc 17 ltac:(lia)) as Ev17. pose proof (Evc 18 ltac:(lia)) as Ev18.
  unfold STGT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.sc_upd. change REP_3_6 with 16. change REPZ_3_10 with 17. change REPZ_11_138 with 18.
  destruct (Z.ltb_spec (k + 1) mn) as [Cm|Cm].
  { exfalso; lia. }
  replace (k + 1 <=? 10) with (k <=? 9) by (destruct (Z.leb_spec (k + 1) 10), (Z.leb_spec k 9); try reflexivity; lia).
  destruct (Z.eqb_spec c 0) as [Cz|Cz]; cbn [negb].
  { exfalso; lia. }
  destruct (Z.eqb_spec c pl) as [Ecp|Ecp]; cbn [negb]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - run_open X 40%nat [true; false; false; true; false; false; true] [RVal (ELit 0); RVal (EApp1 1 (ELit 16))] DPS
        [S; 0; 0; 0; T; mc; n; c; nl; k; pl mod 2 ^ 64; mx; mn; SP; 0; 0].
        6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
            91-96: (SymSplitF6a.symF_go; scm).
            90: (SymSplitF6a.symF_go; scm).
            1-89: (SymSplitF6a.symF_go; scm).
    upd_fin Hms HR Hfr HB HAG HF 16 16. all: try freq_eq.
  - run_open X 40%nat [true; false; false; true; false; false; false] [RVal (ELit 0); RVal (EApp1 1 (ELit 16))] DPS
        [S; 0; 0; 0; T; mc; n; c; nl; k; pl mod 2 ^ 64; mx; mn; SP; 0; 0].
        6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
            90-96: (SymSplitF6a.symF_go; scm).
            1-89: (SymSplitF6a.symF_go; scm).
    upd_fin Hms HR Hfr HB HAG HF 16 16. all: try freq_eq.
  - run_open X 40%nat [true; false; true; false; false; false; false; false; false; true]
        [RVal (ELit 0); RVal (EApp1 1 (EVar 39)); RVal (ELit 0); RVal (EApp1 1 (ELit 16))] DPS
        [S; 0; 0; 0; T; mc; n; c; nl; k; pl mod 2 ^ 64; mx; mn; SP; 0; 0].
        6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
            99-109: (SymSplitF6a.symF_go; scm).
            98: (SymSplitF6a.symF_go; scm).
            51-97: (SymSplitF6a.symF_go; scm).
            1-50: (SymSplitF6a.symF_go; scm).
    upd_fin Hms HR Hfr HB HAG HF c 16. all: try freq_eq.
  - run_open X 40%nat [true; false; true; false; false; false; false; false; false; false]
        [RVal (ELit 0); RVal (EApp1 1 (EVar 39)); RVal (ELit 0); RVal (EApp1 1 (ELit 16))] DPS
        [S; 0; 0; 0; T; mc; n; c; nl; k; pl mod 2 ^ 64; mx; mn; SP; 0; 0].
        6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
        3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
            101-109: (SymSplitF6a.symF_go; scm).
            99-100: (SymSplitF6a.symF_go; scm).
            98: (SymSplitF6a.symF_go; scm).
            97: (SymSplitF6a.symF_go; scm).
            10-96: (SymSplitF6a.symF_go; scm).
            1-9: (SymSplitF6a.symF_go; scm).
    upd_fin Hms HR Hfr HB HAG HF c 16. all: try freq_eq.

Qed.

Lemma updA : forall regs m X regs0 n pl c nl k mx mn,
  BRm m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GSF mem m -> FRM m regs0 -> SD regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 ->
  0 <= nl < 65536 -> 0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 -> (pl = -1 \/ 0 <= pl <= 15) ->
  (forall i, 0 <= i < 39 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_fc X) i < 65536) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x164)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (STGT nl) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ BRm m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.sc_upd X mn c pl (k + 1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GSF mem m' /\ FRM m' regs0
    /\ SG R n c nl
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAS HCF HFS HLb HRS HRSs HSP47 HSPH HSS HUB Hmc Ht.
  intros regs m X regs0 n pl c nl k mx mn HB HAG HF HSD Hn Hc Hnl Hk Hmx Hmn Hpl Hty.
  destruct (Z.ltb_spec (k + 1) mn) as [Cm|Cm]; [exact (updA_c1 regs m X regs0 n pl c nl k mx mn HB HAG HF HSD Hn Hc Hnl Hk Hmx Hmn Hpl Hty Cm)|].
  destruct (Z.eqb_spec c 0) as [Cz|Cz]; [exact (updA_c2 regs m X regs0 n pl c nl k mx mn HB HAG HF HSD Hn Hc Hnl Hk Hmx Hmn Hpl Hty Cm Cz) | exact (updA_c3 regs m X regs0 n pl c nl k mx mn HB HAG HF HSD Hn Hc Hnl Hk Hmx Hmn Hpl Hty Cm Cz)].
Qed.

Lemma SH_sp : forall R n pl c k mx mn, SH R n pl c k mx mn -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP.
Proof using.
  intros R n pl c k mx mn (HK & _).
  destruct HK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K2). exact K2.
Qed.

(* ---- the loop, by induction on the iterations left (D6A/TfA_9.s1loopA's argument on the model's scan_tree_loop):
   from the head (f + 0x110) to the exit (f + 0x2f0) ---- *)
Lemma loopA : forall regs0 f n, 0 <= n -> mc + 1 - n <= Z.of_nat f ->
  forall regs m X pl c k mx mn,
    BRm m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GSF mem m -> FRM m regs0 -> SH regs n pl c k mx mn -> n <= mc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.BND pl c k mx mn -> c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.Len X t n ->
    (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_dl X t) i < 65536) ->
    (forall i, 0 <= i <= mc -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.Len X t i <= 15) ->
    (forall i, 0 <= i < 39 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_fc X) i < 65536) ->
    exists R m',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x110)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree + 0x2f0)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ BRm m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.scan_tree_loop (Z.to_nat (mc + 1 - n)) X t mc n pl c k mx mn)
      /\ FRM m' regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
      /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAS HCF HFS HLb HRS HRSs HSP47 HSPH HSS HUB Hmc Ht.
  intros regs0. induction f as [|f IH];
    intros n Hn0 Hf regs m X pl c k mx mn HB HAG HF HSH Hn HBd Ec Hdl Hl15 Hty; [exfalso; lia|].
  pose proof Hmc as Hmc'.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.BND_facts _ _ _ _ _ HBd) as (Bmx & Bmn & Bc0 & Bc1 & Bc2). pose proof HBd as (Bpl & Bc & Bk & Bcn).
  pose proof (Hdl (n + 1) ltac:(lia)) as R1.
  replace (Z.to_nat (mc + 1 - n)) with (Datatypes.S (Z.to_nat (mc + 1 - (n + 1)))) by lia.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.scan_loop_S'. replace (n <=? mc) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  set (nl := Len X t (n + 1)) in *.
  assert (Rnl : 0 <= nl < 65536) by (unfold nl, Len; exact R1).
  assert (LATCH : forall R' m' X' pl' c' k' mx' mn',
            BRm m' X' -> agree_out GSF mem m' -> FRM m' regs0 -> SH R' (n + 1) pl' c' k' mx' mn' ->
            (n + 1 <= mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.BND pl' c' k' mx' mn') -> c' = Len X' t (n + 1) ->
            (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl X' t) i < 65536) ->
            (forall i, 0 <= i <= mc -> 0 <= Len X' t i <= 15) ->
            (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X') i < 65536) ->
            exists R m'', mstepsF s6a_segs RNG (mkst R' (SNEXT n) m' s6a_rom)
                                  (mkst R ((waddr! (AddrAU.f_scan_tree + 0x2f0)) : word) m'' s6a_rom)
              /\ BRm m'' (scan_tree_loop (Z.to_nat (mc + 1 - (n + 1))) X' t mc (n + 1) pl' c' k' mx' mn')
              /\ FRM m'' regs0 /\ getr R 2 = zw SP
              /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr R' r)).
  { intros R' m' X' pl' c' k' mx' mn' HB' HAG' HF' HSH' HBd' Ec' Hdl' Hl15' Hty'. unfold SNEXT.
    destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En].
    - rewrite scan_loop_out by lia. exists R', m'. split; [apply mstepsF_refl|]. split; [exact HB'|].
      split; [exact HF'|]. split; [exact (SH_sp _ _ _ _ _ _ _ HSH') | intros r Hr; reflexivity].
    - apply (IH (n + 1) ltac:(lia) ltac:(lia) R' m' X' pl' c' k' mx' mn' HB' HAG' HF' HSH' ltac:(lia)
               (HBd' ltac:(lia)) Ec' Hdl' Hl15' Hty'). }
  destruct (Sumbool.sumbool_of_bool ((k + 1 <? mx) && (c =? nl))) as [CC|CC]; rewrite CC.
  - apply andb_prop in CC. destruct CC as [C1 C2]. apply Z.ltb_lt in C1. apply Z.eqb_eq in C2.
    destruct (h_contA regs m X n pl c k mx mn HB HAG HSH ltac:(lia) Bc Bk ltac:(lia) ltac:(lia) Hdl C1 C2)
      as (Ra & Hmsa & HSHa & Hfra).
    destruct (LATCH Ra m X pl nl (k + 1) mx mn HB HAG HF ltac:(rewrite <- C2; exact HSHa)
                ltac:(intros Hle; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.BND; rewrite <- C2; repeat split; try lia; exact Bcn) eq_refl
                Hdl Hl15 Hty)
      as (Rb & mb & Hmsb & HBb & HFb & K2b & Hfrb).
    exists Rb, mb. split; [eapply mstepsF_trans; [exact Hmsa | exact Hmsb]|]. split; [exact HBb|].
    split; [exact HFb|]. split; [exact K2b|]. intros r Hr. rewrite (Hfrb r Hr). exact (Hfra r Hr).
  - assert (Hcase : mx <= k + 1 \/ c <> nl).
    { apply Bool.andb_false_iff in CC. destruct CC as [C1|C1]; [apply Z.ltb_ge in C1; lia | apply Z.eqb_neq in C1; lia]. }
    destruct (h_emitA regs m X n pl c k mx mn HB HAG HSH ltac:(lia) Bc Bk ltac:(lia) ltac:(lia) Hdl Hcase)
      as (Rd & Hmsd & HSD & Hfrd).
    destruct (updA Rd m X regs0 n pl c nl k mx mn HB HAG HF HSD ltac:(lia) Bc ltac:(lia) Bk ltac:(lia) ltac:(lia) Bpl Hty)
      as (Ru & mu & Hmsu & HBu & HAGu & HFu & HSGu & Hfru).
    set (X' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.sc_upd X mn c pl (k + 1)) in *.
    assert (HTL : arr_len (ds_bl_tree_fc X) = 39).
    { destruct HB as (_ & _ & HL & _). unfold tree_lens in HL. tauto. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.sc_upd_typed X mn c pl (k + 1) Hty HTL) as [Hty' HTL']. fold X' in Hty', HTL'.
    assert (Hdl' : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl X' t) i < 65536).
    { intros i Hi. subst X'. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.sc_upd_tree_dl. apply Hdl; exact Hi. }
    assert (Hl15x : forall i, 0 <= i <= mc -> 0 <= Len X' t i <= 15)
      by (intros i Hi; subst X'; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.sc_upd_Len; apply Hl15; exact Hi).
    assert (Enl' : nl = Len X' t (n + 1)) by (subst X'; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.sc_upd_Len; reflexivity).
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.cnts_tree_counts. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.cnts in *; unfold STGT in *.
    destruct (Z.eqb_spec nl 0) as [E1|E1].
    + rewrite E1 in HSGu |- *.
      destruct (tzA Ru mu n c HSGu ltac:(lia) Bc) as (Rt & Hmst & HSHt & Hfrt).
      destruct (LATCH Rt mu X' c 0 0 138 3 HBu HAGu HFu HSHt
                  ltac:(intros Hle; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.BND, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.cnts; cbn; repeat split; lia)
                  ltac:(rewrite <- Enl'; symmetry; exact E1) Hdl' Hl15x Hty') as (Rb & mb & Hmsb & HBb & HFb & K2b & Hfrb).
      exists Rb, mb. split.
      { eapply mstepsF_trans; [exact Hmsd|]. eapply mstepsF_trans; [exact Hmsu|].
        eapply mstepsF_trans; [exact Hmst | exact Hmsb]. }
      split; [exact HBb|]. split; [exact HFb|]. split; [exact K2b|].
      intros r Hr. rewrite (Hfrb r Hr), (Hfrt r Hr), (Hfru r Hr). exact (Hfrd r Hr).
    + destruct (tnzA Ru mu n c nl HSGu ltac:(lia) Bc ltac:(lia)) as (Rt & Hmst & HSHt & Hfrt).
      unfold cntsnz in HSHt. rewrite (Z.eqb_sym c nl) in HSHt.
      destruct (Z.eqb_spec nl c) as [E2|E2]; cbn [fst snd] in HSHt.
      * destruct (LATCH Rt mu X' c nl 0 6 3 HBu HAGu HFu HSHt
                    ltac:(intros Hle; pose proof (Hl15 (n + 1) ltac:(lia)) as L15; fold nl in L15;
                          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.BND, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.cnts;
                          replace (nl =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
                          rewrite E2, Z.eqb_refl; repeat split; lia)
                    Enl' Hdl' Hl15x Hty') as (Rb & mb & Hmsb & HBb & HFb & K2b & Hfrb).
        exists Rb, mb. split.
        { eapply mstepsF_trans; [exact Hmsd|]. eapply mstepsF_trans; [exact Hmsu|].
          eapply mstepsF_trans; [exact Hmst | exact Hmsb]. }
        split; [exact HBb|]. split; [exact HFb|]. split; [exact K2b|].
        intros r Hr. rewrite (Hfrb r Hr), (Hfrt r Hr), (Hfru r Hr). exact (Hfrd r Hr).
      * destruct (LATCH Rt mu X' c nl 0 7 4 HBu HAGu HFu HSHt
                    ltac:(intros Hle; pose proof (Hl15 (n + 1) ltac:(lia)) as L15; fold nl in L15;
                          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.BND, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.cnts;
                          replace (nl =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
                          replace (nl =? c) with false by (symmetry; apply Z.eqb_neq; lia); repeat split; lia)
                    Enl' Hdl' Hl15x Hty') as (Rb & mb & Hmsb & HBb & HFb & K2b & Hfrb).
        exists Rb, mb. split.
        { eapply mstepsF_trans; [exact Hmsd|]. eapply mstepsF_trans; [exact Hmsu|].
          eapply mstepsF_trans; [exact Hmst | exact Hmsb]. }
        split; [exact HBb|]. split; [exact HFb|]. split; [exact K2b|].
        intros r Hr. rewrite (Hfrb r Hr), (Hfrt r Hr), (Hfru r Hr). exact (Hfrd r Hr).
Qed.

Lemma scan_tree_SL :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.scan_tree ds t mc
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.scan_tree_loop (Z.to_nat (mc + 1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_Len ds t (mc + 1) 65535) t mc 0 (-1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.Len ds t 0) 0 (fst cnts0) (snd cnts0).
Proof using. unfold scan_tree, cnts0. destruct (Len ds t 0 =? 0); reflexivity. Qed.

(* ---- the walk: the prologue, the loop to the exit, the epilogue ---- *)
Theorem scan_tree_runA : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_scan_tree) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ BRm m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.scan_tree ds t mc)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ScanTreeB6a.SCT_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAS HB0 HCF HFS HLb HRF HRI HRS HRSs HSB HSP47 HSPH HSS HUB Hmc Hret Ht.
  intros regs P10 P11 P12 P2 P1.
  pose proof Hmc as Hmc'.
  destruct (pro_sA regs P10 P11 P12 P2) as (R1 & m1 & Hms1 & HB1 & HAG1 & HF1 & HSH1 & Hfr1).
  set (X1 := set_Len ds t (mc + 1) 65535) in *.
  assert (HTLt : arr_len (tree_dl ds t) = tsize t).
  { pose proof HB0 as (_ & _ & HL & _). apply (tree_lens_dl ds t) in HL. exact HL. }
  assert (EL : forall i, i <> mc + 1 -> Len X1 t i = Len ds t i).
  { intros i Hi. subst X1. rewrite Len_set_Len by (rewrite HTLt; lia).
    replace (mc + 1 =? i) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  assert (Hdl1 : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl X1 t) i < 65536).
  { intros i Hi. subst X1. unfold set_Len, set_Dad.
    rewrite tree_dl_set_tree_dl. rewrite arr_get_set.
    destruct (_ && _); [rewrite wrap16_mod'; change (2 ^ 16) with 65536; apply Z.mod_pos_bound; lia
                       | apply (sca_dl _ _ _ _ _ _ _ _ _ _ _ _ HH); exact Hi]. }
  assert (Hl151 : forall i, 0 <= i <= mc -> 0 <= Len X1 t i <= 15)
    by (intros i Hi; rewrite EL by lia; apply (sca_len _ _ _ _ _ _ _ _ _ _ _ _ HH); exact Hi).
  assert (Hty1 : forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X1) i < 65536).
  { intros i Hi. subst X1. destruct Ht as [-> | ->]; exact (sca_bc _ _ _ _ _ _ _ _ _ _ _ _ HH i Hi). }
  assert (HBD0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.BND (-1) (Len ds t 0) 0 (fst cnts0) (snd cnts0)).
  { pose proof (sca_len _ _ _ _ _ _ _ _ _ _ _ _ HH 0 ltac:(lia)) as L0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.BND, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.ScanTree6u.cnts, cnts0.
    destruct (Z.eqb_spec (Len ds t 0) 0); cbn [fst snd]; [repeat split; lia|].
    replace (Len ds t 0 =? -1) with false by (symmetry; apply Z.eqb_neq; lia). repeat split; lia. }
  destruct (loopA regs (Datatypes.S (Z.to_nat (mc + 1))) 0 ltac:(lia) ltac:(lia) R1 m1 X1 (-1) (Len ds t 0) 0
              (fst cnts0) (snd cnts0) HB1 HAG1 HF1 HSH1 ltac:(lia) HBD0 ltac:(symmetry; apply EL; lia) Hdl1 Hl151 Hty1)
    as (R2 & m2 & Hms2 & HB2 & HF2 & K22 & Hfr2).
  destruct (epiA R2 m2 regs K22 HF2 P1)
    as (R3 & Hms3 & E1 & E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E2 & Hfr3).
  exists R3, m2. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
  split; [rewrite scan_tree_SL; replace (mc + 1 - 0) with (mc + 1) in HB2 by lia; exact HB2|].
  split; [rewrite E2, P2; reflexivity|].
  apply (frame_fix R3 regs 1%bv); [rewrite E1, P1; reflexivity|].
  apply (frame_fix R3 regs 2%bv); [rewrite E2, P2; reflexivity|].
  apply (frame_fix R3 regs 8%bv); [exact E8|]. apply (frame_fix R3 regs 9%bv); [exact E9|].
  apply (frame_fix R3 regs 18%bv); [exact E18|]. apply (frame_fix R3 regs 19%bv); [exact E19|].
  apply (frame_fix R3 regs 20%bv); [exact E20|]. apply (frame_fix R3 regs 21%bv); [exact E21|].
  apply (frame_fix R3 regs 22%bv); [exact E22|]. apply (frame_fix R3 regs 23%bv); [exact E23|].
  apply (frame_fix R3 regs 24%bv); [exact E24|]. apply (frame_fix R3 regs 25%bv); [exact E25|].
  intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.

Theorem scan_tree_run6aF_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ScanTreeB6a.scan_tree_run6aF.
Proof using.
  unfold scan_tree_run6aF.
  intros RNG F mem0 mem S p PBL ds ra sp t mc regs Hret HLb HFS HCF HB Ht Hmc Hlen Hdl Hbc HUB
    HSB HSS HAS HSPH HSP47 P10 P11 P12 P2 P1 HRI HRF HRS HRSs.
  assert (HH : SCHa F mem0 mem S p PBL ds ra sp t mc RNG) by (constructor; assumption).
  unfold A6A_SCAN_TREE.
  replace (zw AddrAU.f_scan_tree) with ((waddr! AddrAU.f_scan_tree) : word) by (apply bv_eq; reflexivity).
  exact (scan_tree_runA F mem0 mem S p PBL ds ra sp t mc RNG HH regs P10 P11 P12 P2 P1).
Qed.

End FXG.
