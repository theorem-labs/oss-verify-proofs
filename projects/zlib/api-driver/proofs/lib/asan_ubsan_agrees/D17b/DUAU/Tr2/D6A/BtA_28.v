(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/BtA_28.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/D6A/BtA_28.v md5                                  (five-pattern guard OK):                                      +
                  , then                +                 (                  ). Dis compare (                  ): build_tree
   (8372 / 8372 bytes) and pqdownheap (1260 / 1260) are EQUAL (symbolic) on the AU r2 pin and the 11-15 Both 17b asan-ubsan
   build; __asan_stack_malloc_1 EQUAL (         's compare). port_r4: defl/both/port-bt*.tsv; retarget_r5 over the      AddrAU.
   Hand edits after the port: none. Symbol plus offset only. *)
(*                                    (                   rule;                      ): the 11-15 decimal values retarget_r5 leaves, by AddrAU names in the placed ASan twin's spellings: 1 x the 11-15 image range. The u16 bounds `< 65536` stay. *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH (                 ): build_tree on the both image, part 28:
   the fake frame's path, f + 0x74 .. the return, the whole call (bt_mainA) and the layer statement's proof
   (build_tree_run6aF_ok: its statement is the laid Both/D6A/TreesApiF6a's, word for word). Template: the ASan
   D6A/BtA_28.v fc57ca62, with the counted edits of                                for seat G's ruled rows 52-61
   and       's laid BtA_18          / BtA_20 26348963: the frame 480, the shadow base in x27, S in the frame cell
   sa + 280 (call_phase's post gives it; the fake path passes it to the walk as it is), the walk's both statement
   (one write summary WW Fk; no memset window), sel_fakeA's x14, GCB's ten registers, ep_fakeA's x28 / x9 / x8.
   The frame's shadow at the end (HSKF): stack_malloc's window [sa - 4096, sa) keeps call_phase's zero shadow (HSK2)
   through the walk's and the epilogue's writes (HAGW); the template used the memset window's from the walk's post.
   The Abbreviations of BtA_26W's facts carry       's closed argument lists (its note of                      
   walk_ctx takes HIMG behind HAS).
   The Abbreviation of my BtA_27's path_realA is the template's, letter for letter: BtA_27 fixes that closed list
   by a `Proof using` line. *)
(* reloc14 8e80c3e6455b5fb8ace7e3a69f86caeb *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 28: the fake frame's path,
   +0x74 .. the return (the walk, the epilogue, the slot flag, fake_release_a), the whole call (bt_mainA), and
   its proof of TreesApiF6a r8's build_tree_run6aF (build_tree_run6aF_ok). F4 (r8): the live blocks' keep, as every
   write off the state is the stack, the fresh frame, its shadow or its slot flag (BtKeepA). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel
  CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame Step CellBridge Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrInitApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_18. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_20. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_23. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_23W. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_24. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_25.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_26. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_26W. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_27. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtKeepA.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Local Abbreviation FKBa c F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).
Local Abbreviation cell1_byte := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26.cell1_byte.
Local Abbreviation wr_at_mapped := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26.wr_at_mapped.
Local Abbreviation agree_app_l := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26.agree_app_l.

Section Asm.
Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate -> list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameHeapA.aheap_frame_a AHEAPa CI.

Local Abbreviation heap_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26.heap_keep AHEAPa CI HFH).
Local Abbreviation acr_stack := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26.acr_stack CI).
Local Abbreviation acr_stack_sh := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26.acr_stack_sh CI).
Local Abbreviation acr_block := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26.acr_block CI).
Local Abbreviation acr_fake_sh := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26.acr_fake_sh CI).

(* ---------------- the call's context: TreesApiF6a r8's build_tree_run6aF premises ---------------------- *)
Section Main.
Variables (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock)
          (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (mem0 mem : word -> option byte) (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (PBL : Z)
          (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word) (sp : Z) (t : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_id) (regs : bvmap 5 word).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p).
Hypothesis HSM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 1.
Hypothesis HFR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
Hypothesis HAM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memset_run6aFk.
Hypothesis HLb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH F S p PBL.
Hypothesis HFS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges F S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis Hret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra.
Hypothesis HS8 : S mod 8 = 0.
Hypothesis HBR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL mem ds.
Hypothesis HRC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRodA6a.trees_rod_clearA mem.
Hypothesis HSAFE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GenBitlenModel.bt_safe ds t.
Hypothesis Hcf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.call_frame F mem S PB PBL sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a.
Hypothesis P10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S.
Hypothesis P11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.dsc_off t).
Hypothesis P2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp.
Hypothesis P1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra.
Hypothesis HAH : AHEAPa L RNG st LB mem.
Hypothesis HFK : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x.
Hypothesis HSF : S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= S.
Hypothesis HPF : PB + PBL <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= PB.
Hypothesis P4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A.
Hypothesis HLIVE : exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= S /\ S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b.
Hypothesis HRT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mem.
Hypothesis HMI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem.
Hypothesis HSB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem.
Hypothesis HSZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis HAS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis HRW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.rwin mem S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis HTT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz mem.
Hypothesis HSK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a.
Hypothesis HSW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a.
Hypothesis HIMG : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI).
Hypothesis HSP1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a <= sp.
Hypothesis HSP2 : sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L.
Hypothesis HRI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
Hypothesis HRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a.
Hypothesis HRFs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a)).
Hypothesis HRS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis HRSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE)).
Hypothesis HWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis HAFK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG.
Hypothesis HRTAB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TAB_SH_LO (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TAB_SH_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TAB_SH_LO).
Hypothesis HRDESC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.DESC_SH_LO (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.DESC_SH_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.DESC_SH_LO).
(* r6 *)
Hypothesis HPBA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng PB PBL.
Hypothesis HAF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a.
Hypothesis HFKB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ).
(* r8: every live block in the client windows *)
Hypothesis HLBK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtKeepA.lb_ablk LB.

(* BtA_26's facts over this Section's context *)
Local Abbreviation sa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26W.sa sp).
Local Abbreviation EXT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26W.EXT sp).
Local Abbreviation GC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26W.GC L sp).
Local Abbreviation CALLCLOB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26W.CALLCLOB.
Local Abbreviation sp_hi := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26W.sp_hi S sp HAS HSP1 HAF).
Local Abbreviation sa_f := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26W.sa_f S sp HAS HSP1 HAF).
Local Abbreviation fake_place := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26W.fake_place L HFKB).
Local Abbreviation al_fake8 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26W.al_fake8 L S).
Local Abbreviation ext_rng := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26W.ext_rng S sp HAS HSP1 HAF).
Local Abbreviation desc_rng := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26W.desc_rng RNG HRDESC).
Local Abbreviation tab_rng := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26W.tab_rng RNG HRTAB).
Local Abbreviation walk_ctx := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26W.walk_ctx RNG L F mem0 mem S p PBL ds ra sp HLb HFS Hret HS8 HBR HRC Hcf HFK
  HSF HPF HSZ HAS HIMG HSP1 HRI HRF HRFs HRS HRSs HPBA HAF HFKB).
Local Abbreviation walk_pre := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26W.walk_pre L F mem S p PBL sp t Hcf HRT HMI HAS HRW HTT HSP1 HAF HFKB).
Local Abbreviation call_phase := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_26W.call_phase AHEAPa CI HFH RNG L st LB F mem S p PBL ra sp t regs HSM HLb Hcf
  P10 P11 P2 P1 HAH P4 HRT HMI HAS HSK HSP1 HSP2 HRI HRF HAFK HAF HFKB).

Local Abbreviation path_realA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_27.path_realA AHEAPa CI HFH RNG L st LB F mem0 mem S p PBL ds ra sp t regs
  HAM HLb HFS Hret HS8 HBR HRC HSAFE Hcf P2 P1 HFK HSF HPF HLIVE HRT HMI HSZ HAS HRW HTT HSK HSW HIMG HSP1 HRI HRF
  HRFs HRS HRSs HWS HRTAB HRDESC HPBA HAF HFKB HLBK).

Local Abbreviation SHF FBa := (FBa / 2 ^ 3 + 2147450880).

(* the fake frame's slot-flag cell, the last of stack_malloc's five *)
Lemma rw_flag_cell : forall m F0 (j0 j1 j2 fl : word) junk,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m F0
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1 - 32)) junk; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 fl] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (F0 + 120) 8 (bv_unsigned fl).
Proof using.
  intros m F0 j0 j1 j2 fl junk H. apply CellBridge.cell_ov.
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells_read s6a_segs m F0 _ 120 (Cells.C8 fl) H eq_refl).
Qed.

(* r8: the fake path's writes off the state are the stack, the fresh frame, its shadow and its slot flag, none of them
   in the live blocks' footprint *)
Lemma keep_fakeA : forall m2 m' Fk,
  Fk mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk Fk (Fk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 4096 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 Fk < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864 ->
  (forall a, (Fk <= a < Fk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1 \/ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 Fk) -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block LB a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_23W.WW S sa Fk ++ [(SHF Fk, 16); (Fk, 8); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 Fk, 1)]) m2 m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out [(sp - 480, 480)] LB mem m2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out [(S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE)] LB mem m'.
Proof using HAF HAS HFKB HLBK HSP1.
  intros m2 m' Fk HF64 HFab HFLR HNB HAGW HKO2. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2).
  pose proof ATOP_range as AR. unfold ATOP_MIN, ATOP_MAX in AR.
  assert (FS1 : AFake_iface.fk_fsize 1 = 128) by reflexivity. rewrite FS1 in HFab, HNB.
  apply (BtKeepA.fk_out_trans _ LB _ m2 _).
  - apply (BtKeepA.fk_out_shrink _ _ LB _ _ HKO2). intros x _ Hin _. cbn [in_franges] in Hin.
    apply BtKeepA.not_lbkeep_hi; [exact HLBK | unfold BT_FRAME6a, HIGHMEM_LO in *; (clear - HSP1 Hin; lia)].
  - apply (BtKeepA.fk_out_agree _ LB _ m2 m' HAGW). intros x _ Hin NW.
    rewrite !BtA_25.in_franges_app in Hin. unfold BtA_23W.WW in Hin.
    cbn [in_franges] in Hin, NW. change (2 ^ 3) with 8 in Hin.
    destruct Hin as [[H|[H|[H|[H|[]]]]]|[H|[H|[H|[]]]]];
      [exfalso; apply NW; left; exact H | | | | | |];
      first [ apply BtKeepA.not_lbkeep_hi; [exact HLBK | unfold BT_FRAME6a, HIGHMEM_LO in *; lia]
            | apply (BtKeepA.not_lbkeep_win LB Fk (Fk + 128) x HLBK HFab); [lia | apply HNB; left; (clear - H; lia)]
            | apply (BtKeepA.not_lbkeep_win_shadow LB Fk 128 x HLBK HFab);
                [(clear - HF64; Z.div_mod_to_equations; lia) | lia | intros a Ha; apply HNB; left; exact Ha
                | rewrite shadow_of_div; change (2 ^ 3) with 8; change (128 / 8) with 16; lia]
            | apply (BtKeepA.not_lbkeep_win LB _ _ x HLBK HFKB);
                [unfold AFake_iface.FAKESZ; (clear - HFLR H; lia) | apply HNB; right; (clear - H; lia)] ].
Qed.

(* ---------------- the fake frame: +0x74 .. the return ---------------- *)
Lemma path_fakeA : forall R1 m2 Fk,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.A6A_BUILD_TREE) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x74)) : word) m2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw Fk -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.dsc_off t) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 ->
  (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CALLCLOB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_20.SAV sp m2 regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2 (sa + 280) 8 S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GC mem m2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.mem_grows mem m2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2 sa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK ->
  0 < Fk -> Fk mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk Fk (Fk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) ->
  AHEAPa L RNG st (FKBa 1 Fk :: LB) m2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2 Fk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) ->
  (exists (j0 j1 j2 : word) (junk : list byte),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2 Fk
       [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1 - 32)) junk;
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 Fk))]) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864 <= Fk -> Fk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 4096 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 Fk < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 Fk) 1 ->
  (forall a, (Fk <= a < Fk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1 \/ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 Fk) -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block LB a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out [(sp - 480, 480)] LB mem m2 ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.A6A_BUILD_TREE) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.build_tree ds t)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRodA6a.trees_rod_clearA m' /\ AHEAPa L RNG st LB m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out [(S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE)] LB mem m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAFK HAS HBR HFH HFK HFKB HFR HFS HIMG HLBK HLIVE HLb HMI HPBA HPF HRC HRDESC HRF HRFs HRI HRS HRSs HRT HRTAB HRW HS8 HSAFE HSF HSK HSP1 HSZ HTT Hcf Hret P1 P2.
  intros R1 m2 Fk Hms01 G10 G2 G8 G9 G18 G27 Hfr01 HSAV2 HC280 HAG2 HGR2 HSK2 HF0 HF64 HFab HAH2 HSW2 HRWC
         HPL1 HPL2 HFLR HWF HNB HKO2.
  set (fl := AFake_iface.fflag L 1 Fk) in *.
  pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2). pose proof fake_place as FP.
  assert (SPB : 17594333495296 + 4608 <= sp) by (clear - SH1; unfold HIGHMEM_LO, BT_FRAME6a in SH1; lia).
  pose proof al_fake8 as AF8.
  pose proof Hcf as (Hsp' & HFf & MF0 & HfS & HfP).
  pose proof HLb as (HS' & HPB' & HDSP & _).
  pose proof ATOP_range as AR. unfold ATOP_MIN, ATOP_MAX in AR.
  pose proof HAFK as (RFK & RFKs & _).
  assert (FS1 : AFake_iface.fk_fsize 1 = 128) by reflexivity.
  rewrite FS1 in HFab, HPL2, HSW2.
  assert (HFK1 : forall a n, ABase.al_fake L <= a -> a + n <= ABase.al_fake L + AFake_iface.FAKESZ ->
                   sub_franges (F ++ EXT) a n).
  { intros a n H1 H2 x Hx. apply BtA_25.in_franges_app_l. apply HFK. unfold fake_out. cbn [in_franges]. left. (clear - H1 H2 Hx; lia). }
  assert (HFKs : forall a n, shadow_of (ABase.al_fake L) <= a ->
                   a + n <= shadow_of (ABase.al_fake L) + AFake_iface.FAKESZ / 8 -> sub_franges (F ++ EXT) a n).
  { intros a n H1 H2 x Hx. apply BtA_25.in_franges_app_l. apply HFK. unfold fake_out. cbn [in_franges]. right. left. (clear - H1 H2 Hx; lia). }
  (* ---- the selection: the fake frame ---- *)
  destruct (BtA_24.sel_fakeA m2 RNG R1 Fk G10 ltac:(unfold ABase.ablk, ABase.KLS in HFab; (clear - HPL1 HPL2 FP; lia)))
    as (R2 & Hms2 & G14 & Hfr2).
  assert (HAG03 : agree_out (GC ++ [(sa - 4096, 8)]) mem m2) by (apply agree_app_l; exact HAG2).
  pose proof (walk_ctx m2 HAG03 HGR2) as HH.
  destruct (walk_pre m2 HAG03 HGR2) as (HSD3 & HST3 & HEX3 & HRT3 & HMI3 & HRW3).
  assert (HFB0 : BtA_18.FBF (F ++ EXT) S p PBL sa RNG Fk).
  { unfold BtA_18.FBF. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in HFab.
    split; [(clear - HF64; Z.div_mod_to_equations; lia)|]. split; [unfold HIGHMEM_LO in *; (clear - HPL1 FP; lia)|].
    split; [unfold amem_rng, SHB, HIGHMEM_LO in *; (clear - HPL1 HPL2 FP; lia)|].
    split; [unfold BtA_1.apz, dsl_SIZE, AFake_iface.FAKESZ in *; (clear - HSF HPL1 HPL2; lia)|].
    split; [unfold BtA_1.apz, AFake_iface.FAKESZ in *; (clear - HPF HPL1 HPL2; lia)|].
    split; [unfold BtA_1.apz, BT_FRAME6a in *; (clear - HSP1 HPL2 SA2 FP; lia)|].
    split; [unfold BtA_1.apz, amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in *; clear - HAS HPL1 HPL2 FP; Z.div_mod_to_equations; lia|].
    split; [unfold BtA_1.apz, amem_rng, SHB, HIGHMEM_LO in *; clear - HPBA HPL1 HPL2 FP; Z.div_mod_to_equations; lia|].
    split; [apply HFK1; unfold AFake_iface.FAKESZ in *; (clear - HPL2 HPL1; lia)|].
    split; [apply HFKs; rewrite !shadow_of_div; unfold AFake_iface.FAKESZ in *; change (2 ^ 3) with 8;
            (clear - HPL2 HPL1; Z.div_mod_to_equations; lia)|].
    split; [eapply rng_sub; [exact RFK | (clear - HPL1; lia) | (clear - HPL2; lia)]|].
    eapply rng_sub; [exact RFKs | unfold AsanEmbed.shad, AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia;
                                  change (2 ^ 3) with 8; (clear - HPL1; Z.div_mod_to_equations; lia)|].
    unfold AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF, AFake_iface.FAKESZ in *.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - HPL2. Z.div_mod_to_equations. lia. }
  destruct HRWC as (j0 & j1 & j2 & junk & HRWC).
  assert (HFM2 : BtA_18.FBM m2 Fk).
  { pose proof HRWC as (_ & HW). split.
    - intros x Hx. apply (wr_at_mapped m2 Fk 128); [exact HW | unfold ABase.ablk, ABase.AIMG_HI in HFab; (clear - HPL1 FP; lia)
                                                    | unfold ABase.ablk, ABase.KLS in HFab; (clear - HPL2 FP; lia) | (clear - Hx; lia)].
    - intros x Hx. apply (wr_at_mapped m2 (shadow_of Fk) (Z.of_nat (nshz Fk 128))); [exact HSW2 | | |].
      + rewrite shadow_of_div. unfold ABase.ablk in HFab. change (2 ^ 3) with 8. clear - HPL1 FP. Z.div_mod_to_equations. lia.
      + rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). unfold ABase.ablk, ABase.KLS in HFab.
        change (2 ^ 3) with 8. clear - HPL2 FP. Z.div_mod_to_equations. lia.
      + rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8 in *. clear - Hx. Z.div_mod_to_equations. lia. }
  (* ---- the walk ---- *)
  destruct (BtA_23W.bt_walkA (F ++ EXT) mem0 m2 S p PBL ds ra sp sa t RNG HH R2 Fk Fk sa HSAFE
              HSD3 HST3 HEX3 HRT3 ltac:(lia) HFB0 HFM2 HRI desc_rng tab_rng HC280
              G14 ltac:(rewrite (Hfr2 10%bv eq_refl); exact G10) ltac:(rewrite (Hfr2 9%bv eq_refl); exact G9)
              ltac:(rewrite (Hfr2 18%bv eq_refl); exact G18) ltac:(rewrite (Hfr2 27%bv eq_refl); exact G27)
              ltac:(rewrite (Hfr2 2%bv eq_refl); exact G2) ltac:(unfold ABase.ablk, ABase.KLS in HFab; (clear - HPL1 HPL2 FP; lia)))
    as (R3 & m4 & mc & Hms3 & HCIN & HLG & HFM4 & HGCB & HWW & Hfr3).
  pose proof (BtA_23.grows_of RNG _ _ _ _ _ _ Hms3) as G24.
  (* ---- the saved registers and the slot flag's cell survive the walk ---- *)
  assert (HSAV4 : BtA_20.SAV sp m4 regs).
  { destruct HSAV2 as (V1 & V8 & V9 & V18 & V19 & V20 & V21 & V22 & V23 & V24 & V25 & V26 & V27).
    assert (Ho : forall a v, sp - 104 <= a -> a + 8 <= sp -> cell s6a_segs m2 a 8 v -> cell s6a_segs m4 a 8 v).
    { intros a v Ha1 Ha2 Hc.
      apply (cell_agree_out s6a_segs _ m2 m4 a 8 v HWW); [| (clear - SPB Ha1; lia) | cbn; (clear - Hsp' Ha2; lia) | exact Hc].
      intros x Hx Hin. unfold BtA_23W.WW in Hin. cbn [in_franges] in Hin.
      unfold ABase.ablk, ABase.KLS, amem_rng, SHB, BT_FRAME6a, HIGHMEM_LO, dsl_SIZE in *. change (2 ^ 3) with 8 in Hin.
      clear - HSP1 HPL2 SA2 FP HfS Ha1 Ha2 Hx Hin. Z.div_mod_to_equations. lia. }
    unfold BtA_20.SAV. repeat split; (apply Ho; [lia | lia | assumption]). }
  assert (HFC4 : cell s6a_segs m4 (Fk + 120) 8 fl).
  { pose proof (rw_flag_cell m2 Fk j0 j1 j2 _ junk HRWC) as C.
    change (Z_to_bv 64 fl) with (zw fl) in C. rewrite u_zw_small in C by (unfold AFake_iface.FAKESZ, ABase.ablk, ABase.KLS in *; (clear - HFLR FP; lia)).
    apply (cell_agree_out s6a_segs _ m2 m4 (Fk + 120) 8 fl HWW); [| (clear - HPL1 FP; lia) | cbn; (clear - HPL2 FP; lia) | exact C].
    intros x Hx Hin. unfold BtA_23W.WW in Hin. cbn [in_franges] in Hin.
    unfold ABase.ablk, ABase.KLS, amem_rng, SHB, BT_FRAME6a, HIGHMEM_LO, dsl_SIZE, AFake_iface.FAKESZ in *.
    change (2 ^ 3) with 8 in Hin. clear - HSF HSP1 HPL1 HPL2 SA2 FP Hx Hin. Z.div_mod_to_equations. lia. }
  assert (HFKE : BtA_20.FKE (F ++ EXT) S p PBL sp RNG m4 Fk fl).
  { unfold BtA_20.FKE. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in HFab. pose proof HFM4 as (_ & MS4).
    split; [unfold amem_rng, SHB, HIGHMEM_LO in *; (clear - HPL1 HPL2 FP; lia)|].
    split; [eapply rng_sub; [exact RFK | (clear - HPL1; lia) | (clear - HPL2; lia)]|].
    split; [unfold BtA_1.apz, BT_FRAME6a in *; (clear - HSP1 HPL2 FP; lia)|].
    split; [unfold BtA_1.apz, amem_rng, SHB, HIGHMEM_LO in *; clear - HPBA HPL1 HPL2 FP; Z.div_mod_to_equations; lia|].
    split; [apply HFKs; rewrite !shadow_of_div; unfold AFake_iface.FAKESZ in *; change (2 ^ 3) with 8;
            (clear - HPL2 HPL1; Z.div_mod_to_equations; lia)|].
    split; [eapply rng_sub; [exact RFKs | unfold AsanEmbed.shad, AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia;
                                         change (2 ^ 3) with 8; (clear - HPL1; Z.div_mod_to_equations; lia)|];
            unfold AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF, AFake_iface.FAKESZ in *;
            rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; (clear - HPL2; Z.div_mod_to_equations; lia)|].
    split.
    { intros x Hx. apply G24. apply (wr_at_mapped m2 (shadow_of Fk) (Z.of_nat (nshz Fk 128))); [exact HSW2 | | |].
      - rewrite shadow_of_div. change (2 ^ 3) with 8. clear - HPL1 FP. Z.div_mod_to_equations. lia.
      - rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8. clear - HPL2 FP. Z.div_mod_to_equations. lia.
      - rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8 in *. clear - Hx. Z.div_mod_to_equations. lia. }
    split; [exact HFC4|].
    split; [unfold amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ in *; clear - HFLR FP; lia|].
    split; [unfold AFake_iface.FAKESZ in *; (clear - HFLR FP; lia)|].
    split; [apply HFK1; unfold AFake_iface.FAKESZ in *; (clear - HFLR; lia)|].
    split; [eapply rng_sub; [exact RFK | (clear - HFLR; lia) | unfold AFake_iface.FAKESZ in *; (clear - HFLR; lia)]|].
    split; [intros x Hx; apply G24; apply (wr_at_mapped m2 fl 1 HWF); [unfold AFake_iface.FAKESZ in *; (clear - HFLR FP; lia) | (clear - HPL1 HPL2 HFLR FP; lia) | exact Hx]|].
    split; [unfold BtA_1.apz, dsl_SIZE, AFake_iface.FAKESZ in *; (clear - HSF HFLR; lia)|].
    split; [unfold BtA_1.apz, AFake_iface.FAKESZ in *; (clear - HPF HFLR; lia)|].
    split; [unfold BtA_1.apz, BT_FRAME6a, AFake_iface.FAKESZ in *; (clear - HSP1 HFLR FP; lia)|].
    unfold BtA_1.apz. (clear - HPL1 HFLR; lia). }
  pose proof HGCB as (C31 & C28 & C30 & C29 & C13 & C14 & C15 & C16 & C27 & C9).
  assert (C8 : getr R3 8 = zw sp) by (rewrite (Hfr3 8%bv eq_refl), (Hfr2 8%bv eq_refl); exact G8).
  (* ---- the epilogue on the fake frame ---- *)
  destruct (BtA_20.ep_fakeA (F ++ EXT) mem0 m2 S p PBL ds ra sp sa t RNG HH R3 regs m4 m4 (build_tree ds t) Fk mc fl
              HCIN HLG HFB0 HFM4 HFKE HSAV4 P1 C28 C9 C8)
    as (R & m' & Hms4 & HB' & HRC' & MF' & HAG4 & HFL & HRES & HR1 & HfrE).
  assert (HALL : agree_out (GC ++ BtA_23W.WW S sa Fk ++ [(SHF Fk, 16); (Fk, 8); (fl, 1)]) mem m').
  { eapply BtA_23.ag_step.
    - eapply BtA_23.ag_step; [apply agree_app_l; exact HAG2 | exact HWW |].
      intros x Hx. (try rewrite !BtA_25.in_franges_app in Hx); rewrite !BtA_25.in_franges_app. clear - Hx. tauto.
    - exact HAG4.
    - intros x Hx. (try rewrite !BtA_25.in_franges_app in Hx); rewrite !BtA_25.in_franges_app. clear - Hx. tauto. }
  (* m2 .. m': the walk, the epilogue *)
  assert (HAGW : agree_out (BtA_23W.WW S sa Fk ++ [(SHF Fk, 16); (Fk, 8); (fl, 1)]) m2 m').
  { eapply BtA_23.ag_step; [apply agree_app_l; exact HWW | exact HAG4 |].
    intros x Hx. apply BtA_25.in_franges_app. right. exact Hx. }
  assert (HSKF : stk_shz0 s6a_segs m' sp BT_FRAME6a).
  { unfold stk_shz0. apply BtA_25.shz0_of_bytes; [unfold BT_FRAME6a, HIGHMEM_LO in *; (clear - Hsp'; lia) | (clear - SH2; lia) | unfold BT_FRAME6a; lia |].
    intros x Hx. rewrite shadow_of_div in Hx. unfold nshz in Hx.
    rewrite !Z.shiftr_div_pow2 in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
    rewrite Z2Nat.id in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
    change (2 ^ 3) with 8 in Hx.
    destruct (Z_lt_dec (bv_unsigned x) ((sa - 4096) / 8 + 2147450880)) as [A1|A1];
      [|destruct (Z_lt_dec (bv_unsigned x) (sa / 8 + 2147450880)) as [A2|A2]].
    - rewrite (HALL x).
      + apply (BtA_25.shz0_bytes mem (sp - BT_FRAME6a) BT_FRAME6a); [unfold BT_FRAME6a, HIGHMEM_LO in *; (clear - Hsp'; lia) | (clear - SH2; lia)
                                                                 | unfold BT_FRAME6a; lia | exact HSK |].
        rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        rewrite Z2Nat.id by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. (clear - Hx; lia).
      + unfold GC, fake_out, stk_out, SM_STK, BtA_23W.WW.
        rewrite !BtA_25.in_franges_app. cbn [in_franges]. rewrite !shadow_of_div. unfold nshz.
        rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        unfold ABase.ablk, ABase.KLS, amem_rng, SHB, AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO, dsl_SIZE in *.
        change (2 ^ 3) with 8. clear - HAS HSP1 HPL1 HPL2 HFLR SH2 FP Hx A1. Z.div_mod_to_equations. lia.
    - (* stack_malloc's window: call_phase's zero shadow, not written since *)
      rewrite (HAGW x).
      + apply (BtA_25.shz0_bytes m2 (sa - SM_STK) SM_STK);
          [unfold SM_STK, BT_FRAME6a, HIGHMEM_LO in *; (clear - SA2 Hsp'; lia) | unfold SM_STK; (clear - SH2 SA2; lia) | unfold SM_STK; lia | exact HSK2 |].
        rewrite shadow_of_div. unfold nshz, SM_STK.
        rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        rewrite Z2Nat.id by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. clear - A1 A2. Z.div_mod_to_equations. lia.
      + unfold BtA_23W.WW. rewrite !BtA_25.in_franges_app. cbn [in_franges]. rewrite ?shadow_of_div.
        unfold ABase.ablk, ABase.KLS, amem_rng, SHB, AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO, dsl_SIZE in *.
        change (2 ^ 3) with 8. clear - HAS HSP1 HPL1 HPL2 HFLR SH2 FP Hx A2. Z.div_mod_to_equations. lia.
    - rewrite (HALL x).
      + apply (BtA_25.shz0_bytes mem (sp - BT_FRAME6a) BT_FRAME6a); [unfold BT_FRAME6a, HIGHMEM_LO in *; (clear - Hsp'; lia) | (clear - SH2; lia)
                                                                 | unfold BT_FRAME6a; lia | exact HSK |].
        rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        rewrite Z2Nat.id by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. (clear - Hx; lia).
      + unfold GC, fake_out, stk_out, SM_STK, BtA_23W.WW.
        rewrite !BtA_25.in_franges_app. cbn [in_franges]. rewrite !shadow_of_div. unfold nshz.
        rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        unfold ABase.ablk, ABase.KLS, amem_rng, SHB, AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO, dsl_SIZE in *.
        change (2 ^ 3) with 8. clear - HAS HSP1 HPL1 HPL2 HFLR SH2 SA1 SA2 FP Hx A2. Z.div_mod_to_equations. lia. }
  exists R, m'.
  split.
  { eapply mstepsF_trans; [exact Hms01|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
  split.
  { apply (BtA_25.BR_narrow F EXT mem0 S p PBL m' (build_tree ds t) HB').
    intros x Hx HnF. pose proof (ext_rng _ Hx) as (E1 & E2).
    assert (HX : shadow_of (sp - BT_FRAME6a) <= bv_unsigned x
                 < shadow_of (sp - BT_FRAME6a) + Z.of_nat (nshz (sp - BT_FRAME6a) BT_FRAME6a))
      by (unfold EXT in Hx; cbn [in_franges] in Hx; (clear - Hx; lia)).
    rewrite (BtA_25.shz0_bytes m' (sp - BT_FRAME6a) BT_FRAME6a ltac:(unfold BT_FRAME6a, HIGHMEM_LO in *; (clear - Hsp'; lia))
               ltac:((clear - SH2; lia)) ltac:(unfold BT_FRAME6a; lia) HSKF x HX).
    rewrite <- (BtA_25.shz0_bytes mem (sp - BT_FRAME6a) BT_FRAME6a ltac:(unfold BT_FRAME6a, HIGHMEM_LO in *; (clear - Hsp'; lia))
               ltac:((clear - SH2; lia)) ltac:(unfold BT_FRAME6a; lia) HSK x HX).
    pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR) as (_ & _ & _ & _ & HAGF & _).
    apply HAGF. exact HnF. }
  split; [exact HRC'|].
  split.
  { assert (HAH4 : AHEAPa L RNG st (FKBa 1 Fk :: LB) m4).
    { apply (heap_keep L RNG st (FKBa 1 Fk :: LB) m2 m4 (BtA_23W.WW S sa Fk) HAH2 HWW G24).
      intros r Hr. unfold BtA_23W.WW in Hr. unfold ABase.ablk, ABase.KLS in HFab.
      destruct Hr as [<-|[<-|[<-|[<-|[]]]]]; cbn [fst snd].
      - destruct HLIVE as (b & Hb & Hb1 & Hb2). exact (acr_block (FKBa 1 Fk :: LB) b S dsl_SIZE (or_intror Hb) Hb1 Hb2).
      - apply acr_stack; unfold BT_FRAME6a in *; (clear - SH2 HSP1 SA2; lia).
      - apply (acr_block (FKBa 1 Fk :: LB) (FKBa 1 Fk) Fk 96 (or_introl eq_refl)); cbn [ABase.ab_addr ABase.ab_size]; rewrite ?FS1; lia.
      - apply (acr_fake_sh (FKBa 1 Fk :: LB) 1 Fk); [left; reflexivity | | rewrite FS1];
          unfold AsanEmbed.ASHOFF; change (2 ^ 3) with 8; (clear - HF64; Z.div_mod_to_equations; lia).
    }
    apply (HFR L RNG st LB m4 m' 1 Fk HAH4).
    - eapply agree_out_weaken; [exact HAG4|]. intros x Hx. cbn [in_franges] in Hx |- *. rewrite FS1.
      rewrite shadow_of_div. change (128 / 8) with 16. fold fl. (clear - Hx; lia).
    - exact (BtA_23.grows_of RNG _ _ _ _ _ _ Hms4).
    - fold fl. change (Z_to_bv 64 fl) with (zw fl). apply cell1_byte; [exact HFL | unfold AFake_iface.FAKESZ in *; (clear - HFLR FP; lia)]. }
  split.
  { apply (keep_fakeA m2 m' Fk HF64 HFab HFLR HNB); [|exact HKO2].
    eapply BtA_23.ag_step; [apply agree_app_l; exact HWW | exact HAG4 |].
    intros x Hx. apply BtA_25.in_franges_app. right. exact Hx. }
  split; [exact HSKF|].
  destruct HRES as (W2 & W8 & W9 & W18 & W19 & W20 & W21 & W22 & W23 & W24 & W25 & W26 & W27).
  split; [rewrite W2, P2; reflexivity|].
  apply (frame_fix R regs 2%bv); [rewrite W2, P2; reflexivity|].
  apply (frame_fix R regs 8%bv); [exact W8|]. apply (frame_fix R regs 9%bv); [exact W9|].
  apply (frame_fix R regs 18%bv); [exact W18|]. apply (frame_fix R regs 19%bv); [exact W19|].
  apply (frame_fix R regs 20%bv); [exact W20|]. apply (frame_fix R regs 21%bv); [exact W21|].
  apply (frame_fix R regs 22%bv); [exact W22|]. apply (frame_fix R regs 23%bv); [exact W23|].
  apply (frame_fix R regs 24%bv); [exact W24|]. apply (frame_fix R regs 25%bv); [exact W25|].
  apply (frame_fix R regs 26%bv); [exact W26|]. apply (frame_fix R regs 27%bv); [exact W27|].
  intros r Hr.
  rewrite (HfrE r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr01. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

(* ---------------- the whole call ---------------- *)
Lemma bt_mainA :
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.A6A_BUILD_TREE) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.build_tree ds t)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRodA6a.trees_rod_clearA m' /\ AHEAPa L RNG st LB m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out [(S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE)] LB mem m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAFK HAH HAM HAS HBR HFH HFK HFKB HFR HFS HIMG HLBK HLIVE HLb HMI HPBA HPF HRC HRDESC HRF HRFs HRI HRS HRSs HRT HRTAB HRW HS8 HSAFE HSF HSK HSM HSP1 HSP2 HSW HSZ HTT HWS Hcf Hret P1 P10 P11 P2 P4.
  destruct call_phase as (R1 & m2 & Fk & Hms01 & G10 & G2 & G8 & G9 & G18 & G27 & Hfr01 & HSAV2 & HC280 & HAG2 & HGR2
                          & HSK2 & HMI2 & HKO2 & HCASE).
  destruct HCASE as [(-> & HAH2) | (HF0 & HF64 & HFab & HAH2 & _ & HSW2 & HRWC & HPL1 & HPL2 & HFLR & HNB & HWF)].
  - exact (path_realA R1 m2 Hms01 G10 G2 G8 G9 G18 G27 Hfr01 HSAV2 HC280 HAG2 HGR2 HSK2 HAH2 HKO2).
  - exact (path_fakeA R1 m2 Fk Hms01 G10 G2 G8 G9 G18 G27 Hfr01 HSAV2 HC280 HAG2 HGR2 HSK2 HF0 HF64 HFab HAH2 HSW2 HRWC
             HPL1 HPL2 HFLR HWF HNB HKO2).
Qed.

End Main.

(* TreesApiF6a r8's build_tree_run6aF. The heap predicate's frame rule is the Section hypothesis HFH (         
          /       ). *)
Theorem build_tree_run6aF_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.build_tree_run6aF AHEAPa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GenBitlenModel.bt_safe.
Proof using HFH. unfold TreesApiF6a.build_tree_run6aF. intros. apply bt_mainA; assumption. Qed.
End Asm.
End FXG.
