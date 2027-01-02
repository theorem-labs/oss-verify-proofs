(*                      PORT-AHEAD DRAFT for               (                  ; its                    ;           
   row D6A/TfA_* stays              's): D17b/DUAU/Tr2/D6A/TfA_1.v. (Draft as written then; built and published by         , see l.9.)
                                       md5                                  (five-test guard   ; md5 = the handover's).
   TOOLS: bundle                           (TOOLS b06fdb61): port_r4 +            ; retarget_r5 <      Both AddrA>
   <     AddrAU>             (1 row: l.164 the 11-15 img_hi in HEX -> AddrAU.img_hi (FIXED)); decscan r17; relabel_au r17        
        l.98 field tfa_rI: the 11-15 image range as two DECIMAL literals ->         of              's wave 1 (               ): `RNG Q.img_lo (Q.img_hi - Q.img_lo)`, Q = the full AddrAU path. Its users (tfa_rI HH in TfA_1w .. TfA_7) get the same form; lia sees numerals (parse-only names).
   VALUES kept: 0 x 2^16 bound.
   REVIEW (REVIEW-DEC=2 REVIEW-HEX=2): REVIEW-DEC l.98 = the R1 field (decided above); REVIEW-HEX l.164-165 (lemma tf_fake_place): the ASan shadow-layout bounds (the placed ASan twin                        writes them SHB - 4096 and HIGHMEM_LO; the same mapping on AU): VALUES, kept as in the source. addr-audit lists both as RAW candidates (first line not   ). WRITER'S CHOICE: (a) the twin's names, then add `unfold SHB, HIGHMEM_LO in FP` before each `pose proof tf_fake_place as FP. lia.` (3 uses) and check every other FP user (the FRis trap: SHB is a Definition, lia does not unfold it; the ASan twin has none of those 3 lia uses); or (b) keep the values and append 2 DUAU             rows. Not built here, so neither is tested.
   COMMENT ADDRESSES (11-15 / dis-listing numbers in comments; clean before publishing): lines l.13 l.13 l.13 l.13 (CLEANED by           l.13 now only names them). WRITER          (           row         * moved          ): built over                    plus     copies of published inputs; Proof using pins (           ) from Set Suggest Proof Using. DECISION on REVIEW-HEX l.164-165: (b) the two ASan shadow-layout values stay as values (SHB - 4096 and HIGHMEM_LO of the ASan map, image-independent, as in the placed ASan twin's ABase.KLS / LayoutA.HIGHMEM_LO), with 2 DUAU rows in                          *)
(*            (shared C5               , rules                ):                          ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* seat P               the both MIDDLE twin of             (template md5                                 ); Require statements twinned at template l.11,23,25,26,27,29,30; image name x0; '(sp - 112)' -> '(sp - 128)' x1 at l.115 ; '(SP, 112)' -> '(SP, 128)' x5 at l.134,136,143,438,442 ; 'SP 112' -> 'SP 128' x5 at l.224,235,269,272,473 ; an image-bound value x1 at l.152 and an image-length value x1 at l.86 (                     the 11-15 numbers that stood here are removed, symbol + offset only) *)
(* reloc14 4406d09dba6f813c789ea08af2970fef *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 1: the walk's premises (TFHa, the
   premises of TreesApiF6a.tr_flush_block_run6aF the blocks use), the ranges the run may write (GC: the state, the
   pending buffer, the frame window and strm->data_type, all client ranges; GFB: GC and build_tree's fake region with
   its shadow), the memory invariant FI, and what every memory inside FI keeps from the entry: the zero shadows, the
   runtime cells, the static tables' shadow, the frame window's shadow. F4 (         , tr_flush_block_run6aF r10):
   strm->data_type may lie inside a live fake frame (FakeOkA.fake_okA), inside build_tree's fake region, so FI also
   keeps the live blocks outside GK (the frame and GC; FrameA.fk_keep_out), from which strm->data_type's shadow and
   the post's keep follow. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel
  CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrInitApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_23. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_25. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_26.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FakeOkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtKeepA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(* the premises of tr_flush_block_run6aF the walk's blocks and calls use (the callee contracts and the heap predicate
   stay with the assembly) *)
Local Set Implicit Arguments.
Record TFHa (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (mem0 mem : word -> option byte) (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (PBL : Z)
       (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word) (sp : Z) (buf : option Z) (bufp len last : Z)
       (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) : Prop := {
  tfa_ret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra;
  tfa_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH F S p PBL;
  tfa_FS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges F S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE;
  tfa_br : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL mem ds;
  tfa_binv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.BINV PBL ds;
  tfa_rod : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRodA6a.trees_rod_clearA mem;
  tfa_last : 0 <= last <= 1;
  tfa_len : 0 <= len < 2 ^ 32;
  tfa_pbl : 0 < PBL;
  tfa_fr : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.call_frame F mem S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a;
  tfa_src : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.fb_src6a F mem p ds buf bufp len;
  tfa_strm : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.fb_strm6a F mem S p PBL sp ds;
  tfa_ub : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p;
  tfa_fk : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x;
  tfa_sf : S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= S;
  tfa_pf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p + PBL <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p;
  tfa_fkb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ);
  (* r10 (F4): strm->data_type apart from the fake region, or inside a live fake frame of LB *)
  tfa_tf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FakeOkA.fake_okA L LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 88, 4);
  (* r10: every live block in the client windows (build_tree_run6aF r8 takes it) *)
  tfa_lbk : forall b, In b LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b);
  tfa_lS : exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= S /\ S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b;
  tfa_lP : exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p + PBL <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b;
  tfa_lT : exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 88 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 92 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b;
  tfa_rt : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mem;
  tfa_mi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem;
  tfa_sb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem;
  tfa_shzS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE;
  tfa_shzP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL;
  tfa_amS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE;
  tfa_amP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL;
  tfa_rwS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.rwin mem S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE;
  tfa_rwP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.rwin mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL;
  tfa_tab : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz mem;
  tfa_img : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI);
  tfa_stk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a;
  tfa_stw : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a;
  tfa_amF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a;
  tfa_sp1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a <= sp;
  tfa_sp2 : sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L;
  tfa_rI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo);
  tfa_rF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a;
  tfa_rFs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a));
  tfa_rS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE;
  tfa_rSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE));
  tfa_wS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE;
  tfa_rP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL;
  tfa_wP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL;
  tfa_rPs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL));
  tfa_afk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG;
  tfa_rT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TAB_SH_LO (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TAB_SH_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TAB_SH_LO);
  tfa_rD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.DESC_SH_LO (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.DESC_SH_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.DESC_SH_LO);
  tfa_rM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 88) 4;
  tfa_rMs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 88)) 1;
  (* TreesApiF6a r9: the buffer's ranges only when buf is not Z_NULL (the stored path, its one reader, has buf) *)
  tfa_rB : match buf with None => True | Some _ => (len <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG bufp len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG bufp len) end }.
Local Unset Implicit Arguments.

(* an address in an 8-aligned range below / above a page-aligned fake region keeps its shadow byte apart *)
Lemma sh_div8_apart : forall a n b k, 0 <= a -> 0 <= b -> b mod 8 = 0 -> k mod 8 = 0 -> (a + n <= b \/ b + k <= a) ->
  forall x, a <= x < a + n -> ~ (b / 8 <= x / 8 < b / 8 + k / 8).
Proof using . intros a n b k Ha Hb Hb8 Hk8 Hd x Hx Hin. Z.div_mod_to_equations. lia. Qed.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 128).
Local Abbreviation TM := (p_strm p + 88).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).
Local Abbreviation FA := (ABase.al_fake L).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.

Let HLb : BRH F S p PBL := tfa_L HH.
Let HFS : sub_franges F S dsl_SIZE := tfa_FS HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6a := tfa_fr HH.
Let HUB : UBT S p := tfa_ub HH.
Let HSTRM : fb_strm6a F mem S p PBL sp ds := tfa_strm HH.

(* the ranges the walk (after its prologue) and its non-heap callees write: the state, the pending buffer, the
   callees' windows below the frame, strm->data_type; client ranges *)
Definition GC : franges := [(S, dsl_SIZE); (PB, PBL); (sp - TFB_FRAME6a, BT_FRAME6a); (TM, 4)].
(* and build_tree's fake region with its shadow *)
Definition GFB : franges := GC ++ fake_out L.
(* and the prologue's own frame *)
Definition GALL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := (SP, 128) :: GFB.
(* F4: the ranges outside which the live blocks keep their bytes: the prologue's frame and GC *)
Definition GK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := (SP, 128) :: GC.
(* ... and as the post states them (tr_flush_block_run6aF r10) *)
Definition WT : franges := [(S, dsl_SIZE); (PB, PBL); (sp - TFB_FRAME6a, TFB_FRAME6a); (TM, 4)].

(* m1: the memory after the prologue (which writes the frame [SP, sp) only) *)
Definition FI (m1 m : word -> option byte) (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : Prop :=
  BRm m X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRodA6a.trees_rod_clearA m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GFB m1 m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.mem_grows m1 m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, 128)] mem m1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.mem_grows mem m1
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out GK LB mem m.

Lemma tf_sp_hi : HIGHMEM_LO <= sp - TFB_FRAME6a /\ sp <= 2 ^ 47.
Proof using HH.
  pose proof ATOP_range as AR. pose proof (tfa_amF HH) as X. pose proof (tfa_sp1 HH) as Y.
  unfold ATOP_MIN, ATOP_MAX, amem_rng, SHB, HIGHMEM_LO, TFB_FRAME6a, BT_FRAME6a in *. lia.
Qed.

Lemma tf_fake_place : (AddrAU.img_hi <= FA /\ FA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= 0x7fff7000)
  \/ (0x10007fff8000 <= FA /\ FA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP).
Proof using HH. pose proof (tfa_fkb HH) as H. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in H. exact H. Qed.

Lemma tf_fa8 : FA mod 8 = 0.
Proof using . unfold ABase.al_fake. apply Z.mod_divide; [lia|]. exists (512 * ABase.al_V L 406%nat). ring. Qed.

(* the facts of the ranges in one place *)
Lemma tf_ranges :
  (0 <= S /\ S + dsl_SIZE <= 2 ^ 63) /\ (0 <= PB /\ PB + PBL <= 2 ^ 63) /\ (S + dsl_SIZE <= PB \/ PB + PBL <= S)
  /\ amem_rng S dsl_SIZE /\ amem_rng PB PBL /\ amem_rng TM 4 /\ amem_rng (sp - TFB_FRAME6a) TFB_FRAME6a
  /\ (S + dsl_SIZE <= sp - TFB_FRAME6a \/ sp <= S) /\ (PB + PBL <= sp - TFB_FRAME6a \/ sp <= PB)
  /\ (S + dsl_SIZE <= TM \/ TM + 4 <= S) /\ (PB + PBL <= TM \/ TM + 4 <= PB)
  /\ (sp <= TM \/ TM + 4 <= sp - TFB_FRAME6a)
  /\ S mod 8 = 0 /\ 0 < PBL.
Proof using HLb HSTRM HUB Hcf.
  pose proof HLb as (HS & HP & HSP & _). pose proof Hcf as (_ & _ & _ & HfS & HfP).
  pose proof HSTRM as (_ & _ & _ & _ & _ & A1 & A2 & A3 & _ & A4).
  pose proof (tfa_amS HH) as AS. pose proof (tfa_amP HH) as AP. pose proof (tfa_amF HH) as AF.
  pose proof (ubt_S8 _ _ HUB) as U8. pose proof (tfa_pbl HH) as HPBL.
  repeat split; first [assumption | lia].
Qed.

Lemma gfb_in : forall x, in_franges GFB x ->
  (S <= x < S + dsl_SIZE) \/ (PB <= x < PB + PBL) \/ (sp - TFB_FRAME6a <= x < sp - TFB_FRAME6a + BT_FRAME6a)
  \/ (TM <= x < TM + 4)
  \/ (FA <= x < FA + AFake_iface.FAKESZ) \/ (shadow_of FA <= x < shadow_of FA + AFake_iface.FAKESZ / 8).
Proof using .
  intros x Hx. unfold GFB, GC, fake_out in Hx. apply BtA_25.in_franges_app in Hx. cbn [in_franges] in Hx.
  destruct Hx as [[H|[H|[H|[H|[]]]]]|[H|[H|[]]]]; [left|right; left|right; right; left|right; right; right; left
    |right; right; right; right; left|right; right; right; right; right]; lia.
Qed.

Lemma gc_gfb : forall x, in_franges GC x -> in_franges GFB x.
Proof using . intros x Hx. unfold GFB. apply BtA_25.in_franges_app. left. exact Hx. Qed.

Lemma gfb_gall : forall x, in_franges GFB x -> in_franges GALL x.
Proof using . intros x Hx. right. exact Hx. Qed.

(* the own frame is apart from GFB *)
Lemma frame_gfb : forall x, SP <= x < sp -> ~ in_franges GFB x.
Proof using HLb HSTRM HUB Hcf.
  intros x Hx Hin. pose proof tf_ranges as (_ & _ & _ & _ & _ & _ & _ & HfS & HfP & _ & _ & HfT & _).
  pose proof tf_fake_place as FP. pose proof tf_sp_hi as (SH1 & SH2). pose proof (tfa_sp1 HH) as SP1.
  pose proof ATOP_range as AR. unfold ATOP_MIN, ATOP_MAX in AR.
  destruct (gfb_in x Hin) as [H|[H|[H|[H|[H|H]]]]]; rewrite ?shadow_of_div in H;
    unfold AFake_iface.FAKESZ, TFB_FRAME6a, BT_FRAME6a, dsl_SIZE, HIGHMEM_LO in *; try lia.
  change (2 ^ 3) with 8 in H. Z.div_mod_to_equations. lia.
Qed.

Lemma gfb_F : forall x, in_franges GFB x -> in_franges F x.
Proof using HFS HLb HSTRM Hcf.
  intros x Hx. unfold GFB in Hx. apply BtA_25.in_franges_app in Hx. destruct Hx as [Hx|Hx]; [|exact (tfa_fk HH Hx)].
  pose proof HLb as (HS & HP & _ & _ & _ & _ & Hsb). pose proof Hcf as (_ & HFf & _).
  pose proof HSTRM as (_ & _ & _ & HTM & _).
  unfold GC in Hx. cbn [in_franges] in Hx. destruct Hx as [H|[H|[H|[H|[]]]]].
  - exact (HFS x H).
  - exact (Hsb x H).
  - apply HFf. unfold TFB_FRAME6a in *. lia.
  - exact (HTM x H).
Qed.

Lemma gfb_noimg : forall x, in_franges GFB x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Proof using HFS HLb HSTRM Hcf. intros x Hx. exact (tfa_img HH (gfb_F x Hx)). Qed.

(* an amem_rng range [a, a + n) apart from the fake region: its shadow bytes miss GALL *)
Lemma gall_disj_sh : forall a n, amem_rng a n -> 0 < n -> (a + n <= FA \/ FA + AFake_iface.FAKESZ <= a) ->
  disj_franges GALL (shadow_of a) (Z.of_nat (nshz a n)).
Proof using HLb HSTRM HUB Hcf.
  intros a n Ha Hn Hfa y Hy Hin. pose proof tf_ranges as (_ & _ & _ & AS & AP & AT & AF & _).
  pose proof tf_fake_place as FP. pose proof tf_fa8 as F8. pose proof tf_sp_hi as (SH1 & SH2).
  assert (AF1 : amem_rng (sp - TFB_FRAME6a) BT_FRAME6a) by (unfold amem_rng, TFB_FRAME6a, BT_FRAME6a in *; lia).
  assert (AF2 : amem_rng SP 128) by (unfold amem_rng, TFB_FRAME6a, BT_FRAME6a in *; lia).
  assert (Ha0 : 0 <= a) by (unfold amem_rng, SHB, HIGHMEM_LO in Ha; lia).
  assert (Hx : exists x, a <= x < a + n /\ shadow_of x = y).
  { exists (Z.max a (8 * (y - SHB))).
    unfold nshz in Hy. rewrite !Z.shiftr_div_pow2 in Hy by lia.
    rewrite Z2Nat.id in Hy by (Z.div_mod_to_equations; lia).
    unfold shadow_of in Hy |- *. rewrite !Z.shiftr_div_pow2 in Hy |- * by lia. change (2 ^ 3) with 8 in *.
    destruct (Z.max_spec a (8 * (y - SHB))) as [[Hm Hmx]|[Hm Hmx]]; rewrite Hmx.
    - split; [Z.div_mod_to_equations; lia|]. rewrite Z.mul_comm, Z.div_mul by lia. lia.
    - split; [Z.div_mod_to_equations; lia|]. Z.div_mod_to_equations. lia. }
  destruct Hx as (x & Hx & <-).
  destruct Hin as [H|Hin]; [exact (shadow_apart a n SP 128 x Ha AF2 Hx H)|].
  destruct (gfb_in _ Hin) as [H|[H|[H|[H|[H|H]]]]].
  - exact (shadow_apart a n S dsl_SIZE x Ha AS Hx H).
  - exact (shadow_apart a n PB PBL x Ha AP Hx H).
  - exact (shadow_apart a n _ _ x Ha AF1 Hx H).
  - exact (shadow_apart a n TM 4 x Ha AT Hx H).
  - assert (AFk : amem_rng FA AFake_iface.FAKESZ).
    { unfold amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ in *. pose proof ATOP_range as AR.
      unfold ATOP_MIN, ATOP_MAX in AR. lia. }
    exact (shadow_apart a n _ _ x Ha AFk Hx H).
  - rewrite !shadow_of_div in H. change (2 ^ 3) with 8 in H.
    assert (FA0 : 0 <= FA) by lia.
    refine (sh_div8_apart a n FA AFake_iface.FAKESZ Ha0 FA0 F8 eq_refl Hfa x Hx _). lia.
Qed.

(* a shadow byte of [a, a + n) is the shadow of an address in it *)
Lemma sh_pre : forall a n y, 0 <= a -> 0 < n -> shadow_of a <= y < shadow_of a + Z.of_nat (nshz a n) ->
  exists x, a <= x < a + n /\ shadow_of x = y.
Proof using .
  intros a n y Ha Hn Hy. exists (Z.max a (8 * (y - SHB))).
  unfold nshz in Hy. rewrite !Z.shiftr_div_pow2 in Hy by lia.
  rewrite Z2Nat.id in Hy by (Z.div_mod_to_equations; lia).
  unfold shadow_of in Hy |- *. rewrite !Z.shiftr_div_pow2 in Hy |- * by lia. change (2 ^ 3) with 8 in *.
  destruct (Z.max_spec a (8 * (y - SHB))) as [[Hm Hmx]|[Hm Hmx]]; rewrite Hmx.
  - split; [Z.div_mod_to_equations; lia|]. rewrite Z.mul_comm, Z.div_mul by lia. lia.
  - split; [Z.div_mod_to_equations; lia|]. Z.div_mod_to_equations. lia.
Qed.

(* an amem_rng range's shadow bytes miss GK (client ranges all) *)
Lemma gk_disj_sh : forall a n, amem_rng a n -> 0 < n -> disj_franges GK (shadow_of a) (Z.of_nat (nshz a n)).
Proof using HLb HSTRM HUB Hcf.
  intros a n Ha Hn y Hy Hin. pose proof tf_ranges as (_ & _ & _ & AS & AP & AT & AF & _).
  pose proof tf_sp_hi as (SH1 & SH2).
  assert (AF1 : amem_rng (sp - TFB_FRAME6a) BT_FRAME6a) by (unfold amem_rng, TFB_FRAME6a, BT_FRAME6a in *; lia).
  assert (AF2 : amem_rng SP 128) by (unfold amem_rng, TFB_FRAME6a, BT_FRAME6a in *; lia).
  assert (Ha0 : 0 <= a) by (unfold amem_rng, SHB, HIGHMEM_LO in Ha; lia).
  destruct (sh_pre a n y Ha0 Hn Hy) as (x & Hx & <-).
  destruct Hin as [H|Hin]; [exact (shadow_apart a n SP 128 x Ha AF2 Hx H)|].
  unfold GC in Hin. cbn [in_franges] in Hin. destruct Hin as [H|[H|[H|[H|[]]]]].
  - exact (shadow_apart a n S dsl_SIZE x Ha AS Hx H).
  - exact (shadow_apart a n PB PBL x Ha AP Hx H).
  - exact (shadow_apart a n _ _ x Ha AF1 Hx H).
  - exact (shadow_apart a n TM 4 x Ha AT Hx H).
Qed.

Lemma gall_noimg : forall x, in_franges GALL x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Proof using HFS HLb HSTRM Hcf.
  intros x [Hx|Hx]; [|exact (gfb_noimg x Hx)].
  pose proof tf_sp_hi as (SH1 & SH2). unfold IMG6A_LO, IMG6A_HI, TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in *. lia.
Qed.

(* every FI memory agrees with the entry memory outside GALL, and grows from it *)
Lemma fi_all : forall m1 m X, FI m1 m X -> agree_out GALL mem m /\ mem_grows mem m.
Proof using .
  intros m1 m X (_ & _ & HAG & _ & HG & HP & HG1 & _). split.
  - eapply agree_out_trans; [eapply agree_out_weaken; [exact HP|] | eapply agree_out_weaken; [exact HAG | exact gfb_gall]].
    intros x [H|[]]. left. exact H.
  - eapply mem_grows_trans; [exact HG1 | exact HG].
Qed.

(* the entry facts every FI memory keeps *)
Section Keep.
Variables (m1 m : word -> option byte) (X : deflate_state).
Hypothesis HF : FI m1 m X.
Let HAG : agree_out GALL mem m := proj1 (fi_all m1 m X HF).
Let HG : mem_grows mem m := proj2 (fi_all m1 m X HF).

Lemma fi_shzS : shz0 s6a_segs m S dsl_SIZE.
Proof using HAG HLb HSTRM HUB Hcf.
  apply (shz0_agree s6a_segs GALL mem m S dsl_SIZE HAG); [|exact (tfa_shzS HH)].
  apply gall_disj_sh; [exact (tfa_amS HH) | unfold dsl_SIZE; lia | exact (tfa_sf HH)].
Qed.

Lemma fi_shzP : shz0 s6a_segs m PB PBL.
Proof using HAG HLb HSTRM HUB Hcf.
  apply (shz0_agree s6a_segs GALL mem m PB PBL HAG); [|exact (tfa_shzP HH)].
  apply gall_disj_sh; [exact (tfa_amP HH) | exact (tfa_pbl HH) | exact (tfa_pf HH)].
Qed.

Lemma fi_stk : stk_shz0 s6a_segs m sp TFB_FRAME6a.
Proof using HAG HLb HSTRM HUB Hcf.
  unfold stk_shz0 in *.
  apply (shz0_agree s6a_segs GALL mem m _ _ HAG); [|exact (tfa_stk HH)].
  pose proof tf_fake_place as FP. pose proof tf_sp_hi as (SH1 & SH2). pose proof (tfa_sp1 HH) as SP1.
  pose proof ATOP_range as AR. unfold ATOP_MIN, ATOP_MAX in AR.
  apply gall_disj_sh; [exact (tfa_amF HH) | unfold TFB_FRAME6a, BT_FRAME6a; lia|].
  right. unfold TFB_FRAME6a, BT_FRAME6a, AFake_iface.FAKESZ in *. lia.
Qed.

Lemma fi_rt : rt_cellsA m.
Proof using HAG HFS HLb HSTRM Hcf. exact (rt_cellsA_agree GALL mem m (tfa_rt HH) HAG gall_noimg). Qed.

Lemma fi_mi : Mem.mem_inv s6a_segs m.
Proof using HAG HFS HLb HSTRM Hcf.
  apply (proj1 rom_local6a_mem_inv mem m (tfa_mi HH)).
  intros x Hx. apply HAG. intro Hin. exact (gall_noimg _ Hin Hx).
Qed.

Lemma fi_sb : shbase_ok s6a_segs m.
Proof using HAG HFS HLb HSTRM Hcf. exact (proj1 fi_rt). Qed.

Lemma fi_rwS : rwin m S dsl_SIZE.
Proof using HG HH.
  pose proof (tfa_rwS HH) as (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5).
  split; [exact Ha|]. exists RLO, RHI. repeat (split; [assumption|]).
  unfold ShadowWrA.shw in *. eapply Frame.wr_at_transport; [exact H5|]. apply ShadowKitA.wmono_grow. exact HG.
Qed.

Lemma fi_rwP : rwin m PB PBL.
Proof using HG HH.
  pose proof (tfa_rwP HH) as (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5).
  split; [exact Ha|]. exists RLO, RHI. repeat (split; [assumption|]).
  unfold ShadowWrA.shw in *. eapply Frame.wr_at_transport; [exact H5|]. apply ShadowKitA.wmono_grow. exact HG.
Qed.

Lemma fi_stw : stk_shw s6a_segs m sp TFB_FRAME6a.
Proof using HG HH.
  unfold stk_shw, ShadowWrA.shw in *.
  eapply Frame.wr_at_transport; [exact (tfa_stw HH)|]. apply ShadowKitA.wmono_grow. exact HG.
Qed.

(* the static tables' shadow: in LowMem's shadow, apart from the client ranges and from the fake region's shadow *)
Lemma fi_tab : trees_tab_shz m.
Proof using HAG HLb HSTRM HUB Hcf.
  pose proof (tfa_tab HH) as T.
  (* the two bands through AddrA's names (only-parsing literals), so S17's table moves them *)
  assert (K0 : forall P n, AddrAU.d__dist_code <= P -> P + n <= AddrAU.d_base_dist + 160 -> 0 < n ->
                           shz0 s6a_segs mem P n -> shz0 s6a_segs m P n).
  { intros P n H1 H2 Hn H. apply (shz0_agree s6a_segs GALL mem m P n HAG); [|exact H].
    apply gall_disj_sh; [unfold amem_rng, SHB; lia | lia |].
    pose proof tf_fake_place as FP. lia. }
  assert (K1 : forall P n, AddrAU.d__dist_code <= P -> P + n <= AddrAU.d_base_dist + 160 -> 0 < n ->
                           shz s6a_segs mem P n -> shz s6a_segs m P n).
  { intros P n H1 H2 Hn H. apply (shz_agree s6a_segs GALL mem m P n ltac:(lia) Hn HAG); [|exact H].
    apply gall_disj_sh; [unfold amem_rng, SHB; lia | lia |].
    pose proof tf_fake_place as FP. lia. }
  assert (K2 : forall P n, AddrAU.d_static_l_desc <= P -> P + n <= AddrAU.d_static_bl_desc + 64 -> 0 < n ->
                           shz0 s6a_segs mem P n -> shz0 s6a_segs m P n).
  { intros P n H1 H2 Hn H. apply (shz0_agree s6a_segs GALL mem m P n HAG); [|exact H].
    apply gall_disj_sh; [unfold amem_rng, SHB; lia | lia |].
    pose proof tf_fake_place as FP. lia. }
  destruct T as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13).
  unfold trees_tab_shz.
  split; [apply K0; [lia | lia | lia | exact T1]|]. split; [apply K0; [lia | lia | lia | exact T2]|].
  split; [apply K0; [lia | lia | lia | exact T3]|]. split; [apply K0; [lia | lia | lia | exact T4]|].
  split; [apply K1; [lia | lia | lia | exact T5]|]. split; [apply K0; [lia | lia | lia | exact T6]|].
  split; [apply K1; [lia | lia | lia | exact T7]|]. split; [apply K0; [lia | lia | lia | exact T8]|].
  split; [apply K1; [lia | lia | lia | exact T9]|]. split; [apply K1; [lia | lia | lia | exact T10]|].
  split; [apply K2; [lia | lia | lia | exact T11]|]. split; [apply K2; [lia | lia | lia | exact T12]|].
  apply K2; [lia | lia | lia | exact T13].
Qed.

(* strm->data_type's shadow byte: apart from the fake region, GALL misses it; inside a live fake frame (r10), it is
   the live blocks' footprint, which FI keeps outside GK *)
Lemma fi_shzT : shz0 s6a_segs m TM 4.
Proof using HAG HLb HSTRM HUB Hcf.
  pose proof HSTRM as (_ & _ & _ & _ & _ & A1 & A2 & A3 & SZ & AM).
  pose proof (tfa_tf HH) as TF. unfold FakeOkA.fake_okA in TF. cbn [fst snd] in TF.
  destruct TF as [Hap|[Hap|(c & A & n & HIn & _ & _ & _ & _ & T1 & T2)]].
  - apply (shz0_agree s6a_segs GALL mem m TM 4 HAG); [|exact SZ].
    apply gall_disj_sh; [exact AM | lia | left; exact Hap].
  - apply (shz0_agree s6a_segs GALL mem m TM 4 HAG); [|exact SZ].
    apply gall_disj_sh; [exact AM | lia | right; exact Hap].
  - pose proof HF as (_ & _ & _ & _ & _ & _ & _ & HK).
    assert (Ha0 : 0 <= TM) by (unfold amem_rng, SHB, HIGHMEM_LO in AM; lia).
    assert (HB : 0 <= shadow_of TM /\ shadow_of TM + Z.of_nat (nshz TM 4) <= 2 ^ 64).
    { unfold amem_rng, SHB, HIGHMEM_LO in AM. unfold shadow_of, nshz, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      Z.div_mod_to_equations. lia. }
    apply (shz0_agree s6a_segs (BtKeepA.rng_out (shadow_of TM) (Z.of_nat (nshz TM 4))) mem m TM 4);
      [| apply BtKeepA.rng_out_disj | exact SZ].
    apply (BtKeepA.fk_out_rng GK LB mem m _ _ HK); [lia | lia |].
    intros y Hy. split; [exact (gk_disj_sh TM 4 AM ltac:(lia) y Hy)|].
    destruct (sh_pre TM 4 y Ha0 ltac:(lia) Hy) as (x & Hx & <-).
    right. exists x. split; [exists c, A, n; split; [exact HIn | lia] | reflexivity].
Qed.

End Keep.

(* FI across a step whose writes stay in GFB and which keeps the live blocks outside GC (build_tree) *)
Lemma fi_stepK : forall m1 m m' X X',
  FI m1 m X -> BRm m' X' -> trees_rod_clearA m' -> agree_out GFB m m' -> mem_grows m m' ->
  FrameA.fk_keep_out GC LB m m' -> FI m1 m' X'.
Proof using .
  intros m1 m m' X X' (_ & _ & HAG & MF & HG & HP & HG1 & HK) HB HRC HAG' HG' HK'.
  split; [exact HB|]. split; [exact HRC|].
  split; [eapply agree_out_trans; [exact HAG | exact HAG']|].
  split; [intros x Hx; apply HG'; apply MF; exact Hx|].
  split; [eapply mem_grows_trans; [exact HG | exact HG']|]. split; [exact HP|]. split; [exact HG1|].
  apply (BtKeepA.fk_out_trans GK LB mem m m' HK).
  apply (BtKeepA.fk_out_weaken GC GK LB m m' HK'). intros x Hx. unfold GK. cbn [in_franges]. right. exact Hx.
Qed.

(* FI across a step whose writes stay in GC *)
Lemma fi_step : forall m1 m m' X X',
  FI m1 m X -> BRm m' X' -> trees_rod_clearA m' -> agree_out GC m m' -> mem_grows m m' -> FI m1 m' X'.
Proof using .
  intros m1 m m' X X' HF HB HRC HAG' HG'. apply (fi_stepK m1 m m' X X' HF HB HRC); [| exact HG' |].
  - eapply agree_out_weaken; [exact HAG' | exact gc_gfb].
  - exact (BtKeepA.fk_out_of_agree GC LB m m' HAG').
Qed.

Lemma fi_init : forall m1 X, BRm m1 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRodA6a.trees_rod_clearA m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m1 (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, 128)] mem m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.mem_grows mem m1 -> FI m1 m1 X.
Proof using .
  intros m1 X HB HRC MF HP HG. split; [exact HB|]. split; [exact HRC|]. split; [apply agree_out_refl|].
  split; [exact MF|]. split; [apply mem_grows_refl|]. split; [exact HP|]. split; [exact HG|].
  apply (BtKeepA.fk_out_weaken [(SP, 128)] GK LB mem m1 (BtKeepA.fk_out_of_agree _ LB _ _ HP)).
  intros x [Hx|[]]. unfold GK. cbn [in_franges]. left. exact Hx.
Qed.

(* the post's keep (r10): every FI memory keeps the live blocks outside WT *)
Lemma fi_keepT : forall m1 m X, FI m1 m X -> FrameA.fk_keep_out WT LB mem m.
Proof using .
  intros m1 m X (_ & _ & _ & _ & _ & _ & _ & HK). apply (BtKeepA.fk_out_weaken GK WT LB mem m HK).
  intros x Hx. unfold GK, GC, WT in *. cbn [in_franges] in *. unfold TFB_FRAME6a, BT_FRAME6a in *. lia.
Qed.

(* the frame's own cells across a stretch inside FI *)
Lemma fi_frame : forall m1 m X a w v, FI m1 m X -> cell s6a_segs m1 a w v -> SP <= a -> a + Z.of_nat w <= sp ->
  cell s6a_segs m a w v.
Proof using HLb HSTRM HUB Hcf.
  intros m1 m X a w v (_ & _ & HAG & _) Hc H1 H2. pose proof tf_sp_hi as (SH1 & SH2).
  apply (cell_agree_out s6a_segs GFB m1 m a w v HAG); [| unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in *; lia | lia | exact Hc].
  intros x Hx. apply frame_gfb. lia.
Qed.

(* GC's ranges are client ranges for the heap predicate (FrameHeapA.aheap_frame_a) *)
Lemma gc_client : forall (CI : list (Z * Z)) r, In r GC -> AMalloc_iface.aclient_range CI LB (ATOP + 4096) (fst r) (snd r).
Proof using HH.
  intros CI r Hr. pose proof tf_sp_hi as (SH1 & SH2). pose proof (tfa_sp1 HH) as SP1.
  unfold GC in Hr. destruct Hr as [<-|[<-|[<-|[<-|[]]]]]; cbn [fst snd].
  - destruct (tfa_lS HH) as (b & Hb & H1 & H2). exact (BtA_26.acr_block CI LB b S dsl_SIZE Hb H1 H2).
  - destruct (tfa_lP HH) as (b & Hb & H1 & H2). exact (BtA_26.acr_block CI LB b PB PBL Hb H1 H2).
  - apply BtA_26.acr_stack; unfold TFB_FRAME6a, BT_FRAME6a in *; lia.
  - destruct (tfa_lT HH) as (b & Hb & H1 & H2). exact (BtA_26.acr_block CI LB b TM 4 Hb H1 ltac:(lia)).
Qed.

Lemma own_client : forall (CI : list (Z * Z)), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range CI LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096) SP 128.
Proof using HH.
  intros CI. pose proof tf_sp_hi as (SH1 & SH2). pose proof (tfa_sp1 HH) as SP1.
  apply BtA_26.acr_stack; unfold TFB_FRAME6a, BT_FRAME6a in *; lia.
Qed.

End Walk.
End FXG.
