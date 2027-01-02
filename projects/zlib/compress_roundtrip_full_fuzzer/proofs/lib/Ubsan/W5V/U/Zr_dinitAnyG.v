(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zr_dinitAnyG - the U twin (UBSan round-trip image RtImageU) of plain live                      (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * W5R.P.Zr_dinitAnyG — deflateInit2_ at EVERY setting the round-trip driver can pass, in one post form (mmap-port,
                ; geometry pin,        (b); the dispatcher IDiRT's G widening needs)

    [deflateInit2_anyG : forall lva wbarg ml st, -1 <= lva <= 9 -> D3Geom.d3_wb_ok wbarg -> 1 <= ml <= 9 ->
    0 <= st <= 4 -> deflateInit2_stmtAnyG lva wbarg ml st]: deflateInit2_(strm, lva, 8, wbarg, ml, st, version, 112)
    implements M1's dalloc_s' wbarg ml with the post [dinit_postUG (d3_wrap wbarg) (zdefl_level lva) st (d3_w wbarg) ml]
    (the wrap, the posted level and the state's windowBits as D3Geom / Chunk name them).  [dinit_postUG] is the eight
    walks' posts in one form: DREPqG + dszG + dlay_ceilG at the state's sizes, with the stream's private zstrm
    [zsGwG w] (crc32's adler 0 at the gzip wrap).  The proof dispatches to Zr_dinitSG / SDG / W8G / SDW8G / W0G / SDW0G
    / W2G / SDW2G.  NEW. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D3Geom.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Chunk.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target
  ubsan_halts.Spec.Driver ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Printf_lib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Printf_stdio_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Printf_pieces.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_zrd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dreset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dendk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_dinit_pieces.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dinit_tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_cfgtab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_dresetG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_dinit_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dmodelS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinit_tailS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_m1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinitS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dmodelSG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_dinit_piecesG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinit_tailSG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinit_tailWG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinit_tailW2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinitSG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinitSDG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinitW8G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinitSDW8G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinitW0G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinitSDW0G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinitW2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinitSDW2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.RefDeflSafeI5b
  ubsan_halts.Z.HarnessSmall ubsan_halts.Z.ZApiInst ubsan_halts.Z.DeflateTaintRel ubsan_halts.Z.ZTaint
  ubsan_halts.Z.BoundPat ubsan_halts.Z.ZPat ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Local Notation MP := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M PState).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.


(** the stream's private zstrm after deflateReset: adler32's 1 at wrap 0 / 1, crc32's 0 at wrap 2 *)
Definition zsGwG (w : Z) : zstrm := if w =? 2 then zsG2W else zsG.

(** the eight walks' posts in one form *)
Definition dinit_postUG (w lvp st wb ml : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (b : dblk') (s' : PState) : machine_state -> Prop :=
  let '((ps, As), (pw, Aw), (pp, Ap), (ph, Ah), (pb, Ab)) := b in
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ exists (G : N -> Z -> Z),
         lx_post_env m m' s s' (blk5_blocksG (ps, pw, pp, ph, pb) As Aw Ap Ah Ab (Z.shiftl 1 wb) (Z.shiftl 1 (ml + 7)) (Z.shiftl 1 (ml + 6)))
           LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
         /\ a0 = wint Z_OK
         /\ rw_cells usegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
         /\ DREPqG m' (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_drep.mkDL S As Aw Ap
           Ah Ab 0 0) (dinitGSG_of G w wb ml lvp st) (zsGwG w)
         /\ dszG (dinitGSG_of G w wb ml lvp st) (2 ^ wb) (2 ^ (ml + 7)) (2 ^ (ml + 6))
         /\ dlay_ceilG (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_drep.mkDL S As Aw
           Ap Ah Ab 0 0) (Z.shiftl 1 wb) (Z.shiftl 1 (ml + 7)) (Z.shiftl 1 (ml + 6)).

Lemma postS_UG : forall lv st wb ml ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms',
  dinitRSG_post lv st wb ml ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms' ->
  dinit_postUG 1 lv st wb ml ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms'.
Proof. intros until ms'. destruct b as [[[[[ps As] [pw Aw]] [pp Ap]] [ph Ah]] [pb Ab]]. intros H. exact H. Qed.

Lemma postW0_UG : forall lv st wb ml ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms',
  dinitRW0G_post lv st wb ml ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms' ->
  dinit_postUG 0 lv st wb ml ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms'.
Proof. intros until ms'. destruct b as [[[[[ps As] [pw Aw]] [pp Ap]] [ph Ah]] [pb Ab]]. intros H. exact H. Qed.

Lemma postW2_UG : forall lv st wb ml ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms',
  dinitRW2G_post lv st wb ml ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms' ->
  dinit_postUG 2 lv st wb ml ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms'.
Proof. intros until ms'. destruct b as [[[[[ps As] [pw Aw]] [pp Ap]] [ph Ah]] [pb Ab]]. intros H. exact H. Qed.

(** D3Geom's wrap / window and Chunk's posted level at each arm *)
Lemma d3_wrap_z : forall wb, 8 <= wb <= 15 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_wrap wb = 1.
Proof. intros wb H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_wrap. replace (wb
  <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (15 <? wb) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. Qed.
Lemma d3_w_z : forall wb, 9 <= wb <= 15 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_w
  wb = wb.
Proof. intros wb H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_w. replace (wb <?
  0) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (15 <? wb) with false by (symmetry; apply Z.ltb_ge; lia). cbv zeta.
  replace (wb =? 8) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. Qed.
Lemma d3_wrap_r : forall wb, 9 <= wb <= 15 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_wrap (- wb) = 0.
Proof. intros wb H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_wrap. replace (-
  wb <? 0) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. Qed.
Lemma d3_w_r : forall wb, 9 <= wb <= 15 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_w
  (- wb) = wb.
Proof. intros wb H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_w. replace (- wb
  <? 0) with true by (symmetry; apply Z.ltb_lt; lia). cbv zeta.
  replace (- - wb) with wb by lia. replace (wb =? 8) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. Qed.
Lemma d3_wrap_g : forall wb, 9 <= wb <= 15 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_wrap (wb + 16) = 2.
Proof. intros wb H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_wrap. replace (wb
  + 16 <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (15 <? wb + 16) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. Qed.
Lemma d3_w_g : forall wb, 9 <= wb <= 15 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_w
  (wb + 16) = wb.
Proof. intros wb H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_w. replace (wb +
  16 <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (15 <? wb + 16) with true by (symmetry; apply Z.ltb_lt; lia). cbv zeta.
  replace (wb + 16 - 16) with wb by lia. replace (wb =? 8) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. Qed.
Lemma zlevel_id : forall lv, 0 <= lv <= 9 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Chunk.zdefl_level lv = lv.
Proof. intros lv H. unfold
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Chunk.zdefl_level. replace (lv =? -1) with
  false by (symmetry; apply Z.eqb_neq; lia). reflexivity. Qed.

(** deflateInit2_(strm, lva, 8, wbarg, ml, st, version, 112) at any driver setting, in one post form *)
Definition deflateInit2_stmtAnyG (lva wbarg ml st : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wint lva -> a2 = wz 8 -> a3 = wz wbarg -> a4 = wz ml -> a5 = wz st -> a6 = wz A_ZVERSION -> a7 = wz ZS_SIZEOF ->
  implM usegs (dalloc_s' wbarg ml) s
        (dinit_postUG (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_wrap wbarg)
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Chunk.zdefl_level lva) st
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_w wbarg) ml
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEINIT2_) fc None m (seg_rom usegs)).

Section ANY.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HTRI : tr_init_stmtG.

  (** apply one walk's statement [W] and convert its post with [CV] *)
  Local Ltac walk W CV := eapply implM_mono; [eapply W; eassumption| intros ?b ?s' ?ms' ?P; apply CV; exact P].

  Theorem deflateInit2_anyG : forall lva wbarg ml st, -1 <= lva <= 9 ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_wb_ok wbarg -> 1 <= ml <= 9 -> 0 <= st
    <= 4 ->
    deflateInit2_stmtAnyG lva wbarg ml st.
Proof using All.
    intros lva wbarg ml st Hl Hw Hm Hs. unfold deflateInit2_stmtAnyG. intros.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_wb_ok in Hw.
    destruct (Z.eqb_spec lva (-1)) as [EL|EL].
    - subst lva. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Chunk.zdefl_level
      (-1)) with 6.
      destruct Hw as [Hz|[Hr|Hg]].
      + destruct (Z.eqb_spec wbarg 8) as [E8|E8].
        * subst wbarg. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_wrap 8) with
          1. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_w 8) with 9.
          pose proof (deflateInit2_proofRW8G_dflt MALLOC HND HBR HBD HFRAME HTRI st ml Hs Hm) as W.
          unfold deflateInit2_stmtRW8G in W. walk W postS_UG.
        * rewrite (d3_wrap_z wbarg ltac:(lia)), (d3_w_z wbarg ltac:(lia)).
          pose proof (deflateInit2_proofRSG_dflt MALLOC HND HBR HBD HFRAME HTRI st wbarg ml Hs ltac:(lia) Hm) as W.
          unfold deflateInit2_stmtRSG in W. walk W postS_UG.
      + remember (- wbarg) as wb eqn:Ewb. assert (wbarg = - wb) by lia. subst wbarg.
        rewrite (d3_wrap_r wb ltac:(lia)), (d3_w_r wb ltac:(lia)).
        pose proof (deflateInit2_proofRW0G_dflt MALLOC HND HBR HBD HFRAME HTRI st wb ml Hs ltac:(lia) Hm) as W.
        unfold deflateInit2_stmtRW0G in W. walk W postW0_UG.
      + remember (wbarg - 16) as wb eqn:Ewb. assert (wbarg = wb + 16) by lia. subst wbarg.
        rewrite (d3_wrap_g wb ltac:(lia)), (d3_w_g wb ltac:(lia)).
        pose proof (deflateInit2_proofRW2G_dflt MALLOC HND HBR HBD HFRAME HTRI st wb ml Hs ltac:(lia) Hm) as W.
        unfold deflateInit2_stmtRW2G in W. walk W postW2_UG.
    - rewrite (zlevel_id lva ltac:(lia)).
      destruct Hw as [Hz|[Hr|Hg]].
      + destruct (Z.eqb_spec wbarg 8) as [E8|E8].
        * subst wbarg. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_wrap 8) with
          1. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D3Geom.d3_w 8) with 9.
          pose proof (deflateInit2_proofRW8G MALLOC HND HBR HBD HFRAME HTRI lva st ml ltac:(lia) Hs Hm) as W.
          unfold deflateInit2_stmtRW8G in W. walk W postS_UG.
        * rewrite (d3_wrap_z wbarg ltac:(lia)), (d3_w_z wbarg ltac:(lia)).
          pose proof (deflateInit2_proofRSG MALLOC HND HBR HBD HFRAME HTRI lva st wbarg ml ltac:(lia) Hs ltac:(lia) Hm) as W.
          unfold deflateInit2_stmtRSG in W. walk W postS_UG.
      + remember (- wbarg) as wb eqn:Ewb. assert (wbarg = - wb) by lia. subst wbarg.
        rewrite (d3_wrap_r wb ltac:(lia)), (d3_w_r wb ltac:(lia)).
        pose proof (deflateInit2_proofRW0G MALLOC HND HBR HBD HFRAME HTRI lva st wb ml ltac:(lia) Hs ltac:(lia) Hm) as W.
        unfold deflateInit2_stmtRW0G in W. walk W postW0_UG.
      + remember (wbarg - 16) as wb eqn:Ewb. assert (wbarg = wb + 16) by lia. subst wbarg.
        rewrite (d3_wrap_g wb ltac:(lia)), (d3_w_g wb ltac:(lia)).
        pose proof (deflateInit2_proofRW2G MALLOC HND HBR HBD HFRAME HTRI lva st wb ml ltac:(lia) Hs ltac:(lia) Hm) as W.
        unfold deflateInit2_stmtRW2G in W. walk W postW2_UG.
  Qed.
End ANY.
End WithCeiling0.
