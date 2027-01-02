(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).

Section Fast.
Context {rc:runConstT}.
Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32) (m:word->option byte)
  (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
  (p fb:Z).
Local Notation regs r v0 v1 v2 v3 v4 v8 := (mkR r sp gp tp t0 t1 t2 s0 s1 v0 v1 v2 v3 a4 a5 a6 a7
  s2 (wz p) v4 (wz fb) (wz SHB) s7 v8 s9 s10 s11 t3 t4 t5 t6).
Local Notation ev mm ip rs := (evtF image R Q (MS rs F ip fc None mm (seg_rom image))).
Local Notation reach mm off rs := (ev mm (pc off) rs).
Local Notation rs v0 v1 v2 v3 v4 v8 := (regs ra v0 v1 v2 v3 v4 v8).
Local Notation index := (wz (Z.shiftr p 3)).
Local Notation data_shadow := (wz (shadow_of p)).
Local Notation sr v0 v1 v2 v3 x := (rs v0 v1 v2 v3 s4 x).
Local Notation fetch := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
Local Ltac open_block pos al sz rv fps :=
  gz_blk_open p pos al sz rv fps;
  set (sv:=Z.shiftr p 3+SHB) in *; assert (esv:id (sv=Z.shiftr p 3+SHB)) by reflexivity; clearbody sv.

Lemma consume have :
  0<p -> gz_blkA m p -> gz_fpA R p -> 0<have<2^31 ->
  mem_inv image m -> rw_cells image m p [C4 (wz have)] ->
  (forall mm, rw_cells image mm p [C4 (wz (have-1))] -> munch [(p,p+4)] m mm ->
    wmono image m mm -> mem_inv image mm ->
    reach mm 0x1d4 (sr (wz (p+16)) (wz (have-1)) a2 a3 data_shadow)) ->
  reach m 0x1c0 (sr (wz have) a1 a2 a3 data_shadow).
Proof.
  intros pos (al & sz & rv) (fp & fps) have_range MI cell next.
  pose proof (munch_refl [(p,p+4)] m) as MU. pose proof (wmono_refl image m) as WM.
  unfold shadow_of. open_block pos al sz rv fps. shz_rd sz 0. rewrite Z.add_0_r in RD.
  zstep. zstep. if_false. do 3 zstep.
  unfold shadow_of in next. unfold id in esv. rewrite esv. eapply next;eassumption.
Qed.

Local Lemma increments_signed value :
  -2^63<=value<2^63-1 -> bv_lts (wz (value+1)) (wz value)=false.
Proof.
  intros bound. unfold bv_lts. rewrite !Shadow.signed_lit_small64 by lia.
  apply Z.ltb_ge;lia.
Qed.

Lemma advance_pos offset :
  0<p -> gz_blkA m p -> gz_fpA R p -> -2^63<=offset<2^63-1 ->
  mem_inv image m -> rw_cells image m (p+16) [C8 (wz offset)] ->
  (forall mm scratch0 scratch1 scratch2 scratch3, rw_cells image mm (p+16) [C8 (wz (offset+1))] ->
    munch [(p+16,p+24)] m mm -> wmono image m mm -> mem_inv image mm ->
    reach mm 0x1fc (sr scratch0 scratch1 scratch2 scratch3 data_shadow)) ->
  reach m 0x1d4 (sr (wz (p+16)) a1 a2 a3 data_shadow).
Proof.
  intros pos (al & sz & rv) (fp & fps) offset_range MI cell next.
  pose proof (munch_refl [(p+16,p+24)] m) as MU. pose proof (wmono_refl image m) as WM.
  open_block pos al sz rv fps. do 2 zstep. vsh p 16 sv esv. shz_rd sz 2. zstep. zstep. if_false.
  do 2 zstep. zstep. rewrite increments_signed by lia. zstep. zstep. if_false.
  zstep. eapply next;eassumption.
Qed.

Lemma advance_next addr :
  0<p -> gz_blkA m p -> gz_fpA R p -> 0<addr<2^47 ->
  mem_inv image m -> rw_cells image m (p+8) [C8 (wz addr)] ->
  (forall mm scratch0 scratch1 scratch2 scratch3, rw_cells image mm (p+8) [C8 (wz (addr+1))] ->
    munch [(p+8,p+16)] m mm -> wmono image m mm -> mem_inv image mm ->
    reach mm 0x250 (rs scratch0 scratch1 scratch2 scratch3 (wz addr) data_shadow)) ->
  reach m 0x1fc (sr a0 a1 a2 a3 data_shadow).
Proof.
  intros pos (al & sz & rv) (fp & fps) address MI cell next.
  pose proof (munch_refl [(p+8,p+16)] m) as MU. pose proof (wmono_refl image m) as WM.
  open_block pos al sz rv fps. do 3 zstep. vsh p 8 sv esv. shz_rd sz 1. zstep. zstep. if_false.
  do 2 zstep. do 2 zstep. brF_f overflow. zstep. zstep. if_false.
  do 2 zstep. eapply next;eassumption.
Qed.
End Fast.
