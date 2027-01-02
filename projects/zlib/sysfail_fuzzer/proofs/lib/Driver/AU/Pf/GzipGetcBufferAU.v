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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcFastAU GzipGetcReadAU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).

Definition stores (p:Z) := [(p,p+4);(p+8,p+24)].

Section Buffer.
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
Local Ltac apart := cbn [disjoint_from cells_size csize stores fst snd]; intuition lia.

Lemma take have offset addr marker b :
  0<p -> gz_blkA m p -> gz_fpA R p -> mem_inv image m ->
  0<have<2^31 -> -2^63<=offset<2^63-1 -> 0<addr<2^47 ->
  (addr<p \/ p+24<=addr) ->
  rw_cells image m p [C4 (wz have)] ->
  rw_cells image m (p+16) [C8 (wz offset)] ->
  rw_cells image m (p+8) [C8 (wz addr)] ->
  rw_cells image m addr [C1 b] ->
  0<=marker<8 -> (marker=0 \/ addr mod 8<marker) ->
  ov_read_bytes image m (wa (shadow_of addr)) 1=Some [Z_to_bv 8 marker] ->
  rng R addr 1 -> rng R (shadow_of addr) 1 ->
  (forall mm i1 i2 i3, gz_blkA mm p -> mem_inv image mm -> wmono image m mm -> munch (stores p) m mm ->
     rw_cells image mm p [C4 (wz (have-1))] ->
     rw_cells image mm (p+8) [C8 (wz (addr+1))] ->
     rw_cells image mm (p+16) [C8 (wz (offset+1))] ->
     reach mm 0x264 (rs (wz (bv_unsigned b)) i1 i2 i3 (wz addr) data_shadow)) ->
  reach m 0x1c0 (sr (wz have) a1 a2 a3 data_shadow).
Proof.
  intros pos blk fp inv have_ok offset_ok addr_ok different cnt off ptr byte_cell
    marker_ok accessible shadow data_rng sh_rng next.
  pose proof (proj2 (proj2 blk)) as geo.
  assert (band:forall x, SHB<=x<HIGHMEM_LO -> x<p \/ p+248<=x)
    by (unfold amem_rng in geo; intros x range;lia).
  eapply GzipGetcFastAU.consume;try eassumption.
  intros m1 cnt1 mu1 wm1 inv1.
  assert (blk1:gz_blkA m1 p).
  { eapply gz_blkA_munch;[lia| |exact blk|exact mu1].
    intros x range;specialize (band x range);cbn [outside fst snd];intuition lia. }
  eapply GzipGetcFastAU.advance_pos with (offset:=offset);try eassumption.
  { eapply rw_cells_transport; [exact off|exact mu1|exact wm1|apart]. }
  intros m2 i0 i1 i2 i3 off2 mu2 wm2 inv2.
  assert (blk2:gz_blkA m2 p).
  { eapply gz_blkA_munch;[lia| |exact blk1|exact mu2].
    intros x range;specialize (band x range);cbn [outside fst snd];intuition lia. }
  eapply GzipGetcFastAU.advance_next with (addr:=addr);try eassumption.
  { eapply rw_cells_transport; [|exact mu2|exact wm2|apart].
    eapply rw_cells_transport; [exact ptr|exact mu1|exact wm1|apart]. }
  intros mm j0 j1 j2 j3 ptr3 mu3 wm3 inv3.
  assert (wm:wmono image m mm) by (eapply wmono_trans;[exact wm1|eapply wmono_trans;eassumption]).
  assert (mu:munch (stores p) m mm).
  { intros x away. cbn [stores outside fst snd] in away. rewrite mu3,mu2,mu1;
      cbn [outside fst snd];intuition lia. }
  assert (blk3:gz_blkA mm p).
  { eapply gz_blkA_munch;[lia| |exact blk|exact mu].
    intros x range;specialize (band x range);cbn [stores outside fst snd];intuition lia. }
  eapply GzipGetcReadAU.byte_result with (marker:=marker) (b:=b);try solve [eassumption|lia].
  { eapply rw_cells_transport;[exact byte_cell|exact mu|exact wm|apart]. }
  { assert (sr:SHB<=shadow_of addr<HIGHMEM_LO).
    { unfold shadow_of,SHB,HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations;lia. }
    cbn [ov_read_bytes] in shadow |- *. rewrite mu;[exact shadow|].
    rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in sr;lia).
    specialize (band _ sr);cbn [stores outside fst snd];intuition lia. }
  intros scratch. apply next;try eassumption.
  - eapply rw_cells_transport;[|exact mu3|exact wm3|apart].
    eapply rw_cells_transport;[exact cnt1|exact mu2|exact wm2|apart].
  - eapply rw_cells_transport;[exact off2|exact mu3|exact wm3|apart].
Qed.
End Buffer.
