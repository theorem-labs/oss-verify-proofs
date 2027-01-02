(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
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
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation sh := shadow_of.
Section Steps.
Context {rc:runConstT}.
Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32) (m:word->option byte)
  (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
  (p:Z).
Local Notation regs r x0 x1 x2 x3 x4 x5 x7 x9 := (mkR r sp gp tp t0 t1 t2 s0 s1 x0 x1 x2 x3 x4 a5 a6 a7
  s2 s3 s4 x5 (wz p) x7 s8 x9 (wz SHB) s11 t3 t4 t5 t6).
Local Notation ev mm ip rs := (evtF image R Q (MS rs F ip fc None mm (seg_rom image))).
Local Notation reach mm off rs := (ev mm (pc off) rs).
Local Notation rs x0 x1 x2 x3 x4 := (regs ra x0 x1 x2 x3 x4 s5 s7 s9).
Local Notation cr have := (rs (wz 0) (wz (sh p)) (wz have) a3 a4).
Local Notation pr have := (rs (wz (p+16)) (wz 0) (wz (have-1)) a3 a4).
Local Notation nr x0 x2 x3 := (rs x0 (wz (p+8)) x2 x3 a4).
Local Ltac open_block pos al sz rv fps :=
  gz_blk_open p pos al sz rv fps;
  set (sv:=Z.shiftr p 3+SHB) in *; assert (esv:id (sv=Z.shiftr p 3+SHB)) by reflexivity; clearbody sv.

Lemma select have :
  0<p -> gz_blkA m p -> gz_fpA R p -> rw_cells image m p [C4 (wz have)] -> 0<=have<2^31 ->
  (have=0 -> reach m 0x3944 (cr 0)) ->
  (have<>0 -> reach m 0x1804 (cr have)) ->
  reach m 0x17d8 (rs a0 a1 a2 a3 a4).
Proof.
  intros pos (al & sz & rv) (fp & fps) count bound empty_case buffered.
  open_block pos al sz rv fps.
  zstep. replace (Z.land p 7) with 0 by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia;lia). zstep. if_true.
  do 2 zstep. rewrite <-esv. shz_rd sz 0. rewrite Z.add_0_r in RD.
  zstep. zstep. if_true. zstep. rewrite sx32_small by lia. zstep.
  unfold sh,shadow_of in empty_case,buffered. unfold id in esv. rewrite <-esv in empty_case,buffered.
  destruct (Z.eq_dec have 0) as [->|pending].
  - if_false. zstep. apply empty_case;reflexivity.
  - brF_t nonempty. apply buffered;exact pending.
Qed.

Lemma decrement have :
  0<p -> gz_blkA m p -> gz_fpA R p -> 0<have<2^31 ->
  mem_inv image m -> rw_cells image m p [C4 (wz have)] ->
  (forall mm, rw_cells image mm p [C4 (wz (have-1))] -> munch [(p,p+4)] m mm ->
    wmono image m mm -> mem_inv image mm -> reach mm 0x181c (pr have)) ->
  reach m 0x1804 (cr have).
Proof.
  intros pos (al & sz & rv) (fp & fps) bound inv cell next.
  pose proof (munch_refl [(p,p+4)] m) as mu. pose proof (wmono_refl image m) as wm.
  unfold sh,shadow_of. open_block pos al sz rv fps. shz_rd sz 0. rewrite Z.add_0_r in RD.
  zstep. zstep. if_true. do 3 zstep. eapply next;eassumption.
Qed.

Lemma position offset :
  0<p -> gz_blkA m p -> gz_fpA R p -> -2^63<=offset<2^63-1 ->
  mem_inv image m -> rw_cells image m (p+16) [C8 (wz offset)] ->
  (forall mm x0 x2 x3, rw_cells image mm (p+16) [C8 (wz (offset+1))] -> munch [(p+16,p+24)] m mm ->
    wmono image m mm -> mem_inv image mm -> reach mm 0x1854 (nr x0 x2 x3)) ->
  reach m 0x181c (rs (wz (p+16)) a1 a2 a3 a4).
Proof.
  intros pos (al & sz & rv) (fp & fps) bound inv cell next.
  pose proof (munch_refl [(p+16,p+24)] m) as mu. pose proof (wmono_refl image m) as wm.
  open_block pos al sz rv fps. do 2 zstep. vsh p 16 sv esv. shz_rd sz 2. zstep. zstep. if_true.
  do 3 zstep. unfold bv_lts. rewrite !Shadow.signed_lit_small64 by lia. rewrite (proj2 (Z.ltb_ge (offset+1) offset) ltac:(lia)). cbn [negb]. zstep. zstep. if_true. do 2 zstep. eapply next;eassumption.
Qed.

Lemma cursor addr :
  0<p -> gz_blkA m p -> gz_fpA R p -> 0<addr<2^47 ->
  mem_inv image m -> rw_cells image m (p+8) [C8 (wz addr)] ->
  (forall mm x1 x2 x3 x4, rw_cells image mm (p+8) [C8 (wz (addr+1))] -> munch [(p+8,p+16)] m mm ->
    wmono image m mm -> mem_inv image mm -> reach mm 0x188c (rs (wz addr) x1 x2 x3 x4)) ->
  reach m 0x1854 (nr a0 a2 a3).
Proof.
  intros pos (al & sz & rv) (fp & fps) bound inv cell next.
  pose proof (munch_refl [(p+8,p+16)] m) as mu. pose proof (wmono_refl image m) as wm.
  open_block pos al sz rv fps. do 2 zstep. vsh p 8 sv esv. shz_rd sz 1. zstep. zstep. if_true.
  do 2 zstep. do 2 zstep. brF_t pointer_bound. zstep. zstep. if_true. zstep. eapply next;eassumption.
Qed.

Lemma byte_value addr marker b :
  0<=addr<2^47 -> 0<=marker<8 -> (marker=0 \/ addr mod 8<marker) ->
  rw_cells image m addr [C1 b] -> ov_read_bytes image m (wa (sh addr)) 1=Some [Z_to_bv 8 marker] ->
  rng R addr 1 -> rng R (sh addr) 1 ->
  (forall x1 x2, reach m 0x3954 (regs ra (wz addr) x1 x2 a3 a4 s5 (wz (bv_unsigned b)) s11)) ->
  reach m 0x188c (rs (wz addr) a1 a2 a3 a4).
Proof.
  intros address size allowed cell shadow data_range shadow_range next. unfold sh,shadow_of in shadow,shadow_range.
  assert (slim:0<=Z.shiftr addr 3+SHB<2^47)
    by (unfold SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  do 3 zstep.
  assert (sign:sxb (Z_to_bv 8 marker)=wz marker).
  { unfold sxb,bv_signed,bv_swrap,bv_wrap. change (bv_half_modulus 8) with 128. change (bv_modulus 8) with 256.
    rewrite unsigned_lit8 by lia. f_equal;Z.div_mod_to_equations;lia. }
  rewrite sign. zstep. zstep. destruct (Z.eq_dec marker 0) as [->|nz].
  - if_true. do 2 zstep. apply next.
  - brF_f not_full. zstep. zstep.
    replace (Z.land addr 7) with (addr mod 8) by (change 7 with (Z.ones 3);rewrite Z.land_ones by lia;reflexivity).
    pose proof (Z.mod_pos_bound addr 8 ltac:(lia)). zstep. brF_f_by too_short ltac:(rewrite !zb_signed, !unsigned_lit in too_short by lia;
      destruct (Z.ltb_spec0 marker (2^63));destruct (Z.ltb_spec0 (addr mod 8) (2^63));lia).
    do 3 zstep. apply next.
Qed.
End Steps.
