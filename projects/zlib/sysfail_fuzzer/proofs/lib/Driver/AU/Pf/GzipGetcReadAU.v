(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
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

Section Read.
Context {rc:runConstT}.
Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32) (m:word->option byte)
  (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
  (p fb:Z).
Local Notation regs r v0 v1 v2 v3 v4 v8 := (mkR r sp gp tp t0 t1 t2 s0 s1 v0 v1 v2 v3 a4 a5 a6 a7
  s2 (wz p) v4 (wz fb) (wz SHB) s7 v8 s9 s10 s11 t3 t4 t5 t6).
Local Notation ev ip rs := (evtF image R Q (MS rs F ip fc None m (seg_rom image))).
Local Notation reach off rs := (ev (pc off) rs).
Local Notation rs v0 v1 v2 v3 v4 v8 := (regs ra v0 v1 v2 v3 v4 v8).
Local Notation index := (wz (Z.shiftr p 3)).
Local Notation data_shadow := (wz (shadow_of p)).
Local Notation sr v0 v1 v2 v3 x := (rs v0 v1 v2 v3 s4 x).
Local Notation fetch := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
Local Ltac open_block pos al sz rv fps :=
  gz_blk_open p pos al sz rv fps;
  set (sv:=Z.shiftr p 3+SHB) in *; assert (esv:id (sv=Z.shiftr p 3+SHB)) by reflexivity; clearbody sv.

Lemma status err :
  0<p -> gz_blkA m p -> gz_fpA R p -> rw_cells image m (p+120) [C4 (wz err)] ->
  (err=0 \/ err= -5) ->
  reach 0x184 (sr a0 (wz (p+76)) (wz err) (wz (-5)) index) ->
  reach 0x12c (rs a0 a1 a2 a3 s4 s8).
Proof.
  intros pos (al & sz & rv) (fp & fps) cell normal next.
  open_block pos al sz rv fps. do 3 zstep. vsh p 120 sv esv. shz_rd sz 15.
  zstep. zstep. if_false. zstep. rewrite sx32_small by (destruct normal;lia).
  do 4 zstep. destruct normal as [->| ->].
  - if_false. zstep. if_true. exact next.
  - if_true. exact next.
Qed.

Lemma retry again :
  0<p -> gz_blkA m p -> gz_fpA R p -> rw_cells image m (p+76) [C4 (wz again)] ->
  0<=again<2^31 ->
  (again=0 -> reach 0x1ac (sr (wz 0) (wz (p+76)) a2 a3 index)) ->
  (again<>0 -> ev (wz AddrAUS.f_gz_error)
    (regs (pc 0x1ac) (wz p) (wz 0) (wz 0) a3 s4 index)) ->
  reach 0x184 (sr a0 (wz (p+76)) a2 a3 index).
Proof.
  intros pos (al & sz & rv) (fp & fps) cell range no_retry clear_error.
  open_block pos al sz rv fps. do 2 zstep. vsh p 76 sv esv. shz_rd sz 9.
  zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep.
  destruct (Z.eq_dec again 0) as [->|nz].
  - if_true. apply no_retry;reflexivity.
  - brF_f taken. do 4 zstep. apply clear_error;exact nz.
Qed.

Lemma pending have :
  0<p -> gz_blkA m p -> gz_fpA R p -> rw_cells image m p [C4 (wz have)] ->
  0<=have<2^31 ->
  (have=0 -> reach 0x230 (sr (wz 0) a1 a2 a3 data_shadow)) ->
  (have<>0 -> reach 0x1c0 (sr (wz have) a1 a2 a3 data_shadow)) ->
  reach 0x1ac (sr a0 a1 a2 a3 index).
Proof.
  intros pos (al & sz & rv) (fp & fps) cell range empty ready.
  open_block pos al sz rv fps. unfold shadow_of in empty,ready. unfold id in esv.
  rewrite <-esv in empty,ready. zstep. rewrite <-esv. shz_rd sz 0.
  rewrite Z.add_0_r in RD. zstep. zstep. if_false. zstep.
  rewrite sx32_small by lia. zstep. destruct (Z.eq_dec have 0) as [->|nz].
  - if_true. apply empty;reflexivity.
  - brF_f missing. apply ready;exact nz.
Qed.

Lemma request :
  ev (wz AddrAUS.f_gz_read)
    (regs (pc 0x244) (wz p) (wz (fb+32)) (wz 1) a3 (wz (fb+32)) data_shadow) ->
  reach 0x230 (sr a0 a1 a2 a3 data_shadow).
Proof. intro next. do 5 zstep. exact next. Qed.

Lemma read_count count :
  0<=count<2^63 ->
  (count=0 -> reach 0x264 (rs (wz (-1)) (wz count) a2 a3 s4 s8)) ->
  (count<>0 -> reach 0x250 (rs (wz (-1)) (wz count) a2 a3 s4 s8)) ->
  reach 0x244 (rs (wz count) a1 a2 a3 s4 s8).
Proof.
  intros range empty byte. do 3 zstep. destruct (Z.eq_dec count 0) as [->|nz].
  - if_true. apply empty;reflexivity.
  - brF_f missing. apply byte;exact nz.
Qed.
Lemma byte_result addr marker b :
  0<=addr<2^47 -> 0<=marker<8 -> (marker=0 \/ addr mod 8<marker) ->
  rw_cells image m addr [C1 b] -> ov_read_bytes image m (wa (shadow_of addr)) 1=Some [Z_to_bv 8 marker] ->
  rng R addr 1 -> rng R (shadow_of addr) 1 ->
  (forall scratch,reach 0x264 (rs (wz (bv_unsigned b)) scratch a2 a3 (wz addr) s8)) ->
  reach 0x250 (rs a0 a1 a2 a3 (wz addr) s8).
Proof.
  intros address size allowed cell shadow data_range shadow_range next.
  unfold shadow_of in shadow,shadow_range.
  assert (slim:0<=Z.shiftr addr 3+SHB<2^47)
    by (unfold SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  do 3 zstep.
  assert (sign:sxb (Z_to_bv 8 marker)=wz marker).
  { unfold sxb,bv_signed,bv_swrap,bv_wrap.
    change (bv_half_modulus 8) with 128. change (bv_modulus 8) with 256.
    rewrite unsigned_lit8 by lia. f_equal;Z.div_mod_to_equations;lia. }
  rewrite sign. zstep. destruct (Z.eq_dec marker 0) as [->|nz].
  - if_false. zstep. apply next.
  - brF_t partial. clear partial. zstep.
    replace (Z.land addr 7) with (addr mod 8) by (change 7 with (Z.ones 3);rewrite Z.land_ones by lia;reflexivity).
    pose proof (Z.mod_pos_bound addr 8 ltac:(lia)). zstep. brF_t_by ok ltac:(rewrite !zb_signed, !unsigned_lit in ok by lia;
      destruct (Z.ltb_spec0 marker (2^63));destruct (Z.ltb_spec0 (addr mod 8) (2^63));lia). zstep. apply next.
Qed.
End Read.
