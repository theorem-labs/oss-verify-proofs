(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zg_inffast_dist.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 214 of its 241 lines of code are new or changed and 362 lines of the source are left out. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_c_tab Zg_infl_defs Zg_infl_iface Zg_inffast_defs Zg_inffast_exit Zg_inffast_copy Zg_inffast_win.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Zg_infl_defsA Zg_infl_ifaceA Zg_inffastA_defs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Import asan_ubsan_halts_any_exit.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV).
Notation brk_s := Zg_inffast_exit.brk_s.
Notation brk_c := Zg_inffast_exit.brk_c.
Notation OBT := Zg_inffast_copy.OBT.

Ltac sh_fact ACC a RS OK BB :=
  let b := fresh "b" in let SB := fresh "SB" in
  destruct (ACC 0 ltac:(lia)) as (b & SB & OK); rewrite Z.add_0_r in SB, OK;
  assert (BB : 0 <= bv_unsigned b < 8) by (pose proof (bv_unsigned_in_range 8 b); destruct OK as [?H|?H]; lia);
  pose proof (u8ro_read bsegs _ _ [b] 0 b (Z_to_bv 64 (Z.shiftr a 3 + SHB)) SB eq_refl ltac:(lia)
                ltac:(unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia)) as RS;
  clear SB.

Ltac sh_load RS := zs; zs; zs; clear RS; rewrite (sxb_small _) by lia.

Ltac mkR_lam n x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :=
  lazymatch n with
  | 1 => constr:(fun y : word => mkR y x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 2 => constr:(fun y : word => mkR x1 y x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 3 => constr:(fun y : word => mkR x1 x2 y x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 4 => constr:(fun y : word => mkR x1 x2 x3 y x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 5 => constr:(fun y : word => mkR x1 x2 x3 x4 y x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 6 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 y x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 7 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 y x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 8 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 y x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 9 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 y x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 10 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 11 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 12 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 y x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 13 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 y x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 14 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 y x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 15 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 y x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 16 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 y x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 17 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 y x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 18 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 y x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 19 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 y x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 20 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 y x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 21 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 y x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 22 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 y x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 23 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 y x24 x25 x26 x27 x28 x29 x30 x31)
  | 24 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 y x25 x26 x27 x28 x29 x30 x31)
  | 25 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 y x26 x27 x28 x29 x30 x31)
  | 26 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 y x27 x28 x29 x30 x31)
  | 27 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 y x28 x29 x30 x31)
  | 28 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y x29 x30 x31)
  | 29 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 y x30 x31)
  | 30 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 y x31)
  | 31 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 y)
  end.

Ltac join n PC :=
  Z_infl_c_kitA.with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      let f := mkR_lam n x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 in
      let R := fresh "REST" in
      enough (R : forall y : word, evt sg Q (MS (f y) F (Z_to_bv 64 PC) fc rv mm ro)); [ | intros ?; cbv beta ] end).
Ltac use_rest := lazymatch goal with R : forall y : word, evt _ _ _ |- _ => apply R end.
Ltac sh_cases OK :=
  let G0 := fresh "G" in let G1 := fresh "G" in let G2 := fresh "G" in
  destruct OK as [G0 | [G1 G2]]; [ ifF; use_rest | ifT; zs; zs; rewrite land7 by lia; ifT_s; use_rest ].
Ltac sh_br OK BB n PC := join n PC; [zs; sh_cases OK; clear OK BB | clear OK BB].

Ltac out_write OUT LOB ob out v :=
  let OUT2 := fresh "OUT" in
  lazymatch type of OUT with
  | u8arr _ ?m (il_NO (ix_L ?X)) (Z_infl_defs.iout_bytes _ (icset_outbuf ?c _) _) =>
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ ?a ?bs) _) =>
        replace (write_to_mem m a bs) with (write_to_mem m (wa (il_NO (ix_L X) + out)) bs) by (f_equal; unfold wa; word_eq_tac) end;
      pose proof (u8arr_write bsegs m (il_NO (ix_L X)) _ out (Z_to_bv 8 v) OUT ltac:(rewrite LOB; lia)) as OUT2; clear OUT;
      store_done;
      rewrite Z_infl_defs.iout_bytes_store in OUT2 by (rewrite ?Zg_inffast_copy.ic_outbuf_set, ?arr_len_set; lia);
      rewrite Zg_inffast_copy.icset_outbuf_twice, Zg_inffast_copy.ic_outbuf_set in OUT2;
      clear LOB;
      pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (arr_set ob out v)) (out + 1) ltac:(lia)) as LOB;
      apply (f_equal Z.of_nat) in LOB;
      rename OUT2 into OUT
  end.

Section RTS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section Mem.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave).

Lemma FFMB_split : forall f m, FFMB X s c r sv f m -> FFMsB X s c r sv m /\ FOUTB X c (f_ob f) (f_out f) m /\ mem_inv bsegs m.
Proof. intros f m (A & B & C). split; [exact A| split; [exact B| exact C]]. Qed.
Lemma ffmb_of_parts : forall f m, FFMsB X s c r sv m -> FOUTB X c (f_ob f) (f_out f) m -> mem_inv bsegs m -> FFMB X s c r sv f m.
Proof. intros f m A B C. split; [exact A| split; [exact B| exact C]]. Qed.
Lemma ffmbg_of_parts : forall s1 c1 f m,
  rw_cells bsegs m (ff_spB X) (ff_frame_cellsB X s c r sv) ->
  isA haII bsegs m (ix_L X) s1 -> isT bsegs m (ix_L X) s -> izs haII bsegs m (ix_L X) c1 -> icodes bsegs m (ix_L X) s -> iwin bsegs m (ix_L X) s -> iin m X ->
  iarrs s -> ilay_okA haII (ix_L X) s -> zsh bsegs m (il_S (ix_L X)) 14 ->
  FOUTB X c (f_ob f) (f_out f) m -> mem_inv bsegs m ->
  FFMBg X s c r sv s1 c1 f m.
Proof.
  intros s1 c1 f m FR GA GT ZS Gc Gw IN ARR LAY ZSH OUT MI. split; [| split; [exact OUT| exact MI]].
  split; [exact FR|]. split; [exact GA|]. split; [exact GT|]. split; [exact ZS|]. split; [exact Gc|]. split; [exact Gw|]. split; [exact IN|].
  split; [exact ARR|]. split; [exact LAY| exact ZSH].
Qed.

Lemma FFMsB_transport : forall Σ (me m' : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> (is_window_blk s <> None -> ix_hasw X = true) ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m' -> wmono bsegs me m' -> FFMsB X s c r sv m'.
Proof.
  intros Σ me m' XO HSg HA Whas (FR & GA & GT & ZS & Gc & Gw & IN & ARR & LAY & ZSH) MU WM.
  pose proof (proj2 (ix_strm_apart RT AF X Σ me XO HSg HA)) as SNO. pose proof (proj2 (ix_zsh_apart RT AF X Σ me XO HSg HA)) as ZNO. ix_open XO.
  destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). destruct XLay as (S0 & S8 & SLO & STOP & _). clear XFr.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  unfold ffWlB in MU. zhide.
  itr_groupsA MU WM.
  lazymatch type of MU with munch ?W _ _ =>
    apply (zsh_munch bsegs W me m' (il_S (ix_L X)) 14) in ZSH; [| exact MU| cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]; lia];
    apply (rw_cells_transport bsegs W me m') in FR; [| exact MU| exact WM| unfold ff_frame_cellsB, ff_spB; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ app length disjoint_from]; lia]
  end.
  split; [exact FR|]. split; [exact GA|]. split; [exact GT|]. split; [exact ZS|]. split; [exact Gc|]. split; [exact Gw|]. split; [exact IN|].
  split; [exact ARR|]. split; [exact LAY| exact ZSH].
Qed.
End Mem.

Lemma munch_WlB_WbB : forall X (m m' : mem), munch (ffWlB X) m m' -> munch (ffWbB X) m m'.
Proof. intros X m m' MU. eapply munch_weaken; [apply ffWlB_sub_WbB| exact MU]. Qed.

Lemma FSTATB_munch : forall X Σ s r (m m' : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> FSTATB X s r m -> munch (ffWbB X) m m' -> wmono bsegs m m' -> FSTATB X s r m'.
Proof.
  intros X Σ s r m m' XO HSg HA (FRK & SAV & FAK & STK & Gl & Gw) MU WM.
  pose proof (ix_fr_apart RT AF X Σ m XO HSg HA) as (FA1 & FA2 & FA3 & FA4). ix_open XO.
  destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). destruct XLay as (S0 & S8 & SLO & STOP & SA & _). unfold apart in SA.
  destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _). pose proof (FA3 q l INq) as FA3q. pose proof (FA4 q l INq) as FA4q. clear FA3 FA4.
  pose proof (shad_range (ix_Fr X) ltac:(lia)) as SRF. unfold SHB, K_HIGH_SHADOW_hi in SRF.
  unfold ffWbB, ff_spB in MU. unfold FSTATB.
  split.
  { destruct FRK as (r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & EQS & FRK). exists r0, j0, j8, j16, j232, j320, j544, j552. split; [exact EQS|].
    eapply rw_cells_transport; [exact FRK| exact MU| exact WM|]. unfold iframe_cells, islots.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ app length disjoint_from]. clear - XS1 XAs XNo SLO S0. repeat split; try exact I; lia. }
  split; [eapply isaved_munch; [exact SAV| exact MU| exact WM| intros lo hi [E|[E|[E|[]]]]; injection E as <- <-; left; lia| lia]|].
  split.
  { eapply ifake_munch; [exact FAK| exact MU| exact WM|]. destruct XFr as (F0 & F32 & FLO & _ & FAs & FS & _). unfold apart in FAs, FS.
    intros lo hi [E|[E|[E|[]]]]; injection E as <- <-; split; lia. }
  split; [eapply stk_transport_disjoint; [exact STK| exact MU| exact WM| unfold ff_spB; cbn [disjoint_from]; clear - XS1 XAs XNo SLO S0; lia]|].
  clear FA1 FA2 FA3q FA4q XFr SRF FRK SAV FAK STK INq Q1 Q2. zhide.
  itr_groupsA MU WM. split; [exact Gl| exact Gw].
Qed.

Section TP.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : bv 32).

Definition TPOSTB (me : mem) (res : fstep) : machine_state -> Prop :=
  match res with
  | FCont f' => fun ms' => exists x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 m',
      ms' = FFCB X s c r F fc f' x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 m'
      /\ munch (ffWbB X) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m'
      /\ FFMB X s c r sv f' m' /\ FINV (ixP X) s c f'
  | FBreak f' md g => fun ms' => exists x1 x5 x7 x8 x9 x10 x11 x14 x15 x17 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31 m',
      ms' = FFXB X s c r F fc f' x1 x5 x7 x8 x9 x10 x11 x14 x15 x17 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31 m'
      /\ munch (ffWbB X) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m'
      /\ FFMBg X s c r sv (brk_s s (Some (md, g))) (brk_c c (Some (md, g))) f' m' /\ FINV (ixP X) s c f'
  end.

Definition ff_brk_postB (f : ffs) (mm : option (Z * option Z)) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x7 x8 x9 x10 x11 x14 x15 x17 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31 m',
    ms' = FFXB X s c r F fc f x1 x5 x7 x8 x9 x10 x11 x14 x15 x17 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31 m'
    /\ munch (ffWbB X) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ FFMBg X s c r sv (brk_s s mm) (brk_c c mm) f m'.

Lemma tpostB_of_brk : forall f md g (me m : mem) ms',
  ff_brk_postB f (Some (md, g)) m ms' -> FINV (ixP X) s c f -> munch (ffWlB X) me m -> wmono bsegs me m ->
  TPOSTB me (FBreak f md g) ms'.
Proof.
  intros f md g me m ms' (y1 & y5 & y7 & y8 & y9 & y10 & y11 & y14 & y15 & y17 & y19 & y21 & y22 & y23 & y24 & y27 & y28 & y29 & y30 & y31 & m' & -> & MU & WM & MI' & HMg) FI MU0 WM0.
  cbn [TPOSTB]. do 21 eexists. split; [reflexivity|].
  split; [eapply munch_trans; [apply munch_WlB_WbB; exact MU0| exact MU]|].
  split; [eapply wmono_trans; [exact WM0| exact WM]|]. split; [exact MI'|]. split; [exact HMg| exact FI].
Qed.

Lemma tpostB_of_copy : forall g (me m' : mem) x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30,
  forall Σ, ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> (is_window_blk s <> None -> ix_hasw X = true) ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m' -> wmono bsegs me m' -> mem_inv bsegs m' ->
  FOUTB X c (f_ob g) (f_out g) m' -> FINV (ixP X) s c g ->
  TPOSTB me (FCont g) (FFCB X s c r F fc g x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 m').
Proof.
  intros g me m' x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 Σ XO HSg HA Whas HS MU WM MI OUT FI.
  cbn [TPOSTB]. do 12 eexists. split; [reflexivity|].
  split; [apply munch_WlB_WbB; exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| exact FI].
  eapply ffmb_of_parts; [eapply (FFMsB_transport X s c r sv Σ); [exact XO| exact HSg| exact HA| exact Whas| exact HS| exact MU| exact WM]| exact OUT| exact MI].
Qed.

Lemma finv_after_copyB : forall f g, FINV (ixP X) s c f -> f_in g = f_in f -> f_hold g = f_hold f -> f_bits g = f_bits f ->
  f_out f <= f_out g <= arr_len (ic_outbuf c) -> arr_len (f_ob g) = arr_len (f_ob f) -> OBT (f_ob g) (f_out g) -> FINV (ixP X) s c g.
Proof. intros. eapply Zg_inffast_win.finv_after_copy; eassumption. Qed.
End TP.

Lemma ART_of_ffWbB : forall X Σ (me m : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> munch (ffWbB X) me m -> wmono bsegs me m -> ART RT Σ m.
Proof.
  intros X Σ me m XO HS HA MU WM. apply (ART_ffWA RT AF X Σ me m XO HS HA); [| exact WM].
  eapply munch_weaken; [| exact MU]. apply ffWbB_sub_WA.
Qed.
Lemma in_acc1B : forall X Σ (m : mem) j, ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> 0 <= j < arr_len (ix_input X) ->
  acc bsegs m (il_NI (ix_L X) + j) 1.
Proof.
  intros X Σ m j XO (LV & _) HA Hj. destruct (xo_nich _ XO) as (p & k & INp & P1 & P2 & _). rewrite <- LV in INp.
  apply (acc_sub bsegs m p k); [exact (proj2 (af_acc_live RT AF Σ m p k HA INp))| lia| lia].
Qed.
Lemma out_acc1B : forall X Σ (m : mem) o, ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> 0 <= o < Z.of_nat (length (ix_rest0 X)) ->
  acc bsegs m (il_NO (ix_L X) + o) 1.
Proof.
  intros X Σ m o XO (LV & _) HA Ho. destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _). rewrite <- LV in INq.
  apply (acc_sub bsegs m q l); [exact (proj2 (af_acc_live RT AF Σ m q l HA INq))| lia| lia].
Qed.

Section Rd.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave).

Lemma ff_in_readB : forall j (me m : mem) a, ix_ok X -> ff_typed (ixP X) s c r -> FFMsB X s c r sv me -> munch (ffWlB X) me m ->
  0 <= j < arr_len (ic_input c) -> a = wa (il_NI (ix_L X) + j) ->
  ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (arr_get (ic_input c) j)] /\ 0 <= arr_get (ic_input c) j < 256.
Proof.
  intros j me m a XO HT HS MU Hj ->.
  destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & _).
  cbn [ixP Z_infl_defs.ix_input] in Pin, Bin.
  destruct HS as (FR & GA & GT & ZS & Gc & Gwin & IN & ARRS & LAY & ZSH). ix_open XO. unfold iin in IN. unfold ffWlB in MU.
  destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8).
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  assert (Hj' : 0 <= j < arr_len (ix_input X)) by (rewrite <- Pin; exact Hj).
  eapply u8ro_transport in IN; [| exact MU| cbn [disjoint_from]; rewrite av8_length; slia].
  split; [| apply Bin]. rewrite Pin.
  apply (u8ro_read bsegs m (il_NI (ix_L X)) (av8 (ix_input X) (arr_len (ix_input X))) j); [exact IN| apply av8_nth; exact Hj'| lia| reflexivity].
Qed.

Lemma icodes_nowB : forall (me m : mem), ix_ok X -> FFMsB X s c r sv me -> munch (ffWlB X) me m -> icodes bsegs m (ix_L X) s.
Proof.
  intros me m XO (FR & GA & GT & ZS & Gc & _) MU. ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8).
  unfold ffWlB in MU.
  lazymatch type of MU with munch ?W _ _ => apply (icodes_munch bsegs me m (ix_L X) s W) in Gc; [| exact MU| cbn [disjoint_from]; slia] end. exact Gc.
Qed.

Lemma frame_nowB : forall (me m : mem), ix_ok X -> FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m ->
  rw_cells bsegs m (ff_spB X) (ff_frame_cellsB X s c r sv).
Proof.
  intros me m XO (FR & _) MU WM. ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). unfold ffWlB in MU.
  eapply rw_cells_transport; [exact FR| exact MU| exact WM|].
  unfold ff_frame_cellsB, ff_spB. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ app length disjoint_from]. lia.
Qed.
End Rd.
End RTS.
