(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                        md5                                  *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* [N4a]                     c14
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_itabA_offs.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (6) *)
(* w5b-carry P4 (          ):
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_itabA_offs.v from
  cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_itabA_offs.v, source md5
  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_itab_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_offs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_sort.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ItableModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.ItableModel2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.ItableModel3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.B.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_itab_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_itabA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_itabA_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_itabA_cnt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_itabA_max.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_itabA_sort.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.   (* [N4a]
  P4: as the W5A twin; MS's fcsr is fcsr0 *)
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
Local Notation bsegs := RtImageB.rtb_psegs.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Definition ofs_junk (o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 : list byte) : list cell :=
  [CB 2 o1; CB 2 o2; CB 2 o3; CB 2 o4; CB 2 o5; CB 2 o6; CB 2 o7; CB 2 o8; CB 2 o9; CB 2 o10; CB 2 o11; CB 2 o12; CB 2 o13; CB 2 o14; CB 2 o15].

Lemma itm_count_k_le : forall lens lens_ofs k i, 0 <= k -> arr_get (itm_count_k lens lens_ofs k) i <= k.
Proof.
  intros lens lens_ofs k i Hk. revert i. rewrite <- (Z2Nat.id k) by lia. induction (Z.to_nat k) as [|n IH]; intros i.
  - rewrite itm_count_k_0 by lia. rewrite it_zero_count_spec. lia.
  - rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite itm_count_k_step by lia. cbv zeta. rewrite arr_get_set.
    destruct (_ && _); [| specialize (IH i); lia].
    pose proof (IH (arr_get lens (lens_ofs + Z.of_nat n))) as B. pose proof (itm_count_k_range lens lens_ofs (Z.of_nat n) (arr_get lens (lens_ofs + Z.of_nat n))) as R.
    rewrite wrap16_mod. pose proof (Z.mod_le (arr_get (itm_count_k lens lens_ofs (Z.of_nat n)) (arr_get lens (lens_ofs + Z.of_nat n)) + 1) 65536 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma swrap16_small : forall v, 0 <= v < 32768 -> bv_swrap 16 v = v.
Proof. intros v Hv. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div]. rewrite Z.mod_small by lia. lia. Qed.
Lemma sx16_small : forall v, 0 <= v < 32768 -> sx16 (wz v) = wz v.
Proof. intros v Hv. unfold sx16. rewrite unsigned_lit by lia. rewrite swrap16_small by lia. reflexivity. Qed.

Definition offs_post (X : itxA) (loc : list cell) (cnt wk tb : arr) (root max min : Z) (x1 x6 x7 x28 x29 x30 x31 : word) : machine_state -> Prop :=
  fun ms' => exists x5 x10 x11 x17 m',
    ms' = MS (mx_regs X x1 x5 x6 x7 x10 x11 (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) (wz (tx_Fr X + 96)) x17 x28 x29 x30 x31) (tx_F X) (wz PC_IT_SORT0) (tx_fc X) None m' (seg_rom bsegs)
    /\ ITSM X loc cnt (itm_offs cnt) wk tb m'.

Section OFFS.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Lemma itab_offs : forall X loc cnt wk tb (m : mem) o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 (root max min : Z)
    (x1 x5 x6 x7 x10 x11 x16 x17 x28 x29 x30 x31 : word),
  ITCM X loc (ofs_junk o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15) cnt wk tb m -> Z.of_nat (cells_size loc) = 112 ->   (* [B14]             14 cells at 1.4 (it_loc gains c16) *)
  itx_okA X -> ty16 cnt -> (forall i, arr_get cnt i < 32768) -> arr_len cnt = 16 -> arr_len wk = 288 -> arr_len tb = 1444 ->
  evt bsegs (offs_post X loc cnt wk tb root max min x1 x6 x7 x28 x29 x30 x31)
    (MS (mx_regs X x1 x5 x6 x7 x10 x11 (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) x16 x17 x28 x29 x30 x31) (tx_F X) (wz PC_IT_OFFS) (tx_fc X) None m (seg_rom bsegs)).
Proof.
  intros until x31; intros CM SZ XO TYC C15 LC LW LT.
  pose proof XO as XO'. destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. unfold mx_regs.
  destruct CM as [LOC OFSC CNT Gw Gc Gl ZC ZO MI MU WM]. unfold tx_W1 in MU. unfold ofs_junk in OFSC.
  pose proof (av16_zlength cnt 16 ltac:(lia)) as L16c. pose proof (av16_zlength wk 288 ltac:(lia)) as L16w.
  pose proof (av32_zlength tb 1444 ltac:(lia)) as L32. pose proof (av16_zlength (tx_lens X) 320 ltac:(lia)) as L16l.
  pose proof (cnt_cells_of_arr _ _ _ CNT) as CC. unfold cnt_cells in CC.
  pose proof (TYC 1) as R1. pose proof (TYC 2) as R2. pose proof (TYC 3) as R3. pose proof (TYC 4) as R4. pose proof (TYC 5) as R5.
  pose proof (TYC 6) as R6. pose proof (TYC 7) as R7. pose proof (TYC 8) as R8. pose proof (TYC 9) as R9. pose proof (TYC 10) as R10.
  pose proof (TYC 11) as R11. pose proof (TYC 12) as R12. pose proof (TYC 13) as R13. pose proof (TYC 14) as R14.
  pose proof (C15 1) as S1. pose proof (C15 2) as S2. pose proof (C15 3) as S3. pose proof (C15 4) as S4. pose proof (C15 5) as S5.
  pose proof (C15 6) as S6. pose proof (C15 7) as S7. pose proof (C15 8) as S8. pose proof (C15 9) as S9. pose proof (C15 10) as S10.
  pose proof (C15 11) as S11. pose proof (C15 12) as S12. pose proof (C15 13) as S13. pose proof (C15 14) as S14.
  unfold PC_IT_OFFS. zs. zs. ustep PC_IT_TRAP. zs. zs. rewrite sx16_small by lia. zs.
  do 13 (zs; rewrite sx16_small by lia; zs; zs).

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (OFS : u8arr bsegs mf (tx_Fr X + 98) (u16s (av16s (itm_offs cnt) 1 15))) end.
  { lazymatch goal with |- u8arr _ ?mf _ _ => apply (ofs_arr_of_cells mf) end.
    eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.Zh_kit.rw_cells_recast; [exact OFSC|
      cbn; tauto|].
    unfold ofs_cells. rewrite !itm_offs_psum by lia. cbn [cells_bytes cbytes app].
    repeat (apply (f_equal2 (@app byte)); [rewrite <- le2_wz_wrap16; f_equal; f_equal; norm_psum; lia|]). reflexivity. }
  clear OFSC. apply evt_done. unfold offs_post, PC_IT_SORT0, mx_regs. do 5 eexists. split; [reflexivity|]. split; assumption.
Qed.
End OFFS.
