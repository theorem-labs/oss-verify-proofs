(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I7Z/SBase.v, SHA-256
   5d1e5145a36f77eec8693145e8a08f077100f7e1be493bb14432cb53e5699079 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I7Z/S_ClDefs.v, SHA-256
   095891db32c6644445df7fa3d51fb899d51ce3adba82468369a0f4864db9a8ca; 2 files joined in one, each a module with its old
   name; stated over the image's own segments in place of one run's; names of files that are joined now; loads
   ITableAddrs.v for the tables' addresses; lemmas name the section variables that they use. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I7Z/SBaseAndS_ClDefs_2.v,
   SHA-256 f3a387ea56fe1c48aaf9d2d4430a00bf0d723b86ea63e968e3b4975ac08a5f3a; one module of it, as a file of its own;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I7Z/SBase.v, SHA-256
   1d7d2e888ef2f4a3378ddd5da87d1e4542be63c74a96eaf94655313a45e84ac7; with the module paths of this target. *)

Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IConj.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IConj.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Require Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.ZIface.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.InflateState.
Require
OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.InflateInvTabAndInflateInv.
Import InflateInvTabAndInflateInv.InflateInv.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasicsAndTraceLemmas_SeqExec. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasicsAndTraceLemmas_SeqExec. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.StoreOkAnd2More.
Import StoreOkAnd2More.StoreOk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TraceLemmas_Files. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
Require Export OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7Z.Base.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ZArrAnd2More.
Export ZArrAnd2More.ZArr.
Export ZArrAnd2More.ZArr4.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IGlueAnd2More.
Export IGlueAnd2More.ZRd.
Require Export OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IDefs
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ITableAddrs.
Require Export OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IMem.
Require Export OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ITac.
Require Export OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ISpecs.
Export IGlueAnd2More.IGlue.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Existing Instance fx0.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition i_frame  (cx : ictx) (M : mem) : Prop :=
  let u := c_u cx in let p := c_p cx in let K := c_K cx in
  mem_u64 R_segs M (u + -8) (K kRA) /\ mem_u64 R_segs M (u + -16) (K kS0) /\ mem_u64 R_segs M (u + -24) (K kS1) /\
  mem_u64 R_segs M (u + -32) (K kS2) /\ mem_u64 R_segs M (u + -40) (K kS3) /\ mem_u64 R_segs M (u + -48) (K kS4) /\
  mem_u64 R_segs M (u + -56) (K kS5) /\ mem_u64 R_segs M (u + -64) (K kS6) /\ mem_u64 R_segs M (u + -72) (K kS7) /\
  mem_u64 R_segs M (u + -80) (K kS8) /\ mem_u64 R_segs M (u + -88) (K kS9) /\ mem_u64 R_segs M (u + -96) (K kS10) /\
  mem_u64 R_segs M (u + -104) (K kS11) /\
  mem_u64 R_segs M (u + -120) 0 /\
  mem_u64 R_segs M (u + -128) (u) /\
  mem_u64 R_segs M (u + -136) (-16180) /\
  mem_u64 R_segs M (u + -152) 16209 /\
  mem_u64 R_segs M (u + -168) (c_n cx - c_cin0 cx) /\
  mem_u64 R_segs M (u + -176) (p + 7160) /\
  mem_u64 R_segs M (u + -184) (-5) /\
  mem_u64 R_segs M (u + -192) (p + 160) /\
  mem_u64 R_segs M (u + -200) (p + 808) /\
  mem_u64 R_segs M (u + -208) (p + 1384) /\
  mem_u64 R_segs M (u + -216) (p + 136) /\
  mem_u64 R_segs M (u + -224) (p + 140).
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition s_ret  (cx : ictx) (st : ist) (M : mem) : Prop := mem_u64 R_segs M (c_u cx + -160) (t_ret st).
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition s_out  (cx : ictx) (st : ist) (M : mem) : Prop := mem_u64 R_segs M (c_u cx + -144) (t_out st).
End FXG.

Definition i_frame_ok (cx : ictx) (a k : Z) : Prop :=
  a + k <= c_u cx + -224 \/ c_u cx <= a \/
  (c_u cx + -160 <= a /\ a + k <= c_u cx + -152) \/ (c_u cx + -144 <= a /\ a + k <= c_u cx + -136) \/
  (c_u cx + -112 <= a /\ a + k <= c_u cx + -104).

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma i_frame_frame  : forall cx M a bs,
  i_frame cx M -> 0 <= c_u cx + -1024 -> c_u cx + 208 <= two64 -> 0 <= a -> 0 < Z.of_nat (length bs) -> a + Z.of_nat (length bs) <= two64 ->
  i_frame_ok cx a (Z.of_nat (length bs)) ->
  i_frame cx (wbytes M (w64 a) bs).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros cx M a bs H Hu1 Hu2 Ha Hl Ha2 D. unfold i_frame, i_frame_ok in *.
  dand H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20 & A21 & A22 & A23 & A24 & A25).
  repeat split; (apply mem_u64_frame; [assumption | unfold zdisj; lia_std]).
Qed.
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma i_frame_magreeL  : forall cx M0 M rs,
  magreeL M0 M rs -> i_frame cx M0 -> 0 <= c_u cx + -1024 -> c_u cx + 208 <= two64 ->
  disj_all (c_u cx + -224) 64 rs -> disj_all (c_u cx + -152) 8 rs -> disj_all (c_u cx + -136) 24 rs -> disj_all (c_u cx + -104) 104 rs ->
  i_frame cx M.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros cx M0 M rs HA H Hu1 Hu2 D1 D2 D3 D4. unfold i_frame in *.
  dand H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20 & A21 & A22 & A23 & A24 & A25).
  repeat split;
    (eapply mem_u64_magreeL;
     [ exact HA | eassumption | lia_std | lia_std
     | first [ solve [eapply (disj_all_sub rs); [exact D1 | lia_std | lia_std]]
             | solve [eapply (disj_all_sub rs); [exact D2 | lia_std | lia_std]]
             | solve [eapply (disj_all_sub rs); [exact D3 | lia_std | lia_std]]
             | solve [eapply (disj_all_sub rs); [exact D4 | lia_std | lia_std]] ] ]).
Qed.
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition i_hooks  (cx : ictx) (M : mem) : Prop :=
  mem_u64 R_segs M (c_u cx + 64) A_ZCALLOC /\ mem_u64 R_segs M (c_u cx + 72) A_ZCFREE.
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma i_hooks_frame  : forall cx M a bs,
  i_hooks cx M -> 0 <= c_u cx -> c_u cx + 208 <= two64 -> 0 <= a -> 0 < Z.of_nat (length bs) -> a + Z.of_nat (length bs) <= two64 ->
  (a + Z.of_nat (length bs) <= c_u cx + 56 \/ c_u cx + 88 <= a) ->
  i_hooks cx (wbytes M (w64 a) bs).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros cx M a bs [A B] Hu1 Hu2 Ha Hl Ha2 D. split; (apply mem_u64_frame; [assumption | unfold zdisj; lia_std]).
Qed.
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma i_hooks_magreeL  : forall cx M0 M rs,
  magreeL M0 M rs -> i_hooks cx M0 -> 0 <= c_u cx -> c_u cx + 208 <= two64 -> disj_all (c_u cx + 56) 32 rs -> i_hooks cx M.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros cx M0 M rs HA [A B] Hu1 Hu2 D.
  split; (eapply mem_u64_magreeL; [exact HA | eassumption | lia_std | lia_std | eapply (disj_all_sub rs); [exact D | lia_std | lia_std]]).
Qed.
End FXG.

Definition wb_bounds (u p a len : Z) : Prop :=
  0 <= u + -1024 /\ u + 208 <= two64 /\ 0 <= p /\ p + STATE_SIZE <= two64 /\ 0 <= a /\ 0 < len /\ a + len <= two64.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma i_frame_frame1  : forall cx M a bs,
  i_frame cx M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) -> i_frame_ok cx a (Z.of_nat (length bs)) ->
  i_frame cx (wbytes M (w64 a) bs).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros cx M a bs H (B1 & B2 & B3 & B4 & B5 & B6 & B7) D. apply i_frame_frame; assumption. Qed.
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma i_hooks_frame1  : forall cx M a bs,
  i_hooks cx M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_u cx + 56 \/ c_u cx + 88 <= a) -> i_hooks cx (wbytes M (w64 a) bs).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros cx M a bs H (B1 & B2 & B3 & B4 & B5 & B6 & B7) D. apply i_hooks_frame; try assumption. lia_std. Qed.
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma i_cst_frame1  : forall cx M a bs,
  i_cst R_segs cx M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_u cx + 56 \/ c_u cx + 88 <= a) ->
  (a + Z.of_nat (length bs) <= c_p cx \/ (c_p cx + 8 <= a /\ a + Z.of_nat (length bs) <= c_p cx + 16) \/
   (c_p cx + 24 <= a /\ a + Z.of_nat (length bs) <= c_p cx + 56) \/ (c_p cx + 76 <= a /\ a + Z.of_nat (length bs) <= c_p cx + 88) \/
   (c_p cx + 96 <= a /\ a + Z.of_nat (length bs) <= c_p cx + 7160) \/ c_p cx + 7164 <= a) ->
  i_cst R_segs cx (wbytes M (w64 a) bs).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros cx M a bs H (B1 & B2 & B3 & B4 & B5 & B6 & B7) D1 D2. apply i_cst_frame; try assumption; [lia_std | split;
    assumption]. Qed.
End FXG.
Definition st_hole (p a k : Z) : Prop :=
  (p + 16 <= a /\ a + k <= p + 28) \/ (p + 32 <= a /\ a + k <= p + 76) \/ (p + 88 <= a /\ a + k <= p + 108) \/ p + 168 <= a.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma st_rest_frameH  : forall cx st M a bs,
  st_rest R_segs cx st M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_p cx + 12 \/ st_hole (c_p cx) a (Z.of_nat (length bs))) ->
  st_rest R_segs cx st (wbytes M (w64 a) bs).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros cx st M a bs H (B1 & B2 & B3 & B4 & B5 & B6 & B7) D. unfold st_rest, st_hole, STATE_SIZE in *.
  dand H as (A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17).
  repeat split; ((apply mem_u64_frame || apply mem_u32_frame); [assumption | unfold zdisj; lia_std]).
Qed.
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma st_at_frameH  : forall cx st M a bs,
  st_at R_segs cx st M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_p cx + 8 \/ st_hole (c_p cx) a (Z.of_nat (length bs))) ->
  st_at R_segs cx st (wbytes M (w64 a) bs).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros cx st M a bs [Hm H] HB D. split.
  - dand HB as (B1 & B2 & B3 & B4 & B5 & B6 & B7). unfold st_hole, STATE_SIZE in *.
    apply mem_u32_frame; [exact Hm | unfold zdisj; lia_std].
  - apply st_rest_frameH; [exact H | exact HB | unfold st_hole in *; lia_std].
Qed.
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma strm_at_frameH  : forall cx st M a bs,
  strm_at R_segs cx st M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_u cx \/ (c_u cx + 12 <= a /\ a + Z.of_nat (length bs) <= c_u cx + 24) \/ c_u cx + 36 <= a) ->
  (a + Z.of_nat (length bs) <= c_p cx + 96 \/ c_p cx + 108 <= a) -> strm_at R_segs cx st (wbytes M (w64 a) bs).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros cx st M a bs H (B1 & B2 & B3 & B4 & B5 & B6 & B7) D1 D2. unfold strm_at, STATE_SIZE in *.
  dand H as (A1 & A2 & A3 & A4 & A5 & A6).
  repeat split; ((apply mem_u64_frame || apply mem_u32_frame); [assumption | unfold zdisj; lia_std]).
Qed.
End FXG.
Lemma rom_ok_frame1 : forall M a bs,
  rom_ok M -> (0 <= a /\ a + Z.of_nat (length bs) <= two64) -> zdisj a (Z.of_nat (length bs)) ROM_LO (ROM_HI - ROM_LO) ->
  rom_ok (wbytes M (w64 a) bs).
Proof. intros M a bs H [B1 B2] D. apply rom_ok_frame; assumption. Qed.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition s_std  (cx : ictx) (fin : Z -> Z) (M : mem) : Prop :=
  rom_ok M /\
  mem_wr R_segs M (c_u cx + -1024) 1232 /\
  mem_wr R_segs M (c_p cx) STATE_SIZE /\
  mem_wr R_segs M (c_ob cx) (c_osz cx) /\
  mem_wr R_segs M (c_w cx) (wsz cx) /\
  i_frame cx M /\ i_cst R_segs cx M /\ i_hooks cx M /\
  mem_arr 1 R_segs M (c_q cx) (c_n cx) fin.
End FXG.

Ltac close_std := unfold s_std; icx_cbn; split_conj; assumption.

Ltac zwb_x a :=
  first [ lazymatch goal with |- ?G => match goal with W : G |- _ => exact W end end
        | unfold wb_bounds; icx_cbn; cbv [STATE_SIZE]; zlen_norm; zlia ].
Ltac zwb_pre M a bs :=
  try (let W := fresh "ZWBs" in
       lazymatch goal with
       | H : i_frame ?cx M |- _ => assert (W : wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs))) by (unfold wb_bounds; icx_cbn; cbv [STATE_SIZE]; zlen_norm; zlia)
       | H : i_cst _ ?cx M |- _ => assert (W : wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs))) by (unfold wb_bounds; icx_cbn; cbv [STATE_SIZE]; zlen_norm; zlia)
       | H : st_rest _ ?cx _ M |- _ => assert (W : wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs))) by (unfold wb_bounds; icx_cbn; cbv [STATE_SIZE]; zlen_norm; zlia)
       | H : st_at _ ?cx _ M |- _ => assert (W : wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs))) by (unfold wb_bounds; icx_cbn; cbv [STATE_SIZE]; zlen_norm; zlia)
       end).
Ltac zwb_post a := repeat match goal with W : wb_bounds _ _ a (Z.of_nat (length _)) |- _ => clear W end.
Ltac zmem_transport_loop_SBase M a bs :=
  repeat match goal with
  | H : i_frame ?cx M |- _ =>
      first [ apply (i_frame_frame1 cx M a bs) in H;
              [| zwb_x a | unfold i_frame_ok; icx_cbn; zlen_norm; zlia ]
            | idtac "WARNING: i_frame dropped at store" a; clear H ]
  | H : i_cst ?segs ?cx M |- _ =>
      first [ apply (i_cst_frame1 cx M a bs) in H;
              [| zwb_x a | icx_cbn; zlen_norm; zlia | icx_cbn; zlen_norm; zlia ]
            | idtac "WARNING: i_cst dropped at store" a; clear H ]
  | H : i_hooks ?cx M |- _ =>
      first [ apply (i_hooks_frame1 cx M a bs) in H;
              [| zwb_x a | icx_cbn; zlen_norm; zlia ]
            | idtac "WARNING: i_hooks dropped at store" a; clear H ]
  | H : st_at ?segs ?cx ?st M |- _ =>
      first [ apply (st_at_frameH cx st M a bs) in H;
              [| zwb_x a | unfold st_hole; icx_cbn; zlen_norm; zlia ]
            | idtac "NOTE: st_at dropped at store (open it before writing state fields)" a; clear H ]
  | H : st_rest ?segs ?cx ?st M |- _ =>
      first [ apply (st_rest_frameH cx st M a bs) in H;
              [| zwb_x a | unfold st_hole; icx_cbn; zlen_norm; zlia ]
            | idtac "NOTE: st_rest dropped at store (open it before writing state fields other than mode)" a; clear H ]
  | H : strm_at ?segs ?cx ?st M |- _ =>
      first [ apply (strm_at_frameH cx st M a bs) in H;
              [| zwb_x a | icx_cbn; zlen_norm; zlia | icx_cbn; zlen_norm; zlia ]
            | idtac "NOTE: strm_at dropped at store" a; clear H ]
  | H : s_ret ?cx ?st M |- _ =>
      first [ unfold s_ret in H; apply (mem_u64_frame _ M a bs) in H; [|icx_cbn; zdisj_tac]; change (s_ret cx st (wbytes M (w64 a) bs)) in H
            | idtac "NOTE: s_ret dropped at store" a; clear H ]
  | H : s_out ?cx ?st M |- _ =>
      first [ unfold s_out in H; apply (mem_u64_frame _ M a bs) in H; [|icx_cbn; zdisj_tac]; change (s_out cx st (wbytes M (w64 a) bs)) in H
            | idtac "NOTE: s_out dropped at store" a; clear H ]
  | H : mem_arr ?k ?segs M ?base ?n ?f |- _ =>
      first [ apply (mem_arr_frame segs k M base n f a bs) in H; [|unfold zdisj; zlen_norm; zlia]
            | idtac "WARNING: mem_arr fact dropped at store" a base; clear H ]
  | H : mem_u64 ?segs M ?a' ?e |- _ =>
      zrng_ensure a' 8;
      first [ apply (mem_u64_frame segs M a bs a' e) in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_u32 ?segs M ?a' ?e |- _ =>
      zrng_ensure a' 4;
      first [ apply (mem_u32_frame segs M a bs a' e) in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_u16 ?segs M ?a' ?e |- _ =>
      zrng_ensure a' 2;
      first [ apply (mem_u16_frame segs M a bs a' e) in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_u8 ?segs M ?a' ?e |- _ =>
      zrng_ensure a' 1;
      first [ apply (mem_u8_frame segs M a bs a' e) in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_is ?segs M ?a' ?bs' |- _ =>
      zrng_ensure a' (Z.of_nat (length bs'));
      first [ apply (mem_is_frame segs M a bs a' bs') in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_zero ?segs M ?a' ?len |- _ =>
      first [ apply (mem_zero_frame segs M a bs a' len) in H; [|zdisj_tac]
            | let H1 := fresh "Zl" in let H2 := fresh "Zh" in
              destruct (mem_zero_split_store segs M a bs a' len H ltac:(zlia) ltac:(zlen_norm; zlia) ltac:(zlia) ltac:(zlia) ltac:(zlen_norm; zlia)) as [H1 H2];
              clear H;
              rewrite ?length_app, ?repeat_length, ?length_map, ?length_Z_to_le_bytes', ?Nat2Z.inj_add in H2;
              cbn [length] in H1, H2; znat_lits_in H1; znat_lits_in H2; zfold_in H1; zfold_in H2;
              znorm_zero_len H1; znorm_zero_len H2;
              try (lazymatch type of H1 with mem_zero _ _ _ ?z => lazymatch z with 0 => clear H1 end end);
              try (lazymatch type of H2 with mem_zero _ _ _ ?z => lazymatch z with 0 => clear H2 end end)
            | clear H ]
  | H : mem_wr ?segs M ?a' ?len |- _ =>
      apply (mem_wr_frame segs M a bs a' len) in H
  | H : rom_ok M |- _ =>
      first [ apply (rom_ok_frame1 M a bs) in H; [| zlen_norm; zlia | unfold ROM_LO, ROM_HI; zdisj_tac]
            | idtac "WARNING: rom_ok dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stable ?Fr ?lo ?hi |- _ =>
      first [ apply (HS M a bs) in H; [|zlia|zlen_norm; zlia]
            | idtac "WARNING: framed fact dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stable2 ?Fr _ _ _ _ |- _ =>
      first [ apply (HS M a bs) in H; [|zlen_norm; zlia]
            | idtac "WARNING: framed2 fact dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stableL ?Fr _ |- _ =>
      first [ apply (HS M a bs) in H; [|zlen_norm; in_some_tac]
            | idtac "WARNING: framedL fact dropped at store" a; clear H ]
  | H : rdn ?segs M _ _ = Some _ |- _ => clear H
  end.
Ltac zmem_transport M a bs ::=
  zwb_pre M a bs; zxfer_pre a bs;
  zmem_transport_loop_SBase M a bs;
  zxfer_post a; zwb_post a.

Ltac zreattachL_extra HA Mo Mn ::=
  try match goal with
  | H : rom_ok Mo |- _ =>
      first [ let H' := fresh in
              pose proof (rom_ok_magreeL Mo Mn _ H HA ltac:(unfold ROM_LO, ROM_HI; disj_all_tac)) as H';
              clear H; rename H' into H
            | idtac "zreattachL: dropped rom_ok"; clear H ]
  end;
  try match goal with
  | H : i_frame ?cx Mo |- _ =>
      first [ apply (i_frame_magreeL cx Mo Mn _ HA) in H; [| icx_cbn; zlia | icx_cbn; zlia | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac ]
            | idtac "zreattachL: dropped i_frame"; clear H ]
  end;
  try match goal with
  | H : i_cst ?segs ?cx Mo |- _ =>
      first [ apply (i_cst_magreeL segs cx Mo Mn _ HA) in H;
              [| icx_cbn; zlia | icx_cbn; zlia | icx_cbn; zlia | icx_cbn; cbv [STATE_SIZE]; zlia
               | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac ]
            | idtac "zreattachL: dropped i_cst"; clear H ]
  end;
  try match goal with
  | H : i_hooks ?cx Mo |- _ =>
      first [ apply (i_hooks_magreeL cx Mo Mn _ HA) in H; [| icx_cbn; zlia | icx_cbn; zlia | icx_cbn; disj_all_tac ]
            | idtac "zreattachL: dropped i_hooks"; clear H ]
  end;
  try match goal with
  | H : st_at ?segs ?cx ?st Mo |- _ =>
      first [ apply (st_at_magreeL segs cx st Mo Mn _ HA) in H; [| icx_cbn; zlia | icx_cbn; cbv [STATE_SIZE]; zlia | icx_cbn; disj_all_tac ]
            | idtac "zreattachL: dropped st_at"; clear H ]
  end;
  try match goal with
  | H : st_rest ?segs ?cx ?st Mo |- _ =>
      first [ apply (st_rest_magreeL segs cx st Mo Mn _ HA) in H; [| icx_cbn; zlia | icx_cbn; cbv [STATE_SIZE]; zlia | icx_cbn; disj_all_tac ]
            | idtac "zreattachL: dropped st_rest"; clear H ]
  end;
  try match goal with
  | H : strm_at ?segs ?cx ?st Mo |- _ =>
      first [ apply (strm_at_magreeL segs cx st Mo Mn _ HA) in H;
              [| icx_cbn; zlia | icx_cbn; zlia | icx_cbn; zlia | icx_cbn; cbv [STATE_SIZE]; zlia | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac ]
            | idtac "zreattachL: dropped strm_at"; clear H ]
  end;
  try match goal with
  | H : s_ret ?cx ?st Mo |- _ =>
      first [ unfold s_ret in H; apply (mem_u64_magreeL1 _ Mo Mn _ _ _ HA) in H; [|solve [icx_cbn; zsideL]]; change (s_ret cx st Mn) in H
            | idtac "zreattachL: dropped s_ret"; clear H ]
  end;
  try match goal with
  | H : s_out ?cx ?st Mo |- _ =>
      first [ unfold s_out in H; apply (mem_u64_magreeL1 _ Mo Mn _ _ _ HA) in H; [|solve [icx_cbn; zsideL]]; change (s_out cx st Mn) in H
            | idtac "zreattachL: dropped s_out"; clear H ]
  end;
  repeat match goal with
  | H : mem_arr ?k ?segs Mo ?base ?n ?f |- _ =>
      first [ apply (mem_arr_magreeL segs k Mo Mn _ base n f HA) in H; [| disj_all_tac ]
            | idtac "zreattachL: dropped mem_arr at" base; clear H ]
  end.

Ltac disj_all_tac ::= solve [ cbv [N_LENS N_CODES N_WORK STATE_SIZE WIN_SIZE ZS_SIZE FRA]; zconj_norm; repeat split; first [ exact I | zlia ] ].

Section K.
Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Variables (cx : ictx) (fin : Z -> Z) (MD : Model) (T : TSet) (M0 : mem).

Definition bad_of (st : ist) : ist :=
  IST BAD (t_last st) (t_flags st) (t_cin st) (t_cout st) (t_hold st) (t_bits st) (t_out st) (t_ret st)
      (t_length st) (t_offset st) (t_extra st) (t_lc st) (t_dc st) (t_lb st) (t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) (t_whave st) (t_wnext st).

End K.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition memcpy_spec_s  : Prop := memcpy_spec_at R_segs A_MEMCPY.
End FXG.
