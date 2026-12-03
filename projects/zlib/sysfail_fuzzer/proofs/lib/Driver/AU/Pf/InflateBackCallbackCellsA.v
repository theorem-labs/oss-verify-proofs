(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image Mem Cells Tac Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslRun.
Import -(notations) DslBytes DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_isyncKitA InflateBackStmtA.
Import ListNotations.
Local Open Scope Z_scope.
Module S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation zeros n := (repeat (Z_to_bv 8 0) n).
Definition out0 := {| ZArmsGen.ibo_total:=0; ZArmsGen.ibo_calls:=0; ZArmsGen.ibo_stopped:=0; ZArmsGen.ibo_h:=fnv_basis |}.
Definition middle (j1:list BvBase.byte) := firstn 44 (skipn 4 (skipn 8 j1)).
Definition trailing j1 ptr j2 := [CB 44 (middle j1);C8 (wz ptr);C8 (wz AddrAUS.f_fa_zalloc_hook);
 C8 (wz AddrAUS.f_fa_zfree_hook);C8 (wz 0);CB 24 j2].
Section Operands.
Context {rc:runConstT}.
Lemma word4 m a pre post bytes : rw_cells psegsAUS m a (pre++CB 4 bytes::post) ->
 rw_cells psegsAUS m a (pre++C4 (le_bytes_to_word bytes)::post).
Proof.
 intros [[wf data] wr]. apply cells_wf_app in wf as [wp [width wt]].
 split;[split|].
 - apply cells_wf_app;split;[exact wp|exact (conj I wt)].
 - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in data |- *.
   rewrite F_fmt_fp_lib.le4_of_bytes by exact width;exact data.
 - rewrite !cells_size_app in *. cbn [cells_size csize] in wr |- *;exact wr.
Qed.

Lemma stream_before m st j1 ptr j2 :
 rw_cells psegsAUS m st (S.zstrm_back_cellsA j1 ptr j2) ->
 rw_cells psegsAUS m st [C8 (le_bytes_to_word (firstn 8 j1));C4 (le_bytes_to_word (firstn 4 (skipn 8 j1)));CB 100 (cells_bytes (trailing j1 ptr j2))].
Proof.
 intros start. unfold S.zstrm_back_cellsA in start.
 pose proof (rw_cells_split_CB psegsAUS m st [] 56 j1 _ [8%nat;4%nat;44%nat] start eq_refl) as fields.
 cbn [app mk_CB_cells] in fields.
 apply (A_isyncKitA.cb8_c8_inI m st [] _ _) in fields;cbn [app] in fields.
 apply (word4 m st [_] _ _) in fields;cbn [app] in fields.
 eapply (rw_cells_merge psegsAUS m st [_;_] (trailing j1 ptr j2) []);rewrite app_nil_r;exact fields.
Qed.

Lemma callback_before m cp first last :
 rw_cells psegsAUS m cp [CB 8 first;CB 32 (zeros 32);CB 8 last] ->
 rw_cells psegsAUS m cp [C8 (le_bytes_to_word first);C4 (wz 0);C4 (wz 0);CB 24 (zeros 24);C8 (le_bytes_to_word last)].
Proof.
 intro start. pose proof (rw_cells_split_CB psegsAUS m cp [_] 32 (zeros 32) [_] [4%nat;4%nat;24%nat] start eq_refl) as fields.
 cbn [app mk_CB_cells] in fields.
 apply (A_isyncKitA.cb8_c8_inI m cp [] _ _) in fields;cbn [app] in fields.
 apply (word4 m cp [_] _ _) in fields;cbn [app] in fields.
 apply (word4 m cp [_;_] _ _) in fields;cbn [app] in fields.
 apply (A_isyncKitA.cb8_c8_inI m cp [_;_;_;_] [] _) in fields;cbn [app] in fields.
 exact fields.
Qed.

Lemma stream_after m st input (pre:bool) (bytes:list Z) j1 ptr j2 :
 length j1=56%nat -> length j2=24%nat ->
 rw_cells psegsAUS m st [C8 (wz (if Z.b2z pre=?0 then 0 else input));
   C4 (if Z.b2z pre=?0 then wz 0 else wz (zlength bytes));CB 100 (cells_bytes (trailing j1 ptr j2))] ->
 rw_cells psegsAUS m st (S.zstrm_back_in_cellsA (if pre then input else 0) (zlength (if pre then bytes else [])) (middle j1) ptr j2).
Proof.
 intros jlen jend fields. eapply (Stdio_pure.rw_cells_recast _ _ _ _ _ fields).
 - cbn [S.zstrm_back_in_cellsA cells_wf cell_wf]. repeat split;try exact I;[unfold middle;rewrite length_firstn,!length_skipn;lia|exact jend].
 - destruct pre;unfold S.zstrm_back_in_cellsA,trailing;cbn [cells_bytes cbytes];rewrite ?app_nil_r;reflexivity.
 - reflexivity.
Qed.
Lemma callback_after m cp input (pre:bool) (bytes:list Z) :
 rw_cells psegsAUS m cp [C8 (wz input);C4 (wz (zlength bytes));C4 (if Z.b2z pre=?0 then wz 0 else wz 1);
   CB 24 (zeros 24);C8 (wz 1469598103934665603)] ->
 rw_cells psegsAUS m cp (S.ibctx_cellsA input (pre,bytes) out0 (wz 0)).
Proof.
 intro fields. eapply Stdio_pure.rw_cells_recast;[exact fields| | |].
 - cbn [S.ibctx_cellsA cells_wf cell_wf];repeat split;exact I.
 - destruct pre;reflexivity.
 - reflexivity.
Qed.
End Operands.
