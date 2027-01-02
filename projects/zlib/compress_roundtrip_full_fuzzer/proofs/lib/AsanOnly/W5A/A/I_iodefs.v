(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/I_iodefs.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta 53ea07c5acea809f03aa2edb6c32d1be *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.FX_Stdio_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition IO_FPA : list (Z * Z) := [((symaddr Symbols.Asan.s___stderr_FILE), 0xc2ce0); ((symaddr Symbols.Asan.s___stdout_FILE), 0xc2dd0); ((symaddr (Symbols.Asan.Sec.s_bss + 0x536dd8)%Z), 0x5fb4e8)].
Definition OUT_repA (so : stdout_st) (m : mem) : Prop := stdout_file m so.
Definition ERR_repA (m : mem) : Prop := stderr_wfile0 m.

Lemma in_IO_FPA : forall lo hi x, In (lo, hi) IO_FPA -> lo <= x < hi -> in_ranges IO_FPA x.
Proof. intros lo hi x H1 H2. exists lo, hi. split; assumption. Qed.

Lemma OUT_locA : forall so, fp_local IO_FPA (OUT_repA so).
Proof.
  intros so m m' (flags & mode & tail & bb & FC & FL & BUF & BP & BL & INA) AG.
  exists flags, mode, tail, bb. split; [| split; [exact FL| split; [| split; [exact BP| split; [exact BL| exact INA]]]]].
  - apply (rw_cells_agree_nw asegs m m' _ _ FC). intros a Ha. apply AG.
    apply (in_IO_FPA (symaddr Symbols.Asan.s___stdout_FILE) 0xc2dd0); [cbn; tauto|]. unfold file_cells in Ha. cbn [cells_size csize] in Ha. lia.
  - apply (rw_cells_agree_nw asegs m m' _ _ BUF). intros a Ha. apply AG.
    apply (in_IO_FPA (symaddr (Symbols.Asan.Sec.s_bss + 0x536dd8)%Z) 0x5fb4e8); [cbn; tauto|]. cbn [cells_size csize] in Ha. lia.
Qed.

Lemma ERR_locA : fp_local IO_FPA ERR_repA.
Proof.
  intros m m' (flags & mode & e & wend & tail & FC & REST) AG.
  exists flags, mode, e, wend, tail. split; [| exact REST].
  apply (rw_cells_agree_nw asegs m m' _ _ FC). intros a Ha. apply AG.
  apply (in_IO_FPA (symaddr Symbols.Asan.s___stderr_FILE) 0xc2ce0); [cbn; tauto|]. unfold file_cells in Ha. cbn [cells_size csize] in Ha. lia.
Qed.

Lemma IO_imgA : forall x, in_ranges IO_FPA x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Proof.
  intros x (lo & hi & Hin & Hx). cbn in Hin.
  split; [| split].
  - apply client_static_intro. destruct Hin as [E|[E|[E|[]]]]; injection E as <- <-; lia.
  - unfold drv_cell, ERRNO_A, TP_A, SSP_GUARD, TR_INIT, g_read_stage. destruct Hin as [E|[E|[E|[]]]]; injection E as <- <-; lia.
  - unfold LIB_FP. cbn. destruct Hin as [E|[E|[E|[]]]]; injection E as <- <-; (repeat (split; [lia|])); try exact I.
Qed.

Lemma stdout_file_agree : forall so m m',
  agree_on (fun x => ((symaddr Symbols.Asan.s___stdout_FILE) <= x < 0xc2dd0) \/ (0x5faca8 <= x < 0x5fb4e8)) m m' -> wmono asegs m m' ->
  OUT_repA so m -> OUT_repA so m'.
Proof.
  intros so m m' AG WM (flags & mode & tail & bb & FC & FL & BUF & BP & BL & INA).
  exists flags, mode, tail, bb. split; [| split; [exact FL| split; [| split; [exact BP| split; [exact BL| exact INA]]]]].
  - apply (rw_cells_agree asegs m m' _ _ FC); [| exact WM]. intros a Ha. apply AG.
    left. unfold file_cells in Ha. cbn [cells_size csize] in Ha. lia.
  - apply (rw_cells_agree asegs m m' _ _ BUF); [| exact WM]. intros a Ha. apply AG.
    right. cbn [cells_size csize] in Ha. lia.
Qed.

Lemma stderr_wfile0_agree : forall m m',
  agree_on (fun x => (symaddr Symbols.Asan.s___stderr_FILE) <= x < 0xc2ce0) m m' -> wmono asegs m m' -> ERR_repA m -> ERR_repA m'.
Proof.
  intros m m' AG WM (flags & mode & e & wend & tail & FC & REST).
  exists flags, mode, e, wend, tail. split; [| exact REST].
  apply (rw_cells_agree asegs m m' _ _ FC); [| exact WM]. intros a Ha. apply AG.
  unfold file_cells in Ha. cbn [cells_size csize] in Ha. lia.
Qed.
