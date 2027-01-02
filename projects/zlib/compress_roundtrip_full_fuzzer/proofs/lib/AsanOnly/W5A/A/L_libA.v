(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/L_libA.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta d1f74b0f5bf4b407bc44767113c7867e *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition LIBC_configuration_table : list cell :=
  [C2 (Z_to_bv 64 0); C2 (Z_to_bv 64 0); C2 (Z_to_bv 64 0); C2 (Z_to_bv 64 0); C8 (Z_to_bv 64 0x8dfe8);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 4); C8 (Z_to_bv 64 0x91758);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 5); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 8); C8 (Z_to_bv 64 0x91758);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 6); C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 32); C8 (Z_to_bv 64 0x91758);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 16); C8 (Z_to_bv 64 0x92ebc);
   C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 32); C8 (Z_to_bv 64 0x92ebc);
   C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 128); C2 (Z_to_bv 64 128); C8 (Z_to_bv 64 0x92ebc);
   C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 128); C2 (Z_to_bv 64 256); C8 (Z_to_bv 64 0x92ebc);
   C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 128); C2 (Z_to_bv 64 258); C2 (Z_to_bv 64 1024); C8 (Z_to_bv 64 0x92ebc);
   C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 258); C2 (Z_to_bv 64 258); C2 (Z_to_bv 64 4096); C8 (Z_to_bv 64 0x92ebc)].

Definition LIBC_z_errmsg : list cell :=
  [C8 (Z_to_bv 64 0x21240); C8 (Z_to_bv 64 0x21260); C8 (Z_to_bv 64 0x21280); C8 (Z_to_bv 64 0x212a0); C8 (Z_to_bv 64 0x212c0);
   C8 (Z_to_bv 64 0x212e0); C8 (Z_to_bv 64 0x21300); C8 (Z_to_bv 64 0x21340); C8 (Z_to_bv 64 0x21360); C8 (Z_to_bv 64 0x21280)].

Definition LIBC_static_l_desc : list cell :=
  [C8 (Z_to_bv 64 0x23120); C8 (Z_to_bv 64 0x23760); C4 (Z_to_bv 64 257); C4 (Z_to_bv 64 286); C4 (Z_to_bv 64 15);
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Definition LIBC_static_d_desc : list cell :=
  [C8 (Z_to_bv 64 0x236c0); C8 (Z_to_bv 64 0x23800); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 30); C4 (Z_to_bv 64 15);
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Definition LIBC_static_bl_desc : list cell :=
  [C8 (Z_to_bv 64 0x0); C8 (Z_to_bv 64 0x238a0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 19); C4 (Z_to_bv 64 7);
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Definition LIB_RO_CELLS : list (Z * list cell) :=
  [((symaddr Symbols.Asan.s_configuration_table), LIBC_configuration_table); ((symaddr Symbols.Asan.s_z_errmsg), LIBC_z_errmsg); ((symaddr Symbols.Asan.s_static_l_desc), LIBC_static_l_desc); ((symaddr Symbols.Asan.s_static_d_desc), LIBC_static_d_desc); ((symaddr Symbols.Asan.s_static_bl_desc), LIBC_static_bl_desc)].

Definition LIB_A (m : mem) : Prop := Forall (fun p => ro_cells asegs m (fst p) (snd p)) LIB_RO_CELLS.

Lemma LIB_A_configuration_table : forall m, LIB_A m -> ro_cells asegs m (symaddr Symbols.Asan.s_configuration_table) LIBC_configuration_table.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H ((symaddr Symbols.Asan.s_configuration_table), LIBC_configuration_table)). unfold LIB_RO_CELLS. cbn. tauto. Qed.
Lemma LIB_A_z_errmsg : forall m, LIB_A m -> ro_cells asegs m (symaddr Symbols.Asan.s_z_errmsg) LIBC_z_errmsg.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H ((symaddr Symbols.Asan.s_z_errmsg), LIBC_z_errmsg)). unfold LIB_RO_CELLS. cbn. tauto. Qed.
Lemma LIB_A_static_l_desc : forall m, LIB_A m -> ro_cells asegs m (symaddr Symbols.Asan.s_static_l_desc) LIBC_static_l_desc.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H ((symaddr Symbols.Asan.s_static_l_desc), LIBC_static_l_desc)). unfold LIB_RO_CELLS. cbn. tauto. Qed.
Lemma LIB_A_static_d_desc : forall m, LIB_A m -> ro_cells asegs m (symaddr Symbols.Asan.s_static_d_desc) LIBC_static_d_desc.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H ((symaddr Symbols.Asan.s_static_d_desc), LIBC_static_d_desc)). unfold LIB_RO_CELLS. cbn. tauto. Qed.
Lemma LIB_A_static_bl_desc : forall m, LIB_A m -> ro_cells asegs m (symaddr Symbols.Asan.s_static_bl_desc) LIBC_static_bl_desc.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H ((symaddr Symbols.Asan.s_static_bl_desc), LIBC_static_bl_desc)). unfold LIB_RO_CELLS. cbn. tauto. Qed.

Lemma LIB_A_loc : fp_local LIB_FP LIB_A.
Proof.
  intros m m' H AG. unfold LIB_A in *. rewrite Forall_forall in *. intros p Hp. specialize (H p Hp).
  apply (ro_cells_agree asegs m m' _ _ H). intros x Hx. apply AG.
  unfold LIB_RO_CELLS in Hp. cbn [In] in Hp.
  destruct Hp as [Hp|[Hp|[Hp|[Hp|[Hp|[]]]]]]; subst p; cbn [fst snd] in Hx.
  - change (Z.of_nat (cells_size LIBC_configuration_table)) with 160 in Hx. exists (symaddr Symbols.Asan.s_configuration_table), (symaddr (Symbols.Asan.s_configuration_table + 0xa0)%Z). split; [unfold LIB_FP; cbn [In]; tauto | lia].
  - change (Z.of_nat (cells_size LIBC_z_errmsg)) with 80 in Hx. exists (symaddr Symbols.Asan.s_z_errmsg), (symaddr (Symbols.Asan.s_z_errmsg + 0x50)%Z). split; [unfold LIB_FP; cbn [In]; tauto | lia].
  - change (Z.of_nat (cells_size LIBC_static_l_desc)) with 32 in Hx. exists (symaddr Symbols.Asan.s_static_l_desc), (symaddr (Symbols.Asan.s_static_l_desc + 0x20)%Z). split; [unfold LIB_FP; cbn [In]; tauto | lia].
  - change (Z.of_nat (cells_size LIBC_static_d_desc)) with 32 in Hx. exists (symaddr Symbols.Asan.s_static_d_desc), (symaddr (Symbols.Asan.s_static_d_desc + 0x20)%Z). split; [unfold LIB_FP; cbn [In]; tauto | lia].
  - change (Z.of_nat (cells_size LIBC_static_bl_desc)) with 32 in Hx. exists (symaddr Symbols.Asan.s_static_bl_desc), (symaddr (Symbols.Asan.s_static_bl_desc + 0x20)%Z). split; [unfold LIB_FP; cbn [In]; tauto | lia].
Qed.
