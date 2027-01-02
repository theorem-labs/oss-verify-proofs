(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import MState Mem Frame Cells Step ImageA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout RT_iface D_defs D_kit D_libiface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition LIBC_configuration_table : list cell :=
  [C2 (Z_to_bv 64 0); C2 (Z_to_bv 64 0); C2 (Z_to_bv 64 0); C2 (Z_to_bv 64 0); C8 (Z_to_bv 64 0x8c59c);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 4); C8 (Z_to_bv 64 0x8fd0c);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 5); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 8); C8 (Z_to_bv 64 0x8fd0c);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 6); C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 32); C8 (Z_to_bv 64 0x8fd0c);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 16); C8 (Z_to_bv 64 0x91470);
   C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 32); C8 (Z_to_bv 64 0x91470);
   C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 128); C2 (Z_to_bv 64 128); C8 (Z_to_bv 64 0x91470);
   C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 128); C2 (Z_to_bv 64 256); C8 (Z_to_bv 64 0x91470);
   C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 128); C2 (Z_to_bv 64 258); C2 (Z_to_bv 64 1024); C8 (Z_to_bv 64 0x91470);
   C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 258); C2 (Z_to_bv 64 258); C2 (Z_to_bv 64 4096); C8 (Z_to_bv 64 0x91470)].

Definition LIBC_z_errmsg : list cell :=
  [C8 (Z_to_bv 64 0x21220); C8 (Z_to_bv 64 0x21240); C8 (Z_to_bv 64 0x21260); C8 (Z_to_bv 64 0x21280); C8 (Z_to_bv 64 0x212a0);
   C8 (Z_to_bv 64 0x212c0); C8 (Z_to_bv 64 0x212e0); C8 (Z_to_bv 64 0x21320); C8 (Z_to_bv 64 0x21340); C8 (Z_to_bv 64 0x21260)].

Definition LIBC_static_l_desc : list cell :=
  [C8 (Z_to_bv 64 0x230c0); C8 (Z_to_bv 64 0x23700); C4 (Z_to_bv 64 257); C4 (Z_to_bv 64 286); C4 (Z_to_bv 64 15);
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Definition LIBC_static_d_desc : list cell :=
  [C8 (Z_to_bv 64 0x23660); C8 (Z_to_bv 64 0x237a0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 30); C4 (Z_to_bv 64 15);
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Definition LIBC_static_bl_desc : list cell :=
  [C8 (Z_to_bv 64 0x0); C8 (Z_to_bv 64 0x23840); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 19); C4 (Z_to_bv 64 7);
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Definition LIB_RO_CELLS : list (Z * list cell) :=
  [(0xbc4c0, LIBC_configuration_table); (0xbc580, LIBC_z_errmsg); (0xbc600, LIBC_static_l_desc); (0xbc640, LIBC_static_d_desc); (0xbc680, LIBC_static_bl_desc)].

Definition LIB_A (m : mem) : Prop := Forall (fun p => ro_cells asegs m (fst p) (snd p)) LIB_RO_CELLS.

Lemma LIB_A_configuration_table : forall m, LIB_A m -> ro_cells asegs m 0xbc4c0 LIBC_configuration_table.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H (0xbc4c0, LIBC_configuration_table)). unfold LIB_RO_CELLS. cbn. tauto. Qed.
Lemma LIB_A_z_errmsg : forall m, LIB_A m -> ro_cells asegs m 0xbc580 LIBC_z_errmsg.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H (0xbc580, LIBC_z_errmsg)). unfold LIB_RO_CELLS. cbn. tauto. Qed.
Lemma LIB_A_static_l_desc : forall m, LIB_A m -> ro_cells asegs m 0xbc600 LIBC_static_l_desc.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H (0xbc600, LIBC_static_l_desc)). unfold LIB_RO_CELLS. cbn. tauto. Qed.
Lemma LIB_A_static_d_desc : forall m, LIB_A m -> ro_cells asegs m 0xbc640 LIBC_static_d_desc.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H (0xbc640, LIBC_static_d_desc)). unfold LIB_RO_CELLS. cbn. tauto. Qed.
Lemma LIB_A_static_bl_desc : forall m, LIB_A m -> ro_cells asegs m 0xbc680 LIBC_static_bl_desc.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H (0xbc680, LIBC_static_bl_desc)). unfold LIB_RO_CELLS. cbn. tauto. Qed.

Lemma LIB_A_loc : fp_local LIB_FP LIB_A.
Proof.
  intros m m' H AG. unfold LIB_A in *. rewrite Forall_forall in *. intros p Hp. specialize (H p Hp).
  apply (ro_cells_agree asegs m m' _ _ H). intros x Hx. apply AG.
  unfold LIB_RO_CELLS in Hp. cbn [In] in Hp.
  destruct Hp as [Hp|[Hp|[Hp|[Hp|[Hp|[]]]]]]; subst p; cbn [fst snd] in Hx.
  - change (Z.of_nat (cells_size LIBC_configuration_table)) with 160 in Hx. exists 0xbc4c0, 0xbc560. split; [unfold LIB_FP; cbn [In]; tauto | lia].
  - change (Z.of_nat (cells_size LIBC_z_errmsg)) with 80 in Hx. exists 0xbc580, 0xbc5d0. split; [unfold LIB_FP; cbn [In]; tauto | lia].
  - change (Z.of_nat (cells_size LIBC_static_l_desc)) with 32 in Hx. exists 0xbc600, 0xbc620. split; [unfold LIB_FP; cbn [In]; tauto | lia].
  - change (Z.of_nat (cells_size LIBC_static_d_desc)) with 32 in Hx. exists 0xbc640, 0xbc660. split; [unfold LIB_FP; cbn [In]; tauto | lia].
  - change (Z.of_nat (cells_size LIBC_static_bl_desc)) with 32 in Hx. exists 0xbc680, 0xbc6a0. split; [unfold LIB_FP; cbn [In]; tauto | lia].
Qed.
