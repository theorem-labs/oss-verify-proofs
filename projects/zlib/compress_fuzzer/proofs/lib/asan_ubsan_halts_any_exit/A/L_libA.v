(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/boost-beast/http_request/proofs/lib/Agent/ASlot_I.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 47 of its 55 lines of code are new or changed and 204 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import MState Mem Frame Cells Step ImageA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Layout RT_iface D_defs D_kit D_libiface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition LIBC_configuration_table : list cell :=
  [C2 (Z_to_bv 64 0); C2 (Z_to_bv 64 0); C2 (Z_to_bv 64 0); C2 (Z_to_bv 64 0); C8 (Z_to_bv 64 0x8b4d0);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 4); C8 (Z_to_bv 64 0x8ec40);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 5); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 8); C8 (Z_to_bv 64 0x8ec40);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 6); C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 32); C8 (Z_to_bv 64 0x8ec40);
   C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 4); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 16); C8 (Z_to_bv 64 0x903a4);
   C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 32); C8 (Z_to_bv 64 0x903a4);
   C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 128); C2 (Z_to_bv 64 128); C8 (Z_to_bv 64 0x903a4);
   C2 (Z_to_bv 64 8); C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 128); C2 (Z_to_bv 64 256); C8 (Z_to_bv 64 0x903a4);
   C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 128); C2 (Z_to_bv 64 258); C2 (Z_to_bv 64 1024); C8 (Z_to_bv 64 0x903a4);
   C2 (Z_to_bv 64 32); C2 (Z_to_bv 64 258); C2 (Z_to_bv 64 258); C2 (Z_to_bv 64 4096); C8 (Z_to_bv 64 0x903a4)].

Definition LIBC_z_errmsg : list cell :=
  [C8 (Z_to_bv 64 0x211e0); C8 (Z_to_bv 64 0x21200); C8 (Z_to_bv 64 0x21220); C8 (Z_to_bv 64 0x21240); C8 (Z_to_bv 64 0x21260);
   C8 (Z_to_bv 64 0x21280); C8 (Z_to_bv 64 0x212a0); C8 (Z_to_bv 64 0x212e0); C8 (Z_to_bv 64 0x21300); C8 (Z_to_bv 64 0x21220)].

Definition LIBC_static_l_desc : list cell :=
  [C8 (Z_to_bv 64 0x23080); C8 (Z_to_bv 64 0x236c0); C4 (Z_to_bv 64 257); C4 (Z_to_bv 64 286); C4 (Z_to_bv 64 15);
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Definition LIBC_static_d_desc : list cell :=
  [C8 (Z_to_bv 64 0x23620); C8 (Z_to_bv 64 0x23760); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 30); C4 (Z_to_bv 64 15);
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Definition LIBC_static_bl_desc : list cell :=
  [C8 (Z_to_bv 64 0x0); C8 (Z_to_bv 64 0x23800); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 19); C4 (Z_to_bv 64 7);
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Definition LIB_RO_CELLS : list (Z * list cell) :=
  [(0xbb640, LIBC_configuration_table); (0xbb700, LIBC_z_errmsg); (0xbb780, LIBC_static_l_desc); (0xbb7c0, LIBC_static_d_desc); (0xbb800, LIBC_static_bl_desc)].

Definition LIB_A (m : mem) : Prop := Forall (fun p => ro_cells asegs m (fst p) (snd p)) LIB_RO_CELLS.

Lemma LIB_A_configuration_table : forall m, LIB_A m -> ro_cells asegs m 0xbb640 LIBC_configuration_table.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H (0xbb640, LIBC_configuration_table)). unfold LIB_RO_CELLS. cbn. tauto. Qed.
Lemma LIB_A_z_errmsg : forall m, LIB_A m -> ro_cells asegs m 0xbb700 LIBC_z_errmsg.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H (0xbb700, LIBC_z_errmsg)). unfold LIB_RO_CELLS. cbn. tauto. Qed.
Lemma LIB_A_static_l_desc : forall m, LIB_A m -> ro_cells asegs m 0xbb780 LIBC_static_l_desc.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H (0xbb780, LIBC_static_l_desc)). unfold LIB_RO_CELLS. cbn. tauto. Qed.
Lemma LIB_A_static_d_desc : forall m, LIB_A m -> ro_cells asegs m 0xbb7c0 LIBC_static_d_desc.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H (0xbb7c0, LIBC_static_d_desc)). unfold LIB_RO_CELLS. cbn. tauto. Qed.
Lemma LIB_A_static_bl_desc : forall m, LIB_A m -> ro_cells asegs m 0xbb800 LIBC_static_bl_desc.
Proof. intros m H. unfold LIB_A in H. rewrite Forall_forall in H. apply (H (0xbb800, LIBC_static_bl_desc)). unfold LIB_RO_CELLS. cbn. tauto. Qed.

Lemma LIB_A_loc : fp_local LIB_FP LIB_A.
Proof.
  intros m m' H AG. unfold LIB_A in *. rewrite Forall_forall in *. intros p Hp. specialize (H p Hp).
  apply (ro_cells_agree asegs m m' _ _ H). intros x Hx. apply AG.
  unfold LIB_RO_CELLS in Hp. cbn [In] in Hp.
  destruct Hp as [Hp|[Hp|[Hp|[Hp|[Hp|[]]]]]]; subst p; cbn [fst snd] in Hx.
  - change (Z.of_nat (cells_size LIBC_configuration_table)) with 160 in Hx. exists 0xbb640, 0xbb6e0. split; [unfold LIB_FP; cbn [In]; tauto | lia].
  - change (Z.of_nat (cells_size LIBC_z_errmsg)) with 80 in Hx. exists 0xbb700, 0xbb750. split; [unfold LIB_FP; cbn [In]; tauto | lia].
  - change (Z.of_nat (cells_size LIBC_static_l_desc)) with 32 in Hx. exists 0xbb780, 0xbb7a0. split; [unfold LIB_FP; cbn [In]; tauto | lia].
  - change (Z.of_nat (cells_size LIBC_static_d_desc)) with 32 in Hx. exists 0xbb7c0, 0xbb7e0. split; [unfold LIB_FP; cbn [In]; tauto | lia].
  - change (Z.of_nat (cells_size LIBC_static_bl_desc)) with 32 in Hx. exists 0xbb800, 0xbb820. split; [unfold LIB_FP; cbn [In]; tauto | lia].
Qed.
