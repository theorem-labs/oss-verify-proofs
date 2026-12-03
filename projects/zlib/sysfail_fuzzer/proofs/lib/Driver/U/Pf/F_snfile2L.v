(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_syscalls F_memcpy StdioFiles Stdio_kit Stdio_kit2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_snfile.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section SnSink2.
  Variables (Fp D n0 : Z) (vfrest : list cell) (modew : word) (jD0 : list byte).

  Definition SINK_sn2 (m : mem) (o : list Z) : Prop :=
    exists (flushed buffered : list Z) (junkB : list byte),
      o = flushed ++ buffered
      /\ Forall (fun c => 0 <= c < 256) o
      /\ zlength buffered <= 80
      /\ rw_cells psegsUS m Fp (snfile_cells (Z_to_bv 64 0) (SNB Fp + 80) (SNB Fp + zlength buffered) (SNB Fp) (SNB Fp) 80 modew (SNCK Fp))
      /\ rw_cells psegsUS m (SNB Fp) [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB]
      /\ (let k := Z.min (zlength flushed) n0 in
          rw_cells psegsUS m (SNCK Fp) [C8 (Z_to_bv 64 (D + k)); C8 (Z_to_bv 64 (n0 - k))]
          /\ rw_cells psegsUS m D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) flushed)); CB 1 [Z_to_bv 8 0];
                                 CB (Z.to_nat (n0 - k)) (skipn (Datatypes.S (Z.to_nat k)) jD0)])
      /\ Z.of_nat (length jD0) = n0 + 1
      /\ rw_cells psegsUS m (Fp - 272) vfrest /\ Z.of_nat (cells_size vfrest) = 272
      /\ 0 <= n0 /\ 0 < D /\ D + n0 + 1 <= 2^47 /\ GLOBALS_TOP + SNB_OFF <= Fp /\ Fp + 248 <= 2^47
      /\ ((0 <= D /\ D + n0 + 1 <= AddrUS.img_lo) /\ D + n0 + 1 <= Fp - SNB_OFF).

  Lemma sn2_sink_frame : sink_frame_stmt3 Fp (SN_B Fp) SN_BS D (SN_DS n0) SINK_sn2.
  Proof.
    unfold sink_frame_stmt3, SN_B, SN_BS, SN_DS, SNSPAN, SNB_OFF. intros W m m' o HS MU WM D1 D2 D3.
    destruct HS as (flushed & buffered & junkB & Eo & RNG & LB & FC & BUF & CKD & LJ & VF & VFL & Hn0 & HD & HDhi & HFp & HFhi & SEP).
    cbv zeta in CKD. destruct CKD as [CKC DST].
    remember (Z.min (zlength flushed) n0) as k eqn:Ek.
    assert (Hk : 0 <= k <= n0) by (unfold zlength in Ek; destruct (Z.min_spec (Z.of_nat (length flushed)) n0) as [[? E]|[? E]]; rewrite E in Ek; lia).
    pose proof (rw_cells_bound _ _ _ _ DST) as BD. cbn [cells_size csize Nat.add] in BD.
    pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB.
    unfold zlength in *.
    exists flushed, buffered, junkB. unfold zlength.
    split; [exact Eo|]. split; [exact RNG|]. split; [exact LB|].
    unfold SNB, SNCK, SNB_OFF in *.
    split. { eapply rw_cells_transport; [exact FC | exact MU | exact WM |].
             eapply Forall_disjoint_from; [exact D1 | lia | cbn [cells_size snfile_cells csize Nat.add]; lia | cbn [cells_size snfile_cells csize Nat.add]; lia]. }
    split. { eapply rw_cells_transport; [exact BUF | exact MU | exact WM |].
             eapply Forall_disjoint_from; [exact D2 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia]. }
    split. { cbv zeta. rewrite <- Ek. split.
             - eapply rw_cells_transport; [exact CKC | exact MU | exact WM |].
               eapply Forall_disjoint_from; [exact D2 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia].
             - eapply rw_cells_transport; [exact DST | exact MU | exact WM |].
               eapply Forall_disjoint_from; [exact D3 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia]. }
    split; [exact LJ|].
    split. { eapply rw_cells_transport; [exact VF | exact MU | exact WM |].
             eapply Forall_disjoint_from; [exact D2 | lia | lia | lia]. }
    repeat (split; [first [exact VFL | lia]|]). first [exact SEP | lia].
  Qed.

  Lemma sn2_sink_flags : sink_flags_stmt Fp SINK_sn2.
  Proof.
    unfold sink_flags_stmt. intros m o (flushed & buffered & junkB & _ & _ & _ & FC & _).
    exists (Z_to_bv 8 0). split; [|reflexivity].
    pose proof (snfile_cells_flags_byte _ _ _ _ _ _ _ _ _ _ FC) as F1. rewrite unsigned_lit in F1 by lia. exact F1.
  Qed.
End SnSink2.
