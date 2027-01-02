(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit Stdio_kit2 F_syscalls StdioFiles MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_printf_iface F_pop_argL F_printf_iface3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Notation z64 := (Z_to_bv 64 0) (only parsing).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_snfileA.
Section CANSEC1. Context {rc : runConstT}.
Section SnSink.

  Variables (Fp D n0 : Z) (vfrest : list cell) (modew : word).
  Variable original : list byte.
  Local Notation SNB := (F_snfileA.SNB Fp).
  Local Notation SNCK := (F_snfileA.SNCK Fp).
  Local Notation SN_B := (F_snfileA.SN_B Fp).
  Local Notation SN_DS := (F_snfileA.SN_DS n0).
  Definition SINK_sn (m : word -> option byte) (o : list Z) : Prop :=
    exists (flushed buffered : list Z) (junkB junkD : list byte),
      junkD = skipn (Z.to_nat (Z.min (zlength flushed) n0)) original /\ o = flushed ++ buffered
      /\ Forall (fun c => 0 <= c < 256) o
      /\ zlength buffered <= 80
      /\ rw_cells asegs m Fp (snfile_cells (Z_to_bv 64 0) (SNB + 80) (SNB + zlength buffered) SNB SNB 80 modew SNCK)
      /\ rw_cells asegs m SNB [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB]
      /\ (let k := Z.min (zlength flushed) n0 in
          rw_cells asegs m SNCK [C8 (Z_to_bv 64 (D + k)); C8 (Z_to_bv 64 (n0 - k))]
          /\ rw_cells asegs m D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) flushed)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD])
      /\ rw_cells asegs m (Fp - VFREST) vfrest /\ Z.of_nat (cells_size vfrest) = VFREST
      /\ 0 <= n0 /\ GLOBALS_TOP <= D /\ D + n0 + 1 <= 2^47 /\ GLOBALS_TOP + SNB_OFF <= Fp /\ Fp + 248 <= 2^47
      /\ (Fp + 248 <= D \/ D + n0 + 1 <= SNB).

  Lemma sn_sink_frame : sink_frame_stmt3 Fp SN_B SN_BS D SN_DS SINK_sn.
  Proof.
    unfold sink_frame_stmt3, F_snfileA.SN_B, SN_BS, F_snfileA.SN_DS, SNSPAN, SNB_OFF. intros W m m' o HS MU WM D1 D2 D3.
    destruct HS as (flushed & buffered & junkB & junkD & suffix & Eo & RNGo & LB & FC & BUF & CKD & VF & VFL & Hn0 & HD & HDhi & HFp & HFhi & SEP).
    cbv zeta in CKD. destruct CKD as [CKC DST].
    remember (Z.min (zlength flushed) n0) as k eqn:Ek.
    assert (Hk : 0 <= k <= n0) by (unfold zlength in Ek; destruct (Z.min_spec (Z.of_nat (length flushed)) n0) as [[? E]|[? E]]; rewrite E in Ek; lia).
    pose proof (rw_cells_bound _ _ _ _ DST) as BD. cbn [cells_size csize Nat.add] in BD.
    pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB.
    unfold zlength in *.
    exists flushed, buffered, junkB, junkD. split; [unfold zlength; rewrite <- Ek; exact suffix|]. unfold zlength.
    split; [exact Eo|]. split; [exact RNGo|]. split; [exact LB|].
    unfold F_snfileA.SNB, F_snfileA.SNCK, SNB_OFF, VFREST in *.
    split. { eapply rw_cells_transport; [exact FC | exact MU | exact WM |].
             eapply Forall_disjoint_from; [exact D1 | lia | cbn [cells_size snfile_cells csize Nat.add]; lia | cbn [cells_size snfile_cells csize Nat.add]; lia]. }
    split. { eapply rw_cells_transport; [exact BUF | exact MU | exact WM |].
             eapply Forall_disjoint_from; [exact D2 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia]. }
    split. { cbv zeta. rewrite <- Ek. split.
             - eapply rw_cells_transport; [exact CKC | exact MU | exact WM |].
               eapply Forall_disjoint_from; [exact D2 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia].
             - eapply rw_cells_transport; [exact DST | exact MU | exact WM |].
               eapply Forall_disjoint_from; [exact D3 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia]. }
    split. { eapply rw_cells_transport; [exact VF | exact MU | exact WM |].
             eapply Forall_disjoint_from; [exact D2 | lia | lia | lia]. }
    repeat (split; [first [exact VFL | lia]|]). lia.
  Qed.

  Lemma sn_sink_flags : sink_flags_stmt Fp SINK_sn.
  Proof.
    unfold sink_flags_stmt. intros m o (flushed & buffered & junkB & junkD & _ & _ & _ & _ & FC & _).
    exists (Z_to_bv 8 0). split; [|reflexivity].
    pose proof (snfile_cells_flags_byte _ _ _ _ _ _ _ _ _ _ FC) as F1. rewrite unsigned_lit in F1 by lia. exact F1.
  Qed.

End SnSink.
End CANSEC1.
