(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRetainedPendingAU DriverAstrRetainedEvictionAU
  DriverAstrCallsAU CoreCallsAU LiteralNoteAU LiteralReportAU LiteralDataAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require RuntimeInsertionA DriverCloseSiteA DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A27_H SU_A27_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_zfmts.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module Ins := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.
Module Args := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.
Module Addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.
Section Sites.
Context {rc:runConstT} (resv:list (Z*Z)) (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv).
Variables (bs:list Z) (q:Z) (pointer:0<q<2^64).
Local Notation pending := (DriverAstrRetainedPendingAU.view bs q).
Local Definition laws := DriverAstrRetainedPendingAU.laws resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth
    bs q DslZlib.K_RAW (ZO_raw bs) pointer (or_introl (conj eq_refl eq_refl)) (DriverAstrRetainedEvictionAU.run resv close bs q).
Local Ltac framed := first [exact (Ins.pla_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ laws)|
    exact (Ins.pla_vm _ _ _ _ _ _ _ _ _ _ _ _ _ _ laws)|solve [DriverAstrCallsAU.note_laws]].
Lemma note : LiteralNoteAU.note_site_runtime pending HP AI.
Proof. apply LiteralNoteAU.note_call_runtime;framed. Qed.
Lemma report : LiteralReportAU.report_literal_stmt pending HP AI.
Proof. apply LiteralReportAU.report_literal;first [exact note|framed]. Qed.
End Sites.

Definition fmt := Printf_zfmts.ZF_mutate_kind.
Definition label (b:bool) := if b then Addr.d___str__79 else Addr.d___str__80.
Lemma arguments {rc:runConstT} F R d s m c la lb er (rep:mem->DS->list Z->list (aptrA*Z*Z)->list (aptrA*Z*Z)->Prop)
    (bit:bool) mode n off count mask :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo rep HP AI F R d s m c la lb er ->
  fpA F R -> 0<=mode<3 -> 0<n<2^64 -> 0<=off<n -> 0<=count<2^64 -> 1<=mask<=255 ->
  (Args.astr_ok R m Addr.d___str__78 (removelast fmt) /\ last fmt 1=0 /\ Args.PL.pass1_ok fmt=true) /\
  Args.aargs_ok R m [wz (label bit);wz mode;wz n;wz off;wz (if mode=?2 then count else 0);wz mask]
    (SU_A27_H.mut_args27U bit mode n off count mask).
Proof.
  intros inv fp range nr pos len mr.
  pose proof inv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _ & _ & _ & _ & _ & _ & gs & _).
  assert (literal:forall a str,LiteralDataAU.literal_check a str=true -> Args.astr_ok R m a str).
  { intros a str checked. eapply LiteralDataAU.literal_checked;[exact checked|exact mi|exact (proj1 gs)|exact (proj1 (proj2 (proj2 (proj2 fp))))]. }
  split.
  - split;[apply literal;vm_compute;reflexivity|vm_compute;split;reflexivity].
  - unfold SU_A27_H.mut_args27U,SU_A27_walk.su27_m5.
    cbn [Args.aargs_ok Args.aarg_ok]. split.
    + destruct bit;apply literal;vm_compute;reflexivity.
    + rewrite !Z_to_bv_unsigned. unfold bv_wrap,bv_modulus. change (2^Z.of_N 64) with (2^64).
      destruct (mode=?2).
      all: split;[split;[lia|rewrite (Z.mod_small mode) by lia;apply Z.mod_small;lia]|].
      all: split;[split;[lia|apply Z.mod_small;lia]|].
      all: split;[split;[lia|apply Z.mod_small;lia]|].
      all: split;[split;[lia|apply Z.mod_small;lia]|].
      all: split;[split;[lia|rewrite (Z.mod_small mask) by lia;apply Z.mod_small;lia]|exact I].
Qed.
