(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU SyscallPostAU GzipPrintfPreservationAU.
Local Open Scope Z_scope.

Section Syscall.
Context {rc:runConstT}.
Definition state_law : Prop :=
  ltac:(let T := type of (@SyscallPostAU.restore rc) in
        let wrapped := eval pattern LibRepFullA.librepFullA in T in
        lazymatch wrapped with ?body _ => exact (body DriverAstrRepAU.rep) end).

Lemma restore : state_law.
Proof.
  intros F FB R d s m m' c sv k sys en ctx sp fake len fp state real shadow count space written mono inv stack data errno range.
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) state) as [old buffer].
  destruct (SyscallPostAU.restore F FB R d s m m' c sv k sys en ctx sp fake len fp old real shadow count space written mono inv stack data errno range) as [after kept].
  split; [|exact kept]. apply DriverAstrRepAU.cells. split; [exact after|].
  eapply GzipPrintfPreservationAU.outside_writes; [exact written|exact mono| |exact buffer].
  pose proof ctx as (_ & low & _). pose proof (@ATOP_lo rc).
  set (last:=AddrAUS.d_sc_astr+40001).
  assert (last<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
  assert (last<=TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent \/ TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.d_sc_astr)
    by (first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]).
  assert (last<=RERRNO_A \/ RERRNO_A+4<=AddrAUS.d_sc_astr)
    by (first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]).
  unfold SyscallPostAU.writes. cbn [disjoint_from fst snd]. fold last. repeat split;try exact I;lia.
Qed.
End Syscall.
