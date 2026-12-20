(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Query Require Asan.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeF6a Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_strlenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMisc Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require Import zinfo_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A00_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
Local Ltac s_retA :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?r)) _ _ _ _) =>
    let E := fresh "E" in
    assert (E : ret_pc (Z_to_bv 64 r) = Z_to_bv 64 r)
      by (unfold ret_pc, SA0_RET_VER, SA0_RET_FLAGS, SA0_RET_U32, SA0_RET_CB, SA0_RET_NOTE, SA0_RET_STRLEN,
            SA0_RET_REPORT; apply bv_eq; vm_compute; reflexivity);
    rewrite E; clear E end.



Definition compressBound_siteSA00_stmt {rc : runConstT} : Prop :=
  forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= n < 2^20 ->
  (forall (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 y5 y6 y7 x8 x9 (wz (Deflate.compressBound_m n)) y11 y12 y13 y14 y15 y16 y17
                               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                          FR (ret_pc x1) fc None m (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz n) x11 x12 x13 x14 x15 x16 x17
                            x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                       FR (wz AddrAS.f_compressBound) fc None m (seg_rom psegsAS)).

Section SA0Calls.
  Context {rc : runConstT}.
  Hypothesis CBOUND00 : compressBound_siteSA00_stmt.

  

  Lemma sa0_h1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA0_RET_U32) x2 x3 x4 x5 x6 x7 x8 x9 x20 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz SA_ZVERSION) (wz ZApiMisc.zlibCompileFlags_m) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_u32) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA0_ENTRY) fc None m (seg_rom psegsAS)).
  Proof using Type.
    intros until x31. intros K.
    apply sa0_c0. apply Asan.version. s_retA.
    apply sa0_c1. apply Asan.flags. s_retA.
    apply sa0_c2. exact K.
  Qed.

  

  Lemma sa0_h2 : forall (Q : machine_state -> Prop) (RNG : footprint) (u : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= u < 2^32 ->
    (forall (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       evtF psegsAS RNG Q (MS (mkR (wz SA0_RET_NOTE) x2 x3 x4 y5 y6 y7 x8 x9 x20 (wz SA0_FMT) x22
                                 (wz (Deflate.compressBound_m (u mod 2^20))) y14 y15 y16 y17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA0_RET_U32) fc None m (seg_rom psegsAS)).
  Proof using CBOUND00.
    intros until x31. intros U K.
    apply (sa0_c3 Q RNG m FR fc u); [exact U|].
    apply (CBOUND00 Q RNG (u mod 2^20)); [pose proof (Z.mod_pos_bound u (2^20) ltac:(lia)); lia|].
    intros y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31. s_retA.
    apply sa0_c4. apply K.
  Qed.

  

  Lemma sa0_h3 : forall (Q : machine_state -> Prop) (RNG : footprint) (A sp : Z) (str slack : list byte) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < A < 2^64 -> 0 <= sp < 2^64 ->
    A_strlenA.strlen_okA RNG m sp A str slack ->
    (forall (m' : mem) (t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 : word),
       A_strlenA.strlen_keptA m m' sp ->
       evtF psegsAS RNG Q (MS (mkR (wz SA0_RET_REPORT) (wz sp) x3 x4 t0 t1 t2 x8 x9 x20 (wz SA0_STRV) (wz 0) (wz A)
                                 (wz (Z.of_nat (length str))) a5 a6 a7
                                 x18 x19 x20 (wz A) x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                            FR (wz AddrAS.f_dsl_report) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz A) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA0_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof using Type.
    intros until x31. intros AR SPR SK K.
    pose proof SK as (RD & NN & SL & S0 & SH & SHZ & AW & RTC & RRS & MI0 & HL0 & S47 & SZ0 & MAP & SEP & FIMG
                      & FSTK & FSTR & FWIN).
    apply (sa0_c5 Q RNG A m FR fc); [exact AR|].
    eapply evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanCalleeF6a.strlen_run6aF_ok RNG);
        rewrite ?unsigned_lit by lia; try eassumption; try reflexivity. }
    cbv beta. intros ms' (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & AG & SZ' & WV & MI').
    rewrite unsigned_lit in AG, SZ' by lia.
    s_retA.
    apply sa0_c6. apply K.
    split; [exact AG|]. split; [exact SZ'|]. split; [exact WV| exact MI'].
  Qed.
End SA0Calls.
