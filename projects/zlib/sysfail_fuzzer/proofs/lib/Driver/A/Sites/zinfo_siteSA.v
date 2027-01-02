(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMisc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SA_ZLIBVERSION : Z := AddrAS.f_zlibVersion.
Definition SA_ZLIBFLAGS : Z := AddrAS.f_zlibCompileFlags.

 
Definition sa_img_byte (a : Z) : Z :=
  match seg_rom psegsAS (wz a) with Some b => bv_unsigned b | None => 0 end.



Definition SA_ZVERSION : Z :=
  Eval vm_compute in
    (let hi := sa_img_byte (AddrAS.f_zlibVersion + 3) * 4096 + sa_img_byte (AddrAS.f_zlibVersion + 2) * 16
               + sa_img_byte (AddrAS.f_zlibVersion + 1) / 16 in
     let lo := sa_img_byte (AddrAS.f_zlibVersion + 7) * 16 + sa_img_byte (AddrAS.f_zlibVersion + 6) / 16 in
     AddrAS.f_zlibVersion + (if 524288 <=? hi then hi - 2 ^ 20 else hi) * 4096 + (if 2048 <=? lo then lo - 4096 else lo)).

Section ZinfoSiteSA.
  Context {rc : runConstT}.

  Definition zlibVersion_siteSA_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz SA_ZVERSION) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (ret_pc x1) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA_ZLIBVERSION) fc None m (seg_rom psegsAS)).

  Definition zlibCompileFlags_siteSA_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz ZApiMisc.zlibCompileFlags_m) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (ret_pc x1) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA_ZLIBFLAGS) fc None m (seg_rom psegsAS)).

   
  Lemma zlibVersion_siteSA : zlibVersion_siteSA_stmt.
  Proof.
    unfold zlibVersion_siteSA_stmt. intros until x31. intros K. unfold SA_ZLIBVERSION, SA_ZVERSION in *.
    do 3 zstep.
    first [exact K | unfold ret_pc in *; exact K | idtac "ZVERGOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma zlibCompileFlags_siteSA : zlibCompileFlags_siteSA_stmt.
  Proof.
    unfold zlibCompileFlags_siteSA_stmt. intros until x31. intros K.
    unfold SA_ZLIBFLAGS, ZApiMisc.zlibCompileFlags_m in *.
    do 2 zstep.
    first [exact K | unfold ret_pc in *; exact K | idtac "ZFLAGSGOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.
End ZinfoSiteSA.
