(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec Hoare Frame RefMemcpyLib FuzzMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Scalar.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import Direct CombineABI.
Open Scope Z_scope.

Section Link.
Context {fx : FPState}.
Definition image (L : layout) (pc : operation -> word) op :=
  Scalar.abi ram (fun _ _ => False)
    (fun s => getr (regs s) 1 = ra s /\ ret_ok (ra s) /\
      match op with ApplyOp => True | _ => constants L (ram s) end)
    (fun s v n => n = ram s /\ exists r,
      msteps (segments L) (mkst (regs s) (pc op) (ram s) (rom s)) (mkst r (ra s) n (rom s)) /\
      getr r 10 = Z_to_bv 64 v /\ keeps_cs (regs s) r)
    (fun s => arguments op (getr (regs s) 10) (getr (regs s) 11) (getr (regs s) 12)).

End Link.

Ltac connect proof :=
  apply Scalar.lift; [intros s r n _ [-> _] x _; reflexivity|];
  intros [r m ro ret top raw] [x y z] (R & K & Img) Args;
  exists m; split; [reflexivity|];
  first [destruct Args as (A & B & C & X & Y & Z & N);
         exact (proof r m ro ret x y z R K A B C X Y Z N)
        |destruct Args as (A & B & C & X & Y & Z);
         exact (proof r m ro ret x y z R K A B C X Y Z Img)
        |destruct Args as (A & Z); exact (proof r m ro ret z R K A Z Img)].

Ltac recover proof r m ro ret q :=
  intros; destruct (Scalar.lower _ _ _ _ _ _ proof (Build_call r m ro ret 0 0) q)
    as (n & E & Steps);
  [repeat first [assumption|exact I|split]
  |repeat first [assumption|split]
  |subst n; exact Steps].

Ltac unpack proof :=
  intros r m ro ret;
  first [intros x y z; recover proof r m ro ret (Build_request x y z)
        |intros z; recover proof r m ro ret (Build_request 0 0 z)].
