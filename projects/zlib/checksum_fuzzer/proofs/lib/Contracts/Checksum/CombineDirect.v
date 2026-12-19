(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.plain_halts_any_exit Require Import PropExec CatExec SeqExec Hoare Frame RefMemcpyLib FuzzMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import CatSim.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Framework Require Import Spatial Scalar.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Checksum Require Import Direct CombineABI.
Open Scope Z_scope.

Section Link.
Context {fx : FPState}.
Definition image (L : layout) op :=
  Scalar.abi ram (fun _ _ => False)
    (fun s => getr (regs s) 1 = ra s /\ ret_ok (ra s) /\
      match op with ApplyOp => True | _ => constants L (ram s) end)
    (fun s v n => n = ram s /\ exists r,
      msteps (segments L) (mkst (regs s) (entry L) (ram s) (rom s)) (mkst r (ra s) n (rom s)) /\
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

(* The plain machine returns the power directly for nonnegative inputs. *)
Lemma gen_value k : 0 <= k -> x2nmodp k 3 = crc32_combine_gen k.
Proof.
  intros K. unfold crc32_combine_gen, crc32_combine_gen64.
  rewrite (proj2 (Z.ltb_ge k 0) K). reflexivity.
Qed.

Ltac derive_leaf proof img :=
  let ty := type of proof in
  let ty := eval hnf in ty in
  lazymatch ty with
  | context [msteps ?ss (_ _ ?pc _ _) _] => exact (Build_layout ss pc 0 img)
  end.

Ltac connect_plain proof :=
  apply Scalar.lift; [intros s r n _ [-> _] x _; reflexivity|];
  intros [r m ro ret top raw] [x y z] (R & K & Img) Args;
  exists m; split; [reflexivity|];
  first [destruct Args as (A & B & C & X & Y & Z & N);
         exact (proof m ro ret K r x y z R A B C X Y Z N)
        |destruct Args as (A & B & C & X & Y & Z);
         exact (proof m ro ret K Img r x y z R A B C X Y Z)
        |destruct Args as (A & Z);
         destruct (proof m ro ret K Img r z R A Z) as (r' & E & V & Keep);
         rewrite (gen_value z (proj1 Z)) in V;
         exists r'; exact (conj E (conj V Keep))].

Ltac unpack_plain_crc proof :=
  intros m ro ret K Img r x y z; recover proof r m ro ret (Build_request x y z).
Ltac unpack_plain_op proof :=
  intros m ro ret K r x y z; recover proof r m ro ret (Build_request x y z).
Ltac unpack_plain_gen proof :=
  intros m ro ret K Img r z R A Z;
  rewrite (gen_value z (proj1 Z));
  recover proof r m ro ret (Build_request 0 0 z).
