(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCloseSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipMismatch Require Import Spec Site.

Section Close.
Variable dr : heap -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
Variable ir : heap -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
Variable rh : heap -> (N -> option block) -> Z -> gzst -> Prop.

Definition read := GzCloseSU.gzclose_r_mis_spec_sU_stmt psegsUS AddrUS.f_gzclose_r dr ir rh.
Definition write := GzCloseSU.gzclose_w_mis_spec_sU_stmt psegsUS AddrUS.f_gzclose_w dr ir rh.
Definition native (reader : bool) := if reader then read else write.
Definition entry := site ((N -> option block) * gzst).
Definition pre (reader : bool) (s : entry) : Prop.
Proof.
  destruct reader.
  - let ty := at_arguments read (r s, mem (r s), fst (data s), ptr s, snd (data s)) in read_pre ty.
  - let ty := at_arguments write (r s, mem (r s), fst (data s), ptr s, snd (data s), low s) in read_pre ty.
Defined.

Definition image (reader : bool) :=
  direct psegsUS (if reader then AddrUS.f_gzclose_r else AddrUS.f_gzclose_w) reader (pre reader).

Theorem lift reader : native reader -> contract (image reader).
Proof.
  intro Run. apply Operation.lift. intros s Valid.
  destruct reader; hnf in Run; apply_premises Run Valid.
Qed.

Theorem lower reader : contract (image reader) -> native reader.
Proof.
  intro H. destruct reader.
  - intros until g. pack_premises ltac:(fun facts =>
      Leaf.with_registers ltac:(fun rs tag k =>
        exact (Operation.lower _ _ H (here rs p 0%Z (L,g)) facts))).
  - intros until lo. pack_premises ltac:(fun facts =>
      Leaf.with_registers ltac:(fun rs tag k =>
        exact (Operation.lower _ _ H (here rs p lo (L,g)) facts))).
Qed.
End Close.
