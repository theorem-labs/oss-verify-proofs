(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/I7S/Base.v, SHA-256
   8e46cbcfca42ca80fb7b1df2c9931dac2b552480cce1ef284a2644fcedb7b29b and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/I7S/S_Table.v, SHA-256
   45b0ca6a30101753ed3c7c8a9ffd881a5498ae093a443afa3dcce6a7163533f6 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/I7S/S_Type.v, SHA-256
   1c266545cd24eb2946ce25c207d07d2d222cdea23cc7f1e8bbbf6de3539f36cf and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/I7U/Base.v, SHA-256
   376e582cc0edaea8e745c077376172f144691c98afa8dc6bb75d6085aa0b1c08 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/I7U/T_Fast2.v, SHA-256
   7f68eb3c187ccaf2ef46991d28c5118ac6e3ae9bb4630f5fd85a085cf7d930fe; items without data of
   asan_agrees_alloc_forced_only/I7S/Base.v, asan_agrees_alloc_forced_only/I7S/S_Table.v,
   asan_agrees_alloc_forced_only/I7S/S_Type.v, ubsan_agrees_alloc_forced_only/I7U/Base.v,
   ubsan_agrees_alloc_forced_only/I7U/T_Fast2.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: repeated definitions and lemmas left out; items that other files hold now left
   out; loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/Base_general.v,
   SHA-256 8e6f9f8cac83dc5c7f9ba09e691456b30004631a59166d19822dcdf14a9b9e52; with the module paths of this target. *)
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from I7S.Base (Base). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout LinuxProcessSem.Fs
  LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr
  Riscv.Decode Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require ZTac.

Module Base.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.EquivalenceDefinition.Equivalence LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem ZTac.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Fixpoint allb (f : Z -> bool) (i : Z) (n : nat) : bool :=
  match n with O => true | S n' => f i && allb f (i + 1) n' end.
Lemma allb_spec : forall f n i, allb f i n = true -> forall j, i <= j < i + Z.of_nat n -> f j = true.
Proof.
  intros f n. induction n as [|n IH]; intros i H j Hj; [lia|].
  cbn [allb] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec j i) as [->|Hne]; [exact H1|]. apply (IH (i + 1) H2). lia.
Qed.
End Base.
