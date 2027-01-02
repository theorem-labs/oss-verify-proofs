(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit Require PropExec StreamSimAnd8More
  RefMemcpyLib FuzzMem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec StreamSimAnd8More.CatExec
  StreamSimAnd8More.SeqExec StreamSimAnd8More.StoreOk StreamSimAnd8More.Hoare StreamSimAnd8More.Frame
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.RefMemcpyLib
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.FuzzMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.Lib Require MemAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Framework Require ProtectedAnd6More.
Import ProtectedAnd6More.Spatial ProtectedAnd6More.Scalar.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Checksum Require Direct.
Open Scope Z_scope.


Module D.
Import Direct.
Section Call.
Context {fx : FPState} (L : layout).
Definition valid s :=
  getr (regs s) 1 = ra s /\ ret_ok (ra s) /\ getr (regs s) 2 = Z_to_bv 64 (sp s) /\
  0 <= depth L /\ depth L <= sp s < 2^64 /\
  store_ok (segments L) (ram s) (Z_to_bv 64 (sp s-depth L)) (Z.to_nat (depth L)) = true.

Definition image {Q} (args : call -> Q -> Prop) :=
  ProtectedAnd6More.Scalar.abi ram (writes L) valid (returned L) args.

Lemma frame s r n : valid s -> returned L s r n -> modifies (writes L s) (ram s) n.
Proof.
  intros (_ & _ & _ & Nonneg & [B U] & _) (ret & _ & _ & _ & Mod) x X.
  apply (proj1 Mod). split; [|exact I]. unfold in_rng.
  unfold writes in X. fold (MemAnd2More.Mem.wa (sp s - depth L)).
  rewrite MemAnd2More.Mem.wa_unsigned by lia. lia.
Qed.
End Call.
End D.
