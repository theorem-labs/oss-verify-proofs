(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import Direct Null.
Open Scope Z_scope.

Definition below_only a := match a with Adler32 => true | Crc32 => false end.
Definition with_constants L img := Build_layout (segments L) (entry L) (depth L) img.

Section Link.
Context {fx : FPState}.
Definition image L a w := abi_for (L a w) w (below_only a).

End Link.

Ltac connect proof :=
  apply lift_for; [vm_compute; discriminate|];
  intros r m ro ret top a p v len R1 Ret R2 R10 R11 R12 V E A P B S Ok D Img Read;
  change (v = len) in E; subst len;
  exact (proof r m ro ret top a p v R1 Ret R2 R10 R11 R12 A P (proj1 V) B S Ok D Img Read).

Ltac unpack proof :=
  intros r m ro ret top a p len R1 Ret R2 R10 R11 R12 A P N B S Ok D Img Read;
  destruct (lower_for _ Wide _ _ proof r m ro ret top a p len len
    R1 Ret R2 R10 R11 R12 ltac:(lia) eq_refl A P B S Ok D Img Read) as (r' & n & Run & Val & Keep & Mod & _);
  exists r', n; exact (conj Run (conj Val (conj Keep Mod))).

Ltac unpack_narrow proof :=
  intros r m ro ret top a p v len R1 Ret R2 R10 R11 R12 V E A P B S Ok D Img Read;
  destruct (lower_for _ Narrow _ _ proof r m ro ret top a p v len
    R1 Ret R2 R10 R11 R12 V E A P B S Ok D Img Read) as (r' & n & Run & Val & Keep & Mod & _);
  exists r', n; exact (conj Run (conj Val (conj Keep Mod))).
