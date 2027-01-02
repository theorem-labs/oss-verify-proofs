(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanMemset_code.v, SHA-256
   c2c9e7bf30ac391481d59cb399b62b0e032ca940328cdc2e395a08984ae758fd and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AFake_arep.v, SHA-256
   1e6c62c074d75d6a2ee4234c1c0a783a91d042700b14717fd47806aa86f63f9d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AResv.v, SHA-256
   836b24f7427dc6e1b53c2d04260f3f076019db784166815677b4b7333b35423a and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_asan_memcpy.v, SHA-256
   c6582317aeae2434118e52057b96102593250a2b99015c8f0fabe6b2d1d77915 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_asan_memset.v, SHA-256
   a631e11023c495903fbdd58b7277961f782caa47d8de20502bc44bbdc757c355 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/I7S/S_It4.v, SHA-256
   4a610cb1f1c38aa744f628e096a8bdf76d921aadd56b89ae4c7b786996fe5e90 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/I7S/S_U2C.v, SHA-256
   537ada9d802a72d6d63fd4b79a07ce5b331f5aa51b81c3009b95aaa8c9a17d48 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S7MemcpyC1.v, SHA-256
   c93e1b306275941a9fb07f158416d6fa3e9427ed8f00b257337c6e4fd05bfafc and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S7MemcpyC2.v, SHA-256
   d4c4af2f8abfd2446045b83acce407b96512cf7c57716bb617a051be7801ad23 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S7MemcpyC3.v, SHA-256
   73a6eb55736098f878e7b2ac98e27f4e7fc5124ecec8d6a7deb12af780eb8b9e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAGlue.v, SHA-256
   147b3ff2043497299070f64551710fe95a941de92322d35621bca84490b15c3b and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_table.v, SHA-256
   cc4212aaa853a221a3ebed7da56baedd280f7e4a8bd400bdd2ff259765a1f606 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_type.v, SHA-256
   4b30221e0cccd81103ade2dd3d04196dcf637769626c8ab42ef0e3b5e2eb90e6 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_epi.v, SHA-256
   5b1dbef82d20a8d79eec8d327277c13096c38506d353044552f90ea368cfed79 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_sub.v, SHA-256
   caa89760dfd9ae4d166837b67843fac13f15c0ebc648dae5da1ccfbe84a15eac and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2AIface.v, SHA-256
   ae8a486788b6936dee73a1d223472409e24d4a590d571415b32de06fc4244321 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/Inftrees.v, SHA-256
   a68c48c6c7f2b4c5f83c53eaf003cfb40d9922f3a016e28ecd7104a3695ca5cd and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/I7U/TBase.v, SHA-256
   c626eb9501efc5fe3a04376d2df4b35b5774eb7264390aafc055834a8c20251f and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/I7U/T_Entry.v, SHA-256
   eca68f65af9fff3bcfd083722b4d6ce42069b1ab89f1fedb9c35bc42a62c474e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U7MemcpyC2.v, SHA-256
   d8192b7170f8037462c62aa88dcd72dbe0c0e8692a82725d69c4197802254f9e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U7MemcpyC3.v, SHA-256
   480c1da3bc00094eff9cd1878abc52078eee7b7ac3de90d4e83d0eb5873914f0; items without data of
   asan_agrees_alloc_forced_only/AS/AsanMemset_code.v, asan_agrees_alloc_forced_only/AsanW/AFake_arep.v,
   asan_agrees_alloc_forced_only/AsanW/AResv.v, asan_agrees_alloc_forced_only/AsanW/I_asan_memcpy.v,
   asan_agrees_alloc_forced_only/AsanW/I_asan_memset.v, asan_agrees_alloc_forced_only/I7S/S_It4.v,
   asan_agrees_alloc_forced_only/I7S/S_U2C.v, asan_agrees_alloc_forced_only/S7MemcpyC1.v,
   asan_agrees_alloc_forced_only/S7MemcpyC2.v, asan_agrees_alloc_forced_only/S7MemcpyC3.v,
   asan_agrees_alloc_forced_only/U2A/InfAGlue.v, asan_agrees_alloc_forced_only/U2A/InfPure_table.v,
   asan_agrees_alloc_forced_only/U2A/InfPure_type.v, asan_agrees_alloc_forced_only/U2A/ItA_epi.v,
   asan_agrees_alloc_forced_only/U2A/ItA_sub.v, asan_agrees_alloc_forced_only/U2A/U2AIface.v,
   asan_agrees_alloc_forced_only/zspec/zmodel/Inftrees.v, ubsan_agrees_alloc_forced_only/I7U/TBase.v,
   ubsan_agrees_alloc_forced_only/I7U/T_Entry.v, ubsan_agrees_alloc_forced_only/U7MemcpyC2.v,
   ubsan_agrees_alloc_forced_only/U7MemcpyC3.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/Inftrees_general.v, SHA-256
   8c5c23ff26a995c2f03faf30fb6e622033560fad8e33086948305d2d6bfc57aa and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C8_2_general2And4More.v, SHA-256
   d995e1c91e250847b38df31eb4d6f8993f9cf8d9ac7022c0e872a8d073cef89d; 2 modules of those files joined in this one; items
   that other files hold now left out; loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/AsanMemset_code_generalAndC8_2_general2.v, SHA-256
   f930df7cdfd141c00d9190bcdcfa0c088fc40d4fa144c57e0e06ba1cd0df222e; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them
   AsanMemset_code_generalAndC8_2_general2.<module>: C8_2_general2, AsanMemset_code_general. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Logic.FunctionalExtensionality.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  EquivalenceDefinition.Equivalence LinuxProcessSem.StackLayout LinuxProcessSem.Fs LinuxProcessSem.Monad
  LinuxProcessSem.Specs.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IConj.

Module C8_2_general2.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from C8_2 (F_pop_arg). *)

Module F_pop_arg.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Definition T_PTR := 9%Z.
Local Open Scope Z_scope.
Definition T_INT := 10%Z.
Local Open Scope Z_scope.
Definition T_UINT := 11%Z.
Local Open Scope Z_scope.
Definition T_DBL := 25%Z.
End F_pop_arg.
End C8_2_general2.

Module AsanMemset_code_general.
(* 18 modules: definitions, lemmas and tactics that hold no data of the program, from
   asan_agrees_alloc_forced_only.AS.code_memcpyAnd2More.AsanMemset_code (AsanMemset_code); AsanW.AFake_arep
   (AFake_arep); AsanW.ARepInit_BAndAResv.AResv (AResv); I7S.S_It4 (S_It4); I7S.S_U2C (S_LeaveA);
   asan_agrees_alloc_forced_only.S7MemcpyMISAnd4More.S7MemcpyC1 (S7MemcpyC1);
   asan_agrees_alloc_forced_only.S7MemcpyMISAnd4More.S7MemcpyC2 (S7MemcpyC2);
   asan_agrees_alloc_forced_only.S7MemcpyMISAnd4More.S7MemcpyC3 (S7MemcpyC3); InfAGlue (InfAGlue); InfPure_table
   (InfPure_table); InfPure_type (InfPure_type); ItA_epi (ItA_epi); ItA_sub (ItA_sub);
   asan_agrees_alloc_forced_only.U2A.U2IfaceAnd2More.U2AIface (U2AIface);
   ubsan_agrees_alloc_forced_only.I7U.BaseAndClDefs.TBase (TBase); ubsan_agrees_alloc_forced_only.I7U.T_Entry (T_Entry);
   ubsan_agrees_alloc_forced_only.U7MemcpyMISAnd4More.U7MemcpyC2 (U7MemcpyC2);
   ubsan_agrees_alloc_forced_only.U7MemcpyMISAnd4More.U7MemcpyC3 (U7MemcpyC3). *)

Module AsanMemset_code.
Import Stdlib.ZArith.ZArith LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope bv_scope.
Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.
End AsanMemset_code.

Module AFake_arep.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition SM_STACK : Z := 4096.
End AFake_arep.

Module AResv.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Ltac inled := cbn; repeat (first [left; reflexivity | right]).
End AResv.

Module S_It4.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.EquivalenceDefinition.Equivalence LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Lemma lxor1_b2z : forall b, Z.lxor (Z.b2z b) 1 = Z.b2z (negb b).
Proof using. destruct b; reflexivity. Qed.
End S_It4.

Module S_LeaveA.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.EquivalenceDefinition.Equivalence LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition hideP (P : Prop) : Prop := P.
End S_LeaveA.

Module S7MemcpyC1.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac m24_with mem0 dst src n bs HOK merge_s24 := eapply (merge_s24 _ _ _ _ _ HOK); [reflexivity | lia | lia | lia |
  lia].
End S7MemcpyC1.

Module S7MemcpyC2.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac m16_with mem0 dst src n bs HOK merge_s16 := eapply (merge_s16 _ _ _ _ _ HOK); [reflexivity | lia | lia | lia |
  lia].
End S7MemcpyC2.

Module S7MemcpyC3.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac m8_with mem0 dst src n bs HOK merge_s8 := eapply (merge_s8 _ _ _ _ _ HOK); [reflexivity | lia | lia | lia | lia].
End S7MemcpyC3.

Module InfAGlue.
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.
Lemma land7 : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
End InfAGlue.

Module InfPure_table.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Lemma land31_mod : forall h, 0 <= h -> Z.land h 31 = h mod 32.
Proof. intros. change 31 with (Z.ones 5). rewrite Z.land_ones by lia. reflexivity. Qed.
End InfPure_table.

Module InfPure_type.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Lemma pow2_le_40 : forall b, 0 <= b <= 40 -> 2 ^ b <= 2 ^ 40.
Proof. intros. apply Z.pow_le_mono_r; lia. Qed.
End InfPure_type.

Module ItA_epi.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import Stdlib.Logic.FunctionalExtensionality.
Definition bx (P : Prop) : Prop := P.
End ItA_epi.

Module ItA_sub.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Lemma lxor1_b2z : forall b, Z.lxor (Z.b2z b) 1 = Z.b2z (negb b).
  Proof. destruct b; reflexivity. Qed.
End ItA_sub.

Module U2AIface.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu
  LinuxProcessSemantics.Riscv.Sem.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition SM_STACK : Z := 4096.
End U2AIface.

Module TBase.
Import IConj Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.EquivalenceDefinition.Equivalence LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Ltac open_kmem_general H := let STD := ident:(STD) in let SAT := ident:(SAT) in let SRET := ident:(SRET) in let SLO :=
  ident:(SLO) in let Hlens := ident:(Hlens) in let Hcodes := ident:(Hcodes) in let HP0 := ident:(HP0) in let SBK :=
  ident:(SBK) in (first [ dand H as (STD & SAT & SRET & SLO & Hlens & Hcodes & HP0 & SBK)
        |
          let S := fresh "SBK" in dand H as (STD & SAT & SRET & SLO & Hlens & Hcodes & HP0 & S) ]).
End TBase.

Module T_Entry.
Import IConj Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.EquivalenceDefinition.Equivalence LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Ltac open_emem_general H := let ROM := ident:(ROM) in let Wstk := ident:(Wstk) in let Wp := ident:(Wp) in let Wob :=
  ident:(Wob) in let Ww := ident:(Ww) in let CST := ident:(CST) in let HK := ident:(HK) in let Hin := ident:(Hin) in let
  SAT := ident:(SAT) in let STRM := ident:(STRM) in let Hlens := ident:(Hlens) in let Hcodes := ident:(Hcodes) in let
  SBK := ident:(SBK) in (first [ dand H as (ROM & Wstk & Wp & Wob & Ww & CST & HK & Hin & SAT & STRM & Hlens & Hcodes &
  SBK)
        | let S := fresh "SBK" in dand H as (ROM & Wstk & Wp & Wob & Ww & CST & HK & Hin & SAT & STRM & Hlens & Hcodes & S) ]).
End T_Entry.

Module U7MemcpyC2.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac m16_with mem0 dst src n bs HOK merge_s16 := eapply (merge_s16 _ _ _ _ _ HOK); [reflexivity | lia | lia | lia |
  lia].
End U7MemcpyC2.

Module U7MemcpyC3.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac m8_with mem0 dst src n bs HOK merge_s8 := eapply (merge_s8 _ _ _ _ _ HOK); [reflexivity | lia | lia | lia | lia].
End U7MemcpyC3.
End AsanMemset_code_general.
