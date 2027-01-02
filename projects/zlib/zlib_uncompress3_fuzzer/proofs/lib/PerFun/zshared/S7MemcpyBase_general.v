(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S7MemcpyBase.v, SHA-256
   b7741188096ab5ea024367305b7201445a8d8f370f5a83439185ba0983b26c32 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S7MemcpyMIS.v, SHA-256
   f283ebe55d69c3460bdc6011c1d4f8b38393183db5d69e75031e9f7493c4c12d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S7LibStmt.v, SHA-256
   75c368f903412f785eb1e51937d43dd094aa1c3aaadcc4b503b21c547c6a3583 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/I7S/S_TopI.v, SHA-256
   1c0b05d183210ebe2fe8b82ace342db7c8c1b29dee5cff2bba03927659d442b9 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U7LibStmt.v, SHA-256
   cf14f5f098129ff88bdfeb6459d65124cf1666e6b0b922baa5a065bbf00a3e47 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/I7U/T_Top.v, SHA-256
   09bb590d2978933f71ea2af259cb7220181a8ec24e1b349f23f2b4445d62871e; items without data of
   asan_agrees_alloc_forced_only/S7MemcpyBase.v, asan_agrees_alloc_forced_only/S7MemcpyMIS.v,
   asan_agrees_alloc_forced_only/S7LibStmt.v, asan_agrees_alloc_forced_only/I7S/S_TopI.v,
   ubsan_agrees_alloc_forced_only/U7LibStmt.v, ubsan_agrees_alloc_forced_only/I7U/T_Top.v; names of files that are
   joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/S7MemcpyBase_general.v, SHA-256
   4927b2d88eea465e9a6f2fca474fc470e038fcd8039658abd2d4601d50c12928; with the module paths of this target. *)
(* 6 modules: definitions, lemmas and tactics that hold no data of the program, from
   asan_agrees_alloc_forced_only.S7MemcpyBase (S7MemcpyBase);
   asan_agrees_alloc_forced_only.S7MemcpyMISAnd4More.S7MemcpyMIS (S7MemcpyAL); asan_agrees_alloc_forced_only.S7LibStmt
   (S7LibStmt); I7S.S_TopI (S_Top); ubsan_agrees_alloc_forced_only.U7LibStmt (U7LibStmt);
   ubsan_agrees_alloc_forced_only.I7U.T_Top (T_Top). *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool NArith.NArith.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC LinuxProcessSem.State Riscv.Sem
  EquivalenceDefinition.Equivalence LinuxProcessSem.StackLayout LinuxProcessSem.Fs LinuxProcessSem.Monad
  LinuxProcessSem.Specs LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IConj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require PropExec.

Module S7MemcpyBase.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC
  Common.PropExec LiaFast.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac rwH :=
  repeat match goal with
         | H : getr ?rg ?i = _ |- context [getr ?rg ?i] => rewrite !H
         end.
Lemma u_andi : forall (x : word) imm, (0 <= imm < 2 ^ 64)%Z ->
  bv_unsigned (v_andi x imm) = Z.land (bv_unsigned x) imm.
Proof.
  intros x imm Hi. unfold v_andi. rewrite Z_to_bv_unsigned.
  replace (bv_wrap 64 imm) with imm by (symmetry; apply bv_wrap_small; change (bv_modulus 64) with (2^64)%Z; lia).
  apply bv_wrap_small. change (bv_modulus 64) with (2^64)%Z. apply Z_land_range; [apply u64_range|lia].
Qed.
Lemma land_3 : forall a, (0 <= a)%Z -> Z.land a 3 = (a mod 4)%Z.
Proof. intros a Ha. change 3%Z with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.
Section MC.
Variable mem0 : word -> option byte.
Variables dst src : word.
Variable bs : list byte.
Definition memk (k : Z) : word -> option byte := wbytes mem0 dst (firstn (Z.to_nat k) bs).
Definition b_ (j : Z) : byte := nth (Z.to_nat j) bs (Z_to_bv 8 0).
End MC.
End S7MemcpyBase.

Module S7MemcpyAL.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC
  Common.PropExec AsanTraceLemmas_Writes.CatSim Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac mk_at_with mem0 dst bs kk := match goal with |- msteps _ (mkst _ _ ((S7MemcpyBase.memk mem0 dst bs) ?a) _) _ =>
                     first [constr_eq a kk | replace ((S7MemcpyBase.memk mem0 dst bs) a) with ((S7MemcpyBase.memk mem0
                       dst bs) kk) by (f_equal; lia)] end.
Ltac mk_eq_with mem0 dst bs := match goal with |- context [mkst _ _ ((S7MemcpyBase.memk mem0 dst bs) ?a) _] =>
                  match goal with |- msteps _ _ (mkst _ _ ((S7MemcpyBase.memk mem0 dst bs) ?b) _) => replace
                    ((S7MemcpyBase.memk mem0 dst bs) a) with ((S7MemcpyBase.memk mem0 dst bs) b) by (f_equal; lia) end
                    end.
End S7MemcpyAL.

Module S7LibStmt.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LiaFast.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition S7_BUF_N  : Z := 0x40000.
Definition S7_INFL_N : Z := 7176.
Definition S7_FRA    : Z := 1024.
End S7LibStmt.

Module S_Top.
Import IConj Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.EquivalenceDefinition.Equivalence LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem S7LibStmt Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Ltac open_layout_with S7_BUF S7_RO_LO S7_RO_HI S7_IMG_TOP LAY := let Hu0 := ident:(Hu0) in let Hu1 := ident:(Hu1) in let
  Hzimg := ident:(Hzimg) in let Hp1 := ident:(Hp1) in let Spob := ident:(Spob) in let Hqn := ident:(Hqn) in let Sobq :=
  ident:(Sobq) in let Spq := ident:(Spq) in let ROMH := ident:(ROMH) in let STK := ident:(STK) in let STP := ident:(STP)
  in let Sprom := ident:(Sprom) in let Sqrom := ident:(Sqrom) in (dand LAY as (Hua & Hu0 & Hu1 & Hzimg & Hpa & Hp0 & Hp1
  & Spob & Hn & Hq1 & Hqn & Sobq & Spq & RD & ROMH & STK & STP & Sprom & Sqrom);
  cbv [S7_FRA S7_INFL_N S7_BUF S7_BUF_N S7_RO_LO S7_RO_HI S7_IMG_TOP] in Hu0, Hu1, Hzimg, Hp1, Spob, Hqn, Sobq, Spq, ROMH, STK, STP, Sprom, Sqrom).
End S_Top.

Module U7LibStmt.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LiaFast.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition U7_BUF_N  : Z := 0x40000.
Definition U7_INFL_N : Z := 7176.
Definition U7_FRA    : Z := 1024.
End U7LibStmt.

Module T_Top.
Import IConj Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.EquivalenceDefinition.Equivalence LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem U7LibStmt Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Ltac open_layout_with U7_BUF U7_RO_LO U7_RO_HI U7_IMG_TOP LAY := let Hu0 := ident:(Hu0) in let Hu1 := ident:(Hu1) in let
  Hzimg := ident:(Hzimg) in let Hp1 := ident:(Hp1) in let Spob := ident:(Spob) in let Hqn := ident:(Hqn) in let Sobq :=
  ident:(Sobq) in let Spq := ident:(Spq) in let ROMH := ident:(ROMH) in let STK := ident:(STK) in let STP := ident:(STP)
  in let Sprom := ident:(Sprom) in let Sqrom := ident:(Sqrom) in (dand LAY as (Hua & Hu0 & Hu1 & Hzimg & Hpa & Hp0 & Hp1
  & Spob & Hn & Hq1 & Hqn & Sobq & Spq & RD & ROMH & STK & STP & Sprom & Sqrom);
  cbv [U7_FRA U7_INFL_N U7_BUF U7_BUF_N U7_RO_LO U7_RO_HI U7_IMG_TOP] in Hu0, Hu1, Hzimg, Hp1, Spob, Hqn, Sobq, Spq, ROMH, STK, STP, Sprom, Sqrom).
End T_Top.
