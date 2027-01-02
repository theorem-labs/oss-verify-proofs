(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_alloc_meta.v (lines 1-1119), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 29 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.Ubsan, with offsets; 1 reference to a deleted
   copy re-pointed (rgrp_region_addr to grp_region_addr). *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require and Import lines load Link/W_Ubsan_P9b.v in the place of the removed
   PlainUT files that it replaces. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W9.v (lines 1-450), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 9 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.Ubsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: its Require and Import lines load Link/W_Ubsan_0a.v, W_Ubsan_P9a.v and
   W_Ubsan_P9b.v in the place of the removed PlainUT files that they replace. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_M1.v (lines 1-270), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 4 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.Ubsan. This change also drops from its Require
   sentence a module that this library deletes (no name of that module was used here). *)
(* Modified by Theorem Labs, 2026-12: its Require and Import lines load Link/W_Ubsan_0a.v in the place of the removed
   PlainUT files that it replaces. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_M2.v (lines 1-286), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 8 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.Ubsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: its Require and Import lines load Link/W_Ubsan_0a.v and W_Ubsan_P9a.v in the place
   of the removed PlainUT files that they replace. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_M3.v (lines 1-128), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 1 section lemma.
   Addresses of this build written as names of its symbol module, Symbols.Ubsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_M5D.v (lines 1-131), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 4 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.Ubsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_M5F.v (lines 1-196), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 6 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.Ubsan; the Require of RASlot_W19 removed, as
   another of its Requires already loads it (the Import of RASlot_W19 kept). *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_M5S.v (lines 1-309), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 3 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.Ubsan; the Requires of ASlot_M4, ASlot_M4P,
   ASlot_M5P and RASlot_W19 removed, as other Requires of this file already load them (the Imports of ASlot_M4,
   ASlot_M4P, ASlot_M5P and RASlot_W19 kept). *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_M4.v (lines 1-453), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires). Addresses of this build written as names of its symbol module, Symbols.Ubsan, with
   offsets; the Require of RASlot_W19 removed, as another of its Requires already loads it (the Import of RASlot_W19
   kept). *)
(* Modified by Theorem Labs, 2026-12: its Require and Import lines load Link/W_Ubsan_0a.v, W_Ubsan_1b.v and
   W_Ubsan_P9a.v in the place of the removed PlainUT files that they replace. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_M5.v (lines 1-126), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 1 section lemma.
   Addresses of this build written as names of its symbol module, Symbols.Ubsan, with offsets; the Require of
   RASlot_W12 removed, as another of its Requires already loads it (the Import of RASlot_W12 kept). *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_M6.v (lines 1-62), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 1 section lemma. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_alloc_slot.v (lines 1-36), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 2 section lemmas; the
   Require of RF_am_P removed, as another of its Requires already loads it (the Import of RF_am_P kept). *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_spec.v (lines 1-16), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; removed the Require of RF_malloc_core and RMallocTree, which it does not
   use; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof
   using lines that clear unused section variables on 1 section lemma; the Require of RF_am_P removed, as another of
   its Requires already loads it (the Import of RF_am_P kept). *)
(* Modified by Theorem Labs, 2026-12: the text after these lines is now that of
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_spec.v, sha256
   aae904faf3584a046a3f49dbea8ecf162f59e05b063690da178c4acee8048b39,
   moved to the UBSan build (each address is this build's, as a name of Symbols.Ubsan or as a number; the module paths
   Plain are PlainUT, and PlainU0 for the image, but Plain/RunDraw.v stays; the names W_Plain_<n> are W_Ubsan_<n>); in
   it, the module W_Ubsan_1c.RF_malloc_top holds the lemmas of the removed
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RF_malloc_top.v, sha256
   bd9ec625af8edc3a2a74bd0fad3b76750ea6c91acfccc6d6a74959b02b8bf14d,
   without rraw_malloc_bridge2, which nothing used; it loads Link/W_Ubsan_0a.v, W_Ubsan_1b.v, W_Ubsan_P9a.v and
   W_Ubsan_P9b.v. *)
(* Modified by Theorem Labs, 2026-12: 13 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; lines that got too
   long are broken; 8 comments are removed in the modules RF_alloc_meta (1), RASlot_W9 (1), RASlot_M1 (1), RASlot_M2
   (1), RASlot_M3 (1), RASlot_M5D (1), RASlot_M4 (1), RASlot_M5 (1); a new comment says what the modules hold; the
   proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RF_alloc_meta.v,
   sha256 3fbef3d0a62f6b551e6e96f634818422e7ee9b76d3f0ca0c34d01987c4be1312;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RASlot_W9.v,
   sha256 1dc3fa32360994601742983d27c12cd4390d2a86110ee95f5406407f94f16b4a;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RASlot_M1.v,
   sha256 3d0f304c2322289e7592b149aa84676a181b0a67af54c29dad9c9a4c2760e061;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RASlot_M2.v,
   sha256 d61a556bfcbac228b1ea4d736d7d26eab34b0bdce7267741dc8ae36ab83de430;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RASlot_M3.v,
   sha256 8dfb1c4fc06e9038c71ae6999249a58218fa4a1c8c2b8919243864d3c1df8697;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RASlot_M5D.v,
   sha256 9efa2e2907138cfea2bb296161c8774b593103776f7817a786d8da3f039404c3;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RASlot_M5F.v,
   sha256 f1379e256caac737ed78108a449c2d50ced455bb1926b1d308b5cd626c93779b;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RASlot_M5S.v,
   sha256 0656f31c4fac7825b496247b3e2f46aef3c0c4e2a09b18c08ca40c2bd3e0f788;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RASlot_M4.v,
   sha256 fd2412bdd6bab63f9fa82d05e62c21c1c0ad2dac26bc76b805ec2503a43bbe3d;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RASlot_M5.v,
   sha256 4a0e54fa9b22f833e3986ed74a01e36fd53510af86d2a6894293c4a2649147db;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RASlot_M6.v,
   sha256 f0759df5183e2f9afd1d5b2658262eb43a8ac64ab3c3c431360e14fbf879a572;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RF_alloc_slot.v,
   sha256 7a009c5618e72126befc86809ad275676f98ca36b829519af7d4c725a5b26170;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RF_malloc_spec.v,
   sha256 cd8cd1ae61c927f45d67bf4f886daebdc37e90cac5bbeec103fc86fafae54c35. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/UbsanAllocSlotAndMeta.v, SHA-256
   e70db58d2c77779580c19c5d54aaa6b27a166b7999f57e443adb491d10512d8b; items without data of
   asan_agrees_alloc_forced_only/PlainUT/UbsanAllocSlotAndMeta.v; names of files that are joined now; comments added or
   reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/UbsanAllocSlotAndMeta_facts2.v,
   SHA-256 0a8843c8d466b2447f5dc9008d9a1166f99795e64fb8269ab71bdfead00dd608; with the module paths of this target. *)
(* 2 modules: statements about the program's image that state no address, word or byte of it, from
   PlainUT.UbsanAllocSlotAndMeta (RASlot_M2, RF_malloc_top). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run LinuxProcessSem.Fs Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  MemAnd3More LiaTuning RunConst ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0 Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require MallocTree
  ProgDeps MallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT Require
  RMallocRepAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree
  MallocAnd3More
  StdioAnd5More KStepAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require driver_c_generalAnd3More.

Module RASlot_M2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning MallocTree MallocAnd3More.Malloc
  RMallocRepAnd2More.RMallocRep MallocRep driver_c_generalAnd3More.Malloc_fp_general.Malloc_fp RunConst Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section LEVEL.
Context {rc : runConstT}.
Variables (m : mem) (st0 st : mstate).
Hypothesis MR : rmrep st m.
Lemma rconc_meta_stable stE q : mrel st stE -> meta_slot st q -> conc stE q = conc st q.
Proof using rc m st MR. ltac2:(PinC.pin_clear [@rc; @m; @st; @MR]).
  intros REL (ar & arr & kk & Ha & Hk & ->). pose proof MR as (WF & _). pose proof WF as (_ & _ & _ & WA & _).
  destruct (WA ar arr Ha) as (r & Hr & _). destruct (mrel_regions _ _ REL _ _ Hr) as (r' & Hr' & _ & B' & _).
  unfold aadd. cbn [fst snd]. rewrite (conc_region stE (fst ar) _ r' Hr'), (conc_region st (fst ar) _ r Hr). lia.
Qed.
End LEVEL.
End RASlot_M2.

Module RF_malloc_top.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu ITree Lib.Nodes MemAnd3More.Exec PlainU0.PImg STree MallocAnd3More.Malloc
    StdioAnd5More.Monad KStepAnd2More.PState ProgDeps
  RMallocRepAnd2More.RMallocTree RunConst.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations ITree.Exc.
Local Open Scope Z_scope.
Import ZArithSel.
Section CANSEC1.
Context {rc : runConstT}.
Lemma rmembed_strel_follow {R1 R2} (RR : R1 -> R2 -> Prop) (t1 : MallocAnd3More.Malloc.M R1) (t2 :
  MallocAnd3More.Malloc.M R2) :
  strel RR t1 t2 ->
  forall s (Q1 : R1 -> PState -> machine_state -> Prop) ms,
  implM psegs (membed ATOP t1) s Q1 ms ->
  implM psegs (membed ATOP t2) s
        (fun r2 s' ms' => exists r1 ans, follow t1 ans = Some r1 /\ follow t2 ans = Some r2 /\ RR r1 r2 /\ Q1 r1 s' ms')
          ms.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  induction 1 as [r1 r2 Hr | e k1 k2 Hk IH]; intros s Q1 ms H.
  - cbn [membed] in *. unfold implM, mret in *. cbn in *. eapply evt_mono; [exact H|]. intros ms' H1.
    exists r1, []. cbn. auto.
  - cbn [membed] in *. unfold implM, mbind in *. unfold ebind in *.
    assert (UNR : forall A B (f : exc A -> itree node (exc B)) Qx msx,
              impl psegs (at_node psegs) (ITree.bind _ (Ret Unr) f) Qx msx = impl psegs (at_node psegs) (f Unr) Qx msx)
                by reflexivity.
    destruct e as [addr|addr len prot flags|addr len|addr len prot|p c h|w].
    5:{ cbn [ev_step] in *. unfold munr in *. cbn [ITree.bind] in *. exact H. }
    5:{ cbn [ev_step] in *. unfold munr in *. cbn [ITree.bind] in *. exact H. }
    all: eapply rimpl_bind_mono; [exact H|]; intros [|[z s']] ms' H1; cbn in H1 |- *; [exact H1|];
         eapply impl_epost_mono; [eapply IH; exact H1|];
         intros [r2' s2] ms2; cbn; intros (r1' & ans & F1 & F2 & HR & HQ);
         exists r1', (z :: ans); cbn; auto.
Qed.
End CANSEC1.
End RF_malloc_top.
