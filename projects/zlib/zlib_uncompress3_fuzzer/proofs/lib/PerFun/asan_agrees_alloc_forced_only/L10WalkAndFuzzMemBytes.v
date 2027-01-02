(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: byte_at and bytes_at moved here with their section's context, FuzzMem's Requires they use and its scopes, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FuzzMem.v (lines 5-7, 9-11, 15-16, 18-25, 234, 236: byte_at, bytes_at), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FuzzMemBytes.v, SHA-256
   7ea1f7c1f759bf7127721f783b2d53898ce2f2e60b079458416c8338aa243d3f and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/L10Walk.v, SHA-256
   d33780abf5a03247f298602a6bbe9f74c15813c10945811af1e4524d705e05a4; 2 files joined in one, each a module with its old
   name; only the target's name and the library's path; names of files that are joined now; one step lemma by its name
   in the joined file. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/L10WalkAndFuzzMemBytes.v, SHA-256
   e41653b1cb31c469602af5d5b631bacf3947ef7811fb75fa628eb006511ba701; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them L10WalkAndFuzzMemBytes.<module>:
   FuzzMemBytes, L10Walk. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec StoreOkAnd2More TraceLemmas_MmapAndAllocSim StreamSim WallSim
  WalkBasicsAndTraceLemmas_StepTac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmas_Writes.

Module FuzzMemBytes.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Section BYTES.
  Variable segs : list Segment.

  Definition byte_at (m : word -> option byte) (a : Z) : Z :=
    match rdn segs m (Z_to_bv 64 a) 1 with Some [b] => bv_unsigned b | _ => 0 end.

  Fixpoint bytes_at (m : word -> option byte) (a : Z) (n : nat) : list Z :=
    match n with
    | O => []
    | S n' => byte_at m a :: bytes_at m (a + 1) n'
    end.
End BYTES.

Arguments byte_at segs m a : simpl never.
End FuzzMemBytes.

Module L10Walk.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Import StoreOkAnd2More.StoreOk.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.ExitSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_MmapAndAllocSim.MmapSim.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.StreamSim
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WallSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_StepTac.DrainSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_StepTac.StepTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance Common.PropExec.fx0.

Fixpoint l10_wchain (m : word -> option byte) (ws : list (word * list byte)) : word -> option byte :=
  match ws with
  | nil => m
  | cons (a, bs) ws' => wbytes (l10_wchain m ws') a bs
  end.

Lemma l10_wchain_grows : forall ws m, mem_grows m (l10_wchain m ws).
Proof.
  induction ws as [|[a bs] ws IH]; intro m; cbn [l10_wchain];
    [ apply mem_grows_refl | eapply mem_grows_trans; [ apply IH | apply wbytes_grows ] ].
Qed.

Lemma l10_store_ok_wchain : forall segs n ws m a,
  store_ok segs m a n = true -> store_ok segs (l10_wchain m ws) a n = true.
Proof. intros segs n ws m a H. eapply store_ok_mono; [ apply l10_wchain_grows | exact H ]. Qed.

Ltac l10_reify M :=
  lazymatch M with
  | wbytes ?M' ?a ?bs =>
      let r := l10_reify M' in
      lazymatch r with (?b, ?ws) => constr:((b, @cons (word * list byte) (a, bs) ws)) end
  | _ => constr:((M, @nil (word * list byte)))
  end.

Ltac l10_peel :=
  lazymatch goal with
  | |- store_ok ?segs (wbytes ?M' ?a0 ?bs0) ?a ?n = true =>
      let r := l10_reify (wbytes M' a0 bs0) in
      lazymatch r with
      | (?b, ?ws) => change_no_check (store_ok segs (l10_wchain b ws) a n = true); apply l10_store_ok_wchain
      end
  | |- _ => idtac
  end.

Ltac l10_bind_final :=
  lazymatch goal with
  | |- msteps ?segs ?s ?fin =>
      tryif is_var fin then idtac
      else tryif has_evar fin then
        (let F := fresh "L10FIN" in pose (F := fin); change_no_check (msteps segs s F))
      else idtac
  | |- _ => idtac
  end.

Ltac l10_unbind_final :=
  lazymatch goal with
  | |- msteps ?segs ?s ?F =>
      tryif is_var F then
        (let b := eval cbv delta [F] in F in change_no_check (msteps segs s b); clear F)
      else idtac
  | |- _ => idtac
  end.

Ltac l10_mst_refl := l10_unbind_final; apply mst_refl.

Ltac l10_chain_step_kit :=
  first [ eapply mst_step
        | eapply tw_step
        | eapply twm_step
        | eapply WallSim.twt_step
        | eapply StreamSim.twr_step
        | eapply StreamSim.trd_step
        | eapply WallSim.twt_step
        | eapply WallSim.twe_step
        | eapply OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_StepTac.DrainSim.tout_step
        | eapply OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_StepTac.DrainSim.trd_step
        | eapply te_step ].

Ltac l10_chain_step := l10_bind_final; l10_chain_step_kit.
End L10Walk.
