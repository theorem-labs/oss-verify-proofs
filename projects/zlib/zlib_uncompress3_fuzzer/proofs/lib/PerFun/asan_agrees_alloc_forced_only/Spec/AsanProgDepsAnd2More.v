(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Adapter.v, SHA-256
   461d48d81a31b835bce22ff4b1253a87540f42d1ad4973989a279f6f551377ab and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ProgA.v, SHA-256
   30a4eaa0b1f56336205637e1b8f9d17bcd0a618dd0e9991e40ca431122c6ef95 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanProgDeps.v, SHA-256
   93ac889413b2bf709728485613265cc8ca6faa15dd999224a1b1e4252b5890f6; 3 files joined in one, each a module with its old
   name; only the library's path; names of files that are joined now; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanProgDepsAnd2More.v, SHA-256
   09aff395c8116857f3ebe6b06f297722083812d46aca07202082d4ffcea727ca; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them AsanProgDepsAnd2More.<module>: Adapter,
   ProgA, AsanProgDeps. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  MachineSteps_MStateAndPropExec Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  ClientAndClientDecide Harness STree AsanCtrl AsanEmbed ProgramModel AsanCtrl_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module Adapter.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes.
Import Prelim StdioAnd5More.Monad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope mspec_scope.

Section Adapter.
Context {St ptr : Type}.
Variable drv_malloc : Z -> M St (option ptr).
Variable drv_free : ptr -> M St unit.
Variable fuzz_one : list Z -> M St Z.
Variable emit : Z -> M St unit.

Fixpoint run_calls (n : nat) (payload : list Z) (rc : Z) : M St Z :=
  match n with
  | O => mret rc
  | S n' => rc' <- fuzz_one payload ;; emit rc' ;;; run_calls n' payload rc'
  end.

Definition target_run (cfg : Z) (payload : list Z) : M St Z :=
  let calls := 1 + Z.land cfg 3 in
  let payload_len := zlength payload in
  a <- (if payload_len =? 0 then mret (Some None)
        else r <- drv_malloc payload_len ;;
             mret (match r with None => None | Some p => Some (Some p) end)) ;;
  match a with
  | None => mret 2
  | Some owned =>
      rc <- run_calls (Z.to_nat calls) payload 0 ;;
      (match owned with Some p => drv_free p | None => mret tt end) ;;;
      mret (if rc =? 0 then 0 else 1)
  end.

Definition target_alloc_init (bitmap : Z) : M St unit := mret tt.
Definition target_alloc_count : M St Z := mret 0.

End Adapter.
End Adapter.

Module ProgA.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.MState.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio ClientAndClientDecide.Client
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness
  AsanProgDepsAnd2More.Adapter StdioAnd5More.Driver.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Record AAlloc : Type := mkAAlloc {
  ASt : Type;
  aptr : Type;
  amalloc : Z -> StdioAnd5More.Monad.M ASt (option aptr);
  afree : aptr -> StdioAnd5More.Monad.M ASt unit;
  aannot : aptr -> Z -> Z -> Z -> StdioAnd5More.Monad.M ASt unit;
  aptr_addr : ASt -> aptr -> Z;
  a_so : ASt -> stdout_st;
  a_set_so : stdout_st -> ASt -> ASt
}.


Section ProgA.
Variable A : AAlloc.
Local Notation MA := (StdioAnd5More.Monad.M (ASt A)).

Definition ioA : IOStyle (ASt A) := io_S (a_so A) (a_set_so A).

Definition alloc_initA : Z -> MA unit := AsanProgDepsAnd2More.Adapter.target_alloc_init.
Definition alloc_countA : MA Z := AsanProgDepsAnd2More.Adapter.target_alloc_count.

End ProgA.
End ProgA.

Module AsanProgDeps.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim StdioAnd5More.Monad STree StdioAnd5More.Stdio
  AsanCtrl
  AsanEmbed ProgramModel.Harness ProgramModel.Adapter StdioAnd5More.Driver ProgA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Record APS := mkAPS {
  aps_m  : astate;
  aps_so : stdout_st;
  aps_resv : list (Z * Z);
  aps_atop : Z
}.
Definition aset_m (v : astate) (s : APS) : APS := mkAPS v (aps_so s) (aps_resv s) (aps_atop s).
Definition aset_so (v : stdout_st) (s : APS) : APS := mkAPS (aps_m s) v (aps_resv s) (aps_atop s).

Definition aps_init (space_beg ptr_array : Z) (resv : list (Z * Z)) (atop : Z) : APS :=
  mkAPS (ainit space_beg ptr_array) stdout_init resv atop.

Local Notation MA := (StdioAnd5More.Monad.M APS) (only parsing).

Definition alift {R} (t : AM R) : MA R :=
  fun s => ebind (aembed (aps_atop s) t) (fun r => Ret (Ok (r, s))).

Definition amalloc_M (n : Z) : MA (option AsanCtrl.aptr) :=
  s <- mget ;;
  x <- alift (AsanCtrl_data.AsanCtrl.amalloc (aps_atop s) (aps_resv s) (aps_m s) n) ;;
  mupd (aset_m (fst x)) ;;;
  mret (snd x).

Definition afree_M (p : AsanCtrl.aptr) : MA unit :=
  s <- mget ;;
  st' <- alift (AsanCtrl.afree (aps_m s) (Some p)) ;;
  mupd (aset_m st').

Definition aannot_M (p : AsanCtrl.aptr) (cap old new : Z) : MA unit :=
  s <- mget ;;
  st' <- alift (aannotate (aps_m s) p cap old new) ;;
  mupd (aset_m st').

Definition aptr_addr_M (s : APS) (p : AsanCtrl.aptr) : Z := AsanCtrl.aptr_addr (aps_m s) p.

Definition AAllocAsan : AAlloc :=
  mkAAlloc APS AsanCtrl.aptr amalloc_M afree_M aannot_M aptr_addr_M aps_so aset_so.

Lemma aps_get_set : forall v s, aps_so (aset_so v s) = v. Proof. reflexivity. Qed.
Lemma aps_set_set : forall v w s, aset_so v (aset_so w s) = aset_so v s. Proof. reflexivity. Qed.
Lemma aps_set_get : forall s, aset_so (aps_so s) s = s. Proof. intros [m so rv tp]; reflexivity. Qed.
Lemma aps_addr_so : forall v s p, aptr_addr_M (aset_so v s) p = aptr_addr_M s p. Proof. reflexivity. Qed.
End AsanProgDeps.
