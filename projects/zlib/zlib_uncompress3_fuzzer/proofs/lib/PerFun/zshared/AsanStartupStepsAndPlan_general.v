(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 1 section lemma. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); one copy each of XB0 and XE0 (from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartup.v) moved here; the other copies
   are deleted; the Requires of AgentNodes and Gap04 removed, as other Requires of this file already load them (the
   Imports of AgentNodes and Gap04 kept). *)
(* Modified by Theorem Labs, 2026-12: its redefinition of zify_convert_to_euclidean_division_equations_flag made
   Local; 1 Local redefinition of a tactic from Stdlib's Zify, so its proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: node_mmap2_sound finds the case of the protection and flags with the new local
   tactic flag_arm instead of tauto, and mmap_null_sound1 first rewrites the filter of mmap_null to its plain form
   (kn_grant_filterM_eq); 1 comment is new. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 5 section lemmas; one copy each of XN0 (from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartup.v) and holes_only (from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanBoot.v) moved here; the other copies
   are deleted. *)
(* Modified by Theorem Labs, 2026-12: 1 Local redefinition of a tactic from Stdlib's Zify, so its
   proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 3 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: its redefinition of
   zify_convert_to_euclidean_division_equations_flag made Local. *)
(* Modified by Theorem Labs, 2026-12: 5 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; comments that gave
   a merged file's path give its new place; lines that got too long are broken; 5 comments are reworded in the modules
   AsanNodesMmA (4), AsanNodesMaxVA (1); a new comment says what the modules hold; the proofs are the sources' own; the
   sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanNodesIface.v,
   sha256 ca2c8e30ed90026b1f3907811c6a0cbd44a521ccb87d9bb79441605d87adb2ab;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanNodesMmA.v,
   sha256 5ac1e822f9732f74fb6499a06414ec56ee0a98eb312f6eaedd2a58a622aef117;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanNodesWJoin.v,
   sha256 e2dcf9c5c91ae1ea8e0132321bbc17980505571a324b00c554fda093eb95f06a;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanPlanSound2.v,
   sha256 e8d2076c520362496de267632ab457037d285169604f8a36b398cfee8299e3bf;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanNodesMaxVA.v,
   sha256 818257e38738e65831fdae4c87aaa16835717c374862f8bc1a5344ae782b4e16. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartupStepsAndPlan.v, SHA-256
   a7983e23e8819ebb739d3d4313a3df667ba59929964eab8207ca8b498d73e73a; items without data of
   asan_agrees_alloc_forced_only/AS/AsanStartupStepsAndPlan.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: one definition that nothing uses left out; loads and names of other files brought
   up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/AsanStartupStepsAndPlan_general.v, SHA-256
   0bc60b2667c87fcfae7ca42e24389170315fbb540b0c34e6edc93a2a33ee6e6f; with the module paths of this target. *)
(* 3 modules: definitions, lemmas and tactics that hold no data of the program, from AsanStartupStepsAndPlan
   (AsanNodesMmA, AsanNodesWJoin, AsanNodesMaxVA). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Logic.FunctionalExtensionality.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout LinuxProcessSem.Fs
  LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run LinuxProcessSem.Sys.Mm.Mmap
  LinuxProcessSem.Sys.Mm.Mprotect Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AxSymExec3And3More
  AsanPlanCore AsanPlan AsanNodesMmLib.

Module AsanNodesMmA.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Logic.FunctionalExtensionality LinuxProcessSemantics.EquivalenceDefinition.Equivalence
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap
  LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mprotect LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC
  LinuxProcessSemantics.Riscv.Sem AsanNodesMmLib.
Unset Lia Cache.
Local Existing Instance AxSymExec3And3More.AsanAcct.asanreflect_fx.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import AxSymExec3And3More.AxSymExec3.AX2 AsanPlan.AP.
Lemma some_inj12 : forall {T : Type} (a b : T), Some a = Some b -> a = b.
Proof. intros T a b H. injection H. auto. Qed.
Definition slarm_of (arm : fixed_in_arm) : slarm := match arm with ArmE => SlE | ArmF => SlF | ArmG => SlG end.
Definition XB0 (id : nat) (args : list expr) (cs : acs) : option (acs * acs) := None.
Definition XE0 (id : nat) (args : list expr) (cs : acs) : option (Z * list spiece * acs) := None.
End AsanNodesMmA.

Module AsanNodesWJoin.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Unset Lia Cache.
Local Existing Instance AxSymExec3And3More.AsanAcct.asanreflect_fx.
Import Stdlib.Lists.List.ListNotations AxSymExec3And3More.AxSymExec3.AX2 AsanPlan.AP.
Local Open Scope Z_scope.
Fixpoint holes_only (s : shape) : bool :=
  match s with
  | SHole _ => true
  | SCase _ _ a b => holes_only a && holes_only b
  | SAlt2 a b => holes_only a && holes_only b
  | _ => false
  end.
Section NodesWJoin.
Variable nx0 : nat.
Definition node_brkvar (cs : acs) : option acs :=
    let k := kn cs in let b := a_brk cs in
    match xlo k b, xhi k b with
    | Some lo, Some hi =>
        if (fresh_ok nx0 cs && page_aligned k b && Z.leb 0 lo && Z.ltb hi two64)%bool then
          let v := nxt cs in let nb := escale 4096 (EVar v) in
          let ss := a_ss cs in
          Some (ACS (mk_ss (s_pc ss) (s_regs ss) (KRange (EVar v) ((lo + 4095) / 4096) (hi / 4096) :: KRange (esub nb b) 0 0 :: s_know ss) (S v))
                    (a_maps cs) (a_totsz cs) (a_ylo cs) (a_eager cs) (a_vis cs) (a_ghost cs) (a_abytes cs) nb (a_fd cs) (a_tidset cs))
        else None
    | _, _ => None
    end.
End NodesWJoin.
End AsanNodesWJoin.

Module AsanNodesMaxVA.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Unset Lia Cache.
Local Existing Instance AxSymExec3And3More.AsanAcct.asanreflect_fx.
Import Stdlib.Lists.List.ListNotations AxSymExec3And3More.AxSymExec3.AX2 AsanPlan.AP.
Local Open Scope Z_scope.
Lemma set_reg_unfold12 : forall (cs : acs) n e,
  set_reg cs n e = with_ss cs (mk_ss (s_pc (a_ss cs)) (sr_upd (s_regs (a_ss cs)) n e) (s_know (a_ss cs)) (s_next (a_ss cs))).
Proof. reflexivity. Qed.
Lemma set_reg_with_ss12 : forall (cs : acs) s n e,
  set_reg (with_ss cs s) n e = with_ss cs (mk_ss (s_pc s) (sr_upd (s_regs s) n e) (s_know s) (s_next s)).
Proof. reflexivity. Qed.
Lemma set_pc_with_ss12 : forall (cs : acs) s p,
  set_pc (with_ss cs s) p = with_ss cs (mk_ss p (s_regs s) (s_know s) (s_next s)).
Proof. reflexivity. Qed.
End AsanNodesMaxVA.
