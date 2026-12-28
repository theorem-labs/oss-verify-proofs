(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/ACej.v (lemma part as in proofs/libreac/fuzz_grant/lib/A/ACej.v), with its module paths changed; the call contexts and allocation traces are libreac/fuzz_scene's, read from fuzz_scene.asan (sha256 pinned in projects/libreac/fuzz_scene/harness.yaml) by pg-core/reloc/gen_traces.py: the calls of the malloc and free wrappers' 4-byte jumps (0x54d18 __interceptor_trampoline_malloc, 0x54d14 __interceptor_trampoline_free) in main, target_run and LLVMFuzzerTestOneInput, the only functions that call them (12 call sites), each trace closed under prefixes (20 traces). First entry = the pc each interceptor records, the return address of its LONG-branch GetCurrentPc call: malloc 0x54fb4 = ___interceptor_malloc 0x54eec + 0xc8 (the call at 0x54fb0, reached by `bltu 2, GetMallocContextSize()` at 0x54f4c), free 0x54e54 = ___interceptor_free 0x54d1c + 0x138 (call 0x54e50, branch 0x54e1c) (cgif_file: 0x52bcc / 0x52a6c at the same offsets); the long branch is taken because scene's malloc_context_size is 30 (a working note, not in this delivery, a Theorem Labs lane, static on the pinned originals; and a Theorem Labs lane's hsform.py mcs gate, 30 in all 10 collected hand-off states, a Theorem Labs lane 2026-10-29 00:00Z). LLVMFuzzerTestOneInput keeps its frame pointer, so the unwinder continues to 0x82774, the return address of target_run's call of it at 0x82770. Cross-check: a working note, not in this delivery measures the same 12 program traces (prefix-closed 20); its count 13 (22) adds one runtime trace from __asan_register_globals, which cgif_file's universe (190 traces, interceptor pcs only) does not list either. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_scene/lib/A/ACej.v (the lemma part, which names no address), with its module paths changed; the call contexts and allocation traces are reac-pw/fuzz_rate's own, read from fuzz_rate.asan (sha256 22bc8613d780c9a99353dc86368f9401311ef5c8358882651217836298529b6a; symbols from its unstripped twin 0d508f2c65c249840b6c8fe3c1960824f2548b175c23583632f06bb7956458c3) by pg-reloc/gen_traces.py (sha256 a78026af1ae206cc68df7256ad677ca595768d16ceedd89936dd82bd9ee7c80d): the calls of the allocation wrappers' 4-byte jumps (0x52bb4 __interceptor_trampoline_malloc, 0x52bb0 __interceptor_trampoline_free) in main, target_run and LLVMFuzzerTestOneInput (12 call sites), each trace closed under prefixes (20 traces); the one other caller, libunwind's DwarfFDECache::add (0x85f6c), runs only on the unwinder's cache path and is excluded (--exclude), as on fuzz_grant and fuzz_role. First entry = the pc each interceptor records, the return address of its GetCurrentPc call (malloc 0x52e50, free 0x52cf0, both checked on the pin: the jal at 0x52e4c / 0x52cec reaches 0x730b8); the frame walk continues past LLVMFuzzerTestOneInput to 0x80610, the return address of target_run's call of it (jal at 0x8060c). *)
(* Modified by Theorem Labs, 2026-10: proofs/reac-pw/fuzz_rate/lib/A/ACej.v, regenerated for reac-pw/fuzz_rate's asan-ubsan image (image B): the lemma part is lib/A/ACej.v's, unchanged; the call contexts and allocation traces are image B's own, read from fuzz_rate.asan-ubsan (sha256 c30584a7214902c43e35abebe35194418b7fdefacb6e7ed16fe0492228ec1d14; symbols from its unstripped twin a1e5fa55ae27e657ea2719297ec4c037110f10fa9047c3ea7bb6ea7fcb358cb1) by pg-reloc/gen_traces.py (sha256 a78026af1ae206cc68df7256ad677ca595768d16ceedd89936dd82bd9ee7c80d) with --ipc malloc=0x52ea8 --ipc free=0x52d48 (the return addresses of the GetCurrentPc calls at 0x52ea4 / 0x52d44 in ___interceptor_malloc 0x52de0 / ___interceptor_free 0x52c10) --fp LLVMFuzzerTestOneInput=0x80668 (the return address of target_run's call 0x80664) --exclude _ZN9libunwind13DwarfFDECacheINS_17LocalAddressSpaceEE3addEmmmm: 20 traces, from 12 call sites in 3 function(s): LLVMFuzzerTestOneInput, main, target_run. The Modified-by lines above describe how lib/A/ACej.v was made and quote that file's image-A values. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib.Reusable Require Import YG00 YG01.
Import ListNotations.
Local Open Scope Z_scope.
Definition CTX_LLVMFuzzerTestOneInput : list (list Z) :=
[[0x80668]].
Definition TRACES_LLVMFuzzerTestOneInput : list (list Z) :=
[[0x52ea8; 0x80ae4];
[0x52ea8; 0x80ae4; 0x80668];
[0x52ea8; 0x82a30];
[0x52ea8; 0x82a30; 0x80668];
[0x52ea8; 0x82fb0];
[0x52ea8; 0x82fb0; 0x80668];
[0x52d48; 0x82ff4];
[0x52d48; 0x82ff4; 0x80668];
[0x52d48; 0x82ffc];
[0x52d48; 0x82ffc; 0x80668];
[0x52d48; 0x83004];
[0x52d48; 0x83004; 0x80668]].
Definition CTX_main : list (list Z) :=
[[]].
Definition TRACES_main : list (list Z) :=
[[0x52ea8; 0x80320];
[0x52ea8; 0x80374];
[0x52d48; 0x80398];
[0x52d48; 0x804c8]].
Definition CTX_target_run : list (list Z) :=
[[]].
Definition TRACES_target_run : list (list Z) :=
[[0x52ea8; 0x80600];
[0x52d48; 0x80694]].
Definition Tfib_universe : list (list Z) :=
[[0x52d48];
[0x52d48; 0x80398];
[0x52d48; 0x804c8];
[0x52d48; 0x80694];
[0x52d48; 0x82ff4];
[0x52d48; 0x82ff4; 0x80668];
[0x52d48; 0x82ffc];
[0x52d48; 0x82ffc; 0x80668];
[0x52d48; 0x83004];
[0x52d48; 0x83004; 0x80668];
[0x52ea8];
[0x52ea8; 0x80320];
[0x52ea8; 0x80374];
[0x52ea8; 0x80600];
[0x52ea8; 0x80ae4];
[0x52ea8; 0x80ae4; 0x80668];
[0x52ea8; 0x82a30];
[0x52ea8; 0x82a30; 0x80668];
[0x52ea8; 0x82fb0];
[0x52ea8; 0x82fb0; 0x80668]].
Fixpoint listZ_eqb (a b : list Z) : bool :=
match a, b with [], [] => true | x :: a', y :: b' => Z.eqb x y && listZ_eqb a' b' | _, _ => false end.
Fixpoint memZL (t : list Z) (l : list (list Z)) : bool :=
match l with [] => false | u :: l' => listZ_eqb t u || memZL t l' end.
Lemma listZ_eqb_eq : forall a b, listZ_eqb a b = true -> a = b.
Proof.
induction a as [|x a IH]; destruct b as [|y b]; cbn; intros H; try discriminate; [reflexivity|].
apply andb_prop in H as [H1 H2]. apply Z.eqb_eq in H1. f_equal; [exact H1 | apply IH, H2].
Qed.
Lemma memZL_In : forall t l, memZL t l = true -> In t l.
Proof.
induction l as [|u l IH]; cbn; intros H; [discriminate|].
apply Bool.orb_prop in H as [H|H]; [left; symmetry; apply listZ_eqb_eq, H | right; apply IH, H].
Qed.
Fixpoint allb {X} (f : X -> bool) (l : list X) : bool := match l with [] => true | x :: l' => f x && allb f l' end.
Lemma allb_In : forall {X} (f : X -> bool) l x, allb f l = true -> In x l -> f x = true.
Proof. induction l; cbn; intros x H Hin; [destruct Hin|]. apply andb_prop in H as [H1 H2]. destruct Hin as [<-|Hin]; auto. Qed.
Lemma TRACES_main_U : forall t, In t TRACES_main -> In t Tfib_universe.
Proof. intros t H. apply memZL_In. exact (allb_In (fun t => memZL t Tfib_universe) TRACES_main t ltac:(vm_compute; reflexivity) H). Qed.
Lemma TRACES_target_run_U : forall t, In t TRACES_target_run -> In t Tfib_universe.
Proof. intros t H. apply memZL_In. exact (allb_In (fun t => memZL t Tfib_universe) TRACES_target_run t ltac:(vm_compute; reflexivity) H). Qed.
Lemma TRACES_LLVMFuzzerTestOneInput_U : forall t, In t TRACES_LLVMFuzzerTestOneInput -> In t Tfib_universe.
Proof. intros t H. apply memZL_In. exact (allb_In (fun t => memZL t Tfib_universe) TRACES_LLVMFuzzerTestOneInput t ltac:(vm_compute; reflexivity) H). Qed.
Fixpoint nodupZL (l : list (list Z)) : bool :=
match l with [] => true | t :: l' => negb (memZL t l') && nodupZL l' end.
Lemma memZL_false : forall t l, memZL t l = false -> ~ In t l.
Proof.
induction l as [|u l IH]; cbn; intros H Hin; [exact Hin|].
apply Bool.orb_false_elim in H as [H1 H2]. destruct Hin as [<-|Hin]; [|exact (IH H2 Hin)].
assert (E : forall a, listZ_eqb a a = true) by (induction a; cbn; [reflexivity|]; rewrite Z.eqb_refl; assumption).
rewrite E in H1. discriminate.
Qed.
Lemma nodupZL_NoDup : forall l, nodupZL l = true -> NoDup l.
Proof.
induction l as [|t l IH]; cbn; intros H; [constructor|].
apply andb_prop in H as [H1 H2]. constructor; [apply memZL_false; destruct (memZL t l); [discriminate|reflexivity] | apply IH, H2].
Qed.
Lemma Tfib_universe_ok : universe_ok Tfib_universe.
Proof.
split; [unfold DEPOT_MAX; (first [lazymatch goal with |- _ <> @nil _ => discriminate end | vm_compute; discriminate])|]. split.
- apply Forall_forall. intros t Ht.
pose proof (allb_In (fun t : list Z => (length t <=? kUnwindMax)%nat) Tfib_universe t ltac:(vm_compute; reflexivity) Ht) as H.
apply Nat.leb_le in H. exact H.
- apply nodupZL_NoDup. vm_compute. reflexivity.
Qed.
