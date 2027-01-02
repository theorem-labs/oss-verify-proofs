(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 from the start-up checks of B/ne.v, B/nf.v and B/Start3.v: each check over the states of B/StartRegenS.v, for both values of CONFIG_RSEQ, with the facts of those states that the first start-up segments read and the restatements of L_hm as S_hm and of T_hm2 as S_hm2, proved per value as B/ne.v and B/nf.v proved them of the recorded states; the relaunch rule's leaf-keyed form shown to give each recorded exit and hand-off state back from the recorded sources. *)
(* Modified by Theorem Labs, 2026-12: copied from projects/tinyobjloader/fuzz_tobj_c/proofs/lib/B/StartRegen.v, one of the two parts of its lemmas (the rest: B/StartRegen_b.v), unchanged but that relaunch_id_T_hm2 computes only once, at its Qed. *)
(* The checks that B/ne.v (Start1), B/nf.v (Start2) and B/Start3.v make of the recorded start-up
   states, made of the states B/StartRegenS.v computes, each for both values of CONFIG_RSEQ
   ([intros [|]]): every run reaches the state the next step starts from, and every recorded CFG
   check holds of the relaunched cut and exit states.  With them, the facts of those states the
   segments' proofs read (next variables, lenient flags, stack-pointer facts) and the two
   restatements ([restate_hm]: [L_hm r] as [S_hm r]; [restate_hm2]: [T_hm2 r] as [S_hm2 r]), by
   the proofs B/ne.v and B/nf.v gave them over the recorded states, each computation on a state
   destructing [r] first. *)
From Stdlib Require Import ZArith NArith List Bool PArith Lia.
From stdpp Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw Require Import Safety.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3 Require Import SymState SymStep SymSoundA SymSoundM SymSoundR SymCFG SymCall Glue3 SymHeap.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A Require Import StepA SoundA GlueA CFGA.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Lib Require Import ObjXform Relaunch.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.A Require Import StartHm.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B Require Import ImageFacts.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B Require StartStates n8 StartRegenS.
Require OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.MemoFast.
Import ListNotations.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.StartRegenS.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.StartRegenS.Start1R.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.StartRegenS.Start2R.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.StartRegenS.Start3R.
Close Scope bv_scope.
Open Scope Z_scope.

(* The leaf-keyed instantiation of the relaunch rule (Lib/Relaunch.v [relaunch_src]) gives each
   recorded exit and hand-off state back when the recorded sources stand for the computed ones
   (the rule with N = R). *)
Lemma relaunch_id_E_s2 :
  relaunch_src segsA FUEL1 cutpcs1 G1 srcs1_rec srcs1_rec OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.n0.Start1States.E_s2
  = OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.n0.Start1States.E_s2.
Proof. vm_compute. reflexivity. Qed.
Lemma relaunch_id_T_hm2 :
  relaunch_src segsA FUEL2 [HMCUT; ECALL_MMAP] G2 [S_s2x_rec] [S_s2x_rec] OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.n0.Start2States.T_hm2
  = OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.n0.Start2States.T_hm2.
Proof. vm_cast_no_check (@eq_refl axst OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.n0.Start2States.T_hm2). Qed.
Lemma relaunch_id_E_s3 :
  relaunch_src segsA FUEL2 [HMCUT; ECALL_MMAP] G2 [S_hm2_rec] [S_hm2_rec] OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.n0.Start2States.E_s3
  = OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.n0.Start2States.E_s3.
Proof. vm_compute. reflexivity. Qed.
Lemma check3 : forall r,
  OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.n8.StartALib.cfg1_okA FUEL3 [HMCUT; ECALL_MMAP] G3 (S_s3x r) (E_k7 r) = true.
Proof. intros [|]; vm_cast_no_check (@eq_refl bool true). Qed.
