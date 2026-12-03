(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import ZiEndWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Tr2.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require HookUProof.
Import ListNotations.
Import ITree.Exc.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Lemma land_ff_mod : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

Lemma de_rc : forall stv, -2^31 <= stv < 2^31 ->
  Z_to_bv 64 (Z.land (Z.land (Z.b2z (0 <? Z.land (stv + -113) 18446744073709551615) + -1) 18446744073709551615)
                     18446744073709551613)
  = Z_to_bv 64 (if stv =? 113 then -3 else 0).
Proof.
  intros stv R. rewrite !land_ff_mod.
  destruct (Z.eqb_spec stv 113) as [->|NE].
  - apply Z_to_bv_eqm. vm_compute. reflexivity.
  - assert (P : 0 < (stv + -113) mod 2^64) by (Z.div_mod_to_equations; lia).
    rewrite (proj2 (Z.ltb_lt 0 _) P). cbn [Z.b2z].
    apply Z_to_bv_eqm. vm_compute. reflexivity.
Qed.

Definition oZF (ob : option N) : list zev := match ob with Some b => [ZF b] | None => [] end.

Definition de_d (d : DS) (ob : option N) : DS := match ob with Some b => sd_blocks d (blk_remove b (d_blocks d)) | None => d end.

Definition de_lb (LB : list block) (ob : option N) (p : bptr) : list block := match ob with Some _ => lb_remove p LB | None => LB end.

Definition de_slot (d : DS) (LB : list block) (ob : option N) (p : bptr) (A n P : Z) : Prop :=
  match ob with
  | None => P = 0
  | Some b => blk_lookup b (d_blocks d) = Some (p, n) /\ In (p, A, n) LB /\ P = A + HOOK_HDR
  end.

Section DE.

  Context {rc : runConstT}.

End DE.
