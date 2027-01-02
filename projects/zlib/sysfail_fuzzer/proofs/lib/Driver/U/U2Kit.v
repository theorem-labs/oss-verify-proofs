(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate U2Kit to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/Plain/U2Kit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec CatSim StoreOk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require Import RegsFull BridgeKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
 
Notation same_on := (magree psegsUS).

Lemma same_on_munch : forall W m m', munch W m m' -> wmono psegsUS m m' -> same_on (fun a => outside W a) m m'.
Proof. intros W m m' MU WM. exact (magree_of_munch psegsUS W m m' MU WM). Qed.

Section CANSEC1. Context {rc : runConstT}.
 
Lemma same_on_rheap_pres : forall LB SP m m', rheap_pres LB SP m m' -> same_on (rclient_addr LB SP) m m'.
Proof. intros LB SP m m' H. exact H. Qed.
 
End CANSEC1.

Lemma rdn_same_on : forall (P : Z -> Prop) M M' a n,
  same_on P M M' -> (forall x, a <= x < a + Z.of_nat n -> P x) -> 0 <= a < 2^64 -> a + Z.of_nat n <= 2^64 ->
  OP.rdn psegsUS M' (Z_to_bv 64 a) n = OP.rdn psegsUS M (Z_to_bv 64 a) n.
Proof.
  intros P M M' a n SO HP Ha Hn. apply OP.rdn_ext.
  - rewrite wa_unsigned by lia. lia.
  - intros x Hx. rewrite wa_unsigned in Hx by lia.
    destruct (SO (bv_unsigned x) ltac:(lia) ltac:(apply HP; lia)) as [E _].
    unfold wa in E. rewrite Z_to_bv_bv_unsigned in E. exact E.
Qed.

 
 
Definition fm_ivs (rs : list (word * Z)) : list (Z * Z) :=
  map (fun r => (bv_unsigned (fst r), bv_unsigned (fst r) + snd r)) rs.

Lemma outside_fm_ivs : forall rs (x : word), outside (fm_ivs rs) (bv_unsigned x) -> OF.outside x rs.
Proof.
  induction rs as [|[b n] rs IH]; intros x H; cbn in *; [exact I|].
  destruct H as [H1 H2]. split; [unfold OF.in_rng; exact H1 | apply IH; exact H2].
Qed.

Lemma munch_of_frame_mod : forall m m' rs, OF.frame_mod m m' rs -> munch (fm_ivs rs) m m' /\ wmono psegsUS m m'.
Proof.
  intros m m' rs [H G]. split; [| apply mem_grows_wmono; exact G].
  intros x Hx. apply H. apply outside_fm_ivs. exact Hx.
Qed.

Lemma same_on_frame_mod : forall m m' rs, OF.frame_mod m m' rs -> same_on (fun a => outside (fm_ivs rs) a) m m'.
Proof. intros m m' rs FM. destruct (munch_of_frame_mod _ _ _ FM) as [MU WM]. exact (same_on_munch _ _ _ MU WM). Qed.

 
Lemma mem_inv_munch : forall W m m', mem_inv psegsUS m -> munch W m m' ->
  (forall a, AddrUS.img_lo <= a < AddrUS.seg2_lo -> outside W a) -> mem_inv psegsUS m'.
Proof.
  intros W m m' MI MU HW a b Hab. rewrite p_ro_addr.
  destruct ((AddrUS.img_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrUS.seg2_lo))%bool eqn:E; [|reflexivity].
  apply andb_prop in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
  rewrite (MU a (HW (bv_unsigned a) ltac:(lia))) in Hab. pose proof (MI a b Hab) as X. rewrite p_ro_addr in X.
  rewrite <- X. symmetry. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

 
Lemma pristine_of_mem_inv : forall (M : word -> option byte), mem_inv psegsUS M ->
  forall i, AddrUS.img_lo <= i < AddrUS.seg2_lo -> M (Z_to_bv 64 i) = None.
Proof.
  intros M MI i Hi. destruct (M (Z_to_bv 64 i)) as [b|] eqn:E; [|reflexivity].
  pose proof (MI _ _ E) as X. rewrite p_ro_addr, unsigned_lit in X by lia.
  exfalso. apply andb_false_iff in X. destruct X as [X|X]; [apply Z.leb_gt in X | apply Z.ltb_ge in X]; lia.
Qed.

 
Lemma wview_above : forall (m : word -> option byte) a, AddrUS.img_hi <= a < 2^64 -> wview psegsUS m (wa a) = m (wa a).
Proof.
  intros m a Ha. apply ref_wview_overlay. right. rewrite wa_unsigned by lia. lia.
Qed.

 
Lemma stk_wmono : forall (M M' : word -> option byte) lo hi,
  stk psegsUS M lo hi -> AddrUS.img_hi <= lo -> wmono psegsUS M M' -> stk psegsUS M' lo hi.
Proof.
  intros M M' lo hi (H0 & H1 & H) Hlo WM. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as [W _]. pose proof (WM _ W) as W'. split; [exact W'|].
  rewrite wview_above in W' by lia. unfold mrd. destruct (M' (wa a)) as [b|]; [exists b; reflexivity | contradiction].
Qed.

 
 
Lemma store_ok_of_stk : forall (M : word -> option byte) lo hi a (n : nat),
  stk psegsUS M lo hi -> lo <= a -> a + Z.of_nat n <= hi -> store_ok psegsUS M (wa a) n = true.
Proof.
  intros M lo hi a n (H0 & H1 & H) Ha Hn.
  assert (W : wr_at psegsUS M a (Z.of_nat n)).
  { split; [lia|]. split; [lia|]. intros i Hi. apply (H (a + i)). lia. }
  pose proof (wr_at_store_ok psegsUS M a (Z.of_nat n) 0 n W ltac:(lia) ltac:(lia)) as X.
  rewrite Z.add_0_r in X. exact X.
Qed.
