(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SnapshotContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

Lemma record_prefix {rc : runConstT} m a bs : rw_cells psegsAUS m a [CB 24 bs] ->
  exists x y z, rw_cells psegsAUS m a [C8 x; C8 y; C4 z].
Proof.
  intro H. assert (L : length bs = 24%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  set (b := firstn 8 bs). set (d := skipn 8 bs). set (c := firstn 8 d). set (e := skipn 8 d).
  set (f := firstn 4 e). set (tail := skipn 4 e).
  assert (sizes : length b=8%nat /\ length c=8%nat /\ length f=4%nat /\ length tail=4%nat)
    by (unfold b,c,d,e,f,tail; rewrite ?length_firstn,?length_skipn; rewrite L; repeat split).
  destruct sizes as (B & C & F & T).
  exists (le_bytes_to_word b),(le_bytes_to_word c),(le_bytes_to_word f).
  assert (H' : rw_cells psegsAUS m a ([C8 (le_bytes_to_word b); C8 (le_bytes_to_word c); C4 (le_bytes_to_word f)] ++ [CB 4 tail])).
  { eapply Stdio_pure.rw_cells_recast; [exact H| | |reflexivity].
    - cbn [app cells_wf cell_wf]; tauto.
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r, !ABytes.le8_of_bytes by assumption. rewrite ABytes.le4_of_bytes by assumption.
      unfold tail,f. rewrite firstn_skipn. unfold e,c. rewrite firstn_skipn. unfold d,b. apply firstn_skipn. }
  exact (proj1 (proj1 (Stdio_pure.rw_cells_app _ _ _ _ _) H')).
Qed.
Section Geometry.
Context {rc : runConstT}.
Lemma frame F K SPE RNG d st m c s sv :
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc LR HP AI F RNG d st m c ->
  sprivSAU F SPE s sv m -> slots_invSAU F K s ->
  VAT psegsAUS m (V_A F) c /\ vmc_wf c /\ vm_rel HP (ac_pay F) (ac_cfg F) d c /\
  mem_inv psegsAUS m /\ stk psegsAUS m (ac_lo F) (ac_sp F) /\
  AddrAUS.img_hi <= V_A F /\ V_A F + VSIZE <= ac_lo F /\
  ac_lo F + 16 <= ac_sp F /\ ac_sp F+344<=2^64 /\
  rng RNG (V_A F) VSIZE /\ (forall off n, -16<=off -> off+n<=344 -> 0<=n -> rng RNG (ac_sp F+off) n) /\
  rw_cells psegsAUS m (ac_sp F+80) [C8 (wz AddrAUS.d___str__32)] /\
  rw_cells psegsAUS m (ac_sp F+256) [C8 (wz AddrAUS.d___str__27)] /\
  rw_cells psegsAUS m (ac_sp F+272) [C8 (wz 1099511628211)] /\
  rw_cells psegsAUS m (ac_sp F+280) [C8 (wz DslBytes.fnv_basis)] /\
  exists x y z, rw_cells psegsAUS m (ac_sp F+320) [C8 x;C8 y;C4 z].
Proof.
  intros SP FP MC SPR [SLOTS _]. apply MemInvAc_iff in MC. destruct MC as (la & lbl & er & MO).
  close_ctxSAU F K SPE SP.
  pose proof (minv_wfcA LR HP AI _ _ _ _ _ c la lbl er AOK MO) as CWF.
  pose proof MO as (V & REL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & ST & _).
  pose proof SPR as (_ & X & _ & _ & (b & B) & _).
  pose proof FP as (STACK & _ & _ & _ & _ & VR & _).
  pose proof (ASpKitFSAU.al_top_speSAU F K SPE SP) as TOPS.
  pose proof SP as (_ & _ & _ & _ & _ & _).
  split;[exact V|]. split;[exact CWF|]. split;[exact REL|]. split;[exact MI|]. split;[exact ST|].
  split; [unfold V_A,SAU_V_OFF;lia|]. split;[exact VLO|]. split;[unfold ARM_STACK_A in ALS;lia|]. split;[destruct CS;lia|]. split;[exact VR|].
  split; [intros off n low high size; eapply rng_sub; [exact STACK|unfold ARM_STACK_A in ALS;lia|destruct CS;lia]|].
  unfold slots_ctxSAU in SLOTS. repeat match type of SLOTS with _ /\ _ => let H := fresh in destruct SLOTS as [H SLOTS] end.
  Ltac select_slot X s i fld off :=
    lazymatch goal with |- rw_cells psegsAUS ?mem (ac_sp ?ctx+off) [?cell] =>
      let P := fresh in pose proof (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ i X)) as P;
      change (rw_cells psegsAUS mem (ac_sp ctx+24+(off-24)) [C8 (wz (fld s))]) in P;
      replace (ac_sp ctx+24+(off-24)) with (ac_sp ctx+off) in P by lia;
      match goal with E : fld s = _ |- _ => rewrite E in P; exact P end end.
  split; [select_slot X s 7%nat ta_fmt_snap 80|]. split; [select_slot X s 29%nat ta_str_trunc 256|].
  split; [select_slot X s 31%nat ta_fnvp 272|]. split; [select_slot X s 32%nat ta_fnvb 280|].
  exact (record_prefix m _ b B).
Qed.
End Geometry.
