(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A04_walk3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsStreamA DeflateParamsBodyA DeflateParamsScopeA SA_A26_glue.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Frames := SA_A26_glue.
Module P := DeflateParamsBodyA.
Lemma field_shadow : forall (m : mem) A k off,
  ABase.ablock_shadow m A k -> A mod 16 = 0 -> 0 <= A -> A + k <= 2^47 ->
  0 <= off -> 8 * (off / 8) + 8 <= k ->
  u8ro psegsAS m (Z.shiftr (A + off) 3 + SHB) [Z_to_bv 8 0].
Proof.
  intros m A k off SH A16 A0 AK O0 OK.
  pose proof (SH (off / 8) ltac:(apply Z.div_pos; lia) ltac:(Z.div_mod_to_equations; lia)) as E.
  replace (8 * (off / 8) + 8 <=? k) with true in E by (symmetry; apply Z.leb_le; lia).
  assert (ES : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A + off / 8 = Z.shiftr (A + off) 3 + SHB).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  rewrite ES in E.
  assert (R : 0 <= Z.shiftr (A + off) 3 + SHB < 2^47).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB. Z.div_mod_to_equations. lia. }
  split; [lia|]. split; [cbn [length]; lia|].
  intros i Hi. cbn [length] in Hi. assert (i = 0%nat) by lia. subst i. cbn [nth_error].
  unfold mrd. rewrite Z.add_0_r. rewrite E. reflexivity.
Qed.


Lemma saved_words {rc:runConstT} F FB lo mid sv m :
  dframeA F FB lo mid sv m ->
  exists w40 w48 w56 w64 w72 w80,
    rw_cells psegsAS m (ac_s1 F+40) [C8 w40;C8 w48;C8 w56;C8 w64;C8 w72;C8 w80].
Proof.
  intro df. destruct (Frames.dframe_open26 F FB lo mid sv m df) as (_ & words & _).
  set (word_at:=Frames.spw26 lo) in *.
  change (rw_cells psegsAS m (ac_s1 F+16) (map C8 [word_at 16%nat;word_at 24%nat;word_at 32%nat] ++
    map C8 [word_at 40%nat;word_at 48%nat;word_at 56%nat;word_at 64%nat;word_at 72%nat;word_at 80%nat])) in words.
  apply ABytes.rw_cells_app in words as (_ & tail).
  change (ac_s1 F+16+Z.of_nat (cells_size (map C8 [word_at 16%nat;word_at 24%nat;word_at 32%nat]))) with (ac_s1 F+16+24) in tail.
  replace (ac_s1 F+16+24) with (ac_s1 F+40) in tail by lia.
  do 6 eexists;exact tail.
Qed.

Section Cursor.
Context {rc:runConstT}.
Variable resv : list (Z*Z).
Lemma open_fields F FB R d s m c sv hw slot z ds n pv {cell_p cell_q:word} :
  P.ctx04 resv F FB sv -> DeflateParamsScopeA.frame F FB R d s m c sv hw cell_p cell_q ->
  P.held04 d slot z ds n -> nthN slot (pws c) 0=pv ->
  exists w0 w8 w24 w32 w40 w48 w56 w64 w72 w80,
    zsblk4 (ac_s1 F) pv /\ mem_inv psegsAS m /\
    rw_cells psegsAS m pv [C8 w0;C4 w8] /\ rw_cells psegsAS m (pv+24) [C8 w24] /\ rw_cells psegsAS m (pv+32) [C4 w32] /\
    rw_cells psegsAS m (ac_s1 F+40) [C8 w40;C8 w48;C8 w56;C8 w64;C8 w72;C8 w80] /\
    (forall off, 0<=off<=32 -> u8ro psegsAS m (Z.shiftr (pv+off) 3+SHB) [Z_to_bv 8 0]) /\
    rng R pv 40 /\ rng R (Z.shiftr pv 3+SHB) 14 /\ rng R (ac_s1 F+40) 48.
Proof.
  intros (ok & top & fake & len & reserve) (fp & inv & ((lo & mid & df) & _) & _) (small & held) ptr.
  destruct (DeflateParamsStreamA.stream (arm_ctxA F FB) R d s m c slot z ds n pv inv small held ptr)
    as (la & lb & err & ha & p & a & k & _ & _ & rep & _ & base & size & (band & positive & topblock & aligned) & dr & sr & sh).
  destruct (ZdRepLawsA.srep_defA_cur _ _ _ _ _ _ rep) as (ni & ai & no & ao & c0 & c8 & c24 & c32).
  rewrite Z.add_0_r in c0.
  assert (ci:rw_cells psegsAS m pv [C8 ni;C4 ai]) by (apply (proj2 (ABytes.rw_cells_app psegsAS m pv [C8 ni] [C4 ai]));exact (conj c0 c8)).
  destruct (saved_words F FB lo mid sv m df) as (w40 & w48 & w56 & w64 & w72 & w80 & saved).
  pose proof ok as (al & floor & depth & ceiling & cap & _ & _ & stack_top & _).
  pose proof (@ATOP_lo rc) as min_top. pose proof (@ATOP_hi rc) as max_top.
  unfold ARM_STACK_A in depth. unfold SA_DS_FRAME in top.
  pose proof (ltac:(vm_compute;easy): 0<=AddrAS.img_hi) as img_low.
  unfold ATOP_MIN in min_top. unfold ATOP_MAX in max_top. unfold DeflateParamsStreamA.Base.ablk,DeflateParamsStreamA.Base.AIMG_HI,DeflateParamsStreamA.Base.KLS in band.
  exists ni,ai,no,ao,w40,w48,w56,w64,w72,w80. split.
  - unfold zsblk4,SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    clear - base size band positive topblock min_top max_top floor depth ceiling cap top img_low. Z.div_mod_to_equations; repeat split; lia.
  - split;[exact (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ inv)|].
    split;[exact ci|]. split;[exact c24|]. split;[exact c32|]. split;[exact saved|]. split.
    + intros off between. rewrite base. replace (a+16+off) with (a+(16+off)) by lia.
      apply (field_shadow m a k (16+off) sh aligned);try lia;Z.div_mod_to_equations;lia.
    + split;[eapply ExecF.rng_sub;[exact dr|lia|lia]|]. split.
      * eapply ExecF.rng_sub;[exact sr| |];unfold AsanEmbed.shad,AsanEmbed.shlen,AsanEmbed.ASHOFF,SHB;
        rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;clear - base size aligned positive band;Z.div_mod_to_equations;lia.
      * destruct fp as (stack & _). eapply ExecF.rng_sub;[exact stack|lia|lia].
Qed.
End Cursor.
