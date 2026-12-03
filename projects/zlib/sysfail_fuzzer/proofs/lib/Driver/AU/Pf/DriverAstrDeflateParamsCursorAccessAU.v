(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsScopeAU
  DeflateParamsSlotAU DeflateParamsStreamA DeflatePrimeBodyA DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A04_walk3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflatePrimeBodyA.
Module S:=DriverAstrDeflateParamsScopeAU.
Lemma field_shadow : forall (m : mem) A k off,
  ABase.ablock_shadow m A k -> A mod 16 = 0 -> 0 <= A -> A + k <= 2^47 ->
  0 <= off -> 8 * (off / 8) + 8 <= k ->
  u8ro psegsAUS m (Z.shiftr (A + off) 3 + SHB) [Z_to_bv 8 0].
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



Theorem open_fields {rc:runConstT} resv F FB R d s m c sv hw slot z ds n pv p q :
  Q.ctx09 resv F FB sv -> S.frame F FB R d s m c sv hw p q ->
  DeflateParamsSlotAU.held04 d slot z ds n -> nthN slot (pws c) 0=pv ->
  exists ni ai no ao,
    SA_A04_walk3.zsblk4 (ac_s1 F) pv /\ pv mod 8=0 /\
    AddrAUS.img_hi<=pv /\ pv+112<=ac_lo F /\
    rw_cells psegsAUS m pv [C8 ni;C4 ai] /\ rw_cells psegsAUS m (pv+24) [C8 no] /\ rw_cells psegsAUS m (pv+32) [C4 ao] /\
    (forall off,0<=off<=32 -> u8ro psegsAUS m (Z.shiftr (pv+off) 3+SHB) [Z_to_bv 8 0]) /\
    rng R pv 40 /\ rng R (Z.shiftr pv 3+SHB) 14 /\ rng R (ac_s1 F+40) 56 /\
    (forall off,0<=off<=88 -> exists old,rw_cells psegsAUS m (ac_s1 F+off) [C8 old]).
Proof.
  intros (ok & top & fake & len & reserve) (fp & inv & (real & _) & _) (small & held) ptr.
  destruct (DeflateParamsStreamA.stream (arm_ctxA F FB) R d s m c slot z ds n pv (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) inv)) small held ptr)
    as (la & lb & err & ha & b & a & k & _ & _ & rep & _ & base & size & (band & positive & topblock & aligned) & dr & sr & sh).
  destruct (ZdRepLawsA.srep_defA_cur _ _ _ _ _ _ rep) as (ni & ai & no & ao & c0 & c8 & c24 & c32).
  rewrite Z.add_0_r in c0. assert (ci:rw_cells psegsAUS m pv [C8 ni;C4 ai]).
  { apply (proj2 (ABytes.rw_cells_app psegsAUS m pv [C8 ni] [C4 ai]));exact (conj c0 c8). }
  pose proof ok as (al & floor & depth & ceiling & cap & _ & _ & stack_top & _).
  pose proof (@ATOP_lo rc) as min_top. pose proof (@ATOP_hi rc) as max_top.
  unfold ARM_STACK_A in depth. pose proof top as top'. unfold SAU_DS_FRAME in top'.
  pose proof (ltac:(vm_compute;easy):0<=AddrAUS.img_hi) as img_low.
  unfold ATOP_MIN in min_top. unfold ATOP_MAX in max_top. unfold DeflateParamsStreamA.Base.ablk,DeflateParamsStreamA.Base.AIMG_HI,DeflateParamsStreamA.Base.KLS in band.
  exists ni,ai,no,ao. split.
  - unfold SA_A04_walk3.zsblk4,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    clear - base size band positive topblock min_top max_top floor depth ceiling cap top' img_low. Z.div_mod_to_equations;repeat split;lia.
  - split;[Z.div_mod_to_equations;lia|]. split;[lia|]. split;[lia|].
    split;[exact ci|]. split;[exact c24|]. split;[exact c32|]. split.
    + intros off between. rewrite base. replace (a+16+off) with (a+(16+off)) by lia.
      apply (field_shadow m a k (16+off) sh aligned);try lia;Z.div_mod_to_equations;lia.
    + split;[eapply ExecF.rng_sub;[exact dr|lia|lia]|]. split.
      * eapply ExecF.rng_sub;[exact sr| |];unfold AsanEmbed.shad,AsanEmbed.shlen,AsanEmbed.ASHOFF,SHB;
        rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;clear - base size aligned positive band;Z.div_mod_to_equations;lia.
      * split;[destruct fp as (stack & _);eapply ExecF.rng_sub;[exact stack|lia|lia]|].
        intros off within. destruct inv as (la0 & lb0 & er0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack & _).
        change (stk psegsAUS m (ac_lo F) (ac_sp F)) in stack.
        destruct (FreeFrameBand.stack_bytes psegsAUS m (ac_lo F) (ac_sp F) (ac_s1 F+off) 8 stack ltac:(lia) ltac:(lia)) as (bytes & cell).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.c8_of_CB _ _ _ cell) as (word & saved & _);now exists word.
Qed.
