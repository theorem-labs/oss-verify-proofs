(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AFakeOkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Notation heap:=(AMalloc_iface.AHEAP AInstanceFSAU.AI_SA).
Section Space.
  Context {rc:runConstT}.
  Lemma physical L R st blocks m fake lo sp top :
    let fb:=if fake=?0 then top-64 else fake in let sh:=shadow_of fb in
    let active:=if fake=?0 then blocks else ABase.mkABlock (ABase.ABFake 0) fake 64::blocks in
    heap L R st active m -> ATOP+4096<=lo -> lo+4096<=top -> sp-127<=top<=sp-96 -> sp<2^47 ->
    rng R lo (sp-lo) -> rng R (shadow_of (top-64)) 8 ->
    0<=fb /\ fb+64<=sp-72 /\ 0<=sh /\ sh+8<=sp-72 /\ (fb+64<=sh \/ sh+8<=fb) /\
    (fake=0 \/ fake=fb /\ 0<fb) /\ rng R (sp-96) 96 /\ rng R fb 64 /\ rng R sh 8.
  Proof.
    cbv zeta. intros HP LOW ROOM TOP S RS SS.
    pose proof (@RunDraw.atop_range rc) as ATR. destruct (Z.eq_dec fake 0) as [->|NZ].
    - rewrite Z.eqb_refl in *. assert (FB:0<=top-64 /\ shadow_of (top-64)+8<=top-64 /\ 0<=shadow_of (top-64)).
      { unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia. }
      split;[lia|]. split;[lia|]. split;[lia|]. split;[lia|]. split;[right;lia|].
      split;[left;reflexivity|]. split;[eapply rng_sub;[exact RS|lia|lia]|].
      split;[eapply rng_sub;[exact RS|lia|lia]|exact SS].
    - assert (E:(fake=?0)=false) by (apply Z.eqb_neq;exact NZ). rewrite E in HP |- *.
      destruct (AFakeOkAU.afake_factsAU _ _ _ _ _ _ HP) as ((RF & RSH & _) & AM & _).
      pose proof HP as (_ & _ & _ & FAK).
      pose proof (AFake_iface.afake_lb L _ m 0 fake 64 FAK (or_introl eq_refl)) as
        (_ & _ & _ & _ & BEG & END & BK & BT & _).
      pose proof (ABase.ablk_lin _ _ BK) as (BI & BP & _ & B47).
      assert (B0:0<fake) by lia.
      assert (SH:0<=shadow_of fake /\ shadow_of fake+8<=sp-72) by
        (unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
      assert (SEP:fake+64<=shadow_of fake \/ shadow_of fake+8<=fake).
      { clear -AM BEG END BT B47 B0 ATR. unfold amem_rng,HIGHMEM_LO,AFake_iface.FAKESZ,shadow_of,SHB in *.
        rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations;lia. }
      split;[lia|]. split;[lia|]. split;[lia|]. split;[lia|]. split;[exact SEP|].
      split;[right;auto|]. split;[eapply rng_sub;[exact RS|lia|lia]|].
      split;[eapply rng_sub;[exact RF|lia|lia]|].
      eapply rng_sub;[exact RSH| |];unfold AsanEmbed.shad,AsanEmbed.shlen,AsanEmbed.ASHOFF,shadow_of,SHB,AFake_iface.FAKESZ in *;
        rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia.
  Qed.
End Space.
