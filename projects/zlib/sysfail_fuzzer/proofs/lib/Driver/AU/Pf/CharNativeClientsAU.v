(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame RunConst Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstFkSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FakeHeapAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z:=(Z_to_bv 64 z).
Local Notation heap:= (AMalloc_iface.AHEAP AInstanceFSAU.AI_SA).
Definition local_writes L fake lo sp top :=
  let fb:=if fake=?0 then top-64 else fake in
  [(lo,sp);(fb,fb+64);(shadow_of fb,shadow_of fb+8)]++
    (if fake=?0 then [] else let flag:=AFake_iface.fflag L 0 fake in [(flag,flag+1)]).
Section Client.
  Context {rc:runConstT}.
  Lemma outside_old L R st blocks m fake lo sp top cls b n a :
    let live:=if fake=?0 then blocks else ABase.mkABlock (ABase.ABFake 0) fake 64::blocks in
    heap L R st live m -> In (ABase.mkABlock (ABase.ABFake cls) b n) blocks ->
    ATOP+4096<=lo -> lo+4096<=top -> top<=sp-96 -> sp<2^47 -> top mod 8=0 ->
    b<=a<b+n -> outside (local_writes L fake lo sp top) (bv_unsigned (wz a)) /\
      outside (local_writes L fake lo sp top) (bv_unsigned (wz (shadow_of a))).
  Proof.
    intros live AH IN LOW DEP TOP S T8 A.
    assert (I:In (ABase.mkABlock (ABase.ABFake cls) b n) live) by
      (unfold live;destruct (fake=?0);[exact IN|right;exact IN]).
    pose proof AH as (_ & _ & _ & FAK).
    pose proof (AFake_iface.afake_lb L live m cls b n FAK I) as (_ & _ & NP & B64 & BEG & END & BK & BT & _).
    unfold local_writes. destruct (Z.eq_dec fake 0) as [->|NZ].
    - rewrite Z.eqb_refl. cbn [app]. assert (E:ABase.ablk b (b+0)) by (eapply ABase.ablk_sub;[exact BK|lia|lia]).
      destruct (CharNativeMemoryAU.block_outside b 0 lo sp top b n ltac:(lia) E ltac:(Z.div_mod_to_equations;lia) BK
        ltac:(lia) LOW DEP TOP S T8 a A) as [D SH].
      clear -D SH DEP TOP. unfold CharNativeMemoryAU.ranges in D,SH. cbn [outside fst snd] in D,SH |- *. intuition lia.
    - assert (E:(fake=?0)=false) by (apply Z.eqb_neq;exact NZ). rewrite E. unfold live in AH,FAK. rewrite E in AH,FAK.
      pose proof (AFake_iface.afake_lb L _ m 0 fake 64 FAK (or_introl eq_refl)) as (_ & _ & _ & F64 & _ & _ & FK & _).
      pose proof (GzCallInstFkSAU.gzc_fk_disjA AInstanceFSAU.AI_SA L R st blocks m 0 fake 64 _ AH IN) as [GAP _].
      change (fake+64<=b \/ b+n<=fake) in GAP.
      destruct (CharNativeMemoryAU.block_outside fake 64 lo sp top b n ltac:(lia) FK ltac:(Z.div_mod_to_equations;lia)
        BK ltac:(tauto) LOW DEP TOP S T8 a A) as [D SH].
      pose proof (FakeHeapAU.gzv_fake_flag_SA L R st _ m 0 fake 64 AH (or_introl eq_refl)) as (_ & _ & FLAG & _).
      assert (FLAG0:0<=AFake_iface.fflag L 0 fake < b).
      { pose proof (AFake_iface.afake_lb L _ m 0 fake 64 FAK (or_introl eq_refl)) as
         (_ & _ & _ & _ & FB & _ & _ & _ & pos & _ & _ & _ & FV).
        pose proof (ABase.ablk_lin _ _ FLAG) as (_ & F0 & _). lia. }
      pose proof (ABase.ablk_lin _ _ BK) as (_ & BP & _ & B47).
      pose proof (ABase.shad_in_band a ltac:(lia)) as BAND.
      replace (AsanEmbed.shad a) with (shadow_of a) in BAND by (unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,SHB;lia).
      pose proof (ABase.ablk_clear_band _ _ (shadow_of a) FLAG ltac:(lia)) as OFF.
      assert (U:0<=shadow_of a<2^64) by
        (clear -BP B47 A;unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
      assert (N1:~(AFake_iface.fflag L 0 fake<=bv_unsigned (wz a)<AFake_iface.fflag L 0 fake+1)) by (rewrite wa_unsigned by lia;lia).
      assert (N2:~(AFake_iface.fflag L 0 fake<=bv_unsigned (wz (shadow_of a))<AFake_iface.fflag L 0 fake+1)) by (rewrite wa_unsigned by lia;exact OFF).
      clear -D SH N1 N2. unfold CharNativeMemoryAU.ranges in D,SH. cbn [outside app fst snd] in D,SH |- *. intuition lia.
  Qed.
  Definition keeps_fake blocks (m m':word->option BvBase.byte) :=
    forall cls b n a, In (ABase.mkABlock (ABase.ABFake cls) b n) blocks -> b<=a<b+n ->
      m' (wz a)=m (wz a) /\ m' (wz (shadow_of a))=m (wz (shadow_of a)).
  Lemma marked L R st blocks m m0 m1 m2 fake lo sp top :
    let fb:=if fake=?0 then top-64 else fake in
    let live:=if fake=?0 then blocks else ABase.mkABlock (ABase.ABFake 0) fake 64::blocks in
    heap L R st live m2 -> ATOP+4096<=lo -> lo+4096<=top -> sp-127<=top<=sp-96 -> sp<2^47 -> top mod 8=0 ->
    munch [(sp-96,sp)] m m0 ->
    (forall a,0<=a<2^64 -> (ABase.in_block blocks a \/ exists y,ABase.in_fake blocks y /\ a=AsanEmbed.shad y) -> m1 (wz a)=m0 (wz a)) ->
    munch ((if fake=?0 then [(top-4096,top-4096+8)] else [])++[(top+16,top+24);(fb,fb+24);(shadow_of fb,shadow_of fb+8)]) m1 m2 ->
    keeps_fake blocks m m2.
  Proof.
    intros fb live HP LO ROOM TOP S TM M0 K M2 cls b n a IN A.
    destruct (outside_old L R st blocks m2 fake lo sp top cls b n a HP IN LO ROOM ltac:(lia) S TM A) as [D SH].
    pose proof HP as (_ & _ & _ & FAK). assert (I:In (ABase.mkABlock (ABase.ABFake cls) b n) live) by
      (unfold live;destruct (fake=?0);[exact IN|right;exact IN]).
    pose proof (AFake_iface.afake_lb L live m2 cls b n FAK I) as (_ & _ & _ & _ & _ & _ & BK & BT & _).
    pose proof (ABase.ablk_lin _ _ BK) as (_ & BP & _ & B47).
    assert (K1:m1 (wz a)=m0 (wz a)).
    { apply K;[lia|left;exists (ABase.mkABlock (ABase.ABFake cls) b n);exact (conj IN A)]. }
    assert (K2:m1 (wz (shadow_of a))=m0 (wz (shadow_of a))).
    { apply K;[unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia|].
      right;exists a;split;[exists cls,b,n;tauto|unfold shadow_of,SHB,AsanEmbed.shad,AsanEmbed.ASHOFF;lia]. }
    unfold local_writes in D,SH. fold fb in D,SH. destruct (fake=?0) eqn:E;cbn [app outside fst snd] in D,SH,M2.
    all: split;[rewrite M2,K1,M0|rewrite M2,K2,M0];cbn [outside fst snd];intuition lia.
  Qed.
End Client.
