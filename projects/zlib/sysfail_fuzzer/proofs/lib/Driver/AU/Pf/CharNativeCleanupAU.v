(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk Frame RunConst Mem Cells Arr InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeMemoryAU CharNativeClientsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z:=(Z_to_bv 64 z).
Local Notation heap:=(AMalloc_iface.AHEAP AInstanceFSAU.AI_SA).
Section Cleanup.
  Context {rc:runConstT}.
  Definition writes L top fake :=
    let fb:=if fake=?0 then top-64 else fake in
    [(fb,fb+8);(shadow_of fb,shadow_of fb+8)]++(if fake=?0 then [] else let flag:=AFake_iface.fflag L 0 fake in [(flag,flag+1)]).
  Lemma zero_restored m mf sh a :
    rw_cells psegsAUS m sh [CB 8 (repeat (Z_to_bv 8 0) 8)] ->
    rw_cells psegsAUS mf sh (repeat (C1 (Z_to_bv 8 0)) 8) ->
    AddrAUS.img_hi<=sh -> sh<=bv_unsigned a<sh+8 -> mf a=m a.
  Proof.
    intros C1 C2 HI RANGE.
    assert (CF:rw_cells psegsAUS mf sh [CB 8 (repeat (Z_to_bv 8 0) 8)]) by
      (eapply rw_cells_recast;[exact C2|cbn;tauto|reflexivity|reflexivity]).
    pose proof (AInstanceFSAU.rw_cells_same_byte m mf sh _ (Z.to_nat (bv_unsigned a-sh)) C1 CF HI) as EQ.
    assert (N:(Z.to_nat (bv_unsigned a-sh)<8)%nat) by lia. specialize (EQ N).
    rewrite Z2Nat.id in EQ by lia. replace (sh+(bv_unsigned a-sh)) with (bv_unsigned a) in EQ by lia.
    unfold wa in EQ. now rewrite Z_to_bv_bv_unsigned in EQ.
  Qed.
  Lemma footprint_at L R st blocks orig entered m mf lo sp top fake :
    let fb:=if fake=?0 then top-64 else fake in let sh:=shadow_of fb in
    let live:=if fake=?0 then blocks else ABase.mkABlock (ABase.ABFake 0) fake 64::blocks in
    ATOP+4096<=lo -> lo+4096<=top -> top<=sp-96 -> sp<2^47 ->
    heap L R st live m -> munch (CharNativeMemoryAU.entered (ABase.al_fake L) lo sp top fake) orig entered ->
    munch (writes L top fake) m mf ->
    rw_cells psegsAUS orig (shadow_of (top-64)) [CB 8 (repeat (Z_to_bv 8 0) 8)] ->
    (fake=0 -> rw_cells psegsAUS mf sh (repeat (C1 (Z_to_bv 8 0)) 8)) ->
    forall a, outside (CharNativeMemoryAU.completed (ABase.al_fake L) lo sp) (bv_unsigned a) ->
      m a=entered a -> mf a=orig a.
  Proof.
    intros fb sh live LOW ROOM TOP S HP OPEN CLO ZERO END a OUT MIDDLE. subst sh fb.
    unfold CharNativeMemoryAU.entered in OPEN. unfold writes in CLO. unfold CharNativeMemoryAU.completed in OUT.
    cbn [outside fst snd] in OUT. destruct (Z.eq_dec fake 0) as [->|N].
    - rewrite Z.eqb_refl in OPEN,CLO. specialize (END eq_refl). rewrite Z.eqb_refl in END.
      unfold CharNativeMemoryAU.windows,CharNativeMemoryAU.ranges in OPEN. 
      destruct (Z_lt_ge_dec (bv_unsigned a) (shadow_of (top-64)));[|destruct (Z_lt_ge_dec (bv_unsigned a) (shadow_of (top-64)+8))].
      1,3: rewrite CLO,MIDDLE,OPEN;cbn [outside app fst snd];intuition lia.
      eapply zero_restored;[exact ZERO|exact END| |lia].
      pose proof (@RunDraw.atop_range rc) as ATR. unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia.
    - assert (E:(fake=?0)=false) by (apply Z.eqb_neq;exact N). rewrite E in OPEN,CLO. unfold live in HP. rewrite E in HP.
      pose proof HP as (_ & _ & _ & FAK).
      pose proof (AFake_iface.afake_lb L _ m 0 fake 64 FAK (or_introl eq_refl)) as
        (_ & _ & _ & _ & BEG & FIN & _ & _ & pos & _ & _ & _ & FLAG).
      assert (SH:shadow_of (ABase.al_fake L)<=shadow_of fake /\
        shadow_of fake+8<=shadow_of (ABase.al_fake L)+AFake_iface.FAKESZ/8) by
        (clear -BEG FIN;unfold shadow_of,AFake_iface.FAKESZ in *;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
      rewrite CLO,MIDDLE,OPEN;[reflexivity|unfold CharNativeMemoryAU.completed;cbn [outside fst snd];tauto|].
      cbn [outside app fst snd]. unfold AFake_iface.FAKESZ in *. intuition lia.
  Qed.
  Lemma footprint L R st blocks orig m mf lo sp top fake :
    let fb:=if fake=?0 then top-64 else fake in let sh:=shadow_of fb in
    let live:=if fake=?0 then blocks else ABase.mkABlock (ABase.ABFake 0) fake 64::blocks in
    ATOP+4096<=lo -> lo+4096<=top -> top<=sp-96 -> sp<2^47 ->
    heap L R st live m -> munch (CharNativeMemoryAU.entered (ABase.al_fake L) lo sp top fake) orig m ->
    munch (writes L top fake) m mf ->
    rw_cells psegsAUS orig (shadow_of (top-64)) [CB 8 (repeat (Z_to_bv 8 0) 8)] ->
    (fake=0 -> rw_cells psegsAUS mf sh (repeat (C1 (Z_to_bv 8 0)) 8)) ->
    munch (CharNativeMemoryAU.completed (ABase.al_fake L) lo sp) orig mf.
  Proof.
    intros fb sh live LOW ROOM TOP HIGH HP OPEN CLO ZERO END a OUT.
    eapply (footprint_at L R st blocks orig m m mf lo sp top fake); try eassumption; reflexivity.
  Qed.
  Lemma previous L R st blocks orig m mf lo sp top fake :
    let live:=if fake=?0 then blocks else ABase.mkABlock (ABase.ABFake 0) fake 64::blocks in
    ATOP+4096<=lo -> lo+4096<=top -> top<=sp-96 -> sp<2^47 -> top mod 8=0 ->
    heap L R st live m -> CharNativeClientsAU.keeps_fake blocks orig m ->
    munch (writes L top fake) m mf -> CharNativeClientsAU.keeps_fake blocks orig mf.
  Proof.
    intros live LO ROOM TOP S T8 HP FIRST LAST cls b n a I INR.
    destruct (CharNativeClientsAU.outside_old L R st blocks m fake lo sp top cls b n a HP I LO ROOM TOP S T8 INR) as [D SH].
    destruct (FIRST cls b n a I INR) as [ONE TWO].
    unfold CharNativeClientsAU.local_writes in D,SH. unfold writes in LAST.
    destruct (fake=?0);cbn [outside app fst snd] in *.
    all: split;[rewrite LAST,ONE|rewrite LAST,TWO];cbn [outside app fst snd];intuition lia.
  Qed.
End Cleanup.
