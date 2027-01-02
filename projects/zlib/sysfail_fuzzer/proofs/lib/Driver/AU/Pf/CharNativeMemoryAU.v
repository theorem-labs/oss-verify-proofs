(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells RunConst InitMem AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Import ListNotations.
Open Scope Z_scope.
Section Ranges.
  Context {rc:runConstT}.
  Definition ranges arena size lo sp top := [(lo,sp);(arena,arena+size);
    (shadow_of arena,shadow_of arena+size/8);(shadow_of (top-64),shadow_of (top-64)+8)].
  Definition windows arena := ranges arena AFake_iface.FAKESZ.
  Definition completed arena lo sp := [(lo,sp);(arena,arena+AFake_iface.FAKESZ);
    (shadow_of arena,shadow_of arena+AFake_iface.FAKESZ/8)].
  Definition entered arena lo sp top fake := if fake=?0 then windows arena lo sp top else completed arena lo sp.
  Lemma entered_within arena lo sp top f m m' :
    munch (entered arena lo sp top f) m m' -> munch (windows arena lo sp top) m m'.
  Proof.
    unfold entered. destruct (f=?0);[tauto|]. intros M x O. apply M.
    unfold completed,windows,ranges in *. cbn [outside fst snd] in *;tauto.
  Qed.
  Lemma setup_frame arena lo sp top fake m m0 m1 m2 :
    let fb:=if fake=?0 then top-64 else fake in
    lo+4096<=top -> sp-127<=top<=sp-96 -> arena mod 8=0 ->
    (fake<>0 -> arena<=fake /\ fake+64<=arena+AFake_iface.FAKESZ) ->
    munch [(sp-96,sp)] m m0 ->
    munch [(top-208,top);(arena,arena+AFake_iface.FAKESZ);
      (AsanEmbed.shad arena,AsanEmbed.shad arena+AsanEmbed.shlen AFake_iface.FAKESZ)] m0 m1 ->
    munch ((if fake=?0 then [(top-4096,top-4096+8)] else [])++
            [(top+16,top+24);(fb,fb+24);(shadow_of fb,shadow_of fb+8)]) m1 m2 ->
    munch (entered arena lo sp top fake) m m2.
  Proof.
    cbv zeta. intros ROOM TOP AL GRANT MU0 MU1 MU2 a OUT.
    assert (SH:AsanEmbed.shad arena=shadow_of arena) by (unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,SHB;lia).
    assert (SN:AsanEmbed.shlen AFake_iface.FAKESZ=AFake_iface.FAKESZ/8) by reflexivity.
    rewrite SH,SN in MU1. destruct (Z.eq_dec fake 0) as [->|NF].
    - unfold entered,windows,ranges in OUT. rewrite Z.eqb_refl in OUT,MU2. cbn [outside fst snd] in OUT. change (m2 a=m a). rewrite MU2,MU1,MU0;cbn [outside app fst snd];intuition lia.
    - assert (N:(fake=?0)=false) by (apply Z.eqb_neq;exact NF). unfold entered,completed in OUT. rewrite N in MU2,OUT. cbn [outside fst snd] in OUT.
      destruct (GRANT NF) as [F0 F1].
      assert (FSH:shadow_of arena<=shadow_of fake /\ shadow_of fake+8<=shadow_of arena+AFake_iface.FAKESZ/8).
      { clear -F0 F1 AL. unfold shadow_of,AFake_iface.FAKESZ. unfold AFake_iface.FAKESZ in F1.
        rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations;lia. }
      rewrite MU2,MU1,MU0;cbn [outside app fst snd];intuition lia.
  Qed.

  Lemma shadow_byte a b n :
    ABase.ablk b (b+n) -> b<=a<b+n ->
    forall y,0<=y<2^47 -> shadow_of y<>a.
  Proof.
    intros A IN y R E. subst a. pose proof (ABase.shad_in_band y R) as BAND.
    replace (AsanEmbed.shad y) with (shadow_of y) in BAND by (unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,SHB;lia).
    apply (ABase.ablk_clear_band b (b+n) (shadow_of y) A ltac:(lia)). exact IN.
  Qed.

  Lemma block_outside arena size lo sp top b n :
    0<=size -> ABase.ablk arena (arena+size) -> arena mod 8=0 ->
    ABase.ablk b (b+n) -> (b+n<=arena \/ arena+size<=b) ->
    ATOP+4096<=lo -> lo+4096<=top -> top<=sp-96 -> sp<2^47 -> top mod 8=0 ->
    forall a,b<=a<b+n -> outside (ranges arena size lo sp top) (bv_unsigned (Z_to_bv 64 a)) /\
                          outside (ranges arena size lo sp top) (bv_unsigned (Z_to_bv 64 (shadow_of a))).
  Proof.
    intros POS ARENA AM B APART LOW ROOM T S TM a IN.
    pose proof (ABase.ablk_lin _ _ B) as (_ & BP & BAT & B47).
    pose proof (ABase.ablk_lin _ _ ARENA) as (_ & RP & RAT & R47).
    pose proof (@RunDraw.atop_range rc) as ATR.
    assert (SH:0<=shadow_of a<lo).
    { clear -IN BP BAT B47 LOW ATR. unfold shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia.
      Z.div_mod_to_equations;lia. }
    assert (band: ~ (arena<=shadow_of a<arena+size)).
    { eapply (ABase.ablk_clear_band _ _ _ ARENA). pose proof (ABase.shad_in_band a ltac:(lia)) as K.
      replace (AsanEmbed.shad a) with (shadow_of a) in K by (unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,SHB;lia). lia. }
    assert (other:forall x n',0<=x -> x+8*n'<=2^47 -> 0<=n' -> ~ (shadow_of x<=a<shadow_of x+n')).
    { intros x k X Y NON [A0 A1].
      pose proof (shadow_byte a b n B IN (x+8*(a-shadow_of x)) ltac:(lia)) as N.
      apply N. unfold shadow_of at 1. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
      replace (8*(a-shadow_of x)) with ((a-shadow_of x)*8) by ring. rewrite Z.div_add by lia.
      unfold shadow_of;rewrite Z.shiftr_div_pow2 by lia;lia. }
    assert (OFFR:=other arena (size/8) RP ltac:(Z.div_mod_to_equations;lia) ltac:(Z.div_mod_to_equations;lia)).
    assert (OFFS:=other (top-64) 8 ltac:(lia) ltac:(lia) ltac:(lia)).
    assert (ASH:shadow_of a<shadow_of arena \/ shadow_of arena+size/8<=shadow_of a).
    { clear -APART IN AM. unfold shadow_of in *. rewrite !Z.shiftr_div_pow2 by lia.
      Z.div_mod_to_equations;lia. }
    assert (TSH:shadow_of a<shadow_of (top-64)).
    { clear -BAT LOW ROOM IN TM. unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations;lia. }
    assert (U:forall z,0<=z<2^64 -> bv_unsigned (Z_to_bv 64 z)=z) by (intros z ZR;rewrite Z_to_bv_unsigned;change (z mod (2^64)=z);now apply Z.mod_small).
    split;rewrite U by lia;unfold ranges;cbn [outside fst snd];intuition lia.
  Qed.
  Lemma block_bytes arena size lo sp top b n m m' :
    0<=size -> ABase.ablk arena (arena+size) -> arena mod 8=0 ->
    ABase.ablk b (b+n) -> (b+n<=arena \/ arena+size<=b) ->
    ATOP+4096<=lo -> lo+4096<=top -> top<=sp-96 -> sp<2^47 -> top mod 8=0 ->
    munch (ranges arena size lo sp top) m m' ->
    forall a,b<=a<b+n -> m' (Z_to_bv 64 a)=m (Z_to_bv 64 a) /\
                          m' (Z_to_bv 64 (shadow_of a))=m (Z_to_bv 64 (shadow_of a)).
  Proof.
    intros S E AM B A L R T SP TM MU a IN.
    destruct (block_outside arena size lo sp top b n S E AM B A L R T SP TM a IN) as [D SH].
    split;apply MU;assumption.
  Qed.
  Lemma allocated_bytes L R st blocks m m' lo sp top :
    AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L R st blocks m ->
    ATOP+4096<=lo -> lo+4096<=top -> top<=sp-96 -> sp<2^47 -> top mod 8=0 ->
    munch (windows (ABase.al_fake L) lo sp top) m m' ->
    forall p b n,In (ABase.mkABlock (ABase.ABHeap p) b n) blocks ->
      0<n /\ (forall a,b<=a<b+n -> m' (Z_to_bv 64 a)=m (Z_to_bv 64 a) /\
                                   m' (Z_to_bv 64 (shadow_of a))=m (Z_to_bv 64 (shadow_of a))).
  Proof.
    intros AH LO ROOM TOP S TM MU p b n I.
    pose proof (AInstanceFSAU.AHI_fake_geo _ _ _ _ _ AH) as (_ & AG & _).
    pose proof (AInstanceFSAU.AHI_hb_fake _ _ _ _ _ _ _ _ AH I) as GAP.
    pose proof (AMalloc_iface.AI_block AInstanceFSAU.AI_SA _ _ _ _ _ _ _ _ AH I) as (SZ & (B & _) & _).
    split;[lia|].
    eapply (block_bytes (ABase.al_fake L) AFake_iface.FAKESZ);try solve [eassumption|unfold AFake_iface.FAKESZ;lia]. unfold ABase.al_fake. Z.div_mod_to_equations;lia.
  Qed.
  Lemma marked_heap L R st blocks m m' lo sp top fake :
    let real:=fake=?0 in let fb:=if real then top-64 else fake in
    let live:=if real then blocks else ABase.mkABlock (ABase.ABFake 0) fake 64::blocks in
    AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L R st live m ->
    ATOP+4096<=lo -> lo+4096<=top -> top+24<=sp -> sp<2^47 -> top mod 8=0 ->
    (fake<>0 -> fake mod 8=0) -> wmono psegsAUS m m' ->
    munch ((if real then [(top-4096,top-4096+8)] else [])++[(top+16,top+24);(fb,fb+24);(shadow_of fb,shadow_of fb+8)]) m m' ->
    AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L R st live m'.
  Proof.
    cbv zeta. intros HP LOW ROOM TOP S T8 F8 WM MU.
    eapply AMalloc_iface.AI_frame;[exact HP|exact MU|exact WM|].
    destruct (Z.eq_dec fake 0) as [->|N].
    - rewrite Z.eqb_refl. cbn [app]. repeat (apply Forall_cons || apply Forall_nil);cbn [fst snd].
      all: try solve [left;left;lia].
      right;right;left. unfold shadow_of,SHB,AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia.
      clear -TOP S ROOM LOW T8. Z.div_mod_to_equations;lia.
    - assert (E:(fake=?0)=false) by (apply Z.eqb_neq;exact N). rewrite E. cbn [app].
      repeat (apply Forall_cons || apply Forall_nil);cbn [fst snd].
      + left;left;lia.
      + left;right;right. exists 0,fake,64. split;[left;reflexivity|lia].
      + right;right;right;right. exists 0,fake,64. split;[left;reflexivity|].
        specialize (F8 N). unfold shadow_of,SHB,AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia.
        Z.div_mod_to_equations;lia.
  Qed.
End Ranges.
