(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DictionaryRegionA DriverAstrDeflateParamsLiveAU DriverAstrDeflateParamsNoteAU
  DriverAstrDeflateParamsRegionAU DriverAstrDeflateParamsScopeAU DeflatePrimeBodyA DeflateParamsSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA ASpKitSAU ArmLocalKitSA ArmFrameKitSA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A04_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
Import ListNotations. Local Open Scope Z_scope.
Module Live:=DriverAstrDeflateParamsLiveAU.
Module Note:=DriverAstrDeflateParamsNoteAU.
Module Region:=DriverAstrDeflateParamsRegionAU.
Module Q:=DeflatePrimeBodyA.
Module S:=DriverAstrDeflateParamsScopeAU.
Definition line lv st zr pend bits:=SU_A04_H.dparams_line4U (lv mod 11-1) (st mod 5) (zr_rc zr) pend bits.
Lemma slots_keep F FB pv m mx:
  (forall a,ac_s1 F<=a<2^64 -> mx (Mem.wa a)=m (Mem.wa a)) ->
  Live.slots F FB pv m -> Live.slots F FB pv mx.
Proof.
  intros same (a & b & c & d & e & f & g).
  assert (keep:forall off v,0<=off -> rw_cells psegsAUS m (ac_s1 F+off) [C8 v] -> rw_cells psegsAUS mx (ac_s1 F+off) [C8 v]).
  { intros off v lo cell;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact cell|].
    pose proof (rw_cells_bound _ _ _ _ cell). intros j inside;apply same;lia. }
  unfold Live.slots;repeat (split;[eapply keep;[lia|eassumption]|]);eapply keep;[lia|eassumption].
Qed.
Section Diagnostic.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition reported F FB R d0 m0 sv slot hn ds' zr pv st cap pend bits (r:unit*DS) sx Rx last : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\ exists c mx a0 fx,
    Q.ret09 F FB (wz (FB+432)) Note.note_return a0 (wz pv) (wz (zr_rc zr)) (wz (FB+416)) (wz (zr_rc zr)) (wz (Z.of_N cap)) (wz (st mod 5)) fx mx last /\
    frm0 fx /\ S.frame F FB Rx (snd r) sx mx c sv (wz hn) (wz pend) (wz bits) /\ Q.room09 d0 22 (snd r) /\
    DeflateParamsSlotAU.held04 (snd r) slot (zr_strm zr) ds' (Z.lor hn 256) /\ nthN slot (pws c) 0=pv /\
    0<=Z.of_N cap<=16384 /\ -2^31<=zr_rc zr<2^31 /\ 0<=zlength (zr_output zr)<=Z.of_N cap /\
    Live.slots F FB pv mx /\ rw_cells psegsAUS mx (pv+32) [C4 (wz (Z.of_N cap-zlength (zr_output zr)))] /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 mx.

Theorem emit_with_writes F FB R d0 s m0 sv slot hn ds pv so lv st cap ds' zr pend bits d ms :
  Q.ctx09 resv F FB sv ->
  Live.pending F FB R d0 s m0 sv slot hn ds pv so lv st ((cap,ds',zr,pend,bits),d) s R ms ->
  implMDA R (znote psa_so set_so_psa (line lv st zr pend bits) d) s (fun r sx Rx last=>reported F FB R d0 m0 sv slot hn ds' zr pv st cap pend bits r sx Rx last /\
    munch (Region.Note.noteWA (arm_ctxA F FB) (ac_s1 F)) (ms_mem ms) (ms_mem last) /\ wmono psegsAUS (ms_mem ms) (ms_mem last)) ms.
Proof.
  intros ctx (_ & _ & bound & dc & c & before & mid & la & lb & ha & a0 & native & post & rr & pr & br & block & held & ptr & locals & pf0 & same & writes & mono).
  destruct post as (fc & m & ret & f0 & pf1 & scope & room).
  pose proof ret as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & E).
  assert (mem:ms_mem ms=m) by (rewrite E;reflexivity). rewrite mem in writes,mono. clear E.
  destruct (Region.stream resv F FB R d s m c sv slot (zr_strm zr) ds' _ pv ctx (proj1 (proj2 scope)) held ptr) as (sep & area).
  pose proof ctx as (ok & top & fake & len & reserved).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.slot_bandsA FB fake) as (fb & fhi & sh & shi & cap0 & atop).
  pose proof ok as (_ & floor & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  assert (same1:forall a,ac_s1 F<=a<2^64 -> m (Mem.wa a)=mid (Mem.wa a)).
  { intros a hi. apply writes. rewrite Mem.wa_unsigned by (pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia).
    cbn [outside fst snd];intuition lia. }
  pose proof (slots_keep _ _ _ _ _ same locals) as midloc. pose proof (slots_keep _ _ _ _ _ same1 midloc) as loc.
  pose proof loc as (_ & _ & _ & _ & _ & _ & c88). pose proof native as (_ & (_ & _ & _ & avail) & _ & size & _).
  assert (avail1:rw_cells psegsAUS m (pv+32) [C4 (wz (Z.of_N cap-zlength (zr_output zr)))]).
  { eapply rw_cells_transport;[exact avail|exact writes|exact mono|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.disjoint_from_sub;
      [exact sep|cbn;lia|cbn;lia]. }
  unfold line. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (Note.from_pending resv F FB R d0 d s m c sv (wz hn) pv (lv mod 11-1) (st mod 5) (Z.of_N cap) (zr_rc zr) pend bits a0 fc ms);
      first [eassumption|pose proof (Z.mod_pos_bound lv 11 ltac:(lia));lia|apply Z.mod_pos_bound;lia].
  - intros [u dx] sx Rx last (grow & v & fx & mx & ret' & f0' & new & budget & setd & pf2 & same2 & wm & mu).
    split.
    { unfold reported. split;[exact grow|]. eexists;exists mx,v,fx. split;[exact ret'|]. split;[exact f0'|]. split;[exact new|]. split;[exact budget|].
    split.
    { rewrite setd. unfold Note.Call.vnote_dA;cbv zeta;repeat match goal with |- context[if ?b then _ else _]=>destruct b end;exact held. }
    split;[exact ptr|]. split;[exact bound|]. split;[exact rr|]. split;[unfold zlength in *;lia|]. split;[exact (slots_keep _ _ _ _ _ same2 loc)|].
    split.
    + eapply rw_cells_transport;[exact avail1|exact mu|exact wm|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.disjoint_from_sub;
      [exact area|cbn;lia|cbn;lia].
    + eapply B.presFA_trans13;[exact pf0|]. eapply B.presFA_trans13;eassumption. }
    pose proof ret' as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & E').
    rewrite mem,E';exact (conj mu wm).
Qed.
Theorem emit F FB R d0 s m0 sv slot hn ds pv so lv st cap ds' zr pend bits d ms :
  Q.ctx09 resv F FB sv ->
  Live.pending F FB R d0 s m0 sv slot hn ds pv so lv st ((cap,ds',zr,pend,bits),d) s R ms ->
  implMDA R (znote psa_so set_so_psa (line lv st zr pend bits) d) s (reported F FB R d0 m0 sv slot hn ds' zr pv st cap pend bits) ms.
Proof.
  intros ctx result. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (emit_with_writes F FB R d0 s m0 sv slot hn ds pv so lv st cap ds' zr pend bits d ms);eassumption.
  - intros r sx Rx last (post & _);exact post.
Qed.
Theorem emit_located F FB R d0 s m0 sv slot hn ds pv so lv st cap ds' zr pend bits d ms :
  Q.ctx09 resv F FB sv -> 0<so<2^64 ->
  Live.pending F FB R d0 s m0 sv slot hn ds pv so lv st ((cap,ds',zr,pend,bits),d) s R ms ->
  Live.output_evidence F FB so ((cap,ds',zr,pend,bits),d) ms ->
  implMDA R (znote psa_so set_so_psa (line lv st zr pend bits) d) s (fun r sx Rx last=>
    reported F FB R d0 m0 sv slot hn ds' zr pv st cap pend bits r sx Rx last /\
    rw_cells psegsAUS (ms_mem last) AddrAUS.d_sc_out [C8 (wz so)] /\
    rw_cells psegsAUS (ms_mem last) so [CB (length (zr_output zr)) (to_bytes (zr_output zr))] /\ Forall (fun b=>0<=b<256) (zr_output zr)) ms.
Proof.
  intros ctx positive post (mout & glob & bytes & typed & pmu & pwm).
  pose proof post as (_ & _ & capbound & dc & c & before & mid & la & lb & ha & a0 & (_ & _ & _ & size & _) &
    (fc & m & ret & f0 & pf & scope & room) & _).
  pose proof ret as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & E).
  assert (mem:ms_mem ms=m) by (rewrite E;reflexivity).
  assert (g:rw_cells psegsAUS (ms_mem ms) AddrAUS.d_sc_out [C8 (wz so)]) by
    (eapply rw_cells_transport;[exact glob|exact pmu|exact pwm|apply (Region.global resv F FB sv ctx)]).
  assert (sz:0<=zlength (zr_output zr)<=16384) by (unfold zlength in *;lia).
  pose proof (Region.output resv F FB R d s m c sv so (zlength (zr_output zr)) ctx (proj1 (proj2 scope)) positive
    ltac:(rewrite <-mem;exact g) sz) as (left & right).
  assert (keep:forall W mx my,munch W mx my -> wmono psegsAUS mx my -> disjoint_from W so (zlength (zr_output zr)) ->
    rw_cells psegsAUS mx so [CB (length (zr_output zr)) (to_bytes (zr_output zr))] ->
    rw_cells psegsAUS my so [CB (length (zr_output zr)) (to_bytes (zr_output zr))]).
  { intros W mx my mu wm apart cell; eapply rw_cells_transport;[exact cell|exact mu|exact wm|].
    cbn [cells_size csize]. now rewrite Nat.add_0_r. }
  pose proof (keep _ _ _ pmu pwm left bytes) as bp.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - exact (emit_with_writes F FB R d0 s m0 sv slot hn ds pv so lv st cap ds' zr pend bits d ms ctx post).
  - intros r sx Rx last (reported0 & nw & wm). split;[exact reported0|]. split.
    + eapply rw_cells_transport;[exact g|exact nw|exact wm|]. pose proof ctx as (ok & top & fake & _).
      eapply (DictionaryRegionA.static_scratch (arm_ctxA F FB) (ac_s1 F));
        [exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake))|
         change (ac_s1 F<=ac_sp F);unfold SAU_DS_FRAME in top;lia|cbn;tauto].
    + exact (conj (keep _ _ _ nw wm right bp) typed).
Qed.
End Diagnostic.
