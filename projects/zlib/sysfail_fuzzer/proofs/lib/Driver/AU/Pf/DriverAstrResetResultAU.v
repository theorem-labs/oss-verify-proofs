(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrResetCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamSourceAU DeflateResetCallA DeflateTuneSuffixAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ASpPresSAU ArmFrameKitSA A_hsiteS LibRepAP BlkFactsKA ShadowKitA ShzArithA ArmHsetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateReset_siteSA deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StreamFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section Result.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Local Notation ctx13 := (B.ctx13 resv).
Local Notation st13c := (B.st13c LR HP AI).
Local Notation room13 := B.room13.
Local Notation src13 := B.src13.
Local Notation rs_post13 := (B.rs_post13 LR HP AI).
Local Notation hs13 := B.hs13.

Lemma adler F R d s m c slot n z ds :
  MemInvAc LR HP AI F R d s m c -> (slot<16)%N ->
  nthN slot (d_h d) h_empty = {| h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=n |} ->
  B.adl13 R m (nthN slot (pws c) 0) (zs_adler z).
Proof.
  intros closed small at_slot. destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI F R d s m c) closed)
    as (LA & LBL & er & opened). destruct opened as (_ & _ & _ & _ & _ & heap & [(HA & table) _] & _).
  pose proof table as (_ & (_ & slots) & _). pose proof (slots (N.to_nat slot) ltac:(lia)) as stream.
  rewrite <- !KitFacts.nthN_nth,at_slot in stream. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.kind_ofA h_p h_n h_kind] in stream.
  destruct stream as (_ & _ & (bi & in_pay & base & size) & rep). set (pv:=nthN slot (pws c) 0) in *.
  destruct (StreamSourceAU.from_deflate _ _ _ _ _ _ rep) as (mp & _ & (fields & _) & gt & align & sh).
  destruct (fields StreamFields.Adler) as (range & cell).
  assert (in_heap:In bi (ac_lb F ++ LA ++ LBL)) by (apply in_or_app;right;apply in_or_app;left;exact (deflateReset_siteSA_proof.pay_arena_InDR _ _ in_pay)).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m bi heap in_heap) as (_ & _ & upper).
  destruct bi as [[pb ab] kb]. cbn [ab3_addr ab3_size fst snd] in base,size,upper.
  pose proof (@ATOP_hi rc). assert (endp:pv+112<=2^47) by lia.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ m pb ab kb (pv+96) 8 heap (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_l F LA LBL _ in_heap)
    ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & fp & sh_range).
  split;[exact gt|]. split;[exact endp|]. split;[exact range|]. split;[exact cell|]. split.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m pv 112 (pv+96) 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) sh) as byte.
    unfold shz0 in byte. replace (nshz (pv+96) 1) with 1%nat in byte by (unfold nshz;replace (pv+96+1-1) with (pv+96) by lia;rewrite Z.sub_diag;reflexivity).
    exact byte.
  - split;[exact fp|]. split;[|exact align]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in sh_range.
    eapply ExecF.rng_sub';[exact sh_range|]. unfold AsanEmbed.shad,AsanEmbed.ASHOFF,SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia.
Qed.
Definition returned (F:actxA) (R:footprint) FB d0 d s m c sv hw slot hn ds' zr pv
 (ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:word) (fr:bvmap 5 word) (ms:machine_state) :=
 exists fc' mx, (exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  ms=MS (mkR ra (wz(ac_s1 F)) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9
       (wz(zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
       fr (ret_pc ra) fc' None mx (seg_rom psegsAUS)) /\
 frm0 fc' /\ -2^31<=zr_rc zr<2^31 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
 st13c F FB R (hs13 d slot (zr_strm zr) ds' hn) s mx c sv hw /\
 src13 (hs13 d slot (zr_strm zr) ds' hn) c slot hn (zr_strm zr) ds' pv hw /\
 room13 d0 21 (hs13 d slot (zr_strm zr) ds' hn) /\
 B.adl13 R mx pv (zs_adler(zr_strm zr)) /\
 (zr_rc zr=0 -> ds_status ds'=INIT_STATE \/ ds_status ds'=GZIP_STATE).
Lemma call_at : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) (hnv : Z) (z : zstrm) (ds ds' : deflate_state) (zr : ZRet) (pv : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx13 F FB sv -> st13c F FB RNG d s m c sv hw -> room13 d0 21 d ->
    bv_unsigned ra mod 2=0 -> frm0 fc ->
    src13 d c slot hnv z ds pv hw ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z) = (ds', zr) ->
    evtFA psegsAUS RNG (returned F RNG FB d0 d s m c sv hw slot hnv ds' zr pv ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR)
      (MS (mkR ra (wz(ac_s1 F)) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz pv)
        a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        FR (wz AddrAUS.f_deflateReset) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d0 d s m c sv hw slot hn z ds ds' zr pv t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 FR fc
    (ok & top & bk & len & reserve) (fp & closed & ((lo & mid & df) & cell) & fk) (room & gz & mf & di)
    even f0 (ptr & -> & small & nr & at_slot & pws_eq) model.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok bk) as (site & _). pose proof ok as (align & _).
  assert (space:ac_s1 F<=ac_sp F-32) by (unfold SAU_DS_FRAME in top;lia).
  assert (sp16:ac_s1 F mod 16=0) by (unfold SAU_DS_FRAME in top; Z.div_mod_to_equations;lia).
  assert (disjoint:FB+1024<=V_A F \/ V_A F+SAU_V_SIZE<=FB).
  { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) closed) as (LA & LBL & er & opened).
    exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c LA LBL er ok opened)). }
  rewrite <-pws_eq. eapply ExecF.evtF_mono.
  { eapply (DriverAstrResetCallAU.reset (arm_ctxA F FB) R (ac_s1 F) d s m c slot z ds hn);
      [exact site|exact fp|exact closed|exact space|exact sp16| |exact di|exact small|exact at_slot|exact even|exact f0].
    change (ac_sp F-ARM_STACK_A+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateReset_siteSA.DEFLATERESET_DEPTH_SA<=ac_s1 F).
    unfold ARM_STACK_A,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateReset_siteSA.DEFLATERESET_DEPTH_SA,SAU_DS_FRAME in *;lia. }
  intros ms p. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateReset_siteSA.dreset_postSA in p. rewrite model in p.
  destruct p as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fc' & m' & -> & f0' & rc_range & inv' & di' & pres & mono & same).
  exists fc',m'. split;[do 14 eexists;reflexivity|].
  split;[exact f0'|]. split;[exact rc_range|]. split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres];intros a h;right;exact h|].
  destruct (DeflateTuneSuffixAU.tune_frames05 AI F FB lo mid sv m m' disjoint pres same df fk) as (df' & fk').
  assert (cell':rw_cells psegsAUS m' (ac_s1 F+112) [C8 (wz hn)]).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact cell|].
    pose proof (rw_cells_bound _ _ _ _ cell) as bounds. intros x hx;apply same;lia. }
  split;[exact (conj fp (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid df')) cell') fk')))|].
  assert (slot':nthN slot (d_h (hs13 d slot (zr_strm zr) ds' hn)) h_empty = {|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def (zr_strm zr) ds');h_n:=hn|}).
  { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.nthN_setHS_same. pose proof (vw_h_len _ (di_wf _ di));lia. }
  split;[unfold src13;rewrite pws_eq;exact (conj ptr (conj eq_refl (conj small (conj nr (conj slot' eq_refl)))))|].
  split;[exact (conj room (conj gz (conj (SA_A05_proof_3.tune_mf_slot05 _ _ _ _ _ _ _ mf) di')))|].
  split;[eapply adler;[exact inv'|exact small|exact slot']|].
  intro rc_ok. pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as init. rewrite model in init. exact (init rc_ok).
Qed.
Lemma reset : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) (hnv : Z) (z : zstrm) (ds ds' : deflate_state) (zr : ZRet) (pv : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx13 F FB sv -> st13c F FB RNG d s m c sv hw -> room13 d0 21 d ->
    frm0 fc ->
    src13 d c slot hnv z ds pv hw ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z) = (ds', zr) ->
    evtFA psegsAUS RNG (rs_post13 F FB RNG d0 d s m sv hw slot hnv ds' zr pv s6 s7 s8 s9 s10 s11)
      (MS (arm_regsSAU F FB (wz pv) (wz SA13_RET_RESET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) a1
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_deflateReset) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d0 d s m c sv hw slot hn z ds ds' zr pv t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc ctx state room f0 src model.
  unfold arm_regsSAU. eapply ExecF.evtF_mono.
  - eapply call_at;[exact ctx|exact state|exact room|vm_compute;reflexivity|exact f0|exact src|exact model].
  - intros ms (fc' & mx & (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & ->) & facts).
    exists fc',mx,c. split;[|exact facts]. unfold B.ret13.
    rewrite (MState.ret_pc_even SA13_RET_RESET) by (vm_compute;intuition congruence).
    do 16 eexists;reflexivity.
Qed.
End Result.
