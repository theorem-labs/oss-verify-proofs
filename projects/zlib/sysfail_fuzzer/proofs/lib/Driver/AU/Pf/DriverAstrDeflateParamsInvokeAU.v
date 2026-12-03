(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsPendingAU DriverAstrDeflateParamsReturnAU
  DriverAstrDeflateParamsMarkAU DriverAstrDeflateParamsScopeAU DeflateParamsNativeA DeflateParamsSlotAU DeflatePrimeBodyA DeflateParamsAfterA DeflateParamsBufferA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmHsetSA A_hinsPfA LibRepAP A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz DeflateApi2.
Import ListNotations. Local Open Scope Z_scope.
Module Q := DeflatePrimeBodyA.
Module P := DriverAstrDeflateParamsPendingAU.
Module Scope := DriverAstrDeflateParamsScopeAU.

Section Calls.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem through_located F FB R d0 d s m c sv hw idx hn z ds pv so oc lvl strategy ds' zr prc pend bits
    t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let used:=Z.lor hn 256 in let next:=DeflateParamsSlotAU.hsd04 idx (zr_strm zr) ds' used d in
  Q.ctx09 resv F FB sv -> Scope.frame F FB R d s m c sv hw (wz 0) (wz 0) ->
  Q.room09 d0 21 d -> dblk d -> DeflateParamsSlotAU.held04 d idx z ds used -> nthN idx (pws c) 0=pv ->
  0<so<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] -> 0<=oc<=16384 ->
  ZdDeflRepA.zs_cursorsA m pv 0 0 so oc -> rw_cells psegsAUS m (ac_s1 F+48) [C8 (wz (FB+432))] ->
  -1<=lvl<=9 -> 0<=strategy<=4 -> frm0 fc ->
  DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl strategy=(ds',zr) ->
  DeflateApi2.deflatePending14_m ds'=(prc,pend,bits) ->
  evtFA psegsAUS R (fun ms => exists mid la lb ha a0,
    DeflateParamsNativeA.returned (arm_ctxA F FB) R d s m la lb ha pv so oc ds ds' zr mid /\ rw_cells psegsAUS mid AddrAUS.d_sc_out [C8 (wz so)] /\
    Q.in_post09 AI Scope.frame F FB R d0 next s mid c sv hw (wz pend) (wz bits) (wz (FB+432)) P.pending_return
      (wz pv) (wz (zr_rc zr)) (wz (FB+416)) (wz lvl) (wz oc) (wz strategy) a0 ms /\
    -2^31<=zr_rc zr<2^31 /\ 0<=pend<2^31 /\ 0<=bits<2^31 /\ dblk next /\
    DeflateParamsSlotAU.held04 next idx (zr_strm zr) ds' used /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mid /\
    (forall a,ac_s1 F<=a<2^64 -> mid (Mem.wa a)=m (Mem.wa a)) /\
    munch [(FB+416,FB+420);(FB+432,FB+436);(ac_lo F,ac_s1 F)] mid (ms_mem ms) /\ wmono psegsAUS mid (ms_mem ms))
    (MS (arm_regsSAU F FB (wz (FB+416)) (wz P.params_return) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
      (wz pv) (wz lvl) (wz strategy) a3 a4 a5 a6 a7 (wz pv) (wz (FB+416)) (wz (FB+432))
      (wz lvl) (wz oc) (wz strategy) t3 t4 t5 t6) fr (wz AddrAUS.f_deflateParams) fc None m (seg_rom psegsAUS)).
Proof.
  intros used next ctx scoped room block held ptr positive global cap cursors saved level strat f0 params pending.
  pose proof ctx as (ok & top & fake & len & _). pose proof scoped as (fp & inv & _).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
  pose proof inv as (la & lb & er & opened). pose proof opened as (_ & _ & _ & _ & _ & _ & ((ha & table) & _) & _).
  pose proof ok as (align & _). unfold SAU_DS_FRAME in top.
  assert (sp16:ac_s1 F mod 16=0) by (Z.div_mod_to_equations;lia).
  eapply ExecF.evtF_cut.
  - unfold arm_regsSAU. eapply (DriverAstrDeflateParamsReturnAU.call (arm_ctxA F FB) R d0 d s m c la lb er ha
      idx pv so oc hn lvl strategy 21 z ds ds' zr);[exact site|exact fp|exact opened|exact table|exact room|exact block
      |exact held|exact ptr|exact positive|exact global|exact cap|exact cursors|exact level|exact strat| |exact sp16| | |exact f0|exact params].
    + change (ac_s1 F<=ac_sp F-32);lia.
    + change (ac_sp F-ARM_STACK_A+65536<=ac_s1 F). unfold ARM_STACK_A;lia.
    + vm_compute;reflexivity.
  - intros intermediate (public & inv' & kept & same & room' & block' & held').
    destruct public as (v0 & v1 & v2 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & t3' & t4' & t5' & t6' & fc' & mid & ->
      & f0' & range & writes & mono & memok & runtime & stack & shadow & result).
    cbn [ms_mem] in inv',kept,same.
    assert (located:rw_cells psegsAUS mid AddrAUS.d_sc_out [C8 (wz so)]).
    { assert (ordinary:DeflateParamsNativeA.H.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI
        (arm_ctxA F FB) R d s m c la lb er).
      { destruct opened as (vat & rel & wf & chain & scratch & heap & (obj & astr) & rest).
        exact (conj vat (conj rel (conj wf (conj chain (conj scratch (conj heap (conj obj rest))))))). }
      pose proof ordinary as (_ & _ & _ & _ & _ & heap & _).
      destruct (DeflateParamsBufferA.buffer (arm_ctxA F FB) R d s m c la lb er so oc ordinary positive global cap)
        as (op & _ & _ & scratch & _).
      pose proof table as (_ & (_ & slots) & _). pose proof (slots (N.to_nat idx) ltac:(destruct held;lia)) as hit.
      rewrite <-!KitFacts.nthN_nth,(proj2 held),ptr in hit. destruct hit as (_ & _ & (b & inlibs & base & span) & _).
      assert (listed:In b la) by (apply DeflateParamsNativeA.H.In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact inlibs).
      pose proof ok as (_ & ceiling & space & ab & high & _). unfold ARM_STACK_A in space.
      assert (unsigned:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply MState.unsigned_lit;pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia).
      rewrite unsigned in writes.
      rewrite app_assoc in writes.
      eapply (DeflateParamsAfterA.image_cells (arm_ctxA F FB) R d s m mid la lb pv so oc (ac_s1 F) ds b op
        site heap listed ltac:(lia) ltac:(lia) scratch cap ltac:(change (ac_lo F<=ac_s1 F<=ac_sp F);lia) writes mono);
        [vm_compute;easy|exact global]. }
    assert (new:Scope.frame F FB R next s mid c sv hw (wz 0) (wz 0)).
    { eapply DriverAstrDeflateParamsMarkAU.vm_after;[exact ctx|exact scoped|exact inv'|exact kept|exact same]. }
    assert (saved':rw_cells psegsAUS mid (ac_s1 F+48) [C8 (wz (FB+432))]).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact saved|].
      pose proof (rw_cells_bound _ _ _ _ saved). intros a in_cell. apply same;lia. }
    rewrite (MState.ret_pc_even P.params_return) by (vm_compute;intuition congruence).
    eapply ExecF.evtF_mono.
    + eapply (P.from_params resv F FB R d0 next s mid c sv hw (wz 0) (wz 0) idx (zr_strm zr) ds' used pv
        (zr_rc zr) lvl oc strategy prc pend bits fc');[exact ctx|exact new|exact room'|exact (proj1 held')|exact (proj2 held')
        |exact ptr|exact f0'|exact pending|exact saved'|]. do 16 eexists;reflexivity.
    + intros ms (pbound & bbound & a0 & post & mu & wm).
      exists mid,la,lb,ha,a0. split;[exact result|]. split;[exact located|]. split;[exact post|]. split;[exact range|].
      split;[exact pbound|]. split;[exact bbound|]. split;[exact block'|]. split;[exact held'|].
      split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.presFA_winArmHS;exact kept|exact (conj same (conj mu wm))].
Qed.
Theorem through F FB R d0 d s m c sv hw idx hn z ds pv so oc lvl strategy ds' zr prc pend bits
    t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let used:=Z.lor hn 256 in let next:=DeflateParamsSlotAU.hsd04 idx (zr_strm zr) ds' used d in
  Q.ctx09 resv F FB sv -> Scope.frame F FB R d s m c sv hw (wz 0) (wz 0) ->
  Q.room09 d0 21 d -> dblk d -> DeflateParamsSlotAU.held04 d idx z ds used -> nthN idx (pws c) 0=pv ->
  0<so<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] -> 0<=oc<=16384 ->
  ZdDeflRepA.zs_cursorsA m pv 0 0 so oc -> rw_cells psegsAUS m (ac_s1 F+48) [C8 (wz (FB+432))] ->
  -1<=lvl<=9 -> 0<=strategy<=4 -> frm0 fc ->
  DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl strategy=(ds',zr) ->
  DeflateApi2.deflatePending14_m ds'=(prc,pend,bits) ->
  evtFA psegsAUS R (fun ms => exists mid la lb ha a0,
    DeflateParamsNativeA.returned (arm_ctxA F FB) R d s m la lb ha pv so oc ds ds' zr mid /\
    Q.in_post09 AI Scope.frame F FB R d0 next s mid c sv hw (wz pend) (wz bits) (wz (FB+432)) P.pending_return
      (wz pv) (wz (zr_rc zr)) (wz (FB+416)) (wz lvl) (wz oc) (wz strategy) a0 ms /\
    -2^31<=zr_rc zr<2^31 /\ 0<=pend<2^31 /\ 0<=bits<2^31 /\ dblk next /\
    DeflateParamsSlotAU.held04 next idx (zr_strm zr) ds' used /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mid /\
    (forall a,ac_s1 F<=a<2^64 -> mid (Mem.wa a)=m (Mem.wa a)) /\
    munch [(FB+416,FB+420);(FB+432,FB+436);(ac_lo F,ac_s1 F)] mid (ms_mem ms) /\ wmono psegsAUS mid (ms_mem ms))
    (MS (arm_regsSAU F FB (wz (FB+416)) (wz P.params_return) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
      (wz pv) (wz lvl) (wz strategy) a3 a4 a5 a6 a7 (wz pv) (wz (FB+416)) (wz (FB+432))
      (wz lvl) (wz oc) (wz strategy) t3 t4 t5 t6) fr (wz AddrAUS.f_deflateParams) fc None m (seg_rom psegsAUS)).
Proof.
  intros used next ctx scope room block held ptr pos cell cap cursors saved lv st f0 params query.
  eapply ExecF.evtF_mono.
  - eapply (through_located F FB R d0 d s m c sv hw idx hn z ds pv so oc lvl strategy ds' zr prc pend bits);
      eassumption.
  - intros last (mid & la & lb & ha & a0 & native & _ & post).
    exists mid,la,lb,ha,a0. exact (conj native post).
Qed.
End Calls.
