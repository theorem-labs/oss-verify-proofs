(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsModelAU DriverAstrDeflateParamsDiagnosticAU
  DriverAstrDeflateParamsOutputAU DriverAstrDeflateParamsReportAU DriverAstrDeflateParamsMessageAU DriverAstrDeflateParamsLiveAU DriverAstrDeflateParamsNoteAU
  DriverAstrDeflateParamsCursorAccessAU DriverAstrDeflateParamsScopeAU DriverAstrDeflateParamsAU DeflateParamsBranchesAU
  DeflateParamsSlotAU DeflatePrimeBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A04_walk3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflatePrimeBodyA.
Module Live:=DriverAstrDeflateParamsLiveAU.
Module Model:=DriverAstrDeflateParamsModelAU.
Module Note:=DriverAstrDeflateParamsNoteAU.
Module Diag:=DriverAstrDeflateParamsDiagnosticAU.
Module Report:=DriverAstrDeflateParamsReportAU.
Module Msg:=DriverAstrDeflateParamsMessageAU.
Module S:=DriverAstrDeflateParamsScopeAU.
Section Complete.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem tail F FB R0 d0 m0 R d s m c sv slot hn ds pv so cap p q st a0 fc ms zr :
  Q.ctx09 resv F FB sv -> S.frame F FB R d s m c sv (wz hn) p q ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> Q.room09 d0 22 d ->
  DeflateParamsSlotAU.held04 d slot (zr_strm zr) ds (Z.lor hn 256) -> nthN slot (pws c) 0=pv -> -2^31<=zr_rc zr<2^31 ->
  0<=cap<=16384 -> 0<=zlength (zr_output zr)<=cap -> 0<so<2^64 ->
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] ->
  rw_cells psegsAUS m so [CB (length (zr_output zr)) (to_bytes (zr_output zr))] -> Forall (fun b=>0<=b<256) (zr_output zr) ->
  Live.slots F FB pv m -> rw_cells psegsAUS m (pv+32) [C4 (wz (cap-zlength (zr_output zr)))] -> frm0 fc ->
  Q.ret09 F FB (wz (FB+432)) Note.note_return a0 (wz pv) (wz (zr_rc zr)) (wz (FB+416)) (wz (zr_rc zr)) (wz cap) (wz st) fc m ms ->
  implMDA R (Model.tail zr d) s (DriverAstrDeflateParamsAU.returned F FB R0 d0 m0 sv) ms.
Proof.
  intros ctx old grow pf room held ptr rr cb size positive global payload typed (c40 & c48 & c56 & c64 & c72 & c80 & c88) avail f0 ret.
  pose proof ctx as (ok & top & fake & count & reserve). pose proof old as (fp & inv & _).
  destruct (DriverAstrDeflateParamsCursorAccessAU.open_fields resv F FB R d s m c sv (wz hn) slot (zr_strm zr) ds _ pv p q ctx old held ptr)
    as (ni & ai & no & ao & bands & aligned & img & upper & _ & _ & _ & shadows & dr & sr & stk & _).
  pose proof (shadows 32 ltac:(lia)) as sh32. pose proof (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ inv) as mi.
  pose proof (B.hn_num13 resv F FB sv ctx) as (_ & _ & spa).
  destruct bands as (p0 & ph & sp0 & sph & ps & sep & sf).
  pose proof (eq_refl:SHB=2147450880) as shbase.
  pose proof (shr3_leA pv ltac:(lia)) as shr. pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as r32.
  destruct ret as (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->).
  pose proof fp as (_ & _ & image & _). assert (rg:rng R AddrAUS.d_sc_out 8) by (eapply ExecF.rng_sub';[exact image|vm_compute;intuition congruence]).
  set (remaining:=cap-zlength (zr_output zr)) in *.
  assert (rembound:0<=remaining<=16384) by (unfold remaining;lia).
  apply B.implMDA_prefix13. unfold arm_regsSAU,Note.note_return. zstep. sh1 sh32. do 2 zstep. brF_t0 clear.
  do 5 zstep.
  try rewrite (sx32_small remaining) by lia. try rewrite (sx32_small cap) by lia.
  rewrite (SysStep.swrap32_small (cap+0)) by lia. rewrite Z.add_0_r.
  rewrite (SA_A04_walk3.bv_ltu_lit4A remaining cap) by lia.
  destruct (zr_output zr) as [|h tl] eqn:out.
  - assert (same:remaining=cap) by (unfold remaining;change (cap-0=cap);lia).
    rewrite same. try rewrite Z.ltb_irrefl. cbn [negb].
    do 3 zstep. apply ExecF.evtF_done.
    unfold Model.tail;rewrite out. eapply (Msg.finish resv F FB R0 d0 m0 R d s m c sv (wz hn) p q slot (zr_strm zr) ds _ pv (zr_rc zr) cap 22);
      first [eassumption|lia].
  - assert (nonempty:0<zlength (h::tl)) by (unfold zlength;cbn;lia).
    assert (lt:remaining<cap) by (unfold remaining;lia).
    assert (test:(remaining<?cap)=true) by (apply Z.ltb_lt;lia).
    rewrite test. cbn [negb]. zstep.
    change AddrAUS.d_sc_out with (Live.Setup.page + -920) in global,rg.
    do 7 zstep.
    try rewrite (MState.unsigned_lit remaining) by lia.
    try rewrite (SA_A04_walk3.swrap32_sub4A cap remaining rembound cb lt).
    assert (amount:cap-remaining=zlength (h::tl)) by (unfold remaining;lia).
    try rewrite amount. apply ExecF.evtF_done. unfold Model.tail;rewrite out.
    eapply (Report.finish resv F FB R0 d0 m0 R d s m c sv (wz hn) p q slot (zr_strm zr) ds _ pv so (zr_rc zr) cap (h::tl));
      first [eassumption|lia].
Qed.

Theorem loaded F FB R0 d0 m0 sv R d s m c slot hn z ds pv lv st so
    ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  Q.ctx09 resv F FB sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  S.frame F FB R d s m c sv (wz hn) (wz 0) (wz 0) -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m ->
  Q.room09 d0 21 d -> dblk d -> Q.src09 d c slot hn z ds pv (wz hn) -> frm0 fc ->
  0<=lv<256 -> 0<=st<256 -> 0<so<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] ->
  rw_cells psegsAUS m (ac_s1 F+80) [C8 (wz DeflateParamsBranchesAU.output_page)] -> rw_cells psegsAUS m (ac_s1 F+88) [C8 (wz (V_A F))] ->
  implMDA R (DriverAstrDeflateParamsAU.change_params slot hn z ds lv st (d_t d) d) s (DriverAstrDeflateParamsAU.returned F FB R0 d0 m0 sv)
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz so) a1 a2 a3 a4 a5 a6 a7
       (wz pv) (wz (FB+416)) (wz (FB+432)) (wz lv) (wz SHB) (wz st) t3 t4 t5 t6)
       fr (wz DeflateParamsBranchesAU.load_handle) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx grow scope pf room block src f0 lv8 st8 so0 global page vm.
  unfold implMDA. rewrite (Model.split_run slot hn z ds lv st d s ltac:(lia) ltac:(lia)).
  fold (implMDA R (bindD (Live.run slot hn z ds lv st) (Model.report lv st) d) s (DriverAstrDeflateParamsAU.returned F FB R0 d0 m0 sv)).
  eapply B.implMDA_bindD13.
  - eapply (Live.loaded_located resv F FB R d0 d s m c sv slot hn z ds pv so lv st);eassumption.
  - intros [[[[cap ds'] zr] pend] bits] dx sx Rx ms (post & extra).
    pose proof post as (-> & -> & _). unfold Model.report. eapply B.implMDA_bindD13.
    + eapply (Diag.emit_located resv F FB R d0 s m sv slot hn ds pv so lv st cap ds' zr pend bits dx ms);eassumption.
    + intros u dn sn Rn last ((grow' & cn & mn & v & fx & ret & f0' & current & budget & chosen & ptr & cb & rr & size & loc & avail & keep)
        & global' & data & typed).
      pose proof ret as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & E).
      assert (memory:ms_mem last=mn) by (rewrite E;reflexivity). rewrite memory in global',data.
      eapply (tail F FB R0 d0 m0 Rn dn sn mn cn sv slot hn ds' pv so (Z.of_N cap) _ _ (st mod 5) v fx last zr);
        first [eassumption|idtac].
      * eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption.
      * eapply B.presFA_trans13;eassumption.
Qed.
Theorem selected : DriverAstrDeflateParamsAU.selected resv.
Proof.
  apply DriverAstrDeflateParamsOutputAU.selected.
  intros F FB R0 d0 m0 sv R d s m c slot hn z ds pv lv st so
    ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ctx grow scope pf room block src f0 kit lv8 st8 out pos global page vm.
  exact (loaded F FB R0 d0 m0 sv R d s m c slot hn z ds pv lv st so ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ctx grow scope pf room block src f0 lv8 st8 pos global page vm).
Qed.
End Complete.
