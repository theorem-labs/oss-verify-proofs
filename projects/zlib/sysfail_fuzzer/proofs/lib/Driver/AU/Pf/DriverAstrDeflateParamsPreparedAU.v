(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsSetupAU DriverAstrDeflateParamsPendingAU
  DriverAstrDeflateParamsCapacityAU DriverAstrDeflateParamsScopeAU DriverAstrDeflateParamsCursorAccessAU
  DriverAstrDeflateParamsMarkAU DriverAstrDeflateParamsCursorAU DeflateParamsSlotAU DeflatePrimeBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A04_walk3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmHsetSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflatePrimeBodyA.
Module A:=DriverAstrDeflateParamsCursorAccessAU.
Module Setup:=DriverAstrDeflateParamsSetupAU.
Module C:=DriverAstrDeflateParamsCapacityAU.
Module P:=DriverAstrDeflateParamsPendingAU.
Module S:=DriverAstrDeflateParamsScopeAU.
Definition writes sp pv:=[(pv+32,pv+36);(sp+40,sp+48);(sp+72,sp+80)].

Section Prepare.
Context {rc:runConstT}.
Local Lemma walk R F FB pv cap lv st ao w40 w72 ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m :
  SA_A04_walk3.zsblk4 (ac_s1 F) pv -> pv mod 8=0 -> ac_s1 F mod 8=0 -> 0<=lv<256 -> 0<=st<256 ->
  mem_inv psegsAUS m -> rw_cells psegsAUS m (pv+32) [C4 ao] -> rw_cells psegsAUS m (ac_s1 F+40) [C8 w40] ->
  rw_cells psegsAUS m (ac_s1 F+72) [C8 w72] -> u8ro psegsAUS m (Z.shiftr (pv+32) 3+SHB) [Z_to_bv 8 0] ->
  rng R pv 40 -> rng R (Z.shiftr pv 3+SHB) 14 -> rng R (ac_s1 F+40) 56 ->
  evtFA psegsAUS R (fun last=>exists mx,
     last=MS (arm_regsSAU F FB (wz (FB+416)) (wz P.params_return) (wz (ac_gp F)) (wz RATP_A)
       t0 t1 t2 (wz pv) (wz (lv mod 11-1)) (wz (st mod 5)) a3 a4 a5 a6 a7 (wz pv) (wz (FB+416)) (wz (FB+432))
       (wz (lv mod 11-1)) (wz cap) (wz (st mod 5)) t3 t4 t5 t6) fr (wz AddrAUS.f_deflateParams) fc None mx (seg_rom psegsAUS) /\
     munch (writes (ac_s1 F) pv) m mx /\ wmono psegsAUS m mx /\ mem_inv psegsAUS mx /\
     rw_cells psegsAUS mx (pv+32) [C4 (wz cap)] /\ rw_cells psegsAUS mx (ac_s1 F+40) [C8 (wz (Z.shiftr (pv+32) 3+SHB))] /\
     rw_cells psegsAUS mx (ac_s1 F+72) [C8 (wz (pv+32))])
    (MS (arm_regsSAU F FB (wz (FB+416)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz cap) a1 a2 a3 a4 a5 a6 a7 (wz pv)
       (wz (FB+416)) (wz (FB+432)) (wz lv) (wz SHB) (wz st) t3 t4 t5 t6) fr (wz C.capacity_return) fc None m (seg_rom psegsAUS)).
Proof.
  intros bands pa spa lr sr mi field c40 c72 shadow dr sh rr.
  destruct bands as (p0 & ph & sp0 & sph & ps & pf & sf).
  change (Z.shiftr pv 3+SHB+14<=pv \/ pv+112<=Z.shiftr pv 3+SHB) in ps.
  change (Z.shiftr pv 3+SHB+14<=ac_s1 F \/ ac_s1 F+224<=Z.shiftr pv 3+SHB) in sf.
  pose proof (eq_refl:SHB=2147450880) as shbase.
  pose proof (shr3_leA pv ltac:(lia)) as shr. pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as s32.
  pose proof (munch_refl (writes (ac_s1 F) pv) m) as mu. unfold writes in mu. pose proof (wmono_refl psegsAUS m) as wm.
  unfold arm_regsSAU,C.capacity_return,P.params_return. do 5 zstep. sh1 shadow. do 3 zstep. brF_t0 clear.
  do 17 zstep.
  lazymatch goal with |- context [wz (Z.land ?e 255)] =>
    let eq:=fresh in assert (eq:Z.land e 255=st mod 5) by (clear -sr;byte_eq20 st sr);rewrite eq end.
  do 4 zstep.
  lazymatch goal with |- context [wz (Z.land ?e 255)] =>
    let eq:=fresh in assert (eq:Z.land e 255=lv mod 11) by (clear -lr;byte_eq20 lv lr);rewrite eq end.
  do 6 zstep. apply ExecF.evtF_done. eexists;split;[replace (lv mod 11 - 1) with (lv mod 11 + -1) by lia;reflexivity|].
  repeat (split;[assumption|]);assumption.
Qed.

Theorem enter resv F FB R d s m c sv hw idx z ds n pv so cap lv st fc ms :
  Q.ctx09 resv F FB sv -> S.frame F FB R d s m c sv hw (wz 0) (wz 0) -> dinv d ->
  DeflateParamsSlotAU.held04 d idx z ds n -> nthN idx (pws c) 0=pv -> 0<=lv<256 -> 0<=st<256 ->
  rw_cells psegsAUS m pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegsAUS m (pv+24) [C8 (wz so)] ->
  Q.ret09 F FB (wz (FB+416)) C.capacity_return (wz cap) (wz pv) (wz (FB+416)) (wz (FB+432)) (wz lv) (wz SHB) (wz st) fc m ms ->
  evtFA psegsAUS R (fun last=>exists mx t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
     last=MS (arm_regsSAU F FB (wz (FB+416)) (wz P.params_return) (wz (ac_gp F)) (wz RATP_A)
       t0 t1 t2 (wz pv) (wz (lv mod 11-1)) (wz (st mod 5)) a3 a4 a5 a6 a7 (wz pv) (wz (FB+416)) (wz (FB+432))
       (wz (lv mod 11-1)) (wz cap) (wz (st mod 5)) t3 t4 t5 t6) fr (wz AddrAUS.f_deflateParams) fc None mx (seg_rom psegsAUS) /\
     S.frame F FB R d s mx c sv hw (wz 0) (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
     ZdDeflRepA.zs_cursorsA mx pv 0 0 so cap /\ rw_cells psegsAUS mx (ac_s1 F+40) [C8 (wz (Z.shiftr (pv+32) 3+SHB))] /\
     rw_cells psegsAUS mx (ac_s1 F+72) [C8 (wz (pv+32))] /\ munch (writes (ac_s1 F) pv) m mx /\ wmono psegsAUS m mx) ms.
Proof.
  intros ctx old di held ptr lv8 st8 input output ret.
  pose proof old as (fp & inv & ((lo & mid & frame) & hn) & _). pose proof ctx as (ok & top & fake & _).
  pose proof ok as (_ & floor & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  destruct (A.open_fields resv F FB R d s m c sv hw idx z ds n pv (wz 0) (wz 0) ctx old held ptr)
    as (ni & ai & no & ao & bands & aligned & image & stream_lo & _ & _ & avail & shadows & dr & sr & rr & words).
  pose proof (B.hn_num13 resv F FB sv ctx) as (_ & _ & spa).
  destruct (words 40 ltac:(lia)) as (w40 & c40). destruct (words 72 ltac:(lia)) as (w72 & c72).
  pose proof (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ inv) as mi.
  destruct ret as (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->).
  eapply ExecF.evtF_mono.
  - eapply (walk R F FB pv cap lv st ao w40 w72);first [eassumption|apply shadows;lia].
  - intros last (mx & machine & change & mono & memory & avail' & c40' & c72').
    assert (keep:forall a cs,disjoint_from (writes (ac_s1 F) pv) a (Z.of_nat (cells_size cs)) ->
      rw_cells psegsAUS m a cs -> rw_cells psegsAUS mx a cs).
    { intros a cs apart field. eapply rw_cells_transport;[exact field|exact change|exact mono|exact apart]. }
    assert (input':rw_cells psegsAUS mx pv [C8 (wz 0);C4 (wz 0)]) by
      (eapply keep;[cbn [writes disjoint_from cells_size csize];intuition lia|exact input]).
    assert (output':rw_cells psegsAUS mx (pv+24) [C8 (wz so)]) by
      (eapply keep;[cbn [writes disjoint_from cells_size csize];intuition lia|exact output]).
    apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app psegsAUS mx pv [C8 (wz 0)] [C4 (wz 0)])) in input' as (cn & ca).
    assert (cursors:ZdDeflRepA.zs_cursorsA mx pv 0 0 so cap) by (split;[rewrite Z.add_0_r;exact cn|exact (conj ca (conj output' avail'))]).
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
    assert (ranges:Forall (fun iv:Z*Z=>fst iv<snd iv /\
      ((forall a,fst iv<=a<snd iv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cur_ivlA pv a) \/
        (ac_lo (arm_ctxA F FB)<=fst iv /\ snd iv<=ac_sp (arm_ctxA F FB)))) (writes (ac_s1 F) pv)).
    { apply Forall_forall. intros iv member. cbn [writes In] in member. destruct member as [<-|[<-|[<-|[]]]];
        cbn [fst snd];split;try lia.
      - left;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cur_ivlA;intros;lia.
      - right;change (ac_lo F<=ac_s1 F+40 /\ ac_s1 F+48<=ac_sp F);lia.
      - right;change (ac_lo F<=ac_s1 F+72 /\ ac_s1 F+80<=ac_sp F);lia. }
    destruct (DriverAstrDeflateParamsCursorAU.cursors (arm_ctxA F FB) R d s m mx c idx z ds n pv _
      site inv di (proj1 held) (proj2 held) ptr change mono memory ranges
      ltac:(exists (wz 0),(wz 0),(wz so),(wz cap);exact cursors)) as (new & kept).
    assert (real:Q.frame09 F FB sv hw mx).
    { pose proof new as (la & lb & er & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack & _).
      change (stk psegsAUS mx (ac_lo F) (ac_sp F)) in stack.
      eapply (Setup.real_stack F FB m mx _ lo mid);[lia|lia|exact stack|exact frame|exact hn| |exact change|exact mono].
      apply Forall_forall. intros iv member. cbn [writes In] in member. destruct member as [<-|[<-|[<-|[]]]];cbn;lia. }
    exists mx,t0,t1,t2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr. split;[exact machine|].
    split;[eapply DriverAstrDeflateParamsMarkAU.from_real;[exact ctx|exact old|exact new|exact kept|exact real]|].
    split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.presFA_winArmHS;exact kept|].
    exact (conj cursors (conj c40' (conj c72' (conj change mono)))).
Qed.
End Prepare.
