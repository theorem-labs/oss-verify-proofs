(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsCapacityAU DriverAstrDeflateParamsMarkAU
  DriverAstrDeflateParamsCursorAccessAU DriverAstrDeflateParamsCursorAU DriverAstrDeflateParamsScopeAU
  DeflatePrimeBodyA DeflateParamsSlotAU DeflateParamsBranchesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A04_walk3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmHsetSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflatePrimeBodyA.
Module S:=DriverAstrDeflateParamsScopeAU.
Module A:=DriverAstrDeflateParamsCursorAccessAU.
Module C:=DriverAstrDeflateParamsCapacityAU.
Definition writes sp pv := [(pv,pv+12);(pv+24,pv+32);(sp+48,sp+72)].
Definition page:=DeflateParamsBranchesAU.output_page.

Section Setup.
Context {rc:runConstT}.
Local Lemma walk R F FB pv so lvl strategy ni ai no w48 w56 w64 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m :
  SA_A04_walk3.zsblk4 (ac_s1 F) pv -> pv mod 8=0 -> ac_s1 F mod 8=0 ->
  AddrAUS.img_hi<=pv -> pv+112<=ac_lo F -> ac_lo F<=ac_s1 F -> 0<=so<2^64 ->
  mem_inv psegsAUS m -> rw_cells psegsAUS m pv [C8 ni;C4 ai] -> rw_cells psegsAUS m (pv+24) [C8 no] ->
  rw_cells psegsAUS m (ac_s1 F+48) [C8 w48] -> rw_cells psegsAUS m (ac_s1 F+56) [C8 w56] ->
  rw_cells psegsAUS m (ac_s1 F+64) [C8 w64] -> rw_cells psegsAUS m (ac_s1 F+80) [C8 (wz page)] ->
  rw_cells psegsAUS m (ac_s1 F+88) [C8 (wz (V_A F))] -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] ->
  u8ro psegsAUS m (Z.shiftr pv 3+SHB) [Z_to_bv 8 0] ->
  u8ro psegsAUS m (Z.shiftr (pv+8) 3+SHB) [Z_to_bv 8 0] ->
  u8ro psegsAUS m (Z.shiftr (pv+24) 3+SHB) [Z_to_bv 8 0] ->
  rng R pv 40 -> rng R (Z.shiftr pv 3+SHB) 14 -> rng R (ac_s1 F+40) 56 -> rng R AddrAUS.d_sc_out 8 ->
  evtFA psegsAUS R (fun ms => exists mx,
    ms=MS (arm_regsSAU F FB (wz (FB+416)) (wz C.capacity_return) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
      (wz (V_A F)) (wz 16384) a2 a3 a4 a5 a6 a7 (wz pv) (wz (FB+416)) (wz (FB+432)) (wz lvl) (wz SHB) (wz strategy) t3 t4 t5 t6)
      fr (wz AddrAUS.f_dsl_bounded) fc None mx (seg_rom psegsAUS) /\
    munch (writes (ac_s1 F) pv) m mx /\ wmono psegsAUS m mx /\ mem_inv psegsAUS mx /\
    rw_cells psegsAUS mx pv [C8 (wz 0);C4 (wz 0)] /\ rw_cells psegsAUS mx (pv+24) [C8 (wz so)] /\
    rw_cells psegsAUS mx (ac_s1 F+48) [C8 (wz (FB+432))] /\
    rw_cells psegsAUS mx (ac_s1 F+56) [C8 (wz (Z.shiftr (pv+24) 3+SHB))] /\ rw_cells psegsAUS mx (ac_s1 F+64) [C8 (wz (pv+24))])
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (wz pv) (wz (FB+416)) (wz (FB+432)) (wz lvl) (wz SHB) (wz strategy) t3 t4 t5 t6)
      fr (wz DeflateParamsBranchesAU.hset_return) fc None m (seg_rom psegsAUS)).
Proof.
  intros bands palign spalign below heap stack out mi ci co old48 old56 old64 p80 p88 global sh0 sh8 sh24 rd rs rr rg.
  unfold arm_regsSAU,DeflateParamsBranchesAU.hset_return,page,DeflateParamsBranchesAU.output_page,C.capacity_return in *.
  change AddrAUS.d_sc_out with 6454848 in global,rg. change AddrAUS.img_hi with 7831552 in below.
  pose proof (munch_refl (writes (ac_s1 F) pv) m) as mu. unfold writes in mu.
  pose proof (wmono_refl psegsAUS m) as mono.
  destruct bands as (p0 & ph & sp0 & sph & ps & pf & sf).
  change (Z.shiftr pv 3+SHB+14<=pv \/ pv+112<=Z.shiftr pv 3+SHB) in ps.
  change (Z.shiftr pv 3+SHB+14<=ac_s1 F \/ ac_s1 F+224<=Z.shiftr pv 3+SHB) in sf.
  pose proof (eq_refl:SHB=2147450880) as shbase.
  pose proof (shr3_leA pv ltac:(lia)) as shr. pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as sh8_range.
  pose proof (shr3_rngA pv 24 ltac:(lia) ltac:(lia)) as sh24_range.
  assert (mask:Z.land pv 7=0) by (change 7 with (Z.ones 3);rewrite Z.land_ones by lia;exact palign).
  zstep. zstep. brF_t0 aligned. sh1 sh0. do 4 zstep. brF_t0 clear0.
  do 4 zstep. sh1 sh8. do 2 zstep. brF_t0 clear8.
  do 6 zstep. sh1 sh24. do 2 zstep. brF_t0 clear24.
  do 8 zstep. apply ExecF.evtF_done. eexists;split;[reflexivity|]. repeat (split;[assumption|]);assumption.
Qed.

Lemma real_stack F FB m mx W lo mid sv hw :
  ac_lo F<=ac_s1 F -> ac_s1 F+96<=ac_sp F ->
  stk psegsAUS mx (ac_lo F) (ac_sp F) -> dframeA F FB lo mid sv m ->
  rw_cells psegsAUS m (ac_s1 F+112) [C8 hw] ->
  Forall (fun iv:Z*Z=>snd iv<=ac_s1 F+96) W ->
  munch W m mx -> wmono psegsAUS m mx -> Q.frame09 F FB sv hw mx.
Proof.
  intros floor top stack frame hn ranges changed mono.
  assert (keep:forall a cs,ac_s1 F+96<=a -> rw_cells psegsAUS m a cs -> rw_cells psegsAUS mx a cs).
  { intros a cs bound cell. eapply rw_cells_transport;[exact cell|exact changed|exact mono|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateReset_siteSA_proof.disjoint_forallDR.
    eapply Forall_impl;[|exact ranges]. intros [l h] inside. right;cbn in *;lia. }
  destruct (FreeFrameBand.stack_bytes psegsAUS mx (ac_lo F) (ac_sp F) (ac_s1 F) 96 stack ltac:(lia) ltac:(lia)) as (low & bytes).
  split;[exists low,mid|eapply keep;[lia|exact hn]].
  change (rw_cells psegsAUS m (ac_s1 F) ([CB 96 lo]++(C8 (wz FB)::CB 16 mid::map C8 sv))) in frame.
  change (rw_cells psegsAUS mx (ac_s1 F) ([CB 96 low]++(C8 (wz FB)::CB 16 mid::map C8 sv))).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app in frame as (_ & tail).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app;split;[exact bytes|].
  eapply keep;[cbn;lia|exact tail].
Qed.

Theorem enter resv F FB R d s m c sv hw slot z ds n pv so lvl strategy a0 fc ms :
  Q.ctx09 resv F FB sv -> S.frame F FB R d s m c sv hw (wz 0) (wz 0) -> dinv d ->
  DeflateParamsSlotAU.held04 d slot z ds n -> nthN slot (pws c) 0=pv -> 0<so<2^64 ->
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] -> rw_cells psegsAUS m (ac_s1 F+80) [C8 (wz page)] ->
  rw_cells psegsAUS m (ac_s1 F+88) [C8 (wz (V_A F))] ->
  Q.ret09 F FB (wz 2) DeflateParamsBranchesAU.hset_return a0 (wz pv) (wz (FB+416)) (wz (FB+432)) (wz lvl) (wz SHB) (wz strategy) fc m ms ->
  evtFA psegsAUS R (fun last => exists mx t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
    last=MS (arm_regsSAU F FB (wz (FB+416)) (wz C.capacity_return) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
      (wz (V_A F)) (wz 16384) a2 a3 a4 a5 a6 a7 (wz pv) (wz (FB+416)) (wz (FB+432)) (wz lvl) (wz SHB) (wz strategy) t3 t4 t5 t6)
      fr (wz AddrAUS.f_dsl_bounded) fc None mx (seg_rom psegsAUS) /\
    S.frame F FB R d s mx c sv hw (wz 0) (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
    rw_cells psegsAUS mx pv [C8 (wz 0);C4 (wz 0)] /\ rw_cells psegsAUS mx (pv+24) [C8 (wz so)] /\
    rw_cells psegsAUS mx (ac_s1 F+48) [C8 (wz (FB+432))] /\
    rw_cells psegsAUS mx (ac_s1 F+56) [C8 (wz (Z.shiftr (pv+24) 3+SHB))] /\ rw_cells psegsAUS mx (ac_s1 F+64) [C8 (wz (pv+24))] /\
    rw_cells psegsAUS mx AddrAUS.d_sc_out [C8 (wz so)] /\ rw_cells psegsAUS mx (ac_s1 F+80) [C8 (wz page)] /\
    rw_cells psegsAUS mx (ac_s1 F+88) [C8 (wz (V_A F))]) ms.
Proof.
  intros ctx old di held ptr sop global pg vm ret.
  pose proof ctx as (ok & top & fake & _). pose proof old as (fp & inv & ((lo & mid & frame) & hn) & _).
  destruct (A.open_fields resv F FB R d s m c sv hw slot z ds n pv (wz 0) (wz 0) ctx old held ptr)
     as (ni & ai & no & ao & bands & aligned & image & stream_lo & ci & co & avail & shadows & dr & sr & rr & words).
  pose proof (B.hn_num13 resv F FB sv ctx) as (sp0 & sp_hi & sp8).
  pose proof ok as (_ & floor & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  pose proof (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ inv) as mi.
  assert (rg:rng R AddrAUS.d_sc_out 8).
  { destruct fp as (_ & _ & img & _). eapply ExecF.rng_sub';[exact img|vm_compute;intuition congruence]. }
  destruct (words 48 ltac:(lia)) as (w48 & c48);destruct (words 56 ltac:(lia)) as (w56 & c56);destruct (words 64 ltac:(lia)) as (w64 & c64).
  destruct ret as (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->).
  eapply ExecF.evtF_mono.
  - eapply (walk R F FB pv so lvl strategy ni ai no w48 w56 w64);first [eassumption|lia|apply shadows;lia|replace pv with (pv+0) at 1 by lia;apply shadows;lia].
  - intros last (mx & machine & writes' & mono & mi' & ci' & co' & c48' & c56' & c64').
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
    assert (keep_field:forall a cs, disjoint_from (writes (ac_s1 F) pv) a (Z.of_nat (cells_size cs)) ->
       rw_cells psegsAUS m a cs -> rw_cells psegsAUS mx a cs).
    { intros a cs apart field;exact (rw_cells_transport _ _ _ _ _ _ field writes' mono apart). }
    assert (avail':rw_cells psegsAUS mx (pv+32) [C4 ao]) by
      (eapply keep_field;[cbn [writes disjoint_from cells_size csize];intuition lia|exact avail]).
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app psegsAUS mx pv [C8 (wz 0)] [C4 (wz 0)])) ci' as (cn & ca).
    assert (fields:exists ni ai no ao,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zs_curwA mx pv ni ai no ao).
    { exists (wz 0),(wz 0),(wz so),ao. split;[rewrite Z.add_0_r;exact cn|]. exact (conj ca (conj co' avail')). }
    assert (ranges:Forall (fun iv:Z*Z=>fst iv<snd iv /\
      ((forall a,fst iv<=a<snd iv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cur_ivlA pv a) \/
        (ac_lo (arm_ctxA F FB)<=fst iv /\ snd iv<=ac_sp (arm_ctxA F FB)))) (writes (ac_s1 F) pv)).
    { apply Forall_forall. intros iv member. cbn [writes In] in member.
      destruct member as [<-|[<-|[<-|[]]]];cbn [fst snd];split;try lia.
      - left;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cur_ivlA;intros;lia.
      - left;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cur_ivlA;intros;lia.
      - right;change (ac_lo F<=ac_s1 F+48 /\ ac_s1 F+72<=ac_sp F);lia. }
    destruct (DriverAstrDeflateParamsCursorAU.cursors (arm_ctxA F FB) R d s m mx c slot z ds n pv _
      site inv di (proj1 held) (proj2 held) ptr writes' mono mi' ranges fields) as (new & kept).
    assert (real:Q.frame09 F FB sv hw mx).
    { pose proof new as (la & lb & err & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack & _).
      change (stk psegsAUS mx (ac_lo F) (ac_sp F)) in stack.
      eapply (real_stack F FB m mx _ lo mid);[lia|lia|exact stack|exact frame|exact hn| |exact writes'|exact mono].
      apply Forall_forall. intros iv member. cbn [writes In] in member. destruct member as [<-|[<-|[<-|[]]]];cbn;lia. }
    exists mx,t0,t1,t2,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr. split;[exact machine|].
    split;[eapply DriverAstrDeflateParamsMarkAU.from_real;[exact ctx|exact old|exact new|exact kept|exact real]|].
    split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.presFA_winArmHS;exact kept|].
    do 5 (split;[assumption|]). change AddrAUS.img_hi with 7831552 in image.
    split;[eapply keep_field;[change AddrAUS.d_sc_out with 6454848;cbn [writes disjoint_from cells_size csize];intuition lia|exact global]|].
    split;eapply keep_field;first [exact pg|exact vm|cbn [writes disjoint_from cells_size csize];intuition lia].
Qed.
End Setup.
