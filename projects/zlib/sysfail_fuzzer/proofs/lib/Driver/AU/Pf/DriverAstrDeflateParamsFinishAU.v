(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsAU DriverAstrDeflateParamsScopeAU
  DriverAstrDeflateParamsMarkAU DriverAstrDeflateParamsCursorAU DriverAstrDeflateParamsCursorAccessAU
  DeflateParamsSlotAU DeflateParamsBranchesAU DeflatePrimeBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A04_walk3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmHsetSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflatePrimeBodyA.
Module S:=DriverAstrDeflateParamsScopeAU.
Module A:=DriverAstrDeflateParamsCursorAccessAU.
Definition message_return := (AddrAUS.f_dsl_step+0x10e4)%Z.
Definition writes pv:=[(pv+24,pv+32);(pv+32,pv+36)].
Section Exit.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem finish F FB R0 d0 m0 R d s m c sv hw p q idx z ds n pv rv capacity a0 fc ms k :
  Q.ctx09 resv F FB sv -> S.frame F FB R d s m c sv hw p q ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> Q.room09 d0 k d -> 0<=k<=64 ->
  DeflateParamsSlotAU.held04 d idx z ds n -> nthN idx (pws c) 0=pv -> -2^31<=rv<2^31 -> frm0 fc ->
  rw_cells psegsAUS m (ac_s1 F+56) [C8 (wz (Z.shiftr (pv+24) 3+SHB))] -> rw_cells psegsAUS m (ac_s1 F+64) [C8 (wz (pv+24))] ->
  Q.ret09 F FB (wz (V_A F)) message_return a0 (wz pv) (wz (pv+32)) (wz (FB+416)) (wz rv) (wz capacity)
    (wz (Z.shiftr (pv+32) 3+SHB)) fc m ms ->
  evtFA psegsAUS R (DriverAstrDeflateParamsAU.returned F FB R0 d0 m0 sv (ZArmsD.rc_okZ rv,d) s R) ms.
Proof.
  intros ctx old grown frame0 room tick held ptr rc_range f0 c56 c64 ret.
  pose proof ctx as (ok & top & fake & _). pose proof old as (fp & inv & _).
  pose proof ok as (_ & floor & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  destruct (A.open_fields resv F FB R d s m c sv hw idx z ds n pv p q ctx old held ptr)
    as (ni & ai & no & ao & bands & pa & image & stream_lo & inputs & co & ca & shadows & dr & sr & rr & words).
  pose proof (shadows 24 ltac:(lia)) as sh24. pose proof (shadows 32 ltac:(lia)) as sh32.
  pose proof (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ inv) as mi.
  pose proof (B.hn_num13 resv F FB sv ctx) as (_ & _ & spa).
  destruct bands as (p0 & ph & sp0 & sph & ps & pf & sf).
  change (Z.shiftr pv 3+SHB+14<=pv \/ pv+112<=Z.shiftr pv 3+SHB) in ps.
  change (Z.shiftr pv 3+SHB+14<=ac_s1 F \/ ac_s1 F+224<=Z.shiftr pv 3+SHB) in sf.
  pose proof (eq_refl:SHB=2147450880) as shbase.
  pose proof (shr3_leA pv ltac:(lia)) as shr. pose proof (shr3_rngA pv 24 ltac:(lia) ltac:(lia)) as r24.
  pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as r32.
  assert (close:forall mx, munch (writes pv) m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
    rw_cells psegsAUS mx (pv+24) [C8 (wz 0)] -> rw_cells psegsAUS mx (pv+32) [C4 (wz 0)] ->
    S.frame F FB R d s mx c sv hw p q /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx).
  { intros mx mu wm mix x y.
    assert (in':rw_cells psegsAUS mx pv [C8 ni;C4 ai]).
    { eapply rw_cells_transport;[exact inputs|exact mu|exact wm|]. cbn [writes disjoint_from cells_size csize];intuition lia. }
    apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app psegsAUS mx pv [C8 ni] [C4 ai])) in in' as (i & a).
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
    assert (ranges:Forall (fun iv:Z*Z=>fst iv<snd iv /\
      ((forall a,fst iv<=a<snd iv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cur_ivlA pv a) \/
        (ac_lo (arm_ctxA F FB)<=fst iv /\ snd iv<=ac_sp (arm_ctxA F FB)))) (writes pv)).
    { apply Forall_forall. intros iv mem. cbn [writes In] in mem. destruct mem as [<-|[<-|[]]];cbn [fst snd];split;try lia;
        left;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cur_ivlA;intros;lia. }
    destruct (DriverAstrDeflateParamsCursorAU.cursors (arm_ctxA F FB) R d s m mx c idx z ds n pv _ site inv
      (proj2 (proj2 (proj2 room))) (proj1 held) (proj2 held) ptr mu wm mix ranges ltac:(exists ni,ai,(wz 0),(wz 0);
      split;[rewrite Z.add_0_r;exact i|exact (conj a (conj x y))])) as (new & kept).
    split;[|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.presFA_winArmHS;exact kept].
    eapply DriverAstrDeflateParamsMarkAU.vm_after;[exact ctx|exact old|exact new|exact kept|].
    intros u above. apply mu;rewrite Mem.wa_unsigned by lia;cbn [writes outside fst snd];intuition lia. }
  destruct ret as (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->).
  pose proof (munch_refl (writes pv) m) as mu. unfold writes in mu. pose proof (wmono_refl psegsAUS m) as mono.
  unfold arm_regsSAU,message_return. zstep. sh1 sh24. do 2 zstep. brF_t0 good24. do 2 zstep. sh1 sh32. do 2 zstep. brF_t0 good32.
  do 2 zstep. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite (SA_A04_walk3.snez_rc4A rv rc_range).
  lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    destruct (close mx ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as (state & more);
    destruct (S.close_scope resv F FB R d s mx c sv hw p q ctx state)
      as (b52 & b54 & sh0 & shhi & valid & c52 & c54 & rg52 & rg54 & recover)
  end.
  eapply DeflateParamsBranchesAU.close_cells;try eassumption.
  intros my changed wm memok cx cy v. destruct (recover my changed wm memok cx cy) as (closed & final).
  apply ExecF.evtF_done.
  eapply (B.post13 LR HP AI F FB R0 R d0 d s m0 my sv hw _ _ (ZArmsD.rc_okZ rv) k);
    [exact grown|exists c;exact closed|exact f0|change (0<=(if rv=?0 then 0 else 1)<=2);destruct (rv=?0);lia
    |eapply B.presFA_trans13;[exact frame0|eapply B.presFA_trans13;[exact more|exact final]]|exact room|exact tick].
Qed.
End Exit.
