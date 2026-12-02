(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsMarkAU DriverAstrDeflateParamsScopeAU
  DeflateParamsSlotAU DeflatePrimeBodyA BoundedReadAU DriverAstrCallsAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA ArmHsetSA QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BoundedRunA SA_A26_proof ModelFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16 H_bounded U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflatePrimeBodyA.
Module Scope:=DriverAstrDeflateParamsScopeAU.
Module Cursor:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.
Module Bound:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.BoundedRunA.
Definition capacity_return := (AddrAUS.f_dsl_step+0xfc0)%Z.

Section Read.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem call F FB R d0 d s m c sv hw slot z ds n pv lvl strategy t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  Q.ctx09 resv F FB sv -> Scope.frame F FB R d s m c sv hw (wz 0) (wz 0) ->
  Q.room09 d0 21 d -> dblk d -> DeflateParamsSlotAU.held04 d slot z ds n -> nthN slot (pws c) 0=pv ->
  implMDA R ((dsl_bounded DslZlib.Lz DslZlib.SC_OUT : MD PStateA aptrA zt zobj N) d) s
    (fun result sx Rx ms => let '(cap,dx):=result in
      sx=s /\ Rx=R /\ 0<=Z.of_N cap<=16384 /\ exists mx cx,
      Q.ret09 F FB (wz (FB+416)) capacity_return (wz (Z.of_N cap)) (wz pv) (wz (FB+416)) (wz (FB+432))
        (wz lvl) (wz SHB) (wz strategy) fc mx ms /\
      Scope.frame F FB R dx s mx cx sv hw (wz 0) (wz 0) /\ Q.room09 d0 21 dx /\ dblk dx /\
      DeflateParamsSlotAU.held04 dx slot z ds n /\ nthN slot (pws cx) 0=pv /\ d_t dx=d_t d /\
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
      munch [(V_A F+16,V_A F+24);(ac_s1 F-48,ac_s1 F)] m mx /\ wmono psegsAUS m mx)
    (MS (arm_regsSAU F FB (wz (FB+416)) (wz capacity_return) (wz (ac_gp F)) (wz RATP_A)
       t0 t1 t2 (wz (V_A F)) (wz 16384) a2 a3 a4 a5 a6 a7 (wz pv) (wz (FB+416)) (wz (FB+432))
       (wz lvl) (wz SHB) (wz strategy) t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx scope (ar & gz & mf & di) block (small & held) ptr.
  pose proof ctx as (ok & top & fake & len & reserve). pose proof scope as (fp & inv & ((lo & mid & df) & hn) & _).
  pose proof inv as (la & lb & err & opened).
  assert (prog:0<zlength (d_prog d)) by (rewrite (mf_progA _ _ _ mf);exact (proj2 ar)).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available LR HP AI F FB R d s m c ok top fake fp inv prog) as
    (vat & payload & mi & ready & stack & room & high & vm_sep & ptop & plen & shb & shv & shp & vr & pr & img & sr & ir & vf & vs & pf & ps & rel & wf).
  pose proof (vw_cur _ wf) as cursor.
  set (bs:=to_bytes (d_prog d)) in *.
  eapply (B.implMDA_run13 R _ (Bound.boundedDA 16384%N));[intros;apply Bound.dsl_bounded_evalSA|].
  destruct (Bound.bounded_simA HP (ac_pay F) (ac_cfg F) 16384%N d c rel wf) as (value & rel' & wf' & stay).
  pose proof (SA_A26_proof.boundedDA_prstep26 16384%N d) as progress.
  destruct (Bound.boundedDA 16384%N d) as [cap dx] eqn:res. cbn [fst snd] in value,rel',wf',progress |- *.
  destruct (SA_A26_proof.prstep_fields26 _ _ progress) as (arena & handles & table & blocks & program & cfg & sched & ticks & steps & _).
  change (Z.of_N cap=H_u16.u16_val c bs mod 16385) in value.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.v_belowA F (actx_okA_site F ok)) as vm_low.
  unfold SAU_V_SIZE in vm_low. pose proof ok as (_ & floor & depth & _). unfold ARM_STACK_A in depth.
  pose proof top as top'. unfold SAU_DS_FRAME in top'.
  unfold arm_regsSAU. eapply ExecF.evtF_mono.
  - eapply (BoundedReadAU.bounded_read_full R (ac_s1 F) (V_A F) 16384 c bs (ac_lo F) m fr fc);
      first [eassumption|lia|right;unfold VSIZE;lia].
  - intros ms (ra & u11 & u12 & u13 & u14 & u15 & u16 & u17 & mx & state & writes & wm & mi' & vat' & _).
    assert (wide:munch (Cursor.operand_writes F 48) m mx).
    { eapply munch_weaken;[|exact writes]. intros x off. cbn [Cursor.operand_writes outside] in *. unfold SAU_V_SIZE in off;intuition lia. }
    destruct (Cursor.operand_state LR HP AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
      ltac:(DriverAstrCallsAU.operation_frame) ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell])
      ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell]) F FB R d dx s m mx c _ sv lo mid 48 la lb err
      ok top fake len opened df ltac:(lia) vat' rel' wf' eq_refl eq_refl arena handles table blocks program cfg sched ticks steps wide wm mi')
      as (opened' & _ & _ & _ & kept).
    assert (same:forall a,ac_s1 F<=a<2^64 -> mx (Mem.wa a)=m (Mem.wa a)).
    { intros a bounds. apply writes. rewrite Mem.wa_unsigned by (pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia).
      cbn [outside fst snd];intuition lia. }
    assert (current:Scope.frame F FB R dx s mx (set_pc c (u16_pc c bs)) sv hw (wz 0) (wz 0)).
    { eapply DriverAstrDeflateParamsMarkAU.vm_after;[exact ctx|exact scope|now exists la,lb,err|exact kept|exact same]. }
    split;[reflexivity|]. split;[reflexivity|]. split;[pose proof (Z.mod_pos_bound (u16_val c bs) 16385 ltac:(lia));lia|].
    exists mx,(set_pc c (u16_pc c bs)). split.
    + unfold Q.ret09. exists ra,t0,t1,t2,u11,u12,u13,u14,u15,u16,u17,t3,t4,t5,t6,fr.
      rewrite (MState.ret_pc_even capacity_return) in state by (vm_compute;intuition congruence). rewrite value;exact state.
    + split;[exact current|]. split.
      * split;[exact ar|]. split;[exact gz|]. split;[|eapply ArmKit25SA.prstep_dinv;[exact progress|lia|exact di]].
        eapply (mf_transA 21 0 d0 d);[exact mf|apply ModelFrameA.prstep_mfA;[exact progress|lia]|lia|lia].
      * split;[exact (dblk_eqh d dx block handles)|]. split;[split;[exact small|now rewrite handles]|].
        split;[exact ptr|]. split;[exact table|]. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.presFA_winArmHS;exact kept|exact (conj writes wm)].
Qed.
End Read.
