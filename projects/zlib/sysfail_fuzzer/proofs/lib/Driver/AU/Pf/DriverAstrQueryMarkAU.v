(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require BitsCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrQueryFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfResultAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfResultA LibRepA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require QueryFrameA QueryAccessA StreamObjectsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt ZiPureStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
Import ListNotations.
Local Open Scope Z_scope.
Section Query.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (lo mid:list BvBase.byte) (sv:list word).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=sp+SAU_DS_FRAME) (fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024)) (len:length sv=13%nat)
  (fp:fpA F R) (inv:MemInvAc DriverAstrRepAU.rep HP AI G R d s m c) (frame:dframeA F FB lo mid sv m) (fk:dfkA FB m) (pc:d_pc d<=d_fe d).

Variables (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Variables (i:N) (n:Z) (z:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm) (ist:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state).
Let pv:=nthN i (pws c) 0.
Let mark:=InflateApi2.inflateMark_m ist.
Definition result ms := -2^63<=mark<2^63 /\ exists m1 fc1,
  (exists y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31,
   ms=DriverAstrInfResultAU.returned F ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 mark y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 fr fc1) /\
  frm0 fc1 /\ MemInvAc DriverAstrRepAU.rep HP AI G R d s m1 c /\ dframeA F FB lo mid sv m1 /\ dfkA FB m1 /\ presFA AI G (winArmSAU F FB) m m1.
Theorem call : (i<16)%N -> nthN i (d_h d) h_empty={|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z ist);h_n:=n|} ->
   bv_unsigned ra mod 2=0 -> frm0 fc -> ExecF.evtF psegsAUS R result
    (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_inflateMark) fc None m (seg_rom psegsAUS)).
Proof.
  intros hi slot ra0 fc0. pose proof inv as (la & lb & er & mo).
  pose proof mo as (_ & _ & _ & _ & _ & heap & lib & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & reg & _ & rt & sh & _).
  destruct (StreamObjectsAU.inflate G m d (pws c) la lb i z n (proj1 lib) hi ist slot) as (ha & obj & rep & car).
  pose proof ctx as (align & low & depth & height & ceil & _ & _ & htop & _).
  pose proof fp as (stkr & _ & img & imgsh & _).
  pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc). unfold ARM_STACK_A,SAU_DS_FRAME in top,depth.
  assert (lit:bv_unsigned (wz sp)=sp) by (apply MState.unsigned_lit;lia).
  assert (range:ExecF.rng R (bv_unsigned (wz sp)-16) 16) by (rewrite lit;eapply ExecF.rng_sub';[exact stkr|lia]).
  destruct (QueryAccessA.inflate G R (psa_m s) m pv (sp-16) la lb (d_blocks d) heap obj ltac:(lia) ist (wz sp) 16 img imgsh range) as [apart fits].
  eapply ExecF.evtF_mono.
  { eapply (BitsCombined.mark R m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) lb) ha fr fc) with (lo:=sp-16)(z:=z)(ist:=ist);[exact rep| |exact apart|exact fits].
    unfold A_irwStmt.zi_preA. rewrite lit. change (stk psegsAUS m (ac_lo F) (ac_sp F)) in reg.
    destruct (stk_split psegsAUS m (ac_lo F) (sp-16) (ac_sp F) reg ltac:(lia)) as [_ r1].
    destruct (stk_split psegsAUS m (sp-16) sp (ac_sp F) r1 ltac:(lia)) as [stack _].
    change (shz0 psegsAUS m (ac_sp F-ARM_STACK_A) ARM_STACK_A) in sh.
    unfold ZiPureStmtA.ILEAF_STACK_A. split;[exact mi|]. split;[exact rt|]. split;[exact stack|]. split;[lia|].
    split;[unfold ATOP_MIN in *;lia|]. split;[change (17594333495296<=sp-16);unfold ATOP_MIN in *;lia|].
    split;[lia|]. split;[Z.div_mod_to_equations;lia|]. split.
    - unfold stk_shz0. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub;[| | | | |exact sh];unfold ARM_STACK_A;lia.
    - split;assumption. }
  intros ms (bound & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fc1 & m1 & -> & f0 & moved & mono & mi1 & _).
  change (munch [(sp-16,bv_unsigned (wz sp))] m m1) in moved. rewrite lit in moved.
  unfold result;split;[exact bound|]. exists m1,fc1. split;[do 14 eexists;reflexivity|]. split;[exact f0|].
  exact (DriverAstrQueryFrameAU.restore F FB R d s m c lo mid sv ctx top fake len inv frame fk pc 16 m1 ltac:(lia) moved mono mi1).
Qed.
End Query.
