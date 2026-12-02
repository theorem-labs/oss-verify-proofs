(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU DriverAstrCallsAU RealOutFrameAU InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LocalCursorA ProgramInputA QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA A_hinsPfA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ReadShortAU.
Import ListNotations. Local Open Scope Z_scope.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.
Module Input := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.
Module Model := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.
Local Ltac law := first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell].
Section Read.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (FB:Z) (sv:list word) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Let sp:=ac_s1 F.
Let G:=arm_ctxA F FB.
Definition above (mx:mem) := forall a cs,sp<=a -> rw_cells psegsAUS m a cs -> rw_cells psegsAUS mx a cs.
Local Notation regs ret t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 :=
  (arm_regsSAU F FB (wz 2) ret (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
Theorem short Q ret size t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  InflateCopyBodyA.ctx23 resv F FB sv -> fpA F R -> MemInvAc LR HP AI G R d s m c ->
  Frame.frame F FB sv m size -> dfkA FB m -> dinv d -> 0<zlength (d_prog d) ->
  (forall ra y1 y2 y3 y4 y5 y6 y7 mx v pc,
     Model.u16DA d=(v,sd_pc d pc) -> 0<=v<65536 -> d_pc d<=pc<=d_fe d -> dinv (sd_pc d pc) ->
     MemInvAc LR HP AI G R (sd_pc d pc) s mx (set_pc c pc) -> Frame.frame F FB sv mx size -> dfkA FB mx ->
     presFA AI G (winArmSAU F FB) m mx -> above mx ->
     ExecF.evtF psegsAUS R Q (MS (regs ra t0 t1 t2 (wz v) y1 y2 y3 y4 y5 y6 y7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         fr (ret_pc ret) fc None mx (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q (MS (regs ret t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         fr (wz AddrAUS.f_dsl_u16) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx fp current named fake valid program next. pose proof ctx as (ok & top & block & length & _).
  destruct (Input.available LR HP AI F FB R d s m c ok top block fp current program) as
    (vat & bytes & mi & pre & stack & room & floor & sep & endp & plen & sh & shv & shp & vr & pr & img & rs & ri & rv & rvs & rp & rps & rel & wf).
  set (pg:=to_bytes (d_prog d)) in *.
  pose proof (SA_A05_proof_2.cursor16_model05 HP _ _ d c rel wf) as (model & bounds & value). fold pg in model,bounds,value.
  change (Model.u16DA d=(H_u16.u16_val c pg,sd_pc d (H_u16.u16_pc c pg))) in model.
  assert (valid':dinv (snd (Model.u16DA d))).
  { unfold Model.u16DA. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hinsPfA.dinv_u8DA d valid) as v1.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d) as [b d1];cbn [snd] in v1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hinsPfA.dinv_u8DA d1 v1) as v2.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d1);exact v2. }
  rewrite model in valid'. cbn [snd] in valid'.
  pose proof (QueryStackAU.v_belowA F (actx_okA_site F ok)) as vm_below.
  pose proof ok as (_ & _ & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  unfold arm_regsSAU. eapply ExecF.evtF_cut.
  { eapply (ReadShortAU.short_read R (ac_s1 F) (V_A F) c pg (ac_lo F));first [eassumption|unfold SAU_V_SIZE,VSIZE in *;lia]. }
  intros ms (ra & y1 & y2 & y3 & y4 & y5 & y6 & y7 & mx & -> & writes & mono & mi' & vat' & _).
  destruct (Frame.pack F FB sv m size named) as (lo & mid & df).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.advance LR HP AI ltac:(law) ltac:(law) ltac:(law) ltac:(law) ltac:(law)
     F FB R d s m mx c sv lo mid (H_u16.u16_pc c pg) 48 ok top block length current df fake ltac:(lia) bounds vat' writes mono mi')
    as (current' & frame' & fake' & kept).
  assert (transport:above mx).
  { intros a cs high old. eapply rw_cells_transport;[exact old|exact writes|exact mono|].
    cbn [disjoint_from fst snd]. unfold SAU_V_SIZE,sp in *;intuition lia. }
  assert (named':Frame.frame F FB sv mx size).
  { destruct named as (a & j & pre' & size' & tail).
    exists a,j. split;[apply transport;[unfold sp;lia|exact pre']|]. split;apply transport;first [unfold sp;lia|assumption]. }
  eapply next;first [eassumption|exact value].
Qed.
End Read.
