(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk ITree Mem Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel GzqS GzBoundS GzipGetsFileLoop SysState ZSerDI ZSerS SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel GzipGetsRejectedDispatch GzipGetsCallModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA DispatchSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA GzRhinvCA LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof SA_A43_proof SA_A43_walk GzipGetsOneModelA
  GzipGetsRejectedModelA GzipGetsOneOperationA GzipGetsNullReturnA GzipGetsNullOperationA GzipGetsLineA
  GzipGetsPublicEntryA GzipGetsFileValueA GzipGetsFilePostA GzipReadFileFrameA GzipReadOperationA GzipGetsFileFrameA GzipGetsFileIterationA GzipReadFileStartFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module Model := GzipGetsRejectedModelA.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation io := AddrAS.d_sc_io.
Local Notation updated := GzipReadFileFrameA.state.
Local Notation collect n g d := (GzipGetsFileLoop.collect (Z.to_nat (n-1)) (n-1) [] g (zt_sys (d_t d))).

Definition selected (d:DS) := let '(b,dx):=Model.Input.length_arg d in let n:=Z.of_N b in
  exists i e g, fst (Model.Calc.hgetDA K_GZ d)=Some (i,e) /\ h_p e=Some (ZO_gz g) /\
    1<n /\ GzipGetsFileLoop.ready g /\ exists line final next errno, collect n g dx=GzipGetsFileLoop.Done line final next errno.

Definition returned {rc:runConstT} F FB R d0 dx s m sv i (e:handle zobj) line final p n fc ms :=
  let dy:=SA_A43_proof.hs43 dx i final (h_n e) in
  exists c my s9 s10 s11, SA_A43_proof.st43c lr hp AI F FB R dy s my c sv /\ SA_A43_proof.room43 d0 0 dy /\
    SA_A43_proof.gzslot43 dy c i final p /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m my /\
    gz_mode final=GZ_READ /\ GzipGetsLineA.line my (GzipGetsFileLoop.terminated_line line) /\
    SA_A43_proof.ret43 F FB (wz 2) SA_A43_walk.SA43_RET_GETS (wz (match line with []=>0 | _=>io end))
      (wz p) (wz (FB+208)) (wz n) s9 s10 s11 fc my ms.

 
Lemma finish_from {rc:runConstT} resv D F FB R d0 d s m m1 c la lib er sv i e g base p n fc
    line final next errno old s9 s10 fr last :
  let top:=ac_s1 F in let sp:=wz top in let lo:=ac_lo F in let lb:=ac_lb F++la in let fk:=ac_fk (arm_ctxA F FB) in
  let ra:=wz SA_A43_walk.SA43_RET_GETS in let thread:=wz RATP_A in let dx:=updated d next errno in
  4528<=D<=ARM_STACK_A-SA_DS_FRAME -> SA_A43_proof.ctx43 resv F FB sv -> SA_A43_proof.st43c lr hp AI F FB R d s m c sv ->
  SA_A43_proof.room43 d0 0 d -> SA_A43_proof.hslot43 d c i e p -> h_kind e=K_GZ -> h_p e=Some (ZO_gz g) -> gz_mode g=GZ_READ ->
  0<=n<=32768 -> -2^31<=errno<2^31 ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzWriteSA.gz_ahandleA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.gz_defrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzRhinvCA.gz_rhinvCA m d lib p g ->
  GzipReadFileStartFrameA.pre resv D 0 (ac_L F) R m1 s d lb lib fk ra sp thread fc lo (ac_ab F) ->
  munch [(top-176,top)] m m1 -> wmono psegsAS m m1 ->
  GzipGetsFileFrameA.frame D (ac_L F) R m1 s d dx lb lib fk lo (ac_ab F) p base n old sp thread fc true line final (ms_mem last) ->
  GzipGetsFileIterationA.returned_line ra sp (wz (ac_gp F)) thread (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB))
    (wz (V_A F)) (wz 2) (wz p) (wz (FB+208)) (wz n) s9 s10 (wz SHB) fr fc line last ->
  gz_self base=gz_self g -> gz_blks base=gz_blks g -> gz_mode base=gz_mode g ->
  returned F FB R d0 dx s m sv i e line final p n fc last.
Proof.
  intros top sp lo lb fk ra thread dx depth ctx state room slot kind payload read width signed runtime form opened
    original pre writes monotone result registers same_self same_blocks same_mode.
  pose proof (GzipGetsFileFrameA.line_at D (ac_L F) R m1 s d dx lb lib fk lo (ac_ab F) p base n old sp thread fc
    line final (ms_mem last) (proj2 width) result) as text.
  destruct result as (post & handle & (_ & ids & mode & _) & bound & _ & _ & _ & buffer).
  unfold GzStateBlkA.gzfpA in post;rewrite same_self,same_blocks in post.
  rewrite same_blocks in ids. rewrite same_mode in mode.
  destruct (GzipGetsFilePostA.file_frame_errno resv D 0 F FB R d0 d s m m1 (ms_mem last) c la lib er sv i e g p n fc
    ra next errno final depth ctx state room slot kind payload width signed runtime form opened original pre writes monotone
    post ids mode bound handle ltac:(eexists;exact buffer)) as (filed & room1 & hslot & kept).
  exists c,(ms_mem last),s9,s10,(wz SHB). refine (conj filed (conj room1 (conj hslot (conj kept (conj (eq_trans mode read) (conj text _)))))).
  destruct registers as (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & eqn).
  unfold SA_A43_proof.ret43,arm_regsSA. rewrite ret_pc_even in eqn by
    (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]).
  exists ra,u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,fr. exact eqn.
Qed.

Definition callee {rc:runConstT} resv := forall F FB R d0 d s m c sv i e g p n fc ms line final next errno,
  SA_A43_proof.ctx43 resv F FB sv -> SA_A43_proof.st43c lr hp AI F FB R d s m c sv -> SA_A43_proof.room43 d0 0 d ->
  SA_A43_proof.hslot43 d c i e p -> h_kind e=K_GZ -> h_p e=Some (ZO_gz g) -> gz_mode g=GZ_READ ->
  GzipGetsFileLoop.ready g -> 1<n<=32768 -> GzBoundS.gz_runU (d_steps d-1) g -> collect n g d=GzipGetsFileLoop.Done line final next errno ->
  frm0 fc -> (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  GzipGetsPublicEntryA.callsite F FB p n fc m ms ->
  evtF psegsAS R (fun last=>GzReadM.gz_rhinv g /\ SysState.sys_wf (zt_sys (d_t d)) /\
    returned F FB R d0 (updated d next errno) s m sv i e line final p n fc last) ms.

Lemma value {rc:runConstT} resv n g d s line final next errno :
  1<n -> GzipGetsFileLoop.ready g -> GzReadM.gz_rhinv g -> SysState.sys_wf (zt_sys (d_t d)) ->
  collect n g d=GzipGetsFileLoop.Done line final next errno ->
  SA_A43_proof.mGG43 resv n g d s=retD (GzipGetsFileLoop.terminated_line line,final) (updated d next errno) s.
Proof.
  intros width ready read system done. apply GzipGetsFileValueA.unlogged.
  exact (GzipGetsFileLoop.public (Nat.pred GzReadM.GZ_RD_FUEL) (GzRdSFuel.GZ_RD_SFUEL g) n g _ line final next errno
    (d_alloc_n d) (d_sched32 d) (d_cfg d) (zt_errno (d_t d)) [] width ready read system done).
Qed.

Definition report n g (raw:option (list Z)) :=
  match raw with None=>Model.status n g | Some bytes=>
    bindD (SA_A43_proof.mNT43 n 0 (GzqS.gz_errnum g) (GzqS.gzeof_m g)) (fun _=>bindD (SA_A43_proof.mRP43 bytes) (fun _=>retD DSL_OK)) end.

Lemma model_result {rc:runConstT} resv sc (d:DS) s i e g b dx raw final dy :
  fst (Model.Calc.hgetDA K_GZ d)=Some (i,e) -> h_p e=Some (ZO_gz g) -> Model.Input.length_arg d=(b,dx) ->
  SA_A43_proof.mGG43 resv (Z.of_N b) g dx s=retD (raw,final) dy s ->
  ZArmsModelSA.ZSTEPSA resv sc 43%N d s=report (Z.of_N b) final raw (SA_A43_proof.hs43 dy i final (h_n e)) s.
Proof.
  intros chosen payload bound value.
  rewrite (GzipGetsCallModel.selected_model resv sc d s i e g b dx chosen payload bound).
  unfold bindD,mbind. rewrite value. destruct raw;reflexivity.
Qed.

Definition selected_for (case:Z->gzst->DS->list Z->gzst->SysState.sysS->Z->Prop) (d:DS) :=
  let '(b,dx):=Model.Input.length_arg d in
  exists i e g line final next errno, fst (Model.Calc.hgetDA K_GZ d)=Some (i,e) /\ h_p e=Some (ZO_gz g) /\
    1<Z.of_N b /\ case (Z.of_N b) g dx line final next errno.

Definition callee_for {rc:runConstT} resv (case:Z->gzst->DS->list Z->gzst->SysState.sysS->Z->Prop) :=
  forall F FB R d0 d s m c sv i e g p n fc ms line final next errno,
  SA_A43_proof.ctx43 resv F FB sv -> SA_A43_proof.st43c lr hp AI F FB R d s m c sv -> SA_A43_proof.room43 d0 0 d ->
  SA_A43_proof.hslot43 d c i e p -> h_kind e=K_GZ -> h_p e=Some (ZO_gz g) -> gz_mode g=GZ_READ ->
  1<n<=32768 -> GzBoundS.gz_runU (d_steps d-1) g -> case n g d line final next errno ->
  frm0 fc -> (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  GzipGetsPublicEntryA.callsite F FB p n fc m ms ->
  evtF psegsAS R (fun last=>(forall sy,SA_A43_proof.mGG43 resv n g d sy=retD (GzipGetsFileLoop.terminated_line line,final) (updated d next errno) sy) /\
    returned F FB R d0 (updated d next errno) s m sv i e line final p n fc last) ms.

Theorem operation_for {rc:runConstT} resv case (service:callee_for resv case) d : selected_for case d -> GzipReadOperationA.at_input resv 43%N d.
Proof.
  unfold selected_for. destruct (Model.Input.length_arg d) as [b dx] eqn:args.
  intros (i & e & g & line & final & next & errno & chosen & payload & wide & complete)
    F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s7 s8 s9 s10 t3 t4 t5 t6 fr fc m ok top block fp (c & mc) saved frame fake inv room bits reserved -> -> form cap gzip kit.
  destruct (Z.eq_dec (gz_mode g) GZ_READ) as [mode|wrong].
  2:{ assert (early:GzipGetsRejectedDispatch.early d (Some g)) by (exists i,e;exact (conj chosen (conj payload (or_intror (or_introl wrong))))).
      eapply (SA_A37_proof.implMDA_ext37 R _ (GzipGetsRejectedDispatch.early_result d (Some g))).
      - intro;apply (GzipGetsRejectedDispatch.early_equation resv io d (Some g));first [exact early|exact inv|apply cap;lia].
      - eapply (GzipGetsNullOperationA.run resv d (Some g) early);first [eassumption|now exists c|reflexivity]. }
  assert (ctx:SA_A43_proof.ctx43 resv F FB sv) by exact (conj ok (conj top (conj block (conj saved reserved)))).
  assert (st:SA_A43_proof.st43 lr hp AI F FB R d s m sv) by (exists c;exact (conj fp (conj mc (conj (ex_intro _ lo (ex_intro _ mid frame)) fake)))).
  assert (room0:SA_A43_proof.room43 d 0 d) by exact (conj room (conj gzip (conj (ArmKitPA.mf_reflA 0 d ltac:(lia) (proj1 (proj1 room))) inv))).
  apply SA_A43_proof.implMDA_prefix43. eapply evtF_cut;[eapply GzipGetsPublicEntryA.enter;eassumption|].
  intros ms prefix. unfold GzipGetsPublicEntryA.exit in prefix;rewrite args,chosen in prefix.
  destruct prefix as (cx & fx & mx & formx & roomx & statex & keep & width & p & slot & site).
  pose proof (proj2 (GzipGetsOneModelA.selector d)) as selected_slot;rewrite chosen in selected_slot. destruct selected_slot as [index original].
  pose proof (proj2 (GzipGetsFilePostA.entry_bound d dx i g roomx index ltac:(now rewrite original))) as bound.
  eapply evtF_cut;[exact (service F FB R d dx s mx cx sv i e g p (Z.of_N b) fx ms line final next errno
    ctx statex roomx slot (GzipGetsOneModelA.selected_kind d i e chosen) payload mode ltac:(lia) bound complete
    formx (ex_intro _ m (conj kit keep)) site)|].
  intros last (source & cy & my & r9 & r10 & r11 & statey & roomy & filed & preserved & read_mode & bytes & ret).
  set (dy:=SA_A43_proof.hs43 (updated dx next errno) i final (h_n e)) in *.
  apply evtF_done. eapply (SA_A37_proof.implMDA_ext37 R _ (report (Z.of_N b) final (GzipGetsFileLoop.terminated_line line) dy)).
  { intros sy. rewrite GzipModel.capped_step by (first [lia|apply cap;lia]).
    eapply model_result;[exact chosen|exact payload|exact args|exact (source sy)]. }
  assert (held:presFA AI (arm_ctxA F FB) (winArmSA F FB) m my) by (eapply SA_A43_proof.presFA_trans43;eassumption).
  destruct line as [|b0 rest];cbn [GzipGetsFileLoop.terminated_line report] in bytes,ret |- *.
  - eapply GzipGetsNullReturnA.returned with (mx:=my)(c:=cy)(k:=0)(idx:=i)(p:=p);
      first [eassumption|lia|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|now left].
  - eapply GzipGetsOneOperationA.success with (mx:=my)(cx:=cy)(k:=0)(i:=i)(p:=p);
      first [eassumption|lia|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|now left].
Qed.

Theorem operation {rc:runConstT} resv (service:callee resv) d : selected d -> GzipReadOperationA.at_input resv 43%N d.
Proof.
  set (case:=fun n g (dx:DS) line final next errno=>GzipGetsFileLoop.ready g /\ collect n g dx=GzipGetsFileLoop.Done line final next errno).
  assert (run:callee_for resv case).
  { intros F FB R d0 dx s m c sv i e g p n fc ms line final next errno ctx st room slot kind payload read width budget
      [ready done] form runtime site.
    eapply evtF_mono;[exact (service F FB R d0 dx s m c sv i e g p n fc ms line final next errno ctx st room
      slot kind payload read ready width budget done form runtime site)|].
    intros last (rh & wf & ret). split;[intro sy;eapply value;[lia|exact ready|exact rh|exact wf|exact done]|exact ret]. }
  intro chosen;apply (operation_for resv case run d).
  unfold selected in chosen;unfold selected_for. destruct (Model.Input.length_arg d) as [b dx].
  destruct chosen as (i & e & g & picked & payload & width & ready & line & final & next & errno & done).
  exists i,e,g,line,final,next,errno. exact (conj picked (conj payload (conj width (conj ready done)))).
Qed.

Theorem dispatch_for {rc:runConstT} resv case (service:callee_for resv case) :
  DispatchSA.dsl_step_call_stmtSA_for resv (ZArmsModelSA.ZSTEPSA resv io) (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS
    lr hp AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit
    (fun _ _ _ d=>SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) /\ selected_for case d) 43%N.
Proof. apply GzipReadOperationA.dispatch_at;[lia|exact (operation_for resv case service)]. Qed.

Theorem dispatch {rc:runConstT} resv (service:callee resv) :
  DispatchSA.dsl_step_call_stmtSA_for resv (ZArmsModelSA.ZSTEPSA resv io) (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS
    lr hp AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit
    (fun _ _ _ d=>SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) /\ selected d) 43%N.
Proof. apply GzipReadOperationA.dispatch_at;[lia|exact (operation resv service)]. Qed.
