(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Mem Frame Cells ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) GzStateS DslZlibS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipGetsSkipBufferModel GzipReadAtSkipBufferModel GzBoundS ZSerDI ZSerS SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame ShadowA RTlsA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA GzRepsCA stage_siteSA_io_proof DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA DriverRuntimeKitA A_minvA GzRhinvCA ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk SA_A37_proof GzipGetsSkipBufferEntryA
  GzipGetsSkipBufferA GzipGetsOneInputsA GzipGetsOneModelA GzipGetsOneOperationA GzipGetsOneValueA GzipGetsLineA
  GzipGetsFilePostA GzipGetsPublicEntryA GzipGetsFileLoopOperationA GzipGetsOperandsA GzipReadFileFrameA
  GzipReadBufferLoopFrameA GzipReadCallFrameA GzipReadOperationA GzipFreadFiledA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ra := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation thread := (wz RATP_A).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation skipped := GzipReadAtSkipBufferModel.skipped.

Definition selected (d:dstate AsanCtrl.aptr zt zobj) :=
  fst (GzipGetsOperandsA.length_arg d)=1%N /\ exists i e g,
    fst (ArmKitM1SA.hgetDA K_GZ d)=Some (i,e) /\ h_p e=Some (ZO_gz g) /\
    gz_mode g=GZ_READ /\ gz_again g=0 /\ 0<gz_skip g<=gz_have g.

Lemma value {rc:runConstT} resv g d s :
  gz_mode g=GZ_READ -> gz_again g=0 -> 0<gz_skip g<=gz_have g ->
  SA_A43_proof.mGG43 resv 1 g d s=retD (Some [0],skipped g) d s.
Proof.
  intros read again covered. apply GzipGetsOneValueA.immediate.
  rewrite GzipGetsSkipBufferModel.one by assumption. reflexivity.
Qed.

Theorem callee {rc:runConstT} resv F FB R d0 d s m c sv i e g p fc ms :
  SA_A43_proof.ctx43 resv F FB sv -> SA_A43_proof.st43c lr hp AI F FB R d s m c sv -> SA_A43_proof.room43 d0 0 d ->
  SA_A43_proof.hslot43 d c i e p -> h_kind e=K_GZ -> h_p e=Some (ZO_gz g) -> gz_mode g=GZ_READ ->
  gz_again g=0 -> 0<gz_skip g<=gz_have g -> frm0 fc ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  GzipGetsPublicEntryA.callsite F FB p 1 fc m ms ->
  evtF psegsAS R (fun last=>let h:=skipped g in let dy:=SA_A43_proof.hs43 d i h (h_n e) in
    exists final s9 s10,SA_A43_proof.st43c lr hp AI F FB R dy s final c sv /\ SA_A43_proof.room43 d0 0 dy /\
    SA_A43_proof.gzslot43 dy c i h p /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m final /\
    GzipGetsLineA.line final (Some [0]) /\ SA_A43_proof.ret43 F FB (wz 2) SA_A43_walk.SA43_RET_GETS (wz io)
      (wz p) (wz (FB+208)) (wz 1) s9 s10 (wz SHB) fc final last) ms.
Proof.
  intros ctx state room slot kind payload read again covered form runtime site.
  assert (depth:4528<=4528<=ARM_STACK_A-SA_DS_FRAME) by (unfold ARM_STACK_A,SA_DS_FRAME;lia).
  eapply evtF_cut;[exact (GzipGetsSkipBufferEntryA.run_prefix resv 4528 F FB R d0 d s m c sv i e g p 1 fc ms
    depth ctx state room slot payload read again covered ltac:(lia) form runtime site)|].
  intros cut (la & lib & er & junk & s9 & s10 & old & cursor & mid & t0 & t1 & t2 & r0 & r1 & b0 & b1 & b2 & b3 &
    a5 & a6 & a7 & r5 & r7 & r8 & r9 & r10 & r11 & t3 & t4 & t5 & t6 & fr & -> & opened & hand & pre & pinned &
    buffer & array & topw & moved & pointer & count & (block & (saved & free & valid & geo & area) & _) & apart & edits & mono).
  set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (lo:=ac_lo F) in *.
  set (lb:=ac_lb F++la) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *.
  destruct (GzipReadBufferLoopFrameA.bounds resv 4528 0 (ac_L F) R m s d lb lib fk ra sp thread fc lo (ac_ab F)
    p g ltac:(lia) pre hand) as (above & upper & floor & low & _). rewrite topw in low.
  destruct (GzipGetsOneInputsA.first_byte _ _ array) as (b & destination).
  assert (global:glob_shzSA m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened;tauto).
  destruct (GzipGetsOneInputsA.first_shadow F R m (proj1 state) global) as (shadow & window).
  assert (shadow':u8ro psegsAS mid (shadow_of io) [Z_to_bv 8 0]).
  { eapply u8ro_transport;[exact shadow|exact edits|].
    change (disjoint_from (GzipGetsSkipBufferA.writes top p) (shadow_of io) 1).
    pose proof block as (_ & _ & band). pose proof (@ATOP_lo rc).
    change (shadow_of io) with 2148267884. unfold amem_rng,HIGHMEM_LO,SHB,ATOP_MIN in *.
    cbn [GzipGetsSkipBufferA.writes disjoint_from];intuition lia. }
  eapply evtF_mono;[eapply GzipGetsSkipBufferA.finish_one;first [eassumption|exact area]|].
  intros last (final & -> & zero & returned & wm & good & stack).
  assert (updated:=GzipGetsSkipBufferEntryA.handle_after resv 4528 F FB R d s m la lib p (skipped g) mid final fc
    pre ltac:(lia) moved returned wm).
  assert (preserved:GzipGetcIdleA.native_post 4528 sp thread (ac_L F) R lb lib fk
    (fun a=>gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf io 1 a) lo m s d final lib fc (ac_ab F) R).
  { eapply GzipReadBufferLoopFrameA.caller;[lia|lia|exact pre|exact hand| |eapply wmono_trans;eassumption|exact good|now rewrite topw].
    rewrite topw;eapply munch_trans;eapply munch_weaken;[|exact edits| |exact returned];
      intros a away;cbn [GzipGetsSkipBufferA.writes outside] in *;intuition lia. }
  assert (cell:rw_cells psegsAS final io [CB 1 [Z_to_bv 8 0]]).
  { destruct zero as ((_ & z) & wr);split;[split;[cbn;auto|exact z]|exact wr]. }
  assert (whole:rw_cells psegsAS final io [CB 32769 ([Z_to_bv 8 0]++skipn 1 old)]).
  { change 32769%nat with (1+32768)%nat. apply stage_siteSA_io_proof.rw_cells_CB_appA;[exact cell|].
    eapply rw_cells_transport;[apply stage_siteSA_io_proof.rw_cells_CB_suffixA;exact array|exact returned|exact wm|].
    change (disjoint_from [(io,io+1);(top-176,top)] (io+1) 32768).
    assert (io+32769<=ATOP_MIN) by (apply Z.leb_le;reflexivity). pose proof (@ATOP_lo rc). cbn [disjoint_from];intuition lia. }
  assert (same:GzipReadFileFrameA.state d (zt_sys (d_t d)) (zt_errno (d_t d))=d).
  { destruct d;cbn;match goal with z:zt |- _=>destruct z;reflexivity end. }
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (GzipFreadFiledA.Law.LR_ZTINV_lawA_ok GzipFreadFiledA.Zd.srep_defA GzipFreadFiledA.Zi.srep_infA
    GzipFreadFiledA.Zt.trepA GzipFreadFiledA.Zt.tfpA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA _ _ _ _ _ library)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & signed).
  assert (budget:GzBoundS.gz_runU (d_steps d) (skipped g)).
  { apply GzipGetsSkipBufferModel.skipped_budget;[exact (proj1 (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 hand))))|exact covered|].
    assert (table:forall j h,(j<16)%N -> h_p (nthN j (d_h d) h_empty)=Some (ZO_gz h) -> GzBoundS.gz_runU (d_steps d) h)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened;tauto).
    apply (table i);[exact (proj1 (proj2 slot))|rewrite (proj1 (proj2 (proj2 slot)));exact payload]. }
  pose proof (GzipGetsFilePostA.file_frame_errno resv 4528 0 F FB R d0 d s m m final c la lib er sv i e g p 1 fc ra
    (zt_sys (d_t d)) (zt_errno (d_t d)) (skipped g) depth ctx state room slot kind payload ltac:(lia) signed runtime form
    opened hand pre (munch_refl _ _) (wmono_refl _ _) ltac:(rewrite same;exact preserved) ltac:(destruct g;reflexivity) eq_refl
    ltac:(rewrite same;exact budget) ltac:(rewrite same;exact updated) ltac:(eexists;exact whole)) as filed.
  rewrite same in filed. destruct filed as (st & room' & slot' & keep).
  exists final,s9,s10. refine (conj st (conj room' (conj slot' (conj keep (conj (GzipGetsLineA.one _ zero) _))))).
  unfold SA_A43_proof.ret43,arm_regsSA. rewrite ret_pc_even by
    (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]). repeat eexists.
Qed.

Theorem operation {rc:runConstT} resv d : selected d -> GzipReadOperationA.at_input resv 43%N d.
Proof.
  intros (capacity & i & e & g & picked & payload & read & again & covered)
    F FB R s lo mid sv rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok top block fp (c & mc) length_sv frame fake inv room bits reserved -> -> form cap gzip kit.
  destruct (GzipGetsOperandsA.length_arg d) as [b dx] eqn:args;cbn [fst] in capacity;subst b.
  assert (ctx:SA_A43_proof.ctx43 resv F FB sv) by exact (conj ok (conj top (conj block (conj length_sv reserved)))).
  assert (st:SA_A43_proof.st43 lr hp AI F FB R d s m sv)
    by (exists c;exact (conj fp (conj mc (conj (ex_intro _ lo (ex_intro _ mid frame)) fake)))).
  assert (room0:SA_A43_proof.room43 d 0 d)
    by exact (conj room (conj gzip (conj (ArmKitPA.mf_reflA 0 d ltac:(lia) (proj1 (proj1 room))) inv))).
  apply SA_A43_proof.implMDA_prefix43. eapply evtF_cut;[eapply GzipGetsPublicEntryA.enter;eassumption|].
  intros ms prefix;unfold GzipGetsPublicEntryA.exit in prefix;rewrite args,picked in prefix.
  destruct prefix as (cx & fx & mx & formx & roomx & statex & keep & width & p & slot & site).
  eapply evtF_cut;[exact (callee resv F FB R d dx s mx cx sv i e g p fx ms ctx statex roomx slot
    (GzipGetsOneModelA.selected_kind d i e picked) payload read again covered formx (ex_intro _ m (conj kit keep)) site)|].
  intros last (final & r9 & r10 & statey & roomy & filed & preserved & line & ret). apply evtF_done.
  eapply (SA_A37_proof.implMDA_ext37 R _ (GzipGetsFileLoopOperationA.report 1 (skipped g) (Some [0])
    (SA_A43_proof.hs43 dx i (skipped g) (h_n e)))).
  { intro sy;rewrite GzipModel.capped_step by (first [lia|apply cap;lia]).
    exact (GzipGetsFileLoopOperationA.model_result resv io d sy i e g 1%N dx (Some [0]) (skipped g) dx
      picked payload args (value resv g dx sy read again covered)). }
  eapply GzipGetsOneOperationA.success with (mx:=final)(cx:=cx)(k:=0)(i:=i)(p:=p);
    first [eassumption|lia|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|now left|
      eapply SA_A43_proof.presFA_trans43;eassumption].
Qed.

Theorem dispatch {rc:runConstT} resv :
  DispatchSA.dsl_step_call_stmtSA_for resv (ZArmsModelSA.ZSTEPSA resv io) (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS
    lr hp AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit
    (fun _ _ _ d=>SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) /\ selected d) 43%N.
Proof. apply GzipReadOperationA.dispatch_at;[lia|exact (operation resv)]. Qed.
