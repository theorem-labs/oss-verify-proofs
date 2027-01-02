(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzGetsM ZSerDI ZSerS SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA DriverRuntimeKitA DriverCallAU A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetsBufferedModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsOneContextAU BufferContractAU
  GzipGetsPublicEntryAU GzipGetsOneInputsAU GzipGetsOneOperationAU GzipGetsLineAU GzipReadDispatchOnAU.
Local Open Scope Z_scope.
Module M := GzipGetsBufferedModelA.
Module Entry := GzipGetsPublicEntryAU.
Module Op := SA_A43_proof.
Module W := GzipGetsOneContextAU.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.

Definition returned {rc:runConstT} F FB R dx s m sv i (e:handle zobj) g p n fc ms :=
  let next:=M.after n g in let dy:=Op.hs43 dx i next (h_n e) in
  exists c mx s9 s10, W.state F FB R dy s mx c sv /\ dinv dy /\
    Op.gzslot43 dy c i next p /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
    GzipGetsLineAU.line mx (Some (M.raw n g)) /\
    BufferContractAU.ret37 F FB (wz 2) W.SA43_RET_GETS (wz io) (wz n) (wz p) (wz (FB+208)) s9 s10 (wz (V_A F)) fc mx ms.

Definition callee {rc:runConstT} resv := forall F FB R d0 dx s m c sv i e g p n fc ms,
  W.ctx resv F FB sv -> W.state F FB R dx s m c sv -> Op.room43 d0 0 dx ->
  Op.hslot43 dx c i e p -> h_kind e=K_GZ -> h_p e=Some (ZO_gz g) -> M.available n g -> 0<=n<=32768 -> frm0 fc ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  Entry.callsite F FB p n fc m ms -> evtF psegsAUS R (returned F FB R dx s m sv i e g p n fc) ms.

Theorem operation {rc:runConstT} resv (service:callee resv) d :
  M.selected d -> GzipReadDispatchOnAU.on_input resv 43%N d.
Proof.
  intros (i & e & g & pick & payload & ready) F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok top block fp (c & mc) saved frame fake inv room bits reserved -> -> form cap gzip kit.
  assert (ctx:W.ctx resv F FB sv) by exact (conj ok (conj top (conj block (conj saved reserved)))).
  assert (st:W.state F FB R d s m c sv) by exact (conj fp (conj mc (conj (ex_intro _ lo (ex_intro _ mid frame)) fake))).
  assert (room0:Op.room43 d 0 d) by exact (conj room (conj gzip (conj (ArmKitPA.mf_reflA 0 d ltac:(lia) (proj1 (proj1 room))) inv))).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply evtF_cut;[eapply Entry.enter;eassumption|].
  intros ms prefix. unfold Entry.exit in prefix. rewrite pick in prefix.
  destruct (M.M.Input.length_arg d) as [b dx] eqn:bound;cbn [fst snd] in ready.
  destruct prefix as (cx & fx & mx & formx & roomx & statex & keep & width & p & slot & call).
  destruct (GzipGetsOneInputsAU.selected_handle F FB R dx s mx cx i e g p (proj1 (proj2 statex))
    (proj2 (proj2 (proj2 roomx))) slot payload) as (la & lib & er & opened & handle).
  pose proof (proj1 ((proj1 (proj2 (proj1 handle))) (proj1 ready))) as rh.
  pose proof (M.M.Select.selected_kind d i e pick) as kind.
  eapply evtF_cut;[exact (service F FB R d dx s mx cx sv i e g p (Z.of_N b) fx ms ctx statex roomx slot kind payload ready width formx (ex_intro _ m (conj kit keep)) call)|].
  intros last (cy & my & r9 & r10 & statey & invy & selected & kept & line & ret).
  apply evtF_done. eapply (BufferContractAU.implMDA_ext37 R _ (M.report (Z.of_N b) g (Op.hs43 dx i (M.after (Z.of_N b) g) (h_n e)))).
  { intros sy. rewrite GzipModel.capped_step by (first [lia|apply cap;lia]).
    eapply M.operation;eassumption. }
  unfold M.report. eapply GzipGetsOneOperationAU.success with (cx:=cy)(first:=my)(k:=0)(idx:=i)(p:=p);
    try solve [eassumption|lia|apply Zone.fpk_refl|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;eassumption].
  - destruct roomx as (arm & gz & mf & _). exact (conj arm (conj gz (conj (Op.mf_hs43 _ _ _ _ _ _ mf) invy))).
  - left. exact (proj1 ready).
Qed.

Theorem dispatch {rc:runConstT} resv (service:callee resv) :
  DriverCallAU.call resv (ZArmsModelSA.ZSTEPSA resv io) (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS
    lr hp AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit
    (fun _ _ _ d=>M.selected d) 43%N.
Proof. apply GzipReadDispatchOnAU.dispatch_on;[lia|exact (operation resv service)]. Qed.
