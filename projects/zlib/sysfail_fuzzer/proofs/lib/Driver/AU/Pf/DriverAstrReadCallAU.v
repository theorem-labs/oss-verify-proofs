(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrReadOutputAU DriverAstrRepAU GzipReadCallAU.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Walk Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A39_row SA_A39_steps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ASpPresSAU KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrReadOutputAU BufferContractAU GzErrorCallAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation image := psegsAUS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Section Read.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (sv:list word) (idx:N) (n p:Z) (keep:bool).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Definition after resv request (e:DslState.handle zobj) g : Z*list Z*gzst -> MD PStateA AsanCtrl.aptr zt zobj Z :=
  ltac:(let t:=eval cbv beta iota zeta delta [SA_A39_steps.rd39_gz_tail] in
    (SA_A39_steps.rd39_gz_tail resv idx (DslState.h_n e) request keep g) in
    lazymatch t with bindD _ ?k=>exact k end).

Theorem join_with (data:Z->list Z->mem->Prop) (lower:forall val bytes mm,data val bytes mm -> -1<=val)
    request (range:0<=request<=32768) resv R0 (d0:DS) m0 R (d:DS) s m ms e g :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> FB mod 64=0 -> length sv=13%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> pres m0 m -> ArmKitPA.mfSA 0 d0 d -> d_pc d<=d_fe d ->
  d_out_bytes d0+239*64<2^63 -> 0<p -> (idx<16)%N -> DslState.h_p e=Some (ZO_gz g) -> n=DslState.h_n e -> KeepDefsSAU.astr_okSAU m ->
  (forall result bytes g' dx sx Rx mx,0<result -> (exists mm,data result bytes mm) ->
    GzipReadCallAU.returned_for F FB sv idx n p keep data request R d m ((result,bytes,g'),dx) sx Rx mx ->
    impl Rx (after resv request e g (result,bytes,g') dx) sx (DriverAstrReadOutputAU.post F FB R0 d0 m0 sv) mx) ->
  impl R (SA_A39_steps.rd39_mRD resv request g d) s (GzipReadCallAU.returned_for F FB sv idx n p keep data request R d m) ms ->
  impl R (SA_A39_row.rd39_tail resv (Some (idx,e)) (Z.to_N request) keep d) s (DriverAstrReadOutputAU.post F FB R0 d0 m0 sv) ms.
Proof.
  intros ok sp block aligned len pk prefix effects cursor room pos slot found number buffer positive native.
  rewrite (SA_A39_steps.rd39_tail_gz resv idx e (Z.to_N request) keep g found), Z2N.id by lia.
  unfold SA_A39_steps.rd39_gz_tail,bindD at 1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind;[exact native|].
  intros [[[result bytes] g'] dx] sx Rx ms' facts.
  pose proof facts as (k & cx & mm & fcx & frx & ra & b1 & b2 & b3 & b4 & b5 & b6 & b7 &
    t0 & t1 & t2 & t3 & t4 & t5 & t6 & regs & frm & payload & pk' & fp & mem & real & fake & kept & ticks & limit & invariant & selected & pointed & keep_buffer).
  destruct (Z_lt_dec 0 result) as [has_data|empty].
  { apply (positive result bytes g' dx sx Rx ms' has_data (ex_intro _ mm payload) facts). }
  subst ms'. assert (small:result=0 \/ result=(-1)) by (pose proof (lower _ _ _ payload);lia).
  rewrite number in ticks,mem,invariant,selected.
  set (filed:=ShadowGzipHandle.store idx (DslState.h_n e) g' dx) in *.
  assert (total:ArmKitPA.mfSA k d0 filed) by (exact (ArmKitPA.mf_transA 0 k d0 d filed effects ticks ltac:(lia) ltac:(lia))).
  assert (no_data:(0 <? result)=false) by (apply Z.ltb_ge;destruct small;lia).
  cbn [fst snd]. rewrite no_data.
  destruct (GzErrorCallAU.handle_cells F FB Rx filed sx mm cx idx g' p block mem invariant pos slot selected pointed)
    as (_ & _ & _ & _ & _ & valid & _).
  eapply (BufferContractAU.implMDA_ext37 Rx _ (DriverAstrReadOutputAU.output request result (gz_err g') (GzqS.gzeof_m g') filed)).
  { intros st. unfold SA_A39_steps.rd39_mNT,GzqS.gz_errnum. rewrite valid. reflexivity. }
  pose proof (proj2 (DriverAstrRepAU.cells _ _ _ _ _ _) (conj mem (keep_buffer buffer))) as strong.
  eapply (DriverAstrReadOutputAU.from_read F FB R0 d0 m0 sv Rx filed sx mm cx k p idx request g' result);try solve [eassumption|lia].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption.
  - rewrite (ArmKitPA.mf_feA _ _ _ ticks);exact (proj2 (ArmKitPA.mf_pcA _ _ _ ticks)).
  - eapply ASpPresSAU.presFA_trans;eassumption.
  - pose proof (ArmKitPA.mf_out_bytesA _ _ _ total);lia.
Qed.
Definition join_at request (range:0<=request<=32768) resv R0 (d0:DS) m0 R (d:DS) s m ms e g
    ok sp block aligned len pk prefix effects cursor room pos slot found number buffer :=
  join_with (fun result _ _=>result=0 \/ result=(-1))
    ltac:(intros val bytes mm [->| ->];lia) request range resv R0 d0 m0 R d s m ms e g
    ok sp block aligned len pk prefix effects cursor room pos slot found number buffer
    ltac:(intros result bytes g' dx sx Rx mx positive [mm [is_zero|is_error]];lia).
Definition join := join_at 0 ltac:(lia).
End Read.
