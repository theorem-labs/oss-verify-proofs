(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadOutputAU BufferContractAU GzErrorCallAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation image := psegsAUS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module Out := GzipReadOutputAU.
Section Read.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (sv:list word) (idx:N) (n p:Z) (keep:bool).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Definition returned_for (data:Z->list Z->mem->Prop) request R d m (x:(Z*list Z*gzst)*DS) s' R' ms :=
  let '(result,bytes,g',dx):=x in let filed:=ShadowGzipHandle.store idx n g' dx in
  exists k c' m' fc fr (ra a1 a2 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6:word),
    ms=MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz result) a1 a2 a3 a4 a5 a6 a7
           (wz (Z.b2z keep)) (wz request) (wz p) (wz (FB+272)) (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
          fr (pc 9952) fc None m' (seg_rom image) /\
    frm0 fc /\ data result bytes m' /\ FP.fpk (ac_L F) R R' /\ fpA F R' /\ MemInvAc lr hp AI (arm_ctxA F FB) R' filed s' m' c' /\
    (exists lo mid,dframeA F FB lo mid sv m') /\ dfkA FB m' /\ pres m m' /\ ArmKitPA.mfSA k d filed /\ 0<=k<=9 /\ dinv filed /\
    DslState.h_p (DslBytes.nthN idx (d_h filed) DslState.h_empty)=Some (ZO_gz g') /\ DslBytes.nthN idx (pws c') 0=p /\
    (KeepDefsSAU.astr_okSAU m -> KeepDefsSAU.astr_okSAU m').
Definition returned_at := returned_for (fun result _ _=>result=0 \/ result=(-1)).
Definition returned := returned_at 0.

Definition data_at request result bytes (m:mem) :=
  -1<=result<=request /\ (0<result -> result=Z.of_nat (length bytes)) /\
  Z.of_nat (length bytes)<=request /\ Forall (fun b=>0<=b<256) bytes /\
  GzReadSAU.buf_bytesA AddrAUS.d_sc_io bytes m.

Definition after resv request (e:DslState.handle zobj) g : Z*list Z*gzst -> MD PStateA AsanCtrl.aptr zt zobj Z :=
  ltac:(let t:=eval cbv beta iota zeta delta [SA_A39_steps.rd39_gz_tail] in
    (SA_A39_steps.rd39_gz_tail resv idx (DslState.h_n e) request keep g) in
    lazymatch t with bindD _ ?k=>exact k end).

Theorem join_with (data:Z->list Z->mem->Prop) (lower:forall val bytes mm,data val bytes mm -> -1<=val)
    request (range:0<=request<=32768) resv R0 (d0:DS) m0 R (d:DS) s m ms e g :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> FB mod 64=0 -> length sv=13%nat ->
  FP.fpk (ac_L F) R0 R -> pres m0 m -> ArmKitPA.mfSA 0 d0 d -> d_pc d<=d_fe d ->
  d_out_bytes d0+239*64<2^63 -> 0<p -> (idx<16)%N -> DslState.h_p e=Some (ZO_gz g) -> n=DslState.h_n e ->
  (forall result bytes g' dx sx Rx mx,0<result -> (exists mm,data result bytes mm) ->
    returned_for data request R d m ((result,bytes,g'),dx) sx Rx mx ->
    impl Rx (after resv request e g (result,bytes,g') dx) sx (Out.post F FB R0 d0 m0 sv) mx) ->
  impl R (SA_A39_steps.rd39_mRD resv request g d) s (returned_for data request R d m) ms ->
  impl R (SA_A39_row.rd39_tail resv (Some (idx,e)) (Z.to_N request) keep d) s (Out.post F FB R0 d0 m0 sv) ms.
Proof.
  intros ok sp block aligned len pk prefix effects cursor room pos slot found number positive native.
  rewrite (SA_A39_steps.rd39_tail_gz resv idx e (Z.to_N request) keep g found), Z2N.id by lia.
  unfold SA_A39_steps.rd39_gz_tail,bindD at 1. eapply IK.implMDA_bind;[exact native|].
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
  eapply (BufferContractAU.implMDA_ext37 Rx _ (Out.output request result (gz_err g') (GzqS.gzeof_m g') filed)).
  { intros st. unfold SA_A39_steps.rd39_mNT,GzqS.gz_errnum. rewrite valid. reflexivity. }
  eapply (Out.from_read F FB R0 d0 m0 sv Rx filed sx mm cx k p idx request g' result);try solve [eassumption|lia].
  - eapply FP.fpk_trans;eassumption.
  - rewrite (ArmKitPA.mf_feA _ _ _ ticks);exact (proj2 (ArmKitPA.mf_pcA _ _ _ ticks)).
  - eapply ASpPresSAU.presFA_trans;eassumption.
  - pose proof (ArmKitPA.mf_out_bytesA _ _ _ total);lia.
Qed.
Definition join_at request (range:0<=request<=32768) resv R0 (d0:DS) m0 R (d:DS) s m ms e g
    ok sp block aligned len pk prefix effects cursor room pos slot found number :=
  join_with (fun result _ _=>result=0 \/ result=(-1))
    ltac:(intros val bytes mm [->| ->];lia) request range resv R0 d0 m0 R d s m ms e g
    ok sp block aligned len pk prefix effects cursor room pos slot found number
    ltac:(intros result bytes g' dx sx Rx mx positive [mm [is_zero|is_error]];lia).
Definition join := join_at 0 ltac:(lia).
End Read.
