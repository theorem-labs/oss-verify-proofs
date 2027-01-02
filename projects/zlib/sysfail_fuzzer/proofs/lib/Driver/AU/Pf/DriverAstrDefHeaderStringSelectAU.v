(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderExtraStartAU DriverAstrDefHeaderFileDataAU DriverAstrDefHeaderFlagDataAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderScalarAU DriverAstrDefHeaderSpillAU DriverAstrDefHeaderStringAppendAU DriverAstrDefHeaderStringStoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderExtraStartAU DriverAstrDefHeaderStringStoreAU
 DriverAstrDefHeaderFileDataAU DriverAstrDefHeaderFlagDataAU DriverAstrDefHeaderStringAppendAU DriverAstrDefHeaderSpillAU DriverAstrDefHeaderScalarAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require CurrentStringSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module Data:= DriverAstrDefHeaderFileDataAU. Module Store:= DriverAstrDefHeaderStringStoreAU.
Module App:= DriverAstrDefHeaderStringAppendAU. Module M:=DefHeaderModel.
Section Select.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Variables (text:bool)(time:Z)(os xf:N)(crc name:bool)(ex nm:option(list Z))(ep np:Z)(saved addr:word).
Let sp:=ac_s1 F. Let prev:=if name then None else nm. Let prior:=if name then 0 else np.
Let named (v:option(list Z)):=if name then v else nm. Let commented (v:option(list Z)):=if name then None else v.
Let n_ptr (ptr:Z):=if name then ptr else np. Let c_ptr (ptr:Z):=if name then 0 else ptr.
Let ready:=Data.ready F r key hb text time os xf crc.
Let own xs:=P.owned F FB d0 m0 sv r pv key hb before xs la lb er.
Variables (rest:option(list Z)->DslMonad.MD PStateA aptrA zt zobj Z)
 (post:(Z*DS)->PStateA->footprint->machine_state->Prop).
Variables (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Definition start :=
 MS (mkR ra (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz sp)
  a0 a1 a2 a3 a4 a5 a6 a7 (wz FB) (wz(shadow_of FB)) (wz FB) (wz(hb+68)) (if name then addr else wz(hb+40)) (wz pv) (wz hb) (wz(V_A F)) (wz SHB) saved
  t3 t4 t5 t6) fr (wz(if name then DriverAstrDefHeaderExtraStartAU.name_entry else Store.after true)) fc None m (seg_rom psegsAUS).
Definition model:=DslMonad.bindD DslPrimD.dsl_flag (fun choice:bool=>
 DslMonad.bindD (if choice then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.CurrentStringSiteA.cstrSA resv 128%N else DslPrimD.ret None) rest).
Lemma select :
 B.ctx13 resv F FB sv -> frm0 fc -> own pre R d s m c -> ready pre m ex prev None ep prior 0 ->
 (forall val dx sx Rx mx cx extra ptr ret q0 q1 q2 b1 b2 b3 b4 b5 b6 b7 q3 q4 q5 q6 fx fcx,
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx -> frm0 fcx -> own (extra++pre) Rx dx sx mx cx ->
   ready (extra++pre) mx ex (named val) (commented val) ep (n_ptr ptr) (c_ptr ptr) ->
   implMDA Rx (rest val dx) sx post (Store.point F FB pv hb ptr name saved ret q0 q1 q2 b2 b3 b4 b5 b6 b7 q3 q4 q5 q6 fx fcx (Store.after name) b1 mx)) ->
 implMDA R (model d) s post start.
Proof.
 intros ctx f0 held data resume. pose proof ctx as (ok & top & fake & len & reserve).
 unfold model. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.implMDA_run_bind R _ FlagModel.flagD);[apply FlagModel.dsl_flag_run|].
 cbv beta zeta. apply B.implMDA_prefix13.
 unfold start,DriverAstrDefHeaderExtraStartAU.name_entry,Store.after.
 destruct name;do 2 zstep.
 all:eapply (DriverAstrDefHeaderFlagDataAU.read F FB d0 m0 sv r pv key hb before pre la lb er R s d c m);
   [exact ok|exact top|exact fake|exact len|exact held|exact data|].
 all:intros rt tx b1 b2 b3 b4 b5 b6 b7 entry owned header.
 all:rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
 all:destruct (fst (FlagModel.flagD d)) eqn:choice.
 all:zstep;zstep;try brF_t0 jump;try brF_f jump;try clear jump.
 2,4:apply ExecF.evtF_done;
   eapply (resume None (snd(FlagModel.flagD d)) s R entry _ [] 0);[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|exact f0|exact owned|exact header].
 all:pose proof header as (_ & _ & _ & _ & (pin & _));unfold DriverAstrDefHeaderScalarAU.saved in pin;fold sp in pin.
 all:destruct (DriverAstrDefHeaderSpillAU.access F FB d0 m0 sv r pv key hb before pre la lb er R s (snd(FlagModel.flagD d)) _ entry ok top owned 88 ltac:(lia))
   as (_ & _ & range & aligned & positive & upper & valid);fold sp in range,aligned,positive,upper.
 all:do 3 zstep;apply ExecF.evtF_done.
 1:eapply (App.call resv F FB d0 m0 sv r pv key hb before pre la lb er R s (snd(FlagModel.flagD d)) _ entry text time os xf crc true ex nm ep np saved rest post);
   [exact ctx|exact f0|exact owned|exact header|].
 2:eapply (App.call resv F FB d0 m0 sv r pv key hb before pre la lb er R s (snd(FlagModel.flagD d)) _ entry text time os xf crc false ex nm ep np saved rest post);
   [exact ctx|exact f0|exact owned|exact header|].
 all:intros;eapply resume;eassumption.
Qed.
End Select.
