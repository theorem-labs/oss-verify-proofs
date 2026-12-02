(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderFileDataAU DriverAstrDefHeaderFiledAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderStringSelectAU DriverAstrDefHeaderStringStoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderFiledAU DriverAstrDefHeaderPayloadAU
 DriverAstrDefHeaderFileDataAU DriverAstrDefHeaderStringStoreAU DriverAstrDefHeaderStringSelectAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel HeaderOptional.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=DefHeaderModel. Module P:= DriverAstrDefHeaderPayloadAU. Module Data:= DriverAstrDefHeaderFileDataAU.
Module Store:= DriverAstrDefHeaderStringStoreAU. Module Select:= DriverAstrDefHeaderStringSelectAU.
Section Fields.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)
 (before:DS)(la lb:list(aptrA*Z*Z))(er:word)(text:bool)(time:Z)(os xf:N)(crc:bool).
Let output:=DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv.
Let ready:=Data.ready F r key hb text time os xf crc. Let own xs:=P.owned F FB d0 m0 sv r pv key hb before xs la lb er.
Hypotheses (ctx:B.ctx13 resv F FB sv)(clock:0<=time<2^32)(osR:0<=Z.of_N os<256)(xfR:0<=Z.of_N xf<256).
Section Comment.
Variables (R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(pre:list(aptrA*Z*Z))(ex nm:option(list Z))(ep np:Z)(saved addr:word)
 (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Let start:=Select.start F FB pv hb m false saved addr ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc.
Lemma comment :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> frm0 fc -> own pre R d s m c -> ready pre m ex nm None ep np 0 ->
 implMDA R (HeaderOptional.comment resv r text time os xf crc ex nm d) s output start.
Proof.
 intros prior frm owned data. change (implMDA R (Select.model resv (HeaderOptional.finish r text time os xf crc ex nm) d) s output start).
 eapply (Select.select resv F FB d0 m0 sv r pv key hb before pre la lb er R s d c m text time os xf crc false ex nm ep np saved addr);
   [exact ctx|exact frm|exact owned|exact data|].
 intros val dx sx Rx mx cx extra ptr ret q0 q1 q2 b1 b2 b3 b4 b5 b6 b7 q3 q4 q5 q6 fx fcx grow f0 held fields.
 destruct fields as (cells & buffers & nz & cz & pin & mark & shadow & slot).
 apply B.implMDA_prefix13. unfold Store.point,Store.after. do 3 zstep. apply ExecF.evtF_done.
 eapply (DriverAstrDefHeaderFiledAU.run resv F FB R0 d0 m0 sv r before cx key hb (extra++pre) la lb er pv sx Rx dx mx fx fcx text time os xf crc
   q0 q1 q2 b2 b3 b4 b5 b6 b7 q3 q4 q5 q6 ex nm val ep np ptr);
   [exact ctx|exact f0|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact prior|exact grow]|exact held|exact clock|exact osR|exact xfR|exact cells|exact pin|exact mark|exact shadow|exact slot|exact buffers|exact nz|exact cz].
Qed.
End Comment.
Section Name.
Variables (R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(pre:list(aptrA*Z*Z))(ex:option(list Z))(ep:Z)(saved addr:word)
 (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Let start:=Select.start F FB pv hb m true saved addr ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc.
Lemma name :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> frm0 fc -> own pre R d s m c -> ready pre m ex None None ep 0 0 ->
 implMDA R (HeaderOptional.name resv r text time os xf crc ex d) s output start.
Proof.
 intros prior frm owned data. change (implMDA R (Select.model resv (HeaderOptional.comment resv r text time os xf crc ex) d) s output start).
 eapply (Select.select resv F FB d0 m0 sv r pv key hb before pre la lb er R s d c m text time os xf crc true ex None ep 0 saved addr);
   [exact ctx|exact frm|exact owned|exact data|].
 intros val dx sx Rx mx cx extra ptr ret q0 q1 q2 b1 b2 b3 b4 b5 b6 b7 q3 q4 q5 q6 fx fcx grow f0 held fields.
 eapply (comment Rx dx sx mx cx (extra++pre) ex val ep ptr saved addr ret q0 q1 q2 (wz ptr) b1 b2 b3 b4 b5 b6 b7 q3 q4 q5 q6 fx fcx);
   [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact prior|exact grow]|exact f0|exact held|exact fields].
Qed.
End Name.
End Fields.
