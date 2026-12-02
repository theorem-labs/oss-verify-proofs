(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderCrcAU DriverAstrDefHeaderDupStartAU DriverAstrDefHeaderExtraOutcomeAU DriverAstrDefHeaderExtraStartAU DriverAstrDefHeaderExtraStoreAU DriverAstrDefHeaderFileDataAU DriverAstrDefHeaderNoExtraAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderTakeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderNoExtraAU DriverAstrDefHeaderExtraStartAU DriverAstrDefHeaderExtraStoreAU DriverAstrDefHeaderExtraOutcomeAU DriverAstrDefHeaderDupStartAU DriverAstrDefHeaderArmAU DriverAstrDefHeaderTakeAU DriverAstrDefHeaderScalarAU DriverAstrDefHeaderByteDriverAU DriverAstrDefHeaderCrcAU DriverAstrDefHeaderFileDataAU DriverAstrDefHeaderPayloadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_take.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel HeaderOptional HeaderTake.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=DefHeaderModel. Module T:=HeaderTake. Module Outcome:= DriverAstrDefHeaderExtraOutcomeAU. Module Store:= DriverAstrDefHeaderExtraStoreAU. Module Data:= DriverAstrDefHeaderFileDataAU. Module P:= DriverAstrDefHeaderPayloadAU.
Section Select.
Context {rc:runConstT} (resv:list(Z*Z)).
Definition copying := forall F FB R0 d0 m0 sv r pv key hb before la lb er text time os xf crc d c src lit fr fc,
 B.ctx13 resv F FB sv -> frm0 fc -> 0<=time<2^32 -> 0<=Z.of_N os<256 -> 0<=Z.of_N xf<256 ->
 0<=zlength lit<=256 -> Forall (fun x=>0<=x<256) lit ->
 (0<zlength lit -> exists off, src=mv_prog c+off /\ 0<=off /\ off+zlength lit<=zlength(d_prog d) /\
    to_bytes lit=firstn (length lit) (skipn (Z.to_nat off) (to_bytes(d_prog d)))) ->
 Outcome.copy resv F FB R0 d0 m0 sv r pv key hb before la lb er text time os xf crc d c src lit fr fc.
Lemma selected : copying -> DriverAstrDefHeaderNoExtraAU.extra_present resv.
Proof.
 intros copy F FB R0 d0 m0 sv r before c key hb la lb er pv s R d m fr fc text time os xf crc
 ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ctx kit f0 grow held clock osR xfR cells pin mark shadow extra.
 pose proof ctx as (valid & top & fake & len & reserve).
 pose proof held as ((_ & rel & wf & _) & _).
 set (lit:=fst(T.result d)). set (dx:=snd(T.result d)). set (off:=T.offset d c). set (w:=T.width d c).
 set (cx:=set_pc c (off+w)). set (src:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_take.take_ptrA c (to_bytes(d_prog d))).
 assert (bytes:Forall (fun x=>0<=x<256) lit) by (apply ArmKitM1SA.takeD_bytes;exact (vw_prog _ wf)).
 apply B.implMDA_prefix13. eapply (DriverAstrDefHeaderExtraStartAU.take F FB d0 m0 sv r pv key hb before la lb er R s d c m valid top fake held).
 intros mx owned spill header stack.
 eapply (DriverAstrDefHeaderTakeAU.call F FB d0 m0 sv r pv key hb before [] la lb er R s d c mx);[exact valid|exact top|exact fake|exact owned|].
 intros rx b1 b2 b3 b4 b5 b6 b7 mz retained cap amount address payload width headers locals.
 fold lit dx off w cx src in retained,cap,amount,address,payload,width |- *. apply ExecF.evtF_done.
 assert (slots:Data.slots F r hb mz).
 { split;[first [exact I|apply (locals 88 _ ltac:(lia));apply (stack 88 _ ltac:(lia));exact pin]|].
   split;[first [exact I|apply (locals 72 _ ltac:(lia));apply (stack 72 _ ltac:(lia));exact mark]|].
   split;[apply locals;[unfold DriverAstrDefHeaderCrcAU.shadow_slot;lia|apply stack;[unfold DriverAstrDefHeaderCrcAU.shadow_slot;lia|exact shadow]]|
      apply (locals 80 _ ltac:(lia));apply (stack 80 _ ltac:(lia));exact extra]. }
 assert (restore:Store.saved F r mz) by (exact (proj1 slots)).
 assert (layout:rw_cells psegsAUS mz hb (Data.layout text time os xf crc None 0 0 0)).
 { apply headers;[change (80<=80);lia|apply header;[change (80<=80);lia|exact cells]]. }
 assert (prog:d_prog dx=d_prog d) by (unfold dx,T.result;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A28_proof.takeDA_sdpc28A;reflexivity).
 assert (slice:0<w -> exists j, src=mv_prog cx+j /\ 0<=j /\ j+w<=zlength(d_prog dx) /\ to_bytes lit=firstn (length lit) (skipn (Z.to_nat j) (to_bytes(d_prog dx)))).
 { intro nonempty. exists off. rewrite prog. split;[apply address;exact nonempty|].
   pose proof rel as (_ & psize & pc & _ & frame & _). pose proof (vw_cur _ wf) as ((lo & hi) & pc_end & end_prog).
   pose proof (H_u16.u16_bounds (mv_frame_end c) (to_bytes(d_prog d)) (mv_pc c) ltac:(lia)) as (_ & advanced).
   change (mv_pc c<=off<=mv_frame_end c) in advanced. assert (nonnegative:0<=off) by lia. split;[exact nonnegative|].
   replace (length lit) with (Z.to_nat w) by lia. split;[|exact payload].
   pose proof (f_equal (@length byte) payload) as sizes. unfold to_bytes in sizes.
   rewrite length_firstn,length_skipn,!length_map in sizes. unfold zlength;lia. }
 rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
 unfold implMDA. rewrite HeaderOptional.take_some. fold lit dx.
 rewrite (HeaderOptional.duplicate_alloc resv lit w amount cap bytes).
 lazymatch goal with |- _ ?ms => change (implMDA R (DslMonad.bindD (DslMonad.bindD (DslPrimD.dsl_zalloc (amallocD resv) DslZlib.Lz (Z.to_N w))
     (fun yes=>DslPrimD.ret (if yes then Some lit else None))) (HeaderOptional.name resv r text time os xf crc) dx) s (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv) ms) end.
 unfold DslMonad.bindD.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind with (Q1:= fun ex sx Rx ms=>implMDA Rx (HeaderOptional.name resv r text time os xf crc (fst ex) (snd ex)) sx (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv) ms).
 - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
   + eapply (DriverAstrDefHeaderDupStartAU.allocate resv F FB d0 m0 sv r pv key hb before la lb er R s dx cx mz src w valid top fake retained);
      [exact cap|exact width|exact (proj1 slots)|exact reserve].
   + intros [yes dy] sy Ry ms post. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. apply ExecF.evtF_done. cbn [fst snd].
     change (zlength lit=w) in amount. rewrite <-amount in cap,slice,width,post.
     eapply (Outcome.after resv F FB R0 d0 m0 sv r pv key hb before la lb er text time os xf crc R dx s mz cx src lit fr fc yes dy sy Ry ms);
       [exact ctx|exact f0|exact clock|exact osR|exact xfR|exact grow|exact retained|exact cap|exact bytes|exact layout|exact slots|exact restore|exact width| |exact post].
     eapply copy;eassumption.
 - intros ex sx Rx ms done. exact done.
Qed.
End Select.
