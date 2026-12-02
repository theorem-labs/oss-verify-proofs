(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderFileDataAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderStringAU DriverAstrDefHeaderStringStoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderStringAU DriverAstrDefHeaderStringStoreAU
 DriverAstrDefHeaderFileDataAU DefHeaderStringBuffersA DefHeaderBufferFlagsA HeaderRangesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require CurrentStringSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module Data:= DriverAstrDefHeaderFileDataAU. Module Store:= DriverAstrDefHeaderStringStoreAU.
Module Str:= DriverAstrDefHeaderStringAU. Module Buff:=DefHeaderStringBuffersA. Module M:=DefHeaderModel.
Section Append.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Variables (text:bool)(time:Z)(os xf:N)(crc name:bool)(ex nm:option(list Z))(ep np:Z)(saved:word).
Let sp:=ac_s1 F. Let node:=(key,hb-16,96).
Let prev:=if name then None else nm. Let prior:=if name then 0 else np.
Let named (v:option(list Z)):=if name then v else nm. Let commented (v:option(list Z)):=if name then None else v.
Let n_ptr (ptr:Z):=if name then ptr else np. Let c_ptr (ptr:Z):=if name then 0 else ptr.
Let ready:=Data.ready F r key hb text time os xf crc.
Let own xs:=P.owned F FB d0 m0 sv r pv key hb before xs la lb er.
Variables (rest:option(list Z)->DslMonad.MD PStateA aptrA zt zobj Z)
 (post:(Z*DS)->PStateA->footprint->machine_state->Prop).
Variables (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Let ra:=wz(Store.entry name).
Definition start :=
 MS (mkR ra (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz sp)
  (wz(V_A F)) (wz 128) a2 a3 a4 a5 a6 a7 (wz FB) (wz(shadow_of FB)) (wz FB) (wz(hb+68)) (wz(hb+40)) (wz pv) (wz hb) (wz(V_A F)) (wz SHB) (if name then saved else wz(hb+56))
  t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_cstr) fc None m (seg_rom psegsAUS).
Lemma call :
 B.ctx13 resv F FB sv -> frm0 fc -> own pre R d s m c -> ready pre m ex prev None ep prior 0 ->
 (forall val dx sx Rx mx cx extra ptr q0 q1 q2 b1 b2 b3 b4 b5 b6 b7 q3 q4 q5 q6 fx fcx,
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx -> frm0 fcx -> own (extra++pre) Rx dx sx mx cx ->
   ready (extra++pre) mx ex (named val) (commented val) ep (n_ptr ptr) (c_ptr ptr) ->
   implMDA Rx (rest val dx) sx post (Store.point F FB pv hb ptr name saved ra q0 q1 q2 b2 b3 b4 b5 b6 b7 q3 q4 q5 q6 fx fcx (Store.after name) b1 mx)) ->
 implMDA R (DslMonad.bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.CurrentStringSiteA.cstrSA resv 128%N) rest d) s post start.
Proof.
 intros ctx f0 owned data resume. pose proof ctx as (ok & top & fake & len & reserve).
 unfold DslMonad.bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
 - unfold start. eapply (Str.call resv F FB d0 m0 sv r pv key hb before pre la lb er R s d c m 128%N);
    [exact ctx|split;apply N.leb_le;reflexivity|destruct name;vm_compute;reflexivity|exact f0|exact owned].
 - intros [val dx] sx Rx ms (extra & ptr & q0 & q1 & q2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & fx & fcx & mx & cx &
      -> & frm & grow & owned' & returned & keep_slots & keep_blocks).
   assert (ptrR:0<=ptr<2^64 /\ (forall bs,val=Some bs -> In 0 bs)).
   { destruct val as [bytes|];cbn [Str.returned] in returned.
     - destruct returned as (p & a & e & eq & bound & _ & _ & nul & _). split;[lia|]. intros bs [= <-];exact nul.
     - destruct returned as (_ & ->);split;[lia|discriminate]. }
   assert (fresh:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderRangesA.obufA extra val ptr mx)
     by (eapply (Str.buffer F 128%N);[apply N.ltb_lt;reflexivity|exact returned]).
   assert (kept:Buff.keeps (pre++[node]) m mx).
   { intros b a cs mem lo hi old;eapply keep_blocks;[|exact lo|exact hi|exact old].
     apply in_app_or in mem as [l|[<-|?]];[apply in_or_app;now left|apply in_or_app;right;now left|contradiction]. }
   pose proof (Data.transport F r key hb text time os xf crc pre m mx ex prev None ep prior 0 data keep_slots kept) as at_store.
   destruct at_store as (layout & buffers & nz & cz & slots).
   rewrite MState.ret_pc_even by (destruct name;vm_compute;intuition congruence).
   apply B.implMDA_prefix13.
   eapply (Store.write F FB d0 m0 sv r pv key hb before (extra++pre) la lb er Rx sx dx cx mx
     (Z.b2z text) time (Z.of_N xf) (Z.of_N os) ep (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderBufferFlagsA.size ex) prior 0 (Z.b2z crc) ptr name saved);
     [exact ok|exact top|exact fake|exact owned'|exact (proj1 ptrR)|exact layout|].
   intros mz y11 final cells locals blocks.
   assert (olds:Buff.keeps pre mx mz) by (intros b a cs mem lo hi old;eapply (blocks b);[apply in_or_app;now right|exact lo|exact hi|exact old]).
   assert (fresh':OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderRangesA.obufA extra val ptr mz) by (eapply (Buff.move (extra++pre));[exact blocks|intros b h;apply in_or_app;now left|exact fresh]).
   apply ExecF.evtF_done. eapply resume;[exact grow|exact frm|exact final|].
   split;[destruct name;exact cells|]. split.
   + destruct name;[exact (Buff.name node pre extra mx mz ex val ep ptr buffers olds fresh')
                    |exact (Buff.comment node pre extra mx mz ex nm val ep np ptr buffers olds fresh')].
   + split;[destruct name;[exact (proj2 ptrR)|exact nz]|]. split;[destruct name;[discriminate|exact (proj2 ptrR)]|].
     exact (Data.preserve_slots F r hb mx mz slots locals).
Qed.
End Append.
