(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderInvokeA DefHeaderStateA DefHeaderResultA DefHeaderInstallA
  DefHeaderLayoutA DefHeaderPayloadA HeaderRangesA HeaderHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibLawsSlotSetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA ZdStmt2A ZdDeflRepA ZdSetHeaderA3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiPostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Call.
Context {rc:runConstT}.
Variables (F:actxA)(R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(LA LB:list(aptrA*Z*Z))(err:word)
 (HA:Z->option Z)(i:N)(hn:Z)(z:zstrm)(ds:deflate_state)(pv hb hid:Z).
Let L:=LibRepA.bmapA (d_blocks d) LB.
Variables (ra:word)(sp:Z)(gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
 (fr:bvmap 5 word)(fc:bv 32).
Definition outcome (post:deflate_state->mem->Prop) : Prop :=
 evtFA psegsAUS R
  (fun ms => let '(ds',r):=DeflateApi2.deflateSetHeader_m ds hid in
    ZdStmtA.zd_retA fr ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (ac_lo F+4096)
      (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA ds)) ZdStmt2A.SETHEADER_STACK_A m r
      (post ds') ms)
  (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz pv) (wz hb) a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_deflateSetHeader) fc None m (seg_rom psegsAUS)).

Let filed ds' mx := DefHeaderStateA.returned F R d s m mx c HA i hn sp z ds'.

Lemma call_with (post:deflate_state->mem->Prop)
    (frame:forall ds' mx, filed ds' mx -> DefHeaderStateA.statics_kept m mx -> post ds' mx)
    (text crc:bool) time os xf ex nm cm :
 let gh:=DefHeaderResultA.Model.hdr_rec8 text time os xf crc ex nm cm in
 actx_siteA F -> fpA F R ->
 MemInvAo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH HA) HP AI F R d s m c LA LB err ->
 (i<16)%N -> nthN i (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some(ZO_def z ds);h_n:=hn|} ->
 nthN i (pws c) 0=pv -> 0<hid -> HA hid=Some hb -> 0<hb<2^64 ->
 dinv d -> (Z.land hn DslZlib.DEF_USED=0 \/ DslZlib.WB_OF hn<=15) ->
 In hid (map fst (DslZlibS.zt_heads (d_t d))) -> DslZlib.hd_lookup (DslZlibS.zt_heads (d_t d)) hid=gh ->
 ~In hid (map fst (DslZlibS.zt_ibufs (d_t d))) -> (forall l,nm=Some l -> In 0 l) -> (forall l,cm=Some l -> In 0 l) ->
 sp<=ac_sp F-32 -> sp mod 16=0 -> ac_sp F-ARM_STACK_A+16384<=sp -> bv_unsigned ra mod 2=0 -> frm0 fc ->
 outcome post.
Proof.
 intros gh site fp opened idx slot ptr idpos pin hbpos di reset member lookup unused name comment room aligned deep ret f0.
 eapply ExecF.evtF_mono.
 - exact (DefHeaderInvokeA.enter F R d s m c LA LB err HA i hn z ds pv hb hid ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc site fp opened idx slot ptr idpos pin hbpos room aligned deep ret f0).
 - intros ms done. destruct (DeflateApi2.deflateSetHeader_m ds hid) as [ds' r] eqn:effect.
   destruct done as (b0 & b1 & b2 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & y3 & y4 & y5 & y6 & fc' & mx & back & f' & range & writes & writable & valid & rt & stk & shadow & stream).
   exists b0,b1,b2,u1,u2,u3,u4,u5,u6,u7,y3,y4,y5,y6,fc',mx. split;[exact back|]. split;[exact f'|]. split;[exact range|].
   split;[exact writes|]. split;[exact writable|]. split;[exact valid|]. split;[exact rt|]. split;[exact stk|]. split;[exact shadow|].
   pose proof opened as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & sixteen & _ & _ & zinv & _) & _).
   pose proof (LibLawsSlotSetA.ztinv_slotA d (N.to_nat i) zinv ltac:(lia)) as old.
   rewrite <-KitFacts.nthN_nth,slot in old.
   pose proof (DefHeaderResultA.slot _ z ds ds' hn hid r text time os xf crc ex nm cm old effect reset member lookup unused name comment) as entry.
   pose proof site as (_ & low & stack_low & high & upper & _);pose proof (@ATOP_lo rc);pose proof (@ATOP_hi rc).
   rewrite MState.unsigned_lit in writes by (unfold ARM_STACK_A,ATOP_MIN in *;lia).
   assert (finish: filed ds' mx /\ DefHeaderStateA.statics_kept m mx -> post ds' mx).
   { intros [restored kept]. exact (frame ds' mx restored kept). }
   apply finish.
   eapply (DefHeaderStateA.refile_with_statics F R d s m mx c LA LB err HA i hn pv sp z ds ds' site); first [exact opened|exact di|exact idx|exact slot|exact ptr|exact writes|exact writable|exact valid|exact rt|exact stream|exact entry|exact (proj1 (DefHeaderResultA.result _ _ _ _ effect))|unfold ARM_STACK_A in *;lia].
Qed.

Definition call := call_with filed (fun _ _ restored _=>restored).
End Call.



Section Registered.
Context {rc:runConstT}.
Local Notation index := DefHeaderModel.index.
Local Notation number := DefHeaderModel.number.
Local Notation stream := DefHeaderModel.stream.
Local Notation state := DefHeaderModel.state.
Lemma registered F FB d0 m0 sv ready pv key hb before pre la lb er R (d:DS) s m c
    text time os xf crc ex nm cm ep np cp
    (ra:word) (sp:Z) (gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) :
  let node:=(key,hb-16,96) in let id:=zt_next_hid (d_t d) in
  let gh:=DefHeaderResultA.Model.hdr_rec8 text time os xf crc ex nm cm in
  let filed:=sd_t d (snd (zt_new_head (d_t d) gh)) in
  actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  DefHeaderPayloadA.owned F FB d0 m0 sv ready pv key hb before pre la lb er R d s m c ->
  HeaderRangesA.a8A_bufsA (pre++[node]) node m ex nm cm ep np cp ->
  rw_cells psegsAUS m hb (DefHeaderLayoutA.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os)
    ep (match ex with Some bytes=>zlength bytes|None=>0 end) np cp (Z.b2z crc)) ->
  0<=time<2^32 -> (os<256)%N -> (xf<256)%N ->
  (forall l,nm=Some l -> In 0 l) -> (forall l,cm=Some l -> In 0 l) ->
  sp<=ac_sp F-32 -> sp mod 16=0 -> ac_sp F-ARM_STACK_A+16384<=sp -> bv_unsigned ra mod 2=0 -> frm0 fc ->
  forall (post:(Z->option Z)->deflate_state->mem->Prop),
    (forall HA ds' mx, DefHeaderStateA.returned (arm_ctxA F FB) R filed s m mx c HA (index ready) (number ready)
      sp (stream ready) ds' -> DefHeaderStateA.statics_kept m mx -> post HA ds' mx) ->
    exists HA, HA id=Some hb /\ outcome (arm_ctxA F FB) R filed m lb (state ready) pv hb id
      ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc (post HA).
Proof.
  intros node id gh filed ctx fake held buffers cells clock os_range xf_range name comment room aligned deep ret f0 post frame.
  destruct (DefHeaderInstallA.prepare F FB d0 m0 sv ready pv key hb before pre la lb er R d s m c
    text time os xf crc ex nm cm ep np cp ctx fake held buffers cells clock os_range xf_range)
    as (HA & pin & positive & opened & inv & member & lookup & unused).
  destruct held as (old & _ & _ & _ & _ & _ & _ & src & fp & _).
  destruct src as (_ & _ & slot & _ & entry & ptr).
  pose proof old as (_ & _ & _ & _ & _ & heap & _).
  pose proof (HeaderHeapA.geometry (arm_ctxA F FB) R s m key hb pre la lb heap) as (lower & upper & _).
  pose proof (@ATOP_hi rc) as limit.
  exists HA. split;[exact pin|].
  apply (call_with (arm_ctxA F FB) R filed s m c (pre++node::la) lb er HA (index ready) (number ready)
    (stream ready) (state ready) pv hb id ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc (post HA) (frame HA) text crc time os xf ex nm cm).
  all: try assumption.
  - exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)).
  - unfold ATOP_MAX in limit;lia.
  - apply DefHeaderModel.number_ready.
Qed.
End Registered.
