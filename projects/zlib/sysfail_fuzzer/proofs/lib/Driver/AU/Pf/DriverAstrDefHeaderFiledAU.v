(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderPayloadA DriverAstrDefHeaderAbsentAU DriverAstrDefHeaderArmAU DriverAstrDefHeaderByteDriverAU DriverAstrDefHeaderCrcAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderReportFrameAU DriverAstrDefHeaderReportJoinAU DriverAstrDefHeaderReturnAU DriverAstrDefHeaderScalarAU DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateNewExitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderAbsentAU DriverAstrDefHeaderArmAU DriverAstrDefHeaderByteDriverAU DriverAstrDefHeaderCrcAU
 DefHeaderExecuteA DefHeaderStateA DefHeaderLayoutA DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderScalarAU DriverAstrDefHeaderReportFrameAU DriverAstrDefHeaderReportJoinAU DefHeaderReportMemoryA
 HeaderRangesA HeaderHeapA DefHeaderBufferFlagsA DriverAstrInflateNewExitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_hinsPfA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA ZdStmt2A ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel HeaderOptional.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A08_T.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module M:=DefHeaderModel. Module P:= DriverAstrDefHeaderPayloadAU.
Section Selected.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word)
 (r:M.ready)(before:DS)(c:vmc)(key:aptrA)(hb:Z)(pre la lb:list(aptrA*Z*Z))(er:word)(pv:Z)
 (s:PStateA)(R:footprint)(d:DS)(m:mem)(fr:bvmap 5 word)(fc:bv 32)(text:bool)(time:Z)(os xf:N)(crc:bool).
Variables (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word).
Let sp:=ac_s1 F. Let G:=arm_ctxA F FB. Let hw:=wz(M.original r).
Variables (ex nm cm:option(list Z))(ep np cp:Z).
Let xl:=match ex with Some bs=>zlength bs|None=>0 end.
Let has (field:option(list Z)):=match field with Some _=>1|None=>0 end.
Let id:=zt_next_hid(d_t d). Let gh:=M.Tail.hdr_rec8 text time os xf crc ex nm cm.
Let registered:=sd_t d (snd(zt_new_head (d_t d) gh)).
Let final ds':=sd_h registered (set_nthN (M.index r) (d_h registered)
 {|h_kind:=DslZlib.K_DEF;h_p:=Some(ZO_def (M.stream r) ds');h_n:=M.number r|}).
Let layout:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderLayoutA.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) ep xl np cp (Z.b2z crc).
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Let start:=(DriverAstrDefHeaderAbsentAU.public F FB pv hb t1 t2 t3 t4 t5 t6 fr fc t0 a2 a3 a4 a5 a6 a7 m).
Definition kept HA ds' mx :=
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderStateA.returned G R registered s m mx c HA (M.index r) (M.number r) sp (M.stream r) ds' /\
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderStateA.statics_kept m mx /\ MemInvAc LR HP AI G R (final ds') s mx c.
Lemma run :
 B.ctx13 resv F FB sv -> frm0 fc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 O R d s m c -> 0<=time<2^32 -> 0<=Z.of_N os<256 -> 0<=Z.of_N xf<256 -> rw_cells psegsAUS m hb layout ->
 DriverAstrDefHeaderScalarAU.saved F m -> DriverAstrDefHeaderByteDriverAU.saved_mark F r m ->
 rw_cells psegsAUS m (sp+DriverAstrDefHeaderCrcAU.shadow_slot) [C8(wz(shadow_of(hb+68)))] -> rw_cells psegsAUS m (sp+80) [C8(wz(hb+32))] ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderRangesA.a8A_bufsA (pre++[(key,hb-16,96)]) (key,hb-16,96) m ex nm cm ep np cp ->
 (forall bs,nm=Some bs -> In 0 bs) -> (forall bs,cm=Some bs -> In 0 bs) ->
 implMDA R (HeaderOptional.finish r text time os xf crc ex nm cm d) s (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv) start.
Proof.
 intros ctx f0 grow owned clock osR xfR cells pin mark shadow extra buffers name_nul comment_nul.
 pose proof ctx as (ok & top & fake & len & reserve).
 pose proof owned as (opened & _ & _ & _ & _ & _ & _ & _ & fp & frame & fake_frame & history & room).
 pose proof opened as (_ & _ & _ & _ & _ & heap & _).
 unfold implMDA at 1. pose proof (HeaderOptional.finish_filed r text time os xf crc ex nm cm d s) as finish.
 cbv zeta in finish. fold gh id registered in finish.
 destruct (DeflateApi2.deflateSetHeader_m (M.state r) id) as [ds' code] eqn:effect.
 rewrite finish. fold (final ds'). rewrite (SU_A08_T.wb_of8T (M.original r)).
 change (implMDA R ((DslMonad.bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote psa_so set_so_psa
  (SU_A08_T.dheader_line8T (M.original r mod 256-64) xl (has nm) (has cm) (Z.b2z crc) (M.rewound r) code)) (fun _=>DslMonad.retD (ZArmsD.rc_okZ code))) (final ds')) s (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv) start).
 assert (plain:DefHeaderPayloadA.owned F FB d0 m0 sv r pv key hb before pre la lb er R d s m c).
 { destruct owned as (opened0 & original & rest). apply DriverAstrSerializationFrameAU.opened in opened0 as [ordinary _].
   exact (conj ordinary (conj (proj1 original) rest)). }
 pose proof ok as (aligned & floor & depth & ceiling & high & _).
 assert (stack_room:sp<=ac_sp F-32 /\ sp mod 16=0 /\ ac_sp F-ARM_STACK_A+16384<=sp).
 { unfold SAU_DS_FRAME,ARM_STACK_A in *. split;[lia|]. split;[Z.div_mod_to_equations;lia|lia]. }
 destruct stack_room as (up & align & deep).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderExecuteA.registered F FB d0 m0 sv r pv key hb before pre la lb er R d s m c
   text time os xf crc ex nm cm ep np cp (wz DriverAstrDefHeaderAbsentAU.returned) sp (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz sp) a2 a3 a4 a5 a6 a7
   (wz FB) (wz(shadow_of FB)) (wz FB) (wz(hb+68)) (wz(hb+40)) (wz pv) (wz hb) (wz(V_A F)) (wz SHB) (wz(hb+56))
   t3 t4 t5 t6 fr fc ok fake plain buffers cells clock ltac:(lia) ltac:(lia) name_nul comment_nul
   up align deep ltac:(vm_compute;reflexivity) f0 kept) as (HA & map & native).
 { intros HA ds'0 mx fixed static. split;[exact fixed|]. split;[exact static|].
   exact (proj1 (DriverAstrDefHeaderReturnAU.restore F FB R registered s m c (M.index r) (M.number r) sp (M.stream r)
      (proj2 (proj1 (proj2 owned))) HA ds'0 mx fixed static)). }
 apply B.implMDA_prefix13. eapply ExecF.evtF_cut;[exact native|].
 intros ms call. cbv beta iota zeta in call. fold registered id in call. rewrite effect in call.
   destruct call as (y0 & y1 & y2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & z3 & z4 & z5 & z6 & fc' & mx &
       -> & f' & bound & writes & mono & good & rt & stk & sh & fixed & static & current).
   destruct fixed as (mapped & inv_final & keep & above).
   assert (state:B.st13c LR HP AI F FB R d s m c sv hw).
   { split;[exact fp|]. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;do 3 eexists;exact opened|exact (conj frame fake_frame)]. }
   destruct (DriverAstrDefHeaderReportFrameAU.public F FB R d s m mx c sv hw ok top fake len state R (final ds') s c fp current keep above)
     as (ret_state & ret_keep).
   pose proof (@ATOP_lo rc) as amin.
   assert (sp_bounds:0<=sp<2^64 /\ sp+120<=2^47) by (unfold sp,ATOP_MIN,ARM_STACK_A,SAU_DS_FRAME in *;lia).
   rewrite MState.unsigned_lit in writes by exact (proj1 sp_bounds).
   pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
   assert (boundary:ac_lo G+4096<=sp<=ac_sp G) by (unfold G,sp;change (ac_lo F+4096<=ac_s1 F<=ac_sp F);unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderHeapA.focus G R s m key hb pre la lb heap) as focused.
   assert (front:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G ((key,hb-16,96)::(pre++la)) lb) m).
   { unfold LBa in focused |- *. cbn [app] in focused |- *. rewrite <-app_assoc;exact focused. }
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderReportMemoryA.after_heap G R s m mx key hb (pre++la) lb registered
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA (M.state r)) sp site boundary front writes mono) as heap'.
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderReportMemoryA.header G R s m mx key hb (pre++la) lb registered
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA (M.state r)) sp site boundary front writes mono layout ltac:(change (80<=80);lia) cells) as layout'.
   assert (slots:forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]).
   { intros off w off_range old. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact old|].
     pose proof (proj2 sp_bounds). intros x inside. apply (proj1 (above x ltac:(cbn [cells_size csize] in inside;lia))). }
   pose proof room as (base & gz & mf & di).
   assert (tick:ArmKitPA.mfSA 0 d (final ds')).
   { destruct (ArmKitPA.mf_reflA 0 d ltac:(lia) (proj1 (proj2(vw_cur _ (di_wf _ di)))));constructor;assumption. }
   assert (room':B.room13 d0 21 (final ds')).
   { split;[exact base|]. split;[exact gz|]. split;[|exact inv_final]. replace 21 with (21+0) by lia.
     eapply ArmKitPA.mf_transA;[exact mf|exact tick|lia|lia]. }
   rewrite MState.ret_pc_even by (vm_compute;intuition congruence). apply ExecF.evtF_done.
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderBufferFlagsA.fields G R s m key hb pre la lb ex nm cm ep np cp heap buffers)
     as (lenR & npR & cpR & name_flag & comment_flag).
   change (0<=xl<=256) in lenR. change (Z.b2z (0<?np)=has nm) in name_flag. change (Z.b2z (0<?cp)=has cm) in comment_flag. rewrite <-name_flag,<-comment_flag.
   eapply (DriverAstrDefHeaderReportJoinAU.fields resv F FB R0 R d0 (final ds') s m0 mx c sv r pv key hb (pre++la) lb text time os xf crc code) with (ex:=ep) (xl:=xl) (np:=np) (cp:=cp);
     [exact lenR|exact npR|exact cpR|exact ctx|exact ret_state|exact grow|eapply B.presFA_trans13;[exact history|exact ret_keep]|exact room'|exact f'|exact bound|exact heap'|exact layout'
     |exact (slots 80 _ ltac:(lia) extra)|apply slots;[unfold DriverAstrDefHeaderCrcAU.shadow_slot;lia|exact shadow]| |].
   + first [exact I|exact (slots 88 _ ltac:(lia) pin)].
   + first [exact I|exact (slots 72 _ ltac:(lia) mark)].
Qed.
End Selected.
