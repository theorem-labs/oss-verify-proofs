(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateResetTransportAU DriverAstrInputAU DriverAstrResetEntryAU DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetOpenA InflateResetPreA DriverAstrInflateResetTransportAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA InfLeafA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt A_irwA A_ir2wA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2 InflateSync InflateCarrier14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section Call.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:footprint) (d0 d:DS) (s:PStateA) (m:mem) (c:vmc)
 (idx:N)(z:zstrm)(st:inflate_state)(n pv:Z)(sv:list word)(lo mid:list BvBase.byte).
Variables (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G:=(arm_ctxA F FB). #[local] Abbreviation sp:=(ac_s1 F).
Definition model (wb:option Z):=ZHooksD.zliftD (T:=zt)(H:=zobj)(amallocD resv) afreeD ZHooksD.req_fa ZHooksD.G0
 (fun hk=>match wb with Some w=>InflateApi2.inflateReset2_m hk st z w | None => InflateSync.inflateResetH_m hk st z end) d.
Definition post (r:(inflate_state*zstrm*Z)*DS) (s':PStateA)(R':footprint)(ms':machine_state) :=
 let '(((st',z'),v),raw):=r in
 let next:=sd_h raw (set_nthN idx (d_h raw) {|h_kind:=DslZlib.K_INF;h_p:=Some(ZO_inf z' st');h_n:=n|}) in
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ exists (u0 u1 u2 r1 r2 r3 r4 r5 r6 r7 u3 u4 u5 u6:word)(fr':bvmap 5 word)(fc':bv 32)(m':mem),
 ms'=MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s0 s1 (wz v) r1 r2 r3 r4 r5 r6 r7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
 fr' (MState.ret_pc ra) fc' None m' (seg_rom psegsAUS) /\ frm0 fc' /\ -2^31<=v<2^31 /\
 fpA F R' /\ MemInvAc DriverAstrRepAU.rep HP AI G R' next s' m' c /\ dframeA F FB lo mid sv m' /\ rw_cells psegsAUS m' (sp+112) [C8(wz n)] /\
 dfkA FB m' /\ presFA AI G (winArmSAU F FB) m m' /\ ArmKitPA.mfSA 23 d0 next /\ dinv next.
Lemma run wb : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> MemInvAc DriverAstrRepAU.rep HP AI G R d s m c -> dinv d -> ArmKitPA.mfSA 21 d0 d -> arm_roomA d0 ->
 dframeA F FB lo mid sv m -> rw_cells psegsAUS m (sp+112) [C8(wz n)] -> dfkA FB m -> (idx<16)%N ->
 nthN idx (d_h d) h_empty={|h_kind:=DslZlib.K_INF;h_p:=Some(ZO_inf z st);h_n:=n|} -> nthN idx (pws c) 0=pv ->
 bv_unsigned ra mod 2=0 -> frm0 fc -> (match wb with Some w=>-2^31<=w<2^31|None=>True end) ->
 implMDA R (model wb) s post
 (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (match wb with Some w=>wz w |None=>a1 end) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
 FR (wz (match wb with Some _=>AddrAUS.f_inflateReset2|None=>AddrAUS.f_inflateReset end)) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top bk len fp reserved closed di mf room df cell fk small slot ptr even f0 wb_range.
 destruct (proj1 (MemInvAc_iff DriverAstrRepAU.rep HP AI G R d s m c) closed) as (la & lb & er & inv).
 pose proof inv as (_ & _ & _ & _ & _ & heap & [(ha & lib) buffer] & _).
 pose proof (actx_okA_site F ctx) as (_ & floor & depth & high & ceiling & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & traces).
 assert (trace0:atraces_okA (ac_L F)) by exact (proj2 traces).
 pose proof (@ATOP_lo rc). pose proof room as ((_ & enough & _) & _).
 pose proof (ArmKitPA.mf_alloc_nA _ _ _ mf) as used. unfold ARM_TICKS_MAX in enough.
 destruct (InflateResetOpenA.stream G R d s m c la lb ha idx z st n pv (ac_lo F) (wz sp) heap lib ltac:(lia) small slot ptr) as (stream & cars & owner & apart & footprint_ok).
 assert (pre:forall dep,0<dep<=32768 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_hook_preA AI resv (ac_L F) R d s (ac_lb G++la) lb (ac_fk G) m ra (wz sp) (wz RATP_A) fc (ac_lo F) dep).
 { intros dep db. eapply InflateResetPreA.prepare;[exact ctx|exact top|exact fp|exact reserved|exact (proj1 (proj1 (DriverAstrSerializationFrameAU.opened _ _ _ _ _ _ _ _ _ _ _ _) inv))|exact di|lia|exact even|exact f0|exact db]. }
 assert (usp:bv_unsigned (wz sp)=sp) by (apply unsigned_lit;unfold SAU_DS_FRAME,ARM_STACK_A in top,depth;lia).
 destruct wb as [w|];cbn beta iota in wb_range |- *; unfold model; cbv beta iota.
 all:eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;[apply InfLeafA.implMDA_leaves|].
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2wA.ir2w_A AI resv AInstanceIshzSAU.AI_SA_free_ishz (ac_L F) R d s (ac_lb G++la) lb (ac_fk G) ha m);
    first [apply pre;vm_compute;intuition congruence|exact stream|exact owner|exact apart|exact footprint_ok|exact wb_range|apply atraces_inA;[exact trace0|unfold ATRACES_A;repeat first [left;reflexivity|right]]].
 - intros [[[st' z'] v] raw] s' R' ms' [native leaf].
   destruct (InfLeafA.zliftD_leafA _ _ _ _ _ _ _ _ _ leaf) as (g & result). cbn [fst] in result.
   assert (q:InflateCarReq.CARq st') by (eapply ZtKeepQ.ireset2_m_carq;[exact result|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_carq _ cars)]).
   assert (wok:InflateCarReq.CARw st') by (eapply ZtKeepQ.ireset2_m_carw;[exact result|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_carw _ cars)]).
   cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.ir2w_postA] in native.
   destruct native as (grow & u0 & u1 & u2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & u3 & u4 & u5 & u6 & fr' & fc' & m' & machine & f0' & -> & disk & out & ef & mi & rt & stack & shstack & zp & range & layout & newstr & car0 & hdok & keep).
   assert (newcars:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.CARS st') by exact (conj (car0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_car _ cars)) (conj q wok)).
   assert (head:is_head st'=0 \/ is_head st'=is_head st) by (destruct (Z.eq_dec v Z_OK) as [eq|ne];[left;now apply hdok|right;now rewrite keep]).
   unfold post;split;[exact grow|]. exists u0,u1,u2,r1,r2,r3,r4,r5,r6,r7,u3,u4,u5,u6,fr',fc',m'. split;[exact machine|]. split;[exact f0'|]. split;[exact range|].
   rewrite usp in stack,zp;rewrite <-app_assoc in disk,zp.
   eapply (DriverAstrInflateResetTransportAU.transport F FB R R' d0 d s s' m m' c la lb er ha idx z z' st st' n pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.ir2_frA st st') sv lo mid);first [exact ctx|exact top|exact bk|exact len|exact fp|exact inv|exact lib|exact di|exact mf|exact df|exact cell|exact fk|exact small|exact slot|exact ptr|exact layout|exact newstr|exact newcars|exact head|exact grow|exact disk|exact out|exact ef|exact mi|exact rt|exact stack|exact zp].
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwA.irw_A AI resv AInstanceIshzSAU.AI_SA_free_ishz (ac_L F) R d s (ac_lb G++la) lb (ac_fk G) ha m);
    first [apply pre;vm_compute;intuition congruence|exact stream|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_carq _ cars)|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_carw _ cars)|exact owner|exact apart|exact footprint_ok|apply atraces_inA;[exact trace0|unfold ATRACES_A;repeat first [left;reflexivity|right]]].
 - intros [[[st' z'] v] raw] s' R' ms' [native leaf].
   destruct (InfLeafA.zliftD_leafA _ _ _ _ _ _ _ _ _ leaf) as (g & result). cbn [fst] in result.
   assert (wok:InflateCarReq.CARw st') by (eapply InflateCarrier14.carw_resetH;[exact result|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_carw _ cars)]).
   cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.irw_postA] in native.
   destruct native as (grow & u0 & u1 & u2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & u3 & u4 & u5 & u6 & fr' & fc' & m' & machine & f0' & -> & disk & out & ef & mi & rt & stack & shstack & zp & range & layout & newstr & car0 & hdok & keep & q).
   assert (newcars:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.CARS st') by exact (conj (car0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_car _ cars)) (conj q wok)).
   assert (head:is_head st'=0 \/ is_head st'=is_head st) by (destruct (Z.eq_dec v Z_OK) as [eq|ne];[left;now apply hdok|right;now rewrite keep]).
   unfold post;split;[exact grow|]. exists u0,u1,u2,r1,r2,r3,r4,r5,r6,r7,u3,u4,u5,u6,fr',fc',m'. split;[exact machine|]. split;[exact f0'|]. split;[exact range|].
   rewrite usp in stack,zp;rewrite <-app_assoc in disk,zp.
   eapply (DriverAstrInflateResetTransportAU.transport F FB R R' d0 d s s' m m' c la lb er ha idx z z' st st' n pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.ir2_frA st st') sv lo mid);first [exact ctx|exact top|exact bk|exact len|exact fp|exact inv|exact lib|exact di|exact mf|exact df|exact cell|exact fk|exact small|exact slot|exact ptr|exact layout|exact newstr|exact newcars|exact head|exact grow|exact disk|exact out|exact ef|exact mi|exact rt|exact stack|exact zp].
Qed.
End Call.
