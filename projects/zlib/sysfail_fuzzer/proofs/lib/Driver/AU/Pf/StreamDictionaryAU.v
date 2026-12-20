(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Dictionary Require DictCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpInv SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_vnvA A_serKeptA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_leafStmt A_irwStmt A_pureA ZiPureStmtA ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA A_dbStmt A_dbA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamAccessAU StreamContextAU StreamViewAU StreamLocalsAU DescriptorLocalsAU SerializerStateAU SerializerGeometryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2 InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslBytes DslState DState DslZlib DslZlibS.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Module St:=SerializerStateAU.
Module Ge:=SerializerGeometryAU.
Module C:=StreamContextAU.
Module A:=StreamAccessAU.
Module Loc:=StreamLocalsAU.
Local Notation LIB:=LibRepFullA.librepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamObjectsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamOutputAU StreamLeafAU SerializerSetupAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdPendingA2 ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamPendingAU SerializerGzipReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdGetDictA2 ZdStmt2GDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_igdwStmt A_igdwStmtGD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeR6a GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_aefXF NoteKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdNoGuardU.
Section Dictionary.
Context {rc:runConstT}.
Variables (AI:AMalloc_iface.AMallocIface) (F:actxA)(K:spconstSAU)(SPE:Z)(R:footprint)
 (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)(st:PStateA)(c:VmCells.vmc)
 (LA LBL:list (AsanCtrl.aptr*Z*Z)) (errv:word)(f:Z) (m0 md:mem)(hdr:word)(sav:list cell)
 (FR:bvmap 5 word)(fc:bv 32)(ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word).
Let LB:=A_minvA.LBa F LA LBL. Let BL:=fb f::LB. Let SPF:=ac_sp F. Let sp:=SPF + -160.
Let S:=SPF+SAU_S_OFF. Let lo:=ac_lo F. Let W:=ARM_STACK_A-160.
Let whole:=A_vnvA.vnv_entW (ac_L F) lo SPF ++[(S,S+20)].
Let frame:=St.frame AI (ac_L F) (psa_m st) LB R SPF f S lo W md hdr sav.
Let lm:=LibRepA.bmapA (d_blocks d) LBL.
Hypothesis CTX:spctx_okSAU F K SPE. Hypothesis FP:fpA F R.
Hypothesis MO:A_minvA.MemInvAo LIB LibRepA.hpA AI F R d st m0 c LA LBL errv.
Hypothesis KP0:A_serKeptA.ser_keepA LB whole m0 md. Hypothesis WM0:wmono psegsAUS m0 md.
Hypothesis NS:Z.of_nat(cells_size sav)=104. Hypothesis AL:f mod 64=0.
Hypothesis GE:Ge.geom SPF f S lo W. Hypothesis PROT:Ge.protect (ac_L F) LB SPF f S lo.
Hypothesis RA:bv_unsigned ra mod 2=0. Hypothesis FC:frm0 fc.
Local Ltac geom := pose proof GE as G;unfold Ge.geom,ser_gz_kind_SAU.gz_geom_data in G;unfold SPF,sp,lo,W,ARM_STACK_A in *;lia.
Local Ltac ranges := repeat (apply Forall_cons;[unfold Ge.ranges;cbn [fst snd];geom|]); apply Forall_nil.
Variable (slot:N) (z:zstrm) (hn:Z).
Let pv:=nthN slot (pws c) 0.
Hypothesis HI:(slot<16)%N.
Hypothesis RP:rng R f 512. Hypothesis RQ:rng R (shadow_of f) 64.
Hypothesis STORE:SerializerSetupAU.storage md SPF f d.
Let ret:=StreamLeafAU.ret F FR ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Local Notation win:=AddrAUS.d_ser_win.
Let domain loc N:=[(win,win+32768);(f+loc,f+loc+4);(sp-N,sp)].
Lemma buffer_state acc m : frame acc m -> SerializerGzipReturnAU.dictionary_storage m /\ A_irwStmt.slice_okIA R m win 32768.
Proof.
 intro F0. pose proof(C.keep AI F K SPE R st LA LBL f m0 md hdr sav CTX KP0 _ _ F0) as KP.
 pose proof(A_serKeptA.ser_keep_munchA _ _ _ _ KP) as MU. pose proof (St.mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F0) as WM.
 pose proof (wmono_trans _ _ _ _ WM0 WM) as WMT.
 pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GS & _ & _ & _ & _ & (_ & _ & _ & BUF) & _).
 split.
 - destruct BUF as (junk & STORE0);exists junk;eapply rw_cells_transport;[exact STORE0|exact MU|exact WMT|].
   change (disjoint_from whole win 32768). apply SerializerGzipReturnAU.ret_img with (K:=K)(SPE:=SPE);first [exact CTX|lia].
 - pose proof FP as (_ & _ & RI & RS & _). apply StreamOutputAU.dictionary_slice;[| |exact RI|exact RS].
   + eapply StreamOutputAU.table_dictionary. eapply (proj1 (SerializerGzipReturnAU.glob_ret whole m0 m MU WMT _ GS)).
     Unshelve. intros a n B E;apply SerializerGzipReturnAU.ret_lowsh with (K:=K)(SPE:=SPE);assumption.
   + exact (wr_at_transport _ _ _ _ _ (proj2 (proj2 GS)) WMT).
Qed.
Definition result (loc N:Z) (acc:list Z) (m m':mem) (v:Z) (bs:list Z) :=
 -2^31<=v<2^31 /\ 0<=zlength bs<=32768 /\ Forall (fun b=>0<=b<256) bs /\
 rw_cells psegsAUS m' (f+loc) [C4 (if v=?Z_OK then wz(zlength bs) else wz 0)] /\
 bytes_at psegsAUS m' win (Stdio.to_bytes bs) /\ SerializerGzipReturnAU.dictionary_storage m' /\
 munch (domain loc N) m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'.
Lemma stored bs junk (m':mem) : 0<=zlength bs<=32768 ->
 rw_cells psegsAUS m' win [CB (length bs) (Stdio.to_bytes bs);CB (Z.to_nat(32768-zlength bs)) junk] ->
 bytes_at psegsAUS m' win (Stdio.to_bytes bs) /\ SerializerGzipReturnAU.dictionary_storage m'.
Proof.
 intros BS CEL. split.
 - pose proof (proj1 (NoteKitA.rw_cells_app _ _ _ [CB (length bs) (Stdio.to_bytes bs)] [CB (Z.to_nat(32768-zlength bs)) junk] CEL)) as BC.
   pose proof (rw_cells_bytes_at _ _ _ _ BC) as BY. cbn [cells_bytes cbytes] in BY;rewrite app_nil_r in BY;exact BY.
 - unfold zlength in *. rewrite Z2Nat.inj_sub, Nat2Z.id in CEL by lia.
   exists (Stdio.to_bytes bs++junk);exact (A_aefXF.aefx_cb_join m' win 32768 (length bs) (Stdio.to_bytes bs) junk CEL ltac:(apply Nat2Z.inj_le;change (Z.of_nat(length bs)<=32768);lia)).
Qed.
Lemma inflate ist acc m pp bb : nthN slot (d_h d) h_empty={|h_kind:=K_INF;h_p:=Some (ZO_inf z ist);h_n:=hn|} ->
 frame acc m -> Loc.live false f m pp bb 0 ->
 let '(v,bs):=InflateApi2.inflateGetDictionary_m ist in evtF psegsAUS R (ret v (fun m'=>result 176 4176 acc m m' v bs))
 (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz win) (wz(f+176)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_inflateGetDictionary) fc None m (seg_rom psegsAUS)).
Proof.
 intros NTH F0 CUR. pose proof (C.library AI F K SPE R d st c LA LBL errv f m0 md hdr sav CTX MO KP0 WM0 _ _ F0) as LIB0.
 destruct (StreamObjectsAU.inflate F m d (pws c) LA LBL slot z hn LIB0 HI ist NTH) as (ha & OBJ & REP & CAR).
 pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEAP & _).
 pose proof FP as (_ & _ & RI & RS & _). pose proof (proj1 CUR) as LEN.
 pose proof (StreamPendingAU.local_slice AI F R d st c LA LBL f md hdr sav ra AL GE slot HI RP RQ STORE acc m 22 0 F0 ltac:(lia) LEN) as LS.
 destruct LEN as [LD LH]. destruct (buffer_state _ _ F0) as [(junk & BUF) WS].
 destruct (A.inflate AI F R (psa_m st) m f pv (sp-4176) LA LBL (d_blocks d) HEAP OBJ ltac:(geom) ist (wz sp) 4176 RI RS
      ltac:(eapply C.stack_range;[exact F0|geom])) as [AP FPR].
 assert (PRE0 : A_irwStmt.zi_preA m (sp-4176) (wz sp) ra fc 4176).
 { eapply (C.pre AI F R d st c LA LBL errv f m0 md hdr sav MO acc m (sp-4176) 4176 ra fc);first [exact F0|exact FC|exact RA|geom]. }
 pose proof (DictCombined.dictionary2 AsanCalleeR6a.asan_memcpy_run6aR_ok R m lm ha FR fc ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (sp-4176) pv win (f+176) 32768 z ist junk (wz 0) REP PRE0 AP FPR CAR BUF ltac:(lia) ltac:(lia) LD ltac:(clear -AL;Z.div_mod_to_equations;lia) ltac:(right;lia) ltac:(left;geom) ltac:(left;geom) ltac:(left;geom)) as EX.
 specialize (EX ltac:(intros x H;apply (StreamOutputAU.separated AI F R (psa_m st) m f pv LA LBL (d_blocks d) _ HEAP OBJ);lia) ltac:(right;geom) WS LS).
 destruct (InflateApi2.inflateGetDictionary_m ist) as [v bs] eqn:EQ. eapply evtF_cut;[exact EX|].
 intros ms (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & FNEW & VB & MU & WM & MI & _ & _ & _ & _ & LN & SZ & FB & junk' & BY).
 assert (B0:0<=zlength bs<=32768) by (unfold zlength in *;lia).
 destruct (stored bs junk' _ B0 BY) as [BS BUF']. rewrite unsigned_lit in MU by geom.
 apply evtF_done;unfold ret,StreamLeafAU.ret;do 16 eexists;split;[reflexivity|];split;[exact FNEW|].
 unfold result;repeat (split;[assumption|]);assumption.
Qed.
Lemma deflate ds acc m pp bb : nthN slot (d_h d) h_empty={|h_kind:=K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} ->
 frame acc m -> Loc.live true f m pp bb 0 ->
 let '(v,bs):=DeflateApi2.deflateGetDictionary_m ds in evtF psegsAUS R (ret v (fun m'=>result 160 4128 acc m m' v bs))
 (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz win) (wz(f+160)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_deflateGetDictionary) fc None m (seg_rom psegsAUS)).
Proof.
 intros NTH F0 CUR. pose proof (C.library AI F K SPE R d st c LA LBL errv f m0 md hdr sav CTX MO KP0 WM0 _ _ F0) as LIB0.
 destruct (StreamObjectsAU.deflate F m d (pws c) LA LBL slot z hn LIB0 HI ds NTH) as (ha & OBJ & REP & TR & NUL).
 pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEAP & _).
 pose proof FP as (_ & _ & RI & RS & _). pose proof (proj1 CUR) as LEN.
 pose proof (StreamPendingAU.local_slice AI F R d st c LA LBL f md hdr sav ra AL GE slot HI RP RQ STORE acc m 20 0 F0 ltac:(lia) LEN) as LS.
 destruct LEN as [LD LH]. destruct (buffer_state _ _ F0) as [(junk & BUF) WS].
 destruct (A.deflate AI F R (psa_m st) m f pv (sp-4128) LA LBL (d_blocks d) HEAP OBJ ltac:(geom) ds (wz sp) 4128 RI RS
      ltac:(eapply C.stack_range;[exact F0|geom])) as [AP FPR].
 assert (PRE0 : ZdStmtA.zd_preA m (sp-4128) (wz sp) ra fc 4128).
 { eapply (C.pre AI F R d st c LA LBL errv f m0 md hdr sav MO acc m (sp-4128) 4128 ra fc);first [exact F0|exact FC|exact RA|geom]. }
 pose proof (ZdGetDictA2.deflateGetDictionary_stmtA2_ok R lm ha m FR fc ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (sp-4128) pv win (f+160) 32768 z ds junk (wz 0) REP PRE0 AP FPR BUF ltac:(lia) ltac:(lia) LD ltac:(clear -AL;Z.div_mod_to_equations;lia) ltac:(right;lia) ltac:(left;geom) ltac:(left;geom) ltac:(left;geom)) as EX.
 specialize (EX ltac:(intros x H;apply (StreamOutputAU.separated AI F R (psa_m st) m f pv LA LBL (d_blocks d) _ HEAP OBJ);lia) ltac:(right;geom) WS LS).
 pose proof REP as (actual & _ & _ & _ & _ & _ & RDI). destruct (ZdNoGuardU.rdi_window_facts _ _ RDI) as (_ & _ & _ & GD). specialize (EX GD).
 destruct (DeflateApi2.deflateGetDictionary_m ds) as [v bs] eqn:EQ. eapply evtF_cut;[exact EX|].
 intros ms (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & FNEW & VB & MU & WM & MI & _ & _ & _ & _ & LN & SZ & FB & junk' & BY).
 assert (B0:0<=zlength bs<=32768) by (unfold zlength in *;lia).
 destruct (stored bs junk' _ B0 BY) as [BS BUF']. rewrite unsigned_lit in MU by geom.
 apply evtF_done;unfold ret,StreamLeafAU.ret;do 16 eexists;split;[reflexivity|];split;[exact FNEW|].
 unfold result;repeat (split;[assumption|]);assumption.
Qed.
End Dictionary.
