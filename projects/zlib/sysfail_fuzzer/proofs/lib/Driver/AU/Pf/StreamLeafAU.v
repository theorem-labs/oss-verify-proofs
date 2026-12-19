(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBound Require ReadBoundCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require BitsCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpInv SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_vnvA A_serKeptA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_leafStmt A_irwStmt ZiPureStmtA ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA A_dbStmt.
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
Section Leaf.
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
Definition ret (v:Z) (P:mem->Prop) (ms:machine_state):=
 exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fc' m',
 ms=MS (mkR ra (wz sp) gp (wz RATP_A) t0' t1' t2' s0 s1 (wz v) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR (ret_pc ra) fc' None m' (seg_rom psegsAUS) /\ frm0 fc' /\ P m'.
Let initial addr m v1 :=
 MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) v1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz addr) fc None m (seg_rom psegsAUS).
Lemma leaf_state acc m m' : frame acc m -> munch [(sp-16,sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> frame acc m'.
Proof.
 intros F0 MU WM MI. pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CS & _).
 eapply St.raw;first [eassumption|eapply DescriptorLocalsAU.scells_preserved;[exact CS|exact MU|exact WM|cbn [disjoint_from];geom]|ranges].
Qed.
Lemma mark ist acc m : nthN slot (d_h d) h_empty={|h_kind:=K_INF;h_p:=Some (ZO_inf z ist);h_n:=hn|} ->
 frame acc m -> Loc.live false f m 0 0 0 ->
 evtF psegsAUS R (ret (InflateApi2.inflateMark_m ist) (fun m' => -2^63<=InflateApi2.inflateMark_m ist<2^63 /\ frame acc m' /\ Loc.live false f m' 0 0 0))
 (initial AddrAUS.f_inflateMark m a1).
Proof.
 intros NTH F0 CUR. pose proof (C.library AI F K SPE R d st c LA LBL errv f m0 md hdr sav CTX MO KP0 WM0 _ _ F0) as LIB0.
 destruct (StreamViewAU.from_inflate F m d (pws c) LA LBL slot z ist hn LIB0 HI NTH) as (mp & ha & OBJ & REP & _).
 pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEAP & _).
 pose proof FP as (_ & _ & RI & RS & _).
 destruct (A.inflate AI F R (psa_m st) m f pv (sp-16) LA LBL (d_blocks d) HEAP OBJ ltac:(geom) ist (wz sp) 16 RI RS
      ltac:(eapply C.stack_range;[exact F0|geom])) as [AP FPR].
 assert (PRE0 : A_irwStmt.zi_preA m (sp-16) (wz sp) ra fc 16).
 { eapply (C.pre AI F R d st c LA LBL errv f m0 md hdr sav MO acc m (sp-16) 16 ra fc);first [exact F0|exact EV|exact FC|exact RA|geom]. }
 unfold initial. eapply evtF_cut.
 { eapply (BitsCombined.mark R m lm ha FR fc) with (lo:=sp-16)(z:=z)(ist:=ist);[exact REP|exact PRE0|exact AP|exact FPR]. }
 intros ms [BOUND POST]. destruct POST as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & FNEW & MU & WM & MI & _).
 assert (US : bv_unsigned (wz sp)=sp) by (apply unsigned_lit;geom).
 rewrite US in MU. apply evtF_done;unfold ret;do 16 eexists;split;[reflexivity|];split;[exact FNEW|];split;[exact BOUND|];split.
 - eapply leaf_state;eassumption.
 - eapply Loc.through_munch;[exact CUR|exact MU|exact WM|]. intros k I;cbn [In] in I;destruct I as [<-|[]];split;cbn [app disjoint_from];repeat split;try exact I;geom.
Qed.
Lemma bound ds acc m p b n : nthN slot (d_h d) h_empty={|h_kind:=K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} ->
 frame acc m -> Loc.live true f m p b n ->
 let v:=A_dbStmt.dboundA (d_t d) ds 0 in
 evtF psegsAUS R (ret v (fun m' => 0<=v<2^64 /\ frame acc m' /\ Loc.live true f m' p b n)) (initial AddrAUS.f_deflateBound m (wz 0)).
Proof.
 intros NTH F0 CUR v. pose proof (C.library AI F K SPE R d st c LA LBL errv f m0 md hdr sav CTX MO KP0 WM0 _ _ F0) as LIB0.
 destruct (StreamObjectsAU.deflate F m d (pws c) LA LBL slot z hn LIB0 HI ds NTH) as (ha & OBJ & REP & TR & NUL).
 pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEAP & _).
 pose proof FP as (_ & _ & RI & RS & _).
 destruct (A.deflate AI F R (psa_m st) m f pv (sp-16) LA LBL (d_blocks d) HEAP OBJ ltac:(geom) ds (wz sp) 16 RI RS
      ltac:(eapply C.stack_range;[exact F0|geom])) as [AP FPR].
 assert (PRE0 : ZdStmtA.zd_preA m (sp-16) (wz sp) ra fc 16).
 { eapply (C.pre AI F R d st c LA LBL errv f m0 md hdr sav MO acc m (sp-16) 16 ra fc);first [exact F0|exact FC|exact RA|geom]. }
 assert (LA_IN:forall blk,In blk LA -> In (to_ablock blk) BL).
 { intros blk IN. apply A.list_in,in_or_app;right;apply in_or_app;left;exact IN. }
 unfold initial. eapply evtF_cut.
 { eapply (ReadBoundCombined.lower R lm ha LA (d_t d) m FR fc) with (lo:=sp-16)(z:=z)(ds:=ds);
   [exact REP|exact TR|exact NUL|exact PRE0|exact AP|exact FPR| | |lia].
   - intros blk IN. apply (A.slicing AI F R (psa_m st) m f LA LBL HEAP blk (LA_IN blk IN)).
   - intros blk IN. left. apply (A.below AI F R (psa_m st) m f (sp-16) LA LBL HEAP ltac:(geom) blk (LA_IN blk IN)). }
 intros ms (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & FNEW & BND & MU & WM & MI & _).
 rewrite unsigned_lit in MU by geom. apply evtF_done;unfold ret;do 16 eexists;split;[reflexivity|];split;[exact FNEW|];split;[exact BND|];split.
 - eapply leaf_state;eassumption.
 - eapply Loc.through_munch;[exact CUR|exact MU|exact WM|]. intros k I;cbn [In] in I;repeat destruct I as [<-|I];try contradiction;
     split;cbn [disjoint_from];repeat split;try exact I;geom.
Qed.
End Leaf.
