(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Pending Require ReadPendingCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpInv SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_vnvA A_serKeptA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_leafStmt A_irwStmt A_pureA ZiPureStmtA ZiRepA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamOutputAU StreamLeafAU SerializerSetupAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
Section Pending.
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
Lemma local_slice acc m k v : frame acc m -> 0<=k<64 -> Loc.asan_cell f m k v -> A_irwStmt.slice_okIA R m (f+8*k) 4.
Proof.
 intros F0 B CEL. destruct F0 as [P0 _ WM0' _ _ _]. destruct P0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BK & _).
 eapply StreamOutputAU.local_slice;[geom|exact AL|exact (BK _ (or_introl eq_refl))|exact RP|exact RQ| |exact B|exact CEL].
 destruct STORE as (_ & PAT & _). eapply wr_at_transport;[|exact WM0']. eapply (rw_cells_wr_at _ _ _ _ 64 PAT);reflexivity.
Qed.
Lemma pending ds acc m : nthN slot (d_h d) h_empty={|h_kind:=K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} ->
 frame acc m -> Loc.live true f m 0 0 0 ->
 let '(v,p,b):=DeflateApi2.deflatePending14_m ds in
 evtF psegsAUS R (ret v (fun m' => -2^31<=v<2^31 /\ 0<=p<2^32 /\ -2^31<=b<2^31 /\ frame acc m' /\ Loc.live true f m' p b 0))
 (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz(f+128)) (wz(f+144)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_deflatePending) fc None m (seg_rom psegsAUS)).
Proof.
 intros NTH F0 CUR. pose proof (C.library AI F K SPE R d st c LA LBL errv f m0 md hdr sav CTX MO KP0 WM0 _ _ F0) as LIB0.
 destruct (StreamObjectsAU.deflate F m d (pws c) LA LBL slot z hn LIB0 HI ds NTH) as (ha & OBJ & REP & TR & NUL).
 pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEAP & _ & _ & _ & _ & _ & _ & CS & _).
 pose proof FP as (_ & _ & RI & RS & _). pose proof CUR as (LEN & P & B).
 pose proof (local_slice _ _ 16 _ F0 ltac:(lia) P) as PS. pose proof (local_slice _ _ 18 _ F0 ltac:(lia) B) as BS.
 destruct P as [PD PH],B as [BD BH].
 destruct (A.deflate AI F R (psa_m st) m f pv (sp-16) LA LBL (d_blocks d) HEAP OBJ ltac:(geom) ds (wz sp) 16 RI RS
      ltac:(eapply C.stack_range;[exact F0|geom])) as [AP FPR].
 assert (PRE0 : ZdStmtA.zd_preA m (sp-16) (wz sp) ra fc 16).
 { eapply (C.pre AI F R d st c LA LBL errv f m0 md hdr sav MO acc m (sp-16) 16 ra fc);first [exact F0|exact FC|exact RA|geom]. }
 pose proof (ReadPendingCombined.lower R lm ha m FR fc ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (sp-16) pv (f+128) (f+144) z ds (wz 0) (wz 0) REP PRE0 AP FPR PD BD ltac:(clear -AL;Z.div_mod_to_equations;lia) ltac:(clear -AL;Z.div_mod_to_equations;lia) ltac:(geom) ltac:(geom) ltac:(left;geom) ltac:(left;geom) ltac:(left;lia)) as EX.
 specialize (EX ltac:(intros x H;apply (StreamOutputAU.separated AI F R (psa_m st) m f pv LA LBL (d_blocks d) _ HEAP OBJ);right;lia) PS BS).
 destruct (DeflateApi2.deflatePending14_m ds) as [[v p] b] eqn:EQ.
 eapply evtF_cut;[exact EX|].
 intros ms (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & FNEW & VB & MU & WM & MI & _ & _ & _ & _ & PB & BB & PNEW & BNEW).
 assert (OUT: (if v=?Z_STREAM_ERROR then wz 0 else wz p)=wz p /\ (if v=?Z_STREAM_ERROR then wz 0 else wz b)=wz b).
 { unfold DeflateApi2.deflatePending14_m in EQ. destruct (Deflate.deflateStateCheck ds);[|destruct (negb _)];injection EQ as <- <- <-;split;reflexivity. }
 destruct OUT as [VP VL]. rewrite VP in PNEW;rewrite VL in BNEW. rewrite unsigned_lit in MU by geom.
 apply evtF_done;unfold ret,StreamLeafAU.ret;do 16 eexists;split;[reflexivity|];split;[exact FNEW|];split;[exact VB|];split;[exact PB|];split;[exact BB|];split.
 - eapply St.raw with (s:=acc)(D:=[(f+128,f+128+4);(f+144,f+144+4);(sp-16,sp)])(m:=m);try eassumption.
   + eapply DescriptorLocalsAU.scells_preserved;[exact CS|exact MU|exact WM|cbn [app disjoint_from];repeat split;try exact I;geom].
   + unfold Ge.ranges;repeat (apply Forall_cons;[cbn [fst snd];geom|]);apply Forall_nil.
 - destruct LEN as [LD LH]. split;[split|split;split];first [exact PNEW|exact BNEW|eapply rw_cells_transport;[eassumption|exact MU|exact WM|cbn [app disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];repeat split;try exact I;geom]].
Qed.
End Pending.
