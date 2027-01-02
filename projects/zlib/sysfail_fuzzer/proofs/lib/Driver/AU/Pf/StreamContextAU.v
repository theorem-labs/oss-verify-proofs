(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpInv SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_vnvA A_serKeptA LibRepA ShadowKitA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerSetupAU SerializerStateAU SerializerGeometryAU SerializerGzipReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState VmCells VmRepA KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslBytes DslState DState DslZlib DslZlibS.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Module St:=SerializerStateAU.
Module Ge:=SerializerGeometryAU.
Local Notation LIB:=LibRepFullA.librepFullA.
Local Notation HP:=LibRepA.hpA.
Section Context.
Context {rc:runConstT}.
Variables (AI:AMalloc_iface.AMallocIface) (F:actxA)(K:spconstSAU)(SPE:Z)(R:footprint)
 (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)(st:PStateA)(c:VmCells.vmc)
 (LA LBL:list (AsanCtrl.aptr*Z*Z)) (errv:word)(f:Z) (m0 md:mem)(hdr:word)(sav:list cell).
Let LB:=A_minvA.LBa F LA LBL. Let BL:=fb f::LB. Let SPF:=ac_sp F. Let sp:=SPF + -160.
Let S:=SPF+SAU_S_OFF. Let lo:=ac_lo F. Let W:=ARM_STACK_A-160.
Let whole:=A_vnvA.vnv_entW (ac_L F) lo SPF ++[(S,S+20)].
Let frame:=St.frame AI (ac_L F) (psa_m st) LB R SPF f S lo W md hdr sav.
Hypothesis CTX:spctx_okSAU F K SPE.
Hypothesis MO:A_minvA.MemInvAo LIB HP AI F R d st m0 c LA LBL errv.
Hypothesis KP0:A_serKeptA.ser_keepA LB whole m0 md.
Hypothesis WM0:wmono psegsAUS m0 md.
Lemma sub x : outside whole x -> outside (Ge.writes (ac_L F) SPF S lo) x.
Proof.
 pose proof (proj1 CTX) as (_ & _ & ROOM & _).
 unfold whole,Ge.writes,Ge.child,A_vnvA.vnv_entW;cbn [app outside].
 intros (os & oh & rest). unfold SPF,lo in *.
 split;[unfold ARM_STACK_A in ROOM;lia|]. split;[lia|]. split;[|exact rest].
 rewrite !ShzArithA.shadow_of_div in *;Z.div_mod_to_equations;lia.
Qed.
Lemma keep s m : frame s m -> A_serKeptA.ser_keepA LB whole m0 m.
Proof.
 intros [PRE KP WM HD TL SAV]. eapply A_serKeptA.ser_keep_callA;[exact KP0|eapply A_serKeptA.ser_keep_munchA;exact KP|exact(A_serKeptA.ser_keep_fkA _ _ _ _ KP)|apply sub|auto].
Qed.
Lemma library s m : frame s m -> LIB m d (ArmStmtSAU.pws c) LA LBL.
Proof.
 intros FR. pose proof (keep _ _ FR) as KP.
 destruct FR as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEAP & _) _ WM _ _ _].
 eapply (SerializerSetupAU.lib_at_dispatch LIB HP AI LibRepFullA.lib_lawsA_full F R d st m0 c LA LBL errv f m);
   [exact MO|exact HEAP|exact KP|eapply wmono_trans;eassumption|].
 intros a A. eapply disjoint_outside; [eapply (SerializerGzipReturnAU.ret_img F K SPE CTX a 1)|];unfold A_DSLC_LO,A_DSLC_HI in *;lia.
Qed.
Lemma runtime s m : frame s m -> RtCellsA.rt_cellsA m.
Proof.
 intros [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H1 & _) _ _ _ _ _].
 pose proof MO as (_ & _ & _ & _ & _ & H0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RT & _).
 eapply RtCellsHeapA.rt_cellsA_heap;[exact H0|exact H1|exact RT].
Qed.
Lemma pre s m floor N ra fc : frame s m -> lo<=floor -> floor+N<=sp -> 0<N<=W ->
 bv_unsigned ra mod 2=0 -> frm0 fc -> A_irwStmt.zi_preA m floor (wz sp) ra fc N.
Proof.
 intro FR. pose proof (runtime _ _ FR) as RT. destruct FR as [PRE _ _ _ _ _].
 destruct PRE as (_ & _ & _ & _ & _ & SP32 & IMG & LA0 & ROOM & _ & _ & SP47 & ST & MI & _ & _ & _ & _ & _ & _ & _ & SZ & _).
 intros L FL N0 EV FC. pose proof (@ATOP_lo rc). unfold A_irwStmt.zi_preA. rewrite unsigned_lit by (unfold W,ARM_STACK_A in *;lia).
 split;[exact MI|]. split;[exact RT|]. split;[destruct ST as (ST0 & ST1 & BY);split;[lia|];split;[lia|intros a HA;apply BY;lia]|].
 split;[lia|]. split;[lia|]. split;[unfold HIGHMEM_LO;lia|]. split;[lia|]. split;[Z.div_mod_to_equations;lia|]. split.
 - unfold stk_shz0 in *. eapply ShadowKitA.shz0_sub;[| | | | |exact SZ];unfold W,ARM_STACK_A in *;lia.
 - auto.
Qed.
Lemma stack_range s m N : frame s m -> 0<=N<=W -> rng R (bv_unsigned (wz sp)-N) N.
Proof.
 intros [P _ _ _ _ _] N0. destruct P as (_ & _ & _ & _ & _ & _ & _ & LA0 & ROOM & _ & _ & SP47 & _ & _ & _ & _ & _ & _ & _ & _ & TOP & _ & _ & _ & _ & RS & _).
 pose proof (@ATOP_lo rc). rewrite unsigned_lit by (unfold W,ARM_STACK_A in *;lia).
 eapply rng_sub;[exact RS|lia|lia].
Qed.
End Context.
