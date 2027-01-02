(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSyscallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Image Arr Mem Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Walk Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmtSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA StdioFilesA RTlsA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ASpPresSAU ASpKitSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PlanMemoryAU SAU_A28_probe SAU_A54_cl SystemOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation tab := (TrampSysStmt.PLAN_TAB OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fabsent).
Local Notation fin := (TrampSysStmt.SYS_END OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fabsent).
Local Notation ptr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation DS := (dstate ptr zt zobj).
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Plan28CallEnvSA SyscallPostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require F_tramp_sysm_open.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A33_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
Lemma shadow_unchanged m m' l n (x:word) :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= shadow_of l -> shadow_of l <= bv_unsigned x < shadow_of l+Z.of_nat (nshz l n) ->
 shz0 psegsAUS m l n -> shz0 psegsAUS m' l n -> m' x=m x.
Proof.
 intros HIGH IN (_ & _ & READ) (_ & _ & READ'). set (index:=Z.to_nat (bv_unsigned x-shadow_of l)).
 assert (VAL:shadow_of l+Z.of_nat index=bv_unsigned x) by (unfold index;rewrite Z2Nat.id by lia;lia).
 assert (IDX:(index < length (repeat (Z_to_bv 8 0) (nshz l n)))%nat) by (rewrite repeat_length;lia).
 specialize (READ index IDX);specialize (READ' index IDX). rewrite VAL in READ,READ'.
 change (wa (bv_unsigned x)) with (Z_to_bv 64 (bv_unsigned x)) in READ,READ'.
 rewrite Z_to_bv_bv_unsigned in READ,READ'. rewrite !ref_mrd_overlay in READ,READ' by (right;lia). congruence.
Qed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
Section Open.
Context {rc:runConstT}.
Lemma zero F FB R (d:DS) s m mx c sv :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> fpA F R -> MemInvAc librep hp AI (arm_ctxA F FB) R d s m c ->
 (exists ll mid,dframeA F FB ll mid sv m) -> dfkA FB m ->
 munch [(RERRNO_A,RERRNO_A+4)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
 rw_cells psegsAUS mx RERRNO_A [C4 (wz 0)] ->
 let dd:=sd_t d (zt_set_errno (zt_set_sys (d_t d) (zt_sys (d_t d))) 0) in
 MemInvAc librep hp AI (arm_ctxA F FB) R dd s mx c /\ (exists ll mid,dframeA F FB ll mid sv mx) /\
 dfkA FB mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx.
Proof.
 intros OK EQ BK LEN FP MC DF DK MZ WZ IZ EZ. cbv zeta.
 destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff _ _ _ _ _ _ _ _ _) MC) as (la & lb & er & MO).
 pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & _ & _ & _ & _ & _ & SYS & _).
 pose proof OK as (_ & LOW & ROOM & TOP & AB & _). pose proof (@ATOP_lo rc) as AL.
 assert (GEO:RERRNO_A+4<=ac_lo F /\ ac_lo F+4096<=ac_s1 F /\ ac_s1 F<=ac_sp F) by (unfold RERRNO_A,SAU_DS_FRAME,ARM_STACK_A,ATOP_MIN in *;lia).
 assert (SZ:stk psegsAUS mx (ac_lo F) (ac_s1 F)).
 { destruct (stk_split psegsAUS m (ac_lo F) (ac_s1 F) (ac_sp F) ST ltac:(lia)) as [below _].
   eapply stk_munchA;[exact below|exact MZ|exact WZ|cbn [disjoint_from];intuition lia]. }
 assert (YZ:TrampSysStmt.sys_cells psegsAUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fabsent mx (zt_sys (d_t d))).
 { eapply SysCellsP.sys_cells_magree; [exact (DrvAgree.magree_of_munch psegsAUS _ m mx MZ WZ)| |exact SYS].
   intros a H. cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO_A in *;intuition lia. }
 destruct (DriverAstrSyscallAU.restore F FB R d s m mx c sv 0 (zt_sys (d_t d)) 0 OK EQ BK LEN FP MC DF DK ltac:(lia) ltac:(lia)
   ltac:(intros x OUT;apply MZ;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SyscallPostAU.writes in OUT;cbn [outside] in *;tauto) WZ IZ SZ YZ EZ ltac:(lia)) as (MCx & DFx & DKx & PR).
 split;[exact MCx|]. split;[exact DFx|]. split;[exact DKx|].
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact PR]. intros a H;right;exact H.
Qed.
Lemma call F FB R (d:DS) s m c sv flags r en sy ra FR fc
  (gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> fpA F R -> MemInvAc librep hp AI (arm_ctxA F FB) R d s m c ->
 (exists ll mid,dframeA F FB ll mid sv m) -> dfkA FB m -> rw_cells psegsAUS m RERRNO_A [C4 (wz 0)] ->
 -2^31<=flags<2^31 -> SysState.sysm_open (zt_sys (d_t d)) 0 flags=(r,en,sy) ->
 let d':=sd_t d (zt_set_errno (zt_set_sys (d_t d) sy) en) in
 ExecF.evtF psegsAUS R (fun ms=>exists mx (u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6:word),
   ms=MS (mkR ra (wz (ac_s1 F)) gp (wz RATP_A) u0 u1 u2 s0 s1 (wz r) v1 v2 v3 v4 v5 v6 v7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) FR (ret_pc ra) fc None mx (seg_rom psegsAUS)
   /\ MemInvAc librep hp AI (arm_ctxA F FB) R d' s mx c /\ (exists ll mid,dframeA F FB ll mid sv mx)
   /\ dfkA FB mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\ rw_cells psegsAUS mx RERRNO_A [C4 (wz en)])
 (MS (mkR ra (wz (ac_s1 F)) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz flags) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_tramp_sysm_open) fc None m (seg_rom psegsAUS)).
Proof.
 intros OK EQ BK LEN FP MC DF DK ERR FL RUN. cbv zeta. set (h:=ac_s1 F) in *.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.Plan28CallEnvSA.plan28_call_environment librep hp AI F FB R d s m OK EQ FP (ex_intro _ c MC)) as (PRE & ICP & RI & RS).
 pose proof OK as (_ & LO & DEP & TOP & AB & _). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *.
 assert (RANGE:0<=h<2^47) by lia. assert (U:bv_unsigned (wz h)=h) by (apply unsigned_lit;lia).
 assert (EA:errno_addr (wz RATP_A)=RERRNO_A) by reflexivity.
 assert (ER:TrampSysStmt.errno_pre psegsAUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fabsent 4128 m (wz h) (wz RATP_A) (wz 0)).
 { unfold TrampSysStmt.errno_pre. rewrite EA,U. split;[exact ERR|]. split;[left;unfold RERRNO_A in *;lia|first [left;vm_compute;discriminate|right;vm_compute;discriminate]]. }
 assert (RE:ExecF.rng R RERRNO_A 4) by (eapply ExecF.rng_sub;[exact RI|vm_compute;discriminate|vm_compute;discriminate]).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.F_tramp_sysm_open.tramp_sysm_openSAU_spec rc R ra (wz h) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz flags)
   a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m (zt_sys (d_t d)) (wz 0) flags (ac_lo F)
   PRE ER eq_refl FL ICP ltac:(rewrite EA;left;vm_compute;split;discriminate) RI ltac:(rewrite U;exact RS) ltac:(rewrite EA;exact RE)) as OP.
 change (bv_unsigned (wz 0)) with 0 in OP. rewrite RUN in OP. eapply ExecF.evtF_cut;[exact OP|].
 intros ms (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & mx & -> & MU & WM & MIx & ST & SHx & SY & EX).
 unfold TrampSysStmt.errno_ivl in MU. rewrite EA,U in MU. rewrite U in ST. rewrite EA in EX. rewrite U in SHx.
 pose proof (SU_A33_proof.sysm_open_r33 _ _ _ _ _ RUN) as (_ & EB & _).
 pose proof ICP as (_ & _ & _ & _ & SH0 & _). rewrite U in SH0.
 assert (LOW:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= shadow_of (h-4128)).
 { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div. unfold SHB. Z.div_mod_to_equations;lia. }
 assert (M:munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SyscallPostAU.writes (h-4128) h) m mx).
 { intros x OUT. set (a:=shadow_of (h-4128)). set (n:=Z.of_nat (nshz (h-4128) 4128)).
   destruct (Z_le_dec a (bv_unsigned x));destruct (Z_lt_dec (bv_unsigned x) (a+n)).
   all: first [eapply (shadow_unchanged m mx (h-4128) 4128 x);[exact LOW|split;assumption|exact SH0|exact SHx]
     |apply MU;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.stk_shadow_ivlA;rewrite U;change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.SYSM_OPEN_DEPTH_A with 4128;
      cbn [outside OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SyscallPostAU.writes app fst snd] in *;fold a n;intuition lia]. }
 destruct (DriverAstrSyscallAU.restore F FB R d s m mx c sv 4128 sy en OK EQ BK LEN FP MC DF DK ltac:(lia) ltac:(lia)
   M WM MIx ST SY EX ltac:(lia)) as (MCx & DFx & DKx & PR).
 apply ExecF.evtF_done. exists mx,u0,u1,u2,v1,v2,v3,v4,v5,v6,v7,u3,u4,u5,u6. split;[reflexivity|].
 split;[exact MCx|]. split;[exact DFx|]. split;[exact DKx|]. split;[|exact EX].
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact PR]. intros a H;right;exact H.
Qed.
End Open.
