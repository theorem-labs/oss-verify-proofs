(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac SysStep AddrEval Image ZBridge Walk RunConst Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg RTlsA SASpFrame ShadowA LayoutA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ASpKitSA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A34_close_env SA_A34_errno SA_A34_walk.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Local Notation E := RERRNO_A.
Local Notation ES := (addr! (shadow_of RERRNO_A)).
Local Notation C := (addr! (AddrAS.f_dsl_step + 0x9d8)).
Local Notation SCAN := (addr! (AddrAS.f_dsl_step + 0x3a84)).
Local Notation T := (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
Local Notation H := (TrampSysStmt.SYS_END AddrAS.d_fabsent).
Local Ltac closed34 := vm_compute; first [reflexivity|discriminate].
Lemma close34_result s fd r e sy : SysState.sysm_close s 0 fd = (r,e,sy) ->
 (r=0 /\ e=0) \/ (r= -1 /\ e=SysState.EBADF).
Proof. unfold SysState.sysm_close. destruct (SysState.desc_of s fd); intro J; injection J as <- <- _; auto. Qed.
Local Lemma errno34_addr : errno_addr (wa RATP_A) = E.
Proof. reflexivity. Qed.
Section Hit.
Context {rc : runConstT}.
Local Notation ptr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation DS := (dstate ptr zt zobj).
Variable librep : mem -> DS -> list Z -> list (ptr * Z * Z) -> list (ptr * Z * Z) -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : AMalloc_iface.AMallocIface.
Hypothesis MINVC_SYS_G34 : MinvcSysSA.minvc_sysGA_stmt librep hp AI.
Hypothesis LR_TSYS34 : close34_tsys_law librep.
Hypothesis CLOSE34 : TrampSysStmtSA.tramp_sysm_closeSA_stmt.
Theorem close34_hit_to_scan F FB RNG d s m c lo mid sv fd pv r e sy
 (Q : machine_state -> Prop) FR fc ra gp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 :
 actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME -> ABase.ablk FB (FB+AFake_iface.fk_fsize SA_DS_FKC) -> fpA F RNG ->
 MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
 0 < pv < 2^64 -> -2^31 <= fd < 2^31 -> rw_cells psegsAS m (ac_s1 F+112) [C8 (wa fd)] ->
 SysState.sysm_close (zt_sys (d_t d)) 0 fd = (r,e,sy) ->
 (forall m' u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6,
 MemInvAc librep hp AI (arm_ctxA F FB) RNG (sd_t d (zt_set_errno (zt_set_sys (d_t d) sy) e)) s m' c ->
 dframeA F FB lo mid sv m' -> dfkA FB m' -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m m' ->
 rw_cells psegsAS m' (ac_s1 F+112) [C8 (wa fd)] ->
 evtF psegsAS RNG Q (MS (mkR (wa C) (wa (ac_s1 F)) gp (wa RATP_A) u0 u1 u2 s0 (wa (ac_s1 F)) (wa 0)
 v1 v2 v3 v4 v5 v6 v7 s2 s3 s4 (wa r) (wa pv) (wa e) (wa ES) s9 s10 (wa SHB) u3 u4 u5 u6) FR (wa SCAN) fc None m' (seg_rom psegsAS))) ->
 evtF psegsAS RNG Q (MS (mkR ra (wa (ac_s1 F)) gp (wa RATP_A) t0 t1 t2 s0 (wa (ac_s1 F)) (wa pv)
 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 (wa SHB) t3 t4 t5 t6) FR (wa A34_HGET) fc None m (seg_rom psegsAS)).
Proof.
 intros OK EQ FK FP MC Len DF FF PV FD CELL CL K.
 destruct (proj1 (MemInvAc_iff _ _ _ _ _ _ _ _ _) MC) as (LA & LBL & errv & MO).
 pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ER & _ & MI & ST & _ & _ & _ & _ & _ & GS & _ & _ & _ & SYS & _).
 pose proof GS as (_ & G & _). destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & _ & SH & _).
 pose proof OK as (_ & LOW & ROOM & TOP & AB & _ & _ & LT & _).
 pose proof FP as (RF & _ & RI & RS & _). destruct (sa34_errno_ranges RNG RI RS) as [RE RSH].
 set (h := ac_s1 F) in *. change (stk psegsAS m (ac_lo F) (ac_sp F)) in ST.
 assert (GEO : HIGHMEM_LO <= ac_lo F /\ ac_lo F <= h-16 /\ h+120 <= ABase.al_top (ac_L F) /\ h+224 < 2^64 /\ h <= ac_sp F).
 { pose proof (@ATOP_lo rc). unfold ARM_STACK_A, SA_DS_FRAME, HIGHMEM_LO in *; lia. }
 assert (EL : E + 4 <= HIGHMEM_LO) by closed34.
 assert (SL : 0 <= h) by (unfold HIGHMEM_LO in *; lia).
 assert (RFD : rng RNG (h+112) 4) by (eapply rng_sub; [exact RF|lia|lia]).
 assert (SLR : rng RNG (ac_lo F) (h-ac_lo F)) by (eapply rng_sub; [exact RF|lia|lia]).
 assert (SP : bv_unsigned (wa h) = h) by (apply wa_unsigned; lia).
 eapply sa34_hget_hit_close; [exact SL|lia|lia|exact PV|exact FD|exact RE|exact RSH|exact RFD|exact SH|exact ER|exact CELL|exact MI|].
 intros mz EZ MZ WZ IZ.
 assert (SZ : stk psegsAS mz (ac_lo F) h).
 { assert (CUT : ac_lo F <= h <= ac_sp F) by lia.
   destruct (stk_split psegsAS m (ac_lo F) h (ac_sp F) ST CUT) as [BELOW _].
   eapply stk_munchA; [exact BELOW|exact MZ|exact WZ|cbn [disjoint_from]; intuition lia]. }
 assert (YZ : TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent mz (zt_sys (d_t d))).
 { eapply SysCellsP.sys_cells_magree; [exact (DrvAgree.magree_of_munch psegsAS _ m mz MZ WZ)| |exact SYS].
   intros a R. cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO_A in *; intuition lia. }
 assert (HE : H <= E \/ E+4 <= T) by (first [left; closed34|right; closed34]).
 assert (HL : H <= HIGHMEM_LO) by closed34.
 assert (P : TrampSysStmt.sys_pre psegsAS AddrAS.d_fabsent 16 mz (zt_sys (d_t d)) (wa h) (wa RATP_A) (ac_lo F)).
 { unfold TrampSysStmt.sys_pre. rewrite SP. refine (conj YZ (conj SZ (conj _ (conj IZ (conj _ _))))); [lia|left; lia|closed34]. }
 assert (EP : TrampSysStmt.errno_pre psegsAS AddrAS.d_fabsent 16 mz (wa h) (wa RATP_A) (wa 0)).
 { unfold TrampSysStmt.errno_pre. rewrite errno34_addr, SP.
   split; [exact EZ|]. split; [left; lia|exact HE]. }
 pose proof (CLOSE34 RNG (wa C) (wa h) gp (wa RATP_A) t0 t1 t2 s0 (wa h) (wa fd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wa pv) (wa E) (wa ES) s9 s10 (wa SHB) t3 t4 t5 t6 FR fc mz (zt_sys (d_t d)) (wa 0) fd (ac_lo F) P EP eq_refl FD RI ltac:(rewrite SP; exact SLR) RE) as RUN.
 change (bv_unsigned (wa 0)) with 0 in RUN. rewrite CL in RUN. eapply evtF_cut; [exact RUN|].
 intros ms (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & ST' & SYS' & ER').
 rewrite SP in ST'. unfold TrampSysStmt.errno_ivl in MU. rewrite SP, errno34_addr in MU. rewrite errno34_addr in ER'.
 assert (M : munch (close34_writes h) m m') by (eapply munch_trans; [eapply munch_weaken; [|exact MZ]; intros x O; cbn [close34_writes outside] in *; tauto|exact MU]).
 pose proof (wmono_trans psegsAS _ _ _ WZ WM) as W.
 destruct (close34_frames librep hp AI F FB RNG d s m c LA LBL errv lo mid sv m' OK EQ FK MO Len DF FF M W) as (DF' & FF' & PR & KEEP).
 pose proof (close34_result _ _ _ _ _ CL) as REs.
 assert (EB : -2^31 <= e < 2^31) by (destruct REs as [[_ ->]|[_ ->]]; unfold SysState.EBADF; lia).
 pose proof (close34_minvc librep hp AI MINVC_SYS_G34 LR_TSYS34 (arm_ctxA F FB) RNG d s m c LA LBL errv m' sy e (actx_site_pushA F FB OK FK) EQ MO M W MI' ST' SYS' ER' EB KEEP) as MC'.
 assert (CS : rw_cells psegsAS m' (h+112) [C8 (wa fd)]).
 { eapply rw_cells_munchD; [exact CELL|exact M|]. change (disjoint_from (close34_writes h) (h+112) 8). cbn [close34_writes disjoint_from]. intuition lia. }
 specialize (K m' u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 MC' DF' FF' PR CS).
 rewrite (ret_pc_even C) by (vm_compute; repeat split; congruence).
 destruct REs as [[-> ->]|[-> ->]].
 - apply sa34_close_ok. exact K.
 - eapply sa34_close_error; [exact EB|exact RE|exact RSH| |exact ER'|exact K].
   eapply shz0_munchA; [exact SH|exact M|]. change (disjoint_from (close34_writes h) ES 1).
   assert (SHLO : ES+1 <= HIGHMEM_LO) by closed34. assert (SYSHI : H <= ES) by closed34.
   assert (ERHI : E+4 <= ES) by closed34. cbn [close34_writes disjoint_from]. intuition lia.
Qed.
End Hit.
