(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst ZBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg ShadowA StackA LayoutA RTlsA PenvA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a CalleeIF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA TrampSysStmt2SA.
Open Scope Z_scope.

Local Notation PT := (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
Local Notation SE := (TrampSysStmt.SYS_END AddrAS.d_fabsent).
Local Notation D := TrampSysStmt2SA.UNLINK_DEPTH_A.
Local Ltac closed_bound := vm_compute; first [reflexivity | discriminate].

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Plan28CallEnvSA.
Lemma unlink_environment31SA {rc : runConstT} : forall librep hp AI F FB RNG d s m,
  ArmStmtSA.actx_okA F -> ArmStmtSA.ac_sp F = ArmStmtSA.ac_s1 F + SASpFrame.SA_DS_FRAME ->
  ArmStmtSA.fpA F RNG -> ArmStmtSA.MemInvA librep hp AI (ArmStmtSA.arm_ctxA F FB) RNG d s m ->
  let sp := Z_to_bv 64 (ArmStmtSA.ac_s1 F) in
  TrampSysStmt.sys_pre DASImg.psegsAS AddrAS.d_fabsent D m (DslZlibS.zt_sys (DState.d_t d))
      sp (Z_to_bv 64 RTlsA.RATP_A) (ArmStmtSA.ac_lo F)
  /\ TrampSysStmt2SA.sys_icpt_preA D m RNG sp (ArmStmtSA.ac_lo F)
  /\ ExecF.rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
  /\ ExecF.rng RNG (ArmStmtSA.ac_lo F) (ArmStmtSA.ac_s1 F - ArmStmtSA.ac_lo F).
Proof.
  intros librep hp AI F FB RNG d s m (Al & Lo & Depth & Sp & Ab & _ & _ & Top & _) E FP
    (c & LA & LBL & errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
       & Mi & St & _ & Rt & Sh & _ & _ & G & _ & Pe & _ & Sys & _).
  cbv zeta. pose proof FP as (Rs & _ & Ri & _).
  change (stk DASImg.psegsAS m (ArmStmtSA.ac_lo F) (ArmStmtSA.ac_sp F)) in St.
  change (StackA.stk_shz0 DASImg.psegsAS m (ArmStmtSA.ac_sp F) ArmStmtSA.ARM_STACK_A) in Sh.
  destruct Pe as ((Env & _) & _). destruct Env as (_ & Got & _ & Inited & _ & Real & _).
  assert (Slots : CalleeIF6a.rt_imem_slots m) by (split; [exact Got|]; split; assumption).
  pose proof (@ATOP_lo rc) as Floor. unfold SASpFrame.SA_DS_FRAME in E.
  unfold ArmStmtSA.ARM_STACK_A in Depth. change D with 4112.
  assert (SpU : bv_unsigned (Z_to_bv 64 (ArmStmtSA.ac_s1 F)) = ArmStmtSA.ac_s1 F)
    by (apply inr64_unsigned_lit; unfold inr64; lia).
  assert (Small : ArmStmtSA.ac_lo F <= ArmStmtSA.ac_s1 F <= ArmStmtSA.ac_sp F) by lia.
  assert (Bottom : LayoutA.HIGHMEM_LO <= ArmStmtSA.ac_s1 F - 4112) by (unfold LayoutA.HIGHMEM_LO; lia).
  split.
  - unfold TrampSysStmt.sys_pre. rewrite SpU. split; [exact Sys|].
    split; [exact (proj1 (stk_split DASImg.psegsAS m _ _ _ St Small))|].
    split; [lia|]. split; [exact Mi|]. split; [left; eapply Z.le_trans; [|exact Bottom]; closed_bound|closed_bound].
  - split.
    + unfold TrampSysStmt2SA.sys_icpt_preA. rewrite SpU.
      split; [lia|]. split; [exact Bottom|]. split; [lia|].
      split; [Z.div_mod_to_equations; lia|]. split.
      * unfold StackA.stk_shz0 in *. eapply ShadowKitA.shz0_sub; [| | | | |exact Sh]; unfold ArmStmtSA.ARM_STACK_A; lia.
      * split; [exact Rt|]. split; [exact Slots|exact (Plan28CallEnvSA.plan28_static_window F RNG m FP G)].
    + split; [exact Ri|]. eapply ExecF.rng_sub; [exact Rs|lia|lia].
Qed.

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS TrampSysStmt2SA TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg RTlsA LayoutA ShadowA StackA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Local Notation dep := TrampSysStmt2SA.UNLINK_DEPTH_A.
Local Notation tab := (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
Local Notation fin := (TrampSysStmt.SYS_END AddrAS.d_fabsent).
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A31_walk.
Lemma unlink_inputsSA {rc : runConstT} librep hp AI F FB RNG d s m tp :
  actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME -> fpA F RNG ->
  MemInvA librep hp AI (arm_ctxA F FB) RNG d s m -> tp = wa RATP_A ->
  TrampSysStmt.sys_pre psegsAS AddrAS.d_fabsent dep m (sy d) (wa (ac_s1 F)) tp (ac_lo F) /\
  TrampSysStmt2SA.sys_icpt_preA dep m RNG (wa (ac_s1 F)) (ac_lo F) /\
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\
  rng RNG (ac_lo F) (bv_unsigned (wa (ac_s1 F)) - ac_lo F).
Proof.
  intros OK E FP MI ->. destruct (unlink_environment31SA librep hp AI F FB RNG d s m OK E FP MI) as (PRE & ICP & RI & RS).
  split; [exact PRE|]. split; [exact ICP|]. split; [exact RI|].
  pose proof OK as (_ & LO & DEPTH & TOP & AB & _). pose proof (@ATOP_lo rc).
  rewrite wa_unsigned; [exact RS|]. unfold ARM_STACK_A, SA_DS_FRAME in *; lia.
Qed.
Section UnlinkCalls.
  Hypothesis UNLINK31 : TrampSysStmt2SA.tramp_sysm_unlinkSA_stmt.
  Hypothesis NFDS31 : TrampSysStmtSA.tramp_sysm_nfdsSA_stmt.
Theorem unlink_first_returnSA {rc : runConstT} librep hp AI F FB RNG d s m tp
    ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc :
  actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME -> fpA F RNG ->
  MemInvA librep hp AI (arm_ctxA F FB) RNG d s m -> tp = wa RATP_A ->
  let '(r, st) := SysState.sysm_unlink (sy d) in
  evtF psegsAS RNG (TrampSysStmt2SA.sys_postA dep []
    (fun m' => TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent m' st)
    (wa (addr! (AddrAS.f_dsl_step + 0x16b8))) (wa (ac_s1 F)) gp tp (wa (ac_sp F)) (wa (ac_s1 F))
    (wa FB) (wa (shadow_of FB)) (wa (V_A F)) (wa 2) (wa FB) s7 s8 s9 s10 (wa SHB) FR fc (ac_lo F) m r)
    (MS (arm_regsSA F FB (wa 2) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wa FB) s7 s8 s9 s10 (wa SHB) t3 t4 t5 t6)
        FR (wa (SA_ARM_ENTRY 31%N)) fc None m (seg_rom psegsAS)).
Proof.
  intros OK BASE FP MI TP.
  destruct (unlink_inputsSA librep hp AI F FB RNG d s m tp OK BASE FP MI TP) as (HP & HI & IMG & STK).
  pose proof (UNLINK31 RNG
    (wa (addr! (AddrAS.f_dsl_step + 0x16b8))) (wa (ac_s1 F)) gp tp t0 t1 t2 (wa (ac_sp F)) (wa (ac_s1 F))
    a0 a1 a2 a3 a4 a5 a6 a7 (wa FB) (wa (shadow_of FB)) (wa (V_A F)) (wa 2) (wa FB) s7 s8 s9 s10 (wa SHB)
    t3 t4 t5 t6 FR fc m (sy d) (ac_lo F) HP HI IMG STK) as CALL.
  destruct (SysState.sysm_unlink (sy d)) as [r st] eqn:E. try rewrite E in CALL.
  unfold arm_regsSA. apply sa31_s0. exact CALL.
Qed.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
Local Notation link1 := (wa (addr! (AddrAS.f_dsl_step + 0x16b8))).
Local Notation link2 := (wa (addr! (AddrAS.f_dsl_step + 0x16c4))).
Local Notation link3 := (wa (addr! (AddrAS.f_dsl_step + 0x16dc))).

Theorem unlink_to_note_callSA {rc : runConstT} librep hp AI F FB RNG d s m tp
    ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc :
  actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME -> fpA F RNG ->
  MemInvA librep hp AI (arm_ctxA F FB) RNG d s m -> tp = wa RATP_A ->
  SysAbsentOk.sys_absent_ok (sy d) ->
  let '(r, st) := SysState.sysm_unlink (sy d) in
  evtF psegsAS RNG (fun ms => exists m1 m2 u0 u1 u2 v4 v5 v6 v7 u3 u4 u5 u6,
    ms = TrampSysStmt.entry_ms psegsAS AddrAS.f_dsl_note link3 (wa (ac_s1 F)) gp tp u0 u1 u2
      (wa (ac_sp F)) (wa (ac_s1 F)) (wa (V_A F)) (wa AddrAS.d___str__84) (wa r) (wa (SysState.sysm_nfds st))
      v4 v5 v6 v7 (wa FB) (wa (shadow_of FB)) (wa (V_A F)) (wa r) (wa (if r =? 0 then 0 else 1))
      s7 s8 s9 s10 (wa SHB) u3 u4 u5 u6 FR fc m2 /\
    munch [(bv_unsigned (wa (ac_s1 F)) - dep, bv_unsigned (wa (ac_s1 F))); (tab, fin);
           TrampSysStmt2SA.stk_shadow_ivlA (wa (ac_s1 F)) dep] m m1 /\
    munch [(bv_unsigned (wa (ac_s1 F)) - 0, bv_unsigned (wa (ac_s1 F))); (tab, fin)] m1 m2 /\
    stk_shz0 psegsAS m1 (bv_unsigned (wa (ac_s1 F))) dep /\ wmono psegsAS m1 m2 /\
    wmono psegsAS m m2 /\ mem_inv psegsAS m2 /\ stk psegsAS m2 (ac_lo F) (bv_unsigned (wa (ac_s1 F))) /\
    TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent m2 st /\ SysAbsentOk.sys_absent_ok st)
    (MS (arm_regsSA F FB (wa 2) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wa FB) s7 s8 s9 s10 (wa SHB) t3 t4 t5 t6)
        FR (wa (SA_ARM_ENTRY 31%N)) fc None m (seg_rom psegsAS)).
Proof.
  intros OK BASE FP MI TP ABS.
  pose proof (unlink_first_returnSA librep hp AI F FB RNG d s m tp ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s7 s8 s9 s10 t3 t4 t5 t6 FR fc OK BASE FP MI TP) as U.
  destruct (unlink_inputsSA librep hp AI F FB RNG d s m tp OK BASE FP MI TP) as (P & _ & IMG & _).
  destruct P as (_ & _ & ROOM & _ & SEP & TLS).
  destruct (SysState.sysm_unlink (sy d)) as [r st] eqn:E. try rewrite E in U.
  pose proof (SysAbsentOk.sysm_unlink_absent_ok _ _ _ E ABS) as ABS1.
  assert (R : r = 0 \/ r = -1).
  { unfold SysState.sysm_unlink in E. destruct (_ || _)%bool; injection E; auto. }
  eapply evtF_cut; [exact U|].
  intros ms (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m1 & -> & MU & WM & MI1 & ST1 & SH1 & SC1).
  assert (G : TrampSysStmt.sys_pre psegsAS AddrAS.d_fabsent 0 m1 st (wa (ac_s1 F)) tp (ac_lo F)).
  { assert (D0 : 0 <= dep) by (vm_compute; discriminate).
    refine (conj SC1 (conj ST1 (conj _ (conj MI1 (conj _ TLS))))); [lia|destruct SEP; [left|right]; lia]. }
  pose proof (NFDS31 RNG link2 (wa (ac_s1 F)) gp tp u0 u1 u2
    (wa (ac_sp F)) (wa (ac_s1 F)) (wa r) v1 v2 v3 v4 v5 v6 v7
    (wa FB) (wa (shadow_of FB)) (wa (V_A F)) (wa r) (wa (if r =? 0 then 0 else 1))
    s7 s8 s9 s10 (wa SHB) u3 u4 u5 u6 FR fc m1 st (ac_lo F) G IMG) as GET.
  rewrite (ret_pc_even SA31_RET_UNLINK) by (vm_compute; repeat split; congruence).
  eapply sa31_s1; [exact R|]. eapply evtF_cut; [exact GET|].
  intros ms (q0 & q1 & q2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & q3 & q4 & q5 & q6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & SC2).
  rewrite (ret_pc_even SA31_RET_NFDS) by (vm_compute; repeat split; congruence).
  apply sa31_s2; apply evtF_done; exists m1, m2, q0, q1, q2, w4, w5, w6, w7, q3, q4, q5, q6.
  refine (conj eq_refl (conj MU (conj MU2 (conj SH1 (conj WM2 _))))).
  exact (conj (wmono_trans psegsAS _ _ _ WM WM2) (conj MI2 (conj ST2 (conj SC2 ABS1)))).
Qed.
End UnlinkCalls.
