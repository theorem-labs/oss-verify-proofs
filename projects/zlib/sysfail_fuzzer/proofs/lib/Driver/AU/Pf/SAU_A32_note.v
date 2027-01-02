(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Frame FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A32_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ASpPresSAU DsFrameSAU LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A32_spills SAU_A32_marshal SAU_A32_keep SAU_A32_print SAU_A32_walk SAU_A32_real LiteralNoteAU LiteralDataAU.
Import ListNotations. Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma stat_fake_keptSA {rc : runConstT} : forall AI F FB RNG st LB m mf,
  actx_okA F -> AMalloc_iface.AHEAP AI (ac_L F) RNG st (LB ++ ac_fk (arm_ctxA F FB)) m ->
  presFA AI (arm_ctxA F FB) (winVA F) m mf -> dfkA FB m -> dfkA FB mf.
Proof.
  intros AI F FB RNG st LB m mf OK HP PR (HDR & (bs & LOC) & SH).
  destruct (DsFrameSAU.ds_fk_apartSAU AI F FB RNG st LB m HP OK) as [_ SEP].
  destruct OK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cl & INS & VS) & _).
  specialize (SEP _ INS). cbn [ABase.ab_addr ABase.ab_size] in SEP.
  change (32 + 648 <= AFake_iface.fk_fsize cl) in VS.
  assert (OUT : forall x, FB <= x < FB+1024 -> ~winVA F x).
  { intros x B. change (~ (ac_fr F + 32 <= x < ac_fr F + 32 + 648)).
    change (AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in SEP. lia. }
  assert (IN : In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (left; reflexivity).
  assert (CL : forall x, FB <= x < FB+1024 -> aclientA AI (arm_ctxA F FB) (winVA F) x).
  { intros x B. right; right; left. exists (ds_fkblkA FB). split; [exact IN|]. split; [exact B|exact (OUT x B)]. }
  split.
  - eapply ASpPresSAU.rw_cells_presFA; [exact PR|exact HDR|]. intros x B. change (FB <= x < FB+24) in B. apply CL; lia.
  - split.
    + exists bs. eapply ASpPresSAU.rw_cells_presFA; [exact PR|exact LOC|]. intros x B. change (FB+32 <= x < FB+32+832) in B. apply CL; lia.
    + eapply ASpPresSAU.rw_cells_presFA; [exact PR|exact SH|]. intros x B. rewrite sau_ds_shcells_size in B.
      set (i := x - shadow_of FB). assert (IR : 0 <= i < 108) by (unfold i; lia).
      right; right; right; right. exists (FB + 8*i). split.
      * right. exists (ds_fkblkA FB). split; [exact IN|]. change (FB <= FB+8*i < FB+1024). lia.
      * split; [apply OUT; lia|]. assert (SH8 : shadow_of (FB + 8*i) = shadow_of FB + i).
        { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
          rewrite (Z.mul_comm 8 i), Z.div_add by lia. lia. }
        rewrite SH8. unfold i. lia.
Qed.



Lemma stat_note_returnSA {rc : runConstT} : forall LR hp AI F FB RNG d s m c lo mid sv
    ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc,
  let G := arm_ctxA F FB in let B := ac_s1 F in
  let sy := DslZlibS.zt_sys (DState.d_t d) in let k := fun i => wz (TrampSysStmt.sx32z (sysm_calls sy i)) in
  let mN := stat_pack (stat_spill_all m B sy) (B-32) (k 2) (k 3) (k 4) (k 5) in
  let ln := stat_textSA sy in let ret := wz (AddrAUS.f_dsl_step+0x24e8) in
  let dg := wz (sysm_file_digest sy) in let nf := wz (sysm_nfds sy) in
  LiteralNoteAU.note_site_literal LR hp AI -> actx_okA F -> ac_sp F = B + SAU_DS_FRAME ->
  ABase.ablk FB (FB+AFake_iface.fk_fsize 4) -> fpA F RNG -> MemInvAc LR hp AI G RNG d s m c ->
  dframeA F FB lo mid sv m -> dfkA FB m -> arm_roomA d -> frm0 fc ->
  MemInvAc LR hp AI G RNG d s mN c ->
  ImplA.implMDA RNG (DslZlibDS.znote psa_so set_so_psa ln d) s
    (fun r s' R' ms => AFpZone.fpk (ac_L F) RNG R' /\
      A_nsiteS.note_postA LR hp AI G d c ln mN (B-32) ret (wz (ac_sp F)) (wz B) (wz FB) (wz (shadow_of FB)) (wz FB)
        (k 3) (k 4) (wz (V_A F)) nf (k 0) (k 1) (k 2) r s' R' ms /\
      (exists lo', dframeA F FB lo' mid sv (ms_mem ms)) /\ dfkA FB (ms_mem ms) /\
      presFA AI G (winArmSAU F FB) m (ms_mem ms))
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6) FR (wz (SAU_ARM_ENTRY 32%N)) fc None m (seg_rom psegsAUS)).
Proof.
  intros until fc. intros G B sy k mN ln ret dg nf NOTE OK EB BL FP MI REAL FAKE ROOM FC MI1.
  pose proof (actx_site_pushA F FB OK BL) as SITE.
  pose proof (stat_spill_inputsSA LR hp AI F FB RNG d s m OK EB FP (ex_intro _ c MI)) as (SC & MEM & SEP & _ & IMG & _).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ SC) as WF.
  destruct (stat_note_inputSA sy WF) as (FMT & ARGS & REND & FL & LEN & BYTES).
  apply Bool.andb_true_iff in FMT as (FC0 & Pass). apply Bool.andb_true_iff in FC0 as (ROW & NUL).
  apply Z.eqb_eq in NUL.
  assert (FO : CalleeSnp6a.astr_ok RNG mN AddrAUS.d___str__86 (removelast S_A32_proof.FMT_statS)).
  { eapply literal_checked; [exact ROW| | |].
    - destruct MI1 as (la & lb & er & MM). unfold A_minvA.MemInvAo in MM. tauto.
    - destruct MI1 as (la & lb & er & MM). apply (fun H : glob_shzSAU mN => proj1 H).
      unfold A_minvA.MemInvAo in MM. tauto.
    - exact (proj1 (proj2 (proj2 (proj2 FP)))). }
  pose proof OK as (AL & LOW & DEP & SAB & AB47 & _ & _ & TOP & _).
  unfold SAU_DS_FRAME in EB. unfold ARM_STACK_A in DEP. pose proof (@ATOP_lo rc) as BASE.
  apply A_minvA.MemInvAc_iff in MI. destruct MI as (LA & LBL & er & MO).
  pose proof MO as (_ & _ & _ & _ & _ & HP & _).
  assert (ST : stk psegsAUS m (ac_lo F) (ac_sp F)) by (change (stk psegsAUS m (ac_lo G) (ac_sp G)); unfold A_minvA.MemInvAo in MO; tauto).
  assert (WR : wr_at psegsAUS m (B-32) 120).
  { destruct ST as (_ & _ & MAPPED). split; [lia|]. split; [lia|]. intros i I. apply (proj1 (MAPPED (B-32+i) ltac:(lia))). }
  assert (RG : rng RNG (B-32) 120) by (eapply rng_sub; [exact (proj1 FP)|lia|lia]).
  assert (PR0 : presFA AI G (winVA F) m mN).
  { destruct (stat7_writes m B (wz (sysm_file_present sy)) (wz (sysm_file_size sy)) (wz (sysm_file_digest sy)) (k 2) (k 3) (k 4) (k 5) ltac:(lia) ltac:(lia)) as [MU WM].
    eapply A_minvA.presF_armA with (F:=G) (s:=s) (RNG:=RNG) (LA:=LA) (LBL:=LBL) (W:=[(B-32,B+88)]) (S:=[]);
      [exact HP|exact SITE|exact MU|exact WM|apply A_minvA.warmA_cons_stk; [change (ac_lo F+4096 <= B-32); lia|change (B+88 <= ac_sp F); lia|apply A_minvA.warmA_nil]|intros iv []]. }
  assert (F0 : FrameOccA.sm_free (ac_L G) (ac_fk G) 0).
  { apply (push_sm_free_neqA F FB 0 4 ltac:(lia)). unfold actx_okA in OK. tauto. }
  assert (F3 : FrameOccA.sm_free (ac_L G) (ac_fk G) 3).
  { apply (push_sm_free_neqA F FB 3 4 ltac:(lia)). assert (T : sm_free2A (ac_L F) (ac_fk F) 3) by (unfold actx_okA in OK; tauto).
    destruct T as (p & q & P & _ & _ & NP & _). exists p; split; assumption. }
  assert (B16 : (B-32) mod 16 = 0) by (Z.div_mod_to_equations; lia).
  destruct ROOM as [(_ & _ & OUT) _]. unfold ARM_OUT_MAX, ARM_NOTES_MAX in OUT.
  lazymatch goal with |- ImplA.implMDA _ _ _ ?q _ => set (Wanted := q) end.
  unfold ImplA.implMDA. eapply implF_evtF.
  - eapply (stat_reach_noteSA RNG m B sy); eassumption.
  - intros ms (u0 & u1 & u2 & u3 & u4 & u5 & u6 & -> & STW).
    eapply (ImplAKit.implMDA_mono RNG (DslZlibDS.znote psa_so set_so_psa ln d) s _ Wanted).
    + exact (NOTE G RNG d s mN c S_A32_proof.FMT_statS ln (stat_argsSA sy) AddrAUS.d___str__86 (B-32) [k 2;k 3;k 4;k 5]
        ret u0 u1 u2 (wz (ac_sp F)) (wz B) (wz (sysm_file_present sy)) (wz (sysm_file_size sy)) dg nf (k 0) (k 1)
        (wz FB) (wz (shadow_of FB)) (wz FB) (k 3) (k 4) (wz (V_A F)) nf (k 0) (k 1) (k 2) u3 u4 u5 u6 FR fc
        SITE FP MI1 F0 F3 ltac:(change (ac_sp F-ARM_STACK_A+A_nsiteS.NOTE_STACK_A <= B-32); unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A; lia)
        ltac:(change (B-32+8*4 <= ac_sp F-32); lia) B16 STW (conj FO (conj NUL Pass)) ARGS REND FL LEN BYTES ltac:(lia) FC).
    + intros r s' R' ms [PK POST]. split; [exact PK|]. split; [exact POST|].
      destruct POST as (v0 & v1 & v2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & fr & fc' & mf & -> & _ & _ & MI2 & PR & _ & _ & ABOVE).
      cbn [ms_mem].
      assert (PR2 : presFA AI G (winVA F) m mf) by (eapply ASpPresSAU.presFA_trans; [exact PR0|exact PR]).
      split.
      * apply A_minvA.MemInvAc_iff in MI2. destruct MI2 as (la & lbl & er' & MO2).
        eapply stat_real_frameSA; [exact REAL|fold B; lia|fold B; lia|fold B; lia| |exact ABOVE].
        change (stk psegsAUS mf (ac_lo G) (ac_sp G)). unfold A_minvA.MemInvAo in MO2. tauto.
      * split; [eapply stat_fake_keptSA; [exact OK|exact HP|exact PR2|exact FAKE]|].
        eapply ASpPresSAU.presFA_weaken; [exact PR2|]. intros a V. right; exact V.
Qed.
