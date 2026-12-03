(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState GzStateS SysAbsentOk DslZlibDSA.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame FP RunConst ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg RTlsA StdioFilesA ShadowA StackA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA A_minvA ArmFrameKitSA LawsGlueA KillKeepSA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A34_entry SA_A34_hget SA_A34_model SA_A34_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation MDS := (MD PStateA AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation pc1 d := (if d_pc d <? d_fe d then d_pc d+1 else d_pc d).

Local Lemma sa34_skip_frame d : d_pc d <= d_fe d -> ArmSpecSA.arm_frame d (sd_pc d (pc1 d)).
Proof.
  intros PC. assert (NEXT : d_pc d <= pc1 d <= d_fe d)
    by (destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia).
  constructor; try reflexivity; try solve [exists []; reflexivity].
  - exact NEXT.
  - change (d_out_bytes d <= d_out_bytes d <= d_out_bytes d + ArmSpecSA.ARM_OUT_MAX).
    unfold ArmSpecSA.ARM_OUT_MAX, ArmSpecSA.ARM_NOTES_MAX; lia.
  - split; [apply Z.le_refl|apply Z.le_max_l].
  - change (d_alloc_n d <= d_alloc_n d <= d_alloc_n d + ArmSpecSA.ARM_TICKS_MAX).
    unfold ArmSpecSA.ARM_TICKS_MAX; lia.
Qed.

Section Join34.
Context {rc : runConstT}.
Variable RESV : list (Z*Z).
Variable zstepS : N -> MDS Z.
Variable kd : zstrm -> deflate_state -> MDS unit.
Variable ki : zstrm -> inflate_state -> MDS unit.
Variable kg : GzStateS.gzst -> MDS unit.
Variable sd : zt -> Z -> zstrm -> deflate_state -> list Z.
Variable si : zt -> Z -> zstrm -> inflate_state -> list Z.
Variable sg : zt -> Z -> GzStateS.gzst -> list Z.
Variable sf : zt -> Z -> list Z.
Variable librep : mem -> DS -> list Z -> list (AsanCtrl.aptr * Z * Z) -> list (AsanCtrl.aptr * Z * Z) -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : AMalloc_iface.AMallocIface.
Local Notation CI := (AMalloc_iface.aci AI).
Local Notation inb L a := (exists b, In b L /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
  (forall a, 0<=a<2^64 -> (inb LBL a \/ inb (A_minvA.lib_arenaA LA) a \/ A_DSLC_LO<=a<A_DSLC_HI \/
   (exists x, (inb LBL x \/ inb (A_minvA.lib_arenaA LA) x) /\ a=shadow_of x)) ->
   m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a)<>None -> wview psegsAS m' (Mem.wa a)<>None)) ->
  A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d'=d_h d -> d_t d'=d_t d ->
  d_blocks d'=d_blocks d -> d_arena d'=d_arena d -> librep m d' ps LA LBL.
Hypothesis GS_FRAME : forall m m', glob_shzSA m -> (forall a, ABase.in_ranges CI a ->
  m' (Mem.wa (shadow_of a))=m (Mem.wa (shadow_of a)) /\ (wview psegsAS m (Mem.wa (shadow_of a))<>None ->
  wview psegsAS m' (Mem.wa (shadow_of a))<>None)) -> glob_shzSA m'.
Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv<=RSTDOUT /\ RSTDOUT+232<=snd iv.
Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv<=RSTDOUT_BUF /\ RSTDOUT_BUF+1024<=snd iv.
Hypothesis KINDS : LawsGlueA.LR_KINDS_lawA librep hp.
Hypothesis HP_NZ : forall o pv, hp (Some o) pv -> 0 < pv.
Hypothesis Z34SA : zstepS 34%N = @SysArmsS.op_fd_close PStateA AsanCtrl.aptr psa_so set_so_psa.

Definition sa34_hit_cont : Prop :=
  forall F FB R0 R (d d1 : DS) s c m0 m1 lo mid sv i e pfd r err sy
    (y1 t0 t1 t2 y11 y12 y13 y14 y15 y16 y17 s7 s8 s9 s10 t3 t4 t5 t6 : word) FR fc,
  let C := arm_ctxA F FB in let p := nthN i (pws c) 0 in let fd := h_n e in
  let d2 := sd_t d1 (zt_set_errno (zt_set_sys (d_t d1) sy) err) in
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> ABase.ablk FB (FB+AFake_iface.fk_fsize SA_DS_FKC) ->
  fpA F R0 -> fpA F R -> AFpZone.fpk (ac_L F) R0 R ->
  dinv d -> arm_roomA d -> d_nbits d=0 -> gz_roomSA d ->
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX -> SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) ->
  d1=sd_pc d (pc1 d) -> (i<16)%N -> e=nthN i (d_h d) h_empty -> h_kind e=K_FD -> h_p e=Some (ZO_fd pfd) ->
  e=nthN i (d_h d1) h_empty -> pws (set_pc c (pc1 d))=pws c ->
  hp (Some (ZO_fd pfd)) p -> 0<p<2^64 -> SysState.sysm_close (zt_sys (d_t d1)) 0 fd=(r,err,sy) ->
  MemInvAc librep hp AI C R d1 s m1 (set_pc c (pc1 d)) ->
  rw_cells psegsAS m1 (ac_s1 F+112) [C8 (wz fd)] ->
  length sv=13%nat -> dframeA F FB lo mid sv m1 -> dfkA FB m1 -> presFA AI C (winArmSA F FB) m0 m1 -> frm0 fc ->
  ImplA.implMDA R (bindD (znote psa_so set_so_psa (close_line34SA fd r (if r =? 0 then 0 else err)))
    (fun _ => DslPrimD.ret (if r =? 0 then DslState.DSL_OK else DslState.DSL_LIBERR)) (sd_h d2 (forget_fd pfd (d_h d2)))) s
    (fun a s' R' ms => AFpZone.fpk (ac_L F) R0 R' /\ arm_postSA librep hp AI F FB 34 d m0 sv (wz (ac_gp F)) (wz RATP_A) a s' R' ms)
    (MS (arm_regsSA F FB (wz 2) y1 (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz p) y11 y12 y13 y14 y15 y16 y17
      (wz FB) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6) FR (wz A34_HGET) fc None m1 (seg_rom psegsAS)).

Local Lemma sa34_row d s : SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  z_stepS (amallocD RESV) psa_so set_so_psa zstepS kd ki kg 34%N d s =
    (@SysArmsS.op_fd_close PStateA AsanCtrl.aptr psa_so set_so_psa) d s.
Proof.
  intros CAP. unfold z_stepS. change (34 =? 27)%N with false. change (28 <=? 34)%N with true.
  cbv beta iota zeta delta [bindD DslPrimD.tget pureD mret mbind ITree.ebind ITree.bind fst snd].
  rewrite (proj2 (Z.ltb_ge _ _) CAP), Z34SA. reflexivity.
Qed.

Lemma sa34_join : sa34_hit_cont -> arm_stmtSA RESV zstepS kd ki kg sd si sg sf librep hp AI 34%N.
Proof.
  intros HIT F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
    OK SP FBK FP [c MC] LSV DF DK DIN ROOM NB RES -> -> FC CAP GZ.
  destruct (CAP ltac:(lia)) as [BOUND ABS]. destruct (ArmFrameKitSA.arm_site_ofSA F FB OK FBK) as (SITE & _).
  assert (SF : fpA (arm_ctxA F FB) RNG) by exact FP.
  pose proof MC as (LA & LBL & ev & VAT0 & REL & WF & _ & _ & _ & LR & _).
  assert (ST : stk psegsAS m (ac_lo F) (ac_sp F)) by (unfold MemInvAc in MC; destruct MC as (? & ? & ? & H); tauto).
  assert (MI : mem_inv psegsAS m) by (unfold MemInvAc in MC; destruct MC as (? & ? & ? & H); tauto).
  destruct (sa34_entry_old F m OK SP ST) as [old OLD].
  pose proof OK as (_ & LOW & ROOM0 & TOP & AB & _ & _ & ALTOP & _). pose proof (@ATOP_lo rc) as AT.
  pose proof SP as SP0. unfold SA_DS_FRAME in SP0. unfold ARM_STACK_A in ROOM0.
  assert (RANGE : rng RNG (ac_s1 F+112) 8) by (eapply rng_sub; [exact (proj1 FP)|lia|lia]).
  cbn [dtD_step DslZlibDSA.zlib_targetSA zlib_targetS zlib_targetS_e]. unfold ImplA.implMDA.
  rewrite (sa34_row d s BOUND).
  eapply D_DISPATCH_proofSA.implMDA_evtFSA with (s:=s)
    (c:=(@SysArmsS.op_fd_close PStateA AsanCtrl.aptr psa_so set_so_psa) d)
    (Q:=fun r s' R ms => AFpZone.fpk (ac_L F) RNG R /\ arm_postSA librep hp AI F FB 34 d m sv (wz (ac_gp F)) (wz RATP_A) r s' R ms)
    (P:=ImplA.implMDA RNG ((@SysArmsS.op_fd_close PStateA AsanCtrl.aptr psa_so set_so_psa) d) s
      (fun r s' R ms => AFpZone.fpk (ac_L F) RNG R /\ arm_postSA librep hp AI F FB 34 d m sv (wz (ac_gp F)) (wz RATP_A) r s' R ms)); [|auto].
  unfold arm_regsSA. eapply sa34_entry; [lia|lia|exact RANGE|exact OLD|exact MI|].
  intros mE ZERO MU WM MI'. apply evtF_done.
  destruct (sa34_entry_close librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d s m c lo mid sv mE
    OK SP FBK MC LSV DF DK MU WM MI') as (MCE & (midE & DFE) & DKE & PE).
  pose proof (sa34_hget_at_real_cell librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF KINDS HP_NZ
    (arm_ctxA F FB) RNG d s mE c (wz A34_HGET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
    a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) (wz FB) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6 FR fc
    SITE SP SF MCE (proj2 ROOM) ZERO) as HG.
  unfold SysArmsS.op_fd_close. eapply KillKeepSA.implMDA_bindDS; [exact HG|].
  intros w d1 s1 R ms [FK POST]. destruct POST as (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m1 & -> & -> & E & MC1 & PR & VAL & HM & HW & _).
  cbn [fst snd] in E, MC1, PR, VAL |- *.
  rewrite (ret_pc_even A34_HGET) by (vm_compute; repeat split; congruence).
  destruct (sa34_hget_frames librep hp AI F FB RNG d s mE c lo midE sv m1 OK SP FBK MCE LSV DFE DKE HM HW)
    as ((mid1 & DF1) & DK1 & P1).
  assert (PT : presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1) by (eapply ASpPresSA.presFA_trans; eassumption).
  destruct w as [[i e]|].
  - destruct VAL as (RI & EE & KIND & NONNULL & HP & POS & CELL).
    assert (IN : In e (d_h d)). { rewrite EE, KitFacts.nthN_nth. apply nth_In. rewrite (vw_h_len d WF); lia. }
    destruct (KINDS m d (pws c) LA LBL e LR IN) as (_ & _ & _ & _ & _ & _ & _ & LAW).
    destruct (proj1 LAW KIND) as [pfd EP]. rewrite EP in HP |- *.
    assert (EE1 : e=nthN i (d_h d1) h_empty) by (rewrite E; exact EE).
    destruct (SysState.sysm_close (zt_sys (d_t d1)) 0 (h_n e)) as [[r err] sy] eqn:CLOSE.
    pose proof (AFpZoneSA.fpA_fpk_minvc AI librep hp (arm_ctxA F FB) RNG R RNG d s mE c SITE MCE FK SF) as FP1.
    specialize (HIT F FB RNG R d d1 s c m m1 lo mid1 sv i e pfd r err sy y1 t0 t1 t2 y11 y12 y13 y14 y15 y16 y17
      s7 s8 s9 s10 t3 t4 t5 t6 FR fc OK SP FBK FP FP1 FK DIN ROOM NB GZ BOUND ABS E RI EE KIND EP EE1 eq_refl HP
      ltac:(cbn [fst] in PR; lia) CLOSE MC1 CELL LSV DF1 DK1 PT FC).
    unfold ImplA.implMDA in HIT |- *. cbv beta iota zeta delta [DslPrimD.tget DslPrimD.tput DslPrimD.modify pureD modifyD bindD mbind mret ITree.ebind ITree.bind fst snd].
    rewrite CLOSE. exact HIT.
  - apply KillKeepSA.implMDA_retDS. apply sa34_skip. apply evtF_done. split; [exact FK|].
    eapply (ArmFrameKitSA.arm_exitSA librep hp AI F FB 34%N d d1 m m1 sv (wz (ac_gp F)) (wz RATP_A)
      2 s R lo mid1 y1 t0 t1 t2 (wz 0) y11 y12 y13 y14 y15 y16 y17 (wz FB) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6 FR fc);
      [exact FC|lia|eexists; exact MC1|exact DF1|exact DK1|exact PT|].
    rewrite E. apply sa34_skip_frame. exact (proj1 (proj1 ROOM)).
Qed.
End Join34.
