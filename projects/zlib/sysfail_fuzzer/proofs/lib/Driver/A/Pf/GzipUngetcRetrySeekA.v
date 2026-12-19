(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchLayoutA GzipFetchIndexedA GzipUngetcLayoutInvokeA.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk FP RunConst ZBridge Frame Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcOperation GzRdOpsM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmGzLeafRetSA ArmReadKitSA DriverOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGzLiftSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipUngetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA GzipGetcCallerA GzErrorCallA
  GzipUngetcDriverA SA_A37_proof SA_A42_walk.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Module Site := GzipUngetcSiteA.
Module Walk := GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzBoundS GzipUngetcNoRoom GzipUngetcPosition.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcFrameA GzUngetcWalkA GzUngetcWalkLookA
  GzUngetcWalkChkA GzipUngetcReadyWalkA GzUngetcCutsA GzipUngetcBufferedSiteA GzipUngetcNegativeA GzipUngetcModeA GzipUngetcCallA GzipUngetcRoomModelA GzUngetcWalkSeekA GzUngetcWalkMainA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA.
Module Driver := GzipUngetcDriverA.
Module Checks := SA_A37_proof.
Local Notation kept F FB := (presFA AI (arm_ctxA F FB) (winArmSA F FB)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcClearDispatchA GzipGetcInvokeA.
Local Notation ret := (wz SA_A42_walk.SA42_RET_UNG).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS SysCellsP GzReadSkipW GzReadReadW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcAgainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcContinuation GzUngetcRunS GzErrorRun GzReadM GzRdSFuel GzErrorS ZHooksS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzOpenSA GzLiftSeqA ZliftTblA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcServiceSiteA GzipUngetcDiagnosticFrameA GzipGetcIdleA.
Module Service := GzipUngetcServiceSiteA.
Module C := GzCallInstSA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcSeekActionA.
Module Seek := GzipUngetcSeekActionA.
Local Notation depth := Seek.depth.
Local Notation child := Seek.child.
Local Notation Qtop F := (wz (ac_s1 F)).
Local Notation thread := (wz RATP_A).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation slot_saves F FB p ch low s8 s9 s10 s11 := (GzUngetcWalkA.gzua_frame0 low ret (wz(ac_sp F)) (wz(ac_s1 F))
    (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(FB+224)) (wz p) (wz ch) s8 s9 s10 s11).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcSkipSetupA GzipUngetcSkipInvokeA GzSkipWalkA GzipGetsNativeFetchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsSkipTraceA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZtRepA GzReadSAW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
Local Notation rh := GzRhinvCA.gz_rhinvCA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcNativeFiledA GzipUngetcChainA.
Module File := GzipUngetcNativeFiledA.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Lemma clear_fuel g : sf (gz_error_m g 0 None None)=sf g.
Proof. unfold GzRdSFuel.GZ_RD_SFUEL;reflexivity. Qed.
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcRetryActionA GzipUngetcRetryFinishA GzipUngetcRetryReturnA GzipUngetcNestedSkipA GzipUngetcSeekRestA.
Module Retry := GzipUngetcRetryActionA.
Module Nested := GzipUngetcNestedSkipA.
Local Notation small := (192+GzStackDepthsSA.GZERROR_STACK_SA).
Definition return_depth g := if gz_skip g=?0 then small else depth.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation raw := (fun F FB R d s m c (_:list word) (_:N) (_:DslState.handle zobj) g p ch s9 s10 s11 =>
  File.returned_at (return_depth g) F FB R d s m c p g ch s9 s10 s11).
Lemma resumes : GzipFetchIndexedA.specification resv child -> Retry.resumed_to resv raw.
Proof.
  intros native F FB R d s m c sv idx e g p ch low s8 s9 s10 s11 fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds file absent reserved kit active limit valid lower geo foot original spill0 h dx sx Rx last state.
  assert (cleared:h=gz_error_m g 0 None None).
  { destruct state as (la & lib & libx & fc0 & fcx & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & mm & _ & same & _);exact same. }
  unfold return_depth. destruct (gz_skip g=?0) eqn:test.
  { apply Z.eqb_eq in test. eapply (GzipUngetcRetryFinishA.settled resv F FB R d s m c sv idx e g p ch low s8 s9 s10 s11 fc);try eassumption.
    split;[exact state|subst h;exact test]. }
  apply Z.eqb_neq in test.
  destruct state as (la & lib & libx & fc0 & fcx & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & mm & -> & _ & count & schedule & config & system & errno & opened & before & hand & slots & error & shadow & outer & keeps & listed & lookup & pin & live).
  pose proof active as (mode & conditions & bypass & again).
  assert (hmode:gz_mode h=GZ_READ) by (subst h;exact mode).
  destruct (Service.read_fields F FB R d s m c idx e g p memory inv src mode)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & range_size & _ & range_skip).
  assert (skip:0<gz_skip h<2^63) by (subst h;change (0<gz_skip g<2^63);lia).
  assert (size:0<gz_size h).
  { subst h;change (0<gz_size g). destruct (Z.eq_dec (gz_size g) 0) as [cold|];[destruct (proj2 conditions cold);congruence|lia]. }
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (Laws.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as law.
  assert (errno0:ZtInvU.ZT_ERRNO_RANGE d) by (destruct law as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last);exact last).
  assert (sc:C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold M.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sc) as wf.
  assert (files:GzReadSAW2.rd_f2sA h dx).
  { split;[|split;[now rewrite system|unfold ZtInvU.ZT_ERRNO_RANGE in *;now rewrite errno]].
    unfold GzReadSAW2.rd_f2A;rewrite system;subst h;intros desc.
    unfold SysState.sysm_file_size in file;now rewrite (proj1 absent (gz_fd g) desc) in file. }
  pose proof (di_wf _ inv) as state_wf. pose proof (vw_steps _ state_wf);pose proof (vw_budget _ state_wf);pose proof (vw_step_max _ state_wf).
  assert (bounded:GzBoundS.gz_bndU h).
  { subst h;change (GzBoundS.gz_bndU g);eapply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[unfold GzBoundS.GZ_STEPS_MAX;lia|exact bounds]. }
  pose proof (proj2 before) as (_ & _ & _ & original_frm & _).
  destruct (GzipGetcCallerA.ready resv F FB R d s m c la lib ret fc0 depth 0 ok top fp opened inv
    ltac:(unfold Seek.depth,ARM_STACK_A,SA_DS_FRAME;lia) ltac:(unfold ARM_TICKS_MAX in *;lia) original_frm eq_refl reserved kit) as [long _].
  assert (word:bv_unsigned (Qtop F)=ac_s1 F) by (apply unsigned_lit;lia).
  assert (aligned:(bv_unsigned (Qtop F)-small) mod 8=0).
  { rewrite word. pose proof (proj1 (proj2 geo)) as alignment. apply Z.mod_divide in alignment;[|lia].
    destruct alignment as [k eqn]. apply Z.mod_divide;[lia|]. unfold GzStackDepthsSA.GZERROR_STACK_SA;exists (2*k-4120);lia. }
  destruct (GzipUngetcChainA.after_clear resv depth small 0 0 (ac_L F) R Rx m mm s sx d dx (ac_lb F++la)
    lib libx (win F FB) ret (Qtop F) fc0 fcx (ac_lo F) (ac_ab F) p g h ltac:(unfold Seek.depth,ARM_STACK_A,SA_DS_FRAME,GzStackDepthsSA.GZERROR_STACK_SA;lia)
    aligned eq_refl long pin hand outer keeps listed cleared schedule config count ltac:(unfold ARM_TICKS_MAX,GzRdOpsP.GZUNGETC_TICKS_W in *;lia)) as (history & current & pinned).
  pose proof (proj1 outer) as (growth & checked & whole & _);rewrite word in whole.
  assert (below:stk psegsAS mm (ac_lo F) (ac_s1 F + -192)) by
    (apply (proj1 (stk_split psegsAS mm _ (ac_s1 F + -192) _ whole ltac:(pose proof (proj1 geo);lia)))).
  assert (image:ExecF.rng Rx AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo)).
  { eapply Zone.rng_fpk;[exact growth|exact (proj1 foot)|apply Zone.zapart_img;vm_compute;discriminate]. }
  destruct (File.access _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p h (proj1 (proj1 src)) outer live) as (hblock & hfp & cell).
  assert (foot1:GzRdOpsNrLeafPfA.nrl_fpA Rx 192 (ac_s1 F)).
  { split;[exact image|]. eapply Zone.rng_fpk;[exact growth|exact (proj2 foot)|apply Zone.zapart_atop;pose proof (proj1 geo);
    destruct (proj1 before) as (_ & _ & _ & _ & _ & _ & _ & _ & floor & _);change (ATOP+4096<=ac_lo F) in floor;lia]. }
  assert (samefuel:sf h=sf g) by (subst h;apply clear_fuel).
  apply SA_A37_proof.implMDA_prefix37. eapply GzUngetcWalkSeekA.gzua_seekt with (sk:=gz_skip h);
    [exact (proj1 (proj1 src))|lia|exact checked|exact image|exact hblock|exact hfp|exact cell|intros;lia|].
  intros _. apply ExecF.evtF_done. rewrite <-samefuel.
  eapply (Nested.enter resv F FB la R s m d c lib g fc0 p ch low s8 s9 s10 s11 Rx mm sx dx libx h fcx (Service.link Service.Retry));
    try solve [eassumption|exact (GzipFetchIndexedA.driver F FB ok block)|exact eq_refl|exact (proj1 src)|exact (proj1 skip)|lia].
  - subst h;apply Z.le_refl.
  - unfold ARM_TICKS_MAX,GzRdOpsP.GZUNGETC_TICKS_W in *;lia.
  - subst h;apply GzipGetcInvokeA.clear;exact conditions.
Qed.
Theorem call : GzipFetchIndexedA.specification resv child -> Service.entry resv Service.Retry.
Proof.
  intros native F FB R d s m c sv idx e g p ch low t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds file absent reserved kit active limit valid lower geo foot original spill0.
  eapply (File.run_at (return_depth g) _ resv F FB R d s m c sv idx e g p ch s9 s10 s11);try solve [eassumption|exact (proj1 active)].
  eapply (Retry.call_to resv raw (resumes native) F FB R d s m c sv idx e g p ch low t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc);eassumption.
Unshelve. unfold return_depth;destruct (gz_skip g=?0);unfold Seek.depth,File.depth,ARM_STACK_A,SA_DS_FRAME,GzStackDepthsSA.GZERROR_STACK_SA;lia.
Qed.
End Driver.
