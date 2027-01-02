(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLayoutAU GzipFetchIndexedAU GzipSkipLayoutEntryAU.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval MState Walk FP RunConst ZBridge Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A42_walk GzRdOpsNrLeafPfAU GzipUngetcRoomReturnAU GzipGetcCallerAU GzipGetcInvokeAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzUngetcRunS GzBoundS GzRdSFuel GzReadM GzRunFacts GzStateBlkA LibBlkMapA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadSkipW GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAUW2 GzReadSAUW2C GzWriteSAU GzRepsCAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeSkipAU GzipGetsNativeFetchAU DriverAstrUngetcServiceSiteAU
  GzipRuntimePinAU GzipGetcIdleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame ZBridge.
Module Service := DriverAstrUngetcServiceSiteAU.
Module Native := GzipGetsNativeSkipAU.
Module C := GzCallInstSAU.
Module W := GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof GzGrowS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation Qtop F := (wz (ac_s1 F)).
Local Notation thread := (wz RATP_A).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Local Notation go := (Service.link Service.Seek).
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation program := gzgets_siteP_prefix.skl.
Local Notation time := GzRdOpsP.GZUNGETC_TICKS_W.
Local Notation slot_saves F FB low := (GzipUngetcRoomReturnAU.saves low ret (wz (ac_sp F)) (Qtop F)
  (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+224))).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcSkipRoom GzipUngetcTail GzipUngetcSeekModel GzipUngetcStoredModel GzipGetsSkipResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsFetchFrameAU GzipUngetcChainAU GzipUngetcSeekActionAU.
Module Frame := GzipGetsFetchFrameAU.
Module Seek := GzipUngetcSeekActionAU.
Local Notation depth := Seek.depth.
Local Notation child := Seek.child.
Local Notation fp_of d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Lemma clear_fuel g : sf (gz_error_m g 0 None None)=sf g.
Proof. unfold GzRdSFuel.GZ_RD_SFUEL;reflexivity. Qed.
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcNativeFiledAU GzipUngetcStoreAU GzipUngetcSeekReturnAU GzipUngetcBufferedFiledAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module File := GzipUngetcNativeFiledAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFreadInertAU DriverAstrUngetcRoomSiteAU DriverAstrRepAU BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcRetryActionAU GzipUngetcRetryFinishAU GzipUngetcRetryReturnAU GzipUngetcNestedSkipAU GzipUngetcSeekRestAU.
Module Retry := GzipUngetcRetryActionAU.
Module Nested := GzipUngetcNestedSkipAU.
Local Notation small := (64+GzStackDepthsSA.GZERROR_STACK_SA).
Definition return_depth g := if gz_skip g=?0 then small else depth.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation raw := (fun F FB R d s m c (_:list word) (_:N) (_:DslState.handle zobj) g p ch s9 s10 =>
  File.returned_at (return_depth g) F FB R d s m c p g ch s9 s10).
Lemma resumes : GzipSkipLayoutEntryAU.indexed resv child -> Retry.resumed_to resv raw.
Proof.
  intros native F FB R d s m c sv idx e g p ch low s8 s9 s10 fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds file reserved kit absent active limit valid lower geo foot original h dx sx Rx last state.
  assert (cleared:h=gz_error_m g 0 None None).
  { destruct state as (la & lib & libx & fc0 & fcx & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & mm & _ & same & _);exact same. }
  unfold return_depth. destruct (gz_skip g=?0) eqn:test.
  { apply Z.eqb_eq in test. eapply (GzipUngetcRetryFinishAU.settled resv F FB R d s m c sv idx e g p ch low s8 s9 s10 fc);try eassumption.
    split;[exact state|subst h;exact test]. }
  apply Z.eqb_neq in test.
  destruct state as (la & lib & libx & fc0 & fcx & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & mm & -> & _ & count & schedule & config & system & errno & opened & before & hand & slots & outer & keeps & listed & lookup & pin & live).
  pose proof active as (mode & conditions & bypass & again).
  pose proof (proj1 (proj2 (proj1 hand)) mode) as (read & _).
  assert (hmode:gz_mode h=GZ_READ) by (subst h;exact mode).
  pose proof (proj1 (proj2 (proj1 live)) hmode) as (rhx & wq & ui & wb & copy).
  pose proof (GzipGetcInvokeAU.msgok mm dx libx p h live) as msg.
  assert (read_inv:GzReadSkipW.INVW h) by exact (conj (conj rhx msg) (conj wb (conj wq ui))).
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) memory) as [plain _].
  destruct (GzipFreadInertAU.native_frame F FB R d s m c idx e g p ok top block fp plain inv src) as (_ & _ & _ & _ & _ & _ & apart & _).
  destruct (DriverAstrUngetcRoomSiteAU.read_fields F FB R d s m c idx e g p plain inv src mode)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & range_size & _ & range_skip).
  assert (skip:0<gz_skip h<2^63) by (subst h;change (0<gz_skip g<2^63);lia).
  assert (size:0<gz_size h).
  { subst h;change (0<gz_size g). destruct (Z.eq_dec (gz_size g) 0) as [cold|];[destruct (proj2 conditions cold);congruence|lia]. }
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (Laws.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as law.
  assert (errno0:ZtInvU.ZT_ERRNO_RANGE d) by (destruct law as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last);exact last).
  assert (sc:C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold M.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sc) as wf.
  assert (files:W.rd_f2sA h dx).
  { split;[|split;[now rewrite system|unfold ZtInvU.ZT_ERRNO_RANGE in *;now rewrite errno]].
    unfold W.rd_f2A;rewrite system;subst h;intros desc.
    unfold SysState.sysm_file_size in file;now rewrite (proj1 absent (gz_fd g) desc) in file. }
  pose proof (di_wf _ inv) as state_wf. pose proof (vw_steps _ state_wf);pose proof (vw_budget _ state_wf);pose proof (vw_step_max _ state_wf).
  assert (bounded:GzBoundS.gz_bndU h).
  { subst h;change (GzBoundS.gz_bndU g);eapply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[unfold GzBoundS.GZ_STEPS_MAX;lia|exact bounds]. }
  pose proof (proj2 before) as (_ & _ & _ & original_frm & _).
  destruct (GzipGetcCallerAU.ready resv F FB R d s m c la lib ret fc0 depth time ok top fp opened inv
    ltac:(unfold Seek.depth,ARM_STACK_A,SAU_DS_FRAME;lia) ltac:(unfold time,ARM_TICKS_MAX in *;lia) original_frm eq_refl reserved kit) as [long _].
  assert (word:bv_unsigned (Qtop F)=ac_s1 F) by (apply unsigned_lit;lia).
  assert (aligned:(bv_unsigned (Qtop F)-small) mod 8=0).
  { rewrite word. pose proof (proj1 (proj2 geo)) as alignment. apply Z.mod_divide in alignment;[|lia].
    destruct alignment as [k eqn]. apply Z.mod_divide;[lia|]. unfold GzStackDepthsSA.GZERROR_STACK_SA;exists (2*k-4104);lia. }
  destruct (GzipUngetcChainAU.after_clear resv depth small time time (ac_L F) R Rx m mm s sx d dx (ac_lb F++la)
    lib libx (win F FB) ret (Qtop F) fc0 fcx (ac_lo F) (ac_ab F) p g h ltac:(unfold Seek.depth,ARM_STACK_A,SAU_DS_FRAME,GzStackDepthsSA.GZERROR_STACK_SA;lia)
    aligned eq_refl long pin hand outer keeps listed cleared schedule config count ltac:(unfold ARM_TICKS_MAX,GzRdOpsP.GZUNGETC_TICKS_W in *;lia)) as (history & current & pinned).
  pose proof (proj1 outer) as (growth & checked & whole & _);rewrite word in whole.
  assert (below:stk psegsAUS mm (ac_lo F) (ac_s1 F + -64)) by
    (apply (proj1 (stk_split psegsAUS mm _ (ac_s1 F + -64) _ whole ltac:(pose proof (proj1 geo);lia)))).
  assert (image:ExecF.rng Rx AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
  { eapply Zone.rng_fpk;[exact growth|exact (proj1 foot)|apply Zone.zapart_img;vm_compute;discriminate]. }
  destruct (File.access _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p h (proj1 (proj1 src)) outer live) as (hblock & hfp & cell).
  assert (up:ATOP<=ac_s1 F-64) by (pose proof ok as (_ & floor & deep & _ & _ & _ & _ & atop & _);unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
  assert (samefuel:sf h=sf g) by (subst h;apply clear_fuel).
  eapply (GzipUngetcSeekRestAU.bind resv Rx fuel (sf g) ch h dx sx (Nested.returned resv F FB la R m d lib p g ch low s8 s9 s10));
    [exact (proj1 (proj2 files))|exact read_inv|lia| |].
  - apply BufferContractAU.implMDA_prefix37. eapply GzipUngetcRetryReturnAU.pending with (skipped:=gz_skip h);
      [exact (proj1 (proj1 src))|exact skip|exact checked|exact image|exact hblock|exact hfp|exact cell|].
    intros b1 b2;apply ExecF.evtF_done.
    eapply (Nested.run resv F FB la R m s d lib g fc0 Rx mm sx dx libx h fcx p ch low s8 s9 s10 (sf g));
      try solve [eassumption|exact (GzipFetchIndexedAU.driver F FB ok block)|exact (proj1 src)|exact (proj1 skip)|lia].
    + subst h;apply Z.le_refl.
    + subst h;apply GzipGetcInvokeAU.clear;exact conditions.
    + unfold time,ARM_TICKS_MAX,GzRdOpsP.GZUNGETC_TICKS_W in *;lia.
  - intros [code v] dy sy Ry my state.
    eapply (Nested.finish resv F FB la R m s d c lib g fc0 p ch low s8 s9 s10 code v dy sy Ry my);
      try eassumption;exact (proj1 src).
Qed.
Theorem call : GzipSkipLayoutEntryAU.indexed resv child -> Service.entry resv Service.Retry.
Proof.
  intros native F FB R d s m c sv idx e g p ch low t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds file reserved kit absent active limit valid lower geo foot original.
  eapply (File.run_at (return_depth g) _ resv F FB R d s m c sv idx e g p ch s9 s10);try solve [eassumption|exact (proj1 active)].
  eapply (Retry.call_to resv raw (resumes native) F FB R d s m c sv idx e g p ch low t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc);eassumption.
Unshelve. unfold return_depth;destruct (gz_skip g=?0);unfold Seek.depth,File.depth,ARM_STACK_A,SAU_DS_FRAME,GzStackDepthsSA.GZERROR_STACK_SA;lia.
Qed.
End Driver.
