(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOpenContinuationAU DriverAstrOpenFrameAU DriverAstrOpenMachineAU DriverAstrRepAU GzipOpenArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_fr_RK KeepDefsSAU.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Arr Cells Mem AddrEval Step Walk MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require gzopen_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA AddrAUS GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA DriverRuntimeKitA DriverCloseSiteA ArmFrameKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenMachineAU GzipOpenCarryAU GzipOpenContinuationAU GzipOpenReportedAU
  GzipOpenOutcomeAU GzipOpenEffectsAU GzipOpenDriverAU GzipOpenReleaseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
Definition landing_pc (fd:bool) := AddrAUS.f_dsl_step+(if fd then 0x31b0 else 0x0760).
Section OpenArm.
Context {rc:runConstT} (resv:list (Z*Z)) (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Context (F:actxA) (fb:Z) (R0 R:footprint) (d0 d:DS) (s:PStateA) (m0 m:mem) (c:vmc) (sv:list word) (cl:list cell)
   (la lbl:list (AsanCtrl.aptr*Z*Z)) (err:word) (ticks:Z) (mode:list Z).
#[local] Abbreviation zeroes := [Z_to_bv 8 0;Z_to_bv 8 0].
#[local] Abbreviation n := (GzipOpenEffectsAU.slot_n mode).
#[local] Abbreviation rw := (ZArmsD.gz_rw mode).
#[local] Abbreviation j fd := (GzipOpenReleaseAU.index fd).
#[local] Abbreviation regs := (arm_regsSAU F fb).
#[local] Abbreviation final k := (fun v st rng ms=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 rng /\ arm_postSAU DriverAstrRepAU.rep HP AI F fb k d0 m0 sv (wz (ac_gp F)) (wz RATP_A) v st rng ms).
#[local] Abbreviation original fd := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI F fb R d s m c sv (8*j fd) (j fd) cl zeroes).
#[local] Abbreviation bytes fd mx := (bytes_at psegsAUS mx (fb+8*j fd) (map (Z_to_bv 8) mode++[Z_to_bv 8 0])).
#[local] Abbreviation word_at fd mx := (rw_cells psegsAUS mx (ac_s1 F+GzipOpenOutcomeAU.rw_off fd) [C4 (wz rw)]).
Context (ok:actx_okA F) (stack:ac_sp F=ac_s1 F+SAU_DS_FRAME) (fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024)) (align:fb mod 64=0)
  (saves:length sv=13%nat) (size:cells_size cl=16%nat) (grown:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R) (before:presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m)
  (model:mfSA ticks d0 d) (room:arm_roomA d0) (bound:0<=ticks<=45) (di:dinv d) (kit:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m) (reserve:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv)
  (ml:zlength mode+1<=8) (chars:Forall (fun x=>0<x<256) mode)
  (inv:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI (arm_ctxA F fb) R d s m c la lbl err).
Lemma prepare fd count r p lbl' Rx dx sx mx :
  0<=count<=3 -> original fd -> bytes fd m -> word_at fd m ->
  GzipOpenDriverAU.returned r (arm_ctxA F fb) Rx dx sx mx c la lbl' p n ->
  GzipOpenEffectsAU.result d dx r count n s sx -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx -> fpA F Rx ->
  presFA AI (arm_ctxA F fb) (fun _=>False) m mx -> (forall x,ac_s1 F<=x<2^47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m mx x) ->
  exists nb, GzipOpenCarryAU.pointer r p /\ (match r with None=>True|Some g=>gzopen_siteOSU_proof.opened_shapeG g end) /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA (GzipOpenCarryAU.view r n p nb) HP AI F fb Rx dx sx mx c sv (8*j fd) (j fd) cl zeroes /\
    bytes fd mx /\ word_at fd mx /\ mfSA (ticks+count) d0 dx /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 Rx /\
    presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 mx /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx.
Proof. intros; eapply GzipOpenArmAU.prepare; eassumption. Qed.
Context (t0 t1 t2 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32) (frm:frm0 fc)
  (vm_reg:GzipOpenReportedAU.vm_register F s11).
#[local] Abbreviation shadow fd := (GzOpenSAU.str_shA R m (fb+8*j fd) (Z.of_nat (length (mode++[0]))) (Z.of_nat (length (mode++[0])))).
#[local] Abbreviation fixed20 := (wz fb).
Lemma pathname pid base capacity path ptr x21 s8 :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA DriverAstrRepAU.rep HP AI F fb R d s m c sv 768 96 cl zeroes -> bytes false m -> word_at false m -> shadow false ->
  GzOpenSAU.gz_open_unwA (ac_L F) m (wz (ac_s1 F)) (wz (ac_sp F)) -> In (pid,base,capacity) la -> base<=ptr ->
  ptr+zlength path+1<=base+capacity -> bytes_at psegsAUS m ptr (map (Z_to_bv 8) path++[Z_to_bv 8 0]) ->
  Forall (fun x=>0<x<256) path -> zlength path<=GzPathS.GZ_PATH_MAX ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (bindD (GzOpenSAU.gz_open_zA resv path (-1) mode) (GzipOpenContinuationAU.path_tail resv path mode rw) d) s (final 35%N)
    (MS (regs x21 (wz (landing_pc false)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz ptr) (wz (fb+768)) a2 a3 a4 a5 a6 a7
      (wz ptr) (wz (fb+768)) s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gzopen) fc None m (seg_rom psegsAUS)).
Proof.
  intros slot bs word shade unw member low high pathbytes pathchars limit.
  apply DriverAstrRepAU.slot in slot as [slot valid]. pose proof slot as (fp & _). pose proof room as ((_ & space & _) & _). pose proof (mf_alloc_nA _ _ _ model).
  assert (cap:d_alloc_n d+2<2^31) by (unfold ARM_TICKS_MAX in *;lia).
  unfold bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
  - eapply (DriverAstrOpenMachineAU.pathname resv F fb R d s m c la lbl err mode (fb+768) (wz (landing_pc false)) (wz (ac_s1 F)) (wz fb)
      (wz (shadow_of fb)) fixed20 x21 (wz ptr) (wz (fb+768)) s8 s9 s10 s11 fr fc ok stack fake align fp inv di reserve ltac:(vm_compute;reflexivity) frm kit).
    all: first [eassumption|solve [rewrite map_app;exact bs]|rewrite length_app,Nat2Z.inj_add;unfold zlength in ml;cbn;lia|lia].
  - intros [r dx] sx Rx ms (p & mx & labels & fr' & fc' & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
      -> & ret & eff & grow & fp' & pres & keep & frm' & di' & extra & retained).
    destruct (prepare false 2 r p labels Rx dx sx mx ltac:(lia) slot bs word ret eff grow fp' pres keep)
      as (nb & ptr_ok & shape & scoped & modebytes & rw_word & frame & ranges & kept & rt).
    assert (buffer:KeepDefsSAU.astr_okSAU mx) by (eapply SAU_fr_RK.astr_ok_keepSAU; [exact retained|exact valid]).
    apply DriverAstrOpenFrameAU.slot in scoped; [|exact buffer].
    replace (ret_pc (wz (landing_pc false))) with (wz (landing_pc false)) by (apply bv_eq;vm_compute;reflexivity).
    eapply (DriverAstrOpenContinuationAU.pathname resv native F fb R0 Rx d0 dx sx m0 mx c sv cl (ticks+2) mode rw n p r nb);
      first [eassumption|exact (SU_A35_proof.gz_rw_range35 mode)|unfold GzipOpenEffectsAU.slot_n;reflexivity|unfold GzPathS.GZ_PATH_MAX in *;lia].
Qed.
Lemma descriptor src fd old7 :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA DriverAstrRepAU.rep HP AI F fb R d s m c sv 800 100 cl zeroes -> bytes true m -> word_at true m -> shadow true -> (src<4)%N -> -2^31<=fd<2^31 -> bv_signed (wz fd)=fd ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (bindD (GzOpenSAU.gzdopen_zA resv fd mode) (GzipOpenContinuationAU.fd_tail resv src fd mode rw) d) s (final 36%N)
    (MS (regs (wz (Z.of_N src)) (wz (landing_pc true)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz fd) (wz (fb+800)) a2 a3 a4 a5 a6 a7
      (wz fd) old7 (wz (fb+800)) s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gzdopen) fc None m (seg_rom psegsAUS)).
Proof.
  intros slot bs word shade small limits signed. apply DriverAstrRepAU.slot in slot as [slot valid]. pose proof slot as (fp & _).
  pose proof room as ((_ & space & _) & _). pose proof (mf_alloc_nA _ _ _ model).
  assert (cap:d_alloc_n d+3<2^31) by (unfold ARM_TICKS_MAX in *;lia).
  unfold bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
  - eapply (DriverAstrOpenMachineAU.descriptor resv F fb R d s m c la lbl err mode (fb+800) (wz (landing_pc true)) (wz (ac_s1 F)) (wz fb)
      (wz (shadow_of fb)) fixed20 (wz (Z.of_N src)) (wz fd) old7 (wz (fb+800)) s9 s10 s11 fr fc ok stack fake align fp inv di reserve ltac:(vm_compute;reflexivity) frm kit).
    all: first [eassumption|solve [rewrite map_app;exact bs]|rewrite length_app,Nat2Z.inj_add;unfold zlength in ml;cbn;lia|lia].
  - intros [r dx] sx Rx ms (p & mx & labels & fr' & fc' & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
      -> & ret & eff & grow & fp' & pres & keep & frm' & di' & retained).
    destruct (prepare true 3 r p labels Rx dx sx mx ltac:(lia) slot bs word ret eff grow fp' pres keep)
      as (nb & ptr_ok & shape & scoped & modebytes & rw_word & frame & ranges & kept & rt).
    assert (buffer:KeepDefsSAU.astr_okSAU mx) by (eapply SAU_fr_RK.astr_ok_keepSAU; [exact retained|exact valid]).
    apply DriverAstrOpenFrameAU.slot in scoped; [|exact buffer].
    replace (ret_pc (wz (landing_pc true))) with (wz (landing_pc true)) by (apply bv_eq;vm_compute;reflexivity).
    eapply (DriverAstrOpenContinuationAU.descriptor resv native F fb R0 Rx d0 dx sx m0 mx c sv cl (ticks+3) mode rw n p r nb);
      first [eassumption|exact (SU_A35_proof.gz_rw_range35 mode)|unfold GzipOpenEffectsAU.slot_n;reflexivity|lia].
Qed.
End OpenArm.
