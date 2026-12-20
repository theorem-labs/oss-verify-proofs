(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState FP Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA SASpFrame ArmStmtSA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA GzRdOpsKSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzBoundS GzipBufferedUngetc GzipUngetcOperation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipUngetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof SA_A42_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcDriverA GzipUngetcFinishA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel GzReadM GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcCallerA GzipUngetcCallA GzipUngetcFiledA GzUngetcWalkA
  GzUngetcCutsA DirectRepresentationA GzipUngetcSlideCallA.
Import ListNotations.
Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.

Local Notation ret := (wz SA_A42_walk.SA42_RET_UNG).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.

Section Buffered.
Context {rc:runConstT} (resv:list (Z*Z)).
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:dstate AsanCtrl.aptr zt zobj) (s:PStateA) (m:word->option byte)
    (c:vmc) (sv:list word) (idx:N) (e:DslState.handle zobj) (g:gzst) (p ch:Z).
Local Notation saved low s8 s9 s10 s11 := (GzUngetcWalkA.gzua_frame0 low ret (wz (ac_sp F)) (wz (ac_s1 F))
   (wz FB) (wz (ShadowA.shadow_of FB)) (wz (V_A F)) (wz (FB+224)) (wz p) (wz ch) s8 s9 s10 s11).

Theorem all low (s8 s9 s10 s11 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6:word) fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d -> d_alloc_n d+ARM_TICKS_MAX<2^31 ->
  frm0 fc -> 0<=ch<=256 -> ShadowGzipHandle.source d c idx e g p -> 1<=d_steps d ->
  GzBoundS.gz_runU (d_steps d-1) g -> H.aresv_ok (ac_L F) resv ->
  (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  GzipBufferedUngetc.initialized g ->
  rw_cells image m (ac_s1 F-192) (saved low s8 s9 s10 s11) -> rw_cells image m (ac_s1 F-112) [C8 (wz (p+120))] ->
  impl R (GzipUngetcSiteA.push resv ch g d) s (GzipUngetcSiteA.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10 s11)
    (MS (mkR ra (wz (ac_s1 F-192)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz ch) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
       (wz ShadowA.SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6)
      fr (wz GzUngetcCutsA.GZUA_SEEKT) fc None m (seg_rom image)).
Proof.
  intros ok stack block len fp mem frame fake inv cursor room frm width src steps run reserved kit ready saved0 spill.
  pose proof src as (pos & slot & number & kind & payload & selected & ptr).
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
  pose proof (GzipGetcCallerA.ready resv F FB R d s m c la lib ret fc 192 GzRdOpsP.GZUNGETC_TICKS_W
    ok stack fp opened inv ltac:(unfold ARM_STACK_A,SA_DS_FRAME;lia)
    ltac:(unfold GzRdOpsP.GZUNGETC_TICKS_W,ARM_TICKS_MAX in *;lia) frm ltac:(vm_compute;reflexivity) reserved kit) as (pre & _).
  pose proof hand as ((rep & read & _) & owned).
  pose proof ready as (mode & again & _ & size & _).
  destruct (read mode) as (rhinv & wide & ui & wb & copy).
  pose proof (di_wf _ inv) as wf. pose proof (vw_steps _ wf). pose proof (vw_budget _ wf). pose proof (vw_step_max _ wf).
  assert (small:GzBoundS.gz_bndU g) by (apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[unfold GzBoundS.GZ_STEPS_MAX;lia|exact run]).
  assert (call_inv:GzRdOpsKSA.rdo_hpreKA g).
  { split;[exact rhinv|]. split;[exact (conj wb (conj wide ui))|].
    split;[eapply DirectRepresentationA.message;exact rep|]. split;[exact copy|].
    split;[intros;left;exact again|]. split;[intros;lia|exact small]. }
  assert (owned':GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (d_blocks d) lib) g ((ac_lb F++la)++lib)).
  { destruct owned as (ids & all & apart). split;[exact ids|]. split;[|exact apart].
    intros b listed. destruct (all b listed) as (k & member & inside). exists k;split;[exact member|apply in_or_app;now right]. }
  pose proof ok as (_ & floor & deep & high & top & _). pose proof (@ATOP_lo rc) as lower.
  assert (lit:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply unsigned_lit;unfold ATOP_MIN in lower;unfold ARM_STACK_A,SA_DS_FRAME in *;lia).
  assert (saved':rw_cells image m (bv_unsigned (wz (ac_s1 F)) + -192) (saved low s8 s9 s10 s11)).
  { rewrite lit;replace (ac_s1 F + -192) with (ac_s1 F-192) by lia;exact saved0. }
  assert (spill':rw_cells image m (bv_unsigned (wz (ac_s1 F)) + -112) [C8 (wz (p+120))]).
  { rewrite lit;replace (ac_s1 F + -112) with (ac_s1 F-112) by lia;exact spill. }
  pose proof (GzipUngetcSlideCallA.buffered resv 192 (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
     (ac_lo F) (ac_ab F) g ch p (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL low ret (wz (ac_s1 F)) (wz (ac_gp F))
     (wz RATP_A) (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (ShadowA.shadow_of FB)) (wz (V_A F)) (wz (FB+224))
     (wz p) (wz ch) s8 s9 s10 s11 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6 fr fc
     ltac:(lia) (proj1 pos) ltac:(lia) pre rep owned' call_inv ready saved' spill') as physical.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA,GzipUngetcSiteA.push in *.
  rewrite GzipUngetcOperation.lifted in physical |- * by exact ready.
  unfold GzipBufferedUngetc.result in physical |- *;rewrite (proj2 (Z.ltb_ge ch 0) ltac:(lia)) in physical |- *.
  set (out:=GzipBufferedUngetc.pushed ch g) in *.
  rewrite lit in physical. replace (ac_s1 F + -192) with (ac_s1 F-192) in physical by lia.
  apply ITreeAU2.implF_ret_ok. eapply ExecF.evtF_mono;[exact physical|].
  intros ms (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & mm & -> & post & lkeep & hpost & _).
  replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity).
  eapply (GzipUngetcFiledA.all F FB R d s m mm c la lib sv idx e p g ch 192 fc ret);
    try solve [eassumption|unfold ARM_STACK_A,SA_DS_FRAME;lia].
  destruct run as (bounds & sum). split;[exact bounds|].
  unfold GzBoundS.GZ_STEP in sum |- *;lia.
Qed.
Theorem caller low (s8 s9 s10 s11 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6:word) fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d -> d_alloc_n d+ARM_TICKS_MAX<2^31 ->
  frm0 fc -> 0<=ch<=256 -> ShadowGzipHandle.source d c idx e g p -> 1<=d_steps d ->
  GzBoundS.gz_runU (d_steps d-1) g -> H.aresv_ok (ac_L F) resv ->
  (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  GzipBufferedUngetc.initialized g -> (0<gz_have g -> 0<gz_next g) ->
  rw_cells image m (ac_s1 F-192) (saved low s8 s9 s10 s11) -> rw_cells image m (ac_s1 F-112) [C8 (wz (p+120))] ->
  impl R (GzipUngetcSiteA.push resv ch g d) s (GzipUngetcSiteA.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10 s11)
    (MS (mkR ra (wz (ac_s1 F-192)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz ch) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
       (wz ShadowA.SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6)
      fr (wz GzUngetcCutsA.GZUA_SEEKT) fc None m (seg_rom image)).
Proof.
  intros; eapply all; eassumption.
Qed.
Theorem dispatch R0 d0 m0 w d1 code low (s8 s9 s10 s11 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6:word) fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d -> d_alloc_n d+ARM_TICKS_MAX<2^31 ->
  frm0 fc -> 0<=ch<=256 -> ShadowGzipHandle.source d c idx e g p -> 1<=d_steps d ->
  GzBoundS.gz_runU (d_steps d-1) g -> H.aresv_ok (ac_L F) resv ->
  (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  GzipBufferedUngetc.initialized g -> (0<gz_have g -> 0<gz_next g) ->
  rw_cells image m (ac_s1 F-192) (saved low s8 s9 s10 s11) -> rw_cells image m (ac_s1 F-112) [C8 (wz (p+120))] ->
  ArmKitM1SA.hgetDA K_GZ d0=(w,d1) -> ArmKitM1SA.boundedDA 257 d1=(code,d) ->
  GzRdArmsS.gz_of w=Some (idx,DslState.h_n e,g) -> ch=Z.of_N code-1 ->
  GzipUngetcSiteA.FP.fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m -> ArmKitPA.mfSA 0 d0 d ->
  d_out_bytes d0+ARM_OUT_MAX<2^63 ->
  impl R (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io 42%N d0) s (GzipUngetcFinishA.post F FB R0 d0 m0 sv)
    (MS (mkR ra (wz (ac_s1 F-192)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz ch) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
       (wz ShadowA.SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6)
      fr (wz GzUngetcCutsA.GZUA_SEEKT) fc None m (seg_rom image)).
Proof.
  intros ok stack block len fp mem frame fake inv cursor room frm width src steps run reserved kit ready next saved0 spill
    lookup operand selected char extends kept ticks space.
  lazymatch goal with |- _ _ _ _ _ ?ms => change (impl R
    (bindD SA_A37_proof.mHG37 (fun h=>bindD (DslPrimD.dsl_bounded DslZlib.Lz 257) (GzipUngetcDriverA.body resv h)) d0)
    s (GzipUngetcFinishA.post F FB R0 d0 m0 sv) ms) end.
  eapply (SA_A37_proof.implMDA_run_bind37 R _ _ d0 (w,d1)).
  { intro sx;unfold SA_A37_proof.mHG37;rewrite ArmKitM1SA.dsl_hget_runA,lookup;reflexivity. }
  cbn [fst snd]. eapply (SA_A37_proof.implMDA_run_bind37 R _ _ d1 (code,d)).
  { intro sx;rewrite ArmKitM1SA.dsl_bounded_runA,operand;reflexivity. }
  cbn [fst snd]. unfold GzipUngetcDriverA.body;rewrite selected,<-char.
  eapply SA_A37_proof.implMDA_bindD37.
  { eapply caller;eassumption. }
  intros [r out] dx sx Rx ms returned. pose proof src as (pos & slot & _).
  eapply (GzipUngetcFinishA.receipt F FB R0 d0 m0 sv R d m idx (DslState.h_n e) p ch s9 s10 s11);
    try solve [eassumption|lia].
  eapply FrameAlignment.A.arm_frame_aligned;exact mem.
Qed.
End Buffered.
