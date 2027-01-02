(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressLocalReturnAU DriverAstrUncompressBuffersAU DriverAstrZlibCallerRecoveryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem MState Cells Step FP ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame RTlsA StackA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmLocalKitSA LibRepA ArmFrameEntSA DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require UncompressArmAU DriverAstrUncompressBuffersAU DriverAstrCompressLocalReturnAU DriverAstrZlibCallerRecoveryAU ZlibCallerBytesA ZlibCallerPreserveA ZlibCallerRoomA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientStmtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := UncompressArmAU.
Module C := CompressClientStmtAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Bytes := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ZlibCallerBytesA.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.

Section Return.
Context {rc:runConstT}.
Variable reservations:list (Z*Z).
Variables (F:actxA) (fb:Z) (R:footprint) (m:word->option byte).
Variables ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word.
Variables (cap dst:Z).
Lemma restore d0 d s c sv la lbl err log ticked rcv out written s' R' ms' :
  Arm.ctx02 reservations F fb sv -> Arm.room02 d0 8 d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m ->
  Opened.MemInvAo LR HP AI (arm_ctxA F fb) R d s m c la lbl err ->
  LK.arm_slotA LR HP AI F fb R d s m c sv 320 40 [C8 (wz cap)] [Z_to_bv 8 0] ->
  0<=cap<=16384 -> 0<dst<2^64 -> rw_cells segs m AddrAUS.d_sc_out [C8 (wz dst)] ->
  C.zc_postA_e AI ra (wz (ac_s1 F)) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (ac_L F) R d s (ac_lb F++la) lbl (ac_fk (arm_ctxA F fb)) m err
    (ZHooksS.has_deny log) (ac_lo F) dst cap (fb+320) 0 rcv out written 0 ticked s' R' ms' ->
  let final := ZHooksSFacts.zc_errno_fix log ticked in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m',
    ms' = MS (mkR ra (wz (ac_s1 F)) gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (ret_pc ra) fc None m' (seg_rom segs) /\ frm0 fc /\
    LK.arm_slotA LR HP AI F fb R' final s' m' c sv 320 40 [C8 (wz written)] [Z_to_bv 8 0] /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m' /\ presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m' /\
    Arm.room02 d0 32 final /\ rw_cells segs m' AddrAUS.d_sc_out [C8 (wz dst)] /\
    bytes_at segs m' dst (to_bytes out) /\ Forall (fun b=>0<=b<256) out /\
    -2^31<=rcv<2^31 /\ written=zlength out /\ 0<=written<=cap.
Proof.
  intros (ctx & top & fake & saves & reserved) room kit opened open_slot cap_bound dst_range dst_ptr post D.
  pose proof open_slot as (fp & initial & _).
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c initial) as aligned.
  destruct post as (grown & r0 & r1 & r2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & r3 & r4 & r5 & r6 & fr' & fc' & m' & junk & machine &
    round' & shape & ticks & heap' & stdout & aef & inv & runtime & errno & image_sh & stack & stack_sh & raw &
    out_bound & bounded & result & dl & sl & rc_bound & written_eq & zero_range).
  pose proof ctx as (sp32 & lower & depth & limit & upper & _). pose proof (@ATOP_range rc) as (low & high).
  unfold ATOP_MIN,ATOP_MAX,SAU_DS_FRAME,ARM_STACK_A in *.
  rewrite unsigned_lit in stack,raw by lia.
  assert (new_heap : Alloc.AHEAP AI (ac_L F) R' (psa_m s') (LBa (arm_ctxA F fb) la lbl) m') by (rewrite <-app_assoc in heap';exact heap').
  pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
  destruct scratch as (_ & _ & _ & _ & l0 & p1 & p2 & p3 & p4 & a & b & g & h & j1 & j2 & j3 & layout & cin & cout & _).
  assert (out_member : In (p2,b,16400) (ac_lb (arm_ctxA F fb)++la++lbl)).
  { apply in_or_app;right;apply in_or_app;left;rewrite layout;apply in_or_app;right;cbn;tauto. }
  pose proof (Opened.blkA_range AI _ _ _ _ _ _ _ _ heap out_member) as (dst_space & _).
  change (Block.ablk b (b+16400)) in dst_space. pose proof (Block.ablk_lin _ _ dst_space) as (_ & b_lo & _ & b_hi).
  pose proof (f_equal bv_unsigned (DriverAstrUncompressBuffersAU.pointer_agrees _ _ _ _ dst_ptr cout)) as eqdst.
  rewrite !unsigned_lit in eqdst by lia. subst dst.
  assert (sl_range : (fb+32<=0 /\ 0+8<=fb+864) \/ 0=0) by (right;reflexivity).
  assert (raw' : forall a0, 0<=a0<2^64 -> Alloc.aclient_addr (Alloc.aci AI) (LBa (arm_ctxA F fb) la lbl) (ac_s1 F) a0 ->
      ~ C.zcXA (b+16) cap (fb+320) 0 a0 -> Bytes.kept m m' a0).
  { intros x range client outside. apply raw; [exact range|rewrite <-app_assoc;exact client|exact outside]. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ZlibCallerRoomA.returned d0 d ticked log 8 32 ltac:(lia) ltac:(change (8+5<=32);lia) ltac:(unfold ARM_TICKS_MAX;lia) room shape ticks) as rm.
  pose proof rm as (_ & _ & _ & dinv').
  pose proof (DriverAstrZlibCallerRecoveryAU.restore F fb R R' d ticked log s s' m m' c la lbl err l0 p1 p2 p3 p4 a b g h cap (fb+320) 0 out junk
    ctx top fake opened layout cap_bound ltac:(lia) sl_range raw' grown new_heap stdout aef inv runtime errno stack shape (di_wf _ dinv') out_bound result) as opened'.
  assert (inv' : MemInvAc LR HP AI (arm_ctxA F fb) R' D s' m' c) by (exists la,lbl,(wz (DslZlibS.zt_errno (d_t D)));exact opened').
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ZlibCallerPreserveA.driver F fb R R' s s' m m' la lbl l0 p1 p2 p3 p4 a b g h cap (fb+320) 0
    fake ctx top heap new_heap layout cap_bound ltac:(lia) sl_range raw') as pres.
  destruct (Bytes.regions F fb R s m m' la lbl l0 p1 p2 p3 p4 a b g h cap (fb+320) 0
    fake ctx top heap layout cap_bound ltac:(lia) sl_range raw') as (kept_stack & kept_fake & kept_shadow & kept_static & _).
  assert (fk : forall x, fb<=x<fb+1024 -> ~ (fb+320<=x<fb+328) -> Bytes.kept m m' x).
  { intros x range outside. apply (kept_fake SAU_DS_FKC fb 1024 x); [left;reflexivity|exact range|lia|tauto]. }
  assert (sh : forall j, 0<=j<108 -> Bytes.kept m m' (shadow_of fb+j)).
  { intros j jr. replace (shadow_of fb+j) with (shadow_of (fb+8*j)) by (rewrite !shadow_of_div;clear - aligned;Z.div_mod_to_equations;lia).
    apply (kept_shadow SAU_DS_FKC fb 1024 (fb+8*j)); [left;reflexivity|lia]. }
  pose proof (DriverAstrCompressLocalReturnAU.slot F fb R d s m c sv [C8 (wz cap)] R' D s' m' c (wz written)
    ctx top fake saves eq_refl open_slot grown inv' kept_stack fk sh dl) as slot'.
  assert (kit' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m').
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep (arm_ctxA F fb) (winArmSAU F fb));[exact kit|exact pres|].
    unfold Opened.MemInvAo in opened';tauto. }
  assert (pdst : rw_cells segs m' AddrAUS.d_sc_out [C8 (wz (b+16))]).
  { eapply Bytes.cells;[exact dst_ptr|]. intros x loc. change (AddrAUS.d_sc_out<=x<AddrAUS.d_sc_out+8) in loc.
    apply kept_static; [clear - loc;unfold A_DSLC_LO,A_DSLC_HI;lia|clear - loc;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA,PAEF_BLOCK;lia]. }
  assert (out_bytes : bytes_at segs m' (b+16) (to_bytes out)).
  { apply (proj1 (rw_cells_app segs m' (b+16) [_] [_])) in result as [r _].
    destruct r as [[_ sample] _]. cbn [cells_bytes cbytes] in sample;now rewrite app_nil_r in sample. }
  split;[exact grown|]. exists r0,r1,r2,v1,v2,v3,v4,v5,v6,v7,r3,r4,r5,r6,fr',fc',m'.
  repeat first [assumption|split;[assumption|]|split;[lia|]]. unfold zlength in *;lia.
Qed.
End Return.
