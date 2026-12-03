(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc DeflateState InflateState.
Import -(notations) ZIface ZApiMisc DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS A_hsiteSA A_vop_libA A_zallocA ShadowKitA ShzArithA ASpPresSAU A_u32F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A00_walk SAU_A00_u32.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma u32DSA_stepsA0 : forall d : DS, d_steps (snd (A_vop_libA.u32DSA d)) = d_steps d.
Proof.
  intros d. rewrite u32DSA_eqA. cbn [snd]. rewrite !SAU_A15_lib.u8DA_stepsSA. reflexivity.
Qed.

Lemma set_pc_arenaA0 : forall (v : vmc) x, mv_arena (set_pc v x) = mv_arena v.
Proof. intros v x. destruct v; reflexivity. Qed.
Lemma set_pc_hA0 : forall (v : vmc) x, mv_h (set_pc v x) = mv_h v.
Proof. intros v x. destruct v; reflexivity. Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA QueryStackAU.
Section SA0U32Seg.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Lemma open_call : forall (Q : machine_state -> Prop) (F : actxA) (FB : Z) (RNG : footprint) (d : DS) s (m : mem)
      (c : vmc) LA LBL errv (lo mid : list byte) (sv : list word) (FR : bvmap 5 word) (fc : bv 32)
      (ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    fpA F RNG ->
    MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    0 < zlength (d_prog d) ->
    length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
    (forall (m' : mem) (y1 y11 y12 y13 y14 y15 y16 y17 : word),
       MemInvAo librep hp AI (arm_ctxA F FB) RNG (snd (A_vop_libA.u32DSA d)) s m'
         (set_pc c (U_u32.u32_pc c (to_bytes (d_prog d)))) LA LBL errv ->
       dframeA F FB lo mid sv m' -> dfkA FB m' ->
       presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' -> munch [(V_A F+16,V_A F+24);(ac_s1 F-48,ac_s1 F)] m m' -> wmono psegsAUS m m' ->
       fst (A_vop_libA.u32DSA d)=U_u32.u32_val c (to_bytes(d_prog d)) ->
       evtF psegsAUS RNG Q (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (U_u32.u32_val c (to_bytes (d_prog d))))
                                 y11 y12 y13 y14 y15 y16 y17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (MState.ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR ra (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_dsl_u32) fc None m (seg_rom psegsAUS)).
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros until x31. intros ctx top fake fp opened live len df fk continue.
    assert (inv:MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c) by (apply MemInvAc_iff;now exists LA,LBL,errv).
    destruct (ProgramInputA.available librep hp AI F FB RNG d s m c ctx top fake fp inv live)
     as (vat & payload & mi & ready & stack & depth & limit & apart & pend & plen & base & vsh & psh & vmem & pmem & img & sf & ir & vf & vfs & pf & pfs & rel & wf).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.v_belowA F (actx_okA_site F ctx)) as below.
    pose proof ctx as (_ & _ & stack_depth & _). unfold ARM_STACK_A in stack_depth. unfold SAU_DS_FRAME in top.
    assert (depth48:ac_lo F+48<=ac_s1 F) by lia.
    assert (apart48:ac_s1 F<=V_A F \/ V_A F+VSIZE<=ac_s1 F-48) by (right;unfold VSIZE,SAU_V_SIZE in *;lia).
    eapply ExecF.evtF_cut.
    - eapply (A_u32F.dsl_u32_specA RNG (ac_s1 F) (V_A F) c (to_bytes(d_prog d)) (ac_lo F) m FR fc);assumption.
    - intros ms1 (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m1 & -> & mu & wm & valid & cells & _).
      pose proof (u32_simA hp (ac_pay F) (ac_cfg F) d c rel wf) as (value & rel' & wf' & keep).
      pose proof keep as (prog & cfg & fe & handles & table & arena & blocks & sched & alloc & _).
      assert (writes:munch (LocalCursorA.operand_writes F 48) m m1).
      { eapply munch_weaken;[|exact mu]. intros x untouched;cbn [LocalCursorA.operand_writes outside] in *;unfold SAU_V_SIZE in *;intuition lia. }
      destruct (LocalCursorA.operand_open librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d (snd(A_vop_libA.u32DSA d)) s m m1 c _ sv lo mid 48 LA LBL errv
       ctx top fake len opened df fk ltac:(lia) cells rel' wf' (set_pc_arenaA0 _ _) (set_pc_hA0 _ _) arena handles table blocks prog cfg sched alloc (u32DSA_stepsA0 d) writes wm valid)
        as (opened' & frame & fake' & kept).
      eapply continue;[exact opened'|exact frame|exact fake'|exact kept|exact mu|exact wm|exact value].
  Qed.
  Lemma sa0_u32A : forall (Q : machine_state -> Prop) (F : actxA) (FB : Z) (RNG : footprint) (d : DS) s (m : mem)
      (c : vmc) LA LBL errv (lo mid : list byte) (sv : list word) (FR : bvmap 5 word) (fc : bv 32)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    fpA F RNG ->
    MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    0 < zlength (d_prog d) ->
    length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
    (forall (m' : mem) (y1 y11 y12 y13 y14 y15 y16 y17 : word),
       MemInvAc librep hp AI (arm_ctxA F FB) RNG (snd (A_vop_libA.u32DSA d)) s m'
         (set_pc c (U_u32.u32_pc c (to_bytes (d_prog d)))) ->
       dframeA F FB lo mid sv m' -> dfkA FB m' ->
       presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' ->
       evtF psegsAUS RNG Q (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (U_u32.u32_val c (to_bytes (d_prog d))))
                                 y11 y12 y13 y14 y15 y16 y17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA0_RET_U32) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA0_RET_U32) (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_dsl_u32) fc None m (seg_rom psegsAUS)).
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros until x31. intros ctx top fake fp opened live len df fk continue.
    eapply open_call;[exact ctx|exact top|exact fake|exact fp|exact opened|exact live|exact len|exact df|exact fk|].
    intros m' y1 y11 y12 y13 y14 y15 y16 y17 mem df' fk' kept _ _ _.
    rewrite (MState.ret_pc_even SA0_RET_U32) by (vm_compute;intuition congruence).
    eapply continue;[apply MemInvAc_iff;now exists LA,LBL,errv|exact df'|exact fk'|exact kept].
  Qed.
End SA0U32Seg.
