(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzqStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzqLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LblNoDupA GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ArmSlotCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation KGZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module SC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmSlotCallSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation gz_defrep := GzRepsCAU.gz_defrepCA.
Local Notation gz_infrep := GzRepsCAU.gz_infrepCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require F_tramp_sys_lseek.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require OffsetFieldsAU SyscallPostAU SystemOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A53_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module EF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSyscallAU.
Section Offset.
  Context {rc : runConstT}.
  Lemma offset_call F FB RNG (d : DS) s m c (sv : list word) i g p
      (Q : machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
    dinv d -> 0<p -> (i<16)%N -> h_p (nthN i (d_h d) h_empty)=Some (ZO_gz g) -> nthN i (pws c) 0=p ->
    (let '(r,en,st) := SysState.sys_lseek (zt_sys (d_t d)) (zt_errno (d_t d)) (GzStateS.gz_fd g) 0 1 in
     let d':=sd_t d (zt_set_errno (zt_set_sys (d_t d) st) en) in
     forall m' (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       -2^63<=GzqS.gzoffset_m g r<2^63 ->
       MemInvAc librep hp AI (arm_ctxA F FB) RNG d' s m' c -> (exists lo mid,dframeA F FB lo mid sv m') -> dfkA FB m' ->
       presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' ->
       EF.evtF psegsAUS RNG Q (MS (mkR x1 (wz (ac_s1 F)) x3 (wz RATP_A) z5 z6 z7 x8 x9 (wz (GzqS.gzoffset_m g r))
         z11 z12 z13 z14 z15 z16 z17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31) FR (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    EF.evtF psegsAUS RNG Q (MS (mkR x1 (wz (ac_s1 F)) x3 (wz RATP_A) x5 x6 x7 x8 x9 (wz p)
      x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_gzoffset) fc None m (seg_rom psegsAUS)).
  Proof.
    intros OK ESP BK LEN FP MC REAL FAKE DI POS SL HA PW K.
    destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) MC) as [old buffer].
    destruct (OffsetFieldsAU.offset_cells F FB RNG d s m c i g p BK old DI POS SL HA PW) as (GO & PB & PT & SH & BL & GF & GV).
    pose proof GO as (_ & _ & _ & _ & AV & _).
    pose proof OK as (_ & LO & ROOM & SP & TOP & _ & _ & AT & _).
    pose proof FP as (FRNG & _ & IMG & _).
    pose proof MC as (LA & LB & ev & _ & _ & _ & _ & _ & _ & LR & _ & _ & _ & _ & _ & _ & _ & EC & _ & MI & ST & _ & _ & _ & _ & _ & _ & _ & _ & EV & SYS & _).
    subst ev. pose proof (SystemOperationsAU.syscall_errno _ _ _ _ _ (proj1 LR)) as E0.
    pose proof (@ATOP_lo rc) as ALW.
    assert (EA : errno_addr (wz RATP_A)=RERRNO_A) by reflexivity.
    assert (TP : bv_unsigned (wz RATP_A)=RATP_A) by (vm_compute;reflexivity).
    assert (SW : bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply unsigned_lit;unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
    assert (LOW : ac_lo F+4096<=ac_s1 F-GzqStmtSAU.GZOFF_DEPTH_A) by (unfold ARM_STACK_A,SAU_DS_FRAME,GzqStmtSAU.GZOFF_DEPTH_A in *;lia).
    assert (SS : stk psegsAUS m (ac_lo F) (ac_s1 F)) by (exact (proj1 (stk_split psegsAUS m (ac_lo F) (ac_s1 F) (ac_sp F) ST ltac:(unfold SAU_DS_FRAME,GzqStmtSAU.GZOFF_DEPTH_A in *;lia)))).
    assert (RE : EF.rng RNG RERRNO_A 4) by (eapply EF.rng_sub';[exact IMG|split;vm_compute;congruence]).
    assert (STATS : TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\ RERRNO_A+4<=AddrAUS.img_hi /\ AddrAUS.img_hi<0x7fff7f800000) by (repeat split;vm_compute;congruence).
    assert (FC : GzqLeaf.gzoffset_calls p (GzStateS.gz_mode g)=true).
    { unfold GzqLeaf.gzoffset_calls. rewrite (proj2 (Z.eqb_neq p 0)) by lia. exact GV. }
    set (en0 := zt_errno (d_t d)) in *. set (sy0:=zt_sys (d_t d)) in *.
    destruct (SysState.sys_lseek sy0 en0 (GzStateS.gz_fd g) 0 1) as [[r en] st] eqn:LS. cbv zeta in K.
    pose proof (SU_A53_proof.sys_lseek_errno_rangeU sy0 en0 (GzStateS.gz_fd g) 0 1 E0) as ER. rewrite LS in ER. cbn [fst snd] in ER.
    pose proof (SU_A53_proof.sys_lseek_rangeU sy0 en0 (GzStateS.gz_fd g) 0 1) as RR. rewrite LS in RR. cbn [fst snd] in RR.
    assert (VR : -2^63<=GzqS.gzoffset_m g r<2^63).
    { unfold GzqS.gzoffset_m. rewrite GV. destruct (r =? -1);destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ);cbn;lia. }
    assert (VWORD : GzqLeaf.gzoffset_val p (GzStateS.gz_mode g) (GzStateS.gz_avail_in g) r=GzqS.gzoffset_m g r).
    { unfold GzqLeaf.gzoffset_val,GzqS.gzoffset_m. rewrite (proj2 (Z.eqb_neq p 0)) by lia. reflexivity. }
    eapply (GzqLeafPfAU.gzoffset_stmtSAU_of_lseek F_tramp_sys_lseek.tramp_sys_lseekSAU_spec RNG Q p (GzStateS.gz_mode g)
      (GzStateS.gz_fd g) (GzStateS.gz_avail_in g) m FR fc sy0 (wz en0) (ac_lo F)).
    - exact MI.
    - right. exact (conj GO (conj SH (conj BL GF))).
    - exact SYS.
    - rewrite EA. exact EC.
    - rewrite SW. exact SS.
    - rewrite SW. lia.
    - lia.
    - rewrite SW. eapply EF.rng_sub';[exact FRNG|unfold SAU_DS_FRAME in ESP;lia].
    - exact IMG.
    - rewrite EA. exact RE.
    - rewrite EA. unfold amem_rng,RERRNO_A,SHB;left;split;vm_compute;congruence.
    - rewrite TP;vm_compute;congruence.
    - rewrite SW,EA. left. lia.
    - rewrite SW. left. lia.
    - rewrite EA. first [left;vm_compute;congruence|right;vm_compute;congruence].
    - right. rewrite SW,EA. split;[left;lia|]. split;right;lia.
    - intros m' z11 z12 NC. congruence.
    - intros m' z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 _.
      set (ub:=bv_unsigned (wz en0)). destruct (SysState.sys_lseek sy0 ub (GzStateS.gz_fd g) 0 1) as [[r' en'] st'] eqn:LSU.
      pose proof (SU_A53_proof.sys_lseek_errnoU sy0 en0 ub (GzStateS.gz_fd g) 0 1) as E.
      rewrite LS,LSU in E. cbn [fst snd] in E. destruct E as (RR' & ST' & E). subst r' st'.
      assert (EW : wz en'=wz en).
      { destruct E as [[E1 E2]|E3];[rewrite E1,E2;unfold ub;apply Z_to_bv_bv_unsigned|rewrite E3;reflexivity]. }
      rewrite SW,EA,VWORD,EW. intros MU WM MI' ST' SY' EC'.
      destruct (DriverAstrSyscallAU.restore F FB RNG d s m m' c sv GzqStmtSAU.GZOFF_DEPTH_A st en OK ESP BK LEN FP MC REAL FAKE
        ltac:(unfold GzqStmtSAU.GZOFF_DEPTH_A;lia) LOW MU WM MI' ST' SY' EC' ER) as (MC' & REAL' & FAKE' & PR).
      exact (K m' z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 VR MC' REAL' FAKE' PR).
  Qed.
End Offset.
