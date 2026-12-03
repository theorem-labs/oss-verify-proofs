(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzWrite_m GzCompRunPf GzStateBlkA GzBoundS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzVprintfPfHeadU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PinnedGzipCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfPhasesAU GzVprintfKitAU GzipPrintfEntryWalkAU GzipPrintfHeadWalkAU
  GzipPrintfHeadCallsAU GzipPrintfHeadBranchAU GzipPrintfHeadEntryAU GzipPrintfHeadFrameAU GzipRuntimePinAU WriterBindingAU GzipCompEntryAU.
Local Open Scope Z_scope.
Module E := GzipPrintfHeadFrameAU.
Module H := GzipPrintfHeadCallsAU.
Module M := GzVprintfPhasesAU.
Module U := GzVprintfPfHeadU.
Module D := GzStackDepthsSA.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_gzvprintf+off)).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation depth := (GzWriteSAU.GZZERO_DEPTH_AU D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A D.GZERROR_STACK_SA D.MEMSET_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU D.ERRNO_STACK_SA).
Section Zero.
Context {rc:runConstT}.
Theorem run resv FOK (zero:WriterBindingAU.zero resv) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn T mx sx dx bx gx fx Rx ri
  rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w4 w6 w7 w11 u3 u4 u5 u6 F :
  E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp -> GzWrite_m.byte_list (concat ps) -> 0<=r -> ri<> -1 -> 16<=T ->
  let saved := E.state resv (fun x=>gz_size x<>0) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R m d LB bs FK p g lo B A VA fmt slots args r in
  saved T mx sx dx bx gx fx Rx ->
  let post := GzipPrintfHeadEntryAU.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
  (forall rz gy my sy dy bys fy Ry link v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 F',
    rz<> -1 -> saved (T-1) my sy dy bys gy fy Ry ->
    I.implMDA Ry (lift resv (U.hd_zk (concat ps) r (rz,gy)) dy) sy post
      (M.gzv_msA 0x124 p link sp gp tp v0 v1 v2 a0 e0 e1 e2 e3 e4 e5 e6 e7 a2 a1 w4 w6 w7 w11 v3 v4 v5 v6 F' fy my)) ->
  I.implMDA Rx (lift resv (U.hd_ik (concat ps) r (ri,gx)) dx) sx post
    (M.gzv_msA 0xf8 p rax sp gp tp u0 u1 u2 a0 c0 c1 c2 c3 c4 c5 c6 c7 a2 a1 w4 w6 w7 w11 u3 u4 u5 u6 F fx mx).
Proof.
  intros input original bytes nonnegative success budget saved state post next.
  pose proof input as (_ & ptr & _). pose proof state as (_ & _ & wh & size & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & position & _).
  pose proof wh as (_ & rep & _ & (working & _) & _).
  destruct (H.data input state) as (positive & low & high & _ & _ & _ & _ & fp & blk & inv & _ & _ & range & cell & err & _).
  unfold U.hd_ik. rewrite (proj2 (Z.eqb_neq _ _) success). apply GzVprintfKitAU.gzv_implMDA_prefixA.
  unfold M.gzv_msA. eapply (GzipPrintfEntryWalkAU.gzv_skip_walkA Rx _ rax (wz(bv_unsigned sp-128)) gp tp u0 u1 u2 (wz(shadow_of(p+120))) a0
    c0 c1 c2 c3 c4 c5 c6 c7 a2 a1 w4 (wz(p+40)) w6 w7 (wz(p+120)) (wz SHB) (wz(shadow_of(p+40))) w11
    u3 u4 u5 u6 F fx mx p (gz_skip gx)); try eassumption; try reflexivity.
  - intros pending first second pointer. apply evtF_done. rewrite (proj2 (Z.eqb_neq _ _) pending). cbn [negb].
    destruct (H.enter input state depth 16 (pc 0x11c) original ltac:(apply Z.ltb_lt;reflexivity)
      ltac:(apply Z.leb_le;reflexivity) budget eq_refl) as [pin before].
    pose proof (zero (pc 0x11c) (wz(bv_unsigned sp-128)) gp tp u0 u1 u2 (wz(shadow_of(p+120))) a0 first second c2 c3 c4 c5 c6 c7
      a2 a1 w4 (wz(p+40)) w6 w7 (wz(p+120)) (wz SHB) (wz(shadow_of(p+40))) w11 u3 u4 u5 u6 F fx mx L Rx sx dx LB bx FK p gx lo B
      pointer wh ltac:(lia) ltac:(lia) ltac:(contradiction) pin before) as native.
    eapply (H.bind state _ _ (fun hk=>GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m gx) (U.hd_zk (concat ps) r)
      1 1 3 3 (GzCompRunPf.zrel_pb gx (gz_blks gx)) (fun x=>gz_blks (snd x)) (fun _ _ _=>True) _ post _).
    + lia.
    + exact (U.hd_zero_runL gx working size).
    + intros [rz gy] xs ((w & _ & _ & sz & fits_err & _) & _). eapply U.hd_zk_runL;[exact w| |exact (fits_err err)|exact bytes].
      cbn [snd] in sz. rewrite sz;exact size.
    + apply U.hd_zk_lfr.
    + exact native.
    + intros [rz gy] dy sy Ry syms (v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6
        & F' & fy & my & bys & -> & effect & kept & listed & writer)
        (xs & ((w & perm & self & sz & fits_err & _ & outcome) & bounded & have) & fresh) old sched cfg count sys.
      cbn [fst snd] in *. destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep) as (_ & _ & _ & ranges & _).
      destruct ranges as (have_range & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & bounds).
      destruct (bounded bounds have_range) as (_ & _ & sum). unfold GzBoundS.gz_sum in sum.
      assert (outstate:saved (T-1) my sy dy bys gy fy Ry).
      { eapply (H.restored input state (fun x=>gz_size x<>0) depth 1 (T-1));
          first [eassumption|reflexivity|exact I|solve [apply Z.ltb_lt;reflexivity]|solve [apply Z.leb_le;reflexivity]
            |solve [lia]|solve [intros b member;apply fresh;eapply Permutation_in;[exact perm|exact member]]]. }
      replace (ret_pc (pc 0x11c)) with (pc 0x11c) by (apply bv_eq;reflexivity).
      eapply (GzipPrintfHeadBranchAU.run (gp:=gp) false (U.hd_zk (concat ps) r (rz,gy)) rz (pc 0x11c) v0 v1 v2
        e1 e2 e3 e4 e5 e6 e7 w4 w6 w7 w11 v3 v4 v5 v6 F' input outstate).
      * unfold gz_s32. destruct outcome as [(-> & _) | (-> & _)];lia.
      * intros ->. reflexivity.
      * intros ok second'. eapply next;[exact ok|exact outstate].
  - intros empty first second value. apply evtF_done. rewrite empty. cbn [negb].
    apply (next 0 gx mx sx dx bx fx Rx rax u0 u1 u2 first second c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 F);[lia|].
    eapply H.weaken;[exact state|lia|exact size].
Qed.
End Zero.
