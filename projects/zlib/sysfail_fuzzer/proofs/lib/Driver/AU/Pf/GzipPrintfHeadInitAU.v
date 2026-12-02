(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzWrite_m GzCompRunPf GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzVprintfPfHeadU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PinnedGzipCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfPhasesAU GzVprintfKitAU GzipPrintfEntryWalkAU GzipPrintfHeadWalkAU
  GzipPrintfHeadCallsAU GzipPrintfHeadBranchAU GzipPrintfHeadEntryAU GzipPrintfHeadFrameAU GzipRuntimePinAU.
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
Local Notation depth := (GzWriteSAU.GZINIT_DEPTH_AU D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA D.GZERROR_STACK_SA D.MEMSET_STACK_SA).
Section Init.
Context {rc:runConstT}.
Theorem run resv FOK (init:PinnedGzipCloseAU.initialize resv) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn T mx sx dx bx gx fx Rx
  u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 F :
  E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp -> GzWrite_m.byte_list (concat ps) ->
  (gz_size gx=0 -> 2*gz_want gx<=ABase.AREQMAX) -> 8<=T ->
  let saved := fun rule=>E.state resv rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R m d LB bs FK p g lo B A VA fmt slots args r in
  saved (fun _=>True) T mx sx dx bx gx fx Rx ->
  let post := GzipPrintfHeadEntryAU.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
  (forall ri gy my sy dy bys fy Ry rax v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 F',
    ri<> -1 -> saved (fun x=>gz_size x<>0) (T-7) my sy dy bys gy fy Ry ->
    I.implMDA Ry (lift resv (U.hd_ik (concat ps) r (ri,gy)) dy) sy post
      (M.gzv_msA 0xf8 p rax sp gp tp v0 v1 v2 a0 e0 e1 e2 e3 e4 e5 e6 e7 a2 a1 s4 s6 s7 s11 v3 v4 v5 v6 F' fy my)) ->
  I.implMDA Rx (lift resv (U.hd_ek (concat ps) r gx) dx) sx post
    (MS (mkR (pc 0xcc) (wz (bv_unsigned sp-128)) gp tp u0 u1 u2 (wz (shadow_of(p+120))) a0 c0 c1 c2 c3 c4 c5 c6 c7
      a2 a1 s4 s5 s6 s7 (wz (p+120)) (wz SHB) s10 s11 u3 u4 u5 u6) F (pc 0xcc) fx None mx (seg_rom psegsAUS)).
Proof.
  intros input original bytes fits budget saved state post next.
  pose proof input as (_ & ptr & _). pose proof state as (_ & _ & wh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & position & _).
  pose proof wh as (_ & _ & _ & (working & _) & _).
  destruct (H.data input state) as (positive & low & high & _ & _ & _ & _ & fp & blk & inv & range & cell & _ & _ & err & _).
  apply GzVprintfKitAU.gzv_implMDA_prefixA.
  eapply (GzipPrintfEntryWalkAU.gzv_size_walkA Rx _ (pc 0xcc) (wz(bv_unsigned sp-128)) gp tp u0 u1 u2 (wz(shadow_of(p+120))) a0
    c0 c1 c2 c3 c4 c5 c6 c7 a2 a1 s4 s5 s6 s7 (wz(p+120)) (wz SHB) s10 s11 u3 u4 u5 u6 F fx mx p (gz_size gx));
    try eassumption; try reflexivity.
  - intros empty first sizeptr shadow handle offset address. apply GzipPrintfHeadWalkAU.word_of_unsignedE in offset,address. subst sizeptr shadow.
    apply evtF_done. unfold U.hd_ek. rewrite (proj2 (Z.eqb_eq _ _) empty).
    destruct (H.enter input state depth 8 (pc 0xf0) original ltac:(apply Z.ltb_lt;reflexivity)
      ltac:(apply Z.leb_le;reflexivity) budget eq_refl) as [pin before].
    pose proof (init (pc 0xf0) (wz(bv_unsigned sp-128)) gp tp u0 u1 u2 (wz(shadow_of(p+120))) a0 first c1 c2 c3 c4 c5 c6 c7
      a2 a1 s4 (wz(p+40)) s6 s7 (wz(p+120)) (wz SHB) (wz(shadow_of(p+40))) s11 u3 u4 u5 u6 F fx mx L Rx sx dx LB bx FK p gx lo B
      handle wh empty (fits empty) (proj1 pin) before) as native.
    eapply (H.bind state _ _ (fun hk=>GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) gx) (U.hd_ik (concat ps) r)
      7 7 4 4 (GzCompRunPf.irel gx) (fun x=>gz_blks (snd x)) (fun _ _ _=>True) _ post _).
    + lia.
    + exact (GzCompRunPf.init_runL6 gx working empty).
    + intros [ri gy] xs ((w & _ & _ & fits_err) & outcome & _). eapply U.hd_ik_runL;[exact w| |exact (fits_err err)|exact bytes].
      destruct outcome as [(bad & _) | (_ & size)];[left|right];assumption.
    + apply U.hd_ik_lfr.
    + exact native.
    + intros [ri gy] dy sy Ry syms (v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6
        & F' & fy & my & bys & -> & effect & kept & listed & writer)
        (xs & ((w & perm & self & fits_err) & outcome & skip & pos & have) & fresh) old sched cfg count sys.
      cbn [fst snd] in *. assert (outstate:saved (fun _=>True) (T-7) my sy dy bys gy fy Ry).
      { eapply (H.restored input state (fun _=>True) depth 7 (T-7));
          first [eassumption|reflexivity|exact I|solve [apply Z.ltb_lt;reflexivity]|solve [apply Z.leb_le;reflexivity]
            |solve [lia]|solve [intros b member;apply fresh;eapply Permutation_in;[exact perm|exact member]]]. }
      replace (ret_pc (pc 0xf0)) with (pc 0xf0) by (apply bv_eq;reflexivity).
      eapply (GzipPrintfHeadBranchAU.run (gp:=gp) true (U.hd_ik (concat ps) r (ri,gy)) ri (pc 0xf0) v0 v1 v2
        e1 e2 e3 e4 e5 e6 e7 s4 s6 s7 s11 v3 v4 v5 v6 F' input outstate).
      * unfold gz_s32. destruct outcome as [(-> & _) | (-> & _)];lia.
      * intros ->. reflexivity.
      * intros success second. eapply next;[exact success|].
        apply (H.weaken outstate);[lia|]. destruct outcome as [(bad & _) | (_ & size)];[congruence|exact size].
  - intros nonzero first sizeptr shadow value offset address. apply GzipPrintfHeadWalkAU.word_of_unsignedE in offset,address; subst sizeptr shadow.
    apply evtF_done. unfold U.hd_ek. rewrite (proj2 (Z.eqb_neq _ _) nonzero).
    apply (next 0 gx mx sx dx bx fx Rx (pc 0xcc) u0 u1 u2 first c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 F);[lia|].
    eapply H.weaken;[exact state|lia|exact nonzero].
Qed.
End Init.
