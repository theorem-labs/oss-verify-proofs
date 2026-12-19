(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzipUngetcNoRoom.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcCallA.
Module Checks := SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcWalkSeekA GzUngetcWalkMainA GzipUngetcReturnA GzipUngetcReadyWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzUngetcCutsA GzUngetcWalkA GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Local Open Scope Z_scope.
Section Failure.
  Context {rc : runConstT}.
  Variables (spz lo : Z) (Q : machine_state -> Prop) (RNG : ExecF.footprint).
  Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
  Variables (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word).
  Variables (F : bvmap 5 word) (fc : bv 32).

  Lemma rejected m low ra0 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 :
    0 <= spz < 2^64 -> mem_inv psegsAS m -> stk psegsAS m lo (spz + -192) ->
    nrl_geoA 192 spz lo -> nrl_fpA RNG 192 spz ->
    rw_cells psegsAS m (spz + -192) (gzua_frame0 low ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    (stk psegsAS m lo spz ->
      ExecF.evtF psegsAS RNG Q
        (MS (mkR ra (wz spz) gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS RNG Q
      (MS (mkR ra0 (wz (spz + -192)) gp tp t0 t1 t2 u0 u1 a0 a1 a2 a3 a4 a5 a6 a7 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6)
          F (wz GZUA_FAIL) fc None m (seg_rom psegsAS)).
  Proof.
    intros upper MI ST geometry foot FR K. unfold GZUA_FAIL. zstep. eapply GzipUngetcReturnA.epilogue; eassumption.
  Qed.
End Failure.
Section Negative.
Context {rc:runConstT}.
Lemma unchanged resv F FB R d s m c sv idx e g p ch
      (s8 s9 s10 s11:word) fr fc low (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6:word) :
  -1<=ch<=256 -> GzipUngetcNoRoom.positioned g -> GzipUngetcNoRoom.unchanged ch g -> ShadowGzipHandle.source d c idx e g p -> dinv d -> d_pc d<=d_fe d ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> fpA F R ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> frm0 fc ->
  0<=ac_s1 F<2^64 -> mem_inv psegsAS m -> stk psegsAS m (ac_lo F) (ac_s1 F + -192) ->
  Walk.nrl_geoA 192 (ac_s1 F) (ac_lo F) -> Walk.nrl_fpA R 192 (ac_s1 F) -> gz_blkA m p -> gz_fpA R p ->
  rw_cells psegsAS m (ac_s1 F + -192) (GzUngetcWalkA.gzua_frame0 low (wz SA_A42_walk.SA42_RET_UNG) (wz (ac_sp F)) (wz (ac_s1 F))
      (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz (FB+224)) (wz p) (wz ch) s8 s9 s10 s11) ->
  (0<=ch -> rw_cells psegsAS m (ac_s1 F + -112) [C8 (wz(p+120))] /\
     rw_cells psegsAS m (ac_s1 F + -128) [C8 (wz (Z.shiftr p 3+SHB+15))]) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (Site.push resv ch g d) s (Site.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10 s11)
    (MS (mkR ra (wz (ac_s1 F + -192)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz ch) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
      (wz SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6)
     fr (wz GzUngetcCutsA.GZUA_SEEKT) fc None m (seg_rom psegsAS)).
Proof.
  intros range ready failure src inv cursor memory fp frame fake frm width valid st geo foot block hfp saved spills.
  pose proof src as (pos & slot & number & kind & payload & selected & ptr).
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p memory inv src) as (la & lib & opened & ((rep & read & _) & _)).
  destruct rep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    _ & cells & _ & _ & _ & _ & ranges & _).
  pose proof ready as (mode & _ & skipped & size & _). destruct (read mode) as ((rm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & sz & _) & _).
  assert (skip:rw_cells psegsAS m (p+112) [C8 (wz 0)]) by (rewrite <-skipped;exact (GzipUngetcCallA.field m p _ 112%nat _ cells eq_refl)).
  assert (ident:GzipUngetcOperation.filed d idx (DslState.h_n e) g=d).
  { unfold GzipUngetcOperation.filed.
    assert (entry:{| DslState.h_kind:=K_GZ;DslState.h_p:=Some (ZO_gz g);DslState.h_n:=DslState.h_n e |}=e)
      by (destruct e;cbn in *;subst;reflexivity).
    rewrite entry,<-selected,MokGzLiftSA.set_nthN_nthN by (rewrite (vw_h_len _ (di_wf _ inv));lia).
    destruct d;reflexivity. }
  assert (seal:forall b1 b2 b3 b4 b5 b6 b7, Site.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10 s11 ((-1,g),d) s R
    (MS (arm_regsSA F FB (wz (FB+224)) (wz SA_A42_walk.SA42_RET_UNG) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
      (wz (-1)) b1 b2 b3 b4 b5 b6 b7 (wz p) (wz ch) s8 s9 s10 s11 t3 t4 t5 (wz ch))
      fr (wz SA_A42_walk.SA42_RET_UNG) fc None m (seg_rom psegsAS))).
  { intros b1 b2 b3 b4 b5 b6 b7.
  unfold Site.after;rewrite ident.
  exists 0,c,m,fc,fr,(wz SA_A42_walk.SA42_RET_UNG),t0,t1,t2,b1,b2,b3,b4,b5,b6,b7,s8,t3,t4,t5,(wz ch).
  split;[reflexivity|]. split;[exact frm|]. split;[lia|]. split;[apply Site.FP.fpk_refl|].
  split;[exact fp|]. split;[exact memory|]. split;[exact frame|]. split;[exact fake|].
  split;[apply ASpPresSA.presFA_refl|]. split;[apply ArmKitPA.mf_reflA;lia|]. split;[lia|]. exact (conj inv ptr).
  }
  assert (ret_pc_eq:ret_pc (wz SA_A42_walk.SA42_RET_UNG)=wz SA_A42_walk.SA42_RET_UNG) by (apply bv_eq;vm_compute;reflexivity).
  eapply (Checks.implMDA_run37 R _ (fun x:DS=>(((-1)%Z,g),x))).
  { intro t;unfold Site.push;apply GzipUngetcNoRoom.lifted;assumption. }
  eapply GzUngetcWalkSeekA.gzua_seekt with (sk:=0);[lia|lia|exact valid|exact (proj1 foot)|exact block|exact hfp|exact skip| |intros;lia].
  intros _. eapply GzUngetcWalkSeekA.gzua_noseek with (c:=ch);[lia| |].
  - intros nonnegative. destruct failure as [neg|(full & serious & serious_buf)];[lia|].
    destruct (spills nonnegative) as (addr & sh).
    assert (have:rw_cells psegsAS m p [C4 (wz (gz_have g))]).
    { replace p with (p+Z.of_nat 0) at 1 by lia;exact (GzipUngetcCallA.field m p _ 0%nat _ cells eq_refl). }
    assert (rawsize:rw_cells psegsAS m (p+40) [C4 (wz (gz_size g))]) by exact (GzipUngetcCallA.field m p _ 40%nat _ cells eq_refl).
    assert (err:rw_cells psegsAS m (p+120) [C4 (wz (gz_err g))]) by exact (GzipUngetcCallA.field m p _ 120%nat _ cells eq_refl).
    destruct ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & err_range & _).
    eapply GzUngetcWalkMainA.gzua_main with (hv:=gz_have g)(sz:=gz_size g)(lo:=ac_lo F);
      [exact width|lia|lia|lia|exact valid|exact geo|exact foot|exact block|exact hfp|exact have|exact rawsize|
       exact addr|intros;lia|intros;lia|].
    intros _ _ u0 u1. eapply GzipUngetcReadyWalkA.no_room with (er:=gz_err g)(lo:=ac_lo F);
      [exact width|lia|exact err_range|exact serious|exact serious_buf|exact valid|exact geo|exact foot|exact block|exact hfp|
       exact sh|exact err|].
    eapply rejected;[exact width|exact valid|exact st|exact geo|exact foot|exact saved|].
    intros _. apply ExecF.evtF_done;rewrite ret_pc_eq;apply seal.
  - intros _. eapply rejected;[exact width|exact valid|exact st|exact geo|exact foot|exact saved|].
    intros _. apply ExecF.evtF_done;rewrite ret_pc_eq;apply seal.
Qed.

Lemma returned resv F FB R d s m c sv idx e g p ch
      (s8 s9 s10 s11:word) fr fc low (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6:word) :
  -1<=ch<0 -> GzipBufferedUngetc.initialized g -> ShadowGzipHandle.source d c idx e g p -> dinv d -> d_pc d<=d_fe d ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> fpA F R ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> frm0 fc ->
  0<=ac_s1 F<2^64 -> mem_inv psegsAS m -> stk psegsAS m (ac_lo F) (ac_s1 F + -192) ->
  Walk.nrl_geoA 192 (ac_s1 F) (ac_lo F) -> Walk.nrl_fpA R 192 (ac_s1 F) -> gz_blkA m p -> gz_fpA R p ->
  rw_cells psegsAS m (ac_s1 F + -192) (GzUngetcWalkA.gzua_frame0 low (wz SA_A42_walk.SA42_RET_UNG) (wz (ac_sp F)) (wz (ac_s1 F))
      (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz (FB+224)) (wz p) (wz ch) s8 s9 s10 s11) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (Site.push resv ch g d) s (Site.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10 s11)
    (MS (mkR ra (wz (ac_s1 F + -192)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz ch) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
      (wz SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6)
     fr (wz GzUngetcCutsA.GZUA_SEEKT) fc None m (seg_rom psegsAS)).
Proof.
  intros range ready src inv cursor memory fp frame fake frm width valid st geo foot block hfp saved.
  eapply unchanged;try solve [eassumption|lia].
  - eapply GzipUngetcNoRoom.initialized;exact ready.
  - left;lia.
Qed.
End Negative.
