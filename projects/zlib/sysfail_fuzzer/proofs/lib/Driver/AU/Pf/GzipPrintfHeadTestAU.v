(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzVprintfPfHeadU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzVprintfSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfPhasesAU GzVprintfKitAU GzipPrintfHeadWalkAU
  GzipPrintfHeadCallsAU GzipPrintfHeadExitAU GzipPrintfHeadEntryAU GzipPrintfHeadFrameAU.
Local Open Scope Z_scope.
Module E := GzipPrintfHeadFrameAU.
Module H := GzipPrintfHeadCallsAU.
Module U := GzVprintfPfHeadU.
Module M := GzVprintfPhasesAU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Local Notation wz := (Z_to_bv 64).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation cut := (GzVprintfSAU.GZVACATE_TICKS_A + GzOpenS.GZERROR_TICKS).
Section Test.
Context {rc:runConstT}.
Theorem run resv FOK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn T mx sx dx bx gx fx Rx
  rax u0 u1 u2 c0 c1 c2 c3 c4 c7 w11 u3 u4 u5 u6 F :
  E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  let saved := E.state resv (fun x=>gz_size x<>0) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R m d LB bs FK p g lo B A VA fmt slots args r in
  saved T mx sx dx bx gx fx Rx -> cut<=T ->
  let post := GzipPrintfHeadEntryAU.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
  let physical := fun off v0 v1 v2 => M.gzv_msA off p rax sp gp tp u0 u1 u2 a0 v0 v1 v2 c3 c4 (wz (p+144))
    w11 c7 a2 a1 (wz 1) (wz (p+136)) (wz (p+48)) (wz (shadow_of (p+136))) u3 u4 u5 u6 F fx mx in
  (forall v0 v1 v2,saved cut mx sx dx bx gx fx Rx -> gz_err gx=0 \/ gz_again gx<>0 ->
    I.implMDA Rx (lift resv (fun hk=>M.gzv_bodyA hk gx (concat ps) r) dx) sx post (physical 0x2ec v0 v1 v2)) ->
  I.implMDA Rx (lift resv (U.hd_bodyk (concat ps) r (0,gx)) dx) sx post (physical 0x284 c0 c1 c2).
Proof.
  intros input saved state budget post physical next. pose proof input as (_ & ptr & _).
  pose proof state as (_ & _ & _ & size & _). pose proof (H.weaken state (fun x=>gz_size x<>0) cut budget size) as at_cut.
  destruct (H.data input state) as (positive & _ & high & _ & _ & _ & _ & fp & blk & _ & _ & _ & _ & _ & err & ec & again & ac).
  assert (go:forall v0 v1 v2, gz_err gx=0 \/ gz_again gx<>0 ->
    I.implMDA Rx (lift resv (U.hd_bodyk (concat ps) r (0,gx)) dx) sx post (physical 0x2ec v0 v1 v2)).
  { intros v0 v1 v2 valid. assert (test:(negb (gz_err gx=?Z_OK) && (gz_again gx=?0))%bool=false).
    { rewrite Bool.andb_false_iff,Bool.negb_false_iff,Z.eqb_eq,Z.eqb_neq. exact valid. }
    unfold U.hd_bodyk. cbn [fst snd]. rewrite test. change (0 =? 1) with false. rewrite Bool.andb_false_r. apply next;assumption. }
  apply GzVprintfKitAU.gzv_implMDA_prefixA. unfold physical,M.gzv_msA.
  eapply (GzipPrintfHeadWalkAU.gzv_err_test_walkA Rx _ rax (wz (bv_unsigned sp-128)) gp tp u0 u1 u2 a0 c0 c1 c2 c3 c4
    (wz (p+144)) w11 c7 a2 a1 (wz 1) (wz (p+136)) (wz (p+48)) (wz (shadow_of (p+120)))
    (wz (shadow_of (p+40))) (wz (shadow_of (p+136))) u3 u4 u5 u6 F fx mx p (gz_err gx) (gz_again gx)); try eassumption; try reflexivity.
  - intros zero v0. apply evtF_done. exact (go v0 c1 c2 (or_introl zero)).
  - intros nonzero stop v0 v1 v2 code. apply evtF_done.
    eapply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 _ (gz_err gx,gx) dx sx).
    + rewrite U.hd_bodyk_ret;[reflexivity|]. rewrite Bool.andb_true_iff,Bool.negb_true_iff,Z.eqb_neq,Z.eqb_eq;tauto.
    + eapply (proj2 (GzipPrintfHeadExitAU.run (gp:=gp) rax u0 u1 u2 (wz(shadow_of(p+120))) a0 v0 v1 v2 c3 c4 (wz(p+144))
        w11 c7 a2 a1 (wz 1) (wz(p+40)) (wz(p+136)) (wz(p+48)) (wz(p+120)) (wz SHB)
        (wz(shadow_of(p+40))) (wz(shadow_of(p+136))) u3 u4 u5 u6 F input state));exact code.
  - intros nonzero again_nonzero v0 v1 v2. apply evtF_done. exact (go v0 v1 v2 (or_intror again_nonzero)).
Qed.
End Test.
