(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzWrite_m GzCompRunPf GzStateBlkA GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzVprintfPfHeadU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzStackDepthsSA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require PinnedGzipCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzVprintfPhasesA GzVprintfKitA GzVprintfWalkA1 GzVprintfWalkA2
  GzipPrintfHeadCallsA GzipPrintfHeadBranchA GzipPrintfHeadEntryA GzipPrintfHeadFrameA GzipRuntimePinA GzipPrintfHeadScratchA GzipPrintfHeadBufferA GzVprintfStepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
Import ListNotations.
Local Open Scope Z_scope.
Module E := GzipPrintfHeadFrameA.
Module H := GzipPrintfHeadCallsA.
Module M := GzVprintfPhasesA.
Module U := GzVprintfPfHeadU.
Module D := GzStackDepthsSA.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAS.f_gzvprintf+off)).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation scratch sp := (bv_unsigned sp-128).
Local Notation shadow p off := (wz (shadow_of (p+off))).
Local Notation model out r gx := (fun hk=>ZIface.sbind (GzPrintf_m.vacate_x hk gx) (fun x=>U.hd_bodyk out r x hk)).
Section Vacate.
Context {rc:runConstT}.
Theorem run resv FOK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn T mx sx dx bx gx fx Rx rz
  rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w4 w6 w7 w11 u3 u4 u5 u6 F :
  E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  let saved := E.state resv (fun x=>gz_size x<>0) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R m d LB bs FK p g lo B A VA fmt slots args r in
  saved T mx sx dx bx gx fx Rx -> rz<> -1 ->
  let post := GzipPrintfHeadEntryA.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
  (forall my e0 e1 e2 e3 v11, saved T my sx dx bx gx fx Rx ->
    I.implMDA Rx (lift resv (U.hd_bodyk (concat ps) r (0,gx)) dx) sx post
     (M.gzv_msA 0x224 p rax sp gp tp u0 u1 u2 a0 e0 e1 e2 e3 c4 (wz(p+144)) (shadow p 136) c7 a2 a1
       (wz 1) (wz(p+136)) (wz(p+48)) v11 u3 u4 u5 u6 F fx my)) ->
  (forall my q e2 e3, gz_next_in gx=GpBuf q -> gz_size gx<q+gz_avail_in gx -> gz_avail_in gx=0 ->
    saved T my sx dx bx gx fx Rx ->
    rw_cells psegsAS my (scratch sp) [C8 (shadow p 136);C8 (wz(p+144));C8 (shadow p 120)] ->
    I.implMDA Rx (lift resv (model (concat ps) r gx) dx) sx post
      (MS (mkR (pc 0x19c) (wz(scratch sp)) gp tp u0 u1 u2 (wz(p+120)) a0 (wz p) (wz 0) e2 e3 c4 (wz(p+144))
        (shadow p 136) c7 a2 a1 (wz 1) (wz(p+40)) (wz(p+136)) (wz(p+48)) (shadow p 144) (wz SHB) (shadow p 40)
        (shadow p 48) u3 u4 u5 u6) F (wz AddrAS.f_gz_comp) fx None my (seg_rom psegsAS))) ->
  I.implMDA Rx (lift resv (U.hd_zk (concat ps) r (rz,gx)) dx) sx post
     (M.gzv_msA 0x11c p rax sp gp tp u0 u1 u2 a0 c0 c1 c2 c3 c4 c5 c6 c7 a2 a1 w4 w6 w7 w11 u3 u4 u5 u6 F fx mx).
Proof.
  intros input saved state ok post finish compress. pose proof input as (_ & ptr & _).
  pose proof state as ((j & frame) & _ & wh & size & _ & _ & _ & _ & _ & [(arena & _) _] & _).
  destruct (H.data input state) as (positive & low & high & ground & room & ceiling & range & fp & block & inv & sz & cell & _).
  destruct (GzipPrintfHeadBufferA.fields _ _ _ _ _ _ _ _ _ _ wh size arena)
    as (b & bytes & k & buf & mapped & base_pos & base_end & av & base_cell & nx_cell & av_cell & layout).
  assert (scratch_range:rng Rx (scratch sp) 128) by (eapply rng_sub;[exact range|lia|lia]).
  destruct (GzVprintfStepA.gzv_scratch_splitA _ _ _ _ frame) as (word0 & word8 & word16 & entire).
  assert (spills:rw_cells psegsAS mx (scratch sp) [C8 word0;C8 word8;C8 word16]).
  { eapply (proj1 (proj1 (Startup_kit.rw_cells_app psegsAS mx (scratch sp) [C8 word0;C8 word8;C8 word16] _) entire)). }
  unfold U.hd_zk. rewrite (proj2 (Z.eqb_neq _ _) ok). apply GzVprintfKitA.gzv_implMDA_prefixA. unfold M.gzv_msA.
  destruct layout as [null | (q & cursor & qbounds & cases)].
  - unfold GzPrintf_m.vacate_x. rewrite null. rewrite null in nx_cell.
    eapply (GzVprintfWalkA2.gzv_vac_null_walkA Rx _ rax (wz(scratch sp)) gp tp u0 u1 u2 a0 c0 c1 c2 c3 c4 c5 c6 c7 a2 a1
      w4 w6 w7 w11 u3 u4 u5 u6 F fx mx p);try eassumption.
    intros e0 e5 e6 v4 v6 v7 v8 addr5 addr6 flag ptr6 ptr7 ptr8.
    apply GzVprintfWalkA2.word_of_unsignedE in addr5,addr6,flag,ptr6,ptr7,ptr8;subst.
    apply evtF_done. apply finish;exact state.
  - rewrite cursor in nx_cell. cbn [GzStateP.gz_ptr_val] in nx_cell. pose proof (@ATOP_hi rc).
    destruct (Z_le_gt_dec (q+gz_avail_in gx) (gz_size gx)) as [fits|full].
    + unfold GzPrintf_m.vacate_x. rewrite cursor, (proj2 (Z.leb_le _ _) fits).
      eapply (GzVprintfWalkA2.gzv_vac_room_walkA Rx _ rax gp tp u0 u1 u2 a0 c0 c1 c2 c3 c4 c5 c6 c7 a2 a1 w4 w6 w7 w11
        u3 u4 u5 u6 word0 word8 word16 F fx mx p (LibBlkMapA.ab3_addr k+q) (gz_avail_in gx) (LibBlkMapA.ab3_addr k)
        (gz_size gx) (scratch sp)); first [eassumption|lia|left;lia|idtac].
      intros e0 e1 e2 e3 e5 e6 v4 v6 v7 v8 v10 v11 tmp my addr5 addr6 flag ptr6 ptr7 ptr8 ptr10 ptr11 tmpval mu wm mi cells _ _ _ _.
      apply GzVprintfWalkA2.word_of_unsignedE in addr5,addr6,flag,ptr6,ptr7,ptr8,ptr10,ptr11;subst.
      apply evtF_done. eapply finish. eapply GzipPrintfHeadScratchA.run; eassumption.
    + assert (empty:gz_avail_in gx=0) by (destruct cases;lia).
      eapply (GzVprintfWalkA2.gzv_vac_to_comp_walkA Rx _ rax gp tp u0 u1 u2 a0 c0 c1 c2 c3 c4 c5 c6 c7 a2 a1 w4 w6 w7 w11
        u3 u4 u5 u6 word0 word8 word16 F fx mx p (LibBlkMapA.ab3_addr k+q) (gz_avail_in gx) (LibBlkMapA.ab3_addr k)
        (gz_size gx) (scratch sp)); first [eassumption|lia|left;lia|idtac].
      intros e0 e1 e2 e3 e5 e6 v4 v6 v7 v8 v10 v11 tmp0 tmp8 tmp16 my ptr0 ptr1 addr5 addr6 flag ptr6 ptr7 ptr8 ptr10 ptr11
        tv0 tv8 tv16 mu wm mi cells _ _ _ _.
      apply GzVprintfWalkA2.word_of_unsignedE in ptr0,ptr1,addr5,addr6,flag,ptr6,ptr7,ptr8,ptr10,ptr11,tv0,tv8,tv16;subst.
      apply evtF_done. eapply compress;[exact cursor|lia|exact empty| |exact cells]. eapply GzipPrintfHeadScratchA.run;eassumption.
Qed.
End Vacate.
