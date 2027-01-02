(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzWrite_m GzWriteRun GzCompRunCPf GzRunFacts GzStateBlkA GzPrintf_m StrError SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzVprintfPfHeadU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU TrampSysStmt2SAU StrErrorStmtSAU PinnedWriteAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PinnedGzipCloseAU GzipPositiveCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfPhasesAU GzVprintfKitAU GzipPrintfEntryWalkAU GzipPrintfHeadWalkAU
  GzipPrintfHeadCallsAU GzipPrintfHeadBranchAU GzipPrintfHeadEntryAU GzipPrintfHeadFrameAU GzipRuntimePinAU GzipPrintfHeadScratchAU GzipPrintfHeadBufferAU GzVprintfStepAU GzipPrintfHeadFoldAU GzipPrintfHeadCursorAU GzipDriverInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP SysCellsP.
Import ListNotations.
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
Local Notation scratch sp := (bv_unsigned sp-128).
Local Notation shadow p off := (wz (shadow_of (p+off))).
Local Notation model out r gx := (fun hk=>ZIface.sbind (GzPrintf_m.vacate_x hk gx) (fun x=>U.hd_bodyk out r x hk)).
Local Notation depth := (GzWriteSAU.GZCOMP_DEPTH_AU D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A
  D.GZERROR_STACK_SA D.MEMSET_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU D.ERRNO_STACK_SA).
Local Notation reset g := (gz_set_next_in (GpBuf 0) g).
Local Notation op gx := (fun hk=>GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gx [] 0).
Local Notation rest out r pr := (fun hk=>ZIface.sbind (U.hd_vk pr) (fun x=>U.hd_bodyk out r x hk)).
Section Fold.
Context {rc:runConstT}.
Lemma same_run resv {V} (one two:ZHooksS.gzhooks ZHooksS.zgS->ZIface.SM ZHooksS.zgS V) d s R Q ms :
  one (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=two (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
  I.implMDA R (lift resv two d) s Q ms -> I.implMDA R (lift resv one d) s Q ms.
Proof.
  intros eq implementation. rewrite ZliftSKitA.implMDA_is_implMF in *. unfold ZHooksS.zliftS in *.
  apply ZliftSKitF.implMF_get_l. apply ZliftSKitF.implMF_get_r in implementation. cbv beta in *. now rewrite eq.
Qed.
Theorem run resv FOK (comp:PinnedGzipCloseAU.compress resv) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn T mx sx dx bx gx fx Rx q
  u0 u1 u2 e2 e3 c4 c6 c7 u3 u4 u5 u6 F :
  E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp -> GzWrite_m.byte_list (concat ps) -> 8<=T ->
  gz_next_in gx=GpBuf q -> gz_size gx<q+gz_avail_in gx -> gz_avail_in gx=0 ->
  let saved := E.state resv (fun x=>gz_size x<>0) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R m d LB bs FK p g lo B A VA fmt slots args r in
  saved T mx sx dx bx gx fx Rx -> rw_cells psegsAUS mx (scratch sp) [C8 (shadow p 120);C8 (wz(p+120));C8 (wz(p+144))] ->
  let post := GzipPrintfHeadEntryAU.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
  (forall my sy dy bys gy fy Ry v0 v1 v2 c0' c1' c2' c3' c4' c6' c7' v3 v4 v5 v6 F',
    saved (T-1) my sy dy bys gy fy Ry -> M.gzv_saved_avail my sp p ->
    I.implMDA Ry (lift resv (U.hd_bodyk (concat ps) r (0,gy)) dy) sy post
      (M.gzv_msA 0x284 p (pc 0x1c0) sp gp tp v0 v1 v2 a0 c0' c1' c2' c3' c4' (wz(p+144)) c6' c7'
        a2 a1 (wz 1) (wz(p+136)) (wz(p+48)) (shadow p 136) v3 v4 v5 v6 F' fy my)) ->
  I.implMDA Rx (lift resv (model (concat ps) r gx) dx) sx post
    (MS (mkR (pc 0x1c0) (wz(scratch sp)) gp tp u0 u1 u2 (shadow p 48) a0 (wz p) (wz 0) e2 e3 c4 (wz(p+144))
      c6 c7 a2 a1 (wz 1) (wz(p+40)) (wz(p+136)) (wz(p+48)) (shadow p 144) (wz SHB) (shadow p 40)
      (shadow p 136) u3 u4 u5 u6) F (wz AddrAUS.f_gz_comp) fx None mx (seg_rom psegsAUS)).
Proof.
  intros input original bytes budget cursor full empty saved state spilled post next.
  pose proof input as (_ & ptr & _). pose proof state as (_ & _ & wh & size & outer & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & position & _).
  pose proof wh as (mode & rep & have & (working & strict) & owned). pose proof outer as [(_ & _ & _ & _ & _ & _ & _ & sys & _) _].
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sys) as wf.
  destruct (H.data input state) as (positive & low & high & ground & room & ceiling & _ & _ & _ & _ & _ & _ & _ & _ & err & _).
  pose proof (GzCompRunCPf.gz_comp_run_bufs_c gx [] 0 (GzWriteRun.gz_wokw_wokwc gx working) ltac:(lia) size
    ltac:(intros a bad;congruence) (fun _=>eq_refl)) as traces.
  destruct (traces (ZHooksS.gs0 dx) wf) as (pr & ghost & log & eq & _).
  eapply (same_run resv _ (fun hk=>ZIface.sbind (op gx hk) (fun pr=>rest (concat ps) r pr hk))).
  { cbv beta. rewrite U.hd_vac_split with (q:=q) by (first [exact cursor|apply Z.leb_gt;lia]).
    eapply U.hd_sbind_assoc_ret;exact eq. }
  destruct (H.enter input state depth 8 (pc 0x1c0) original ltac:(apply Z.ltb_lt;reflexivity)
    ltac:(apply Z.leb_le;reflexivity) budget eq_refl) as [pin before].
  pose proof (proj1 (GzipPositiveCloseAU.complete resv comp)) as native.
  specialize (native (pc 0x1c0) (wz(scratch sp)) gp tp u0 u1 u2 (shadow p 48) a0 (wz p) (wz 0) e2 e3 c4 (wz(p+144))
    c6 c7 a2 a1 (wz 1) (wz(p+40)) (wz(p+136)) (wz(p+48)) (shadow p 144) (wz SHB) (shadow p 40)
    (shadow p 136) u3 u4 u5 u6 F fx mx L Rx sx dx LB bx FK p gx 0 [] lo B ltac:(apply wa_unsigned;lia) eq_refl ltac:(lia)
    wh
    ltac:(intros a bad count;lia) (fun _=>eq_refl) ltac:(contradiction) ltac:(intros a bad count;lia) pin before).
  eapply (H.bind state _ _ (op gx) (fun pr=>rest (concat ps) r pr) 1 1 2 2 _ (fun pr=>gz_blks (snd (fst pr))) (fun _ _ _=>True) _ post _).
  - lia.
  - exact traces.
  - intros [[v gy] extra] ids (weak & stronger & decrease & cursor' & eqsize & _). cbn [fst snd] in *.
    destruct (stronger working) as (strict' & _ & _ & fits). assert (nz:gz_size gy<>0) by congruence.
    assert (no_input:gz_avail_in gy=0).
    { destruct (U.hd_wok_next gy strict' nz) as (_ & _ & _ & [(z & _) | (k & _ & _ & nonzero & _)]);lia. }
    unfold U.hd_vk;rewrite no_input. exact (U.hd_bodyk_runL (concat ps) r (reset gy) (GzipPrintfHeadCursorAU.valid gy strict' no_input)
      nz (fits err) bytes).
  - intros [[v gy] extra]. apply GzRunFacts.gz_lfr_bind;[|intros x;apply U.hd_bodyk_lfr].
    unfold U.hd_vk;cbv beta iota zeta. apply GzRunFacts.gz_lfr_if;apply GzRunFacts.gz_lfr_ret.
  - exact native.
  - intros [[v gy] extra] dy sy Ry mach (v0 & v1 & v2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F' & fy & my & bys
      & -> & effect & kept & listed & relaxed & bufkeep & strong & at_most & gp' & memory)
      (xs & (weak & stronger & decrease & advance & eqsize & eqpos & eqskip & eqhave) & fresh) old sched cfg count wf'.
    cbn [fst snd] in *. pose proof (strong wh) as writer. destruct (stronger working) as (strict' & perm & self & fits).
    assert (nz:gz_size gy<>0) by congruence. assert (no_input:gz_avail_in gy=0).
    { destruct (U.hd_wok_next gy strict' nz) as (_ & _ & _ & [(z & _) | (k & _ & _ & nonzero & _)]);lia. }
    assert (owns:forall b,In b (gz_blks gy) -> In b (gz_blks gx) \/ DState.d_alloc_n dx<=Z.of_N b).
    { intros b member;apply fresh;eapply Permutation_in;[exact perm|exact member]. }
    assert (pos:gz_pos gy+gz_skip gy+gz_have gy+r<=GzBoundS.GZ_OFF_MAX) by (rewrite eqpos,eqskip,eqhave;exact position).
    assert (after:saved (T-1) my sy dy bys gy fy Ry).
    { eapply (H.restored input state (fun x=>gz_size x<>0) depth 1 (T-1));first [eassumption|lia|reflexivity
      |solve [apply Z.leb_le;reflexivity]|solve [apply Z.ltb_lt;reflexivity]]. }
    pose proof effect as [(_ & inv & _ & _ & arena & _) _].
    destruct (GzipPrintfHeadBufferAU.fields _ _ _ _ _ _ _ _ _ _ writer nz arena)
      as (b & data & k & ib & mapped & positive_base & top & _ & field48 & field136 & field144 & layout).
    rewrite no_input in field144. pose proof (@ATOP_hi rc).
    assert (next_range:0<=GzStateP.gz_ptr_val (LibBlkMapA.ab3_addr k) (gz_next_in gy)<2^64).
    { destruct layout as [null | (i & there & bounds & _)];[rewrite null;cbn;lia|rewrite there;cbn;lia]. }
    pose proof (GzipPrintfHeadFoldAU.spills input state depth my sy dy bys fy Ry _ _ _ effect spilled) as frame.
    destruct (H.data input after) as (_ & _ & _ & _ & _ & _ & rngy & state_fp & blk & _ & size_range & _).
    assert (stack:rng Ry (scratch sp) 128) by (eapply rng_sub;[exact rngy|lia|lia]).
    assert (sh:forall n,0<=n<=248 -> bv_unsigned (shadow p n)=shadow_of(p+n)).
    { intros n bound;apply wa_unsigned;unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia. }
    unfold U.hd_vk. rewrite no_input. apply GzVprintfKitAU.gzv_implMDA_prefixA.
    eapply (GzipPrintfHeadWalkAU.gzv_vac_after_comp_walkA Ry _ (pc 0x1c0) gp tp v0 v1 v2 a0 (wz v) d1 d2 d3 d4 d5 d6 d7 a2 a1 (wz 1)
      v3 v4 v5 v6
      F' fy my p (GzStateP.gz_ptr_val (LibBlkMapA.ab3_addr k) (gz_next_in gy)) (LibBlkMapA.ab3_addr k) (scratch sp));
      first [eassumption|solve [apply sh;lia]|solve [apply wa_unsigned;lia]|lia|left;lia|idtac].
    intros first second third mz edits mono mi newcursor _ _ saved_slots.
    apply evtF_done. eapply next;[|eapply GzipPrintfHeadScratchAU.saved_avail;exact saved_slots].
    eapply (GzipPrintfHeadFoldAU.restored input state (fun x=>gz_size x<>0) depth 1 (T-1) my mz);
      first [eassumption|lia|reflexivity|solve [apply Z.leb_le;reflexivity]|solve [apply Z.ltb_lt;reflexivity]|idtac].
    eapply (GzipPrintfHeadCursorAU.run my mz dy bys p gy b data k);eassumption.
Qed.
End Fold.
