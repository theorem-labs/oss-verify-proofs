(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells ZBridge PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipStackCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzWriteSAU GzRepsCAU GzDpostSeqAU GzVprintfSAU GzOpenSAU GzFkwrInstSAU ArmStmtSAU AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase AMalloc_iface AFake_iface AFpZone AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfOuterDepthAU GzipPrintfFrameAU GzipPrintfNestedAU GzipPrintfCallFrameAU
  GzipPrintfOuterKeepAU GzipRuntimePinAU CharNativeMemoryAU CharNativeRepresentationAU GzPrintfFkAU.
Import ListNotations. Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Fk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module C := GzCallInstSAU.
Module D := GzStackDepthsSA.
Module K := GzipPrintfOuterKeepAU.
Local Notation image := psegsAUS.
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation fake fb := (B.mkABlock (B.ABFake 0) fb 64).
Local Notation sh := shadow_of.
Local Notation wz := (Z_to_bv 64).
Local Notation fp d lib p g := (gzfpA (bmapA (DState.d_blocks d) lib) p g).
Local Notation hand := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin m tp := (GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU m tp).
Local Notation nested := (GzVprintfSAU.GZVPRINTF_DEPTH_A D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A D.GZERROR_STACK_SA D.MEMSET_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU D.ERRNO_STACK_SA D.GZVACATE_STACK_SA D.AMEMMOVE_STACK_SA D.ICVSN_STACK_SA).
Local Notation outer := GzipPrintfOuterDepthAU.depth.
Local Notation saved s4 s3 s2 s1 s0 ra := [C8 s4;C8 s3;C8 s2;C8 s1;C8 s0;C8 ra].
Local Notation header := [C8 (wz 0x41b58ab3);C8 (wz AddrAUS.a_gzprintf_3);C8 (wz AddrAUS.f_gzprintf)].
Local Notation poison := (map (fun z=>C1 (Z_to_bv 8 z)) [241;241;241;241;0;243;243;243]).
Definition writes fb flag := [(fb,fb+8);(sh fb,sh fb+8);(flag,flag+1)].

Section Return.
Context {rc:runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation heap := (H.AHEAP AI).
Definition pre resv := @GzOpenSAU.cpreA rc heap C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA
  C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv).
Definition post := @GzOpenSAU.cpostA rc heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA
  C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA.
Definition ready R m top fb flag s4 s3 s2 s1 s0 ra :=
  0<fb /\ fb+64<2^47 /\ fb mod 8=0 /\ AddrAUS.img_hi<=fb /\ AddrAUS.img_hi<=flag /\
  0<=sh fb /\ sh fb+8<2^47 /\ flag+1<=fb /\ (flag+1<=sh fb \/ sh fb+8<=flag) /\
  (fb+64<=sh fb \/ sh fb+8<=fb) /\ fb+64<=top-128 /\ sh fb+8<=top-128 /\
  mem_inv image m /\ rw_cells image m fb [C8 (wz 0x41b58ab3)] /\ rw_cells image m (sh fb) poison /\
  rw_cells image m (fb+56) [C8 (wz flag)] /\ rw_cells image m flag [C1 (Z_to_bv 8 1)] /\
  rng R fb 64 /\ rng R (sh fb) 8 /\ rng R flag 1 /\ rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) /\
  rw_cells image m (top-96) (saved s4 s3 s2 s1 s0 ra) /\ 128<=top<=2^47 /\ rng R (top-128) 128 /\
  stk image m (top-128) top.

Arguments ready R m top fb flag s4 s3 s2 s1 s0 ra /.

Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation keys := (list (AsanCtrl.aptr*Z*Z)).
Variables (resv:list (Z*Z)) (L:B.alayout) (R:footprint) (m mm:word->option byte) (st:ModelA.PStateA) (d:DS)
  (lb lib:keys) (fk:list B.ablock) (sp tp ra:word) (fc:bv 32) (lo bound fb p:Z) (g:gzst).
Local Notation top := (bv_unsigned sp).
Local Notation q := (top-128).
Local Notation sq := (wz q).
Local Notation fl := (Fk.fflag L 0 fb).
Hypothesis outer_pre:pre resv outer GzVprintfSAU.GZVPRINTF_TICKS_A L R m st d lb lib fk ra sp tp fc lo bound.
Hypothesis history:GzipPrintfNestedAU.history L R (ModelA.psa_m st) (blocks lb lib fk) m mm lo top fb.
Hypothesis old_handle:hand m d lib p g.
Variables (m3:word->option byte) (st':ModelA.PStateA) (d':DS) (lib':keys) (fc':bv 32) (R':footprint) (g':gzst).
Local Notation both := (fun a=>fp d lib p g a \/ fp d' lib' p g' a).
Hypothesis inner_post:post nested sq tp L R lb lib (fk++[fake fb]) both lo mm st' d' m3 lib' fc' bound R'.
Hypothesis new_handle:hand m3 d' lib' p g'.

Lemma guard : forall a,both a -> 0<=a<ATOP /\ ~(B.al_fake L<=a<B.al_fake L+Fk.FAKESZ) /\ forall y,0<=y<2^47 -> a<>sh y.
Proof.
  intros a [old|new].
  - pose proof outer_pre as [(hp & _) _]. exact (K.footprint L R _ d lb lib fk m p g a old_handle hp old).
  - pose proof inner_post as [(_ & _ & _ & _ & hp & _) _]. exact (K.footprint L R' _ d' lb lib' (fk++[fake fb]) m3 p g' a new_handle hp new).
Qed.

Lemma collect s4 s3 s2 s1 s0 rest :
  Fk.afake_rng L R -> rw_cells image mm (q+32) (saved s4 s3 s2 s1 s0 ra ++ rest) ->
  rw_cells image mm fb header -> rw_cells image mm (sh fb) poison -> rw_cells image mm (fb+56) [C8 (wz fl)] ->
  ready R' m3 top fb fl s4 s3 s2 s1 s0 ra.
Proof.
  intros frng frame hdr shcells flagp.
  pose proof outer_pre as [(orig_heap & _ & _ & _ & top_bound & sys & _ & _ & floor & _ & _ & _ & _ & _ & footprints & _) (thread & _ & _ & _ & upper & _ & _ & _ & _ & _ & _ & cap & _)].
  change (ATOP+4096<=lo) in floor. destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room);change (lo<=top-outer) in room.
  assert (deep:128+4096<outer) by (apply Z.ltb_lt;vm_compute;reflexivity).
  pose proof (@ATOP_hi rc);pose proof (@ATOP_lo rc).
  assert (sq_unsigned:bv_unsigned sq=q) by (apply unsigned_lit;lia).
  pose proof history as (? & ? & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & fb_pos & align & geo & base & endfb & _ & _ & _ & stack).
  pose proof (B.ablk_lin _ _ geo) as (fimg & _ & _ & ftop).
  destruct (GzipPrintfNestedAU.bounds fb q geo fb_pos ltac:(lia)) as ((fbq & shq) & shlo & shhi & separated).
  pose proof (proj1 inner_post) as (fpk & inv & _ & _ & hp & _ & apr & _).
  rewrite sq_unsigned in apr.
  pose proof (K.listed lb lib' fk fb) as member.
  destruct (GzFkwrInstSAU.gzv_fflag_SA L R' _ _ m3 0 fb 64 hp member) as (flag_cell & flag_rng & fg & _ & _ & flag_bounds & slot_bounds & _).
  pose proof (B.ablk_lin _ _ fg) as (flimg & fl0 & _ & fltop).
  assert (fl_sep : fl+1<=sh fb \/ sh fb+8<=fl).
  { pose proof (B.ablk_disj_band _ _ fg) as gap.
    pose proof (B.shad_in_band fb ltac:(lia)) as shstart.
    pose proof (B.shad_in_band (fb+56) ltac:(lia)) as shlast.
    rewrite !GzipPrintfNestedAU.shadow_base in shstart,shlast.
    replace (sh(fb+56)) with (sh fb+7) in shlast by (unfold sh;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    unfold B.KLS in *;cbn in gap,shstart,shlast;lia. }
  assert (align8:fb mod 8=0) by (Z.div_mod_to_equations;lia).
  assert (copy:=K.transfer L lb lib fk fb q top tp both mm m3 thread fb_pos align8 geo ltac:(lia) ltac:(lia) ltac:(lia) base endfb guard apr).
  destruct (GzipPrintfNestedAU.fake_ranges L R fb base endfb frng) as [fb_read sh_read].
  assert (fb_rng:rng R' fb 64) by (eapply AFpZone.rng_fpk;[exact fpk|exact fb_read|apply AFpZone.zapart_ablk;exact geo]).
  assert (sh_rng:rng R' (sh fb) 8).
  { eapply AFpZone.rng_fpk;[exact fpk|exact sh_read|apply AFpZone.zapart_fake].
    all:rewrite !GzipPrintfNestedAU.shadow_base;unfold sh,Fk.FAKESZ in *;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia. }
  destruct (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L R R' lo ltac:(lia) ltac:(reflexivity) ltac:(lia) fpk footprints) as (stack_rng & _ & image_rng & _).
  destruct (proj1 (Startup_kit.rw_cells_app image mm fb [C8(wz 0x41b58ab3)] [C8(wz AddrAUS.a_gzprintf_3);C8(wz AddrAUS.f_gzprintf)]) hdr) as [magic _].
  apply Startup_kit.rw_cells_app in frame as [save _].
  assert (full:stk image m3 q top).
  { destruct (GzipStackCells.range_bytes image mm lo top q 128 stack ltac:(lia) ltac:(lia)) as [junk bytes].
    pose proof (copy _ _ bytes ltac:(left;cbn [cells_size csize];lia)) as current.
    pose proof (stk_of_rw_cells image m3 _ _ current) as result;change (stk image m3 q (q+128)) in result;now replace (q+128) with top in result by lia. }
  assert (header_now:rw_cells image m3 fb [C8 (wz 0x41b58ab3)]) by (apply copy;[exact magic|right;left;cbn [cells_size csize];lia]).
  assert (shadow_now:rw_cells image m3 (sh fb) poison) by (apply copy;[exact shcells|right;right;cbn;lia]).
  assert (flag_now:rw_cells image m3 (fb+56) [C8 (wz fl)]) by (apply copy;[exact flagp|right;left;cbn [cells_size csize];lia]).
  assert (saved_now:rw_cells image m3 (top-96) (saved s4 s3 s2 s1 s0 ra)).
  { replace (top-96) with (q+32) by lia. apply copy;[exact save|left;cbn [cells_size csize];lia]. }
  assert (range:rng R' q 128) by (eapply rng_sub;[exact stack_rng|lia|lia]).
  unfold ready. repeat first [assumption|apply conj;[first [assumption|lia]|]].
Qed.

Theorem finish mf :
  top mod 16=0 -> stk image m3 q top -> pin m3 tp ->
  MemRel.agree_out [(fb,64);(sh fb,8);(fl,1)] m3 mf -> (forall x,m3 x<>None -> mf x<>None) ->
  mf (wz fl)=Some(Z_to_bv 8 0) -> munch (writes fb fl) m3 mf -> wmono image m3 mf -> mem_inv image mf ->
  post outer sp tp L R lb lib fk both lo m st' d' mf lib' fc' bound R' /\ hand mf d' lib' p g' /\ pin mf tp.
Proof.
  intros alignment stack pinned away mapped zero changed mono inv.
  pose proof outer_pre as [(orig_heap & _ & _ & _ & top_bound & sys & _ & _ & floor & _) (thread & _ & _ & _ & upper & _ & _ & _ & _ & _ & _ & cap & _)].
  change (ATOP+4096<=lo) in floor. destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room);change (lo<=top-outer) in room.
  assert (deep:128+4096<outer) by (apply Z.ltb_lt;vm_compute;reflexivity).
  pose proof (@ATOP_hi rc);pose proof (@ATOP_lo rc).
  assert (top_strict:top<2^47).
  { destruct (H.AI_layout AI _ _ _ _ _ orig_heap) as (_ & _ & ceiling & _);lia. }
  assert (sq_unsigned:bv_unsigned sq=q) by (apply unsigned_lit;lia).
  assert (q16:q mod 16=0) by (Z.div_mod_to_equations;lia).
  assert (img_q:AddrAUS.img_hi<=q) by lia.
  pose proof (A_dkitF.stk_wmonoA m3 mf q top stack img_q mono) as after_stack.
  destruct history as (mb & ma & w0 & wm0 & inv0 & stack0 & heap0 & sh0 & ag & kept & map1 & sh1 & inv1 &
    hp1 & fb0 & a64 & geo & arena_start & arena_end & w1 & wm1 & inv2 & stack2).
  destruct (GzipPrintfNestedAU.windows L q top fb ltac:(lia) arena_start arena_end) as [frame1 window1].
  pose proof inner_post as [(_ & _ & _ & _ & hp & _) _].
  destruct (GzFkwrInstSAU.gzv_fflag_SA L R' _ _ m3 0 fb 64 hp (K.listed lb lib' fk fb)) as (_ & _ & _ & _ & _ & flag_bounds & _).
  assert (shadow_bounds:sh(B.al_fake L)<=sh fb /\ sh fb+8<=sh(B.al_fake L)+Fk.FAKESZ/8).
  { unfold sh,B.al_fake,Fk.FAKESZ in *;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia. }
  assert (window2:GzPrintfFkAU.gz_fk_okA L q top (writes fb fl)).
  { unfold GzPrintfFkAU.gz_fk_okA,writes. repeat (apply Forall_cons || apply Forall_nil); cbn [fst snd];unfold Fk.FAKESZ in *;intuition lia. }
  split.
  - eapply (GzipPrintfFrameAU.pop resv L R R' m mb ma mm m3 mf st st' d d' lb lib lib' fk ra sp sq tp fc fc' lo bound fb both both
        [(q,top)] (GzipPrintfCallFrameAU.call_writes q fb) (writes fb fl));rewrite ?sq_unsigned;fold top;
      try solve [assumption|apply Z.ltb_lt;vm_compute;reflexivity|change GzWriteDSAU.GZPRINTF_FRAME_AU with 128;lia|lia].
    + constructor;[left;cbn;lia|constructor].
    + intros x touch;left;exact touch.
    + intros x range touch. change (top-outer<=x<top) in range. destruct (guard _ touch) as (_ & _ & shadow). apply (shadow x ltac:(lia));reflexivity.
  - split.
    + eapply (CharNativeRepresentationAU.handle_kept m3 mf d' lb lib' (fk++[fake fb]) p g');[exact new_handle|exact mono|].
      eapply (CharNativeMemoryAU.allocated_bytes L R' (ModelA.psa_m st') _ m3 mf lo top q hp);try solve [assumption|lia|Z.div_mod_to_equations;lia].
      eapply munch_weaken;[|exact changed]. intros a outside.
      unfold CharNativeMemoryAU.windows,CharNativeMemoryAU.ranges in outside. unfold writes.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd] in outside |- *. clear -outside arena_start arena_end flag_bounds shadow_bounds.
      unfold Fk.FAKESZ in *. intuition lia.
    + rewrite thread in pinned |- *.
      eapply (GzipPrintfFrameAU.preserve_pin L R' (ModelA.psa_m st') _ m3 mf q top); [exact hp|unfold GzCallAU.GZA_PAGE;lia|exact window2|exact changed|exact mono|exact pinned].
Qed.

Lemma returned mf r gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 regs :
  post outer sp tp L R lb lib fk both lo m st' d' mf lib' fc' bound R' /\ hand mf d' lib' p g' /\ pin mf tp ->
  GzCallAU.gz_bkeepA d d' lib both -> GzCallAU.gz_lkeepA d d' lib lib' ->
  let machine:=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    regs (ret_pc ra) fc' None mf (seg_rom image) in
  GzVprintfSAU.gzv_postA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
    GzRhinvCAU.gz_rhinvCA outer ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L lb lib fk lo bound p m R g d
    ((r,g'),d') st' R' machine /\ pin mf tp.
Proof.
  intros (cp & ah & strong) bk lk machine. split;[|exact strong].
  exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,regs,fc',mf,lib'.
  exact (conj eq_refl (conj cp (conj bk (conj lk ah)))).
Qed.

End Return.
Arguments collect {rc resv L R m mm st d lb lib fk sp tp ra fc lo bound fb p g} outer_pre history old_handle
  {m3 st' d' lib' fc' R' g'} inner_post new_handle {s4 s3 s2 s1 s0 rest}.
Arguments finish {rc resv L R m mm st d lb lib fk sp tp ra fc lo bound fb p g} outer_pre history old_handle
  {m3 st' d' lib' fc' R' g'} inner_post new_handle {mf}.
