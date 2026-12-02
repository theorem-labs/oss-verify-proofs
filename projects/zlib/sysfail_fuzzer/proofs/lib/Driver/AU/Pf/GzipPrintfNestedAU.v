(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval FP PropExec MState Mem Frame Cells Step ZBridge Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzDpostSeqAU GzVprintfSAU GzCallAU ShadowA ShadowWrA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU AciLocaleSAU ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzPrintfFkAU GzipPrintfFrameAU GzipPrintfCallFrameAU GzipPrintfAllocateAU GzipPrintfOuterDepthAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
Import ListNotations.
Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Fk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module C := GzCallInstSAU.
Module D := GzStackDepthsSA.
Local Notation image := psegsAUS.
Local Notation wz := (Z_to_bv 64).
Local Notation sh := ShadowA.shadow_of.
Local Notation block f := (B.mkABlock (B.ABFake 0) f 64).
Local Notation writes := GzipPrintfCallFrameAU.call_writes.

Lemma shadow_base a : AsanEmbed.shad a = sh a.
Proof. unfold AsanEmbed.shad,AsanEmbed.ASHOFF,ShadowA.shadow_of,ShadowA.SHB. lia. Qed.

Section Frame.
Context {rc : runConstT}.
Lemma windows L q top fb :
  q+32 <= top -> B.al_fake L <= fb -> fb+64 <= B.al_fake L + Fk.FAKESZ ->
  GzPrintfFkAU.gz_fk_okA L q top (writes q fb) /\
  GzPrintfFkAU.gz_fkl_okA [block fb] q top (writes q fb).
Proof.
  intros room first last.
  assert (range : sh (B.al_fake L) <= sh fb /\ sh fb+8 <= sh (B.al_fake L)+Fk.FAKESZ/8).
  { unfold ShadowA.shadow_of. rewrite !Z.shiftr_div_pow2 by lia.
    unfold B.al_fake,Fk.FAKESZ in *. Z.div_mod_to_equations; lia. }
  split; unfold GzPrintfFkAU.gz_fk_okA,GzPrintfFkAU.gz_fkl_okA,writes;
    repeat (apply Forall_cons || apply Forall_nil); cbn [fst snd].
  all: first [left;lia | right;left;lia | right;right;lia |
    right; exists 0,fb,64; split; [now left|first [left;lia|right;split; apply Z.le_refl]]].
Qed.

Lemma bounds fb q :
  B.ablk fb (fb+64) -> 0 < fb -> ATOP+4096<=q ->
  (fb+64<=q /\ sh fb+8<=q) /\ 0<=sh fb /\ sh fb+8<2^47 /\ (sh fb+8<=fb \/ fb+64<=sh fb).
Proof.
  intros valid positive stack.
  pose proof (B.ablk_lin _ _ valid) as (_ & _ & end_fb & hi).
  pose proof (B.ablk_disj_band _ _ valid) as cases.
  pose proof (B.shad_in_band fb ltac:(lia)) as low.
  pose proof (B.shad_in_band (fb+56) ltac:(lia)) as high.
  rewrite !shadow_base in low,high.
  replace (sh (fb+56)) with (sh fb+7) in high by
    (unfold ShadowA.shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  pose proof (@ATOP_lo rc). unfold B.KLS in *. cbn in cases, low, high. lia.
Qed.

Lemma shadow_stack m fb :
  fb mod 8=0 -> ShadowA.shz0 image m fb 64 -> ShadowWrA.shw image m fb 64 ->
  stk image m (sh fb) (sh fb+8).
Proof.
  intros aligned clear writable.
  assert (size : ShadowA.nshz fb 64=8%nat).
  { unfold ShadowA.nshz. rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations;lia. }
  unfold ShadowA.shz0 in clear. unfold ShadowWrA.shw in writable. rewrite size in clear,writable.
  apply (stk_of_rw_cells image m (sh fb) [CB 8 (repeat (Z_to_bv 8 0) 8)]).
  split; [split; [cbn;tauto|exact clear]|exact writable].
Qed.

Lemma fake_ranges L R fb :
  B.al_fake L <= fb -> fb+64 <= B.al_fake L + Fk.FAKESZ -> Fk.afake_rng L R ->
  rng R fb 64 /\ rng R (sh fb) 8.
Proof.
  intros low high (whole & shadows & _). split; [eapply rng_sub; [exact whole|lia|lia]|].
  rewrite shadow_base in shadows.
  change (AsanEmbed.shlen Fk.FAKESZ) with (Fk.FAKESZ / 8) in shadows.
  eapply rng_sub; [exact shadows| |]; unfold ShadowA.shadow_of,B.al_fake,Fk.FAKESZ in *;
    rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations;lia.
Qed.
End Frame.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
Local Notation pc off := (wz (AddrAUS.f_gzprintf+off)).
Local Notation heap := (H.AHEAP AInstanceFSAU.AI_SA).
Local Notation nested_depth := (GzVprintfSAU.GZVPRINTF_DEPTH_A D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA
    TrampSysStmt2SAU.WRITE_DEPTH_A D.GZERROR_STACK_SA D.MEMSET_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU D.ERRNO_STACK_SA
    D.GZVACATE_STACK_SA D.AMEMMOVE_STACK_SA D.ICVSN_STACK_SA).

Section Nested.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Local Notation pre depth := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
    (fun l => H.aresv_ok l resv) depth GzVprintfSAU.GZVPRINTF_TICKS_A).
Local Notation pin m := (GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU m (wz C.gzc_RATPA)).
Local Notation arena_windows L q := [(B.al_fake L,B.al_fake L+Fk.FAKESZ);
    (sh (B.al_fake L),sh (B.al_fake L)+Fk.FAKESZ/8); (q-FrameA.SM_STK,q)].

Definition history L R st blocks m mm lo top fb :=
  let q := top-128 in exists mb ma,
    munch [(q,top)] m mb /\ wmono image m mb /\ mem_inv image mb /\ stk image mb lo top /\
    heap L R st blocks mb /\ StackA.stk_shz0 image mb q FrameA.SM_STK /\
    MemRel.agree_out (FrameA.fake_out L ++ StackA.stk_out q FrameA.SM_STK) mb ma /\ FrameA.fk_keep blocks mb ma /\
    (forall x, mb x <> None -> ma x <> None) /\ StackA.stk_shz0 image ma q FrameA.SM_STK /\ mem_inv image ma /\
    heap L R st (block fb :: blocks) ma /\ 0 < fb /\ fb mod 64 = 0 /\ B.ablk fb (fb+64) /\
    B.al_fake L <= fb /\ fb+64 <= B.al_fake L+Fk.FAKESZ /\
    munch (writes q fb) ma mm /\ wmono image ma mm /\ mem_inv image mm /\ stk image mm lo top.

Theorem enter L R m st d lb lib fk lo bound (Q : machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fr : bvmap 5 word) (fc : bv 32) :
  let top := bv_unsigned sp in let q := top-128 in let blocks := GzCallAU.gz_blocksA lb lib fk in
  pre GzipPrintfOuterDepthAU.depth L R m st d lb lib fk ra sp tp fc lo bound -> top mod 32 = 0 ->
  FrameOccA.sm_free L blocks 0 -> Fk.afake_rng L R -> B.ablk (B.al_fake L) (B.al_fake L+Fk.FAKESZ) -> pin m ->
  (forall fb mm i0 i1 i2 x5 x6 x7 i3 i4 i5 i6,
    history L R (ModelA.psa_m st) blocks m mm lo top fb ->
    pre nested_depth L R mm st d lb lib (fk++[block fb]) (pc 0x114) (wz q) tp fc lo bound ->
    pin mm ->
    rw_cells image mm (q+32) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
    rw_cells image mm (q+24) [C8 (wz fb)] ->
    rw_cells image mm fb [C8 (wz 0x41b58ab3);C8 (wz AddrAUS.a_gzprintf_3);C8 (wz AddrAUS.f_gzprintf)] ->
    rw_cells image mm (sh fb) (map (fun z=>C1 (Z_to_bv 8 z)) [241;241;241;241;0;243;243;243]) ->
    rw_cells image mm (fb+56) [C8 (wz (Fk.fflag L 0 fb))] -> rw_cells image mm (fb+32) [C8 (wz (top-48))] ->
    evtF image R Q (MS (mkR (pc 0x114) (wz q) gp tp i0 i1 i2 (wz (top-48)) (wz q) a0 a1 (wz (top-48))
      (wz AddrAUS.a_gzprintf_3) (wz AddrAUS.f_gzprintf) x5 x6 x7 (wz fb) (wz (sh fb)) (wz fb) s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6)
      fr (wz AddrAUS.f_gzvprintf) fc None mm (seg_rom image))) ->
  evtF image R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (wz AddrAUS.f_gzprintf) fc None m (seg_rom image)).
Proof.
  intros top q blocks outer align free fake arena pin0 next.
  pose proof outer as [(_ & _ & _ & _ & spbound & sys & _ & _ & floor & _ & _ & _ & _ & _ & fp & _)
    (_ & _ & _ & _ & upper & _ & _ & _ & _ & _ & _ & below & _)].
  change (ATOP+4096<=lo) in floor. destruct fp as (full & _ & img & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room).
  fold top in stack,room,below,spbound. assert (4096+128<=GzipPrintfOuterDepthAU.depth) as deep by (apply Z.leb_le;vm_compute;reflexivity).
  pose proof (@ATOP_lo rc) as positive. pose proof (@ATOP_hi rc) as atop_hi.
  assert (0<=q<2^64) as qbounds by (unfold q;lia).
  assert (unsigned : bv_unsigned (wz q)=q) by (rewrite unsigned_lit by lia;reflexivity).
  assert (imglo : AddrAUS.img_hi<=lo) by lia.
  eapply GzipPrintfAllocateAU.enter; try eassumption.
  intros mb before ms mu0 wm0 heap0 stack0 mi0 pin_b sh0 saved
     (fb & i0 & i1 & i2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & i3 & i4 & i5 & i6 & ma &
      -> & outside & keep & mapped & sh1 & mi1 & fpos & aligned & ok & start & finish & heap1 & sz & sw & j0 & j1 & j2 & junk & allocated).
  fold top in outside,sh1,mu0,wm0,sh0,saved |- *. fold q in outside,sh1,mu0,sh0,saved |- *. rewrite ?unsigned in outside,sh1.
  change (B.ablk fb (fb+64)) in ok. change (fb+64<= B.al_fake L+Fk.FAKESZ) in finish.
  change (rw_cells image ma fb [C8 j0;C8 j1;C8 j2;CB 32 junk;C8 (wz (Fk.fflag L 0 fb))]) in allocated.
  pose proof (bounds fb q ok fpos ltac:(unfold q;lia)) as ((before_q & shadow_q) & slo & shi & apart).
  pose proof (B.ablk_lin _ _ ok) as (_ & _ & _ & fhi).
  assert (q8:q mod 8=0) by (unfold q;Z.div_mod_to_equations;lia).
  assert (f8:fb mod 8=0) by (Z.div_mod_to_equations;lia).
  pose proof (fake_ranges L R fb start finish fake) as (rf & rs).
  pose proof (stk_of_rw_cells image ma _ _ allocated) as fake_stack.
  pose proof (shadow_stack ma fb f8 sz sw) as shadow_bytes.
  pose proof (A_dkitF.stk_wmonoA m mb lo top stack imglo wm0) as full0.
  pose proof (GzPrintfFkAU.stk_monoA mb ma lo top mapped full0) as full1.
  assert (small:stk image ma (q+24) (q+32)).
  { destruct (stk_split image ma lo (q+32) top full1 ltac:(unfold q;lia)) as [first _].
    exact (proj2 (stk_split image ma lo (q+24) (q+32) first ltac:(unfold q;lia))). }
  assert (rr : rng R (q+24) 8).
  { eapply rng_sub; [exact full|unfold q;lia|unfold q;lia]. }
  assert (ret : ret_pc (pc 0x70) = pc 0x70) by (apply bv_eq;reflexivity). rewrite ret.
  eapply GzipPrintfCallFrameAU.to_gzvprintf; try solve [eassumption|unfold q;lia].
  intros mm stores wm2 mi2 ptr header shadow args.
  pose proof (A_dkitF.stk_wmonoA ma mm lo top full1 imglo wm2) as full2.
  destruct (windows L q top fb ltac:(unfold q;lia) start finish) as (regions & frame).
  eapply next; try eassumption.
  - exists mb,ma. repeat (apply conj;[assumption|]). assumption.
  - eapply (GzipPrintfFrameAU.push resv L R m mb ma mm st d lb lib fk ra (pc 0x114) sp (wz q) tp fc lo bound fb [(q,top)] (writes q fb));
      rewrite ?unsigned; fold top; try solve [eassumption|reflexivity|unfold q;change GzWriteDSAU.GZPRINTF_FRAME_AU with 128;lia|
      unfold q;Z.div_mod_to_equations;lia|apply Z.ltb_lt;vm_compute;reflexivity].
    unfold GzDpostSeqAU.gz_wfx_okA. constructor; [left;cbn;lia|constructor].
  - assert (pin1 : pin ma).
    { eapply (GzipPrintfFrameAU.allocate_pin L R _ blocks mb ma q); [exact heap0|unfold q,FrameA.SM_STK,GzCallAU.GZA_PAGE;lia|
        exact outside|exact sh0|exact sh1|exact mapped|exact pin_b]. }
    eapply (GzipPrintfFrameAU.preserve_pin L R _ (block fb::blocks) ma mm q top); [exact heap1|unfold q,GzCallAU.GZA_PAGE;lia|
      exact regions|exact stores|exact wm2|exact pin1].
  - pose proof (proj2 (proj1 (Stdio_pure.rw_cells_app image mb q [C8 (wz 0);CB 24 before] _) saved)) as saved_b.
    change (rw_cells image mb (q+32) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]) in saved_b.
    pose proof (GzPrintfFkAU.sm_munchA L mb ma q ltac:(unfold q,FrameA.SM_STK;lia) outside sh0 sh1) as stores1.
    pose proof (GzPrintfFkAU.wmono_of_mappedA _ _ mapped) as wm1.
    pose proof (B.ablk_lin _ _ arena) as (alo & az & arena_end & arena_hi).
    assert (shadow_end : sh (B.al_fake L)+Fk.FAKESZ/8<=q).
    { unfold ShadowA.shadow_of,ShadowA.SHB. rewrite Z.shiftr_div_pow2 by lia.
      unfold Fk.FAKESZ in *. Z.div_mod_to_equations;lia. }
    eapply rw_cells_transport; [|exact stores|exact wm2|unfold writes;cbn [disjoint_from fst snd cells_size csize];lia].
    eapply rw_cells_transport; [exact saved_b|exact stores1|exact wm1|cbn [disjoint_from fst snd cells_size csize];lia].
  - pose proof (proj2 (proj1 (Stdio_pure.rw_cells_app image ma fb [C8 j0;C8 j1;C8 j2;CB 32 junk] _) allocated)) as flag_ptr.
    eapply rw_cells_transport;[exact flag_ptr|exact stores|exact wm2|].
    unfold writes;cbn [disjoint_from fst snd cells_size csize];lia.
Qed.
End Nested.
