(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzDpostSeqAU ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcAllocateAU GzipGetcFrameAU GzipPrintfNestedAU GzPrintfFkAU CharNativeClientsAU CharNativeMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFkwrInstSAU AFakeOkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_keepWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require SmOcc6a RtCellsA FrameA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU AciLocaleSAU AFake_iface ABase.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation RA := (wz (AddrAUS.f_gzgetc+0x64)).

Local Notation thread := (wz C.gzc_RATPA).

Local Notation sh := ShadowA.shadow_of.
Module Fk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module Walk := GzipGetcFrameAU.
Module N := GzipPrintfNestedAU.
Module Mem := CharNativeMemoryAU.
Local Notation fake f := (B.mkABlock (B.ABFake 0) f 64).
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).
Section Start.
Context {rc : runConstT}.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Variable resv : list (Z * Z).
Variables depth ticks : Z.
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
    (fun l => H.aresv_ok l resv) depth ticks).
Definition ready L R m mm st blocks top lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 (s8:word) :=
  0<fb /\ fb mod 64=0 /\ B.ablk fb (fb+64) /\ B.al_fake L<=fb /\ fb+64<=B.al_fake L+Fk.FAKESZ /\
  heap L R st (fake fb::blocks) mm /\ mem_inv image mm /\ wmono image m mm /\
  munch (Mem.completed (B.al_fake L) lo top) m mm /\ CharNativeClientsAU.keeps_fake blocks m mm /\
  rw_cells image mm (top-80) [C8 s8; C8 s7;C8 s6;C8 s5;C8 s4;C8 s3;C8 s2;C8 s1;C8 s0;C8 ra] /\
  rw_cells image mm fb [C8 (wz 0x41b58ab3); C8 (wz AddrAUS.a_gzgetc_3); C8 (pc 0)] /\
  rw_cells image mm (sh fb) (map (fun z=>C1 (Z_to_bv 8 z)) [241;241;241;241;1;243;243;243]) /\
  rw_cells image mm (fb+56) [C8 (wz (Fk.fflag L 0 fb))].

Theorem enter L R m st d lb lib fk lo bound (Q:machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) :
  let top := bv_unsigned sp in let q := 32 * ((top-96)/32) in let blocks := GzCallAU.gz_blocksA lb lib fk in
  4224<=depth -> pre L R m st d lb lib fk ra sp tp fc lo bound -> O.sm_free L blocks 0 ->
  (forall mm fb i0 i1 i2 x4 x5 x6 x7 i3 i4 i5 i6, ready L R m mm (ModelA.psa_m st) blocks top lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
    evtF image R Q (MS (mkR RA (wz q) gp tp i0 i1 i2 (wz top) (wz q) (wz (-1)) (wz AddrAUS.a_gzgetc_3) (pc 0)
      (wz (-13)) x4 x5 x6 x7 (wz fb) a0 s4 (wz fb) (wz ShadowA.SHB) (wz (sh fb)) s8 s9 s10 s11 i3 i4 i5 i6)
      fr (pc 0xfc) fc None mm (seg_rom image))) ->
  evtF image R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6) fr (pc 0) fc None m (seg_rom image)).
Proof.
  intros top q blocks deep outer free next.
  pose proof outer as [(hp & _ & _ & _ & spbound & sys & _ & _ & floor & _ & _ & _ & _ & _ & fp & _)
     (_ & al & _ & _ & _ & _ & _ & _ & _ & _ & _ & below & _)].
  change (ATOP+4096<=lo) in floor. destruct fp as (full & _ & img & _). fold blocks in hp.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room). fold top in stack,room,below,spbound,al.
  assert (range:top-112<=q<=top-96) by (unfold q; Z.div_mod_to_equations;lia).
  assert (q8:q mod 8=0) by (unfold q; Z.div_mod_to_equations;lia).
  assert (high:top<2^47) by (pose proof (ALayout.ao_stack L (proj1 hp)) as (_ & _ & h & _);lia).
  pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc). assert (imglo : AddrAUS.img_hi<=lo) by lia.
  assert (uq:bv_unsigned (wz q)=q) by (apply wa_unsigned;lia).
  pose proof (AInstanceFSAU.AHI_fake_geo _ _ _ _ _ hp) as (_ & arena & _).
  pose proof hp as native_heap. rewrite AInstanceFSAU.AI_SA_E in native_heap.
  pose proof (proj1 (AFakeOkAU.afake_factsAU _ _ _ _ _ _ native_heap)) as fake_rng.
  eapply (GzipGetcAllocateAU.enter resv depth ticks); try solve [eassumption|unfold FrameA.SM_STK;lia].
  intros mb j ms mu0 wm0 hp0 stk0 mi0 sh0 saved
    (fb & i0 & i1 & i2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & i3 & i4 & i5 & i6 & ma &
      -> & outside & keep & mapped & sh1 & mi1 & fpos & aligned & ok & start & finish & hp1 & sz & sw & j0 & j1 & j2 & junk & allocated).
  fold top in outside,sh1,mu0,wm0,sh0,saved |- *. fold q in outside,sh1,sh0,saved |- *. rewrite ?uq in outside,sh1.
  change (B.ablk fb (fb+64)) in ok. change (fb+64<=B.al_fake L+Fk.FAKESZ) in finish.
  change (rw_cells image ma fb [C8 j0;C8 j1;C8 j2;CB 32 junk;C8 (wz (Fk.fflag L 0 fb))]) in allocated.
  destruct (N.bounds fb q ok fpos ltac:(lia)) as ((fq & sq) & slo & shi & apart).
  pose proof (B.ablk_lin _ _ ok) as (_ & _ & _ & fhi). assert (f8:fb mod 8=0) by (Z.div_mod_to_equations;lia).
  destruct (N.fake_ranges L R fb start finish fake_rng) as (rf & rs).
  pose proof (stk_of_rw_cells image ma _ _ allocated) as fs. pose proof (N.shadow_stack ma fb f8 sz sw) as ss.
  pose proof (A_dkitF.stk_wmonoA m mb lo top stack imglo wm0) as full0.
  pose proof (GzPrintfFkAU.stk_monoA mb ma lo top mapped full0) as full1.
  assert (small:stk image ma (q+8) (q+8+8)).
  { destruct (stk_split image ma lo (q+8+8) top full1 ltac:(lia)) as [first _].
    exact (proj2 (stk_split image ma lo (q+8) _ first ltac:(lia))). }
  assert (rr:rng R (q+8) 8) by (eapply rng_sub; [exact full|lia|lia]).
  assert (ret:ret_pc RA=RA) by (apply bv_eq;reflexivity). rewrite ret.
  eapply Walk.run;try solve [eassumption|lia].
  intros mm stores wm2 mi2 slot header shadow. eapply next.
  pose proof (GzPrintfFkAU.sm_munchA L mb ma q ltac:(unfold FrameA.SM_STK;lia) outside sh0 sh1) as mu1.
  pose proof (GzPrintfFkAU.wmono_of_mappedA _ _ mapped) as wm1.
  assert (whole:wmono image m mm) by exact (wmono_trans image _ _ _ (wmono_trans image _ _ _ wm0 wm1) wm2).
  pose proof (B.ablk_lin _ _ arena) as (alo & az & arena_end & ahi).
  assert (ash:sh (B.al_fake L)+Fk.FAKESZ/8<=q).
  { unfold ShadowA.shadow_of,ShadowA.SHB. rewrite Z.shiftr_div_pow2 by lia. unfold Fk.FAKESZ in *. Z.div_mod_to_equations;lia. }
  assert (sh_range:sh (B.al_fake L)<=sh fb /\ sh fb+8<=sh (B.al_fake L)+Fk.FAKESZ/8).
  { unfold ShadowA.shadow_of. rewrite !Z.shiftr_div_pow2 by lia. unfold Fk.FAKESZ in *. Z.div_mod_to_equations;lia. }
  set (jbase:=q+8-16). assert (j8:jbase mod 8=0) by (unfold jbase;Z.div_mod_to_equations;lia).
  assert (e:(fb=?0)=false) by (apply Z.eqb_neq;lia).
  assert (marked:heap L R (ModelA.psa_m st) (fake fb::blocks) mm).
  { pose proof (Mem.marked_heap L R (ModelA.psa_m st) blocks ma mm lo top jbase fb) as law.
    cbv zeta in law; rewrite e in law. eapply law;try solve [eassumption|unfold jbase;lia|intuition].
    unfold Walk.writes in stores. cbn [app]. replace (jbase+16) with (q+8) by (unfold jbase;lia).
    replace (jbase+24) with (q+8+8) by (unfold jbase;lia). exact stores. }
  unfold ready. split;[exact fpos|]. split;[exact aligned|]. split;[exact ok|]. split;[exact start|]. split;[exact finish|].
  split;[exact marked|]. split;[exact mi2|]. split;[exact whole|]. split.
  - intros a away. unfold Mem.completed in away. unfold Walk.writes in stores. clear -away stores mu1 mu0 range room deep sh_range start finish. rewrite stores,mu1,mu0;
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd] in *; unfold FrameA.SM_STK in *;intuition lia.
  - split.
    + pose proof (CharNativeClientsAU.marked L R (ModelA.psa_m st) blocks m mb ma mm fb lo top jbase) as law.
      cbv zeta in law;rewrite e in law. eapply law;[exact marked|exact floor|unfold jbase;lia|unfold jbase;lia|exact high|exact j8|exact mu0| |].
      { intros a arange [inside|(y & inside & eq)].
        - apply keep;[exact arange|now left].
        - apply keep;[exact arange|right;exists y;split;[exact inside|now rewrite <-N.shadow_base]]. }
      unfold Walk.writes in stores. cbn [app]. replace (jbase+16) with (q+8) by (unfold jbase;lia).
        replace (jbase+24) with (q+8+8) by (unfold jbase;lia). exact stores.
    + split.
      * pose proof (proj2 (proj1 (Stdio_pure.rw_cells_app image mb (top-96) [C8 (wz 0);CB 8 j] _) saved)) as spill.
        replace (top-80) with (top-96+16) by lia.
        eapply rw_cells_transport; [|exact stores|exact wm2|unfold Walk.writes;cbn [disjoint_from fst snd cells_size csize];lia].
        eapply rw_cells_transport; [exact spill|exact mu1|exact wm1|cbn [disjoint_from fst snd cells_size csize];lia].
      * split;[exact header|]. split;[exact shadow|].
        pose proof (proj2 (proj1 (Stdio_pure.rw_cells_app image ma fb [C8 j0;C8 j1;C8 j2;CB 32 junk] _) allocated)) as ptr.
        eapply rw_cells_transport;[exact ptr|exact stores|exact wm2|unfold Walk.writes;cbn [disjoint_from fst snd cells_size csize];lia].
Qed.
End Start.
