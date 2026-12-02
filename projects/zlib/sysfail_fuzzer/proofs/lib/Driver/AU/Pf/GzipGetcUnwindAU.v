(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzFkwrInstSAU ShadowA AFakeOkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AFake_iface ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcHeadAU GzipGetcRetireAU GzipPrintfNestedAU
  CharNativeMemoryAU CharNativeClientsAU CharNativeCleanupAU CharNativePostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Fk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module N := GzipPrintfNestedAU.
Module Mem := CharNativeMemoryAU.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).
Local Notation sh := ShadowA.shadow_of.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcCallFrameAU CharPrivateFrameAU CharNativeRepresentationAU.
Local Notation fake f := (B.mkABlock (B.ABFake 0) f 64).
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Open Scope Z_scope.
Section Return.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Variable resv : list (Z*Z).
Variables depth ticks : Z.
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
    (fun l => H.aresv_ok l resv) depth ticks).
Theorem retire L R R' m mm now st st' d d' lb lib lib' fk lo bound (Q:machine_state->Prop) fb p g'
    (ra sp gp tp t0 t1 t2 s0 s1 value a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      ra' sp' s1' s3' s4' s8':word) (fr:bvmap 5 word) (fc fc':bv 32) :
  let top:=bv_unsigned sp in let q:=32*((top-96)/32) in let fl:=Fk.fflag L 0 fb in
  4224<=depth -> pre L R m st d lb lib fk ra sp tp fc lo bound ->
  GzipGetcHeadAU.ready L R m mm (ModelA.psa_m st) (blocks lb lib fk) top lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
  AFpZone.fpk L R R' -> heap L R' (ModelA.psa_m st') (blocks lb lib' (fake fb::fk)) now ->
  mem_inv image now -> handle now d' lib' p g' ->
  DrvAgree.magree image (fun a=>CharPrivateFrameAU.protected (fake fb::fk) q a /\ a<>fb+32) mm now ->
  (forall mf, mem_inv image mf -> wmono image now mf -> munch (GzipGetcRetireAU.retired fb (sh fb) fl) now mf ->
    munch (Mem.completed (B.al_fake L) lo top) now mf -> heap L R' (ModelA.psa_m st') (blocks lb lib' fk) mf ->
    handle mf d' lib' p g' ->
    evtF image R' Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 value (wz fl) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc' None mf (seg_rom image))) ->
  evtF image R' Q (MS (mkR ra' sp' gp tp t0 t1 t2 (wz top) s1' value a1 a2 a3 a4 a5 a6 a7
    (wz fb) s3' s4' (wz fb) (wz ShadowA.SHB) (wz (sh fb)) s8' s9 s10 s11 t3 t4 t5 t6)
    fr (pc 0x264) fc' None now (seg_rom image)).
Proof.
  intros top q fl deep outer first pk wrapped inv hand unchanged next.
  pose proof first as (live & a64 & geo & beg & last & _).
  assert (hp:heap L R' (ModelA.psa_m st') (fake fb::blocks lb lib' fk) now).
  { unfold blocks in *. eapply H.AI_perm;[apply Permutation_sym,Permutation_middle|exact wrapped]. }
  pose proof outer as [(orig_hp & _ & _ & _ & sp_bound & sys & _ & _ & floor & _ & _ & _ & _ & _ & fp & _)
    (_ & al & _ & _ & _ & _ & _ & _ & _ & _ & _ & cap & _)].
  change (ATOP+4096<=lo) in floor. destruct fp as (full & _ & img & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  fold top in cap,al,sp_bound,room. pose proof (@ATOP_lo rc).
  assert (high:top<2^47) by (pose proof (ALayout.ao_stack L (proj1 orig_hp)) as (_ & _ & h & _);lia).
  assert (qr:top-112<=q<=top-96) by (unfold q;Z.div_mod_to_equations;lia).
  assert (qa:q mod 8=0) by (unfold q;Z.div_mod_to_equations;lia).
  assert (realsp:wz top=sp) by apply Z_to_bv_bv_unsigned.
  pose proof (B.ablk_lin _ _ geo) as (fimg & _ & _ & ftop).
  destruct (N.bounds fb q geo live ltac:(lia)) as ((fbq & shq) & shlo & shhi & separated).
  assert (f8:fb mod 8=0) by (Z.div_mod_to_equations;lia).
  pose proof hp as allocated. rewrite AInstanceFSAU.AI_SA_E in allocated.
  pose proof (proj1 (AFakeOkAU.afake_factsAU _ _ _ _ _ _ allocated)) as ranges.
  destruct (N.fake_ranges L R' fb beg last ranges) as (rf & rs).
  destruct (GzFkwrInstSAU.gzv_fflag_SA L R' _ _ now 0 fb 64 hp (or_introl eq_refl))
     as (flag_cell & flag_rng & fg & _ & _ & flag_bounds & slot_bounds & _).
  fold fl in flag_cell,flag_rng,fg,flag_bounds.
  pose proof (B.ablk_lin _ _ fg) as (flimg & fl0 & _ & fltop).
  assert (fs:fl+1<=sh fb \/ sh fb+8<=fl).
  { pose proof (B.ablk_disj_band _ _ fg) as gap.
    pose proof (B.shad_in_band fb ltac:(lia)) as start_band.
    pose proof (B.shad_in_band (fb+56) ltac:(lia)) as final.
    rewrite !N.shadow_base in start_band,final.
    replace (sh(fb+56)) with (sh fb+7) in final by (unfold sh;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    unfold B.KLS in *;cbn in gap,start_band,final;lia. }
  assert (shimg:AddrAUS.img_hi<=sh fb) by (unfold sh,ShadowA.SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  destruct (GzipGetcCallFrameAU.cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fk q now first qr ltac:(lia) high unchanged)
    as (save & hdr & lifetime & ptr).
  pose proof (proj1 (proj1 (Stdio_pure.rw_cells_app image now fb [C8(wz 0x41b58ab3)] _ ) hdr)) as magic.
  assert (rr:rng R' (top-96) 96).
  { eapply AFpZone.rng_fpk;[exact pk|eapply rng_sub;[exact full|lia|lia]|apply AFpZone.zapart_atop;lia]. }
  assert (ri:rng R' AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
  { eapply AFpZone.rng_fpk;[exact pk|exact img|apply AFpZone.zapart_img;change (AddrAUS.img_lo+(AddrAUS.img_hi-AddrAUS.img_lo)<=AddrAUS.img_hi);lia]. }
  eapply GzipGetcRetireAU.run with (flag:=fl) (ra:=ra) (s0:=s0) (s1:=s1) (s2:=s2) (s3:=s3) (s4:=s4)
    (s5:=s5) (s6:=s6) (s7:=s7) (s8:=s8)
    (b0:=Z_to_bv 8 241) (b1:=Z_to_bv 8 241) (b2:=Z_to_bv 8 241) (b3:=Z_to_bv 8 241)
    (b4:=Z_to_bv 8 1) (b5:=Z_to_bv 8 243) (b6:=Z_to_bv 8 243) (b7:=Z_to_bv 8 243);try solve [eassumption|lia].
  intros mf stores wm mi mapped outside cleared. rewrite realsp.
  assert (sh_range:sh (B.al_fake L)<=sh fb /\ sh fb+8<=sh (B.al_fake L)+Fk.FAKESZ/8).
  { unfold sh,Fk.FAKESZ in *;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia. }
  assert (released:heap L R' (ModelA.psa_m st') (blocks lb lib' fk) mf).
  { eapply (GzFkwrInstSAU.gzv_frel_SA L R' _ (blocks lb lib' fk) now mf 0 fb);eassumption. }
  assert (final_writes:munch (Mem.completed (B.al_fake L) lo top) now mf).
  { intros a away. apply stores. clear -away beg last flag_bounds sh_range. unfold Mem.completed,GzipGetcRetireAU.retired,Fk.FAKESZ in *;
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd] in *;intuition lia. }
  apply next;try assumption.
  eapply (CharNativeRepresentationAU.handle_kept now mf d' lb lib' fk p g');[exact hand|exact wm|].
  intros id b n member.
  exact (Mem.allocated_bytes L R' _ _ now mf lo top q hp floor ltac:(lia) (proj2 qr) high qa
    (Mem.entered_within _ lo top q 1 now mf final_writes) id b n (or_intror member)).
Qed.
End Return.
