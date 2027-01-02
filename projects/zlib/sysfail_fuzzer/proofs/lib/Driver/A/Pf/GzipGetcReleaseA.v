(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzFkwrInstSA ShadowA AFakeOkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA AFake_iface ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcHeadA GzipGetcRetireA GzipPrintfNestedA
  CharNativeMemoryA CharNativeClientsA CharNativeCleanupA CharNativePostA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module Fk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.
Module N := GzipPrintfNestedA.
Module Mem := CharNativeMemoryA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation pc off := (wz (AddrAS.f_gzgetc+off)).
Local Notation sh := ShadowA.shadow_of.
Section Release.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation heap := (H.AHEAP AI).
Variable resv : list (Z*Z).
Variables depth ticks : Z.
Local Notation pre := (@GzCallA.gz_call_preA rc image AddrAS.img_lo AddrAS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
    (fun l => H.aresv_ok l resv) depth ticks).
Local Notation post := (@GzCallA.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA depth).

Theorem finish_with_writes L R m mm st d lb lib fk lo bound (Q:machine_state->Prop) X fb
    (ra sp gp tp t0 t1 t2 s0 s1 value a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      ra' sp' s1' s3' s4' :word) (fr:bvmap 5 word) (fc:bv 32) :
  let top := bv_unsigned sp in let q := 32*((top-96)/32) in let blocks := GzCallA.gz_blocksA lb lib fk in
  let fl := Fk.fflag L 0 fb in
  4224<=depth -> pre L R m st d lb lib fk ra sp tp fc lo bound ->
  GzipGetcHeadA.ready L R m mm (ModelA.psa_m st) blocks top lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
  (forall mf, post sp tp L R lb lib fk X lo m st d mf lib fc bound R ->
    wmono image m mf -> munch (Mem.completed (B.al_fake L) lo top) m mf ->
    wmono image mm mf -> munch (Mem.completed (B.al_fake L) lo top) mm mf ->
    evtF image R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 value (wz fl) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mf (seg_rom image))) ->
  evtF image R Q (MS (mkR ra' sp' gp tp t0 t1 t2 (wz top) s1' value a1 a2 a3 a4 a5 a6 a7
    (wz fb) s3' s4' (wz fb) (wz ShadowA.SHB) (wz (sh fb)) s8 s9 s10 s11 t3 t4 t5 t6)
    fr (pc 0x23c) fc None mm (seg_rom image)).
Proof.
  intros top q blocks fl deep outer (live & a64 & geo & beg & last & hp & inv & mono & entered & old & save & hdr & lifetime & ptr) next.
  pose proof outer as [(orig_hp & _ & _ & _ & sp_bound & sys & _ & _ & floor & _ & _ & _ & _ & _ & fp & _)
    (_ & al & _ & _ & _ & _ & _ & _ & _ & _ & _ & cap & _)].
  change (ATOP+4096<=lo) in floor. destruct fp as (full & _ & ri & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  fold top in cap,al,sp_bound,room. pose proof (@ATOP_lo rc).
  assert (high:top<2^47) by (pose proof (ALayout.ao_stack L (proj1 orig_hp)) as (_ & _ & h & _);lia).
  assert (qr:top-112<=q<=top-96) by (unfold q;Z.div_mod_to_equations;lia).
  assert (qa:q mod 8=0) by (unfold q;Z.div_mod_to_equations;lia).
  assert (realsp:wz top=sp) by apply Z_to_bv_bv_unsigned.
  pose proof (B.ablk_lin _ _ geo) as (fimg & _ & _ & ftop).
  destruct (N.bounds fb q geo live ltac:(lia)) as ((fbq & shq) & shlo & shhi & separated).
  assert (f8:fb mod 8=0) by (Z.div_mod_to_equations;lia).
  pose proof hp as allocated. rewrite AInstanceFSA.AI_SA_E in allocated.
  pose proof (proj1 (AFakeOkA.afake_factsA _ _ _ _ _ _ allocated)) as ranges.
  destruct (N.fake_ranges L R fb beg last ranges) as (rf & rs).
  destruct (GzFkwrInstSA.gzv_fflag_SA L R _ _ mm 0 fb 64 hp (or_introl eq_refl))
     as (flag_cell & flag_rng & fg & _ & _ & flag_bounds & slot_bounds & _).
  fold fl in flag_cell,flag_rng,fg,flag_bounds.
  pose proof (B.ablk_lin _ _ fg) as (flimg & fl0 & _ & fltop).
  assert (fs:fl+1<=sh fb \/ sh fb+8<=fl).
  { pose proof (B.ablk_disj_band _ _ fg) as gap.
    pose proof (B.shad_in_band fb ltac:(lia)) as first.
    pose proof (B.shad_in_band (fb+56) ltac:(lia)) as final.
    rewrite !N.shadow_base in first,final.
    replace (sh(fb+56)) with (sh fb+7) in final by (unfold sh;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    unfold B.KLS in *;cbn in gap,first,final;lia. }
  assert (shimg:AddrAS.img_hi<=sh fb) by (unfold sh,ShadowA.SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  pose proof (proj1 (proj1 (Stdio_pure.rw_cells_app image mm fb [C8(wz 0x41b58ab3)] _ ) hdr)) as magic.
  assert (rr:rng R (top-96) 96) by (eapply rng_sub;[exact full|lia|lia]).
  eapply GzipGetcRetireA.run with (flag:=fl) (ra:=ra) (s0:=s0) (s1:=s1) (s2:=s2) (s3:=s3) (s4:=s4)
    (s5:=s5) (s6:=s6) (s7:=s7) 
    (b0:=Z_to_bv 8 241) (b1:=Z_to_bv 8 241) (b2:=Z_to_bv 8 241) (b3:=Z_to_bv 8 241)
    (b4:=Z_to_bv 8 1) (b5:=Z_to_bv 8 243) (b6:=Z_to_bv 8 243) (b7:=Z_to_bv 8 243);try solve [eassumption|lia].
  intros mf stores wm mi mapped outside cleared. rewrite realsp.
  assert (whole:wmono image m mf) by exact (wmono_trans image _ _ _ mono wm).
  assert (sh_range:sh (B.al_fake L)<=sh fb /\ sh fb+8<=sh (B.al_fake L)+Fk.FAKESZ/8).
  { unfold sh,Fk.FAKESZ in *;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia. }
  assert (written:munch (Mem.completed (B.al_fake L) lo top) m mf).
  { intros a away. clear -stores entered away beg last flag_bounds sh_range. rewrite stores,entered;try reflexivity;unfold Mem.completed,GzipGetcRetireA.retired,Fk.FAKESZ in *;
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd] in *;intuition lia. }
  assert (kept:CharNativeClientsA.keeps_fake blocks m mf).
  { pose proof (CharNativeCleanupA.previous L R (ModelA.psa_m st) blocks m mm mf lo top q fb) as law.
    cbv zeta in law. unfold CharNativeCleanupA.writes in law.
    rewrite (proj2 (Z.eqb_neq fb 0) ltac:(lia)) in law. apply law;try solve [eassumption|lia]. }
  assert (released:heap L R (ModelA.psa_m st) blocks mf).
  { eapply (GzFkwrInstSA.gzv_frel_SA L R _ blocks mm mf 0 fb);eassumption. }
  assert (final_writes:munch (Mem.completed (B.al_fake L) lo top) mm mf).
  { intros a away. apply stores. clear -away beg last flag_bounds sh_range. unfold Mem.completed,GzipGetcRetireA.retired,Fk.FAKESZ in *;
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd] in *;intuition lia. }
  apply next;[|exact whole|exact written|exact wm|exact final_writes].
  eapply (CharNativePostA.post resv depth ticks L R m mf st d lb lib fk ra sp tp fc lo bound X q);
    first [eassumption|lia].
Qed.
Theorem finish L R m mm st d lb lib fk lo bound (Q:machine_state->Prop) X fb
    (ra sp gp tp t0 t1 t2 s0 s1 value a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      ra' sp' s1' s3' s4' :word) (fr:bvmap 5 word) (fc:bv 32) :
  let top := bv_unsigned sp in let q := 32*((top-96)/32) in let blocks := GzCallA.gz_blocksA lb lib fk in
  let fl := Fk.fflag L 0 fb in
  4224<=depth -> pre L R m st d lb lib fk ra sp tp fc lo bound ->
  GzipGetcHeadA.ready L R m mm (ModelA.psa_m st) blocks top lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
  (forall mf, post sp tp L R lb lib fk X lo m st d mf lib fc bound R ->
    wmono image m mf -> munch (Mem.completed (B.al_fake L) lo top) m mf ->
    evtF image R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 value (wz fl) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mf (seg_rom image))) ->
  evtF image R Q (MS (mkR ra' sp' gp tp t0 t1 t2 (wz top) s1' value a1 a2 a3 a4 a5 a6 a7
    (wz fb) s3' s4' (wz fb) (wz ShadowA.SHB) (wz (sh fb)) s8 s9 s10 s11 t3 t4 t5 t6)
    fr (pc 0x23c) fc None mm (seg_rom image)).
Proof. intros top q blocks fl deep outer ready next. eapply finish_with_writes with (m:=m) (X:=X);try eassumption.
  intros mf hp wm mu _ _;exact (next mf hp wm mu). Qed.
End Release.
