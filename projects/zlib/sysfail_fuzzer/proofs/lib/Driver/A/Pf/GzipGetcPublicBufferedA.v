(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcHeadA CharNativeMemoryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcStatusA GzipGetcReadA
  GzipGetcBufferedReturnA GzipGetcBufferedFrameA GzipGetcBufferA GzipGetcNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdOpsM GzReadFuel GzErrorS StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWriteSA GzRepsCA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcReleaseA GzipGetcModeA GzWriteIdlePfA CharNativeRepresentationA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module Mem := CharNativeMemoryA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation pc off := (wz (AddrAS.f_gzgetc+off)).
Module BF := GzipGetcBufferedFrameA.
Local Notation sh := ShadowA.shadow_of.
Local Notation value g := (GzRdOpsM.gz_out_at g (gz_next g)).
Section Release.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation heap := (H.AHEAP AI).
Variable resv : list (Z*Z).
Variable depth : Z.
Local Notation pre := (@GzCallA.gz_call_preA rc image AddrAS.img_lo AddrAS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
    (fun l => H.aresv_ok l resv) depth 0).
Local Notation post := (@GzCallA.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA depth).

Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation blocks := GzCallA.gz_blocksA.
Local Notation free := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free.
Local Notation law := CharNativeRepresentationA.handle_kept.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.

Lemma post_original L R m mm mf st d lb lib fk sp tp fc lo bound p X :
  (forall a,p<=a<p+24 -> X a) ->
  post sp tp L R lb lib fk X lo (BF.updated p m mm) st d mf lib fc bound R ->
  post sp tp L R lb lib fk X lo m st d mf lib fc bound R.
Proof.
  intros except [(pk & inv & stk & aux & heap' & map & bytes & rest) attrs].
  split;[|exact attrs]. do 6 (split;[assumption|]). split;[|exact rest].
  intros a range client outside. destruct (bytes a range client outside) as [same write].
  assert (out: ~ (p<=a<p+24)) by (intro inside;apply outside;left;now apply except).
  unfold BF.updated in same. rewrite wa_unsigned in same by lia.
  destruct (Z.leb_spec p a),(Z.ltb_spec a (p+24));cbn in same;try solve [exfalso;apply out;lia].
  all: split;[exact same|intros w;unfold wview in *;now rewrite same].
Qed.

Lemma handle_after_cleanup L R m mm mf st d lb lib fk lo bound ra sp tp fc p g fb :
  4224<=depth -> pre L R m st d lb lib fk ra sp tp fc lo bound ->
  heap L R (ModelA.psa_m st) (B.mkABlock (B.ABFake 0) fb 64 :: blocks lb lib fk) mm ->
  handle mm d lib p g -> wmono image mm mf ->
  munch (Mem.completed (B.al_fake L) lo (bv_unsigned sp)) mm mf -> handle mf d lib p g.
Proof.
  intros deep orig active hand wm changes.
  pose proof orig as [(hp & _ & _ & _ & sb & sys & _ & _ & floor & _) (_ & al & _ & _ & _ & _ & _ & _ & _ & _ & _ & cap & _)].
  change (ATOP+4096<=lo) in floor. destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  pose proof (ALayout.ao_stack L (proj1 hp)) as (_ & _ & high & _).
  set (q:=32*((bv_unsigned sp-96)/32)).
  assert (qr:bv_unsigned sp-112<=q<=bv_unsigned sp-96) by (unfold q;Z.div_mod_to_equations;lia).
  eapply (law mm mf d lb lib fk p g);[exact hand|exact wm|].
  intros id base len member.
  eapply (Mem.allocated_bytes L R _ _ mm mf lo (bv_unsigned sp) q active);
    try solve [eassumption|lia|unfold q;Z.div_mod_to_equations;lia|right;exact member].
  exact (Mem.entered_within _ lo (bv_unsigned sp) q 1 mm mf changes).
Qed.
Theorem no_retry L R m st d lb lib fk lo bound X p g fuel skip_fuel fetch_fuel
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) :
  4224<=depth -> pre L R m st d lb lib fk ra sp tp fc lo bound ->
  free L (blocks lb lib fk) 0 -> bv_unsigned a0=p -> handle m d lib p g -> gz_mode g=GZ_READ -> gz_again g=0 -> 0<gz_have g ->
  (forall a,p<=a<p+24 -> X a) ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk=>GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
        (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk fuel skip_fuel fetch_fuel g) d) st
    (fun result st' R' ms=>let '(res,d'):=result in
      res=(value g,GzRdOpsM.gz_take1 g) /\ d'=d /\ st'=st /\ R'=R /\
      exists i0 i1 i2 x1 x2 x3 x4 x5 x6 x7 i3 i4 i5 i6 mf,
      ms=MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz (fst res)) x1 x2 x3 x4 x5 x6 x7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc ra) fc None mf (seg_rom image) /\
      post sp tp L R lb lib fk X lo m st' d' mf lib fc bound R' /\ handle mf d' lib p (snd res))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (pc 0) fc None m (seg_rom image)).
Proof.
  intros deep orig available file hand read again pending except.
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (value g,GzRdOpsM.gz_take1 g) d st).
  { unfold GzRdOpsM.gzgetc_m,GzRdOpsM.gz_again_clear.
    rewrite read,Z.eqb_refl,again,(proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)).
    destruct (GzReadM.gz_serious g);cbn [negb andb Z.eqb ZIface.sbind ZIface.sret Prog.mbind fst snd];
      rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia));reflexivity. }
  destruct (BF.block m d lib p g hand) as (k & member & loc & extent).
  assert (listed:In (GzCallA.to_ablockS k) (blocks lb lib fk)).
  { apply in_or_app;left;apply in_map,in_or_app;right;exact member. }
  pose proof (proj1 (proj1 orig)) as hp.
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ hp listed) as (above & _).
  change (B.AIMG_HI<=LibBlkMapA.ab3_addr k) in above. unfold B.AIMG_HI in above.
  assert (positive:0<p) by lia.
  pose proof (CharNativeRepresentationA.footprint L R (ModelA.psa_m st) m d lb lib fk p g hand hp) as fp.
  eapply (GzipGetcHeadA.enter resv depth 0 L R m st d lb lib fk lo bound);try eassumption.
  intros first fb i0 i1 i2 x4 x5 x6 x7 i3 i4 i5 i6 ready.
  assert (arg:a0=wz p) by (rewrite <-file;now rewrite Z_to_bv_bv_unsigned). rewrite arg.
  pose proof ready as (_ & _ & _ & _ & _ & active & inv & mono & mu & _).
  pose proof (GzipGetcNativeA.preserve resv depth L R m first st d lb lib fk lo bound ra sp tp fc p g
    deep orig hand mono mu) as present.
  destruct (GzWriteIdlePfA.gzwi_cellsA gd gi first _ p g (proj1 (proj1 present))) as (mode_cell & _ & blk & ranges & modes).
  eapply GzipGetcModeA.dispatch with (mode:=gz_mode g);try solve [eassumption|rewrite read;unfold GZ_READ;lia|intros v wrong;unfold GZ_READ,GZ_WRITE in *;lia].
  intros v4 reading. pose proof (proj1 (proj1 present)) as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao &
    pad & pad2 & zr1 & zr2 & self & cells & _).
  unfold GzStateP.gz_cells,GzStateP.c4,GzStateP.c8 in cells.
  rdk_split_groups cells [1;13;1;8;1;8]%nat.
  pose proof (rdk_ranges_err g ranges) as small.
  assert (have_ok:0<gz_have g<2^31).
  { pose proof (proj1 ((proj1 (proj2 (proj1 present))) read)) as rh.
    destruct rh as (_ & _ & _ & _ & nx_size & _ & _ & _ & _ & _ & _ & _ & _ & _ & maxsz & _).
    specialize (nx_size pending);lia. }
  match goal with |- evtF _ _ ?q _ => set (done:=q) end.
  assert (body:forall z2,evtF image R done (MS (mkR (pc 0x60) (wz (32*((bv_unsigned sp-96)/32))) gp tp i0 i1 i2
    (wz (bv_unsigned sp)) (wz (32*((bv_unsigned sp-96)/32))) (wz (-1)) (wz (p+76)) (wz z2) (wz (-5))
    x4 x5 x6 x7 (wz fb) (wz p) (wz (Z.shiftr p 3)) (wz fb) (wz ShadowA.SHB) (wz (sh fb))
    s8 s9 s10 s11 i3 i4 i5 i6) fr (pc 0x178) fc None first (seg_rom image))).
  2: { destruct (Z.eq_dec (gz_err g) 0) as [normal|ne0].
       - eapply GzipGetcReadA.status;try solve [eassumption|left;exact normal|apply body].
       - destruct (Z.eq_dec (gz_err g) (-5)) as [buffer_err|ne5].
         + eapply GzipGetcReadA.status;try solve [eassumption|right;exact buffer_err|apply body].
         + rewrite again in *. eapply GzipGetcStatusA.serious with (err:=gz_err g) (again:=0) (have:=gz_have g);
             try solve [eassumption|lia|intros;apply body|intros;lia]. }
  intro z2. eapply GzipGetcReadA.retry with (again:=gz_again g);try solve [eassumption|lia|intros;lia].
  intros _. eapply GzipGetcBufferedReturnA.read_byte with (L:=L) (st:=ModelA.psa_m st) (d:=d) (g:=g)
    (lb:=lb) (lib:=lib) (fk:=B.mkABlock (B.ABFake 0) fb 64::fk);try eassumption.
  { eapply H.AI_perm;[apply Permutation_middle|exact active]. }
  intros mm addr j1 j2 j3 inv' wm' mu' hand' cnt' ptr' pos'.
  pose proof (BF.frame resv depth L R m first mm st d lb lib fk ra sp tp fc lo bound fb p k
    s0 s1 s2 s3 s4 s5 s6 s7 s8 deep orig listed loc extent ready mu' wm' inv') as current.
  assert (wm:wmono image m mm) by (eapply wmono_trans;eassumption).
  pose proof (BF.before resv depth L R m mm st d lb lib fk ra sp tp fc lo bound k p ltac:(lia) orig listed loc extent inv' wm) as before.
  pose proof current as (_ & _ & _ & _ & _ & updated_heap & _).
  eapply (GzipGetcReleaseA.finish_with_writes resv depth 0 L R (BF.updated p m mm) mm st d lb lib fk lo bound done X fb);
    try eassumption.
  intros mf final_post _ _ final_wm final_writes. apply evtF_done;unfold done.
  repeat (split;[reflexivity|]);do 15 eexists;split;[reflexivity|];split.
  - eapply post_original;[exact except|exact final_post].
  - eapply (handle_after_cleanup L R m mm mf st d lb lib fk lo bound ra sp tp fc p (GzRdOpsM.gz_take1 g) fb);eassumption.
Qed.
End Release.
