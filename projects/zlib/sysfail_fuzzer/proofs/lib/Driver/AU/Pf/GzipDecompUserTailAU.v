(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompOutTailAU GzipDecompStaticOutputAU GzipUserRuntimeFrameAU SAU_A44_write_buf.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step Frame MState Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzStateBlkA GzReadM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzDcL0 GzDcK GzDcV GzDcY GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzReadSAUW2 GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompTailAU GzipDecompOutputHandleAU
  GzipLookReturnedAU GzipAvailCellsAU GzipGetcCallerAU GzipGetcIdleAU WriterHandleAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module Tail:=GzipDecompTailAU. Module Output:=GzipDecompOutputHandleAU.
Module W:=Tail.Walk. Module N:=Tail.Frame. Module P:=GzStateP. Module K:=GzipAvailCellsAU.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation gd:=GzRepsCAU.gz_defrepCA. Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation rep:=(GzLeafStateAU.gzrepA gd gi).
Local Notation pre:=GzipGetcCallerAU.pre. Local Notation post:=GzipGetcIdleAU.native_post.
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation lift resv:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).

Definition returned (m:word->option byte) table p dest cap (acc:list Z) g :=
  let n:=Z.of_nat (length acc) in
  GzReadSAUW2.rep_hnWA gd gi m table p g n dest /\ GzReadM.gz_rhinv (gz_set_have 0 g) /\
  GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ gz_have g=n /\ rw_cells img m dest [CB (length acc) (P.zbytes acc)] /\
  (gz_how g=COPY -> gz_avail_in g=0) /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g /\
  exists bs,rw_cells img m dest [CB (Z.to_nat cap) bs].

Section Return.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem run D T L R m0 s0 d0 lb lib0 fk ra sp gp tp fc0 lo B p g0
    r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 junk m1
    v cap dest acc g m s d lib fc Rx last link
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr Q :
  let top:=bv_unsigned sp in let width:=160 in let q:=top-width in
  let region:=GzReadP.in_buf dest cap in
  let win:=fun a=>GzStateBlkA.gzfpA (table d0 lib0) p g0 a \/ region a in
  let n:=Z.of_nat (length acc) in let out:=GzDcY.guser v acc g in
  pre resv D T L R m0 s0 d0 lb lib0 fk ra sp tp fc0 lo B ->
  rep m0 (table d0 lib0) p g0 -> GzStateBlkA.gz_in_heapA (table d0 lib0) g0 (lb++lib0) ->
  width<D -> munch [(q,top)] m0 m1 -> wmono img m0 m1 -> N.nrl_geoA width top lo ->
  post (D-width) (wz q) tp L R lb lib0 fk win lo m1 s d m lib fc B Rx ->
  rw_cells img m q (W.gdc_spillAU junk p++W.gdc_savedAU r11 r10 r9 r8 r7 r6 r5 r4 r3 r2 r1 r0 ra) ->
  N.nrl_fpA Rx width top -> rep m (table d lib) p g -> GzStateBlkA.gz_in_heapA (table d lib) g lib ->
  GzReadM.gz_rinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> gz_how g<>COPY ->
  GzipDecompStaticOutputAU.inside dest cap -> 0<=n<=cap -> cap<2^31 -> -2^31<=v<2^31 ->
  rw_cells img m dest [CB (length acc) (P.zbytes acc)] ->
  rw_cells img m (p+160) [C8 (wz (dest+n))] -> rw_cells img m (p+168) [C4 (wz (cap-n))] ->
  (forall mx u1 u2 u3,
    post D sp tp L R lb lib0 fk win lo m0 s d mx lib fc B Rx ->
    GzStateBlkA.gz_in_heapA (table d lib) out lib ->
    returned mx (table d lib) p dest cap acc out ->
    Q ((Tail.Exit.xresA v,acc,out),d) s Rx
       (MS (mkR ra sp gp tp t0 t1 t2 r0 r1 (wz (Tail.Exit.xresA v)) u1 u2 u3 a4 a5 a6 a7
        r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 t3 t4 t5 t6) fr (ret_pc ra) fc None mx (seg_rom img))) ->
  impl Rx (lift resv (fun _=>GzDcL0.dtail GzReadM.GzToUser (v,acc,g)) d) s Q
    (W.gdc_at_msAU (AddrAUS.f_gz_decomp+668) p cap (wz v) last link gp tp t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros top width q region win n out entry initial owned0 depth push mono geo accumulated saved cover physical owned
      [rh empty] msg [wb [wq ui]] nocopy fixed limits cap32 signed bytes ptr room finish.
  pose proof (proj1 (proj1 entry)) as original_heap.
  pose proof accumulated as [(_ & _ & _ & _ & heap & _) _].
  pose proof (GzipLookReturnedAU.fields L Rx m _ _ lb lib fk p g heap physical rh) as (block & hfp & _).
  pose proof (GzDcV.rhinv_hasdef g rh) as nodef.
  pose proof physical as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & z1 & z2 &
     self & oldcells & l1 & l2 & l3 & l4 & ranges & rest & dormant & mode & apart & _).
  pose proof (GzipDecompOutTailAU.cursors m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 z1 z2 (dest+n) (cap-n) nodef oldcells ptr room) as cells.
  assert (listed:forall k,In k lib -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)).
  { intros k yes;apply in_or_app;left;apply in_map,in_or_app;now right. }
  assert (bounds:forall b k,table d lib b=Some k -> 0<=ab3_addr k<2^47 /\ ab3_addr k+ab3_size k<=2^47).
  { intros b k hit. destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ (GzCallAU.to_ablockS k) heap (listed _ (bmapA_In _ _ _ _ hit))) as (start & len & stop).
    destruct k as [[id address] extent];cbn in *. pose proof (@ATOP_hi rc);unfold ab3_addr,ab3_size;cbn;lia. }
  pose proof fixed as [start stop].
  pose proof SAU_A44_write_buf.write_scio_range44 as (io_pos & io_limit & io_img).
  pose proof self as (obj & mapped & p_addr & extent).
  pose proof (bounds _ _ mapped) as [p_low p_high].
  pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ (GzCallAU.to_ablockS obj) heap (listed _ (bmapA_In _ _ _ _ mapped))) as hi.
  change (AddrAUS.img_hi<=ab3_addr obj) in hi. change (AddrAUS.d_sc_io+32769<=AddrAUS.img_hi) in io_img.
  assert (fitted:exists junk,rw_cells img m dest [CB (length acc) (P.zbytes acc);CB (Z.to_nat (cap-n)) junk]).
  { destruct (GzipDecompStaticOutputAU.bytes m (dest+n) (Z.to_nat (cap-n))) as [junk0 rest0].
    - unfold GzipDecompStaticOutputAU.inside;rewrite Z2Nat.id by lia;lia.
    - exists junk0;exact (K.join m dest [CB (length acc) (P.zbytes acc)] (dest+n) [CB (Z.to_nat (cap-n)) junk0] bytes rest0 ltac:(unfold n;cbn;lia)). }
  eapply (Tail.run resv GzReadM.GzToUser D T L R m0 s0 d0 lb lib0 fk ra sp gp tp fc0 lo B p g0
    r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 junk m1 region v cap dest acc g m s d lib fc win Rx
    pa ma ia oa nx st jk hw ef rs fn ni pd1 pd2 z1 z2 last link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr Q);
    try assumption.
  - intros;now left.
  - intros a band [hit|never].
    + destruct (WriterHandleAU.hnd_fp_blkA gd gi _ p g0 (lb++lib0) m0 _ initial owned0 hit) as (k & member & span).
      assert (known:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib0 fk)) by (apply in_or_app;left;now apply in_map).
      eapply (C.gzc_aheap_off_shadowA AI _ _ _ _ _ k a original_heap known);[unfold N.nrl_geoA,HIGHMEM_LO in geo;unfold q in *;lia|exact span].
    + unfold region,GzReadP.in_buf in never.
      apply (GzipUserRuntimeFrameAU.gzm_shad_out a);[unfold N.nrl_geoA,HIGHMEM_LO in geo;unfold q in *;lia|].
      right;rewrite <-C.gzc_shadow_of_shad;lia.
  - exact (GzDcV.rhinv_rd _ rh).
  - lia.
  - lia.
  - destruct self as (k & hit & addr & len);exists k;split;[apply in_or_app;right;eapply bmapA_In;exact hit|];lia.
  - intros mx u1 u2 u3 after outside wm updated. eapply finish;[exact after| |].
    + unfold out,GzStateBlkA.gz_in_heapA;rewrite GzDcK.blks_guser;exact owned.
    + unfold returned,out. eapply (Output.caller_handle p ltac:(split;lia) v cap dest acc g m mx (table d lib)
        pa ma ia oa nx st jk hw ef rs fn ni pd1 pd2 z1 z2);first [eassumption|lia|idtac].
      intros id k _ hit;now apply (bounds id).
Qed.
End Return.
