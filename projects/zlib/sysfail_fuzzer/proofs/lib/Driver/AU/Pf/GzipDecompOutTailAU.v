(* SPDX-License-Identifier: MIT *)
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

Lemma cursors m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 z1 z2 dst cap :
  let cells:=P.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 z1 z2 in
  P.gz_has_def g=false -> rw_cells img m p cells ->
  rw_cells img m (p+160) [C8 (wz dst)] -> rw_cells img m (p+168) [C4 (wz cap)] ->
  rw_cells img m p (P.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni dst cap pd1 pd2 z1 z2).
Proof.
  intros cells read old ptr count.
  change (rw_cells img m p (firstn 29 cells++[C8 (wz (if P.gz_has_def g then P.gz_ptr_val oa (gz_next_out g) else dst))]++
    [C4 (wz (P.pick (P.gz_has_def g) (gz_avail_out g) cap))]++skipn 31 cells)).
  unfold P.pick;rewrite read. apply (K.join _ p _ (p+160));[| |reflexivity].
  - replace p with (p+0) at 1 by ring;exact (GzqRepCellsP.rw_cells_slice img m p cells 0 29 old).
  - apply (K.join _ (p+160) _ (p+168));[exact ptr| |cbn;lia].
    apply (K.join _ (p+168) _ (p+172));[exact count| |cbn;lia].
    exact (GzqRepCellsP.rw_cells_slice img m p cells 31 1 old).
Qed.

Section Return.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem run D T L R m0 s0 d0 lb lib0 fk ra sp gp tp fc0 lo B p g0
    r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 junk m1
    v cap dest acc g m s d lib fc Rx bo oo obj last link
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr Q :
  let top:=bv_unsigned sp in let width:=160 in let q:=top-width in
  let region:=GzReadP.in_buf AddrAUS.d_sc_io 0 in
  let win:=fun a=>GzStateBlkA.gzfpA (table d0 lib0) p g0 a \/ region a in
  let n:=Z.of_nat (length acc) in let out:=GzDcY.gout v acc g in
  pre resv D T L R m0 s0 d0 lb lib0 fk ra sp tp fc0 lo B ->
  rep m0 (table d0 lib0) p g0 -> GzStateBlkA.gz_in_heapA (table d0 lib0) g0 (lb++lib0) ->
  width<D -> munch [(q,top)] m0 m1 -> wmono img m0 m1 -> N.nrl_geoA width top lo ->
  post (D-width) (wz q) tp L R lb lib0 fk win lo m1 s d m lib fc B Rx ->
  rw_cells img m q (W.gdc_spillAU junk p++W.gdc_savedAU r11 r10 r9 r8 r7 r6 r5 r4 r3 r2 r1 r0 ra) ->
  N.nrl_fpA Rx width top -> rep m (table d lib) p g -> GzStateBlkA.gz_in_heapA (table d lib) g lib ->
  GzReadM.gz_rinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> gz_how g<>COPY ->
  gz_out g=Some (bo,oo) -> table d lib bo=Some obj -> ab3_addr obj=dest ->
  cap=2*gz_size g -> 0<=n<=cap -> cap<2^31 -> -2^31<=v<2^31 ->
  rw_cells img m dest [CB (length acc) (P.zbytes acc)] ->
  rw_cells img m (p+160) [C8 (wz (dest+n))] -> rw_cells img m (p+168) [C4 (wz (cap-n))] ->
  (forall mx u1 u2 u3,
    post D sp tp L R lb lib0 fk win lo m0 s d mx lib fc B Rx ->
    GzStateBlkA.gz_in_heapA (table d lib) out lib ->
    (Forall (fun c=>0<=c<256) acc -> 0<=gz_pos g+n -> gz_pos g+gz_skip g+n<=GZ_OFF_MAX ->
     rep mx (table d lib) p out /\ GzReadM.gz_rhinv out /\ GzReadRun.gz_wq out /\ GzReadRun.gz_ui out /\
     (gz_how out=COPY -> gz_avail_in out=0) /\ GzReadRun.gz_msgok out /\ GzReadRun.gz_rdWB out) ->
    Q ((Tail.Exit.xresA v,acc,out),d) s Rx
       (MS (mkR ra sp gp tp t0 t1 t2 r0 r1 (wz (Tail.Exit.xresA v)) u1 u2 u3 a4 a5 a6 a7
        r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 t3 t4 t5 t6) fr (ret_pc ra) fc None mx (seg_rom img))) ->
  impl Rx (lift resv (fun _=>GzDcL0.dtail GzReadM.GzToOut (v,acc,g)) d) s Q
    (W.gdc_at_msAU (AddrAUS.f_gz_decomp+668) p cap (wz v) last link gp tp t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros top width q region win n out entry initial owned0 depth push mono geo accumulated saved cover physical owned
      [rh empty] msg [wb [wq ui]] nocopy output mapped base size limits cap32 signed bytes ptr room finish.
  pose proof (proj1 (proj1 entry)) as original_heap.
  pose proof accumulated as [(_ & _ & _ & _ & heap & _) _].
  pose proof (GzipLookReturnedAU.fields L Rx m _ _ lb lib fk p g heap physical rh) as (block & hfp & _).
  pose proof (GzDcV.rhinv_hasdef g rh) as nodef.
  pose proof physical as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & z1 & z2 &
     self & oldcells & l1 & l2 & l3 & l4 & ranges & rest & dormant & mode & apart & _).
  pose proof (cursors m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 z1 z2 (dest+n) (cap-n) nodef oldcells ptr room) as cells.
  assert (listed:forall k,In k lib -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)).
  { intros k yes;apply in_or_app;left;apply in_map,in_or_app;now right. }
  assert (bounds:forall b k,table d lib b=Some k -> 0<=ab3_addr k<2^47 /\ ab3_addr k+ab3_size k<=2^47).
  { intros b k hit. destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ (GzCallAU.to_ablockS k) heap (listed _ (bmapA_In _ _ _ _ hit))) as (start & len & stop).
    destruct k as [[id address] extent];cbn in *. pose proof (@ATOP_hi rc);unfold ab3_addr,ab3_size;cbn;lia. }
  assert (out_size:0<gz_size g /\ Z.of_nat (length oo)=2*gz_size g).
  { destruct rh as (_ & _ & [(_ & _ & non)|(positive & bi & ii & which & contents & _ & _ & answer & len)] & _);
      [congruence|rewrite output in answer;injection answer as <- <-;auto]. }
  assert (fitted:cap<=ab3_size obj).
  { pose proof rest as (_ & _ & _ & _ & buffers & _).
    assert (ready:P.gz_bufs g=true) by (unfold P.gz_bufs;apply Bool.negb_true_iff,Z.eqb_neq;lia).
    pose proof (proj2 (buffers ready)) as buf;unfold GzLeafStateAU.buf_okA in buf;rewrite output in buf.
    destruct buf as ((k & hit & _ & enough) & _);rewrite mapped in hit;injection hit as <-;lia. }
  pose proof (bounds _ _ mapped) as dest_bounds.
  pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ (GzCallAU.to_ablockS obj) heap (listed _ (bmapA_In _ _ _ _ mapped))) as above.
  change (AddrAUS.img_hi<=ab3_addr obj) in above.
  assert (positive_image:0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity).
  eapply (Tail.run resv GzReadM.GzToOut D T L R m0 s0 d0 lb lib0 fk ra sp gp tp fc0 lo B p g0
    r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 junk m1 region v cap dest acc g m s d lib fc win Rx
    pa ma ia oa nx st jk hw ef rs fn ni pd1 pd2 z1 z2 last link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr Q);
    try assumption.
  - intros;now left.
  - intros a band [hit|never].
    + destruct (WriterHandleAU.hnd_fp_blkA gd gi _ p g0 (lb++lib0) m0 _ initial owned0 hit) as (k & member & span).
      assert (known:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib0 fk)) by (apply in_or_app;left;now apply in_map).
      eapply (C.gzc_aheap_off_shadowA AI _ _ _ _ _ k a original_heap known);[unfold N.nrl_geoA,HIGHMEM_LO in geo;unfold q in *;lia|exact span].
    + unfold region,GzReadP.in_buf in never;lia.
  - exact (GzDcV.rhinv_rd _ rh).
  - lia.
  - lia.
  - destruct self as (k & hit & addr & len);exists k;split;[apply in_or_app;right;eapply bmapA_In;exact hit|];lia.
  - intros mx u1 u2 u3 after outside wm updated. eapply finish;[exact after| |].
    + unfold out,GzStateBlkA.gz_in_heapA;rewrite GzDcK.blks_gout;exact owned.
    + intros numeric pos skip. eapply (Output.from_prefix p v cap dest acc g m mx (table d lib)
        pa ma ia oa nx st jk hw ef rs fn ni pd1 pd2 z1 z2 bo oo obj);try assumption;try lia.
      intros id k _ hit;now apply (bounds id).
Qed.
End Return.
