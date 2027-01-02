(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells RunConst Mem Step ZBridge Arr PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetsOut43.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLookWalkPfAU GzipAvailInputAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Lemma live {rc:runConstT} L R m st bl lb lib fk p g :
  heap L R st (GzCallAU.gz_blocksA lb lib fk) m -> rep m (bmapA bl lib) p g -> GzReadM.gz_rhinv g -> 0<gz_avail_in g ->
  exists base offset prefix suffix,
    let bytes:=prefix++GzStateP.zbytes (GzReadM.gz_in_bytes g)++suffix in
    0<base /\ 0<=offset /\ Z.of_nat (length prefix)=offset /\ Z.of_nat (length (GzReadM.gz_in_bytes g))=gz_avail_in g /\
    Z.of_nat (length bytes)=gz_size g /\ offset+gz_avail_in g<=gz_size g /\ Forall (fun b=>0<=b<256) (GzReadM.gz_in_bytes g) /\
    rw_cells image m (p+136) [C8 (wz (base+offset))] /\ GzLookWalkPfAU.glk_in_factsAU m R base bytes.
Proof.
  intros heap1 physical rh positive. pose proof rh as (mode & _ & allocated & _ & _ & range_in & cursor & _).
  destruct allocated as [(empty & _)|(size & bi & ii & bo & oo & input & len & _ )];[lia|].
  destruct (cursor positive) as (offset & ptr & low & high).
  destruct physical as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
    self & fields & _ & _ & _ & _ & ranges & (_ & _ & _ & _ & bufs & _) & _).
  assert (buffers:GzStateP.gz_bufs g=true) by (unfold GzStateP.gz_bufs;apply Bool.negb_true_iff,Z.eqb_neq;lia).
  destruct (bufs buffers) as [read _]. unfold GzLeafStateAU.buf_okA in read. rewrite input in read.
  assert (window:gz_in_live g=(offset,offset+gz_avail_in g)) by (unfold gz_in_live;rewrite ptr,(proj2 (Z.eqb_neq (gz_avail_in g) 0) ltac:(lia));reflexivity).
  rewrite window in read;cbn [fst snd] in read.
  destruct read as ((obj & mapped & addr & fits) & _ & _ & (prefix & suffix & data) & clean & region).
  assert (listed:In (GzCallAU.to_ablockS obj) (GzCallAU.gz_blocksA lb lib fk)).
  { apply in_or_app;left;apply in_map;apply in_or_app;right;eapply bmapA_In;exact mapped. }
  destruct (C.gzc_aheap_fp_lawA AI _ _ _ _ _ obj heap1 listed) as (body & shadow).
  pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap1 listed) as above. change (AddrAUS.img_hi<=ab3_addr obj) in above.
  rewrite addr in body,shadow,above. assert (above_zero:0<ia) by (assert (0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity);lia).
  assert (live_eq:GzReadM.gz_in_bytes g=gz_slice ii offset (offset+gz_avail_in g)).
  { unfold GzReadM.gz_in_bytes,gz_slice;rewrite input,ptr;replace (offset+gz_avail_in g-offset) with (gz_avail_in g) by ring;reflexivity. }
  rewrite <-live_eq in data;replace (offset+gz_avail_in g-offset) with (gz_avail_in g) in data by ring.
  destruct (GzipAvailInputAU.flatten _ _ _ _ _ _ _ _ data) as (flat & prefix_size & live_size & suffix_size).
  set (bytes:=prefix++GzStateP.zbytes (GzReadM.gz_in_bytes g)++suffix) in *.
  assert (extent:Z.of_nat (length bytes)=gz_size g) by (unfold bytes;rewrite !length_app,prefix_size,live_size,suffix_size;lia).
  assert (model_bytes:gz_bytes_ok g) by (unfold gz_ranges in ranges;tauto).
  destruct model_bytes as (_ & _ & raw & _);rewrite input in raw.
  assert (natural:Forall (fun b=>0<=b<256) (GzReadM.gz_in_bytes g)).
  { rewrite live_eq;unfold gz_slice;apply GzGetsOut43.Forall_firstn43,GzGetsOut43.Forall_skipn43;exact raw. }
  assert (pointer:rw_cells image m (p+136) [C8 (wz (ia+offset))]).
  { pose proof (GzqRepCellsP.rw_cells_slice image m p _ 26 1 fields) as physical_ptr.
    change (rw_cells image m (p+136) [C8 (wz (if gz_avail_in g=?0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)))]) in physical_ptr.
    rewrite ptr,(proj2 (Z.eqb_neq (gz_avail_in g) 0) ltac:(lia)) in physical_ptr;exact physical_ptr. }
  exists ia,offset,prefix,suffix. cbv zeta;fold bytes. split;[exact above_zero|]. split;[exact low|].
  split;[rewrite prefix_size,Z2Nat.id by lia;reflexivity|]. split.
  - unfold GzStateP.zbytes in live_size;rewrite map_length in live_size;lia.
  - split;[exact extent|]. split;[exact high|]. split;[exact natural|]. split;[exact pointer|].
    split;[apply (u8arr_of_rw_cells _ _ _ _ _ flat)|]. rewrite extent,<-len. split;[exact clean|]. split;[exact region|]. split.
    + eapply rng_sub;[exact body|lia|lia].
    + intros x inside; eapply rng_sub;[exact shadow| |];unfold shadow_of,nshz;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia.
Qed.
