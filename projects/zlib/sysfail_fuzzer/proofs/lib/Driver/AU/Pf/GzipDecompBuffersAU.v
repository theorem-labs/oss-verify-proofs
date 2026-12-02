(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadRunPf GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzInflCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookCopyDataAU GzipLookReturnedAU StreamAccessAU.
Import ListNotations. Local Open Scope Z_scope.
Module G := GzInflCallSAU.
Module B := ABase.
Module M := AMalloc_iface.
Module Data := GzipLookCopyDataAU.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation segs := psegsAUS.
Local Notation wz := (Z_to_bv 64).
Local Notation native := (GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Section Buffers.
Context {rc:runConstT}.
Local Notation blocks := GzCallAU.gz_blocksA.

Lemma limits L R st m lb lib fk src n :
  M.AHEAP AI L R st (blocks lb lib fk) m -> G.gzi_in_blocksAU (lb++lib) src n ->
  AddrAUS.img_hi<=src /\ src+n<=ATOP.
Proof.
  intros heap (b & member & low & high).
  assert (listed : In (GzCallAU.to_ablockS b) (blocks lb lib fk))
    by (apply in_or_app;left;now apply in_map).
  pose proof (GzCallInstSAU.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap listed) as first.
  destruct (GzCallInstSAU.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap listed) as (_ & _ & last).
  change (AddrAUS.img_hi<=ab3_addr b) in first.
  change (ab3_addr b+ab3_size b<=ATOP) in last. lia.
Qed.

Lemma placed L R st m lb lib fk src n :
  M.AHEAP AI L R st (blocks lb lib fk) m ->
  G.gzi_in_blocksAU (lb++lib) src n ->
  amem_rng src n /\ G.gzi_slice_okAU R m src n.
Proof.
  intros heap ([[ptr base] size] & member & first & last).
  change (base<=src) in first. change (src+n<=base+size) in last.
  assert (inside : In (B.mkABlock (B.ABHeap ptr) base size) (blocks lb lib fk)).
  { apply in_or_app;left. exact (in_map GzCallAU.to_ablockS _ _ member). }
  destruct (M.AI_block AI _ _ _ _ _ _ _ _ heap inside) as (_ & (space & _) & _).
  split.
  - pose proof (B.ablk_lin _ _ space) as (_ & nonnegative & _ & upper).
    unfold amem_rng, B.ablk in *. change B.KLS with 2147446784 in space.
    change SHB with 2147450880. change HIGHMEM_LO with 17594333495296.
    change (B.AIMG_HI<=base /\ base+size<=2147446784 \/ 17594333495296<=base /\ base+size<=ATOP) in space.
    lia.
  - intros a k low high positive.
    first [eapply (StreamAccessAU.slice _ _ _ _ _ ptr base size a k heap inside)
          |eapply (StreamAccessAU.slice AI _ _ _ _ _ ptr base size a k heap inside)]; lia.
Qed.

Theorem pending L R st m bl lb lib fk p g used :
  M.AHEAP AI L R st (blocks lb lib fk) m -> native m (bmapA bl lib) p g ->
  GzStateBlkA.gz_in_heapA (bmapA bl lib) g (lb++lib) ->
  GzReadM.gz_rinv g -> GzReadRun.gz_rdWB g -> 0<gz_avail_in g -> 0<=used<2*gz_size g ->
  (exists bo oo k, gz_out g=Some (bo,oo) /\ bmapA bl lib bo=Some k /\
      rw_cells segs m (p+160) [C8 (wz (ab3_addr k+used))] /\
      rw_cells segs m (p+168) [C4 (wz (2*gz_size g-used))]) ->
  let input := GzReadM.gz_in_bytes g in let n := ZIface.zlength input in let cap := 2*gz_size g-used in
  exists src base junk,
    G.gzi_cursorsAU m (p+136) src n (base+used) cap /\
    bytes_at segs m src (Stdio.to_bytes input) /\ Forall (fun byte=>0<=byte<256) input /\
    n=gz_avail_in g /\ n+4<2^31 /\ 0<cap<2^31 /\
    rw_cells segs m (base+used) [CB (Z.to_nat cap) junk] /\
    G.gzi_in_blocksAU (lb++lib) src n /\ amem_rng src n /\ G.gzi_slice_okAU R m src n /\
    G.gzi_in_blocksAU (lb++lib) (base+used) cap /\ amem_rng (base+used) cap /\
    G.gzi_slice_okAU R m (base+used) cap /\
    Data.buffer_locations (bmapA bl lib) g src base.
Proof.
  cbv zeta. intros heap rep owned [rh empty] wb pos used_ok (bo & oo & ko & bo_eq & ko_eq & dest & left).
  destruct (Data.extract_blocks L R m st bl lb lib fk p g heap rep owned rh empty pos)
    as (src & base & oldptr & old & data & old_len & loc).
  pose proof loc as (bi & ii & bo' & oo' & ki & ko' & off & inp & out & ki_map & ko_map & next &
    source & target & off_ok & isize & osize).
  rewrite bo_eq in out. inversion out;subst bo' oo'. rewrite ko_eq in ko_map. inversion ko_map;subst ko'.
  destruct data as [positive nbytes _ _ _ _ _ _ ip _ _ input_bytes old_bytes _ _ _ _].
  change (Z.of_nat (length (map (Z_to_bv 8) (GzReadM.gz_in_bytes g)))=gz_avail_in g) in nbytes.
  rewrite map_length in nbytes. change (ZIface.zlength (GzReadM.gz_in_bytes g)=gz_avail_in g) in nbytes.
  pose proof (GzipLookReturnedAU.fields L R m st bl lb lib fk p g heap rep rh) as (_ & _ & _ & _ & avail & _).
  assert (ir : G.gzi_in_blocksAU (lb++lib) src (gz_avail_in g)).
  { exists ki. split;[apply in_or_app;right;eapply bmapA_In;exact ki_map|]. lia. }
  assert (orr : G.gzi_in_blocksAU (lb++lib) (base+used) (2*gz_size g-used)).
  { exists ko. split;[apply in_or_app;right;eapply bmapA_In;exact ko_eq|]. lia. }
  destruct (placed L R st m lb lib fk _ _ heap ir) as [ia islice].
  destruct (placed L R st m lb lib fk _ _ heap orr) as [oa oslice].
  destruct (Data.parts m base old (Z.to_nat used) ltac:(lia) old_bytes) as [_ suffix].
  rewrite Z2Nat.id in suffix by lia.
  replace (length old-Z.to_nat used)%nat with (Z.to_nat (2*gz_size g-used)) in suffix by lia.
  pose proof (GzReadM.gz_rhinv_want g rh) as [_ limit].
  pose proof rh as (_ & _ & _ & _ & _ & bounded & _).
  exists src,base,(skipn (Z.to_nat used) old). rewrite nbytes. split.
  - rewrite target. unfold G.gzi_cursorsAU.
    replace (p+136+AddrAUS.o_z_stream__next_in) with (p+136) by lia.
    replace (p+136+AddrAUS.o_z_stream__avail_in) with (p+144) by lia.
    replace (p+136+AddrAUS.o_z_stream__next_out) with (p+160) by lia.
    replace (p+136+AddrAUS.o_z_stream__avail_out) with (p+168) by lia.
    exact (conj ip (conj avail (conj dest left))).
  - split;[exact input_bytes|]. split;[apply GzReadRunPf.in_bytes_ok;exact (proj2 wb)|].
    split;[reflexivity|]. split;[lia|]. split;[lia|].
    exact (conj suffix (conj ir (conj ia (conj islice (conj orr (conj oa (conj oslice loc))))))).
Qed.
End Buffers.
