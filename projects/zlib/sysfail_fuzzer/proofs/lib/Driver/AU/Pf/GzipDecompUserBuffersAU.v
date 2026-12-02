(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step ZBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadRunPf GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzLeafStateAU F_tramp_sysm_file_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzInflCallSAU GzipUserPlacement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A44_write_buf GzipDecompStaticOutputAU GzipDecompBuffersAU
  GzipDecompApartAU GzipLookCopyDataAU GzipLookReturnedAU.
Import ListNotations.
Open Scope Z_scope.
Local Notation io := AddrAUS.d_sc_io.
Local Notation segs := psegsAUS.
Local Notation wz := (Z_to_bv 64).
Local Notation static := GzipDecompStaticOutputAU.inside.
Local Notation native := (GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Module G := GzInflCallSAU.
Module C := GzCallInstSAU.
Module I := AInstanceFSAU.
Module Data := GzipLookCopyDataAU.
Module Buf := GzipDecompBuffersAU.
Module Apart := GzipDecompApartAU.

Section Call.
Context {rc:runConstT}.
Local Notation all := GzCallAU.gz_blocksA.
Local Notation fp := (GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi).

Lemma placed L R m lo p n : C.gzc_glob_shzA m -> fp L R lo -> static p n ->
  amem_rng p n /\ G.gzi_slice_okAU R m p n.
Proof.
  intros [globals _] (_ & _ & img & shadow) range. unfold static in range.
  destruct SAU_A44_write_buf.write_scio_row44 as [row mutable].
  destruct (GlobShzA.glob_okA _ _ _ globals row mutable) as [sh checked].
  split;[unfold amem_rng,SHB;left;lia|]. intros q k lower upper positive.
  split.
  - exact (F_tramp_sysm_file_get.fgk_shz_sub m io 32769 q k ltac:(lia) ltac:(lia) positive ltac:(lia) ltac:(lia) sh).
  - split;[exact (F_tramp_sysm_file_get.fgk_asan_win_sub m io 32769 q k checked ltac:(lia) ltac:(lia) ltac:(lia))|].
    split.
    + apply (ExecF.rng_sub _ _ _ _ _ img);lia.
    + eapply (F_tramp_sysm_file_get.fgk_win_shad_rng_sub R io 32769 q k);[|lia|lia|lia|lia].
      unfold CalleeF6a.win_shad_rng;eapply ExecF.rng_sub;[exact shadow|apply Z.leb_le;vm_compute;reflexivity|apply Z.leb_le;vm_compute;reflexivity].
Qed.

Theorem pending L R st m bl lb lib fk p g dst cap lo :
  AMalloc_iface.AHEAP I.AI_SA L R st (all lb lib fk) m ->
  native m (bmapA bl lib) p g -> GzStateBlkA.gz_in_heapA (bmapA bl lib) g (lb++lib) ->
  GzReadM.gz_rinv g -> GzReadRun.gz_rdWB g -> 0<gz_avail_in g ->
  C.gzc_glob_shzA m -> fp L R lo -> static dst cap -> 0<cap ->
  rw_cells segs m (p+160) [C8 (wz dst)] -> rw_cells segs m (p+168) [C4 (wz cap)] ->
  let inb := GzReadM.gz_in_bytes g in let n := ZIface.zlength inb in
  exists inp base junk, Data.buffer_locations (bmapA bl lib) g inp base /\
    G.gzi_cursorsAU m (p+136) inp n dst cap /\
    bytes_at segs m inp (Stdio.to_bytes inb) /\ Forall (fun b=>0<=b<256) inb /\
    n=gz_avail_in g /\ n+4<2^31 /\ cap<2^31 /\
    rw_cells segs m dst [CB (Z.to_nat cap) junk] /\
    G.gzi_in_blocksAU (lb++lib) inp n /\ amem_rng inp n /\ G.gzi_slice_okAU R m inp n /\
    amem_rng dst cap /\ G.gzi_slice_okAU R m dst cap.
Proof.
  cbv zeta. intros heap rep owned [rh empty] wb positive global fp0 range avail dest left.
  destruct (Data.extract_blocks L R m st bl lb lib fk p g heap rep owned rh empty positive)
    as (src & base & oldptr & old & data & old_len & loc).
  pose proof loc as (bi & ii & bo & oo & ki & ko & off & inp & out & ki_map & ko_map & next &
      source & target & off_ok & isize & osize).
  destruct data as [pos nbytes _ _ _ _ _ _ ip _ _ input_bytes _ _ _ _ _].
  change (Z.of_nat (length (map (Z_to_bv 8) (GzReadM.gz_in_bytes g)))=gz_avail_in g) in nbytes.
  rewrite length_map in nbytes. change (ZIface.zlength (GzReadM.gz_in_bytes g)=gz_avail_in g) in nbytes.
  pose proof (GzipLookReturnedAU.fields L R m st bl lb lib fk p g heap rep rh) as (_ & _ & _ & _ & input_left & _).
  assert (ir:G.gzi_in_blocksAU (lb++lib) src (gz_avail_in g)).
  { exists ki;split;[apply in_or_app;right;eapply bmapA_In;exact ki_map|lia]. }
  destruct (Buf.placed L R st m lb lib fk _ _ heap ir) as [input_mem input_safe].
  destruct (placed L R m lo dst cap global fp0 range) as [out_mem out_safe].
  destruct (GzipDecompStaticOutputAU.bytes m dst (Z.to_nat cap) ltac:(rewrite Z2Nat.id by lia;exact range)) as [junk output].
  pose proof (GzReadM.gz_rhinv_want g rh) as [_ limit].
  pose proof rh as (_ & _ & _ & _ & _ & bounded & _).
  exists src,base,junk;rewrite nbytes;split;[exact loc|]. split.
  - unfold G.gzi_cursorsAU. change (p+136+AddrAUS.o_z_stream__next_in) with (p+136+0).
    replace (p+136+0) with (p+136) by lia.
    replace (p+136+AddrAUS.o_z_stream__avail_in) with (p+144) by lia.
    replace (p+136+AddrAUS.o_z_stream__next_out) with (p+160) by lia.
    replace (p+136+AddrAUS.o_z_stream__avail_out) with (p+168) by lia.
    exact (conj ip (conj input_left (conj dest left))).
  - split;[exact input_bytes|]. split;[apply GzReadRunPf.in_bytes_ok;exact (proj2 wb)|].
    split;[reflexivity|]. split;[lia|]. split;[clear - range avail;unfold static in range;lia|].
    exact (conj output (conj ir (conj input_mem (conj input_safe (conj out_mem out_safe))))).
Qed.

Lemma separate L R st m bl lb lib fk p g inp base z ist dest n :
  AMalloc_iface.AHEAP I.AI_SA L R st (all lb lib fk) m ->
  GzStateBlkA.gz_in_heapA (bmapA bl lib) g (lb++lib) ->
  GzStateBlkA.blk_isA (bmapA bl lib) (gz_self g) p 248 ->
  Data.buffer_locations (bmapA bl lib) g inp base ->
  gz_strm g=GzInf z ist -> static dest n -> 0<=gz_size g ->
  AddrAUS.img_hi<=inp-4 /\
  (forall a, inp-4<=a<inp+gz_avail_in g ->
    ~(p+136<=a<p+136+112) /\ ~GzStateBlkA.gz_blks_fpA (bmapA bl lib) (LibInvD.inf_blks ist) a) /\
  (forall a, dest<=a<dest+n -> ~(p+136<=a<p+136+112) /\
    ~GzStateBlkA.gz_blks_fpA (bmapA bl lib) (LibInvD.inf_blks ist) a /\
    ~(inp-4<=a<inp+gz_avail_in g) /\ ~A_tmallocStmt.tm_XA a).
Proof.
  intros heap own self locations stream range size.
  destruct (Apart.regions L R st lb lib fk m heap _ g p inp base 0 z ist own self locations stream ltac:(lia))
    as [before [input _]]. split;[exact before|]. split;[exact input|].
  destruct self as [k [present [addr _]]].
  pose proof (Apart.above_image L R st lb lib fk m heap k (bmapA_In _ _ _ _ present)) as limit.
  unfold static in range. intros a dest_a. split;[lia|]. split.
  - intros (b & block & _ & hit & bound).
    pose proof (Apart.above_image L R st lb lib fk m heap block (bmapA_In _ _ _ _ hit));lia.
  - split;[lia|]. exact (GzipUserPlacement.counters dest n a range dest_a).
Qed.
End Call.
