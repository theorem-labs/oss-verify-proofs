(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Permutation Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateState ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require RSimD VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdHdrpU ZdHdrpApiU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BudKeepC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require blk_deflate_gm_r2_proofS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA BlkDef BlkKeepD DinvKeepB LibInvD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require deflate_push_siteO_r2_proofS.
Module Slot := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.
Module Table := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.
Module Ids := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.
Module Budget := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.
Module Head := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdHdrpU.
Module Rd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiDefU.
Module HeaderApi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdHdrpApiU.
Module BlockKeep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkKeepD.
Module Driver := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.
Local Open Scope Z_scope.



Local Lemma header_input ds z input (capacity:N) :
  Rd.dsk_rdi ds z -> Head.HIN (set_strm ds (cstrm_of_call (mkZCall input (Z.of_N capacity) z))).
Proof.
  set (pending:=fun s=>0<=ds_pending s /\ ds_pending s+2<2^32 /\ 12<=ds_pending_buf_size s<2^32).
  assert (bounds:forall s,DeflateInv.DI s -> 0<=ds_bi_valid s<=16 /\ pending s).
  { intros s (cfg & inv). pose proof (DeflateInv.cf_lbs _ cfg) as lit.
    pose proof (DeflateInv.cf_hbits _ cfg) as bits. pose proof (DeflateInv.cf_pbs _ cfg) as buffer.
    assert (size:128<=ds_lit_bufsize s<=32768).
    { rewrite lit;split;[change 128 with (2^7)|change 32768 with (2^15)];apply Z.pow_le_mono_r;lia. }
    pose proof (DeflateInv.di_bv _ _ _ _ inv) as bi. pose proof (DeflateInv.di_pend _ _ _ _ inv) as pn.
    pose proof (DeflateInv.di_pout _ _ _ _ inv) as po. pose proof (DeflateInv.di_pop _ _ _ _ inv) as sum.
    change (0<=ds_bi_valid s<=16) in bi. change (0<=ds_pending s) in pn. change (0<=ds_pending_out s) in po.
    change (8*(ds_pending_out s+ds_pending s)+ds_bi_valid s <= 8*(ds_lit_bufsize s*4)) in sum.
    split;[exact bi|unfold pending;lia]. }
  intros (_ & none & some & _). assert (facts:0<=ds_bi_valid ds<=16 /\ pending ds).
  { destruct (Z.eq_dec (ds_gzhead ds) 0) as [zero|live];[exact (bounds ds (none zero))|].
    destruct (some live) as ((di & bi & _) & _). destruct (bounds _ di) as (_ & retained).
    split;[exact bi|]. unfold Rd.r_hn in retained;destruct (Rd.r_hz ds);exact retained. }
  destruct facts as (bi & pn & cap & size). unfold Head.HIN.
  change (0<=ds_bi_valid ds<=16 /\ 0<=ds_pending ds /\ ds_pending ds+2<2^32 /\
    0<=Z.of_N capacity /\ 12<=ds_pending_buf_size ds<2^32).
  exact (conj bi (conj pn (conj cap (conj (N2Z.is_nonneg _) size)))).
Qed.

Section Return.
Context (d:dstate AsanCtrl.aptr zt zobj) (slot:N) (hn:Z) (z:zstrm) (ds:deflate_state)
  (input:list Z) (capacity choice:N) (ds':deflate_state) (zr:ZRet).
Let header := DslZlib.hd_lookup (zt_heads (d_t d)) (ds_gzhead ds).
Let call := mkZCall input (Z.of_N capacity) z.
Let flush := ZArmsGen.def_flushes choice.
Let old := {|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|}.
Let returned := {|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def (zr_strm zr) ds');h_n:=Z.lor hn DslZlib.DEF_USED|}.
Let next := sd_h d (set_nthN slot (d_h d) returned).

Definition outcome : Prop :=
  nthN slot (d_h next) h_empty=returned /\ Driver.dinv next /\ Table.ztinv next /\
  Slot.zt_slot_ok (d_t next) returned /\ (Block.dblk d -> Block.dblk next) /\
  Ids.def_blks ds'=Ids.def_blks ds /\
  Permutation (Ids.slots_blks (d_h next)) (Ids.slots_blks (d_h d)).

Theorem filed :
  Driver.dinv d -> Table.ztinv d -> (slot<16)%N ->
  nthN slot (d_h d) h_empty=old -> Rd.dsk_rdi ds z ->
  DeflateGz.deflate_gm header ds call flush=(ds',zr) -> outcome.
Proof.
  intros driver table small selected rdi run. unfold outcome.
  pose proof (Driver.di_wf _ driver) as wf.
  assert (room:(N.to_nat slot<length (d_h d))%nat) by (rewrite (VmRepA.vw_h_len _ wf);lia).
  pose proof selected as at_index;rewrite nthN_nth in at_index.
  assert (in_table:In old (d_h d)) by (rewrite <-at_index;now apply nth_In).
  assert (number:0<=hn<2^64) by exact (proj2 (proj1 (Forall_forall _ _) (VmRepA.vw_h _ wf) _ in_table)).
  assert (same_header:=ZtKeepD.dgm_gzhead _ _ _ _ _ _ run).
  pose proof (deflate_push_siteO_r2_proofS.deflate_gm_blksDPS _ _ _ _ _ _ run) as same_blocks.
   
  set (plain:=RSimD.dmap (fun _:AsanCtrl.aptr=>((0%N,0),0):ProgDeps.bptr) d).
  pose proof (Laws.ztinv_slot plain (N.to_nat slot) table room) as source.
  change (Slot.zt_slot_ok (d_t d) (nth (N.to_nat slot) (d_h d) h_empty)) in source;rewrite at_index in source.
  assert (valid:Slot.zt_slot_ok (d_t d) returned).
  { eapply Laws.zt_slot_ok_def_keep;[exact source|reflexivity|reflexivity|exact same_header|].
    intro previous. pose proof (HeaderApi.DEFF_push hn header ds call flush previous
      (header_input ds z input capacity rdi)) as ok. rewrite run in ok.
    change (Table.def_hdr_ok (d_t d) (Z.lor hn DslZlib.DEF_USED) ds').
    unfold Table.def_hdr_ok;rewrite same_header;exact ok. }
  split;[unfold next;cbn [sd_h d_h];rewrite set_nthN_set_nth,nthN_nth;now apply nth_set_nth_same|].
  split;[exact (SA_A15_lib.hstore_dinvSA d slot DslZlib.K_DEF (ZO_def (zr_strm zr) ds') _ driver eq_refl ltac:(change (1<=3<=64);lia)
    (DinvKeepB.lor_DEF_USED_u64 hn number))|].
  split;[unfold next;rewrite set_nthN_set_nth;exact (Laws.ztinv_set plain (N.to_nat slot) returned table valid)|].
  split;[exact valid|]. split.
  - intro blocks. pose proof (Budget.def_flushes_range choice) as flush_range.
    assert (nonnegative:0<=flush) by exact (proj1 flush_range).
    pose proof (blk_deflate_gm_r2_proofS.blk_deflate_gm_r2_proofS header ds z call flush nonnegative rdi
      (blocks slot z ds ltac:(rewrite selected;reflexivity))) as block_after.
    rewrite run in block_after. apply BlockKeep.dblk_set;[exact blocks|].
    intros z1 ds1 payload. change (Some (ZO_def (zr_strm zr) ds')=Some (ZO_def z1 ds1)) in payload.
    injection payload as _ <-. exact block_after.
  - split;[exact same_blocks|].
    pose proof (Ids.slots_blks_set_nthN (d_h d) slot returned room) as replacement.
    rewrite selected in replacement.
    change (Permutation (Ids.slots_blks (d_h next) ++ Ids.def_blks ds)
      (Ids.slots_blks (d_h d) ++ Ids.def_blks ds')) in replacement.
    rewrite same_blocks in replacement;now apply Permutation_app_inv_r in replacement.
Qed.
End Return.
