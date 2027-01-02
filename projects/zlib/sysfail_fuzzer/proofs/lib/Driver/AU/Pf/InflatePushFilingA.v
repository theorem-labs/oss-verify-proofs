(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushTableA InflatePushReturnA InflatePushSeparateA
  InflateDictionaryCloseA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog InflateHead InflateInvCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflatePushResult InflatePushFiling.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_infpush_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA ZtRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt.
Local Open Scope Z_scope.
Module Call := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.
Module Table := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.

Local Lemma short m ha id h : Call.hrepA m ha id h -> ZiHdKept.hshort h.
Proof.
  intros (_ & _ & extra & name & comment).
  assert (bound:forall key bytes,Call.obuf_cells0A m ha key bytes -> ZiHdKept.bshort bytes).
  { intros key [l|] cells;[|exact I]. destruct cells as (p & _ & _ & _ & _ & size & _).
    cbn [ZiHdKept.bshort];lia. }
  exact (conj (bound _ _ extra) (conj (bound _ _ name) (bound _ _ comment))).
Qed.

 
Local Lemma header_after m mx la ha id (h h':gz_header) :
  Table.head_repA m la ha (id,h) -> ZiHdKept.hbufs_kept h h' ->
  Call.hrepA mx ha id h' -> Table.head_repA mx la ha (id,h').
Proof.
  intros (live & (p & address & arena & _) & extra & name & comment)
    (ke & kn & kc & _) (_ & (p' & address' & cells) & extra' & name' & comment').
  rewrite address in address';injection address' as <-.
  assert (buffer:forall key old new, ZiHdKept.hbuf_kept old new ->
    Table.obuf_cellsA m la ha key old -> Call.obuf_cells0A mx ha key new ->
    Table.obuf_cellsA mx la ha key new).
  { intros key old [bytes|] kept before after;[|exact I].
    destruct kept as (original & -> & length_eq).
    destruct before as (q & key_old & block & _). destruct after as (q' & key_new & contents).
    rewrite key_old in key_new;injection key_new as <-.
    exists q;split;[exact key_old|]. split;[now rewrite length_eq|exact contents]. }
  split;[exact live|]. split;[exists p;exact (conj address (conj arena cells))|].
  exact (conj (buffer _ _ _ ke extra extra')
    (conj (buffer _ _ _ kn name name') (buffer _ _ _ kc comment comment'))).
Qed.

Section Filing.
Context {St:Type} (d:dstate AsanCtrl.aptr zt zobj) (slot:N) (z:zstrm) (st:inflate_state)
  (input:list Z) (cap flush:Z) (hooks:zhooks St) (g:St) (st':inflate_state) (zr:ZRet) (hd':gz_header) (g':St).
Let id:=is_head st.
Let hd:=DslZlib.hd_lookup (zt_heads (d_t d)) id.
Let entry:=nthN slot (d_h d) h_empty.
Local Lemma live_header m mx la ha hp :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d -> (N.to_nat slot<length (d_h d))%nat -> h_p entry=Some (ZO_inf z st) ->
  Table.trepA m (d_t d) la ha -> Call.head_atA ha st hp -> (hp<>0 -> Call.hrepA mx ha id hd') ->
  id<>0 -> Table.head_repA m la ha (id,hd) /\ Call.hrepA mx ha id hd'.
Proof.
  intros invariant room selected (_ & _ & records & _) pointer post.
  intro live. pose proof invariant as (_ & _ & _ & head_ids & _).
  assert (member:In entry (d_h d)) by (unfold entry;rewrite nthN_nth;apply nth_In;exact room).
  destruct (head_ids entry z st member selected) as [zero|present];[contradiction|].
  pose proof (P_infpush_lib.hd_lookup_In20 _ _ present) as hit.
  pose proof (proj1 (Forall_forall _ _) records _ hit) as record.
  split;[exact record|]. apply post. unfold Call.head_atA in pointer.
  change (if id=?0 then hp=0 else ha id=Some hp) in pointer.
  rewrite (proj2 (Z.eqb_neq _ _) live) in pointer.
  destruct record as (_ & (p & address & _ & positive & _) & _).
  change (ha id=Some p) in address. rewrite pointer in address;injection address as <-. lia.
Qed.

Theorem filed m mx la ha hp :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d -> (N.to_nat slot<length (d_h d))%nat -> h_p entry=Some (ZO_inf z st) ->
  InflateInvCall.zcall_ok (mkZCall input cap z) -> zlength input<=8192 ->
  InflateHead.inflate_hm ivar_16 hooks st (mkZCall input cap z) flush hd g=Prog.MRet (((st',zr),hd'),g') ->
  Table.trepA m (d_t d) la ha -> Call.head_atA ha st hp -> (hp<>0 -> Call.hrepA mx ha id hd') ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv (InflatePushResult.file d slot (h_n entry) (zr_strm zr) st' id hd') /\
  (id<>0 -> ZiHdKept.hbufs_kept hd hd' /\ ZiHdKept.hfit hd' /\ Table.head_repA mx la ha (id,hd')).
Proof.
  intros invariant room selected valid staged result before pointer post.
  pose proof (live_header m mx la ha hp invariant room selected before pointer post) as header.
  destruct (InflatePushFiling.filed_result _ _ _ _ _ _ _ _ _ _ _ _ _
    invariant room selected valid staged result
    (fun live=>short mx ha id hd' (proj2 (header live)))) as (filed_ok & kept_fit).
  split;[exact filed_ok|]. intro live. destruct (kept_fit live) as (kept & fit).
  destruct (header live) as (original & written).
  exact (conj kept (conj fit (header_after m mx la ha id hd hd' original kept written))).
Qed.

 
Theorem filed_table m mx la ha hp :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d -> (N.to_nat slot<length (d_h d))%nat -> h_p entry=Some (ZO_inf z st) ->
  Table.trepA m (d_t d) la ha -> Call.head_atA ha st hp -> (hp<>0 -> Call.hrepA mx ha id hd') ->
  ZiHdKept.hbufs_kept hd hd' -> InflatePushTableA.separate la ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.keepsA m mx (fun a => Table.tfpA (d_t d) la ha a /\
    (id<>0 -> forall r, In r (Table.head_rangesA ha (id,hd')) -> ~(fst r<=a<fst r+snd r))) ->
  let dx:=InflatePushResult.file d slot (h_n entry) (zr_strm zr) st' id hd' in
  Table.trepA mx (d_t dx) la ha /\
  (forall a, Table.tfpA (d_t dx) la ha a -> Table.tfpA (d_t d) la ha a).
Proof.
  intros invariant room selected before pointer post kept apart keep dx.
  unfold dx,InflatePushResult.file,InflatePushResult.synchronize. destruct (Z.eqb_spec id 0) as [zero|nonzero].
  - split;[|intros a covered;exact covered]. apply (ZtRepLawsA.trepA_frame m mx _ la ha before).
    intros a range inside. apply keep;[exact range|]. split;[exact inside|contradiction].
  - change (Table.trepA mx (InflatePushTableA.put_syncA (d_t d) id hd') la ha /\
      forall a, Table.tfpA (InflatePushTableA.put_syncA (d_t d) id hd') la ha a -> Table.tfpA (d_t d) la ha a).
    pose proof invariant as (_ & _ & _ & heads & views & _).
    assert (member:In entry (d_h d)) by (unfold entry;rewrite nthN_nth;apply nth_In;exact room).
    destruct (heads entry z st member selected) as [zero|present];[contradiction|].
    destruct (live_header m mx la ha hp invariant room selected before pointer post nonzero) as (original & hrep).
    pose proof (header_after m mx la ha id hd hd' original kept hrep) as written.
    split.
    + eapply (InflatePushTableA.trepA_head_put_sync_ok m mx (d_t d) la ha id hd');
        [exact before|exact apart|exact present| |exact kept|exact written|].
      * intros same;rewrite <-same. apply views. now rewrite same.
      * intros a range [inside outside]. apply keep;[exact range|]. split;[exact inside|auto].
    + intros a covered. exact (InflatePushTableA.tfpA_put_sync_subA m (d_t d) la ha id hd' a before present kept covered).
Qed.

 
#[local] Abbreviation driver_ai := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Theorem file_public {rc:runConstT} ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R s F la lbl ha ps lo pv inp outp hp m d' s' R' ms' :
  Call.infw_postA driver_ai ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R d s (ArmStmtSAU.ac_lb F ++ la) lbl (ArmStmtSAU.ac_fk F) ha lo pv inp outp cap hp input st hd m
    (((st',zr),hd'),d') s' R' ms' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP driver_ai L R (ModelA.psa_m s)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa F la lbl) m ->
  LibRepFullA.librepFullAH ha m d ps la lbl -> (slot<16)%N -> h_p entry=Some (ZO_inf z st) ->
  nth (N.to_nat slot) ps 0 = pv -> ArmStmtSAU.scratch_okA m d la ->
  Step.rw_cells DAUSImg.psegsAUS m AddrAUS.d_sc_out [Cells.C8 (Z_to_bv 64 outp)] ->
  0<=outp<2^64 -> cap<=16384 -> Call.head_atA ha st hp ->
  let final:=InflatePushResult.file d' slot (h_n entry) (zr_strm zr) st' id hd' in
  Table.trepA (ms_mem ms') (d_t final) la ha /\
  (forall a, Table.tfpA (d_t final) la ha a -> Table.tfpA (d_t d) la ha a).
Proof.
  intros native heap library small selected word scratch output address capacity pointer final.
  pose proof library as (_ & [before slots] & _ & _ & _ & _ & handles & _ & _ & invariant & _).
  assert (room:(N.to_nat slot<length (d_h d))%nat) by (rewrite handles;lia).
  assert (stored: h_p (nth (N.to_nat slot) (d_h d) h_empty)=Some (ZO_inf z st)) by
    (unfold entry in selected;now rewrite nthN_nth in selected).
  assert (apart:InflatePushReturnA.separated driver_ai sp (ArmStmtSAU.ac_lb F ++ la) lbl (ArmStmtSAU.ac_fk F)
    (d_blocks d) pv st outp cap (InflatePushReturnA.caller_table (d_t d) la ha id hd')).
  { eapply (InflatePushSeparateA.from_driver F la lbl L R (ModelA.psa_m s) m heap d ps ha (N.to_nat slot) z st pv sp outp cap hd');
      first [exact library|lia|eassumption]. }
  destruct (@InflatePushReturnA.from_post rc driver_ai ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R d s (ArmStmtSAU.ac_lb F ++ la) lbl (ArmStmtSAU.ac_fk F) ha la lo pv inp outp cap hp input st hd m
    st' zr hd' d' s' R' ms' native pointer apart) as (hrep & kept & _ & _ & frame & nb & nl & allocated & _).
  pose proof (filed_table m (ms_mem ms') la ha hp invariant room selected before pointer hrep kept
    (InflatePushTableA.separate_from_heap driver_ai L R (ModelA.psa_m s) F la lbl m heap) frame) as represented.
  assert (same: d_t d'=d_t d) by (exact (f_equal (@d_t _ _ _) allocated)).
  unfold final,InflatePushResult.file,InflatePushResult.synchronize in *.
  destruct (id=?0);cbn [sd_t sd_h d_t] in represented |- *;now rewrite same.
Qed.

 
Theorem file_public_ztinv {rc : runConstT} ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R s LB lbl FK ha la ps lo pv inp outp hp m d' s' R' ms' :
  Call.infw_postA driver_ai ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R d s LB lbl FK ha lo pv inp outp cap hp input st hd m (((st',zr),hd'),d') s' R' ms' ->
  LibRepFullA.librepFullAH ha m d ps la lbl -> (slot < 16)%N -> h_p entry = Some (ZO_inf z st) ->
  Call.head_atA ha st hp -> InflateInvCall.zcall_ok (mkZCall input cap z) -> zlength input <= 8192 ->
  InflateHead.inflate_hm ivar_16 hooks st (mkZCall input cap z) flush hd g = Prog.MRet (((st',zr),hd'),g') ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv
    (InflatePushResult.file d' slot (h_n entry) (zr_strm zr) st' id hd').
Proof.
  intros post (_ & [before _] & _ & _ & _ & _ & size & _ & _ & invariant & _)
    small selected pointer valid staged execution.
  destruct post as (_ & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
    & fr & fc & mx & nb & NL & _ & _ & allocation & _ & _ & _ & _ & _ & _ & _
    & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & header & _).
  assert (room : (N.to_nat slot < length (d_h d))%nat) by (rewrite size; lia).
  destruct (filed m mx la ha hp invariant room selected valid staged execution before pointer header)
    as [model _].
  assert (handles : d_h d' = d_h d) by exact (f_equal (@d_h _ _ _) allocation).
  assert (table : d_t d' = d_t d) by exact (f_equal (@d_t _ _ _) allocation).
  eapply LibRepAP.ztinvA_ext; [| |exact model].
  all: unfold InflatePushResult.file, InflatePushResult.synchronize;
    destruct (id =? 0); cbn [sd_h sd_t d_h d_t]; now rewrite ?handles, ?table.
Qed.



Theorem file_public_dinv {rc : runConstT} ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R s LB lbl FK ha lo pv inp outp hp m d' s' R' ms' :
  Call.infw_postA driver_ai ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R d s LB lbl FK ha lo pv inp outp cap hp input st hd m (((st',zr),hd'),d') s' R' ms' ->
  ArmSpecSA.dinv d -> (slot < 16)%N -> d_alloc_n d' < 2^31 ->
  let final := InflatePushResult.file d' slot (h_n entry) (zr_strm zr) st' id hd' in
  ArmSpecSA.dinv final /\ VmRepA.aef_cells DAUSImg.psegsAUS DAUSImg.PAEF_BLOCK
    DAUSImg.PAEF_EXT (ms_mem ms') final.
Proof.
  intros post driver small limit final.
  destruct post as (_ & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
    & fr & fc & mx & nb & NL & state & _ & allocation & counter & bounds & nodup & _ & _ & _ & effects & _).
  assert (handles : d_h d' = d_h d) by exact (f_equal (@d_h _ _ _) allocation).
  pose proof (ArmSpecSA.di_wf _ driver) as wf.
  assert (room : (N.to_nat slot < length (d_h d'))%nat) by (rewrite handles, (VmRepA.vw_h_len _ wf); lia).
  assert (returned : ArmSpecSA.dinv d').
  { rewrite allocation. apply InflateDictionaryCloseA.dinv_allocGA; [exact driver| |].
    - pose proof (VmRepA.vw_alloc_n _ wf). lia.
    - apply (InflateDictionaryCloseA.ids_ok_growGA nb (d_blocks d) (d_alloc_n d) (d_alloc_n d'));
        [exact (ArmSpecSA.di_ids _ driver)|exact bounds|exact nodup|lia]. }
  split.
  - unfold final, entry. rewrite <- handles. apply InflatePushFiling.filed_dinv; assumption.
  - rewrite state. unfold final, InflatePushResult.file, InflatePushResult.synchronize.
    destruct (id =? 0); exact effects.
Qed.
End Filing.
