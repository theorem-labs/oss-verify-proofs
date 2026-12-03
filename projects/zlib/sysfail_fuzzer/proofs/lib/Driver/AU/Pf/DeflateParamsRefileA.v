(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateTableFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA LibRepAP LibLawsSlotSetA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdHdrpApiU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require A4_bk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvBk DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PrimeSlotA DeflateParamsBufferA DeflateParamsPreserveA InflateResetRegionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From Stdlib Require Import Permutation.
Import ListNotations. Local Open Scope Z_scope.

Section Restore.
Context {rc:runConstT}.
Variables (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m m':mem) (ps:list Z) (LA LBL:list (aptrA*Z*Z))
 (HA:Z->option Z) (idx:N) (z:zstrm) (ds:deflate_state) (n pv:Z).
Let i:=N.to_nat idx.
Let e:={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=n|}.
Let old:=def_blksA ds.
Hypotheses (rep:LibRepFullA.librepFullAH HA m d ps LA LBL)
 (hp0:AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F LA LBL) m)
 (bound:(idx<16)%N) (slot:nthN idx (d_h d) h_empty=e) (ptr:nthN idx ps 0=pv)
 (numbers:List.NoDup (map fst (d_blocks d)))
 (new_stream:ZdRepA.srep_defA m' (bmapA (d_blocks d) LBL) HA pv z ds)
 (kept:keepsA m m' (fun a=>with_shadowA (fun x=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (lremsA old (d_blocks d) LBL) x \/
   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (lib_arenaA LA) x /\ ~ fp_strmA pv x)) a \/ (statics_rngA a \/ ihdr_rangeA a))).
Lemma refile_slot z' ds'
  (same_blocks:def_blksA ds'=old)
  (valid:zt_slot_okA (d_t d) {|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z' ds');h_n:=n|})
  (stream:ZdRepA.srep_defA m' (bmapA (d_blocks d) LBL) HA pv z' ds') :
  LibRepFullA.librepFullAH HA m' (sd_h d (set_nthN idx (d_h d)
    {|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z' ds');h_n:=n|})) ps LA LBL.
Proof.
 pose proof LibRepFullA.rep_lawsA_full as (sd & si & md & mi & tf & locate & tr_arena & cells & beg & tt & gdf & gif & grf & gdm & gim & grm & tft).
 pose proof rep as (statics & (tr & slots) & rel & perm & apart & len4 & h16 & p16 & dist & zinv & buffer).
 assert (small:(i<16)%nat) by (unfold i;lia).
 assert (at_slot:nth i (d_h d) h_empty=e) by (unfold i;rewrite <-nthN_nth;exact slot).
 assert (at_word:nth i ps 0=pv) by (unfold i;rewrite <-nthN_nth;exact ptr).
 assert (inf: (exists z0 st0,h_p (nth i (d_h d) h_empty)=Some (ZO_def z0 st0)) \/
             (exists z0 st0,h_p (nth i (d_h d) h_empty)=Some (ZO_inf z0 st0))) by (left;exists z,ds;now rewrite at_slot).

 set (entry:={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z' ds');h_n:=n|}).
 set (next:=sd_h d (set_nthN idx (d_h d) entry)).
 assert (hs:d_h next=set_nth i (d_h d) entry) by (unfold next;rewrite A_hinsPfA.d_h_sd_hA;apply set_nthN_set_nth).
 assert (zinv':OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv next).
 { unfold next;rewrite set_nthN_set_nth;apply LibRepAP.ztinvA_set;assumption. }
 assert (pm:Permutation (map fst (d_blocks next)) (slots_blksA (d_h next))).
 { rewrite hs. transitivity (slots_blksA (d_h d));[exact perm|].
   pose proof (LibRepAP.slots_blksA_set_nth (d_h d) i entry ltac:(lia)) as swap.
   rewrite at_slot in swap.
   change (Permutation (slots_blksA (set_nth i (d_h d) entry)++old) (slots_blksA (d_h d)++def_blksA ds')) in swap.
   rewrite same_blocks in swap;apply Permutation_sym;now apply Permutation_app_inv_r in swap. }
 pose proof (InflateTableFrameA.trep_moveR _ _ _ _ tf locate _ _ _ tt tft m m' d next ps LA LBL HA i rep small inf
   ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as table.
 destruct table as (tr' & footprint').
 { intros a range [blk|img];apply kept;try exact range.
   - left;rewrite at_word in blk. destruct blk as [payload|(x & payload & ->)];[left;now right|right;exists x;split;[now right|reflexivity]].
   - now right. }
 eapply (InflateTableFrameA.lu_refile_strmR _ _ _ _ sd si md mi _ _ _ gdf gif grf gdm gim grm AI _ R (psa_m s) (ac_lb F) (ac_fk F)
    m m' d next ps LA LBL LBL HA i entry old (fun _=>False) [] [] [] rep small inf).
 - rewrite at_slot;reflexivity.
 - exact hs.
 - exact tr'.
 - exact footprint'.
 - contradiction.
 - intros x empty;destruct empty.
 - reflexivity.
 - reflexivity.
 - exact I.
 - exact numbers.
 - exact numbers.
 - exact pm.
 - exact zinv'.
 - exact hp0.
 - rewrite at_word;intros a r [inside|img];apply kept;try exact r.
   + left;destruct inside as [p|(x & p & ->)];[left|right;exists x;split;[|reflexivity]];destruct p as [p|(b & nstr & _)];first [now left|right;now split].
   + now right.
 - rewrite at_word;unfold slot_repA;cbn [entry h_kind h_p h_n kind_ofA]. pose proof (slots i small) as oldrep;rewrite at_slot,at_word in oldrep.
   destruct oldrep as (kind & nonnull & arena & _). split;[reflexivity|]. split;[exact nonnull|]. split;[exact arena|]. exact stream.
 - left;eexists;eexists;reflexivity.
Qed.
Lemma refile : LibRepFullA.librepFullAH HA m' d ps LA LBL.
Proof.
  pose proof rep as (_ & _ & _ & _ & _ & _ & h16 & _ & _ & zinv & _).
  pose proof (LibLawsSlotSetA.ztinv_slotA d i zinv ltac:(unfold i;lia)) as valid.
  unfold i in valid;rewrite <-nthN_nth,slot in valid.
  pose proof (refile_slot z ds eq_refl valid new_stream) as result.
  fold (PrimeSlotA.Q.hs09 d idx z ds n) in result. now rewrite (PrimeSlotA.refile _ _ _ _ _ slot) in result.
Qed.

Lemma refile_params zc level strategy ds' zr
  (call:DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds zc level strategy=(ds',zr))
  (used:Z.land n DslZlib.DEF_USED<>0)
  (header:DeflateHdrpDef.HDRP (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds')
  (stream:ZdRepA.srep_defA m' (bmapA (d_blocks d) LBL) HA pv (zr_strm zr) ds') :
  LibRepFullA.librepFullAH HA m' (sd_h d (set_nthN idx (d_h d)
    {|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def (zr_strm zr) ds');h_n:=n|})) ps LA LBL.
Proof.
  apply refile_slot;[| |exact stream].
  - pose proof (A4_bk.params_bk _ _ _ _ _ _ _ call) as blocks.
    unfold DeflInvBk.bk in blocks;injection blocks as self window prev head pending _ _ _.
    unfold old,def_blksA;now rewrite self,window,prev,head,pending.
  - pose proof rep as (_ & _ & _ & _ & _ & _ & h16 & _ & _ & zinv & _).
    pose proof (LibLawsSlotSetA.ztinv_slotA d i zinv ltac:(unfold i;lia)) as valid.
    unfold i in valid;rewrite <-nthN_nth,slot in valid. destruct valid as [known ok].
    pose proof (ZtKeepD.dparams_gzhead _ _ _ _ _ _ _ call) as same.
    pose proof (ZdHdrpApiU.wr_params_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds zc level strategy) as wrap.
    rewrite call in wrap.
    split;[cbn [h_p];rewrite same;exact known|].
    exact (A_deffU.dho_used_on _ _ _ _ ok used header same wrap).
Qed.
End Restore.

 
Lemma refile_with_output {rc:runConstT} (F:actxA) R d s m m' c LA LBL er HA idx z ds n pv sp
    (so oc:Z) op zc level strategy ds' zr
  (opened:MemInvAo LR HP AI F R d s m c LA LBL er)
  (rep:LibRepFullA.librepFullAH HA m d (pws c) LA LBL)
  (di:dinv d) (small:(idx<16)%N)
  (slot:nthN idx (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=n|})
  (ptr:nthN idx (pws c) 0=pv)
  (scratch:In (op,so-16,16400) (scr_tailA LA)) (capacity:0<=oc<=16384)
  (above:AddrAUS.img_hi<=so-16)
  (heap:AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F LA LBL) m')
  (frame:forall a,0<=a<2^64 -> AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) (LBa F LA LBL) sp a ->
    ~ DeflateParamsPreserveA.touched (bmapA (d_blocks d) LBL) pv ds so oc a ->
    m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None))
  (call:DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds zc level strategy=(ds',zr))
  (used:Z.land n DslZlib.DEF_USED<>0)
  (header:DeflateHdrpDef.HDRP (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds')
  (stream:ZdRepA.srep_defA m' (bmapA (d_blocks d) LBL) HA pv (zr_strm zr) ds') :
  LibRepFullA.librepFullAH HA m' (sd_h d (set_nthN idx (d_h d)
    {|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def (zr_strm zr) ds');h_n:=n|})) (pws c) LA LBL.
Proof.
  pose proof opened as (_ & _ & _ & _ & _ & oldheap & _).
  pose proof rep as (_ & (_ & slots) & labels & _).
  pose proof (slots (N.to_nat idx) ltac:(lia)) as selected.
  rewrite <-!nthN_nth,slot,ptr in selected. destruct selected as (_ & _ & (b & live & base & size) & _).
  pose proof (proj2 (di_ids _ di)) as numbers.
  eapply (refile_params F R d s m m' (pws c) LA LBL HA idx z ds n pv rep oldheap small slot ptr numbers);
    [|exact call|exact used|exact header|exact stream].
  refine (InflateResetRegionA.kept_on F R R s s m m' LA LBL d pv sp [] (def_blksA ds) b
    oldheap heap labels numbers live base size (fun _ h=>False_rect _ h) _).
  intros a area range active other. apply frame;[exact range|exact active|].
  intros [inside|output];[exact (other inside)|].
  destruct area as [(k & member & within)|[globals|ihdr]].
  - pose proof (DeflateParamsBufferA.apart F R d s m c LA LBL er so op opened scratch k
      (in_or_app _ _ _ (or_intror member))) as separate.
    change (ab3_addr k<=a<ab3_addr k+ab3_size k) in within. clear - within output separate capacity. lia.
  - pose proof (LibRepAP.statics_rngA_dslc _ globals).
    assert (A_DSLC_HI<=AddrAUS.img_hi) by (vm_compute;easy). lia.
  - unfold ihdr_rangeA in ihdr.
    assert (AddrAUS.d_ihdr+48<=AddrAUS.img_hi) by (vm_compute;easy). lia.
Qed.
