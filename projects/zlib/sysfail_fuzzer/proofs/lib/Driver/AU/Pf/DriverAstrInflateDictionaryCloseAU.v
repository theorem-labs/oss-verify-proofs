(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrInflateDictionaryRegionAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StdoutGrantAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU InflateResetShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateDictionaryTableA InflateDictionaryRegionA InflateDictionaryPreserveA CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require InflatePrimeSiteA deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmHsetSA LibRepA LibRepAP A_hsiteS KillKitSA KillKeepSA A_hinsPfA RelroCellsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AFpZone AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From Stdlib Require Import Permutation.
Import ListNotations. Local Open Scope Z_scope.
  Lemma vm_wf_allocGA : forall (d : DS) bl k, vm_wf d -> 0 <= k < 2^31 -> vm_wf (sd_alloc_n (sd_blocks d bl) k).
  Proof. intros d bl k W Hk. destruct W. constructor; cbn; assumption. Qed.

  Lemma dinv_allocGA : forall (d : DS) bl k, dinv d -> 0 <= k < 2^31 -> ids_ok bl k -> dinv (sd_alloc_n (sd_blocks d bl) k).
  Proof.
    intros d bl k [W L Ar H0 BY ID] Hk IDS. constructor; cbn; try assumption. apply vm_wf_allocGA; assumption.
  Qed.

  Lemma NoDup_app_disjGA : forall (l1 l2 : list N), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) ->
    List.NoDup (l1 ++ l2).
  Proof.
    induction l1 as [|a l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|].
    inversion N1 as [|? ? NI N1']; subst. constructor.
    - intros Hin. apply in_app_or in Hin as [H|H]; [exact (NI H)| exact (D a (or_introl eq_refl) H)].
    - apply IH; [exact N1'| exact N2| intros x Hx; apply D; right; exact Hx].
  Qed.

  Lemma ids_ok_growGA : forall (nb bl : list (N * (aptrA * Z))) n k, ids_ok bl n ->
    (forall b, In b (map fst nb) -> n <= Z.of_N b < k) -> List.NoDup (map fst nb) -> n <= k -> ids_ok (nb ++ bl) k.
  Proof.
    intros nb bl n k [FB DB] NBI NBD Hk. split.
    - apply Forall_app. split.
      + apply Forall_forall. intros x Hx. pose proof (NBI (fst x) (in_map fst nb x Hx)). lia.
      + eapply Forall_impl; [| exact FB]. cbn. intros x Hx. lia.
    - rewrite map_app. apply NoDup_app_disjGA; [exact NBD| exact DB|].
      intros x Hx Hy. pose proof (NBI x Hx) as H1. apply in_map_iff in Hy as (y & <- & Hy).
      rewrite Forall_forall in FB. pose proof (FB y Hy). lia.
  Qed.

  Lemma vm_rel_sd_allocGA : forall hp0 P C (d : DS) k c, vm_rel hp0 P C d c -> vm_rel hp0 P C (sd_alloc_n d k) c.
  Proof. intros hp0 P C [] k c H. exact H. Qed.


Section Close.
Context {rc:runConstT}.
Variables (F:actxA) (R R':footprint) (d:DS) (s s':PStateA) (m m':mem) (c:vmc) (LA LBL:list (aptrA*Z*Z))
 (er:word) (HA:Z->option Z) (idx:N) (z z':zstrm) (st st':inflate_state) (n pv sp:Z) (nb:list(N*(aptrA*Z))) (NL:list (aptrA*Z*Z)) (count:Z).
Let own:=LibRepA.inf_blksA st.
Let e:= {|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z st);h_n:=n|}.
Let e':= {|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z' st');h_n:=n|}.
Let LBL':=NL++LBL.
Let bs:=nb++d_blocks d.
Let raw:=sd_alloc_n (sd_blocks d bs) count.
Let next:=sd_h raw (set_nthN idx (d_h d) e').
Let X a:=LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) own a.
Let client a:=AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) (LBa F LA LBL) sp a.
Let hook:=A_hookStmt.hook_XA.
Let fresh a:=exists b,In b NL /\ ab3_addr b<=a<ab3_addr b+ab3_size b.
Let X' a:=(X a \/ hook a) \/ fresh a.
Hypotheses (ok:actx_siteA F) (slo:ac_lo F<=sp) (shi:sp<=ac_sp F)
 (inv:MemInvAo LR HP AI F R d s m c LA LBL er) (di:dinv d) (rep:LibRepFullA.librepFullAH HA m d (pws c) LA LBL)
 (bound:(idx<16)%N) (slot:nthN idx (d_h d) h_empty=e) (ptr:nthN idx (pws c) 0=pv)
 (counts:d_alloc_n d<=count<2^31) (newids:forall b,In b (map fst nb) -> d_alloc_n d <= Z.of_N b < count)
 (nodup:List.NoDup(map fst nb)) (grants:LibRepA.lbl_relA nb NL) (layout:Permutation (map fst nb++own) (LibRepA.inf_blksA st'))
 (new_stream:ZiRepA.srep_infA m' (LibRepA.bmapA bs LBL') HA pv z' st')
 (cars:LibRepA.CARS st') (head:is_head st'=0 \/ is_head st'=is_head st)
 (grown:AFpZone.fpk (ac_L F) R R')
 (heap:AMalloc_iface.AHEAP AI (ac_L F) R' (psa_m s') (LBa F LA LBL') m') (out:psa_so s'=psa_so s)
 (ef:aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' raw) (mi:mem_inv psegsAUS m') (rt:RtCellsA.rt_cellsA m') (stack:stk psegsAUS m' (ac_lo F) sp)
 (ZP:forall a,0<=a<2^64 -> client a -> ~(X a \/ hook a) -> m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
Local Ltac covered := lazymatch goal with |- exists iv,In iv _ /\ fst iv <= ?lo /\ ?hi <= snd iv =>
 destruct (GlobalShadowAU.covb_ok AciLocaleSAU.drv_img_rangesL lo hi ltac:(vm_compute;reflexivity)) as (cov_row & cov_in & cov_l & cov_h);
 exists cov_row;split;[rewrite AInstanceFSAU.AI_SA_aci;apply in_or_app;left;exact cov_in |exact (conj cov_l cov_h)] end.
Hypothesis buffer : KeepDefsSAU.astr_okSAU m.
Lemma close : MemInvAc DriverAstrRepAU.rep HP AI F R' next s' m' c /\ dinv next /\ presFA AI F (winVA F) m m' /\
 (forall a,sp<=a<2^47 -> m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
Proof.
 pose proof inv as (_ & rel & wf & _ & _ & heap0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & sys & scratch & gz).
 pose proof rep as (_ & (_ & slots) & labels & _ & _ & _ & hlen & _).
 pose proof (proj2 (di_ids _ di)) as numbers. assert (small:(N.to_nat idx<16)%nat) by lia.
 pose proof (slots (N.to_nat idx) small) as stream. rewrite <-!nthN_nth,slot,ptr in stream.
 destruct stream as (_ & _ & (bi & member & base & size) & _).
 pose proof (InflateDictionaryRegionA.kept F R R' s s' m m' LA LBL d pv sp NL own bi heap0 heap labels numbers member base size ZP) as keep.
 pose proof (InflateDictionaryRegionA.restricted F m m' LA LBL d pv sp NL own ZP) as restricted.
 pose proof (InflateDictionaryRegionA.valid LA LBL d pv NL own bi member base size) as valid.
 assert (ids:ids_ok bs count) by (eapply ids_ok_growGA;[exact (di_ids _ di)|exact newids|exact nodup|lia]).
 pose proof (InflateDictionaryTableA.refile F R d s m m' (pws c) LA LBL HA idx z z' st st' n pv nb NL count rep heap0 bound slot ptr layout grants (proj2 ids) numbers cars head new_stream keep) as final.
 assert (hd:d_h raw=d_h d) by (destruct d;reflexivity).
 assert (good:dinv next).
 { unfold next;rewrite <-hd. apply (InflatePrimeSiteA.dinv_set_inf raw idx z z' st st' n);[apply dinv_allocGA;[exact di|pose proof (vw_alloc_n _ wf);lia|exact ids]|exact bound|rewrite hd;exact slot]. }
 assert (hs:d_h next=set_nthN idx (d_h d) e') by (unfold next;rewrite A_hinsPfA.d_h_sd_hA;reflexivity).
 assert (tab:d_t next=d_t d) by (destruct d;reflexivity).
 pose proof (KillKitSA.vm_rel_sd_blocksA HP _ _ d bs c rel) as rblocks.
 pose proof (vm_rel_sd_allocGA HP _ _ _ count c rblocks) as rraw.
 assert (rnext:vm_rel HP (ac_pay F) (ac_cfg F) next c).
 { pose proof rraw as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & handles & r28 & r29).
   unfold next;rewrite <-hd;unfold vm_rel;cbn -[zlength set_nthN]. repeat (split;[assumption|]). split;[|split;assumption].
   rewrite set_nthN_set_nth. eapply deflateReset_siteSA_proof.hs_rel_same_sDR;[exact handles|rewrite hlen;lia|rewrite <-nthN_nth;exact slot|reflexivity|reflexivity|].
   intros w relw hpw. cbn [h_p] in hpw |- *. exact hpw. }
 assert (KCI:forall iv x,~hook x -> In iv (AMalloc_iface.aci AI) -> fst iv<=x<snd iv -> m' (Mem.wa x)=m (Mem.wa x)).
 { exact (InflateDictionaryRegionA.image_keep F R s m m' LA LBL d pv sp NL own bi heap0 member base size ZP). }
 split.
 - apply DriverAstrRepAU.cells. split.
   2: { eapply SAU_fr_RK.astr_ok_keepSAU;[|exact buffer].
        assert (cov:exists iv,In iv (AMalloc_iface.aci AI) /\ fst iv<=AddrAUS.d_sc_astr /\ AddrAUS.d_sc_astr+40001<=snd iv) by covered.
        destruct cov as (iv & ci & low & high). intros a inside.
        change (AddrAUS.d_sc_astr<=a<AddrAUS.d_sc_astr+40001) in inside.
        apply (DriverAstrInflateDictionaryRegionAU.image_keep F R s m m' LA LBL d pv sp NL own bi heap0 member base size ZP iv a);[|exact ci|lia].
        unfold hook,A_hookStmt.hook_XA,PAEF_BLOCK. lia. }
   apply (proj2 (MemInvAc_iff LR HP AI F R' next s' m' c));exists LA,LBL',er.
   eapply (ZdKillCloseAS.minvc_close_killA LR HP AI ltac:(CoreCallsAU.operation_frame)
    ltac:(covered) ltac:(covered) RelroCellsAS.got_std_lawA_ok RelroCellsAS.stdc_lawA_ok
    ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered)
    LR F R R' d next s s' m m' c LA LBL LBL' er sp X');first [exact ok|exact inv|exact slo|exact shi|exact grown|exact restricted|exact valid|exact heap|exact out|exact ef|exact mi|exact rt|exact stack|exact rnext|exact (di_wf _ good)|exact tab|solve [destruct d;reflexivity]|idtac].
   + exists HA;exact final.
   + rewrite tab. eapply KillKeepSA.sys_cells_agreeSA;[exact sys|]. intros x range.
     assert (covered_sys:exists iv,In iv (AMalloc_iface.aci AI) /\ fst iv<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent /\
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent<=snd iv) by covered.
     destruct covered_sys as (row & inrow & low & high);apply (KCI row x);[unfold hook,A_hookStmt.hook_XA,PAEF_BLOCK;lazymatch type of range with ?lo <= x < ?hi => let L:=eval vm_compute in lo in let H:=eval vm_compute in hi in change (L<=x<H) in range end; lia|exact inrow|lia].
   + eapply KillKeepSA.sbufs_cellsA_agree;[exact scratch|]. intros x [r|[r|[r|r]]];
      lazymatch type of r with ?lo <= x < ?hi => let has:=fresh in assert (has:exists iv,In iv (AMalloc_iface.aci AI) /\ fst iv<=lo /\ hi<=snd iv) by covered;
        destruct has as (row & inrow & low & high);apply (KCI row x);[unfold hook,A_hookStmt.hook_XA,PAEF_BLOCK;lazymatch type of r with ?lo <= x < ?hi => let L:=eval vm_compute in lo in let H:=eval vm_compute in hi in change (L<=x<H) in r end;lia|exact inrow|lia] end.
   + intros j g smallj points. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d) g).
     apply (gz j g smallj);rewrite hs in points.
     destruct (N.eq_dec j idx) as [->|ne].
     * rewrite ArmHsetSA.nthN_setHS_same in points by lia;discriminate points.
     * rewrite ArmHsetSA.nthN_setHS_other in points by exact ne;exact points.
   + apply StdoutGrantAU.from_image_shadow.
     exact (InflateResetShadowAU.image_shadow F R' s' LA LBL' sp m m' X' heap valid restricted).
 - split;[exact good|]. split.
   + eapply (InflateDictionaryPreserveA.presFA_refileIGA F R s LA LBL LBL' sp m m' (ac_L F) R' (psa_m s') X hook InflateDictionaryPreserveA.yok_hookA ok heap0 slo shi ZP heap).
     apply (InflateDictionaryRegionA.footprint_source LA LBL d pv own bi member base size).
   + intros a above. pose proof ok as (_ & low & _). pose proof (@ATOP_lo rc).
     apply restricted;[lia|left;lia|]. intro h. pose proof (ZdKillCloseAS.x_lt_atop AI F R' s' LA LBL' m' X' heap valid a h). lia.
Qed.
End Close.
