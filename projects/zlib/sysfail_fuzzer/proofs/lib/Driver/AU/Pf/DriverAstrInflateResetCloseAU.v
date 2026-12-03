(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrInflateResetRegionAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StdoutGrantAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU InflateResetShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibLawsSlotSetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetTableA InflateResetRegionA InflateResetPreserveA CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require InflatePrimeSiteA deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmHsetSA LibRepA LibRepAP A_hsiteS KillKitSA KillKeepSA A_hinsPfA RelroCellsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AFpZone AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From Stdlib Require Import Permutation.
Import ListNotations. Local Open Scope Z_scope.
Section Close.
Context {rc:runConstT}.
Variables (F:actxA) (R R':footprint) (d:DS) (s s':PStateA) (m m':mem) (c:vmc) (LA LBL:list (aptrA*Z*Z))
 (er:word) (HA:Z->option Z) (idx:N) (z z':zstrm) (st st':inflate_state) (n pv sp:Z) (fr:list N).
Let own:=LibRepA.inf_blksA st.
Let e:= {|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z st);h_n:=n|}.
Let e':= {|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z' st');h_n:=n|}.
Let LBL':=LibRepA.lremsA fr (d_blocks d) LBL.
Let bs:=LibRepA.bremsA fr (d_blocks d).
Let raw:=sd_blocks d bs.
Let next:=sd_h raw (set_nthN idx (d_h d) e').
Let X a:=LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) own a.
Let client a:=AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) (LBa F LA LBL') sp a.
Let X' a:=X a /\ client a.
Hypotheses (ok:actx_siteA F) (slo:ac_lo F<=sp) (shi:sp<=ac_sp F)
 (inv:MemInvAo LR HP AI F R d s m c LA LBL er) (di:dinv d) (rep:LibRepFullA.librepFullAH HA m d (pws c) LA LBL)
 (bound:(idx<16)%N) (slot:nthN idx (d_h d) h_empty=e) (ptr:nthN idx (pws c) 0=pv)
 (owned:incl fr own) (layout:Permutation own (fr++LibRepA.inf_blksA st'))
 (new_stream:ZiRepA.srep_infA m' (LibRepA.bmapA bs LBL') HA pv z' st')
 (cars:LibRepA.CARS st') (head:is_head st'=0 \/ is_head st'=is_head st)
 (grown:AFpZone.fpk (ac_L F) R R')
 (heap:AMalloc_iface.AHEAP AI (ac_L F) R' (psa_m s') (LBa F LA LBL') m') (out:psa_so s'=psa_so s)
 (ef:aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' raw) (mi:mem_inv psegsAUS m') (rt:RtCellsA.rt_cellsA m') (stack:stk psegsAUS m' (ac_lo F) sp)
 (ZP:forall a,0<=a<2^64 -> client a -> ~X a -> m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
Local Ltac covered := lazymatch goal with |- exists iv,In iv _ /\ fst iv <= ?lo /\ ?hi <= snd iv =>
 destruct (GlobalShadowAU.covb_ok AciLocaleSAU.drv_img_rangesL lo hi ltac:(vm_compute;reflexivity)) as (cov_row & cov_in & cov_l & cov_h);
 exists cov_row;split;[rewrite AInstanceFSAU.AI_SA_aci;apply in_or_app;left;exact cov_in |exact (conj cov_l cov_h)] end.
Lemma close_valid (entry:LibRepA.zt_slot_okA (d_t d) e') : MemInvAc (LibRepFullA.librepFullAH HA) HP AI F R' next s' m' c /\ dinv next /\ presFA AI F (winVA F) m m' /\
 (forall a,sp<=a<2^47 -> m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
Proof.
 pose proof inv as (_ & rel & wf & _ & _ & heap0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & sys & scratch & gz).
 pose proof rep as (_ & (_ & slots) & labels & _ & _ & _ & hlen & _).
 pose proof (proj2 (di_ids _ di)) as numbers. assert (small:(N.to_nat idx<16)%nat) by lia.
 pose proof (slots (N.to_nat idx) small) as stream. rewrite <-!nthN_nth,slot,ptr in stream.
 destruct stream as (_ & _ & (bi & member & base & size) & _).
 pose proof (InflateResetRegionA.kept F R R' s s' m m' LA LBL d pv sp fr own bi heap0 heap labels numbers member base size owned ZP) as keep.
 pose proof (InflateResetRegionA.restricted F m m' LA LBL d pv sp fr own ZP) as restricted.
 pose proof (InflateResetRegionA.valid F R R' s s' m m' LA LBL d pv sp fr own bi ok slo heap0 heap labels numbers member base size) as valid.
 pose proof (InflateResetTableA.refile_valid F R d s m m' (pws c) LA LBL HA idx z z' st st' n pv fr rep heap0 bound slot ptr owned layout numbers new_stream keep entry) as final.
 assert (hd:d_h raw=d_h d) by (destruct d;reflexivity).
 assert (ids:ids_ok bs (d_alloc_n d)) by (apply KillKitSA.ids_ok_bremsA;exact (di_ids _ di)).
 assert (good:dinv next).
 { unfold next;rewrite <-hd. apply (InflatePrimeSiteA.dinv_set_inf raw idx z z' st st' n);[apply KillKitSA.dinv_blocksA;assumption|exact bound|rewrite hd;exact slot]. }
 assert (hs:d_h next=set_nthN idx (d_h d) e') by (unfold next;rewrite A_hinsPfA.d_h_sd_hA;reflexivity).
 assert (tab:d_t next=d_t d) by (destruct d;reflexivity).
 pose proof (KillKitSA.vm_rel_sd_blocksA HP _ _ d bs c rel) as rraw.
 assert (rnext:vm_rel HP (ac_pay F) (ac_cfg F) next c).
 { pose proof rraw as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & handles & r28 & r29).
   unfold next;rewrite <-hd;unfold vm_rel;cbn -[zlength set_nthN]. repeat (split;[assumption|]). split;[|split;assumption].
   rewrite set_nthN_set_nth. eapply deflateReset_siteSA_proof.hs_rel_same_sDR;[exact handles|rewrite hlen;lia|rewrite <-nthN_nth;exact slot|reflexivity|reflexivity|].
   intros w relw hpw. cbn [h_p] in hpw |- *. exact hpw. }
 assert (KCI:forall iv x,In iv (AMalloc_iface.aci AI) -> fst iv<=x<snd iv -> m' (Mem.wa x)=m (Mem.wa x)).
 { exact (InflateResetRegionA.image_keep F R s m m' LA LBL d pv sp fr own bi heap0 member base size ZP). }
 split.
 - apply (proj2 (MemInvAc_iff (LibRepFullA.librepFullAH HA) HP AI F R' next s' m' c));exists LA,LBL',er.
   eapply (ZdKillCloseAS.minvc_close_killA LR HP AI ltac:(CoreCallsAU.operation_frame)
    ltac:(covered) ltac:(covered) RelroCellsAS.got_std_lawA_ok RelroCellsAS.stdc_lawA_ok
    ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered)
    (LibRepFullA.librepFullAH HA) F R R' d next s s' m m' c LA LBL LBL' er sp X');first [exact ok|exact inv|exact slo|exact shi|exact grown|exact restricted|exact valid|exact heap|exact out|exact ef|exact mi|exact rt|exact stack|exact final|exact rnext|exact (di_wf _ good)|exact tab|solve [destruct d;reflexivity]|idtac].
   + rewrite tab. eapply KillKeepSA.sys_cells_agreeSA;[exact sys|]. intros x range.
     assert (covered_sys:exists iv,In iv (AMalloc_iface.aci AI) /\ fst iv<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent /\
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent<=snd iv) by covered.
     destruct covered_sys as (row & inrow & low & high);apply (KCI row x inrow);lia.
   + eapply KillKeepSA.sbufs_cellsA_agree;[exact scratch|]. intros x [r|[r|[r|r]]];
      lazymatch type of r with ?lo <= x < ?hi => let has:=fresh in assert (has:exists iv,In iv (AMalloc_iface.aci AI) /\ fst iv<=lo /\ hi<=snd iv) by covered;
        destruct has as (row & inrow & low & high);apply (KCI row x inrow);lia end.
   + intros j g smallj points. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d) g).
     apply (gz j g smallj);rewrite hs in points.
     destruct (N.eq_dec j idx) as [->|ne].
     * rewrite ArmHsetSA.nthN_setHS_same in points by lia;discriminate points.
     * rewrite ArmHsetSA.nthN_setHS_other in points by exact ne;exact points.
   + apply StdoutGrantAU.from_image_shadow.
     exact (InflateResetShadowAU.image_shadow F R' s' LA LBL' sp m m' X' heap valid restricted).
 - split;[exact good|]. split.
   + eapply (InflateResetPreserveA.presFA_refileIFA F R s LA LBL LBL' sp m m' (ac_L F) R' (psa_m s') X ok heap0 slo shi ZP heap).
     apply (InflateResetRegionA.footprint_source LA LBL d pv own bi member base size).
   + intros a above. pose proof ok as (_ & low & _). pose proof (@ATOP_lo rc).
     apply restricted;[lia|left;lia|]. intro h. pose proof (ZdKillCloseAS.x_lt_atop AI F R' s' LA LBL' m' X' heap valid a h). lia.
Qed.
Hypothesis buffer : KeepDefsSAU.astr_okSAU m.
Lemma close : MemInvAc DriverAstrRepAU.rep HP AI F R' next s' m' c /\ dinv next /\ presFA AI F (winVA F) m m' /\
 (forall a,sp<=a<2^47 -> m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
Proof.
 pose proof rep as (_ & _ & _ & _ & _ & _ & h16 & _ & _ & zi & _).
 pose proof (LibLawsSlotSetA.ztinv_slotA d (N.to_nat idx) zi ltac:(lia)) as prior.
 rewrite <-nthN_nth,slot in prior. destruct prior as [previous _].
 assert (valid_entry:LibRepA.zt_slot_okA (d_t d) e').
 { split;[|exact cars]. cbn [e' h_p]. destruct head as [zero|same];[left;exact zero|rewrite same;exact previous]. }
 destruct (close_valid valid_entry) as (fixed & post).
 split;[|exact post]. apply DriverAstrRepAU.cells. split.
 2: { pose proof inv as (_ & _ & _ & _ & _ & arena & _). pose proof rep as (_ & (_ & entries) & _).
      pose proof (entries (N.to_nat idx) ltac:(lia)) as stream. rewrite <-!nthN_nth,slot,ptr in stream.
      destruct stream as (_ & _ & (b & listed & base & size) & _).
      eapply SAU_fr_RK.astr_ok_keepSAU;[|exact buffer].
      assert (cov:exists iv,In iv (AMalloc_iface.aci AI) /\ fst iv<=AddrAUS.d_sc_astr /\ AddrAUS.d_sc_astr+40001<=snd iv) by covered.
      destruct cov as (iv & ci & low & high). intros a inside.
      change (AddrAUS.d_sc_astr<=a<AddrAUS.d_sc_astr+40001) in inside.
      apply (DriverAstrInflateResetRegionAU.image_keep F R s m m' LA LBL d pv sp fr own b arena listed base size ZP iv a ci);lia. }
 apply MemInvAc_iff in fixed as (la & lb & w & specific).
 apply MemInvAc_iff;exists la,lb,w. destruct specific as (v & r & wf & chain & sc & hp & ff & rest).
 exact (conj v (conj r (conj wf (conj chain (conj sc (conj hp (conj (ex_intro _ HA ff) rest))))))).
Qed.
End Close.
