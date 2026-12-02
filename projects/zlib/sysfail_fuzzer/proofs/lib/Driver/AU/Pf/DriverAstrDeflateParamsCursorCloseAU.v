(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StdoutGrantAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU InflateResetShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibLawsSlotSetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateParamsRefileA InflateResetRegionA InflateResetPreserveA CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require InflatePrimeSiteA deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmHsetSA LibRepA LibRepAP A_hsiteS KillKitSA KillKeepSA A_hinsPfA RelroCellsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AFpZone AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From Stdlib Require Import Permutation.
Import ListNotations. Local Open Scope Z_scope.
Section Close.
Context {rc:runConstT}.
Variables (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m m':mem) (c:vmc) (LA LBL:list (aptrA*Z*Z))
 (er:word) (HA:Z->option Z) (idx:N) (z:zstrm) (ds:deflate_state) (n pv sp:Z).
Let fr:list N := [].
Let own:=LibRepA.def_blksA ds.
Let e:= {|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=n|}.
Let X a:=LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) own a.
Let client a:=AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) (LBa F LA LBL) sp a.
Let X' a:=X a /\ client a.
Hypotheses (ok:actx_siteA F) (slo:ac_lo F<=sp) (shi:sp<=ac_sp F)
 (inv:MemInvAo LR HP AI F R d s m c LA LBL er) (di:dinv d) (rep:LibRepFullA.librepFullAH HA m d (pws c) LA LBL)
 (bound:(idx<16)%N) (slot:nthN idx (d_h d) h_empty=e) (ptr:nthN idx (pws c) 0=pv)
 (new_stream:ZdRepA.srep_defA m' (LibRepA.bmapA (d_blocks d) LBL) HA pv z ds)
 (heap:AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F LA LBL) m')
 (ef:aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d) (mi:mem_inv psegsAUS m') (rt:RtCellsA.rt_cellsA m') (stack:stk psegsAUS m' (ac_lo F) sp)
 (ZP:forall a,0<=a<2^64 -> client a -> ~X a -> m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
Local Ltac covered := lazymatch goal with |- exists iv,In iv _ /\ fst iv <= ?lo /\ ?hi <= snd iv =>
 destruct (GlobalShadowAU.covb_ok AciLocaleSAU.drv_img_rangesL lo hi ltac:(vm_compute;reflexivity)) as (cov_row & cov_in & cov_l & cov_h);
 exists cov_row;split;[rewrite AInstanceFSAU.AI_SA_aci;apply in_or_app;left;exact cov_in |exact (conj cov_l cov_h)] end.

Lemma close : MemInvAc LR HP AI F R d s m' c /\ presFA AI F (winVA F) m m'.
Proof.
 pose proof inv as (_ & rel & wf & _ & _ & heap0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & sys & scratch & gz).
 pose proof rep as (_ & (_ & slots) & labels & _ & _ & _ & hlen & _).
 pose proof (proj2 (di_ids _ di)) as numbers. assert (small:(N.to_nat idx<16)%nat) by lia.
 pose proof (slots (N.to_nat idx) small) as stream. rewrite <-!nthN_nth,slot,ptr in stream.
 destruct stream as (_ & _ & (bi & member & base & size) & _).
 pose proof (InflateResetRegionA.kept F R R s s m m' LA LBL d pv sp fr own bi heap0 heap labels numbers member base size (fun _ i => False_rect _ i) ZP) as keep.
 pose proof (InflateResetRegionA.restricted F m m' LA LBL d pv sp fr own ZP) as restricted.
 pose proof (InflateResetRegionA.valid F R R s s m m' LA LBL d pv sp fr own bi ok slo heap0 heap labels numbers member base size) as valid.

 pose proof (DeflateParamsRefileA.refile F R d s m m' (pws c) LA LBL HA idx z ds n pv rep heap0 bound slot ptr numbers new_stream keep) as final.
 assert (KCI:forall iv x,In iv (AMalloc_iface.aci AI) -> fst iv<=x<snd iv -> m' (Mem.wa x)=m (Mem.wa x)).
 { exact (InflateResetRegionA.image_keep F R s m m' LA LBL d pv sp fr own bi heap0 member base size ZP). }
 split.
 - apply (proj2 (MemInvAc_iff LR HP AI F R d s m' c));exists LA,LBL,er.
   eapply (ZdKillCloseAS.minvc_close_killA LR HP AI ltac:(CoreCallsAU.operation_frame)
    ltac:(covered) ltac:(covered) RelroCellsAS.got_std_lawA_ok RelroCellsAS.stdc_lawA_ok
    ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered)
    LR F R R d d s s m m' c LA LBL LBL er sp X');first [exact ok|exact inv|exact slo|exact shi|apply AFpZone.fpk_refl|exact restricted|exact valid|exact heap|reflexivity|exact ef|exact mi|exact rt|exact stack|exact (ex_intro _ HA final)|exact rel|exact wf|reflexivity|solve [destruct d;reflexivity]|idtac].
   + eapply KillKeepSA.sys_cells_agreeSA;[exact sys|]. intros x range.
     assert (covered_sys:exists iv,In iv (AMalloc_iface.aci AI) /\ fst iv<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent /\
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent<=snd iv) by covered.
     destruct covered_sys as (row & inrow & low & high);apply (KCI row x inrow);lia.
   + eapply KillKeepSA.sbufs_cellsA_agree;[exact scratch|]. intros x [r|[r|[r|r]]];
      lazymatch type of r with ?lo <= x < ?hi => let has:=fresh in assert (has:exists iv,In iv (AMalloc_iface.aci AI) /\ fst iv<=lo /\ hi<=snd iv) by covered;
        destruct has as (row & inrow & low & high);apply (KCI row x inrow);lia end.
   + exact gz.
   + apply StdoutGrantAU.from_image_shadow.
     exact (InflateResetShadowAU.image_shadow F R s LA LBL sp m m' X' heap valid restricted).
 - eapply (InflateResetPreserveA.presFA_refileIFA F R s LA LBL LBL sp m m' (ac_L F) R (psa_m s) X ok heap0 slo shi ZP heap).
   apply (InflateResetRegionA.footprint_source LA LBL d pv own bi member base size).
Qed.
End Close.
