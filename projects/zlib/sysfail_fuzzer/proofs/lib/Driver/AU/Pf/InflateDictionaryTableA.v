(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateTableFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA LibRepAP LibLawsSlotSetA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflateBlockKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From Stdlib Require Import Permutation.
Import ListNotations. Local Open Scope Z_scope.
Section Update.
Context {rc:runConstT}.
Variables (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m m':mem) (ps:list Z) (LA LBL:list (aptrA*Z*Z))
 (HA:Z->option Z) (idx:N) (z z':zstrm) (st st':inflate_state) (n pv:Z) (nb:list (N*(aptrA*Z)))(NL:list (aptrA*Z*Z))(count:Z).
Let i:=N.to_nat idx.
Let e:= {|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z st);h_n:=n|}.
Let e':= {|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z' st');h_n:=n|}.
Let old:=inf_blksA st.
Let new:=inf_blksA st'.
Let LBL':=NL++LBL.
Let bs:=nb++d_blocks d.
Let next:=sd_h (sd_alloc_n (sd_blocks d bs) count) (set_nthN idx (d_h d) e').
Hypotheses (rep:LibRepFullA.librepFullAH HA m d ps LA LBL)
 (hp0:AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F LA LBL) m)
 (bound:(idx<16)%N) (slot:nthN idx (d_h d) h_empty=e) (ptr:nthN idx ps 0=pv)
 (layout:Permutation (map fst nb++old) new) (grants:lbl_relA nb NL) (keys:List.NoDup(map fst bs))
 (numbers:List.NoDup (map fst (d_blocks d)))
 (cars:CARS st') (head:is_head st'=0 \/ is_head st'=is_head st)
 (new_stream:ZiRepA.srep_infA m' (bmapA bs LBL') HA pv z' st')
 (kept:keepsA m m' (fun a=>with_shadowA (fun x=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (lremsA old (d_blocks d) LBL) x \/
   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (lib_arenaA LA) x /\ ~ fp_strmA pv x)) a \/ (statics_rngA a \/ ihdr_rangeA a))).
Lemma refile : LibRepFullA.librepFullAH HA m' next ps LA LBL'.
Proof.
 pose proof LibRepFullA.rep_lawsA_full as (sd & si & md & mi & tf & locate & tr_arena & cells & beg & tt & gdf & gif & grf & gdm & gim & grm & tft).
 pose proof rep as (statics & (tr & slots) & rel & perm & apart & len4 & h16 & p16 & dist & zinv & buffer).
 assert (small:(i<16)%nat) by (unfold i;lia).
 assert (at_slot:nth i (d_h d) h_empty=e) by (unfold i;rewrite <-nthN_nth;exact slot).
 assert (at_word:nth i ps 0=pv) by (unfold i;rewrite <-nthN_nth;exact ptr).
 assert (inf: (exists z0 st0,h_p (nth i (d_h d) h_empty)=Some (ZO_def z0 st0)) \/
             (exists z0 st0,h_p (nth i (d_h d) h_empty)=Some (ZO_inf z0 st0))) by (right;exists z,st;now rewrite at_slot).
 assert (tab: d_t next=d_t d) by (destruct d;reflexivity).
 assert (hs:d_h next=set_nth i (d_h d) e') by (unfold next;rewrite A_hinsPfA.d_h_sd_hA;apply set_nthN_set_nth).
 assert (blocks:d_blocks next=bs) by (destruct d;reflexivity).
 assert (ht:LibRepA.zt_slot_okA (d_t d) e').
 { pose proof (LibLawsSlotSetA.ztinv_slotA d i zinv ltac:(lia)) as oldOk. rewrite at_slot in oldOk. destruct oldOk as [oldHead _].
   split;[|exact cars]. cbn [e' h_p]. destruct head as [cleared|same];[left;exact cleared|rewrite same;exact oldHead]. }
 assert (zi:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv next).
 { apply (LibRepAP.ztinvA_ext (sd_h d (set_nth i (d_h d) e')) next).
   - rewrite hs;destruct d;reflexivity.
   - rewrite tab;destruct d;reflexivity.
   - eapply LibRepAP.ztinvA_set;[exact zinv|exact ht]. }
 assert (pm:Permutation (map fst bs) (slots_blksA (d_h next))).
 { unfold bs;rewrite map_app,hs. apply Permutation_app_inv_r with (l:=old).
   pose proof (LibRepAP.slots_blksA_set_nth (d_h d) i e' ltac:(lia)) as swap.
   rewrite at_slot in swap. change (Permutation (slots_blksA (set_nth i (d_h d) e')++old) (slots_blksA (d_h d)++new)) in swap.
   etransitivity;[|symmetry;exact swap]. rewrite <-app_assoc.
   etransitivity;[apply Permutation_app_head,Permutation_app_tail;exact perm|].
   rewrite app_assoc. etransitivity;[apply Permutation_app_tail,Permutation_app_comm|].
   rewrite <-app_assoc. apply Permutation_app_head;exact layout. }
 pose proof (InflateTableFrameA.trep_moveR _ _ _ _ tf locate _ _ _ tt tft m m' d next ps LA LBL HA i rep small inf
   ltac:(now rewrite tab) ltac:(now rewrite tab) ltac:(now rewrite tab) ltac:(now rewrite tab)) as table.
 destruct table as (tr' & footprint').
 { intros a range [blk|img];apply kept;try exact range.
   - left;rewrite at_word in blk. destruct blk as [payload|(x & payload & ->)];[left;now right|right;exists x;split;[now right|reflexivity]].
   - now right. }
 eapply (InflateTableFrameA.lu_refile_strmR _ _ _ _ sd si md mi _ _ _ gdf gif grf gdm gim grm AI _ R (psa_m s) (ac_lb F) (ac_fk F)
    m m' d next ps LA LBL LBL' HA i e' old (fun _=>False) [] nb NL rep small inf).
 - rewrite at_slot;reflexivity.
 - exact hs.
 - exact tr'.
 - exact footprint'.
 - contradiction.
 - intros x bad;contradiction.
 - exact blocks.
 - reflexivity.
 - exact grants.
 - exact numbers.
 - rewrite blocks;exact keys.
 - rewrite blocks;exact pm.
 - exact zi.
 - exact hp0.
 - rewrite at_word;intros a r [inside|img];apply kept;try exact r.
   + left;destruct inside as [p|(x & p & ->)];[left|right;exists x;split;[|reflexivity]];destruct p as [p|(b & nstr & _)];first [now left|right;now split].
   + now right.
 - rewrite at_word;unfold slot_repA;cbn [e' h_kind h_p h_n kind_ofA]. pose proof (slots i small) as oldrep;rewrite at_slot,at_word in oldrep.
   destruct oldrep as (kind & nonnull & arena & _). split;[reflexivity|]. split;[exact nonnull|]. split;[exact arena|]. rewrite blocks;exact new_stream.
 - right;eexists;eexists;reflexivity.
Qed.
End Update.
