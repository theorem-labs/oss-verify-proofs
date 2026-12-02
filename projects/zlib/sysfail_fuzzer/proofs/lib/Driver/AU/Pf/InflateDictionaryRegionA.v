(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP A_hsiteS KillKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflateBlockKeepA.
From Stdlib Require Import Permutation.
Import ListNotations.
Local Open Scope Z_scope.
Section Geometry.
Context {rc:runConstT}.
Variables (F:actxA) (RNG RNG':footprint) (s s':PStateA) (m m':mem) (LA LBL:list (aptrA*Z*Z)) (d:DS)
 (pv sp:Z) (NL:list (aptrA*Z*Z)) (owned:list N) (bi:aptrA*Z*Z).
Let CI:=AMalloc_iface.aci AI.
Let LBL':=NL++LBL.
Let X a:=fp_strmA pv a \/ fp_blksA (bmapA (d_blocks d) LBL) owned a.
Let client a:=AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a.
Let hook:=A_hookStmt.hook_XA.
Let fresh a:=exists b,In b NL /\ ab3_addr b<=a<ab3_addr b+ab3_size b.
Let X' a:=(X a \/ hook a) \/ fresh a.
Hypotheses (AOK:actx_siteA F) (SPL:ac_lo F<=sp) (SPS:sp<=ac_sp F)
 (HP:AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m)
 (HP':AMalloc_iface.AHEAP AI (ac_L F) RNG' (psa_m s') (LBa F LA LBL') m')
 (LRL:lbl_relA (d_blocks d) LBL) (NDB:List.NoDup (map fst (d_blocks d)))
 (Hbi:In bi (A_hsiteS.pay_arenaA LA)) (Epv:pv=ab3_addr bi+16) (Hni:16+112<=ab3_size bi)
 (ZP:forall a,0<=a<2^64 -> client a -> ~ (X a \/ hook a) ->
   m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
Lemma hook_facts a : hook a -> 0<=a<ABase.AIMG_HI /\ ~statics_rngA a /\ ~ihdr_rangeA a /\ alib_w a.
Proof. unfold hook,A_hookStmt.hook_XA,PAEF_BLOCK,ABase.AIMG_HI,statics_rngA,ihdr_rangeA,alib_w,A_DSLC_LO,A_DSLC_HI;lia. Qed.
Lemma new_or_old b : In b (LBa F LA LBL') -> In b (LBa F LA LBL) \/ exists k,In k NL /\ b=to_ablock k.
Proof.
 unfold LBa,LBL'; rewrite !map_app,!in_app_iff. intros [[aa|[bb|[nn|cc]]]|ff];try tauto.
 right;apply in_map_iff in nn. destruct nn as (k & <- & inside);eauto.
Qed.
Lemma restricted : forall a,0<=a<2^64 -> AMalloc_iface.aclient_addr CI (LBa F LA LBL') sp a -> ~X' a ->
 m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None).
Proof.
 intros a range addr out. apply ZP;[exact range| |unfold X' in out;tauto].
 destruct addr as [stk|[img|[(b & live & inside)|(x & position & value)]]];first [now left|now right;left|idtac].
 - destruct (new_or_old b live) as [old|(k & belongs & ->)].
   + right;right;left;exists b;auto.
   + exfalso;apply out;right;exists k;split;[exact belongs|destruct k as [[p z] n];exact inside].
 - right;right;right;exists x;split;[|exact value].
   destruct position as [high|[img|(cl & z & n & live & inside)]];first [now left|now right;left|idtac].
   destruct (new_or_old _ live) as [old|(k & _ & bad)];[right;right;exists cl,z,n;auto|destruct k as [[p a0] n0];discriminate].
Qed.
Lemma valid : ZdKillCloseAS.call_X_okLA LA LBL' X'.
Proof.
 intros a [[[str|(id & b & _ & bv & atb)]|h]|(b & member & atb)].
 - left;exists bi;split;[apply LibRepAP.pay_arenaA_sub;exact Hbi|unfold fp_strmA in str;lia].
 - right;right;exists b;split;[apply in_or_app;right;eapply LibRepAP.bmapA_In;exact bv|exact atb].
 - right;left;exact h.
 - right;right;exists b;split;[apply in_or_app;now left|exact atb].
Qed.
Let REM := lremsA owned (d_blocks d) LBL.
Lemma old_live b : In b (LA++LBL) -> In (to_ablock b) (LBa F LA LBL).
Proof. intros hb;apply In_LBa_l,in_or_app;right;exact hb. Qed.
Lemma new_live b : In b (LA++LBL') -> In (to_ablock b) (LBa F LA LBL').
Proof. intros hb;apply In_LBa_l,in_or_app;right;exact hb. Qed.
Lemma nodup : List.NoDup (map to_ablock LA ++ map to_ablock LBL).
Proof.
 pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as nd.
 unfold LBa in nd. apply NoDup_app_remove_r in nd. rewrite !map_app in nd.
 exact (LibRepAP.nodup_app_lA _ _ nd).
Qed.
Lemma block_unique : List.NoDup LBL.
Proof. apply (NoDup_map_inv to_ablock);exact (LibRepAP.nodup_app_lA _ _ nodup). Qed.
Lemma distinct a b : In a LA -> In b LBL -> a<>b.
Proof. intros ha hb ->;eapply LibRepAP.nodup_app_disjA;[exact nodup|apply in_map;exact ha|apply in_map;exact hb]. Qed.
Lemma apart (b k:aptrA*Z*Z) x : In b (LA++LBL) -> In k (LA++LBL) -> b<>k ->
 ab3_addr b<=x<ab3_addr b+ab3_size b -> ~ (ab3_addr k<=x<ab3_addr k+ab3_size k).
Proof.
 intros one two ne r1 r2. assert (ne':to_ablock b<>to_ablock k).
 { destruct b as [[pb ab] sb],k as [[pk ak] sk]. unfold to_ablock;cbn;intros eq;inversion eq;subst;intuition. }
 pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP (old_live _ one) (old_live _ two) ne') as sep.
 destruct b as [[pb ab] sb], k as [[pk ak] sk];unfold ab3_addr,ab3_size in r1,r2;cbn in r1,r2,sep;lia.
Qed.
Lemma kept : keepsA m m' (fun a=>with_shadowA (fun x=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 REM x \/
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (lib_arenaA LA) x /\ ~ fp_strmA pv x)) a \/ (statics_rngA a \/ ihdr_rangeA a)).
Proof.
 intros a range kept.
 assert (inbi:In bi LA) by (apply In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact Hbi).
 assert (unowned:forall b,In b REM -> In b LBL /\ In b LBL').
 { intros b hb;split.
   - exact (InflateBlockKeepA.lrems_sub owned (d_blocks d) LBL b LRL NDB hb).
   - apply in_or_app;right;exact (InflateBlockKeepA.lrems_sub owned (d_blocks d) LBL b LRL NDB hb). }
 assert (source:forall x,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 REM x \/
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (lib_arenaA LA) x /\ ~fp_strmA pv x) ->
   exists b, In b (LA++LBL) /\ In b (LA++LBL') /\ ab3_addr b<=x<ab3_addr b+ab3_size b /\ ~X x).
 { intros x [(b & inb & low & hi)|[(b & inb & low & hi) outside]].
   - destruct (unowned b inb) as [was now]. exists b;split;[apply in_or_app;now right|]. split;[apply in_or_app;now right|].
     split;[exact (conj low hi)|]. intros [at_stream|(id & block & mine & loc & overlap)].
     + apply (apart b bi x (in_or_app _ _ _ (or_intror was)) (in_or_app _ _ _ (or_introl inbi)) ltac:(intros ->;exact (distinct _ _ inbi was eq_refl)) (conj low hi)).
       unfold fp_strmA in at_stream;lia.
     + assert (belongs:In block LBL) by (eapply LibRepAP.bmapA_In;exact loc).
       assert (ne:b<>block) by (intros ->;exact (InflateBlockKeepA.lrems_notin owned (d_blocks d) LBL id block LRL NDB block_unique mine loc inb)).
       exact (apart b block x (in_or_app _ _ _ (or_intror was)) (in_or_app _ _ _ (or_intror belongs)) ne (conj low hi) overlap).
   - assert (was:In b LA) by (apply In_lib_arenaA;exact inb).
     exists b;split;[apply in_or_app;now left|]. split;[apply in_or_app;now left|]. split;[exact (conj low hi)|].
     intros [at_stream|(id & block & mine & loc & overlap)];[exact (outside at_stream)|].
     assert (belongs:In block LBL) by (eapply LibRepAP.bmapA_In;exact loc).
     exact (apart b block x (in_or_app _ _ _ (or_introl was)) (in_or_app _ _ _ (or_intror belongs)) (distinct _ _ was belongs) (conj low hi) overlap). }
 destruct kept as [[point|(x & point & ->)]|image].
 - destruct (source a point) as (b & was & now & inside & outside).
   apply ZP;[exact range| |].
   + right;right;left;exists (to_ablock b);split;[exact (old_live _ was)|destruct b as [[p B] n];exact inside].
   + intros [bad|bad];[contradiction|]. pose proof (hook_facts _ bad) as (img & _).
     pose proof (blkA_range AI _ _ _ F LA LBL m b HP (in_or_app _ _ _ (or_intror was))) as (blk & _). pose proof (ABase.ablk_lin _ _ blk) as (lb & _);lia.
 - destruct (source x point) as ([[p B] n] & was & now & inside & _).
   destruct (KillKitSA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p B n x HP (old_live _ was) HP' (new_live _ now) inside) as (eq&w);split;[exact eq|intros _;exact w].
 - pose proof (ltac:(unfold CI;CoreCallsAU.operation_cell):exists iv,In iv CI /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv) as (iv & row & lo & hi).
   assert (r:A_DSLC_LO<=a<A_DSLC_HI).
   { destruct image as [img|img];[exact (LibRepAP.statics_rngA_dslc _ img)|]. unfold ihdr_rangeA in img. unfold A_DSLC_LO,A_DSLC_HI;lia. }
   apply ZP;[exact range|right;left;exists iv;intuition lia|].
   assert (outside:forall b,In b (LA++LBL) -> ~(ab3_addr b<=a<ab3_addr b+ab3_size b)).
   { intros b live inside. pose proof (blkA_range AI _ _ _ F LA LBL m b HP (in_or_app _ _ _ (or_intror live))) as (boundary & _).
     unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS in boundary. unfold A_DSLC_HI in r;lia. }
   intros [[at_stream|(id & b & _ & pos & inside)]|bad].
   + apply (outside bi (in_or_app _ _ _ (or_introl inbi)));unfold fp_strmA in at_stream;lia.
   + exact (outside b (in_or_app _ _ _ (or_intror (LibRepAP.bmapA_In _ _ _ _ pos))) inside).
   + pose proof (hook_facts _ bad) as (_ & ns & ni & _);tauto.
Qed.

Lemma footprint_source a : X a -> exists b,In b (LA++LBL) /\ ab3_addr b<=a<ab3_addr b+ab3_size b.
Proof.
 intros [str|(id & b & _ & loc & atb)].
 - exists bi;split;[apply in_or_app;left;apply In_lib_arenaA, LibRepAP.pay_arenaA_sub;exact Hbi|]. unfold fp_strmA in str;lia.
 - exists b;split;[apply in_or_app;right;eapply LibRepAP.bmapA_In;exact loc|exact atb].
Qed.
Lemma image_keep iv x : ~ hook x -> In iv CI -> fst iv<=x<snd iv -> m' (Mem.wa x)=m (Mem.wa x).
Proof.
 intros safe inrow range. pose proof (AMalloc_iface.AI_aci_img AI iv inrow) as hi. pose proof (AMalloc_iface.AI_aci_lo AI iv inrow) as lo.
 assert (out:~X x).
 { intros touched. destruct (footprint_source x touched) as (b & member & addr).
 pose proof (blkA_range AI _ _ _ F LA LBL m b HP (in_or_app _ _ _ (or_intror member))) as (region & _).
 unfold ABase.ablk,ABase.KLS,ABase.AIMG_HI in region,hi;lia. }
 exact (proj1 (ZP x ltac:(unfold ABase.AIMG_HI in hi;lia) ltac:(right;left;exists iv;tauto) ltac:(tauto))).
Qed.
End Geometry.
