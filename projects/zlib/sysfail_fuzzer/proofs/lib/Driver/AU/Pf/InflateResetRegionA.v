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
 (pv sp:Z) (fr owned:list N) (bi:aptrA*Z*Z).
Let CI:=AMalloc_iface.aci AI.
Let LBL':=lremsA fr (d_blocks d) LBL.
Let X a:=fp_strmA pv a \/ fp_blksA (bmapA (d_blocks d) LBL) owned a.
Let client a:=AMalloc_iface.aclient_addr CI (LBa F LA LBL') sp a.
Let X' a:=X a /\ client a.
Hypotheses (AOK:actx_siteA F) (SPL:ac_lo F<=sp) (SPS:sp<=ac_sp F)
 (HP:AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m)
 (HP':AMalloc_iface.AHEAP AI (ac_L F) RNG' (psa_m s') (LBa F LA LBL') m')
 (LRL:lbl_relA (d_blocks d) LBL) (NDB:List.NoDup (map fst (d_blocks d)))
 (Hbi:In bi (A_hsiteS.pay_arenaA LA)) (Epv:pv=ab3_addr bi+16) (Hni:16+112<=ab3_size bi)
 (FRI:incl fr owned)
 (ZP:forall a,0<=a<2^64 -> client a -> ~ X a ->
   m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
Lemma restricted : forall a,0<=a<2^64 -> client a -> ~ X' a ->
 m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None).
Proof. unfold X';intros a range active nx;apply ZP;intuition. Qed.
Lemma valid : ZdKillCloseAS.call_X_okLA LA LBL' X'.
Proof.
    pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as NDP.
    assert (NLB : forall x b, In x (ac_lb F ++ LA) -> In b LBL -> to_ablock x <> to_ablock b).
    { intros x b Hx Hb E. unfold LBa in NDP. apply NoDup_app_remove_r in NDP.
      rewrite app_assoc, map_app in NDP.
      eapply (LibRepAP.nodup_app_disjA _ _ _ NDP);
        [apply in_map; exact Hx| rewrite E; apply in_map; exact Hb]. }
    assert (NFK : forall bq b, In bq (ac_fk F) -> In b LBL -> bq <> to_ablock b).
    { intros bq b Hq Hb E. unfold LBa in NDP.
      apply (nodup_app_neq _ _ (to_ablock b) bq NDP); [| exact Hq| symmetry; exact E].
      apply in_map. apply in_or_app; right. apply in_or_app; right. exact Hb. }
    intros a [[Hs|(b' & blk' & Hb' & E' & Hr')] HC].
      - left. exists bi. split; [apply LibRepAP.pay_arenaA_sub; exact Hbi|].
        unfold fp_strmA in Hs. lia.
      - pose proof (LibRepAP.bmapA_In _ _ _ _ E') as INL.
        destruct (in_dec N.eq_dec b' fr) as [Hf|Hf].
        +
          pose proof (blkA_range AI _ _ _ F LA LBL m blk' HP (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INL)))))
            as (BK & _ & BT).
          assert (INP : In (to_ablock blk') (LBa F LA LBL))
            by (apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; right; exact INL).
          pose proof (@ATOP_lo rc) as AL. pose proof AOK as (_ & ALO & ALS & _).
          destruct blk' as [[pk Ak] nk]. unfold ab3_addr, ab3_size in Hr', BK, BT. cbn [fst snd] in Hr', BK, BT.
          unfold ABase.ablk, ABase.KLS,
            ABase.AIMG_HI in BK.
          destruct HC as [HS|[(iv & Hiv & Hri)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
          * exfalso. unfold ARM_STACK_A in *. lia.
          * exfalso. pose proof (AMalloc_iface.AI_aci_img AI iv Hiv) as HIm.
            unfold ABase.AIMG_HI in HIm. lia.
          * apply in_app_or in Hb. destruct Hb as [Hb|Hb].
            -- apply in_map_iff in Hb. destruct Hb as (x & <- & Hx).
               apply in_app_or in Hx. destruct Hx as [Hx|Hx]; [| apply in_app_or in Hx; destruct Hx as [Hx|Hx]].
               ++ exfalso. assert (NE : to_ablock x <> to_ablock (pk, Ak, nk)) by (apply NLB; [apply in_or_app; left; exact Hx| exact INL]).
                  pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                                ltac:(apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hx) INP NE) as D.
                  destruct x as [[px Ax] nx]. cbn in D, Hr. lia.
               ++ exfalso. assert (NE : to_ablock x <> to_ablock (pk, Ak, nk)) by (apply NLB; [apply in_or_app; right; exact Hx| exact INL]).
                  pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                                ltac:(apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; left; exact Hx)
                                INP NE) as D.
                  destruct x as [[px Ax] nx]. cbn in D, Hr. lia.
               ++ right; right. exists x. split; [exact Hx|]. destruct x as [[px Ax] nx]. unfold ab3_addr, ab3_size. cbn in Hr |- *. lia.
            -- exfalso. pose proof (NFK b (pk, Ak, nk) Hb INL) as NE.
               pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                             ltac:(apply in_or_app; right; exact Hb) INP NE) as D.
               cbn in D. lia.
          * exfalso. assert (A47 : 0 <= a' < 2^47).
            { destruct Ha' as [Ha'|[(iv & Hiv & Hri)|(cl & FA & fn & Hb & Hr)]].
              - pose proof (@ATOP_hi rc) as AH. lia.
              - pose proof (AMalloc_iface.AI_aci_img AI iv Hiv) as HIm.
                pose proof (AMalloc_iface.AI_aci_lo AI iv Hiv) as HLm.
                unfold ABase.AIMG_HI in HIm. lia.
              - pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP' Hb)
                  as (B0 & _ & B1).
                pose proof (@ATOP_hi rc) as AH. cbn in B0, B1.
                unfold ABase.AIMG_HI in B0. lia. }
            pose proof (ABase.shad_in_band a' A47) as SB.
            unfold ABase.KLS in SB. lia.
        + right; right. exists blk'. split; [| exact Hr'].
          eapply LibRepAP.bmapA_In.
          rewrite (LibRepAP.bmapA_rems fr (d_blocks d) LBL b' NDB Hf LRL).
          exact E'.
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
 clear ZP. intros one two ne r1 r2. assert (ne':to_ablock b<>to_ablock k).
 { destruct b as [[pb ab] sb],k as [[pk ak] sk]. unfold to_ablock;cbn;intros eq;inversion eq;subst;intuition. }
 pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP (old_live _ one) (old_live _ two) ne') as sep.
 destruct b as [[pb ab] sb], k as [[pk ak] sk];unfold ab3_addr,ab3_size in r1,r2;cbn in r1,r2,sep;lia.
Qed.


Lemma kept_on (keep_at:forall a,
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (lib_arenaA LA++LBL) a \/ statics_rngA a \/ ihdr_rangeA a) ->
  0<=a<2^64 -> client a -> ~ X a ->
  m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)) : keepsA m m' (fun a=>with_shadowA (fun x=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 REM x \/
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (lib_arenaA LA) x /\ ~ fp_strmA pv x)) a \/ (statics_rngA a \/ ihdr_rangeA a)).
Proof.
 clear ZP. intros a range kept.
 assert (inbi:In bi LA) by (apply In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact Hbi).
 assert (unowned:forall b,In b REM -> In b LBL /\ In b LBL').
 { intros b hb;split.
   - exact (InflateBlockKeepA.lrems_sub owned (d_blocks d) LBL b LRL NDB hb).
   - exact (InflateBlockKeepA.incl_after_free owned fr (d_blocks d) LBL b FRI LRL NDB block_unique hb). }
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
 - destruct (source a point) as (b & _ & now & inside & outside).
   apply keep_at;[left|exact range| |exact outside].
   { destruct point as [(q & member & inside_q)|(in_arena & _)].
     - exists q;split;[apply in_or_app;right;exact (proj1 (unowned q member))|exact inside_q].
     - destruct in_arena as (q & member & inside_q);exists q;split;[apply in_or_app;now left|exact inside_q]. }
   right;right;left;exists (to_ablock b);split;[exact (new_live _ now)|].
   destruct b as [[p B] n];exact inside.
 - destruct (source x point) as ([[p B] n] & was & now & inside & _).
   destruct (KillKitSA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p B n x HP (old_live _ was) HP' (new_live _ now) inside) as (eq&w);split;[exact eq|intros _;exact w].
 - pose proof (ltac:(unfold CI;CoreCallsAU.operation_cell):exists iv,In iv CI /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv) as (iv & row & lo & hi).
   assert (r:A_DSLC_LO<=a<A_DSLC_HI).
   { destruct image as [img|img];[exact (LibRepAP.statics_rngA_dslc _ img)|]. unfold ihdr_rangeA in img. unfold A_DSLC_LO,A_DSLC_HI;lia. }
   apply keep_at;[now right|exact range|right;left;exists iv;intuition lia|].
   assert (outside:forall b,In b (LA++LBL) -> ~(ab3_addr b<=a<ab3_addr b+ab3_size b)).
   { intros b live inside. pose proof (blkA_range AI _ _ _ F LA LBL m b HP (in_or_app _ _ _ (or_intror live))) as (boundary & _).
     unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS in boundary. unfold A_DSLC_HI in r;lia. }
   intros [at_stream|(id & b & _ & pos & inside)].
   + apply (outside bi (in_or_app _ _ _ (or_introl inbi)));unfold fp_strmA in at_stream;lia.
   + exact (outside b (in_or_app _ _ _ (or_intror (LibRepAP.bmapA_In _ _ _ _ pos))) inside).
Qed.

Lemma kept : keepsA m m' (fun a=>with_shadowA (fun x=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 REM x \/
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3 (lib_arenaA LA) x /\ ~ fp_strmA pv x)) a \/ (statics_rngA a \/ ihdr_rangeA a)).
Proof. apply kept_on;intros a _;apply ZP. Qed.

Lemma footprint_source a : X a -> exists b,In b (LA++LBL) /\ ab3_addr b<=a<ab3_addr b+ab3_size b.
Proof.
 intros [str|(id & b & _ & loc & atb)].
 - exists bi;split;[apply in_or_app;left;apply In_lib_arenaA, LibRepAP.pay_arenaA_sub;exact Hbi|]. unfold fp_strmA in str;lia.
 - exists b;split;[apply in_or_app;right;eapply LibRepAP.bmapA_In;exact loc|exact atb].
Qed.
Lemma image_keep iv x : In iv CI -> fst iv<=x<snd iv -> m' (Mem.wa x)=m (Mem.wa x).
Proof.
 intros inrow range. pose proof (AMalloc_iface.AI_aci_img AI iv inrow) as hi. pose proof (AMalloc_iface.AI_aci_lo AI iv inrow) as lo.
 assert (out:~X x).
 { intros touched. destruct (footprint_source x touched) as (b & member & addr).
 pose proof (blkA_range AI _ _ _ F LA LBL m b HP (in_or_app _ _ _ (or_intror member))) as (region & _).
 unfold ABase.ablk,ABase.KLS,ABase.AIMG_HI in region,hi;lia. }
 exact (proj1 (ZP x ltac:(unfold ABase.AIMG_HI in hi;lia) ltac:(right;left;exists iv;tauto) out)).
Qed.
End Geometry.
