(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Params Require ParametersAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A04_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBufferA DeflateParamsCallStackA
  DeflateParamsTablesA DeflateParamsModelA DeflateParamsStreamA DeflateDictionaryCallPreA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameEntSA LibRepA LibRepAP ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdStmtA ZdRepA ZdDeflRepA ZdParamsStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflPremA FrameA GlobRelroA GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module R:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.
Module B:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module P:=ZdParamsStmtSA.

Section Native.
Context {rc:runConstT}.
Variables (F:actxA) (RNG:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (LA LBL:list (aptrA*Z*Z))
          (er:word) (HA:Z->option Z) (slot:N) (pv so oc hn lvl strat:Z) (z:zstrm) (ds ds':deflate_state) (zr:ZRet).
Let L:=R.bmapA (d_blocks d) LBL.
Let g:=hd_lookup (zt_heads (d_t d)) (ds_gzhead ds).
Let AL:=ac_L F.
Let LB:=H.LBa F LA LBL.

Definition returned (m':mem) :=
  ZdRepA.srep_defA m' L HA pv (zr_strm zr) ds' /\
  ZdDeflRepA.zs_cursorsA m' pv 0 0 (so+zlength (zr_output zr)) (oc-zlength (zr_output zr)) /\
  (exists junk,rw_cells psegsAS m' so [CB (length (zr_output zr)) (to_bytes (zr_output zr));CB (Z.to_nat (oc-zlength (zr_output zr))) junk]) /\
  zlength (zr_output zr)<=oc /\ Forall (fun b=>0<=b<256) (zr_output zr) /\ DeflateHdrpDef.HDRP g ds' /\
  I.AHEAP AI AL RNG (psa_m s) LB m' /\ FrameA.fk_keep_out (P.strm_rngsSA L pv ds++[(so,oc)]) LB m m'.
Theorem run (FR:bvmap 5 word) (fc:bv 32) (ra gp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) sp :
  actx_siteA F -> fpA F RNG -> H.MemInvAo LR HP AI F RNG d s m c LA LBL er ->
  LibRepFullA.librepFullAH HA m d (pws c) LA LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d ->
  (slot<16)%N -> nthN slot (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} ->
  nthN slot (pws c) 0=pv -> 0<so<2^64 -> rw_cells psegsAS m SA4_SCOUT [C8 (wz so)] ->
  0<=oc<=16384 -> ZdDeflRepA.zs_cursorsA m pv 0 0 so oc ->
  -1<=lvl<=9 -> 0<=strat<=4 -> sp<=ac_sp F-32 -> sp mod 16=0 -> ac_sp F-ARM_STACK_A+65536<=sp ->
  bv_unsigned ra mod 2=0 -> frm0 fc -> DeflateGz.deflateParams_pm g ds (mkZCall [] oc z) lvl strat=(ds',zr) ->
  evtFA psegsAS RNG (ZdStmtA.zd_retA FR ra (wz sp) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (ac_lo F) (ZdStmtA.strm_ivlsA L pv ds ++ [(so,so+oc)] ++ P.fake_ivlsSA AL) P.PARAMS_STACK_SA m (zr_rc zr) returned)
    (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz lvl) (wz strat) a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAS.f_deflateParams) fc None m (seg_rom psegsAS)).
Proof.
  intros site fp opened lib block small held ptr positive global capacity cursors level strategy high aligned depth even fcsr model.
  pose proof opened as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & writable & _ & globals & _).
  pose proof site as (sp32 & floor & reserve & ceil & bound & _ & _ & top & _ & fake_blocks & _).
  pose proof fp as (stack_rng & shadow_rng & img_rng & img_sh_rng & fake_rng & _).
  pose proof lib as (_ & (table & slots) & _).
  pose proof (slots (N.to_nat slot) ltac:(lia)) as slotrep.
  rewrite <-!KitFacts.nthN_nth,held,ptr in slotrep.
  destruct slotrep as (_ & _ & ([[bp a] size] & in_pay & base & sz) & native).
  change (pv=a+16) in base. change (128<=size) in sz.
  assert (in_arena:In (bp,a,size) (H.lib_arenaA LA)) by (apply LibRepAP.pay_arenaA_sub;exact in_pay).
  assert (arena:forall b,In b LA -> In b (ac_lb F++LA++LBL)) by (intros b hb;apply in_or_app;right;apply in_or_app;now left).
  assert (allocated:forall b,In b LBL -> In b (ac_lb F++LA++LBL)) by (intros b hb;apply in_or_app;right;apply in_or_app;now right).
  assert (stream_live:In (bp,a,size) (ac_lb F++LA++LBL)) by (apply arena,H.In_lib_arenaA;exact in_arena).
  pose proof (H.blkA_range AI _ _ _ F LA LBL m _ heap stream_live) as (stream_blk & _).
  pose proof (B.ablk_lin _ _ stream_blk) as (stream_img & _).
  change (AddrAS.img_hi<=a) in stream_img.
  destruct (DeflateParamsBufferA.buffer F RNG d s m c LA LBL er so oc opened positive global capacity)
    as (op & junk & tail & scratch & active & rest & out_img & out_end & out_block).
  pose proof (DeflateParamsBufferA.apart F RNG d s m c LA LBL er so op opened scratch) as out_apart.
  assert (out_live:In (op,so-16,16400) (ac_lb F++LA++LBL)) by (apply arena,H.In_scr_tailA;exact scratch).
  pose proof (out_apart (bp,a,size) (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl in_arena))))) as stream_out.
  change (a+size<=so-16 \/ so+16384<=a) in stream_out.
  assert (lookup:forall i b,L i=Some b -> In b LBL) by (intros i b found;exact (LibRepAP.bmapA_In _ _ _ _ found)).
  destruct (DeflateParamsCallStackA.call_stack LR HP AI F RNG d s m c LA LBL er pv ds (bp,a,size) (ac_lo F) sp ra fc
    site fp opened in_arena ltac:(change (a+16<=pv);lia) ltac:(change (pv+112<=a+size);lia) eq_refl high aligned depth even fcsr)
    as (pre & stack_apart & footprint).
  assert (inv:MemInvAc LR HP AI F RNG d s m c) by (apply (proj2 (H.MemInvAc_iff LR HP AI F RNG d s m c));now exists LA,LBL,er).
  destruct (DeflateParamsStreamA.guards F RNG d s m c slot z ds hn pv lvl strat oc inv block small held ptr) as (no_d2 & no_c1 & no_bad).
  destruct (DeflateParamsModelA.header d m (pws c) LA LBL HA slot pv hn z ds lib small held ptr) as (member & facts).
  destruct facts as (_ & _ & _ & _ & _ & hdr & strings & _).
  pose proof (I.AI_rtcells AI _ _ _ _ m heap) as art.
  pose proof heap as concrete. rewrite AInstanceFSA.AI_SA_E in concrete.
  pose proof (AInstanceFSA.AHI_fake_geo _ _ _ _ _ concrete) as (f4096 & fake_blk & fake_end & _).
  assert (fake_away:forall p b n,In (p,b,n) (ac_lb F++LA++LBL) -> b+n<=B.al_fake AL \/ B.al_fake AL+AFake_iface.FAKESZ<=b).
  { intros p b n inside. exact (AInstanceFSA.AHI_hb_fake _ _ _ _ m p b n concrete (H.In_LBa_l _ _ _ _ inside)). }
  pose proof (@ATOP_hi rc) as atop_hi. pose proof (@ATOP_lo rc) as atop_lo.
  assert (sp64:0<=sp<2^64) by (unfold ARM_STACK_A in *;lia).
  eapply ExecF.evtF_mono.
  - eapply (ParametersAsan.lower RNG L HA LA (d_t d) m AL (psa_m s) LB FR fc) with
         (lo:=ac_lo F) (pv:=pv) (level:=lvl) (strategy:=strat) (outp:=so) (out_cap:=oc) (z:=z) (ds:=ds) (junk:=junk).
    + exact native.
    + rewrite <-DeflateParamsTablesA.table_eq;exact table.
    + exact pre.
    + exact stack_apart.
    + exact footprint.
    + split;[intros i hi;exact (I.AI_relro AI _ _ _ _ m heap i hi)|exact (GlobRelroA.cfg_shz_artA m art)].
    + exact cursors.
    + exact active.
    + lia.
    + lia.
    + lia.
    + left;lia.
    + unfold amem_rng,SHB,HIGHMEM_LO. unfold B.ablk,B.AIMG_HI,B.KLS in out_block. destruct out_block;lia.
    + intros x rx. split;[unfold R.fp_strmA;lia|]. intros (i & b & _ & hit & overlap).
      pose proof (out_apart b (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (lookup i b hit)))))). lia.
    + intros p n low upper length. apply (DeflateDictionaryCallPreA.slc_blkDS AI F RNG (psa_m s) LA LBL m (op,so-16,16400) heap out_live p n);
        change (so-16<=p) || change (p+n<=so-16+16400) || idtac;lia.
    + lia.
    + lia.
    + right;exact no_bad.
    + exact no_d2.
    + exact no_c1.
    + intros m' mu wm. rewrite MState.unsigned_lit in mu by lia.
      eapply (DeflateParamsTablesA.keep F RNG d s m c LA LBL er HA slot pv so oc hn z ds opened lib small held ptr op sp m');
        first [eassumption|lia].
    + exact hdr.
    + exact strings.
    + intros b inside p n low upper len. eapply (DeflateDictionaryCallPreA.slc_blkDS AI F RNG (psa_m s) LA LBL m b heap (arena b inside) p n);assumption.
    + exact heap.
    + eapply (ArmFrameEntSA.lb_ablk_LBa AI);[exact heap|exact fake_blocks].
    + exact fake_rng.
    + unfold amem_rng,SHB,HIGHMEM_LO. unfold B.ablk,B.AIMG_HI,B.KLS in fake_blk. unfold AL,AFake_iface.FAKESZ in *. destruct fake_blk as [lo|hi];[left|right];lia.
    + unfold AL. clear - f4096. Z.div_mod_to_equations;lia.
    + rewrite MState.unsigned_lit by lia. unfold AL;lia.
    + exact floor.
    + reflexivity.
    + exact stack_rng.
    + exact shadow_rng.
    + exact img_rng.
    + exact img_sh_rng.
    + rewrite MState.unsigned_lit by lia. unfold stk_shw in writable |- *.
      eapply (ShadowKitA.shw_sub psegsAS m (ac_sp F-ARM_STACK_A) ARM_STACK_A);
       [unfold P.PARAMS_STACK_SA,GzStackDepthsSA.DEFL_STACK_SA,ARM_STACK_A in *;lia ..|exact writable].
    + exact (GlobShzA.trees_tab_shz_bodyA m (proj1 globals) art).
    + exact (DeflateDictionaryCallPreA.ck_tabs_of_globSA m (proj1 globals)).
    + exists (to_ablock (bp,a,size)). split;[apply H.In_LBa_l;exact stream_live|]. change (a<=pv /\ pv+112<=a+size);lia.
    + intros i b _ hit. apply H.In_LBa_l,allocated, (lookup i);exact hit.
    + unfold P.fake_apartSA. pose proof (fake_away bp a size stream_live);lia.
    + intros i [[p b] n] _ hit;exact (fake_away p b n (allocated _ (lookup _ _ hit))).
    + right;exists (to_ablock (op,so-16,16400));split;[apply H.In_LBa_l;exact out_live|]. change (so-16<=so /\ so+oc<=so-16+16400);lia.
    + pose proof (fake_away op (so-16) 16400 out_live) as af.
      intros x rx. unfold FrameA.fake_out;cbn [MemRel.in_franges]. intros [r|[r|[]]];[lia|].
      unfold AL,shadow_of,SHB in r. rewrite Z.shiftr_div_pow2 in r by lia. change (2^3) with 8 in r.
      unfold B.ablk,B.KLS,B.AIMG_HI in out_block,fake_blk. unfold HIGHMEM_LO,AFake_iface.FAKESZ,ATOP_MAX in *.
      clear - r rx fake_blk out_block fake_end atop_hi capacity. Z.div_mod_to_equations;lia.
    + intros b hb;apply H.In_LBa_l,arena;exact hb.
    + intros [[p b] n] hb;exact (fake_away p b n (arena _ hb)).
    + exact member.
  - intros ms result. change (DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl strat=(ds',zr)) in model.
    rewrite model in result. exact result.
Qed.
End Native.
