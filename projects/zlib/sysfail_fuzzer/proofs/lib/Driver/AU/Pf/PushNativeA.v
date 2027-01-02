(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamDeflate Require PumpCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A10_topDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateParamsNativeA PushScratchA PushMarginA DeflateParamsBufferA DeflateParamsCallStackA DeflateParamsTablesA DeflateParamsModelA DeflateDictionaryCallPreA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameEntSA LibRepA LibRepAP ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA ZdRepA ZdDeflRepA ParamsDeflateHookA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA FrameA GlobRelroA GlobShzA FakeOkA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
Import ListNotations. Local Open Scope Z_scope.
Module S:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushScratchA.
Module H:=S.Heap. Module R:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA. Module B:=S.Base. Module I:=S.I.
Module P:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateParamsNativeA.P.
Module St:=S.ZD. Module Foot:=S.Foot. Module Frame:=S.Frame.
Module Def:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module Cursors:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.
Section Native.
Context {rc:runConstT} (F:actxA) (RNG:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (LA LBL:list (aptrA*Z*Z)) (er:word)
 (HA:Z->option Z) (slot:N) (pv si so oc hn flush:Z) (bytes:list Z) (z:zstrm) (ds ds':deflate_state) (zr:ZRet).
Let L:=R.bmapA (d_blocks d) LBL. Let g:=hd_lookup (zt_heads (d_t d)) (ds_gzhead ds).
Let AL:=ac_L F. Let LB:=H.LBa F LA LBL. Let in_count:=zlength bytes.
Let writes:=Foot.strm_rngsA L pv ds.
Definition effects sp m' :=
 MemRel.agree_out (writes++[(so,oc);(sp-Foot.DEFL_STACK_A,Foot.DEFL_STACK_A)]++Frame.fake_out AL) m m' /\
 Frame.fk_keep_out (writes++[(so,oc)]) LB m m' /\ (forall x:word,m x<>None -> m' x<>None) /\ mem_inv psegsAUS m' /\ Driver.AU.D6A.RtCellsA.rt_cellsA m' /\
 stk psegsAUS m' (ac_lo F) sp /\ stk_shz0 psegsAUS m' sp Foot.DEFL_STACK_A /\ I.AHEAP AI AL RNG (psa_m s) LB m' /\
 Def.srep_defA m' L HA pv (zr_strm zr) ds' /\ ds_gzhead ds'=ds_gzhead ds /\ DeflateHdrpDef.HDRP g ds' /\
 Cursors.zs_cursorsA m' pv (si+zr_consumed zr) (in_count-zr_consumed zr) (so+zlength (zr_output zr)) (oc-zlength (zr_output zr)) /\
 (exists junk,rw_cells psegsAUS m' so [CB (length (zr_output zr)) (to_bytes (zr_output zr));CB (Z.to_nat (oc-zlength (zr_output zr))) junk]) /\
 0<=zr_consumed zr<=in_count /\ zlength (zr_output zr)<=oc /\ Forall (fun b=>0<=b<256) (zr_output zr).
Theorem run (FR:bvmap 5 word) (fc:bv 32) (ra gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) sp (Q:machine_state->Prop) :
 actx_siteA F -> fpA F RNG -> H.MemInvAo LR HP AI F RNG d s m c LA LBL er -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH HA m d (pws c) LA LBL ->
 (slot<16)%N -> nthN slot (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} -> nthN slot (pws c) 0=pv ->
 0<si<2^64 -> 0<so<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz si)] -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] ->
 0<=oc<=16384 -> 0<=in_count<=8192 -> Cursors.zs_cursorsA m pv si in_count so oc -> bytes_at psegsAUS m si (to_bytes bytes) -> Forall (fun b=>0<=b<256) bytes ->
 sp<=ac_sp F-32 -> sp mod 16=0 -> ac_sp F-ARM_STACK_A+65536<=sp -> bv_unsigned ra mod 2=0 -> frm0 fc ->
 Z_NO_FLUSH<=flush<=Z_TREES -> ZArmsD.dslp_deflate_bad g ds in_count oc flush=false -> DeflateGz.deflate_gm g ds (mkZCall bytes oc z) flush=(ds',zr) ->
 (forall m' fc' q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31, frm0 fc' -> -2^31<=zr_rc zr<2^31 -> effects sp m' ->
  Q (MS (mkR ra (wz sp) gp (wz RATP_A) q5 q6 q7 s0 s1 (wz (zr_rc zr)) q11 q12 q13 q14 q15 q16 q17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 q28 q29 q30 q31) FR (ret_pc ra) fc' None m' (seg_rom psegsAUS))) ->
 evtFA psegsAUS RNG Q (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_deflate) fc None m (seg_rom psegsAUS)).
Proof.
 intros site fp opened lib small held ptr ip positive input global capacity count cursors contents typed high aligned depth even fcsr flags guard model next.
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
  change (AddrAUS.img_hi<=a) in stream_img.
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
  destruct (DeflateParamsModelA.header d m (pws c) LA LBL HA slot pv hn z ds lib small held ptr) as (member & facts).
  destruct facts as (_ & _ & _ & _ & _ & hdr & strings & _).
  pose proof (I.AI_rtcells AI _ _ _ _ m heap) as art.
  pose proof heap as concrete. rewrite AInstanceFSAU.AI_SA_E in concrete.
  pose proof (AInstanceFSAU.AHI_fake_geo _ _ _ _ _ concrete) as (f4096 & fake_blk & fake_end & _).
  assert (fake_away:forall p b n,In (p,b,n) (ac_lb F++LA++LBL) -> b+n<=B.al_fake AL \/ B.al_fake AL+Driver.AU.AsanW.AFake_iface.FAKESZ<=b).
  { intros p b n inside. exact (AInstanceFSAU.AHI_hb_fake _ _ _ _ m p b n concrete (H.In_LBa_l _ _ _ _ inside)). }
  pose proof (@ATOP_hi rc) as atop_hi. pose proof (@ATOP_lo rc) as atop_lo.
  assert (sp64:0<=sp<2^64) by (unfold ARM_STACK_A in *;lia).

 destruct (PushMarginA.area F RNG d s m c LA LBL er HA slot z ds hn pv si in_count opened lib small held ptr input ltac:(lia) count) as ((iptr & in_live & in_img & in_end) & in_apart & _).
 destruct (S.window F RNG d s m c LA LBL er opened iptr (si-16) 8208 8192 in_count in_live ltac:(lia) ltac:(lia) ltac:(lia) count)
   as (in_slice & in_win & in_sh & in_rng).
 destruct (S.window F RNG d s m c LA LBL er opened op (so-16) 16400 16384 oc out_live ltac:(lia) ltac:(lia) ltac:(lia) capacity)
   as (out_slice & out_win & out_sh & out_rng).
 replace (si-16+16) with si in * by lia. replace (so-16+16) with so in * by lia.
 assert (different:to_ablock (iptr,si-16,8208)<>to_ablock (op,so-16,16400)) by (intro eq;discriminate eq).
 pose proof (H.blkA_disjoint AI _ _ _ F LA LBL m _ _ heap (H.In_LBa_l _ _ _ _ in_live) (H.In_LBa_l _ _ _ _ out_live) different) as apart.
 change (si-16+8208<=so-16 \/ so-16+16400<=si-16) in apart.
 pose proof pre as (mi & rtc & stack & deep & placed & upper & sp_limit & div16 & zero & ret & fc_ok).
 change (ac_lo F+45168<=bv_unsigned (wz sp)) in deep.
 assert (short_zero:stk_shz0 psegsAUS m (bv_unsigned (wz sp)) Foot.DEFL_STACK_A).
 { unfold stk_shz0 in zero|-*. change 45168 with P.PARAMS_STACK_A. change Foot.DEFL_STACK_A with 45056.
   eapply ShadowKitA.shz0_sub;[| | | | |exact zero];change P.PARAMS_STACK_A with 45168;lia. }
 assert (short_write:stk_shw psegsAUS m (bv_unsigned (wz sp)) Foot.DEFL_STACK_A).
 { rewrite MState.unsigned_lit by lia. unfold stk_shw in writable|-*. eapply (ShadowKitA.shw_sub psegsAUS m (ac_sp F-ARM_STACK_A) ARM_STACK_A);
     [change Foot.DEFL_STACK_A with 45056;unfold ARM_STACK_A in *;lia ..|exact writable]. }
 pose proof PumpCombined.lower as call.
 eapply ExecF.evtF_mono.
 - eapply (call AL RNG (psa_m s) LB m L HA (d_t d) LA g FR fc) with
    (lo:=ac_lo F) (pv:=pv) (flush:=flush) (inp:=si) (outp:=so) (out_cap:=oc) (inb:=bytes) (z:=z) (ds:=ds) (junk:=junk).
   + exact native.
   + reflexivity.
   + exact table.
   + intros m' mu wm. rewrite MState.unsigned_lit in mu by lia.
     eapply (DeflateParamsTablesA.keep F RNG d s m c LA LBL er HA slot pv so oc hn z ds opened lib small held ptr op sp m');first [eassumption|lia].
   + exact hdr.
   + intro nz;exact (conj (member nz) (strings nz)).
   + intros b inside p k lo hi len;eapply (DeflateDictionaryCallPreA.slc_blkDS AI F RNG (psa_m s) LA LBL m b heap (arena b inside) p k);assumption.
   + intros b inside;exact (H.In_LBa_l _ _ _ _ (arena _ inside)).
   + apply Forall_forall;intros [[p b] k] inside;exact (fake_away p b k (arena _ inside)).
   + intros i b _ hit;exact (H.In_LBa_l _ _ _ _ (allocated _ (lookup _ _ hit))).
   + exists (to_ablock (bp,a,size));split;[apply H.In_LBa_l;exact stream_live|]. change (a<=pv /\ pv+112<=a+size);lia.
   + exact heap.
   + eapply ArmFrameEntSA.lb_ablk_LBa;[exact heap|exact fake_blocks].
   + exact fake_rng.
   + unfold amem_rng,SHB,HIGHMEM_LO;unfold B.ablk,B.AIMG_HI,B.KLS in fake_blk. unfold AL,Driver.AU.AsanW.AFake_iface.FAKESZ in *. destruct fake_blk as [lo|hi];[left|right];lia.
   + unfold AL;clear -f4096;Z.div_mod_to_equations;lia.
   + exact mi.
   + exact rtc.
   + exact stack.
   + exact floor.
   + change Foot.DEFL_STACK_A with 45056;lia.
   + rewrite MState.unsigned_lit by lia;unfold AL;lia.
   + exact div16.
   + exact short_zero.
   + exact short_write.
   + reflexivity.
   + exact ret.
   + exact fc_ok.
   + exact (Driver.AU.D6A.GlobShzA.trees_tab_shz_bodyA m (proj1 globals) art).
   + split;[intros i hi;exact (I.AI_relro AI _ _ _ _ m heap i hi)|exact (Driver.AU.D6A.GlobRelroA.cfg_shz_artA m art)].
   + exact (DeflateDictionaryCallPreA.ck_tabs_of_globSA m (proj1 globals)).
   + lia.
   + pose proof (H.blkA_range AI _ _ _ F LA LBL m _ heap stream_live) as (_ & _ & lim);change (a+size<=ATOP) in lim;lia.
   + apply A10_topDA.rngs_apart10;exact stack_apart.
   + exact cursors.
   + exact contents.
   + exact typed.
   + change (in_count<2^31);lia.
   + exact active.
   + lia.
   + lia.
   + lia.
   + lia.
   + change (si+in_count<=2^47);unfold ATOP_MAX in *;lia.
   + unfold ATOP_MAX in *;lia.
   + right;change (si+in_count<=ac_lo F);lia.
   + right;lia.
   + intros x rx;split;[|change (~(si-1<=x<si+in_count));lia]. intro hit;destruct (A10_topDA.in_rngs_strm10 L pv ds x hit) as [stream|(i & b & _ & found & inside)];[lia|].
     change (ab3_addr b<=x<ab3_addr b+ab3_size b) in inside. pose proof (out_apart b (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (lookup i b found))))));lia.
   + intros x rx;eapply (S.fake_apart F RNG d s m c LA LBL er opened op (so-16) 16400 out_live);lia.
   + intros _;exact in_slice.
   + intros _;exact out_slice.
   + exact out_win.
   + exact out_sh.
   + exact out_rng.
   + right;fold in_count;split;[lia|];split;[lia|];split.
     * intros x rx bad;destruct (in_apart x rx) as [u v];destruct (A10_topDA.in_rngs_strm10 L pv ds x bad) as [q|q];[apply u;exact q|exact (v q)].
     * split;[intros x rx;change (si-1<=x<si+in_count) in rx;eapply (S.fake_apart F RNG d s m c LA LBL er opened iptr (si-16) 8208 in_live);lia|exact (conj in_win (conj in_sh in_rng))].
   + exact (proj1 (proj2 (proj2 (proj2 footprint)))).
   + right;exists (to_ablock (op,so-16,16400));split;[apply H.In_LBa_l;exact out_live|];change (so-16<=so /\ so+oc<=so-16+16400);lia.
   + apply A10_topDA.blk_rngs_forall10;intros i [[p b] k] used hit;exact (fake_away p b k (allocated _ (lookup i _ hit))).
   + pose proof (fake_away bp a size stream_live) as af;unfold Driver.AU.D6A.FakeOkA.fake_okA;cbn [fst snd];destruct af as [af|af];[left;lia|right;left;lia].
   + exact stack_rng.
   + exact shadow_rng.
   + exact img_rng.
   + exact img_sh_rng.
   + exact flags.
   + exact guard.
 - intros ms result. fold g in result;rewrite model in result.
   destruct result as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & w3 & w4 & w5 & w6 & fc' & m' & junk' & -> & ok & val & changed & kept & mono & valid & runtime & stack' & clear' & heap' & _ & _ & _ & rep' & head' & hdr' & cur' & out' & cons & total & output).
   apply next;[exact ok|exact val|]. unfold effects;rewrite MState.unsigned_lit in changed,stack',clear' by lia.
   exact (conj changed (conj kept (conj mono (conj valid (conj runtime (conj stack' (conj clear' (conj heap' (conj rep' (conj head' (conj hdr' (conj cur' (conj (ex_intro _ junk' out') (conj cons (conj total output))))))))))))))).
Qed.
End Native.
