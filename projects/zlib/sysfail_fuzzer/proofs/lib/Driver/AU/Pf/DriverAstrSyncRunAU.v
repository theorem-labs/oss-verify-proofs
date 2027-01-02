(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateResetCloseAU DriverAstrSerializationFrameAU DriverAstrSyncCursorAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A22_proof SAU_A22_walk SyncCursorA SyncAreaA SyncNativeA InflateResetPreA InflateResetOpenA InflateResetCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfLeafA LibRepA LibRepAP ArmFrameKitSA ArmFrameEntSA InitCallerFrames14A ShzArithA KillKitSA ArmHsetSA AFpZoneSAU A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_isyncStmt A_irwStmt ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarrier14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SyncModelA.
Import ListNotations. Local Open Scope Z_scope.
Module P:=SAU_A22_proof. Module W:=SAU_A22_walk.
Theorem run {rc:runConstT} resv:P.SY22_stmt resv LR HP AI.
Proof.
 intros F FB R d0 d s m m' c sv idx hn z st pv dp bs t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
   context setup src room0 f0 dp0 pointer input bounded bound mu wm mi0 cells pin0.
 pose proof context as (ctx & frame & fake & len & reserved). pose proof src as (pvpos & small & slot & ptr).
 pose proof room0 as (room & gz & mf & di).
 pose proof (DriverAstrSyncCursorAU.cursor resv F FB R d s m c sv idx hn z st pv context setup src di) as (_ & _ & _ & _ & _ & _ & _ & _ & update).
 destruct (update m' mu wm mi0 ltac:(eexists;eexists;exact cells)) as (newsetup & pres0).
 pose proof newsetup as (fp & closed & (lo & mid & df) & fk).
 set (G:=arm_ctxA F FB) in *. set (sp:=ac_s1 F) in *.
 destruct (proj1 (MemInvAc_iff LR HP AI G R d s m' c) closed) as (la & lb & er & inv).
 pose proof (proj1 (proj1 (DriverAstrSerializationFrameAU.opened _ _ _ _ _ _ _ _ _ _ _ _) inv)) as old.
 pose proof inv as (_ & _ & wf & _ & _ & heap & [(ha & lib) buffer] & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rtc & _).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake) as (site & sm0 & sm3 & _).
 pose proof (actx_okA_site F ctx) as (align & floor & depth & high & ceiling & _ & _ & top & fakeR & _ & _ & _ & _ & _ & _ & traces).
 pose proof fp as (_ & _ & image & _ & fakerange & _).
 assert (trace0:atraces_okA (ac_L F)) by exact (proj2 traces).
 pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
 pose proof room as ((_ & enough & _) & _);pose proof (ArmKitPA.mf_alloc_nA _ _ _ mf) as used;unfold ARM_TICKS_MAX in enough.
 assert (len0:0<=zlength bs) by (unfold zlength;lia).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateResetOpenA.stream G R d s m' c la lb ha idx z st hn pv (ac_lo F) (wz sp) heap lib ltac:(lia) small slot ptr) as (sr & cars & owner & apart & access).
 destruct owner as (b & inb & bot & hi).
 pose proof (blkA_range AI _ _ _ G la lb m' b heap ltac:(rewrite app_assoc;apply in_or_app;now left)) as (pblk & _ & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ pblk) as (pimg & _).
 assert (pointer':rw_cells psegsAUS m' AddrAUS.d_sc_in [C8(wz dp)]).
 { eapply rw_cells_transport;[exact pointer|exact mu|exact wm|]. cbn [disjoint_from cells_size csize]. split;[|exact I];unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in pimg;lia. }
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SyncAreaA.area G R d s m' c la lb er ha idx z st hn pv dp (zlength bs) old lib small slot ptr pointer' dp0 ltac:(lia)) as ((ib & ibin & iblo & ibhi) & sep & iacc).
 pose proof (blkA_range AI _ _ _ G la lb m' ib heap ltac:(rewrite app_assoc;exact ibin)) as (iblk & _ & itop).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ iblk) as (img & _ & _ & i47).
 assert (input':bytes_at psegsAUS m' dp (to_bytes bs)).
 { destruct (List.list_eq_dec Z.eq_dec bs []) as [->|nonempty];[change (bytes_at psegsAUS m' dp []);apply bytes_at_nil;lia|].
   eapply bytes_at_transport;[exact input|exact mu|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.length_to_bytesA;cbn [disjoint_from]. split;[|exact I].
   change (dp+zlength bs<=pv \/ pv+12<=dp). destruct (Z_le_gt_dec (dp+zlength bs) pv);[now left|].
   right;destruct (Z_le_gt_dec (pv+12) dp);[assumption|]. assert (nz:0<zlength bs) by (destruct bs;[contradiction|unfold zlength;cbn;lia]).
   pose proof (proj1 (sep (Z.max dp pv) ltac:(lia))) as bad. exfalso;apply bad;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA;lia. }
 assert (us:bv_unsigned(wz sp)=sp) by (apply MState.unsigned_lit;unfold ARM_STACK_A,SAU_DS_FRAME in frame,depth;lia).
 assert (uf:bv_unsigned(wz(ac_sp F))=ac_sp F) by (apply MState.unsigned_lit;unfold ARM_STACK_A in depth;lia).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_car _ cars) as ((_ & _ & bits & _) & wcl & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_carw _ cars) as (_ & _ & tie & _).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.srep_infA_cur _ _ _ _ _ _ sr) as (ni & ai & no & ao & _ & _ & cno & cao).
 destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app psegsAUS m' pv [C8(wz dp)] [C4(wz(zlength bs))]) cells) as (cni & cai).
 assert (cursor:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_isyncStmt.zi_cursorsA m' pv dp (zlength bs) (bv_unsigned no) (bv_unsigned ao)).
 { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_isyncStmt.zi_cursorsA;rewrite !Z_to_bv_bv_unsigned;split;[now rewrite Z.add_0_r|];split;[exact cai|exact (conj cno cao)]. }
 unfold P.mSY22,arm_regsSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfLeafA.implMDA_leaves.
   eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SyncNativeA.call resv (ac_L F) R d s (ac_lb G++la) lb (ac_fk G) ha m' (wz W.SAU22_RET_SYNC) (wz sp) (wz (ac_gp F)) (wz RATP_A)
     t0 t1 t2 (wz (ac_sp F)) (wz sp) a1 a2 a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz FB) (wz(pv+8)) (wz pv) s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc (ac_lo F) pv dp (bv_unsigned no) (bv_unsigned ao) bs z st);
    first [exact cursor|exact sr|exact apart|exact access|exact wcl|exact bounded|exact input'|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_carq _ cars)|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_carw _ cars)|solve [lia]|
      solve [apply atraces_inA;[exact trace0|unfold ATRACES_A;repeat first [left;reflexivity|right]]]|idtac].
   + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateResetPreA.prepare;[exact ctx|exact frame|exact fp|exact reserved|exact old|exact di|lia|vm_compute;reflexivity|exact f0|vm_compute;intuition congruence].
   + intros zero;apply tie;rewrite zero;reflexivity.
   + exists b;exact (conj inb (conj bot hi)).
   + cbn [is_bits iset_head] in bits;lia.
   + change (zlength bs<2^32);lia.
   + change (amem_rng dp (zlength bs));unfold amem_rng,HIGHMEM_LO,SHB;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in iblk;lia.
   + left;change (dp+zlength bs<=ac_lo F);lia.
   + intros nz;change (0<zlength bs) in nz;split;[exact (proj1(iacc dp (zlength bs) ltac:(lia) ltac:(lia) nz))|].
     exists (to_ablock ib);split;[apply in_or_app;left;apply in_map;exact ibin|destruct ib as [[q a] n];exact (conj iblo ibhi)].
   + intros x inside;destruct (sep x inside);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_isyncStmt.isyncX;tauto.
   + intros nz;change (0<zlength bs) in nz;destruct (iacc dp (zlength bs) ltac:(lia) ltac:(lia) nz) as (_ & _ & dataR & shadowR). split;[exact dataR|].
     change (rng R (AsanEmbed.shad (64*(dp/64))) (AsanEmbed.shad(64*((dp+zlength bs+63)/64))-AsanEmbed.shad(64*(dp/64)))) in shadowR.
     change (rng R (shadow_of dp) (Z.of_nat(nshz dp (zlength bs)))). rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.shad_shadow_of in shadowR;eapply ExecF.rng_sub';[exact shadowR|];rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia;rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;Z.div_mod_to_equations;lia.
 - intros [[st' zr] raw] sy ry ms [post leaf].
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfLeafA.zliftD_leafA _ _ _ _ _ _ _ _ _ leaf) as (gen & pure). cbn [fst] in pure.
   cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_isyncStmt.isync_postA] in post.
   destruct post as (grow & v0 & v1 & v2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & v3 & v4 & v5 & v6 & fy & fcy & my & machine & f1 & state & heap' & out & ef & mi & rt & stk & _ & writes & rcRange & consumed & layout & sr' & newcursor & car & carq).
   set (lost:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.ir2_frA st st') in *.
   assert (owned:incl lost (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA st)) by (intros q iq;eapply Permutation_in;[exact (Permutation_sym layout)|apply in_or_app;now left]).
   assert (cars':OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.CARS st') by exact (conj (car (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_car _ cars)) (conj carq (InflateCarrier14.carw_sync14 _ _ _ _ _ _ _ _ pure (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_carw _ cars)))).
   pose proof (SyncModelA.isync_headA _ _ _ _ _ _ _ _ _ pure) as newhead.
   pose proof sr' as (st0 & eqst & q & wnd & hdr & repr & _);destruct repr as (_ & _ & _ & _ & tcell & _ & _ & _ & _ & _ & trange & _).
   rewrite us in stk,writes;rewrite <-app_assoc in heap',writes;rewrite state in ef,sr'.
   destruct (DriverAstrInflateResetCloseAU.close G R ry d s sy m' my c la lb er ha idx z (zr_strm zr) st st' hn pv sp lost site
      ltac:(change (ac_lo F<=sp);unfold SAU_DS_FRAME,ARM_STACK_A in frame,depth;lia)
      ltac:(change (sp<=ac_sp F);unfold SAU_DS_FRAME in frame;lia)
      old di lib small slot ptr owned layout sr' cars' newhead grow heap' out ef mi rt stk writes buffer) as (newinv & good & pres & stable).
   assert (saved:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.above F m' my).
   { intros base cs low topb src0;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact src0|];intros a ar;apply stable;lia. }
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.keep F FB R d s m' my c la lb er lo mid sv LR ctx frame fake len inv saved pres df fk) as (dfy & fky & keep).
   assert (ryfp:fpA G ry) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact closed|exact grow|exact fp]).
   assert (holds:d_h raw=d_h d) by (rewrite state;destruct d;reflexivity).
   assert (mf':ArmKitPA.mfSA 62 d0 (P.refile22 raw idx hn (zr_strm zr) st')).
   { unfold P.refile22;rewrite state. destruct mf. destruct d;constructor;cbn in *;try assumption;lia. }
   cbn [P.sy_post22]. split;[exact grow|]. exists fcy,my;split.
   + unfold P.ret22,arm_regsSAU. rewrite (MState.ret_pc_even W.SAU22_RET_SYNC) in machine by (vm_compute;intuition congruence). do 16 eexists;exact machine.
   + split;[exact f1|];split;[exact rcRange|];split;[exact consumed|]. split.
     * split;[exact ryfp|];split;[unfold P.refile22;rewrite holds,state;exact newinv|];split;[eexists;eexists;exact dfy|exact fky].
     * split.
       -- split;[exact pvpos|];split;[exact small|];split;[unfold P.refile22;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.d_h_sd_hA,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.nthN_setHS_same;[reflexivity|rewrite holds,(vw_h_len _ wf);lia]|exact ptr].
       -- split;[eapply P.presFA_trans22;[exact pres0|exact keep]|];split;[split;[exact room|];split;[exact gz|];split;[exact mf'|unfold P.refile22;rewrite holds,state;exact good]|].
          split;[exact (proj1(proj2 newcursor))|]. split;[exact (proj1 tcell)|]. split;[exact trange|].
          apply saved;[lia|cbn [cells_size csize];unfold SAU_DS_FRAME,ARM_STACK_A in frame,depth;lia|].
          eapply rw_cells_transport;[exact pin0|exact mu|exact wm|];cbn [disjoint_from cells_size csize];split;[|exact I].
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ pblk);unfold SAU_DS_FRAME,ARM_STACK_A in frame,depth;lia.
Qed.
