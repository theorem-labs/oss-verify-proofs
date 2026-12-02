(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSyncCursorMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A16_proof SAU_A16_walk SAU_A16_sites DriverAstrStreamMessageCallAU StreamMessageDataA StreamMessageAU InflateResetOpenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS KillKitSA ShzArithA InitCallerFrames14A ArmFrameKitSA A_hinsPfA LibRepA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit GlobShzA CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A16_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_msg_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMisc.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A22_proof SyncCursorMemoryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
Theorem cursor {rc:runConstT} resv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A22_proof.CUR22_stmt resv DriverAstrRepAU.rep HP AI.
Proof.
 intros F FB R d s m c sv i count z st pv (ctx & top & fake & len & reserve) (fp & closed & (lo & mid & df) & fk) (pos & small & slot & ptr) di.
 set (G:=arm_ctxA F FB) in *. set (sp:=ac_s1 F) in *.
 destruct (proj1 (MemInvAc_iff DriverAstrRepAU.rep HP AI G R d s m c) closed) as (la & lb & er & opened).
 pose proof opened as (_ & _ & _ & _ & _ & heap & [(HA & lib) buffer] & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _ & _ & _ & _ & _ & _ & global & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake) as (site & free & far & _).
 pose proof site as (aligned & lower & _). pose proof (@ATOP_lo rc) as atop.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateResetOpenA.stream G R d s m c la lb HA i z st count pv (ac_lo F) (wz sp) heap lib ltac:(change (ATOP+4096<=ac_lo F) in lower;lia) small slot ptr) as (sr & cars & block & apart & access).
 pose proof sr as (s0 & seq & state & win & hdr & data & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & zeros & _).
 destruct data as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & al & _).
 destruct block as (b & member & bot & ceiling).
 pose proof (blkA_range AI _ _ _ G la lb m b heap ltac:(rewrite app_assoc;apply in_or_app;now left)) as (blk & _ & upper).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ blk) as (img & _ & _ & high).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.srep_infA_cur _ _ _ _ _ _ sr) as (ni & a & no & ao & r0 & r8 & _).
 destruct (proj1 access pv 112 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & data_rng & shadow).
 assert (nsh:nshz pv 112=14%nat) by (apply Nat2Z.inj;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia;Z.div_mod_to_equations;lia).
 assert (byte_at:forall k,0<=k -> k mod 8=0 -> k+8<=112 -> u8ro psegsAUS m (shadow_of(pv+k)) [Z_to_bv 8 0]).
 { intros k k0 k8 kmax. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m pv 112 (pv+k) 8 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) zeros) as at0.
   unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 in at0. replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz(pv+k) 8) with 1%nat in at0 by (apply Nat2Z.inj;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia;Z.div_mod_to_equations;lia);exact at0. }
 split;[exact al|]. split;[unfold amem_rng,HIGHMEM_LO,SHB;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in blk;lia|].
 split;[exists ni,a;apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app psegsAUS m pv [C8 ni] [C4 a]));split;[now rewrite Z.add_0_r in r0|exact r8]|].
 split;[replace pv with (pv+0) at 1 by lia;apply byte_at;lia|]. split;[apply byte_at;lia|]. split;[apply byte_at;lia|].
 split;[eapply ExecF.rng_sub;[exact data_rng|lia|lia]|]. split.
 - change (rng R (AsanEmbed.shad (64*(pv/64))) (AsanEmbed.shad(64*((pv+112+63)/64))-AsanEmbed.shad(64*(pv/64)))) in shadow.
   rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.shad_shadow_of in shadow. eapply ExecF.rng_sub';[exact shadow|];rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;Z.div_mod_to_equations;lia.
 - intros my mu wm invy cy. destruct (DriverAstrSyncCursorMemoryAU.restore G R d s m my c la lb er HA i z st count pv site opened di lib small slot ptr cars mu wm invy cy) as (updated & pr).
   assert (above:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.above F m my).
   { intros B cs low highB c0. eapply rw_cells_transport;[exact c0|exact mu|exact wm|]. cbn [disjoint_from];split;[|exact I].
     pose proof ctx as (_ & _ & dep & _);unfold SAU_DS_FRAME,ARM_STACK_A in top,dep;change (ATOP+4096<=ac_lo F) in lower;lia. }
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.keep F FB R d s m my c la lb er lo mid sv DriverAstrRepAU.rep ctx top fake len opened above pr df fk) as (fr & fake' & kept).
   split;[split;[exact fp|];split;[exact updated|];split;[eexists;eexists;exact fr|exact fake']|exact kept].
Qed.
