(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrStreamMessageCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A22_proof SAU_A22_walk SAU_A16_sites DriverAstrStreamMessageCallAU StreamMessageDataA StreamMessageAU InflateResetOpenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmNoteRetSA A_nsiteS KillKitSA ShzArithA InitCallerFrames14A ArmFrameKitSA A_hinsPfA LibRepA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit GlobShzA CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A16_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_msg_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMisc.
Import ListNotations. Local Open Scope Z_scope.
Module W:=SAU_A22_walk. Module P:=SAU_A22_proof. Module S:=SAU_A16_sites.
Theorem message {rc:runConstT} resv: P.NM22_stmt resv DriverAstrRepAU.rep HP AI.
Proof.
 intros F FB R d0 d s m c sv i count z st pv t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
   (ctx & top & fake & len & reserve) (fp & closed & (lo & mid & df) & fk) (pos & small & slot & ptr) (room & gz & mf & di) f0.
 set (G:=arm_ctxA F FB) in *. set (sp:=ac_s1 F) in *.
 destruct (proj1 (MemInvAc_iff DriverAstrRepAU.rep HP AI G R d s m c) closed) as (la & lb & er & opened).
 pose proof opened as (_ & _ & _ & _ & _ & heap & [(HA & lib) buffer] & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _ & _ & _ & _ & _ & _ & global & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake) as (site & free & far & _).
 pose proof site as (aligned & lower & _). pose proof (@ATOP_lo rc) as atop.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateResetOpenA.stream G R d s m c la lb HA i z st count pv (ac_lo F) (wz sp) heap lib ltac:(change (ATOP+4096<=ac_lo F) in lower;lia) small slot ptr) as (sr & cars & block & apart & access).
 pose proof sr as (s0 & seq & state & win & hdr & data & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & zeros & _).
 destruct data as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & msg & cell) & _ & _ & _ & _ & _ & _ & al & _).
 destruct block as (b & member & bot & ceiling).
 pose proof (blkA_range AI _ _ _ G la lb m b heap ltac:(rewrite app_assoc;apply in_or_app;now left)) as (_ & _ & upper).
 destruct (proj1 access (pv+48) 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & data_rng & shadow).
 assert (sh:u8ro psegsAUS m (shadow_of (pv+48)) [Z_to_bv 8 0]).
 { unfold shz0 in zeros. assert (nsh:nshz pv 112=14%nat) by (apply Nat2Z.inj;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia;Z.div_mod_to_equations;lia).
   rewrite nsh in zeros. change (Mem.bytes_at psegsAUS m (shadow_of pv) (repeat (Z_to_bv 8 0) 6 ++ ([Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 7))) in zeros.
   apply Mem.bytes_at_app in zeros as [_ zeros];apply Mem.bytes_at_app in zeros as [one _].
   replace (shadow_of(pv+48)) with (shadow_of pv + 6) by (rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;Z.div_mod_to_equations;lia);exact one. }
 assert (shade:rng R (shadow_of(pv+48)) 1).
 { change (rng R (AsanEmbed.shad (64*((pv+48)/64))) (AsanEmbed.shad (64*((pv+48+8+63)/64))-AsanEmbed.shad (64*((pv+48)/64)))) in shadow;rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.shad_shadow_of in shadow. eapply ExecF.rng_sub';[exact shadow|].
   rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;Z.div_mod_to_equations;lia. }
 pose proof (@ATOP_hi rc) as atop_hi.

 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.StreamMessageAU.inflate _ _ msg) as decoded.
 assert (zero:zs_msg z=MSG_NULL -> ma=0) by (destruct decoded as [(eq & ->)|(nz & lit)];intuition).
 assert (contents:zs_msg z<>MSG_NULL -> 0<ma /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.note_msg_siteSA.msg_strSA m ma (ZApiMisc.zmsg(zs_msg z))).
 { intros nz;destruct decoded as [(eq & _)|(_ & lit)];[contradiction|]. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.StreamMessageAU.decode _ _ lit) as (p & _);split;[exact p|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.StreamMessageDataA.string _ _ _ mi (proj1 global) lit)]. }
 pose proof room as ((_ & _ & limit) & _). pose proof (ArmKitPA.mf_out_bytesA _ _ _ mf) as grew.
 unfold ARM_OUT_MAX,ARM_NOTES_MAX in limit.
 assert (spalign:sp mod 16=0) by (pose proof ctx as (al0 & _);unfold SAU_DS_FRAME in top;subst sp;Z.div_mod_to_equations;lia).
 unfold P.mNM22,arm_regsSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - eapply (DriverAstrStreamMessageCallAU.call G R d s m c z pv ma sp);
   first [exact site|exact fp|exact closed|exact free|exact far|exact cell|exact spalign|exact f0|exact zero|exact contents|exact sh|exact data_rng|exact shade|solve [lia]|idtac].
   + change (ac_sp F-131072+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A<=sp);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A,SAU_DS_FRAME in *;lia.
   + change (sp<=ac_sp F-32);unfold SAU_DS_FRAME in top;lia.
   + change ((pv+48) mod 8=0);Z.div_mod_to_equations;lia.
   + left;change (pv+48+8<=ac_lo F);change (ATOP+4096<=ac_lo F) in lower;lia.
   + change (pv+48+8<=2^47);lia.
 - intros [u e] sy Ry ms (grow & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fy & cy & my & -> & good & next & invy & keep & mu & mono & above).
   cbn [snd] in *. split;[exact grow|]. match type of invy with MemInvAc _ _ _ _ _ _ _ _ ?cc=>exists y10,cy,my,cc end. split.
   + unfold P.ret22,arm_regsSAU. exists (wz W.SAU22_RET_NM),y5,y6,y7,y11,y12,y13,y14,y15,y16,y17,y28,y29,y30,y31,fy.
     replace (MState.ret_pc(wz W.SAU22_RET_NM)) with (wz W.SAU22_RET_NM) by (apply bv_eq;vm_compute;reflexivity);reflexivity.
   + assert (saved:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.above F m my).
     { intros B cs low high src;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact src|];intros x hx;apply above;lia. }
     destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.keep F FB R d s m my c la lb er lo mid sv DriverAstrRepAU.rep ctx top fake len opened saved keep df fk) as (dfy & fky & kept).
     split;[exact good|]. split.
     * split;[eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc AI DriverAstrRepAU.rep HP (arm_ctxA F FB) R Ry R d s m c);[exact site|exact closed|exact grow|exact fp]|].
       split;[exact invy|];split;[eexists;eexists;exact dfy|exact fky].
     * split.
       -- split;[exact pos|];split;[exact small|];split;[|exact ptr].
          rewrite next;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.vnote_dA;cbv zeta;destruct (d_terse d);[|destruct (_ <? _)];exact slot.
       -- split;[exact kept|];split;[exact room|];split;[exact gz|]. rewrite next. split.
          ++ eapply (S.mf_vnote16 63);[exact mf|lia|apply S_A16_proof.nm_line16_len].
          ++ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.dinv_vnoteA;[split;[unfold zlength;lia|apply S_A16_proof.nm_line16_len]|lia|exact di].
Qed.
