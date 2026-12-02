(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerJoinedA SerializerRegionA SerializerRangesA SerializerStorageA SerializerFrameSetupA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_vnvA A_serKeptA ArmFrameEntSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module G:=SerializerRegionA.
Module J:=SerializerJoinedA.
Module D:=SerializerRangesA.
Record frame {rc:runConstT} (F:actxA) (R:footprint) (st:AsanCtrl.astate) (LB:list ABase.ablock)
 (m0:mem) (sav:list cell) (fk loc sp:Z) (live:list ABase.ablock) (writes:list (Z*Z)) (m:mem) : Prop := {
 placed : G.placement F LB fk loc sp live;
 heap : AMalloc_iface.AHEAP AI (ac_L F) R st live m;
 kept : A_serKeptA.ser_keepA LB writes m0 m;
 grew : wmono psegsAS m0 m;
 memory : mem_inv psegsAS m;
 stack : stk psegsAS m (ac_lo F) (ac_sp F);
 child_zero : stk_shz0 psegsAS m sp (D.window F sp);
 upper_zero : shz0 psegsAS m (ac_sp F-160) 160;
 record_space : stk psegsAS m loc (loc+J.frame_size fk);
 record_writable : shw psegsAS m loc (J.frame_size fk);
 tail : fk<>0 -> rw_cells psegsAS m (loc+248) [C8 (wz (AFake_iface.fflag (ac_L F) 2 loc))];
 saved : rw_cells psegsAS m (ac_sp F + -104) sav
}.
Section Setup.
Context {rc:runConstT}.
Lemma poison F K SPE R st LB m0 sav fk loc sp live m kind
   (y1 gp y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 out pv n s8 s9 s10 y28 y29 y30 y31 : word)
   (FR:bvmap 5 word)(fc:bv 32) :
 spctx_okSA F K SPE -> fpA F R -> EntryKitA.lb_ablk LB -> Z.of_nat (cells_size sav)=104 ->
 J.joined F R st LB m0 sav fk loc sp live m ->
 evtF psegsAS R (fun ms=> exists md (t0 t1 a3 a4 a5 a6:word),
  ms= MS (mkR y1 (wz sp) gp (wz RATP_A) y5 y6 y7 (wz(ac_sp F))(wz(ac_sp F-160))
   t0 t1 (wz 5) a3 a4 a5 a6 y17 (wz fk) out pv n (wz(kind+ -1)) (wz SHB) s8 s9 (wz(shadow_of loc)) (wz loc) y28 y29 y30 y31)
   FR (wz A_SER_DISP) fc None md (seg_rom psegsAS) /\
  frame F R st LB m0 sav fk loc sp live (G.base F) md /\ rw_cells psegsAS md (shadow_of loc) ser_shpatA)
  (MS (mkR y1 (wz sp) gp (wz RATP_A) y5 y6 y7 (wz(ac_sp F))(wz(ac_sp F-160))
   y10 y11 y12 y13 y14 y15 y16 y17 (wz fk) out pv n (wz kind) (wz SHB) s8 s9 s10 (wz loc) y28 y29 y30 y31)
   FR (wz A_SER_JOIN) fc None m (seg_rom psegsAS)).
Proof.
  intros CTX FP BK SAVL [PL HA KP WM MI ST SZ REC ZERO WR TA SV].
  pose proof (proj1 CTX) as (M32 & LO & ROOM & AB & HI & _).
  pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as (SPE0 & _).
  pose proof (ASpKitFSA.al_top_speSA F K SPE CTX) as TOP.
  pose proof FP as (RST & _ & RI & _).
  pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
  pose proof (G.geometry F K SPE LB live fk loc sp CTX PL) as (L32 & SP32 & L0 & LH & RM & LH0 & LSP & LL).
  pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (GI & GQ & LOW & SL & CHW & WH32 & HI0 & LC).
  pose proof (D.ranges F K SPE LB live fk loc sp CTX PL R FP) as (RF & RQ & _ & RS).
  assert (N:192<=J.frame_size fk) by (unfold J.frame_size;destruct (fk=?0);lia).
  destruct (SerializerStorageA.stack_bytes _ _ _ loc 24 REC ltac:(lia) ltac:(change (loc+24<=loc+J.frame_size fk);lia)) as [jr JR].
  destruct (SerializerStorageA.stack_bytes _ _ _ (ac_sp F-160+48) 8 ST ltac:(unfold ARM_STACK_A in *;lia) ltac:(change (ac_sp F-160+48+8<=ac_sp F);lia)) as [jg JG].
  assert (Z192:shz0 psegsAS m loc 192) by (eapply ShadowKitA.shz0_sub;[exact(Z.lt_le_incl _ _ L0)|lia|lia| | |exact ZERO];unfold J.frame_size;destruct(fk=?0);lia).
  assert (W192:shw psegsAS m loc 192) by (eapply ShadowKitA.shw_sub;[exact(Z.lt_le_incl _ _ L0)|lia|lia| | |exact WR];unfold J.frame_size;destruct(fk=?0);lia).
  pose proof (SerializerStorageA.shadow m loc 24 ltac:(lia) ltac:(Z.div_mod_to_equations;lia) ltac:(lia) Z192 W192) as RZ.
  eapply SerializerFrameSetupA.ser_setupA with (jr:=jr)(jq:=jg);try eassumption;
    try solve [eapply rng_sub;[eassumption|lia|lia] | unfold ARM_STACK_A in *;Z.div_mod_to_equations;lia].
  { eapply rng_sub;[exact RF|lia|lia]. }
  intros md z10 z11 z13 z14 z15 z16 MU W MD0 HD ZD SG. exists md,z10,z11,z13,z14,z15,z16.
  split;[reflexivity|]. split;[|exact ZD].
  pose proof (D.setup_small F K SPE loc CTX) as SM.
  pose proof (D.setup_disjoint F K SPE LB live fk loc sp CTX PL) as (DS & DT & DC & DU).
  constructor;[exact PL| | |eapply wmono_trans;eassumption|exact MD0| | | | | | |].
  - eapply G.frame;eassumption.
  - eapply G.kept_step;eassumption.
  - eapply A_vnvA.vnv_stk_wmono;[exact ST|exact W|lia].
  - eapply ASpPresSA.shz0_munchA;[|exact MU|exact DC]. unfold stk_shz0 in SZ.
    eapply ShadowKitA.shz0_sub;[| | | | |exact SZ];unfold D.window,ARM_STACK_A in *;lia.
  - eapply ASpPresSA.shz0_munchA;[|exact MU|exact DU]. unfold stk_shz0 in SZ.
    eapply ShadowKitA.shz0_sub;[| | | | |exact SZ];unfold ARM_STACK_A in *;lia.
  - eapply A_vnvA.vnv_stk_wmono;[exact REC|exact W|exact GI].
  - unfold shw in *. eapply wr_at_transport;[exact WR|exact W].
  - intro FNE. eapply ASpPresSA.rw_cells_munchD;[exact (TA FNE)|exact MU|exact(DT FNE)].
  - eapply ASpPresSA.rw_cells_munchD;[exact SV|exact MU|rewrite SAVL;exact DS].
Qed.
End Setup.
