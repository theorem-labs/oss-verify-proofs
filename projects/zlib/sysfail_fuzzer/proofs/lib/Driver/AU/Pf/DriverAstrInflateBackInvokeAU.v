(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackExitAU DriverAstrInflateBackFillAU DriverAstrInflateBackFinishAU DriverAstrInflateBackFrameAU DriverAstrInflateBackInitCallAU DriverAstrInflateBackInitOutcomeAU DriverAstrInflateBackInputMemoryAU DriverAstrInflateBackReturnedAU DriverAstrInflateBackSetupAU DriverAstrInflateBackSuccessAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Mem Cells Frame Tac MState RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibiwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InfBack InflateState ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackExitAU DriverAstrInflateBackInitOutcomeAU DriverAstrInflateBackInputMemoryAU DriverAstrInflateBackFillAU DriverAstrInflateBackInitCallAU
 DriverAstrInflateBackSuccessAU DriverAstrInflateBackReturnedAU DriverAstrInflateBackFinishAU UncompressBuffersA DriverAstrInflateBackSetupAU InflateBackModelA InflateBackCallbackCellsA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Section Invoke.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA) (fb:Z) (sv:list word).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME)
 (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024)) (len:length sv=13%nat)
 (reserve:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv).
Variables (t0 t1 t2 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Variables (wb:Z) (pre:bool) (bytes:list Z) (input win:Z) (g b:list byte).
Local Abbreviation G := (arm_ctxA F fb).
Local Abbreviation sp := (ac_s1 F).
Local Abbreviation st := (fb+544).
Local Abbreviation bits := (wz wb).
Local Abbreviation flag := (wz (Z.b2z pre)).
Local Abbreviation pc off := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_step+off)).
Local Abbreviation global := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in-1964)).
Local Abbreviation s25 := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win-2036)).
Local Abbreviation regs := (mkR (pc 0x1450) (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz sp)
 (wz st) bits (wz win) (wz DriverAstrInflateBackInitCallAU.I.A_ZLIB_VERSION_A) (wz 112) a5 a6 a7 (wz fb) (wz (shadow_of fb))
 (wz fb) bits flag (wz st) (wz (zlength bytes)) s25 global (wz (V_A F)) t3 t4 t5 t6).
Lemma run R0 R d0 d s m0 m c :
 DriverAstrInflateBackFrameAU.frame F fb R d s m c sv (DriverAstrInflateBackSetupAU.prepared g b) 0 -> dinv d -> arm_room d0 -> mfSA 0 d0 d ->
 AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> presFA AI G (winArmSAU F fb) m0 m -> frm0 fc ->
 8<=wb<=15 -> 0<input<2^64 -> 0<win<2^64 -> DriverAstrInflateBackInputMemoryAU.bindings m input win bytes ->
 zlength bytes<=8192 -> Forall (fun x=>0<=x<256) bytes -> rw_cells psegsAUS m st DriverAstrInflateBackInitCallAU.I.fresh_zstreamA ->
 AU.D6A.ImplA.implMDA R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.initialize resv wb pre bytes d) s (DriverAstrInflateBackExitAU.result F fb sv R0 d0 m0)
  (MS regs fr (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBackInit_) fc None m (seg_rom psegsAUS)).
Proof.
 intros slot valid room mf0 zone pm frm width ip wp bindings cap data fresh.
 pose proof (mf_alloc_nA _ _ _ mf0) as ticks0. pose proof room as (_ & ticks & out_room).
 change (d_alloc_n d0+64<2^31) in ticks. change (d_out_bytes d0+15296<2^62) in out_room.
 assert (nr:0<=Prelim.zlength bytes<2^64).
 { change (Prelim.zlength bytes<=8192) in cap;unfold Prelim.zlength in cap |- *;lia. }
 assert (room_init:d_alloc_n d+1<2^31) by lia.
 pose proof (proj1 (DriverAstrInflateBackFillAU.shadows F fb R d s m c sv (DriverAstrInflateBackSetupAU.prepared g b) true slot)) as shadow.
 unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.initialize,bindD at 1;eapply AU.D6A.ImplAKit.implMDA_bind.
 { eapply DriverAstrInflateBackInitCallAU.run with (F:=F) (fb:=fb) (sv:=sv) (c:=c) (cl:=DriverAstrInflateBackSetupAU.prepared g b);
   first [exact ctx|exact top|exact block|exact reserve|exact slot|exact valid|exact room_init|exact frm|exact fresh|exact shadow|exact width|exact wp|match goal with |- bv_unsigned _ mod 2=0=>vm_compute;reflexivity end]. }
 intros [[[os z1] rc0] di] si Ri ms (la & lbl & er & orig & raw).
 pose proof (DriverAstrInflateBackInitOutcomeAU.analyze F fb sv g b win (pc 0x1450) (wz (ac_gp F)) (wz RATP_A) (wz (ac_sp F)) (wz sp) (wz fb) (wz (shadow_of fb))
   (wz fb) bits flag (wz st) (wz (zlength bytes)) s25 global (wz (V_A F)) ctx top block len R d s m c la lbl er os z1 rc0 di si Ri ms
   slot orig valid room_init raw) as outcome.
 destruct outcome as (grow & validi & mfi & sign & u & v & k & a1' & a2' & a3' & a4' & a5' & a6' & a7' & h & i & j & l & fri & fci & mi & -> & frmi & kept & branch).
 rewrite ret_pc_even by (vm_compute;intuition congruence).
 pose proof (mf_transA 0 1 _ _ _ mf0 mfi ltac:(lia) ltac:(lia)) as all_mf.
 assert (all_kept:presFA AI G (winArmSAU F fb) m0 mi) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;eassumption).
 assert (all_grow:AU.AsanW.AFpZone.fpk (ac_L F) R0 Ri) by (eapply AU.AsanW.AFpZone.fpk_trans;[exact zone|apply AU.AsanW.AFpZone.fpk_of_le;exact grow]).
 destruct os as [ist|].
 - destruct branch as (ok & nb & nl & ptr & j1 & j2 & labels & bl & perm & wsize & wnext & sane & state & apart & invi & framei & form & ticki & io & initkeep).
   subst rc0;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.after;change (negb (Z_OK=?Z_OK)) with false;cbn [negb].
   pose proof (DriverAstrInflateBackInputMemoryAU.init F fb LR R d s m c la lbl er mi input win bytes block orig ip cap bindings initkeep) as new_bindings.
   pose proof orig as (_ & _ & _ & _ & scratch & heap & _).
   destruct scratch as (_ & _ & _ & _ & la0 & p1 & p2 & p3 & p4 & ba1 & ba2 & ba3 & ba4 & z_1 & z_2 & z_3 & layout & _ & _ & _ & wcell & _).
   assert (inw:In (to_ablock (p4,ba4,32784)) (AU.Sp.A_minvA.LBa G la lbl)).
   { apply AU.Sp.A_minvA.In_LBa_l;apply in_or_app;right;apply in_or_app;left;rewrite layout;apply in_or_app;right;left;reflexivity. }
   destruct (DriverAstrInflateBackInitCallAU.Block.ablk_lin _ _ block) as (_ & low & _ & _).
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap inw) as (wlo & _ & whi).
   change (DriverAstrInflateBackInitCallAU.Block.AIMG_HI<=ba4) in wlo;change (ba4+32784<=ATOP) in whi;unfold DriverAstrInflateBackInitCallAU.Block.AIMG_HI in wlo.
   pose proof (f_equal bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressBuffersA.pointer_agrees _ _ _ _ (proj1 (proj2 bindings)) wcell)) as ew.
   rewrite !unsigned_lit in ew by (pose proof (@ATOP_hi rc);lia). subst win.
   set (res:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.decoded pre bytes ist (d_t di)).
   match goal with |- AU.D6A.ImplA.implMDA _ _ _ ?post ?ms =>
    change (AU.D6A.ImplA.implMDA Ri
     (bindD (ZHooksD.zliftD (T:=DslZlibS.zt) (H:=DslZlibS.zobj) (amallocD resv) afreeD req_fa G0
       (fun hk=>InfBack.inflateBackEnd_m hk (InfBack.ibr_s res) z1)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.notes wb (zlength bytes) pre res)
       (sd_t di (DslZlibS.zt_set_win (d_t di) (InfBack.ibr_win res)))) si post ms)
   end.
   unfold bindD at 1;eapply AU.D6A.ImplAKit.implMDA_bind.
   { apply AU.Sp.A_zallocA.implMDA_prefix;eapply evtF_cut.
     - eapply DriverAstrInflateBackSuccessAU.run with (sv:=sv) (base:=d_blocks d) (nl:=nl) (la:=la) (lbl:=lbl) (er:=er) (c:=c)
         (ist:=ist) (input:=input) (win:=ba4+16) (ptr:=ptr) (g:=g) (cb0:=b) (j1:=j1) (j2:=j2) (pre:=pre) (bytes:=bytes);
       first [exact ctx|exact top|exact block|exact len|exact framei|exact invi|exact new_bindings|exact ip|exact wp|exact frmi|exact cap|exact data|exact wsize|exact wnext|exact sane|exact state].
     - intros mdstate (md & framed & invd & writes & mono & repd & decoded);apply evtF_done.
       eapply DriverAstrInflateBackReturnedAU.run with (d:=d) (s:=s) (m:=m) (mi:=mi) (md:=md) (c:=c) (la:=la) (lbl:=lbl) (er:=er)
         (old:=DriverAstrInflateBackSetupAU.prepared g b) (nb:=nb) (nl:=nl) (ptr:=ptr) (ba:=ba4) (p:=p4) (la0:=la0) (b3:=(p3,ba3,32784)) (b2:=(p2,ba2,16400)) (b1:=(p1,ba1,8208))
         (ist:=ist) (j1:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackCallbackCellsA.middle j1) (j2:=j2) (res:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.decoded pre bytes ist (d_t di)) (wb:=wb)
         (pre:=pre) (bytes:=bytes) (input:=input) (gap:=g) (sv:=sv) (F:=F) (fb:=fb) (R:=R);
       first [exact ctx|exact top|exact block|exact len|exact reserve|exact slot|reflexivity|exact orig|exact valid|exact room_init|exact grow|exact form|
           exact ticki|exact io|exact initkeep|exact layout|exact labels|exact perm|exact framed|exact invd|exact writes|exact mono|exact repd|exact decoded|
           solve [destruct pre;reflexivity]]. }
   intros [[zt endrc] dx] sx Rx ms (fpx & validx & mfx & dr & counts & -> & u' & v' & k' & b1' & b2' & b3' & b4' & b5' & b6' & b7' & h' & i' & j' & l' & frx & fcx & mx & jj1 & jj2 & -> & fx & framex & prx).
   pose proof (mf_transA 0 1 _ _ _ mf0 mfx ltac:(lia) ltac:(lia)) as final_mf.
   unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.notes.
   eapply DriverAstrInflateBackFinishAU.success with (c:=c) (sv:=sv) (prefix:=AU.Zi.InflateBackStmtA.zstrm_back_cellsA jj1 0 jj2++[CB 32 g])
    (input:=input) (ic:=InfBack.ibr_ins (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.decoded pre bytes ist (d_t di)))
    (out:=InfBack.ibr_outs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.decoded pre bytes ist (d_t di))) (cl:=AU.Zi.InflateBackStmtA.zstrm_back_cellsA jj1 0 jj2++[CB 32 g]++AU.Zi.InflateBackStmtA.ibctx_cellsA input (InfBack.ibr_ins (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.decoded pre bytes ist (d_t di))) (InfBack.ibr_outs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.decoded pre bytes ist (d_t di))) (wz 0));
    first [exact ctx|exact top|exact block|exact len|reflexivity|exact framex|exact validx|exact fx|exact final_mf|exact counts|exact dr|
      solve [eapply AU.AsanW.AFpZone.fpk_trans;[exact zone|exact fpx]]|solve [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact pm|exact prx]]|
      solve [change (d_out_bytes dx+478<2^63);pose proof (mf_out_bytesA _ _ _ final_mf);lia]|exact nr|solve [destruct pre;cbn;lia]|lia].
 - destruct branch as (bad & oldblocks & invn & framen);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.after.
   eapply DriverAstrInflateBackFinishAU.failed with (sv:=sv) (c:=c) (cl:=DriverAstrInflateBackSetupAU.prepared g b);
   first [exact ctx|exact top|exact block|exact len|reflexivity|exact framen|exact validi|exact frmi|exact all_grow|exact all_kept|exact all_mf|exact sign|exact bad|solve [change (d_out_bytes di+478<2^63);pose proof (mf_out_bytesA _ _ _ all_mf);lia]|lia].
Qed.
End Invoke.
