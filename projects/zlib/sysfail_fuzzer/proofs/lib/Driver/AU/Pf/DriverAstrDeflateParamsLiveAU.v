(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsMarkAU DriverAstrDeflateParamsSetupAU
  DriverAstrDeflateParamsCapacityAU DriverAstrDeflateParamsPreparedAU DriverAstrDeflateParamsInvokeAU
  DriverAstrDeflateParamsPendingAU DriverAstrDeflateParamsScopeAU DeflateParamsBranchesAU DeflateParamsSlotAU
  DeflateParamsNativeA DeflateParamsStreamA DeflatePrimeBodyA DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmHsetSA ArmFrameKitSA QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz DeflateApi2.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflatePrimeBodyA.
Module S:=DriverAstrDeflateParamsScopeAU.
Module Mark:=DriverAstrDeflateParamsMarkAU.
Module Setup:=DriverAstrDeflateParamsSetupAU.
Module Capacity:=DriverAstrDeflateParamsCapacityAU.
Module Prepared:=DriverAstrDeflateParamsPreparedAU.
Module Invoke:=DriverAstrDeflateParamsInvokeAU.
Module HS:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.
Definition values:Type:=(N*deflate_state*ZRet*Z*Z)%type.
Definition public_result slot used z ds lv st (cap:N) (d:DS):Monad.M PStateA (values*DS):=
  let '(ds',zr):=DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds
    (mkZCall [] (Z.of_N cap) z) (lv mod 11-1) (st mod 5) in
  let '(_,pend,bits):=DeflateApi2.deflatePending14_m ds' in
  mret ((cap,ds',zr,pend,bits),DeflateParamsSlotAU.hsd04 slot (zr_strm zr) ds' used d).
Definition run slot hn z ds lv st (d:DS):=
  bindD (dsl_bounded DslZlib.Lz DslZlib.SC_OUT) (public_result slot (Z.lor hn 256) z ds lv st)
    (HS.def_slot_setHS d slot z ds (Z.lor hn 256)).
Definition slots F FB pv (m:mem):Prop:=
  rw_cells psegsAUS m (ac_s1 F+40) [C8 (wz (Z.shiftr (pv+32) 3+SHB))] /\
  rw_cells psegsAUS m (ac_s1 F+48) [C8 (wz (FB+432))] /\
  rw_cells psegsAUS m (ac_s1 F+56) [C8 (wz (Z.shiftr (pv+24) 3+SHB))] /\
  rw_cells psegsAUS m (ac_s1 F+64) [C8 (wz (pv+24))] /\
  rw_cells psegsAUS m (ac_s1 F+72) [C8 (wz (pv+32))] /\
  rw_cells psegsAUS m (ac_s1 F+80) [C8 (wz Setup.page)] /\
  rw_cells psegsAUS m (ac_s1 F+88) [C8 (wz (V_A F))].

Section Live.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition pending F FB R d0 s (m:mem) sv slot hn ds pv so lv st (r:values*DS) sx Rx ms:Prop:=
  let '(cap,ds',zr,pend,bits):=fst r in let next:=snd r in
  sx=s /\ Rx=R /\ 0<=Z.of_N cap<=16384 /\ exists d c before mid la lb ha a0,
    DeflateParamsNativeA.returned (arm_ctxA F FB) R d s before la lb ha pv so (Z.of_N cap) ds ds' zr mid /\
    Q.in_post09 AI S.frame F FB R d0 next s mid c sv (wz hn) (wz pend) (wz bits) (wz (FB+432))
      DriverAstrDeflateParamsPendingAU.pending_return (wz pv) (wz (zr_rc zr)) (wz (FB+416))
      (wz (lv mod 11-1)) (wz (Z.of_N cap)) (wz (st mod 5)) a0 ms /\
    -2^31<=zr_rc zr<2^31 /\ 0<=pend<2^31 /\ 0<=bits<2^31 /\ dblk next /\
    DeflateParamsSlotAU.held04 next slot (zr_strm zr) ds' (Z.lor hn 256) /\ nthN slot (pws c) 0=pv /\
    slots F FB pv before /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mid /\
    (forall a,ac_s1 F<=a<2^64 -> mid (Mem.wa a)=before (Mem.wa a)) /\
    munch [(FB+416,FB+420);(FB+432,FB+436);(ac_lo F,ac_s1 F)] mid (ms_mem ms) /\ wmono psegsAUS mid (ms_mem ms).

Local Ltac keep mu wm cell :=
  eapply rw_cells_transport;[exact cell|exact mu|exact wm|cbn [Prepared.writes disjoint_from cells_size csize];intuition lia].

Definition output_evidence F FB so (r:values*DS) ms:Prop:=
  let '(_,_,zr,_,_):=fst r in exists mid,
  rw_cells psegsAUS mid AddrAUS.d_sc_out [C8 (wz so)] /\
  rw_cells psegsAUS mid so [CB (length (zr_output zr)) (to_bytes (zr_output zr))] /\
  Forall (fun b=>0<=b<256) (zr_output zr) /\
  munch [(FB+416,FB+420);(FB+432,FB+436);(ac_lo F,ac_s1 F)] mid (ms_mem ms) /\ wmono psegsAUS mid (ms_mem ms).

Theorem loaded_located F FB R d0 d s m c sv slot hn z ds pv so lv st
    ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  Q.ctx09 resv F FB sv -> S.frame F FB R d s m c sv (wz hn) (wz 0) (wz 0) ->
  Q.room09 d0 21 d -> dblk d -> Q.src09 d c slot hn z ds pv (wz hn) -> frm0 fc ->
  0<=lv<256 -> 0<=st<256 -> 0<so<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] ->
  rw_cells psegsAUS m (ac_s1 F+80) [C8 (wz Setup.page)] -> rw_cells psegsAUS m (ac_s1 F+88) [C8 (wz (V_A F))] ->
  implMDA R (run slot hn z ds lv st d) s (fun r sx Rx ms=>pending F FB R d0 s m sv slot hn ds pv so lv st r sx Rx ms /\ output_evidence F FB so r ms)
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz so) a1 a2 a3 a4 a5 a6 a7
       (wz pv) (wz (FB+416)) (wz (FB+432)) (wz lv) (wz SHB) (wz st) t3 t4 t5 t6)
       fr (wz DeflateParamsBranchesAU.load_handle) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx old room block src f0 lv8 st8 pos global page vm.
  pose proof ctx as (ok & top & fake & len & reserve). pose proof ok as (_ & floor & depth & _).
  unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top. pose proof (@ATOP_lo rc) as floor0. unfold ATOP_MIN in floor0.
  pose proof (actx_okA_site F ok) as site0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.v_belowA F site0) as vmlo.
  unfold SAU_V_SIZE in vmlo. pose proof site0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & vim & _).
  assert (img:AddrAUS.d_sc_out+8<=AddrAUS.img_hi) by (vm_compute;easy).
  change (AddrAUS.img_hi<=V_A F) in vim.
  eapply B.implMDA_seq13.
  - eapply (Mark.call resv F FB sv R d0 d s m c slot hn z ds pv lv st so);eassumption.
  - intros first (m1 & val1 & ret1 & scope1 & room1 & block1 & held1 & ptr1 & pf1 & mu1 & wm1).
    assert (g1:rw_cells psegsAUS m1 AddrAUS.d_sc_out [C8 (wz so)]) by (keep mu1 wm1 global).
    assert (p1:rw_cells psegsAUS m1 (ac_s1 F+80) [C8 (wz Setup.page)]) by (keep mu1 wm1 page).
    assert (vm1:rw_cells psegsAUS m1 (ac_s1 F+88) [C8 (wz (V_A F))]) by (keep mu1 wm1 vm).
    eapply B.implMDA_seq13.
    + eapply (Setup.enter resv F FB R _ s m1 _ sv (wz hn) slot z ds _ pv so lv st);
        first [eassumption|exact (proj2 (proj2 (proj2 room1)))].
    + intros second (m2 & u0 & u1 & u2 & x2 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 & regs & -> &
        scope2 & pf2 & ci & co & c48 & c56 & c64 & g2 & c80 & c88).
      destruct (DeflateParamsStreamA.stream (arm_ctxA F FB) R _ s m2 _ slot z ds _ pv
        (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) (proj1 (proj2 scope2)))) (proj1 held1) (proj2 held1) ptr1)
        as (la & lb & err & ha & bp & a & k & opened & _ & _ & member & base & size & (band & positive & atop & _) & _).
      pose proof opened as (_ & _ & _ & _ & _ & heap & _).
      pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
      assert (member':In (bp,a,k) (ac_lb (arm_ctxA F FB)++la++lb)) by (apply in_or_app;right;apply in_or_app;now left).
      pose proof (DeflateParamsNativeA.H.V_apart_blk AI _ 0 R s la lb m2 heap site _ member') as apart.
      change (a+k<=V_A F \/ V_A F+SAU_V_SIZE<=a) in apart. unfold SAU_V_SIZE in apart.
      unfold DeflateParamsStreamA.Base.ablk,DeflateParamsStreamA.Base.AIMG_HI,DeflateParamsStreamA.Base.KLS in band.
      unfold run. eapply B.implMDA_bindD13.
      * eapply (Capacity.call resv F FB R d0 _ s m2 _ sv (wz hn) slot z ds _ pv lv st);eassumption.
      * intros cap dx sx rx third (-> & -> & bound & m3 & cx & ret3 & scope3 & room3 & block3 & held3 & ptr3 & table & pf3 & mu3 & wm3).
        assert (ci':rw_cells psegsAUS m3 pv [C8 (wz 0);C4 (wz 0)]) by (keep mu3 wm3 ci).
        assert (co':rw_cells psegsAUS m3 (pv+24) [C8 (wz so)]) by (keep mu3 wm3 co).
        assert (g3:rw_cells psegsAUS m3 AddrAUS.d_sc_out [C8 (wz so)]) by (keep mu3 wm3 g2).
        assert (stk3:forall off v,0<=off -> rw_cells psegsAUS m2 (ac_s1 F+off) [C8 v] -> rw_cells psegsAUS m3 (ac_s1 F+off) [C8 v])
          by (intros off v nonneg cell;keep mu3 wm3 cell).
        unfold public_result. destruct (DeflateGz.deflateParams_pm _ ds _ _ _) as [ds' zr] eqn:params.
        destruct (DeflateApi2.deflatePending14_m ds') as [[prc pend] bits] eqn:query.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. eapply ExecF.evtF_cut.
        { eapply (Prepared.enter resv F FB R dx s m3 cx sv (wz hn) slot z ds _ pv so (Z.of_N cap) lv st);
          first [eassumption|exact (proj2 (proj2 (proj2 room3)))]. }
        intros fourth (m4 & v0 & v1 & v2 & y3 & y4 & y5 & y6 & y7 & v3 & v4 & v5 & v6 & regs4 & -> &
          scope4 & pf4 & cursors & c40 & c72 & mu4 & wm4).
        assert (g4:rw_cells psegsAUS m4 AddrAUS.d_sc_out [C8 (wz so)]) by (keep mu4 wm4 g3).
        assert (stk4:forall off v,(off=48 \/ off=56 \/ off=64 \/ off=80 \/ off=88) ->
          rw_cells psegsAUS m2 (ac_s1 F+off) [C8 v] -> rw_cells psegsAUS m4 (ac_s1 F+off) [C8 v]).
        { intros off v set cell. pose proof (stk3 off v ltac:(lia) cell) as prior. keep mu4 wm4 prior. }
        assert (locals:slots F FB pv m4) by (unfold slots;repeat (split;[first [assumption|eapply stk4;[lia|eassumption]]|]);eapply stk4;[lia|eassumption]).
        eapply ExecF.evtF_mono.
        { eapply (Invoke.through_located resv F FB R d0 dx s m4 cx sv (wz hn) slot hn z ds pv so (Z.of_N cap) _ _ ds' zr prc pend bits);
            first [eassumption|eapply stk4;[lia|exact c48]|pose proof (Z.mod_pos_bound lv 11 ltac:(lia));lia|apply Z.mod_pos_bound;lia]. }
        intros last (mid & al & bl & ah & va & native & source & rest & rr & pr & br & blk & held & pf5 & same & mu & wm).
        split;[|destruct native as (_ & _ & (junk & buf) & _ & typed & _);
          cbn [output_evidence fst snd];exists mid;split;[exact source|];split;[|exact (conj typed (conj mu wm))];
          apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app psegsAUS mid so
             [CB (length (zr_output zr)) (to_bytes (zr_output zr))] [CB (Z.to_nat (Z.of_N cap-zlength (zr_output zr))) junk])) in buf;exact (proj1 buf)].
        cbn [pending fst snd]. split;[reflexivity|]. split;[reflexivity|]. split;[exact bound|].
        exists dx,cx,m4,mid,al,bl,ah,va.
        split;[exact native|]. split;[exact rest|]. split;[exact rr|]. split;[exact pr|]. split;[exact br|].
        split;[exact blk|]. split;[exact held|]. split;[exact ptr3|]. split;[exact locals|]. split;[|exact (conj same (conj mu wm))].
        eapply B.presFA_trans13;[exact pf1|]. eapply B.presFA_trans13;[exact pf2|].
        eapply B.presFA_trans13;[exact pf3|]. eapply B.presFA_trans13;eassumption.
Qed.
Theorem loaded F FB R d0 d s m c sv slot hn z ds pv so lv st
    ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  Q.ctx09 resv F FB sv -> S.frame F FB R d s m c sv (wz hn) (wz 0) (wz 0) ->
  Q.room09 d0 21 d -> dblk d -> Q.src09 d c slot hn z ds pv (wz hn) -> frm0 fc ->
  0<=lv<256 -> 0<=st<256 -> 0<so<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] ->
  rw_cells psegsAUS m (ac_s1 F+80) [C8 (wz Setup.page)] -> rw_cells psegsAUS m (ac_s1 F+88) [C8 (wz (V_A F))] ->
  implMDA R (run slot hn z ds lv st d) s (pending F FB R d0 s m sv slot hn ds pv so lv st)
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz so) a1 a2 a3 a4 a5 a6 a7
       (wz pv) (wz (FB+416)) (wz (FB+432)) (wz lv) (wz SHB) (wz st) t3 t4 t5 t6)
       fr (wz DeflateParamsBranchesAU.load_handle) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx scope room block src f0 lv8 st8 so0 global page vm.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (loaded_located F FB R d0 d s m c sv slot hn z ds pv so lv st);eassumption.
  - intros r sx Rx ms (post & _);exact post.
Qed.
End Live.
