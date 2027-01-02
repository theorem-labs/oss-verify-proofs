(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrResetSlotAU DriverAstrHsetFrameAU
  DriverAstrPrimeCalleeFrameAU DriverAstrDeflateParamsScopeAU DeflateParamsBranchesAU DeflateParamsCellsA
  DeflateParamsSlotAU FoundHandleAU DeflatePrimeBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmHsetSA ArmFrameKitSA ArmSiteBridgeKitSA
  A_hinsPfA LibLawsSlotSetA LibRepA ProgramInputA QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_hset_specA_r2_proof deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef ZArmsDef2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations. Local Open Scope Z_scope.
Module Q := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflatePrimeBodyA.
Module Scope := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrDeflateParamsScopeAU.
Module HS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmSiteBridgeKitSA.
Module Cells := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateParamsCellsA.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPrimeCalleeFrameAU.

Section Mark.
Context {rc:runConstT}.

Lemma from_real resv F FB R d dx s m mx c cx sv hw p q :
  Q.ctx09 resv F FB sv -> Scope.frame F FB R d s m c sv hw p q ->
  MemInvAc LR HP AI (arm_ctxA F FB) R dx s mx cx ->
  presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m mx ->
  Q.frame09 F FB sv hw mx ->
  Scope.frame F FB R dx s mx cx sv hw p q.
Proof.
  intros ctx (fp & inv & _ & rest & loc & shadow) next kept real.
  pose proof ctx as (ok & top & fake & _).
  pose proof (Frame.disjoint_vm resv F FB R d s m c sv ctx inv) as apart.
  assert (clear:forall a,FB<=a<FB+1024 -> ~winVA (arm_ctxA F FB) a)
    by (intros a bound;change (~(V_A F<=a<V_A F+SAU_V_SIZE));lia).
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F FB R d s m c inv) as aligned.
  assert (inside:In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (left;reflexivity).
  split;[exact fp|]. split;[exact next|]. split.
  - exact real.
  - split.
    + eapply (LK.dfk_rest2A_presA AI (arm_ctxA F FB) FB 416 20 52 3 m mx _);
        [exact rest|exact kept|exact inside|exact fake|exact aligned|exact Cells.span_ok|lia|lia|].
      unfold SAU_DS_FKN. intros a bound _;apply clear;lia.
    + split.
      * apply Cells.loc_cells in loc as (gap & bytes). apply Cells.loc_cells. exists gap.
        eapply Frame.fake_cells;[lia|cbn;lia|exact bytes|exact kept|]. cbn;intros a bounds;apply clear;lia.
      * apply Cells.sh_cells. apply Cells.sh_cells in shadow.
        eapply (LK.slot_shpresA AI (arm_ctxA F FB) FB 52 (Cells.shadow Cells.open_byte) m mx _);
          [exact shadow|exact kept|exact inside|exact fake|exact aligned|lia|cbn;lia|].
        intros i bound. exists (FB+8*(52+i)+7). change (0<=i<3) in bound. split;[lia|apply clear;lia].
Qed.

Lemma vm_after resv F FB R d dx s m mx c cx sv hw p q :
  Q.ctx09 resv F FB sv -> Scope.frame F FB R d s m c sv hw p q ->
  MemInvAc LR HP AI (arm_ctxA F FB) R dx s mx cx ->
  presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m mx ->
  (forall a, ac_s1 F<=a<2^64 -> mx (Mem.wa a)=m (Mem.wa a)) ->
  Scope.frame F FB R dx s mx cx sv hw p q.
Proof.
  intros ctx old next kept stack. pose proof old as (_ & _ & ((lo & mid & real) & hn) & _).
  eapply from_real;[exact ctx|exact old|exact next|exact kept|].
  assert (copy:forall a cs,ac_s1 F<=a -> rw_cells psegsAUS m a cs -> rw_cells psegsAUS mx a cs).
  { intros a cs base cell. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact cell|].
    pose proof (rw_cells_bound _ _ _ _ cell). intros x inside. apply stack;lia. }
  split;[exists lo,mid;unfold dframeA in *;eapply copy;[lia|exact real]|eapply copy;[lia|exact hn]].
Qed.

Theorem call resv F FB sv R d0 d s m c slot hn z ds pv lv st output
    ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let used:=Z.lor hn 256 in let next:=HS.def_slot_setHS d slot z ds used in let cx:=HS.hsc_HS slot pv used c in
  Q.ctx09 resv F FB sv -> Scope.frame F FB R d s m c sv (wz hn) (wz 0) (wz 0) ->
  Q.room09 d0 21 d -> dblk d -> Q.src09 d c slot hn z ds pv (wz hn) ->
  rw_cells psegsAUS m (ac_s1 F+88) [C8 (wz (V_A F))] ->
  evtFA psegsAUS R (fun ms => exists mx a0,
    Q.ret09 F FB (wz 2) DeflateParamsBranchesAU.hset_return a0 (wz pv) (wz (FB+416)) (wz (FB+432))
      (wz lv) (wz SHB) (wz st) fc mx ms /\
    Scope.frame F FB R next s mx cx sv (wz hn) (wz 0) (wz 0) /\
    Q.room09 d0 21 next /\ dblk next /\ DeflateParamsSlotAU.held04 next slot z ds used /\ nthN slot (pws cx) 0=pv /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
    munch [(V_A F+192,V_A F+576);(ac_s1 F-16,ac_s1 F)] m mx /\ wmono psegsAUS m mx)
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz output)
      a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz (FB+416)) (wz (FB+432)) (wz lv) (wz SHB) (wz st) t3 t4 t5 t6)
      fr (wz DeflateParamsBranchesAU.load_handle) fc None m (seg_rom psegsAUS)).
Proof.
  intros used next cx ctx current (room & gz & effect & di) block (pos & _ & small & nr & selected & word) saved.
  pose proof ctx as (ok & top & fake & len & reserve). pose proof current as (fp & inv & (_ & handle) & _).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
  destruct (HS.hset_openSA LR HP AI DriverAstrRepAU.kinds
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_hp_nzA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full)
    DriverAstrResetSlotAU.words_apart (arm_ctxA F FB) R d s m c slot z ds hn site fp inv small selected)
    as (vat & wf & vsh & mi & vpos & vupper & va & vmem & vr & vsr & pr & number & found & physical).
  pose proof (ZArmsDef2S.lor_DEF_USED_u64 hn nr) as used_range.
  assert (live:0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ effect);exact (proj2 room)).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available LR HP AI F FB R d s m c ok top fake fp inv live)
    as (_ & _ & _ & _ & stack & depth & upto & separate & _ & _ & shadow & _ & _ & vmraw & _ & image & stkfp & imagefp & vmfp & shfp & _).
  pose proof (B.hn_num13 resv F FB sv ctx) as (spos & shi & salign).
  pose proof (B.rng_hn13 resv F FB sv R ctx fp) as hrange.
  pose proof ok as (_ & floor & space & hi & _ & align & _). unfold ARM_STACK_A in space. unfold SAU_DS_FRAME in top.
  assert (v8:V_A F mod 8=0) by (unfold V_A,SAU_V_OFF;Z.div_mod_to_equations;lia).
  assert (r88:rng R (ac_s1 F+88) 8).
  { destruct fp as (stk & _). destruct ok as (_ & _ & _ & _ & _ & _ & _ & ceil & _).
    pose proof (@ATOP_lo rc). unfold ATOP_MIN in *. eapply ExecF.rng_sub';[exact stk|lia]. }
  change (V_A F+SAU_V_SIZE<=2^47) in vupper. unfold SAU_V_SIZE in vupper.
  rewrite word in found,physical. unfold arm_regsSAU,DeflateParamsBranchesAU.load_handle.
  eapply ExecF.evtF_mono.
  { do 7 zstep. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_hset_specA_r2_proof.dsl_hset_specA_r2_proof
      R (ac_s1 F) (V_A F) c 3 pv pv used (ac_lo F) m fr fc);
      first [exact vat|exact wf|exact v8|unfold VSIZE in *;lia|unfold zu64;lia|exact used_range|exact mi|exact stack|exact depth|exact upto|exact separate|exact shadow|exact vsh|exact vmraw|exact image|exact stkfp|exact imagefp|exact vmfp|exact shfp]. }
  intros ms (y1 & y5 & y6 & y7 & y10 & y11 & y15 & y16 & y17 & y28 & y29 & mx & -> & mu & wm & mi' & vat' & _).
  rewrite (FoundHandleAU.selected c slot pv used found) in vat'. change (VAT psegsAUS mx (V_A F) cx) in vat'.
  assert (set_rep:forall la lb,LR m d (pws c) la lb -> LR m next (pws c) la lb).
  { intros la lb [rep astr]. split;[|exact astr].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsSlotSetA.LR_DEF_HN_SET_lawA_ok;
      first [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.rep_lawsA_full|eassumption]. }
  pose proof (HS.hset_close_genSA LR HP AI DriverAstrHsetFrameAU.reframe (arm_ctxA F FB) R d s m c slot z ds hn used mx (ac_s1 F)
    ltac:(change (ac_lo F+4096<=ac_s1 F-16);lia) ltac:(change (ac_s1 F<=ac_sp F-32);lia) site inv small selected used_range
    set_rep mu wm mi' ltac:(now rewrite word)) as (current' & kept).
  rewrite word in current'. fold next cx in current'.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.v_belowA (arm_ctxA F FB) site) as vm_top.
  change (V_A F+SAU_V_SIZE<=ac_lo F) in vm_top. unfold SAU_V_SIZE in vm_top.
  assert (same:forall a,ac_s1 F<=a<2^64 -> mx (Mem.wa a)=m (Mem.wa a)).
  { intros a bounds. apply mu. cbn [outside fst snd]. unfold Mem.wa. rewrite unsigned_lit by lia. intuition lia. }
  destruct current' as (la & lb & er & opened). pose proof opened as (_ & _ & next_wf & _).
  assert (held:DeflateParamsSlotAU.held04 next slot z ds used).
  { split;[exact small|]. apply HS.nthN_setHS_same. destruct inv as (l0 & b0 & e0 & _ & _ & wf0 & _). rewrite (vw_h_len _ wf0);lia. }
  exists mx,y10. split.
  { unfold Q.ret09. rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
    exists y1,y5,y6,y7,y11,(wz pv),(wz pv),(wz used),y15,y16,y17,y28,y29,t5,t6,fr. reflexivity. }
  split;[eapply vm_after;[exact ctx|exact current|now exists la,lb,er|exact kept|exact same]|]. split.
  - split;[exact room|]. split;[exact gz|]. split;[apply SA_A05_proof_3.tune_mf_slot05;exact effect|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateReset_siteSA_proof.dinv_set_hDR;[exact di|exact (vw_h_len next next_wf)|exact (vw_h next next_wf)| |].
    + rewrite set_nthN_set_nth. apply HS.Forall_set_nthHS;[exact (di_h0 _ di)|cbn;discriminate].
    + rewrite set_nthN_set_nth. apply HS.Forall_set_nthHS;[exact (di_bytes _ di)|intros bs [e|e];discriminate].
  - split.
    + intros i z' ds' hit. destruct (N.eq_dec i slot) as [->|other].
      * rewrite (proj2 held) in hit. inversion hit;subst. apply (block slot z' ds'). now rewrite selected.
      * cbn [next HS.def_slot_setHS sd_h d_h] in hit. rewrite HS.nthN_setHS_other in hit by exact other. exact (block i z' ds' hit).
    + split;[exact held|]. split;[unfold cx;rewrite (HS.pws_hscHS c slot 3 pv hn used physical);exact word|].
      exact (conj (HS.presFA_winArmHS AI F FB _ _ kept) (conj mu wm)).
Qed.
End Mark.
