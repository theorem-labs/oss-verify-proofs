(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsScopeAU DriverAstrPrimeCalleeFrameAU
  DriverAstrDeflateQueryCallsAU DeflatePrimeBodyA DeflateParamsCellsA PrimeSlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmSiteBridgeKitSA ArmLocalKitSA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflatePending_siteOSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q := DeflatePrimeBodyA.
Module P := DeflateParamsCellsA.
Module ALS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmSiteBridgeKitSA.
Local Lemma shadow_writable FB m s : FB mod 64=0 ->
  ALS.dfk_rest2A FB 416 20 52 3 m -> P.shp FB m s ->
  shw psegsAUS m FB SAU_DS_FKN.
Proof.
  intros aligned (_ & _ & _ & first & last) sh. apply P.sh_cells in sh.
  destruct first as [_ one]. destruct sh as [_ two]. destruct last as [_ three].
  change (Mem.wr_at psegsAUS m (shadow_of FB) 52) in one.
  change (Mem.wr_at psegsAUS m (shadow_of FB+52) 3) in two.
  replace (shadow_of FB+52+3) with (shadow_of FB+55) in three by lia.
  change (Mem.wr_at psegsAUS m (shadow_of FB+55) 53) in three.
  destruct one as (lo & h1 & a). destruct two as (_ & h2 & b). destruct three as (_ & h3 & c).
  unfold shw. replace (Z.of_nat (nshz FB SAU_DS_FKN)) with 108 by
    (unfold nshz,SAU_DS_FKN;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  split;[lia|]. split;[lia|]. intros i hi.
  destruct (Z_lt_dec i 52) as [x|x];[apply a;lia|].
  destruct (Z_lt_dec i 55) as [y|y].
  - replace (shadow_of FB+i) with (shadow_of FB+52+(i-52)) by lia. apply b;lia.
  - replace (shadow_of FB+i) with (shadow_of FB+55+(i-55)) by lia. apply c;lia.
Qed.

Definition cells_win FB a := FB+416 <= a < FB+420 \/ FB+432 <= a < FB+436.

Section Frame.
Context {rc:runConstT}.

Lemma after resv b F FB R R' d d' s s' m m' c c' sv hw p q p' q' W :
  Q.ctx09 resv F FB sv -> DriverAstrDeflateParamsScopeAU.state b F FB R d s m c sv hw p q ->
  fpA F R' -> MemInvAc LR HP AI (arm_ctxA F FB) R' d' s' m' c' ->
  presFA AI (arm_ctxA F FB) W m m' ->
  (forall a,FB<=a<FB+1024 -> W a -> cells_win FB a) ->
  (forall a,ac_s1 F <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)) ->
  rw_cells psegsAUS m' (FB+416) [C4 p'] -> rw_cells psegsAUS m' (FB+432) [C4 q'] ->
  DriverAstrDeflateParamsScopeAU.state b F FB R' d' s' m' c' sv hw p' q'.
Proof.
  intros (ok & top & fake & len & reserve) (fp & inv & ((lo & mid & realframe) & hn) & rest & (gap & _ & g & _) & sh)
     fp' inv' pr changes stack xp xq.
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F FB R d s m c inv) as aligned.
  assert (infk:In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (left;reflexivity).
  assert (realframe':dframeA F FB lo mid sv m').
  { unfold dframeA in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact realframe|].
    pose proof (rw_cells_bound _ _ _ _ realframe). intros a ha;apply stack;lia. }
  assert (hn':rw_cells psegsAUS m' (ac_s1 F+112) [C8 hw]).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact hn|].
    pose proof (rw_cells_bound _ _ _ _ hn). intros a ha;apply stack;lia. }
  refine (conj fp' (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid realframe')) hn') (conj _ (conj _ _))))).
  - eapply (K.dfk_rest2A_presA AI (arm_ctxA F FB) FB 416 20 52 3 m m' W);
      [exact rest|exact pr|exact infk|exact fake|exact aligned|exact P.span_ok|lia|lia|].
    unfold SAU_DS_FKN. intros a ha outside hit. specialize (changes a ltac:(lia) hit);unfold cells_win in changes;lia.
  - exists gap;split;[exact xp|]. split;[|exact xq].
    eapply DriverAstrPrimeCalleeFrameAU.fake_cells;[lia|cbn;lia|exact g|exact pr|]. cbn. intros a ha hit;specialize (changes a ltac:(lia) hit);unfold cells_win in changes;lia.
  - apply P.sh_cells. apply P.sh_cells in sh.
    eapply (K.slot_shpresA AI (arm_ctxA F FB) FB 52 (P.shadow b) m m' W);
      [exact sh|exact pr|exact infk|exact fake|exact aligned|lia|cbn;lia|].
    cbn. intros i hi. exists (FB+8*(52+i)+7);split;[lia|]. intro hit.
    change (0<=i<3) in hi; specialize (changes (FB+8*(52+i)+7) ltac:(lia) hit); unfold cells_win in changes;lia.
Qed.


Variable resv:list (Z*Z).
#[local] Abbreviation ctx09 := (Q.ctx09 resv).
#[local] Abbreviation IN09 := DriverAstrDeflateParamsScopeAU.frame.
#[local] Abbreviation room09 := Q.room09.
#[local] Abbreviation in_post09 := (Q.in_post09 AI IN09).
#[local] Abbreviation dpend14 := deflatePending14_m.
Lemma run F FB R d0 d s m c sv hw p q slot z ds hn pv rcw ret prc pend bits
   t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  ctx09 F FB sv -> IN09 F FB R d s m c sv hw p q -> room09 d0 21 d ->
  (slot<16)%N -> nthN slot (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} ->
  nthN slot (pws c) 0=pv -> bv_unsigned (wz ret) mod 2=0 -> 0<=ret<2^64 -> frm0 fc -> dpend14 ds=(prc,pend,bits) ->
  evtFA psegsAUS R
    (fun ms => 0<=pend<2^31 /\ 0<=bits<2^31 /\ exists a0, in_post09 F FB R d0 d s m c sv hw
       (wz pend) (wz bits) rcw ret s6 s7 s8 s9 s10 s11 a0 ms /\
      munch [(FB+416,FB+420);(FB+432,FB+436);(ac_lo F,ac_s1 F)] m (ms_mem ms) /\ wmono psegsAUS m (ms_mem ms))
    (MS (arm_regsSAU F FB rcw (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB+416))
       (wz (FB+432)) a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_deflatePending) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx old room small at_slot ptr even bounds f0 model.
  pose proof old as (fp & inv & h & rest & (gap & xp & xg & xq) & sx & pad & sy).
  pose proof ctx as (ok & top & fake & len & reserved).
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F FB R d s m c inv) as aligned.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & _).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PrimeSlotA.pending _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) inv)) small at_slot model) as (pr_ok & pbound & bbound).
  destruct h as ((lo & mid & realframe) & hncell).
  pose proof (ALS.arm_slot_numA FB fake) as (fblo & fbhi & _).
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (la & lbl & er & opened).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c la lbl er ok opened)) as separate.
  rewrite <-ptr. unfold arm_regsSAU; eapply ExecF.evtF_mono.
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrDeflateQueryCallsAU.pending (arm_ctxA F FB) FB R d s m c (CB 96 lo::C8 (wz FB)::CB 16 mid::map C8 sv) slot z ds hn (FB+416) (FB+432) p q);
      [exact site|exact top|exact fp|exact inv|left;reflexivity|Z.div_mod_to_equations;lia|exact separate|exact realframe|
       |exact small|exact at_slot| | | | | | |left;lia|exact xp|exact xq| | | |exact even|exact f0].
    - clear -len. do 13 (destruct sv as [|? sv];[discriminate len|]);destruct sv;[vm_compute;congruence|discriminate len].
    - unfold SAU_DS_LOC;lia.
    - unfold SAU_DS_FKN;lia.
    - unfold SAU_DS_LOC;lia.
    - unfold SAU_DS_FKN;lia.
    - Z.div_mod_to_equations;lia.
    - Z.div_mod_to_equations;lia.
    - apply ALS.shz_scope4A;[exact aligned|reflexivity|lia|lia|exact sx].
    - apply ALS.shz_scope4A;[exact aligned|reflexivity|lia|lia|exact sy].
    - apply (shadow_writable FB m P.open_byte aligned rest);exact (conj sx (conj pad sy)). }
  intros ms hpost;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflatePending_siteOSAU.dpd_postSAU in hpost;rewrite model in hpost.
  destruct hpost as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fc' & m' & -> & f0' & rr & pr & br & inv' & wp & wb & kept & writes & wm & frame1).
  rewrite pr_ok in wp,wb. change (rw_cells psegsAUS m' (FB+416) [C4 (wz pend)]) in wp.
  change (rw_cells psegsAUS m' (FB+432) [C4 (wz bits)]) in wb.
  split;[exact pbound|]. split;[exact bbound|]. exists (wz prc). split;[|replace (FB+420) with (FB+416+4) by lia;replace (FB+436) with (FB+432+4) by lia;exact (conj writes wm)]. exists fc',m'. split.
  { unfold Q.ret09. rewrite (MState.ret_pc_even ret) by (first [exact bounds|rewrite unsigned_lit in even by lia;exact even|lia]).
    do 16 eexists;reflexivity. }
  split;[exact f0'|]. split.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact kept]. intros a ha;left;change (FB+32<=a<FB+864). cbv beta in ha;lia.
  - split;[|exact room]. eapply (after resv);[exact ctx|exact old|exact fp|exact inv'|exact kept| | |exact wp|exact wb].
    + intros a ha changed;unfold cells_win;cbv beta in changed;lia.
    + intros a ha;apply writes. cbn [outside fst snd]. unfold Mem.wa. rewrite unsigned_lit by (pose proof (@ATOP_lo rc);pose proof ok as (_ & ? & ? & _);unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
      pose proof (ALS.slot_bandsA FB fake) as (_ & hi & _). pose proof ok as (_ & floor_lo & floor & _).
      unfold SAU_DS_FRAME,ARM_STACK_A in *;change (~(FB+416<=a<FB+416+4) /\ ~(FB+432<=a<FB+432+4) /\ ~(ac_lo F<=a<ac_s1 F) /\ True);intuition lia.
Qed.


Definition params_return := (AddrAUS.f_dsl_step+0x1050)%Z.
Definition pending_return := (AddrAUS.f_dsl_step+0x106c)%Z.

Theorem from_params F FB R d0 d s m c sv hw p q idx z ds hn pv rcval level capacity strat prc pend bits fc ms :
  ctx09 F FB sv -> IN09 F FB R d s m c sv hw p q -> room09 d0 21 d ->
  (idx<16)%N -> nthN idx (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} ->
  nthN idx (pws c) 0=pv -> frm0 fc -> dpend14 ds=(prc,pend,bits) ->
  rw_cells psegsAUS m (ac_s1 F+48) [C8 (wz (FB+432))] ->
  Q.ret09 F FB (wz (FB+416)) params_return (wz rcval) (wz pv) (wz (FB+416)) (wz (FB+432))
    (wz level) (wz capacity) (wz strat) fc m ms ->
  evtFA psegsAUS R (fun last => 0<=pend<2^31 /\ 0<=bits<2^31 /\ exists a0,
    in_post09 F FB R d0 d s m c sv hw (wz pend) (wz bits) (wz (FB+432)) pending_return
      (wz pv) (wz rcval) (wz (FB+416)) (wz level) (wz capacity) (wz strat) a0 last /\
    munch [(FB+416,FB+420);(FB+432,FB+436);(ac_lo F,ac_s1 F)] m (ms_mem last) /\ wmono psegsAUS m (ms_mem last)) ms.
Proof.
  intros ctx old room small held ptr f0 model saved
    (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->).
  pose proof old as (fp & inv & _).
  pose proof ctx as (ok & top & _). pose proof ok as (_ & floor & depth & bound & _ & _ & _ & ceiling & _).
  unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in depth.
  pose proof (B.hn_num13 resv F FB sv ctx) as (spos & shi & salign).
  assert (r48:rng R (ac_s1 F+48) 8).
  { destruct fp as (stk & _). pose proof (@ATOP_lo rc). unfold ATOP_MIN in *. eapply ExecF.rng_sub';[exact stk|lia]. }
  pose proof (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ inv) as mi.
  unfold arm_regsSAU,params_return. do 7 zstep.
  eapply (run F FB R d0 d s m c sv hw p q idx z ds hn pv (wz (FB+432)) pending_return prc pend bits);
    first [exact ctx|exact old|exact room|exact small|exact held|exact ptr|exact f0|exact model|vm_compute;intuition congruence].
Qed.
End Frame.
