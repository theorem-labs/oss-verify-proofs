(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A09_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflatePrimeBodyA PrimeSlotA DefQueryScopeA DefQueryCalleeFrameA
  DefQueryPendingCellsA PrimeUpdateA DeflatePendingCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflatePending_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateApi2 DeflateState ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := DeflatePrimeBodyA.
Module Frames := DefQueryCalleeFrameA.
Module ALS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.
Section Pending.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation ctx09 := (Q.ctx09 resv).
#[local] Abbreviation IN09 := DefQueryScopeA.frame.
#[local] Abbreviation room09 := Q.room09.
#[local] Abbreviation hs09 := Q.hs09.
#[local] Abbreviation in_post09 := (Q.in_post09 AI IN09).
#[local] Abbreviation src09 := Q.src09.
#[local] Abbreviation dpend14 := deflatePending14_m.

Lemma run F FB R d0 d s m c sv hw p q slot z ds hn pv rcw ret prc pend bits
   t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  ctx09 F FB sv -> IN09 F FB R d s m c sv hw p q -> room09 d0 21 d ->
  (slot<16)%N -> nthN slot (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} ->
  nthN slot (pws c) 0=pv -> bv_unsigned (wz ret) mod 2=0 -> 0<=ret<2^64 -> frm0 fc -> dpend14 ds=(prc,pend,bits) ->
  evtFA psegsAS R
    (fun ms => 0<=pend<2^31 /\ 0<=bits<2^31 /\ in_post09 F FB R d0 d s m c sv hw
       (wz pend) (wz bits) rcw ret s6 s7 s8 s9 s10 s11 (wz prc) ms)
    (MS (arm_regsSA F FB rcw (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB+496))
       (wz (FB+512)) a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAS.f_deflatePending) fc None m (seg_rom psegsAS)).
Proof.
  intros ctx old room small at_slot ptr even bounds f0 model.
  pose proof old as (fp & inv & h & rest & (gap & xp & xg & xq) & sx & pad & sy).
  pose proof ctx as (ok & top & fake & len & reserved).
  pose proof (FrameAlignment.A.arm_frame_aligned LR HP F FB R d s m c inv) as aligned.
  pose proof (ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & _).
  destruct (PrimeUpdateA.stack F ok top) as (space & sp16 & depth).
  destruct (PrimeSlotA.pending _ _ _ _ _ _ _ _ _ _ _ _ _ inv small at_slot model) as (pr_ok & pbound & bbound).
  assert (loc:deflatePending_siteSA.dpd_locSA (arm_ctxA F FB) (ac_s1 F) (FB+496) (FB+512)).
  { left;exists FB;split;[left;reflexivity|]. split;[Z.div_mod_to_equations;lia|]. split.
    - destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (la & lbl & er & opened).
      exact (proj1 (ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c la lbl er ok opened)).
    - split;left;unfold SA_DS_LOC,SA_DS_FKN;lia. }
  rewrite <-ptr. unfold arm_regsSA; eapply ExecF.evtF_mono.
  { eapply (DeflatePendingCallA.pending (arm_ctxA F FB) R (ac_s1 F) (FB+496) (FB+512) d s m c slot z ds hn p q);
      [exact site|exact fp|exact inv|exact space|exact sp16|exact depth|exact small|exact at_slot| | |exact loc|left;lia|exact even|exact f0].
    - eapply (DefQueryPendingCellsA.cell resv F FB R d s m c sv hw p q 496 p);[exact ctx|exact old|lia|reflexivity|exact xp|exact sx].
    - eapply (DefQueryPendingCellsA.cell resv F FB R d s m c sv hw p q 512 q);[exact ctx|exact old|lia|reflexivity|exact xq|exact sy]. }
  intros ms hpost;unfold deflatePending_siteSA.dpd_postSA in hpost;rewrite model in hpost.
  destruct hpost as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fc' & m' & -> & f0' & rr & pr & br & inv' & wp & wb & kept & wm & same).
  rewrite pr_ok in wp,wb. change (rw_cells psegsAS m' (FB+496) [C4 (wz pend)]) in wp.
  change (rw_cells psegsAS m' (FB+512) [C4 (wz bits)]) in wb.
  split;[exact pbound|]. split;[exact bbound|]. exists fc',m'. split.
  { unfold Q.ret09. rewrite (MState.ret_pc_even ret) by (first [exact bounds|rewrite unsigned_lit in even by lia;exact even|lia]).
    do 16 eexists;reflexivity. }
  split;[exact f0'|]. split.
  - eapply ArmFrameKitSA.presFA_weakenSA;[|exact kept]. intros a ha;left;change (FB+32<=a<FB+864). cbv beta in ha;lia.
  - split;[|exact room]. eapply (Frames.after resv);[exact ctx|exact old|exact fp|exact inv'|exact kept| | |exact wp|exact wb].
    + intros a ha changed;unfold Frames.cells_win;cbv beta in changed;lia.
    + intros a ha;apply same;[exact ha|].
      pose proof (ALS.slot_bandsA FB fake) as (_ & hi & _). pose proof ok as (_ & lo & floor & _).
      unfold SA_DS_FRAME,ARM_STACK_A in *;lia.
Qed.

End Pending.
