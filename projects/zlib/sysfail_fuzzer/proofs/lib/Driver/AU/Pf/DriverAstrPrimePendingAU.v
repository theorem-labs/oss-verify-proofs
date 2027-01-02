(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateQueryCallsAU DriverAstrPrimeCalleeFrameAU DriverAstrPrimeScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU PrimeWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflatePrimeBodyA PrimeSlotA DriverAstrPrimeScopeAU DriverAstrPrimeCalleeFrameAU PairCellsA
  PrimePendingCellsA DeflateQueryCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflatePending_siteOSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateApi2 DeflateState ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := DeflatePrimeBodyA.
Module Frames := DriverAstrPrimeCalleeFrameAU.
Module ALS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Section Pending.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation ctx09 := (Q.ctx09 resv).
#[local] Abbreviation IN09 := DriverAstrPrimeScopeAU.frame.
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
  evtFA psegsAUS R
    (fun ms => 0<=pend<2^31 /\ 0<=bits<2^31 /\ exists a0, in_post09 F FB R d0 d s m c sv hw
       (wz pend) (wz bits) rcw ret s6 s7 s8 s9 s10 s11 a0 ms)
    (MS (arm_regsSAU F FB rcw (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB+464))
       (wz (FB+480)) a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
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
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrDeflateQueryCallsAU.pending (arm_ctxA F FB) FB R d s m c (CB 96 lo::C8 (wz FB)::CB 16 mid::map C8 sv) slot z ds hn (FB+464) (FB+480) p q);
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
    - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PrimePendingCellsA.shadow_writable FB m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PairCellsA.open_byte aligned rest);exact (conj sx (conj pad sy)). }
  intros ms hpost;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflatePending_siteOSAU.dpd_postSAU in hpost;rewrite model in hpost.
  destruct hpost as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fc' & m' & -> & f0' & rr & pr & br & inv' & wp & wb & kept & writes & wm & frame1).
  rewrite pr_ok in wp,wb. change (rw_cells psegsAUS m' (FB+464) [C4 (wz pend)]) in wp.
  change (rw_cells psegsAUS m' (FB+480) [C4 (wz bits)]) in wb.
  split;[exact pbound|]. split;[exact bbound|]. exists (wz prc),fc',m'. split.
  { unfold Q.ret09. rewrite (MState.ret_pc_even ret) by (first [exact bounds|rewrite unsigned_lit in even by lia;exact even|lia]).
    do 16 eexists;reflexivity. }
  split;[exact f0'|]. split.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact kept]. intros a ha;left;change (FB+32<=a<FB+864). cbv beta in ha;lia.
  - split;[|exact room]. eapply (Frames.after resv);[exact ctx|exact old|exact fp|exact inv'|exact kept| | |exact wp|exact wb].
    + intros a ha changed;unfold Frames.cells_win;cbv beta in changed;lia.
    + intros a ha;apply writes. cbn [outside fst snd]. unfold Mem.wa. rewrite unsigned_lit by (pose proof (@ATOP_lo rc);pose proof ok as (_ & ? & ? & _);unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
      pose proof (ALS.slot_bandsA FB fake) as (_ & hi & _). pose proof ok as (_ & floor_lo & floor & _).
      unfold SAU_DS_FRAME,ARM_STACK_A in *;change (~(FB+464<=a<FB+464+4) /\ ~(FB+480<=a<FB+480+4) /\ ~(ac_lo F<=a<ac_s1 F) /\ True);intuition lia.
Qed.

Lemma first : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (pv prc pend pbits : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx09 F FB sv -> IN09 F FB RNG d s m c sv hw p q -> src09 d c slot hnv z ds pv hw -> room09 d0 21 d -> frm0 fc ->
    dpend14 ds = (prc, pend, pbits) ->
    evtFA psegsAUS RNG
      (fun ms' => 0 <= pend < 2^31 /\ 0 <= pbits < 2^31
                  /\ exists a0 : word,
                       in_post09 F FB RNG d0 (hs09 d slot z ds hnv) s m c sv hw (wz pend) (wz pbits) (wz 2) SA9_RET_PEND
                         s6 s7 s8 s9 s10 s11 a0 ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SA9_RET_PEND) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB + 464))
             (wz (FB + 480)) a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_deflatePending) fc None m (seg_rom psegsAUS)).
Proof.
  intros until fc. intros ctx old src room f0 model. destruct src as (_ & _ & small & _ & at_slot & ptr).
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PrimeSlotA.refile _ _ _ _ _ at_slot).
  eapply run;[exact ctx|exact old|exact room|exact small|exact at_slot|exact ptr|vm_compute;reflexivity|vm_compute;intuition congruence|exact f0|exact model].
Qed.

Lemma second : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word) (slot : N) (n : Z) (z : zstrm) (ds : deflate_state) (pv : Z) (rcw : word)
      (prc pend pbits : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx09 F FB sv -> IN09 F FB RNG (hs09 d slot z ds n) s m c sv hw p q -> room09 d0 21 (hs09 d slot z ds n) ->
    nthN slot (pws c) 0 = pv -> (slot < 16)%N -> frm0 fc -> dpend14 ds = (prc, pend, pbits) ->
    evtFA psegsAUS RNG
      (fun ms' => 0 <= pend < 2^31 /\ 0 <= pbits < 2^31
                  /\ exists a0 : word,
                       in_post09 F FB RNG d0 (hs09 d slot z ds n) s m c sv hw (wz pend) (wz pbits) rcw SA9_RET_PEND2
                         s6 s7 s8 s9 s10 s11 a0 ms')
      (MS (arm_regsSAU F FB rcw (wz SA9_RET_PEND2) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB + 464))
             (wz (FB + 480)) a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_deflatePending) fc None m (seg_rom psegsAUS)).
Proof.
  intros until fc. intros ctx old room ptr small f0 model. pose proof room as (_ & _ & _ & di).
  eapply run;[exact ctx|exact old|exact room|exact small|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PrimeSlotA.member;assumption|exact ptr|vm_compute;reflexivity|vm_compute;intuition congruence|exact f0|exact model].
Qed.
End Pending.
