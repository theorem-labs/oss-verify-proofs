(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A04_walk SA_A04_walk3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA DeflateParamsBoundA DeflateParamsRegionA
  DeflateParamsPendingWritesA DeflateParamsPendingCellsA DeflateParamsScopeA DeflateParamsFrameA PrimeSlotA PrimeUpdateA CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflatePending_siteSA deflatePending_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ArmFrameKitSA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdPendingA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflateParamsBodyA.
Module Site:=deflatePending_siteSA_proof.
Module Cells:=DeflateParamsPendingCellsA.
Module Region:=DeflateParamsRegionA.
Module Frames:=DeflateParamsFrameA.
Section Pending.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation ctx04 := (Q.ctx04 resv).
#[local] Abbreviation OPB04 := DeflateParamsBoundA.bounded.
#[local] Abbreviation room04 := Q.room04.
#[local] Abbreviation held04 := Q.held04.
#[local] Abbreviation ret04 := Q.ret04.
#[local] Abbreviation evtF := ExecF.evtF.
Theorem pending : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (outl : list Z) (w40 w56 rcw : word) (k hn rcp pend bits : Z)
      (z : zstrm) (ds : deflate_state)
      (t0 t1 t2 a3 a4 a5 a6 a7 s7 s9 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx04 F FB sv -> OPB04 F FB RNG d s m sv hw slot pv so oc outl w40 w56 (wz 0) (wz 0) -> room04 d0 k d ->
    held04 d slot z ds hn -> DeflateApi2.deflatePending14_m ds = (rcp, pend, bits) -> frm0 fc ->
    evtF psegsAS RNG
      (fun ms' => exists (a0 : word) (fc' : bv 32) (m' : mem),
         ret04 F FB rcw SA4_RET_PEND a0 (wz pv) s7 (wz (FB + 432)) s9 (wz (FB + 416)) s11 fc' m' ms'
         /\ frm0 fc' /\ 0 <= pend < 2 ^ 32 /\ - 2 ^ 31 <= bits < 2 ^ 31
         /\ OPB04 F FB RNG d s m' sv hw slot pv so oc outl w40 w56 (wz pend) (wz bits)
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ 0 <= FB /\ FB + 864 <= 2 ^ 47 /\ FB mod 8 = 0 /\ mem_inv psegsAS m'
         /\ rw_cells psegsAS m' (FB + 416) [C4 (wz pend)] /\ rw_cells psegsAS m' (FB + 432) [C4 (wz bits)]
         /\ rng RNG (FB + 416) 4 /\ rng RNG (FB + 432) 4)
      (MS (arm_regsSA F FB rcw (wz SA4_RET_PEND) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz (FB + 416))
             (wz (FB + 432)) a3 a4 a5 a6 a7 (wz pv) s7 (wz (FB + 432)) s9 (wz (FB + 416)) s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_deflatePending) fc None m (seg_rom psegsAS)).
Proof.
  intros F FB R d0 d s m sv hw slot pv so oc outl w40 w56 rcw k hn rcp pend bits z ds
    t0 t1 t2 a3 a4 a5 a6 a7 s7 s9 s11 t3 t4 t5 t6 fr fc ctx
    (c & z0 & ds0 & n & old & held0 & ptr & out & gc & cap & size & curs & bytes & saved & typed) room held model f0.
  pose proof held as (small & at_slot). pose proof ctx as (ok & top & fake & len & reserve).
  pose proof old as (fp & inv & _ & rest & (gap & xp & _ & xq) & sx & _ & sy).
  pose proof (FrameAlignment.A.arm_frame_aligned LR HP F FB R d s m c inv) as aligned.
  pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
  destruct (PrimeUpdateA.stack F ok top) as (space & sp16 & depth).
  destruct (PrimeSlotA.pending _ _ _ _ _ _ _ _ _ _ _ _ _ inv small at_slot model) as (rc_ok & pbound & bbound).
  pose proof (Cells.cell resv F FB R d s m c sv hw (wz 0) (wz 0) 416 (wz 0) ctx old ltac:(lia) eq_refl xp sx)
    as (pr & p4 & psz & paw & prg & pwr & _).
  pose proof (Cells.cell resv F FB R d s m c sv hw (wz 0) (wz 0) 432 (wz 0) ctx old ltac:(lia) eq_refl xq sy)
    as (br & b4 & bsz & baw & brg & bwr & _).
  pose proof (Site.cell_sliceA4 R m (FB+416) p4 psz paw prg pwr) as pslice.
  pose proof (Site.cell_sliceA4 R m (FB+432) b4 bsz baw brg bwr) as bslice.
  assert (fake_at: true=true -> In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB)) /\ FB mod 32=0 /\ FB<>ac_fr (arm_ctxA F FB)).
  { intros _. split;[left;reflexivity|]. split;[Z.div_mod_to_equations;lia|].
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (la & lb & er & opened).
    exact (proj1 (ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c la lb er ok opened)). }
  assert (even:bv_unsigned (wz SA4_RET_PEND) mod 2=0) by (vm_compute;reflexivity).
  unfold arm_regsSA. eapply ExecF.evtF_mono.
  { rewrite <-ptr. eapply (DeflateParamsPendingWritesA.pending_writes _ _ _ _ _ _ _ HP AI
      ZdPendingA2.deflatePending_stmtA_ok ltac:(intros;reflexivity) LibRepFullA.lib_lawsA_full
      ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
      (arm_ctxA F FB) true FB R (ac_s1 F) (FB+416) (FB+432) d s m c slot z ds hn (wz 0) (wz 0));
      [exact site|exact fp|exact inv|exact space|exact sp16|exact depth|exact small|exact at_slot|exact fake_at|
       left;split;[reflexivity|unfold SA_DS_LOC,SA_DS_FKN;lia]|
       left;split;[reflexivity|unfold SA_DS_LOC,SA_DS_FKN;lia]|
       exact pr|exact br|exact p4|exact b4|exact pslice|exact bslice|left;lia|exact even|exact f0]. }
  intros ms (post & mu). unfold deflatePending_siteSA.dpd_postSA in post;rewrite model in post.
  destruct post as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fc' & m' & -> & f0' &
    rr & prange & brange & inv' & wp & wb & kept & wm & same).
  rewrite rc_ok in wp,wb. change (rw_cells psegsAS m' (FB+416) [C4 (wz pend)]) in wp.
  change (rw_cells psegsAS m' (FB+432) [C4 (wz bits)]) in wb.
  pose proof (ArmLocalKitSA.slot_bandsA FB fake) as (_ & fbtop & _).
  assert (stack:forall a,ac_s1 F<=a<2^64 -> m' (Mem.wa a)=m (Mem.wa a)).
  { intros a ha. apply same;[exact ha|]. pose proof ok as (_ & floor & depth' & _). unfold SA_DS_FRAME,ARM_STACK_A in *;lia. }
  pose proof (Frames.after resv _ F FB R R d d s s m m' c c sv hw (wz 0) (wz 0) (wz pend) (wz bits) _ ctx old fp inv' kept
    ltac:(intros a ha hit;unfold Frames.cells_win;cbv beta in hit;lia) stack wp wb) as new.
  assert (limit:Z.of_N oc<=16384).
  { change (oc<=16384)%N in cap;lia. }
  pose proof (Region.pending_region resv F FB R d s m c sv slot z ds hn pv so outl ctx inv held ptr (conj out gc) ltac:(lia)) as range.
  replace (FB+416+4) with (FB+420) in mu by lia. replace (FB+432+4) with (FB+436) in mu by lia.
  change (munch (Region.pendingW F FB) m m') in mu.
  destruct (Region.fields _ F m m' pv so oc outl w40 w56 range mu wm stack gc curs bytes saved) as (gc' & curs' & bytes' & saved').
  exists (wz rcp),fc',m'. split.
  - unfold Q.ret04. rewrite (MState.ret_pc_even SA4_RET_PEND) by (vm_compute;intuition congruence). rewrite ?ptr;do 16 eexists;reflexivity.
  - split;[exact f0'|]. split;[exact prange|]. split;[exact brange|]. split.
    + exists c,z,ds,hn. exact (conj new (conj held (conj ptr (conj out (conj gc' (conj cap (conj size (conj curs' (conj bytes' (conj saved' typed)))))))))).
    + split;[eapply ArmFrameKitSA.presFA_weakenSA;[|exact kept];intros a h;left;change (FB+32<=a<FB+864);cbv beta in h;lia|].
      pose proof (DeflateParamsScopeA.bounds FB fake) as (fb0 & fb1 & _). split;[exact fb0|]. split;[exact fb1|].
      split;[Z.div_mod_to_equations;lia|]. split;[exact (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ inv')|].
      exact (conj wp (conj wb (conj prg brg))).
Qed.
End Pending.
