(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateAllocationAU DriverAstrRetainedPendingAU
  InflatePushKeepFrameA InflateBackAccessA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepAP ArmNoteRetStmtSA ArmNoteRetSA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepFrameA.
Module Region := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackAccessA.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Section Output.
Context {rc:runConstT}.
Local Notation view bs q := (DriverAstrRetainedPendingAU.view bs q).
Lemma payload F R d s m c la lb er bs q :
  Inv.MemInvAo (view bs q) HP AI F R d s m c la lb er -> 0<zlength bs ->
  bytes_at psegsAUS m q (to_bytes bs) /\ 0<q /\ q+zlength bs<=ATOP /\
  shz psegsAUS m q (zlength bs) /\ ExecF.rng R q (zlength bs) /\ ExecF.rng R (shadow_of q) (Z.of_nat (nshz q (zlength bs))).
Proof.
  intros (_ & _ & _ & _ & _ & heap & (tab & fixed & (blk & member & addr & size) & data & _) & _) pos.
  assert (present:In blk (ac_lb F++la++lb)).
  { apply in_or_app;right;apply in_or_app;left. apply Inv.In_lib_arenaA. now apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.pay_arenaA_sub. }
  destruct blk as [[p a] k]. cbn [ab3_size ab3_addr fst snd] in addr,size.
  pose proof (Inv.In_LBa_l F la lb (p,a,k) present) as block.
  destruct (Region.access (ac_L F) R (psa_m s) (Inv.LBa F la lb) m p a k q (zlength bs)
      heap block ltac:(lia) ltac:(lia) pos) as ((clean & _ & _ & floor & _ & rng & srng & _) & _ & below).
  assert (positive:0<Region.D.img_hi) by (apply Z.ltb_lt;reflexivity).
  split;[exact data|]. split;[exact (Z.lt_le_trans _ _ _ positive floor)|].
  split;[clear -below addr size;lia|exact (conj clean (conj rng srng))].
Qed.

Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (sv:list word) (R:ExecF.footprint) (d:DS) (m:mem) (c:vmc)
    (lo mid:list byte) (bs:list Z) (q ret:Z) (rcw s6 s7 s8 s9 s10 s11:word).
Local Notation G := (arm_ctxA F FB).
Local Notation sp := (ac_s1 F).
Definition post (r:unit*DS) sx rx ms :=
 exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) fr fc mx cx,
  ms=MS (arm_regsSAU F FB rcw (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (wz ret) fc None mx (seg_rom psegsAUS) /\ frm0 fc /\ fpA F rx /\ MemInvAc (view bs q) HP AI G rx (snd r) sx mx cx /\
    dframeA F FB lo mid sv mx /\ dfkA FB mx /\ presFA AI G (winArmSAU F FB) m mx /\
    rw_cells psegsAUS mx (sp+40) [C8 (wz q)] /\ ArmKitPA.mfSA 1 d (snd r) /\ dinv (snd r).
Lemma resume line u dx sx rx ms :
  MutateAllocationAU.C.ctx23 resv F FB sv -> fpA F R -> dframeA F FB lo mid sv m -> dfkA FB m ->
  rw_cells psegsAUS m (sp+40) [C8 (wz q)] -> dinv d -> d_out_bytes d+239<2^63 -> 0<=zlength line<=239 ->
  ret_pc (wz ret)=wz ret -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R rx ->
  Note.note_postA (view bs q) HP AI G d c line m sp (wz ret) (wz (ac_sp F)) (wz sp) (wz FB) (wz (shadow_of FB)) (wz FB)
     rcw s6 s7 s8 s9 s10 s11 (u,dx) sx rx ms -> post (u,dx) sx rx ms.
Proof.
  intros ctx fp df fake slot di budget length even growth raw.
  pose proof ctx as (ok & top & block & count & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.arm_note_retSA (view bs q) HP AI) as native.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetStmtSA.arm_note_ret_stmtSA in native.
  destruct (native F FB R rx d c line m lo mid sv (wz ret) (wz (ac_sp F)) (wz sp) (wz FB) (wz (shadow_of FB)) (wz FB) rcw s6 s7 s8 s9 s10 s11 (u,dx) sx ms ok top block fp growth count df fake raw)
    as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr & fc & mx & regs & round & effect & closed & frame & shadow & pres & fpx).
  pose proof raw as (v0 & v1 & v2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & v3 & v4 & v5 & v6 & frr & fcc & mm & eqms & _ & _ & _ & _ & mu & wm & _).
  assert (same:mm=mx) by (rewrite regs in eqms;exact (eq_sym (f_equal ms_mem eqms))). subst mm.
  cbn [fst snd] in effect,closed|-*. rewrite even in regs.
  exists u0,u1,u2,b0,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,fr,fc,mx; eexists.
  split;[exact regs|]. split;[exact round|]. split;[exact fpx|]. split;[exact closed|]. split;[exact frame|]. split;[exact shadow|]. split;[exact pres|].
  split.
  - apply (Frame.keep_above resv F FB sv m mx ctx mu wm);[lia|unfold SAU_DS_FRAME in top;cbn;lia|exact slot].
  - rewrite effect. pose proof (vw_cur _ (di_wf _ di)). split.
    + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.mf_vnoteA;lia.
    + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.dinv_vnoteA;[lia|exact budget|exact di].
Qed.
End Output.
