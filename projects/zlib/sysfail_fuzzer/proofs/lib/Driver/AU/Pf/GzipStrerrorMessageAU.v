(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStrErrCalleeP GzCallP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU AddrAUS DAUSImg GzCallInstSAU GzOpenSAU RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RoBytes6a GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipErrorCasesAU GzErrMsgRo2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation image := DAUSImg.psegsAUS.

Lemma message {rc : runConstT} RNG m LB LBL FK sp tp d p g ptr e aclient :
  mem_inv image m -> ArmStmtSAU.glob_shzSAU m ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
  (forall x, GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x -> AddrAUS.img_hi <= x) ->
  AddrAUS.d_errmsgstr <= bv_unsigned ptr ->
  bv_unsigned ptr + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr ->
  bytes_at image m (bv_unsigned ptr) (map (Z_to_bv 8) (StrError.strerror_m e ++ [0])) ->
  GzipErrorCasesAU.gzerr_msg_okA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    aclient (fun _ _ => True) RNG m LB LBL FK sp tp d p g ptr (Some (StrError.strerror_m e)).
Proof.
  intros inv (globals & statics & _) img shadows outside low high bytes.
  destruct statics as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & table).
  assert (clean : shz image m (bv_unsigned ptr) (Z.of_nat (length (StrError.strerror_m e)) + 1)).
  { apply shz0_shz; [exact (proj1 (bv_unsigned_in_range _ ptr))|lia|].
    eapply (ShadowKitA.shz0_sub image m AddrAUS.d_errmsgstr AddrAUS.dz_errmsgstr); first [exact table|lia]. }
  set (a := bv_unsigned ptr) in *. set (s := StrError.strerror_m e) in *.
  pose proof (GzErrMsgRo2A.gem_strerr_msgA m a s globals low high) as (where_ & window).
  pose proof where_ as (first_byte & last_byte).
  set (n := Z.of_nat (length s)) in *.
  assert (len : 0 <= n) by (unfold n; lia).
  pose proof (@ATOP_lo rc).
  assert (seg : 0 < AddrAUS.img_lo /\ AddrAUS.seg1_lo + 8 <= AddrAUS.img_hi /\ AddrAUS.img_hi < SHB) by
    (repeat split; first [apply Z.leb_le|apply Z.ltb_lt]; reflexivity).
  destruct (RoBytes6a.bytes_at_img m 7 (a+n+1) inv ltac:(change (AddrAUS.img_lo <= a+n+1); lia)
    ltac:(change (a+n+1+7 <= AddrAUS.seg1_hi); lia)) as (slack & padded & size).
  destruct (RoLitSAU.strerror_ro_lit e a m inv low high bytes) as (ro & _ & nonul).
  unfold GzipErrorCasesAU.gzerr_msg_okA. fold a s n.
  split; [exact (conj bytes (conj nonul I))|]. split; [lia|]. split; [unfold SHB in seg; lia|].
  split; [exact (GzStrErrCalleeP.strerror_m_len e)|]. exists slack.
  rewrite size. change (Z.of_nat 7) with 7. fold n.
  split; [split; [exact padded|rewrite size; change ((-(a+n+1)) mod 8 <= 7); pose proof (Z.mod_pos_bound (-(a+n+1)) 8 ltac:(lia)); lia]|].
  split; [intros x hx; right; apply ro; fold s n; lia|].
  split.
  - split; [exact clean|]. split; [left; lia|]. split; [eapply rng_sub; [exact img|lia|lia]|].
    unfold nshz,shadow_of in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2^3) with 8 in *.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    eapply rng_sub; [exact shadows|Z.div_mod_to_equations; lia|Z.div_mod_to_equations; lia].
  - split; [exact where_|]. split; [exact window|]. split.
    + intros x hx changed. specialize (outside x changed). lia.
    + unfold SHB in seg. lia.
Qed.
