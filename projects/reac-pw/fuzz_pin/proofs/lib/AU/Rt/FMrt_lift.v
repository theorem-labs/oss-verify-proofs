(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from proofs/jsoncons/fuzz_ubjson_encoder/lib/S8/AsanAcct.v, with its module paths and module names changed; 403 of its 523 lines of code are new or changed and 1138 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/libreac/fuzz_boxreg/lib/A/FMbz_clean.v, with its module paths and module names changed; 344 of its 386 lines of code are new or changed and 481 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-10: lib/A/HPgWrapNcmp.v's hd_strncmp_core (itself reac-pw/fuzz_pin's
   lib/A/PPgWrapNcmp.v pin_strncmp_core) re-run with the caller's frame hole of lib/A/HPgHole.v
   (ecall_preH in, the hole post out), as lib/A/Rt/FMrt_lift.v rt_post_roU_win re-runs rt_post_ro_win with
   lib/A/Rt/FMupoison.v ARU_frame: hd_rt_post_roH_win is rt_post_roU_win with HPgHole.ARH_frame in place of
   ARU_frame; the walk's premises that AR gives (the stack window, the runtime cells, the read-only views) are read
   off AR of the unpoisoned memory and carried to the memory itself, which agrees with it off the hole; the rest
   is pin's proof. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/reac-pw/fuzz_headamp/lib/A/HPgWrapNcmpH.v, with its module paths and module names changed; 180 of its 234 lines of code are new or changed and 332 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-10: proofs/libreac/fuzz_boxreg/lib/A/FMrt_lift.v; module paths changed (boxreg's lib.Lib modules as pin's lib.Lib modules); moved from lib/A/FMrt_lift.v to lib/A/Rt/FMrt_lift.v, and the Requires of the moved files follow; the comments are boxreg's, verbatim, and name fuzz_boxreg.asan's addresses. *)
(* fm's runtime contracts in the donor's form, the generic half (RtStr lane).
   - A walk proved over the machine state alone (lib/Lib `evt`, its registers written `mkR ...`) is
     read at a donor call site (`SRr` from `cfg_at`, YG0d.v:214): the register map is moved with
     lib/Lib/RegisterBridge.v (canonical_contract_transport), and each step of the walk is a step of
     the donor's `msteps`, which `SRr_msteps` (YA0n.v:150) lifts.
   - A walk that returns to ra with the callee-saved registers kept and changes nothing but a window
     of K <= STK bytes below sp gives the donor-form post `rt_post_ro` (FMH_Rt.v:88); AR is kept by
     the donor's frame law (al_frame, YG0d.v:440), as cgif_file A/AE2j.v:142 keeps it.  Inside fm's
     user-poison window the same walk gives `rt_post_roU` (FMH_Rt.v:96), ARU kept by
     FMupoison.ARU_frame.
   - A body walk of lib/A/Bz (its own copy of `evt`) is read the same way (srr_of_canon_bz). *)
(* Modified by Theorem Labs, 2026-10: the asan-ubsan twin of lib/A/Rt/FMrt_lift.v of this library, for reac-pw/fuzz_pin's asan-ubsan image (fuzz_pin.asan-ubsan d6f83d301522) instead of its asan image (fuzz_pin.asan 3e4859aed23f): module paths lib.A -> lib.AU (the core files A<xyz> -> Y<xyz>); no numeral changed (every address numeral checked on the asan-ubsan image); by hand, comments only: fm_wx's comment says what the lemma is (the A comment's note on an old build of another tree no longer applies), and lib/AU/Bz. The comment lines above describe how lib/A/Rt/FMrt_lift.v was made and quote the asan image's values; the code and comments below carry the asan-ubsan values. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2026-12: the library files that moved to the shared proof library are named by their full
   paths there. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.reac_pw.fuzz_pin.lib.Reusable Require Import YK11 YK0s YK15 YK18 YP09 YK04 YK0i YK14 YP03 YA0i YA0n YA0o YG00 YG0a YG01 YG0f YG0v YG0n YG0d YI04 YK06 YM05.

From OSSVerify.Proofs.reac_pw.fuzz_pin.lib.AU Require Import YB1v.
From OSSVerify.Proofs.reac_pw.fuzz_pin.lib Require Import A.Rt.FMupoison.
From OSSVerify.Proofs.reac_pw.fuzz_pin.lib Require Import A.Rt.StrncmpFmh.
Require OSSVerify.Proofs.reac_pw.fuzz_pin.lib.AU.Rt.Img0.
Require OSSVerify.Proofs.reac_pw.fuzz_pin.lib.Lib.Exec.
Require OSSVerify.Proofs.reac_pw.fuzz_pin.lib.Lib.MState.
Require OSSVerify.Proofs.reac_pw.fuzz_pin.lib.Lib.Regs6ss.
Require OSSVerify.Proofs.reac_pw.fuzz_pin.lib.Lib.RegisterBridge.
Require OSSVerify.Proofs.reac_pw.fuzz_pin.lib.A.Bz.Lib.Exec.
Require OSSVerify.Proofs.reac_pw.fuzz_pin.lib.AU.Bz.Lib.ImageA.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".

Module LE := OSSVerify.Proofs.reac_pw.fuzz_pin.lib.Lib.Exec.
Module LMS := OSSVerify.Proofs.reac_pw.fuzz_pin.lib.Lib.MState.
Module R6 := OSSVerify.Proofs.reac_pw.fuzz_pin.lib.Lib.Regs6ss.
Module RB := OSSVerify.Proofs.reac_pw.fuzz_pin.lib.Lib.RegisterBridge.
Module BzE := OSSVerify.Common.A.Bz.Lib.Exec.
Module BzI := OSSVerify.Proofs.reac_pw.fuzz_pin.lib.AU.Bz.Lib.ImageA.

Section l. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.

(* ---- registers ---- *)
Open Scope bv_scope.

(* a register a walk ends with is the register the machine ends with *)
Lemma ms_eqv_getr : forall ms0 ms' (r : bv 5), R6.ms_eqv ms0 ms' -> getr (ms_regs ms') r = getr (ms_regs ms0) r.
Proof.
  intros ms0 ms' r (HR & _). unfold getr. destruct (bv_eqb _ _) eqn:E; [reflexivity|].
  symmetry. apply HR. unfold is_x0. apply Z.eqb_neq. intros H0.
  assert (r = 0%bv) by (apply bv_eq; rewrite H0; reflexivity). subst r. rewrite bv_eqb_refl in E. discriminate.
Qed.

Open Scope Z_scope.

(* the image's W^X fact, by the same one-line computation as lib/AU/YF0x.v Hwx_tfa (proved here so that this
   file does not load that one) *)
Lemma fm_wx : wx_segs_nowrap tfibsegs.
Proof. apply wx_segs_nowrap_of_b. vm_compute. reflexivity. Qed.

(* one step of a lib/Lib walk is one step of the donor's walk *)
Lemma lib_msteps_tfib : forall ms ms', LE.msteps Img0.rsegs ms ms' -> YK0i.msteps tfibsegs ms ms'.
Proof.
  intros ms ms' H. induction H as [ms | ms ms1 ms2 Hstep _ IH].
  - apply YK0i.mst_refl.
  - destruct Hstep as [Hsvc Hok]. eapply YK0i.mst_step; [exact Hsvc | exact Hok | exact IH].
Qed.

(* the donor's entry configuration, with its registers written out as a walk states them *)
Definition canon_at (regs : bvmap 5 word) (pc : Z) (m : word -> option byte) : machine_state :=
  LMS.MS (R6.mkR_of regs) fp_regs (w64 pc) fp_csr None m (seg_rom tfibsegs).

(* a walk from the call site, read in the donor's form *)
Theorem srr_of_canon : forall (W : world tfibsegs) (pc : Z) regs mem md
  (Q : machine_state -> Prop) (POST : world tfibsegs -> config -> Prop),
  LE.evt Img0.rsegs Q (canon_at regs pc (mrestrict (w_H W) mem)) ->
  (forall ms0 ms' model', Q ms0 -> R6.ms_eqv ms0 ms' -> same_but_materialized md model' ->
     hclean (w_H W) ms' -> POST W (mkCfg (unrestrict (w_H W) mem ms') model')) ->
  SRr tfibsegs W (cfg_at tfibsegs pc regs mem md) POST.
Proof.
  intros W pc regs mem md Q POST Hev HK.
  destruct (RB.canonical_contract_transport Img0.rsegs Q
              (mkst regs (w64 pc) (mrestrict (w_H W) mem) (seg_rom tfibsegs)) Hev)
    as (ms' & Hms & ms0 & HQ & Heqv).
  unfold cfg_at.
  eapply (SRr_msteps tfibsegs fm_wx W (mkst regs (w64 pc) mem (seg_rom tfibsegs)) ms' md POST).
  - rewrite restrict_mkst_fx. exact (lib_msteps_tfib _ _ Hms).
  - intros model' Hsame Hcl. apply SRr_ret. exact (HK ms0 ms' model' HQ Heqv Hsame Hcl).
Qed.

(* a lib/AU/Bz body walk is a lib/Lib walk: the two trees' step relations have one body *)
Lemma bz_evt_lib : forall (Q : machine_state -> Prop) ms, BzE.evt BzI.asegs Q ms -> LE.evt Img0.rsegs Q ms.
Proof.
  intros Q ms (ms' & H & HQ). exists ms'. split; [|exact HQ]. clear HQ.
  induction H as [ms | ms ms1 ms2 Hs _ IH]; [apply LE.msteps_refl | eapply LE.msteps_cons; [exact Hs | exact IH]].
Qed.

Theorem srr_of_canon_bz : forall (W : world tfibsegs) (pc : Z) regs mem md
  (Q : machine_state -> Prop) (POST : world tfibsegs -> config -> Prop),
  BzE.evt BzI.asegs Q (canon_at regs pc (mrestrict (w_H W) mem)) ->
  (forall ms0 ms' model', Q ms0 -> R6.ms_eqv ms0 ms' -> same_but_materialized md model' ->
     hclean (w_H W) ms' -> POST W (mkCfg (unrestrict (w_H W) mem ms') model')) ->
  SRr tfibsegs W (cfg_at tfibsegs pc regs mem md) POST.
Proof. intros W pc regs mem md Q POST Hev HK. exact (srr_of_canon W pc regs mem md Q POST (bz_evt_lib Q _ Hev) HK). Qed.

(* ---- the return configuration ---- *)
Lemma ret_pc_ok : forall k, YK0s.ret_ok k -> LMS.ret_pc k = k.
Proof.
  intros k H.
  assert (E : bv_unsigned k mod 2 = 0).
  { unfold YK0s.ret_ok, YK14.v_jalr, jalr_tgtZ in H. apply (f_equal bv_unsigned) in H.
    rewrite Z_to_bv_unsigned in H. rewrite <- H. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
    assert (M : Z.land (bv_unsigned k + 0) (-2) mod 2 = 0).
    { change (-2) with (Z.lnot 1). rewrite <- Z.ldiff_land.
      replace 1 with (Z.ones 1) by reflexivity. rewrite Z.ldiff_ones_r by lia.
      rewrite Z.shiftl_mul_pow2 by lia. apply Z.mod_mul. lia. }
    set (y := Z.land (bv_unsigned k + 0) (-2)) in *. Z.div_mod_to_equations. lia. }
  pose proof (bv_unsigned_in_range 64 k) as R. change (bv_modulus 64) with (2 ^ 64) in R.
  rewrite <- (Z_to_bv_bv_unsigned _ k). apply LMS.ret_pc_even; [exact R | exact E].
Qed.

Lemma unrestrict_ret : forall regs (H : word -> bool) mem ms0 ms',
  R6.ms_eqv ms0 ms' -> YK0s.ret_ok (getr regs 1) ->
  ms_pc_val ms0 = LMS.ret_pc (getr regs 1) -> ms_fregs ms0 = fp_regs -> ms_svc_pending ms0 = None ->
  ms_resv ms0 = None -> ms_fcsr ms0 = fp_csr -> ms_rom ms0 = seg_rom tfibsegs ->
  unrestrict H mem ms' = mkst (ms_regs ms') (w64 (raZ regs)) (munrestrict H mem (ms_mem ms')) (seg_rom tfibsegs).
Proof.
  intros regs H mem ms0 ms' (_ & Ef & Ep & Es & Er & Ec & _ & Ero) Hra P0 F0 S0 R0 C0 RO0.
  unfold unrestrict, mkst.
  rewrite <- Ef, <- Ep, <- Es, <- Er, <- Ec, <- Ero, F0, P0, S0, R0, C0, RO0, (ret_pc_ok _ Hra).
  unfold raZ, w64. rewrite Z_to_bv_bv_unsigned. reflexivity.
Qed.

(* ---- reading the donor's view ---- *)
Lemma Z_to_bv64_mod : forall a, Z_to_bv 64 (a mod 2 ^ 64) = Z_to_bv 64 a.
Proof.
  intros a. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
  apply Z.mod_mod. lia.
Qed.

Lemma aview_mod : forall H (m : word -> option byte) a, aview tfibsegs H m a = aview tfibsegs H m (a mod 2 ^ 64).
Proof. intros H m a. unfold aview, mbyte. rewrite Z_to_bv64_mod. reflexivity. Qed.

Lemma apresent_mod : forall H (m : word -> option byte) a, apresent H m a = apresent H m (a mod 2 ^ 64).
Proof. intros H m a. unfold apresent. rewrite Z_to_bv64_mod. reflexivity. Qed.

Lemma aview_some_of_apresent : forall H mem a, apresent H mem a -> aview tfibsegs H mem a <> None.
Proof. intros H mem a [Hh [b Hb]]. unfold aview, mbyte, mrestrict. rewrite Hh, Hb. cbn. discriminate. Qed.

Lemma aview_same : forall (H : word -> bool) (mem mem' : word -> option byte) a,
  mem' (Z_to_bv 64 a) = mem (Z_to_bv 64 a) -> aview tfibsegs H mem' a = aview tfibsegs H mem a.
Proof. intros H mem mem' a E. unfold aview, mbyte, mrestrict. rewrite E. reflexivity. Qed.

Lemma apresent_same : forall (H : word -> bool) (mem mem' : word -> option byte) a,
  mem' (Z_to_bv 64 a) = mem (Z_to_bv 64 a) -> apresent H mem a -> apresent H mem' a.
Proof. intros H mem mem' a E [Hh [b Hb]]. split; [exact Hh|]. exists b. rewrite E. exact Hb. Qed.

(* ---- the donor-form post of a walk that writes only below sp ---- *)

(* the store after a walk that changed only [lo, hi), which it leaves present: the donor's view is the old
   one outside the window, nothing visible goes away, hidden bytes are the old ones, nothing present goes away *)
Lemma win_mem : forall (H : word -> bool) mem (m : word -> option byte) (lo hi : Z),
  (forall x : word, ~ (lo <= bv_unsigned x < hi) -> m x = mrestrict H mem x) ->
  (forall a, lo <= a < hi -> m (Z_to_bv 64 a) <> None) ->
  (forall a, lo <= a < hi -> apresent H mem a) ->
  (forall a, 0 <= a < 2 ^ 64 -> ~ (lo <= a < hi) -> aview tfibsegs H (munrestrict H mem m) a = aview tfibsegs H mem a) /\
  (forall a, aview tfibsegs H mem a <> None -> aview tfibsegs H (munrestrict H mem m) a <> None) /\
  (forall a, H (w64 a) = true -> munrestrict H mem m (w64 a) = mem (w64 a)) /\
  (forall a, apresent H mem a -> apresent H (munrestrict H mem m) a).
Proof.
  intros H mem m lo hi MOUT MIN PRES.
  set (mem' := munrestrict H mem m).
  assert (MO : forall x : word, ~ (lo <= bv_unsigned x < hi) -> mem' x = mem x).
  { intros x Hx. unfold mem', munrestrict. destruct (H x) eqn:EH; [reflexivity|].
    rewrite (MOUT x Hx). unfold mrestrict. rewrite EH. reflexivity. }
  assert (PW : forall a, lo <= a < hi -> apresent H mem' a).
  { intros a Ha. destruct (PRES a Ha) as [HH _]. split; [exact HH|].
    unfold mem', munrestrict. rewrite HH.
    destruct (m (Z_to_bv 64 a)) as [b|] eqn:E; [exists b; reflexivity|].
    exfalso. exact (MIN a Ha E). }
  assert (AV : forall a, 0 <= a < 2 ^ 64 -> ~ (lo <= a < hi) -> aview tfibsegs H mem' a = aview tfibsegs H mem a).
  { intros a Ha Hn. apply aview_same. apply MO. rewrite unsigned_lit_small by lia. exact Hn. }
  split; [exact AV|]. split; [|split].
  - intros a Hva. rewrite (aview_mod _ mem' a). rewrite (aview_mod _ mem a) in Hva.
    pose proof (Z.mod_pos_bound a (2 ^ 64) ltac:(lia)) as Hr. set (a' := a mod 2 ^ 64) in *.
    destruct (Z_lt_le_dec a' lo) as [L1|L1]; [rewrite AV by lia; exact Hva|].
    destruct (Z_lt_le_dec a' hi) as [L3|L3]; [|rewrite AV by lia; exact Hva].
    apply aview_some_of_apresent. apply PW. lia.
  - intros a Hh. unfold mem', munrestrict. cbv beta. rewrite Hh. reflexivity.
  - intros a Hp. rewrite apresent_mod. rewrite apresent_mod in Hp.
    pose proof (Z.mod_pos_bound a (2 ^ 64) ltac:(lia)) as Hr. set (a' := a mod 2 ^ 64) in *.
    destruct (Z_lt_le_dec a' lo) as [L1|L1];
      [| destruct (Z_lt_le_dec a' hi) as [L3|L3]; [apply PW; lia|]];
      (apply (apresent_same H mem mem' a'); [apply MO; rewrite unsigned_lit_small by lia; lia | exact Hp]).
Qed.

Section p.
Variable B : asyms.
Hypothesis LAWS : AR_laws tfibsegs B.

Theorem rt_post_ro_win : forall (STK K : Z) ly S (W : world tfibsegs) regs mem md (R : Z -> Prop)
  ms0 ms' model' (v : Z),
  ecall_pre_k tfibsegs B STK ly S W regs mem md -> 0 <= K <= STK ->
  R6.ms_eqv ms0 ms' -> same_but_materialized md model' ->
  ms_pc_val ms0 = LMS.ret_pc (getr regs 1) -> ms_fregs ms0 = fp_regs -> ms_svc_pending ms0 = None ->
  ms_resv ms0 = None -> ms_fcsr ms0 = fp_csr -> ms_rom ms0 = seg_rom tfibsegs ->
  (forall r, acallee_saved r -> getr (ms_regs ms0) (Z_to_bv 5 r) = getr regs (Z_to_bv 5 r)) ->
  getr (ms_regs ms0) 10 = w64 v -> 0 <= v < 2 ^ 64 -> R v ->
  (forall x : word, ~ (spZ regs - K <= bv_unsigned x < spZ regs) -> ms_mem ms0 x = mrestrict (w_H W) mem x) ->
  (forall a, spZ regs - K <= a < spZ regs -> ms_mem ms0 (Z_to_bv 64 a) <> None) ->
  rt_post_ro tfibsegs B STK ly S W regs mem md R W (mkCfg (unrestrict (w_H W) mem ms') model').
Proof.
  intros STK K ly S W regs mem md R ms0 ms' model' v HPRE HK Heqv Hsbm P0 F0 S0 R0 C0 RO0 KEEP A10 Hv HR
    MOUT MIN.
  destruct HPRE as (HEP & _ & Hslo & HpresS).
  pose proof HEP as (HAR & Hra & _ & _ & Hshi & _ & _ & _).
  pose proof Heqv as (_ & _ & _ & _ & _ & _ & Emem & _). rewrite Emem in MOUT, MIN.
  destruct (win_mem (w_H W) mem (ms_mem ms') (spZ regs - K) (spZ regs) MOUT MIN
              ltac:(intros a Ha; apply HpresS; lia)) as (AV & VIS & HB & PRS).
  destruct (same_but_materialized_frame md model' Hsbm)
    as (_ & E1 & E2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E3).
  assert (HAR' : AR tfibsegs B ly S W (munrestrict (w_H W) mem (ms_mem ms')) model').
  { apply (al_frame _ _ LAWS ly S W mem md _ model' HAR); [| exact VIS | exact E1 | exact E2 | exact E3 |].
    - intros a Hr Hown. apply AV; [exact Hr|]. intros Hw.
      exact (al_stack _ _ LAWS ly S W mem md a HAR ltac:(lia) Hown).
    - intros a _ Hh. exact (HB a Hh). }
  unfold rt_post_ro. split; [reflexivity|].
  exists (ms_regs ms'), (munrestrict (w_H W) mem (ms_mem ms')), model', v.
  split; [unfold cfg_at; f_equal; exact (unrestrict_ret regs (w_H W) mem ms0 ms' Heqv Hra P0 F0 S0 R0 C0 RO0)|].
  split; [exact HAR'|].
  split; [intros r Hr; rewrite (ms_eqv_getr ms0 ms' _ Heqv); exact (KEEP r Hr)|].
  split; [exact Hsbm|].
  split; [rewrite (ms_eqv_getr ms0 ms' _ Heqv); exact A10|].
  split; [exact Hv|]. split; [exact HR|].
  split; [intros a Ha Hn; apply AV; [exact Ha | lia] | exact PRS].
Qed.

(* the same inside fm's user-poison window: ecall_preU_k in, rt_post_roU out, U unchanged *)
Theorem rt_post_roU_win : forall (STK K : Z) ly S (U : list (Z * Z)) (W : world tfibsegs) regs mem md
  (R : Z -> Prop) ms0 ms' model' (v : Z),
  ecall_preU_k tfibsegs B STK ly S U W regs mem md -> 0 <= K <= STK ->
  R6.ms_eqv ms0 ms' -> same_but_materialized md model' ->
  ms_pc_val ms0 = LMS.ret_pc (getr regs 1) -> ms_fregs ms0 = fp_regs -> ms_svc_pending ms0 = None ->
  ms_resv ms0 = None -> ms_fcsr ms0 = fp_csr -> ms_rom ms0 = seg_rom tfibsegs ->
  (forall r, acallee_saved r -> getr (ms_regs ms0) (Z_to_bv 5 r) = getr regs (Z_to_bv 5 r)) ->
  getr (ms_regs ms0) 10 = w64 v -> 0 <= v < 2 ^ 64 -> R v ->
  (forall x : word, ~ (spZ regs - K <= bv_unsigned x < spZ regs) -> ms_mem ms0 x = mrestrict (w_H W) mem x) ->
  (forall a, spZ regs - K <= a < spZ regs -> ms_mem ms0 (Z_to_bv 64 a) <> None) ->
  rt_post_roU tfibsegs B STK ly S U W regs mem md R W (mkCfg (unrestrict (w_H W) mem ms') model').
Proof.
  intros STK K ly S U W regs mem md R ms0 ms' model' v HPRE HK Heqv Hsbm P0 F0 S0 R0 C0 RO0 KEEP A10 Hv HR
    MOUT MIN.
  destruct HPRE as ((HEP & HOK & HPO) & _ & Hslo & HpresS).
  pose proof HEP as (HAR & Hra & _ & _ & Hshi & _ & _ & _).
  pose proof Heqv as (_ & _ & _ & _ & _ & _ & Emem & _). rewrite Emem in MOUT, MIN.
  destruct (win_mem (w_H W) mem (ms_mem ms') (spZ regs - K) (spZ regs) MOUT MIN
              ltac:(intros a Ha; apply HpresS; lia)) as (AV & VIS & HB & PRS).
  destruct (same_but_materialized_frame md model' Hsbm)
    as (_ & E1 & E2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E3).
  assert (HARU' : ARU tfibsegs B ly S U W (munrestrict (w_H W) mem (ms_mem ms')) model').
  { apply (ARU_frame tfibsegs B LAWS ly S U W mem md _ model' (conj HAR (conj HOK HPO)));
      [| exact VIS | exact E1 | exact E2 | exact E3 |].
    - intros a Hr Hown. apply AV; [exact Hr|]. intros Hw.
      exact (al_stack _ _ LAWS ly S W (unpoison U mem) md a HAR ltac:(lia) Hown).
    - intros a _ Hh. exact (HB a Hh). }
  destruct HARU' as (HAR' & _ & HPO').
  unfold rt_post_roU. split; [reflexivity|].
  exists (ms_regs ms'), (munrestrict (w_H W) mem (ms_mem ms')), model', v.
  split; [unfold cfg_at; f_equal; exact (unrestrict_ret regs (w_H W) mem ms0 ms' Heqv Hra P0 F0 S0 R0 C0 RO0)|].
  split; [exact HAR'|]. split; [exact HPO'|].
  split; [intros r Hr; rewrite (ms_eqv_getr ms0 ms' _ Heqv); exact (KEEP r Hr)|].
  split; [exact Hsbm|].
  split; [rewrite (ms_eqv_getr ms0 ms' _ Heqv); exact A10|].
  split; [exact Hv|]. split; [exact HR|].
  split; [intros a Ha Hn; apply AV; [exact Ha | lia] | exact PRS].
Qed.

End p.
End l.

(* the callee-saved registers of a walk that keeps them, read as the donor reads them *)
Ltac keep_regs :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; unfold acallee_saved in Hr;
  assert (Hr' : r = 2 \/ r = 3 \/ r = 4 \/ r = 8 \/ r = 9 \/ r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/
                r = 23 \/ r = 24 \/ r = 25 \/ r = 26 \/ r = 27) by lia;
  clear Hr;
  repeat (destruct Hr' as [Hr'|Hr']; [subst r; vm_compute; reflexivity|]);
  subst r; vm_compute; reflexivity.
