(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.RtC2ArmU - the U twin (UBSan round-trip image RtImageU) of plain live                (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* unit-d            c2fam at 1.4 (                    from RtC2Arm.v md5                                 ): sizeof(deflate_state) is 5968 at 1.4 (RtMSpec 1.4's SIZEOF_deflate_state; 1.3.1: 5952) *)
(* unit-d            r2 (          s2;                      ): c2_eq in C2Eq.c2_eq4's form, its four premises -1 <= lv <= 9, 0 <= rlen src <= 2^28, room = compressBound, bytes; c2_eq4_rt proves it at rt_compress2 (                      ). *)
(** * ZL2W.RtC2Arm — unit-d           , M2-callees (d2): rzc_spec's compress2 arm (RtMSpec          l.160-175),
      copied here VERBATIM over its pure answer [rtc2] (rt_compress2 at the instance) because RtMSpec does not build
      in this world (W5P over base-s6; world question       ), simulates W5P's compress2Mr: [c2_arm_msim].

    The arm's allocations are W5P's (the state, then four 65536-byte blocks, freed pending / head / prev / window /
    state, or the same frees on a failed allocation); its picks (each malloc's address) are never read; its answer
    is [rtc2 src room lv], which must equal c2_pure's code and bytes ([c2_eq],               's equality). At the
    instance: [rzc_spec cu u2win]'s compress2 field is [rt_c2_arm rt_compress2] by reflexivity (to check there). *)

From Stdlib Require Import ZArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZTarget ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC
  ubsan_halts.Spec.ZInstC ubsan_halts.Spec.ZTargetC ubsan_halts.Spec.Target ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zc_ifaceR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.Z.ZApiOkCR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5U.U.Zc_compress2R.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Zc_zrd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5U.U.Zc_zrdR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2W.RtEnvLXU Core.ZL2W.RtMsim
  Ubsan.ZL2W.RtCalleeRefU.
Import ubsan_halts.Lib.ITree.Exc.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent the_zapiC.

Local Notation St := Prog.PState.
Local Notation MP := (@Monad.M St).

Section All.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** ** the arm, verbatim from RtMSpec (names primed) *)
Section Arm.
Local Open Scope mspec_scope.
Local Notation ret := Monad.mret.

Definition g_malloc_s' (n : Z) : MP (option rgptr) :=
  r <- Prog.raw_malloc n ;;
  match r with None => ret None | Some b => bs <- Monad.mpick 1 ;; ret (Some (b, hd 0 bs)) end.
Definition g_free_s' (p : rgptr) : MP unit := Prog.raw_free (fst p).
Definition zcalloc_s' (n : Z) : MP (option rgptr) := g_malloc_s' n.
Definition try_free_s' (p : option rgptr) : MP unit := match p with Some q => g_free_s' q | None => ret tt end.
Definition wb9' (wb : Z) : Z :=
  let w := if wb <? 0 then - wb else if 15 <? wb then wb - 16 else wb in if w =? 8 then 9 else w.
Definition dsizes' (wb ml : Z) : Z * Z * Z * Z * Z :=
  (5968, 2 * 2 ^ wb9' wb, 2 * 2 ^ wb9' wb, 2 * 2 ^ (ml + 7), 4 * 2 ^ (ml + 6)).
Definition dfree_s' (b : rgptr * rgptr * rgptr * rgptr * rgptr) : MP unit :=
  let '(b0, b1, b2, b3, b4) := b in
  g_free_s' b4 ;;; g_free_s' b3 ;;; g_free_s' b2 ;;; g_free_s' b1 ;;; g_free_s' b0.

Variable rtc2 : list Z -> Z -> Z -> Z * list Z.

Definition rt_c2_arm (src : list Z) (room lv : Z) : MP (Z * list Z) :=
       if negb (lv =? -1) && ((lv <? 0) || (9 <? lv)) then ret (rtc2 src room lv) else
       b0 <- zcalloc_s' 5968 ;;
       match b0 with
       | None => ret (-4, [])
       | Some p0 =>
           let '(_, n1, n2, n3, n4) := dsizes' 15 8 in
           b1 <- zcalloc_s' n1 ;; b2 <- zcalloc_s' n2 ;; b3 <- zcalloc_s' n3 ;; b4 <- zcalloc_s' n4 ;;
           match b1, b2, b3, b4 with
           | Some p1, Some p2, Some p3, Some p4 => dfree_s' (p0, p1, p2, p3, p4) ;;; ret (rtc2 src room lv)
           | _, _, _, _ => try_free_s' b4 ;;; try_free_s' b3 ;;; try_free_s' b2 ;;; try_free_s' b1 ;;; g_free_s' p0 ;;;
                           ret (-4, [])
           end
       end.
End Arm.

(** ** monad laws needed to line the two programs up *)
Lemma ebind_assoc : forall {node A B C} (t : itree node (exc A)) (f : A -> itree node (exc B)) (g : B -> itree node (exc C)),
  ebind (ebind t f) g = ebind t (fun a => ebind (f a) g).
Proof.
  intros node A B C t f g. induction t as [[|a]|n k IH|k IH].
  - reflexivity.
  - reflexivity.
  - rewrite !ebind_vis. f_equal. apply functional_extensionality. exact IH.
  - rewrite !ebind_pick. f_equal. apply functional_extensionality. exact IH.
Qed.

Lemma mbind_assoc : forall {A B C} (m : MP A) (f : A -> MP B) (g : B -> MP C),
  mbind (mbind m f) g = mbind m (fun a => mbind (f a) g).
Proof.
  intros A B C m f g. apply functional_extensionality. intros s. unfold mbind. rewrite ebind_assoc. reflexivity.
Qed.

Lemma mbind_mret_eq : forall {A B} (a : A) (f : A -> MP B), mbind (mret a) f = f a.
Proof. intros A B a f. apply functional_extensionality. intros s. reflexivity. Qed.

(** a zcalloc on the left against a raw_malloc on the right: the Pick is erased, the block is the same *)
Lemma msim_zcalloc : forall {A B} (RR : A -> B -> Prop) n (K1 : option rgptr -> MP A) (K2 : option bptr -> MP B),
  (forall r, msim RR (K1 (option_map (fun b => (b, 0)) r)) (K2 r)) ->
  msim RR (mbind (zcalloc_s' n) K1) (mbind (Prog.raw_malloc n) K2).
Proof.
  intros A B RR n K1 K2 HK. unfold zcalloc_s', g_malloc_s'. rewrite mbind_assoc.
  apply (msim_bind (@eq (option bptr))); [apply msim_refl|]. intros r r' <-.
  destruct r as [b|].
  - rewrite mbind_assoc. apply (msim_pickl _ 1 _ _ []). rewrite mbind_mret_eq. exact (HK (Some b)).
  - rewrite mbind_mret_eq. exact (HK None).
Qed.

(** the frees match one for one *)
Lemma msim_free : forall {A B} (RR : A -> B -> Prop) (b : bptr) (K1 : unit -> MP A) (K2 : unit -> MP B),
  (forall u, msim RR (K1 u) (K2 u)) -> msim RR (mbind (g_free_s' (b, 0)) K1) (mbind (lib_free_opt Prog.raw_free (Some b)) K2).
Proof.
  intros A B RR b K1 K2 HK. unfold g_free_s', lib_free_opt. cbn [fst].
  apply (msim_bind (@eq unit)); [apply msim_refl|]. intros u u' <-. apply HK.
Qed.

Lemma msim_tryfree_some : forall {A B} (RR : A -> B -> Prop) (b : bptr) (K1 : unit -> MP A) (K2 : unit -> MP B),
  (forall u, msim RR (K1 u) (K2 u)) ->
  msim RR (mbind (try_free_s' (Some (b, 0))) K1) (mbind (lib_free_opt Prog.raw_free (Some b)) K2).
Proof. intros A B RR b K1 K2 HK. unfold try_free_s'. apply msim_free. exact HK. Qed.

Lemma msim_tryfree_none : forall {A B} (RR : A -> B -> Prop) (K1 : unit -> MP A) (K2 : unit -> MP B),
  (forall u, msim RR (K1 u) (K2 u)) ->
  msim RR (mbind (try_free_s' None) K1) (mbind (lib_free_opt Prog.raw_free None) K2).
Proof. intros A B RR K1 K2 HK. unfold try_free_s', lib_free_opt. rewrite !mbind_mret_eq. apply HK. Qed.

(** one step of the free sequence: the right side's frees sit inside its deflate_initC, so re-associate first *)
Ltac c2_free_step :=
  cbv beta; rewrite ?mbind_assoc;
  first [ apply msim_tryfree_some | apply msim_tryfree_none | apply msim_free ]; intros _.

(** ** the arm simulates W5P's compress2Mr *)
Section Sim.
Variable rtc2 : list Z -> Z -> Z -> Z * list Z.

(**               's equality, in the form the bridge reads *)
Definition c2_eq : Prop :=
  forall (src : list Z) (room lv : Z) out tout e,
    -1 <= lv <= 9 -> 0 <= rlen src <= 268435456 -> room = ZApiC.zc_bound the_zapiC (rlen src) ->
    Forall (fun x => 0 <= x < 256) src ->
    c2_pure the_zapiC room src lv = Some (out, tout, e) -> rtc2 src room lv = (e, out).

Hypothesis C2EQ : c2_eq.

Theorem c2_arm_msim : forall (data : list Z) (bound level : Z),
  -1 <= level <= 9 -> 0 <= rlen data <= 268435456 -> bound = ZApiC.zc_bound the_zapiC (rlen data) ->
  Forall (fun x => 0 <= x < 256) data ->
  msim (fun r1 r2 => r1 = (fst (fst r2), snd (fst r2))) (rt_c2_arm rtc2 data bound level) (compress2Mr bound data level).
Proof using CE__ rtc2 C2EQ.
  intros data bound level LV DL EB SF.
  unfold rt_c2_arm, compress2Mr, deflate_initC, deflate_endC.
  replace (negb (level =? -1) && ((level <? 0) || (9 <? level))) with false
    by (symmetry; destruct (Z.eqb_spec level (-1)); [reflexivity|]; cbn [negb andb];
        apply orb_false_intro; [apply Z.ltb_ge| apply Z.ltb_ge]; lia).
  change (zc_dstate the_zapiC) with 5968. change (zc_dwin the_zapiC) with 65536. change (zc_dprev the_zapiC) with 65536.
  change (zc_dhead the_zapiC) with 65536. change (zc_dpend the_zapiC) with 65536.
  change (dsizes' 15 8) with (5968, 65536, 65536, 65536, 65536).
  cbn [bind ret lops Target.ops lib_malloc lib_free unreachable].
  cbv beta iota zeta.
  rewrite mbind_assoc.
  apply msim_zcalloc. intros r0. destruct r0 as [sp|]; cbv beta iota delta [option_map].
  2:{ rewrite mbind_mret_eq. cbv beta iota. apply msim_ret. reflexivity. }
  rewrite mbind_assoc. apply msim_zcalloc. intros rw. cbv beta.
  rewrite mbind_assoc. apply msim_zcalloc. intros rp. cbv beta.
  rewrite mbind_assoc. apply msim_zcalloc. intros rh. cbv beta.
  rewrite mbind_assoc. apply msim_zcalloc. intros rb. cbv beta.
  destruct rw as [wp|], rp as [pp|], rh as [hp|], rb as [bp|]; cbv beta iota delta [option_map].
  (* every block allocated *)
  1: {
    rewrite mbind_mret_eq. cbv beta iota.
    destruct (c2_pure the_zapiC bound data level) as [[[out tout] e]|] eqn:CP.
    - unfold dfree_s'. cbv beta iota zeta.
      repeat c2_free_step.
      cbv beta. apply msim_ret. cbn [fst snd]. exact (C2EQ data bound level out tout e LV DL EB SF CP).
    - exfalso. rewrite (Zc_compress2R.w5_c2_pure_dflt bound data level) in CP.
      apply (ZApiOkCR.c2_total_R bound data (Zc_zrdR.dflt_lv level)).
      + pose proof (ZApiOkCR.bound_R (rlen data) DL) as BR.
        change (ZApiC.zc_bound ZApiInstC.zinstC (rlen data)) with (ZApiC.zc_bound the_zapiC (rlen data)) in BR.
        rewrite <- EB in BR. unfold ZApiOkCR.RZ_MAX, rlen in *. lia.
      + unfold ZApiOkCR.RZ_MAX, rlen in *. change (Prelim.zlength data) with (Z.of_nat (length data)). lia.
      + exact SF.
      + exact (Zc_zrdR.dflt_lv_range level LV).
      + exact CP. }
  (* an allocation refused: the frees, then Z_MEM_ERROR *)
  all: repeat c2_free_step; cbv beta; rewrite ?mbind_mret_eq; cbv beta iota; apply msim_ret; reflexivity.
Qed.
End Sim.
End All.
