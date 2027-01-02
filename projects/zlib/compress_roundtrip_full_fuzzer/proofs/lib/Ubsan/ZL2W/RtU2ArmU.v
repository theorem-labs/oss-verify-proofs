(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.RtU2ArmU - the U twin (UBSan round-trip image RtImageU) of plain live                (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* unit-d            c2fam at 1.4 (                     from RtU2Arm.v md5                                 ): the arm at 0 <= n over 1.4's model (inflate_state 7176, u2_rc, *destLen); the n = 0 arm goes *)
(* unit-d            ((a) destLen = 0, row 5, r2) by                    REPLACE of RtU2Arm.v md5                                 ; adds u2win_eq0 / u2_loop0 / cu_eq0 / u2_arm_msim0 (room 0; r2: cu_eq0 reads the loop at U2_FUEL 0,                      ); every existing line kept. *)
(** * ZL2W.RtU2Arm — unit-d           , M2-callees (d2) for uncompress2: rzc_spec's uncompress2 arm (RtMSpec         
      l.176-189), copied here VERBATIM over its two parameters [cu] / [u2win], simulates W5P's uncompress2Mr:
      [u2_arm_msim]; at destLen = 0 (room 0), [u2_arm_msim0] against W5P's uncompress2Mr0.

    The arm allocates the state, then the window if [u2win] says the run asks for one, frees both and answers [cu];
    W5P's run allocates the state and, inside its loop, the window at the first inflate call that asks (at most two
    calls: ZApiOkCR.u2_two_R). They match node for node when [u2win] is W5P's [u2_asks] and [cu] is W5P's pure answer
    ([u2win_eq], [cu_eq]:               's / pc-inflate's equalities, to discharge at the instance). A refused
    allocation is Z_MEM_ERROR on both sides; the relation [u2_rel2] asks the code always and the rest only on Z_OK,
    which is all RtM2Defs r1's uncompress2 post reads. At the instance: [rzc_spec cu u2win]'s uncompress2 field is
    [rt_u2_arm cu u2win] by reflexivity (to check there). *)

From Stdlib Require Import ZArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZTarget ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC
  ubsan_halts.Spec.ZInstC ubsan_halts.Spec.ZTargetC ubsan_halts.Spec.Target ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.ZHarnessL
  ubsan_halts.Spec.Prelim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zc_ifaceR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState
  ubsan_halts.Z.Inflate ubsan_halts.Z.HarnessSmall ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefZApi
  ubsan_halts.Z.RefInflateRel ubsan_halts.Z.RefInflateSafeD ubsan_halts.Z.RefInflateSafeS2 ubsan_halts.Z.RefInflateEqS
  ubsan_halts.Z.RefInflateEqU ubsan_halts.Z.RefInflateEqB ubsan_halts.Z.InflateCall ubsan_halts.Z.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateTaintTop
  ubsan_halts.Z.HarnessCompress ubsan_halts.Z.ZApiInstC ubsan_halts.Z.InflateCallsC ubsan_halts.Z.ZApiOkC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.Z.ZApiOkCR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.Z.ZLoopFactsC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2W.RtEnvLXU Core.ZL2W.RtMsim
  Ubsan.ZL2W.RtCalleeRefU Ubsan.ZL2W.RtC2ArmU.
Import ubsan_halts.Lib.ITree.Exc.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent the_zapiC.

Local Notation St := Prog.PState.
Local Notation MP := (@Monad.M St).

Section All.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** ** the arm, verbatim from RtMSpec (names primed; SIZEOF_inflate_state is spec.zmodel's 7176) *)
Definition SIZEOF_inflate_state' : Z := 7176.

Section Arm.
Local Open Scope mspec_scope.
Local Notation ret := Monad.mret.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Definition rt_u2_arm (src : list Z) (room : Z) : MP (Z * list Z * Z) :=
       s0 <- zcalloc_s' SIZEOF_inflate_state' ;;
       match s0 with
       | None => ret (-4, [], 0)
       | Some ps =>
           if u2win src room then
             w <- zcalloc_s' 32768 ;;
             match w with
             | Some pw => g_free_s' pw ;;; g_free_s' ps ;;; ret (cu src room)
             | None => g_free_s' ps ;;; ret (-4, [], 0)
             end
           else g_free_s' ps ;;; ret (cu src room)
       end.
End Arm.

(** ** W5P's side *)

(** whether W5P's uncompress2 run asks for the window: at its first inflate call, or at its second *)
Definition u2_asks (dlen : Z) (src : list Z) : bool :=
  let x0 := u2_x0 the_zapiC dlen src in
  u2_wants the_zapiC x0 || match u2_stepP the_zapiC true x0 with inl x1 => u2_wants the_zapiC x1 | inr _ => false end.

(** the obligations at the instance (               / pc-inflate) *)
Definition u2win_eq (u2win : list Z -> Z -> bool) : Prop :=
  forall cb n, 0 <= n <= 268435456 -> rlen cb <= 1073741824 -> Forall (fun x => 0 <= x < 256) cb ->
    u2win cb n = u2_asks n cb.

Definition cu_eq (cu : list Z -> Z -> Z * list Z * Z) : Prop :=
  forall cb n x err, 0 <= n <= 268435456 -> rlen cb <= 1073741824 -> Forall (fun x => 0 <= x < 256) cb ->
    u2_loop the_zapiC n cb = Some (x, err) ->
    cu cb n = (u2_rcm x err, rev_append (u2_orev the_zapiC x) [], u2_slen_out (rlen cb) x)
    /\ (u2_rcm x err = 0 -> Forall (fun b => 0 <= b < 256) (rev_append (u2_orev the_zapiC x) [])).

(** the code always; the bytes, their count and the written-back source length on Z_OK *)
Definition u2_rel2 (r1 : Z * list Z * Z) (r2 : Z * list Z * Z * Z) : Prop :=
  fst (fst r1) = fst (fst (fst r2))
  /\ (fst (fst (fst r2)) = 0 ->
      r1 = (fst (fst (fst r2)), snd (fst (fst r2)), snd r2)
      /\ rlen (snd (fst (fst r2))) = snd (fst r2) /\ Forall (fun x => 0 <= x < 256) (snd (fst (fst r2)))).

(** a last inflate call: not Z_OK, and on Z_STREAM_END the output count is total_out *)
Lemma u2_step_end : forall src dlen x ok x' rc, 0 <= dlen <= RZ_MAX -> ZIface.zlength src <= RZ_MAX ->
  UI dlen x -> UT src dlen x ->
  ZHarnessC.u2_stepP zinstC ok x = inr (Some (x', rc)) ->
  rc <> ZApi.Z_OK
  /\ ZHarnessC.u2_left zinstC x' + ZHarnessC.u2_aout zinstC x' + ZIface.zlength (ZHarnessC.u2_orev zinstC x') = dlen
  /\ (rc = ZApi.Z_STREAM_END -> zs_total_out (iz_z (ZHarnessC.u2_is zinstC x')) = ZIface.zlength (ZHarnessC.u2_orev zinstC x')).
Proof.
  intros src dlen x ok x' rc Hd Hs HX HT.
  pose proof (u2_refill_shape src dlen x Hd HX HT) as RS.
  destruct HX as (HJ & HB & Hain & Hlen & Hsum & Hrl & Haout & Hleft & Hle). destruct HT as (T1 & T2 & T3 & T4 & T5 & T6 & T7).
  unfold ZHarnessC.u2_stepP. cbn [ZApiC.ic_inflate zinstC].
  destruct (ZHarnessC.u2_refill zinstC x) as [[[ao lf] ai] ln]. cbv zeta in RS. destruct RS as (Eai & Eln & Eao & Elf & Einp & Htin & Htout).
  set (is := ZHarnessC.u2_is zinstC x) in *. set (rest := ZHarnessC.u2_rest zinstC x) in *.
  set (orev := ZHarnessC.u2_orev zinstC x) in *.
  rewrite Einp.
  change (@Prelim.zlength) with (@ZIface.zlength) in *. change (@Prelim.ztake) with (@zfirstn Z) in *. change (@Prelim.zdrop) with (@zskipn Z) in *.
  set (inp := zskipn (zs_total_in (iz_z is)) src) in *.
  assert (Linp : ZIface.zlength inp = ai) by (subst inp; rewrite zlength_zskipn' by lia; lia).
  pose proof (JC_facts is HJ) as (HI & _ & _).
  assert (HBi : bytes_ok inp) by (rewrite <- T3; exact HB).
  unfold RZ_MAX, ZApiC.ZC_UMAX in *.
  pose proof (ic_inflate_factsC inp is ao ok HI HBi ltac:(lia) ltac:(lia)) as CF.
  destruct (zic_inflate inp is ao ok) as [[[is' consumed] bs] rc']. destruct CF as (HI' & Hbs & HTO & HOK).
  unfold ZHarnessC.u_step_ok.
  change (@Prelim.zlength) with (@ZIface.zlength) in *.
  destruct ((ZIface.zlength bs <=? ao) && (negb (rc' =? ZApi.Z_OK) || ((0 <=? consumed) && (consumed <=? ai)))); [| intros H; discriminate H].
  destruct (Z.eqb_spec rc' ZApi.Z_OK) as [E0|E0]; [intros H; discriminate H|].
  intros H. injection H as <- <-. split; [exact E0|].
  split.
  { cbn [ZHarnessC.u2_left ZHarnessC.u2_aout ZHarnessC.u2_orev]. rewrite zlength_rev_append.
    pose proof (zlength_nonneg' _ orev) as LO. lia. }
  intros ES. specialize (HTO (or_intror ES)).
  cbn [ZHarnessC.u2_is ZHarnessC.u2_orev iz_z]. rewrite HTO.
  pose proof (zlength_nonneg' _ orev) as LO.
  rewrite (wrap64_id (zs_total_out (iz_z is) + ZIface.zlength bs)) by lia.
  rewrite zlength_rev_append. lia.
Qed.

Lemma u2_rcm_zero : forall err (x : u2L the_zapiC), err <> ZApi.Z_OK -> u2_rcm x err = 0 -> err = ZApi.Z_STREAM_END.
Proof.
  intros err x NE. unfold u2_rcm.
  destruct (Z.eqb_spec err ZApi.Z_STREAM_END) as [E|E]; [intros _; exact E|].
  destruct (Z.eqb_spec err ZApiC.Z_NEED_DICT) as [_|_]; [intros H; discriminate H|].
  match goal with |- (if ?c then _ else _) = 0 -> _ => destruct c end; [intros H; discriminate H|].
  intros H. exfalso. apply NE. exact H.
Qed.

Section Sim.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Hypothesis UW : u2win_eq u2win.
Hypothesis CU : cu_eq cu.

(** the leaf: W5P's last state from a step of a run the pure loop agrees with *)
Lemma u2_leaf : forall cb n (pre x : u2L the_zapiC) ok err,
  0 <= n <= 268435456 -> rlen cb <= 1073741824 -> Forall (fun x => 0 <= x < 256) cb ->
  UI n pre -> UT cb n pre -> u2_stepP the_zapiC ok pre = inr (Some (x, err)) ->
  u2_loop the_zapiC n cb = Some (x, err) ->
  u2_rel2 (cu cb n) (u2_rcm x err, rev_append (u2_orev the_zapiC x) [], n - (u2_left the_zapiC x + u2_aout the_zapiC x),
                     u2_slen_out (rlen cb) x).
Proof.
  intros cb n pre x ok err HN HC HB UP TP ST EL.
  destruct (CU cb n x err HN HC HB EL) as (EQ & BY).
  assert (HN' : 0 <= n <= RZ_MAX) by (unfold RZ_MAX; lia).
  assert (HC' : ZIface.zlength cb <= RZ_MAX) by (unfold RZ_MAX, rlen, ZIface.zlength in *; lia).
  destruct (u2_step_end cb n pre ok x err HN' HC' UP TP ST) as (NOK & ROOM & TOT).
  unfold u2_rel2. cbn [fst snd]. rewrite EQ. cbn [fst snd]. split; [reflexivity|].
  intros R0. split; [reflexivity|]. split; [| exact (BY R0)].
  (* 1.4: *destLen = dlen - (left + avail_out), the output's length by the room sum *)
  cbv delta [the_zapiC] in *. unfold rlen, ZIface.zlength in *. rewrite rev_append_rev, length_app, length_rev. cbn [length]. lia.
Qed.

Theorem u2_arm_msim : forall (cb : list Z) (n : Z),
  0 <= n <= 268435456 -> rlen cb <= 1073741824 -> Forall (fun x => 0 <= x < 256) cb ->
  msim u2_rel2 (rt_u2_arm cu u2win cb n) (uncompress2Mr n cb (rlen cb)).
Proof using CE__ cu u2win UW CU.
  intros cb n HN HC HB.
  assert (HN' : 0 <= n <= RZ_MAX) by (unfold RZ_MAX; lia).
  assert (HC' : ZIface.zlength cb <= RZ_MAX) by (unfold RZ_MAX, rlen, ZIface.zlength in *; lia).
  pose proof (proj1 (UI_init_R n cb HN' HC' HB)) as UI0.
  pose proof (UT_init cb n) as UT0.
  pose proof (ZHarnessC.u2_reach_x0 zinstC n cb) as RE0.
  pose proof (ZHarnessC.u2_loop_after zinstC n cb) as LA.
  unfold rt_u2_arm, uncompress2Mr, u2_result.
  change (zc_isize the_zapiC) with 7176. change (zc_wsize the_zapiC) with 32768.
  cbn [bind ret lops Target.ops lib_malloc lib_free unreachable].
  cbv beta iota zeta.
  apply msim_zcalloc. intros r0. destruct r0 as [sp|]; cbv beta iota delta [option_map].
  2:{ apply msim_ret. unfold u2_rel2. cbn [fst snd]. split; [reflexivity| intros E; discriminate E]. }
  rewrite (UW cb n HN HC HB). unfold u2_asks.
  destruct (Z.to_nat (U2_FUEL n (Prelim.zlength cb))) as [|[|F']] eqn:EF.
  1-2: exfalso; unfold U2_FUEL in EF; pose proof (zlength_nonneg' _ cb); change (@Prelim.zlength) with (@ZIface.zlength) in EF; lia.
  try rewrite EF in LA.
  cbv delta [the_zapiC] in *.
  cbn [u2_loopM bind ret lops Target.ops lib_malloc lib_free unreachable].
  set (x0 := u2_x0 zinstC n cb) in *.
  pose proof (u2_step_R n x0 true HN' UI0) as SR0.
  destruct (u2_wants zinstC x0) eqn:W0; cbn [andb orb].
  - (* the first call asks *)
    rewrite mbind_assoc. apply msim_zcalloc. intros rw. destruct rw as [pw|]; cbv beta iota delta [option_map].
    + destruct (u2_stepP zinstC true x0) as [x1|[[x' err]|]] eqn:S0.
      * (* a second call, the window held *)
        destruct SR0 as (UI1 & _).
        pose proof (u2_step_UT cb n x0 true x1 HN' HC' UI0 UT0 S0) as UT1.
        destruct (u2_two_R n cb x1 true HN' HC' HB S0) as (r1 & S1).
        pose proof (u2_step_R n x1 true HN' UI1) as SR1. rewrite S1 in SR1.
        destruct r1 as [[x'' err]|]; [| destruct SR1].
        cbn [u2_loopM bind ret lops Target.ops lib_malloc lib_free unreachable]. rewrite andb_false_r. cbv beta iota.
        rewrite !mbind_mret_eq. cbv beta iota. rewrite S1. rewrite mbind_mret_eq. cbv beta iota zeta.
        apply msim_free. intros _. apply msim_free. intros _. apply msim_ret.
        apply (u2_leaf cb n x1 x'' true err HN HC HB UI1 UT1 S1).
        rewrite LA. rewrite ZHarnessC.u2_after_S, S0, ZHarnessC.u2_after_S, S1. reflexivity.
      * (* the first call ends *)
        rewrite mbind_mret_eq. cbv beta iota zeta.
        apply msim_free. intros _. apply msim_free. intros _. apply msim_ret.
        apply (u2_leaf cb n x0 x' true err HN HC HB UI0 UT0 S0).
        rewrite LA. rewrite ZHarnessC.u2_after_S, S0. reflexivity.
      * destruct SR0.
    + (* the window refused *)
      destruct (u2_nomem_R n cb x0 HN' HC' HB RE0 W0) as (x' & SN). rewrite SN.
      rewrite mbind_mret_eq. cbv beta iota zeta. unfold lib_free_opt. cbv beta iota. rewrite mbind_mret_eq.
      apply msim_free. intros _. apply msim_ret.
      unfold u2_rel2. cbn [fst snd]. split; [reflexivity| intros E; discriminate E].
  - (* the first call does not ask *)
    rewrite mbind_mret_eq. cbv beta iota.
    destruct (u2_stepP zinstC true x0) as [x1|[[x' err]|]] eqn:S0; cbn [orb].
    + destruct SR0 as (UI1 & _).
      pose proof (u2_step_UT cb n x0 true x1 HN' HC' UI0 UT0 S0) as UT1.
      pose proof (ZHarnessC.u2_reach_step zinstC n cb x0 x1 RE0 S0) as RE1.
      cbn [u2_loopM bind ret lops Target.ops lib_malloc lib_free unreachable].
      destruct (u2_wants zinstC x1) eqn:W1; cbn [andb].
      * (* the second call asks *)
        rewrite mbind_assoc. apply msim_zcalloc. intros rw. destruct rw as [pw|]; cbv beta iota delta [option_map].
        -- destruct (u2_two_R n cb x1 true HN' HC' HB S0) as (r1 & S1).
           pose proof (u2_step_R n x1 true HN' UI1) as SR1. rewrite S1 in SR1.
           destruct r1 as [[x'' err]|]; [| destruct SR1].
           rewrite S1. rewrite mbind_mret_eq. cbv beta iota zeta.
           apply msim_free. intros _. apply msim_free. intros _. apply msim_ret.
           apply (u2_leaf cb n x1 x'' true err HN HC HB UI1 UT1 S1).
           rewrite LA. rewrite ZHarnessC.u2_after_S, S0, ZHarnessC.u2_after_S, S1. reflexivity.
        -- destruct (u2_nomem_R n cb x1 HN' HC' HB RE1 W1) as (x' & SN). rewrite SN.
           rewrite mbind_mret_eq. cbv beta iota zeta. unfold lib_free_opt. cbv beta iota. rewrite mbind_mret_eq.
           apply msim_free. intros _. apply msim_ret.
           unfold u2_rel2. cbn [fst snd]. split; [reflexivity| intros E; discriminate E].
      * (* no call asks *)
        rewrite mbind_mret_eq. cbv beta iota.
        destruct (u2_two_R n cb x1 true HN' HC' HB S0) as (r1 & S1).
        pose proof (u2_step_R n x1 true HN' UI1) as SR1. rewrite S1 in SR1.
        destruct r1 as [[x'' err]|]; [| destruct SR1].
        rewrite S1. rewrite mbind_mret_eq. cbv beta iota zeta. unfold lib_free_opt. cbv beta iota. rewrite mbind_mret_eq.
        apply msim_free. intros _. apply msim_ret.
        apply (u2_leaf cb n x1 x'' true err HN HC HB UI1 UT1 S1).
        rewrite LA. rewrite ZHarnessC.u2_after_S, S0, ZHarnessC.u2_after_S, S1. reflexivity.
    + rewrite mbind_mret_eq. cbv beta iota zeta. unfold lib_free_opt. cbv beta iota. rewrite mbind_mret_eq.
      apply msim_free. intros _. apply msim_ret.
      apply (u2_leaf cb n x0 x' true err HN HC HB UI0 UT0 S0).
      rewrite LA. rewrite ZHarnessC.u2_after_S, S0. reflexivity.
    + destruct SR0.
Qed.
End Sim.

End All.
