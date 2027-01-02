(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtIchgAskAX — the ask-size premise of ZL2W/RtIchgWinAX at C = M, from laws already in live, and ICHG /
      ICHGF with NO premise (              ,           ;           s1: settle the caveat).  NEW.
    M := 1,150,287,872 = mcost (2 ^ 23), the max of mcost (2 ^ w) over the windows the rep allows (g-residue       ).
    - [mcost_pow_le]: mcost (2 ^ w) <= M for 0 <= w <= 23 (2 ^ 27 up to 64512 bytes; 64 (2 n + 1196032) above);
    - [askc_M]: under irep and the call's input facts, a window the model asks for costs at most M.  The steps are
      live ZL2W/RtInflJA's (inflate_JMA, its assert ASZ), as a standalone lemma: the call's izc facts and its spec-model
      translation (M0J/IStepE.call_cpre, M0J/TrCall.tr_inflate_p), the POST state's window-bits range from the spec
      model's invariant (M0J/IStepE.spec_post: 0 or 8..23), and the asked size (M0J/IWb15.ask_n_wbits with
      RtInflJA.mul32_shl_powA: n = 2 ^ w);
    - [ichg_winM]: RtInflAXJK's ICHG at ichg := RtInflJA.ichgA and ipot := RtIchgWinAX.ipot_win M, with no premise:
      RtIchgWinAX.ichg_win at M with askc_M. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMProg.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.HarnessSmall
  ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zg_infl_iface_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zr_infl_rg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrLeave
  Core.M0J.TrCall Core.M0J.IStepE Core.M0J.IStepK Core.M0J.IWb15.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.IBrRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZG.RefInflateEqU
  ubsan_halts.ZG.RefInflateEqD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtInflJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtInflAXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtIchgWinAX.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Transparent the_zapi.

Definition M_win : Z := 1150287872.

Lemma mcost_pow_le : forall w, 0 <= w <= 23 -> mcost (2 ^ w) <= M_win.
Proof.
  intros w Hw. unfold M_win.
  assert (P1 : 0 < 2 ^ w) by (apply Z.pow_pos_nonneg; lia).
  assert (P2 : 2 ^ w <= 2 ^ 23) by (apply Z.pow_le_mono_r; lia).
  replace (2 ^ 23) with 8388608 in P2 by reflexivity.
  unfold mcost. destruct (2 ^ w <=? 64512) eqn:E; lia.
Qed.

Theorem askc_M : forall (i : IRealS.istate
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) (x : ubsan_halts.Z.ZApiInst.istream)
    (s_z : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.InflateState.inflate_state) (inp :
      list Z) (room fl n : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflAXJK.irep i x s_z ->
  0 <= fl <= 6 -> 0 <= room < 2 ^ 31 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtLoop.rlen
    inp < 2 ^ 31 ->
  Forall (fun v => 0 <= v < 256) inp ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.iask i inp room fl = Some n -> mcost n <=
    M_win.
Proof.
  intros i x s_z inp room fl n (HR2 & _) RFL RRM RIN BYTF ASK0.
  pose proof HR2 as (IRz & ATz & ETR & EZS & SINVi & ZRNG).
  (* the total-in range of the call (RtInflJA's ETI / RTI) *)
  assert (ETI : IRealS.i_tin i = i_total_in the_zapi x).
  { unfold IRealS.i_tin. rewrite <- EZS. unfold the_zapi.
    cbn [i_total_in ubsan_halts.Z.ZApiInst.zinst trZS ubsan_halts.ZlibSpec.zmodel.ZIface.zs_total_in]. reflexivity. }
  assert (RTI : 0 <= i_total_in the_zapi x < 2 ^ 64).
  { rewrite <- ETI. unfold IRealS.i_tin. destruct ZRNG as (R1 & _). exact R1. }
  (* route (A)'s call facts (RtInflJA's HOK / HC / HZC) *)
  assert (HOK : IRealS.izc_ok inp room = true).
  { unfold IRealS.izc_ok. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtLoop.rlen in RIN.
    apply andb_true_iff. split; [apply andb_true_iff; split|].
    - apply Z.ltb_lt. lia.
    - apply Z.leb_le. lia.
    - apply Z.ltb_lt. lia. }
  assert (HC : IRealS.izc i inp room
               = trZC (ubsan_halts.Z.ZApiInst.zi_zcall
                 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp) x
                 (ubsan_halts.Z.ZIface.zlength inp) room)).
  { rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zcallP_fl inp x room (proj1
    RTI)).
    unfold IRealS.izc, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zi_zcallP, trZC.
    cbn [ubsan_halts.Z.ZIface.zc_input ubsan_halts.Z.ZIface.zc_avail_out ubsan_halts.Z.ZIface.zc_strm].
    rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.IBrRT.bytes_mod_id inp BYTF), EZS.
      reflexivity. }
  assert (HZC : ubsan_halts.Z.RefInflateEqS.ZC (ubsan_halts.Z.ZApiInst.zi_zcall
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp) x
    (ubsan_halts.Z.ZIface.zlength inp) room)).
  { rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zcallP_fl inp x room (proj1
    RTI)).
    unfold ubsan_halts.Z.RefInflateEqS.ZC,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.zi_zcallP. cbn
      [ubsan_halts.Z.ZIface.zc_input ubsan_halts.Z.ZIface.zc_avail_out].
    unfold ubsan_halts.Z.ZIface.zlength, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtLoop.rlen
      in *. split; [lia|]. split; [lia| exact BYTF]. }
  (* the model asks: no window, and the spec model's leave asks n *)
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.iask in ASK0.
  rewrite HOK in ASK0. cbv beta iota delta [negb] in ASK0.
  case_eq (IRealS.ii_w i); [intros pw EW | intros EW]; rewrite EW in ASK0; cbv beta iota in ASK0;
    [discriminate ASK0|].
  rename ASK0 into EA.
  (* RtInflJA's ASZ, to the post state's window bits *)
  pose proof (call_cpre i x s_z inp room
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp)
    (ubsan_halts.Z.ZIface.zlength inp) room
                HR2 HOK HC HZC) as CP.
  pose proof (tr_inflate_p (ubsan_halts.ZG.ZTaintI.wans_g (fun _ => 0) true) s_z
                (ubsan_halts.Z.ZApiInst.zi_zcall
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp) x
                  (ubsan_halts.Z.ZIface.zlength inp) room) fl CP)
    as (_ & TR).
  assert (NN : ubsan_halts.ZG.ZTaintI.wans_g (fun _ => 0) true <> None) by (unfold ubsan_halts.ZG.ZTaintI.wans_g;
    discriminate).
  specialize (TR (or_introl NN)).
  pose proof (ask_n_wbits (ubsan_halts.ZG.ZTaintI.wans_g (fun _ => 0) true) (IRealS.ii_x i) (IRealS.izc i inp room) fl n
    EA) as N1.
  rewrite <- ETR, HC in N1. rewrite TR in N1. cbn [fst trIS ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits] in N1.
  pose proof HR2 as (HIR & HT & _ & _ & HSI & HG).
  destruct (izc_facts i inp room HOK HG) as [ZC N4].
  rewrite <- ETR in HSI. rewrite HC in ZC, N4.
  pose proof (spec_post (ubsan_halts.ZG.ZTaintI.wans_g (fun _ => 0) true) (trIS s_z)
                (trZC (ubsan_halts.Z.ZApiInst.zi_zcall
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_infl_rg.pad_in x inp) x
                  (ubsan_halts.Z.ZIface.zlength inp) room))
                fl HSI ZC N4) as [[[[SR _] _] _] _].
  rewrite TR in SR. cbn [fst] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & WRB & _).
  cbn [trIS ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits] in WRB.
  (* n = 2 ^ w at the post state's w (0 or 8..23), so mcost n <= M *)
  lazymatch type of WRB with
  | ?w = 0 \/ _ =>
      assert (EN : n = 2 ^ w)
        by (rewrite N1; apply
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJA.mul32_shl_powA; exact WRB);
      rewrite EN; apply mcost_pow_le; lia
  end.
Qed.

(** ICHG / ICHGF with no premise, at ipot := ipot_win M *)
Theorem ichg_winM :
  forall (i : IRealS.istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) (x :
    ubsan_halts.Z.ZApiInst.istream)
         (s_z : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.InflateState.inflate_state) (inb
           : list Z) (ao fl : Z)
         (a : option (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * list Z)) (rc : Z)
         (i1 : IRealS.istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) (used : Z)
           (outb : list Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflAXJK.irep i x s_z ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflAXJK.iHA i inb ao a fl ->
  0 <= fl <= 6 -> 0 <= ao < 2 ^ 31 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtLoop.rlen inb
    < 2 ^ 31 ->
  Forall (fun v => 0 <= v < 256) inb ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.ic_at i inb ao a fl = (rc, i1, used, outb)
    ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJA.ichgA i inb ao fl (rc, i1, used, outb)
    + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIchgWinAX.ipot_win M_win i1
    <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIchgWinAX.ipot_win M_win i.
Proof.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIchgWinAX.ichg_win M_win); [unfold
    M_win; lia|].
  intros i x s_z inb ao fl n IR FL AO RL BY ASK. exact (askc_M i x s_z inb ao fl n IR FL AO RL BY ASK).
Qed.
