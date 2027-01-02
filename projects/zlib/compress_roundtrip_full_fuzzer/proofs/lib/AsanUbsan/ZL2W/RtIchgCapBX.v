(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtIchgCapBX — the B twin of                  + RtIchgAskAX + RtIchgCapAX (              ,           ;   
             s2: the cap cure, then its B twin).  NEW.  B tier only: module paths W5A.A -> W5B.A, W5D -> W5E,
      RtInflJS -> RtInflJSB; it reads no package that is not in live.
    The four model-level definitions the B tops use are restated here with the SAME bodies as their B homes, so they
    are convertible to them at the instance (the       in the lay world with those packages shows it):
    - [irepB] / [iHAB]:             's bx-r4 ZL2W/RtInflBXJK.irep / iHA (l.129-133), word for word;
    - [ichgAB]:        's          ZL2W/RtInflJAB.ichgA (l.154), word for word, with W5B's mcost;
    - [mul32_shl_powB]: RtInflJAB.mul32_shl_powA (l.86), its proof.
    Then, as at A:
    - [ipot_win C i] := C while the stream holds no window, else 0; [ichg_winB] (ICHG at ichgAB, from ASKC);
    - [askc_MB]: under irepB and the call's input facts, a window the model asks for costs at most M (the ASZ route);
    - [ichgMB i inp room fl r := Z.min (ichgAB i inp room fl r) M_win]; [ichgMB_le] (no premise: NMW3 / NMWF (b) / (c)
      at B); [ichg_capMB] (RtInflBXJK's ICHG at ichgMB, ipot := ipot_win M_win, no premise); [infj_capMB]
      (RtInflJSB.inflate_JMstmtA at ichgMB from it at ichgAB, by W5E's JM_mono). *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.HarnessSmall
  ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_infl_iface_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zr_infl_rg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtLoop Core.ZL2.I4bRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrLeave
  Core.M0J.TrCall Core.M0J.IStepE Core.M0J.IStepK Core.M0J.IWb15.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.IBrRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtInflJSB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Transparent the_zapi.

(* the body that zify_convert_to_euclidean_division_equations_flag has here comes from
  Core/ZlibSpec/zmodel/InflateCall.v *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Notation mem := (word -> option byte).

(** ** the B homes' definitions, restated with the same bodies *)
(** bx-r4 RtInflBXJK.irep / iHA *)
Definition irepB (i : IRealS.istate Core.ZL2.RtMSpec.gptr) (x : ubsan_halts.Z.ZApiInst.istream) (s_z :
  ubsan_halts.Z.InflateState.inflate_state) : Prop :=
  IStepE.IREL2 i x s_z /\ (IRealS.ii_w i = None <-> ubsan_halts.Z.InflateState.is_window_blk s_z = None).
Definition iHAB (i : IRealS.istate Core.ZL2.RtMSpec.gptr) (inb : list Z) (ao : Z) (a : option (Core.ZL2.RtMSpec.gptr *
  list Z)) (fl : Z) : Prop :=
  IRealS.ii_w i = None -> snd (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref None (IRealS.ii_x i) (IRealS.izc i inb ao) fl) <> None ->
  exists pw jw, a = Some (pw, jw).
(**          RtInflJAB.ichgA, at W5B's mcost *)
Definition ichgAB (i : IRealS.istate Core.ZL2.RtMSpec.gptr) (inp : list Z) (room fl : Z) (_ : Z * IRealS.istate
  Core.ZL2.RtMSpec.gptr * Z * list Z) : Z :=
  match Core.ZL2.RtMSpec.iask i inp room fl with Some n => mcost n | None => 0 end.
(**          RtInflJAB.mul32_shl_powA *)
Lemma mul32_shl_powB : forall w, w = 0 \/ 8 <= w <= 23 -> ubsan_halts.ZlibSpec.zmodel.ZIface.mul32
  (ubsan_halts.ZlibSpec.zmodel.ZIface.shl32 1 w) 1 = 2 ^ w.
Proof.
  intros w H. assert (R : 0 <= w <= 23) by lia.
  assert (B : 0 <= 2 ^ w < 2 ^ 32) by (split; [apply Z.pow_nonneg; lia| apply Z.pow_lt_mono_r; lia]).
  unfold ubsan_halts.ZlibSpec.zmodel.ZIface.mul32, ubsan_halts.ZlibSpec.zmodel.ZIface.shl32,
    ubsan_halts.ZlibSpec.zmodel.ZIface.wrap32. change 4294967295 with (Z.ones 32).
  rewrite Z.shiftl_1_l by lia. rewrite !Z.land_ones by lia. rewrite Z.mul_1_r.
  repeat rewrite (Z.mod_small (2 ^ w) (2 ^ 32)) by exact B. reflexivity.
Qed.

(** ** the window potential (RtIchgWinAX at B) *)
Definition ipot_win (C : Z) (i : IRealS.istate Core.ZL2.RtMSpec.gptr) : Z :=
  match IRealS.ii_w i with None => C | Some _ => 0 end.

Lemma ipot_win_le : forall C j, 0 <= C -> ipot_win C j <= C.
Proof. intros C j H. unfold ipot_win. destruct (IRealS.ii_w j); lia. Qed.

Lemma ipot_win_some : forall C j w, IRealS.ii_w j = Some w -> ipot_win C j = 0.
Proof. intros C j w E. unfold ipot_win. rewrite E. reflexivity. Qed.

Lemma ipot_win_none : forall C j, IRealS.ii_w j = None -> ipot_win C j = C.
Proof. intros C j E. unfold ipot_win. rewrite E. reflexivity. Qed.

Lemma ic_at_nok : forall (i : IRealS.istate Core.ZL2.RtMSpec.gptr) inb ao a fl rc i1 used outb,
  IRealS.izc_ok inb ao = false -> Core.ZL2.RtMSpec.ic_at i inb ao a fl = (rc, i1, used, outb) -> i1 = i.
Proof.
  intros i inb ao a fl rc i1 used outb EZ EIC.
  unfold Core.ZL2.RtMSpec.ic_at, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I4bRun.zstep in EIC.
  rewrite EZ in EIC. cbv beta iota delta [negb] in EIC.
  pose proof (f_equal (fun t => snd (fst (fst t))) EIC) as E2. cbn in E2. symmetry. exact E2.
Qed.

Lemma ic_at_keep : forall (i : IRealS.istate Core.ZL2.RtMSpec.gptr) w inb ao a fl rc i1 used outb,
  IRealS.izc_ok inb ao = true -> IRealS.ii_w i = Some w ->
  Core.ZL2.RtMSpec.ic_at i inb ao a fl = (rc, i1, used, outb) -> IRealS.ii_w i1 = Some w.
Proof.
  intros i w inb ao a fl rc i1 used outb EZ EW EIC.
  unfold Core.ZL2.RtMSpec.ic_at, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I4bRun.zstep in EIC.
  rewrite EZ in EIC. cbv beta iota zeta delta [negb] in EIC. rewrite EW in EIC. cbv beta iota in EIC.
  unfold IRealS.ifin in EIC. revert EIC. destruct (fst _) as [s' zr]. intros EIC.
  pose proof (f_equal (fun t => snd (fst (fst t))) EIC) as E2. cbn in E2. rewrite <- E2. reflexivity.
Qed.

Lemma ic_at_grant : forall (i : IRealS.istate Core.ZL2.RtMSpec.gptr) inb ao pw jw fl n rc i1 used outb,
  IRealS.izc_ok inb ao = true -> IRealS.ii_w i = None ->
  Core.ZL2.RtMSpec.iask i inb ao fl = Some n ->
  Core.ZL2.RtMSpec.ic_at i inb ao (Some (pw, jw)) fl = (rc, i1, used, outb) ->
  IRealS.ii_w i1 = Some pw.
Proof.
  intros i inb ao pw jw fl n rc i1 used outb EZ EW ASK EIC.
  unfold Core.ZL2.RtMSpec.iask in ASK.
  rewrite EZ, EW in ASK. cbv beta iota delta [negb] in ASK.
  unfold Core.ZL2.RtMSpec.ic_at, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I4bRun.zstep in EIC.
  rewrite EZ in EIC. cbv beta iota zeta delta [negb] in EIC. rewrite EW in EIC. cbv beta iota in EIC.
  rewrite ASK in EIC. cbv beta iota in EIC.
  unfold IRealS.ifin in EIC. revert EIC. destruct (fst _) as [s' zr]. intros EIC.
  pose proof (f_equal (fun t => snd (fst (fst t))) EIC) as E2. cbn in E2. rewrite <- E2. reflexivity.
Qed.

Theorem ichg_winB : forall (C : Z), 0 <= C ->
  (forall (i : IRealS.istate Core.ZL2.RtMSpec.gptr) (x : ubsan_halts.Z.ZApiInst.istream) (s_z :
    ubsan_halts.Z.InflateState.inflate_state) (inb : list Z) (ao fl n : Z),
     irepB i x s_z ->
     0 <= fl <= 6 -> 0 <= ao < 2 ^ 31 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtLoop.rlen
       inb < 2 ^ 31 ->
     Forall (fun v => 0 <= v < 256) inb ->
     Core.ZL2.RtMSpec.iask i inb ao fl = Some n -> mcost n <= C) ->
  forall (i : IRealS.istate Core.ZL2.RtMSpec.gptr) (x : ubsan_halts.Z.ZApiInst.istream) (s_z :
    ubsan_halts.Z.InflateState.inflate_state) (inb : list Z) (ao fl : Z)
         (a : option (Core.ZL2.RtMSpec.gptr * list Z)) (rc : Z) (i1 : IRealS.istate Core.ZL2.RtMSpec.gptr) (used : Z)
           (outb : list Z),
  irepB i x s_z -> iHAB i inb ao a fl ->
  0 <= fl <= 6 -> 0 <= ao < 2 ^ 31 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtLoop.rlen inb
    < 2 ^ 31 ->
  Forall (fun v => 0 <= v < 256) inb ->
  Core.ZL2.RtMSpec.ic_at i inb ao a fl = (rc, i1, used, outb) ->
  ichgAB i inb ao fl (rc, i1, used, outb) + ipot_win C i1 <= ipot_win C i.
Proof.
  intros C C0 ASKC i x s_z inb ao fl a rc i1 used outb IR HA FL AO RL BY EIC.
  pose proof (ipot_win_le C i1 C0) as BND.
  unfold ichgAB.
  case_eq (Core.ZL2.RtMSpec.iask i inb ao fl); [intros n ASK | intros ASK]; cbv beta iota.
  - pose proof (ASKC i x s_z inb ao fl n IR FL AO RL BY ASK) as MC.
    assert (EZ : IRealS.izc_ok inb ao = true).
    { case_eq (IRealS.izc_ok inb ao); intros EZ; [reflexivity|].
      unfold Core.ZL2.RtMSpec.iask in ASK. rewrite EZ in ASK.
      cbv beta iota delta [negb] in ASK. discriminate ASK. }
    assert (EW : IRealS.ii_w i = None).
    { case_eq (IRealS.ii_w i); [intros w EW| intros EW; reflexivity].
      unfold Core.ZL2.RtMSpec.iask in ASK. rewrite EZ, EW in ASK.
      cbv beta iota delta [negb] in ASK. discriminate ASK. }
    assert (ASK' := ASK).
    unfold Core.ZL2.RtMSpec.iask in ASK'. rewrite EZ, EW in ASK'.
    cbv beta iota delta [negb] in ASK'.
    destruct (HA EW ltac:(rewrite ASK'; discriminate)) as (pw & jw & EA). subst a.
    rewrite (ipot_win_some C i1 pw (ic_at_grant i inb ao pw jw fl n rc i1 used outb EZ EW ASK EIC)).
    rewrite (ipot_win_none C i EW). lia.
  - case_eq (IRealS.izc_ok inb ao); intros EZ.
    + case_eq (IRealS.ii_w i); [intros w EW| intros EW].
      * rewrite (ipot_win_some C i1 w (ic_at_keep i w inb ao a fl rc i1 used outb EZ EW EIC)).
        rewrite (ipot_win_some C i w EW). lia.
      * rewrite (ipot_win_none C i EW). lia.
    + rewrite (ic_at_nok i inb ao a fl rc i1 used outb EZ EIC). lia.
Qed.

(** ** the ask size at M (RtIchgAskAX at B) *)
Definition M_win : Z := 1150287872.

Lemma mcost_pow_le : forall w, 0 <= w <= 23 -> mcost (2 ^ w) <= M_win.
Proof.
  intros w Hw. unfold M_win.
  assert (P1 : 0 < 2 ^ w) by (apply Z.pow_pos_nonneg; lia).
  assert (P2 : 2 ^ w <= 2 ^ 23) by (apply Z.pow_le_mono_r; lia).
  replace (2 ^ 23) with 8388608 in P2 by reflexivity.
  unfold mcost. destruct (2 ^ w <=? 64512) eqn:E; lia.
Qed.

Theorem askc_MB : forall (i : IRealS.istate Core.ZL2.RtMSpec.gptr) (x : ubsan_halts.Z.ZApiInst.istream)
    (s_z : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.InflateState.inflate_state) (inp :
      list Z) (room fl n : Z),
  irepB i x s_z ->
  0 <= fl <= 6 -> 0 <= room < 2 ^ 31 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtLoop.rlen
    inp < 2 ^ 31 ->
  Forall (fun v => 0 <= v < 256) inp ->
  Core.ZL2.RtMSpec.iask i inp room fl = Some n -> mcost n <= M_win.
Proof.
  intros i x s_z inp room fl n (HR2 & _) RFL RRM RIN BYTF ASK0.
  pose proof HR2 as (IRz & ATz & ETR & EZS & SINVi & ZRNG).
  assert (ETI : IRealS.i_tin i = i_total_in the_zapi x).
  { unfold IRealS.i_tin. rewrite <- EZS. unfold the_zapi.
    cbn [i_total_in ubsan_halts.Z.ZApiInst.zinst trZS ubsan_halts.ZlibSpec.zmodel.ZIface.zs_total_in]. reflexivity. }
  assert (RTI : 0 <= i_total_in the_zapi x < 2 ^ 64).
  { rewrite <- ETI. unfold IRealS.i_tin. destruct ZRNG as (R1 & _). exact R1. }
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
  unfold Core.ZL2.RtMSpec.iask in ASK0.
  rewrite HOK in ASK0. cbv beta iota delta [negb] in ASK0.
  case_eq (IRealS.ii_w i); [intros pw EW | intros EW]; rewrite EW in ASK0; cbv beta iota in ASK0;
    [discriminate ASK0|].
  rename ASK0 into EA.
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
  lazymatch type of WRB with
  | ?w = 0 \/ _ =>
      assert (EN : n = 2 ^ w) by (rewrite N1; apply mul32_shl_powB; exact WRB);
      rewrite EN; apply mcost_pow_le; lia
  end.
Qed.

Theorem ichg_winMB : forall (i : IRealS.istate Core.ZL2.RtMSpec.gptr) (x : ubsan_halts.Z.ZApiInst.istream) (s_z :
  ubsan_halts.Z.InflateState.inflate_state) (inb : list Z) (ao fl : Z)
    (a : option (Core.ZL2.RtMSpec.gptr * list Z)) (rc : Z) (i1 : IRealS.istate Core.ZL2.RtMSpec.gptr) (used : Z) (outb :
      list Z),
  irepB i x s_z -> iHAB i inb ao a fl ->
  0 <= fl <= 6 -> 0 <= ao < 2 ^ 31 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtLoop.rlen inb
    < 2 ^ 31 ->
  Forall (fun v => 0 <= v < 256) inb ->
  Core.ZL2.RtMSpec.ic_at i inb ao a fl = (rc, i1, used, outb) ->
  ichgAB i inb ao fl (rc, i1, used, outb) + ipot_win M_win i1 <= ipot_win M_win i.
Proof. apply (ichg_winB M_win); [unfold M_win; lia| exact askc_MB]. Qed.

(** ** the cap (RtIchgCapAX at B) *)
Definition ichgMB (i : IRealS.istate Core.ZL2.RtMSpec.gptr) (inp : list Z) (room fl : Z) (r : Z * IRealS.istate
  Core.ZL2.RtMSpec.gptr * Z * list Z)
  : Z := Z.min (ichgAB i inp room fl r) M_win.

Lemma ichgMB_le : forall i inp room fl r, ichgMB i inp room fl r <= M_win.
Proof. intros. unfold ichgMB. apply Z.le_min_r. Qed.

Lemma ichgMB_le_A : forall i inp room fl r, ichgMB i inp room fl r <= ichgAB i inp room fl r.
Proof. intros. unfold ichgMB. apply Z.le_min_l. Qed.

Lemma ichgMB_eq : forall (i : IRealS.istate Core.ZL2.RtMSpec.gptr) (x : ubsan_halts.Z.ZApiInst.istream) (s_z :
  ubsan_halts.Z.InflateState.inflate_state) inp room fl r,
  irepB i x s_z -> 0 <= fl <= 6 -> 0 <= room < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtLoop.rlen inp < 2 ^ 31 ->
  Forall (fun v => 0 <= v < 256) inp ->
  ichgMB i inp room fl r = ichgAB i inp room fl r.
Proof.
  intros i x s_z inp room fl r IR RFL RRM RIN BYTF. unfold ichgMB. apply Z.min_l.
  unfold ichgAB. case_eq (Core.ZL2.RtMSpec.iask i inp room fl).
  - intros n EA. exact (askc_MB i x s_z inp room fl n IR RFL RRM RIN BYTF EA).
  - intros _. unfold M_win. lia.
Qed.

(** RtInflBXJK's ICHG (l.191-195) at ichg := ichgMB, ipot := ipot_win M_win: no premise *)
Lemma ichg_capMB : forall (i : IRealS.istate Core.ZL2.RtMSpec.gptr) (x : ubsan_halts.Z.ZApiInst.istream) (s_z :
  ubsan_halts.Z.InflateState.inflate_state) (inb : list Z) (ao fl : Z)
    (a : option (Core.ZL2.RtMSpec.gptr * list Z)) (rc : Z) (i1 : IRealS.istate Core.ZL2.RtMSpec.gptr) (used : Z) (outb :
      list Z),
  irepB i x s_z -> iHAB i inb ao a fl -> 0 <= fl <= 6 -> 0 <= ao < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtLoop.rlen inb < 2 ^ 31 -> Forall (fun v => 0 <= v
    < 256) inb ->
  Core.ZL2.RtMSpec.ic_at i inb ao a fl = (rc, i1, used, outb) ->
  ichgMB i inb ao fl (rc, i1, used, outb) + ipot_win M_win i1 <= ipot_win M_win i.
Proof.
  intros i x s_z inb ao fl a rc i1 used outb IR HA RFL RAO RIN BYTF EIC.
  pose proof (ichg_winMB i x s_z inb ao fl a rc i1 used outb IR HA RFL RAO RIN BYTF EIC) as H.
  pose proof (ichgMB_le_A i inb ao fl (rc, i1, used, outb)) as H2. lia.
Qed.

(** INFJ at ichgMB from INFJ at ichgAB (RtInflJSB's J statement, W5E's JM_mono) *)
Section CapJB.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_sig.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RtMSpecA.rzc_specA cu u2win).
Variable isr : RtMProg.zIS zA -> mem -> Z -> Prop.
Variable isown : RtMProg.zIS zA -> list (Core.ZL2.RtMSpec.gptr * Z).
Variable icost : Z -> Z -> Z.
Hypothesis ISRZ : forall (i : RtMProg.zIS zA) (m : mem) (S : Z), isr i m S -> exists x s_z, irepB i x s_z.

Lemma infj_capMB :
  RtInflJSB.inflate_JMstmtA step nexit silent MR RT cu u2win isr isown icost ichgAB ->
  RtInflJSB.inflate_JMstmtA step nexit silent MR RT cu u2win isr isown icost ichgMB.
Proof using CE__ AR__ step nexit silent MR RT cu u2win isr isown icost ISRZ.
  intros INF. unfold RtInflJSB.inflate_JMstmtA in *.
  intros fl Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S P Q
    room base i inp p1 p2 lo s.
  intros RFL H0 H1 H2 FC PUB ISR LVP SOK ENV UW BYT BYTF INP WR Q0 INQ SEP RIN RRM LVM CR.
  pose proof (INF fl Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                m S P Q room base i inp p1 p2 lo s
                RFL H0 H1 H2 FC PUB ISR LVP SOK ENV UW BYT BYTF INP WR Q0 INQ SEP RIN RRM LVM CR) as J.
  destruct (ISRZ i m S ISR) as (x & s_z & IR).
  eapply JM_mono; [exact J|].
  intros [[[rc i1] used] outb] s' Σ' ms' HP.
  unfold RtInflJSB.inflJ_post in HP |- *. cbv beta iota in HP |- *.
  rewrite (ichgMB_eq i x s_z inp room fl (rc, i1, used, outb) IR RFL RRM RIN BYTF).
  exact HP.
Qed.

End CapJB.
