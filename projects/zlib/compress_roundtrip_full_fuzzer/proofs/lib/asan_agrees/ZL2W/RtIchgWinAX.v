(* r2 (                     ,           s1): ASKC / ASK64 also take the call's input facts ICHG carries (0 <= fl <= 6,
   0 <= ao < 2^31, rlen inb < 2^31, bytes < 256), which the live derivation of the ask size needs (ZL2W/RtIchgAskAX) *)
(** * ZL2W.RtIchgWinAX — ICHG / ICHGF, the inflate potential's charge law of ZL2W/RtInflAXJK (its Section hypothesis
      ICHG, l.189), at the WINDOW POTENTIAL (              ,           ;           s2: ICHGF is               's, ICHG
      g-residue's; one lemma serves both when texts 4 and 5 take the same ipot).  NEW.
    [ipot_win C i] := C while the stream holds no window ([ii_w i = None]), else 0.
    [ichg_win]: ICHG at ichg := RtInflJA.ichgA and ipot := ipot_win C, from 0 <= C and ONE premise [ASKC]: every window
    the model asks for under the rep costs at most C.  The rest is the model's own definitions (ZL2/RtMSpec.iask /
    ic_at, ZL2/I4bRun.zstep, GzI/IRealS.ifin) and the grant premise iHA:
    - izc_ok fails: iask is None (charge 0) and zstep returns the state unchanged;
    - a window exists: iask is None, and zstep passes the window to ifin, so the new state keeps it (both potentials 0);
    - no window and the model asks n: iHA gives a grant, zstep installs it, so the new state holds a window (potential
      0) and the charge is mcost n <= C;
    - no window and no ask: charge 0, and the new potential is C or 0.
    [ichg_win27]: the same at C = 2 ^ 27 from "every ask is at most 64512 bytes" (mcost n = 2 ^ 27 there), which an
    is_wbits <= 15 lemma gives (zlib asks 1 << wbits). *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I4bRun.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflAXJK.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Local Open Scope Z_scope.

Definition ipot_win (C : Z) (i : istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) : Z :=
  match ii_w i with None => C | Some _ => 0 end.

Lemma ipot_win_le : forall C j, 0 <= C -> ipot_win C j <= C.
Proof. intros C j H. unfold ipot_win. destruct (ii_w j); lia. Qed.

Lemma ipot_win_some : forall C j w, ii_w j = Some w -> ipot_win C j = 0.
Proof. intros C j w E. unfold ipot_win. rewrite E. reflexivity. Qed.

Lemma ipot_win_none : forall C j, ii_w j = None -> ipot_win C j = C.
Proof. intros C j E. unfold ipot_win. rewrite E. reflexivity. Qed.

(** the new state of an ic_at call: the state itself when izc_ok fails *)
Lemma ic_at_nok : forall (i : istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) inb ao a fl rc i1 used outb,
  izc_ok inb ao = false ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.ic_at i inb ao a fl = (rc, i1, used, outb) -> i1 = i.
Proof.
  intros i inb ao a fl rc i1 used outb EZ EIC.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.ic_at, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I4bRun.zstep in EIC.
  rewrite EZ in EIC. cbv beta iota delta [negb] in EIC.
  pose proof (f_equal (fun t => snd (fst (fst t))) EIC) as E2. cbn in E2. symmetry. exact E2.
Qed.

(** ... and it keeps a window it has *)
Lemma ic_at_keep : forall (i : istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) w inb ao a fl rc i1 used outb,
  izc_ok inb ao = true -> ii_w i = Some w ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.ic_at i inb ao a fl = (rc, i1, used, outb) -> ii_w i1 = Some w.
Proof.
  intros i w inb ao a fl rc i1 used outb EZ EW EIC.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.ic_at, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I4bRun.zstep in EIC.
  rewrite EZ in EIC. cbv beta iota zeta delta [negb] in EIC. rewrite EW in EIC. cbv beta iota in EIC.
  unfold ifin in EIC. revert EIC. destruct (fst _) as [s' zr]. intros EIC.
  pose proof (f_equal (fun t => snd (fst (fst t))) EIC) as E2. cbn in E2. rewrite <- E2. reflexivity.
Qed.

(** ... and installs the grant when the model asks *)
Lemma ic_at_grant : forall (i : istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) inb ao pw jw fl n rc i1 used outb,
  izc_ok inb ao = true -> ii_w i = None ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.iask i inb ao fl = Some n ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.ic_at i inb ao (Some (pw, jw)) fl = (rc, i1, used, outb) ->
  ii_w i1 = Some pw.
Proof.
  intros i inb ao pw jw fl n rc i1 used outb EZ EW ASK EIC.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.iask in ASK.
  rewrite EZ, EW in ASK. cbv beta iota delta [negb] in ASK.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.ic_at, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.I4bRun.zstep in EIC.
  rewrite EZ in EIC. cbv beta iota zeta delta [negb] in EIC. rewrite EW in EIC. cbv beta iota in EIC.
  rewrite ASK in EIC. cbv beta iota in EIC.
  unfold ifin in EIC. revert EIC. destruct (fst _) as [s' zr]. intros EIC.
  pose proof (f_equal (fun t => snd (fst (fst t))) EIC) as E2. cbn in E2. rewrite <- E2. reflexivity.
Qed.

Theorem ichg_win : forall (C : Z), 0 <= C ->
  (forall (i : istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (x : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.istream)
          (s_z : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.inflate_state) (inb : list Z) (ao fl n : Z),
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflAXJK.irep i x s_z ->
     0 <= fl <= 6 -> 0 <= ao < 2 ^ 31 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtLoop.rlen inb < 2 ^ 31 ->
     Forall (fun v => 0 <= v < 256) inb ->
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.iask i inb ao fl = Some n ->
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.mcost n <= C) ->
  forall (i : istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (x : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.istream)
         (s_z : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.inflate_state) (inb : list Z) (ao fl : Z)
         (a : option (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * list Z)) (rc : Z)
         (i1 : istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (used : Z) (outb : list Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflAXJK.irep i x s_z ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflAXJK.iHA i inb ao a fl ->
  0 <= fl <= 6 -> 0 <= ao < 2 ^ 31 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtLoop.rlen inb < 2 ^ 31 ->
  Forall (fun v => 0 <= v < 256) inb ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.ic_at i inb ao a fl = (rc, i1, used, outb) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflJA.ichgA i inb ao fl (rc, i1, used, outb) + ipot_win C i1
    <= ipot_win C i.
Proof.
  intros C C0 ASKC i x s_z inb ao fl a rc i1 used outb IR HA FL AO RL BY EIC.
  pose proof (ipot_win_le C i1 C0) as BND.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflJA.ichgA.
  case_eq (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.iask i inb ao fl); [intros n ASK | intros ASK]; cbv beta iota.
  - (* the model asks n: izc_ok holds, no window, and the grant installs one *)
    pose proof (ASKC i x s_z inb ao fl n IR FL AO RL BY ASK) as MC.
    assert (EZ : izc_ok inb ao = true).
    { case_eq (izc_ok inb ao); intros EZ; [reflexivity|].
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.iask in ASK. rewrite EZ in ASK.
      cbv beta iota delta [negb] in ASK. discriminate ASK. }
    assert (EW : ii_w i = None).
    { case_eq (ii_w i); [intros w EW| intros EW; reflexivity].
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.iask in ASK. rewrite EZ, EW in ASK.
      cbv beta iota delta [negb] in ASK. discriminate ASK. }
    assert (ASK' := ASK).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.iask in ASK'. rewrite EZ, EW in ASK'.
    cbv beta iota delta [negb] in ASK'.
    destruct (HA EW ltac:(rewrite ASK'; discriminate)) as (pw & jw & EA). subst a.
    rewrite (ipot_win_some C i1 pw (ic_at_grant i inb ao pw jw fl n rc i1 used outb EZ EW ASK EIC)).
    rewrite (ipot_win_none C i EW). lia.
  - (* no ask: charge 0; the new potential is <= C, and a window the state has is kept *)
    case_eq (izc_ok inb ao); intros EZ.
    + case_eq (ii_w i); [intros w EW| intros EW].
      * rewrite (ipot_win_some C i1 w (ic_at_keep i w inb ao a fl rc i1 used outb EZ EW EIC)).
        rewrite (ipot_win_some C i w EW). lia.
      * rewrite (ipot_win_none C i EW). lia.
    + rewrite (ic_at_nok i inb ao a fl rc i1 used outb EZ EIC). lia.
Qed.

(** at C = 2 ^ 27: every ask at most 64512 bytes costs mcost = 2 ^ 27 *)
Theorem ichg_win27 :
  (forall (i : istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (x : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.istream)
          (s_z : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.inflate_state) (inb : list Z) (ao fl n : Z),
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflAXJK.irep i x s_z ->
     0 <= fl <= 6 -> 0 <= ao < 2 ^ 31 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtLoop.rlen inb < 2 ^ 31 ->
     Forall (fun v => 0 <= v < 256) inb ->
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.iask i inb ao fl = Some n -> n <= 64512) ->
  forall (i : istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (x : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.istream)
         (s_z : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.inflate_state) (inb : list Z) (ao fl : Z)
         (a : option (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * list Z)) (rc : Z)
         (i1 : istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (used : Z) (outb : list Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflAXJK.irep i x s_z ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflAXJK.iHA i inb ao a fl ->
  0 <= fl <= 6 -> 0 <= ao < 2 ^ 31 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtLoop.rlen inb < 2 ^ 31 ->
  Forall (fun v => 0 <= v < 256) inb ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.ic_at i inb ao a fl = (rc, i1, used, outb) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflJA.ichgA i inb ao fl (rc, i1, used, outb) + ipot_win (2 ^ 27) i1
    <= ipot_win (2 ^ 27) i.
Proof.
  intros ASK64. apply (ichg_win (2 ^ 27)); [lia|].
  intros i x s_z inb ao fl n IR FL AO RL BY ASK. pose proof (ASK64 i x s_z inb ao fl n IR FL AO RL BY ASK) as H.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.mcost.
  replace (n <=? 64512) with true by (symmetry; apply Z.leb_le; exact H). lia.
Qed.
