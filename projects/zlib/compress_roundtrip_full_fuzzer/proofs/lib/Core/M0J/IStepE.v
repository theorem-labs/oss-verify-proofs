(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    (the iinit re-point,           s3, part C): REPLACE of live M0J/IStepE.v md5                                 ; the inflate arm over W5N (zlib windowBits 0 and 9..15, every window size); edits marked [C]. *)
(* unit-d            (W6 restate,          ): copy of              md5                                  by                   ; module paths of the W6 cone moved W5R -> W6 (2 refs); flush bound 0..4 -> 0..6 (0). *)
(* unit-d           , M0 inflate (d), the model step. One inflate call of rzc_spec (ZL2.I4bRun.zstep at ivar_ref,
   copied here word for word as zstepL; ZL2.RtMSpec.iask as iaskL; the two equalities are by reflexivity in a view
   over live k1r, which has ZL2) against W5R's (Zr_infl_fl.zi_inflate_fl at ok = true: rzc_spec's allocator always
   grants), through IREL2: a shadow W5 state s_z that W5's taint relation ties to W5R's canonical istream x
   (ZTaintI.IREL, RefInflateSafeTY.ATY), whose translation is rzc_spec's ii_x, with rzc_spec's own call invariant
   (UI, WCL, bits <= 39) and zstrm ranges. W5's zi_stepG_fl moves the shadow; route (A) (TrCall, TrCall2) moves
   the translation; spec/zmodel's InflateCall / InfcCall / InfcWb0 keep rzc_spec's invariant. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM
  Core.M0J.TrArms0 Core.M0J.TrArms1 Core.M0J.TrCheck Core.M0J.TrLoopI Core.M0J.TrLoopJ Core.M0J.TrLeave
  Core.M0J.TrCall Core.M0J.TrCall2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZApiInst ubsan_halts.ZG.ZTaintI
  ubsan_halts.Z.RefInflateSafeTY ubsan_halts.ZG.RefInflateEqU Core.W5N.P.Zr_infl_fl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateCall
  Core.ZlibSpec.zmodel.InfcWb0.
 Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ListNotations.
Open Scope Z_scope.

(** rzc_spec's call invariant on its inflate state, and its zstrm's ranges *)
Definition SINV (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) : Prop :=
  Core.ZlibSpec.zmodel.InflateInvCall.UI s /\ ubsan_halts.ZlibSpec.zmodel.InflateInvW.WCL s /\
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_bits s <= 39.
Definition zs_rng (z : ubsan_halts.ZlibSpec.zmodel.ZIface.zstrm) : Prop :=
  0 <= ubsan_halts.ZlibSpec.zmodel.ZIface.zs_total_in z < 2 ^ 64 /\ 0 <= ubsan_halts.ZlibSpec.zmodel.ZIface.zs_total_out
    z < 2 ^ 64 /\ 0 <= ubsan_halts.ZlibSpec.zmodel.ZIface.zs_adler z < 2 ^ 64
  /\ - 2 ^ 31 <= ubsan_halts.ZlibSpec.zmodel.ZIface.zs_data_type z < 2 ^ 31.

Lemma spec_post : forall ans s zc fl, SINV s -> Core.ZlibSpec.zmodel.InflateInvCall.zcall_ok zc ->
  ubsan_halts.ZlibSpec.zmodel.ZIface.zlength (ubsan_halts.ZlibSpec.zmodel.ZIface.zc_input zc) + 4 < 2 ^ 32 ->
  SINV (fst (fst (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref
    ans s zc fl))) /\ zs_rng (ubsan_halts.ZlibSpec.zmodel.ZIface.zr_strm (snd (fst
    (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref ans s zc
    fl)))).
Proof.
  intros ans s zc fl (U & W & B) ZC N4.
  assert (UC : Core.ZlibSpec.zmodel.InflateInvC.UIc s) by (destruct U as (U1 & U2 & _ & U4); exact (conj U1 (conj U2
    (conj B U4)))).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZlibSpec.zmodel.InflateCall.inflate_p_post
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref ans s zc fl U ZC W) as PP.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZlibSpec.zmodel.InflateCall.inflate_p_wcl
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref ans s zc fl U ZC W) as PW.
  pose proof (InfcCall.postc ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref ans s zc fl UC ZC N4 W) as PC.
  destruct (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref ans s
    zc fl) as [[s' zr] asked]. cbn [fst snd] in *.
  destruct PP as [U' (ZR & _)]. destruct PC as (_ & _ & B' & _). destruct ZR as (_ & R1 & R2 & R3 & R4).
  split; [exact (conj U' (conj PW B')) | exact (conj R1 (conj R2 (conj R3 R4)))].
Qed.

Section IStep.
Context {ptr : Type}.

(** ZL2.I4bRun.zstep at ivar_ref and ZL2.RtMSpec.iask, word for word *)
Definition zstepL (i : IRealS.istate ptr) (inb : list Z) (ao : Z) (a : option (ptr * list Z)) (fl : Z)
    : IRealS.istate ptr * Z * list Z * Z * option (list Z) :=
  if negb (IRealS.izc_ok inb ao) then (i, 0, [], ubsan_halts.ZlibSpec.zmodel.ZIface.Z_STREAM_ERROR, None) else
  let zc := IRealS.izc i inb ao in
  let r0 := ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref None
    (IRealS.ii_x i) zc fl in
  match IRealS.ii_w i with
  | Some _ => IRealS.ifin i (IRealS.ii_w i) (fst r0)
  | None =>
      match snd r0 with
      | Some n =>
          match a with
          | Some (pw, jw) => IRealS.ifin i (Some pw) (fst (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p
            ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref (Some (IRealS.IB_WINDOW, IRealS.jorc jw)) (IRealS.ii_x i)
            zc fl))
          | None => IRealS.ifin i None (IRealS.inflate_den ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref
            (IRealS.ii_x i) zc fl)
          end
      | None => IRealS.ifin i None (fst r0)
      end
  end.

Definition iaskL (i : IRealS.istate ptr) (inb : list Z) (ao fl : Z) : option Z :=
  if negb (IRealS.izc_ok inb ao) then None
  else match IRealS.ii_w i with
       | Some _ => None
       | None => snd (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p
         ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref None (IRealS.ii_x i) (IRealS.izc i inb ao) fl)
       end.

(** the relation between rzc_spec's stream and W5R's *)
Definition IREL2 (i : IRealS.istate ptr) (x : ubsan_halts.Z.ZApiInst.istream) (s_z :
  ubsan_halts.Z.InflateState.inflate_state) : Prop :=
  ubsan_halts.ZG.ZTaintI.IREL s_z x /\ ubsan_halts.Z.RefInflateSafeTY.ATY s_z /\ trIS s_z = IRealS.ii_x i /\ trZS
    (ubsan_halts.Z.ZApiInst.iz_z x) = IRealS.ii_z i
  /\ SINV (IRealS.ii_x i) /\ zs_rng (IRealS.ii_z i).

Lemma izc_facts : forall (i : IRealS.istate ptr) inb ao, IRealS.izc_ok inb ao = true -> zs_rng (IRealS.ii_z i) ->
  Core.ZlibSpec.zmodel.InflateInvCall.zcall_ok (IRealS.izc i inb ao) /\ ubsan_halts.ZlibSpec.zmodel.ZIface.zlength
    (ubsan_halts.ZlibSpec.zmodel.ZIface.zc_input (IRealS.izc i inb ao)) + 4 < 2 ^ 32.
Proof.
  intros i inb ao H (R1 & R2 & R3 & R4). unfold IRealS.izc_ok in H.
  apply andb_true_iff in H. destruct H as [H H3]. apply andb_true_iff in H. destruct H as [H1 H2].
  apply Z.ltb_lt in H1. apply Z.leb_le in H2. apply Z.ltb_lt in H3.
  unfold IRealS.izc, Core.ZlibSpec.zmodel.InflateInvCall.zcall_ok. cbn [ubsan_halts.ZlibSpec.zmodel.ZIface.zc_input
    ubsan_halts.ZlibSpec.zmodel.ZIface.zc_avail_out ubsan_halts.ZlibSpec.zmodel.ZIface.zc_strm].
  assert (EL : ubsan_halts.ZlibSpec.zmodel.ZIface.zlength (map (fun v => v mod 256) inb) = Z.of_nat (length inb))
    by (unfold ubsan_halts.ZlibSpec.zmodel.ZIface.zlength; rewrite length_map; reflexivity).
  rewrite EL. split; [| lia].
  split; [| split; [lia | split; [lia | exact (conj R1 (conj R2 (conj R3 R4)))]]].
  apply Forall_forall. intros v Hv. apply in_map_iff in Hv. destruct Hv as (u & <- & _). apply Z.mod_pos_bound. lia.
Qed.

Section Call.
  Variables (i : IRealS.istate ptr) (x : ubsan_halts.Z.ZApiInst.istream) (s_z :
    ubsan_halts.Z.InflateState.inflate_state) (inb : list Z) (ao fl : Z)
            (comprc : list Z) (ain aout : Z).
  Hypothesis HR : IREL2 i x s_z.
  Hypothesis HOK : IRealS.izc_ok inb ao = true.
  Hypothesis HC : IRealS.izc i inb ao = trZC (ubsan_halts.Z.ZApiInst.zi_zcall comprc x ain aout).
  Hypothesis HZ : ubsan_halts.Z.RefInflateEqS.ZC (ubsan_halts.Z.ZApiInst.zi_zcall comprc x ain aout).

  Let zc := ubsan_halts.Z.ZApiInst.zi_zcall comprc x ain aout.

  Lemma call_cpre : CPRE s_z zc.
  Proof.
    destruct HR as (HI & HT & HS & HZS & (U & W & B) & HG).
    destruct (izc_facts i inb ao HOK HG) as [ZC N4]. rewrite HC in ZC, N4.
    assert (INVs : ubsan_halts.Z.RefInflateSafeD.INV s_z) by (destruct HI as (_ & _ & X & _); exact X).
    split; [exact INVs|]. split; [exact HZ|].
    split; [| split; [exact ZC | split; [exact N4 | rewrite HS; exact W]]].
    rewrite HS. destruct U as (U1 & U2 & _ & U4). exact (conj U1 (conj U2 (conj B U4))).
  Qed.

  (** the ask: rzc_spec asks (window not held) exactly when W5R wants the window *)
  Lemma ask_agree : forall gw,
    (snd (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref None
      (IRealS.ii_x i) (IRealS.izc i inb ao) fl) <> None
     <-> P.Zr_infl_fl.zi_wantsG_fl fl comprc x ain aout = true)
    /\ P.Zr_infl_fl.zi_wantsG_fl fl comprc x ain aout = snd (ubsan_halts.Z.HarnessSmall.inflate_p
      (ubsan_halts.ZG.ZTaintI.wans_g gw true) s_z zc fl).
  Proof.
    intros gw. pose proof call_cpre as CP. pose proof CP as (HI & _).
    pose proof (ubsan_halts.Z.RefInflateSafeS2.INV_check s_z HI) as Hc.
    assert (HC' : IRealS.izc i inb ao = trZC zc) by exact HC.
    destruct HR as (HIR & HT & HS & _).
    destruct (P.Zr_infl_fl.zi_stepG_fl fl s_z x comprc ain aout gw true HIR HT HZ) as (s_c' & _ & _ & _ & EW).
    cbv zeta in EW. fold zc in EW.
    split; [| exact EW].
    rewrite EW, (inflate_p_ask_irrel _ s_z zc fl Hc). rewrite <- HS, HC'.
    destruct (tr_inflate_p None s_z zc fl CP) as [A _]. apply iff_sym. exact A.
  Qed.

  (** the step *)
  Theorem istep : forall (a : option (ptr * list Z)),
    (IRealS.ii_w i = None <-> ubsan_halts.Z.InflateState.is_window_blk s_z = None) ->
    (IRealS.ii_w i = None -> snd (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p
      ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref None (IRealS.ii_x i) (IRealS.izc i inb ao) fl) <> None ->
       exists pw jw, a = Some (pw, jw)) ->
    let gw := match a with Some (_, jw) => IRealS.jorc jw | None => fun _ => 0 end in
    let zr := zstepL i inb ao a fl in
    let wr := P.Zr_infl_fl.zi_inflate_fl fl comprc x ain aout true in
    let '(i1, used, outb, rc, _) := zr in
    let '(x1, ai1, ao1, bs, rc1) := wr in
    rc = rc1 /\ outb = bs /\ used = ubsan_halts.Z.ZIface.zlength (ubsan_halts.Z.ZIface.zc_input zc) - ai1 /\ ao1 = aout
      - ubsan_halts.Z.ZIface.zlength bs
    /\ IRealS.ii_s i1 = IRealS.ii_s i
    /\ IRealS.ii_w i1 = match IRealS.ii_w i with
                   | Some p => Some p
                   | None => match iaskL i inb ao fl with Some _ => option_map fst a | None => None end
                   end
    /\ exists s_z1, IREL2 i1 x1 s_z1.
  Proof.
    intros a HW HA. cbv zeta.
    pose proof call_cpre as CP. pose proof CP as (HI & _).
    pose proof (ubsan_halts.Z.RefInflateSafeS2.INV_check s_z HI) as Hc.
    assert (HC' : IRealS.izc i inb ao = trZC zc) by exact HC.
    pose proof HR as (HIR & HT & HS & HZS & HSI & HG).
    destruct (izc_facts i inb ao HOK HG) as [ZC N4]. rewrite HC' in ZC, N4. rewrite <- HS in HSI.
    set (gw := match a with Some (_, jw) => IRealS.jorc jw | None => fun _ => 0 end).
    destruct (P.Zr_infl_fl.zi_stepG_fl fl s_z x comprc ain aout gw true HIR HT HZ) as (s_c' & EZ & IR1 & AT1 & _).
    cbv zeta in EZ, IR1, AT1. fold zc in EZ, IR1, AT1. rewrite EZ.
    unfold zstepL, iaskL. rewrite HOK. cbn [negb]. cbv beta iota zeta.
    rewrite <- HS, HC'.
    destruct (tr_inflate_p None s_z zc fl CP) as [AK0 TRN0].
    assert (AK : snd (ubsan_halts.Z.HarnessSmall.inflate_p None s_z zc fl) = true <-> snd
      (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref None (trIS
      s_z) (trZC zc) fl) <> None)
      by exact AK0.
    assert (TRN : snd (ubsan_halts.Z.HarnessSmall.inflate_p None s_z zc fl) = false ->
                  fst (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p
                    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref None (trIS s_z) (trZC zc) fl)
                  = (trIS (fst (fst (ubsan_halts.Z.HarnessSmall.inflate_p None s_z zc fl))), trZR (snd (fst
                    (ubsan_halts.Z.HarnessSmall.inflate_p None s_z zc fl)))))
      by (intros X; exact (TRN0 (or_intror X))).
    clear AK0 TRN0.
    (* the finish, over abstract results (no model term is left for conversion to unfold) *)
    assert (FIN : forall (w1 : option ptr) (sR : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (zR :
      ubsan_halts.ZlibSpec.zmodel.ZIface.ZRet) (sZ : ubsan_halts.Z.InflateState.inflate_state) (zZ :
      ubsan_halts.Z.ZIface.ZRet),
              (sR, zR) = (trIS sZ, trZR zZ) -> SINV sR -> zs_rng (ubsan_halts.ZlibSpec.zmodel.ZIface.zr_strm zR) ->
              ubsan_halts.ZG.ZTaintI.IREL sZ (ubsan_halts.Z.ZApiInst.mkIZ s_c' (ubsan_halts.Z.ZIface.zr_strm zZ)) ->
                ubsan_halts.Z.RefInflateSafeTY.ATY sZ ->
              let '(i1, used, outb, rc, _) := IRealS.ifin i w1 (sR, zR) in
              rc = ubsan_halts.Z.ZIface.zr_rc zZ /\ outb = ubsan_halts.Z.ZIface.zr_output zZ /\ used =
                ubsan_halts.Z.ZIface.zr_consumed zZ
              /\ IRealS.ii_s i1 = IRealS.ii_s i /\ IRealS.ii_w i1 = w1
              /\ IREL2 i1 (ubsan_halts.Z.ZApiInst.mkIZ s_c' (ubsan_halts.Z.ZIface.zr_strm zZ)) sZ).
    { intros w1 sR zR sZ zZ E P1 P2 I1 A1. injection E as E1 E2. subst sR zR. unfold IRealS.ifin. cbv beta iota.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact I1|]. split; [exact A1|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact P1 | exact P2]. }
    destruct (IRealS.ii_w i) as [p|] eqn:EWi.
    - (* the window is held: nothing is asked, the answer is not read *)
      assert (NA : snd (ubsan_halts.Z.HarnessSmall.inflate_p None s_z zc fl) = false).
      { apply (z_held_noask None s_z zc fl CP). intros E. apply (proj2 HW) in E. discriminate E. }
      pose proof (inflate_p_irrel (ubsan_halts.ZG.ZTaintI.wans_g gw true) s_z zc fl Hc NA) as IRR.
      pose proof (TRN NA) as E. rewrite <- IRR in E.
      pose proof (spec_post None (trIS s_z) (trZC zc) fl HSI ZC N4) as [P1 P2].
      destruct (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref
        None (trIS s_z) (trZC zc) fl) as [[sR zR] aR].
      destruct (ubsan_halts.Z.HarnessSmall.inflate_p (ubsan_halts.ZG.ZTaintI.wans_g gw true) s_z zc fl) as [[sZ zZ] bZ].
      cbn [fst snd] in E, P1, P2, IR1, AT1 |- *. cbv beta iota.
      pose proof (FIN (Some p) sR zR sZ zZ E P1 P2 IR1 AT1) as F.
      destruct (IRealS.ifin i (Some p) (sR, zR)) as [[[[i1 used] outb] rc] msg].
      destruct F as (F1 & F2 & F3 & F4 & F5 & F6).
      split; [exact F1|]. split; [exact F2|]. split; [rewrite F3; lia|].
      split; [reflexivity|]. split; [exact F4|]. split; [exact F5|]. eexists. exact F6.
    - destruct (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref
      None (trIS s_z) (trZC zc) fl) as [[sN zN] askN] eqn:EN.
      destruct askN as [n|]; cbn [fst snd] in AK, TRN |- *.
      + (* asked: rzc_spec grants *)
        destruct (HA eq_refl ltac:(rewrite <- HS, HC', EN; cbn [snd]; discriminate)) as (pw & jw & ->).
        cbv beta iota.
        pose proof (tr_inflate_p (ubsan_halts.ZG.ZTaintI.wans_g gw true) s_z zc fl CP) as T0.
        pose proof (proj2 T0) as T1. clear T0.
        assert (X1 : ubsan_halts.ZG.ZTaintI.wans_g gw true <> None) by (unfold ubsan_halts.ZG.ZTaintI.wans_g;
          discriminate).
        pose proof (T1 (or_introl X1)) as E0. clear T1 X1.
        assert (EA : forall A, A = ubsan_halts.ZG.ZTaintI.wans_g gw true ->
                  fst (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p
                    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref A (trIS s_z) (trZC zc) fl)
                  = fst (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p
                    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref (ubsan_halts.ZG.ZTaintI.wans_g gw true) (trIS s_z)
                    (trZC zc) fl))
          by (intros A HA'; rewrite HA'; reflexivity).
        assert (EQA : Some (IRealS.IB_WINDOW, IRealS.jorc jw) = ubsan_halts.ZG.ZTaintI.wans_g gw true) by reflexivity.
        pose proof (eq_trans (EA (Some (IRealS.IB_WINDOW, IRealS.jorc jw)) EQA) E0) as E. clear EA E0 EQA.
        pose proof (spec_post (Some (IRealS.IB_WINDOW, IRealS.jorc jw)) (trIS s_z) (trZC zc) fl HSI ZC N4) as [P1 P2].
        destruct (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref
          (Some (IRealS.IB_WINDOW, IRealS.jorc jw)) (trIS s_z) (trZC zc) fl) as [[sR zR] aR].
        destruct (ubsan_halts.Z.HarnessSmall.inflate_p (ubsan_halts.ZG.ZTaintI.wans_g gw true) s_z zc fl) as [[sZ zZ]
          bZ].
        cbn [fst snd] in E, P1, P2, IR1, AT1 |- *.
        pose proof (FIN (Some pw) sR zR sZ zZ E P1 P2 IR1 AT1) as F.
        destruct (IRealS.ifin i (Some pw) (sR, zR)) as [[[[i1 used] outb] rc] msg].
        destruct F as (F1 & F2 & F3 & F4 & F5 & F6).
        split; [exact F1|]. split; [exact F2|]. split; [rewrite F3; lia|].
        split; [reflexivity|]. split; [exact F4|]. split; [exact F5|]. eexists. exact F6.
      + (* not asked: the answer is not read *)
        assert (NA : snd (ubsan_halts.Z.HarnessSmall.inflate_p None s_z zc fl) = false).
        { destruct (snd (ubsan_halts.Z.HarnessSmall.inflate_p None s_z zc fl)) eqn:E0; [| reflexivity]. exfalso. apply
          (proj1 AK eq_refl). reflexivity. }
        pose proof (inflate_p_irrel (ubsan_halts.ZG.ZTaintI.wans_g gw true) s_z zc fl Hc NA) as IRR.
        pose proof (TRN NA) as E. rewrite <- IRR in E.
        pose proof (spec_post None (trIS s_z) (trZC zc) fl HSI ZC N4) as [P1 P2]. rewrite EN in P1, P2.
        destruct (ubsan_halts.Z.HarnessSmall.inflate_p (ubsan_halts.ZG.ZTaintI.wans_g gw true) s_z zc fl) as [[sZ zZ]
          bZ].
        cbn [fst snd] in E, P1, P2, IR1, AT1 |- *.
        pose proof (FIN None sN zN sZ zZ E P1 P2 IR1 AT1) as F.
        destruct (IRealS.ifin i None (sN, zN)) as [[[[i1 used] outb] rc] msg].
        destruct F as (F1 & F2 & F3 & F4 & F5 & F6).
        split; [exact F1|]. split; [exact F2|]. split; [rewrite F3; lia|].
        split; [reflexivity|]. split; [exact F4|]. split; [exact F5|]. eexists. exact F6.
  Qed.
End Call.
End IStep.
