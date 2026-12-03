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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrAM
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrArms0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrArms1
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrCheck OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrLoopI
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrLoopJ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrLeave
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrCall OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrCall2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZG.ZTaintI
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeTY OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZG.RefInflateEqU
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zr_infl_fl.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateCall OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InfcWb0.
Module ZAI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.
Module ZTI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZG.ZTaintI.
Module ZTY := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeTY.
(* kitfix4 alias stage: Module ZEU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZG.RefInflateEqU expanded *)
Module WF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zr_infl_fl.
(* kitfix4 alias stage: Module SCl := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateCall expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module SWb := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InfcWb0 expanded *)
Import ListNotations.
Open Scope Z_scope.

(** rzc_spec's call invariant on its inflate state, and its zstrm's ranges *)
Definition SINV (s : SS.inflate_state) : Prop := SIC.UI s /\ SW.WCL s /\ SS.is_bits s <= 39.
Definition zs_rng (z : SI.zstrm) : Prop :=
  0 <= SI.zs_total_in z < 2 ^ 64 /\ 0 <= SI.zs_total_out z < 2 ^ 64 /\ 0 <= SI.zs_adler z < 2 ^ 64
  /\ - 2 ^ 31 <= SI.zs_data_type z < 2 ^ 31.

Lemma spec_post : forall ans s zc fl, SINV s -> SIC.zcall_ok zc -> SI.zlength (SI.zc_input zc) + 4 < 2 ^ 32 ->
  SINV (fst (fst (SH.inflate_p SS.ivar_ref ans s zc fl))) /\ zs_rng (SI.zr_strm (snd (fst (SH.inflate_p SS.ivar_ref ans s zc fl)))).
Proof.
  intros ans s zc fl (U & W & B) ZC N4.
  assert (UC : SV.UIc s) by (destruct U as (U1 & U2 & _ & U4); exact (conj U1 (conj U2 (conj B U4)))).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateCall.inflate_p_post SS.ivar_ref ans s zc fl U ZC W) as PP.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateCall.inflate_p_wcl SS.ivar_ref ans s zc fl U ZC W) as PW.
  pose proof (SC.postc SS.ivar_ref ans s zc fl UC ZC N4 W) as PC.
  destruct (SH.inflate_p SS.ivar_ref ans s zc fl) as [[s' zr] asked]. cbn [fst snd] in *.
  destruct PP as [U' (ZR & _)]. destruct PC as (_ & _ & B' & _). destruct ZR as (_ & R1 & R2 & R3 & R4).
  split; [exact (conj U' (conj PW B')) | exact (conj R1 (conj R2 (conj R3 R4)))].
Qed.

Section IStep.
Context {ptr : Type}.

(** ZL2.I4bRun.zstep at ivar_ref and ZL2.RtMSpec.iask, word for word *)
Definition zstepL (i : GR.istate ptr) (inb : list Z) (ao : Z) (a : option (ptr * list Z)) (fl : Z)
    : GR.istate ptr * Z * list Z * Z * option (list Z) :=
  if negb (GR.izc_ok inb ao) then (i, 0, [], SI.Z_STREAM_ERROR, None) else
  let zc := GR.izc i inb ao in
  let r0 := SH.inflate_p SS.ivar_ref None (GR.ii_x i) zc fl in
  match GR.ii_w i with
  | Some _ => GR.ifin i (GR.ii_w i) (fst r0)
  | None =>
      match snd r0 with
      | Some n =>
          match a with
          | Some (pw, jw) => GR.ifin i (Some pw) (fst (SH.inflate_p SS.ivar_ref (Some (GR.IB_WINDOW, GR.jorc jw)) (GR.ii_x i) zc fl))
          | None => GR.ifin i None (GR.inflate_den SS.ivar_ref (GR.ii_x i) zc fl)
          end
      | None => GR.ifin i None (fst r0)
      end
  end.

Definition iaskL (i : GR.istate ptr) (inb : list Z) (ao fl : Z) : option Z :=
  if negb (GR.izc_ok inb ao) then None
  else match GR.ii_w i with
       | Some _ => None
       | None => snd (SH.inflate_p SS.ivar_ref None (GR.ii_x i) (GR.izc i inb ao) fl)
       end.

(** the relation between rzc_spec's stream and W5R's *)
Definition IREL2 (i : GR.istate ptr) (x : ZAI.istream) (s_z : ZS.inflate_state) : Prop :=
  ZTI.IREL s_z x /\ ZTY.ATY s_z /\ trIS s_z = GR.ii_x i /\ trZS (ZAI.iz_z x) = GR.ii_z i
  /\ SINV (GR.ii_x i) /\ zs_rng (GR.ii_z i).

Lemma izc_facts : forall (i : GR.istate ptr) inb ao, GR.izc_ok inb ao = true -> zs_rng (GR.ii_z i) ->
  SIC.zcall_ok (GR.izc i inb ao) /\ SI.zlength (SI.zc_input (GR.izc i inb ao)) + 4 < 2 ^ 32.
Proof.
  intros i inb ao H (R1 & R2 & R3 & R4). unfold GR.izc_ok in H.
  apply andb_true_iff in H. destruct H as [H H3]. apply andb_true_iff in H. destruct H as [H1 H2].
  apply Z.ltb_lt in H1. apply Z.leb_le in H2. apply Z.ltb_lt in H3.
  unfold GR.izc, SIC.zcall_ok. cbn [SI.zc_input SI.zc_avail_out SI.zc_strm].
  assert (EL : SI.zlength (map (fun v => v mod 256) inb) = Z.of_nat (length inb))
    by (unfold SI.zlength; rewrite length_map; reflexivity).
  rewrite EL. split; [| lia].
  split; [| split; [lia | split; [lia | exact (conj R1 (conj R2 (conj R3 R4)))]]].
  apply Forall_forall. intros v Hv. apply in_map_iff in Hv. destruct Hv as (u & <- & _). apply Z.mod_pos_bound. lia.
Qed.

Section Call.
  Variables (i : GR.istate ptr) (x : ZAI.istream) (s_z : ZS.inflate_state) (inb : list Z) (ao fl : Z)
            (comprc : list Z) (ain aout : Z).
  Hypothesis HR : IREL2 i x s_z.
  Hypothesis HOK : GR.izc_ok inb ao = true.
  Hypothesis HC : GR.izc i inb ao = trZC (ZAI.zi_zcall comprc x ain aout).
  Hypothesis HZ : ZES.ZC (ZAI.zi_zcall comprc x ain aout).

  Let zc := ZAI.zi_zcall comprc x ain aout.

  Lemma call_cpre : CPRE s_z zc.
  Proof.
    destruct HR as (HI & HT & HS & HZS & (U & W & B) & HG).
    destruct (izc_facts i inb ao HOK HG) as [ZC N4]. rewrite HC in ZC, N4.
    assert (INVs : ZD.INV s_z) by (destruct HI as (_ & _ & X & _); exact X).
    split; [exact INVs|]. split; [exact HZ|].
    split; [| split; [exact ZC | split; [exact N4 | rewrite HS; exact W]]].
    rewrite HS. destruct U as (U1 & U2 & _ & U4). exact (conj U1 (conj U2 (conj B U4))).
  Qed.

  (** the ask: rzc_spec asks (window not held) exactly when W5R wants the window *)
  Lemma ask_agree : forall gw,
    (snd (SH.inflate_p SS.ivar_ref None (GR.ii_x i) (GR.izc i inb ao) fl) <> None
     <-> WF.zi_wantsG_fl fl comprc x ain aout = true)
    /\ WF.zi_wantsG_fl fl comprc x ain aout = snd (ZH.inflate_p (ZTI.wans_g gw true) s_z zc fl).
  Proof.
    intros gw. pose proof call_cpre as CP. pose proof CP as (HI & _).
    pose proof (RS2.INV_check s_z HI) as Hc.
    assert (HC' : GR.izc i inb ao = trZC zc) by exact HC.
    destruct HR as (HIR & HT & HS & _).
    destruct (WF.zi_stepG_fl fl s_z x comprc ain aout gw true HIR HT HZ) as (s_c' & _ & _ & _ & EW).
    cbv zeta in EW. fold zc in EW.
    split; [| exact EW].
    rewrite EW, (inflate_p_ask_irrel _ s_z zc fl Hc). rewrite <- HS, HC'.
    destruct (tr_inflate_p None s_z zc fl CP) as [A _]. apply iff_sym. exact A.
  Qed.

  (** the step *)
  Theorem istep : forall (a : option (ptr * list Z)),
    (GR.ii_w i = None <-> ZS.is_window_blk s_z = None) ->
    (GR.ii_w i = None -> snd (SH.inflate_p SS.ivar_ref None (GR.ii_x i) (GR.izc i inb ao) fl) <> None ->
       exists pw jw, a = Some (pw, jw)) ->
    let gw := match a with Some (_, jw) => GR.jorc jw | None => fun _ => 0 end in
    let zr := zstepL i inb ao a fl in
    let wr := WF.zi_inflate_fl fl comprc x ain aout true in
    let '(i1, used, outb, rc, _) := zr in
    let '(x1, ai1, ao1, bs, rc1) := wr in
    rc = rc1 /\ outb = bs /\ used = ZI.zlength (ZI.zc_input zc) - ai1 /\ ao1 = aout - ZI.zlength bs
    /\ GR.ii_s i1 = GR.ii_s i
    /\ GR.ii_w i1 = match GR.ii_w i with
                   | Some p => Some p
                   | None => match iaskL i inb ao fl with Some _ => option_map fst a | None => None end
                   end
    /\ exists s_z1, IREL2 i1 x1 s_z1.
  Proof.
    intros a HW HA. cbv zeta.
    pose proof call_cpre as CP. pose proof CP as (HI & _).
    pose proof (RS2.INV_check s_z HI) as Hc.
    assert (HC' : GR.izc i inb ao = trZC zc) by exact HC.
    pose proof HR as (HIR & HT & HS & HZS & HSI & HG).
    destruct (izc_facts i inb ao HOK HG) as [ZC N4]. rewrite HC' in ZC, N4. rewrite <- HS in HSI.
    set (gw := match a with Some (_, jw) => GR.jorc jw | None => fun _ => 0 end).
    destruct (WF.zi_stepG_fl fl s_z x comprc ain aout gw true HIR HT HZ) as (s_c' & EZ & IR1 & AT1 & _).
    cbv zeta in EZ, IR1, AT1. fold zc in EZ, IR1, AT1. rewrite EZ.
    unfold zstepL, iaskL. rewrite HOK. cbn [negb]. cbv beta iota zeta.
    rewrite <- HS, HC'.
    destruct (tr_inflate_p None s_z zc fl CP) as [AK0 TRN0].
    assert (AK : snd (ZH.inflate_p None s_z zc fl) = true <-> snd (SH.inflate_p SS.ivar_ref None (trIS s_z) (trZC zc) fl) <> None)
      by exact AK0.
    assert (TRN : snd (ZH.inflate_p None s_z zc fl) = false ->
                  fst (SH.inflate_p SS.ivar_ref None (trIS s_z) (trZC zc) fl)
                  = (trIS (fst (fst (ZH.inflate_p None s_z zc fl))), trZR (snd (fst (ZH.inflate_p None s_z zc fl)))))
      by (intros X; exact (TRN0 (or_intror X))).
    clear AK0 TRN0.
    (* the finish, over abstract results (no model term is left for conversion to unfold) *)
    assert (FIN : forall (w1 : option ptr) (sR : SS.inflate_state) (zR : SI.ZRet) (sZ : ZS.inflate_state) (zZ : ZI.ZRet),
              (sR, zR) = (trIS sZ, trZR zZ) -> SINV sR -> zs_rng (SI.zr_strm zR) ->
              ZTI.IREL sZ (ZAI.mkIZ s_c' (ZI.zr_strm zZ)) -> ZTY.ATY sZ ->
              let '(i1, used, outb, rc, _) := GR.ifin i w1 (sR, zR) in
              rc = ZI.zr_rc zZ /\ outb = ZI.zr_output zZ /\ used = ZI.zr_consumed zZ
              /\ GR.ii_s i1 = GR.ii_s i /\ GR.ii_w i1 = w1
              /\ IREL2 i1 (ZAI.mkIZ s_c' (ZI.zr_strm zZ)) sZ).
    { intros w1 sR zR sZ zZ E P1 P2 I1 A1. injection E as E1 E2. subst sR zR. unfold GR.ifin. cbv beta iota.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact I1|]. split; [exact A1|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact P1 | exact P2]. }
    destruct (GR.ii_w i) as [p|] eqn:EWi.
    - (* the window is held: nothing is asked, the answer is not read *)
      assert (NA : snd (ZH.inflate_p None s_z zc fl) = false).
      { apply (z_held_noask None s_z zc fl CP). intros E. apply (proj2 HW) in E. discriminate E. }
      pose proof (inflate_p_irrel (ZTI.wans_g gw true) s_z zc fl Hc NA) as IRR.
      pose proof (TRN NA) as E. rewrite <- IRR in E.
      pose proof (spec_post None (trIS s_z) (trZC zc) fl HSI ZC N4) as [P1 P2].
      destruct (SH.inflate_p SS.ivar_ref None (trIS s_z) (trZC zc) fl) as [[sR zR] aR].
      destruct (ZH.inflate_p (ZTI.wans_g gw true) s_z zc fl) as [[sZ zZ] bZ].
      cbn [fst snd] in E, P1, P2, IR1, AT1 |- *. cbv beta iota.
      pose proof (FIN (Some p) sR zR sZ zZ E P1 P2 IR1 AT1) as F.
      destruct (GR.ifin i (Some p) (sR, zR)) as [[[[i1 used] outb] rc] msg].
      destruct F as (F1 & F2 & F3 & F4 & F5 & F6).
      split; [exact F1|]. split; [exact F2|]. split; [rewrite F3; lia|].
      split; [reflexivity|]. split; [exact F4|]. split; [exact F5|]. eexists. exact F6.
    - destruct (SH.inflate_p SS.ivar_ref None (trIS s_z) (trZC zc) fl) as [[sN zN] askN] eqn:EN.
      destruct askN as [n|]; cbn [fst snd] in AK, TRN |- *.
      + (* asked: rzc_spec grants *)
        destruct (HA eq_refl ltac:(rewrite <- HS, HC', EN; cbn [snd]; discriminate)) as (pw & jw & ->).
        cbv beta iota.
        pose proof (tr_inflate_p (ZTI.wans_g gw true) s_z zc fl CP) as T0.
        pose proof (proj2 T0) as T1. clear T0.
        assert (X1 : ZTI.wans_g gw true <> None) by (unfold ZTI.wans_g; discriminate).
        pose proof (T1 (or_introl X1)) as E0. clear T1 X1.
        assert (EA : forall A, A = ZTI.wans_g gw true ->
                  fst (SH.inflate_p SS.ivar_ref A (trIS s_z) (trZC zc) fl)
                  = fst (SH.inflate_p SS.ivar_ref (ZTI.wans_g gw true) (trIS s_z) (trZC zc) fl))
          by (intros A HA'; rewrite HA'; reflexivity).
        assert (EQA : Some (GR.IB_WINDOW, GR.jorc jw) = ZTI.wans_g gw true) by reflexivity.
        pose proof (eq_trans (EA (Some (GR.IB_WINDOW, GR.jorc jw)) EQA) E0) as E. clear EA E0 EQA.
        pose proof (spec_post (Some (GR.IB_WINDOW, GR.jorc jw)) (trIS s_z) (trZC zc) fl HSI ZC N4) as [P1 P2].
        destruct (SH.inflate_p SS.ivar_ref (Some (GR.IB_WINDOW, GR.jorc jw)) (trIS s_z) (trZC zc) fl) as [[sR zR] aR].
        destruct (ZH.inflate_p (ZTI.wans_g gw true) s_z zc fl) as [[sZ zZ] bZ].
        cbn [fst snd] in E, P1, P2, IR1, AT1 |- *.
        pose proof (FIN (Some pw) sR zR sZ zZ E P1 P2 IR1 AT1) as F.
        destruct (GR.ifin i (Some pw) (sR, zR)) as [[[[i1 used] outb] rc] msg].
        destruct F as (F1 & F2 & F3 & F4 & F5 & F6).
        split; [exact F1|]. split; [exact F2|]. split; [rewrite F3; lia|].
        split; [reflexivity|]. split; [exact F4|]. split; [exact F5|]. eexists. exact F6.
      + (* not asked: the answer is not read *)
        assert (NA : snd (ZH.inflate_p None s_z zc fl) = false).
        { destruct (snd (ZH.inflate_p None s_z zc fl)) eqn:E0; [| reflexivity]. exfalso. apply (proj1 AK eq_refl). reflexivity. }
        pose proof (inflate_p_irrel (ZTI.wans_g gw true) s_z zc fl Hc NA) as IRR.
        pose proof (TRN NA) as E. rewrite <- IRR in E.
        pose proof (spec_post None (trIS s_z) (trZC zc) fl HSI ZC N4) as [P1 P2]. rewrite EN in P1, P2.
        destruct (ZH.inflate_p (ZTI.wans_g gw true) s_z zc fl) as [[sZ zZ] bZ].
        cbn [fst snd] in E, P1, P2, IR1, AT1 |- *.
        pose proof (FIN None sN zN sZ zZ E P1 P2 IR1 AT1) as F.
        destruct (GR.ifin i None (sN, zN)) as [[[[i1 used] outb] rc] msg].
        destruct F as (F1 & F2 & F3 & F4 & F5 & F6).
        split; [exact F1|]. split; [exact F2|]. split; [rewrite F3; lia|].
        split; [reflexivity|]. split; [exact F4|]. split; [exact F5|]. eexists. exact F6.
  Qed.
End Call.
End IStep.
