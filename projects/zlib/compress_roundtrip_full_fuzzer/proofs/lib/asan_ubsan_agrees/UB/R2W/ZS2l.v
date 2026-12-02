(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of           (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZS2l — S2 in Z1's form (pc-inflate,           ; Z1's S2, piece 4)

    - [one_call_end]: zsdec31's one call (room |x|) against the same call with a bigger room [Rz]: the big call's run
      ends with a leave [zf] at DONE, all of F consumed, x written, Z_STREAM_END returned, no history yet;
    - [S2]: S2_stmt, from UB.R2.ZS2e.S2_core over ZS2k's CB / CE / STEP, with the big room [Rz = |x| + max ao] and the big
      twin of the first call = the run to [zf] itself.
           's per-arm facts and the state invariant [SI] at a call boundary are the section's hypotheses. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2a.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2b.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2f.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2g.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2i.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2k.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
Import ListNotations.
Local Open Scope Z_scope.

Notation NF := Z_NO_FLUSH.

(** The exit's return code: the leave state's ret, Z_BUF_ERROR, or Z_MEM_ERROR. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma inf_leave_rc : forall ans fl w s1 zr asked, inf_leave_p ans fl w = ((s1, zr), asked) ->
  zr_rc zr = ir_ret (w_r w) \/ zr_rc zr = Z_BUF_ERROR \/ zr_rc zr = Z_MEM_ERROR.
Proof.
  intros ans fl w s1 zr asked H. unfold inf_leave_p in H. cbv zeta in H.
  destruct (leave_need fl _ _ _).
  - destruct (is_window_blk _) as [b|].
    + injection H as H _. destruct (leave_tail_fields _ _ _ _ _ _ H) as (_ & _ & [A3 | (A3 & _)] & _);
        [left; exact A3 | right; left; exact A3].
    + destruct ans as [[b g]|].
      * injection H as H _. destruct (leave_tail_fields _ _ _ _ _ _ H) as (_ & _ & [A3 | (A3 & _)] & _);
          [left; exact A3 | right; left; exact A3].
      * injection H as _ <- _. right; right. reflexivity.
  - injection H as H _. destruct (leave_tail_fields _ _ _ _ _ _ H) as (_ & _ & [A3 | (A3 & _)] & _);
      [left; exact A3 | right; left; exact A3].
Qed.

Lemma relhc_refl : forall y, 0 <= is_whave (w_s y) <= is_wsize (w_s y) -> 0 <= ir_put (w_r y) ->
  0 <= ir_next (w_r y) -> 0 <= ir_have (w_r y) < rt_bud -> 0 <= ir_left (w_r y) -> RelHC 0 0 y y.
Proof.
  intros y Hw Hp Hn Hh Hl. constructor; try lia.
  - rewrite patch_self. reflexivity.
  - intros i _. rewrite Z.add_0_r. reflexivity.
  - intros j _. rewrite Z.add_0_r. reflexivity.
Qed.

Lemma cs_have : forall s zc, ir_have (w_r (call_start s zc)) = zlength (zc_input zc).
Proof. intros s zc. reflexivity. Qed.

Lemma cs_whave : forall s zc, is_whave (w_s (call_start s zc)) = is_whave s.
Proof. intros s zc. unfold call_start, LOAD. cbn [w_s wset_r]. destruct (is_mode s =? TYPE); reflexivity. Qed.

Lemma fmax_ge : forall (l : list Z), Forall (fun v => v <= fold_right Z.max 0 l) l /\ 0 <= fold_right Z.max 0 l.
Proof.
  induction l as [|a l (IH1 & IH2)]; [split; [apply Forall_nil | cbn; lia]|]. cbn [fold_right].
  split; [| lia]. apply Forall_cons; [lia|]. eapply Forall_impl; [| exact IH1]. intros v Hv. cbn beta in Hv. lia.
Qed.

Lemma fmax_in : forall (l : list Z), fold_right Z.max 0 l = 0 \/ In (fold_right Z.max 0 l) l.
Proof.
  induction l as [|a l IH]; [left; reflexivity|]. cbn [fold_right].
  destruct (Z.max_spec a (fold_right Z.max 0 l)) as [(_ & E) | (_ & E)]; rewrite E.
  - destruct IH as [IH | IH]; [left; exact IH | right; right; exact IH].
  - right; left; reflexivity.
Qed.

Section S2.
  Context {ptr : Type}.
  (** I4a: the distance bound D and the session's window WB (wbits, 1..15). *)
  Variables (D WB : Z).
  Hypothesis HWB : 0 < WB <= 15.
  Hypothesis HDW : D <= 2 ^ WB.

  (**        's per-arm facts (texts of UB.R2W.ZS2i.Section Call; RET_ret of       ) *)
  Hypothesis H_GZ : forall w, GZ w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> GZ w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> GZ w1).
  Hypothesis H_PH : forall w, GZ w -> PH w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PH w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PH w1).
  Hypothesis H_PHC : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> GZ w -> PHC w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHC w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHC w1).
  Hypothesis H_WIN : forall w,
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> WinEq w w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> WinEq w w1).
  Hypothesis H_OF : forall w, 0 <= ir_have (w_r w) -> 0 <= ir_left (w_r w) -> 0 <= is_length (w_s w) ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> OFr w w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 ->
          ir_put (w_r w1) = ir_put (w_r w) /\ ic_outbuf (w_c w1) = ic_outbuf (w_c w)).
  Hypothesis H_PRE : forall NI NO WN TOT0 w, 0 <= NO < 2 ^ 64 -> 0 <= NI < rt_bud -> pinv NI NO WN TOT0 w -> GZ w ->
    PRE w.
  Hypothesis H_QH : forall NIy NOy WNy TOTy NIu NOu WNu TOTu a b y u,
    pinv NIy NOy WNy TOTy y -> pinv NIu NOu WNu TOTu u -> RelH a b y u -> JR D a b y u -> PHC y -> GZ y -> GZ u ->
    MOK D u -> is_mode (w_s y) <> LENGTH -> QH D a b y u.
  Hypothesis H_partner : forall NIs NOs WN TOT0 NIb NOb dI dO Vm W V',
    pinv NIs NOs WN TOT0 Vm -> More dI dO Vm W -> pinv NIb NOb WN TOT0 W ->
    dispatch ivar_slow NF Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
    pinv NIb NOb WN TOT0 (partner dI dO W V').
  Hypothesis H_exit : forall NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1,
    0 <= NOb < 2 ^ 64 -> 0 <= NIb < rt_bud ->
    More dI dO Vm W -> pinv NIs NOs WNs TOTs Vm -> pinv NIb NOb WNb TOTb W ->
    dispatch ivar_slow NF Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
    is_mode (w_s V') <> DICTID -> is_mode (w_s V') <> DICT -> 0 <= is_wbits (w_s V') <= 15 ->
    D <= 2 ^ is_wbits (w_s V') ->
    inf_leave_p ans NF V' = ((s1, zr), asked) -> is_mode s1 <> MEM ->
    ic_input (w_c W) = arr_of_list Lw ->
    zc_input zc1 = skipn (Z.to_nat (ir_next (w_r V'))) Lw ->
    zc_avail_out zc1 = arr_len (ic_outbuf (w_c W)) - ir_put (w_r V') ->
    zc_strm zc1 = zr_strm zr ->
    Z0 W ->
    let a := ir_next (w_r V') in let b := ir_put (w_r V') in
    let y1 := call_start s1 zc1 in
    let P := partner dI dO W V' in
    let P1 := if is_mode (w_s P) =? TYPE then wset_s P (iset_mode (w_s P) TYPEDO) else P in
    (ir_out (w_r V') - ir_left (w_r V') = b -> RelH a b y1 P1)
    /\ (ir_out (w_r V') = ir_left (w_r V') -> RelHC a b y1 P1)
    /\ (ir_out (w_r V') - ir_left (w_r V') = b -> JR D a b y1 P1).
  Hypothesis H_KEEP : forall w, GZ w -> is_wbits (w_s w) = WB ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1).
  Hypothesis H_RET : forall w w1, dispatch ivar_slow NF w = ALeave w1 -> ir_ret (w_r w) = Z_OK ->
    (ir_ret (w_r w1) = Z_OK /\ is_mode (w_s w1) <> DONE)
    \/ (is_mode (w_s w1) = DONE /\ ir_ret (w_r w1) = Z_STREAM_END)
    \/ (is_mode (w_s w1) = BAD /\ ir_ret (w_r w1) = Z_DATA_ERROR).
  Hypothesis H_NOIN : forall w, GZ w -> ir_have (w_r w) = 0 ->
    0 <= ir_left (w_r w) -> 0 <= is_length (w_s w) ->
    is_mode (w_s w) <> DONE ->
    (is_mode (w_s w) = LENGTH -> ir_bits (w_r w) < 32) ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 ->
       ir_have (w_r w1) = 0 /\ is_mode (w_s w1) <> DONE /\ (is_mode (w_s w1) = LENGTH -> ir_bits (w_r w1) < 32))
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> is_mode (w_s w1) <> DONE).
  Hypothesis H_LEAVELEN : forall w w1, dispatch ivar_slow NF w = ALeave w1 ->
    is_mode (w_s w1) = LENGTH -> ir_bits (w_r w1) < 32.
  Hypothesis H_more : forall NIs NOs WN TOT0 NIb NOb dI dO V W,
    0 <= NIb < rt_bud -> 0 <= NOb < 2 ^ 64 ->
    pinv NIs NOs WN TOT0 V -> More dI dO V W -> NIb = NIs + dI -> NOb = NOs + dO ->
    arr_len (ic_input (w_c W)) = NIb -> arr_len (ic_outbuf (w_c W)) = NOb ->
    ic_next_in (w_c W) + ic_avail_in (w_c W) = NIb -> ic_next_out (w_c W) + ic_avail_out (w_c W) = NOb ->
    ic_next_in (w_c W) = ic_next_in (w_c V) -> ic_next_out (w_c W) = ic_next_out (w_c V) ->
    (forall i, 0 <= i < NIb -> 0 <= arr_get (ic_input (w_c W)) i < 256) ->
    (forall i, 0 <= i < NOb -> 0 <= arr_get (ic_outbuf (w_c W)) i < 256) ->
    pinv NIb NOb WN TOT0 W.
  Hypothesis H_RETRET : forall w rc w1, dispatch ivar_slow NF w = ARet rc w1 ->
    rc = Z_NEED_DICT \/ rc = Z_MEM_ERROR \/ rc = Z_STREAM_ERROR.

  (** The state invariant at a call boundary (UI, GZ, wbits 15 in the instance), at the call's entry and exit. *)
  Variable SI : inflate_state -> Prop.
  Hypothesis H_entry : forall s zc, SI s -> zcall_ok zc ->
    RI (zlength (zc_input zc)) (zc_avail_out zc) (arr_len (is_window s)) (zs_total_out (zc_strm zc)) (call_start s zc).
  Hypothesis H_leave : forall NI NO WN TOT Vm V' ans s1 zr asked, RI NI NO WN TOT Vm -> is_wbits (w_s Vm) = WB ->
    dispatch ivar_slow NF Vm = ALeave V' -> inf_leave_p ans NF V' = ((s1, zr), asked) -> SI s1 /\ zret_ok zr.
  Hypothesis H_SI : forall s, SI s -> inflateStateCheck s = false /\ is_wbits s = WB.
  (** gz_look's handle (D's entry fact) *)
  Hypothesis H_init : forall (j : list Z) (p : ptr),
    SI (ii_x (i0 j p)) /\ zsok (ii_z (i0 j p)) /\ is_whave (ii_x (i0 j p)) = 0 /\ is_wsize (ii_x (i0 j p)) = 0
    /\ is_mode (ii_x (i0 j p)) = HEAD /\ ii_w (i0 j p) = None.

  (** Stated for any handle [i] (not gz_look's [i0 j p]): the kernel then never meets i0's state, which it would
      otherwise try to compute while checking conversions through let-bound copies of it (s2l4-s2l6: Qed > 900 s). *)
  Theorem one_call_end : forall (i : istate ptr) (p : ptr) (j : list Z) F x Rz,
    (forall a : ptr * list Z, exists i1 msg,
       zs_step i F (zlength x) (Some a) = (i1, zlength F, x, Z_STREAM_END, msg)) ->
    SI (ii_x i) -> zsok (ii_z i) -> is_whave (ii_x i) = 0 -> ii_w i = None ->
    zlength F < rt_bud -> zlength x <= Rz < 2 ^ 64 ->
    exists n ym zf, StepsN ivar_slow NF n (call_start (ii_x i) (zcb F Rz 0 0 (ii_z i))) ym
      /\ dispatch ivar_slow NF ym = ALeave zf
      /\ is_mode (w_s zf) = DONE /\ ir_next (w_r zf) = zlength F /\ ir_put (w_r zf) = zlength x
      /\ (forall j0, 0 <= j0 < zlength x -> arr_get (ic_outbuf (w_c zf)) j0 = nth (Z.to_nat j0) x 0)
      /\ ir_ret (w_r zf) = Z_STREAM_END /\ is_whave (w_s zf) = 0
      /\ 0 <= ir_next (w_r zf) /\ 0 <= ir_have (w_r zf) < rt_bud /\ 0 <= ir_left (w_r zf) /\ 0 <= is_wsize (w_s zf).
  Proof.
    intros i p j F x Rz Hdec HSI Hzs Hwh Hw HF HRz.
    set (s0 := ii_x i) in *. set (zs0 := ii_z i) in *.
    destruct (H_SI s0 HSI) as (Hck & Hwb).
    pose proof (zlength_nonneg x) as Hx0. pose proof (zlength_nonneg F) as HF0.
    destruct (Hdec (p, j)) as (i1 & msg & EZ0).
    (* route (b) (         ): izc_ok tests |F| + 4 < 2^32, which HF does not give; the one call reaching
       Z_STREAM_END says it passed (a failing izc_ok returns at once, with another code) *)
    assert (Hok : izc_ok F (zlength x) = true).
    { destruct (izc_ok F (zlength x)) eqn:Ek; [reflexivity|]. exfalso.
      unfold zs_step in EZ0. rewrite Ek in EZ0. cbn [negb] in EZ0. injection EZ0 as _ _ _ ER _. discriminate ER. }
    destruct (zs_step_eff i F (zlength x) p j Hok) as (ans & s1 & zr & asked & w' & EZ & EP & Hcase).
    rewrite EZ in EZ0. injection EZ0 as _ Ecn Eout Erc _.
    assert (Hwin : ans <> None \/ asked = None).
    { destruct Hcase as [(X & _) | [(_ & Ha & _) | (_ & _ & Hk & _)]];
        [exfalso; exact (X Hw) | left; exact Ha | right; exact Hk]. }
    (* the small call *)
    set (zcx := mkZCall (map (fun v => v mod 256) F) (zlength x) zs0).
    change (izc i F (zlength x)) with zcx in EP. change (ii_x i) with s0 in EP.
    set (V0 := call_start s0 zcx).
    set (WN := arr_len (is_window s0)). set (TOT0 := zs_total_out zs0).
    assert (RI0 : RI (zlength F) (zlength x) WN TOT0 V0).
    { assert (Zc : zcall_ok zcx)
        by (apply zcall_ok_mk; [apply Forall_mod256 | rewrite zlen_map; clear - rtbud_ge__ HF; lia | clear - rtbud_ge__ Hx0 HRz; lia | exact Hzs]).
      pose proof (H_entry s0 zcx HSI Zc) as H. unfold zcx in H. cbn [zc_input zc_avail_out zc_strm] in H.
      rewrite zlen_map in H. exact H. }
    rewrite (inflate_p_unf ivar_slow ans s0 zcx NF Hck) in EP. change (call_start s0 zcx) with V0 in EP.
    destruct (inf_loop ivar_slow NF V0) as [stop V'] eqn:EL. cbv beta iota in EP.
    pose proof RI0 as (PI0 & G0 & PH0 & PC0). pose proof PI0 as ((HI0 & HO0) & _).
    destruct (loop_answers ivar_slow NF _ _ _ _ HI0 HO0 V0 PI0)
      as (k & vm & SNv & Hall & [(yv & Ev & El) | (rc & yv & Ev & El)]); rewrite EL in El.
    2: { (* the loop returned: its code is an areturn code, never Z_STREAM_END *)
      exfalso. injection El as -> Ey. subst yv. cbv beta iota in EP. injection EP as _ Ezr _.
      rewrite <- Ezr in Erc. cbn [zr_rc zret_of_icall] in Erc.
      destruct (H_RETRET vm rc V' Ev) as [X | [X | X]]; rewrite X in Erc; discriminate Erc. }
    injection El as Es Ey. subst stop yv. cbv beta iota in EP.
    assert (Sv : Steps ivar_slow NF V0 vm) by exact (StepsN_Steps _ _ _ _ _ SNv).
    assert (RIv : RI (zlength F) (zlength x) WN TOT0 vm) by exact (RI_steps H_GZ H_PH H_PHC _ _ _ _ _ _ Sv RI0).
    pose proof RIv as (PIv & Gv & _ & _).
    destruct (dispatch_ok ivar_slow NF _ _ _ _ HI0 HO0 vm PIv) as (_ & APv). rewrite Ev in APv.
    destruct APv as (LRV & _).
    destruct (LR_regs _ _ _ _ _ LRV) as (Rn0 & Rh0 & Rnh & Rp0 & Rl0 & Rpl).
    assert (Ws0 : 0 <= is_wsize (w_s V')) by (clear - rtbud_ge__ LRV; unfold LRNGq, SRNGq in LRV; cbv zeta in LRV; tauto).
    (* the small call's leave is at DONE *)
    assert (RV : ir_ret (w_r V') = Z_STREAM_END).
    { destruct (inf_leave_rc ans NF V' s1 zr asked EP) as [X | [X | X]]; rewrite Erc in X;
        [symmetry; exact X | discriminate X | discriminate X]. }
    assert (Rv : ir_ret (w_r vm) = Z_OK).
    { pose proof PIv as (_ & _ & _ & (XR & _) & _). destruct XR as [XR | XB]; [exact XR|].
      exfalso. rewrite (disp_bad NF vm XB) in Ev. injection Ev as EV. rewrite <- EV in RV. cbn in RV.
      discriminate RV. }
    assert (MD : is_mode (w_s V') = DONE).
    { destruct (H_RET vm V' Ev Rv) as [(X & _) | [(X & _) | (_ & X)]];
        [rewrite RV in X; discriminate X | exact X | rewrite RV in X; discriminate X]. }
    assert (Hm' : is_mode (w_s V') <> MEM) by (rewrite MD; discriminate).
    assert (Hs1 : is_mode s1 <> MEM) by exact (inf_leave_mem2 ans NF V' s1 zr asked EP Hm' (or_intror Hwin)).
    destruct (inf_leave_fields ans NF V' s1 zr asked EP Hs1 Hm') as (L1 & L2 & _ & _).
    rewrite Ecn in L1. rewrite Eout in L2.
    assert (Hpx : zlength x = ir_put (w_r V')) by (rewrite L2, arr_slice_length; clear - rtbud_ge__ Rp0; lia).
    assert (Hnth : forall j0, 0 <= j0 < zlength x -> arr_get (ic_outbuf (w_c V')) j0 = nth (Z.to_nat j0) x 0).
    { intros j0 Hj. rewrite L2. unfold arr_slice. rewrite arr_slice_nat_nth by (clear - rtbud_ge__ Hj Hpx; lia).
      f_equal. clear - rtbud_ge__ Hj. lia. }
    assert (WV : WinEq V0 V') by exact (WinEq_trans _ _ _ (Win_steps H_WIN _ _ Sv) (proj2 (H_WIN vm) V' Ev)).
    assert (Wh' : is_whave (w_s V') = 0).
    { destruct WV as (_ & _ & _ & W4 & _). rewrite W4. unfold V0. rewrite cs_whave. exact Hwh. }
    (* the big call *)
    set (y0 := call_start s0 (zcb F Rz 0 0 zs0)).
    set (dI := zlength (map (fun v => v mod 256) (skipn (Z.to_nat 0) F)) - zlength (map (fun v => v mod 256) F)).
    set (dO := Rz - 0 - zlength x).
    assert (M0 : More dI dO V0 y0).
    { unfold dI, dO, V0, y0, zcx, zcb. apply more_start.
      - change (Z.to_nat 0) with O. rewrite skipn_O. apply firstn_all.
      - clear - rtbud_ge__ Hx0 HRz. lia.
      - rewrite zlen_map, zlen_skipn by (clear - rtbud_ge__ HF0; lia). clear - rtbud_ge__ HF HF0. lia.
      - clear - rtbud_ge__ HRz. lia. }
    assert (HdI : dI = 0) by (unfold dI; change (Z.to_nat 0) with O; rewrite skipn_O; ring).
    assert (HG : forall W, Steps ivar_slow NF V0 W -> Good W)
      by (intros W SW; exact (good_of _ _ _ _ W (Hall W SW) (GZ_steps H_GZ V0 W SW G0))).
    destruct (rel_steps NF dI dO V0 vm Sv HG y0 (or_introl M0)) as (um & Su & Rr).
    destruct (Steps_StepsN _ _ _ _ Su) as (n & SNu).
    destruct (rel_step_leave NF dI dO vm um V' Rr (HG vm Sv) Ev) as [(u' & Eu & M') | St].
    - (* the twin leaves too, More-related *)
      exists n, um, u'. split; [exact SNu|]. split; [exact Eu|].
      rewrite (mo_s _ _ _ _ M'), (mo_next _ _ _ _ M'), (mo_put _ _ _ _ M'), (mo_ret _ _ _ _ M').
      split; [exact MD|]. split; [symmetry; exact L1|]. split; [symmetry; exact Hpx|].
      split; [intros j0 Hj; rewrite (mo_outbuf _ _ _ _ M'); exact (Hnth j0 Hj)|].
      split; [exact RV|]. split; [exact Wh'|]. split; [exact Rn0|].
      split.
      { split; [| rewrite (mo_have _ _ _ _ M'), HdI; clear - rtbud_ge__ Rn0 Rnh HF; lia].
        pose proof (mo_haveV _ _ _ _ M') as A1. pose proof (mo_dI _ _ _ _ M') as A2.
        rewrite (mo_have _ _ _ _ M'). clear - rtbud_ge__ A1 A2. lia. }
      split; [| exact Ws0].
      pose proof (mo_dO _ _ _ _ M') as A3. rewrite (mo_left _ _ _ _ M'). clear - rtbud_ge__ Rl0 A3. lia.
    - (* starved: the partner is at DONE and leaves at once, so the twin's state there leaves *)
      pose proof (H_PRE _ _ _ _ vm HO0 HI0 PIv Gv) as Pm.
      destruct (pinv_rng3 _ _ _ _ _ PIv) as (Rv1 & Rv2 & Rv3).
      destruct (proj2 (H_OF vm Rv1 Rv2 Rv3) V' Ev) as (_ & Bv).
      destruct Rr as [Mm | (uv & Mv & Duv)].
      + pose proof (dispatch_restart dI dO vm um V' Mm Pm Ev) as DR.
        rewrite (disp_done NF (partner dI dO um V') MD) in DR.
        exists n, um, (wset_r (partner dI dO um V') (irset_ret (w_r (partner dI dO um V')) Z_STREAM_END)).
        split; [exact SNu|]. split; [symmetry; exact DR|].
        unfold partner. cbn [w_s w_r w_c wset_r irset_ret ir_next ir_put ir_ret ir_have ir_left ic_outbuf].
        split; [exact MD|]. split; [symmetry; exact L1|]. split; [symmetry; exact Hpx|].
        split; [intros j0 Hj; rewrite (mo_outbuf _ _ _ _ Mm), <- Bv; exact (Hnth j0 Hj)|].
        split; [reflexivity|]. split; [exact Wh'|]. split; [exact Rn0|].
        split; [rewrite HdI; clear - rtbud_ge__ Rh0 Rnh Rn0 HF; lia|].
        split; [unfold dO; clear - rtbud_ge__ Rl0 HRz; lia | exact Ws0].
      + exfalso. pose proof (dispatch_restart dI dO vm uv V' Mv Pm Ev) as DR.
        rewrite (disp_done NF (partner dI dO uv V') MD), Duv in DR. discriminate DR.
  Qed.

  (** S2 from any handle with gz_look's entry facts (see one_call_end's note). *)
  Theorem S2_gen : forall (i : istate ptr) (p : ptr) (j : list Z) (F x : list Z) (ops : list (@ziop ptr))
      (i' : istate ptr) (u codes outs : list Z),
    (forall a : ptr * list Z, exists i1 msg,
       zs_step i F (zlength x) (Some a) = (i1, zlength F, x, Z_STREAM_END, msg)) ->
    SI (ii_x i) -> zsok (ii_z i) -> is_whave (ii_x i) = 0 -> is_wsize (ii_x i) = 0 -> is_mode (ii_x i) = HEAD ->
    ii_w i = None ->
    (* I4a: the one call's run, at any room at least |x|, carries the distance bound (the base) *)
    (forall Rz, zlength x <= Rz < 2 ^ 64 -> FutOK D NF (call_start (ii_x i) (zcb F Rz 0 0 (ii_z i)))) ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
    (exists rest, zi_fed ops ++ rest = F) ->
    Forall (fun o => 0 < zop_ao o < 2 ^ 64) ops ->
    Forall (fun o => zlength x + zop_ao o < 2 ^ 64) ops ->
    Forall (fun o => zop_alloc o <> None) ops ->
    zs_run i [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zi_fed ops = F)
    /\ (zi_fed ops = F -> u = [] -> In Z_STREAM_END codes).
  Proof.
    intros i p j F x ops i' u codes outs Hdec HSI Hzs Hwh Hws Hmd Hw HB0 HFr HF Hfed Hao Hbnd Hal Erun.
    set (M := fold_right Z.max 0 (map zop_ao ops)).
    destruct (fmax_ge (map zop_ao ops)) as (HM & HM0). fold M in HM, HM0.
    pose proof (zlength_nonneg x) as Hx0. pose proof (zlength_nonneg F) as HF0.
    (* |x| < 2^32: the one call passes izc_ok *)
    assert (Hx32 : zlength x < 2 ^ 64).
    { destruct (Hdec (p, j)) as (i1 & msg & EZ).
      destruct (Z.ltb_spec (zlength x) (2 ^ 64)) as [X | X]; [exact X|]. exfalso.
      assert (Hko : izc_ok F (zlength x) = false)
        by (unfold izc_ok; rewrite (proj2 (Z.ltb_ge _ _) X), andb_false_r; reflexivity).
      unfold zs_step in EZ. rewrite Hko in EZ. cbn [negb] in EZ. injection EZ as _ _ _ ER _. discriminate ER. }
    (* |F| + 4 < 2^32 (route (b),          ): the one call passes izc_ok, which now leaves 4 bytes of room; STEP
       needs it for every call's prefix of F *)
    assert (HF4 : zlength F + 4 < rt_bud).
    { destruct (Hdec (p, j)) as (i1 & msg & EZ).
      destruct (Z.ltb_spec (zlength F + 4) (rt_bud)) as [X | X]; [exact X|]. exfalso.
      assert (Hko : izc_ok F (zlength x) = false)
        by (unfold izc_ok; unfold zlength in X; rewrite (proj2 (Z.ltb_ge _ _) X); reflexivity).
      unfold zs_step in EZ. rewrite Hko in EZ. cbn [negb] in EZ. injection EZ as _ _ _ ER _. discriminate ER. }
    set (Rz := zlength x + M).
    assert (HRz : zlength x <= Rz < 2 ^ 64).
    { unfold Rz. split; [clear - rtbud_ge__ HM0; lia|].
      destruct (fmax_in (map zop_ao ops)) as [E | E]; fold M in E.
      - rewrite E. clear - rtbud_ge__ Hx32. lia.
      - apply in_map_iff in E. destruct E as (o & Eo & Ho). rewrite <- Eo.
        rewrite Forall_forall in Hbnd. exact (Hbnd o Ho). }
    destruct (one_call_end i p j F x Rz Hdec HSI Hzs Hwh Hw HF HRz)
      as (n & ym & zf & SN & Ed & ZF1 & ZF2 & ZF3 & ZF4 & ZF5 & ZF6 & Zn & Zh & Zl & Zw).
    pose proof (call_rel F x zf Rz D WB HWB HDW ZF1 ZF2 ZF3 ZF4 ZF5 HRz H_GZ H_PH H_PHC H_WIN H_OF H_PRE H_QH H_partner H_exit ZF6
                  SI H_entry H_leave H_KEEP H_RET H_NOIN H_LEAVELEN H_more) as HCR0.
    assert (HCR : CALLREL F x zf Rz D WB SI) by exact HCR0.
    (* F is not empty: with no input the big call could not reach DONE *)
    assert (HFp : 0 < zlength F).
    { destruct (Z.eq_dec (zlength F) 0) as [E | E]; [| clear - rtbud_ge__ E HF0; lia]. exfalso.
      set (y0 := call_start (ii_x i) (zcb F Rz 0 0 (ii_z i))) in *.
      assert (RIy : RI (zlength F - 0) (Rz - 0) (arr_len (is_window (ii_x i))) (zs_total_out (ii_z i)) y0).
      { assert (Zb : zcall_ok (zcb F Rz 0 0 (ii_z i))).
        { apply zcall_ok_mk; [apply Forall_mod256 | rewrite zlen_map, zlen_skipn; clear - rtbud_ge__ HF HF0; lia
                             | clear - rtbud_ge__ HRz Hx0; lia | exact Hzs]. }
        pose proof (H_entry _ _ HSI Zb) as H. unfold zcb in H. cbn [zc_input zc_avail_out zc_strm] in H.
        rewrite zlen_map, zlen_skipn in H by (clear - rtbud_ge__ HF0; lia). exact H. }
      assert (My : is_mode (w_s y0) = HEAD) by (unfold y0; rewrite cs_mode; [exact Hmd | rewrite Hmd; discriminate]).
      apply (noin_run H_GZ H_NOIN n y0 ym zf).
      - exact (proj1 (proj2 RIy)).
      - unfold y0. rewrite cs_have. unfold zcb. cbn [zc_input]. rewrite zlen_map, zlen_skipn; clear - rtbud_ge__ E HF0; lia.
      - rewrite My. discriminate.
      - rewrite My. intros X. discriminate X.
      - intros v Sv0. pose proof (RI_steps H_GZ H_PH H_PHC _ _ _ _ _ _ Sv0 RIy) as (PIv & _).
        destruct (pinv_rng3 _ _ _ _ _ PIv) as (_ & R2 & R3). exact (conj R2 R3).
      - exact SN.
      - exact Ed.
      - exact ZF1. }
    assert (C0 : CB F x zf Rz D WB SI i [] 0 0).
    { unfold CB. split; [exact HSI|]. split; [exact Hzs|]. split; [rewrite Hw; intros X; exfalso; apply X; reflexivity|].
      split; [left; exact Hws|]. split; [intros X; exfalso; clear - rtbud_ge__ X; lia|].
      split; [clear - rtbud_ge__ HF0; lia|]. split; [clear - rtbud_ge__ Hx0; lia|]. split; [intros _; exact HFp|].
      split; [exact (HB0 Rz HRz)|].
      exists n, ym, zf. split; [exact SN|]. split; [exact Ed|].
      apply relhc_refl; [rewrite ZF6; clear - rtbud_ge__ Zw; lia | rewrite ZF3; exact Hx0 | exact Zn | exact Zh | exact Zl]. }
    assert (HAOk : Forall (fun o => AOk x Rz (zop_ao o)) ops).
    { rewrite Forall_forall in Hao |- *. rewrite Forall_forall in HM. intros o Ho. unfold AOk.
      split; [exact (proj1 (Hao o Ho))|]. pose proof (HM (zop_ao o) (in_map _ _ _ Ho)) as H1. unfold Rz. clear - rtbud_ge__ H1. lia. }
    exact (S2_core F x (CB F x zf Rz D WB SI) CE (AOk x Rz) (STEP F x zf Rz D WB SI H_SI HF4 HRz HCR)
             (STEP_END x Rz HRz) (CB_lt F x zf Rz D WB SI) (CB_B F x zf Rz D WB SI) i ops i' u codes outs C0 Hfed HAOk
             Hal Erun).
  Qed.

  (** I4a: the base, for gz_look's handle. *)
  Hypothesis H_BASE : forall (j : list Z) (p : ptr) (F x : list Z),
    (forall a : ptr * list Z, exists i1 msg,
       zs_step (i0 j p) F (zlength x) (Some a) = (i1, zlength F, x, Z_STREAM_END, msg)) ->
    forall Rz, zlength x <= Rz < 2 ^ 64 -> FutOK D NF (call_start (ii_x (i0 j p)) (zcb F Rz 0 0 (ii_z (i0 j p)))).

  Theorem S2 : (S2_stmt (ptr := ptr)).
  Proof.
    intros F x j p ops i' u codes outs Hdec HFr HF Hfed Hao Hbnd Hal Erun.
    destruct (H_init j p) as (HSI & Hzs & Hwh & Hws & Hmd & Hw).
    (* U twin: S2_gen takes the sizes below 2^64; S2_stmt (untwinned) still states 2^32 *)
    assert (HF' : zlength F < rt_bud) by (clear - rtbud_ge__ HF; lia).
    assert (Hao' : Forall (fun o => 0 < zop_ao o < 2 ^ 64) ops)
      by (eapply Forall_impl; [| exact Hao]; intros o Ho; cbv beta in *; lia).
    assert (Hbnd' : Forall (fun o => zlength x + zop_ao o < 2 ^ 64) ops)
      by (eapply Forall_impl; [| exact Hbnd]; intros o Ho; cbv beta in *; lia).
    exact (S2_gen (i0 j p) p j F x ops i' u codes outs Hdec HSI Hzs Hwh Hws Hmd Hw (H_BASE j p F x Hdec) HFr HF' Hfed
             Hao' Hbnd' Hal Erun).
  Qed.
End S2.

End RtBudS.
