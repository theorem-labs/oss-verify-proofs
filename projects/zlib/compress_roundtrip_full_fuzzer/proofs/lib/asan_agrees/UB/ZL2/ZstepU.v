(** * UB.ZL2.ZstepU -- P3 / P5 of every size (pc-inflate,           ): the never-wrap copy at the harness call level,
    and its agreement.

    - [izc_okU]: IRealS.izc_ok with 2^64 for 2^32 (beyond any file under the lps cap).
    - [lv_preIU] / [inflate_denU]: IRealS.lv_preI / inflate_den with the leave's two counts unwrapped and the U loop.
    - [zstepU]: ZL2.I4bRun.zstep over HarnessFactsU.inflate_p and inflate_denU.
    - [zstepU_agree]: on a call izc_ok accepts, from a state with UI and WCL whose call is zcall_ok, zstepU = zstep.
      It is InflateUCall.inflate_p_agree twice and [inflate_den_agree] once. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate
  InflateInvW InflateInv InflateInvApi InflateInvLoop InflateInvCall HarnessFacts InflateCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import I4bRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel Require InflateArmsU HarnessFactsU InflateUCall.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module AU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU expanded *)
(* kitfix4 alias stage: Module HU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU expanded *)
(* kitfix4 alias stage: Module UC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateUCall expanded *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Section RtBudS.
Context `{RB : RtBud}.

Definition izc_okU (inb : list Z) (ao : Z) : bool :=
  (Z.of_nat (length inb) + 4 <? rt_bud) && (0 <=? ao) && (ao <? 2 ^ 64).

Definition lv_preIU (w : iw) : inflate_state * icall :=
  let w := RESTORE w in
  let s := w_s w in let c := w_c w in let r := w_r w in
  let in_ := ir_in r - ic_avail_in c in
  let out := ir_out r - ic_avail_out c in
  let c := icset_total_in c (wrap64 (ic_total_in c + in_)) in
  let c := icset_total_out c (wrap64 (ic_total_out c + out)) in
  let s := iset_total s (wrap64 (is_total s + out)) in
  let '(s, c) :=
    if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) then
      let v := UPDATE_CHECK_bytes s (is_check s)
                 (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
      (iset_check s v, icset_adler c v)
    else (s, c) in
  let c := icset_data_type c
             (is_bits s + (if negb (is_last s =? 0) then 64 else 0) +
              (if is_mode s =? TYPE then 128 else 0) +
              (if (is_mode s =? LEN_) || (is_mode s =? COPY_) then 256 else 0)) in
  (s, c).

Definition inflate_denU (iv : ivariant) (s : inflate_state) (zc : ZCall) (flush : Z) : inflate_state * ZRet :=
  let c := icall_of_zcall zc in
  if inflateStateCheck s then (s, zret_of_icall c Z_STREAM_ERROR)
  else
    let s := if is_mode s =? TYPE then iset_mode s TYPEDO else s in
    let w := mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK) in
    let w := LOAD w in
    let w := wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK) in
    let '(stop, w) := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.inf_loop iv flush w in
    match stop with
    | SRet rc => (w_s w, zret_of_icall (w_c w) rc)
    | SLeave => let '(s', c') := lv_preIU w in (iset_mode s' MEM, zret_of_icall c' Z_MEM_ERROR)
    end.

Section RunU.
Context {ptr : Type}.

Definition zstepU (iv : ivariant) (i : istate ptr) (inb : list Z) (ao : Z) (a : option (ptr * list Z)) (fl : Z)
    : istate ptr * Z * list Z * Z * option (list Z) :=
  if negb (izc_okU inb ao) then (i, 0, [], Z_STREAM_ERROR, None) else
  let zc := izc i inb ao in
  let r0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.inflate_p iv None (ii_x i) zc fl in
  match ii_w i with
  | Some _ => ifin i (ii_w i) (fst r0)
  | None =>
      match snd r0 with
      | Some n =>
          match a with
          | Some (pw, jw) => ifin i (Some pw) (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.inflate_p iv (Some (IB_WINDOW, jorc jw)) (ii_x i) zc fl))
          | None => ifin i None (inflate_denU iv (ii_x i) zc fl)
          end
      | None => ifin i None (fst r0)
      end
  end.

End RunU.

Lemma lv_preI_agree : forall NI NO WN TOT0 w, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  LRNGq NI NO WN TOT0 w -> lv_preIU w = lv_preI w.
Proof.
  intros NI NO WN TOT0 [s c r] HI HO LR. apply LRNGq_iff in LR. destruct LR as (SR & CI & RI & WI & CR).
  unfold RINV in RI. destruct RI as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & _).
  unfold lv_preIU, lv_preI, RESTORE. cbv zeta.
  cbn [w_s w_c w_r icset_next_out icset_avail_out icset_next_in icset_avail_in ic_avail_in ic_avail_out].
  rewrite (wrap32_id (ir_in r - ir_have r)) by lia. rewrite (wrap32_id (ir_out r - ir_left r)) by lia.
  reflexivity.
Qed.

Theorem inflate_den_agree : forall iv s zc fl, UI s -> zcall_ok zc -> WCL s ->
  inflate_denU iv s zc fl = inflate_den iv s zc fl.
Proof.
  intros iv s zc fl U ZC WC.
  pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
  unfold inflate_denU, inflate_den. destruct (inflateStateCheck s) eqn:Hc; [reflexivity|].
  assert (EW : wset_r (LOAD (mkW (if is_mode s =? TYPE then iset_mode s TYPEDO else s) (icall_of_zcall zc)
                                 (mkIR 0 0 0 0 0 0 0 0 Z_OK)))
                      (irset_ret (irset_out (irset_in (w_r (LOAD (mkW (if is_mode s =? TYPE then iset_mode s TYPEDO else s)
                                                                  (icall_of_zcall zc) (mkIR 0 0 0 0 0 0 0 0 Z_OK))))
                                                      (ir_have (w_r (LOAD (mkW (if is_mode s =? TYPE then iset_mode s TYPEDO else s)
                                                                  (icall_of_zcall zc) (mkIR 0 0 0 0 0 0 0 0 Z_OK))))))
                                            (ir_left (w_r (LOAD (mkW (if is_mode s =? TYPE then iset_mode s TYPEDO else s)
                                                                  (icall_of_zcall zc) (mkIR 0 0 0 0 0 0 0 0 Z_OK))))))
                                 Z_OK)
               = W1M s (icall_of_zcall zc)).
  { unfold W1M, s_entryM, LOAD, wset_r. cbn. destruct (is_mode s =? TYPE); reflexivity. }
  cbv zeta. rewrite EW.
  pose proof (ui_entry s zc U ZC WC) as PI.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateUCall.inf_loop_agree iv fl _ _ _ _ _ HNI HNO PI).
  pose proof (inf_loop_exit iv fl _ _ (arr_len (is_window s)) (zs_total_out (zc_strm zc)) HNI HNO _ PI) as X.
  cbv zeta in X. destruct (inf_loop iv fl (W1M s (icall_of_zcall zc))) as [stop w'].
  cbn [fst snd] in X. destruct X as (LR & _).
  destruct stop as [|rc]; [| reflexivity].
  rewrite (lv_preI_agree _ _ _ _ w' HNI HNO LR). reflexivity.
Qed.

Theorem zstepU_agree : forall {ptr} iv (i : istate ptr) inb ao a fl,
  izc_ok inb ao = true -> UI (ii_x i) -> WCL (ii_x i) -> zcall_ok (izc i inb ao) ->
  zstepU iv i inb ao a fl = zstep iv i inb ao a fl.
Proof.
  intros ptr iv i inb ao a fl EK U WC ZC. unfold zstepU, zstep.
  pose proof (@rt_bud_ge _) as Hbud_.
  assert (EU : izc_okU inb ao = true).
  { unfold izc_ok in EK. apply andb_true_iff in EK as [EK E3]. apply andb_true_iff in EK as [E1 E2].
    apply Z.ltb_lt in E1. apply Z.ltb_lt in E3. unfold izc_okU.
    apply andb_true_intro; split; [apply andb_true_intro; split; [apply Z.ltb_lt; lia | exact E2]
                                  | apply Z.ltb_lt; lia]. }
  rewrite EK, EU. cbn [negb]. cbv zeta.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateUCall.inflate_p_agree iv None (ii_x i) (izc i inb ao) fl U ZC WC).
  rewrite (inflate_den_agree iv (ii_x i) (izc i inb ao) fl U ZC WC).
  destruct a as [[pw jw]|]; [| reflexivity].
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateUCall.inflate_p_agree iv (Some (IB_WINDOW, jorc jw)) (ii_x i) (izc i inb ao) fl U ZC WC). reflexivity.
Qed.

End RtBudS.
