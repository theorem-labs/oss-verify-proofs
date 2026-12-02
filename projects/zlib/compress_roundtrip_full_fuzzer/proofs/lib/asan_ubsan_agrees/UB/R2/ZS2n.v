(* U twin of           (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZS2n — S2 with every remaining premise named (pc-inflate,           ; Z1's S2, piece 4)

    [S2_final : TRAV -> leave_ui_stmt -> UI0 -> S2_stmt], where
    - [TRAV] bundles        's per-arm facts, word for word the hypotheses of UB.R2.ZS2l.Section S2 (each a named [T_*]),
    - [leave_ui_stmt] is        's exit fact (InflateInvCall;           item 4),
    - [UI0] is UI of gz_look's handle [i0 j p] (pc-inflate's D).
    The state invariant is UB.R2.ZS2m.SIz; gz_look's handle's other entry facts are computed here. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2iH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2l.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2m.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
Import ListNotations.
Local Open Scope Z_scope.

Notation NF := Z_NO_FLUSH.

(** **        's per-arm facts *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition T_GZ : Prop := forall w, GZ w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> GZ w1)
  /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> GZ w1).
Definition T_PH : Prop := forall w, GZ w -> PH w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PH w1)
  /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PH w1).
Definition T_PHC : Prop := forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> GZ w -> PHC w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHC w1)
  /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHC w1).
Definition T_WIN : Prop := forall w,
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> WinEq w w1)
  /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> WinEq w w1).
Definition T_OF : Prop := forall w, 0 <= ir_have (w_r w) -> 0 <= ir_left (w_r w) -> 0 <= is_length (w_s w) ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> OFr w w1)
  /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 ->
        ir_put (w_r w1) = ir_put (w_r w) /\ ic_outbuf (w_c w1) = ic_outbuf (w_c w)).
Definition T_PRE : Prop := forall NI NO WN TOT0 w, 0 <= NO < 2 ^ 64 -> 0 <= NI < rt_bud -> pinv NI NO WN TOT0 w ->
  GZ w -> PRE w.
Definition T_QH : Prop := forall NIy NOy WNy TOTy NIu NOu WNu TOTu a b y u,
  pinv NIy NOy WNy TOTy y -> pinv NIu NOu WNu TOTu u -> RelH a b y u -> JR a b y u -> PHC y -> GZ y -> GZ u ->
  is_mode (w_s y) <> LENGTH -> QH a b y u.
Definition T_partner : Prop := forall NIs NOs WN TOT0 NIb NOb dI dO Vm W V',
  pinv NIs NOs WN TOT0 Vm -> More dI dO Vm W -> pinv NIb NOb WN TOT0 W ->
  dispatch ivar_slow NF Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
  pinv NIb NOb WN TOT0 (partner dI dO W V').
Definition T_exit : Prop := forall NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1,
  0 <= NOb < 2 ^ 64 -> 0 <= NIb < rt_bud ->
  More dI dO Vm W -> pinv NIs NOs WNs TOTs Vm -> pinv NIb NOb WNb TOTb W ->
  dispatch ivar_slow NF Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
  is_mode (w_s V') <> DICTID -> is_mode (w_s V') <> DICT -> is_wbits (w_s V') = 15 ->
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
  /\ (ir_out (w_r V') - ir_left (w_r V') = b -> JR a b y1 P1).
Definition T_KEEP : Prop := forall w, GZ w -> is_wbits (w_s w) = 15 ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
  /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1).
Definition T_RET : Prop := forall w w1, dispatch ivar_slow NF w = ALeave w1 -> ir_ret (w_r w) = Z_OK ->
  (ir_ret (w_r w1) = Z_OK /\ is_mode (w_s w1) <> DONE)
  \/ (is_mode (w_s w1) = DONE /\ ir_ret (w_r w1) = Z_STREAM_END)
  \/ (is_mode (w_s w1) = BAD /\ ir_ret (w_r w1) = Z_DATA_ERROR).
Definition T_NOIN : Prop := forall w, GZ w -> ir_have (w_r w) = 0 ->
  0 <= ir_left (w_r w) -> 0 <= is_length (w_s w) ->
  is_mode (w_s w) <> DONE ->
  (is_mode (w_s w) = LENGTH -> ir_bits (w_r w) < 32) ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 ->
     ir_have (w_r w1) = 0 /\ is_mode (w_s w1) <> DONE /\ (is_mode (w_s w1) = LENGTH -> ir_bits (w_r w1) < 32))
  /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> is_mode (w_s w1) <> DONE).
Definition T_LEAVELEN : Prop := forall w w1, dispatch ivar_slow NF w = ALeave w1 ->
  is_mode (w_s w1) = LENGTH -> ir_bits (w_r w1) < 32.
Definition T_more : Prop := forall NIs NOs WN TOT0 NIb NOb dI dO V W,
  0 <= NIb < rt_bud -> 0 <= NOb < 2 ^ 64 ->
  pinv NIs NOs WN TOT0 V -> More dI dO V W -> NIb = NIs + dI -> NOb = NOs + dO ->
  arr_len (ic_input (w_c W)) = NIb -> arr_len (ic_outbuf (w_c W)) = NOb ->
  ic_next_in (w_c W) + ic_avail_in (w_c W) = NIb -> ic_next_out (w_c W) + ic_avail_out (w_c W) = NOb ->
  ic_next_in (w_c W) = ic_next_in (w_c V) -> ic_next_out (w_c W) = ic_next_out (w_c V) ->
  (forall i, 0 <= i < NIb -> 0 <= arr_get (ic_input (w_c W)) i < 256) ->
  (forall i, 0 <= i < NOb -> 0 <= arr_get (ic_outbuf (w_c W)) i < 256) ->
  pinv NIb NOb WN TOT0 W.
Definition T_RETRET : Prop := forall w rc w1, dispatch ivar_slow NF w = ARet rc w1 ->
  rc = Z_NEED_DICT \/ rc = Z_MEM_ERROR \/ rc = Z_STREAM_ERROR.

Definition TRAV : Prop :=
  T_GZ /\ T_PH /\ T_PHC /\ T_WIN /\ T_OF /\ T_PRE /\ T_QH /\ T_partner /\ T_exit /\ T_KEEP /\ T_RET /\ T_NOIN
  /\ T_LEAVELEN /\ T_more /\ T_RETRET.

(** UI of gz_look's handle (D) *)
Definition UI0 : Prop := forall (ptr : Type) (j : list Z) (p : ptr), UI (ii_x (i0 j p)).

(** ** gz_look's handle: the computed entry facts *)

Lemma i0_wrap : forall (ptr : Type) j (p : ptr), is_wrap (ii_x (i0 j p)) = 6. Proof. intros. reflexivity. Qed.
Lemma i0_mode : forall (ptr : Type) j (p : ptr), is_mode (ii_x (i0 j p)) = HEAD. Proof. intros. reflexivity. Qed.
Lemma i0_wbits : forall (ptr : Type) j (p : ptr), is_wbits (ii_x (i0 j p)) = 15. Proof. intros. reflexivity. Qed.
Lemma i0_whave : forall (ptr : Type) j (p : ptr), is_whave (ii_x (i0 j p)) = 0. Proof. intros. reflexivity. Qed.
Lemma i0_wsize : forall (ptr : Type) j (p : ptr), is_wsize (ii_x (i0 j p)) = 0. Proof. intros. reflexivity. Qed.
Lemma i0_w : forall (ptr : Type) j (p : ptr), ii_w (i0 j p) = None. Proof. intros. reflexivity. Qed.
Lemma i0_zs : forall (ptr : Type) j (p : ptr), zsok (ii_z (i0 j p)).
Proof.
  intros. assert (E1 : zs_total_in (ii_z (i0 j p)) = 0) by reflexivity.
  assert (E2 : zs_total_out (ii_z (i0 j p)) = 0) by reflexivity.
  assert (E3 : zs_adler (ii_z (i0 j p)) = 0) by reflexivity.
  assert (E4 : zs_data_type (ii_z (i0 j p)) = 0) by reflexivity.
  unfold zsok. rewrite E1, E2, E3, E4. lia.
Qed.
Lemma i0_gz : forall (ptr : Type) j (p : ptr), GZs (ii_x (i0 j p)).
Proof.
  intros. unfold GZs. rewrite i0_wrap, i0_mode. split; [reflexivity|]. split; [discriminate|].
  split; [discriminate|]. split; [discriminate|]. intros X. exfalso. apply X. reflexivity.
Qed.

Theorem S2_final : TRAV -> leave_ui_stmt -> UI0 -> forall ptr : Type, (S2_stmt (ptr := ptr)).
Proof.
  intros (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13 & T14 & T15) LEAVE HUI ptr.
  assert (Hinit : forall (j : list Z) (p : ptr),
    SIz (ii_x (i0 j p)) /\ zsok (ii_z (i0 j p)) /\ is_whave (ii_x (i0 j p)) = 0 /\ is_wsize (ii_x (i0 j p)) = 0
    /\ is_mode (ii_x (i0 j p)) = HEAD /\ ii_w (i0 j p) = None).
  { intros j p. split; [split; [exact (HUI ptr j p) | split; [exact (i0_gz ptr j p) | exact (i0_wbits ptr j p)]]|].
    split; [exact (i0_zs ptr j p)|]. split; [exact (i0_whave ptr j p)|]. split; [exact (i0_wsize ptr j p)|].
    split; [exact (i0_mode ptr j p) | exact (i0_w ptr j p)]. }
  exact ((S2 (ptr := ptr)) T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 SIz SIz_entry (SIz_leave LEAVE T1 T10) SIz_chk
            Hinit).
Qed.

End RtBudS.
