(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of           (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZS2n — S2 with every remaining premise named (pc-inflate,           ; Z1's S2, piece 4)

    [S2_final : TRAV -> leave_ui_stmt -> UI0 -> S2_stmt], where
    - [TRAV] bundles        's per-arm facts, word for word the hypotheses of UB.R2W.ZS2l.Section S2 (each a named [T_*]),
    - [leave_ui_stmt] is        's exit fact (InflateInvCall;           item 4),
    - [UI0] is UI of gz_look's handle [i0 j p] (pc-inflate's D).
    The state invariant is UB.R2W.ZS2m.SIz; gz_look's handle's other entry facts are computed here. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2l.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2m.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2i.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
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
(* I4a: the three facts that change at every window are ZTW's texts (g-residue's producers state them). *)
Definition T_QH : Prop := T_QHw.
Definition T_partner : Prop := forall NIs NOs WN TOT0 NIb NOb dI dO Vm W V',
  pinv NIs NOs WN TOT0 Vm -> More dI dO Vm W -> pinv NIb NOb WN TOT0 W ->
  dispatch ivar_slow NF Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
  pinv NIb NOb WN TOT0 (partner dI dO W V').
Definition T_exit : Prop := T_exitw.
Definition T_KEEP : Prop := T_KEEPw.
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

(** ** I4a: S2 for any start handle at wbits WB, with the one call's run within D *)

(** gz_look's handle's facts (i0's), at wbits WB. *)
Definition HStart {ptr : Type} (WB : Z) (i : istate ptr) : Prop :=
  UI (ii_x i) /\ GZs (ii_x i) /\ is_wbits (ii_x i) = WB /\ zsok (ii_z i) /\ is_whave (ii_x i) = 0
  /\ is_wsize (ii_x i) = 0 /\ is_mode (ii_x i) = HEAD /\ ii_w i = None.

(** One call on all of F from [i] decodes it: the ref machine (Z1's) and the slow one (S2's). *)
Definition zdecH {ptr : Type} (i : istate ptr) (F x : list Z) : Prop :=
  forall a : ptr * list Z, exists i1 msg, zi_step i F (zlength x) (Some a) = (i1, zlength F, x, Z_STREAM_END, msg).
Definition zsdecH {ptr : Type} (i : istate ptr) (F x : list Z) : Prop :=
  forall a : ptr * list Z, exists i1 msg, zs_step i F (zlength x) (Some a) = (i1, zlength F, x, Z_STREAM_END, msg).

(** The base: the one call's run from [i], at any room of at least |x|, is within D (FutOK). *)
Definition BaseD {ptr : Type} (D : Z) (i : istate ptr) (F x : list Z) : Prop :=
  forall Rz, zlength x <= Rz < 2 ^ 64 -> FutOK D NF (call_start (ii_x i) (zcb F Rz 0 0 (ii_z i))).

Definition S2W_stmt {ptr : Type} (D WB : Z) : Prop :=
  forall (i : istate ptr) (F x : list Z) (ops : list (@ziop ptr)) (i' : istate ptr) (u codes outs : list Z),
    HStart WB i -> zsdecH i F x -> BaseD D i F x ->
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

(** T_KEEP at the session's wbits. *)
Lemma KEEP_at : T_KEEP -> forall WB, 0 < WB -> forall w, GZ w -> is_wbits (w_s w) = WB ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
  /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1).
Proof. intros T WB HW w G E. apply (T w G). rewrite E. lia. Qed.

Theorem S2_finalW : forall D WB, 0 < WB <= 15 -> D <= 2 ^ WB -> TRAV -> leave_ui_stmt ->
  forall ptr : Type, (S2W_stmt (ptr := ptr)) D WB.
Proof.
  intros D WB HWB HDW (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13 & T14 & T15) LEAVE ptr.
  intros i F x ops i' u codes outs HS Hdec HB0 HFr HF Hfed Hao Hbnd Hal Erun.
  destruct HS as (HU & HG & Hwb & Hzs & Hwh & Hws & Hmd & Hw).
  pose proof (KEEP_at T10 WB ltac:(lia)) as K.
  exact ((S2_gen (ptr := ptr)) D WB HWB HDW T1 T2 T3 T4 T5 T6 (T7 D) T8 (T9 D) K T11 T12 T13 T14 T15 (SIz WB)
           (fun s zc => SIz_entry WB s zc ltac:(lia)) (SIz_leave WB LEAVE T1 K) (SIz_chk WB)
           i (ii_s i) [] F x ops i' u codes outs Hdec (conj HU (conj HG Hwb)) Hzs Hwh Hws Hmd Hw HB0
           HFr HF Hfed Hao Hbnd Hal Erun).
Qed.

End RtBudS.
