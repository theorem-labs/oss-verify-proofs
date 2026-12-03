(** * spec/zmodel/InfBackStart — inflateBack's start state (       , E24b,           ): [ib_start] is the state
    [InfBack.inflateBack_m] builds before its loop, and it meets [bk_finv] and [bk_xinv] under the call's facts
    (inflateBack_stmtU's premises as              ruled them              ). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv
  InfBackMu InfBackX InfBackFuelBM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.

Definition ib_start (ist : inflate_state) (win : arr) (in_null : bool) (bytes : list Z) (ic : ZArmsGen.ib_inst)
           (oc : ZArmsGen.ib_outst) : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst :=
  let s := iset_window ist win in
  let s := iset_whave (iset_last (iset_mode s TYPE) 0) 0 in
  let have := if in_null then 0 else zlength bytes in
  mkB (mkW s (mkIC (arr_of_list bytes) 0 have (arr_make 0 0) 0 0 0 0 0 0 MSG_NULL)
             (mkIR 0 have 0 (is_wsize s) 0 0 0 0 Z_OK))
      ic oc.

Lemma inflateBack_m_start : forall ist win in_null bytes ic oc in_n,
  inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist win in_null bytes ic oc in_n
  = (let b := back_leave ZArmsGen.ib_out
                (back_loop ZArmsGen.ib_in ZArmsGen.ib_out (16 * (in_n + 16)) (ib_start ist win in_null bytes ic oc)) in
     let w := b_w b in
     mkIBR (iset_self_blk (w_s w) (is_self_blk ist)) (is_window (w_s w)) (b_i b) (b_o b) (ir_ret (w_r w))).
Proof. reflexivity. Qed.

Lemma arr_dflt_upd_s : forall {A} l (a : parr A) ofs, arr_dflt (arr_upd a ofs l) = arr_dflt a.
Proof. induction l as [|x l IH]; intros; cbn [arr_upd]; [reflexivity|]. rewrite IH. apply arr_dflt_set. Qed.

Lemma arr_of_list_bytes : forall l, Forall (fun b => 0 <= b < 256) l -> forall j, 0 <= arr_get (arr_of_list l) j < 256.
Proof.
  intros l H j. destruct (Z_lt_le_dec j 0) as [J0|J0]; [|destruct (Z_lt_le_dec j (zlength l)) as [J1|J1]].
  - rewrite arr_get_oob by (rewrite arr_len_of_list; lia).
    unfold arr_of_list, parr_of_list. rewrite arr_dflt_upd_s. unfold arr_make. rewrite arr_dflt_init. lia.
  - apply (proj1 (Forall_forall _ l) H). apply arr_get_of_list_In_b. lia.
  - rewrite arr_get_oob by (rewrite arr_len_of_list; lia).
    unfold arr_of_list, parr_of_list. rewrite arr_dflt_upd_s. unfold arr_make. rewrite arr_dflt_init. lia.
Qed.

(** the call's facts on the model side (inflateBack_stmtU's premises) *)
Definition ib_start_ok (ist : inflate_state) (win : arr) (in_null : bool) (bytes : list Z) (ic : ZArmsGen.ib_inst)
           (oc : ZArmsGen.ib_outst) : Prop :=
  arr_len (is_lens ist) = 320 /\ arr_len (is_work ist) = 288 /\ arr_len (is_codes ist) = 1444
  /\ ARRB (is_lens ist) (is_work ist) (is_codes ist)
  /\ 0 < is_wsize ist <= 32768 /\ is_wnext ist = 0 /\ is_sane ist = 1
  /\ arr_len win = 32768 /\ (forall j, 0 <= arr_get win j < 256)
  /\ (in_null = true -> bytes = []) /\ (in_null = false -> fst ic = true)
  /\ Forall (fun b => 0 <= b < 256) bytes /\ Forall (fun b => 0 <= b < 256) (snd ic)
  /\ zlength bytes + (if fst ic then 0 else zlength (snd ic)) < 2 ^ 31 /\ zlength (snd ic) < 2 ^ 31
  /\ 0 <= ZArmsGen.ibo_total oc <= DslZlib.IB_OUT_MAX /\ 0 <= ZArmsGen.ibo_calls oc <= ZArmsGen.ibo_total oc
  /\ 0 <= ZArmsGen.ibo_h oc < 2 ^ 64 /\ (ZArmsGen.ibo_stopped oc = 0 \/ ZArmsGen.ibo_stopped oc = 1).

Lemma start_finv : forall ist win in_null bytes ic oc,
  ib_start_ok ist win in_null bytes ic oc -> bk_finv (ib_start ist win in_null bytes ic oc).
Proof.
  intros ist win in_null bytes ic oc
    (A1 & A2 & A3 & AR & Ws & Wn & Sn & Wl & Wb & Nb & N1 & Fb & Fi & In & Il & Ot & Oc & Oh & St).
  pose proof (zlength_nonneg bytes) as Z1. pose proof (zlength_nonneg (snd ic)) as Z2.
  assert (Hh0 : 0 <= (if in_null then 0 else zlength bytes)) by (destruct in_null; lia).
  assert (Hp0 : 0 <= (if fst ic then 0 else zlength (snd ic))) by (destruct (fst ic); lia).
  assert (Eh : (if in_null then 0 else zlength bytes) + (if fst ic then 0 else zlength (snd ic))
               = zlength bytes + (if fst ic then 0 else zlength (snd ic))).
  { destruct in_null; [rewrite (Nb eq_refl); reflexivity | reflexivity]. }
  unfold bk_finv, ib_start, back_pend. cbn [b_w b_i w_s w_c w_r ir_have ir_bits ir_hold ir_next ir_put ir_left ic_input
    is_mode is_wsize is_whave is_wnext is_sane is_lens is_work is_codes iset_whave iset_last iset_mode iset_window].
  repeat apply conj; try lia.
  all: first [ intros j Hj; apply arr_of_list_bytes; exact Fb
             | apply arr_of_list_bytes; exact Fi
             | left; reflexivity
             | exact (proj1 AR) | exact (proj1 (proj2 AR)) | exact (proj2 (proj2 AR))
             | intros E; exfalso; unfold TYPE, LEN in E; lia ].
Qed.

Lemma start_xinv : forall ist win in_null bytes ic oc,
  ib_start_ok ist win in_null bytes ic oc -> bk_xinv (ib_start ist win in_null bytes ic oc).
Proof.
  intros ist win in_null bytes ic oc
    (A1 & A2 & A3 & AR & Ws & Wn & Sn & Wl & Wb & Nb & N1 & Fb & Fi & In & Il & Ot & Oc & Oh & St).
  unfold bk_xinv, ib_start. cbn [b_w b_i b_o w_s w_c w_r ir_have ir_bits ir_next ic_input ic_msg
    is_mode is_wsize is_window is_last is_sane iset_whave iset_last iset_mode iset_window].
  repeat apply conj; try lia.
  - exact Wb.
  - rewrite arr_len_of_list. destruct in_null; [rewrite (Nb eq_refl); reflexivity | lia].
  - destruct ic as [srv bs]. cbn [fst snd] in N1 |- *. destruct srv.
    + left. reflexivity.
    + right. destruct in_null; [| discriminate (N1 eq_refl)]. repeat split; reflexivity.
Qed.

(** the measure at the start: 16 per input byte the call can see, plus 1 *)
Lemma start_mu : forall ist win in_null bytes ic oc,
  ib_start_ok ist win in_null bytes ic oc ->
  back_mu (ib_start ist win in_null bytes ic oc) = 16 * (zlength bytes + (if fst ic then 0 else zlength (snd ic))) + 1.
Proof.
  intros ist win in_null bytes ic oc (_ & _ & _ & _ & _ & _ & _ & _ & _ & Nb & _).
  unfold back_mu, back_pend, ib_start. cbn [b_w b_i w_s w_r ir_have ir_bits is_mode iset_whave iset_last iset_mode
                                            iset_window].
  assert (E : (if in_null then 0 else zlength bytes) = zlength bytes).
  { destruct in_null; [rewrite (Nb eq_refl); reflexivity | reflexivity]. }
  rewrite E. replace ((TYPE =? DONE) || (TYPE =? BAD)) with false by reflexivity. lia.
Qed.
