(*        2026-11-12 (minigzip at zlib 1.4): BridgeM/Infl's loop_ok / loop_ret take one more premise on RT's start
   state, IGate.gate_ok (the state on which zlib 1.4's LEN gate, with its bits < 8 test, and RT 1.3.1's agree).  RT's
   one call starts from the fresh state with an empty accumulator, so it holds ([entry_gate31]).  b3_zero and every
   other statement of this file are unchanged.  Edits marked [14]. *)
(** * R2.ZB3Top — B3 at zero junk: RT's gzip decode is the zmodel's one call at gz_look's handle (pc-inflate,
      2026-11-03; R2's B3, the top over        's BridgeM)

    [b3_zero]: when RT's [zr_inf_call] (inflateInit2 at windowBits 31) decodes all of F to x and returns
    Z_STREAM_END, the zmodel's one call at [i0 [] p] (gz_look's handle on all-zero junk) consumes all of F, writes x
    and returns Z_STREAM_END, at every window answer: [zdec31 [] p F x].
    - premises beside the decode: F holds bytes, |F| < 2^32, |x| < 2^31, and F[2] = 8, F[3] = 0 (CM 8, FLG 0:
             's BridgeM covers minigzip's header only);
    - the RT side ([rt_side31]) and the loops ([loop_ok], [fuel_inf_loop]) are group I's, ported to wbits 31 and to
      gz_look's handle; the entry ([entry_inv31]) is new; the zmodel's leave ([leave_p_fin]) asks no window, since
      CHECK made out = left and no window was ever allocated. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateArms
  HarnessFacts InflateInv InflateInvCall InflateInvApi InflateInvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateInvC InflateInvLoop.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsIn Inflate Codec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ZRepro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM Require Import IRelArr IRelInfl IFuelInfl S5IFields.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM Require IFuelInflT.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM.Infl Require Import IInv ILoop ITopExit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM.Infl Require IGate.   (* [14] *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require Import ZRun ZD0 ZS2Defs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require ZS2a ZS2f ZS2m ZTrack.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module RCo := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Codec.
Module CH := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Chunk.

(* ------------------------------------------------------------------------- *)
(* RT at windowBits 31                                                       *)
(* ------------------------------------------------------------------------- *)

Definition rt_z31 : RI.Strm :=
  match RI.inflateInit2 RCo.z_fresh RCo.state_fresh 31 with Some (z, _) => z | None => RCo.z_fresh end.
Definition rt_st31 : RI.IState :=
  match RI.inflateInit2 RCo.z_fresh RCo.state_fresh 31 with Some (_, s) => s | None => RCo.state_fresh end.

Lemma rt_init31_eq : RI.inflateInit2 RCo.z_fresh RCo.state_fresh 31 = Some (rt_z31, rt_st31).
Proof. vm_compute. reflexivity. Qed.

Arguments rt_z31 : simpl never.
Arguments rt_st31 : simpl never.

Definition rt_args' (z : RI.Strm) (s : RI.IState) (enc : list Z) (n : Z) : RI.InfArgs :=
  {| RI.g_st := s; RI.g_state_null := false; RI.g_z := z;
     RI.g_inbuf := RBa.zlist enc; RI.g_next_in := 0;
     RI.g_avail_in := CH.zlen enc; RI.g_in_null := false;
     RI.g_outbuf := RBa.zzero; RI.g_next_out := 0;
     RI.g_avail_out := n; RI.g_out_null := false;
     RI.g_flush := 0; RI.g_walloc := true;
     RI.g_wfresh := RBa.zzero |}.

Definition rt_args31 (enc : list Z) (n : Z) : RI.InfArgs := rt_args' rt_z31 rt_st31 enc n.

Lemma rt_call_eq : forall z s enc n,
  ZRepro.zr_inf_call 0 s z enc n
  = match RI.inf_loop (RI.inf_fuel (RI.inf_st0 (rt_args' z s enc n))) (RI.inf_ctx (rt_args' z s enc n))
                      (RI.inf_st0 (rt_args' z s enc n)) with
    | Some (RI.InfRet q r) =>
        Some (r, CH.zlen enc - RB.br_have (RI.q_br q), RI.q_st q, RI.q_z q,
              RI.ob_slice (RI.q_ob q) 0 (RI.o_put (RI.q_ob q)))
    | Some (RI.InfLeave q) =>
        let '(q', r) := RI.inf_leave (RI.inf_ctx (rt_args' z s enc n)) q in
        Some (r, CH.zlen enc - RB.br_have (RI.q_br q'), RI.q_st q', RI.q_z q',
              RI.ob_slice (RI.q_ob q') 0 (RI.o_put (RI.q_ob q')))
    | _ => None
    end.
Proof.
  intros z s enc n. unfold ZRepro.zr_inf_call. fold (rt_args' z s enc n).
  unfold RI.inflate_model. cbv zeta.
  change (RI.g_state_null (rt_args' z s enc n) || RI.g_out_null (rt_args' z s enc n)
          || (RI.g_in_null (rt_args' z s enc n) && negb (RI.g_avail_in (rt_args' z s enc n) =? 0)))
    with false.
  cbv beta iota.
  destruct (RI.inf_loop _ _ _) as [[q|q|q r|m|]|]; cbv beta iota; try reflexivity.
  destruct (RI.inf_leave _ q) as [q' r]. reflexivity.
Qed.

Lemma rt_st31_facts :
  RI.h_mode (RI.s_hdr rt_st31) = RI.M_HEAD /\ RI.s_hold rt_st31 = 0 /\ RI.s_bits rt_st31 = 0
  /\ (forall i, code_rng (RI.t_codes (RI.s_tab rt_st31) i)).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  intros i. assert (E : RI.t_codes (RI.s_tab rt_st31) i = RBa.mkCode 0 0 0) by (vm_compute; reflexivity).
  rewrite E. unfold code_rng. cbn [RBa.c_op RBa.c_bits RBa.c_val]. lia.
Qed.

Lemma rt_q0_eq31 : forall enc n,
  RI.inf_st0 (rt_args31 enc n)
  = {| RI.q_st := rt_st31; RI.q_z := rt_z31;
       RI.q_br := {| RB.br_in := RBa.zlist enc; RB.br_have := CH.zlen enc; RB.br_next := 0;
                     RB.br_hold := 0; RB.br_bits := 0 |};
       RI.q_ob := {| RI.o_buf := RBa.zzero; RI.o_put := 0; RI.o_left := n |};
       RI.q_in := CH.zlen enc; RI.q_out := n; RI.q_ret := RBa.Z_OK |}.
Proof.
  intros enc n. pose proof rt_st31_facts as (Rm & Rh & Rb & _).
  unfold RI.inf_st0, rt_args31, rt_args'. cbn [RI.g_st RI.g_z RI.g_inbuf RI.g_next_in RI.g_avail_in
    RI.g_outbuf RI.g_next_out RI.g_avail_out].
  rewrite Rm, Rh, Rb. reflexivity.
Qed.

Theorem entry_ctx31 : forall enc n, ctx_rel FL (RI.inf_ctx (rt_args31 enc n)).
Proof. intros enc n. split; reflexivity. Qed.

(** [14] The gate invariant at RT's entry: the accumulator is empty (0 bits). *)
Lemma entry_gate31 : forall enc n, IGate.gate_ok (RI.inf_st0 (rt_args31 enc n)).
Proof.
  intros enc n. rewrite rt_q0_eq31. unfold IGate.gate_ok, IGate.gkb.
  cbn [RI.q_br RI.q_ob RB.br_bits RB.br_have RI.o_left]. lia.
Qed.

Check 3001%nat.

(* ------------------------------------------------------------------------- *)
(* gz_look's handle at zero junk                                             *)
(* ------------------------------------------------------------------------- *)

Definition s0c : inflate_state := ii_x (@i0 unit [] tt).
Definition z0c : zstrm := ii_z (@i0 unit [] tt).

(* by the reset's shape, not by conversion: [reflexivity] across two ptr types evaluates the whole state *)
Lemma i0_shape : forall ptr (p : ptr),
  i0 [] p = mkIState (fst (fst (inflateReset ivar_ref (fst (init31 [])) (snd (init31 [])))))
                     (snd (fst (inflateReset ivar_ref (fst (init31 [])) (snd (init31 []))))) p None.
Proof.
  intros. unfold i0, gi_reset_of. cbn [ii_x ii_z ii_s ii_w].
  destruct (inflateReset ivar_ref (fst (init31 [])) (snd (init31 []))) as [[s z] r]. reflexivity.
Qed.
Lemma i0x : forall ptr (p : ptr), ii_x (i0 [] p) = s0c.
Proof. intros. unfold s0c. rewrite (i0_shape ptr p), (i0_shape unit tt). cbn [ii_x]. reflexivity. Qed.
Lemma i0z : forall ptr (p : ptr), ii_z (i0 [] p) = z0c.
Proof. intros. unfold z0c. rewrite (i0_shape ptr p), (i0_shape unit tt). cbn [ii_z]. reflexivity. Qed.
Lemma i0w : forall ptr (p : ptr), ii_w (i0 [] p) = None.
Proof. intros. rewrite (i0_shape ptr p). cbn [ii_w]. reflexivity. Qed.

Lemma s0c_facts :
  is_mode s0c = HEAD /\ is_hold s0c = 0 /\ is_bits s0c = 0
  /\ is_total s0c = 0 /\ is_wrap s0c = 6 /\ is_wbits s0c = 15
  /\ is_havedict s0c = 0 /\ is_sane s0c = 1
  /\ is_wsize s0c = 0 /\ is_whave s0c = 0 /\ is_wnext s0c = 0
  /\ is_window_blk s0c = None /\ inflateStateCheck s0c = false /\ is_flags s0c = -1 /\ is_head s0c = 0
  /\ arr_len (is_window s0c) = 0.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma s0c_entry : s_entryM s0c = s0c.
Proof. unfold s_entryM. replace (is_mode s0c =? TYPE) with false by (vm_compute; reflexivity). reflexivity. Qed.

Lemma z0c_facts :
  zs_total_in z0c = RI.z_tin rt_z31 /\ zs_total_out z0c = RI.z_tout rt_z31
  /\ zs_adler z0c = RI.z_adler rt_z31 /\ zs_data_type z0c = RI.z_dtype rt_z31
  /\ zs_total_out z0c = 0 /\ zs_total_in z0c = 0 /\ 0 <= zs_adler z0c < 2 ^ 64 /\ zs_data_type z0c = 0.
Proof. repeat split; vm_compute; first [reflexivity | discriminate]. Qed.

Lemma s0c_related : is_rel s0c rt_st31.
Proof. apply is_relb_sound. vm_compute. reflexivity. Qed.

Check 3002%nat.

(* ------------------------------------------------------------------------- *)
(* Arrays                                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma arr_get_of_list_all : forall l j, 0 <= j -> arr_get (arr_of_list l) j = RBa.zlist l j.
Proof.
  intros l j Hj. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 j 0).
  unfold arr_inb. rewrite arr_len_make, arr_get_make, Z.add_0_l, Z.sub_0_r. unfold RBa.zlist.
  destruct (Z.leb_spec 0 j) as [_|]; [|lia].
  destruct (Z.ltb_spec j (zlength l)) as [Hl|Hl]; cbn [andb].
  - reflexivity.
  - symmetry. apply nth_overflow. unfold zlength in Hl. lia.
Qed.

Lemma zlist_byte : forall l, Forall (fun b => 0 <= b < 256) l -> forall j, 0 <= RBa.zlist l j < 256.
Proof.
  intros l Hb j. unfold RBa.zlist.
  destruct (Nat.lt_ge_cases (Z.to_nat j) (length l)) as [H|H].
  - rewrite Forall_forall in Hb. apply Hb, nth_In, H.
  - rewrite nth_overflow by exact H. lia.
Qed.

Lemma map_mod256_id : forall l, Forall (fun b => 0 <= b < 256) l -> map (fun v => v mod 256) l = l.
Proof.
  induction l as [|b l IH]; intros H; [reflexivity|]. inversion H as [|? ? Hb Hl]; subst.
  cbn [map]. rewrite (IH Hl), Z.mod_small by lia. reflexivity.
Qed.

Lemma zlen_zlength : forall l, CH.zlen l = zlength l.
Proof. intros l. reflexivity. Qed.

Check 3003%nat.

(* ------------------------------------------------------------------------- *)
(* The loop-entry states                                                     *)
(* ------------------------------------------------------------------------- *)

(** The loop's entry state, in ui_entry's W1M form (call_start equals it by ZS2m.cs_W1M; rewritten, never
    converted: the kernel's conversion between the two forms took minutes). *)
Definition w0c (enc : list Z) (n : Z) : iw := W1M s0c (icall_of_zcall (mkZCall enc n z0c)).

Lemma izc_i0 : forall ptr (p : ptr) enc n, Forall (fun b => 0 <= b < 256) enc ->
  izc (i0 [] p) enc n = mkZCall enc n z0c.
Proof. intros ptr p enc n Hb. unfold izc. rewrite map_mod256_id by exact Hb. rewrite i0z. reflexivity. Qed.

Theorem entry_inv31 : forall enc n,
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < 2 ^ 32 -> 0 <= n < 2 ^ 31 ->
  nth 2 enc 0 = 8 -> nth 3 enc 0 = 0 ->
  inv (w0c enc n) (RI.inf_st0 (rt_args31 enc n)).
Proof.
  intros enc n Hb Hlen Hn H2 H3.
  pose proof s0c_facts as (Hm & Hh & Hbt & Htot & Hwr & Hwb & Hhd & Hsn & Hws & Hwh & Hwn & Hblk & _ & Hfl & Hhe & _).
  pose proof rt_st31_facts as (Rm & _ & _ & Rc).
  pose proof z0c_facts as (Z1 & Z2 & Z3 & Z4 & Z5 & _).
  pose proof s0c_related as Hrel.
  pose proof (zlength_nonneg enc) as Hl0.
  rewrite rt_q0_eq31. unfold w0c, W1M. rewrite s0c_entry.
  split.
  2:{ unfold imode, RI.q_mode. cbn [RI.q_st]. rewrite Rm.
      cbn [w_s w_c w_r wset_r irset_in irset_out irset_ret ir_bits ir_next icall_of_zcall ic_input ic_next_in
           zc_input].
      intros _. rewrite Hbt. split; [reflexivity|]. split; [exact Hfl|].
      rewrite !arr_get_of_list_all by lia. unfold RBa.zlist. cbn [Z.add].
      split; [exact H2 | exact H3]. }
  unfold icore, iw_rel. cbv zeta.
  cbn [w_s w_c w_r wset_r irset_in irset_out irset_ret ir_hold ir_bits ir_next ir_have ir_put ir_left
       ir_in ir_out ir_ret icall_of_zcall ic_input ic_outbuf ic_total_out ic_next_in ic_avail_in ic_next_out
       ic_avail_out zc_input zc_avail_out zc_strm
       RI.q_st RI.q_br RI.q_ob RI.q_z RI.q_in RI.q_out RI.q_ret
       RB.br_hold RB.br_bits RB.br_next RB.br_have RB.br_in RI.o_put RI.o_left RI.o_buf].
  Check 3010%nat.
  split; [split; [exact (proj1 Hrel)|]|].
  - (* the registers against BR / OB *)
    rewrite arr_len_of_list.
    repeat split; try reflexivity; try lia.
    all: try (intros i Hi; apply arr_get_of_list_all; lia).
    all: try (intros i Hi; lia).
    all: try (unfold zstrm_rel; cbn [ic_total_in ic_total_out ic_adler ic_data_type]; repeat split; assumption).
  - repeat split.
    all: try first
      [ lia
      | reflexivity
      | (intros i Hi; split; [apply arr_get_of_list_all; exact Hi | apply zlist_byte; exact Hb])
      | (intros i Hi; rewrite arr_get_make; reflexivity)
      | exact Z5 | exact Htot | exact Hwb | exact Hhd | exact Hsn
      | exact Hws | exact Hwh | exact Hwn | exact Hblk | exact Hhe
      | (right; exact Hwr)
      | (intros H; exfalso; apply H; exact Hm)
      | (intros _ HW; rewrite Hwr in HW; discriminate HW)
      | (intros _; exact Hhe)
      | (intros _ HF; exfalso; apply HF; exact Hfl)
      | apply Rc
      | (match goal with |- context [RI.w_win (RI.s_win rt_st31) ?i] =>
           assert (E : RI.w_win (RI.s_win rt_st31) i = 0) by (vm_compute; reflexivity); lia end)
      | (cbv [RBa.zzero RBa.zconst]; lia)
      | (apply arr_get_of_list_all; assumption)
      | (match goal with |- context [RBa.zlist ?l ?i] => pose proof (zlist_byte l Hb i); lia end)
      | (match goal with |- ?G => idtac "ENTRYGOAL" G; fail end) ].
Qed.

Check 3004%nat.

(* ------------------------------------------------------------------------- *)
(* RT's side                                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma rt_side31 : forall n enc out cons s' z',
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < 2 ^ 32 -> 0 <= n < 2 ^ 31 ->
  nth 2 enc 0 = 8 -> nth 3 enc 0 = 0 ->
  ZRepro.zr_inf_call 0 rt_st31 rt_z31 enc n = Some (RBa.Z_STREAM_END, cons, s', z', out) ->
  exists qf q',
    RI.inf_loop (RI.inf_fuel (RI.inf_st0 (rt_args31 enc n))) (RI.inf_ctx (rt_args31 enc n))
                (RI.inf_st0 (rt_args31 enc n)) = Some (RI.InfLeave qf)
    /\ RI.q_ret qf = RBa.Z_STREAM_END
    /\ RI.inf_leave (RI.inf_ctx (rt_args31 enc n)) qf = (q', RBa.Z_STREAM_END)
    /\ out = RI.ob_slice (RI.q_ob q') 0 (RI.o_put (RI.q_ob q'))
    /\ cons = CH.zlen enc - RB.br_have (RI.q_br q').
Proof.
  intros n enc out cons s' z' Hb Hlen Hn H2 H3 Hx.
  pose proof (entry_inv31 enc n Hb Hlen Hn H2 H3) as Hinv. pose proof (entry_ctx31 enc n) as Hc.
  rewrite (rt_call_eq rt_z31 rt_st31 enc n) in Hx.
  change (rt_args' rt_z31 rt_st31 enc n) with (rt_args31 enc n) in Hx.
  destruct (RI.inf_loop _ _ _) as [[qf|qf|qf rc|m|]|] eqn:EL; cbv beta iota in Hx; try discriminate Hx.
  - destruct (RI.inf_leave _ qf) as [q' r] eqn:EV. injection Hx as Er Ec _ _ Eo.
    exists qf, q'. split; [reflexivity|]. split.
    + apply (rt_leave_ret (RI.inf_ctx (rt_args31 enc n))). rewrite EV. exact Er.
    + split; [rewrite EV, Er; reflexivity|]. split; [exact (eq_sym Eo) | exact (eq_sym Ec)].
  - injection Hx as Er _ _ _ _. exfalso.
    exact (loop_ret _ _ _ _ qf rc Hc Hinv (entry_gate31 enc n) EL Er).   (* [14] *)
Qed.

(** RT's leave keeps the bit reader. *)
Lemma rt_leave_br : forall c w q, IInv.ifin w q -> RI.q_ret q = RBa.Z_STREAM_END ->
  RI.q_br (fst (RI.inf_leave c q)) = RI.q_br q.
Proof.
  intros c w q [Hrel [Hout [_ [Hws _]]]] Hret.
  destruct Hrel as ((_ & Hw & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hlo & _ & _ & _ & _ & _ & _ & Ho & _).
  destruct Hw as (_ & Hwsz & _).
  assert (Hq : RI.q_out q = RI.o_left (RI.q_ob q)) by congruence.
  assert (Hw0 : RI.w_wsize (RI.s_win (RI.q_st q)) = 0) by congruence.
  unfold RI.inf_leave, RI.q_restore. cbv beta zeta.
  cbn [RI.qset_st RI.q_st RI.q_ob RI.q_out RI.q_ret RI.set_bits RI.set_hold RI.s_win].
  rewrite Hw0, Hq, !Z.eqb_refl. cbn [negb andb orb].
  unfold RI.inf_leave_tail. cbv beta zeta.
  destruct (negb _ && negb _);
    cbn [RI.q_br RI.q_ob RI.q_ret RI.q_st RI.q_z RI.qset_ret RI.qset_z RI.qset_out RI.qset_in RI.qset_st
         RI.qcheck fst snd];
    reflexivity.
Qed.

Check 3005%nat.

(* ------------------------------------------------------------------------- *)
(* The zmodel's side                                                         *)
(* ------------------------------------------------------------------------- *)

Ltac pj :=
  cbn [w_s w_c w_r fst snd
       is_mode is_wsize is_hold is_bits is_wrap is_total is_check is_last is_flags
       iset_hold iset_bits iset_total iset_check
       ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       icset_next_in icset_avail_in icset_next_out icset_avail_out icset_total_in icset_total_out icset_adler
       icset_data_type
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret wset_r irset_in irset_out irset_ret
       icall_of_zcall zc_input zc_avail_out zc_strm
       zr_consumed zr_output zr_rc zret_of_icall].

(** The zmodel's leave after a successful loop: no window is asked (out = left and no window), all of the call's
    consumed count, output and END come out. *)
Lemma leave_p_fin : forall ans w q, IInv.ifin w q -> RI.q_ret q = RBa.Z_STREAM_END ->
  snd (inf_leave_p ans Z_NO_FLUSH w) = None
  /\ zr_consumed (snd (fst (inf_leave_p ans Z_NO_FLUSH w))) = ir_next (w_r w)
  /\ zr_output (snd (fst (inf_leave_p ans Z_NO_FLUSH w))) = arr_slice (ic_outbuf (w_c w)) 0 (ir_put (w_r w))
  /\ zr_rc (snd (fst (inf_leave_p ans Z_NO_FLUSH w))) = Z_STREAM_END.
Proof.
  intros ans w q [Hrel [Hout [Htot [Hws Hpl]]]] Hret.
  destruct Hrel as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr).
  assert (Hr' : ir_ret (w_r w) = Z_STREAM_END) by (rewrite Hr, Hret; reflexivity).
  destruct w as [s c r]. cbn [w_s w_c w_r] in *.
  assert (LN : leave_need Z_NO_FLUSH (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r)))
                 (w_r (RESTORE (mkW s c r))) = false).
  { unfold leave_need, RESTORE. pj. rewrite Hws, Hout.
    match goal with |- context [negb (?a =? ?b) && _] =>
      replace (a =? b) with true by (symmetry; apply Z.eqb_eq; reflexivity) end.
    reflexivity. }
  unfold inf_leave_p. cbv zeta. rewrite LN. cbv beta iota.
  unfold leave_tail, RESTORE. cbv zeta. pj.
  match goal with |- context [if ?b then _ else _] => destruct b end; cbv beta iota; pj;
  rewrite ?Hr'; change (Z_STREAM_END =? Z_OK) with false; rewrite ?andb_false_r; cbv beta iota;
  (split; [reflexivity|]); (split; [reflexivity|]); (split; reflexivity).
Qed.

Check 3006%nat.

Lemma UI_s0c : UI s0c.
Proof. unfold s0c. exact (UI0_ok unit [] tt). Qed.

Check 3019%nat.

Lemma zcall_ok_z0c : forall enc n, Forall (fun b => 0 <= b < 256) enc -> zlength enc < 2 ^ 32 -> 0 <= n < 2 ^ 31 ->
  zcall_ok (mkZCall enc n z0c).
Proof.
  intros enc n Hb Hlen Hn. pose proof z0c_facts as (_ & _ & _ & _ & T1 & T2 & A & D).
  unfold zcall_ok. cbn [zc_input zc_avail_out zc_strm]. rewrite T1, T2, D.
  split; [exact Hb|]. repeat split; lia.
Qed.

Check 3017%nat.

Lemma WCL_s0c : WCL s0c.
Proof. pose proof s0c_facts as (_ & _ & _ & _ & _ & Hwb & _). intros X. rewrite Hwb in X. discriminate X. Qed.

Check 3018%nat.

(** pinv at the call's entry, from UI0 (ui_entry), in ui_entry's own form. *)
Lemma pinv_w0c : forall enc n, Forall (fun b => 0 <= b < 256) enc -> zlength enc < 2 ^ 32 -> 0 <= n < 2 ^ 31 ->
  pinv (zlength (zc_input (mkZCall enc n z0c))) (zc_avail_out (mkZCall enc n z0c)) (arr_len (is_window s0c))
    (zs_total_out (zc_strm (mkZCall enc n z0c))) (W1M s0c (icall_of_zcall (mkZCall enc n z0c))).
Proof.
  intros enc n Hb Hlen Hn.
  pose proof (ui_entry s0c (mkZCall enc n z0c) UI_s0c (zcall_ok_z0c enc n Hb Hlen Hn) WCL_s0c) as U.
  exact U.
Qed.

Check 3020%nat.

Lemma pinvc_w0c : forall enc n, Forall (fun b => 0 <= b < 256) enc -> zlength enc < 2 ^ 32 -> 0 <= n < 2 ^ 31 ->
  InflateInvC.pinvc (zlength (zc_input (mkZCall enc n z0c))) (zc_avail_out (mkZCall enc n z0c)) (arr_len (is_window s0c))
    (zs_total_out (zc_strm (mkZCall enc n z0c))) (w0c enc n).
Proof.
  intros enc n Hb Hlen Hn.
  pose proof (pinv_w0c enc n Hb Hlen Hn) as ((HNI & HNO) & LR & SI & XI & _ & CI & WCl).
  pose proof s0c_facts as (Hm0 & _ & Hbt & _).
  split; [split; assumption|]. split; [exact LR|]. split; [exact SI|]. split; [exact XI|].
  split; [| split; [exact CI | exact WCl]].
  unfold InflateInvC.bcnt, w0c, W1M. pj. rewrite s0c_entry, Hbt. lia.
Qed.

Check 3021%nat.

Lemma s5_loop31 : forall enc n k qf,
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < 2 ^ 32 -> 0 <= n < 2 ^ 31 ->
  nth 2 enc 0 = 8 -> nth 3 enc 0 = 0 ->
  RI.inf_loop k (RI.inf_ctx (rt_args31 enc n)) (RI.inf_st0 (rt_args31 enc n)) = Some (RI.InfLeave qf) ->
  RI.q_ret qf = RBa.Z_STREAM_END ->
  exists wf, inf_loop ivar_ref Z_NO_FLUSH (w0c enc n) = (SLeave, wf) /\ IInv.ifin wf qf.
Proof.
  intros enc n k qf Hb Hlen Hn H2 H3 EL Hret.
  pose proof (entry_inv31 enc n Hb Hlen Hn H2 H3) as Hinv. pose proof (entry_ctx31 enc n) as Hc.
  pose proof (pinvc_w0c enc n Hb Hlen Hn) as PC.
  pose proof PC as ((HNI & HNO) & _).
  assert (HF : 0 <= inf_loop_fuel (w0c enc n)).
  { unfold inf_loop_fuel, w0c, W1M. pj. pose proof (zlength_nonneg enc). lia. }
  destruct (loop_ok k _ _ (w0c enc n) qf Hc Hinv (entry_gate31 enc n) EL Hret   (* [14] *)
              (inf_loop_fuel (w0c enc n) + Z.of_nat k) ltac:(lia))
    as (wf & Ewf & Hfin).
  exists wf. split; [|exact Hfin].
  rewrite inf_loop_n_eq.
  rewrite <- (IFuelInflT.fuel_inf_loop _ _ _ _ HNI HNO Z_NO_FLUSH (w0c enc n) (Z.of_nat k) PC ltac:(lia)).
  exact Ewf.
Qed.

Check 3022%nat.

(** The leave state's input length, from the loop's last trip (dispatch_ok). *)
Lemma s5_leave_len : forall enc n wf, Forall (fun b => 0 <= b < 256) enc -> zlength enc < 2 ^ 32 -> 0 <= n < 2 ^ 31 ->
  inf_loop ivar_ref Z_NO_FLUSH (w0c enc n) = (SLeave, wf) -> arr_len (ic_input (w_c wf)) = zlength enc.
Proof.
  intros enc n wf Hb Hlen Hn Ew.
  pose proof (pinv_w0c enc n Hb Hlen Hn) as PI. pose proof PI as ((HNI & HNO) & _).
  destruct (ZS2a.loop_answers ivar_ref Z_NO_FLUSH _ _ _ _ HNI HNO (w0c enc n) PI) as (m & ym & SN & Hall & Hend).
  destruct Hend as [(yf & Ed & El) | (rc & yf & Ed & El)]; rewrite Ew in El; [| discriminate El].
  injection El as <-.
  pose proof (Hall ym (ZTrack.StepsN_Steps _ _ _ _ _ SN)) as Pym.
  destruct (InflateInvLoop.dispatch_ok ivar_ref Z_NO_FLUSH _ _ _ _ HNI HNO ym Pym) as (_ & AP). rewrite Ed in AP.
  destruct AP as (LRf & _). unfold LRNGq in LRf. cbv zeta in LRf. destruct LRf as (_ & LI & _).
  rewrite LI. reflexivity.
Qed.

Check 3007%nat.

(* ------------------------------------------------------------------------- *)
(* B3 at zero junk                                                           *)
(* ------------------------------------------------------------------------- *)

Theorem b3_zero : forall F x s' z',
  Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 -> 0 <= zlength x < 2 ^ 31 ->
  nth 2 F 0 = 8 -> nth 3 F 0 = 0 ->
  ZRepro.zr_inf_call 0 rt_st31 rt_z31 F (zlength x) = Some (RBa.Z_STREAM_END, zlength F, s', z', x) ->
  forall (ptr : Type) (p : ptr), zdec31 [] p F x.
Proof.
  intros F x s' z' Hb HF Hx H2 H3 E ptr p a.
  destruct (rt_side31 (zlength x) F x (zlength F) s' z' Hb HF Hx H2 H3 E)
    as (qf & q' & EL & Hret & EV & Hout & Hcons).
  destruct (s5_loop31 F (zlength x) _ qf Hb HF Hx H2 H3 EL Hret) as (wf & Ewf & Hfin).
  pose proof (s5_leave_len F (zlength x) wf Hb HF Hx Ewf) as Hlenin.
  pose proof (leave_p_fin None wf qf Hfin Hret) as (A0 & C0 & O0 & R0).
  pose proof (rt_leave (RI.inf_ctx (rt_args31 F (zlength x))) wf qf Hfin Hret) as [Hob _].
  pose proof (rt_leave_br (RI.inf_ctx (rt_args31 F (zlength x))) wf qf Hfin Hret) as Hbr.
  rewrite EV in Hob, Hbr. cbn [fst] in Hob, Hbr.
  pose proof Hfin as ((_ & _ & _ & Hnx & Hhv & _ & _ & Hlen & _ & Hput & _ & Hp0 & _ & _ & Harr & _) & _).
  rewrite Hbr in Hcons.
  assert (Hnext : ir_next (w_r wf) = zlength F)
    by (unfold CH.zlen in Hcons; unfold zlength in Hcons, Hlenin |- *; lia).
  pose proof s0c_facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hchk & _).
  assert (Hok : izc_ok F (zlength x) = true).
  { unfold izc_ok. apply andb_true_intro. split; [apply andb_true_intro; split|].
    - apply Z.ltb_lt. exact HF.
    - apply Z.leb_le. lia.
    - apply Z.ltb_lt. lia. }
  unfold zi_step. rewrite Hok. cbn [negb]. cbv zeta.
  rewrite (izc_i0 ptr p F (zlength x) Hb), i0w, i0x.
  assert (Ep : inflate_p ivar_ref None s0c (mkZCall F (zlength x) z0c) Z_NO_FLUSH = inf_leave_p None Z_NO_FLUSH wf).
  { rewrite (ZS2f.inflate_p_unf ivar_ref None s0c (mkZCall F (zlength x) z0c) Z_NO_FLUSH Hchk).
    rewrite (ZS2m.cs_W1M s0c (mkZCall F (zlength x) z0c)).
    change (W1M s0c (icall_of_zcall (mkZCall F (zlength x) z0c))) with (w0c F (zlength x)). rewrite Ewf. reflexivity. }
  rewrite Ep, A0. cbv beta iota.
  revert C0 O0 R0. unfold IRealS.ifin. destruct (fst (inf_leave_p None Z_NO_FLUSH wf)) as [s1 zr]. cbn [snd].
  intros C0 O0 R0.
  exists (mkIState s1 (zr_strm zr) (ii_s (i0 [] p)) None), (imsg (zs_msg (zr_strm zr))).
  rewrite C0, Hnext, R0. f_equal. f_equal. f_equal.
  rewrite O0, Hout, Hob, (arr_rel_slice _ _ 0 (ir_put (w_r wf)) 0 (ir_put (w_r wf)) Harr) by lia.
  unfold RI.ob_slice. rewrite Hput. reflexivity.
Qed.

Check 3008%nat.
