(** * OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.GtDecPump — Q7 decode-face driver:
      [zr_decode_pump] terminates within its fuel, modulo the NAMED
      cross-call contract (q7-decode lane, zlib-rt, 2026-08-20)

    The two decode faces ([ZRepro_Decode_auto]/[_raw]) oblige
    [zr_decode wb x = Some rc] on arbitrary byte inputs.  This file
    proves the whole DRIVER side: the 137-byte chunked pump reaches an
    exit within [zr_decode_fuel x = 4*len+64] trips, given per-call
    facts stated as Section Variables (R6 option (a): each premise
    named per consumer, discharge route documented):

    - [Hreenter]/[Hshape]/[Hret] — the cross-call re-entry lap
      (an earlier development run; shapes sent consumer-first 2026-08-20, this file is
      the consuming instantiation that validates them).
    - [Hcall] — the cost/conservation sweep (this lane, GtDecCost,
      forthcoming): input-bit budget conservation (M1; fast node
      already Qed as [StepPres.if_model_pres]), the 258-bytes-per-
      budget-unit output cost (M2 — exactly the bound [ZRepro]'s fuel
      comment cites), window-sum bookkeeping (M3), signs, the [cpend]
      cap, and the carried [CostAux].  Interface v3 (2026-08-20): the
      cost quantity is [cpend] — u_length counted ONLY at the four
      match modes plus a 1-byte M_LIT flag — because raw u_length is
      input-backed at STORED/EXLEN (K would rise unbacked at their
      set-sites) and a LIT emission is length-free; and [CostAux]
      carries the selected-length-entry facts (extra <= 8 via
      2^e <= 256, length <= 258) across calls, without which LENEXT's
      gain cannot be charged at the 258 rate.  Both found by attempting
      the sweep (inhabitability-side check of the interface).
    - [Hdyn : DynTblOk] — the tree-wide residual, quantified as in
      StepReach/StepPres.

    THE POTENTIAL.  Phi := 2064*(8*|rem| + bits) + 8*pend, with
    2064 = 8*258.  Every continuing trip drops Phi by >= 32768 = 8*4096:
    - out-full trips: M2 couples wrote = 4096 against the budget delta
      at exactly the 258 rate, so the coupling cancels and the window's
      8*4096 survives — sign-agnostic in the delta, so the phantom-
      giveback case (used < 0, rem unchanged) needs no separate case;
    - starved trips (br_have' = 0): a CONTINUING starved trip has
      chunk = 137 (a partial chunk is the whole remaining input, whose
      full consumption empties rem and exits), so the budget drops
      >= 8*137 - 39 ([rc_bits39] at the NEXT entry, via [Hreenter] —
      no separate ask), and the pend rise is absolutely capped by
      pend' <= 98303.
    Fuel check: 32768*(4*len + 64) >= 2064*8*len + 32768, with margin. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import ZBitsIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Checksum.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import InflateThy.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import StepReach.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import StepPres.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Chunk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import GtInfTotal.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import DeclIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import ZRepro.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_GtDecPump () := KReplay.lz_vm "#$E7I47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf<4list00!sF,7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate6IState!t-|4Strm00C8!t+b9GtDecPump7EntryOk!vM,5Lists7ListDef6Forall!vn/!w6$5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!wM?1!s`>t!s`@2!sD=8positive!sKI3C!xyzs_bits!wqoCostAux!syn5cpend!vEG1!vEr5Chunk4zlen!xs=ge!sB<3mul!sC<6of_nat!sc=addC9!w_m!s-&3Phi!|582ex!|O:2eq!s@4!#4y+6option!~Of6ZRepro>zr_decode_pumpK!tGC1K!#7L?1C!uJ79False_ind!zhn;zlen_nonnegC4!xF&9micromega;ZifyClasses7rew_iff!sMB5mkrel!u888iff_refl!siB6mkapp2K!xH;1!sfB3inj!sI68ZifyInst7Inj_Z_Z!u@Eap!x;=!#;W$2I!sk5:ZM!sv,!|1$!wk$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!z3A!t?L5!sOK7!ueN1!w,B1!sr66VarMap1t03!sD@!wi7!sD,!w[75Tauto8GFormula08I!uiC7!sQ'0C!su;5eK!#B>?uni!t\?4kind!u~8!t|34K!t|L!su77EnvRing5PExpr!x]8!sI21!t?D3Op2!tf8!sp23!sIE!{,=!v`%1!#6|C2!t}I3!w1F3!x\<8B!sJ&!sH6!{k-CZ!sT$Checker_sou!y9?bool00K!sFA1!t@A=!t@0!sR6!|%&4f!zl5!#7%$5False!#Jj3!#82%eq_ind_r!#?I=in!uY=prod!#=/l;zr_inf_call!#BHq4Base:Z_NO_FLUSH!v+,!#I`1first!#Bl<6to_nat!#NW;4negb!vk=eqb!uOw4Z_OK!uI;5skipn!u$=and!u$>lt!sC44Znat5Nat2Z8inj_succ!sJ>9is!#@A&!t4;8min_spec!#DM8or!#6h7!#:e7!#4e>3Pol!#3x-!#Mi5!#::@!#7vF6!sJF5!#5&H!sMJ!#PO<3max!w;>ax!w;$!#Ewm=of_!|0%_max!#Fxs!}S&!s}c:GtInfTotal;zlist_byte!#Q\n>!#V/$!u#&'!~Rr9StepReach7!s+$St!#Tmy7inf_st!#Yan9next_args!x5oIi!u#%_model_total_reach!v8z<g_state_nu!#:Js!t2':g_out!t0~e9g_in!t/$!#aA{nfRes00!u7z=!xf0!yho9ExitJoin!|j~f_ctx!t,z4g_st!zW}!}|$ou!t0{5r_re!t'tZBitsIn7br_have!w@{q_br!t&z3r_q!u,}!yG~_avail_in!yG{o_p!zL|4q_ob!t&z6o_lef!u0{;!w?'out!#H&74Tru!#P':6!#P'$K!#Od@!#ET=su!vT{3q_z!t%z8ob_slice!#X'D4!#H&<eqb!#L?6!v[,7reflect!#tvo=zlen_!u7'!#=jy5InfSt!#x+{7!t,$ep!#>r{8!#FS$epK!u7~tep02!u7z9inf_leave!u8~!u8$3!#V4;3fs!#XS<3snd!urz7n_flus!#IMz8n_wfresh!}Kn?!#Pq$nil!#Pu$!|Fr!#Os+9!s+$Cor!$&Yt!t33Mode!}Wt!t3-rc_bits39!#D1}bits!#=kzh_mod!#E7z5s_hdr!$0'z!xI%K!#92~!$%~s!}u+set!w@$K!v;~0=!#@czg_zK!{Vy2BR!w;|7g_inbuf!#;4z!#P{%!#JY{6s_hold!yIz2OB!{U}g_outbuf!#:Lm:zlen_!#mI$!#F\;lt!#F\A8BoolSpec!#uV3!$2&+1!#Fwn!#eF%!u-$'K!#vQ?!$$X/3!#wEA2!#M073not!#lUE7!uXnA!#ur,!#^+%!$6zt@!$500_S".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(** The next-call record, verbatim [zr_inf_call]'s shape. *)
Definition next_args (s : IState) (z : Strm) (inb : list Z)
                     (aout flush : Z) : InfArgs :=
  {| g_st := s; g_state_null := false; g_z := z;
     g_inbuf := zlist inb; g_next_in := 0;
     g_avail_in := zlen inb; g_in_null := false;
     g_outbuf := zzero; g_next_out := 0;
     g_avail_out := aout; g_out_null := false;
     g_flush := flush; g_walloc := true;
     g_wfresh := zzero |}.

Lemma zr_inf_call_model : forall flush s z inb aout,
  zr_inf_call flush s z inb aout
  = match inflate_model (next_args s z inb aout flush) with
    | None => None
    | Some r => Some (r_ret r, zlen inb - br_have (q_br (r_q r)),
                      q_st (r_q r), q_z (r_q r),
                      ob_slice (q_ob (r_q r)) 0 (o_put (q_ob (r_q r))))
    end.
Proof. reflexivity. Qed.

(** A carried (state, strm) pair is re-enterable at any in-cap fresh
    buffers. *)
Definition EntryOk (s : IState) (z : Strm) : Prop :=
  forall inb aout flush,
    (forall j, 0 <= zlist inb j < 256) ->
    (* 4294967285 = 2^32 - 11: rc_inbud has zero headroom at the u32
       ceiling and a re-entry carries up to 39 bits (rc_bits39), so the
       fresh-input cap gives back 5 bytes (an earlier development run catch, q7 ACK). *)
    0 <= zlen inb <= 4294967285 ->
    0 <= aout <= 4294967295 ->
    ReachSt (inf_st0 (next_args s z inb aout flush)).

(** Counted pending output: [u_length] is bits-backed output-in-flight
    ONLY at the four match modes (at STORED/EXLEN it is input-backed and
    charged at COPY/EXTRA consumption time); a decoded-but-unwritten
    literal ([M_LIT]) is one byte.  This is the quantity the 258-rate
    cost law conserves. *)
Definition cpend (s : IState) : Z :=
  match h_mode (s_hdr s) with
  | M_LENEXT | M_DIST | M_DISTEXT | M_MATCH => u_length (s_cur s)
  | M_LIT => 1
  | _ => 0
  end.

(** The sweep's own carried invariant (cross-call honest, like
    [rm_lens7]): the selected length entry's [lc_len_ok] content,
    surviving as state facts once the entry itself is gone.  Establishes
    at LEN's decode (relativised [lcode_len_bounded]); every other arm
    preserves it; vacuous at M_HEAD inits. *)
Definition CostAux (s : IState) : Prop :=
  (h_mode (s_hdr s) = M_LENEXT ->
     0 <= u_extra (s_cur s)
     /\ u_length (s_cur s) + Z.shiftl 1 (u_extra (s_cur s)) - 1 <= 258)
  /\ (h_mode (s_hdr s) = M_DIST \/ h_mode (s_hdr s) = M_DISTEXT
      \/ h_mode (s_hdr s) = M_MATCH ->
     u_length (s_cur s) <= 258).

(* ==========================================================================
   List/slice helpers (driver arithmetic).
   ========================================================================== *)

Lemma zlen_nonneg : forall l : list Z, 0 <= zlen l.
Proof. intros l. unfold zlen. lia. Qed.

Lemma zlen_firstn : forall n (l : list Z),
  zlen (firstn n l) = Z.min (Z.of_nat n) (zlen l).
Proof. intros n l. unfold zlen. rewrite length_firstn. lia. Qed.

Lemma zlen_skipn : forall n (l : list Z),
  zlen (skipn n l) = zlen l - Z.min (Z.of_nat n) (zlen l).
Proof. intros n l. unfold zlen. rewrite length_skipn. lia. Qed.

Lemma Forall_firstn' : forall (P : Z -> Prop) n (l : list Z),
  Forall P l -> Forall P (firstn n l).
Proof.
  intros P n. induction n as [|n IH]; intros l H; [constructor|].
  destruct l as [|a l]; cbn [firstn]; [constructor|].
  inversion H; subst. constructor; [assumption | apply IH; assumption].
Qed.

Lemma Forall_skipn' : forall (P : Z -> Prop) n (l : list Z),
  Forall P l -> Forall P (skipn n l).
Proof.
  intros P n. induction n as [|n IH]; intros l H; [exact H|].
  destruct l as [|a l]; cbn [skipn]; [constructor|].
  inversion H; subst. apply IH; assumption.
Qed.

Lemma zlen_ob_slice : forall o n, 0 <= n -> zlen (ob_slice o 0 n) = n.
Proof.
  intros o n Hn. unfold ob_slice, zlen.
  rewrite length_map, length_seq. lia.
Qed.

Lemma of_to_nat_max : forall x, Z.of_nat (Z.to_nat x) = Z.max 0 x.
Proof.
  intros x. destruct x as [|p|p]; [reflexivity| |cbn; lia].
  cbn [Z.to_nat]. rewrite positive_nat_Z. lia.
Qed.

Lemma zlist_nil_bytes : forall j, 0 <= zlist [] j < 256.
Proof. intros j. unfold zlist. destruct (Z.to_nat j); cbn; lia. Qed.

(* ==========================================================================
   The driver, Section-quantified over the named contract.
   ========================================================================== *)

Section DecPump.

Variable Hdyn : DynTblOk.

(** ASK 1 (an earlier development run): re-entry — G1 leave invariant + G2 writeback/uw
    transfer + G3 establishment, composed. *)
Variable Hreenter : forall c q0 q1,
    ReachSt q0 -> inf_step c q0 = InfLeave q1 ->
    (* the leaving call's ctx feeds [uw]'s alloc path: a fresh window's
       bytes become [rc_win] at the next entry (an earlier development run catch #7);
       every pump ctx is next_args-built, so n_wfresh = zzero. *)
    (forall j, 0 <= n_wfresh c j < 256) ->
    EntryOk (q_st (fst (inf_leave c q1))) (q_z (fst (inf_leave c q1))).

(** ASK 2 (an earlier development run): a Z_OK leave at Z_NO_FLUSH is input-starved or
    output-full; the leave's input count is nonnegative. *)
Variable Hshape : forall c q0 q1,
    ReachSt q0 -> inf_step c q0 = InfLeave q1 ->
    0 <= br_have (q_br (fst (inf_leave c q1)))
    /\ (n_flush c = Z_NO_FLUSH -> snd (inf_leave c q1) = Z_OK ->
        br_have (q_br (fst (inf_leave c q1))) = 0
        \/ o_left (q_ob (fst (inf_leave c q1))) = 0).

(** ASK 3 (an earlier development run): the direct-return arms never answer Z_OK. *)
Variable Hret : forall c q0 q1 rr,
    ReachSt q0 -> inf_step c q0 = InfRet q1 rr -> rr <> Z_OK.

(** This lane's sweep (GtDecCost): per-call conservation + cost at a
    reachable entry.  M1's fast node: [StepPres.if_model_pres]. *)
Variable Hcall : forall a,
    ReachSt (inf_st0 a) ->
    CostAux (g_st a) ->
    g_state_null a = false -> g_out_null a = false -> g_in_null a = false ->
    g_next_out a = 0 ->
    match inflate_model a with
    | None => True
    | Some r =>
        r_ret r = Z_OK ->
        8 * br_have (q_br (r_q r)) + s_bits (q_st (r_q r))
          <= 8 * g_avail_in a + s_bits (g_st a)
        /\ o_put (q_ob (r_q r)) + cpend (q_st (r_q r))
             + 258 * (8 * br_have (q_br (r_q r)) + s_bits (q_st (r_q r)))
           <= cpend (g_st a)
             + 258 * (8 * g_avail_in a + s_bits (g_st a))
        /\ 0 <= o_put (q_ob (r_q r))
        /\ o_put (q_ob (r_q r)) + o_left (q_ob (r_q r)) = g_avail_out a
        /\ 0 <= br_have (q_br (r_q r))
        /\ 0 <= s_bits (q_st (r_q r))
        /\ 0 <= cpend (q_st (r_q r))
        /\ cpend (q_st (r_q r)) <= 258
        /\ CostAux (q_st (r_q r))
    end.

Definition Phi (inp : list Z) (s : IState) : Z :=
  2064 * (8 * zlen inp + s_bits s) + 8 * cpend s.

(** One-step unfolding of the pump (fixpoint-on-S, reflexivity-safe). *)
Lemma zr_decode_pump_S :
  forall k s z inp,
    zr_decode_pump (S k) s z inp
    = let chunk := Z.min (zlen inp) 137 in
      match zr_inf_call Z_NO_FLUSH s z (firstn (Z.to_nat chunk) inp) 4096 with
      | None => None
      | Some (ret, used, s', z', out) =>
          if negb (Z.eqb ret Z_OK) then Some ret
          else
            let rem := skipn (Z.to_nat used) inp in
            if (Z.eqb (zlen rem) 0) && (Z.ltb (zlen out) 4096)
            then Some ret
            else zr_decode_pump k s' z' rem
      end.
Proof. reflexivity. Qed.

(** The pump answers within its fuel. *)
Lemma pump_total :
  forall f inp s z,
    EntryOk s z ->
    Forall (fun b => 0 <= b < 256) inp ->
    0 <= s_bits s ->
    CostAux s ->
    0 <= cpend s ->
    cpend s <= 258 ->
    zlen inp <= 67108864 ->
    32768 * Z.of_nat f >= Phi inp s + 32768 ->
    exists rc, zr_decode_pump f s z inp = Some rc.
Proof.
  ltac2:(KReplay.run1z (kr_t_GtDecPump ()) [] "#-bcp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000OQ!s-$10S11g001PS12O!s0$nS13g003NS14g004lS15f1f0O2S16g006?Q12Q12g006`S17g007;S18g007WS19!sP%:g0085S1;f0g008QS1<g008oS1=Q!s%7g009TS1>O1O1S1?O1S1@O1!s4%A!s,%BO1S1CO2O2i201bpB0120S1Df3O3S1EQ18Q19g00:9S1Ff3O1O2S1Gg00;WS1Hf4O1!sI+<jS1If5!sI%J!s=$If6O1Q1<!tZ%>;S1KQ!tH'LO1S1MO2S1NQ!u_$>`S1Of8!sW'!s%XB!uU%O1S1P!s/'Q!s:'!s$3S1RO2S1Sg00@:S1Tg00@VS1U!tN$QO1S1Vg00A3S1Wf:O1O2g00ASS1Xg00B0S1Yf9f8O2Q1VO2S1Z!sF$CGS1[!x:+CaS1\g00D;S1]Q!x{&D]S1^f<f:f9f;O4g00F4S1_Q12!xT%`O3i212rc!wS$1O2pB1000!s+Mi221zpB1122i231s!s1$3i243inp!s3$4S1ai251f!t1$5Q11!tk$Q13Q14Q16Q1EQ1GQ!xO'JQ1NQ1SQ1TQ1UQ1VQ1Wg00FVS1b!x\%cQ!uu&G5S1dQ!ux'Q1\Q!un&Q1^Q1b!uj'Q1`O3!uU'g00GTS1ef:!yc'Q1O!w7%S1fg00HkS1g!tK$cQ1X!s%$U!y:1L!x?'hO1S1i!sI-@O1S1jQ1Of;O1O2Q1F!t$%O2!sH$jQ1I!s7,!x6$kO2!u_-9O2S1lQ1kO2S1mg00IRS1n!uU'T!w{$i261x!uD$6!s9%!xk%J7Q1T!~C%O1i271y!sJ$7!sP%S1o!uF$!t5%2f0!sg'9O1S1p!v5$JUS1q!t:'!s%/U!sX0!s19U!tW+K;S1r!s1&!s<,L8Q1U!tm&4O2i281m!sb$8i291n!s1$9S1s!tn$VQ!sh$!vA&tQ1WQ1bO1Q1pg00L\S1uQ10!to-W!s%$!tg90!sr'Wf0O!{E$!v-%vQ1b!xk$!sD%9O2O<OBQ1k!s%$!s;%kO2O<f1O4Q1mp-!t@,g00MAS1wg00MaS1xg00NMS1yg00O9S1z!sI%ObS1{!s1%PKS1|Q!s%&b!yS%}O1S1~O2S20Q!sY'PjS21!s1%QSS2!t=%!z9/h!z9&2!#5r$24Q!t1$Q1}O2S25O3!sq%Q!sl$Q!sg&jO2S26!sP'!tP&2S27O3!sO1iO2S28!sO'bO2S29O3!s$%g00R<S2:!yA$RhS2;Q1xO1O3!~,$xO1g00SHS2<!u5%SfS2=Q12f2O2S2>f1Q!s5%3O2S2?O4S2@g00TDS2A!#4X&TbS2Bg00UFS2C!s;'V1S2Dg00VPS2EQ2Eg00W0S2Fg00WPS2GQ!sQ&Q2DQ!sG$Q!sB$X4S2H!tX%X_S2I!s1%YBS2JQ!yo'2KQ!s4&9O2S2L!uZ$YeS2Mg00ZLS2N!v9$!s+%I!s+$J!vE,O!s@7!w0$Pg00ZoS2Q!s9$KQ1>!w5%RO3Q!s;&>O2S2SO3O3!sf'P!sA'=!sV+TO3S2UO3Q2KO3O4g00[RS2VO7g00\2S2WQ2EO1Q2B!uz7Q!v99Q!v4$Q2Lg00\TS2XQ2RO4Q2VO7Q!swaQ2XQ2T!srnS!sr&S2Y!su'g00];S2Z!sc7f5O6S2[O8!s$%g00]_!sN,FO2S2\g00^Af0f2Q1rg00_3S2]g00_SS2^O2Q1\Q!s6$`3f0f2O2Q2^O3dg00`_!y=%f1O3O4S2_i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__x!#48$>i2?4__x!#:>$?i2@4__p!sP%@!#3z-Q1TQ1l!#:0,!#9n'jf2O2f0!#9\+f!yU$`!#9Z%O2!#;,$!}1%aQ!s%$f7!#=k=12=!s+$>!s+$?!s+$@f0g00a>S2bQ1Of=O1Q1If<O1Q1Ff<O1f1f2f6f8O8i2A7__arith!ut$Ai2B6Hfuel0!s6$Bi2C1H!s1$CO2i2D5!sC$!uh$Di2E4Hcap!s4$Ei2F8Hpend!s8'Fi2G6!s8$!#8-$Gi2H4Hau!#;V$Hi2I5Hbits!s5$Ii2J6Hbyte!s6%Ji2K2HE!s2$K!s+$!wI%!wA%4Q10Q1a!#@'UQ1|f;O1!#>/$!#@#$a[S2cQ!#Bc+b9S2d!#?N%Q1<!~t$!#7w$KQ!#GK&!#7~$eO2S2f!x^$]g00bVS2gQ!s%+!xx$O2S2hQ1!x=$iQ14O2S2j!u-'O2S2k!tH-c6S2lg00dJS2mf:f9g00eiS2n!#5h$fHS2of0O1f;O3!th$PO1S2pO5!t@$!s}+!sx'f0!s>$i!v:$!s9&1!s9$h!vP$!s9/!zu&!s9,]!tf-fhS2qg00gFS2rf1g00gcS2sO2O1S2tQ!#Ew$!uD$ug00i<S2v!~z$!t{%D!#9m%!~:$!s}/iZS2wQ2rQ1Of0O1Q19!wV$j8S2xQ1Of7O1Q2pO2S2yO2S2z!t7&!vr${Q1^fGf3f5f0O4n010!s#$20000i2L3rem!zt$L!sA01i2M2p2i2N3reti2O4usedn200112M00012112N12Oi2P2p1i2Q2s'!sF&P!sF'M12Qi2R2p0i2S2z!sF'R!sF'P12Si2T1pi2U3out!sF&T!sF'R12UQ2W!u}$n10112600021!sJ%i2V5chunk!u6$V!#GL+!#G`4f1!#GT/i2W1o!s3$WQ!zU&r!wN$d!#Fc%Q!zp%|!#6=$12f0Q2|O3Q!yw$Q2of1O1f<!wu-1e!#3C$!#HH&=!|F%!s|->!s|+}!s|+3Q2}O3S2~eQ2~Q!#Hn%!}6-!#OL$30O2S31Q1XQ1Yf?f>!#H5&32!#H5/XQ1WfA!}A&>!#H^%32O2S33Q!#H>2!ut$!#H9$oQ31!#Gj52Q1Xf0!ss,!s>%S34!t5&O1S35O1S36O2Q!#H1_!#GE'tQ30Q36Q!#G0Nv!vG&Q35!s^'!sa+|!sa&34g00jUS37fA!vC+!#Gf&A!vH$<O<OBQ32Q3!w}'32O2O<f5O4Q33g00k9S38fB!xT,WfBO!#N9$k^S3!xe$A!xS&g00l@S3:Q17Q1;!s@/!xh%!y&&!s;'S3!sJ'O3O2!s[$8Q2e!s:'!s['3;Q2eO3!xF$!sg%B!sg+<Q12!#<G0wQ1xQ1y!#HT'lZS3=!s1%mCS3>!s1&dS3?!#B{&3@Q20O3S3A!#H?%!sW$Q3@Q25O3S3BQ!#G`$Q2:O2S3C!t32Q!#Ij&Q25!sP&S3D!sS&E!sS3!#I/+~O1S3FO2S3GQ3D!t,+H!sX3!te,B!t6'7!t6$S3IO3S3J!sa&Q!#I<'!s$%!#IB&Q2<!s[$!s+%>f3g00nBS3K!#9Z$4f!sH+?f3Q!s=+O4Q!#IE%!#D#9g00n`S3L!sB:oDS3M!#D_U!#G`$?O2S3Ng00ohS3O!#Ha%!xb%P!#En'!snFK!#HS'1S3QO2S3Rg010OS3SQ3N!#El&3TO7Q!t|;[!t7A3RQ3SQ!td+S3UO7!#G[bS!sy$!#IC&S3V!#HRe!ud+!sr+!ug;Y!tlD2X!ug/WO7S3X!#Hy$Q2\Q2_!#Gq$!#Ge$!#G\$pB012=!s+$>!s+$?!s+$!#G<0!#3@&f!#3;-f2f1O3S3YO2Q17f3!s<'!~s,!s7%1f!}/$ZQ2aQ17!s+$8f3!so$!#^F9!#GA9!#44+DO1O2f1!s1&f9f2f5f6O7!#G1&X2z1!s2$Xi2Y2H!s2%Yi2Z4cstr!s4$Z!#GM&[9heq_!#=O+[!#G[$!#5L%19f!#IR$!uN%2O2Q2cQ!#60%WQ2of3!{%%[!#<C%O!#>%'2f0f4!#={%!s\&g0116S3\!#JG%!sP+Q2df0Q1Of?!uO$!s\,1ef>!#=^->!#=^3?O!#6q&]!w8+4Q3]O3S3^eS3_Q3^!#=a5B!u+%`O2S3a!#=a%@f?!#=a'b!#=a4B!#=a2bO2S3c!#=aAa!#=a4!#=I$!tP&dO1S3e!#=In`Q3e!#=ITBO1Q3d!#=I=Q37fB!u~+!#=D&B!#=D-bQ3b!#=D&bO2O<f6O4S3fQ3cQ38fC!#=B-C!#;$$gg011SS3hQ19f7O!|y,!s6'!#<Y%\!s6&S3if7!#=++f7!#YN$3j!sO'iQ19!}5&!s[%8!y~%39!yx%!|I$!~/,!s:-!zH1!s:$S3kf0!#>B,!|~&0!tf,k!sR'!#>E&!}L%E!{o'!#?n$F!zc&!uT-!s;-!#?i-!s;'S3l!s5&!#?i3F!#?i-l!#?i2G!s|+2p-0!#?i0!s%%!#>5:!s%$3FO1S3mO1S3nO1S3oO2S3p!sR03mO2S3qQ25!#?b,r!s~&!s/+!t/23nO2S3s!#>o&q!#?%+3I!#@#$t!#>l&!so&!#?U&!#@8'!#@n4!#AE'3sO3S3u!#A,+!#A_+7O3S3v!tx+!si4!s['3G!#Ab+!s8&v!#@[%wO3S3x!siFq!tO,!#AO'!tJ%!vH-y!uE'y!uN3!u`,!#BI,3t!tC9s!uz4GO3S3z!vn&!ucD3w!sM,!#B~1!s$;!#C>7!#Bu%f2!#eQ%4O2S3{!#CC-!s+%!sC$5O2S3|!#CS-f5!#C_MQ!#CZ8!#>n;!#`Q87O6!#C$G=!#e,'1S3}O2S3~!#A4/!#Bx=!#Bu?PQ2X!sl,!sSB~!#CJ040!#CJF!vER!#F+H?O1S41O2S42Q3O!u7K!#D`$42!vRbRQ2X!sl,Q3V!u}v!yD98!yDC42Q3S!#hc+!uXZ2TQ2XQ2L!vsH!tA&!sS'!#IMdT!y|$~!#HV2!xHF!un,8!#H6Ri2\4__x4!s4$\i2]4__x5!s4$]!#HR$i2^4__p!#X9$^!#:m83:Q17f5!#Z`&f2!#;v/f!#HU+3Q2eO3S4!#>Z%!#>?&5!#E_$!#Hx%5!#?A,3f5O2Q3Z!sV,f8!sO&6f3!sO/Q19!sj+6Q19O3S44!#Ix,4f6O!#J=&4f5O3S45!#j8Q\!s+$]!#J%$!s+$^f0!#A]%>O2!#?9%IO!#>;$f5!#?m$IO1f>f3f!tQ$f9O;!#J?&_2z3!s2$_i2`2H!s2%`i2a2z2!s2$ai2b2H!s2%b!#Ji$!#Jc$!#J[-!#JN/3[g0125S46f3O1O6Q1O!#`-+3O1f>O3O1g013N!s8,2O6!#@X%1Of1O!#MA$47eQ47f<f2Q2pQ2mg014ef2g016=Q1DQ2of4O1f?f;O4!#KV&f4!sk$7Q1:Q18!#^f%K!#7k&!s+%!s%q!#8g$48O1!s$SS49!s3/:!#On$0122Q!#Ku$!#GX/3g!#Ds%!#\K'4;!#Dv/!s>'!#DA&<!s;&!#Dg3B!#Dg-<!#Dg'S4<!#Dj%C!t0+=!|l&!#>X%!#>8+=Q!#jP%4>!#=CCX!#U#h!#YY$4:O2S4?!#5I+!#3pA!x}2!#Qr%!#R3'!v$$8f1Q!wE'!}2,f0f:f7O!{b%A!{bAQ1Of2O1f0O6!x&:4;Q4<Q!vo%!vl3!#A0%!vg+!#9/WL!vB,2pO2S4@!#9:H@!s^,!|:&!s%'!z]1AO!#=S,!w9:!vv+!tQ$!z0$pQ!s`$2f!#w6$AS4B!viAO6g017WS4Cg0198S4Dg01:WS4Ef>f=!~j'O5O1O1g01;lp,4HdynQ4Ef?f>f3!sG'S4FQ1rQ2]g01=RS4GQ4!#MI%!s;&?6S4H!s;3@XS4I!s;&!x=$1[g01B9S4JQ4J!uW$\Q1]Q4J!tM$CYS4KQ4Ef@f?f4!tI,LO1Q1_Q4Jf0O2S4MO3g01E>S4Ng01FTS4OQ4L!#PQ$O2i2c1r!zm$cO2Q1[Q!t:6Q!t5%Af@f5!t5,PO1Q4MO3Q4NQ4OQ4P!sy'!st%!$9d8]Q!#w[+Q2lQ2mfBfAf6Q!#w0~!t;%tQ2u!s70!#v=%Q!#vo/LO3S4Q!#vO%Q!#vJ$6O!#vJ%4RO2Q2uQ1^fNf2f4Q4Q!#v>2!#v10!#ut6!#uh6!#u\6!#uPP!#t{/f0!x2;CfBf7!x2,S!x22S!x2'!sc8DfCf8!sc,T!y~+1O2!sj,TO1!#51$!xnJFfEf:!xn~!xnQPO3S4U!xn'!x_-R!x_%U!x_~!x_`!wt4!vv'!#4`%!wq&3!wq/EfGfFf;!sK,f4O2fCQ1Hg01H3S4VQ4EfHfGf<!#5Q-p,5HcallQ4EfIfHf=!y&,Wf:f0!#5#$Q4GQ4W!#57+Q4H!s62I!s6-12g01IOS4X!s;&O7!uF%p-0!uG$WO1!#>v$g01K1S4Yf0O1Q2sO3S4Z!#8K&!$2F%g01LNS4[g01MmS4\g01OIS4]f!#9H'^O2Q1Fg01PdS4_Q!sA'S4`O1S4aO2S4b!su/R@S4cQ4EfKfJf?!uf,d!u6%FQ4VQ4dO1S4eO1O2S4f!#>$+XQ1Xg01SbS4gg01U?S4h!t@-iO1S4jQ1IQ!tK%kO!#eJ$MQ4b!#AR$!$4{$IQ4eO1!sA'f!sA%m!#?7,Q4jO2S4n!}r'2Q1XQ4jg01V[S4oQ4i!ti%pg01X9S4q!u$&rO3!sj-^!sx0a!s40k!s4+4kQ1MO2Q1H!u+$O2!s$%S4s!s1'!#@]$g01Y\S4t!z~2c!s@$Z8S4u!zt2JfIf>!zt/!sD&!xz'f0Q!x]+!wi-Q!wd%MfLfA!wd,v!wd/vO1S4w!uy%x!u?,!v{+w!v{,x!u9%Q17Q!vm/4pQ4q!so$O3Q!u`3Q!u[7!}V$Wf0!}3&7O2f3!#K5'4Y!$0t$s!wF,!uD+[Q4\Q4]f!#IQ%S4y!u?&_!s<+S4zO1S4{O2S4|Q!z/3Q4gQ!y}%!sS&}O1S4~!u`$zO1S50!y},|!uc$!yb2~O2!y_1~Q4oQ4}!vq$!yJ2y!s`0{!s4/!t6%!s4$50!yJ,z!yJ,!ve3u!t?$!#pd$!#94%!vJ$9!vJC:!vJ&51!vJ/!s<$S52O1S53O2S54Q1XQ2`Q1FfM!x|$55!vY;!sb&6O1S57Q1IQ!sm%8!vY+5!#Si%XQ1IfM!yW+55!yW,!u}&7!vm257Q4oQ56!vm$2p!vm/!u6%!s4+3!s408!vm,8!vm+52!vm;!#O:$f0fAf=!z7/8!vkC!#HN%S59!vk/!s<$S5:O1S5;O2S5<!sa+fBO2S5=Q1FfL!vu%>!vu;!sl&?O1S5@!vu$!sw$A!vu,<!vu-L!vu,>!vu4@!vu3@!vu$?!vu79!s`0;!s40A!vu,A!vu,:!zd<!$@C$2kO1S5B!#4K$Q5B!#4r%LfKf@!#4r+S5CQ1_Q2kg01ZTS5D!#@s-5D!#@i%5D!#@_%5D!#@U%!#;%$g01[4S5EQ!$2;%!wh+0!wh'FO2O4!wg&!s;$S5GO4g01[QS5H!s<-I!s<$\lS5J!wP&!s?&K!}n$gQ5KO1O3S5L!#W{$W!uW&M!#5/4Q5B!#CgD!#C,%!#CX~!#CXEXO3S5N!#CX5Zf2f4Q5N!#CX~!#CX4S5O!#C[I!#93$!z%&!#;K$_Q4Jf!{-$!s8'!#H3C!zZ'f!se$2kQ!z>RQ!z9%CO1Q!z$&5GO4Q5IO4Q!y?&!y79!u]R59Q12Q53!tK$I!{5&!$JL$1!t\$!#3D&<!s:-o!s:&=!s:,!t}%E!#FJ$!ss$r!s=,FO1f5O2S5PO!#dG&0Q5PO3S5QeQ5Q!sS&!s~+@!|-%RO1S5S!sY+2Q5SO3S5TeQ5T!sY'!tm'A!}M'U!sV+4Q5UO3S5VeQ5!$`@'!uY'!$j9%S5W!sV+6Q5WO3S5XeQ5X!sV'!#7%&C!sV'Y!sV+8Q5YO3S5ZeQ5Z!t^'!#3,&D!sV'[!sV+:Q5[O3S5\eQ5\!$-H/YO!#_d%5!$-H+NQ5]O3S5^eQ5!$-E6\!t,%_O2S5`Q1XQ1YfZf!tl$VO2S5aO!$-E3\O!$-E05aO2S5b!$-E@5`!sj'!$-E2!tP&cO1S5dO!$-El5_Q5d!$-ET\O1Q5c!$-EA\!u~+!$-E&\O!$-E+5aQ5a!zx'aO2O<fPO4Q5bQ38f]O!$-B,]O1O!$'i&\O!$'i5!s;+!#;j$!xV%!s;'S5e!s5&!#f$3!t]$!s[&5e!$'i2]!s|+!s%/!#~o'w!#}k1!#f;+@!#f1B!#rOFR!#s+Ng01^LS5f!sf&2TO3S5gQ3SQ!s:&R!s:$!#sJ'!#sDL!up-!#3Q$f2!#pr&Q5Ef1f!{B$Ef3f2O2O3!#pk:f0fTfAQ1OfRO1fPO4!#c4$!#c1@i2d9heq_have'!s9$di2e!s9$bits!s9%ei2f!s9$pend!s9%fi2g!s9$oput!s9%gi2h:!s9$lef!s:&hi2i8heq_used!s8$i!#6-+EfHf5O2O3S5heQ5hQ5JQ5R!$;W$!$Qv'g01^oS5iQ4Y!$K[$sO2g01_QS5j!#E^+!s@&3Q2r!sO/O2!s7&B!s7&Q2]Q!s^/C!s^'!#;G6!#>Q-qf2!#<#$!s^%F!#Eq$k!#>u@7O1fZO3S5lO!#a?/5O!#a?$O2Q5kQ1^f\!#7;%F!#40$mQ!#BN$!s5$Q5l!#?@2S5n!#?C0!#Zc01!uV,D!uV&S5of<!$Z?$!#Hw/f;O2f:O2S5p!s:,NO2Q1FfX!uZ%qO!#HM/f8!#>w$!#Gp$p!#H/,XO!#H/'q!#H/1f!#K5&!#H-%f8f7!#H#2f;O2S5r!s6,!te$s!s6,9O2S5t!s6%f9!#Oj+!vX$E!#:=$!#H52!ue3<O2!t6%u!s:,O!ue%Y!ue%v!ue2!tV$!uN'u!ue-Y!ue,v!t;,!to&!u^'!up%!u^1<O2S5w!sS$!ud$!uZ'f:!#JP+m!uA3!z_D!z;49O1f\O3S5x!z;+yO2!{%,H!#7?$^f^!va&H!z+%H!s2-x!z83!#ad3!vz->O2S5yf=!v@&!s:$Q!vz%[!#=7%!vw/<!sP%!v`$!sV+?O2f!#N\'!w,$\!w,+!sK+R!s{%\!vB,!ve$w!w@0<f;!w@4?O2S5z!s6,!u$${!s6,=O2S5|!wT&=!yx2I!yx7!uH0=!$$M$!t{1@O2S5}f?!uK0]!uK5S!uK%]!uK2|!uK0=f<!uK4!t/$~!sS$!uQ$!uG'f>!u7$S60!u:,J!u:5!yoU=O1f`O3S61!#5+0;!#5++!y{+L!y{'b!tP&L!y{-!s2%61!y{JXf?f@!w#/5=fA!vu0_!vu5U!vu%_!vu2~!vu0!$L\$!vu1CO2S6!#4p,BO2S6!sF-AO2S64!w1&A!yB2M!w-77Q!sV&!tE'A!uE$!tE1D!sP&!s+%!s?&fB!t-2N!t-3!x4UAO1fdO3S65!x41?!x46P!x4'f!tN&P!x4-!s2%65!x4C6!#8P0DfC!us4GO2S66!s6,FO2S67!s6,EO2S68!v2&E!v22Q!v25!t=-E!vx$!t=1H!w2&!t@$!t6'fF!s~2R!s~1!w0UEO1fhO3S69!w01C!w06T!w0'j!tL&T!w0-!s2%69!|>D!uk'GfF!uk4KO2S6:!s6,JO2S6;!s6,I!vW&8fI!v#2U!v#3!sY'L!vf&!s|$!sr'fJ!se2V!se/!vdUIO1flO3S6<!vd1G!vd6X!vd'n!tJ&X!vd-!s2%6<!#3|F9fNO2S6=!uO$=!uh,M!vC+M!u\2Y!u\1!sW'O!vA&!sj&fN!s]2Z!s],!v9UMO1fpO3S6>!v91K!v96!#NM%^fr!tH&\!v9-!s2%6>!v9IQO2S6?!uM$?!uM&Q!uM2]!uM/!v&'R!v[+R!sU2^!sU'!uzUQO1ftO3S6@!uz1O!uz6`!uz'v!tF&`!uz-!s2%6@!uzIT!uB+U!uB2a!uB,!sF$V!sF2b!sF%!u`UUO1fxO3S6A!u`1S!u`6!#yM%^fz!tD&d!u`-!s2%6A!u`EfX!u32e!u3%g01`4!#]F%fO1O1fYfE!#Qq'1O!tz$YO3S6BeQ6BQ3:!$3Q$aMS6CQ6CQ1[Q!s/&7Q4Cf1!#Kf%\g01blS6Dg01dMS6E!$#L%|f{fp!#j/,6Ff1O2g01emS6Gf0!#Uy$\Q2g!sz$2O2S6Hg01gNS6IQ6Ff0O2Q5D!sC%Q4]fiO1Q4YfiO1O4!#W>$i2j2q!%2+$jO2i2k2q!#Z4$k!zT%!t}/0O1Q1\Q6DQ!tp+{fzfo!$%>,0!tm$hoS6JQ4]fh!t>%h!{y$3!#c:%k!{VWZO1f}O3S6K!xt1X!xt6i!xt&p+01@!x0&i!xw-!s2%6K!xwAb!uu-!w}:!v%0}f|fq!ws/Lf1O2Q!wn/6HQ6IQ6L!w^4j!vF%j!w^,!wX'!wR6!t[G~f}fr!t[/M!t[;M!t[4k!t[%k!t[;!x'U\O1!wR$O3S6N!x-1Z!x-6k!x--B!x-&k!x--!s2%6N!x-@S6Of0!vNKp+01A!tq$ft!vT/Pf!sp$Q!vW7P!vW4m!vW%m!vW5!tS32!tS;B!tX$fu!tS/Rf2!x%9R!tP4n!tP%n!tP3!wyU`!wy%DO3S6S!wy1^!wy6o!wy-!#k8&o!wy-!s2%6S!wyBT!wy&!vC$4!vC;Dp+01Cfw!vC/Uf4O2S6V!vF7U!vF4p!vF%p!vF,!tB&5!tB;!tG%fx!tB/Wf5!w_%1!t?2W!|{$!t?/q!t?%q!t?'!wWUd!wW%HO3S6X!wW1b!wW6s!wW-J!wW&s!wW-!s2%6X!#;SB4Cf7!v2;Hp+01Gf{!v2/Yf8!v2%4!v22Yf4!v22t!v2%t!v2,!t37I!t8$f|!t3/Zf9!t3%5!t32Z!wX$!t3/u!t3%u!t3%!w=Uh!w=%LO3S6[!w=1f!w=6w!w=-N!w=&w!w=-!s2%6[!#LAE!u~2K!x8$f~!#<[,;!u{%7!u{1!sX+L!s]+!$&3,!we$!v?/x!v?%x!v?&2cQ6H!sG0y!sG%yO1O4Q6H!vX$3Q4_g01jPS6\!sP%f0O3S6]O1!uk&zO!{{$!uI$!#x:$3!s@&yO1O1S6^O2!t|0M!u%+A!t|-9O2S6_!$NS$!tF&Q!tA'Q6_O3O1Q6^!u-8z!u-%z!u-/4Q5HQ!tt$!wU%{!tt44!s@&!u6$S6`!tt2N!ty+B!tt-:O2S6af1!tt&!t4%!tt+a!tt%`!tt8{!tt%{!tt/!#y|&6]O1O1fr!to02fq!tb2O!tg+C!y31S6bf!$_L+!sz&!te+bO3!t,$q!tf8|!tf%|!tf2oQ4h!tf'o!tf2n!tf2P!tk+D!tf-<O2S6c!$<}-!sz%!tf+c!tf&n!tf8}!tf%}!tf0g01jmS6d!zI,Q4Yf~!xI22!s_'!tu1Q!tz+E!tu-=O2S6ef4!tu+!t+'Q6e!t,%}!t,$,6Hshape!sv,R!s{+F!#4b-ffBf>f:f6O5Q!#P%&!wZ4IQ6ff>O2!uy%O2!uU+kJS6gQ6fO1Q2m!#K8'!tb,!uF-S!tS+G!tN/hf?O2S6iO3!#r_$3:!y-:!sq-T!sv+H!v9-@O2S6jO3S6!#Bg$19!t_+!x:&!s>,O!%4T/O2!uq=i!uj1Q6gQ6h!ue;j!u<OU!uA+I!u<-AO2O3S6l!~F%m!u<6l!u<:!#9;Tr!#9;$VO3S6n!#9;0p!#9;4p+01B!#9>,X!#67$!s='!#4j%!s5,6n!#TjGQ6m!v{/!v=+V!vB+J!v=,!y~FW!sc+K!y~/o!#gp$p!whOX!sv+L!sq/qfDO2S6rO3S6s!z%:!s>$S6t!wn7!$FQ$!tF3p!z#%!x-'!z$%q!ug&S6u!uj?Y!t|+M!tw/v!#f$$wO3S6x!#yv$6y!up+f2!tk$S6z!u11!v$7Z!t4+N!t//{!#gA$|!u1'!ub4!x[$2f0fyf7!#4a+gQ6o!x8;r!wg3f{!v}6!tr+w!tI<!w,&6t!vp1v!vp+}!tJ4|!tJ4}!vA&~Q6z!uP:v!uP$6uQ!vy/|!u&-fx!tl&S70!to7x!to1{O1S7!v;/f1!tc2~!t'/z!w<>!}k&FO1!tr%!uh'!s=%GO!t#,6~!su&y!su6f!%ri&71O!#=}$70p,8Hreenter!y<,[!yA+O!y<-72fKfGfCf!$0/$!$<m+p+01PO1f~O2S7!${9+yQ73O3S74eQ74!$<p1p+01!#v;%S75!sY+{Q75O3S76eQ76!$<p1p+01K!sY'!%<m'f}Q77O3S78eQ78!$<s1!~P$!sW%9O1S7:!s\'p+01@Q7:O3S7;eQ7;!$<|1!}8$!t:'<!s\/BQ7<O3S7=eQ7=!$=&1!|e$!s\'>!s\/DQ7>O3S7?eQ7?!$=0-p+01cO!$7[%7@!sZ/XQ7@O3S7AeQ7A!$=64p+01f!t9%BO2S7CQ1XQ!~9%d!s|%!$=?%7DO!$=?2!sb&!$=B/7DO2S7E!$=B@7C!sm'!$=B1!t\-FO1S7GO!$=El7BQ7G!$=ES!uZ'7F!$=H@!sN$!v2/!$=N%!uH'!$=Q&7DQ7D!|N'DO2O<p+01ZO4Q7EQ38p+01gO!$=W+!s6&!$=Z&!t+'!$=]2!s>0!~3%!y-+!s>'S7H!s8,O!$=f1!tu+!sd&7H!$=i1!tg'!$=l&!$xw}!%2S&S7I!sVD!%WF'1C!$xSO19O2S7J!%,u$!sc%!$xV'!s+$!sd%`!$<H4!$<;$!$<-$!$;y$!$;l$!$;^$!$;R&!t6&g01li!#5g+\p!#5l&P!#5g-Kf0O2S7LO2Q1;Q7L!t^&ei2l1j!zK$lO6Q15!#Pd0IQ72fGO2O3S7M!#BM$7M!x1$4u!#Q93IQ7KfH!sS%NO!%qL$5f0!#Oh0!#=w,]!t}+Q!#Ec,I!#Ii$S7OO2i2m1i!tk$mf0!#5E+I!}t%Pf>!u%%7P!tg$N!tg+4Q7OQ14!uE&!#76,S7Qf0!#a@%3!ti%!#8/,S7R!sy'!s]+!s?$Q7RO2f0!zO$!y=$p!%0^$nI!#9R2R!#F]$AO2S7S!#8z-SO3S7TeS7UQ7T!#9X5!&3n&7V!#8}-VO3S7WeS7XQ7W!#9[5!#8G'Y!#8}1YO3S7ZeS7[Q7Z!#9a5N!s]%\O1S7]!#9'1]O3S7^eS7_Q7^!#9d5O!sb%`O1S7a!#911aO3S7beS7cQ7b!#9j5!&<%&7d!s_/FQ7dO3S7eeS7fQ7e!#9m2e!#3e'g!s]/ZQ7gO3S7heS7iQ7h!#9p8h!t?%jO2S7k!#9p+f!t#%!#9p&l!#9p7h!#9p2lO2S7m!#9pAk!#9p=!t\&nO1S7o!#9pnjQ7o!#9pWhO1Q7n!#9pDh!v2/!#9p,h!#9p-lQ7l!#9p&l!#9p&\O4S7pQ7m!#9s%i!#9s1!$rs$7q!#9v+h!x_+r!#9y2h!#9y9!sY,s!s8,!#9y6h!#9y-s!#9y'S7t!ss,i!ss+uQ!#:#\!#9RE2XQ!%74,!#9J>7J!#V+&:!#9?yQ1O!#58&O1S7vO2Q18Q7v!t@&eQ!#4j$!#4:$!#3_$!#3%$!~K%!}p%!}?%!x\37qQ7rQ7tQ!vn%!%4s%!u,`O6Q4CQ4DQ4EQ7Q!#7p+KO1O1!#7P0!#Tt%17g01odS7w!s]'9!s],L!s]9S7xO1g021IS7yQ7!xs$!uL$B!%8=+4!vM$!#dT$7{O2f0Q!t1,\!t1,N!th<7y!sU'`!sU,O!sU;g022n!sW&!#7;'!$<E,!s5,!uE6|!%=J%g024QS7}Q4\Q7|!tT%{O2g0260g027N!t%,!&LT'g028kS7~Q7~!y0$}Q4\g02:IS80!s:$3!#=<-S!v/$81Q!s%@g02;hS82!s1%=HS83O2Q!s\C!s%>n!$fh&P0!s#bS84g02>fS85Q4EQ8!v}-!uR&6!w$3S87!vE$@AS88g02A]S89Q87O1Q4c!s-$S8:g02C<S8;Q!sS&D]S8<Q84O1Q1F!s-$O5g02F;S8=g02GWS8>!sj&X!s-&q!sr&?O3Q8:Q8?Q2sO7!x4+!~-$!#=H,T!t}%@!sE&i2n2HBpB112n!#^Q$!xv%8!x+-R!sY%AQ!us&A!us,R!yr7S8BO1S8CQ88Q89Q!s4%D!ul$!s1$EQ8;!s1&FQ8<Q8A!ue&AO1O5Q8=Q8>!sF$!u[$B!u[&!sV$GO3S8HQ8EQ8G!u^1!#:k%nS8IQ!s%A!uZ/82Q8AQ83O2S8JQ!u%&D!t-$!ti%J!ti&J!ti%!tI@Q!tID!s%=!zi$8010P01!s$af1O!%tL$8!#4M%F!ts$!#6;$ni2o2_H!t~$oi2p3HC!&NB$p!&Nb$n20!#da&12!s/&i2q3HRn!sf$q!sz&@!yr%!#fI'|!#Fj$`O!&7F,cQ!#G4-aO1!%u8+}!yh%K!sB,!#fi$!#Fm&0!s^,b!s^%!%n8$~O2!s=,O2O2S8L!#fQ%!%vD&!sO%}O2S8M!sw+!su3f0!sm1Q!sm-!#I<1!u-&8M!tz1S8NO2Q8KQ46!uD$6!#iP/}!v,%a!%TN$2I7!s;0!%TQ/0O1Q8NO3S8OeQ8OQ1e!tu'!#<w&!tv+Q5iQ!%M4$!#jI$!$b`'!s;,3!#k&$!sJ+O2!s7&3!s['!$c@-1O!$+|$9!#~AFf!#kb%p+01!$K:&S8PO!#kh0TO1O2S8Q!#kk%jQ8@!#34+TO1O1f7O4S8R!#ka>1!tn,!$Pe%3S8Sg02J!wL'B!tO&g02JoS8T!#DB+!s@'Q!%MI$!s;+O!u5-!sJ'O3Q8PQ2]Q!sg/D!sg7!%t~%!#oHD^f!#nr2!$d-$8U!v0&n!#6V+X!{l%V!v?,!s8$f;O4S8W!v?B!t}'E!v$,KSS8X!tp58U!sc-!tc&W!#I/%!sI&!t~/!%@=$2O4!ueHQ2^O2Q8UQ!u#@ei2r3Hlt!s6$r!$A$$!v|-EO1O2p+01lf:!v=,W!v=%Y!v=,!s8$f<g02KmS8Z!%]P$p+01H!|i%kp+01gO4fif`fefaQ!&`}&f!~43_!sW%NO2S8!$z$'p+01IQ8[O3S8\eS8]Q8\!#TM5!$NZ%S8^!s_/KQ8^O3S8_eS8`Q8_!#TP5Z!s]%aO1S8b!sb/MQ8bO3S8ceS8dQ8c!#TS5[!tC'e!s_/OQ8eO3S8feS8gQ8f!#TP5!$z+$8hO1S8i!sb/QQ8iO3S8jeS8kQ8j!#TP5!$N6%S8l!s_/SQ8lO3S8meS8nQ8m!#TP12!y2$eO2S8o!s]/gQ8oO3S8peS8qQ8p!#TP725!t?%rO2S8s!#TP'23!t#%!#TP%8tO!#TP525O!#TP/S8uQ8tO2S8v!#TS@8s!#TS<!t_'wO1S8xO2S8y!#TVk8rQ8x!#TVV!u`$8w!#TVC25!v8/!#TV+!uK$!#TV%S8zQ8tQ8t!sG&8t!#TY&iO4Q8v!#Nx$26O!#TV/26!#5+${!#TV'!t2$!xe%|!#TV1!sA+!#7}%!y@+!sY,}!s8,!#TV5!t~%!sd&8}!#TV+8~!ss,6!ss'9!v-$3hQ19p+01TO2S91!ta-!s<'!sv&3\!sO/!zi$T!tR,!s5$!#<$$!sU%9!#zU$!tM$93!sd,UO2S94!sw$9!#?E&29!vD$95!tL+!s@1!v-+!sW36!&/J1!sA&!&/M,96!sX-!t\&7!&/S&p+02!&o@$98!y2&!#W]2!%h;D!%%0F!#jY'99!%u9K!%dR+RO2S9:!si+;!%hOG\!#DN$!#@B$8f1!sm$!#x}'12=!vj$fKO1fEO!%h@%i2s3z4!s3%si2t3H!s3&ti2u3z4!#GV$ui2v3H!s3&vi2w3z4!#YP$wi2x3H!s3&x!s+$!#WJS!s+$C!%J-'p!#{_$!s3$8Q2p!#hY'2f0p+01Jf_O6!sA%!s5$O2Q!#:-$!#9S$!#8u$!#8B$!#7d$!#71$!#6X-!#6>%!$o%$!&al+!y6&3!z?%Fp!#7X$!#HN$!sF%I!s:0VO2S9<!#6o$8uQ9<O2S9=!#6PC8yQ8zQ9<Q9<!#3`%9<!#3`-9=!#3`,8{Q8|Q8~Q!}r%91Q93Q!|\%95Q97Q!{-$!&6<9!s%DwQ1xg02MFS9>Q29!&NL,!wF$26!&3\$9?!s=14!&702!s%D3oO1S9@O1S9AO1S9BO1S9CO1S9DO1S9EO1S9FO1S9GO1S9HO1S9IO1S9JO1S9KO1S9L!w<$3!tW99KO2O3S9M!sE&!s<&IO2S9N!&4'0>!s+$?Q!&s6%9O!sS'GO2S9PO3S9Q!t3:EO2S9RO3S9S!vE3!sH&AO2S9TO3S9U!tD91@!tD%V!&8U$9W!so33qO3S9X!s^&9O!&6%$9YO3S9ZO3O3S9[!&5>/2:!zK%!&:g69LO2S9\!&6|29N!vf+!s:,P!s:5!sk&FO2S9]O3S9^!t+1@O2S9_Q3A!t]2!t[&!yi2!y[;9JO2S9`O3S9a!sQ'N!sQ:HO2S9bO3S9c!vW39]!u7+!we+!vc+9TO3Q9X!&8q1!vY%S9d!u#K9\!t2,!tq'!yD+!y'3!u'+DO2S9eO3S9fQ!x'?!tM;!v55!ut+!tB+!z-+!tK+3p!tz,W!ur4!tJ4!uzC!|i+!tS,!uf2!&{l&9BO2S9g!}a36Q9_!s:520O!&|`'8!&C+%S9h!tw6S9i!tq'i!&>C:!&ZK8!&=j,8O2S9jf4!s5&<O2S9kO4f!sL1:O2S9lf6!s5&>O2S9mO4!&>f99O2S9nf5!s;0?O2f=!&>l-f3!&?p7;!sV&@O2O4f7!sX/O!&?H~!&?H+B!&?HIKQ1KQ3}O1S9o!#4r$pQ3S!&?f+48O1S9qO2S9r!#@G's!&9XY9r!&9XM!tW&!#BP+tO7S9uO7S9v!&<e~!&<e'C!&<eI!vI$4!zB$w!#t|+!&Bv\!sl+!tLG!&Bv'O7O7S9x!&<s`!''%$K!''x&S!&'c,!#Pr$!}o$MQ!'+`5!'+U1PQ9wO3Q3R!sY%!s;'3~!s6%K!%I#'S9y!u&a!zh%@O2S9z!&Co/S9{!t$`9r!%K',!{v'3QO1S9|O2S9}!|R,3Q!|J%~!uM,:0!tK`!&0&%!tE+}!t/$:1O!%MP2!&BJ[!|h,:2!suaL!zt2!tid!w:%9w!w#,9|!uv%3!w#-4!t8aR!#NW+7{!$::'S:5!#3cY!ybA~!w92!#7DG9oO2S:7!&H81!um`3N!#QF,MO2S:8!tb+9!xug~!xuhNQ12Q:1Q:7O3!~3$@!s}m!t'+3N!#4I':8!#4m3~O3Q2R!#@;&X!sF&3~!sX=z!#5G'!zd+!#4/`}Q3SQ9z!uqh!&oN$~!srn!%ZdO!#9R,S!#9:DU!w@&!#9/,N!#9/2!&OR$S::O8S:;!&Ob&!s$7!&q-Q\!s+$]i2y4__x6!s4$yi2z4__x!'JD$zi2{4__x8!s4${i2|4__x9!s4$|i2}5__x1!#Uw$}i2~!s5$!%/B$~i30!s5$2pB0130i31!s5$3!s5$1i32!s5$4!s5$2i33!s5$5!s5$3i34!s5$!ta$3!&Qk$@!s+$^!#V$Y3:Q17f@!#\S%?f=!#_k+f=!#a;,f?!#a:'!sZ&B!s?&9f7O3S:<!#`J'2e!&jR+f9!$Kk+!#i4,f!#?8-2!#ZR7f8O2S:=f6!#ZE+f7!#Z='O2S:>!t1&:!'77$!s2$AQ5E!%Ot$O3!#\T%!$Sq'!&km$3Q5|!tj+5Ef>fF!sS&f;Q7{O2S:?!$ZW+D!#w0$:!v?'F!u|&Q60Q6!%Fc,HfI!%Cv'!%MJ&If!%{V+!uL+HO!#J2$!um%fC!sF3EO2S:AfBO!%Cr'!tF$HfFO3Q68Q68!vf+fB!vY;CO2fD!sd$:A!vO+!$\]0!s+~!s+%!&V>By!s+$!'X\${!s+$|!s+$}!s+$~pB113!sn$31!s+$2!s+$3!s+$4!sJ$!&W$0Op+02<O!#k<&!#ik&YO2f3f1p!$d;&Zp!$OF&^!#bq%oO1f5p+021!sk-!#aG$;O1!#ae%;!#v;$\p+01]!#eC%!#m,%>O1f4f6f8f9f?f@fEfIfJfLfPfrf~p+01Cp!$|+&mp+02!t:$7OTpB!$?g's!s+$!'G$$u!s+$v!s+$w!s+$!#eTY!#sp-p+01n!#d+$XQ1Yf;Q8V!y/+ei353Hg!so$35O;!#{KGg02N2S:B!#{PFpB0135f0O1n20021!sI$000211000!s'$i362b0!tP$6!u5$0i375Hrem0!sd$7f0O1g02NRS:CQ8S!wU%hf6Q81Q86f8Q!#{b-D!sE%gp+01cO4fef\faf]!$0n2gO!$06+!s]%2!s@,!}3%2Q!&Zf$R!#hy&!#|D2Z!t9%IO2S:DO!#xJ,DQ:DO3S:EeQ:E!#|A5T!#y_%:F!s\/FQ:FO3S:GeQ:G!#|>5!%Op%S:H!s\/HQ:HO3S:IeQ:I!#|85!%Og%S:J!s\/JQ:JO3S:KeQ:K!#|5+8YO1S:L!sP/LQ:LO3S:MeQ:M!#{{5X!t-'N!s\/NQ:NO3S:OeQ:O!#{x11m!}`&S:P!sZ/bQ:PO3S:QeQ:Q!#{u8!&-p$:RO2S:S!#{u'1n!s|%!#l+%:TO!#{u60!#{u0Q:TO2S:U!#lH@:S!sm'!#{r5!t\&VO1S:WO!$QGl:RQ:W!#{oW0O1Q:V!#{oD0!v2/!#{o,0O!$QG+:TQ:!$Ye&:T!#o2&dO4Q:U!#o2%1!#{l11O1O!#z%,M!'&+0!s9'!#<#$!}0+MO2S:!$ud$!#y~0M!#y~-:X!#?j,!sa'!z1$!#yx/2!tP%!#yu2!s=%!sp%!#yu,!'Oo$:Y!#yu52!#yu/:Y!sX-!$eM&!#yr'!#sb%!$g'+24O!$g'7!s>,!tY'!s>2S:Z!s8,!#~X64!u?-:Z!#B>+8}!#s7'!#D8B!&}$1!#mB'TO3S:[Q29!#et%S:\!sS&!s/>!sn+:[!#gh&_!t$33pO3S:]Q3IO3S:^O!#f}&S:_!t\4!'%:&3A!'DH/:`!tG'`!tG6:^!sN+a!sN'a!sW3!s/,_!uME:\!#h\:!s$3!#hlC6O2S:bf9!s;&9jf9Q9nO4O4f2Q!'$65!#gk&3!sf&7O2S:cO4S:df9Q3|!#gju!#Nw?SQ3OQ!'DHI!&~k$!'bq+:e!#d9=!#eM8;O6S:fQ!'#Mw!t@9<O6S:g!#^rG!#_v&9q!#3?$h!#Z4+!tBQ=O6S:i!tBH!vk'O!'&U~!'&U5LQ3OQ:7!xfH:hQ3S!sS,!#ivY:7!$sf0:j!tDG!'#kl!'K5%!#Xs&S:k!su`!#`H$!#cS'9z!#cC,l!t$Bg02NkS:m!w~V!zb+!#db%n!vC16!uJa!st$5g!#\6f9wQ!'NI/:o!suC9;!#\[H5gQ2XQ!$6%'!#[Yj!s+$!'~m$z!s+${!s+$|!s+$!#Z$%i384__p!#Zo$8!#=#G!#@;,!#>Y+f3!#?z'f9Q!'+a-f;!sH&2f9!sH'<Q3Y!sH,!#BL$!&1s$!sP$:f8O3S:p!#?5&f8!#Z{-:!#X5%q!#Vq,5f6O3S:r!sI+5E!&3H$O3S:s!s<&<!s_&tQ2b!#UQ$S:!%:V%f=Q5Ef6f7O!&;Z'f;f!$9z%8Q1RO2Q18Q5E!&1_&R!#WJ]!#VlZ!#VB%pB1138!%@-%Op+027!&JF$Q1;f5!s9,!u%%!#Bh'!s8$!sF$fF!#On$Tp+01!#DW%1jO1!#Vx$lf3!s}-!'/-%!#V'$p+01hp+01nOE!z?$!#Uh~!&tx$f5O6!#]x'p+01IQ!%9T+p+01E!s6&!#V>0j!#V>'!$;e5f!v%$!ss$O!#`>'p+01HO!#`A+!zu'p+01J!#_r%ip!#Z%,!%jM$!$Yb&!s@33Q2r!sT4O2!s<&_!w;,!$ZQ0p+01`!sC&k!%WG&!#P|&2eO3S:v!$Y5&p+01a!sR&lO1O3S:wQ1dQ:vf6!#UP2!%bv%OO2S:xO!#S^0xO3S:yeS:zQ:y!#US+8aO1S:{O!#Sa0{O3S:|eS:}Q:|!#UJ5!$Q~&:~O!#Sd0~O3S;0eS;1Q;!+12'IQ8hO1S;2!sS/PQ;2O3S;3eS;4Q;3!#UD+!#Uz'!$Qo&;5!s_/RQ;5O3S;6eS;7Q;6!#US5!%y1%S;8!s_/TQ;8O3S;9eS;:Q;9!#UV123O!#L\%;;!s]/hQ;;O3S;<eS;=Q;<!#UY86!t?%>O2S;?!zQ;!#MA,F!#N`'O!$C80!s:+VO2S;@O!#V266!#V21;@O2S;A!#V2@;?!#V2=!u5&BO1S;CO!#V2l;>Q;C!#V2W6O1Q;B!#V2D6!v2/!#V2,6O!#V2+;@Q;@!sD&;@!#V2&jO4S;DQ;A!#V5%7!#V517O1O2S;E!#SF+!$QS';F!#SI2!sA'!yN%Q90!s>,!#S766!#S7,90!$Ri+;G!zN,7!t<+!#D6$h!$QZ,;I!#Wi2!&Zx'Q94!s6%!#W\/U!$R\/4!$R\+;J!#W_+!z1$KQ!#Wb0!$Q9$;L!#We4:O!#We7!sW&M!#We5:!#We/;M!sX-!t\&N!#Wh-;!sp%O!#VC-!#VFP9g!#VO3_O3S;P!#TU&]!sF'!'X3'5Q3vO3S;Q!#SR'2:O2S;R!t&&!s/+!#WS4!$?;%CO2S;SO3S;T!s{'9!'sw$;UO!'V@8;!$@/'9Q3AO3S;VO3S;W!sS89gQ;V!tf+X!t]<9gO3S;YQ!tD+S;Z!u;'!s/+X!vQ<9!u4'!'\M429!s8'!'tY,27!#W&1!tA%[!ub4Y!s/&!#Z;'!'Y6+!#Z;'qO3S;\!t=320Q!w^%S;]!t52^!uG'!s/+!tG49eQ;W!wG;T!uu3!tl+!yC8!tN,!tR+!y63;R!#ZLe:b!$Cw'9jf9!$C,/9!#ZG0:d!#Zm'!#ZR0!#Zx$!'[X0!#ZL~!#ZL39pQ3O!'t>-!#O3D9p!#SF'S;_!tD;:f!srG!'xE+;`!#WVt!#ZCB!$Cy$!#W+E:jQ9t!tnv!#ZoA!'^I%NO!#[{Y>O6!#^VI!#W`D!#W$CQ3T!sjD!#WE899!#Vca!$d[$!#Y/$3NQ:nO3S;a!#Vqgz!#X[/!uWD!#W8+99O8!#VF~!#VF2pB0138i394__p!$2-$9!#=0J!#>}'8f!#>u'f7f8O3O2S;b!#VQ$!s<'1O3S;c!#V]/!$1E&!'tA&f9!#U?$;d!sM-=!sB&5!'\7'f!$0b&5!#nU+:rQ!#V,'7f6O3Q44!#V++;e!sA'!#V^$>O2S;f!#V/'=!#QQ,f=f;O3Q:q!#U|[!#V&m!s+$9f0!#E?/!+<O%;!s5,!#E&%g!#Di+ZO2S;h!#C++=O1f3!$,{+Zp!#R&+20!$,q&2!sx-1OfL!#VD1FfKfDp+01nOG!z<$!#VC}O1O2i3:2H!$']$:f0O1Q:CQ:wO1Q!#RN$!#R#$!#QL$!#P}$!#PJ$!#Oo$!#O>$!#J&2;EQ;FQ;GQ!#HN$;IQ;JQ!#GE$;LQ;NQ!#Eo0!{b?!#?o4!#?JC20Q3BO3S;i!#>d'!#@w$j!#?E&j!s}4!sb'!#D|'!t-/3sO3O3S;k!sr-l!sr'l!#Ds<e!$^H'3q!$f`$;m!sg+n!uQ<3qQ3zO3S;oO3S;p!sV&q!t?'!s/+n!#Bh5!t/-!'{=3;SQ!sy%s!sH&t!sp'!s/+r!t&3!tEG!vI/!#x2-;u!sY'!s/=!#Dt4!#Fb4!#Dt5!'}C'GQ!xT%S;v!#DC,!#Iq7eQ;s!ti+w!tW'w!tWF!tE+sQ;v!t3A!#G2'_!yL&!sM9RQ;p!tZ+x!tZ'x!sN,;k!#G?/j!s/?!#GQI!s$C!#Gq=!'|@,!#Gv&6!#Gv>2?!#Gv1:c!#Gqp!#FV<!#C7@NQ2X!#GG+Q!#FS$S;y!#Dfqf!#FVG1!#DfD!#Hp?1!$dl0!#G$wgQ!+C6?!w3@!+#<$!#L%'!+C3H!+B^a:1!#EA,~Q9w!$T%K!#wBWS!#Iw06!t3xQQ12Q7zO2S;!#Fm0O6S;!$cZ`!sw%!#HZ'S;|!#H]`w!#H]Pe!x|D!#NW;3WO!$VhJ!wk%!$j7'8!#Io~!#Io:!#I^J;b!#wx%!&G8$!#I?/!$Q=&9f6!#aU+!'}t$2Q!#IB/<!sP&4!'~S-Q2e!+#?,4Q!+IJ13f5!#Hj'9Q5Ef7f8O2O3Q:r!#IW'Q!#x],;fO3Q:t!s6&<!#xZ$7fEQ18f:Q2e!t%-!+VS$!#I_a!#Iem!#xi%9p!%AJ%;gQ;hf3f!#H]&!#I18!#I++!s^$!#I&9p+01o!#I/~!#I/$i3;3Hn!#I+$;f0O1i3<1en10212012c!$Mg$13<11129!sZ$0i3=2r!$Mm$!#OS%p+01^!wc$!#uf2]!&Pn&2S;!+b+'p+01GQ;}O3S;~eS<0Q;~!#uf+!#u9'!%K>$<!s'$!#tg/IQ<2O3S<3eS<4Q<3!#uu5!$J[&<!#tg/KQ<5O3S<6eS<7Q<6!#uu+!#uH'Y!s]%8O1S<9!sb/MQ<9O3S<:eS<;Q<:!#v+5!&rT%S<!&1i/OQ<<O3S<=eS<>Q<!&1l6!#ws&<?!s_/QQ<?O3S<@eS<AQ<@!#v+20O!#PX%<B!s]/eQ<BO3S<CeS<DQ<C!#v+8!+QR$<EO2S<F!#v+>1!#v+,0!#v+50!#v+-<GO!#v+63!#v+1<GO2S<H!#v+@<F!#v+=!u5&IO1S<JO!#v+l<EQ<J!#v+W3O1Q<I!#v+D3!v2/!#v+,3!#v+,<GQ<!$TW&<G!#v+&gO4S<KQ<H!#S$%4!#v+14O1O2S<L!#v++!#|>'<M!#v+2!sA'!yN%Q;!s>-!#v+63!#so,;!+f[+S<NQ:ZQ1!#ur,RO2S<O!#ur2R!sd+!#uA'!sO$P!s0%!#v#/R!#v#-<P!#v#+<Q!sd,SO2S<R!sw$!#v#+!#x~$<S!#v#47!#v#8!sW&T!#v#57!#v#/<T!sX-!t\&U!#v#-8!sp%V!#v#N!s%2wQ!%5h=!%9S+`O!%?}3!%<=,9R!sC4_O3S<!%>918!$MS$<X!s]'XQ!%5^&S<Y!s,%ZO!#Q-&O2S<!#r&&!s/+!txENO3S<\!t^4]O3S<]!t~39f!sf4gO3S<^Q!t^%!tb%_!tb0!$N8&!s/+!tbEbO3S<aQ!so2b!so'b!soB<\Q!v62c!sa'c!saE!s/&a!td4!v1$d!v13!sF,!#[H,!s:';SO3S<!#[2&!xN+!x@+!%=1+s!y3,!x]+YQ!%;=-S<fO!#Tr0!uT'g!uT'g!uTC!%>u'Q!u=3!ts,^Q!t71!t5+h!t5'!s/'!t/,!#ZS&!#zR5q!%D;'S<i!#XU&<!#Wx&<!#`+4bQ!sN-k!sN'k!#xse9jf4!+Ti,!s=+lf6Q9k!%=d5!%=Z3=O2f>!si,S<l!%=]=9m!%=V~!%=V=@O6S<m!#SBA3!#y5/S<n!#u$SAO6S<o!t5H!%2>&S<p!#UnF!%=;D!%:KD!%8iD!%81D!%7-a!#t_$!$Y4,!#V-W:2O6S<q!sdD!%5%C!%4LD:!#WzD!%2F+::!#Sd8!#Sfw}!s+$~pB0130!s+$1!s+$!$qR$!#T+0!#vmO!s%2!#SY$!#ub&<f=O3S<rO2Q17f?!s<+6O3S<s!#T2,A!sA&>f<O3S<t!#@5&!$M<$!#Ry&>!#A\%S<u!s`+CQ!$NX+Q2e!$Nv-Q!%%v73!%%vD9O2!%%g%:=O!,@-+!s|$;!,3-$!s2$@!%%<$?!$Ne,=!#P/%!s3$8!#wi$!#Ug'!s<%!%%r%D!#V-$?Q:@Q6!sB'EfCO3Q6!s%$!%$;'?!tv55}!'Ol$Q5!to,!#V1g!#VIr!%#z?!#yN:!#Hu&:O!%#z2WO2S<v!$=?0!y#$wQ1;!$P9':O1!#yM+Wp+01\!#TX%m!#yM%1o!t1-!#OI$9!%$@'9!#W{,[Q!+YM%!#KD$<!#yu'!%$B&CfHfJfAfpp!%xa%!%sD$5OQ!}j$Ai3>4z1!%fL$3>i3?4H!s4'?i3@4z139!s4$@i3A4H!s4'Ai3B4z!v4$213Bi3C4H!s4'Cp!#XTYD4H137!sj$Di3E6Hstarv!~N$E!'=o&!#Se$!%0{$!#X62!'7i%KO2S<!$Nv/FQ<xO3S<yeQ<y!#X35!$|4&<z!s\/HQ<zO3S<{eQ<{!#X,+!#XZ$|!sP/JQ<|O3S<}eQ<}!#Wv+8VO1S<!$OB/LQ<~O3S=0eQ=!$O?'FQ<8O1S=1!sP/NQ=1O3S=2eQ=2!#WU5!#X6&=3!s\/PQ=3O3S=4eQ=4!#WR11o!zn&S=!#Z//dQ=5O3S=6eQ=6!#WO8!&F8$=7O2S=8!#WO>0!#WO+1o!#WO4!s:,VO2S=9O!#WO62!#WO1=9O2S=:!#WO@=8!#WO=!u5&;O1S=<O!#WOl=7Q=<!#WOW2O1Q=;!#WOD2!v2/!#WO,2!#WO,=9Q=!$T4&=9!#WO&fO4Q=:!#WL%3!#WL1!#VH$!#WI'2O!$zo8!s>+!yB$Q8o!s>,!#WF6!$|v-8o!#:}+;;Q!#WC-Q!$~w4QO!#W@3QO2S==!s0%!#W@/Q!#W@-==!#W@'Q<PQ!#W00!$P+$!#W,36!#W,8!%}[$=>!#W,56!#W,/=>!sX-!$~m3!#X3%!s%8!#Lx0!$Hf'3GQ20O!$&I'=?!sP&!s/+!sY+!$%b-!#N5$S=@!s\&A!s\'A!s\4sQ=@!t++B!sN'B!sN,3x!$$i13J!s7%!%eLT!$#E23|!$#E1!s4-!#NM'!s['6!sq1{f3Q:b!sZ1!#M|F!#~BD!#viD!#v<D:!$A?a!%_-&9~!%Q~;!#uaD!s[+!#HmhQ!zt5!|N+5f1O2Q4!+G8'f!$jf%\Q12f4f1!#t0/4!#E275!+%i$6!#Eh,5!$>F,Q1Xf4f6!%GV'!sG&2p!#swE!#D0Cf0!#rt&!&;#%W!}h&!#B-%Xf2fBfGf@p+01@!+t:&!s+$!$kzy!#<o&H!ue%!#q9$!#p[$!#p$$!#oJ$!#no$!#n<$!#mc$!#hO2<LQ<MQ!#g,'<OQ<QQ!#eo$<SQ<UQ!#dA,Q12!s%L!#ZX1!#ae'_Q:]O3S=C!$5%:^!sP,3pO3S=D!sP:!$;f+RO3Q!sM<9RQ!t;3!#^B;d!t%09O!t%%!sL&!#^D'e!sL1VQ!%tm,<WQ!%|g$!s$%S=EO!#^f,=F!#6?&F!tYB!#_l'<]Q!sj%!sl-G!sl'G!#6cU!%u#,;O2!#^&-n!#^&:!#6a&5Q!#]k=:!#]k~!#]k&!$5dBO!%gV,!#]M><mQ!#\]H!tnQ<oQ9sO7Q9u!#]_Ey!#\Q~!$4q'!%chK!#\5~!#\5,!#[k,;!#[e~!#[eQ!#[SWQ1;f=f6O2Q!#[N&>Q!#[B/@Q<tO2Q<uO2Q!%\H'>Q5Ef;f<!#:g,>!#7l$!$RU0<fB!%\2&9!&ax&f;!'l$%!%[U&Cf<O!+%y0;O!%[N'>!s?-}f=O!%[D0BfAO3Q5~Q5~!#Z/+!+1d&!#Z/-y!+-l$Q5}O!#Z/{!#Y{~^f0Q<vQ<w!#Y-/Yp!#Y30p!#Y1d8!#Y,,pp!'Z{&!#Y0-M!{5$!$2-~3F7Hofull'pB213Fi3G6!s7%!{\$G!%Y#&100001!%X|-!%'a2!'m}%XQ1Yf6Q81!xk+e!%ZlG:BQ8PO2Q8QQ!&\S?ei3H5Hremn!to$H!to$!$4-+1!$4-4!uO$=i3I5Hlen!s5%Ii3J5Hl!,s%%3J!sP$Li3K7Hbits!#\i%Ki3L3HE!v9%L!s+/i3M3Hs!vc$3M!s+70!s+&2o!&ew'1!vb&!&ew+3N1a!sW$Ni3O3EL2!s3$Oi3P3ELo!s3$Pi3Q3EL!t8%Qi3R4EL1z!s4$Ri3S3EL1!s3$Si3T2EL!tG$Ti3U2E!#4k$U!&gF1!tM-!tm$Ci3V3HR!sS%V!tz=!sS%!s+$j!sL7!&qf$!sL-k!sL=i3W2HJ!t@$W!#_S$!'vW=!'w]%!'v?$!'wW,!'v?3!sh=L!sh-!'sa,!sh-Q!'p+'!'x$9p+01@f~fs!'4T,!s{,l!s{%l!s{'Q!'pj,!sm%Q!sP&!'oz,2O3Q6T!'gz$3!sP,V!sP&!'kZ,2O3Q!-A-9!'Sn?c!#41$GO3S=HO!'Sn/aO!'f'4r!}w%^p+0!+[]'rO!&z1'!s2&=H!'Se?p,4HretQ6Wf5Q!'lX/f1f0f\O7!w:%3U!z020!z0>k!sL7!z0,!y\%n21!#4T5i3X5Hlout!|4$Xi3Y5Haux'!s^$Yi3Z9!--/&!s9%Z!|>E[7!--P$!sW%[!sWE\!#3[$!sW&\!sWE]6Hhave!uS%]!sVE^5Hosum!sU$^!sUE_6Hoput!t,%_!~RCi3`3HM!w{%`!sS'1!sS<a3HM!#Ah$a!#5P>b2HC!wY$b!{>DqQ2^O1Q5kQ!+Qn?ei3c3Hok!tJ$c!$gx&5oO1Q!&j|65k!&j|0fEO!&jy7!,b_$!&jvGqQ:B!twId4Hn!tx&d!#:_J!s2$Ui3e8Hused_eq!s>$!#=q$Oi3f6!+Y/+3fi3g5!+YR'3gi3h5!+Yt'3hi3i5!+Z>'3ii3j5!+Z`'3j!wXGrQ4Yf:O!+Xv%!vM-!%2j$=I!#4I?Q!+sO+51O2O1fNO3S=J!#4S/Q5JQ56Q!+zU$3!#4_+=IQ1^fPQ52!#4G%:!#4G$J!#4G2!wJ?Q5Cf5O6!,7c%!+v%&O5g02OO!s91O6!zg%!s+/i3k3Hpc!s3$!x6%Wi3l2H!}:%l!#5+Gc!#<6>213<i3m7HRentry!s7$mi3n5Hlen!tS%ni3o7Hchunk!sW%oi3p3i!sD&pi3q9!sD%!yA'!s+$2V!xM9|!s7$!,:w5;f:!,Q4+0!-2<%!,;-~!,;--v!tF-EO!-8S6Q2zQ!-7q$H!-7q8!uk$!-7j1!+vLrQ!+sj;!w9'!z:01^Q1|f<O1f9f8f:O4g02Plf<!s5'O!&1d$D!s+$!-@O$F!s+$G!s+$!'+5$I!s+$J!s+$!-@m5i3r2I!sP$3!,G?$!v9$!s0%o").
Qed.

(** Driver-side face shape: any concrete init whose reset state carries
    zero bits and zero pending length. *)
Lemma zr_decode_terminates :
  forall wb z0 s0,
    inflateInit2 z_fresh state_fresh wb = Some (z0, s0) ->
    s_bits s0 = 0 ->
    h_mode (s_hdr s0) = M_HEAD ->
    forall x, ZR_Input x -> exists rc, zr_decode wb x = Some rc.
Proof.
  intros wb z0 s0 HI Hb0 Hm0 x [Hbytes Hcap].
  assert (Hc0 : cpend s0 = 0) by (unfold cpend; rewrite Hm0; reflexivity).
  unfold zr_decode. rewrite HI.
  apply (pump_total (zr_decode_fuel x) x s0 z0).
  - intros inb aout flush Hb Hain Haout.
    apply (reach_entry_fresh z0 s0 wb (next_args s0 z0 inb aout flush)
             HI eq_refl Hb).
    + cbn [next_args g_avail_in]. lia.
    + cbn [next_args g_avail_out]. exact Haout.
    + intros j. cbn [next_args g_outbuf]. cbv [zzero zconst]. lia.
  - exact Hbytes.
  - lia.
  - split; [intros HmL | intros HmL]; exfalso;
      [rewrite Hm0 in HmL; discriminate
      | destruct HmL as [HmL|[HmL|HmL]]; rewrite Hm0 in HmL; discriminate].
  - lia.
  - lia.
  - unfold ZR_MAX_INPUT in Hcap. lia.
  - unfold Phi, zr_decode_fuel. rewrite Hb0, Hc0.
    pose proof (zlen_nonneg x) as Hx0.
    assert (Hid : Z.of_nat (Z.to_nat (zlen x)) = zlen x)
      by (rewrite of_to_nat_max; lia).
    rewrite Nat2Z.inj_add, Nat2Z.inj_mul, Hid.
    unfold ZR_MAX_INPUT in Hcap. cbn [Z.of_nat]. lia.
Qed.

(** The two faces, Section-conditional: everything between this file
    and the open [ZRepro_Decode_*] Definitions is the Section contract
    (DynTblOk; an earlier development run's three; this lane's Hcall). *)
Lemma decode_raw_face : ZRepro_Decode_raw.
Proof.
  unfold ZRepro_Decode_raw, ZR_DecodeTerminates.
  destruct (inflateInit2 z_fresh state_fresh (-15)) as [[z0 s0]|] eqn:EI.
  2: { exfalso. vm_compute in EI. discriminate. }
  assert (H0 : s_bits s0 = 0 /\ h_mode (s_hdr s0) = M_HEAD).
  { revert EI. vm_compute. intros E. injection E as E1 E2. subst.
    split; reflexivity. }
  intros x Hx.
  exact (zr_decode_terminates (-15) z0 s0 EI (proj1 H0) (proj2 H0) x Hx).
Qed.

Lemma decode_auto_face : ZRepro_Decode_auto.
Proof.
  unfold ZRepro_Decode_auto, ZR_DecodeTerminates.
  destruct (inflateInit2 z_fresh state_fresh 47) as [[z0 s0]|] eqn:EI.
  2: { exfalso. vm_compute in EI. discriminate. }
  assert (H0 : s_bits s0 = 0 /\ h_mode (s_hdr s0) = M_HEAD).
  { revert EI. vm_compute. intros E. injection E as E1 E2. subst.
    split; reflexivity. }
  intros x Hx.
  exact (zr_decode_terminates 47 z0 s0 EI (proj1 H0) (proj2 H0) x Hx).
Qed.

End DecPump.
