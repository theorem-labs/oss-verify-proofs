(* ChunkNorm extended to symbolic CVal chunks: a sound memory rewrite before each load or store.

   Before a store of n bytes at (b, off): a non-literal chunk CVal w v that the store covers only partly gets
   pieces for its bytes left and right of the store, so cut_chunks (which drops a CVal whole) keeps them:
     left  [co, off)      : CVal (off - co) v                  (the chunk length keeps only the low bytes)
     right [off+n, co+cl) : CVal (co+cl-off-n) (v >> 8k)       with k = off + n - co
   (when v is already a piece v0 >> 8k0, the right piece is v0 >> 8(k0+k), so pieces of one value stay pieces of it).

   Before a load of n <= 8 bytes at (b, off) that no single chunk covers: the bytes are walked left to right, each
   run taken from the first chunk (CVal or CZero) that covers its first byte, as pieces (base, from, len, dest).
   Adjacent pieces of the same base that continue each other are joined, so a value that was split and is read back
   whole folds to the value itself.  The new chunk CVal n V at off has
     V = OR over pieces of (((base >> 8 from) & ones (8 len)) << 8 dest)
   built with s_alu2 (so it is simplified), with the shift skipped when it is 0 and the mask skipped on the top piece.

   Both only add chunks (old ones stay), each chunk_ok because its bytes are read off chunk_ok chunks, so mem_ok and
   the skeleton are kept. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7 ChunkNorm EngBr.
Import ListNotations.
Open Scope Z_scope.

(* ---------- byte lemmas ---------- *)
Lemma byte_eq_bits : forall (w w' : word) i i', 0 <= i -> 0 <= i' ->
  (forall t, 0 <= t < 8 -> Z.testbit (bv_unsigned w) (8 * i + t) = Z.testbit (bv_unsigned w') (8 * i' + t)) ->
  byte_of_word w i = byte_of_word w' i'.
Proof.
intros w w' i i' Hi Hi' H. unfold byte_of_word. apply bv_eq. rewrite !Z_to_bv_unsigned.
unfold bv_wrap. change (bv_modulus 8) with (2 ^ 8). apply Z.bits_inj'. intros t Ht.
destruct (Z_lt_le_dec t 8).
- rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.shiftr_spec by lia.
  rewrite (Z.add_comm t (8 * i)), (Z.add_comm t (8 * i')). apply H. lia.
- rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma U_srl_lit : forall E b s, 0 <= s < 64 -> U E (SAlu ALU_SRL b (SLit s)) = Z.shiftr (U E b) s.
Proof.
intros E b s Hs. rewrite U_SAlu, U_SLit. cbn [zalu_raw].
rewrite (zcanon_id s) by (unfold M64; lia).
replace (Z.land s 63) with s.
2:{ change 63 with (Z.ones 6). rewrite Z.land_ones by lia. rewrite Z.mod_small by (cbn; lia). reflexivity. }
apply zcanon_id. pose proof (U_range E b). split; [apply Z.shiftr_nonneg; lia|].
rewrite Z.shiftr_div_pow2 by lia.
assert (0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
apply Z.le_lt_trans with (U E b); [apply Z.div_le_upper_bound; nia | lia].
Qed.
Lemma byte_srl : forall E b k i, 0 <= k < 8 -> 0 <= i ->
  byte_of_word (sv_denot E (SAlu ALU_SRL b (SLit (8 * k)))) i = byte_of_word (sv_denot E b) (i + k).
Proof.
intros E b k i Hk Hi. unfold byte_of_word. fold (U E (SAlu ALU_SRL b (SLit (8 * k)))). fold (U E b).
rewrite U_srl_lit by lia. rewrite Z.shiftr_shiftr by lia. f_equal. f_equal. lia.
Qed.

(* ---------- a value as a piece of a base value ---------- *)
Fixpoint unshift (len : Z) (v : sv) {struct v} : sv * Z :=
match v with
| SAlu ALU_SRL a (SLit s) =>
  if (0 <=? s) && (s <? 64) && (s mod 8 =? 0) then let '(b, k) := unshift (len + s / 8) a in (b, k + s / 8)
  else (v, 0)
| SAlu ALU_AND a (SLit m) => if Z.land (zcanon m) (Z.ones (8 * len)) =? Z.ones (8 * len) then unshift len a else (v, 0)
| SExt _ w a => if 8 * len <=? Z.of_N w then unshift len a else (v, 0)
| _ => (v, 0)
end.
Lemma swrap_mod_pow : forall (w : N) y, bv_swrap w y mod 2 ^ Z.of_N w = y mod 2 ^ Z.of_N w.
Proof.
intros w y. unfold bv_swrap, bv_wrap, bv_modulus. set (h := bv_half_modulus w).
rewrite Zminus_mod_idemp_l. f_equal. ring.
Qed.
Lemma byte_ext_low : forall E sg w a i, 0 <= i -> 8 * (i + 1) <= Z.of_N w ->
  byte_of_word (sv_denot E (SExt sg w a)) i = byte_of_word (sv_denot E a) i.
Proof.
intros E sg w a i Hi Hw. apply byte_eq_bits; [lia|lia|]. intros t Ht.
fold (U E (SExt sg w a)) (U E a). rewrite U_SExt. rewrite testbit_zcanon by lia.
destruct (8 * i + t <? 64) eqn:H64; cbn [andb].
2:{ apply Z.ltb_ge in H64. symmetry. destruct (Z.testbit (U E a) (8 * i + t)) eqn:E1; [|reflexivity].
    apply testbit_U_hi in E1. lia. }
pose proof (N2Z.is_nonneg w).
destruct sg.
- rewrite <- (Z.mod_pow2_bits_low (bv_swrap w _) (Z.of_N w)) by lia. rewrite swrap_mod_pow, Z.mod_mod by (apply Z.pow_nonzero; lia).
  apply Z.mod_pow2_bits_low. lia.
- apply Z.mod_pow2_bits_low. lia.
Qed.
Lemma byte_and_low : forall E a m len i, 0 <= i < len -> Z.land (zcanon m) (Z.ones (8 * len)) = Z.ones (8 * len) ->
  byte_of_word (sv_denot E (SAlu ALU_AND a (SLit m))) i = byte_of_word (sv_denot E a) i.
Proof.
intros E a m len i Hi Hm. apply byte_eq_bits; [lia|lia|]. intros t Ht.
fold (U E (SAlu ALU_AND a (SLit m))) (U E a). rewrite U_SAlu, U_SLit. cbn [zalu_raw].
rewrite testbit_zcanon by lia. rewrite Z.land_spec.
assert (Hb : Z.testbit (zcanon m) (8 * i + t) = true).
{ pose proof (f_equal (fun z => Z.testbit z (8 * i + t)) Hm) as H. cbn beta in H.
  rewrite Z.land_spec, testbit_ones_true in H by lia. rewrite andb_true_r in H. exact H. }
rewrite Hb, andb_true_r.
destruct (8 * i + t <? 64) eqn:H64; [reflexivity|].
apply Z.ltb_ge in H64. symmetry. destruct (Z.testbit (U E a) (8 * i + t)) eqn:E1; [|reflexivity].
apply testbit_U_hi in E1. lia.
Qed.
Lemma unshift_spec : forall E v len b k, unshift len v = (b, k) -> 0 <= len ->
  0 <= k /\ forall i, 0 <= i < len -> byte_of_word (sv_denot E v) i = byte_of_word (sv_denot E b) (i + k).
Proof.
intros E v. induction v as [z|n z|op a IHa c IHc|op a IHa c IHc|op a IHa c IHc|op a IHa c IHc|sg w a IHa|d i0 n
  |op a IHa|op a IHa c IHc|op a IHa c IHc c3 IHc3]; intros len b k H Hlen;
  try (cbn [unshift] in H; injection H as <- <-; split; [lia|]; intros i Hi; rewrite Z.add_0_r; reflexivity).
- (* SAlu *)
  assert (Hd : (b, k) = (SAlu op a c, 0) -> 0 <= k /\ forall i, 0 <= i < len ->
     byte_of_word (sv_denot E (SAlu op a c)) i = byte_of_word (sv_denot E b) (i + k)).
  { intros He. injection He as -> ->. split; [lia|]. intros i Hi. rewrite Z.add_0_r. reflexivity. }
  destruct op; try (apply Hd; symmetry; exact H); destruct c as [s| | | | | | | | | |]; try (apply Hd; symmetry; exact H);
  cbn [unshift] in H.
  + (* SRL *)
    destruct ((0 <=? s) && (s <? 64) && (s mod 8 =? 0)) eqn:Hc; [|apply Hd; symmetry; exact H].
    apply andb_prop in Hc as [Hc H3]. apply andb_prop in Hc as [H1 H2].
    apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply Z.eqb_eq in H3.
    assert (Hs : s = 8 * (s / 8)) by (pose proof (Z.div_mod s 8 ltac:(lia)); lia).
    assert (Hk8 : 0 <= s / 8 < 8) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    destruct (unshift (len + s / 8) a) as [b0 k0] eqn:Hu. injection H as <- <-.
    destruct (IHa (len + s / 8) b0 k0 Hu ltac:(lia)) as [Hk0 Hby]. split; [lia|].
    intros i Hi. rewrite Hs at 1. rewrite byte_srl by lia. rewrite Hby by lia. f_equal. lia.
  + (* AND *)
    destruct (Z.land (zcanon s) (Z.ones (8 * len)) =? Z.ones (8 * len)) eqn:Hc; [|apply Hd; symmetry; exact H].
    apply Z.eqb_eq in Hc. destruct (IHa len b k H Hlen) as [Hk Hby]. split; [exact Hk|].
    intros i Hi. rewrite byte_and_low with (len := len) by assumption. apply Hby. exact Hi.
- (* SExt *)
  cbn [unshift] in H. destruct (8 * len <=? Z.of_N w) eqn:Hc.
  + apply Z.leb_le in Hc. destruct (IHa len b k H Hlen) as [Hk Hby]. split; [exact Hk|].
    intros i Hi. rewrite byte_ext_low by lia. apply Hby. exact Hi.
  + injection H as <- <-. split; [lia|]. intros i Hi. rewrite Z.add_0_r. reflexivity.
Qed.

(* ---------- split before a store ---------- *)
Definition is_litv (v : sv) : bool := match v with SLit _ => true | _ => false end.
Definition split_one (off n : Z) (c : chunk) : list chunk :=
match c_val c with
| CVal w v =>
  let co := c_off c in let ce := c_off c + Z.of_N w in
  if negb (is_litv v) && (off <? ce) && (co <? off + n) then
    (if co <? off then [mkChunk co (CVal (Z.to_N (off - co)) v)] else [])
    ++ (let '(b, k0) := unshift (Z.of_N w) v in
        let k := k0 + (off + n - co) in
        if (off + n <? ce) && (k <? 8) then
          [mkChunk (off + n) (CVal (Z.to_N (ce - (off + n))) (SAlu ALU_SRL b (SLit (8 * k))))]
        else [])
  else []
| _ => []
end.
Definition sym_split (off n : Z) (cs : list chunk) : list chunk := flat_map (split_one off n) cs.

(* ---------- merge before a load ---------- *)
Definition piece := (sv * Z * Z * Z)%type.   (* base, from (bytes into base), length, destination *)
Fixpoint walk (cs : list chunk) (off n p : Z) (fuel : nat) : option (list piece) :=
match fuel with
| O => if n <=? p then Some [] else None
| S f =>
  if n <=? p then Some [] else
  match find_chunk cs (off + p) 1 with
  | None => None
  | Some c =>
    let l := Z.min (c_off c + c_len c) (off + n) - (off + p) in
    match c_val c with
    | CVal _ v =>
      let '(b, k) := unshift (c_len c) v in
      let fb := k + (off + p - c_off c) in
      if fb <? 8 then option_map (cons (b, fb, l, p)) (walk cs off n (p + l) f) else None
    | CZero _ => option_map (cons (SLit 0, 0, l, p)) (walk cs off n (p + l) f)
    | _ => None
    end
  end
end.
Definition joinable (x y : piece) : bool :=
let '(b, f, l, d) := x in let '(b', f', l', d') := y in sv_eqb b b' && (f' =? f + l) && (d' =? d + l).
Definition join (x y : piece) : piece := let '(b, f, l, d) := x in let '(_, _, l', _) := y in (b, f, l + l', d).
Fixpoint coal (ps : list piece) : list piece :=
match ps with
| [] => []
| x :: r =>
  match coal r with
  | y :: r' => if joinable x y then join x y :: r' else x :: y :: r'
  | [] => [x]
  end
end.
Definition pterm (G : facts) (x : piece) (top : bool) : sv :=
let '(b, f, l, d) := x in
let x1 := if f =? 0 then b else s_alu2 G ALU_SRL b (SLit (8 * f)) in
let x2 := if top then x1 else s_alu2 G ALU_AND x1 (SLit (Z.ones (8 * l))) in
if d =? 0 then x2 else s_alu2 G ALU_SLL x2 (SLit (8 * d)).
Fixpoint build (G : facts) (ps : list piece) : sv :=
match ps with
| [] => SLit 0
| x :: r => match r with [] => pterm G x true | _ => s_alu2 G ALU_OR (pterm G x false) (build G r) end
end.
Definition sym_merge (G : facts) (off n : Z) (cs : list chunk) : list chunk :=
match find_chunk cs off n with
| Some _ => []
| None =>
  if (1 <=? n) && (n <=? 8) then
    match walk cs off n 0 (Z.to_nat n) with
    | Some ps => [mkChunk off (CVal (Z.to_N n) (build G (coal ps)))]
    | None => []
    end
  else []
end.

(* ---------- soundness: split ---------- *)
Section s.
Variable segs : list Segment.

Lemma split_one_ok : forall E m base off n c, chunk_ok segs E m base c ->
  Forall (chunk_ok segs E m base) (split_one off n c).
Proof.
intros E m base off n c Hc. unfold split_one.
destruct c as [co cv]. cbn [c_val c_off] in *. destruct cv as [w v| | |]; try constructor.
destruct (negb (is_litv v) && (off <? co + Z.of_N w) && (co <? off + n)) eqn:Hin; [|constructor].
apply andb_prop in Hin as [Hin H2]. apply andb_prop in Hin as [_ H1]. apply Z.ltb_lt in H1. apply Z.ltb_lt in H2.
apply Forall_app. split.
- destruct (co <? off) eqn:Hl; [|constructor]. apply Z.ltb_lt in Hl. constructor; [|constructor].
  intros i Hi. unfold c_len, cv_len in Hi. cbn [c_val c_off] in Hi |- *. rewrite Z2N.id in Hi by lia.
  destruct (Hc i) as (bt & Hb & Hm); [unfold c_len, cv_len; cbn; lia|].
  cbn [cbyte c_val c_off] in Hb |- *. exists bt. split; [exact Hb | exact Hm].
- destruct (unshift (Z.of_N w) v) as [b k0] eqn:Hu. destruct (unshift_spec E v _ b k0 Hu ltac:(lia)) as [Hk0 Hby].
  destruct ((off + n <? co + Z.of_N w) && (k0 + (off + n - co) <? 8)) eqn:Hr; [|constructor].
  apply andb_prop in Hr as [Hr Hk]. apply Z.ltb_lt in Hr. apply Z.ltb_lt in Hk.
  constructor; [|constructor].
  intros i Hi. unfold c_len, cv_len in Hi. cbn [c_val c_off] in Hi |- *. rewrite Z2N.id in Hi by lia.
  destruct (Hc (off + n - co + i)) as (bt & Hb & Hm); [unfold c_len, cv_len; cbn; lia|].
  cbn [cbyte c_val c_off] in Hb |- *. exists bt. split.
  + rewrite byte_srl by lia. injection Hb as <-. f_equal. rewrite Hby by lia. f_equal. lia.
  + replace (base + (off + n) + i) with (base + co + (off + n - co + i)) by lia. exact Hm.
Qed.
Lemma sym_split_ok : forall E m base off n cs, Forall (chunk_ok segs E m base) cs ->
  Forall (chunk_ok segs E m base) (sym_split off n cs).
Proof.
intros E m base off n cs H. unfold sym_split. apply Forall_flat_map'. intros c Hc.
apply split_one_ok. rewrite Forall_forall in H. apply H. exact Hc.
Qed.

(* ---------- soundness: merge ---------- *)
Definition piece_ok (E : env) (m : word -> option byte) (base off : Z) (x : piece) : Prop :=
let '(b, f, l, d) := x in
forall j, 0 <= j < l -> mbyte segs m (base + off + d + j) = Some (byte_of_word (sv_denot E b) (f + j)).
Fixpoint chain (p n : Z) (ps : list piece) : Prop :=
match ps with
| [] => n <= p
| (b, f, l, d) :: r => d = p /\ 0 < l /\ p + l <= n /\ 0 <= f < 8 /\ chain (p + l) n r
end.

Lemma walk_spec : forall E m base cs off n fuel p ps, Forall (chunk_ok segs E m base) cs ->
  walk cs off n p fuel = Some ps -> chain p n ps /\ Forall (piece_ok E m base off) ps.
Proof.
intros E m base cs off n fuel. induction fuel as [|fuel IH]; intros p ps Hcs H; cbn [walk] in H.
- destruct (n <=? p) eqn:Hn; [|discriminate]. injection H as <-. apply Z.leb_le in Hn. split; [exact Hn|constructor].
- destruct (n <=? p) eqn:Hn; [injection H as <-; apply Z.leb_le in Hn; split; [exact Hn|constructor]|].
  apply Z.leb_gt in Hn.
  destruct (find_chunk cs (off + p) 1) as [c|] eqn:Hf; [|discriminate].
  apply find_chunk_sound in Hf as (Hin & Hc1 & Hc2).
  assert (Hok : chunk_ok segs E m base c) by (rewrite Forall_forall in Hcs; apply Hcs; exact Hin).
  set (l := Z.min (c_off c + c_len c) (off + n) - (off + p)) in *.
  assert (Hl : 0 < l /\ p + l <= n /\ off + p + l <= c_off c + c_len c) by (subst l; lia).
  destruct c as [co cv]. cbn [c_val c_off c_len] in *.
  destruct cv as [w v|len| |]; try discriminate H.
  + cbn [c_len cv_len c_val c_off] in H, Hc2, Hok, Hl. destruct (unshift (Z.of_N w) v) as [b k] eqn:Hu.
    destruct (unshift_spec E v _ b k Hu ltac:(lia)) as [Hk Hby].
    destruct (k + (off + p - co) <? 8) eqn:Hfb; [|discriminate]. apply Z.ltb_lt in Hfb.
    destruct (walk cs off n (p + l) fuel) as [r|] eqn:Hw; [|discriminate]. cbn in H. injection H as <-.
    destruct (IH (p + l) r Hcs Hw) as [Hch Hpo]. split.
    * cbn. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|exact Hch].
    * constructor; [|exact Hpo]. intros j Hj.
      destruct (Hok (off + p - co + j)) as (bt & Hb & Hm); [unfold c_len in *; cbn [c_val] in *; lia|].
      cbn [cbyte c_off] in Hb, Hm. injection Hb as <-.
      replace (base + off + p + j) with (base + co + (off + p - co + j)) by lia. rewrite Hm.
      f_equal. rewrite Hby by lia. f_equal. lia.
  + destruct (walk cs off n (p + l) fuel) as [r|] eqn:Hw; [|discriminate]. cbn in H. injection H as <-.
    destruct (IH (p + l) r Hcs Hw) as [Hch Hpo]. split.
    * cbn. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|exact Hch].
    * constructor; [|exact Hpo]. intros j Hj.
      destruct (Hok (off + p - co + j)) as (bt & Hb & Hm); [unfold c_len in *; cbn [c_val] in *; lia|].
      cbn [cbyte c_off] in Hb, Hm. injection Hb as <-.
      replace (base + off + p + j) with (base + co + (off + p - co + j)) by lia. rewrite Hm.
      f_equal. unfold byte_of_word. cbn [sv_denot]. rewrite Z_to_bv_unsigned. change (bv_wrap 64 0) with 0. rewrite Z.shiftr_0_l. reflexivity.
Qed.

Lemma coal_spec : forall E m base off ps p n, chain p n ps -> Forall (piece_ok E m base off) ps ->
  chain p n (coal ps) /\ Forall (piece_ok E m base off) (coal ps).
Proof.
intros E m base off ps. induction ps as [|[[[b f] l] d] r IH]; intros p n Hch Hok; cbn [coal]; [split; assumption|].
destruct Hch as (-> & Hl & Hpl & Hf & Hch). inversion Hok as [|? ? Hx Hr]; subst.
destruct (IH (p + l) n Hch Hr) as [Hch' Hok'].
destruct (coal r) as [|[[[b' f'] l'] d'] r'] eqn:Hc.
- split; [cbn; repeat split; try lia; exact Hch'|]. constructor; [exact Hx|constructor].
- destruct (joinable (b, f, l, p) (b', f', l', d')) eqn:Hj.
  + unfold joinable in Hj. apply andb_prop in Hj as [Hj H3]. apply andb_prop in Hj as [H1 H2].
    apply sv_eqb_eq in H1. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3. subst b' f' d'.
    destruct Hch' as (_ & Hl' & Hpl' & _ & Hch''). inversion Hok' as [|? ? Hy Hr'']; subst.
    cbn [join]. split.
    * cbn. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|].
      replace (p + (l + l')) with (p + l + l') by lia. exact Hch''.
    * constructor; [|exact Hr'']. intros j Hj.
      destruct (Z_lt_le_dec j l).
      -- apply Hx. lia.
      -- specialize (Hy (j - l) ltac:(lia)). replace (base + off + p + j) with (base + off + (p + l) + (j - l)) by lia.
         rewrite Hy. f_equal. f_equal. lia.
  + split.
    * cbn. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|]. exact Hch'.
    * constructor; [exact Hx | exact Hok'].
Qed.

Lemma U_s_alu2 : forall E G op a b, facts_ok E G -> U E (s_alu2 G op a b) = U E (SAlu op a b).
Proof. intros E G op a b HG. unfold U. rewrite s_alu2_sound by exact HG. reflexivity. Qed.
Lemma testbit_or2 : forall E G a b J, facts_ok E G -> 0 <= J ->
  Z.testbit (U E (s_alu2 G ALU_OR a b)) J = (J <? 64) && (Z.testbit (U E a) J || Z.testbit (U E b) J).
Proof.
intros E G a b J HG HJ. rewrite U_s_alu2 by exact HG. rewrite U_SAlu. cbn [zalu_raw]. rewrite testbit_zcanon by exact HJ.
rewrite Z.lor_spec. reflexivity.
Qed.
Lemma pterm_bits : forall E G b f l d top J, facts_ok E G -> 0 <= f < 8 -> 0 < l -> 0 <= d -> d + l <= 8 ->
  0 <= J < 64 ->
  Z.testbit (U E (pterm G (b, f, l, d) top)) J =
  if J <? 8 * d then false else if negb top && (8 * (d + l) <=? J) then false
  else Z.testbit (U E b) (J - 8 * d + 8 * f).
Proof.
intros E G b f l d top J HG Hf Hl Hd Hdl HJ. unfold pterm.
set (x1 := if f =? 0 then b else s_alu2 G ALU_SRL b (SLit (8 * f))).
set (x2 := if top then x1 else s_alu2 G ALU_AND x1 (SLit (Z.ones (8 * l)))).
assert (H1 : forall K, 0 <= K -> Z.testbit (U E x1) K = Z.testbit (U E b) (K + 8 * f)).
{ intros K HK. subst x1. destruct (f =? 0) eqn:Hf0.
  - apply Z.eqb_eq in Hf0. subst f. rewrite Z.mul_0_r, Z.add_0_r. reflexivity.
  - rewrite U_s_alu2 by exact HG.
    rewrite U_srl_lit by lia. rewrite Z.shiftr_spec by lia. reflexivity. }
assert (H2 : forall K, 0 <= K -> Z.testbit (U E x2) K =
  if negb top && (8 * l <=? K) then false else Z.testbit (U E b) (K + 8 * f)).
{ intros K HK. subst x2. destruct top; cbn [negb andb]; [apply H1; exact HK|].
  rewrite U_s_alu2 by exact HG.
  rewrite U_SAlu, U_SLit. cbn [zalu_raw]. rewrite testbit_zcanon by exact HK. rewrite Z.land_spec.
  rewrite (zcanon_id (Z.ones (8 * l))).
  2:{ rewrite Z.ones_equiv. unfold M64. split; [|apply Z.lt_pred_le; apply Z.pow_le_mono_r; lia].
      apply Z.lt_le_pred. apply Z.pow_pos_nonneg; lia. }
  destruct (8 * l <=? K) eqn:HK8.
  - apply Z.leb_le in HK8. rewrite testbit_ones_false by lia. rewrite !andb_false_r. reflexivity.
  - apply Z.leb_gt in HK8. rewrite testbit_ones_true by lia. rewrite andb_true_r.
    destruct (K <? 64) eqn:H64; [apply H1; exact HK|].
    apply Z.ltb_ge in H64. lia. }
destruct (d =? 0) eqn:Hd0.
- apply Z.eqb_eq in Hd0. subst d. rewrite Z.mul_0_r, Z.add_0_l, Z.sub_0_r.
  destruct (J <? 0) eqn:HJ0; [apply Z.ltb_lt in HJ0; lia|]. rewrite H2 by lia. reflexivity.
- rewrite U_s_alu2 by exact HG.
  rewrite U_SAlu, U_SLit. cbn [zalu_raw]. rewrite testbit_zcanon by lia.
  replace (J <? 64) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
  rewrite (zcanon_id (8 * d)) by (unfold M64; lia).
  replace (Z.land (8 * d) 63) with (8 * d).
  2:{ change 63 with (Z.ones 6). rewrite Z.land_ones by lia. rewrite Z.mod_small by (cbn; lia). reflexivity. }
  rewrite Z.shiftl_spec by lia.
  destruct (J <? 8 * d) eqn:HJd.
  + apply Z.ltb_lt in HJd. apply Z.testbit_neg_r. lia.
  + apply Z.ltb_ge in HJd. rewrite H2 by lia.
    replace (8 * l <=? J - 8 * d) with (8 * (d + l) <=? J).
    2:{ destruct (8 * (d + l) <=? J) eqn:Ha; destruct (8 * l <=? J - 8 * d) eqn:Hb; try reflexivity;
        rewrite ?Z.leb_le, ?Z.leb_gt in Ha, Hb; lia. }
    reflexivity.
Qed.

Lemma build_spec : forall E G n ps p, facts_ok E G -> n <= 8 -> 0 <= p -> chain p n ps ->
  (forall J, 0 <= J < 8 * p -> Z.testbit (U E (build G ps)) J = false) /\
  (forall i, p <= i < n -> exists b f l d, In (b, f, l, d) ps /\ 0 <= f /\ d <= i < d + l /\
     forall t, 0 <= t < 8 -> Z.testbit (U E (build G ps)) (8 * i + t) = Z.testbit (U E b) (8 * (f + (i - d)) + t)).
Proof.
intros E G n ps. induction ps as [|[[[b f] l] d] r IH]; intros p HG Hn Hp Hch.
- cbn [build chain] in *. split.
  + intros J HJ. rewrite U_SLit. cbn. apply Z.bits_0.
  + intros i Hi. lia.
- destruct Hch as (-> & Hl & Hpl & Hf & Hch).
  destruct (IH (p + l) HG Hn ltac:(lia) Hch) as [IHa IHb].
  destruct r as [|y r'].
  + cbn [chain] in Hch. cbn [build]. split.
    * intros J HJ. rewrite pterm_bits by (auto; lia). replace (J <? 8 * p) with true by (symmetry; apply Z.ltb_lt; lia).
      reflexivity.
    * intros i Hi. exists b, f, l, p. split; [left; reflexivity|]. split; [lia|]. split; [lia|].
      intros t Ht. rewrite pterm_bits by (auto; lia).
      replace (8 * i + t <? 8 * p) with false by (symmetry; apply Z.ltb_ge; lia). cbn [negb andb].
      f_equal. lia.
  + change (build G ((b, f, l, p) :: y :: r')) with (s_alu2 G ALU_OR (pterm G (b, f, l, p) false) (build G (y :: r'))).
    split.
    * intros J HJ. rewrite testbit_or2 by (auto; lia). rewrite pterm_bits by (auto; lia).
      replace (J <? 8 * p) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite IHa by lia. apply andb_false_r.
    * intros i Hi. destruct (Z_lt_le_dec i (p + l)).
      -- exists b, f, l, p. split; [left; reflexivity|]. split; [lia|]. split; [lia|].
         intros t Ht. rewrite testbit_or2 by (auto; lia). rewrite pterm_bits by (auto; lia).
         replace (8 * i + t <? 8 * p) with false by (symmetry; apply Z.ltb_ge; lia).
         replace (8 * (p + l) <=? 8 * i + t) with false by (symmetry; apply Z.leb_gt; lia).
         cbn [negb andb]. rewrite IHa by lia. rewrite orb_false_r.
         replace (8 * i + t <? 64) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb]. f_equal. lia.
      -- destruct (IHb i ltac:(lia)) as (b' & f' & l' & d' & Hin & Hf' & Hd' & Hbit).
         exists b', f', l', d'. split; [right; exact Hin|]. split; [exact Hf'|]. split; [exact Hd'|].
         intros t Ht. rewrite testbit_or2 by (auto; lia). rewrite pterm_bits by (auto; lia).
         replace (8 * i + t <? 8 * p) with false by (symmetry; apply Z.ltb_ge; lia).
         replace (8 * (p + l) <=? 8 * i + t) with true by (symmetry; apply Z.leb_le; lia).
         cbn [negb andb orb]. rewrite Hbit by exact Ht.
         replace (8 * i + t <? 64) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Lemma sym_merge_ok : forall E m base G off n cs, facts_ok E G -> Forall (chunk_ok segs E m base) cs ->
  Forall (chunk_ok segs E m base) (sym_merge G off n cs).
Proof.
intros E m base G off n cs HG Hcs. unfold sym_merge.
destruct (find_chunk cs off n); [constructor|].
destruct ((1 <=? n) && (n <=? 8)) eqn:Hn; [|constructor].
apply andb_prop in Hn as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
destruct (walk cs off n 0 (Z.to_nat n)) as [ps|] eqn:Hw; [|constructor].
destruct (walk_spec E m base cs off n _ 0 ps Hcs Hw) as [Hch Hok].
destruct (coal_spec E m base off ps 0 n Hch Hok) as [Hch' Hok'].
destruct (build_spec E G n (coal ps) 0 HG H2 ltac:(lia) Hch') as [_ Hb].
constructor; [|constructor].
intros i Hi. unfold c_len, cv_len in Hi. cbn [c_val c_off] in Hi |- *. rewrite Z2N.id in Hi by lia.
destruct (Hb i ltac:(lia)) as (b & f & l & d & Hin & Hf & Hd & Hbit).
rewrite Forall_forall in Hok'. specialize (Hok' _ Hin). cbn [piece_ok] in Hok'.
pose proof (Hok' (i - d) ltac:(lia)) as Hm.
cbn [cbyte]. eexists. split; [reflexivity|].
replace (base + off + i) with (base + off + d + (i - d)) by lia. rewrite Hm. f_equal.
symmetry. apply byte_eq_bits; [lia|lia|].
intros t Ht. apply Hbit. exact Ht.
Qed.
End s.

(* ---------- the memory rewrite ---------- *)
Definition new_chunksS (G : facts) (a : macc) (r : region) : list chunk :=
match a with
| MNone => []
| MStore b off n => if hits b off n r then sym_split off n (r_chunks r) else []
| MLoad b off n => if hits b off n r then sym_merge G off n (r_chunks r) else []
end.
Definition mem_sym (G : facts) (a : macc) (rs : smem) : smem := map (fun r => add_chunks r (new_chunksS G a r)) rs.

Section m.
Variable segs : list Segment.
Lemma new_chunksS_ok : forall E m G a r, facts_ok E G ->
  Forall (chunk_ok segs E m (base_val E (r_base r))) (r_chunks r) ->
  Forall (chunk_ok segs E m (base_val E (r_base r))) (new_chunksS G a r).
Proof.
intros E m G a r HG H. destruct a as [|b off n|b off n]; cbn [new_chunksS]; [constructor| |];
destruct (hits b off n r); try constructor.
- apply sym_split_ok. exact H.
- apply sym_merge_ok; assumption.
Qed.
Theorem mem_sym_ok : forall E m G a rs, facts_ok E G -> mem_ok segs E m rs -> mem_ok segs E m (mem_sym G a rs).
Proof.
intros E m G a rs HG (Hwf & Hok & Hpd). unfold mem_sym. split; [|split].
- clear Hok Hpd. induction rs as [|r rs IH]; cbn in *; [reflexivity|].
  apply andb_prop in Hwf as [H1 H2]. rewrite region_wf_add by exact H1. apply IH. exact H2.
- apply Forall_map. eapply Forall_impl; [|exact Hok]. intros r Hr. apply add_chunks_ok; [exact Hr|].
  apply new_chunksS_ok; [exact HG|]. destruct Hr as (_ & _ & _ & Hc). exact Hc.
- eapply pairwise_disjoint_extents; [|exact Hpd]. rewrite map_map. apply map_ext. reflexivity.
Qed.
Theorem mem_sym_skeleton : forall G a rs, skeleton (mem_sym G a rs) = skeleton rs.
Proof. intros G a rs. unfold skeleton, mem_sym. rewrite map_map. apply map_ext. reflexivity. Qed.

Context {fx : FPState}.
Variable tbl : ctable.
Definition sym_ss (ss : sstate) : sstate :=
mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss) (mem_sym (ss_facts ss) (acc_of tbl ss) (ss_mem ss)) (ss_resv ss) (ss_facts ss).
Lemma st_okF_sym : forall E ss ms, st_okF segs E ss ms -> st_okF segs E (sym_ss ss) ms.
Proof.
intros E ss ms (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7
  (conj (mem_sym_ok E (ms_mem ms) (ss_facts ss) (acc_of tbl ss) (ss_mem ss) A9 A8) A9)))))))).
Qed.
Lemma sym_ss_skeleton : forall ss, skeleton (ss_mem (sym_ss ss)) = skeleton (ss_mem ss).
Proof. intros ss. apply mem_sym_skeleton. Qed.
(* whether the rewrite added a chunk (for reporting only) *)
Definition sym_fired (ss : sstate) : bool :=
let a := acc_of tbl ss in
existsb (fun r => negb (Nat.eqb (length (List.filter (chunk_inside r) (new_chunksS (ss_facts ss) a r))) 0)) (ss_mem ss).
End m.
Print Assumptions st_okF_sym.
