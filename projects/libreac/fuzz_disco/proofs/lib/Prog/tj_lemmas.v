From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Lib Require Import PropExec MState Mem Exec Frame Cells Step Tac Arr Bytes ZBridge FP Image.
From OSSVerify.Proofs.libreac.fuzz_disco.lib Require Import Img0.
From OSSVerify.Proofs.libreac.fuzz_disco.lib Require MemNorm.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Prog Require Import printf_facts_c snprintf_c snprintf_stk_c.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Prog Require Import disco_box_name_model reac_box_name_c.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Prog Require Import disco_table_c disco_table disco_json_text.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Prog Require Import reac_disco_table_json_c.
Import ListNotations.
Open Scope Z_scope.

Definition KDv : Z := 4835703278458516699.

Lemma tj_quot : forall x, 0 <= x < 2^64 -> x * KDv / 2^64 / 2^18 = x / 1000000.
Proof.
  intros x Hx. unfold KDv. rewrite Z.div_div by lia.
  change (2^64 * 2^18) with 4835703278458516698824704.
  pose proof (Z.div_mod x 1000000 ltac:(lia)) as Hd. pose proof (Z.mod_pos_bound x 1000000 ltac:(lia)) as Hm.
  set (q := x / 1000000) in *. set (r := x mod 1000000) in *.
  symmetry. apply Z.div_unique with (r := x * 4835703278458516699 - q * 4835703278458516698824704); [left|ring].
  split; lia.
Qed.

Lemma tj_quot_mach : forall x, 0 <= x < 2^64 ->
  Z.shiftr (bv_unsigned (Z_to_bv 64 (Z.shiftr (x * KDv) 64))) 18 = x / 1000000.
Proof.
  intros x Hx. rewrite !Z.shiftr_div_pow2 by lia.
  assert (B : 0 <= x * KDv / 2^64 < 2^64).
  { unfold KDv. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
  rewrite unsigned_lit by exact B. apply tj_quot. exact Hx.
Qed.

Lemma dec_aux_pf : forall f x acc, 1 <= x < 10 ^ Z.of_nat f -> dec_aux (S f) x acc = pf_digits f x acc.
Proof.
  induction f as [|f IH]; intros x acc Hx; [cbn in Hx; lia|].
  change (dec_aux (S (S f)) x acc) with (if x =? 0 then acc else dec_aux (S f) (x / 10) ((48 + x mod 10) :: acc)).
  change (pf_digits (S f) x acc) with (if x <? 10 then (48 + x) :: acc else pf_digits f (x / 10) ((48 + x mod 10) :: acc)).
  replace (x =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (Z.ltb_spec x 10) as [L|L].
  - rewrite Z.div_small by lia. rewrite Z.mod_small by lia. reflexivity.
  - cbv beta iota. apply IH. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hx by lia. split.
    + apply Z.div_le_lower_bound; lia.
    + apply Z.div_lt_upper_bound; lia.
Qed.

Lemma pf_digits_fuel : forall f x acc, 0 <= x < 10 ^ Z.of_nat (S f) -> pf_digits (S f) x acc = pf_digits (S (S f)) x acc.
Proof.
  induction f as [|f IH]; intros x acc Hx.
  - cbn in Hx. cbn [pf_digits]. replace (x <? 10) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - change (pf_digits (S (S f)) x acc) with (if x <? 10 then (48 + x) :: acc else pf_digits (S f) (x / 10) ((48 + x mod 10) :: acc)).
    change (pf_digits (S (S (S f))) x acc)
      with (if x <? 10 then (48 + x) :: acc else pf_digits (S (S f)) (x / 10) ((48 + x mod 10) :: acc)).
    destruct (Z.ltb_spec x 10) as [L|L]; [reflexivity|].
    cbv beta iota. apply IH. rewrite (Nat2Z.inj_succ (S f)), Z.pow_succ_r in Hx by lia. split.
    + apply Z.div_pos; lia.
    + apply Z.div_lt_upper_bound; lia.
Qed.

Lemma pf_digits_mono : forall k f x acc, 0 <= x < 10 ^ Z.of_nat (S f) ->
  pf_digits (S f) x acc = pf_digits (k + S f) x acc.
Proof.
  induction k as [|k IH]; intros f x acc Hx; [reflexivity|].
  rewrite (IH f x acc Hx).
  assert (E1 : (S k + S f)%nat = S (S (k + f))) by lia. assert (E2 : (k + S f)%nat = S (k + f)) by lia.
  rewrite E1, E2. apply pf_digits_fuel.
  split; [lia|]. apply Z.lt_le_trans with (10 ^ Z.of_nat (S f)); [lia|].
  apply Z.pow_le_mono_r; lia.
Qed.

Lemma dec_udec : forall u, 0 <= u < 10 ^ 19 -> dec u = pf_udec u.
Proof.
  intros u Hu. unfold dec, pf_udec. destruct (Z.eqb_spec u 0) as [->|N]; [reflexivity|].
  change 20%nat with (S 19). rewrite dec_aux_pf by (cbn; lia).
  apply (pf_digits_fuel 18). cbn. lia.
Qed.

Lemma dec_pfdec : forall v, 0 <= v < 10 ^ 10 -> dec v = pf_dec v.
Proof.
  intros v Hv. unfold dec, pf_dec. destruct (Z.ltb_spec v 0) as [L|L]; [lia|]. cbv beta iota.
  destruct (Z.eqb_spec v 0) as [->|N]; [reflexivity|].
  change 20%nat with (S 19). rewrite dec_aux_pf by (cbn; lia).
  symmetry. apply (pf_digits_mono 8 10). cbn. lia.
Qed.

Lemma pf_hex2_hex2 : forall v, 0 <= v < 256 -> pf_hex2 v = hex2 v.
Proof.
  intros v Hv.
  assert (A : forallb (fun k => if list_eq_dec Z.eq_dec (pf_hex2 (Z.of_nat k)) (hex2 (Z.of_nat k)) then true else false)
                (seq 0 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in A. specialize (A (Z.to_nat v) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in A by lia. destruct (list_eq_dec Z.eq_dec _ _); [assumption | discriminate].
Qed.

Lemma tj_resv : map (fun s => (bv_unsigned (fst s), bv_unsigned (snd s))) (segments_reserved rsegs) =
  [(65536, 8192); (73728, 53248); (126976, 4096); (131072, 204800)].
Proof. vm_compute. reflexivity. Qed.

Lemma img_free_res : forall D n lo len, pf_img_free D n -> 0 < n -> 0 < len ->
  In (lo, len) (map (fun s => (bv_unsigned (fst s), bv_unsigned (snd s))) (segments_reserved rsegs)) ->
  D + n <= lo \/ lo + len <= D.
Proof.
  intros D n lo len H Hn Hl Hin. apply in_map_iff in Hin. destruct Hin as [s [E Hs]].
  injection E as E1 E2.
  destruct (Z.leb_spec (D + n) lo) as [A|A]; [left; lia|].
  destruct (Z.leb_spec (lo + len) D) as [B|B]; [right; lia|].
  exfalso. apply (H (Z.max D lo - D) ltac:(lia) s Hs). rewrite E1, E2. lia.
Qed.

Ltac resv_in := rewrite tj_resv; cbn [In]; repeat first [left; reflexivity | right].

Lemma img_free_out : forall D n, pf_img_free D n -> 0 < n -> D + n <= 0x10000 \/ 0x52000 <= D.
Proof.
  intros D n H Hn.
  pose proof (img_free_res D n 65536 8192 H Hn ltac:(lia) ltac:(resv_in)).
  pose proof (img_free_res D n 73728 53248 H Hn ltac:(lia) ltac:(resv_in)).
  pose proof (img_free_res D n 126976 4096 H Hn ltac:(lia) ltac:(resv_in)).
  pose proof (img_free_res D n 131072 204800 H Hn ltac:(lia) ltac:(resv_in)).
  lia.
Qed.

Lemma img_free_sub : forall D n k n', pf_img_free D n -> 0 <= k -> k + n' <= n -> pf_img_free (D + k) n'.
Proof. intros D n k n' H Hk Hn i Hi s Hs. replace (D + k + i) with (D + (k + i)) by lia. apply H; [lia | exact Hs]. Qed.

Lemma rw_cells_app : forall m A c1 c2,
  rw_cells rsegs m A (c1 ++ c2) <-> rw_cells rsegs m A c1 /\ rw_cells rsegs m (A + Z.of_nat (cells_size c1)) c2.
Proof.
  intros m A c1 c2. unfold rw_cells, cells_at, wr_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split.
  - intros [[[W1 W2] [B1 B2]] (Ha & Hl & Hw)].
    rewrite cells_bytes_length in B2 by exact W1.
    split; split; try (split; assumption).
    + split; [lia|]. split; [lia|]. intros i Hi. apply Hw. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size c1) + i) with (A + (Z.of_nat (cells_size c1) + i)) by lia. apply Hw. lia.
  - intros [[[W1 B1] (Ha1 & Hl1 & Hw1)] [[W2 B2] (Ha2 & Hl2 & Hw2)]].
    rewrite cells_bytes_length by exact W1.
    split; [split; [split; assumption | split; assumption]|].
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.ltb_spec i (Z.of_nat (cells_size c1))).
    + apply Hw1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size c1) + (i - Z.of_nat (cells_size c1))) by lia. apply Hw2. lia.
Qed.

Lemma bytes_at_mrd : forall m A bs x, bytes_at rsegs m A bs -> A <= x < A + Z.of_nat (length bs) ->
  exists b, mrd rsegs m (wa x) = Some b.
Proof.
  intros m A bs x (Ha & Hl & H) Hx.
  replace x with (A + Z.of_nat (Z.to_nat (x - A))) by lia. rewrite H by lia.
  destruct (nth_error bs (Z.to_nat (x - A))) eqn:E; [eexists; reflexivity|].
  apply nth_error_None in E. lia.
Qed.

Lemma stk_tr : forall W m m' lo hi, stk rsegs m lo hi -> munch W m m' -> wmono rsegs m m' ->
  (forall x, lo <= x < hi -> outside W x \/ exists b, mrd rsegs m' (wa x) = Some b) -> stk rsegs m' lo hi.
Proof.
  intros W m m' lo hi (H1 & H2 & H) Hm Hw Hc. split; [lia|]. split; [lia|].
  intros a Ha. destruct (H a Ha) as [Hwa (b & Hb)]. split; [apply Hw; exact Hwa|].
  destruct (Hc a Ha) as [Ho | Hb'].
  - exists b. unfold mrd in *. rewrite Hm; [exact Hb|]. rewrite wa_unsigned by lia. exact Ho.
  - exact Hb'.
Qed.

Lemma stk_cb : forall m A n, stk rsegs m A (A + Z.of_nat n) -> exists j, rw_cells rsegs m A [CB n j].
Proof.
  intros m A n H. pose proof H as (H1 & _ & _).
  destruct (stk_carve rsegs m A (A + Z.of_nat n) n H ltac:(lia)) as [_ (j & J)].
  exists j. replace (A + Z.of_nat n - Z.of_nat n) with A in J by lia. exact J.
Qed.

Lemma pf_bytes_app : forall a b, pf_bytes (a ++ b) = pf_bytes a ++ pf_bytes b.
Proof. intros. unfold pf_bytes. apply map_app. Qed.

Lemma length_pf_bytes : forall a, length (pf_bytes a) = length a.
Proof. intros. unfold pf_bytes. apply length_map. Qed.

Lemma objs_text_app : forall tok now A B i,
  objs_text tok now i (A ++ B) = objs_text tok now i A ++ objs_text tok now (i + length A) B.
Proof.
  intros tok now A. induction A as [|e A IH]; intros B i; cbn [app objs_text length].
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH, app_assoc. replace (S i + length A)%nat with (i + S (length A))%nat by lia. reflexivity.
Qed.

Definition tj_rest (T : list byte) (now i : Z) : list Z :=
  objs_text box_tok now (Z.to_nat i) (map (fun k => tj_entry T (Z.of_nat k)) (seq (Z.to_nat i) (Z.to_nat (n_of T - i))))
  ++ [93].

Lemma tj_rest_0 : forall T now, tj_text T now = [91] ++ tj_rest T now 0.
Proof.
  intros T now. unfold tj_text, table_json_text, tj_entries, tj_rest.
  rewrite Z.sub_0_r. reflexivity.
Qed.

Lemma tj_rest_step : forall T now i, 0 <= i < n_of T ->
  tj_rest T now i = obj_text box_tok now (Z.to_nat i) (tj_entry T i) ++ tj_rest T now (i + 1).
Proof.
  intros T now i Hi. unfold tj_rest.
  replace (Z.to_nat (n_of T - i)) with (S (Z.to_nat (n_of T - (i + 1)))) by lia.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  cbn [seq map objs_text]. rewrite Z2Nat.id by lia. rewrite app_assoc. reflexivity.
Qed.

Lemma tj_rest_end : forall T now, 0 <= n_of T -> tj_rest T now (n_of T) = [93].
Proof. intros T now H. unfold tj_rest. rewrite Z.sub_diag. reflexivity. Qed.

Lemma ld_val : forall bs, length bs = 8%nat -> bv_extract 0 64 (le_bytes_to_word bs) = Z_to_bv 64 (bytes_le_to_Z bs).
Proof.
  intros bs L. apply bv_eq. rewrite extract_low_mod by lia. unfold le_bytes_to_word.
  pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 (bytes_le_to_Z bs))) as H. unfold bv_modulus in H.
  change (Z.of_N 64) with 64. rewrite Z.mod_small by lia. reflexivity.
Qed.

Ltac img := apply ro_bytes_at; [assumption | lia | cbn; lia | apply ro_bytes_b_sound; vm_compute; reflexivity].
Ltac fp_tac := unfold sub_fp; let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; cbn [outside] in *;
  repeat split; try exact I; lia.
Ltac dj_tac := cbn [disjoint_from]; repeat split; try exact I; lia.

Lemma task_mem_munch : forall W m m', MemNorm.task_mem rsegs m -> munch W m m' ->
  (forall a : word, ~ outside W (bv_unsigned a) -> wview rsegs m a <> None) -> MemNorm.task_mem rsegs m'.
Proof.
  intros W m m' TK MU HW a b E. destruct (m a) as [b0|] eqn:E0; [exact (TK a b0 E0)|].
  assert (HI : ~ outside W (bv_unsigned a)) by (intros Ho; rewrite (MU a Ho), E0 in E; discriminate).
  pose proof (HW a HI) as W0. unfold wview in W0. rewrite E0 in W0.
  destruct (find_segment rsegs (bv_unsigned a) 1) eqn:EF; [left; discriminate|].
  exfalso. apply W0. reflexivity.
Qed.

Lemma dec_aux_len : forall f v acc, (length (dec_aux f v acc) <= f + length acc)%nat.
Proof.
  induction f as [|f IH]; intros v acc; cbn [dec_aux]; [lia|]. destruct (v =? 0); [lia|].
  specialize (IH (v / 10) ((48 + v mod 10) :: acc)). cbn [length] in IH. lia.
Qed.

Lemma dec_len : forall v, (length (dec v) <= 20)%nat.
Proof.
  intros v. unfold dec. destruct (v =? 0); [cbn; lia|]. pose proof (dec_aux_len 20 v []) as H. cbn [length] in H. lia.
Qed.

Lemma tj_box_ok : forall f a b, bn_ret f [] a b = 0 ->
  bn_ok a = true /\ bn_ok b = true /\ (a =? 0) && (b =? 0) = false.
Proof.
  intros f a b H. unfold bn_ret in H.
  destruct (bn_ok a && bn_ok b && negb ((a =? 0) && (b =? 0)) && _) eqn:E; [|discriminate].
  apply andb_prop in E as [E _]. apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
  apply negb_true_iff in E3. auto.
Qed.

Lemma tj_accept : forall f a b A1 A2 A3, bn_ret f [] a b = 0 -> A1 <> 0 -> A2 <> 0 -> A3 <> 0 ->
  bn_accept f [] a b A1 24 A2 24 A3 48 = true.
Proof.
  intros f a b A1 A2 A3 H N1 N2 N3. destruct (tj_box_ok f a b H) as (Ea & Eb & Ez).
  destruct (bn_c17 f a b Ea Eb Ez) as (_ & L1 & L2 & L3 & _). cbv zeta in *.
  unfold bn_accept, bn_args_ok.
  repeat (apply andb_true_iff; split);
    first [ assumption | reflexivity | apply negb_true_iff; first [assumption | apply Z.eqb_neq; lia]
          | apply Z.eqb_eq; exact H | apply Z.ltb_lt; lia ].
Qed.

Lemma tj_reject : forall f a b A1 n1 A2 n2 A3 n3, bn_ret f [] a b <> 0 ->
  bn_accept f [] a b A1 n1 A2 n2 A3 n3 = false.
Proof.
  intros f a b A1 n1 A2 n2 A3 n3 H. unfold bn_accept.
  rewrite (proj2 (Z.eqb_neq _ _) H). rewrite andb_false_r. reflexivity.
Qed.

Lemma rwc_stk : forall m A n j, rw_cells rsegs m A [CB n j] -> stk rsegs m A (A + Z.of_nat n).
Proof.
  intros m A n j [[[Lj _] B] (H1 & H2 & HW)]. cbn [cells_size csize cells_bytes cbytes] in *.
  rewrite app_nil_r in B. rewrite Nat.add_0_r in *.
  split; [lia|]. split; [lia|]. intros a Ha. split.
  - replace a with (A + (a - A)) by lia. apply HW. lia.
  - eapply bytes_at_mrd; [exact B|]. rewrite Lj. lia.
Qed.

Lemma stk_sub : forall m a b a' b', stk rsegs m a b -> a <= a' -> a' <= b' -> b' <= b -> stk rsegs m a' b'.
Proof.
  intros m a b a' b' (H1 & H2 & H) X1 X2 X3. split; [lia|]. split; [lia|]. intros x Hx. apply H. lia.
Qed.

Lemma tj_c8c8 : forall m A w0 w1 cs, rw_cells rsegs m A (C8 w0 :: C8 w1 :: cs) -> bytes_at rsegs m A (le8 w0 ++ le8 w1).
Proof.
  intros m A w0 w1 cs [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_assoc in B.
  apply bytes_at_app in B. exact (proj1 B).
Qed.

Lemma rwc_cb : forall m A n j, rw_cells rsegs m A [CB n j] -> length j = n /\ bytes_at rsegs m A j.
Proof. intros m A n j [[[Lj _] B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. split; assumption. Qed.

Lemma tok_rng : forall l, Forall (fun c => bn_tok_char c = true) l -> Forall (fun c => 0 < c < 256) l.
Proof.
  intros l H. eapply Forall_impl; [|exact H]. intros c Hc. unfold bn_tok_char in Hc.
  repeat (apply orb_true_iff in Hc; destruct Hc as [Hc|Hc]); repeat (apply andb_true_iff in Hc; destruct Hc as [? Hc]);
    rewrite ?Z.leb_le, ?Z.eqb_eq in *; lia.
Qed.

(* The walk of reac_disco_table_json over the binary, and its result tj_main, are in tj_walk.v. tj_P1_eq stands here under the walk's whole list of
   hypotheses. *)
Section TJ.
Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F0 : bvmap 5 word) (m0 : word -> option byte)
  (lo S t now buf cap : Z) (T : list byte) (canary : word).

Hypothesis Rlo : 0x51d38 <= lo.
Hypothesis RK : lo + 6224 <= S.
Hypothesis RS63 : S < 2^63.
Hypothesis RS16 : S mod 16 = 0.
Hypothesis Rt : 0 < t < 2^64.
Hypothesis Rt8 : t mod 8 = 0.
Hypothesis RtS : t + 400 <= lo \/ S <= t.
Hypothesis Rnow : 0 <= now < 2^64.
Hypothesis Rbuf : 0 <= buf < 2^64.
Hypothesis Rcap : 0 <= cap < 2^31.
Hypothesis LT : length T = 400%nat.
Hypothesis TOK : disco_table_c.table_ok T.
Hypothesis TK0 : MemNorm.task_mem rsegs m0.
Hypothesis Rcap3 : 3 <= cap.
Hypothesis Rb0 : 0 < buf.
Hypothesis Rbl : buf + cap <= lo \/ S <= buf.
Hypothesis Rbt : buf + cap <= t \/ t + 400 <= buf.
Hypothesis Rbi : pf_img_free buf cap.
Hypothesis Rbo : buf + cap <= 0x10000 \/ 0x52000 <= buf.
Hypothesis Rb64 : buf + cap <= 2^64.
Hypothesis ST0 : stk rsegs m0 lo S.
Hypothesis SB0 : stk rsegs m0 buf (buf + cap).
Hypothesis SNP : snprintf_contract.
Hypothesis SNK : snprintf_stk_contract.
Hypothesis BOX : reac_box_name_contract.

Lemma tj_nth_mac : forall i k, 0 <= i < 8 -> (k < 6)%nat ->
  nth k (map bv_unsigned (mac_of T i)) 0 = u_at T (48 * i + Z.of_nat k) 1.
Proof.
  intros i k Hi Hk. unfold mac_of, u_at, sub.
  assert (LL : (k < length (skipn (Z.to_nat (48 * i)) T))%nat) by (rewrite length_skipn, LT; lia).
  destruct (nth_error (skipn (Z.to_nat (48 * i)) T) k) as [b|] eqn:E; [|apply nth_error_None in E; lia].
  replace (Z.to_nat (48 * i + Z.of_nat k)) with (k + Z.to_nat (48 * i))%nat by lia.
  rewrite <- skipn_skipn. rewrite <- (firstn_skipn_step _ k 0 b E). cbn [firstn].
  cbn [bytes_le_to_Z]. rewrite Z.shiftl_0_l, Z.lor_0_r.
  apply nth_error_nth. rewrite nth_error_map, nth_firstn by lia. rewrite E. reflexivity.
Qed.

Lemma tj_P1_eq : forall i, 0 <= i < 8 ->
  P1 (Z.to_nat i) (tj_entry T i) = (if Nat.eqb (Z.to_nat i) 0 then [] else [44]) ++ [123; 34; 109; 97; 99; 34; 58; 34] ++
    hex2 (u_at T (48 * i + 0) 1) ++ [58] ++ hex2 (u_at T (48 * i + 1) 1) ++ [58] ++ hex2 (u_at T (48 * i + 2) 1) ++ [58] ++
    hex2 (u_at T (48 * i + 3) 1) ++ [58] ++ hex2 (u_at T (48 * i + 4) 1) ++ [58] ++ hex2 (u_at T (48 * i + 5) 1) ++ [34].
Proof.
  intros i Hi. unfold P1, key, qstr, mac_text, k_mac. cbn [e_mac tj_entry].
  rewrite !(tj_nth_mac i) by lia. reflexivity.
Qed.

End TJ.
