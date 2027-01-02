(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure.v, SHA-256
   8b8dfab1a19645e80a12aa98646d61ff558ab778e5551b0849052ba746152609 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_w7d.v, SHA-256
   5eb367833a7b05c7fe677b5a6d00e89cf8a5585e8280bbe21b63776cd638c12c and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_head.v, SHA-256
   ed03af90df13ac7682e6edb75d5afb76a8d73f4b19f975825c129fda40640f09 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_entry.v, SHA-256
   3249ab4f3e0513d3ae5e0b969d3d325989e0a92ce3feb6b79195a26460f36789; 4 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_entryAnd3More.v, SHA-256
   1dfc05483d81857d63b833e8fb736aa6f05b9cf5ba034b391e70248352835842; with the module paths of this target; the room for
   the output may be 0 bytes, since this harness can pass that length. *)
(* 4 modules, each named after the file that it was; other files name them InfPure_entryAnd3More.<module>: InfPure,
   InfPure_w7d, InfPure_head, InfPure_entry. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.

Module InfPure.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Ltac lia_std := lia.
Ltac icx_cbn := cbn [c_u c_p c_q c_n c_ob c_osz c_w c_cin0 c_cout0 c_W0 c_K c_zc
                     t_mode t_last t_flags t_cin t_cout t_hold t_bits t_out t_ret t_length t_offset t_extra
                     t_lc t_dc t_lb t_db t_ncode t_nlen t_ndist t_shave t_nx t_whave t_wnext] in *.
Ltac destr_conj H :=
  lazymatch type of H with
  | _ /\ _ => let H1 := fresh "F" in destruct H as [H1 H]; destr_conj H1; destr_conj H
  | _ => idtac
  end.
Ltac split_conj := repeat match goal with |- _ /\ _ => split end.

Ltac mode_consts :=
  cbv [reach codes_liveP HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
       TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC] in *.
Ltac mode_solve Mf tac :=
  split_conj;
  first [ right; lia_std
        | intros X; exfalso; lia_std
        | intros Hf; exfalso; destruct (Mf Hf) as [Hx _]; lia_std
        | tac ].
End InfPure.

Module InfPure_w7d.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Ltac zcases x lo hi :=
  let rec go k :=
    lazymatch eval cbv in (Z.leb k hi) with
    | true => let E := fresh "E" in destruct (Z.eq_dec x k) as [E|E]; [subst x | let k' := eval cbv in (k + 1) in go k']
    | false => exfalso; lia
    end in go lo.

Lemma op_land15 : forall op, 16 <= op <= 29 -> Z.land op 15 = op - 16.
Proof. intros op H. zcases op 16 29; reflexivity. Qed.

Lemma term_dists : forall mb e, term_ok DISTS mb e = true ->
  1 <= code_bits e <= mb /\
  ((16 <= code_op e <= 29 /\ 1 <= code_val e /\ code_val e + 2 ^ (code_op e - 16) - 1 <= 32768) \/ Z.land (code_op e) 64 <> 0).
Proof.
  intros mb e H. pose proof (term_ok_bits _ _ _ H) as HB. split; [exact HB|].
  unfold term_ok in H. apply andb_prop in H as [_ H]. apply orb_prop in H as [H|H].
  - left. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.leb_le in H3. apply Z.leb_le in H4.
    rewrite Z.shiftl_1_l in H4. lia.
  - right. apply andb_prop in H as [H _]. apply andb_prop in H as [H _]. apply negb_true_iff in H. apply Z.eqb_neq in H. exact H.
Qed.

Lemma root_term_or_link : forall ty rd root ext e, 0 <= root -> root_ok ty rd root ext e = true ->
  (term_ok ty root e = true /\ ~ (1 <= code_op e <= 15))
  \/ (1 <= code_op e <= 15 /\ code_bits e = root /\ code_op e <= 15 - root /\ 2 ^ root <= code_val e /\ code_val e + 2 ^ code_op e <= ext
      /\ forall j, 0 <= j < 2 ^ code_op e -> term_ok ty (15 - root) (rd (code_val e + j)) = true /\ ~ (1 <= code_op (rd (code_val e + j)) <= 15)).
Proof.
  intros ty rd root ext e Hr H. destruct (root_ok_cases ty rd root ext e Hr H) as [[L T]|(L & B & O & V1 & V2 & SUB)].
  - left. split; [exact T|]. unfold is_linkop in L. intros C. assert (X : (1 <=? code_op e) && (code_op e <=? 15) = true) by (apply andb_true_intro; split; apply Z.leb_le; lia). congruence.
  - right. unfold is_linkop in L. apply andb_prop in L as [L1 L2]. apply Z.leb_le in L1. apply Z.leb_le in L2.
    split; [lia|]. split; [exact B|]. split; [exact O|]. split; [exact V1|]. split; [exact V2|].
    intros j Hj. destruct (SUB j Hj) as [L' T']. split; [exact T'|]. unfold is_linkop in L'. intros C.
    assert (X : (1 <=? code_op (rd (code_val e + j))) && (code_op (rd (code_val e + j)) <=? 15) = true) by (apply andb_true_intro; split; apply Z.leb_le; lia). congruence.
Qed.
End InfPure_w7d.

Module InfPure_head.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import InfPure.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition hd_st (st : ist) (m flags cin hold bits : Z) : ist :=
  IST m (t_last st) flags cin (t_cout st) hold bits (t_out st) (t_ret st)
      (t_length st) (t_offset st) (t_extra st) (t_lc st) (t_dc st) (t_lb st) (t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) (t_whave st) (t_wnext st).

Lemma sinv_hd : forall cx st lf cf m flags cin hold bits,
  sinv cx st lf cf -> (t_mode st <? CHECK) = true ->
  (m = HEAD \/ m = DICTID \/ m = DICT \/ m = TYPE \/ m = TYPEDO \/ m = STORED \/ m = CHECK \/ m = LENGTH \/ m = DONE \/ m = BAD) ->
  (flags = t_flags st \/ flags = 0) -> (flags = -1 -> m = HEAD \/ m = BAD) ->
  t_cin st <= cin <= c_n cx -> 0 <= bits <= 40 -> 0 <= hold < 2 ^ bits -> bits <= 8 * cin ->
  8 * (c_n cx - cin) + bits <= 8 * (c_n cx - t_cin st) + t_bits st ->
  sinv cx (hd_st st m flags cin hold bits) lf cf.
Proof.
  intros cx st lf cf m flags cin hold bits (R & W & P & Mo) Hlt Hm Hfl Hfm Hc Hb Hh Hbc HW. apply Z.ltb_lt in Hlt.
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc].
  destruct st as [mode last flags' cin' cout hold' bits' out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  cbn [t_mode t_cin t_bits t_flags] in *. icx_cbn.
  unfold IDefs.RNG in R. icx_cbn. destr_conj R.
  split; [| split; [exact W | split]].
  - unfold IDefs.RNG, hd_st; icx_cbn. split_conj; try assumption; try lia_std.
  - unfold PROG, hd_st, Wm in *; icx_cbn. mode_consts. lia_std.
  - pose proof (proj1 (proj2 Mo)) as Mf. clear W P. unfold MODE in Mo. unfold MODE, hd_st; icx_cbn.
    assert (Hco : flags' = -1 -> cout = 0) by (intros E; exact (proj2 (Mf E))). clear Mo Mf. mode_consts.
    destruct Hm as [Hm|[Hm|[Hm|[Hm|[Hm|[Hm|[Hm|[Hm|[Hm|Hm]]]]]]]]]; subst m;
    (split_conj;
      first [ right; lia_std | left; lia_std | intros X; exfalso; lia_std
            | intros X; split; [ destruct (Hfm X); [left | right]; lia_std | apply Hco; lia_std ] ]).
Qed.

Lemma meas_hd : forall cx st m flags cin hold bits,
  8 * (c_n cx - cin) + bits < 8 * (c_n cx - t_cin st) + t_bits st \/
  (8 * (c_n cx - cin) + bits <= 8 * (c_n cx - t_cin st) + t_bits st /\ rank m < rank (t_mode st)) ->
  meas cx (hd_st st m flags cin hold bits) < meas cx st.
Proof.
  intros cx st m flags cin hold bits H. unfold meas, Wm, hd_st. destruct cx, st. icx_cbn.
  pose proof (rank_range m) as RR1. pose proof (rank_range t_mode) as RR2. destruct H as [HA | [HB HC]]; lia.
Qed.
End InfPure_head.

Module InfPure_entry.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import InfPure.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition mode_load (m : Z) : Z := if m =? TYPE then TYPEDO else m.
Definition st_load (cx : ictx) (st : ist) : ist :=
  IST (mode_load (t_mode st)) (t_last st) (t_flags st) (t_cin st) (t_cout st) (t_hold st) (t_bits st)
      (c_osz cx - t_cout st) 0
      (t_length st) (t_offset st) (t_extra st) (t_lc st) (t_dc st) (t_lb st) (t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) (t_whave st) (t_wnext st).

Lemma mode_load_reach : forall m, reach m -> reach (mode_load m) /\ 16180 <= mode_load m <= 16210.
Proof.
  intros m H. unfold mode_load, reach in *. cbv [HEAD DICTID MEM TYPE TYPEDO] in *.
  destruct (Z.eqb_spec m 16191); lia_std.
Qed.
Lemma mode_load_eq : forall m v, mode_load m = v -> v <> TYPEDO -> m = v.
Proof. intros m v E Hv. revert E. unfold mode_load. destruct (Z.eqb_spec m TYPE); intros E; [congruence | exact E]. Qed.
Lemma mode_load_live : forall m, codes_liveP (mode_load m) -> codes_liveP m.
Proof. intros m. unfold codes_liveP, mode_load. cbv [TYPE TYPEDO LEN_ LIT]. destruct (Z.eqb_spec m 16191); lia_std. Qed.

Lemma sinv_load : forall cx st lf cf,
  0 <= c_n cx < 67108864 -> 0 <= c_osz cx <= 262144 -> ainv cx st lf cf ->
  c_cin0 cx = t_cin st -> c_cout0 cx = t_cout st -> c_W0 cx = Wm cx st ->
  sinv cx (st_load cx st) lf cf.
Proof.
  intros cx st lf cf CXN CXO (R & W & Mo) H1 H2 H3.
  split; [| split; [exact W | split]].
  - clear W Mo.
    destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc].
    destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
    unfold RNG, st_load in *. icx_cbn.
    destr_conj R.
    split_conj; try assumption; lia_std.
  - clear W Mo R. destruct cx, st. unfold PROG, Wm, st_load in *. icx_cbn. split; [lia_std | split; [lia_std | left; lia_std]].
  - clear W R H1 H2 H3. destruct Mo as (Mr & Mf & Mll & Mcl & Mlive & Mle & Mdi & Mde & Mma & Mco).
    destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc].
    destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
    unfold MODE, st_load in *. icx_cbn. split_conj.
    + exact (proj1 (mode_load_reach mode Mr)).
    + intros Hf. destruct (Mf Hf) as [Hm Hc]. split; [|exact Hc].
      assert (Hm' : mode <> TYPE) by (clear - Hm; cbv [TYPE HEAD BAD] in *; lia_std).
      unfold mode_load. destruct (Z.eqb_spec mode TYPE); [contradiction | exact Hm].
    + intros E. apply Mll. apply (mode_load_eq _ _ E). cbv; discriminate.
    + intros E. assert (E' : mode = CODELENS) by (apply (mode_load_eq _ _ E); cbv; discriminate).
      destruct (Mcl E') as (A1 & A2 & A3 & A4 & A5 & A6 & A7). split_conj; assumption.
    + intros Hl. exact (Mlive (mode_load_live _ Hl)).
    + intros E. apply Mle. apply (mode_load_eq _ _ E). cbv; discriminate.
    + intros E. apply Mdi. apply (mode_load_eq _ _ E). cbv; discriminate.
    + intros E. apply Mde. apply (mode_load_eq _ _ E). cbv; discriminate.
    + intros E. apply Mma. apply (mode_load_eq _ _ E). cbv; discriminate.
    + intros [E|E]; apply Mco; [left | right]; apply (mode_load_eq _ _ E); cbv; discriminate.
Qed.
End InfPure_entry.
