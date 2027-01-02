(* GtDecCost.v: one-bullet cand13 re-key by q4 fork , 2026-09-05, of the W8 member GtDecCost.v (base md5 ): sites :1982 (the reach_mode_scc bracket gains one hole) and :1992 (the closing `+` bullet: rm_dsub at LEN_ transported to the LEN re-dispatch, s_tab framed) -- cand13's StepPres.reach_mode_scc gained the sixth premise DistSubSide q (rm_dsub); proof-only, statements byte-identical to the base; author (by header, owner consent of record) q7-decode. *)
(** * OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.GtDecCost — the per-call
      cost/conservation sweep discharging [GtDecPump.Hcall]
      (q7-decode lane, zlib-rt, 2026-08-20)

    Per-arm facts along [inf_step], composed along [inf_loop] and
    through [inf_leave], concluding the exact [Hcall] shape:

    - M1 (budget conservation): [Wq := 8*br_have + br_bits] never
      increases.  Fetch/decode nodes: [inf_nb_bud]/[inf_fetch_bud]/
      [inf_fetch2_bud]/[inf_decode_bud]; the fast node:
      [StepPres.if_model_pres].
    - M2 (258-rate output cost): [Kq := 258*Wq + cpend + o_put] never
      increases — one output byte costs a budget unit at rate <= 258
      ([cpend] counts pending output ONLY where it is bits-backed:
      the four match modes plus the 1-byte M_LIT flag).
    - M3: [o_put + o_left] is preserved and [o_put] monotone.
    - Signs, the [cpend <= 258] cap, and the carried [CostAux]
      (selected-length-entry facts, established at LEN's decode from
      the relativised [lcode_len_bounded]).

    The bundle [CB] is stated between states and is transitive, so the
    fallthrough call chains (LEN -> LENEXT -> DIST -> DISTEXT -> MATCH,
    TABLE -> LENLENS -> CODELENS -> LEN_, gzip HEAD -> ... -> TYPE)
    compose callee-first exactly as [StepPres]'s pres_* lemmas do. *)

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
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import GtDecPump.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_GtDecCost () := KReplay.lz_vm "#%QJI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate5InfSt00C!t,q9StepReach7!s+$StI47Corelib4Init5Logic2eq00!uPz4Mode!uOt!t+'6h_mode!t+z5s_hdr!t'z4q_stK!w;~0E!x[83and!x\t!z#,9!s+$Core!t3~!t3%!yp&8!t3b9GtDecCost8CostStep!xaz7inf_LEN!t,r:!t,&Thy5q_posC56Stdlib6ZArith6BinInt1Z2l!|9tZBitsIn7br_bits!|;}brK!{5+7Numbers7BinNums1Z02!sD=8positive01!sKG!spH3I!t[?0!ty@1!wJz5br_in!xk>t!xk~hold!#7,zw_win!#82|!t'}7w_wnext!t,~size!t,~hav!t,{6t_san!#=R}tab!t'z8u_length!u3}cur!~$<3add!sC=mul!~F~!y#~6o_left!#99|o!x~s!#<h,7lens_ok!v:{b_lens!z-}b!#7e{6b!yK~e6b_nle!#7g{b_ndist!yN}6amb!yM}7t_code!yN|o_buf!#Pb8or!#O\{5q_out!#5X<sub!#3K|!#B@=3pow!tGr=ItGTblLeafPos8!s-&T!w929Datatypes4bool!w?|7w_allocK!tMA2C!y$75proj!#Fzr!#X0,rm_tblLK!zL;1!#40zq_mode!#Ty~0D!t+~e0F!t+~e0G!t+~e0H!t+~e0I!t+~e0J!{s|:LenTblSi!#^Zs!#:Y,9if_wf_tbl!t2}8len_args!#<p}Lc!vFv!~|+tbl_of!t+z9t_lenco!xU~y7!y_y!u9':t_dist!u:v;!t0&Fast?lcode_two_level!t9~6if_ctx!uC~?d!uC~!uC1A!vV%len_bounded!{0~en!#ay}!y~&!t0v!#6u+B!vL%root_opshapeC!#Aa;andb!#Dy<lebK!#qb:1!#qby7InfStep00!#E6;6option!#lJs!z2/5IfOu!#uct!t1/8if_modelK!~f~IfArgs!#fm{7br_!#b;}5o_pu!t'{6s!#gW~9q_restor!#=k{s_bitsK!}=~tep!#Kx~loadI!{b~IfExi!}z~ast6!sG%!vBz7qset!#aht!t,1br!t,~t_s!v;{8!u3$!#=B|!t-$!#3#u!yU2!t0~!t0&!#3+v!#8M%2BR!#3#s!u4/:y_avail_!#uts!t4/4y_in!#6Fy2OB!v@~st5y_buf!t/~5y_o!#<qs!t//;!xR'o!#>${5q!#^[~Mode0<!u1z4qbad!#6@~back!$+X?3!#?H~tep05!#Jhy3Dec!#hT{:inf_dec!$=O|7sub_le!#lX=eq!#>Xr4Base4c_o!$94z:set!$$Ex!u1$5c_val!#RM<neg!#RM<4lan!#<y~@MSG_LIT_LEN_CODE!zY~_LENEXT!t0z9set_extra!~z~!~z$2!#rDA1!xZ<9andb_prop!x_<6leb_le!#X173and!#@i~t:a!#@i~!#@i&;a!#<K{!#E</a!#HXv!t0/9a!#`%y!wZ2!#`,y!vK2!$9&u!t0/7a!$;;w!t13!$=Mu!t13!#\Ju!t12in!#Gf~st8a_window!#45;>pow_pos_nonneg!$-H74True00!sj<:pow!sf&!#60<list01I4!sj&9micromega:ZM!s1';!t#%!uz$!#eY=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#<2=!ur$1K!#k/B2!utF5!wG<8B!sJ&C!z8@CZ!sT$Checker_sound!sXA=!sX0C!z+<4fi!#C_s!$#i4lax!}1B!ve7!}1;2!xmD5Psatz06!sOK!xu=3nat!sEC1!t5K5!sOK7!v+N1!#3o?3!sD@!|zF!|SF5!yVr8StepPres=!#rd&_pres!$a?m!t#,cost!#Al~a_next_out!#3PC1!$<D78eq_ind_r!uun2CB!stjPump7CostAux!y?E4!{fK4!sr>3Pol!#8PJ!#:9F3!#Ooy7u!#Om$!#My<shiftl!xd86!xd%!#@~75False!$bb-!#AC3!ya99!s_$_!#>0>:comparison!#B0=7!sL%eK!smG!v~{8set!$Bw~!$Bw$N!u4z6qset_z!v:{z!v;$sg!t-z3q_z!#4>m?!#ag+_brok!t%otbl_bit!#J`&!v/r!#aK$zar!#7En4brokI!twwCod!$w]t!#uG-0!}Cz3Dec!#5+93not!#85E:!sJF7!sJ<!#LX$!#IbF!#9iF!#FkN3!#7+<eqb_neq!#IS'4Bool!s'$>negb_f!#8=$ff!#9y<eqb_eq!#Iv|<land15_range!tU<=pow_le_mono_r!#=qH5!#UF<!#<F$_1_l!}Kn<!$~z&_pre!s~n;cost!#ha%K!s}m6CEntry01!}G~02!t'~03!#uQy6InfCtx!%3y~wrap!#kC;3fs!#J&<4prod!$8f{8qset_ret!t-~t!$$:}!$5L$!$}d{6qcheck!#Br~_t!%$w|z!t'~9!u3%!xI}6z!t+~!#w;$total!zX{h!t,~te9upd_!z[~e7h_flags!t,}!|i~e8ob_slic!$]Y{!{d$dtyp!$K7{h_last!#9'<or!$F${n_flus!$,Jw8Z_FINISH!#5Jzq!#:lu!#MA$Z_OK!t#w;Z_BUF_ERROR!v4z>inf_leave_tail".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Quantities and the bundle.
   ========================================================================== *)

Definition Wq (q : InfSt) : Z := 8 * br_have (q_br q) + br_bits (q_br q).
Definition Kq (q : InfSt) : Z :=
  258 * Wq q + cpend (q_st q) + o_put (q_ob q).

(** The cost bundle between an entry state and a successor. *)
Definition CB (q q' : InfSt) : Prop :=
  Wq q' <= Wq q
  /\ Kq q' <= Kq q
  /\ o_put (q_ob q') + o_left (q_ob q') = o_put (q_ob q) + o_left (q_ob q)
  /\ o_put (q_ob q) <= o_put (q_ob q')
  /\ 0 <= br_have (q_br q')
  /\ 0 <= br_bits (q_br q')
  /\ 0 <= u_length (s_cur (q_st q'))
  /\ CostAux (q_st q').

Ltac cb8 :=
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Lemma CB_trans : forall q q1 q2, CB q q1 -> CB q1 q2 -> CB q q2.
Proof.
  intros q q1 q2 (A1&A2&A3&A4&A5&A6&A7&A8) (B1&B2&B3&B4&B5&B6&B7&B8).
  cb8; try lia; try assumption.
Qed.

Definition CostStep (q : InfSt) (r : InfStep) : Prop :=
  match r with
  | InfCont q' | InfLeave q' => CB q q'
  | InfRet q' _ => CB q q'
  | _ => True
  end.

(** [CB] out of an arm result transports through a mode change of the
    RESULT (the [qmode _ m] wrappers), provided the new mode's [cpend]
    and [CostAux] obligations are re-established.  Used implicitly: the
    per-arm lemmas conclude at concrete result terms. *)

(* ==========================================================================
   2.  Entry-side facts every arm proof draws on.
   ========================================================================== *)

(** What an arm needs of its OWN entry state (derived from ReachSt +
    CostAux at the dispatch; passed explicitly so the per-arm lemmas
    stay Section-free). *)
Record CEntry (q : InfSt) : Prop := mkCEntry {
  ce_have : 0 <= br_have (q_br q);
  ce_bits : 0 <= br_bits (q_br q);
  ce_hold : 0 <= br_hold (q_br q);
  ce_bytes : forall j, 0 <= br_in (q_br q) j;
  ce_left : 0 <= o_left (q_ob q);
  ce_len0 : 0 <= u_length (s_cur (q_st q));
  ce_aux  : CostAux (q_st q)
}.

Lemma cpend_le_258 :
  forall s, CostAux s -> 0 <= u_length (s_cur s) -> 0 <= cpend s <= 258.
Proof.
  intros s [HA HB] Hl. unfold cpend.
  destruct (h_mode (s_hdr s)) eqn:Hm; try lia.
  - (* M_LENEXT *)
    destruct (HA eq_refl) as [He Hle].
    assert (1 <= Z.shiftl 1 (u_extra (s_cur s))).
    { rewrite Z.shiftl_1_l.
      apply (Z.pow_le_mono_r 2 0 (u_extra (s_cur s))); lia. }
    lia.
  - specialize (HB (or_introl eq_refl)). lia.
  - specialize (HB (or_intror (or_introl eq_refl))). lia.
  - specialize (HB (or_intror (or_intror eq_refl))). lia.
Qed.

(* ==========================================================================
   3.  The trivial exits.
   ========================================================================== *)

Lemma cost_MEM : forall q, CEntry q -> CostStep q (inf_MEM q).
Proof.
  intros q [H1 H2 H8 H9 H5 H3 H4]. unfold inf_MEM. cbn [CostStep].
  unfold CB. cb8; try assumption; try lia.
Qed.

Lemma cost_SYNC : forall q, CEntry q -> CostStep q (inf_SYNC q).
Proof.
  intros q [H1 H2 H8 H9 H5 H3 H4]. unfold inf_SYNC. cbn [CostStep].
  unfold CB. cb8; try assumption; try lia.
Qed.

Lemma cost_BAD : forall q, CEntry q -> CostStep q (inf_BAD q).
Proof.
  intros q [H1 H2 H8 H9 H5 H3 H4]. unfold inf_BAD. cbn [CostStep].
  unfold CB, Kq, Wq. bsimp.
  cb8; try assumption; try lia.
Qed.

Lemma cost_DONE : forall q, CEntry q -> CostStep q (inf_DONE q).
Proof.
  intros q [H1 H2 H8 H9 H5 H3 H4]. unfold inf_DONE. cbn [CostStep].
  unfold CB, Kq, Wq. bsimp.
  cb8; try assumption; try lia.
Qed.

(* ==========================================================================
   4.  Node budget facts, BOTH constructors (the landed *_bud lemmas
       cover only the Ok side; the Leave side preserves the budget the
       same way — pulls are budget-neutral).
   ========================================================================== *)

(** Node carry: budget equality, input-array identity, and the three
    sign chains a dispatcher must rebuild after the node. *)
Definition brok (b0 b1 : BR) : Prop :=
  8 * br_have b1 + br_bits b1 = 8 * br_have b0 + br_bits b0
  /\ br_in b1 = br_in b0
  /\ (0 <= br_have b0 -> 0 <= br_have b1)
  /\ (0 <= br_bits b0 -> 0 <= br_bits b1)
  /\ (0 <= br_hold b0 -> 0 <= br_bits b0 -> (forall j, 0 <= br_in b0 j) ->
      0 <= br_hold b1).

Lemma brok_refl : forall b, brok b b.
Proof. intros b. repeat split; intros; try lia; try reflexivity. Qed.

Lemma brok_trans : forall a b c, brok a b -> brok b c -> brok a c.
Proof.
  intros a b c (A1&A2&A3&A4&A5) (B1&B2&B3&B4&B5).
  split; [lia|]. split; [congruence|].
  split; [intros H; apply B3, A3, H|].
  split; [intros H; apply B4, A4, H|].
  intros H1 H2 H3. apply B5; [apply A5; assumption | apply A4, H2 |].
  rewrite A2. exact H3.
Qed.

Lemma br_pullbyte_pos : forall b b', br_pullbyte b = Some b' -> br_have b <> 0.
Proof.
  intros b b' H. unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0) eqn:E; [discriminate|].
  apply Z.eqb_neq in E. exact E.
Qed.

Lemma br_pullbyte_brok : forall b b', br_pullbyte b = Some b' -> brok b b'.
Proof.
  intros b b' H. pose proof (br_pullbyte_pos _ _ H) as Hp.
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  injection H as <-. unfold brok. cbn [br_have br_bits br_in br_hold].
  split; [lia|]. split; [reflexivity|].
  split; [intros; lia|]. split; [intros; lia|].
  intros Hh0 Hb0 Hin0.
  pose proof (Hin0 (br_next b)).
  pose proof (Z.shiftl_nonneg (br_in b (br_next b)) (br_bits b)). lia.
Qed.

Lemma inf_nb_go_brok :
  forall f n b,
    match inf_nb_go f n b with
    | NBOk b' => brok b b'
    | NBLeave b' => brok b b'
    end.
Proof.
  induction f as [|f IH]; intros n b; cbn [inf_nb_go].
  - destruct (Z.ltb (br_bits b) n); apply brok_refl.
  - destruct (Z.ltb (br_bits b) n); [|apply brok_refl].
    destruct (br_pullbyte b) as [b1|] eqn:Hp; [|apply brok_refl].
    pose proof (br_pullbyte_brok _ _ Hp) as HB.
    specialize (IH n b1).
    destruct (inf_nb_go f n b1); eapply brok_trans; eauto.
Qed.

Lemma inf_nb_brok :
  forall n b,
    match inf_nb n b with
    | NBOk b' => brok b b'
    | NBLeave b' => brok b b'
    end.
Proof. intros n b. apply inf_nb_go_brok. Qed.

Lemma inf_fetch_go_brok :
  forall f t nb b,
    match inf_fetch_go f t nb b with
    | FetchOk _ b' => brok b b'
    | FetchLeave b' => brok b b'
    | FetchFuel => True
    end.
Proof.
  induction f as [|f IH]; intros t nb b; cbn [inf_fetch_go]; [exact I|].
  destruct (Z.leb _ _); [apply brok_refl|].
  destruct (br_pullbyte b) as [b1|] eqn:Hp; [|apply brok_refl].
  pose proof (br_pullbyte_brok _ _ Hp) as HB.
  specialize (IH t nb b1).
  destruct (inf_fetch_go f t nb b1); trivial; eapply brok_trans; eauto.
Qed.

Lemma inf_fetch_brok :
  forall t nb b,
    match inf_fetch t nb b with
    | FetchOk _ b' => brok b b'
    | FetchLeave b' => brok b b'
    | FetchFuel => True
    end.
Proof. intros t nb b. apply inf_fetch_go_brok. Qed.

Lemma inf_fetch2_go_brok :
  forall f t lst b,
    match inf_fetch2_go f t lst b with
    | FetchOk _ b' => brok b b'
    | FetchLeave b' => brok b b'
    | FetchFuel => True
    end.
Proof.
  induction f as [|f IH]; intros t lst b; cbn [inf_fetch2_go]; [exact I|].
  destruct (Z.leb _ _); [apply brok_refl|].
  destruct (br_pullbyte b) as [b1|] eqn:Hp; [|apply brok_refl].
  pose proof (br_pullbyte_brok _ _ Hp) as HB.
  specialize (IH t lst b1).
  destruct (inf_fetch2_go f t lst b1); trivial; eapply brok_trans; eauto.
Qed.

Lemma inf_fetch2_brok :
  forall t lst b,
    match inf_fetch2 t lst b with
    | FetchOk _ b' => brok b b'
    | FetchLeave b' => brok b b'
    | FetchFuel => True
    end.
Proof. intros t lst b. apply inf_fetch2_go_brok. Qed.

Lemma br_dropbits_bud :
  forall n b, 0 <= n <= br_bits b ->
    8 * br_have (br_dropbits n b) + br_bits (br_dropbits n b)
      = 8 * br_have b + br_bits b - n
    /\ br_have (br_dropbits n b) = br_have b
    /\ br_bits (br_dropbits n b) = br_bits b - n.
Proof. intros n b H. unfold br_dropbits. cbn. lia. Qed.

Lemma u32_nonneg : forall v, 0 <= u32 v.
Proof.
  intros v. unfold u32.
  pose proof (Z.mod_pos_bound v 4294967296 ltac:(lia)). lia.
Qed.

(* ==========================================================================
   5.  The fallthrough combinator.
   ========================================================================== *)

Lemma CostStep_pre : forall q q1 r, CB q q1 -> CostStep q1 r -> CostStep q r.
Proof.
  intros q q1 r H1 H2.
  destruct r; cbn [CostStep] in *; try exact I; eapply CB_trans; eauto.
Qed.

Ltac aux_vac :=
  split; [intros HXv; discriminate | intros [HXv|[HXv|HXv]]; discriminate].

(* ==========================================================================
   6.  Output-side arms: LIT, MATCH's copy machinery.
   ========================================================================== *)

Lemma ob_copyn_put_eq :
  forall n win o r, o_put (ob_copyn n win o r) = o_put o + Z.of_nat n.
Proof.
  induction n as [|n IH]; intros win o r; cbn [ob_copyn]; [cbn; lia|].
  rewrite IH. cbn [ob_write o_put]. lia.
Qed.

Lemma cost_LIT :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_LIT ->
  CostStep q (inf_LIT q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_LIT.
  destruct (Z.eqb (o_left (q_ob q)) 0).
  - cbn [CostStep]. unfold CB. cb8; try assumption; try lia.
  - cbn [CostStep]. unfold CB, Kq, Wq. bsimp.
    unfold cpend. rewrite Hm. bsimp.
    cb8; bsimp; try lia.
    + unfold CostAux. bsimp. aux_vac.
Qed.

Lemma of_to_nat_id : forall x, 0 <= x -> Z.of_nat (Z.to_nat x) = x.
Proof. intros x Hx. rewrite of_to_nat_max. lia. Qed.

Lemma cost_MATCH_tail :
  forall q cw3 src,
    CEntry q -> h_mode (s_hdr (q_st q)) = M_MATCH ->
    0 <= cw3 -> cw3 <= u_length (s_cur (q_st q)) ->
    u_length (s_cur (q_st q)) <= 258 ->
    CB q (if Z.eqb (u_length (s_cur (q_st q)) - cw3) 0
          then qmode (qset_ob (qset_st q (set_length (q_st q)
                        (u32 (u_length (s_cur (q_st q)) - cw3))))
                        (ob_copyn (Z.to_nat cw3) (w_win (s_win (q_st q)))
                                  (q_ob q) src)) M_LEN
          else qset_ob (qset_st q (set_length (q_st q)
                        (u32 (u_length (s_cur (q_st q)) - cw3))))
                        (ob_copyn (Z.to_nat cw3) (w_win (s_win (q_st q)))
                                  (q_ob q) src)).
Proof.
  intros q cw3 src CE Hm Hc0 Hc1 H258.
  pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  assert (Hid : Z.of_nat (Z.to_nat cw3) = cw3) by (apply of_to_nat_id; lia).
  assert (Hu32 : u32 (u_length (s_cur (q_st q)) - cw3)
                 = u_length (s_cur (q_st q)) - cw3)
    by (apply u32_id; lia).
  destruct (Z.eqb_spec (u_length (s_cur (q_st q)) - cw3) 0) as [He|He].
  - unfold CB, Kq, Wq, cpend. bsimp.
    rewrite ob_copyn_put_eq, ob_copyn_left_eq, Hid.
    rewrite !Hm. cbv beta iota.
    rewrite ?Hu32.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
  - unfold CB, Kq, Wq, cpend. bsimp.
    rewrite ob_copyn_put_eq, ob_copyn_left_eq, Hid.
    rewrite !Hm. cbv beta iota.
    rewrite ?Hu32.
    cb8; try lia.
    unfold CostAux. bsimp. rewrite !Hm.
    split; [intros HXv; discriminate|].
    intros _. rewrite ?Hu32. lia.
Qed.

Lemma cost_MATCH :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_MATCH ->
  u_length (s_cur (q_st q)) <= 258 ->
  CostStep q (inf_MATCH q).
Proof.
  intros q CE Hm H258. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_MATCH. cbv zeta.
  destruct (Z.eqb (o_left (q_ob q)) 0).
  { cbn [CostStep]. unfold CB. cb8; try assumption; try lia. }
  destruct (Z.ltb (u32 (q_out q - o_left (q_ob q)))
                  (u_offset (s_cur (q_st q)))).
  - (* window branch *)
    destruct (Z.ltb (w_whave (s_win (q_st q)))
                    (u32 (u_offset (s_cur (q_st q))
                          - u32 (q_out q - o_left (q_ob q))))
              && negb (Z.eqb (t_sane (s_tab (q_st q))) 0)).
    { (* dist-too-far: qbad, mode M_BAD *)
      cbn [CostStep]. unfold CB, Kq, Wq. bsimp.
      unfold cpend. rewrite Hm. bsimp.
      cb8; try lia.
      unfold CostAux. bsimp. aux_vac. }
    destruct (Z.ltb (w_wnext (s_win (q_st q)))
                    (u32 (u_offset (s_cur (q_st q))
                          - u32 (q_out q - o_left (q_ob q)))))
      eqn:Hwn; cbv beta iota.
    + set (cw1 := u32 (u32 (u_offset (s_cur (q_st q))
                            - u32 (q_out q - o_left (q_ob q)))
                       - w_wnext (s_win (q_st q)))).
      pose proof (u32_nonneg (u32 (u_offset (s_cur (q_st q))
                            - u32 (q_out q - o_left (q_ob q)))
                       - w_wnext (s_win (q_st q)))) as Hcw1.
      fold cw1 in Hcw1.
      set (cw2 := if Z.ltb (u_length (s_cur (q_st q))) cw1
                  then u_length (s_cur (q_st q)) else cw1).
      assert (Hcw2 : 0 <= cw2 /\ cw2 <= u_length (s_cur (q_st q))).
      { unfold cw2. destruct (Z.ltb_spec (u_length (s_cur (q_st q))) cw1); lia. }
      set (cw3 := if Z.ltb (o_left (q_ob q)) cw2
                  then o_left (q_ob q) else cw2).
      assert (Hcw3 : 0 <= cw3 /\ cw3 <= u_length (s_cur (q_st q))).
      { unfold cw3. destruct (Z.ltb_spec (o_left (q_ob q)) cw2); lia. }
      cbn [CostStep].
      apply (cost_MATCH_tail q cw3 _ CE Hm); lia.
    + set (cw1 := u32 (u_offset (s_cur (q_st q))
                       - u32 (q_out q - o_left (q_ob q)))).
      pose proof (u32_nonneg (u_offset (s_cur (q_st q))
                       - u32 (q_out q - o_left (q_ob q)))) as Hcw1.
      fold cw1 in Hcw1.
      set (cw2 := if Z.ltb (u_length (s_cur (q_st q))) cw1
                  then u_length (s_cur (q_st q)) else cw1).
      assert (Hcw2 : 0 <= cw2 /\ cw2 <= u_length (s_cur (q_st q))).
      { unfold cw2. destruct (Z.ltb_spec (u_length (s_cur (q_st q))) cw1); lia. }
      set (cw3 := if Z.ltb (o_left (q_ob q)) cw2
                  then o_left (q_ob q) else cw2).
      assert (Hcw3 : 0 <= cw3 /\ cw3 <= u_length (s_cur (q_st q))).
      { unfold cw3. destruct (Z.ltb_spec (o_left (q_ob q)) cw2); lia. }
      cbn [CostStep].
      apply (cost_MATCH_tail q cw3 _ CE Hm); lia.
  - (* direct branch *)
    set (cw3 := if Z.ltb (o_left (q_ob q)) (u_length (s_cur (q_st q)))
                then o_left (q_ob q) else u_length (s_cur (q_st q))).
    assert (Hcw3 : 0 <= cw3 /\ cw3 <= u_length (s_cur (q_st q))).
    { unfold cw3.
      destruct (Z.ltb_spec (o_left (q_ob q)) (u_length (s_cur (q_st q)))); lia. }
    cbn [CostStep].
    apply (cost_MATCH_tail q cw3 _ CE Hm); lia.
Qed.

(* ==========================================================================
   7.  Recurring shapes: a leave/step that only swaps the bit-reader.
   ========================================================================== *)

Lemma CB_qset_br :
  forall q b, brok (q_br q) b ->
    0 <= br_have (q_br q) -> 0 <= br_bits (q_br q) ->
    0 <= u_length (s_cur (q_st q)) -> CostAux (q_st q) ->
    CB q (qset_br q b).
Proof.
  intros q b (E&Ein&Sh&Sb&_) Hh Hb Hl Ha.
  unfold CB, Kq, Wq. bsimp.
  cb8; try lia; try assumption.
Qed.

(** Table entry bit-widths are nonnegative at every reachable table. *)
Lemma tbl_bits_nonneg :
  forall st r, amb_ok (t_codes (s_tab st)) ->
    forall i, 0 <= c_bits (tbl_of st r i).
Proof.
  intros st r Hamb i. destruct r; cbn [tbl_of].
  - exact (proj1 (proj1 (Hamb _))).
  - unfold lenfix.
    assert (Hc : (0 <=? c_bits (tbl_of_list lenfix_list i)) = true).
    { apply (tbl_of_list_all (fun e => 0 <=? c_bits e) lenfix_list);
        [vm_compute; reflexivity | reflexivity]. }
    apply Z.leb_le in Hc. exact Hc.
  - pose proof (distfix_wid_all i). lia.
Qed.

(** [inf_decode], both constructors: [DecOk]'s budget drop is exactly
    [nb >= 0]; [DecLeave] carries the budget. *)
Lemma inf_decode_brok :
  forall sub t rb b,
    (forall i, 0 <= c_bits (t i)) ->
    match inf_decode sub t rb b with
    | DecOk h b2 nb =>
        0 <= nb
        /\ 8 * br_have b2 + br_bits b2 = 8 * br_have b + br_bits b - nb
        /\ br_in b2 = br_in b
        /\ (0 <= br_have b -> 0 <= br_have b2)
        /\ 0 <= br_bits b2
        /\ (0 <= br_hold b -> 0 <= br_bits b ->
            (forall j, 0 <= br_in b j) -> 0 <= br_hold b2)
    | DecLeave b2 => brok b b2
    | DecFuel => True
    end.
Proof.
  intros sub t rb b Htb.
  destruct (inf_decode sub t rb b) as [h b2 nb|b2|] eqn:Ed; [| |exact I].
  - pose proof (inf_decode_ok_facts _ _ _ _ _ _ _ Htb Ed) as (_ & Hnb).
    pose proof (inf_decode_bud _ _ _ _ _ _ _ Ed) as (Ebud & Hhs).
    pose proof (inf_decode_bits_nonneg _ _ _ _ _ _ _ Ed) as Hb2.
    assert (Hrest : br_in b2 = br_in b
                    /\ (0 <= br_hold b -> 0 <= br_bits b ->
                        (forall j, 0 <= br_in b j) -> 0 <= br_hold b2)).
    { unfold inf_decode in Ed.
      pose proof (inf_fetch_brok t rb b) as HF.
      destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Ef; try discriminate.
      destruct HF as (F1&F2&F3&F4&F5).
      destruct (sub h0).
      - pose proof (inf_fetch2_brok t h0 b0) as HG.
        destruct (inf_fetch2 t h0 b0) as [h1 b1|b1|] eqn:Ef2; try discriminate.
        destruct HG as (G1&G2&G3&G4&G5).
        injection Ed as E1 E2 E3. subst.
        unfold br_dropbits. cbn [br_in br_hold].
        split; [congruence|].
        intros Hh Hbb Hin.
        assert (0 <= br_hold b1).
        { apply G5; [apply F5; assumption | apply F4; assumption |].
          rewrite F2. exact Hin. }
        apply Z.shiftr_nonneg. apply Z.shiftr_nonneg. lia.
      - injection Ed as E1 E2 E3. subst.
        unfold br_dropbits. cbn [br_in br_hold].
        split; [congruence|].
        intros Hh Hbb Hin.
        apply Z.shiftr_nonneg. apply F5; assumption. }
    destruct Hrest as (Hin & Hho2).
    repeat split; try lia; try exact Hin; try exact Hhs; try exact Hho2.
  - unfold inf_decode in Ed.
    pose proof (inf_fetch_brok t rb b) as HF.
    destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Ef; try discriminate.
    + destruct (sub h0).
      * pose proof (inf_fetch2_brok t h0 b0) as HG.
        destruct (inf_fetch2 t h0 b0) as [h1 b1|b1|] eqn:Ef2; try discriminate.
        injection Ed as E. subst. eapply brok_trans; eauto.
      * discriminate.
    + injection Ed as E. subst. exact HF.
Qed.

(* ==========================================================================
   8.  The LEN-side fallthrough chain: DISTEXT -> DIST -> LENEXT
       (callee-first; MATCH is section 6).
   ========================================================================== *)

Lemma cost_DISTEXT :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_DISTEXT ->
  0 <= u_extra (s_cur (q_st q)) ->
  CostStep q (inf_DISTEXT q).
Proof.
  intros q CE Hm He. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  assert (H258 : u_length (s_cur (q_st q)) <= 258)
    by (exact (proj2 Ha (or_intror (or_introl Hm)))).
  unfold inf_DISTEXT. cbv zeta.
  destruct (Z.eqb (u_extra (s_cur (q_st q))) 0).
  - eapply CostStep_pre with (q1 := qmode q M_MATCH).
    + unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
      cb8; try lia.
      unfold CostAux. bsimp.
      split; [intros HXv; discriminate | intros _; exact H258].
    + apply cost_MATCH.
      2: bsimp; reflexivity.
      2: bsimp; exact H258.
      constructor; bsimp; try assumption.
      unfold CostAux. bsimp.
      split; [intros HXv; discriminate | intros _; exact H258].
  - destruct (inf_nb (u_extra (s_cur (q_st q))) (q_br q)) as [b|b] eqn:En.
    + pose proof (inf_nb_brok (u_extra (s_cur (q_st q))) (q_br q)) as HN;
        rewrite En in HN; destruct HN as (E1&E2&E3&E4&E5).
      pose proof (inf_nb_ok _ _ _ En) as Hok.
      eapply CostStep_pre with
        (q1 := qmode (qset_br (qset_st q
                  (set_back (set_offset (q_st q)
                     (u_offset (s_cur (q_st q))
                      + br_bits_of (u_extra (s_cur (q_st q))) b))
                     (u_back (s_cur (q_st q)) + u_extra (s_cur (q_st q)))))
                 (br_dropbits (u_extra (s_cur (q_st q))) b)) M_MATCH).
      * unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
        cb8; try lia.
        unfold CostAux. bsimp.
        split; [intros HXv; discriminate | intros _; exact H258].
      * apply cost_MATCH.
        2: bsimp; reflexivity.
        2: bsimp; exact H258.
        constructor; bsimp; try assumption; try lia.
        { apply Z.shiftr_nonneg. apply E5; assumption. }
        { intros j. rewrite E2. apply Hby. }
        unfold CostAux. bsimp.
        split; [intros HXv; discriminate | intros _; exact H258].
    + pose proof (inf_nb_brok (u_extra (s_cur (q_st q))) (q_br q)) as HN;
        rewrite En in HN.
      cbn [CostStep]. apply CB_qset_br; assumption.
Qed.

Lemma cost_DIST :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_DIST ->
  amb_ok (t_codes (s_tab (q_st q))) ->
  CostStep q (inf_DIST q).
Proof.
  intros q CE Hm Hamb. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  assert (H258 : u_length (s_cur (q_st q)) <= 258)
    by (exact (proj2 Ha (or_introl Hm))).
  unfold inf_DIST. cbv zeta.
  pose proof (inf_decode_brok sub_dist
                (tbl_of (q_st q) (t_distcode (s_tab (q_st q))))
                (t_distbits (s_tab (q_st q))) (q_br q)
                (tbl_bits_nonneg _ _ Hamb)) as HD.
  destruct (inf_decode sub_dist _ _ _) as [h b nb|b|] eqn:Ed; [| |exact I].
  - destruct HD as (Hnb & Ebud & Hin & Hhs & Hb2 & Hho2).
    destruct (negb (Z.eqb (Z.land (c_op h) 64) 0)).
    + (* qbad: M_BAD *)
      cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
      rewrite !Hm. cbv beta iota.
      cb8; try lia; try (apply Hhs, Hh).
      unfold CostAux. bsimp. aux_vac.
    + eapply CostStep_pre with
        (q1 := qmode (qset_st
                 (qset_br (qset_st q
                    (set_back (q_st q) (u_back (s_cur (q_st q)) + nb))) b)
                 (set_extra (set_offset
                    (q_st (qset_br (qset_st q
                       (set_back (q_st q) (u_back (s_cur (q_st q)) + nb))) b))
                    (c_val h)) (Z.land (c_op h) 15))) M_DISTEXT).
      * unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
        cb8; try lia; try (apply Hhs, Hh).
        unfold CostAux. bsimp.
        split; [intros HXv; discriminate | intros _; exact H258].
      * apply cost_DISTEXT.
        2: bsimp; reflexivity.
        2: bsimp; pose proof (land15_range (c_op h)); lia.
        constructor; bsimp; try assumption; try (apply Hhs, Hh); try lia.
        { apply Hho2; assumption. }
        { intros j. rewrite Hin. apply Hby. }
        unfold CostAux. bsimp.
        split; [intros HXv; discriminate | intros _; exact H258].
  - cbn [CostStep]. apply CB_qset_br; assumption.
Qed.

Lemma cost_LENEXT :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_LENEXT ->
  amb_ok (t_codes (s_tab (q_st q))) ->
  CostStep q (inf_LENEXT q).
Proof.
  intros q CE Hm Hamb. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  destruct (proj1 Ha Hm) as [He Hle].
  rewrite Z.shiftl_1_l in Hle.
  unfold inf_LENEXT. cbv zeta.
  destruct (Z.eqb (u_extra (s_cur (q_st q))) 0) eqn:Ez; cbv beta iota.
  - (* no extra bits *)
    apply Z.eqb_eq in Ez. rewrite Ez in Hle. cbn [Z.pow] in Hle.
    eapply CostStep_pre with
      (q1 := qmode (qset_br (qset_st q
                (set_was (q_st q) (u_length (s_cur (q_st q))))) (q_br q))
              M_DIST).
    + unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
      cb8; try lia.
      unfold CostAux. bsimp.
      split; [intros HXv; discriminate | intros _; lia].
    + apply cost_DIST.
      2: bsimp; reflexivity.
      2: bsimp; exact Hamb.
      constructor; bsimp; try assumption.
      unfold CostAux. bsimp.
      split; [intros HXv; discriminate | intros _; lia].
  - destruct (inf_nb (u_extra (s_cur (q_st q))) (q_br q)) as [b|b] eqn:En.
    + pose proof (inf_nb_brok (u_extra (s_cur (q_st q))) (q_br q)) as HN;
        rewrite En in HN; destruct HN as (E1&E2&E3&E4&E5).
      pose proof (inf_nb_ok _ _ _ En) as Hok.
      pose proof (bits_of_range (u_extra (s_cur (q_st q))) b He) as Hg.
      assert (He1 : 1 <= u_extra (s_cur (q_st q))).
      { apply Z.eqb_neq in Ez. lia. }
      eapply CostStep_pre with
        (q1 := qmode (qset_br (qset_st q
                 (set_was (set_back (set_length (q_st q)
                    (u_length (s_cur (q_st q))
                     + br_bits_of (u_extra (s_cur (q_st q))) b))
                    (u_back (s_cur (q_st q)) + u_extra (s_cur (q_st q))))
                   (u_length (s_cur (set_back (set_length (q_st q)
                    (u_length (s_cur (q_st q))
                     + br_bits_of (u_extra (s_cur (q_st q))) b))
                    (u_back (s_cur (q_st q)) + u_extra (s_cur (q_st q))))))))
                 (br_dropbits (u_extra (s_cur (q_st q))) b)) M_DIST).
      * unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
        cb8; try lia.
        unfold CostAux. bsimp.
        split; [intros HXv; discriminate | intros _; lia].
      * apply cost_DIST.
        2: bsimp; reflexivity.
        2: bsimp; exact Hamb.
        constructor; bsimp; try assumption; try lia.
        { apply Z.shiftr_nonneg. apply E5; assumption. }
        { intros j. rewrite E2. apply Hby. }
        unfold CostAux. bsimp.
        split; [intros HXv; discriminate | intros _; lia].
    + pose proof (inf_nb_brok (u_extra (s_cur (q_st q))) (q_br q)) as HN;
        rewrite En in HN.
      cbn [CostStep]. apply CB_qset_br; assumption.
Qed.

(* ==========================================================================
   9.  The tail chain (CHECK -> LENGTH -> DONE) and the stored chain
       (STORED -> COPY_ -> COPY).
   ========================================================================== *)

Lemma cost_LENGTH :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_LENGTH ->
  CostStep q (inf_LENGTH q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_LENGTH. cbv zeta.
  destruct (negb (Z.eqb (h_wrap (s_hdr (q_st q))) 0)
            && negb (Z.eqb (h_flags (s_hdr (q_st q))) 0)).
  - destruct (inf_nb 32 (q_br q)) as [b|b] eqn:En;
      pose proof (inf_nb_brok 32 (q_br q)) as HN; rewrite En in HN.
    + destruct HN as (E1&E2&E3&E4&E5).
      destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
                && negb (Z.eqb (br_hold b)
                          (Z.land (h_total (s_hdr (q_st q))) 4294967295))).
      * (* qbad *)
        cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
        rewrite !Hm. cbv beta iota.
        cb8; try lia.
        unfold CostAux. bsimp. aux_vac.
      * eapply CostStep_pre with
          (q1 := qmode (qset_br q (br_initbits b)) M_DONE).
        { unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
          cb8; try lia.
          unfold CostAux. bsimp. aux_vac. }
        apply cost_DONE.
        constructor; bsimp; try assumption; try lia.
        { intros j. rewrite E2. apply Hby. }
        unfold CostAux. bsimp. aux_vac.
    + cbn [CostStep]. apply CB_qset_br; assumption.
  - eapply CostStep_pre with (q1 := qmode q M_DONE).
    { unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
      cb8; try lia.
      unfold CostAux. bsimp. aux_vac. }
    apply cost_DONE.
    constructor; bsimp; try assumption.
    unfold CostAux. bsimp. aux_vac.
Qed.

(** Callee wrappers: [eapply] lets unification capture the caller's
    (possibly huge) intermediate state term. *)
Lemma call_DONE : forall q q1,
  CB q q1 -> CostStep q (inf_DONE q1).
Proof.
  intros q q1 HCB. eapply CostStep_pre; [exact HCB|].
  unfold inf_DONE. cbn [CostStep].
  destruct HCB as (_&_&_&_&C5&C6&C7&C8).
  unfold CB, Kq, Wq. bsimp. cb8; try lia; try assumption.
Qed.

Ltac centry :=
  constructor; bsimp; try assumption; try lia.

Lemma call_LENGTH : forall q q1,
  CB q q1 -> 0 <= o_left (q_ob q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  h_mode (s_hdr (q_st q1)) = M_LENGTH ->
  CostStep q (inf_LENGTH q1).
Proof.
  intros q q1 HCB Hlf Hho Hby Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&C5&C6&C7&C8).
  apply cost_LENGTH; [constructor; assumption | exact Hm].
Qed.

Lemma cost_CHECK :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_CHECK ->
  CostStep q (inf_CHECK q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_CHECK. cbv zeta.
  destruct (Z.eqb (h_wrap (s_hdr (q_st q))) 0).
  - eapply call_LENGTH;
      [| bsimp; exact Hleft | bsimp; exact Hho | bsimp; exact Hby
       | bsimp; reflexivity].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
  - destruct (inf_nb 32 (q_br q)) as [b|b] eqn:En;
      pose proof (inf_nb_brok 32 (q_br q)) as HN; rewrite En in HN.
    + destruct HN as (E1&E2&E3&E4&E5).
      destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
                && negb (Z.eqb (q_out q - o_left (q_ob q)) 0));
      cbv beta iota;
      (destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
                 && negb (Z.eqb _ _));
       [ (* qbad *)
         cbn [CostStep]; unfold CB, Kq, Wq, cpend; bsimp;
         rewrite !Hm; cbv beta iota;
         cb8; try lia;
         unfold CostAux; bsimp; aux_vac
       | eapply call_LENGTH;
         [ unfold CB, Kq, Wq, cpend; bsimp; rewrite !Hm; cbv beta iota;
           cb8; try lia;
           unfold CostAux; bsimp; aux_vac
         | bsimp; exact Hleft
         | bsimp; lia
         | bsimp; intros j; rewrite E2; apply Hby
         | bsimp; reflexivity ] ]).
    + cbn [CostStep]. apply CB_qset_br; assumption.
Qed.

Lemma cost_COPY :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_COPY ->
  CostStep q (inf_COPY q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_COPY. cbv zeta.
  destruct (Z.eqb (u_length (s_cur (q_st q))) 0).
  - (* cp = 0: to TYPE *)
    cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
    rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
  - set (c1 := if Z.ltb (br_have (q_br q)) (u_length (s_cur (q_st q)))
               then br_have (q_br q) else u_length (s_cur (q_st q))).
    assert (Hc1 : 0 <= c1 /\ c1 <= br_have (q_br q)
                  /\ c1 <= u_length (s_cur (q_st q))).
    { unfold c1.
      destruct (Z.ltb_spec (br_have (q_br q)) (u_length (s_cur (q_st q))));
        lia. }
    set (c2 := if Z.ltb (o_left (q_ob q)) c1 then o_left (q_ob q) else c1).
    assert (Hc2 : 0 <= c2 /\ c2 <= br_have (q_br q)
                  /\ c2 <= u_length (s_cur (q_st q))).
    { unfold c2. destruct (Z.ltb_spec (o_left (q_ob q)) c1); lia. }
    destruct (Z.eqb c2 0).
    + cbn [CostStep]. unfold CB. cb8; try assumption; try lia.
    + cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
      rewrite !Hm. cbv beta iota.
      pose proof (u32_nonneg (u_length (s_cur (q_st q)) - c2)).
      cb8; try lia.
      unfold CostAux. bsimp. rewrite !Hm. aux_vac.
Qed.

Lemma call_COPY : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_COPY ->
  CostStep q (inf_COPY q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_COPY; [constructor; assumption | exact Hm].
Qed.

Lemma cost_COPY_ :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_COPY_ ->
  CostStep q (inf_COPY_ q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_COPY_.
  eapply call_COPY;
    [| bsimp; exact Hh | bsimp; exact Hb | bsimp; exact Hho
     | bsimp; exact Hby | bsimp; exact Hleft | bsimp; reflexivity].
  unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
  cb8; try lia.
  unfold CostAux. bsimp. aux_vac.
Qed.

Lemma call_COPY_ : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_COPY_ ->
  CostStep q (inf_COPY_ q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_COPY_; [constructor; assumption | exact Hm].
Qed.

Lemma cost_STORED :
  forall c q, CEntry q -> h_mode (s_hdr (q_st q)) = M_STORED ->
  CostStep q (inf_STORED c q).
Proof.
  intros c q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  assert (Hk : 0 <= Z.land (br_bits (q_br q)) 7 <= br_bits (q_br q)).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
    change (2 ^ 3) with 8.
    pose proof (Z.mod_pos_bound (br_bits (q_br q)) 8 ltac:(lia)).
    assert (br_bits (q_br q) mod 8 <= br_bits (q_br q))
      by (apply Z.mod_le; lia).
    lia. }
  unfold inf_STORED. cbv zeta.
  destruct (inf_nb 32 (br_bytebits (q_br q))) as [b|b] eqn:En;
    pose proof (inf_nb_brok 32 (br_bytebits (q_br q))) as HN;
    rewrite En in HN;
    unfold brok, br_bytebits, br_dropbits in HN;
    cbn [br_have br_bits br_in br_hold] in HN;
    destruct HN as (E1&E2&E3&E4&E5).
  - destruct (negb (Z.eqb (Z.land (br_hold b) 65535)
                    (Z.lxor (Z.shiftr (br_hold b) 16) 65535))).
    + (* qbad *)
      cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
      rewrite !Hm. cbv beta iota.
      cb8; try lia; try (apply E3; lia); try (apply E4; lia).
      unfold CostAux. bsimp. aux_vac.
    + assert (Hlen : 0 <= Z.land (u32 (br_hold b)) 65535)
        by (apply Z.land_nonneg; right; lia).
      destruct (Z.eqb (n_flush c) Z_TREES).
      * (* InfLeave q1 *)
        cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
        rewrite !Hm. cbv beta iota.
        cb8; try lia; try (apply E3; lia); try (apply E4; lia).
        unfold CostAux. bsimp. aux_vac.
      * eapply call_COPY_;
          [| bsimp; apply E3; lia | bsimp; lia | bsimp; lia
           | bsimp; intros j; rewrite E2; apply Hby
           | bsimp; exact Hleft | bsimp; reflexivity].
        unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
        cb8; try lia; try (apply E3; lia); try (apply E4; lia).
        unfold CostAux. bsimp. aux_vac.
  - cbn [CostStep].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia; try (apply E3; lia); try (apply E4; lia).
    unfold CostAux. bsimp. rewrite !Hm. aux_vac.
Qed.

(* ==========================================================================
   10.  The block-header chain: TYPEDO (entered from TYPE without a mode
        write), TYPE, DICT, DICTID.
   ========================================================================== *)

Lemma cost_TYPEDO :
  forall c q, CEntry q ->
  h_mode (s_hdr (q_st q)) = M_TYPE \/ h_mode (s_hdr (q_st q)) = M_TYPEDO ->
  CostStep q (inf_TYPEDO c q).
Proof.
  intros c q CE Hm2. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  assert (Hcp : cpend (q_st q) = 0)
    by (unfold cpend; destruct Hm2 as [Hm|Hm]; rewrite Hm; reflexivity).
  assert (Hax : forall s', h_mode (s_hdr s') = h_mode (s_hdr (q_st q)) ->
            CostAux s').
  { intros s' Hs. unfold CostAux. rewrite Hs.
    destruct Hm2 as [Hm|Hm]; rewrite Hm;
      (split; [intros HXv; discriminate | intros [HXv|[HXv|HXv]]; discriminate]). }
  assert (Hk : 0 <= Z.land (br_bits (q_br q)) 7 <= br_bits (q_br q)).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
    change (2 ^ 3) with 8.
    pose proof (Z.mod_pos_bound (br_bits (q_br q)) 8 ltac:(lia)).
    assert (br_bits (q_br q) mod 8 <= br_bits (q_br q))
      by (apply Z.mod_le; lia).
    lia. }
  unfold inf_TYPEDO. cbv zeta.
  destruct (negb (Z.eqb (h_last (s_hdr (q_st q))) 0)).
  - (* to CHECK via bytebits *)
    cbn [CostStep]. unfold CB, Kq, Wq. bsimp. rewrite Hcp.
    unfold br_bytebits, br_dropbits. bsimp.
    cb8; try lia.
    + unfold cpend. bsimp. lia.
    + unfold CostAux. bsimp. aux_vac.
  - destruct (inf_nb 3 (q_br q)) as [b|b] eqn:En;
      pose proof (inf_nb_brok 3 (q_br q)) as HN; rewrite En in HN;
      unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
    + pose proof (inf_nb_ok _ _ _ En) as Hok.
      destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 0).
      * (* stored *)
        cbn [CostStep]. unfold CB, Kq, Wq. bsimp. rewrite Hcp.
        unfold br_dropbits. bsimp.
        cb8; try lia; try (apply E3; lia).
        { unfold cpend. bsimp. lia. }
        unfold CostAux. bsimp. aux_vac.
      * destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 1).
        -- destruct (Z.eqb (n_flush c) Z_TREES).
           ++ cbn [CostStep]. unfold CB, Kq, Wq. bsimp. rewrite Hcp.
              unfold br_dropbits, fixedtables. bsimp.
              cb8; try lia; try (apply E3; lia).
              { unfold cpend. bsimp. lia. }
              unfold CostAux. bsimp. aux_vac.
           ++ cbn [CostStep]. unfold CB, Kq, Wq. bsimp. rewrite Hcp.
              unfold br_dropbits, fixedtables. bsimp.
              cb8; try lia; try (apply E3; lia).
              { unfold cpend. bsimp. lia. }
              unfold CostAux. bsimp. aux_vac.
        -- destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 2).
           ++ cbn [CostStep]. unfold CB, Kq, Wq. bsimp. rewrite Hcp.
              unfold br_dropbits. bsimp.
              cb8; try lia; try (apply E3; lia).
              { unfold cpend. bsimp. lia. }
              unfold CostAux. bsimp. aux_vac.
           ++ cbn [CostStep]. unfold CB, Kq, Wq. bsimp. rewrite Hcp.
              unfold br_dropbits. bsimp.
              cb8; try lia; try (apply E3; lia).
              { unfold cpend. bsimp. lia. }
              unfold CostAux. bsimp. aux_vac.
    + cbn [CostStep].
      eapply CB_qset_br; try assumption.
      unfold brok. repeat split; assumption.
Qed.

Lemma cost_TYPE :
  forall c q, CEntry q -> h_mode (s_hdr (q_st q)) = M_TYPE ->
  CostStep q (inf_TYPE c q).
Proof.
  intros c q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_TYPE.
  destruct (Z.eqb (n_flush c) Z_BLOCK || Z.eqb (n_flush c) Z_TREES).
  - cbn [CostStep]. unfold CB. cb8; try assumption; try lia.
  - apply cost_TYPEDO; [exact CE | left; exact Hm].
Qed.

Lemma call_TYPE : forall c q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_TYPE ->
  CostStep q (inf_TYPE c q1).
Proof.
  intros c q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_TYPE; [constructor; assumption | exact Hm].
Qed.

Lemma cost_DICT :
  forall c q, CEntry q -> h_mode (s_hdr (q_st q)) = M_DICT ->
  CostStep q (inf_DICT c q).
Proof.
  intros c q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_DICT.
  destruct (Z.eqb (h_havedict (s_hdr (q_st q))) 0).
  - cbn [CostStep]. unfold CB, Kq, Wq, cpend, q_restore. bsimp.
    rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. rewrite !Hm. aux_vac.
  - eapply call_TYPE;
      [| bsimp; exact Hh | bsimp; exact Hb | bsimp; exact Hho
       | bsimp; exact Hby | bsimp; exact Hleft | bsimp; reflexivity].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
Qed.

Lemma call_DICT : forall c q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_DICT ->
  CostStep q (inf_DICT c q1).
Proof.
  intros c q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_DICT; [constructor; assumption | exact Hm].
Qed.

Lemma cost_DICTID :
  forall c q, CEntry q -> h_mode (s_hdr (q_st q)) = M_DICTID ->
  CostStep q (inf_DICTID c q).
Proof.
  intros c q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_DICTID.
  destruct (inf_nb 32 (q_br q)) as [b|b] eqn:En;
    pose proof (inf_nb_brok 32 (q_br q)) as HN; rewrite En in HN;
    unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
  - eapply call_DICT;
      [| bsimp; apply E3; lia | bsimp; lia | bsimp; lia
       | bsimp; intros j; rewrite E2; apply Hby
       | bsimp; exact Hleft | bsimp; reflexivity].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    unfold br_initbits. bsimp.
    cb8; try lia; try (apply E3; lia).
    unfold CostAux. bsimp. aux_vac.
  - cbn [CostStep].
    eapply CB_qset_br; try assumption.
    unfold brok. repeat split; assumption.
Qed.

(* ==========================================================================
   11.  The gzip header chain: HCRC <- COMMENT <- NAME <- EXTRA <- EXLEN
        <- OS <- TIME <- FLAGS <- HEAD.
   ========================================================================== *)

Lemma gz_strz_bounds :
  forall f a i have copy copy' len,
    gz_strz f a i have copy = Some (copy', len) ->
    copy < copy' /\ (copy + 1 <= have -> copy' <= have).
Proof.
  induction f as [|f IH]; intros a i have copy copy' len H;
    cbn [gz_strz] in H; [discriminate|].
  destruct (negb (Z.eqb (a i) 0) && Z.ltb (copy + 1) have) eqn:G.
  - apply andb_prop in G as [_ G2]. apply Z.ltb_lt in G2.
    apply IH in H as [IH1 IH2].
    split; [lia | intros _; apply IH2; lia].
  - injection H as <- <-. split; [lia | intros; lia].
Qed.

Lemma cost_HCRC :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_HCRC ->
  CostStep q (inf_HCRC q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_HCRC. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)).
  - destruct (inf_nb 16 (q_br q)) as [b|b] eqn:En;
      pose proof (inf_nb_brok 16 (q_br q)) as HN; rewrite En in HN;
      unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
    + destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
                && negb (Z.eqb (br_hold b)
                          (Z.land (h_check (s_hdr (q_st q))) 65535))).
      * cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
        rewrite !Hm. cbv beta iota.
        cb8; try lia; try (apply E3; lia).
        unfold CostAux. bsimp. aux_vac.
      * cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
        rewrite !Hm. cbv beta iota. unfold br_initbits. bsimp.
        cb8; try lia; try (apply E3; lia).
        unfold CostAux. bsimp. aux_vac.
    + cbn [CostStep].
      eapply CB_qset_br; try assumption.
      unfold brok. repeat split; assumption.
  - cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
    rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
Qed.

Lemma call_HCRC : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_HCRC ->
  CostStep q (inf_HCRC q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_HCRC; [constructor; assumption | exact Hm].
Qed.

Lemma cost_COMMENT :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_COMMENT ->
  CostStep q (inf_COMMENT q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_COMMENT. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 4096) 0)).
  - destruct (Z.eqb_spec (br_have (q_br q)) 0) as [Hv0|Hv0].
    { cbn [CostStep]. unfold CB. cb8; try assumption; try lia. }
    destruct (gz_strz (Z.to_nat (br_have (q_br q))) (br_in (q_br q))
                (br_next (q_br q)) (br_have (q_br q)) 0)
      as [[copy len]|] eqn:Es; [|exact I].
    apply gz_strz_bounds in Es as [Ec1 Ec2].
    specialize (Ec2 ltac:(lia)).
    destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
              && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
      cbv beta iota;
      (destruct (negb (Z.eqb len 0));
       [ (* InfLeave q2 *)
         cbn [CostStep]; unfold CB, Kq, Wq, cpend, br_consume; bsimp;
         rewrite !Hm; cbv beta iota;
         cb8; try lia;
         unfold CostAux; bsimp; rewrite !Hm; aux_vac
       | (* fallthrough to HCRC *)
         eapply call_HCRC;
         [ unfold CB, Kq, Wq, cpend, br_consume; bsimp;
           rewrite !Hm; cbv beta iota;
           cb8; try lia;
           unfold CostAux; bsimp; aux_vac
         | unfold br_consume; bsimp; lia
         | unfold br_consume; bsimp; exact Hb
         | unfold br_consume; bsimp; exact Hho
         | unfold br_consume; bsimp; exact Hby
         | bsimp; exact Hleft
         | bsimp; reflexivity ] ]).
  - eapply call_HCRC;
      [| bsimp; exact Hh | bsimp; exact Hb | bsimp; exact Hho
       | bsimp; exact Hby | bsimp; exact Hleft | bsimp; reflexivity].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
Qed.

Lemma call_COMMENT : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_COMMENT ->
  CostStep q (inf_COMMENT q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_COMMENT; [constructor; assumption | exact Hm].
Qed.

Lemma cost_NAME :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_NAME ->
  CostStep q (inf_NAME q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_NAME. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 2048) 0)).
  - destruct (Z.eqb_spec (br_have (q_br q)) 0) as [Hv0|Hv0].
    { cbn [CostStep]. unfold CB. cb8; try assumption; try lia. }
    destruct (gz_strz (Z.to_nat (br_have (q_br q))) (br_in (q_br q))
                (br_next (q_br q)) (br_have (q_br q)) 0)
      as [[copy len]|] eqn:Es; [|exact I].
    apply gz_strz_bounds in Es as [Ec1 Ec2].
    specialize (Ec2 ltac:(lia)).
    destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
              && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
      cbv beta iota;
      (destruct (negb (Z.eqb len 0));
       [ cbn [CostStep]; unfold CB, Kq, Wq, cpend, br_consume; bsimp;
         rewrite !Hm; cbv beta iota;
         cb8; try lia;
         unfold CostAux; bsimp; rewrite !Hm; aux_vac
       | eapply call_COMMENT;
         [ unfold CB, Kq, Wq, cpend, br_consume; bsimp;
           rewrite !Hm; cbv beta iota;
           cb8; try lia;
           unfold CostAux; bsimp; aux_vac
         | unfold br_consume; bsimp; lia
         | unfold br_consume; bsimp; exact Hb
         | unfold br_consume; bsimp; exact Hho
         | unfold br_consume; bsimp; exact Hby
         | bsimp; exact Hleft
         | bsimp; reflexivity ] ]).
  - eapply call_COMMENT;
      [| bsimp; exact Hh | bsimp; exact Hb | bsimp; exact Hho
       | bsimp; exact Hby | bsimp; exact Hleft | bsimp; reflexivity].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
Qed.

Lemma call_NAME : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_NAME ->
  CostStep q (inf_NAME q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_NAME; [constructor; assumption | exact Hm].
Qed.

Lemma cost_EXTRA :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_EXTRA ->
  CostStep q (inf_EXTRA q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_EXTRA. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 1024) 0)).
  - set (copy := if Z.ltb (br_have (q_br q)) (u_length (s_cur (q_st q)))
                 then br_have (q_br q) else u_length (s_cur (q_st q))).
    assert (Hcp : 0 <= copy /\ copy <= br_have (q_br q)
                  /\ copy <= u_length (s_cur (q_st q))).
    { unfold copy.
      destruct (Z.ltb_spec (br_have (q_br q)) (u_length (s_cur (q_st q))));
        lia. }
    destruct (negb (Z.eqb copy 0));
      [ destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
                  && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0))
      |];
      cbv beta iota;
      (destruct (negb (Z.eqb _ 0));
       [ (* InfLeave q2 *)
         cbn [CostStep]; unfold CB, Kq, Wq, cpend, br_consume; bsimp;
         rewrite !Hm; cbv beta iota;
         cb8; try lia;
         unfold CostAux; bsimp; rewrite !Hm; aux_vac
       | eapply call_NAME;
         [ unfold CB, Kq, Wq, cpend, br_consume; bsimp;
           rewrite !Hm; cbv beta iota;
           cb8; try lia;
           unfold CostAux; bsimp; aux_vac
         | unfold br_consume; bsimp; lia
         | unfold br_consume; bsimp; exact Hb
         | unfold br_consume; bsimp; exact Hho
         | unfold br_consume; bsimp; exact Hby
         | bsimp; exact Hleft
         | bsimp; reflexivity ] ]).
  - eapply call_NAME;
      [| bsimp; exact Hh | bsimp; exact Hb | bsimp; exact Hho
       | bsimp; exact Hby | bsimp; exact Hleft | bsimp; reflexivity].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
Qed.

Lemma call_EXTRA : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) -> 0 <= u_length (s_cur (q_st q1)) ->
  h_mode (s_hdr (q_st q1)) = M_EXTRA ->
  CostStep q (inf_EXTRA q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 H4 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&_&C8).
  apply cost_EXTRA; [constructor; assumption | exact Hm].
Qed.

Lemma cost_EXLEN :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_EXLEN ->
  CostStep q (inf_EXLEN q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_EXLEN. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 1024) 0)).
  - destruct (inf_nb 16 (q_br q)) as [b|b] eqn:En;
      pose proof (inf_nb_brok 16 (q_br q)) as HN; rewrite En in HN;
      unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
    + assert (Hhb : 0 <= br_hold b) by (apply E5; assumption).
      destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
                && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
        cbv beta iota;
        (eapply call_EXTRA;
         [ unfold CB, Kq, Wq, cpend, br_initbits; bsimp;
           rewrite !Hm; cbv beta iota;
           cb8; try lia;
           unfold CostAux; bsimp; aux_vac
         | bsimp; apply E3; lia
         | bsimp; lia
         | bsimp; lia
         | bsimp; intros j; rewrite E2; apply Hby
         | bsimp; exact Hleft
         | bsimp; lia
         | bsimp; reflexivity ]).
    + cbn [CostStep].
      eapply CB_qset_br; try assumption.
      unfold brok. repeat split; assumption.
  - eapply call_EXTRA;
      [| bsimp; exact Hh | bsimp; exact Hb | bsimp; exact Hho
       | bsimp; exact Hby | bsimp; exact Hleft | bsimp; exact Hl
       | bsimp; reflexivity].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
Qed.

Lemma call_EXLEN : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_EXLEN ->
  CostStep q (inf_EXLEN q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_EXLEN; [constructor; assumption | exact Hm].
Qed.

Lemma cost_OS :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_OS ->
  CostStep q (inf_OS q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_OS. cbv zeta.
  destruct (inf_nb 16 (q_br q)) as [b|b] eqn:En;
    pose proof (inf_nb_brok 16 (q_br q)) as HN; rewrite En in HN;
    unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
  - destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
              && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
      cbv beta iota;
      (eapply call_EXLEN;
       [ unfold CB, Kq, Wq, cpend, br_initbits; bsimp;
         rewrite !Hm; cbv beta iota;
         cb8; try lia;
         unfold CostAux; bsimp; aux_vac
       | bsimp; apply E3; lia
       | bsimp; lia
       | bsimp; lia
       | bsimp; intros j; rewrite E2; apply Hby
       | bsimp; exact Hleft
       | bsimp; reflexivity ]).
  - cbn [CostStep].
    eapply CB_qset_br; try assumption.
    unfold brok. repeat split; assumption.
Qed.

Lemma call_OS : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_OS ->
  CostStep q (inf_OS q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_OS; [constructor; assumption | exact Hm].
Qed.

Lemma cost_TIME :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_TIME ->
  CostStep q (inf_TIME q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_TIME. cbv zeta.
  destruct (inf_nb 32 (q_br q)) as [b|b] eqn:En;
    pose proof (inf_nb_brok 32 (q_br q)) as HN; rewrite En in HN;
    unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
  - destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
              && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
      cbv beta iota;
      (eapply call_OS;
       [ unfold CB, Kq, Wq, cpend, br_initbits; bsimp;
         rewrite !Hm; cbv beta iota;
         cb8; try lia;
         unfold CostAux; bsimp; aux_vac
       | bsimp; apply E3; lia
       | bsimp; lia
       | bsimp; lia
       | bsimp; intros j; rewrite E2; apply Hby
       | bsimp; exact Hleft
       | bsimp; reflexivity ]).
  - cbn [CostStep].
    eapply CB_qset_br; try assumption.
    unfold brok. repeat split; assumption.
Qed.

Lemma call_TIME : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_TIME ->
  CostStep q (inf_TIME q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_TIME; [constructor; assumption | exact Hm].
Qed.

Lemma cost_FLAGS :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_FLAGS ->
  CostStep q (inf_FLAGS q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_FLAGS. cbv zeta.
  destruct (inf_nb 16 (q_br q)) as [b|b] eqn:En;
    pose proof (inf_nb_brok 16 (q_br q)) as HN; rewrite En in HN;
    unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
  - destruct (negb (Z.eqb (Z.land (h_flags _) 255) Z_DEFLATED)).
    { cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
      rewrite !Hm. cbv beta iota.
      cb8; try lia; try (apply E3; lia).
      unfold CostAux. bsimp. aux_vac. }
    destruct (negb (Z.eqb (Z.land (h_flags _) 57344) 0)).
    { cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
      rewrite !Hm. cbv beta iota.
      cb8; try lia; try (apply E3; lia).
      unfold CostAux. bsimp. aux_vac. }
    destruct (negb (Z.eqb (Z.land (h_flags _) 512) 0)
              && negb (Z.eqb (Z.land (h_wrap _) 4) 0));
      cbv beta iota;
      (eapply call_TIME;
       [ unfold CB, Kq, Wq, cpend, br_initbits; bsimp;
         rewrite !Hm; cbv beta iota;
         cb8; try lia;
         unfold CostAux; bsimp; aux_vac
       | bsimp; apply E3; lia
       | bsimp; lia
       | bsimp; lia
       | bsimp; intros j; rewrite E2; apply Hby
       | bsimp; exact Hleft
       | bsimp; reflexivity ]).
  - cbn [CostStep].
    eapply CB_qset_br; try assumption.
    unfold brok. repeat split; assumption.
Qed.

Lemma cost_HEAD :
  forall c q, CEntry q -> h_mode (s_hdr (q_st q)) = M_HEAD ->
  CostStep q (inf_HEAD c q).
Proof.
  intros c q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_HEAD. cbv zeta.
  destruct (Z.eqb (h_wrap (s_hdr (q_st q))) 0).
  - (* raw: to TYPEDO *)
    eapply CostStep_pre with (q1 := qmode q M_TYPEDO).
    { unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
      cb8; try lia.
      unfold CostAux. bsimp. aux_vac. }
    apply cost_TYPEDO; [| right; bsimp; reflexivity].
    constructor; bsimp; try assumption.
    unfold CostAux. bsimp. aux_vac.
  - destruct (inf_nb 16 (q_br q)) as [b|b] eqn:En;
      pose proof (inf_nb_brok 16 (q_br q)) as HN; rewrite En in HN;
      unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
    + destruct (negb (Z.eqb (Z.land (h_wrap _) 2) 0)
                && Z.eqb (br_hold b) 35615).
      { (* gzip magic: to FLAGS *)
        destruct (Z.eqb (w_wbits (s_win (q_st q))) 0); cbv beta iota;
          (cbn [CostStep]; unfold CB, Kq, Wq, cpend, br_initbits; bsimp;
           rewrite !Hm; cbv beta iota;
           cb8; try lia; try (apply E3; lia);
           unfold CostAux; bsimp; aux_vac). }
      destruct (Z.eqb (Z.land (h_wrap _) 1) 0
                || negb (Z.eqb ((Z.shiftl (br_bits_of 8 b) 8
                                 + Z.shiftr (br_hold b) 8) mod 31) 0)).
      { cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
        rewrite !Hm. cbv beta iota.
        cb8; try lia; try (apply E3; lia).
        unfold CostAux. bsimp. aux_vac. }
      destruct (negb (Z.eqb (br_bits_of 4 b) Z_DEFLATED)).
      { cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
        rewrite !Hm. cbv beta iota.
        cb8; try lia; try (apply E3; lia).
        unfold CostAux. bsimp. aux_vac. }
      pose proof (inf_nb_ok _ _ _ En) as Hok.
      destruct (Z.eqb (w_wbits (s_win (q_st q))) 0); cbv beta iota;
        (destruct (Z.ltb 15 _ || Z.ltb _ _); cbv beta iota;
         [ (* window-size bad *)
           cbn [CostStep]; unfold CB, Kq, Wq, cpend, br_dropbits; bsimp;
           rewrite !Hm; cbv beta iota;
           cb8; try lia; try (apply E3; lia);
           unfold CostAux; bsimp; aux_vac
         | (* to TYPE or DICTID *)
           destruct (Z.eqb (Z.land (br_hold (br_dropbits 4 b)) 512) 0);
           cbv beta iota;
           (cbn [CostStep];
            unfold CB, Kq, Wq, cpend, br_initbits, br_dropbits; bsimp;
            rewrite !Hm; cbv beta iota;
            cb8; try lia; try (apply E3; lia);
            unfold CostAux; bsimp; aux_vac) ]).
    + cbn [CostStep].
      eapply CB_qset_br; try assumption.
      unfold brok. repeat split; assumption.
Qed.

(* ==========================================================================
   12.  The fast node: the 258-rate output cost of [if_model].

   Mirrors the landed cmono walk ([StepPres.if_dolen_cmono] etc.) with a
   STRICT conclusion — every symbol spends at least its root code's bits
   — and couples it with [trip_facts]'s per-trip 258-byte write cap. *)

Lemma if_dolen_cost :
  forall f c s v n,
    (forall i, 0 <= i < n -> 1 <= c_bits (f_lcode c i) <= 15) ->
    (forall i, 0 <= c_bits (f_dcode c i) <= 15) ->
    chain_fit lc_chains (f_lcode c) (f_lmask c) ->
    chain_fit dc_chains (f_dcode c) (f_dmask c) ->
    lcode_two_level c -> dcode_two_level c ->
    (lc_chains (c_op (f_lcode c v)) = true ->
       exists x, v = Z.land x (f_lmask c)) ->
    lcode_len_bounded_upto c n -> lcode_index_range n c ->
    0 <= v < n ->
    c_bits (f_lcode c v) <= f_bits s ->
    0 <= f_bits s <= 40 ->
    (15 <= f_bits s \/ lc_chains (c_op (f_lcode c v)) = false) ->
    match if_dolen f c s (f_lcode c v) with
    | BodyOk s' | BodyEob s' | BodyBad s' _ =>
        8 * f_in s - f_bits s + c_bits (f_lcode c v)
          <= 8 * f_in s' - f_bits s'
    | BodyFuel => True
    end.
Proof.
  induction f as [|f IH]; intros c s v n Hlb Hdb Hlf Hdf Hlt Hdt Hwv Hup Hir
    Hv Hcov Hrange Hdisj; cbn [if_dolen]; [exact I|].
  pose proof (Hlb v Hv) as Hvb.
  pose proof (if_drop_bud c s (c_bits (f_lcode c v))
                ltac:(lia) ltac:(lia)) as (Ehd & Bhd).
  assert (Fhd : f_in (if_drop (c_bits (f_lcode c v)) s) = f_in s)
    by reflexivity.
  set (s1 := if_drop (c_bits (f_lcode c v)) s) in *.
  destruct (Z.eqb (c_op (f_lcode c v)) 0) eqn:E0.
  - cbv iota. cbn [if_put f_bits f_in]. lia.
  - destruct (negb (Z.eqb (Z.land (c_op (f_lcode c v)) 16) 0)) eqn:E16.
    + set (e := Z.land (c_op (f_lcode c v)) 15).
      assert (He : 0 <= e <= 15) by (unfold e; apply land15_range).
      assert (He8 : e <= 8).
      { pose proof (Hup v Hv) as Hok. unfold lc_len_ok in Hok.
        apply Bool.negb_true_iff, Z.eqb_neq in E16.
        destruct (Hok E16) as (H3 & H258). fold e in H258.
        destruct (Z.le_gt_cases e 8) as [H|H]; [exact H|]. exfalso.
        assert (H29 : 2 ^ 9 <= 2 ^ e) by (apply Z.pow_le_mono_r; lia).
        rewrite Z.shiftl_1_l in H258. cbn in H29. lia. }
      destruct (Z.eqb e 0) eqn:Ee0.
      * apply Z.eqb_eq in Ee0. cbv iota.
        pose proof (if_refill15_bud c s1 ltac:(lia))
          as (_ & _ & _ & _ & _ & Hrng).
        pose proof (if_refill15_ge15 c s1 ltac:(lia)) as Hge15.
        pose proof (if_refill15_cmono c s1) as Crf.
        set (s3 := if_refill15 c s1) in *. clearbody s3.
        pose proof (Hdb (Z.land (f_hold s3) (f_dmask c))) as Hdc.
        assert (Hd15 : 15 <= f_bits s3
                       \/ dc_chains (c_op (f_dcode c
                            (Z.land (f_hold s3) (f_dmask c)))) = false)
          by (left; lia).
        pose proof (if_dodist_cmono tbl_fuel c (c_val (f_lcode c v)) s3
                      (Z.land (f_hold s3) (f_dmask c))
                      Hdb Hdf Hdt ltac:(intros _; eexists; reflexivity)
                      ltac:(lia) ltac:(lia) Hd15) as HD.
        destruct (if_dodist tbl_fuel c (c_val (f_lcode c v)) s3
                    (f_dcode c (Z.land (f_hold s3) (f_dmask c))))
          as [s'|s'|s' m|]; cbv iota in HD |- *; try exact I; lia.
      * apply Z.eqb_neq in Ee0. cbv iota.
        set (sa := if Z.ltb (f_bits s1) e then if_load1 c s1 else s1).
        assert (Hsa : e <= f_bits sa /\ f_bits sa <= 40
                      /\ 8 * f_in sa - f_bits sa = 8 * f_in s1 - f_bits s1).
        { unfold sa. destruct (Z.ltb_spec (f_bits s1) e) as [Hltb|Hgeb].
          - destruct (if_load1_bud c s1) as (_ & B1).
            cbn [if_load1 f_in] in *. repeat split; lia.
          - repeat split; lia. }
        destruct Hsa as (Hgea & Hba & Hca).
        pose proof (if_drop_bud c sa e ltac:(lia) ltac:(lia)) as (_ & Be).
        assert (Fe : f_in (if_drop e sa) = f_in sa) by reflexivity.
        set (s2 := if_drop e sa) in *.
        pose proof (if_refill15_bud c s2 ltac:(lia))
          as (_ & _ & _ & _ & _ & Hrng).
        pose proof (if_refill15_ge15 c s2 ltac:(lia)) as Hge15.
        pose proof (if_refill15_cmono c s2) as Crf.
        set (s3 := if_refill15 c s2) in *. clearbody s3.
        pose proof (Hdb (Z.land (f_hold s3) (f_dmask c))) as Hdc.
        assert (Hd15 : 15 <= f_bits s3
                       \/ dc_chains (c_op (f_dcode c
                            (Z.land (f_hold s3) (f_dmask c)))) = false)
          by (left; lia).
        pose proof (if_dodist_cmono tbl_fuel c
                      (c_val (f_lcode c v) + if_low e sa) s3
                      (Z.land (f_hold s3) (f_dmask c))
                      Hdb Hdf Hdt ltac:(intros _; eexists; reflexivity)
                      ltac:(lia) ltac:(lia) Hd15) as HD.
        destruct (if_dodist tbl_fuel c
                    (c_val (f_lcode c v) + if_low e sa) s3
                    (f_dcode c (Z.land (f_hold s3) (f_dmask c))))
          as [s'|s'|s' m|]; cbv iota in HD |- *; try exact I; lia.
    + destruct (Z.eqb (Z.land (c_op (f_lcode c v)) 64) 0) eqn:E64.
      * assert (Hch : lc_chains (c_op (f_lcode c v)) = true).
        { unfold lc_chains.
          apply Bool.negb_true_iff in E0.
          apply Bool.negb_false_iff in E16.
          rewrite E0, E16, E64. reflexivity. }
        assert (H15 : 15 <= f_bits s)
          by (destruct Hdisj as [H|H]; [exact H | congruence]).
        destruct (Hwv Hch) as (xw & Hxw).
        pose proof (Hlf v xw s1 Hxw Hch) as Hf.
        pose proof (Hlt v xw s1 Hxw Hch) as Hnc.
        destruct Hir as (Hroot & Hchain).
        pose proof (Hchain v s1 Hv Hch) as Hvin.
        pose proof (Hlb _ Hvin) as Hcb.
        pose proof (IH c s1
                      (c_val (f_lcode c v) + if_low (c_op (f_lcode c v)) s1)
                      n Hlb Hdb Hlf Hdf Hlt Hdt
                      ltac:(intros Hc; congruence) Hup
                      (conj Hroot Hchain) Hvin ltac:(lia) ltac:(lia)
                      (or_intror Hnc)) as HR.
        destruct (if_dolen f c s1
                    (f_lcode c (c_val (f_lcode c v)
                                + if_low (c_op (f_lcode c v)) s1)))
          as [s'|s'|s' m|]; cbv iota in HR |- *; try exact I; lia.
      * destruct (negb (Z.eqb (Z.land (c_op (f_lcode c v)) 32) 0));
          cbv iota; lia.
Qed.

Lemma if_body_cost :
  forall c s n,
    if_walk_ok c n -> 0 <= f_bits s <= 40 ->
    match if_body c s with
    | BodyOk s' | BodyEob s' | BodyBad s' _ =>
        8 * f_in s - f_bits s + 1 <= 8 * f_in s' - f_bits s'
    | BodyFuel => True
    end.
Proof.
  intros c s n Hwalk Hb. unfold if_body. cbv zeta.
  destruct Hwalk as (Hlb & Hdb & Hlf & Hdf & Hlex & Hdex & Hlt & Hdt
                     & Hup & Hir & Hwn).
  pose proof (if_refill15_cmono c s) as Crf.
  pose proof (if_refill15_bud c s Hb) as (_ & _ & _ & _ & _ & Hrng).
  pose proof (if_refill15_ge15 c s ltac:(lia)) as Hge15.
  destruct Hir as (Hroot & Hchain).
  set (s0 := if_refill15 c s) in *. clearbody s0.
  pose proof (Hroot s0) as Hv0.
  pose proof (Hlb _ Hv0) as Hw0.
  pose proof (if_dolen_cost tbl_fuel c s0
                (Z.land (f_hold s0) (f_lmask c)) n
                Hlb Hdb Hlf Hdf Hlt Hdt
                ltac:(intros _; eexists; reflexivity)
                Hup (conj Hroot Hchain) Hv0 ltac:(lia) ltac:(lia)
                (or_introl Hge15)) as HD.
  destruct (if_dolen tbl_fuel c s0
              (f_lcode c (Z.land (f_hold s0) (f_lmask c))))
    as [s'|s'|s' m|]; cbv iota in HD |- *; try exact I; lia.
Qed.

Lemma if_step_cost :
  forall c s n,
    if_walk_ok c n -> 0 <= f_bits s <= 40 ->
    match if_step c s with
    | IfCont s' | IfStop s' | IfEob s' | IfBad s' _ =>
        8 * f_in s - f_bits s + 1 <= 8 * f_in s' - f_bits s'
    | IfFuel => True
    end.
Proof.
  intros c s n Hwalk Hb. rewrite if_step_unfold.
  pose proof (if_body_cost c s n Hwalk Hb) as HB.
  destruct (if_body c s) as [s1|s1|s1 m|]; cbv beta iota in HB |- *;
    [destruct (if_guard c s1); exact HB | exact HB | exact HB | exact I].
Qed.

Lemma if_loop_cost :
  forall m c s n r,
    if_walk_ok c n -> 0 <= f_bits s <= 40 ->
    if_loop m c s = Some r ->
    match r with
    | IfStop s' | IfEob s' | IfBad s' _ =>
        f_out s' - f_out s
          <= 258 * ((8 * f_in s' - f_bits s') - (8 * f_in s - f_bits s))
    | IfCont _ => True
    | IfFuel => True
    end.
Proof.
  induction m as [|m IH]; intros c s n r Hwalk Hb H;
    [cbn [if_loop] in H; discriminate|].
  rewrite if_loop_S in H.
  pose proof (if_step_cost c s n Hwalk Hb) as HS.
  pose proof (if_step_bud c s n Hwalk Hb) as HT.
  destruct (if_step c s) as [s1|s1|s1|s1 m1|] eqn:ES.
  - destruct HT as (T1 & T2 & T3 & T4 & T5).
    pose proof (IH c s1 n r Hwalk T3 H) as HR.
    destruct r as [s'|s'|s'|s' m2|]; try exact I; lia.
  - injection H as H; subst r. cbv beta iota.
    destruct HT as (T1 & T2 & T3 & T4 & T5). lia.
  - injection H as H; subst r. cbv beta iota.
    destruct HT as (T1 & T2 & T3 & T4 & T5). lia.
  - injection H as H; subst r. cbv beta iota.
    destruct HT as (T1 & T2 & T3 & T4 & T5). lia.
  - injection H as H; subst r. cbv beta iota. exact I.
Qed.

Lemma if_model_cost :
  forall a,
    if_wf_lax a -> if_wf_tbl a ->
    a_avail_in a <= 4294967290 -> a_avail_out a <= 4294967295 ->
    match if_model a with
    | None => True
    | Some y =>
        y_out y - a_next_out a
          <= 258 * ((8 * a_avail_in a + a_bits a)
                    - (8 * y_avail_in y + y_bits y))
        /\ a_next_out a <= y_out y
        /\ y_out y + y_avail_out y = a_next_out a + a_avail_out a
    end.
Proof.
  intros a Hwf Htbl Hain Haout.
  destruct (if_wf_walk_ok a Hwf Htbl) as (n & Hwalk).
  pose proof Hwf as (Hain6 & Haout258 & Hbits & _).
  pose proof (if_walk_ok_ctx_wf _ _ Hwalk) as Hcwf.
  destruct (if_loop_total (Z.to_nat (f_end (if_ctx a) - f_out (if_st0 a)))
              (if_ctx a) (if_st0 a) Hcwf ltac:(lia)) as (r & Heq & Hd).
  assert (Hb0 : 0 <= f_bits (if_st0 a) <= 40) by (cbn [if_st0 f_bits]; lia).
  assert (Hin0 : f_in (if_st0 a) < f_last (if_ctx a))
    by (cbn [if_st0 f_in if_ctx f_last]; lia).
  assert (Hout0 : f_out (if_st0 a) < f_end (if_ctx a))
    by (cbn [if_st0 f_out if_ctx f_end]; lia).
  pose proof (if_loop_bud _ _ _ n r Hwalk Hb0 Hin0 Hout0 Heq) as HL.
  pose proof (if_loop_cost _ _ _ n r Hwalk Hb0 Heq) as HK.
  assert (HL0 : f_last (if_ctx a) = a_next_in a + (a_avail_in a - 5))
    by reflexivity.
  assert (HE0 : f_end (if_ctx a) = a_next_out a + (a_avail_out a - 257))
    by reflexivity.
  assert (HI0 : f_in (if_st0 a) = a_next_in a) by reflexivity.
  assert (HO0 : f_out (if_st0 a) = a_next_out a) by reflexivity.
  assert (HB0e : f_bits (if_st0 a) = a_bits a) by reflexivity.
  unfold if_model. cbv zeta. rewrite Heq.
  destruct r as [s'|s'|s'|s' m0|]; cbv beta iota in HK |- *;
    [exact I| | | |exact I];
    destruct HL as (L1 & L2 & L3 & L4 & L5 & L6);
    (unfold if_finish; cbv zeta;
     cbn [y_avail_in y_bits y_avail_out y_hold y_out];
     set (l := Z.shiftr (f_bits s') 3) in *;
     assert (Hl : l = f_bits s' / 8)
       by (unfold l; rewrite Z.shiftr_div_pow2 by lia; reflexivity);
     assert (Hlr : 0 <= l <= 5)
       by (rewrite Hl; split;
           [apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia]);
     assert (Hsh : Z.shiftl l 3 = 8 * l)
       by (rewrite Z.shiftl_mul_pow2 by lia; lia);
     assert (Hbm : 0 <= f_bits s' - Z.shiftl l 3 <= 7)
       by (rewrite Hsh, Hl;
           pose proof (Z.mod_pos_bound (f_bits s') 8 ltac:(lia));
           pose proof (Z.div_mod (f_bits s') 8 ltac:(lia)); lia);
     rewrite (u32_id (f_bits s' - Z.shiftl l 3)) by lia;
     set (i := f_in s' - l) in *;
     assert (Hi : i = f_in s' - l) by reflexivity;
     assert (Hi_hi : i <= f_last (if_ctx a) + 5)
       by (assert (H8i : 8 * i = (8 * f_in s' - f_bits s')
                                 + (f_bits s' - Z.shiftl l 3))
             by (rewrite Hsh; unfold i; lia); lia);
     assert (Hi_lo : a_next_in a - 5 <= i) by (unfold i; lia);
     assert (Havin : (if Z.ltb i (f_last (if_ctx a))
                      then 5 + (f_last (if_ctx a) - i)
                      else 5 - (i - f_last (if_ctx a)))
                     = 5 + (f_last (if_ctx a) - i))
       by (destruct (Z.ltb i (f_last (if_ctx a))); lia);
     rewrite Havin;
     rewrite (u32_id (5 + (f_last (if_ctx a) - i))) by lia;
     assert (Havout : (if Z.ltb (f_out s') (f_end (if_ctx a))
                       then 257 + (f_end (if_ctx a) - f_out s')
                       else 257 - (f_out s' - f_end (if_ctx a)))
                      = 257 + (f_end (if_ctx a) - f_out s'))
       by (destruct (Z.ltb (f_out s') (f_end (if_ctx a))); lia);
     rewrite Havout;
     rewrite (u32_id (257 + (f_end (if_ctx a) - f_out s'))) by lia;
     repeat split; try lia).
Qed.

(* ==========================================================================
   13.  LEN and its fallthroughs, under the sweep's two named residuals.

   [Hsel] is the slow-decode selected-entry contract: the root half is
   provable today (masked index + [if_wf_tbl]'s in-range width clause);
   the chained half rides the Q1 relativisation's NAMED OPEN residual
   [SubTblPointersBelowUsed] (InflateFast.v:663, port-draft in
   LcodeRelCheck.v) — the sub-table-pointer range fact.  Parked as a
   Section premise per R6 option (a), like [DynTblOk] itself.
   ========================================================================== *)

Section CostSweep.

Variable Hdyn : DynTblOk.

Variable Hsel : forall q h b2 nb,
    ReachSt q -> h_mode (s_hdr (q_st q)) = M_LEN ->
    inf_decode sub_len (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
               (t_lenbits (s_tab (q_st q))) (q_br q) = DecOk h b2 nb ->
    1 <= nb
    /\ 0 <= c_val h
    /\ (c_op h <> 0 -> Z.land (c_op h) 32 = 0 -> Z.land (c_op h) 64 = 0 ->
        3 <= c_val h
        /\ c_val h + Z.shiftl 1 (Z.land (c_op h) 15) - 1 <= 258).

Lemma cost_LEN :
  forall q, ReachSt q -> h_mode (s_hdr (q_st q)) = M_LEN ->
  CostStep q (inf_LEN q).
Proof.
  ltac2:(KReplay.run1z (kr_t_GtDecCost ()) [] "#0s/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000S10g001OS11f0O1g0030S12g003JS13g004hS14g006FS15g007cS16f1O!s$$g009?S17O3f1Q11f2!s9$:]S18g00;8S19f3!s:$<]S1:!s2&>BS1;f4g00?VS1<f4O1O2f0Q19f5O1Q1:f6O1f1Q19f7O!s,$8Q1;f9Q1<f9!sR%g00A5S1=fP!sx$BUS1>g00C1S1?g00DPS1@fQ!tq&ElS1Ag00FJS1BQ!s%$g00FoS1CQ1Cg00GTS1DO1O1S1EO1S1F!uT%S1GO2g00H9S1HQ18Q!t2$HWS1Ig00I5S1JQ1@fSO1f0O2S1K!sT$JRS1LQ1KQ1AQ!t/$!s%1!t/$M!t,%NO1S1O!t;'PO2O2i201jpB1120Q1>Q!t8$JnS1Q!t8&O1O2Q!t\'!sE%LMS1Rg00MjS1SQ16fU!sv%T!td%UO2Q1LQ1UQ!t0%!t''!sg,OGS1VQ1TO1S1WO2!s>$Wg00PfS1X!s>$O2O2!sX/RES1YQ!t<%V!t<%ZO1S1[!sd&[Q1XQ1Z!s_'2Q1Hg00SdS1\g00UBS1]Q16fW!uq%!vH$DO1O3!t/+V_S1^g00X?S1_Q16fX!sQ%!t-$g00Y\S1`g00Z9S1a!sf$MO1S1bg00ZVS1cQ1@fY!sW'?!s40!w\2B!s+'!s%t!yh&dO1S1e!u5&!s$NS1f!s/'g!s:,h!ux'\5S1ig00]SS1jfZO!vf'!tM+f!s[,k!zW$^og00`Qg00aoS1lQ16f[!sJ'!w?+cLQ!sA%\!sA&2!sA+dj!sA&]!sA4fH!sA&^!sA'g00ggS1mg00iHS1nQ!x`%_!t?,!{&0jgS1oQ1jfa!|['p!zu&p!zu0g00lDS1q!yj%Q!zC+a!u_%rO1S1s!z;$r!yf%!sM%sQ1V!s9&!u+&iQ1jfbO!#3#$l^S1t!s4$!sC%tfcO1Q1k!s5&!yV$d!u+%`Q1aQ!y~$n;S1ug00nXfdO1Q!z2%!sL$!{[%G!s,%LQ!}r%!xp$g0104S1v!zD'!y9&w!t2&e!sd'g010QQ!vT+!x9+Q12g0127S1xg012W!ut&!y6&g0146S1y!un,X!sG&h!se'IO3pB1000fGQ1=fhO1!wL+!u8&i!tR%!s=-?!s=0!s:%!v]$i!uc,;fjQ1<fj!#7D$!sw0k!sw9l!sw6l!sw,!sS1m!sS6!s:+;fnQ1<fn!tJ1!s^$o!s^6p!s:'Hg014V!sB'JQ1@fr!z<'zO2S1{!x+$z!z?$fOf0O1O3pB0120!v{${!zQ'151frfkg016R!w@$3g016lS1|frO1Q17O3Q!zq&3Q!s;%g018J!s=89hS1}!s@8;FS1~!s@8<dS20!s@8>BS2!{n'!s=-?`S22O3O2!s$'fpO3O3g01A>!u&%8g01BbS23g01DFS24fs!yX%8g01EiS25g01GJS26Q16fs!s|$HhS27!zq&!sT$S28O1O2S29!s`'JIS2:Q!s[/KkS2;Q!sO%!sL'MMS2<g01O8S2=Q!tJ'S2>!sG'PZS2?Q!s6,RES2@!s6'!yS'!#9K$g01T2S2A!t1$S2B!x|%2B!sF$eO1S2C!z0+!s^2USS2D!s^&E!s^&EQ!sV%g01W5S2FQ29Q2B!vg,!s$%Q1;ftQ1<ft!zS&23Q24fu!va&Q25!uz&vO1Q!vR+v!u\%G!vR%H!sQ&:!sQ/;Q!sE%!sB&<Q!v>%!s`&I!s=&?Q!s1+@!s1+!uT0Q2A!sp$S2J!uO&JQ!v#:Q2D!sQ&K!sQ&K!sQ'2FQ2HQ2J!uu5!uY-w!uY/w!tw%L!uY%M!uY2w!uY&L!uY6!s`&N!uY,N!uY,N!uY;LO1S2O!u-&O!uY@!sQ$P!sQ&P!uY/MQ2O!uW3;fxQ1<fx!xN'!ud'y!ud/yO!#7^$2!u^2z!u^%!sK%z!uO%Q!uj6!sA&R!uj,R!uj,R!uj;QO1S2S!u?&S!uj@!sQ$T!sQ&T!uj/!tv,7!sM$O2Q2S!xT6!uI'{!uI/{!u-%U!uI6!sA&V!uI,V!uI,V!uI;UO1S2!#Eq%2W!uI@!sQ$X!sQ&X!uI4{!uI&!tj$Q2W!xD3|Q1<f|!xD'!uT'}!uT/}!xD2!uQ'~!uQ%Y!uQ,Y!uQ,Y!uQ:!sy%!sa&ZO1S2!#Gj%2[!u]@!sQ$\!sQ&\!u]4~!u]&Z!u]%[!w~4!u'&p+01@!tK%]!u-,]!u-,]!u-?!sd-^O1S2_!t^&_!u1@!sQ$`!sQ&`!u13!sz&!u4$^!u4%_!wi0p+01AQ1<!s-$!wo'!uE-B!we%!uB'!s='C!tv%a!uQ,a!uQC!sY&bO1S2c!t~&c!uQ@!sQ$d!sQ&d!uQ7C!uQ&!#EC$2c!w]2!u#-!#DJ$2e!u#,e!u#C!sY&fO1S2g!tT&g!u#@!sQ$!#Jr$Q2h!u#7D!u#&f!u#%g!wP2E!wP&E!wP'!u8-F!wP-@!s=,G!s=,!uA=!sK$S2iO1S2j!tn&j!uA@!sQ$!#I%%2k!uA7G!uA&i!uA%j!w@0!to-H!toG!sK$S2lO1S2m!tD&m!to@!sQ$n!sQ&n!to7H!to&l!to%m!w00I!w0&I!w0'!u$-J!u$GK!u$%oO1S2p!tU&p!u$@!sQ$q!sQ&q!u$7K!u$&o!u$%p!vo,!tV=L!tV%rO1S2s!t'&s!tV@!sQ$t!sQ&t!tV7L!tV&r!tV%s!vV-M!vV&M!vV&!tg=N!vd%S2u!t9&u!td?!s]+O!s[%vO1S2w!s`&w!ts7O!ts&v!ts%A!s0&!t-CP!t-%xO1S2y!t-&y!t-7P!t-&x!t-+!s0%!u~%Q!u~&Q!u~9!t?-R!u~'z!t<&z!t<7SO!#@x+!s6&O1S2{!tK+!s0$g01XaS2|g01Y?S2}!t?$C!#Xn,2~O1S30!#P;$p+01T!s=$3!sl$!sU/!#^f&32!#O/$!sR-3O2O2S34Q1xg01Y\S35Q1xf0O2S36Q12Q1xQ2|Q2}Q!t7/U!sw$!t4$!sz/!s=&O2f0O3Q1x!sf<!#]T$2S37!si3!s@+8!sl'!wH$X!tn%Z6S39f1g01[WS3:g01\9S3;Q39g01]\S3<g01_@S3=!#QL$!sa$O!#U6$`dS3>!s:/!t],!s5$S3?Q1o!tU&!s['bCS3@!s:/!tx,!s[&AQ1t!s5&!#V3'!sE-BO1Q1YQ!s-%V!s-&R!s-%!x~+X!x~2!sb&C!v$%D!sO2;Q!s@%Q2A!s0$S3EQ2D!s1$Q1\!s-$g01c`S3FQ16g01e>S3G!s~-H!sG$f_S3IQ3HO1OB!s7$h=S3JQ13Q10Q1|g01i^S3Kg01k<S3LQ10g01l`S3M!#ie$1nBS3Ng01oaS3Og021@S3PQ!t8%YO1g022_S3Qg024?S3RQ16!sC,O1S3Sg025_S3Tf0!{U%27AS3U!s4%!s6$8cS3V!x8,!s^&Wg02:?S3X!tV%2;eS3Yf0O1!#[u$!sP+!#Wo$!s5+O5!sz$=ES3Zg02>aS3[!sh&@BS3\!s2&AcS3]!#WW$S3^O2S3_g02CJS3`Q!s1$DgS3a!sq$FES3bQ3NQ3OQ!up+ZO1Q3QQ!uf/Z!u-%cQ3Tf!|F%3U!s/%O2Q!uW/!sO&dQ3Xf1O1Q3Y!s,$!uM+!sF&e!uP,!s8&fO5O2Q3ZQ3[!s_%\!s,%]!t5$3S3g!|\$2i211xi221mn011210003000010122O1S3hO1Q3h!s%CPQ3hg02GaS3i!u]$h!vY$IAS3j!#4K$!uP$h!s%\!tl+P01!s$a!tg%_S3ki231yn1!t$'21112300g02K@S3lQ39g02L]S3mg02N?S3nQ3DQ3E!#3&,4S3oQ1x!sQ%O^S3pg02P;S3qf2O1Q1IO2S3rQ3JQ3`!y''Pp+01[Q!vG$!s1$!sO&O2S3sg02QTS3t!sE%Q3sO!#dV$I!#7#$u!y}$S6S3vf2!#6X%!~q$wQ22!#M[$!t[&TPS3xQ!t^$TnS3yQ!ta'AQ1NO1S3zO2!tE%1S3{!tp'PQ3w!tI'wO1S3|Q!x/0a!t2,Q!t,$Q!t$1OO1S3}!t$-~!t$$bQ3wg02ULS40O2!wH$W8S41!tB+g02XZS42Q3|!sx-2CO2S43!#=l$}O2O1n010!s#$2000!s4/10!sB2g02Z;S44!w<%!~R$!w9,Y!w9+f!t^$Q3ki241hi252b'i262nb!{v,311241251261012500!tG1O2i275HgatepB1127f1!#;-;VO!#;n7!s=&O2S45g02[\S46O3g02\<Q37Q38!#;@$8!s~&37Q46!#bh%xQ38!s4$!#A1%!tG%!tD$3?O2!sO/!tC%3A!s<+;!v6&:Q3;!xA$<Q3=Q3WQ!#;^'!#66%c!s51!#;[&!s5%!#;V'!sD&i!s51t!w8+!#;S,!#7`$47O1Q1YQ!s-%V!s-&R!s-%!#;&'Y!#;S1!sb&!#d=$49!sO2;Q!s@%Q2A!s0$S4:Q2D!s1$Q1\!s-%3FQ3SO1Q3I!s-$OBO1Q!#;0,Q3KQ3LQ10Q!#:y$!#7x<!#7i$0!#7i&0!#7i+!#7Z$!sc$!#:%$3eQ!#7<&^O2S4;Q3`Q4;!|b$Q!#9+4[!#9+4[!w4%!#9%A!sL&!#8~8!sC%!#8{'!s5$S4<!te%!#8a%!#8W84=O1Q4=!s%B3P!s+$iQ16Q!sX$!#3D-!sdD!s%=!#8MnQ3k!#8C4!#I<$!|J-!{Y+!#<?$4>!|Y7!{Q+!#xJ$!sH'H!#w7&!sQ&f1f0!sC+>f2f1O2!#s@$S4?Q1>!sF&!sU+!sG$!sU$S4@!sO%Q4@Q1>f3f2!sa'g02\_!s`%f1n20!#4A&12!s-%0pB0122i281n!s1$8S4A!tj&4?pB112!#xV$8S4Bf0!uj0]!uj%Cf2!u$$Q30Q4CO2Q4AQ!sR%!uq-_!sR%Df3!sR&2Q4DO2g02]?S4E!se%g02]ZS4F!#Si%`!vM&!#MM$32g02_@S4G!sE1S4H!#O3,Ig02`gS4I!sK/S4!#k9%4J!#LL&!$#p-!#M+$4KO1S4LO1S4!$+Z$4N!#6i$O!#P:3g02b!t/2!#i<%4!#i<&S4Q!s]7cn!s]1R!s]&R!s]+S!y%'Hg02eT!sU/!sn'O3S4T!uj2g6!t#1U!t#&Ug02hY!sB1V!t8%W!si2j<!sM1!#fP%4XQ!sX'Y!sU$!$#+-2k_!s[&!$#+&4ZO2Q1LQ4Z!$#+%i291i!yY$9S4[!sh5mB!sh3\!sh&\!$#n-9S4]Q!#du1!tw&^O1S4_!sC$?Q!s4%`Q2@!s1&aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4hO2S4iO2S4jO2S4kO2f2Q4EQ4HQ4kf0!s1$OQ4jg02nfS4lQ!#~}&!tS-m!u'%1IQ1wO2S4n!uW%!sN,!$%f$4oO2S4p!sQ'v!sq0b!sI%qO!}u+!~5&!sq&!t#$rg02oNS4sg02ojS4t!si0c!si%uf!#|#$000i2:2Ha!~:$:Q4rQ4s!su'!tK$4uO2S4v!t?-12:!z<$30NS4wg030nS4xO1g031ZS4yQ!s3&2:S4zQ1Hf!};${g032XS4|Q1H!sE$36S4}g033ZS4~!s;'4ES50g034dS51Q51g035DS52g035dS53Q!sQ&Q50Q!sG$Q!sB$6HS54!tc%73S55!yY$IO2S56g037VS57g038=S5!yt%DO2S59O4g038`S5:O7S5;g039@S5<Q51O1Q4}!t:7Q!tQ9Q!tL$Q59Q57Q!tM&GO2O4Q5:O7Q!sz&g039bS5=!sh9;!t&M4N!t&+O7O8O8g03:F!sc,2O2S5>g03:hf0f2Q35Q1xQ46!#8l&g03;Zf0f2!#8n%dg03<F!vS%f1O3O4S5?i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!y_$>!sr$>!#K7&5@Q1>f1!v2$!~9+f!tt$AQ1>f2!uH%!{:0!z#$>f0Q4ufbp+01AO3i2?7__arith!tC$?i2@7__sat40!s7$@i2A!s7&1!s7$AQ4Oe!}V$QQ4ifA!s1$SQ4hf=!s1$TQ4gfw!s1$WQ4ffx!s1$YQ4efy!s1$[Q4df|!s1$]Q4cfz!s1$_Q4bfM!s1$`Q4afIfEO4!s$9g03<e!#7L/!~~%4oO2Q!~d+4qO2S5B!~U&!|}0000!}M&!~%2d!~%$5C!~%,!}{<5CO2S5D!}{4!|A%>IS5EQ4xg03>iS5Fg03?US5G!sD%@>S5!sO&@gS5IQ5Ig03AFS5J!tO%KO2S5LQ!sV$Q!sQ$Q5IQ!sD$2g03AeS5M!sf%BNS5N!tE$bO2!sQ'JO2S5OO3!$-l$3C7S5PO2Q4wQ4xO1O3Q!#3X+CcS5Q!{g$zQ1H!yW%Rf1g03DAS5S!{d$O4S5TQ!#3m%!}|Y6!|x$!#30$!#>=%2S5U!}$&S5VQ!#3']g03D_S5W!s1%EBS5X!tC$5!v6'S5YQ59O3Q5UO3S5Z!#3Y,h!#3Y3!#4>MAQ1gO1S5[!#3B+8O8Q5>Q5?!~B%!~6%!~,%!}}%i2B4__x2!s4$B!yG%!}t&!v2$\!s3$!$</%f1O2!wZ%]Q!$@c%f2Q5[!~67!s+$Bf0Q5C!#D^+!{7$fcfyO4!~=%!~2%!~#&1>Q!#D$'a!|W$5[O2S5^eQ5^!|c'q!|c0uO2S5_!|c&!{e0!|c<e!{:%`!|cG`!#4b/!|`&!zv&!zt'Q4{!zKa!x1/k!x%+S5a!xq,a!x5C!w|%f0!$A6&f!$A@$!#6g1!#HZ'!uz$fyO2!wL:!#H/&b!#EK$kO2S5beQ5bg03E!#5B&cO1f2f\f1f0O5!#Ur$p-0Q3<!sF,O1!#8[&!yX&!#RJ%!#Rd,S5c!sD,!xm+!$Bq%Q!#I<'!$C&,!#J&$]f0O1!tx,!sW'!#FO,!t1+!sV$!s2$!|2$dO1S5d!sr-1I!te,!s8,]!sc,1I!#Tl'!s$%S5e!#Q`$s!#aM63GK!td,f3f]f2f1!vA8d!vA/uQ!#gq&3HdS5f!sJ&!zn&gO2Q1aQ32Q1u!vO6e!vO3!s7'5!$$|%!t4&5g!t4&!#>h%HQ1`!s8&!ui+S5hQ1`Q5g!v},!$Fc&3!um<!uK,!sR$!uc%O1Q3!un&O!#Qr'!s@+!sW'f!zL$0O3!#\O%!sJ7h!sJ1p-0f!vW'!yW8j!v-3!s7&S5i!yZ<!sI$S5jO2Q!xN>!tO,2!x$3Q!w{+k!sq%k!w{Ak!ts3!s7&S5l!w~4k!w~3!wk&k!u6,!sd+m!wn?!#`[$k!#`['f3!#]iNl!#\]4l!x^%!#]u8!#\]'!sL$S5n!#^+1!#\`'!sl%!#7L'!sU&o!#^G+5pQ3`Q5p!#^G:m!th5m!sk%q!#^JC!sO&r!#^M:!sF&s!tn,!s8&t!#^PE5uO1Q5u!s%B3P!s+$iQ16Q!sX$!#^P-!sdD!s%=!#^P~!#^P%i2C2HKpB112Ci2D2HP!s2$Di2E2EM!s2$Ef1!~8;iO!#MO$JJQ3;f0O2!#i7%!#9'0!x,1Q!}|11O1Q!}m$!#8L1!#8a%>!s2&Q!#8D5!#9++!#8D&!s[+!#8D$!yE&O2!}E0!~Q%2O1Q!~B15l!u+02!u+'2!sl,!~/02O!#7/22!#7/$!s?%!~$+!v/53!t%'!s/%!sA+!#BJ'!$TZ&5oO!#;}/3O!#kA,!$U#'!vW13!vW-3!vW93!vW43!vW13!vW/!#3|%m!#3q;4!#3q4!~/,!}x%4!uh'!s/$!}x%!}i%!sc$Y!s,$5sQ!}K'ZQ3[!sA%\!s,%]!s`$3O2S5vQ3`Q5v!#3R:n!#3R4n!#5<&5!tU'5O!#3O4!sL&Xf5!ta%5!#3L-!sC$S5!#Eb,!s8&x!u#-!s_$\!s,%]!t2$3!#3c?yO1Q5y!s%B3P!s+$!#3c$y!#3c2y!s%\!#3cnO2f1!{K3!w21!{K6!v_&zO2Q5xO2S5{!{Q/6!{Q/o!sQ%|!{T56!{T-6!{T96!{T46!{T16!{T1!tP'7!tP-20!|{97!tM-7!tM97!tM47!tM17!tM,!|y%2!#tW<8!|y421!{V421!{V'8!wJ'8!{V5!sL'X!s{%Y!s,$!{V'!sC%S5}!{V+!s8'~!{V-!s_$\!s,%]!t2$3O2S60Q3`Q60!}W:22!u#52!u#'9!u#'9!u#6!sL&Xf9!u#%9!u#/!sC$S6!#?m+!s8'2!u#-!s_$\!s,%]!t2$!}W@63O1Q63!s%B3P!s+$!}W$!sX$!}W/!sdD!s%=!}Wr0!{=&9!{=/2!{=9:!{=-:!{=9:!{=4:!{=1:O!#;}0!t,-;!t,-;!t,9;!t,4;!t,1;!t,'!|B&5!|B<<!|B55!zA55!zA'<!zA'<!zA6!sL&X!s{%Y!s,$!zA+!sC$S64!zA,!s8$!z>-!s\$\!s,%]!t/$!|?$5!|?$5!|?;6!t|56!t|'=!t|'=!t|6!sL&Xf=!t|%=!t|/!sC%!ty+!s5$S66!t|-!s\$\!s,%]!t/$!|<A7O1Q67!s%B3P!s+$!|<%7!|<37!s%\!|<u!zo-=!zo-=!zo9>!zo4>!zo1>!zo,!s]-?!s]4?!s]1?!v9&!{L%9!{L<@!{L59!yN59!yN'@!yN'@!yN6!sL&X!s{%Y!s,$!yN+9!yN19!{I2!sY$\!s,%]!t+$!{I$8!{I$8!{I;:!ty5:!ty'A!ty'A!ty6!sL&XfA!ty%A!ty/:!ty1:!ty2!sY$\!s,%]!t+$!{FA9O1Q69!s%B3P!s+$!{F%9!{F39!s%\!#8\v!zA%A!zA4B!zA1B!zA'!sI-C!sI1!s5&!zb$=!zb<D!zb5=!xg5=!xg'D!xg'D!xg6!sL&X!s{%Y!s,$!xg+=!xg1=!xg2!sY$\!s,%]!t+$!zb$:!zb$:!zb;>!ty5>!ty'E!ty'E!ty6!sL&XfE!ty%E!ty/>!ty1>!ty2!sY$\!s,%]!t+$!zbA;O1Q6;!s%B3P!s+$!zb%;!zb3;!s%\!zb{!uo%!z,-F!zq/uQ3\fGO!$?J+2!$jA$6<O!#`P6!#KF&!sL%O2!wB,!s7+!#L4,G!xG'!$xT$!#7g-6<!tG&O!#U\0!tY$]!s?'`Q6<!#BN+!t1&!$Bg$!|<$A!|<<H!|<5A!zA5A!zA'H!tx'H!zA6!sL&X!s{%Y!s,$!zA+A!zA1A!zA2!sY$\!s,%]!t+$!|<$=!|<$=!|<;B!ty5B!ty'I!ty'I!ty6!sL&XfI!ty%I!ty/B!ty1!s5$S6>!t|-!s\$\!s,%]!t/$!|?A?O1Q6?!s%B3P!s+$!|?%?!|?3?!s%\!|?rD!{v,I!{v/!vE&@!{vA!$q~$2Q6>O2S6A!{m0!wx3!{m-!t4+!$qt$6BQ3\fJ!{|4J!wW%J!{|+B!{|,!s`$O2S6CO3!s~5!$=7$6DQ3\fK!s~4K!s~%K!s~+D!s~,D!||'!|z&E!|z<LO!|z4E!{#5E!{#'L!v,'L!{#6!sL&X!s{%Y!s,$!{#+E!{#1!s5$S6E!{#-!s\$\!s,%]!t/$!|}$F!|}$F!|};F!t|5F!t|'M!t|'M!t|6!sL&XfM!t|%M!t|/F!t|1!s5$S6G!t|-!s\$\!s,%]!t/$!|}AHO1Q6H!s%B3P!s+$!|}%HO!|}2H!s%\!#SXw!ze'!v;&I!v,&!ze2N!v?%N!ze'!s]+G!w%%i!s5/!zq$3MfOO1Q3L!zd$!z~$J!z~8f0!x{3J!x{5J!x{'Q!x{'Q!x{6!sL&XfQ!x{%Q!x{/!$2o$6J!x~,!s8&KO5S6L!y%+!sb$\!s,%]!t5$3S6MO2S6N!{&$N!{&$S6O!{,6K!u05K!u0'R!u0'R!u06!sL&XfR!u0%R!u0/!$w/$6P!u0,!s8&QO5S6R!u0+!sb$\!s,%]!t5$3S6SO2S6!%NY$6U!{<:VO1Q6V!s%B3P!s+$!{<%V!{<3V!s%\!{<s!zE$!z{$3Q14Q15!wR$O!wq-Pp+02I!wo+!s4$!w6/I!v|%W!#B;-!s:&XO2O2S6Y!xT,6Y!xM%P!xM'P!xM6I!xM'P!xM%PO1Q6WQ6XO5S6Z!x/+!sD$\!s,%]!so$3S6[O2S6\!su+Q6\O1S6]O1Q1cQ!s-$3>!s-&F!t_$!sF$^O1Q3IQ6^!#AB$!}M$!%DI$e!v:'!}9%!{#1I!{#5!u2&!uX6!u0$!tn%_O1S6`O1S6a!t3$S6beQ6bg03JlS6c!t>$7Q13g03KJS6d!{'$!~j%f0Q3KQ6TO1S6eQ!s%A3P!s+$!zB%e!zB3e!s%\!zB-!s#910!s#JO!$:,$2Q!uk-!#I`&!#?w,!~k1S6f!#@_5!~C&gO2Q6QO2S6hO2S6i!st-`!#AF%6fO2S6j!t9$Hf0Q1I!s%a^Q1_!|#&!tS&kO1S6lQ!s%+!$~E&!sc4!vhD!s#LS6mO2!#4~%!#LD%!uf+hO2Q!sE%!#9~&!tv&nO2S6o!#Bc%!#:^,!#5j,!#BE$n!#:R+!sa&pO2O3S6q!#M5&n!tJ+S6r!#^3/!s;&s!#_J/!s;&t!s;,6lO2S6ug03LXS6v!|f&!#3|-KO1Q6P!xN+w!#8u4S6xO!#F0'!s$%!yv&!$\e$!yj/!#;a0S6y!yj6!%1o$2Q6KO2S6zO2S6{!yg7yO!$oF$!#;P%!wF3!s_$|!sH&!wI'!#<=%}!#5y$~!wI3!#<?,!wI%}!wI,!te&S70O3S7!$5t&6}!tM+S7!#bV0!s;&3!wI0!s;&4!s;,!{0/!tm%75O1S76O2S77Q!w[8JO1Q6J!vB'78!#?\4S79O1S7:O2S7;O2S7<O2S7=O2S7>O2S7?O2S7@!$C|%!sl%A!$D#+6QO2!$Y872!%4W$7BO!$P|1S7C!$D>72!$`y$7D!$D>2S7E!$DA57DO!$DA1S7F!$G]&H!$DM6!$L>$!$LD-4O2S7Gf2Q!$L?+7Hf1!sD&3O2S7IO4S7J!$E-`!$Jv$W!s2$!$KH$Y!$Lb&!%2#%2S7KO3!s;'EO2S7LO3S7M!$EZ&7N!$EZ'7N!$EZB!$Ja$i2F4__x!%Yj$Fi2G4__x4!s4$GS7O!vI0!}2-!$hm$O2S7P!s:,2O2!v,%!x\$>Q5]!sB,3O2!vg%RO2S7S!$KA4!s+$F!s+$GS7Tf0Q7D!}z,!xd&UQ3UfT!#?=$TO1fNO5!$G94S7VQ4EQ6~Q7?Q7AQ7CQ7EQ!xe2!xkE!xa$!xR%!|I$WO4f1!y/05O2S7Xf3!y//YO4!xu_g03MkS7Z!tO$K!xY&2~O2S7[O3!y8$!$QT,32O2S7\Q!sV%!yR27L!yB+4!}F$]O3S7^Q5ZO3O3!$QmPW!t-37\!sn$S7_Q56O3Q7KO3S7`!{%-!sS17^O3!sP$S7aQ7[!tN+!zcI!z[%!zS%i2H4__x5!s4$Hi2I4__x6!s4$IS7bQ!xS51>Q1uf2f5O!#YB,7RQ7P!#9S$!#8W25]!#8W%f3!#8R1!{4+4O!su$S7cO2S7d!sT%6!#3q1!{?6!s+$H!s+$IS7ef0!#9@+!{H&fQ7DQ7UQ3\!{N%!{U0:O7!{U7gQ4EQ71Q7>!{U?5EQ4xQ5FQ!$\6&NN!s-%O7Q1H!#E++Q5!yO$OO3Q!$[>8!|-'Hf1Q7YO4S7h!#5P`!yA%9!$YV$7ig03OXS7j!s?&7K!{1$!#5:'k!$[3^!$\:%7]!su+l!#61+k!$YvD!zN5!zF%S7m!z54!#>F%f0!#6#$nQ1`f!#5w%o!$vR$1I!y\%p!sS&7oQ1`f4f5O2!%mZ&!yfGS7q!#6,%i!yc1rQ7fQ3]!yY%!yg$f5p+01M!y^9s!y^$2Q7=!y^6!#6%3T!$Y=f!$`R'7t!wN,t!wLIS7u!w1'>!w'%!$|b$!}<8S7vf0!|d'7ff6O3!uy7w!uy$3Q7<!uy3!$\5U;!#6\+;!uICS7x!v5$@Q5\!u4/S7yf0!~^'B!$[H6S7z!u'$4Q7;!u'/p-0!u-Z!$ov:g03P?S7{!sE7f3O6!#9E-!ugDi2J4__p!$n]$JS7|!t~&18Q5@!x;$!v#1!s+$JS7}!#`R%!#5o$5d!#Ez$TO1fF!xA9~!v<$7Q7:!xA07xQ!vy$!#GU-!|E%80O1S81p+01d!w788!#RH42Q13f0Q1}O3S8!#Hp+g03PcS84!t1,!#Fn$85O1S86!#9r%!#lH$^Q!s<%7g03RBS88!#Q#'86!#:E$!%#3%2Q32O2O2S89!$dg%!%tB&f0Q!%tl/f0Q!%tb$!s3'1O!%O,$8:Q1>Q87!#?$$8;!sn%!#M~/2!uW'!uI$<!#J~+84Q6kO1S8=!u5/6lQ!u$/=!u$:>!u$2!t0$~O3S8?!s:020O3S8@!s7-1O3S8AO2S8BO2S8CQ1>Q6l!u7&D!s}&8<g03RbS8E!we-3p-0f0g03S>S8FQ!s%\4s!sJDn01122!#U`fi2K1e!wU$KS8Gg03S[S8HQ1}f0O6S8IQ8Fg03T7S8JQ89f0O2S8Ki2L1H!zc$Li2M3HXv!sh$MQ8CQ1qQ8?Q8BQ8;f0Q8?Q12g03TVS8Lg03U<S8MQ81!vn$g03U]S8NO3S8OQ!vj+8GQ8HQ1~f1O6!ue$JQ8F!tH%Pi2N2H!$xA$NS8Q!tE$L!yz$!sy%S8R!uD%!$]<$8B!t^$@Q8A!yY$!}:-N!|/%SO1S8T!sb&Uf0Q!x{%8LQ8M!sV0!%WY&8V!sS$Q!u,%W!u,320!u,+P!tu'X!tu-!sd%S8Y!tu0AQ!sp61!sp5Z!sp&!se0!%6{,211000!s'$!sP%!sFCO4!#fF'!#V&+1S8[p+02HO6!#3{'!sM&79!sF%\!}f$!}c01_Q6xO1S8]O1S8^!#3z2!s<$_!}s0^!}s8!}p38\!#3s0Q8\!#3t,!s4$!#3u%!w#$_!sm$!#3o&eQ7:e!$}-0Q18Q6{Q7@O2eQ!u_1!#[:,1cQ1@!#iQ5JQ78O2S8`!#fI+8`O!#pM86LO2Q6MO2S8a!#h2+8aO1S8b!#h2$!s-$3>!s-&F!su$!sF$c!#h2$8c!#h2$S8dO1S8eO1S8fO2Q1?Q!s3%gO2S8hQ6zO2!#\Z58hO!x'%H!#ku+!sp%iO1!#bA6!s%R!|-$!sr%S8jQ!s%+!#cIp!#nC&!s#0!#^\&!uF&kO1S8l!#M^'6|!um&8[!u=F!s%@76!s%,!#eq~!#eq%O2Q6}O2S8mO!#e@08lQ1iQ8k!y|$7!%NN&>Q6}Q!uo%!}B+f!s40g!s40jO2Q6v!wz%!#d%/eQ!#mP$JQ3KQ6NO1S8nO2S8oeQ8oeQ1|Q8nO1f0O6i2O3Em!#X_$O!s\&I!w5$0Q6aQ6`!s%B3P!s+$!#n#$`!#n#2`!s%\!#n#lS8pO2e!#|H%IQ3JQ8pO1O2eQ35Q13!$&G$1!#u\4`Q6\!#z`$8q!~O-qO1S8r!~O&r!~O&r!~O,!sF$s!~O&s!#s[/3a!#s[3`Q6_!%XX%S8tO1S8u!sM$S8veQ8v!#Da%3aQ13Q!#rk53`Q6T!sf+wQ!s%A3P!s+$!wr$8w!wr2!sdD!s%=!#rs~!#rs$!#r'16j!#k:'!#lt$!#o0&!#nS$!#nD$!#n5$!#m~$6uQ6vQ3ig03VCS8xQ6x!$0/%!ux'S8yO!#mV;!#li$!#kp$!#k;$!#k+$!#ju$!#jf$!#jD%iQ8xQ79!t+4zO1S8{O2S8|O2S8!~s$~O2S90O2S91O2S92Q!#bb'91Q!#Z?'90Q!#Sk'8~Q!#P|'8}Q!#O''8|Q!#Ky'8{Q8!#H\,3a!#H\$93Q!#Go43a!#Go$94!s:020O3S95!s7-1O3S96O2S97O2S98Q!#Gd'93!#@z%!zc%!#G_%!#FsC!#G?F!s%>!#GZl!#GU%99Q!#GP+9:!t4$K!#G<$!#G5%98Q1qQ94Q97!#G5$94Q!#Fh'3aQ!sh&~!#Co39;!#Co&!#FM/97!sv$5Q96Q8Uf0Q95!#Dg+!sv+!#EY59<!#Dg6!sm$!se5!#EN49=!#ENv!#E008!&;#$9>!#E078yO1S9?O1S9@!#E01!s<%A!#E0-9@O!#E0F9>!#E019>!#E0-9>!#E0/9A!#E018{!#E0892!#E0FP!#9$%8a!#9$$9B!#9$+9BO1S9C!#9$$!s-$3>!s-&FQ16!sF&D!#9$$9D!#DQ%9E!#7O%9E!#7O0S9FO1S9GO1S9H!#Dk$!s3%IO2S9J!#Dk:9J!#Dk4!sp%K!#Dkl!sr%S9LQ!s%+!#Dk~!#Dk2!uF%MO1S9NO2Q!#BS39NQ1iQ9M!#BS5!sW$!ze+!vw%!s4+I!s40L!#BS$!ub$!#BS:PQ3KQ6OO1S9O!x6'O!x61O2S9PeQ9PeQ1|!sD$f0O6!#Bf78uQ8t!s%B3P!s+$!#=r$t!#=r2t!s%\!#Bfm9Q!#Bf19Q!#Bf$1H!#Bi$g03WcS9R!#Bn9g03YA!#O%2KQ6wO2S9S!#O%+9SO!$>F86RO2Q6SO2S9Tg03Z_g03\?Q9T!%9n$O2Q9RO2S9U!}s-UO1S9V!}s&V!}s&V!}s,!sF$W!}s&W!#Cu/9R!#Cu26!sT$XO1S9Y!sE$S9ZeQ9Z!#@}%9RQ!#Cm'MQ!#Cm-!$A63MO!$953M!#E:$TfT!un'!&f^&!$;g-!sL&X!#lM$Y!s,$!$<~'!#cQ$9[Q7D!$I1,!#lw+!#m,%O3!%IY$O1S9\Q!s%A3P!s+$!{i%\!zV2!sdD!s%=!$9?~!$9?7!vt1S9!$$5+Q7UO2Q7DO2S9^!#6{8!#xk&!vf&O!#xp0!s\%!$9Ih81!s%,!#R?~!#R?+7f!#<C$!$430!yD-!uc$7fQ7r!%7^,7f!v&-!#6Z&!w,+!s8,U!s8381!#RS%x!$3Y5MO1Q9[!wT&!{r5!~>&_O!$88JS!se'!s/$S9`!#>81p!#kc&O2Q7BO2S9aO2S9b!xr7`!xr-S!xr5!s_$c!$881!#lg$9d!#8}$e!w'3S!w'%!st+9d!#wt+!te&S9fO3S9g!t`&9d!tM+S9h!w@0!s;&i!wC0!s;&j!wF-7O2S9k!wI<!$Wl/!u6&l!v=+mQ3T!vt2!w[&nO1S9oO2S9pO2S9qO2S9rO2S9sO2S9tO2S9u!$88%!sq%v!$88+!x\$!$887!&D$$!$8529w!$858!&Cw$9x!$8539y!$8559xO!$8529zQ7OQ7Tf0Q9x!y9,!s~&{Q3UfV!#6}$VO1fP!$3O6Q4EQ9eQ9tQ9vQ9wQ9yQ9zQ7bQ!$+$0!sy&|Q9xQ9{Q3\!t#%!t-0<!#}H6!t-$gQ9s!t-1mQ7q!u+&i!t1/Q9|Q3]!s|%!t2$f7p+01O!t%<hQ9r!t%1uQ!#|5&V!sv$f8!#vr6!sc$iQ9q!sc1!#vo%!uH&D!#vY6!s`$jQ9p!s`1|Q!#xE,V!#xE,VO1fH!tQ<kQ9o!tQ88Vp+01f!tP;!#K,%R!#St%}!|@-4Q80O1S9~O!#L[,81!#LS/~O!#LSGR!#T^$:!s:120O3S:1!s7-1O3S:2O2S:3O2S:4Q8R!#T^&}!#P2%!#?T$!#T^K!s%Y!#U<&!#T^s:5!#T^,:!#sa&!w:0SO1S:7!w:0T!w:/:7!w:8f0!xQ&!#UO&:4Q1qQ:0Q:3!#TW$:0!#Sp+9RQ!tY&!#UO4:8!#TW7:3!sv$1Q:!ti%!#tF,P!#Di%3!tV$Q!xA%!#tm4Q!sM%S:9!#tm,::!ta3!#V:5:!#W2&1>Q!sd&S:<!tl02Q!sp6!#VE4:!#VE&!se0!#VEp9!%CA$:!#VE89_O1S:?O1S:!#VE2!s<%!#VE/:!#VEH:!#VE2:!#VE/:!#VE0:!#VE29o!#VE59bQ9uO2e!#wD/L!x2'Bp+02J!#tc>b!#Lc2LQ9mO2S:C!#Iz+:C!#Is$!#<J0!#Is1!tB$!#>&%Q3Y!s,$9lQ7BO5S:D!#Ig'!sD$!#?D/3S:E!$HJ%:F!#M4+:FO1S:G!#M4$!s-$3>!s-&F!tc$!sF$HO1Q3IQ:H!#X%%:IO1S:JO1S:KO2Q1?Q!s3%LO2S:MQ9aO!#Gj6:MO!#Wg3!sp%NO!#Wgk!sr%S:OQ!s%+!#Wg~!#Wg2!uF%PO1S:Q!#DN'9!#K]$HQ:B!u=F!s%@87!s%,!#J;~!#J;+9!%:_+!#F6&:QQ1iQ:!$ck$9f!~6+9dQ!ul%!~D'!y4%!s4+L!s40O!#I|$!ww$!#Y|7L!#S?8LO!#S?3!{|&!|J6!{z$!{`'O1S:RO2S:SeQ:SeQ1|Q:R!#ZT5!#qW%Q9YQ9X!s%B3P!s+$!#R|$XO!#R|1X!s%\!#ZTm:T!#ZT+KQ3JQ:TO1O2!#8B$2f0O1!t;$9010301011!&=b$2129!s\&H!$|<;OO!$|<3H!wf5H!wf'O!wf'O!#525!sL&X!s{%Y!s,$!#KN'!sC%!#I^'!&lQ$:U!#X3,!s\$\!s,%]!t/$3O2S:VQ3`Q:V!$|<'6_!$zR<:WO1Q:W!s%B3P!s+$!xa$!sX$!xa/!sdD!s%=!xa-1!s$a!xM$i2P2K!$Z?$Pi2Q2K!#S'$Q!&Ck$!#=]'10!tC%!#=['i2R2K!$B>$R!sR'1!sR4i2S2P!$SF$Si2T2P!$S`$T!t+EU2P!$[o$U!sREV2P!u8%V!sREW2P!uX%W!sREX2P!uX%X!sRBC!s+$D!s+$E!s+$3!%o7$!%iY5g!za$5<!s=$O3Q4sQ4sQ8H!so5i2Y1o!%k&$Y01!%k&$900f0f3f2!#LF%E!s+$Y!s+$C!s+$Di2Z5Haou!&6h$Zi2[4Hain!s4$[i2\4Hlax!s4$\i2]2G!}{%]!#G1$i2^2G!&5c$^!#GC,]!s+$^!u}?2127!sL$7Q12Q1xQ45Q1yO3g03]ZQ3n!&S8+W!&Sa1W!}\%XO1S:YO2S:ZQ2AQ!s6%[!~$%1WO1g03_5!si-:YffO3O5Q3lp-0Q3mQ3nQ:ZQ!sZ/!#Bv$5@!#:7/!#BU&!%lL&?!s/%S:\!%w@0>O2Q3f!#JG$!#:\%2g03`PS:]Q1J!%r{$d!#F--!sY$!#V9%c!%k}$S:^!#EQ&!sL'!t?,_!s8&3e!s^+4<O!tv%!sQ%!#5L%1]!#i1&pB!'P$+Q1Q!%iv$S:`!#XF-!#E}&!s$'g03aiS:a!sr&X!%|m%4si2_2b!#5<,!&\c%_!&\c%_00Q3oQ3lQ35Q3lf!%}J&l!w3&49Q4:!s{&YO1O4!%}&$l!sK0!xe+[!xe2!&U^$:!'%~%AQ:bO1!ss&[!ss-!%}t'!x4/!wq2!%g%'!&O~$:cO!%#O+!s:'d!x71Q!x2,!w'+!'Kb$!x>-!so$!x//!wx+!#9h&!sZ&!x++m!x+8b!x+2!wuAQ!wp+]!wp+!wj@!%p^$]!w:$9f2!&dY&!&g%6!$7%%!s1$O!&g%':eQ!&f|':eO1Q3uO2Q!&fm1:f!&fm/Q!&f?-:f!sd'fO1S:g!#;3/3!&f?/!&es&:fQ!&en$Q!&ei':fQ42Q:gQ!&eUYQ!&eP-^!u`,^!u`-hf!&eS&!vq4!&eB,O2i2`2HD!wv$`i2a2Ed!s2$af1g03c9g03dTS:i!x[$!{T7`!{T2!&O>$:j!{T+j!{T+`O1O4g03f0f2f1f0O3!zB%5\!#4e8!%xv%?!#3g&k!{r9!&P0$:lO2Q4o!#FY%!{c12!{c/!sU&m!{f0lO2S:!&Q2'c!%wn$S:o!#5%52!{m-!|++!s{$O2S:pQ5B!|#6d!|#1S:q!#50+5!s`%r!|9@18Q5A!vE9!%yy%?!s/'!vB7!&S%$:sO2Q4q!#uC%!vB13!vB/!sU&t!vB0sO2S:u!vB,4O!&_P'!v?0!vZ&v!vB3b!vB'wQ5_!vB6e!vB3x!vB,6!t:,!v?7!~x&c!}2'pQ3q!%y}$IO2!~|6c!|B,c!|B-y!~|-yO!&rz&!}Z%3v!%{B&f4O2S:z!#3'1!&qf,5O1Q!&r`,!#3D,z!t+'zO1S:{!#3D=!su3}!su1bQ:z!#3]4zQ42Q:{!s^-!&^]$!#3iU!%VD+!ue%|!z:9!%x_%?!s/'!z:7!&<z$:}O2Q5`!$rQ$!z:26!z:/e!#:;3}O2S:~!z7,7!y]$;0!z:6!tU$S;1!z:3!&<y%S;!}p+!#;|&f!tl$;3O2S;4!zT6h!zT2;5!zT,9!sz%6!zW?!vT7!%zf%?!s/'!vT7!tf&7O2Q;3!$un%!vT17!vT/f!vT3;7O2S;!v9+c!%zh$!vQ6!vl&9!vQ3f!vQ':!vQ3g!s@';!vN6i!vN3<!vN,:!}|?!}z&g!}z09!}z=g!}z,g!}z,;=!}z,;=!}z+7!}z'!%{e%f8O2S;>!}z=9!}z;;>!t+'>O1S;?!}zI9!}z8;>!}z4;>Q42Q;?!s^-!}zb!z<49!z<'9!z<=h!z<%@O!#E6,!'e1$!vY$!zH2:!zH/i!zH3!s{+!'e01c!%z%$S;A!zT6!yA$S;B!zT3!sj&S;C!zT3!&F&&;D!zT6l!zT3E!zT,=!s]%F!zW=!ua-;!ua/j!ua<j!ua3<O!}49!uy&G!u^3!uD+H!u^3!&F/&;I!u^6m!u^3J!u^,>O!}4<!&F^'!}2/=!}2=k!}2,k!}2-K!}2-K!}2+;!}2'!%|X%f<O2S;L!}2==!}2<L!t+'LO1S;M!}2I=!}29L!}25L!}2$M!s^-!}2d!yL%=O1Q5n!y@8!'l_1c!%zV$!y@6!x,$S;N!s8&5sO2S;O!s4'xO2S;P!y$520!y$3Q!y$,A!sy%R!y';!tL'5z!to/@!to:!u/$S;S!s['wO!#<[3!&9E$;TO2S;U!t{61!#UT:B!zz;!zx&o!zx0A!zx=o!zx,o!sL&S;VO2S;W!z{-W!z{+?!z{'!%|2%f@O2S;X!z{=A!z{<!#j6&;XO1S;Y!z{IA!z{9X!z{5X!z{$Y!s^-!#D'e!$1i+0!zf3!wY$S;Z!xx6!sA&[!xx'}!s^+6!t]$!xf44!xf;E!xf=!t>-!'HH$;\!t3'1!z8423!u5'!tJ45!tJ;F!tJ9!#ls%3!z00E!z0<23!z0+23!#6&,]!z,-]!z,+C!z,'!%{U%fDO2S;^!z,=E!z,<!#Un%Q;^O1S;_!z,IE!z,9^!z,5^!z,$_!s^-!z,h?!%zP/64!s1,6!x+88!x+;I!x+9p,4Hselp+026fHfGfF!xr$!zC$fEO7!yn'!#yC$fF!z$/3v!%xq$g03gMS;`!#B:%3q!%xd$IO!xN$!s:%!v4$I!wc-3!s@0J!w-&S;a!sC&!tE+!'V-';bQ3v!%qV&!$+:&!s8%!$+6-!sw%K!wG0!$+B7!|O1!uO,!ua&G!ua2!%th$!u\/I!u\9J!u\&S;c!u_5K!yg-!u\'!uO%L!uO4L!uO7L!uOS!}V&8!}V0J!}V=8!}V,8!}V-d!}V-d!}V+H!}V'J!}V&IO2S;e!}V7!v+%!}J1!%ax&;eO1S;f!}JC!y3%!}>-e!}>5e!}>$f!wR-!}>e!y$&I!y$2L!y$4L!y$9M!{^<N!{^+g!y$5O!y$4O!y$7O!y$U!u;-M!u;4M!u;9N!{=+h!u>5O!{=<P!u;4P!u;7P!u;Q!{;&<!{;0N!{;=<!{;,<!{;-i!{;-i!{;+L!{;'!$,R%fMO2S;j!{;8h!{;5j!sx'jO1S;k!{;Dg!{;2j!{;5j!{;$k!wP-!#9Sf!yy+!xl/P!xl9Q!{%<R!xi<S!xi4S!xi7S!xiR!x[%Q!x['1xQ!'fi'!sA%R!sA&!'fE0!sB%T!sB0!y[$C!wU%f1!yN6C!yN,C!s`&S;lO2S;m!yQ-m!yQ+SO2S;n!yT%!+%;$2fTO2S;o!#@A<UO!#@A/S;p!yc-!#Hn%Q;oO1S;q!#@DHUO!#@D7o!yo5o!yo$q!s^-!yo^i2b2E0pB112b!'VT'!w=%S!v[+r!'Jx$!$_2=1c!$Zq&?!$_2%;s!#Z14!&1b&!#FQ+!&2U$;tO2S;uO!$>a6;s!yx06BO!$YZ0!s]%!%qqt!th&vO1S;wQ!s%+!$<P~!$<P+6BO!#@k&!}l$6CQ6C!}`+6B!u}&!#J]'c!$_72!wM'!#9,/!+/l$!$[&%!{o$;lQ!{`0!{W$S;!%pDI1c!#35&?!s/%S;yQ6AO2S;z!x87y!x81@!x82!s`%{!#3$$6@O!tY$!#kz06@!$Wp+!&9h%S;}Q;}O3S;~!v='@!sd$S<!#O7-!ty&S<1!vC0!s;&!vF1!{#%<3!vI0!#3Z'B!{}'<4!#3G%RO2S<5!ve%T!ve,<6O1S<7O2S<8O2S<9O2S<:O2S<;O2S<<O2S<=!%oN&>O2S<>!$^<+;tO!$^<9D!un%!#6e0S<?!$^</6E!$^,3<@!$^,56E!sp0!sN$!'Tr&1!%`~8!'=^,IQ5KO1S<BO1S<CO2S<D!sJ0<BO2S<EQ!'=Z$Q5PO2S<F!%a>+S<G!%jO7!s+&!%j&$f4!%a]&Xf5!%j?+O4!%pV-f1Q7I!%jO`!';S,!z_$S<H!'>'+4MO2S<I!%ib2!%qUY7j!%k/%7MQ<I!%ja4!%bm]L!%^E&<J!sugK!ti37NO8!s$%S<K!%chXQ!yu21!#H|+4O!'-c']Q1uQ7R!#vh%7pQ7pQ1>Q7!'1j+f6O2f!|m$L!#S+7!{;,!%cv;f0fUQ6E!#:?+!&B1$<MQ1?f!$xo$fVO1f;fLp+01Ep+01IO9!u\$!$ac3;|Q<<Q<>Q<?Q<@Q!|V5!|Y6M!s+$NQ1!%q9%<NQ<DO3!sE0<NQ<E!%jg%O3S<O!%jlE!|V75!sG'Wf6!|V0!%s},!|Qb!|A/1BQ4L!|W%P!zS+Q!|Im^Q<P!%l;+<R!t$C!%kf,!sH:!|A-!%tsK7_Q<H!%te%!%tb+7a!%tv$<S!'Gv,!%m&\!s+$!#p9$!|I<5!|I3c!#|]&>Q1If6O2S<TQ<T!#=++7d!#5C+f6O!%tO97!#y_%<UO!#Er$S<V!%tO1!}%P!s+$I!}/'<M!$od+!}2&W!}2@:!}2:~Q<;!}26!%n&=!xQ@7i!z$$i!#5U'!%m[E<X!w\'!wM$7nQ7nO3!v+/S<Yf!'Gs+!ug'ZQ<WO!$n?9<0Q<:!uN3!%kO=!%p8F9!uKHS<[!yx%f0f0!#by%>S<\f0Q<WO1!t}:1Q<9!wMG!#4G/!#4]1R!#=o/!s2-O4S<]!#4NB!#;3\!#4e%F!'SP5;O8S<^!s6+<^!%s^I<!$82$HQ5\!%nC'S<`Q5AQ5!#~p%S<a!|E5S<bf0Q<M!{j'D!{c%4!w<:2Q<8!w<F!v[E!%so,!uZMc!uZ'@Q!uB9d!uB&!~5$f@!uBA3Q<7!uB0<cQ!sh'3vfW!$zK&!sh<12Q13Q22!$wZ$<e!#IQ+84Q;vO1S<fO!#X10U!#X10<!%-{%!#W}7!$m[+22!$w^$<g!s:020O3S<h!s7-1O3S<iO2S<jO2S<kQ1>!tD'!$n#+Q<e!$qW%2!#R-$!$wjt!%Mt6!$wjs<l!$wj+!t1$!$wg0!#Sf'!#L5$1S<m!wS2V!wS2m!wS8f!$ww2<kQ1qQ<gQ<j!v~&VO!$vr'<gQ!$vr'!y[%!$vb+!w<,!u1&!$xB3!t0$L!s|&!sb'!$v]-<j!tJ$hQ<i!sL&X!sL&S<nf0Q!x|%!tM+Y!tM/S<o!tP3!$x14!tP0!se'S<p!tS0iQ!sq61!sq:!sb0!$x/p<!'+<$<q!$x/7;xO1S<rO1S<s!xh/1^Q!s<%t!xl0s!}AH<q!$x/1<q!$x/-<q!$x//<t!}--O2eQ<7!$x/5;zQ<=!$x/2!+\]%S<up+02@!$x/;!#bp0BQ<4O2S<v!#b^+<vO1Q!#V3/O2fS!#V9'wO1S<!vH$yO2Q1?Q!s3%zO2S<{Q6AO!#^i6<{O!$vL3!sp%|O1!#]J6!s%R^Q1_Q!sr%S<}Q!s%+!#^R~!#^R+!$vL$!uF%~O1S=0!#F1';{!um&<u!u=F!s%A!#a9,!x['=1Q!s%+!#a6~!#a6,!%$f%!#^9,=0Q1iQ<~!{l$;!|g,6@Q=!#r~/!yH%!s4+z!s40}!#a7$!x3$!#`p/!$v`&BQ<w!$rz+BQ3J!w9$!#5F&b!t_$xQ;rQ1yO3!#i8/T!#j20!#lS/;p!#lG1!s^-W!s^1!#lT,F!#lT2P!|e0F!#_{+F!#_{&=2O2S=3!|w,=3!#lW'VO2S=4!}%%X!}%&WO2S=5!sR'5O1S=6!#kwHX!#kw0S=7!#kz%=5!#kz3=5Q42Q=6!sa-!#kzMO2i2c3E3!#HS$c!#km+!t\-V!#nO1=8!#kzFWO!#f=%!s/$S=9!#4w1!vy&!sL$6GO2S=:!#4$7=9!tH&Q6IO!#PW0!sX%!#kft!&p@$=;O1S=<Q!s%+!}V~!}V/I!}V46I!#O?+!vQ&S==Q==!}`,I!v<&!#hc,!wG&!#h`,!s82!zi'!#hZ&!#{D&=2Q!{10!zr,!%bK$=>O!#l2JV!xs'!s/$S=?!sD,<MO2Q6EO2S=@O2S=A!xj7?!xj'<W!xj3!s[$B!sD,O2S=C!vU0<WQ<ZO2S=DQ=DO3S=E!t1&<W!sX$S=F!vO0!tr&G!vR0!s;&H!vU0!{9&I!vX3!#3:'!$:N&S=J!#3#%UO2S=K!vt%W!vt8LO1S=MO2S=NO2S=OO2S=PO2S=QO2S=RO2S=S!#lA&!vU$T!&\i,GO!#lA9G!#lA7=U!#lA/:U!#lA3=V!#lA5:UO!#lA2=WQ1!#\&4!#bl&<F!s/6<GO3S=XO3O3S=Y!#kl>!#Ty/7!&W7%7O2S=ZO4!#l'-7!#l'=!sl13!s|4!#c@'!sk0!#c6Eg03gfS=[!sB4g03hJS=\!s?8nS=]!#V17=]!#V1&!++2'CQ2~O1S=!+z]$7jQ56O4S=_!#bv$=`O6S=ag03iN!su7O5S=bO6!#byB!u76!tnHBQ1BQ4KO1S=c!tn1d!tn$g03j2!tf;e!tf-<KO8S=f!#cH`i2d4__x!$~y$dQ!zR8!#:y,f6!}V&gO1!+LI-=g!#?c$1!#d++!+9v&HQ7R!$Zl-f5!#cb$f7!#d:,!z[$hQ=hQ1>Q<L!sS,8O2f9O!#ca@!#cmO!s+$df0!#=;%Z!#=;%S=i!s5&fXQ:U!#<Z+!%42$=jQ1?fY!#d1$YO1f3f6f>fOp+01Hp+01LO=!#XJ8=CQ=RQ=TQ=UQ=VQ!~V;!~Y'g03jVS=kQ5O!#nR,O!#x62<CO1S=lO2Q<D!#wo'O2S=m!#36%!s/8!#n^'!s$%S=n!#3LK8Q=ZO4S=of4!#a@8f!#x~>8!#42%8O2S=pO4S=q!#ob-8!sm,S=r!#oeR!}?7!#3K5Q!#3FIBQ!#3>2s!#mF$6S=tQ=bO6S=u!~{W=`Q!}v0!#oY:!#qGC!#pg~!#pg2!&f5$!#pC/S=v!#ye%=w!#4'`!#3{$i2e4__x!%T3$eQ!|,;!#44-7!#44%xO1S=y!+XD$=z!#4:&xQ1yO3S={!#4=-7O2S=|!#4@/<L!zO%}!#45'!s5$~Q=~!#B02<L!#B0%S>0f8O!#qO99O2f:O2S>1O2S>!sW%f8!#4lt!s+$ef0Q!#4c1=j!#qq+!#4f$>3!#4fC>!#4f9EQ=Q!#4f/<XQ!#p;0!t1&4Q>3!#p;:=FQ=P!sl1[Q<\f0Q>3!#np:=GQ=O!sZ1_Q<bf0Q=j!u='G!u2%!#h>9=HQ=N!sh1!#i$%!#7n'fC!shAIQ=M!sh;3v!w9$:!sh@9!#_M0=;O1S>5O!#e/0X!#e/0>5O!#_A=98Q<n!s2'3Q!&4k%!#fJ9!,7J%S>6!tA2Y!tA2!&\,8!#fJ3!&5l-<p!&5l$!#do-Z!#f>/9!%]U,!sC-!&5m:!sL%[!#ds&>7!&5|$!t-/\!#ew/>8Q!&5t'!sc%!sF'S>9!&6'1>8Q!&5a'!sC0!#e9p=!%pR$>:!#e97=>O1S>!xr$<O!#e90!s<%=!w[0<O!#e9F>:!#e91>:!#e9->:!#e9/>=!#e91=M!#e95=AQ=S!#e92E!yc'>p+02C!#e9>!#[U0EQ=JO2S>?!#[C+>?O1Q!#O8/O2fVO2S>@!sH'@O1!#[63S>AO1S>BO1S>CO2Q1?Q!s3%DO2S>EQ=@O!#XT6>EO!#eV3!sp%F!#eVl!sr%S>GQ!s%+!#XBp!%OY&!s#0!#eV'!uF%HO1S>!#[0+=B!um&>>!u=F!s%A!#[%,!xx+JQ!s%+!#Z~~!#Z~+!#WR$!#WO/>IQ1iQ>H!|1$=D!}++<WQ>!#Zt/!yH%!s4+D!s40G!#Zh$!x3$!#eV7EQ>A!#eV+EQ3J!w9$!#4}&c!#?]&8!#eV4W!#bo0!#eV/=7!#eV<Z!s^1!#eV,I!#eV/b!||0I!#Y?+!$dB%2S>KO2S>L!}6-L!#eS'YO2S>M!}@%[!}@&ZO2S>N!#d\3>NQ42!se$NO!$V/&[!#daBO2i2f3E64pB112f!#dS7Y!#f11>O!#dSF!,Rt$1?!s/%S>P!#491!uy&!sL$6XO2S>Q!~}9P!tH&!#An+!'K^$>RO!#Cj0!sg%!#dbt!t=&SO1S>TQ!s%+!|b~!|b->R!|b5R!#Cf+!v`&S>UQ>U!|l+>R!s^$!|P,!wV,!#a6,!s82!yx'!$N>/>KQ!z=0!&,8$>VO!#dUJY!xu'!s/$S>W!sD,=jO2Q:UO2S>!xn$Y!xl7W!xl'>!'1C2!s[%Z!sD,O2S>[!vH13Q>4O2S>\Q>\O3S>]!v?'3!sX$S>^!vB0!tr&_!vE0!s;&`!vH0!{;&a!$Qc8H!~9+b!}~&!tz$c!vg%Z!vg-dO1S>eO2S>fO2S>gO2S>hO2S>iO2S>jO2S>k!#dH%!vH%l!#dH,XO!#dH06KO!#d<2>m!$QW0Q!#d<3>n!$QW6QO!#d<2>o!#O];!#cp?!#W5$!#cT&8!#cTD!s\%q!sQ/!#ca38Q=r!#AG$S>p!#V{C!#UaXa!#Ua0=f!$Dxb!s+$d!s+$!#SI<!#S%+y!#:J$={Q!#Rr+cQ=}O3Q!#R^'<UQ>1!#Qq<S>q!#Qzg!#8V$]!#8V%S>r!s8/zO2S>s!s5&f[Q6QQ6gQ1?f\!#R1$\!#R1%9fAfRp+01Kp+01OO!vd%?i2g!+s#$6!&7$$gi2h!s7&!%rk$hQ4EQ>[Q>jQ>lQ>mQ>nQ!zK>1HQ!#^rM9Q!#k6&!#^o-!sO8!#^]$9O2S>tO4f9!{001!t2ApO4!#_3-!sb1!#_0~!#_0BCQ1B!#kP$>uO!#_8->v!#_8%Q!#k/Z=t!|O2w!|Ooi2i4__x9!s4$iQ!x|>!#]'-8!#7=%wO1S>x!#j<->!#]$$!s4'w!#jJ38O!#jJ'cQ1uQ<Uf9!#j<,!y-$yQ>y!#:`%<Vf9O!#\r9:O2f;O2S>!$#`&!#j]O!}yV!s+$if0Q>rQ!}a56n!}dF@!#Y9,g!}N-]Q>i!}N0!#\q&6pQ6n!#\b/!s]/^Q>h!s]1!#\b%6n!#\b/!sZ/_Q>g!sZ1!#\b%6g!u0'J!t{%4!sh:`Q>f!sh1!#[x%!#4_'fF!shAaQ>e!sh;3v!vu$=!sh@!&?t1!#E+${O!#[G0[!#[G1{O!#Vj=:4Q>7!s2&9}Q!&<o775O1S>|!t52\!t52|O!#\VG!&<s->9!&<s$!#[N-]!#\V/!&<h'!#[K$]!#\V5!&<t13vf^O!&<g73vf_!#\S0}Q:!#]^0!sF'S>~!&<91>}Q!&;o'!sC0!#\Sp>!,+4$?0!#\S7>VO1S?!sG$2O!#\S0!s<%3!wX/?2O!#\SF?!'>51Q?!'>6-!s4$!#\S,?3!#\S1>e!#\S5>YQ>k!#\S2H!#VY%?4p+02F!#\S;!#RR0HQ>bO2S?5!#R@+?5O1Q!#G6/O2fYO2Q40O2S?6O1S?7O1S?8O2Q1?Q!s3%9O2S?:Q>XO!#P76?!$5I'!#\6+!sp%;!#\6l!sr%S?<Q!s%+!#On~!#On+!#\6$!uF%=O1S?>!#9T'>Z!um&?4!u=F!s%A!#RU,!x[+?Q!s%+!#RR~!#RR,!+jc+!#O0&?>Q1iQ?!+NS$>\!#RH+3Q!v$%!|u'!yH%!s4+9!s40<!#R<$?;O!#\69HQ?6!#\6+HQ3J!w9$!#4]&f!#>]&O!#>]%!#?G$8!#?J&p!&'D$S?@!sF%!%2L&f2f1O3S?AO1!#Hg%?B!sC,1f0O3S?CO!%+7+!,OQ$S?D!#u}$?E!~Q&?E!s],3f2O3S?F!sz'g03kB!,O_C!&1<$!-IQ$HQ?!#>}$!$d]$1f0!#[z&1If7!u6-!s=,!%4\$x!uj-x!&0U$!#Ar'f!$,K$!u^'!+#|$xf0!#BK-3x!%~T$!uR$H!uR'!#C1%f2!sg-g03kcf0O1!uI9i2j1b!uH$jS?IQ1xQ?!#A;$jS?Jf0Q3pQ>s!#Cz$?K!$-m'xQ?K!,TA7?@!s=%?!$a\&?LQ?C!sC'D!#zc$?M!u#'MQ?F!tu+lE!,S{D!s+$8S?N!wE'L!t{$!$E8$8S?O!#N&'_!#Mp&?PQ!,CI$!wP&!s6$O3Q?IQ!uX'!sX%a!#`4-S?Qf7!ud,Q!uM&NQ!t1-c!#O5&?R!t12R!t1$fCf8f4!,b?'!%9a&d!#Zo$!#?,,d!%9a6d!%9a>!sw0e!sw4e!sw7e!sw=!}e&T!#d:+!#9u-T!#Z6+!%:1&O2S?S!#:+,S!#eF'!&GJ$3vff!#:3%eO2S?T!#e0%?T!t]+f!#e04!%>-&!uM%g!uM4h!uM7h!uM>6!$fb$vQ1w!sT&i!sT&S?UO!#5q$!#Kg+0O2i2k1z!y{$kg03leS?V!s\&O!%0O,!sb%>Q?U!tH&g03nLQ1wQ1I!t6&j!t6+WQ!,R\02!,xi$?XO2S?YQ!,RT32!,e\$?!,Uk%1!$BT3!,^v$?[O!#]A2?\!&g08!&43$?]!#]P3?^!#]P5?]O!#]P2?_!$op4!#Sw$!$qwI6g03o3!%-$&w!$nh,!#R&8Q4nf!&<]$?i2l8__sat25!%$N$li2m!s8&6!sJ%mQ?YQ?\Q?^Q?_!'^C&!s%-!'tR>!#Vm65Q7I!#Vm$!#Wy'5!sO;X!sO1!#WoA2Q7G!t$5!#WbL!,S/<!'b297!'b2/!$sjP!#Wg%S?`!sgZ!$8b%S?a!#XLC\!s~P!$Ez%?bO6S?c!$rY/!%$=cJS?d!yZ6!'e'$!%$;'f5Q1IO3S?eQ!s%%8!#:f%!%1h$!}M/!s+8!#V{BJS?f!&l^%yQ3qfm!#3U'!-@x$!s=-!#9x$h!s8/zO2S?i!s5'!#s3'!~f&jQ?gf3f9f=fAp+01_O;!#Sp,l!|a%O5i2n4Hl1!#b2$n!#Mk/UO2S?kg03oZQ?UO1O6!#6E,Q?kO2g040>p+02X!#9F5X!#9F+X!#lV&?lO2S?!%Ko,?!%Ko+hO2S?!%C5%j!#9L%iO2S?o!#9L&oO1Q?W!#9@'S?pQ41Q?pO1!#vbA!&:I$1?!s/%S?q!#NH1!#76'O2Q?ZO2S?rO!#MQ7q!tm%!'Qz$!#vf'!#7q%sO!#]^0!sk%!#vftY!#K7&tQ!s%+!#K7~!#K7+?sO!#K73s!#vc+!va&S?uQ?u!#AE'?s!s^$!#<F+!wW,!s8+?!s83!w'+!#s>$42!#sA2!-#i&S?v!yV&!yB$w!wg0!|:$k!|c+x!yO+!'Lg=!yQ2i!yQ'!s/$S?z!yQ6X!yQ'XO2S?{O2S?|!yT7z!{C-!yT,!#>g%}!yT3!sn$~!#w]$?!+;?$@0!wB1!+;+,!tR&S@1Q@1O3S@!vk'?}!sd$S@3!wH0!uE%@!+:n-!uZ'@5!wN0!|B%@6!wQ3?lQ!}e0!}Q$!v~%@7O1S@8O2S@9O2S@:O2S@;O2S@<O2S@=O2S@>!#=e-!#7-3!s%'=X!#=f'!#toD!#9xD?b!#:Bqd!#ll&!#:<'K!%;Qd!s+$!#uWB!#:?$7!#:?$@?Q!s%%!#:?&S@@Q!#u'i?hQ!#9\'fkQ?]Q?jQ1?flO1Q1cflO1!#9[$fQ!,h}$[!#9d$?!#9d4Q4EQ@0Q@=!xiH!s%+!%N_>!s%$=!,C5$1S@!+wV$!sN/@AO2Q<!%N`,@B!sw&@B!$U[-!#DeK;!#tT$!#u`D;!#u`%:O2O4f6!sD&=Zf;!#D:-!#DyA;Q>t!#Dy13!t<@;!t<$!t12!%Ftn!#uV$S@C!%O=f!+<?-7KQ@CO3!%EG$57Q7\!t0J!#F8D!~wFc!u>`!vB0CQ!$cT$S@D!%SXr!+?a2]O3Q7[O3S@EQ@D!%Sqo[!srJ!$YV,!s}A!%Ju07KO3!+Aq%!+@Y9@E!+@Y%!+:5-!#Iq&!s$,!#6gj!s+$ii2o5__x1!#SB$oi2p!s5$!&jZ$pQ!#4ZC!#Vf,:O!#W}+f3f;O!#Z,42!}h$!#7i%FQ!s%%!#K&'!sr-;!sT'Q<LQ1uQ>zf<!#|C,<O2S@GQ@G!#?Y+>2f;!&<w$!#?</!#@K&f=O2f>!#CT$I!sN%!#|GQ!#9I[!s+$!--v$o!s+$pf0!#K>/gO2!#9k8!#Ai'!#LQ$@HQ3v!#Lj$!#:+/3f4!#:07D!#:092Q@<!#:0/!$Z|3!-=M$@H!#}=/!si/3Q@;!si1!#}=%@H!#}=/!sZ/4Q@:!sZ1!#}=%?j!u@'Z!u/%4!sh5S@I!sk$5Q@9!sk1!#|V%!#=:'fV!sk<!sh$6Q@8!sh;!v}%fM!sh@1!#LS$}!%Eh$@!#|?,?xO2S@K!{l+!#Hh%!x[0xO!#w`F1}!%Ec$@L!s:020O3S@M!s7-1O3S@NO2S@OO2S@PQ!#{4$k!#{4%!s~&@JQ!#a$$k!xG$18Q!tt%?x!#`x%!#J#&!#`v&l!#Jb&@QO!#c30l!uF1@Q!uF6!#aQ%?[O2S@R!#aB+?]O!#a39!/9g$!#a02@S!#a08!->m$@T!#a03@U!#a05@TO!#a02@VQ?dQ!#W20o!ui+W!#W2-o!#W2&@X!s8/zO2S@Y!s5'!#M0'!th&ZQ@Wf3f;f?!$bJ$a!#W26Q@RQ@SQ@UQ@V!#Z96!#`pT6!#_n$6!#C1C3Q7W!sO1!#BuA6!#aI$!t$/6!#`pO!#AKD7i!#A@4S@[!#AC~!#ACL!s_\!tKF!u7,!#d69!#d398O6Q@[!#>a&!#A9e!%p&%L!%Y$4@[!#?hoJ!{U9!#3m$7n!#>u86!#>u%\Q!s%%!#>u'@!+CT$Hf9!#uX$@FQ18f=!#?r+7!$<R$!#6q7!s+/!%#i%!s[%6!#u~$!s[0!#>\oJ!#rs-!-w%$@XQ!#3Z+@Z!#6f/W!#Vx$oO1f6!#3_$fN!#3a$=!#3a4!#:Y%Li2q2_!w@%qQ@PQ1qQ@LQ@O!#8t%l!$5d+@LQ!$5d-m!$5d-!+@7&}!s+$!%Woh!'~YB!%Wos@]!%UdE!um'!$80-@O!vU$MQ@N!sL&n!vU-M!vU0o!vU/S@^!vX,!tM%!%UaA!se'S@_!tP0NQ!sq6!%Ua:!sb0!$9yp@7!#:}$`!$9y7?yO1S@aO1S@bO!$9y0!s<%c!{70b!#A?G@`!$9y1@`!$9y-@`!$9y/@c!}^-O2eQ@8eS@d!$9|4?|Q@>!$9|2X!#YL&ep+02V!$9|:?pO1S@fO1S@gO2Q1?Q!s3%hO2S@iQ?!,n9+!#KO-@iO!$9<4!sp$!-,E$@kQ1I!s%a^Q1_Q!su'lQ!s%+!#jJp!$nO@!uI%mO1S@n!#NI'?~!up&@e!u=F!s%A!#m-,!wv+oQ!s%+!#m-~!#m-,}O!#m-2@nQ1iQ!up%pO2Q@!&jd+?}Q!v'%!|>'@gO2S@q!s7-!yR$!,%O,@lO2S@sQ6v!x?$S@tO!#l,/!$9N&XQ?pO2eg041VQ?pg042mQ?pQ@IQ@qefSQ@refRp+0!'?g$Xp+01V!#SM&Q1Q!zy$!{n$HQ6c!&fY$!#r~-!s8$>Q1If0!':W$!~y$kp+01W!$7F$JfjO1f\O!'Cp$0!#=^&!&Wv%!#u}5YQ?vO2S@u!#uk+@uO1Q!#o1/O2fjO2S@v!#ua%@v!#MR,}!$o~%!~H%120e!t^$!vY'pO2efJQ@seQ@dQ@teO8!+CM%1}!#?4%3Q@kQ1}O3!s`$hQ1m!/Yf%!|L%O1eO4O5i2r3H2epB212ri2s5Hv25!$K<$si2t3Hv!$;;$t!'AR<i2u1a!sg$u!s+$!-S&$L!s24c!s2:b!s2'012f!{%$j01!%VE$f0!#Sp%fi2v2b!$+b$!+Z6$c!sP:c!sJ-b!sJ:!t@%vi2w4Hval!sR$wi2x4Hcv!#8g$x!ue+1!ue3!#9/$i2y4Hnb!#\2$y!sT?212ui2z4Hho!yp%zi2{3Hb!s3%{!'HuD|3Hhs!s3$|!sSE}3Hi!-hi$}!sSE~4Ebu!#^i$~!ugD304Hnb!s4$30!sTB`!s+$!-_,$!|C%j!s+$4!'8P&Q:iQ!'9N7\O!'9N0\!#5T$wO1!'9N$@wO!'9N&\O1O4g044Af0O1O3!'?>01!#4j-:kQ!#x031^!t%%xO!&{s,!s:&y!'9B@!/g'$!#>[,!sk$!'9,4@yO2Q:v!s='!#4>&!sk/!#?&$IQ:dO2!#3^1p!-fd+!~c'Q!'8}<!#6'$1_!#46$!s1&!#|G%1_!#|G%!+},$!'#G9!-3:$1?!s/'!vO4!-mx&4m!v=45O1Q!'<J&!'<?-!'7g,Q18Q4pQ;!$H@%Q!';z$!';X-!'-i,!uV6!t=/6O1Q!':E&:uQ!'2r-5BQ;!+lI&!'9i$:xQ!'1b:!vS&cQ3OQ:y!',E$f!&xO,8!xd/d!xd,!'4E-:O!&vV55`O2Q;B!s=&;2Q;4Q!'3I-<!ua=Q18Q;8Q!'&=-;4Q;G!sr':Q;;Q;<Q!'%08!uH&gQ3OQ;=!&}[$!&Y@';!'mv&!u/$=!u/7!{p+!''|&;N!tG'CQ;DQ!'&`-@O!&rD=;DQ;!,3p%Q;HQ;IQ;JQ!&zR6!u$&k!u$$K!&w`$!u$+5o!u$,?!&ws$!sz'OQ;PQ!&{]-D!t]9!$2eA!,q@%!&t<&@!$+:51!/k+&;TO2S@!#Fz9zO!$27v!&|j%@|O1S@}Q!s%+!#D2~!#D2%S@~!$-Q,!tW&A!%tq+!un&{O2Q!sP$A!&n]+!#3b&A0Q5|O2SA1QA!#6/+A0!sR$!z3-!wM+8Q;\!s>,@!%rZ%;!%%iL!,w1%!&zk&A2Q5{O2SA3!wy6A!t}$!%/D-!-;j%A4!u[2!sj%5!sS%A4O2O2SA6!ua14!#mq'!sl%O2SA7QA7O3SA!-1E&A4!sd$SA9!ua$Z!s+$[!v#-!xg-!sk%1SA:O2SA;Q!+YL$!sB+!$5?$A<O1SA=O2SA>O2SA?O2SA@O2SAAO2SABO2SAC!#hy%5xO2SADQ4nQ;U!#hq8!&~l%!|U1SAE!#hq/5~!#hb3AF!-aH6~O!#hb2AGQ!#fz>!,CLd7jQ!,Bp'!#`h'!,BmJ!s+$!#`^%!tv0!xS%7PQ7QO3Q!,AwBf0Q5~!#jM+!x4&HQ!&{k$Q1cfEO1f@!+5K:A6QABQADQAEQAFQ!vQ21!$/a&!%^A4!&M\$P!};$!&M@4!,8vb!vz%^!vz3=v!#dZZ!uM3!w',R!&R\-!}=/7R!}g&!$H\$`Q>0f5O!#c;:!#c%=!wi%AH!#yt+!wl&I!wl3fpftO8!wp:8QAA!wp0!#y[3!s}$QAIO!%UV9A9QA@!si1!#y[%AI!%UV:;ZQA?!sZ1!#y[%AH!u-'8ft!%T#:;[QA>!yv9!#qB9R!#pE17I!%&U-!%&aP!z:;!-sL+!,4l$!#lWA!sU,!$O`$!zAM!ud,!&Ek$:|!#4c$f3!y]I!w,%5~!y?&f4!y8$6!xM:;QA=!w20!,5P61!#88&Jp+01H!yB8!#@S18!#bx3!sq%0!so%KO1SALO!#c#0!s<%M!#c#-A!&y:$!#c#2SA!#C{&!,4Z$AM!#f1$AO!s=%!#<n-!,4L1@|O1SAP!tI/@}!tA0PO!#dB=!,3a$@}!#}o-8<Q8IQ8FQ8JQAN!$|@3!,0m-AO!,0m&!#h~%AJ!#lQ-!,0%,!s?&!#hQ-!,/~=!+th'!#Er$!,/u:3!x7'Q!#j@,ARQ!,/S-!sB&SAS!tJ0AQARQ!,/1'!sC0!#iVb!#f|+!#?:+Tp+01l!,/14A<!sF%U!&@W8VO1SA!s'$W!ys3!s<$X!xX0WO!#itFAU!#it1AU!#it-AU!#it/AX!#it1A=!$|o5A3QAC!sD$!u_0!$|[4!#S2&nQA<O2fBO2SAYO1SAZO1SA[O2Q1?Q!s3%\O2SA]Q5!#Iu8A]O!#iq3!sp%^!yP$1I!s%a!y|$!sr%SA_Q!s%+!#g2~!#g2+!#in$!uF%`O1SAa!#GG'A!#bT$HQAT!u=F!s%@A:!s%,!uN~!uN-!#IA$!#I>0aQ1iQA`!zp$A7!#K{+4QA!+=$,IQ!y4%!s4+\!s40_!#L#$!ww$!#iK61nQAYO2ei312E5pB0131i322E4!s2$2!#`J10!#_t432E3!sR$3!sRE42E2!sR$4!#`F1!sR652E1!sR$5!sR=!'N<%^!'t?%:h!+d4$!#6M&!#a4-jf!++W&!#`y3Z!#`y1!$oC$A!'{w'A!'{w+Z!#`y%5^!+,$$!++}%!t7&i361dn0113601!'uE'j1261112j00!/=3$pB2!td$213!#=E$!se%7!#gK9!+U/$j!ub&TQ!&AE%4!/Z82!#[f'T!#8q$>!s51!/Z8,!s8&@!s513!/Z+%TO!/Z+0!sE$SAcO1Q1YQ!s-%V!s-&R!s-%!vi+T!vi2!sb&d!#Q<$e!sO2;Q!s@%!w'$dO1SAfQ2D!s1$Q1\!s-%!+F7$3G!st-gO1Q3IQAg!/Z;TUO!+:l2!/t4$Q!-{PB!sL&!-{M8!sC%!#]H'!/u-$5O!-{J%AhQ3`QAh!+:R'!tb2V!tb5V!tb'1!tb'1!tb6!sL&!-{D8V!tb1V!tb,!-{>?AiO1QAi!s%B3P!s+$iQ16Q!sX$!%lt-!sdD!s%=!#6R,1!s$aO!-{>8!+'A$!~_&AeQAf!|3-4!|i'!+'W6W!#XC+WO!%#g'Aj!#vW+AjO!+'W8Ak!+'W<A!'cQ%QAkO1SAl!+'WEAk!%ft3AkQ42QAl!+'WgU!u`,U!u`+f!t@%!+'T@!&MQ2e!#4b+<!w''2ei376Hroot!#qy$7i383Hdb!s3$8!#9:D93Hl!sS%9!sSE:5Hlbnd!sU$:!#9jD;4Hdt!#:@$;!sTE<4Hl!sT&<!sTE=4Htds!sT$=!sTE>4Hlc!sT%>!sTE?4Htbl!sT$?!sT=i3@2HLpB213@i3A3Hby!s3$Ai3B5Hleft!sh$Bi3C2H!w%%C!w%ED2Hh!sR$D!sR?2!sR$E:rc_walloc!xk%Ei3F:rc_leafpo!uf%Fi3G<rc_holdclean!s<$Gi3H<rc_next_bit!sR%Hi3I9rc_outcap!s9$Ii3J7!s9%!t2%Ji3K8rc_wcou!sI%Ki3L!sI&!u]%Li3M4Ham!s4%Mi3N3Hb!yL%Ni3O3Hb!tS%Oi3P3Hb!uf%Pi3Q5Hlen!tY%Qi3R6!vd$u!s6$Ri3S6Hin!#zw%3Si3T!sU$!td%Ti3U5Hsane!s5$Ui3V6Hwhav!s6%Vi3W6Hwnex!w[%Wi3X4Hw!#|A$3Xi3Y3Hho!s3$Yi3Z6Hbyte!tW%Zi3[4Hb39!s4$[i3\4H!vz'\fGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3!#{h%Hi3]6rc_posi3^9rc!wC$39i3_8rc_!tE$i3`7!ww&i3a6rc_wini3b!w<$nexti3c!s2$havei3d7rc_sanei3e7!xk$n0i3f8rc_!vM$i3g!y&%ftu32i3h!sK&si3i!tB$!sm%j!s2$nleni3k!tg$ndisti3l6rc_ambn1!zG+H113]13^13_13`13a13b13c13d13e13f13g13h13i13j13k13l13L13K13J13I13H13G13F13E!{1'm2HM!vq$mi3n2HC!s2$n!{iEo2Hm!sR$oi3p2HR!s2$pi3q1q!s1$qo").
Qed.

Lemma cost_LEN_ :
  forall q, ReachSt q -> h_mode (s_hdr (q_st q)) = M_LEN_ ->
  CostStep q (inf_LEN_ q).
Proof.
  intros q HR Hm.
  pose proof HR as (HC & HM).
  pose proof HC as [Hpos Hb39 Hbytes Hho Hwin Hwnext Hwhave Hsane
                    Hlen0 Hinbud Hleftu Hlens Hbh Hbn Hbd Hamb].
  pose proof Hpos as (Hh & Hb & Hleft).
  assert (HRm : ReachSt (qmode q M_LEN)).
  { split.
    - constructor; bsimp; try assumption.
    - apply reach_mode_scc; [left; bsimp; reflexivity| | | | |].
      + pose proof (rm_tblL q HM (or_intror (or_introl Hm))) as HL.
        unfold LenTblSide in HL |- *.
        bsimp. exact HL.
      + (* (D') rm_tblpd at LEN_ transports to the LEN re-dispatch (s_tab framed) -- an earlier development run proposed cure *)
        pose proof (rm_tblpd q HM (or_intror (or_introl Hm))) as HT.
        unfold StepPres.TblPDSide, tbl_of in HT |- *. bsimp. exact HT.
      + pose proof (rm_bits14 q HM (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl Hm))))))) as HB.
        bsimp. exact HB.
      + pose proof (rm_tblwid q HM (or_intror (or_introl Hm))) as HW.
        unfold TblWidSide, tbl_of in HW |- *. bsimp. exact HW.
      + (* cand13 rm_dsub at LEN_ transports to the LEN re-dispatch (s_tab framed) *)
        pose proof (rm_dsub q HM (or_intror (or_introl Hm))) as HD.
        unfold StepReach.DistSubSide. unfold tbl_of in HD |- *. bsimp. exact HD. }
  unfold inf_LEN_.
  eapply CostStep_pre with (q1 := qmode q M_LEN).
  { unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac. }
  apply cost_LEN; [exact HRm | bsimp; reflexivity].
Qed.

(* ==========================================================================
   14.  The dispatch, under the THIRD parked leaf: the TABLE-chain cost
        arms (discharge route: mirror of [pres_TABLE]/[pres_LENLENS]/
        [pres_CODELENS] with the [CB] conclusion — mechanical but large;
        their fallthrough tail consumes [cost_LEN_], which is Qed above).
   ========================================================================== *)

Variable Hcost_tbl : forall c q,
    ReachSt q -> CostAux (q_st q) ->
    (h_mode (s_hdr (q_st q)) = M_TABLE -> CostStep q (inf_TABLE c q))
    /\ (h_mode (s_hdr (q_st q)) = M_LENLENS -> CostStep q (inf_LENLENS c q))
    /\ (h_mode (s_hdr (q_st q)) = M_CODELENS -> CostStep q (inf_CODELENS c q)).

Lemma centry_of_reach :
  forall q, ReachSt q -> CostAux (q_st q) -> CEntry q.
Proof.
  intros q (HC & HM) Ha.
  pose proof HC as [Hpos Hb39 Hbytes Hho Hwin Hwnext Hwhave Hsane
                    Hlen0 Hinbud Hleftu Hlens Hbh Hbn Hbd Hamb].
  pose proof Hpos as (Hh & Hb & Hleft).
  constructor; try assumption.
  intros j. exact (proj1 (Hbytes j)).
Qed.

Theorem cost_step :
  forall c q, ReachSt q -> CostAux (q_st q) -> CostStep q (inf_step c q).
Proof.
  intros c q HR Ha.
  pose proof HR as (HC & HM).
  pose proof (centry_of_reach q HR Ha) as CE.
  pose proof HC as [Hpos Hb39 Hbytes Hho Hwin Hwnext Hwhave Hsane
                    Hlen0 Hinbud Hleftu Hlens Hbh Hbn Hbd Hamb].
  unfold inf_step.
  destruct (q_mode q) eqn:Hm; unfold q_mode in Hm.
  - exact (cost_HEAD c q CE Hm).
  - exact (cost_FLAGS q CE Hm).
  - exact (cost_TIME q CE Hm).
  - exact (cost_OS q CE Hm).
  - exact (cost_EXLEN q CE Hm).
  - exact (cost_EXTRA q CE Hm).
  - exact (cost_NAME q CE Hm).
  - exact (cost_COMMENT q CE Hm).
  - exact (cost_HCRC q CE Hm).
  - exact (cost_DICTID c q CE Hm).
  - exact (cost_DICT c q CE Hm).
  - exact (cost_TYPE c q CE Hm).
  - exact (cost_TYPEDO c q CE (or_intror Hm)).
  - exact (cost_STORED c q CE Hm).
  - exact (cost_COPY_ q CE Hm).
  - exact (cost_COPY q CE Hm).
  - exact (proj1 (Hcost_tbl c q HR Ha) Hm).
  - exact (proj1 (proj2 (Hcost_tbl c q HR Ha)) Hm).
  - exact (proj2 (proj2 (Hcost_tbl c q HR Ha)) Hm).
  - exact (cost_LEN_ q HR Hm).
  - exact (cost_LEN q HR Hm).
  - apply cost_LENEXT; [exact CE | exact Hm | exact Hamb].
  - apply cost_DIST; [exact CE | exact Hm | exact Hamb].
  - apply cost_DISTEXT; [exact CE | exact Hm |].
    exact (proj1 (rm_extra q HM (or_intror Hm))).
  - apply cost_MATCH; [exact CE | exact Hm |].
    exact (proj2 Ha (or_intror (or_intror Hm))).
  - exact (cost_LIT q CE Hm).
  - exact (cost_CHECK q CE Hm).
  - exact (cost_LENGTH q CE Hm).
  - exact (cost_DONE q CE).
  - exact (cost_BAD q CE).
  - exact (cost_MEM q CE).
  - exact (cost_SYNC q CE).
Qed.

(** The loop composition: [CB] from the entry to the exit payload, with
    ReachSt threaded by [step_pres]. *)
Lemma cost_loop :
  forall n c q r,
    ReachSt q -> CostAux (q_st q) ->
    inf_loop n c q = Some r ->
    match r with
    | InfLeave q' => CB q q'
    | InfRet q' rr =>
        CB q q'
        /\ exists q0, ReachSt q0 /\ inf_step c q0 = InfRet q' rr
    | _ => True
    end.
Proof.
  induction n as [|n IH]; intros c q r HR Ha H;
    [cbn [inf_loop] in H; discriminate|].
  rewrite inf_loop_S in H.
  pose proof (cost_step c q HR Ha) as HS.
  pose proof (step_pres Hdyn c q HR) as HP.
  destruct (inf_step c q) as [q1|q1|q1 r0|m0|] eqn:ES.
  - cbv beta iota in HP. cbn [CostStep] in HS.
    pose proof (IH c q1 r HP (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
                  (proj2 HS))))))) H) as HRc.
    destruct r as [q'|q'|q' rr|m1|]; try exact I.
    + eapply CB_trans; eauto.
    + destruct HRc as (HCB & Hprov).
      split; [eapply CB_trans; eauto | exact Hprov].
  - injection H as <-. cbn [CostStep] in HS. exact HS.
  - injection H as <-. cbn [CostStep] in HS.
    split; [exact HS |].
    exists q. split; [exact HR | exact ES].
  - injection H as <-. exact I.
  - injection H as <-. exact I.
Qed.

(* ==========================================================================
   15.  Leave/entry transport and the [Hcall] discharge.
   ========================================================================== *)

Lemma uw_pres :
  forall al fr s o cp s',
    uw al fr s o cp = Some s' ->
    h_mode (s_hdr s') = h_mode (s_hdr s)
    /\ u_length (s_cur s') = u_length (s_cur s)
    /\ u_extra (s_cur s') = u_extra (s_cur s)
    /\ s_bits s' = s_bits s
    /\ s_hold s' = s_hold s.
Proof.
  intros al fr s o cp s' H. unfold uw in H. cbv zeta in H.
  destruct (if w_alloc (s_win s) then Some (w_win (s_win s))
            else if al then Some fr else None); [|discriminate].
  destruct (Z.leb _ cp).
  - injection H as <-. bsimp.
    cbn [set_whave set_wnext set_wsize set_win set_alloc
         s_hdr s_cur s_bits s_hold u_length u_extra h_mode].
    repeat split; reflexivity.
  - destruct (negb (Z.eqb _ 0)); injection H as <-;
      cbn [set_whave set_wnext set_wsize set_win set_alloc
           s_hdr s_cur s_bits s_hold u_length u_extra h_mode];
      repeat split; reflexivity.
Qed.

Lemma CostAux_transport :
  forall s s',
    h_mode (s_hdr s') = h_mode (s_hdr s) ->
    u_length (s_cur s') = u_length (s_cur s) ->
    u_extra (s_cur s') = u_extra (s_cur s) ->
    CostAux s -> CostAux s'.
Proof.
  intros s s' E1 E2 E3 HA. unfold CostAux in HA |- *.
  rewrite E1, E2, E3. exact HA.
Qed.

Lemma inf_leave_tail_facts :
  forall c q0 wrote,
    br_have (q_br (fst (inf_leave_tail c q0 wrote))) = br_have (q_br q0)
    /\ s_bits (q_st (fst (inf_leave_tail c q0 wrote))) = s_bits (q_st q0)
    /\ o_put (q_ob (fst (inf_leave_tail c q0 wrote))) = o_put (q_ob q0)
    /\ o_left (q_ob (fst (inf_leave_tail c q0 wrote))) = o_left (q_ob q0)
    /\ u_length (s_cur (q_st (fst (inf_leave_tail c q0 wrote))))
       = u_length (s_cur (q_st q0))
    /\ u_extra (s_cur (q_st (fst (inf_leave_tail c q0 wrote))))
       = u_extra (s_cur (q_st q0))
    /\ h_mode (s_hdr (q_st (fst (inf_leave_tail c q0 wrote))))
       = h_mode (s_hdr (q_st q0)).
Proof.
  ltac2:(KReplay.run1z (kr_t_GtDecCost ()) [] "##ecp%1p%2p%3p'2g047;g0000S10g00H9S11g01XaS12g02TPS13g02O^S14g02Tng048[g006FS15g007cS16f1O1O1S17O1g00ElS18g00FoS19Q19g00GT!sG%:O1O2g00HWS1;O2O1Q13Q14f0Q1;O2S1<O1O2S1=g0127S1>Q1>g00:]S1?g0030S1@Q11g00ZVS1Ag00DPS1Bg04:9S1CQ10!sD$4:VS1D!s4+;6S1Eg03YAS1Fg04<VS1Gg04>6S1HQ1>Q10f0g04?US1Ig021@S1JQ1FQ1Ff3g04A3S1Kg03\?S1Lf3!uZ$Y\S1Mg04BSS1NQ!s=%!s?$n;S1Og00nXS1Pf3O1Q1AQ1B!sF%S1QO2S1RO2O2O2S1Sg04D0S1TQ1LQ1SO1S1UQ!s~$EQS1VQ1UO1f2!sT'Wg04FoS1XQ16Q1WO1!sQ%HPS1YQ15Q16!t4'Z!s]/[g04IoS1\g04KPS1]Q1ZO1g04LoS1^!s3'NNS1_g00]SS1`!u-%Og01bCS1aQ!s8%O1S1bf2O2f2O3O3O2Q1[n010!s#$20101Q1R!sD$2S1cg04OnS1d!uQ$c!t{$!s%%g01f_S1e!u<$cO1S1fO1!wM$1Q14g04QPS1g!uG$fO1S1hO1!y4$Q1;Q18Q!yi$!s%':O!z8$O1S1iO1S1j!t^-000!z&$3JS1k!yL%4hS1lQ1hO1S1m!sv$!s%A!t<%!t$$nO1S1o!sZF!s%<i201mn011!ti$P0!s#bO2Q!uM$Q!u@H!s%+!uI%n!vR%p!sB1p!siG!u8o!z_%q!xk'2g04RnS1rQ12Q14Q1R!xg&4f2!s0$!s2$g04SKS1sf4!zw$TjS1t!sA,VGS1uQ1qO1S1vg04WdS1wO2O2g04Y=S1xQ1v!y;01S1yO2Q1yO4O3S1zO1O1Q1QO3Q1?Q1@!tg$!zj%zO1S1{O!s6&!{x%!sM0aQ1`!sM&|O1Q1b!sD-g00\5S1}Q!sA%}!|b+!sJ1V_S1~g00X?S20Q1{O1S2!t_$~Q20!~@,22!s_23PcS23Q!sR$23Q!sF'@!y:$l!|[${!uP%l!~P$O3!wD%!s$%f0g02]?S24!uA'AQ1Bf2!t:%5Q25!v,4!sC'6Q26O3S27!u~2!sF'8Q28O3S29!sF-}!sF-:Q2:O3S2;!sF-!ub'!sI&<O1S2=Q2=O3S2>!sN,23Q!sB%?Q2?O3S2@!ug1!sg+AO1S2BQ2BO3S2CO2S2DO2S2EO2S2FO2S2GO2g01Y\S2H!t#$5O2Q24Q27Q2GQ!s:&6!s:&9Q2F!s:'8!s:&;Q2E!s:':!s:&>Q2D!s:'=!s:&@Q2C!s:'?O2!s1$kQ2BO2O4!s$,S2I!v'-AQ1BQ1EQ1FQ1GQ1HQ1IQ!#:='2Q1KQ1Lf2!#6^%N!s3&O1Q1OQ1P!s?$25O2S2J!|}&2KQ!#9f$2KO1S2L!s^$VQ2LO1f1!sJ'MQ!#9\$2M!t#&YQ2A!sG/NQ1\Q1]!s<$Q1^!s-&_!xG&Q1OQ28f1O2f1!#8y%2J!s3$2S2OQ!#8c$2O!#8c,!|r&2OO1S2P!#8^,Q!#8Y$2PO1S2Q!#8Y-!#8:3!#5f&lQ2QO1S2R!#4}E!#7x_!#7su!u'H!s%+!#7f~!#7fK2S!#7f'Q!#7a'2J!#7a'1!#7a+Q1s!#?A$t!s`%T!s:$uQ2SO1S2UQ!#7P$Q1xQ2U!#7K12VO2S2W!{A$!#4=5Q2WO1S2XO!}`$!#7;3!sD%YO!}j$!sD/}Q!s<%:!s<0~Q20Q2XO1S2ZO!}v$3!#3}0!s<$?!#6`12X!tl%B!#6[0e!~'4!#F#%Q!#Ez&Q2WQ2VO4O3S2[!uX=[O1S2\!uX;!sD$]!uX8]!uX;\O1S2^!uX8^!uX8\!uX:!#4`@2N!~]-_!~]'_!~]6_O1S2`!~]6`O1S2a!~]KaO1S2b!{tF!~]~!~]Yb!tPO!~]~!~]Nc!~],!~/,cO1S2d!~//d!~/3eO2S2f!{U=fO1S2g!{U;!sD$h!{U8h!{U;gO1S2i!{U8i!{U8g!~/\fQ2e!~/%j!uX=jO1S2k!uX;!sD$l!uX8l!uX;kO1S2m!uX8m!uX8k!uX9i211b!yA$101!#OB$pB2121!uqE!#@9/>!s;$=!#@B/1!#@B%1!#@B-1!#@B,!s0$AQ1B!#VU%2nO2S2o!z-'p!#@N&pO1S2q!#@N&qO1f!zR+r!#@N&r!#@N'17!sG/s!#@N%17!#@N$!s-%_Q1`f!tW'a!s3&O1S2tf0O2f0!#@Z&s!#RU12o!sD$2S2u!#54&u!#545uO1S2v!#545vO1S2w!#54JwO1S2x!~KF!#54~!#54Wx!tPO!#54~!#54Ly!#@k6o!wo&<!#@d'2!#@d'!#5X&yO1S2z!#5X-z!#5X2{O2Q2{!#3,$|!}?%n!#3,5|O1S2}O!#N7&!zQ&~!#395|O1S30O1Q2t!#391!s<$!#N7$!sf%31!#3E5}O1S3!uA$!#NA&!sS&3O1S34!#3Y1!sP$23Q!sD%5!#3a2}O!#P~&7O1S36!#6CIg04Z]f2f1!|}%S37!v8<3!t#$8O1Q!v+7!sD%9!v+89O1Q!ux738O1S3:O1Q!ud5!s<$!u\338!tl$!uT4i225wrotepB0122i232q0!s2$3i241c!s1$4o").
Qed.

Lemma inf_leave_facts :
  forall c q',
    br_have (q_br (fst (inf_leave c q'))) = br_have (q_br q')
    /\ s_bits (q_st (fst (inf_leave c q'))) = br_bits (q_br q')
    /\ o_put (q_ob (fst (inf_leave c q'))) = o_put (q_ob q')
    /\ o_left (q_ob (fst (inf_leave c q'))) = o_left (q_ob q')
    /\ u_length (s_cur (q_st (fst (inf_leave c q'))))
       = u_length (s_cur (q_st q'))
    /\ (h_mode (s_hdr (q_st (fst (inf_leave c q'))))
        = h_mode (s_hdr (q_st q'))
        \/ h_mode (s_hdr (q_st (fst (inf_leave c q')))) = M_MEM)
    /\ (CostAux (q_st q') -> CostAux (q_st (fst (inf_leave c q')))).
Proof.
  intros c q'. unfold inf_leave. cbv zeta.
  assert (Hrb : br_have (q_br (q_restore q')) = br_have (q_br q'))
    by reflexivity.
  assert (Hrbits : s_bits (q_st (q_restore q')) = br_bits (q_br q'))
    by reflexivity.
  assert (Hrmode : h_mode (s_hdr (q_st (q_restore q')))
                   = h_mode (s_hdr (q_st q'))) by reflexivity.
  assert (Hrlen : u_length (s_cur (q_st (q_restore q')))
                  = u_length (s_cur (q_st q'))) by reflexivity.
  assert (Hrext : u_extra (s_cur (q_st (q_restore q')))
                  = u_extra (s_cur (q_st q'))) by reflexivity.
  destruct (negb _ || _).
  - destruct (uw (n_walloc c) (n_wfresh c) (q_st (q_restore q'))
                 (q_ob (q_restore q'))
                 (q_out (q_restore q') - o_left (q_ob (q_restore q'))))
      as [st'|] eqn:EU.
    + apply uw_pres in EU.
      destruct EU as (U1 & U2 & U3 & U4 & U5).
      pose proof (inf_leave_tail_facts c (qset_st (q_restore q') st')
                    (q_out (q_restore q') - o_left (q_ob (q_restore q'))))
        as (T1 & T2 & T3 & T4 & T5 & T6 & T7).
      cbn [qset_st q_br q_ob q_st] in T1, T2, T3, T4, T5, T6, T7.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
      * rewrite T1. exact Hrb.
      * rewrite T2, U4. exact Hrbits.
      * exact T3.
      * exact T4.
      * rewrite T5, U2. exact Hrlen.
      * left. rewrite T7, U1. exact Hrmode.
      * intros HA.
        eapply CostAux_transport;
          [rewrite T7, U1; exact Hrmode
          | rewrite T5, U2; exact Hrlen
          | rewrite T6, U3; exact Hrext
          | exact HA].
    + cbn [fst]. bsimp.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * right. reflexivity.
      * intros _. unfold CostAux. bsimp. aux_vac.
  - pose proof (inf_leave_tail_facts c (q_restore q')
                  (q_out (q_restore q') - o_left (q_ob (q_restore q'))))
      as (T1 & T2 & T3 & T4 & T5 & T6 & T7).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
    + rewrite T1. exact Hrb.
    + rewrite T2. exact Hrbits.
    + exact T3.
    + exact T4.
    + rewrite T5. exact Hrlen.
    + left. rewrite T7. exact Hrmode.
    + intros HA.
      eapply CostAux_transport;
        [rewrite T7; exact Hrmode
        | rewrite T5; exact Hrlen
        | rewrite T6; exact Hrext
        | exact HA].
Qed.

(** Entry transport into [inf_st0] (the M_TYPE -> M_TYPEDO rewrite is
    between two uncounted modes). *)
Lemma st0_facts :
  forall a,
    br_have (q_br (inf_st0 a)) = g_avail_in a
    /\ br_bits (q_br (inf_st0 a)) = s_bits (g_st a)
    /\ o_put (q_ob (inf_st0 a)) = g_next_out a
    /\ o_left (q_ob (inf_st0 a)) = g_avail_out a
    /\ cpend (q_st (inf_st0 a)) = cpend (g_st a)
    /\ (CostAux (g_st a) -> CostAux (q_st (inf_st0 a))).
Proof.
  intros a. unfold inf_st0.
  destruct (h_mode (s_hdr (g_st a))) eqn:E; cbv beta iota;
    (refine (conj _ (conj _ (conj _ (conj _ (conj _ _)))));
     [ reflexivity | bsimp; reflexivity | reflexivity | reflexivity
     | unfold cpend; bsimp; rewrite ?E; reflexivity
     | intros HA;
       first [ exact HA
             | unfold CostAux; bsimp;
               split; [intros HXv; discriminate
                      | intros [HXv|[HXv|HXv]]; discriminate] ] ]).
Qed.

(** The same ret-code census the re-entry lap owes (an earlier development run ASK 3):
    at assembly time ONE lemma discharges both uses. *)
Variable Hret : forall c q0 q1 rr,
    ReachSt q0 -> inf_step c q0 = InfRet q1 rr -> rr <> Z_OK.

Lemma cpend_eq_transport :
  forall s s',
    h_mode (s_hdr s') = h_mode (s_hdr s) ->
    u_length (s_cur s') = u_length (s_cur s) ->
    cpend s' = cpend s.
Proof.
  intros s s' E1 E2. unfold cpend. rewrite E1, E2. reflexivity.
Qed.

(** The [GtDecPump.Hcall] discharge. *)
Theorem call_cost :
  forall a,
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
Proof.
  intros a HR Haux Hn1 Hn2 Hn3 Hno.
  destruct (st0_facts a) as (S1 & S2 & S3 & S4 & S5 & S6).
  unfold inflate_model.
  rewrite Hn1, Hn2, Hn3. cbv beta iota.
  destruct (inf_loop (Inflate.inf_fuel (inf_st0 a)) (inf_ctx a) (inf_st0 a))
    as [ri|] eqn:EL; [|exact I].
  pose proof (cost_loop _ _ _ _ HR (S6 Haux) EL) as HCL.
  destruct ri as [q1|q1|q1 rr|m0|]; try exact I.
  - (* InfLeave *)
    destruct HCL as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
    destruct (inf_leave (inf_ctx a) q1) as [q2 rr] eqn:ELV.
    pose proof (inf_leave_facts (inf_ctx a) q1) as HF.
    rewrite ELV in HF. cbn [fst] in HF.
    destruct HF as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
    intros _.
    cbn [r_q r_ret].
    assert (Hc2n : 0 <= cpend (q_st q2) /\ cpend (q_st q2) <= 258).
    { apply cpend_le_258; [exact (F7 C8) |].
      rewrite F5. exact C7. }
    assert (Hc2r : cpend (q_st q2) <= cpend (q_st q1)).
    { destruct F6 as [F6|F6].
      - rewrite (cpend_eq_transport (q_st q1) (q_st q2) F6 F5). lia.
      - unfold cpend at 1. rewrite F6.
        pose proof (cpend_le_258 (q_st q1) C8 C7). lia. }
    unfold Kq in C2. unfold Wq in C1, C2.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _
              (conj _ (conj _ _)))))))).
    + rewrite F1, F2. lia.
    + rewrite F1, F2, F3. lia.
    + rewrite F3. lia.
    + rewrite F3, F4. lia.
    + rewrite F1. lia.
    + rewrite F2. lia.
    + lia.
    + lia.
    + exact (F7 C8).
  - (* InfRet: killed by the ret census *)
    destruct HCL as (_ & (q0 & HR0 & E0)).
    cbn [r_ret r_q].
    intros Hok. exfalso.
    exact (Hret _ _ _ _ HR0 E0 Hok).
Qed.

End CostSweep.

(* ==========================================================================
   16.  The faces, with the FULL leaf census in one type: what remains
        between this tree and the two decode faces is exactly the six
        premises below (three shared with the an earlier development run re-entry lap,
        three of this lane's parked leaves — see each Variable's header).
   ========================================================================== *)

Theorem decode_raw_modulo :
  forall (Hdyn : DynTblOk)
         (Hsel : forall q h b2 nb,
             ReachSt q -> h_mode (s_hdr (q_st q)) = M_LEN ->
             inf_decode sub_len
               (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
               (t_lenbits (s_tab (q_st q))) (q_br q) = DecOk h b2 nb ->
             1 <= nb
             /\ 0 <= c_val h
             /\ (c_op h <> 0 -> Z.land (c_op h) 32 = 0 ->
                 Z.land (c_op h) 64 = 0 ->
                 3 <= c_val h
                 /\ c_val h + Z.shiftl 1 (Z.land (c_op h) 15) - 1 <= 258))
         (Htbl : forall c q,
             ReachSt q -> CostAux (q_st q) ->
             (h_mode (s_hdr (q_st q)) = M_TABLE ->
                CostStep q (inf_TABLE c q))
             /\ (h_mode (s_hdr (q_st q)) = M_LENLENS ->
                CostStep q (inf_LENLENS c q))
             /\ (h_mode (s_hdr (q_st q)) = M_CODELENS ->
                CostStep q (inf_CODELENS c q)))
         (Hret : forall c q0 q1 rr,
             ReachSt q0 -> inf_step c q0 = InfRet q1 rr -> rr <> Z_OK)
         (Hreenter : forall c q0 q1,
             ReachSt q0 -> inf_step c q0 = InfLeave q1 ->
             (forall j, 0 <= n_wfresh c j < 256) ->
             EntryOk (q_st (fst (inf_leave c q1)))
                     (q_z (fst (inf_leave c q1))))
         (Hshape : forall c q0 q1,
             ReachSt q0 -> inf_step c q0 = InfLeave q1 ->
             0 <= br_have (q_br (fst (inf_leave c q1)))
             /\ (n_flush c = Z_NO_FLUSH -> snd (inf_leave c q1) = Z_OK ->
                 br_have (q_br (fst (inf_leave c q1))) = 0
                 \/ o_left (q_ob (fst (inf_leave c q1))) = 0)),
    ZRepro_Decode_raw.
Proof.
  intros Hdyn Hsel Htbl Hret Hreenter Hshape.
  exact (decode_raw_face Hdyn Hreenter Hshape Hret
           (call_cost Hdyn Hsel Htbl Hret)).
Qed.

Theorem decode_auto_modulo :
  forall (Hdyn : DynTblOk)
         (Hsel : forall q h b2 nb,
             ReachSt q -> h_mode (s_hdr (q_st q)) = M_LEN ->
             inf_decode sub_len
               (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
               (t_lenbits (s_tab (q_st q))) (q_br q) = DecOk h b2 nb ->
             1 <= nb
             /\ 0 <= c_val h
             /\ (c_op h <> 0 -> Z.land (c_op h) 32 = 0 ->
                 Z.land (c_op h) 64 = 0 ->
                 3 <= c_val h
                 /\ c_val h + Z.shiftl 1 (Z.land (c_op h) 15) - 1 <= 258))
         (Htbl : forall c q,
             ReachSt q -> CostAux (q_st q) ->
             (h_mode (s_hdr (q_st q)) = M_TABLE ->
                CostStep q (inf_TABLE c q))
             /\ (h_mode (s_hdr (q_st q)) = M_LENLENS ->
                CostStep q (inf_LENLENS c q))
             /\ (h_mode (s_hdr (q_st q)) = M_CODELENS ->
                CostStep q (inf_CODELENS c q)))
         (Hret : forall c q0 q1 rr,
             ReachSt q0 -> inf_step c q0 = InfRet q1 rr -> rr <> Z_OK)
         (Hreenter : forall c q0 q1,
             ReachSt q0 -> inf_step c q0 = InfLeave q1 ->
             (forall j, 0 <= n_wfresh c j < 256) ->
             EntryOk (q_st (fst (inf_leave c q1)))
                     (q_z (fst (inf_leave c q1))))
         (Hshape : forall c q0 q1,
             ReachSt q0 -> inf_step c q0 = InfLeave q1 ->
             0 <= br_have (q_br (fst (inf_leave c q1)))
             /\ (n_flush c = Z_NO_FLUSH -> snd (inf_leave c q1) = Z_OK ->
                 br_have (q_br (fst (inf_leave c q1))) = 0
                 \/ o_left (q_ob (fst (inf_leave c q1))) = 0)),
    ZRepro_Decode_auto.
Proof.
  intros Hdyn Hsel Htbl Hret Hreenter Hshape.
  exact (decode_auto_face Hdyn Hreenter Hshape Hret
           (call_cost Hdyn Hsel Htbl Hret)).
Qed.
