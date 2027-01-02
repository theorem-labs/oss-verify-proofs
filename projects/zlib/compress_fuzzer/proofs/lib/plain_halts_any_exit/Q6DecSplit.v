(** * Q6DecSplit — dec-stream suffix locality (split / consumer form).

    MAIN RESULT: [dec_stream_split] — if the declarative decoder over
    [b1 ++ b2] succeeds leaving a remainder at least as long as [b2],
    then the decoder over [b1] alone succeeds with the same output.

    RESTRICTION (byte-aligned suffix): the lemma carries the extra
    premise [exists k, length b2 = 8 * k].  It is needed ONLY for the
    stored-block (BTYPE=00) path: [align_byte] drops
    [length bits mod 8] bits, and over [b1 ++ b2] that count agrees
    with the [b1]-only count exactly when [length b2] is a multiple
    of 8.  The intended consumers (gzip/zlib face assemblies) feed
    [b2 = bytes_bits trailer], whose length is [8 * length trailer],
    so they supply the premise trivially.  Without the premise the
    statement is NOT expected to hold in general (the alignment point
    inside a stored block shifts with [length b2 mod 8]).

    Everything below [dec_stream_split] is a per-primitive split lemma
    of the same shape:
      [P (b1 ++ b2) = Some (v, R) -> length b2 <= length R ->
       exists r1, R = r1 ++ b2 /\ P b1 = Some (v, r1)]. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Bits Huff DeflateSpec.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_Q6DecSplit () := KReplay.lz_vm "##NUI47Corelib4Init9Datatypes4list00!sF=bool!sF>3na!se55Logic2eq!s_>6option!tI?prod00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel;DeflateSpecEdecode_dynamic_tablesC!ub<appK!uFC1K!uFA1!vJ3Peano2le00!tG<6length!v$r4Bits9read_bitsK!xQ@2!sEA!uL-7Numbers7BinNums1Z00K!y6;1!xL~?!uQ$cl_!v\%!xF33Nat3addC56Stdlib6ZArith6BinInt1Z6to_nat!w<sHuff?valid!tg'_b!u|~<!u|$!uy9!zZ-andb!sD,5Lists7ListDef6firstn!sE;5skipn!|#D2!#3'9x!#3E93and!yP4!#4G21C!sa77f_equal!sc=list01C5!zs+!zk&6PosDef3Pos!xm&!sjB2!tO86eq_ind!sB88!sB%_r!{a~!{a%!yu'le!t9~B!|t2!t<~!{4+bit!t6$8!t6b:Q6DecSplit?!t#,splitC4!~t&9micromega;ZifyClasses;rew_iff_rev!#3G;2le!#3c<of_na!t5C5mkrel!sk34Znat5Nat2Z6inj_le!smB7!t|&!so>9is_nonnegK!#7p>1I!t85:ZM!tC,!s~$!wR$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@2!sD@!vN7!sD,!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#BH<uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!#?[-!zJ38positive!we8!tA13Op203!srG!t?H!#Ch=!vf$1!wM<8B!us&C!zZ@CZ!sT$Checker_sound!sXA=!sX0C!z2<4find!#65nE!#8L2!#6;$!t0nB!#:i/!t,$!#D|9x!w`4!#?/,1!#?/A!#@+85False!#@/94True!#FZ9!sB%!#@+89!s{$_ind".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** List helpers *)

Lemma skipn_app_le : forall (A : Type) (n : nat) (l1 l2 : list A),
  (n <= length l1)%nat -> skipn n (l1 ++ l2) = skipn n l1 ++ l2.
Proof.
  intros A n l1 l2 Hn. rewrite skipn_app.
  replace (n - length l1)%nat with 0%nat by lia. reflexivity.
Qed.

Lemma firstn_app_le : forall (A : Type) (n : nat) (l1 l2 : list A),
  (n <= length l1)%nat -> firstn n (l1 ++ l2) = firstn n l1.
Proof.
  intros A n l1 l2 Hn. rewrite firstn_app.
  replace (n - length l1)%nat with 0%nat by lia.
  cbn [firstn]. apply app_nil_r.
Qed.

(** ** Leaf splits *)

Lemma read_bits_split : forall n b1 b2 v R,
  read_bits n (b1 ++ b2) = Some (v, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ read_bits n b1 = Some (v, r1).
Proof.
  intros n b1 b2 v R H HR.
  pose proof (read_bits_length _ _ _ _ H) as HL.
  rewrite length_app in HL.
  destruct (read_bits n b1) as [[v' r']|] eqn:E1.
  - pose proof (read_bits_app _ _ _ _ b2 E1) as H2.
    rewrite H in H2. inversion H2; subst. exists r'. split; reflexivity.
  - apply read_bits_none_iff in E1. lia.
Qed.

Lemma read_bytes_split : forall n b1 b2 bs R,
  read_bytes n (b1 ++ b2) = Some (bs, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ read_bytes n b1 = Some (bs, r1).
Proof.
  induction n as [|n IH]; intros b1 b2 bs R H HR; cbn [read_bytes] in H |- *.
  - inversion H; subst. exists b1. split; reflexivity.
  - destruct (read_bits 8%nat (b1 ++ b2)) as [[b r]|] eqn:E1; [|discriminate].
    destruct (read_bytes n r) as [[bs' r']|] eqn:E2; [|discriminate].
    inversion H; subst.
    pose proof (read_bytes_le _ _ _ _ E2) as Hle.
    destruct (read_bits_split _ _ _ _ _ E1 ltac:(lia)) as [q1 [-> Eb1]].
    destruct (IH _ _ _ _ E2 HR) as [q2 [-> Eb2]].
    exists q2. split; [reflexivity|].
    rewrite Eb1. lazy beta iota. rewrite Eb2. reflexivity.
Qed.

Lemma hdecode_split : forall (A : Type) (table : list (list bool * A)) b1 b2 a R,
  hdecode table (b1 ++ b2) = Some (a, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ hdecode table b1 = Some (a, r1).
Proof.
  intros A table; induction table as [|[cw a0] rest IH]; intros b1 b2 a R H HR.
  - discriminate.
  - cbn [hdecode] in H |- *.
    destruct (is_prefix cw (b1 ++ b2)) eqn:Hp.
    + inversion H; subst.
      pose proof (is_prefix_length _ _ Hp) as Hlen.
      rewrite length_app in Hlen.
      rewrite length_skipn, length_app in HR.
      assert (Hcw1 : (length cw <= length b1)%nat) by lia.
      assert (Hp1 : is_prefix cw b1 = true).
      { apply is_prefix_of_firstn.
        rewrite <- (firstn_app_le _ (length cw) b1 b2) by lia.
        apply is_prefix_firstn. exact Hp. }
      rewrite Hp1.
      exists (skipn (length cw) b1). split.
      * apply skipn_app_le. exact Hcw1.
      * reflexivity.
    + assert (Hp1 : is_prefix cw b1 = false).
      { destruct (is_prefix cw b1) eqn:Hb; [|reflexivity].
        exfalso. apply is_prefix_true_iff in Hb as [x ->].
        rewrite <- app_assoc, is_prefix_app in Hp. discriminate. }
      rewrite Hp1.
      destruct (IH _ _ _ _ H HR) as [q [Hq Eq]].
      exists q. split; [exact Hq|exact Eq].
Qed.

Lemma read_extra_split : forall bt et idx b1 b2 n R,
  read_extra bt et idx (b1 ++ b2) = Some (n, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ read_extra bt et idx b1 = Some (n, r1).
Proof.
  intros bt et idx b1 b2 n R H HR. unfold read_extra in H |- *.
  destruct (nth_error bt idx) as [b|]; [|discriminate].
  destruct (nth_error et idx) as [e|]; [|discriminate].
  destruct (read_bits e (b1 ++ b2)) as [[v r]|] eqn:E; [|discriminate].
  inversion H; subst.
  destruct (read_bits_split _ _ _ _ _ E HR) as [q [-> Eq]].
  exists q. split; [reflexivity|].
  rewrite Eq. reflexivity.
Qed.

(** ** One lit/len symbol *)

Lemma decode_lit_len_split : forall ll dl b1 b2 s R,
  decode_lit_len ll dl (b1 ++ b2) = Some (s, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ decode_lit_len ll dl b1 = Some (s, r1).
Proof.
  intros ll dl b1 b2 s R H HR. unfold decode_lit_len in H |- *.
  destruct (hdecode (code_table ll 15%nat) (b1 ++ b2)) as [[sym r1]|] eqn:E1;
    [|discriminate].
  destruct (Nat.ltb sym 256) eqn:Elt.
  { inversion H; subst.
    destruct (hdecode_split _ _ _ _ _ _ E1 HR) as [q [-> Eq]].
    exists q. split; [reflexivity|].
    rewrite Eq. lazy beta iota. rewrite Elt. reflexivity. }
  destruct (Nat.eqb sym 256) eqn:Eeq.
  { inversion H; subst.
    destruct (hdecode_split _ _ _ _ _ _ E1 HR) as [q [-> Eq]].
    exists q. split; [reflexivity|].
    rewrite Eq. lazy beta iota. rewrite Elt, Eeq. reflexivity. }
  destruct (read_extra length_base length_extra (sym - 257)%nat r1)
    as [[len r2]|] eqn:E2; [|discriminate].
  destruct (hdecode (code_table dl 15%nat) r2) as [[ds r3]|] eqn:E3;
    [|discriminate].
  destruct (read_extra dist_base dist_extra ds r3) as [[d r4]|] eqn:E4;
    [|discriminate].
  inversion H; subst.
  pose proof (read_extra_le _ _ _ _ _ _ E4) as L4.
  pose proof (hdecode_code_table_shorter _ _ _ _ _ E3) as L3.
  pose proof (read_extra_le _ _ _ _ _ _ E2) as L2.
  destruct (hdecode_split _ _ _ _ _ _ E1 ltac:(lia)) as [q1 [-> Eq1]].
  destruct (read_extra_split _ _ _ _ _ _ _ E2 ltac:(lia)) as [q2 [-> Eq2]].
  destruct (hdecode_split _ _ _ _ _ _ E3 ltac:(lia)) as [q3 [-> Eq3]].
  destruct (read_extra_split _ _ _ _ _ _ _ E4 HR) as [q4 [-> Eq4]].
  exists q4. split; [reflexivity|].
  rewrite Eq1. lazy beta iota. rewrite Elt, Eeq, Eq2. lazy beta iota.
  rewrite Eq3. lazy beta iota. rewrite Eq4. reflexivity.
Qed.

(** ** Stored blocks (the byte-aligned-suffix restriction lives here) *)

Lemma align_byte_app8 : forall b1 b2,
  (exists k, length b2 = (8 * k)%nat) ->
  align_byte (b1 ++ b2) = align_byte b1 ++ b2.
Proof.
  intros b1 b2 [k Hk]. unfold align_byte.
  rewrite length_app, Hk.
  assert (Hm : ((length b1 + 8 * k) mod 8 = length b1 mod 8)%nat).
  { rewrite Nat.mul_comm. apply Nat.Div0.mod_add. }
  rewrite Hm. apply skipn_app_le.
  apply Nat.Div0.mod_le.
Qed.

Lemma decode_stored_split : forall b1 b2 payload R,
  (exists k, length b2 = (8 * k)%nat) ->
  decode_stored (b1 ++ b2) = Some (payload, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ decode_stored b1 = Some (payload, r1).
Proof.
  intros b1 b2 payload R Hk H HR. unfold decode_stored in H |- *.
  rewrite (align_byte_app8 b1 b2 Hk) in H.
  destruct (read_bits 16%nat (align_byte b1 ++ b2)) as [[len r1]|] eqn:E1;
    [|discriminate].
  destruct (read_bits 16%nat r1) as [[nlen r2]|] eqn:E2; [|discriminate].
  destruct (Z.eqb (Z.lxor len nlen) 65535) eqn:Ex; [|discriminate].
  pose proof (read_bytes_le _ _ _ _ H) as L3.
  pose proof (read_bits_le _ _ _ _ E2) as L2.
  destruct (read_bits_split _ _ _ _ _ E1 ltac:(lia)) as [q1 [-> Eq1]].
  destruct (read_bits_split _ _ _ _ _ E2 ltac:(lia)) as [q2 [-> Eq2]].
  destruct (read_bytes_split _ _ _ _ _ H HR) as [q3 [-> Eq3]].
  exists q3. split; [reflexivity|].
  rewrite Eq1. lazy beta iota. rewrite Eq2. lazy beta iota.
  rewrite Ex. lazy beta iota. rewrite Eq3. reflexivity.
Qed.

(** ** Dynamic-table primitives *)

Lemma read_3bit_vals_split : forall n b1 b2 vs R,
  read_3bit_vals n (b1 ++ b2) = Some (vs, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ read_3bit_vals n b1 = Some (vs, r1).
Proof.
  induction n as [|n IH]; intros b1 b2 vs R H HR; cbn [read_3bit_vals] in H |- *.
  - inversion H; subst. exists b1. split; reflexivity.
  - destruct (read_bits 3%nat (b1 ++ b2)) as [[v r]|] eqn:E1; [|discriminate].
    destruct (read_3bit_vals n r) as [[vs' r']|] eqn:E2; [|discriminate].
    inversion H; subst.
    pose proof (read_3bit_vals_le _ _ _ _ E2) as Hle.
    destruct (read_bits_split _ _ _ _ _ E1 ltac:(lia)) as [q1 [-> Eq1]].
    destruct (IH _ _ _ _ E2 HR) as [q2 [-> Eq2]].
    exists q2. split; [reflexivity|].
    rewrite Eq1. lazy beta iota. rewrite Eq2. reflexivity.
Qed.

Lemma read_cl_lengths_split : forall n b1 b2 cl R,
  read_cl_lengths n (b1 ++ b2) = Some (cl, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ read_cl_lengths n b1 = Some (cl, r1).
Proof.
  intros n b1 b2 cl R H HR. unfold read_cl_lengths in H |- *.
  destruct (read_3bit_vals n (b1 ++ b2)) as [[vals r]|] eqn:E; [|discriminate].
  inversion H; subst.
  destruct (read_3bit_vals_split _ _ _ _ _ E HR) as [q [-> Eq]].
  exists q. split; [reflexivity|].
  rewrite Eq. reflexivity.
Qed.

Lemma rl_run_split : forall sym acc b1 b2 rep k R,
  rl_run sym acc (b1 ++ b2) = Some (rep, k, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ rl_run sym acc b1 = Some (rep, k, r1).
Proof.
  intros sym acc b1 b2 rep k R H HR. unfold rl_run in H |- *.
  destruct (Nat.eqb sym 16).
  { destruct (last_len acc) as [prev|]; [|discriminate].
    destruct (read_bits 2%nat (b1 ++ b2)) as [[e r]|] eqn:E; [|discriminate].
    inversion H; subst.
    destruct (read_bits_split _ _ _ _ _ E HR) as [q [-> Eq]].
    exists q. split; [reflexivity|]. rewrite Eq. reflexivity. }
  destruct (Nat.eqb sym 17).
  { destruct (read_bits 3%nat (b1 ++ b2)) as [[e r]|] eqn:E; [|discriminate].
    inversion H; subst.
    destruct (read_bits_split _ _ _ _ _ E HR) as [q [-> Eq]].
    exists q. split; [reflexivity|]. rewrite Eq. reflexivity. }
  destruct (Nat.eqb sym 18).
  { destruct (read_bits 7%nat (b1 ++ b2)) as [[e r]|] eqn:E; [|discriminate].
    inversion H; subst.
    destruct (read_bits_split _ _ _ _ _ E HR) as [q [-> Eq]].
    exists q. split; [reflexivity|]. rewrite Eq. reflexivity. }
  discriminate.
Qed.

Lemma read_lengths_fuel_split : forall f cl need acc b1 b2 ls R,
  read_lengths_fuel f cl need acc (b1 ++ b2) = Some (ls, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ read_lengths_fuel f cl need acc b1 = Some (ls, r1).
Proof.
  induction f as [|f IH]; intros cl need acc b1 b2 ls R H HR.
  - destruct need as [|n]; [|discriminate].
    cbn [read_lengths_fuel] in H |- *. inversion H; subst.
    exists b1. split; reflexivity.
  - destruct need as [|n].
    { cbn [read_lengths_fuel] in H |- *. inversion H; subst.
      exists b1. split; reflexivity. }
    cbn [read_lengths_fuel] in H |- *.
    destruct (hdecode (code_table cl 7%nat) (b1 ++ b2)) as [[sym r1]|] eqn:E1;
      [|discriminate].
    destruct (Nat.leb sym 15) eqn:Es.
    + pose proof (read_lengths_fuel_le _ _ _ _ _ _ _ H) as L.
      destruct (hdecode_split _ _ _ _ _ _ E1 ltac:(lia)) as [q1 [-> Eq1]].
      destruct (IH _ _ _ _ _ _ _ H HR) as [q2 [Hq2 Eq2]].
      exists q2. split; [exact Hq2|].
      rewrite Eq1. lazy beta iota. rewrite Es. lazy beta iota. exact Eq2.
    + destruct (rl_run sym acc r1) as [[[rep k] r2]|] eqn:E2; [|discriminate].
      destruct (Nat.ltb (S n) k) eqn:Ek; [discriminate|].
      pose proof (read_lengths_fuel_le _ _ _ _ _ _ _ H) as L.
      pose proof (rl_run_le _ _ _ _ _ _ E2) as L2.
      destruct (hdecode_split _ _ _ _ _ _ E1 ltac:(lia)) as [q1 [-> Eq1]].
      destruct (rl_run_split _ _ _ _ _ _ _ E2 ltac:(lia)) as [q2 [-> Er2]].
      destruct (IH _ _ _ _ _ _ _ H HR) as [q3 [Hq3 Eq3]].
      exists q3. split; [exact Hq3|].
      rewrite Eq1. lazy beta iota. rewrite Es. lazy beta iota.
      rewrite Er2. lazy beta iota. rewrite Ek. lazy beta iota. exact Eq3.
Qed.

Lemma read_lengths_split : forall cl need b1 b2 ls R,
  read_lengths cl need (b1 ++ b2) = Some (ls, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ read_lengths cl need b1 = Some (ls, r1).
Proof.
  intros cl need b1 b2 ls R H HR. unfold read_lengths in H |- *.
  exact (read_lengths_fuel_split _ _ _ _ _ _ _ _ H HR).
Qed.

Lemma decode_dynamic_tables_split : forall b1 b2 lit dst R,
  decode_dynamic_tables (b1 ++ b2) = Some (lit, dst, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ decode_dynamic_tables b1 = Some (lit, dst, r1).
Proof.
  ltac2:(KReplay.run1z (kr_t_Q6DecSplit ()) [] "#+1Np%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11O1Q10Q!s-&g0010S12!s;&2!sC,g001OS13g001iS14g002KS15Q15!sQ02O1O2S16!s^'O2S17O1S18g002kS19g004\S1:Q11f4f3O3!t'$59S1;Q17g005[S1<Q!si,Q1<!t13f2f1O4f0O4O2O3g006;S1=g006US1>!t$$O2Q!s0%1O2O2g0075S1?g008SS1@Q!s%-g0092S1AO1O1S1BO1S1CO1S1DO1S1EQ!tx%6f5O3O2Q14Q15g009QS1F!u[/GO1S1Hg009oS1IQ1Hf0O2S1JQ13Q1HQ1?Q!sr+7f6O3O2f0O3!sv$G!sJ69f8!sJ,3Q18!sP'8f1!w:$!tK+Q18f0!sD+!sk%f0O2!sLDD!tp%K!sO;5!xr3O2S1LQ!x8$:IS1Mg00<4S1Ng00<KS1Of!se$D!u+$2S1P!si6!t+&1!sl%<kS1Qf1!wP'E!wH%RO2S1S!tQ$!t<&>OS1Tf1Q1N!s%$Of:O1Q!x31!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%+RO1!s$1S1U!s93!s$~!s$~!s$~!s$~!s$~!s$0S1VO2!#5M%7!#5M%A!#72$W!#8n&!#6eA@7S1XQ1Qg00@US1YQ1!sw'=O1Q1VO2S1Zf1O3S1[Q1UO2!sR%A4S1\!sR$!sC&]!sC$O2Q1;Q17Q!#=;BQ1[Q1]!#==&g00ARS1^Q!#>M$_n010!s#$20100i201pi212lsi222r5n2001120000121!s%$2Q1_i231xn10112300021!sJ%Q!sv542cli252r4!sq34125Q1_!sl5i265hcleni272r3!s^36127!s^:85hdisti292r2!s^38129!s^8S1`i2:4hliti2;2r1!s`3:12;S1a!sc8!wKJf8f7O4f6O4O2S1bO3g00B4S1c!sZ,!#Cg'BNS1dQ13!s9'f8!#?s%0f;O3!#?o3!#?Q%<O2S1eQ!tub:f9O4S1f!#CZ&O2pB012;O2S1gi2<1HpB112<i2=2E1!s2$=f1!tW$!#@L0!#B$3;f:!#C@$;Q1G!#@$$h!uB,!#A121Q1`!wM7!u>9ff8!t}%Q!vo5Q!vj1:!vj+=!vj=>O2!vgc<f;!#G@+!vd,!v\%!vV&0!vPA>!tq$!vP&!t2$!sT+f1!t%%S1i!u:;1O2S1j!#ET@!#EJ;L!sE$!#DhAQ!#DL,Q!#DG0;O!#5#$Q!#5sHQ1XQ1QQ!#5i->!sh&S1k!#5L$l!#5i&Q!#5d%!s>&m!#5dRlQ1m!wa'!#4_3!#5F9!#5AE!#55K!#4~K!#4oK!zRK=f<O4f;!|9'!y=$!vX$HQ!#M70f!#M,;f5!#L{W!z#|@!z#dC!z#+n!yg%o!z#3!s>&p!z#SoQ1p!z#~!z#~!z#cBfAO4f@!#4P$q!#7=FB!#7='E!#7=<F!#7=dDfCO4S1r!#:~6s!#:y&>2E!#7O$>!#:yAf7O2Q!#:eA!{j~!{j&AO!{jcD!sh&S1t!{R%u!{j3!s>&v!{jSuQ1v!{j~!{j~!{j$!u\7rfB!#?SJD!{<+G!{<=H!{<eFfE!#?SA>!#?S;f:O2S1wQ!#?0:D!#?0$x!z|{B!z|+!s5$8O!#Mr,!{5ZE!sy&S1y!zu%z!{53!s>&{!{5SzQ1{!{5~!{5m!yPKGfFO4fE!#>Q,D!#>Q7D!#>Q;D!#>QS!yHcG!yH1=!yHfJ!yH+|!y0%}!yH3!s>&~!yHS}Q1~!yH~!yH~!yH:LfKO4fJO4O2S20!#5\FL!#5\'O!#5\<P!#5\dNfMO4S21!#=r52!#5b%i2?2E3!s2$?!#=r@D!#=rI!{3cHO!{30>O!{3eK!sy&S23!zs$24!{32!s>'5!{3R24Q25!{3~!{3Z!u3621fL!#=;JN!z]+Q!z]=R!z]ePfO!#=;A?!#=;:Df:O2S26!#=;2!yf%M!xf&!t;$DO2f1O2!zN\I!zN1?!zNfL!zN+7!z6%8!zN3!s>&9!zNS8Q29!zN~!zND!xiKQfPO4fO!zP'!ww'3!ww'!uj$4Q1LO1S2:Q1IQ2:f0O2S2;Q13Q2:!sZ,4!sZ'!#<~-L!sL36!sL'!#=24L!#=2+!y6WN!y61D!y6fQ!y6+<!xv%=!y63!s>&>!y6S=Q2>!y6~!y6lVfUO4fT!#<B$?!#4cFV!#4c'Y!#4c<Z!#4cdXfWO4S2@!#<B6A!#<B&@2E4!s2$@f1!yK$!xo6!z^18O!z^&7!x<&L!{U%B!#<]/!y[51!z^DOO!z^0EO!z^eR!sy&S2C!zF%D!z^3!s>&E!z^SDQ2E!z^~!z^1!#;m6@fV!#;mJX!z0+[!z0=\!z0eZfY!#;mA@f0!yvC;!yv':!yv'!t93!#jc-2F!uF,!xr%Qf2Q1R!#7<&!y|&2!y|,P!y|1F!y|21!y|VS!y|+G!yd%H!y|3!s>&I!y|SHQ2I!y|v!x?K[fZO4fY!y~'Qf3!vy&1Q1I!yh$O2S2!#P{$1Q1Qf4!sF$!}a%1!s=,6!s=-!wr,!#HU/Tf7!wj,U!wj1K!wj26O3S2K!wmTX!wm+L!wU%M!wm3!s>&N!wmSMQ2N!wm~!wmC`f_O4f^!{w%O!~pG`!~p+c!~p=d!~pebfa!~p7S2P!#9w&A3Ev7!s3$Af!yH-5!yH$S2Qg00BiS2R!#A?3Q1Tf6!yI,T!yI1J!yI25!~5VW!yF+S!y-%T!yF3!s>&U!yFSTQ2U!yFg!wKI_f^O4f]!y5%VO3Q2KQ2:Q!#Ew+Tf8!vg,V!vg1L!vg27O3!#F:4Tf:Q1NQ2L!s[&N!s[29!s['!#FIQ!wY4\!wY+W!wA%X!wY3!s>&Y!wYSXQ2Y!wY~!wY2dfcO4fb!wY%Z!}hGd!}h+g!}h=h!}heffeO4S2[!}k7\!}k'B2E5!s2$B!#DdBTf<!yq,Z!yq1P!y<2;O3Q!#DuL!y24]!y2+]!xr%^!y23!s>&_!y2S^Q2_!y2R!#C86[fd!#C8Jf!x\+i!x\=j!x\ehfg!#C8AB!#C8<Tf?!~T$]!wG&S!x>2>O3Q!#B~4!w~4^!w~+`f2O3S2a!w~3!s>&b!w~SaQ2bO4f1!w~8!vAKifhO4fg!x$'!u54_!u5+cf!wq$!u21!s;,O2Q11Q!#Ad+!sp4`!sp+df4!sp5!s;,!#B@3!sq4b!sq+e!#Ad$f!st3!s>&g!sw0!#Bz0!w+I!tE/c!tE+hf7O3!t:'!s3$!$;I'2i!wR\nfmO4fl!sm%j!|WGn!|W+q!|W=r!|WepfoO4S2k!#656l!#65&C3Evv!s3$Cf!x&=a!vc+m!#@E$!x#1!s;,O2S2nQ!#AQ-!{~JfQ2gO4f5!{~%!uWImflO4fk!wA%o!tA+2i!s/%!yF:2kfn!sY%p!wtGp!wt+s!wt=t!wterfqO4S2q!#5P7000f0!uU,!y~%!v~O!x;/d!x;+rf8!{x,!s3$O4f7!wIOofnO4fm!vn%sO3g00CIS2t!ti$!s]'!vM%7!vq+0Q15!s~0!s>'f0i2D1l!#:]/!s%%Df9i2E1o!v~%E!v~$0!sI$i2F1e!vI$F!v'We!v'+uf9!v',!s3$O4!$CO$Q2pf0O6!y+/8fnO3Q!u^,2!u^32!u^:!s>,!tc3!sC&1f0!uv3D12D!v27!u<$!se1!~$$Di2G1n!s1$GS2v!sM02!t7/!s2%!s8,g00CfS2w!s5%5f2!#SS$xi2H1a!wA%D0002002012H12Dn0112G!s:%1012G!wP$D!s+$Gi2I5skipnp?1!u-$I!t<$2Q12i2J1m!tp$J!tv%!s@+Q12!ti%@f3f0f1O2O1!t430!t-$J!t4'K3add!t2'KS2yQ1FQ12fgQ1Ag00DFS2zf0O1Q1Ai2L1z!su$L0003!su&!s'$!xu$f;O2!yz41!yu]f!yu+{f:!yu,!s3$S2|O4f9!|}OqfpO4S2}foO4O2f1!zS,2O1Q2|fp!zT|1!zTL!z0=Q!yq&!s8%!s>5g00DjS2~!xr$Q2xO3!z3WM6first!z4+MQ!y$+hQ1AQ!x{+!xv?<!xvqg!xv'30f;O3S31!xy&!s6%O4f:!xv<2!xd$O2f2!x]131fr!#8V%!t@6h!t@&f<O3fsO3!#96%!sP6i!sP'=O3ftO3g00EJS32!sS8j!u?+3f>O!sw-!s1-\!sU,k!t&'?O3fuO3S34!#6E-?!s:%5!#<uDw!#<u'z!#<u<{!#<ud3fx!#KD9000!s+'!#6{$!uh3!v0%ft!w2$34Q!v`/!v1-l!v1'@!v]51O1f@fvO3S36!v2Ex!v2+{!v2=|!v2d!xn0o!u4&S37fCO3S38f2!vO?!vI$35f0Q36g00EfS39!xC/!tD'!ubCy!ub+|!ub=}!ubqp!ub+:fDO3S3;!xX'!s6$O4S3<!up7!uj%!|N9n!sz+=fBO3S3>!sM,!#CWN38!tZ'!wN&?O4S3@!$D;$S3A!{VK0fyO4fxO!#U[Iz!wM+}!wM=~!wMqq!vQ+BfE!#<2'!s3%O4S3C!#V':i2N3lit!s;$N!v}R>!t5'!wm$O4fA!#=>MQ3>fxO4fw!vu&!xz-3?!sS,!t_<3<fC!t=P;f0O4fy!x4K{!x4+~!x4<p+01@!x7qr!x7+DfF!x7,!s3$O4S3E!x7=O3ds!x7%O!t|&!{I:3@!{3+!#3o,y!tq,!#[n&SQ1NQ3B!#=6-!#[n,RO3!t,$!#x77!tv+!x1?E!#[&&!sC9{!wrK}!wr'p+01A!wu@B!wuqt!wu+FfH!wu,!s3$!#`0B!s:$2!w4,R!w4$:!#G<-!w4-Q!w4?D!{>,!w4=Cfz!#5O$GQ3GO3g00FDfT!tC$D!#AG-!tC-SfFf{!#Gi$=!%23%{O2S3H!s3&SO!%2@$Go!sg&_O!#~D%^fUfTfSO5!s`,TO!%2w&^O2S3I!s`$I]S3JQ1Dfif`f_f^!sW/_!sW+iO2O2Q3JQ1Eftfkfjfi!sO/j!sO+tO2S3K!t$$KES3L!xd&Dp+01Cfvfuftg00LaS3M!se+!sB$O2S3N!sk&uO2S3O!sk$MLS3Pg00MhS3QQ3NO1S3RQ3QQ3OO1S3S!sK$NHS3T!y&$FQ1=!sD$Pg00NmS3UQ3NQ3RQ1IQ1FQ3RO2S3VQ3OQ3S!s:'SO2S3WO<g00OOS3X!uM,kO2S3YQ3OO2Q3P!s~$YO1S3Z!s[&[Q!tE4Q3UQ3YQ3Z!t+'ZO2!t=&3WO<f0O4Q3[Q!t4/bO2S3\!s3&lO2S3]!t>,\O1S3^!s1$]O1S3_O2S3`!tF:\Q3^!tF'^O2Q3]Q3_!s7'_O2O<f2O4Q3`!tN0YO2S3a!s3&cO2S3b!tN,aO1S3c!s1$bO1S3dO2S3e!tN:aQ3c!t='cO2Q3bQ3d!s7'd!tN$4O4Q3e!tN&!x_+ZO2S3f!tD&!xM%fO1S3gO2S3h!t<:!xF$3VQ3fQ3g!t4'g!t4$6O4Q3h!u\/p+01GO2S3i!s6,DO2S3j!ub,iO1S3k!s1$jO1S3!wR$m!tL:iQ3k!tC'kO2Q3jQ3l!s7'lO2O<!#5D$4Q3mg00P6S3n!ud&fO2S3oO1!zd%P[S3p!t#$oO1S3qO2Q!sP'p+01IO2S3r!sS$Q!sN&rO1!sK%3I!s>0I!s>'!t5%}O2S3s!sH0sO1S3t!sc&K!sA0K!sc0p+01JO2S3u!sK0uO1S3vO!v+%!s%12~g00Q9S3wg00QeS3xg00RQS3yQ1Fg00S:S3z!sR$EO2Q!s<$Q!s7&D!s73C!s73B!s73!#5y&!s6'AO2O3O3S3{O3S3|O3S3}O3g00ScS3~O2Q2wQ3wO1!#L<$3wO1g00TOS40Q1FQ!s+$g00TmS41Q1Ff4O2S42f2Q!s5%6O2O4f1!sN%!s:&5O2S43f3g00UKS44Q1FO1O4O4g00UiS45!s7$g00VGS46g00VkS47!s;'WVS48g00X5S49Q49g00XUS4:g00Y5S4;Q!sQ&Q48Q!sG$Q!sB%YS4<!tz%ZDS4=!s1&gS4>O2S4?g00[LS4@Q!sA'\3S4Ag00\XS4BQ4>O1O1O2S4C!tv$]=S4DO7S4EQ1^Q49O1Q46!tI7Q!t`9Q!t[$Q4CQ!tA'Q4BQ4A!t7-FO4Q!t2%G!t2aF!t2-A!t21H!t2+I!t2aH!u>1>!t,%J!t,&!t&aJ!u61!t&&K!t&4!sk@?!sk$!s['S4LO8!s$'g00]]!sb,:O2S4Mg00^?f0f2!$9,$Q2RO2Q13Q11g00_1f0f2O2Q2RO3dg00_]!|p$pf1O3O4S4Ni2P4__ffpB212Pi2Q8__varmap!s8$Qi2R5__wit!s5$Ri2S4__x!#\p$Si2T4__x!#BX$Ti2U4__x3!s4$Ui2V4__x4!s4$Vi2W4__x5!s4$Wi2X4__x6!s4$XQ!#3p43Pf0f5O2Q3Pf6!}>%OQ!s%+3Pf5f6!#X[2!s+612S!s+$T!s+$U!s+$V!s+$W!s+$Xf0Q3Q!#5e+LO2O1Q3d!s;+fm!s8%!s5'wO2S4PO1S4Q!s_0B!sM0p+01OO2S4RO1S4Sf7f8f9f:f;O;i2Y7__arith!vo$Yi2Z5cstr4!s5$Zi2[!s5$3!s5$[i2\!s5$2!s5$\i2]!s5$1!s5$]i2^!s5$0!s5$^i2_4cstr!s4$_i2`3HR!sA%`i2a2L!s2%a!s+5O4O7!#IwDv!#Iw-D!#Iw'H!#In+E!#K,%!%0d2w!#Hr4!#_OM!t$%!t=6F!t=:x!t=3!t;Dp+01C!t>/F!#LN?G!#LNpy!#LN&4TfM!#LN'!s3%!#LN6!#p>%!vQ5y!u9/G!vQ7H!vQ:z!t4%S4UO3O2!#Yb9!vE$H!s}7I!s}:{!#Q2$!#PmE!u$$!u5/J!wH@K!wHq}!wH+V!#Oj$!wH%!s3$!wH;!v>,|!u-&3!u-,!#UI+!sB&4!u+%3S4W!s@,!%:92p+01Mp+01LO!%:?9p+01!$Vs%S4X!wO,j!wE8vfu!wE'!#J#&v!#O+'2O2S4Y!#8z%!x:-P!tH=C!%>NKp+01N!x=/QO3S4Z!x@>R!x@pp+01!${5'4[fX!xC,!s3$!#gP<i2b2L!#VA$b!s+$>!s+$=!#3P&!wz7L!xK&!{l:~Q4W!#V8,!%?t05!x^@fuft!x1,3O!x&%!sa&6!yF$O3!$5U$!x41O!x4=B!$&8$O3Q3LQ1Ef8!sV$fxfwf2Q!#Ta$4RQ4P!#MK$4SQ4QO2!#M884RQ4!#Sj&4SO2S4\Q4PQ4Q!s:'QO2S4]O<!#Ne%4P!u70!tH%O3O2S4^!t=&QQ3QQ4^O1S4_O2S4!#Rf9!t4%4]Q4^Q4!#R^&4!#R^$1O4Q4!#R^0nO2S4!#R^&xO2S4!#R^+4aO1S4c!s1$bO1S4dO2S4!#R^94aQ4!#R^&4cO2Q4bQ4!#R^&4!#R^$>O4Q4e!tN0eO2S4f!s3&oO2S4g!tN,fO1S4h!s1$gO1S4iO2S4j!tN:fQ4h!t='hO2Q4gQ4i!s7'i!tN$@O4Q4j!w9'RQ3o!x9+3qO2S4k!x<?4\Q3oQ3q!#RF&q!sz$BO4Q4k!#St2!xa$l!s6,PO2S4m!uP,lO1S4n!s1$mO1S4!up$p!tL:lQ4n!u?'nO2Q4mQ4o!s7'o!#St&NO4Q4p!#R`+rO2S4q!#Qx-4qO1S4r!#RH1UO2S4!#S0/4s!#Rm/!zR&?p+01V!zR%t!sU0t!#SD3@O2S4uO1S4v!sN-!s7$wO2S4xQ3nQ3]!sl,_!sg2VO2S4y!t40y!t4$1!#T#2Q3wQ3xQ3}Q!#RI8Q!#RD,!#Qt%!u9$zf2Q43!#R8-2f5Q!#R%,Q!#Q|%!#L`;!#PFD!#O\D!#Nrg!#M^4!#M1'Q4MQ4N!#L1$!#K}$!#Kt$!#Kl$!#Kd$!#K\$!#KT$!#KL$!w+33Pf0f4!#K;$5!#Uv${Q!s%%3Pf4f5!#K8?!#K2=!#K+1XO2O1Q4i!s;+fy!#J]$l!sM0[O2O1!#JZ&O9!#JM$!#JD$!#J;$!#J2$!#J%$!#Ix$!#Ip$!#Ii$!#Ic`x!#=S-P!#Cz2f9!#:M9y!#I`VyQ!#>X'HQ1wQ!#E[$!#I1MO!t{/R!#Dg?S!#?MsF!#?M'|fY!#?M+!s3$!#I4O{!u</S!w9/e!w28|!#D6&}!#I&5|!#I&-T!x-4=!x-:}!#I#OS!u$/V!w>@W!w>t!%9R'4~f]!w>,!s3$!#I&D~!#I&-V!#I&=WO3S5!wy-!#CG3A!~1%!#I#=B!#wM/HQ1x!wB8x!#}='1=Q4bQ!#Hk$!#?$&3O2S51!#:I/D!#3+$!#D-3fE!tZ=F!$=>$!xOJ[!xO/^O3S52!xR>_!xRt!$yY'53fe!xR+!s3%!$54?12bi2c2L!%:2$c!s+$?!#IE&0129!x76@!x]&!v[=AQ50!#I?3D!#I?-!xv<fwfv!xL-!#G-06p+01Y!x7'=!sB07p+01Z!s}%!s=-C!s=+!xj2D!u5=E!#N}'3LQ1Df9p+01\f{fzf3Q!#wR1\O2S54!z:&zO2S55!#C]'54O1S56!s1$5O1S57!#J>:54Q56!#CI%56O2S58Q55Q57!s:'7O2S59!#J>'55!u[0!to%O!{a$:!tM%57!tE$:O1S5;O2S5<!tH:!t4$59Q5:Q5;!t=';!#uv'5<!#FJ-!t>&:p+01]!t>%!s@1F!s@->!v#,=O1S5?!s1$>O1S5@O2S5A!t`:=Q5?!tW'?O2Q5>Q5@!s7'@!th,A!#I0&q!wE&|O2S5B!#I:%r!t<$BO1S5CO2S5D!#Gt9qQ4r!#Gc&rO2Q5BQ5C!t<'C!t<$MO4Q5D!wA'!x['sO2S5E!w4&!xS%EO1S5FO2S5G!xV?58Q5EQ5F!t4'F!t4$OO4Q5G!#JX2`O2S5H!s6,]O2S5I!vx,HO1S5J!s1$IO1S5KO2S5L!tL:HQ5J!tC'JO2Q5IQ5K!s7'K!#JX&[O4Q5LQ4vQ!#Hg$!xN/?p+01b!xN%M!#H^-5M!#JC6Lp+01c!sU%N!sU0N!sU'4b!s>+4d!#Im1eO2S5O!s^0OO1S5P!sN2cO2S5Q!sN0Q!#J=3!#J:+|!#J:G!#Iq$f2Q4!#uG/zf4!#J5~!#J57!#rkE!#Ik;!#IiR!vR03Pf0f3!#I`$4!#<I$RQ5RQ3Pf3f4!#I]9!#IW7f0Q5PQ5CQ!$#;$!x%+h!#I3+O7!#I1~!#I14!#Dv/]!#D%,26Q!#DZ$!#HiL|Q5!#;41f;!#Di;!#k<V\!t{/_!#Dq?`!#?Es!%2z'5Sff!#?E+!s3$!#I1O~!u</`!#H<1Df=O2Q4!#>Y%!uw3@!sa&!s3$a!sa4>!#?t=!#HzO`!tq/c!w/@d!w/t!%'t'5Tfj!w/,!s3$!#HzCp+01!%o-&3!u4,!#H}8dO3S5U!s@,!#C,3Bp+01e!#Cl>!$AL/!%;D,p!#OS&!%Or'!$>$:{!$=[$!#Cr$3H!#I@'!#I61!w3$h!#CJ3DfF!tk=I!#I6Oh!xc/kO3S5V!xf>l!xft!$wf'5W!$[%$!xf%!s3$!#I6Aci2d2L!%F~$d!s+$@!#I<&0127!xH6A!xn&!v[=DQ5U!xI<E!xI&!st&5!y>1!xV8z!$CX+!#F:36p+01fO!#IJ<gO!#IJ2D!s=+!x~2!#O6=H!#IJ&g00`<!uD,I!zg'9p+01if~f}!#I[4iO2S5XQ3s!#BV+XO1S5YQ!$8O$!#BK7XQ5Y!#B:&YO2S5ZQ3sQ3t!#gV&tO2O!#H'6!tW%!#Aj$[!#H'4!s@&\!tY,[O1S5]!s1$\O1S5^O2S5_!td:[Q5]!td']O2Q5\Q5!$@v&5^!#m,'5_!th6Gp+01j!tN%`!s@0S!s@-a!th,`O1S5b!s1$aO1S5cO2S5d!th:`Q5b!tW'bO2Q5aQ5!#mX&5c!th$?O4Q5d!#Im&u!tQ0;p!}q%O2S5e!#Iz%w!tI$eO1S5fO2S5g!#Iz9uQ4w!#Iz&wO2Q5eQ5f!tI'f!$BJ'5g!#Iz&X!y2,AO2S5h!#I}%Y!t?$hO1S5!yJ$j!y2?5ZQ5hQ5!#nS&5!#nS$\O4Q5j!#I}2mO2S5k!s6,jO2S5l!w0,kO1S5m!s1$lO1S5nO2S5o!tL:kQ5m!tC'mO2Q5lQ5!#mh&5n!#I}&hO4Q5o!#IH2>p+01n!w,%p!#H@/p!$B$'j!s>,l!#J24Mp+020!sh%!#nN/5q!#Ja6Zp+021!sU%!$CA/5r!#m~222O2S5!#nz/5sO1S5t!sN20O2S5!$Bl/5u!#JN0!#JK+{!#JKQz!#JK$!#J@&!#J>e!$>mE!#It9!#IrLQ!#Ii02!#Ii$3!s/'2f3!#Ic3!#I]1f0Q5tQ3vQ!#IT,25!#IT&O5!#IR~!#IR4!#E?/j!#CL&!#:h1JO!%TTEp!$+x,5vO!#J4N!sa$Q!#?1&!tK2K!tK';!tKBA!#JNWi!uw/l!#FE?m!#@]s!%8S'5wfs!#@]+!s3$!#JNNp!#FP,!u?$m!x8:M!vk'=!vkB!$ga,!t95!$:8&1!#5:&!t97N!t9'>!t9BD!#K=Om!u]-20!wv?21!wvt!%2?'5xfw!wv,!s3$!#K=G!#gA&3!u4,!#K=721O3S5!$es3M!#i@1!#E4+B!#7}$3!w2BH!#KQ2Tp+01I!s}$!t$'!$}$&!s8,]O!%^u5!#FB;!uQ%!#FE'!#5:'1O2!#L#>25!#F#+!ub2V!ya'F!uUBL!#L;N25!ya/8O3O3S5z!yd<9!ydt!${6&S5{p+01@!yg,!s6'!#LAAdi2e2L!%N[$e!s+$B!#LG&0125!vh6Q!yL1A!#>r'!vu@GQ5y!yM6H!yM0f!yM4\!yM1!tB&5!zh'!yZ>yp+01o!#Ly,!#FA06p+023O!#Ly;24O!#Ly6!s=%!yx8U!yx'E!v%BK!#M5,a^!z2$!u|0j!u|4`!u|1f9p+026f}!u:$!~g%1O8!zoH4!zo/7!#6v-!wV$M!tX0k!tX4a!tX2:!wI?~!z85!tr:!|B%!tT+!tQ$5{!tE,bO!%UP4!#>_-!uqH6!uq/9!#8E?:!}_tm!vi&S5|p!$sr$!}_'!s6'!#=CQ27!uE/:!x84P!x80n!x84d!vq2=!x8>p!#~o-O!#=d428!#=d,2;!tZ4Q!tZ0o!tZ4eO!%U_4!#?@@!#>,M2:!vG/=!xf@>!xfs21!xf+}p!$UJ$!xf'!s6'!#>3F!u:+3!u:,!#>38>O3S5~!s@,!wL-U!wL/23!tg'60!wO,iO!#6m6Bp+02?!#6m?p+01G!#>W-18!vOZ4!tf+!#?T$!vO+!s6+!%Z@&S62Q6!#>`2A!#>`AB!#7f0!v7$Y!v707!tO+3!}u2!z`-FO3S64!#85A9!tt%5!zfFf!#4K/E!zc@F!zct9!ui+!$N=&!w:'!$NM'!#?+@ei2f2HR!s2$f!s+$!%$9%i2g1!#Ra$g!w90T!w902O!~p3h!zG8A!{H&!zGBFQ5~!zH]60!{3$!uz,!s6'O4!#?e-?O3!xM%7Q67!zC2@O2!#?S4@!#?S=A!#?S8A!zk6X!vX06!vX4l!zh2E!vKBJ!#?t,c=!zdA!tj&:p+02DO3!zq/D!zq@E!zqt8!zq+8p!$Vk$!wu'!s6'O4S69!zt3f9g00cW!uJ59p+02CO3S6:Q6:!uA>DO2S6;!uDi63p!$_$%6<!u5'!s9,=!%Q7&S6>O3Q1I!sw+6:O2Q39Q1H!t>$!#kI427!%c{$!sH$!u?0f0!u1P69!%Lj$S6?O!$oj$E!tG@1mf`!tG=!&le~!&le:!|V%!yC'@!&d#[!xj%!sn'Af1O3S6B!%eC1!s>'C!%n8Q6BQ6C!#6b&Q!&?d~!&?d9!sO3!&lne!yHKcfS!yHS!y%f!&y&'6D!s;,4O!#6:0!y=Q6@!xk%E!y'3!s>&F!y'SEQ6F!y'~!y'm!xZ22:!#9h?YfF!uH$2:!x_-L!x_,!x@Z!'#-&S6G!s;,1!x@aD!x$%!&<M2!s>'!&<MR6HQ6I!x@~!x@D!}K31Q2R!un$!wN%!|q4Tp+01ZQ1NQ68!#?I+n!vs2G!vsQ!&@&$6J!vs3!s>&K!vsSJQ6K!vsPS6L!vvI!vM$i2h1b!vR$h!{C&65!zz8!s|;!w:H6?!tL9!tG&1IQ18Q6>O2!vj&6<!v]+6=!%x+&6Mp+01E!%bh%!&%x&6MQ6>!t+6>O3eQ64!%pL'!uC,Q64!#;eV:!}8+N!x9%O!xQ3!s>&P!xQSOQ6P!|FeS6Q!ul&1Qp!#O^$RO2S6Rp+01S!vT3RQ6Q!vT;!#a--cO!#a-%SO2S6Sf=!vm6S!#5/U6!#52,0O!#4u^!sm+!'D&'6T!wO%U!wg3!s>&V!wgSUQ6V!#5/~!#5/D!w^%?Q1Df`O2S6WfJ!wO0G!wO$W!#?9t6T!w#,3!wni!'3p&S6X!wV%Y!wn3!s>&Z!wnSYQ6Z!#?9~!#?9m!x?+EflO2S6[fW!x?6[!#Jt~!#Jt76X!#Jb_!'8R'6\!x2%]!xJ3!s>&^!xJS]Q6^!#Jb~!#Jb~!#Jb:!#:B$;fdO6O4O4i2i3Eq!%Ag$i!s+$!&,4$f!s+$<!s+$Bp+02;f0f;fop+029f:O:i2j2H!%oX$jf1f0O2n201!u]$1012!uf&!sF%i2k2!t2&k!sR7!tr%pB212Fi2l3Eq!%CV$l!s+$d!te-!%_P$@p+01F!t_$cfaf:O:!tV20!tV;m2!t%&m!tVEn3Eq!#>l$n!s+$c!t\-!#ws$?p!$&s$f;fwfS!tVOo2!t%&o!sR7!tV1p3Eq!#Yc$p!s+$b!t\-!$Ff$>p!$1]$f:ftfEf9!tVMq2!t%&q!tVEr3Eq!%H`$r!tV-!$jH$=f}f0f|frf8O9!tKKs2!sv&s!tKC!s+$b!s+$c!s+$d!s+$!y&%!zc&fCf3fBf0O8!s<%fyf4f0O7!s4+5f;O7fAf0O6i2t2H!%G2$ti2u2H!wS%ufvf0O6!s>$ui2v2H!v;%vfu!s>+vi2w2H!u-%wf0O!%GK$!s08!u~&!s6$012jn2012!&&A$01010!#5%$3!#57$2sO!#iKEo!#aX&fr!#aU;fsO!#aRP2}!#hY<012EQ2j!&/W$IQ18Q2sO2!uX&j!wF-C!tZ$1Q2ng00d2S6_!tm,_Q2o!%rv%!s4$!u%&7p-0f0g00dRS6`g00d!&:O0!yC,FS6ag00eKS6bQ!vq$6Q!sX$egS6cQ2lf0O2!ta5n0112h0102010!%QZ%!sL$C!s+$h!yU/!s+$!uu%1!zM-12!zM+D!&0C&0!&/w$!#gi%f9Q1NQ2S!#:/$fMO!#@?08O3Q1^!&yT$6d!v2/!#9|HfcfbO4fa!wg%!vb,6aQ6bQ2Z!v&&Q6cQ2\!u}8B!vs'1!xu'!v%/B!s+$E!sV-A!x8'QQ!x32V!tO6O!tO/P!tO8A!wN<A!wN4!$/L%!s+$4!wNO!&n;&5O!#J[%4O2Q!w7XUfTO4!#_%$!uf6?!uf/A!uf8@!w7@@!w74!$WS%!s+$6!uj9L!uj4!$UM'4O2!yw$GO1S6e!ufVKfJO4fI!uf:0!uf/2!uf8?!uf@?!uf4!$|K%!s+$8!ufRE!xF%!u^WAf@O4f?!u^91q!u^-1s!u^8>!u^@>!u^4!%ID%!s+$:!u^S!#87%8f7O3!uh[7f6!&P3&!uh6b!uh/g!uh8=!uh83!sP&=!uh%!#:TD!#u-'f6!#:T-9!'qB$!uBI5f4!#{y6!#F+4g!s+$O!s+$Ni2x2b!sS%xi2y2b!#<y$yo").
Qed.

(** ** Symbol sequences *)

Lemma decode_symbols_fuel_split : forall f ll dl b1 b2 syms R,
  decode_symbols_fuel f ll dl (b1 ++ b2) = Some (syms, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ decode_symbols_fuel f ll dl b1 = Some (syms, r1).
Proof.
  induction f as [|f IH]; intros ll dl b1 b2 syms R H HR; [discriminate|].
  cbn [decode_symbols_fuel] in H |- *.
  destruct (decode_lit_len ll dl (b1 ++ b2)) as [[s r]|] eqn:E1; [|discriminate].
  destruct (lz_is_end s) eqn:Ee.
  - inversion H; subst.
    destruct (decode_lit_len_split _ _ _ _ _ _ E1 HR) as [q [-> Eq]].
    exists q. split; [reflexivity|].
    rewrite Eq. lazy beta iota. rewrite Ee. reflexivity.
  - destruct (decode_symbols_fuel f ll dl r) as [[syms' r']|] eqn:E2;
      [|discriminate].
    inversion H; subst.
    pose proof (decode_symbols_fuel_shorter _ _ _ _ _ _ E2) as L2.
    destruct (decode_lit_len_split _ _ _ _ _ _ E1 ltac:(lia)) as [q1 [-> Eq1]].
    destruct (IH _ _ _ _ _ _ E2 HR) as [q2 [-> Eq2]].
    exists q2. split; [reflexivity|].
    rewrite Eq1. lazy beta iota. rewrite Ee. lazy beta iota.
    rewrite Eq2. reflexivity.
Qed.

Lemma decode_symbols_split : forall ll dl b1 b2 syms R,
  decode_symbols ll dl (b1 ++ b2) = Some (syms, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ decode_symbols ll dl b1 = Some (syms, r1).
Proof.
  intros ll dl b1 b2 syms R H HR. unfold decode_symbols in H |- *.
  destruct (decode_symbols_fuel_split _ _ _ _ _ _ _ H HR) as [q [Hq Eq]].
  exists q. split; [exact Hq|].
  rewrite <- Eq. apply decode_symbols_fuel_indep;
    [lia | rewrite length_app; lia].
Qed.

(** ** One block *)

Lemma dec_blk_split : forall b1 b2 acc fin out R,
  (exists k, length b2 = (8 * k)%nat) ->
  dec_blk (b1 ++ b2) acc = Some (fin, out, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ dec_blk b1 acc = Some (fin, out, r1).
Proof.
  intros b1 b2 acc fin out R Hk H HR. unfold dec_blk in H |- *.
  destruct (read_bits 1%nat (b1 ++ b2)) as [[bfinal r1]|] eqn:E1;
    [|discriminate].
  destruct (read_bits 2%nat r1) as [[btype r2]|] eqn:E2; [|discriminate].
  destruct (Z.eqb btype 0) eqn:Et0.
  { destruct (decode_stored r2) as [[payload r3]|] eqn:E3; [|discriminate].
    inversion H; subst.
    pose proof (decode_stored_le _ _ _ E3) as L3.
    pose proof (read_bits_le _ _ _ _ E2) as L2.
    destruct (read_bits_split _ _ _ _ _ E1 ltac:(lia)) as [q1 [-> Eq1]].
    destruct (read_bits_split _ _ _ _ _ E2 ltac:(lia)) as [q2 [-> Eq2]].
    destruct (decode_stored_split _ _ _ _ Hk E3 HR) as [q3 [-> Eq3]].
    exists q3. split; [reflexivity|].
    rewrite Eq1. lazy beta iota zeta. rewrite Eq2. lazy beta iota zeta.
    rewrite Et0. lazy beta iota. rewrite Eq3. reflexivity. }
  destruct (Z.eqb btype 1) eqn:Et1.
  { destruct (decode_symbols fixed_lit_lengths fixed_dist_lengths r2)
      as [[syms r3]|] eqn:E3; [|discriminate].
    destruct (resolve_lz syms acc) as [o|] eqn:Er; [|discriminate].
    inversion H; subst.
    pose proof (decode_symbols_shorter _ _ _ _ _ E3) as L3.
    pose proof (read_bits_le _ _ _ _ E2) as L2.
    destruct (read_bits_split _ _ _ _ _ E1 ltac:(lia)) as [q1 [-> Eq1]].
    destruct (read_bits_split _ _ _ _ _ E2 ltac:(lia)) as [q2 [-> Eq2]].
    destruct (decode_symbols_split _ _ _ _ _ _ E3 HR) as [q3 [-> Eq3]].
    exists q3. split; [reflexivity|].
    rewrite Eq1. lazy beta iota zeta. rewrite Eq2. lazy beta iota zeta.
    rewrite Et0, Et1. lazy beta iota. rewrite Eq3. lazy beta iota.
    rewrite Er. reflexivity. }
  destruct (Z.eqb btype 2) eqn:Et2.
  { destruct (decode_dynamic_tables r2) as [[[lit dst] r3]|] eqn:E3;
      [|discriminate].
    destruct (decode_symbols lit dst r3) as [[syms r4]|] eqn:E4;
      [|discriminate].
    destruct (resolve_lz syms acc) as [o|] eqn:Er; [|discriminate].
    inversion H; subst.
    pose proof (decode_symbols_shorter _ _ _ _ _ E4) as L4.
    pose proof (decode_dynamic_tables_le _ _ _ _ E3) as L3.
    pose proof (read_bits_le _ _ _ _ E2) as L2.
    destruct (read_bits_split _ _ _ _ _ E1 ltac:(lia)) as [q1 [-> Eq1]].
    destruct (read_bits_split _ _ _ _ _ E2 ltac:(lia)) as [q2 [-> Eq2]].
    destruct (decode_dynamic_tables_split _ _ _ _ _ E3 ltac:(lia))
      as [q3 [-> Eq3]].
    destruct (decode_symbols_split _ _ _ _ _ _ E4 HR) as [q4 [-> Eq4]].
    exists q4. split; [reflexivity|].
    rewrite Eq1. lazy beta iota zeta. rewrite Eq2. lazy beta iota zeta.
    rewrite Et0, Et1, Et2. lazy beta iota. rewrite Eq3. lazy beta iota.
    rewrite Eq4. lazy beta iota. rewrite Er. reflexivity. }
  discriminate.
Qed.

(** ** The stream loop *)

Lemma dec_stream_fuel_le : forall f bits acc out rem,
  dec_stream_fuel f bits acc = Some (out, rem) ->
  (length rem <= length bits)%nat.
Proof.
  induction f as [|f IH]; intros bits acc out rem H; [discriminate|].
  cbn [dec_stream_fuel] in H.
  destruct (dec_blk bits acc) as [[[fin acc'] r]|] eqn:E; [|discriminate].
  pose proof (dec_blk_shorter _ _ _ _ _ E) as Hs.
  destruct fin.
  - inversion H; subst. lia.
  - apply IH in H. lia.
Qed.

Lemma dec_stream_fuel_split : forall f b1 b2 acc out R,
  (exists k, length b2 = (8 * k)%nat) ->
  dec_stream_fuel f (b1 ++ b2) acc = Some (out, R) ->
  (length b2 <= length R)%nat ->
  exists r1, R = r1 ++ b2 /\ dec_stream_fuel f b1 acc = Some (out, r1).
Proof.
  induction f as [|f IH]; intros b1 b2 acc out R Hk H HR; [discriminate|].
  cbn [dec_stream_fuel] in H |- *.
  destruct (dec_blk (b1 ++ b2) acc) as [[[fin acc'] r]|] eqn:E; [|discriminate].
  destruct fin.
  - inversion H; subst.
    destruct (dec_blk_split _ _ _ _ _ _ Hk E HR) as [q [Hq Eq]].
    exists q. split; [exact Hq|]. rewrite Eq. reflexivity.
  - pose proof (dec_stream_fuel_le _ _ _ _ _ H) as L.
    destruct (dec_blk_split _ _ _ _ _ _ Hk E ltac:(lia)) as [q [-> Eq]].
    destruct (IH _ _ _ _ _ Hk H HR) as [q2 [Hq2 Eq2]].
    exists q2. split; [exact Hq2|].
    rewrite Eq. lazy beta iota. exact Eq2.
Qed.

(** ** THE RESULT (consumer form; byte-aligned suffix)

    The extra premise [exists k, length b2 = 8 * k] is the documented
    restriction: it is what makes [align_byte] agree between the
    [b1 ++ b2] run and the [b1]-only run inside stored blocks.  The
    consumers instantiate [b2 := bytes_bits trailer] and discharge it
    with [bytes_bits_length]. *)

Lemma dec_stream_split : forall b1 b2 out rem,
  dec_stream_from (b1 ++ b2) [] = Some (out, rem) ->
  (length b2 <= length rem)%nat ->
  (exists k, length b2 = (8 * k)%nat) ->
  dec_stream b1 = Some out.
Proof.
  intros b1 b2 out rem H HR Hk.
  unfold dec_stream_from in H.
  destruct (dec_stream_fuel_split _ _ _ _ _ _ Hk H HR) as [q [Hq Eq]].
  assert (Hind : dec_stream_fuel (S (length b1)) b1 []
                 = dec_stream_fuel (S (length (b1 ++ b2))) b1 []).
  { apply dec_stream_fuel_indep; [lia | rewrite length_app; lia]. }
  unfold dec_stream, dec_stream_rem, dec_stream_from.
  rewrite Hind, Eq. reflexivity.
Qed.

(** The remainder-returning strengthening, for consumers that also need
    the leftover stream: same premises, full conclusion. *)
Lemma dec_stream_rem_split : forall b1 b2 out rem,
  dec_stream_from (b1 ++ b2) [] = Some (out, rem) ->
  (length b2 <= length rem)%nat ->
  (exists k, length b2 = (8 * k)%nat) ->
  exists r1, rem = r1 ++ b2 /\ dec_stream_rem b1 = Some (out, r1).
Proof.
  intros b1 b2 out rem H HR Hk.
  unfold dec_stream_from in H.
  destruct (dec_stream_fuel_split _ _ _ _ _ _ Hk H HR) as [q [Hq Eq]].
  exists q. split; [exact Hq|].
  unfold dec_stream_rem, dec_stream_from.
  rewrite <- Eq. apply dec_stream_fuel_indep; [lia | rewrite length_app; lia].
Qed.

Print Assumptions dec_stream_split.
Print Assumptions dec_stream_rem_split.

(** ** Why the restriction is NOT removable: a countermodel

    The UNRESTRICTED statement — [dec_stream_split] without the
    [exists k, length b2 = 8 * k] premise — is FALSE.  Witness: a
    single stored block.

      cm_total (48 bits)
        = BFINAL=1, BTYPE=00            (3 bits: [1;0;0])
        ++ [0;0;0;0;1]                  (5 pre-alignment bits)
        ++ LEN  = 0   (16 zero bits)
        ++ NLEN = 65535 (16 one bits)
        ++ 8 zero bits                  (the remainder)

    Over cm_b1 ++ cm_b2 (cm_b2 = [false], ONE bit — not a byte
    multiple): after the 3 header bits, 45 bits remain, so [align_byte]
    drops 45 mod 8 = 5 bits — exactly the [0;0;0;0;1] block.  LEN=0,
    NLEN=65535, complement checks, empty payload:
    result Some ([], 8 zero bits), and length cm_b2 = 1 <= 8.

    Over cm_b1 alone (47 bits): after the header, 44 bits remain, so
    [align_byte] drops only 4 bits, leaving the [1] of the junk block
    in front.  Read LSB-first, LEN' = 1 and NLEN' = 65534 — and
    1 lxor 65534 = 65535, so the complement check PASSES at the
    shifted position, and one payload byte [1] is read:
    result Some [1] <> Some [].  *)

Definition cm_total : list bool :=
  [true; false; false] ++ [false; false; false; false; true]
  ++ repeat false 16 ++ repeat true 16 ++ repeat false 8.
Definition cm_b1 : list bool := firstn 47 cm_total.
Definition cm_b2 : list bool := [false].

Example cm_full :
  dec_stream_from (cm_b1 ++ cm_b2) [] = Some ([], repeat false 8).
Proof. vm_compute. reflexivity. Qed.

Example cm_b1_differs : dec_stream cm_b1 = Some [1].
Proof. vm_compute. reflexivity. Qed.

Lemma dec_stream_split_unrestricted_false :
  ~ (forall b1 b2 out rem,
       dec_stream_from (b1 ++ b2) [] = Some (out, rem) ->
       (length b2 <= length rem)%nat ->
       dec_stream b1 = Some out).
Proof.
  intro Hgen.
  assert (Hlen : (length cm_b2 <= length (repeat false 8))%nat)
    by (vm_compute; lia).
  specialize (Hgen cm_b1 cm_b2 [] (repeat false 8) cm_full Hlen).
  rewrite cm_b1_differs in Hgen. discriminate.
Qed.

Print Assumptions dec_stream_split_unrestricted_false.
