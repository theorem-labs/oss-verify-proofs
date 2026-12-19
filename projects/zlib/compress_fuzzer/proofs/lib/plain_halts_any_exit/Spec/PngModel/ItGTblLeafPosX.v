(** * OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel.ItGTblLeafPosX — leaf value positivity for EVERY table type

    the LENS and CODES analogues of
    [ItGTblLeafPos.it_model_leafpos] (which is DISTS-only), obtained by
    generalising the loop lemmas over ANY context whose [it_here] entries are
    leaf-positive, plus the write-back lemma [leafpos_codes_wb] and the fixed
    tables.  Theory-only header: this leaf is meant to be Required by the
    ReachCore home (StepReach) for the row [rc_leafpos : LeafPosT (t_codes ...)]
    (MEASURE-dcside.md ; q7's rm_off1 supplier of record). *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Base Inftrees Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import ItGTblRev ItGTblGeom ItGTblSortWin ItGTblCover ItGTblRepl ItGTblLeafPos.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ItGTblLeafPosX () := KReplay.lz_vm "##WzI47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel4Base4zarr!t#ytblI!t#q8Inftrees5ItCtx00!t-{4ItSt00!wU,4Init5Logic2eq!tG}5ItPre!xYt!t-+6it_preK!u5~re04C56Stdlib6ZArith6BinInt1Z3eqb!uR{:it_findmaxK!x#19Datatypes3nat02!sEA1!to{7MAXBITS!t-{8it_count!wE<6to_natK!#3m>1!~lw5zzeroI!w>;4bool00!zU~Pre02!#5>wtset!t#w7mkCodeT!ws@2!sD=8positive!sKI3!wc<6option!#4C|8it_kraft!t/{=it_incomplet!#5S~Pre!#3E|9it_enough!~>=shiftl!#6}<lt!#6}~!#6}$in!w$~Pre03!t-~Ctx01!v^=subC!#93;snd!#91{it_sort!t-~_offs!#D8x!#5xt!u/,CT_LEN!#<B{5lbase!#5P{CT_DIS!#>Q|5d!u5~s4lex!xH|4dext!#:XF1!~m{!#I|$1!#I|8or!#J>93and!#;r|7x_match!t-{6x_!yH~s7x_extraC!vX8not!s?86eq_ind!w585False!wR:4True00K!sB=1!t?89!s{$_ind!sE87f_equa!#<V=geb!sC=add!t`82eq01!#Kb;!#GJ$1K!zL;!#:T<6eqb_eqK!zl<!tCC2!tC<2!tC<7eqb_neq".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Open Scope Z_scope.

(** ** 1. Any context whose [it_here] is leaf-positive at every state *)
Definition HereLP (c : ItCtx) : Prop := forall st, LeafPosE (it_here c st).

Lemma leafpos_step_cont_g : forall c cnt0 st st',
  CovCtxOk c cnt0 -> CovInv c cnt0 st -> CovInv c cnt0 st' -> HereLP c ->
  LeafPosT (s_tbl st) -> it_step c st = ItCont st' -> LeafPosT (s_tbl st').
Proof.
  intros c cnt0 st st' Hctx Hinv Hinv' Hhere Ht Hstep.
  destruct Hctx as (Hroot & _ & Hmx & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  destruct Hinv as (Hlen & _ & _ & _ & _ & _ & _ & Hphase).
  assert (Hdrop : 0 <= s_drop st <= x_root c)
    by (destruct Hphase as [(Hd & _) | (Hd & _)]; lia).
  assert (Hfill : LeafPosT (it_fill
      (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
      (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
      (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st)))
    by (apply leafpos_fill; [exact Ht | exact (Hhere st)]).
  pose proof (ptr_shape c st Hdrop) as Hsh. rewrite Hstep in Hsh.
  cbn [PtrShape] in Hsh.
  destruct Hsh as [Htbl | (cv & nx & Htbl & Hcv)].
  - rewrite Htbl. exact Hfill.
  - rewrite Htbl. apply leafpos_tset; [exact Hfill|].
    apply leafpos_ptr.
    destruct Hinv' as (Hlen' & _ & _ & _ & _ & _ & _ & Hphase').
    destruct Hphase' as [(Hd' & _) | (Hd' & Hrl' & _)]; lia.
Qed.

Lemma leafpos_step_break_g : forall c cnt0 st st1,
  CovInv c cnt0 st -> CovCtxOk c cnt0 -> HereLP c ->
  LeafPosT (s_tbl st) -> it_step c st = ItBreak st1 -> LeafPosT (s_tbl st1).
Proof.
  intros c cnt0 st st1 Hinv Hctx Hhere Ht Hstep.
  destruct Hctx as (Hroot & _).
  destruct Hinv as (Hlen & _ & _ & _ & _ & _ & _ & Hphase).
  assert (Hdrop : 0 <= s_drop st <= x_root c)
    by (destruct Hphase as [(Hd & _) | (Hd & _)]; lia).
  pose proof (ptr_shape c st Hdrop) as Hsh. rewrite Hstep in Hsh.
  cbn [PtrShape] in Hsh. rewrite Hsh.
  apply leafpos_fill; [exact Ht | exact (Hhere st)].
Qed.

Lemma leafpos_step_over_g : forall c cnt0 st t,
  CovInv c cnt0 st -> CovCtxOk c cnt0 -> HereLP c ->
  LeafPosT (s_tbl st) -> it_step c st = ItOverflow t -> LeafPosT t.
Proof.
  intros c cnt0 st t Hinv Hctx Hhere Ht Hstep.
  destruct Hctx as (Hroot & _).
  destruct Hinv as (Hlen & _ & _ & _ & _ & _ & _ & Hphase).
  assert (Hdrop : 0 <= s_drop st <= x_root c)
    by (destruct Hphase as [(Hd & _) | (Hd & _)]; lia).
  pose proof (ptr_shape c st Hdrop) as Hsh. rewrite Hstep in Hsh.
  cbn [PtrShape] in Hsh. rewrite Hsh.
  apply leafpos_fill; [exact Ht | exact (Hhere st)].
Qed.

Lemma leafpos_loop_g : forall n c cnt0 st r,
  CovCtxOk c cnt0 -> CovInv c cnt0 st -> HereLP c ->
  LeafPosT (s_tbl st) -> it_loop n c st = Some r -> LeafPosT (step_tbl r).
Proof.
  induction n as [|k IH]; intros c cnt0 st r Hctx Hinv Hhere Ht Hloop;
    cbn [it_loop] in Hloop; [discriminate Hloop|].
  destruct (it_step c st) as [st'|st1|t] eqn:Hs.
  - apply (IH c cnt0 st' r Hctx (cov_step_cont c cnt0 st st' Hctx Hinv Hs) Hhere
            (leafpos_step_cont_g c cnt0 st st' Hctx Hinv
               (cov_step_cont c cnt0 st st' Hctx Hinv Hs) Hhere Ht Hs)
            Hloop).
  - injection Hloop as <-. cbn [step_tbl].
    exact (leafpos_step_break_g c cnt0 st st1 Hinv Hctx Hhere Ht Hs).
  - injection Hloop as <-. cbn [step_tbl].
    exact (leafpos_step_over_g c cnt0 st t Hinv Hctx Hhere Ht Hs).
Qed.

(** ** 2. The three [it_here] shapes *)

(** LENS: the base arm reads [lbase]/[lext]; rows 0..28 are leaves with
    [lbase >= 3], rows 29/30 carry bit 64 ([lext] 203/77), above 30 the
    [zlist] default 0 is excluded, and a negative index aliases row 0. *)
Definition len_leaf_b (k : Z) : bool :=
  Z.eqb (Z.land (u8 (lext k)) 240) 0
  || negb (Z.eqb (Z.land (u8 (lext k)) 64) 0)
  || Z.leb 1 (u16 (lbase k)).

Lemma len_leaf_b_all : forallb len_leaf_b (map Z.of_nat (seq 0 31)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma len_leaf_in_range : forall k, 0 <= k < 31 -> len_leaf_b k = true.
Proof.
  intros k Hk.
  exact (forallb_range len_leaf_b 31%nat len_leaf_b_all k ltac:(cbn; lia)).
Qed.

Lemma lext_above : forall k, 31 <= k -> lext k = 0.
Proof.
  intros k Hk. unfold lext, zlist. apply nth_overflow.
  change (length lext_l) with 31%nat. lia.
Qed.

Lemma lext_below : forall k, k <= 0 -> lext k = lext 0.
Proof.
  intros k Hk. unfold lext, zlist.
  assert (H : Z.to_nat k = Z.to_nat 0) by lia. rewrite H. reflexivity.
Qed.

Lemma lbase_below : forall k, k <= 0 -> lbase k = lbase 0.
Proof.
  intros k Hk. unfold lbase, zlist.
  assert (H : Z.to_nat k = Z.to_nat 0) by lia. rewrite H. reflexivity.
Qed.

Theorem leafpos_len_entry : forall k b, LeafPosE (mkCodeT (lext k) b (lbase k)).
Proof.
  intros k b.
  destruct (Z_lt_le_dec k 0) as [Hneg | Hnn].
  - rewrite (lext_below k ltac:(lia)), (lbase_below k ltac:(lia)).
    intros _ _.
    assert (Hv : c_val (mkCodeT (lext 0) b (lbase 0)) = 3)
      by (vm_compute; reflexivity).
    rewrite Hv. lia.
  - destruct (Z_lt_le_dec k 31) as [Hlt | Hge].
    + pose proof (len_leaf_in_range k ltac:(lia)) as Hb.
      unfold len_leaf_b in Hb.
      intros H240 H64. unfold mkCodeT in *. cbn [c_op c_val] in *.
      apply orb_true_iff in Hb. destruct Hb as [Hb | Hv].
      * apply orb_true_iff in Hb. destruct Hb as [H0 | Hm].
        -- exfalso. apply H240. apply Z.eqb_eq. exact H0.
        -- exfalso. apply negb_true_iff, Z.eqb_neq in Hm. exact (Hm H64).
      * apply Z.leb_le. exact Hv.
    + rewrite (lext_above k Hge). apply leafpos_op_zero.
Qed.

Theorem leafpos_here_lens : forall c,
  x_match c = 257 -> x_base c = lbase -> x_extra c = lext -> HereLP c.
Proof.
  intros c Hm Hb He st. unfold it_here. cbv zeta.
  destruct (Z.ltb (x_work c (s_sym st) + 1) (x_match c)).
  - apply leafpos_op_zero.
  - destruct (Z.leb (x_match c) (x_work c (s_sym st))).
    + rewrite He, Hb. apply leafpos_len_entry.
    + apply leafpos_marker. vm_compute. discriminate.
Qed.

(** CODES (and any other [ty]): [it_pre] points base and extra at the SAME
    array ([wk]), so the base arm's entry has [op = val] up to the [u8]/[u16]
    casts, and a nonzero low byte in [0xF0] forces the value to be at least 16. *)
Theorem leafpos_same_entry : forall v b, LeafPosE (mkCodeT v b v).
Proof.
  intros v b H240 _. unfold mkCodeT in *. cbn [c_op c_val] in *.
  pose proof (Z.mod_pos_bound v 65536 ltac:(lia)) as Hr. unfold u16.
  destruct (Z.eq_dec (v mod 65536) 0) as [Hz|Hnz]; [|lia].
  exfalso. apply H240. unfold u8.
  assert (Hd : (65536 | v)) by (apply Z.mod_divide; [lia|exact Hz]).
  assert (Hd2 : (256 | v)) by (eapply Z.divide_trans; [exists 256; reflexivity|exact Hd]).
  rewrite (proj2 (Z.mod_divide v 256 ltac:(lia)) Hd2). reflexivity.
Qed.

Theorem leafpos_here_same : forall c,
  x_base c = x_extra c -> HereLP c.
Proof.
  intros c Hbe st. unfold it_here. cbv zeta.
  destruct (Z.ltb (x_work c (s_sym st) + 1) (x_match c)).
  - apply leafpos_op_zero.
  - destruct (Z.leb (x_match c) (x_work c (s_sym st))).
    + rewrite Hbe. apply leafpos_same_entry.
    + apply leafpos_marker. vm_compute. discriminate.
Qed.

(** ** 3. [it_pre]'s context fields, for every type *)
Lemma it_pre_go_ctx : forall ty lens codes root0 t0 c st,
  it_pre ty lens codes root0 t0 = PreGo c st ->
  (ty = CT_LENS /\ x_match c = 257 /\ x_base c = lbase /\ x_extra c = lext)
  \/ (ty = CT_DISTS /\ x_match c = 0 /\ x_base c = dbase /\ x_extra c = dext)
  \/ (ty <> CT_LENS /\ ty <> CT_DISTS /\ x_base c = x_extra c).
Proof.
  ltac2:(KReplay.run1z (kr_t_ItGTblLeafPosX ()) [] "#'hyp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000S10g000NS11Q10Q!s4$1gg003@S12g004`S13g006?S14g006YS15g0089f6f5f4f3f2O5g009XS16f1f0O2O3g00;8S17g00;US18g00=8S19Q!s%Lg00=WO1!s$=S1:O1S1;g00>6S1<g00?VS1=g00A7S1>f5O1g00AWS1?f6g00B5S1@O4O3Q1?O2g00COS1AQ1AQ14Q15!s/$5f0g00CoS1Bg00EOS1CQ1Cf5Q1?g00Fhg00HDS1Dg00HbS1EQ!s%1g00IGS1F!tn%GO1S1HO1S1I!s7%JO1Q1DQ1FO1Q1?O3S1KO3!s8,KO3O1S1Lg00IlS1M!wW$5g00JNS1NQ1;!sQ,!s-'=Q1>f7!su$f8Q1@O4S1OO4S1P!uE%g00KoS1Qf:f0Q18!sj$<!s]&8!s]%9!s]&RO3S1S!x%$MUS1T!sg+O5S1Uf:g00PWS1V!tK,A!yE%Q7S1W!s4%Q1WQ1Sf7O2!s,$n010!s#$2!z%%Xg00QTS1Y!xQ$;O1S1Z!su,SQ1RO4S1[O2Q1[Q1X!se-101S1\O2S1]!x%$S7S1^Q16g00TWS1_f:f8f9Q1\Q1Sg00V7S1`Q1]!t''!sZ$VTS1aQ11Q11g00W1S1b!u}/g00XQS1cQ1:!tb,Rg00Z1S1dQ1@!x%2eO4Q1@O5O3S1f!uu$1Q17!vF$[JS1gO2S1hg00\jS1i!sF1^HS1jO2S1kg00_iS1lQ1f!vK1!s401!se'hg00aGS1m!s7'kg00bdS1n!sgG0Q1hQ!zz$dAS1o!zq$J!|['p!sI'kQ1?!ua$!{:%!sM%!{8&qO1S1r!s2%s!t>>0O:g00dfS1t!st$?!x?$?!wf$!t'%o!s%~!t|'uO1S1vO1!s$[S1w!yZ$[Q1Rf6O;O2!vs1!w%3Ti201xi213lftn1011!v&$211121!wX56f4f3O2S1x!}'$fES1yg00f_S1zQ14Q10f:Q1gO3S1{Q!s9'g00g:S1|f5O1Q1pO3!s@'1g00hZS1}!s@%iO3!s=+j9S1~!s=%mO3O2O2O2Q1yQ!t5/jO3S20!s9+Q!t0'?!t0-Q!t''l!t''Q!s~'n!s~,zg00kYS21Q1{O1Q1zQ21Q20O1!sk2!s`$!s]'O2S22i221HpB1122f0!#7;&BQ!#7%$4!yP$!#6-4Q16f3f!sg$3!vf$l2S2!sa%L!s+$5p-0f0g00lNS25g00lkS26Q25Q25i231ii241ti251ci262stn01123000400101240020125126i271epB0127g00mGS27Q1xf0O6Q!t%$mcS28Q22f0O2i282H0pB2128!sY$2!uI'!#8#%Q!#7z>6!#4D$7Q1@O4O4!#73$Q1Qf9!#7o/OO3S29O3Q!#7V&Q1Uf9Q!#7L2Q!#7G-29f6O2!s,$!#7G12:Q1YQ!#7:,29Q1OO4S2;O2Q2;Q2:!#7:12<O2S2=O2Q1^Q16Q1_f9f7f8Q2<!sc$`Q2=!#7'+Q!#6~&Q!#6y$!#:W+!#6t0OQ!#6\-2>!#6<+9Q1gO2S2?Q!#6R-9Q1jO2S2@Q1lQ2>!#6HE2?Q!#6C'2@Q1n!s]G0!s]$!#6#&2@!zP$!#5]AQ!#5X'2;!s+$<!s5$wQ2=!s8$Of5!#3_E!#3S4Q23O3Q1P!yd%O1!yl'!yx0f0!yN,<!#>?4:!wE%;!#>?$2AO3S2B!yb2<!ybBBf9O2!s,$!yb3C!yb3BQ2AO4S2DO2Q2DQ2C!yb3EO2S2F!yb/<f:f;Q2EQ2B!yb$F!yb=!uC,!yb02A!yb1G!yL,<!yb&H!yb0<!yb&I!yb$G!ybGH!yb-I!yb$G!ybGH!yb-I!ybRD!s+$E!yb'F!vo$Af8!ybCS2J!ye916f6f5O2S2KO3!#8k/!vE$3S2L!#8k/!}q$p!#8k1!s;$i!#8k-!s8$!#9k8<!#9k%M!s~5?!s~7l!s~4!#9k-Q21Q2LO!#9f'MO1!sf2!s[$!#9f-N!#9a+!|G'2JQ16f7f6O2O3Q1Qf=f1!|D3;!z#%<!#7@$!}<$!#Jc4!|R0?!|RA!t-2=!t-%>!}L&OO3S2Pf<O2Q2Pf<!|t3Q!|t3PQ2OO4S2RO2Q2RQ2Q!|t3SO2S2TO2S2U!|w,?f=f>Q2SQ2P!|w$T!|w=!tn,!|w1!#7[1V!|a,?!|w&W!|w0?!|w&X!|w$V!|wGW!|w-X!|w$V!|wGW!|w-X!|wRR!s+$S!|w'T!vr$Of;!#7[D6f:f9O2S2Y!|_2@!|_&Z!{_0;!|_7;!|_4;!|_=@!|_&[!s~5?!s~7l!s~4!|_4Z!|_,[!|_/!sT$!s[$!|_/\!#CB2TQ16f9f8O2S2]O3Q2!s=+!#Bv'Q!#Bi&Q25!#BW=!#BR$S2^Q27Q2Y!#BP%Q28Q2\f0O2!#BE6!}5'>!}5P<!{E%=!}5&_O3S2`f;O2Q2`f;!}53a!}53`Q2_O4S2bO2Q2bQ2a!}53cO2S2d!#;'->f<f=Q2cQ2`!}2$d!}2=!tk,!}21_!}21e!|t,>!}2&f!}20>!}2&g!}2$e!}2Gf!}2-g!}2$e!}2Gf!}2-g!}2Rb!s+$c!}2'd!vo$_f:!}25Q!yu%U!t8$!#713!w/'Af?f@!xpE?!w'%@!xp&hO3S2if>O2Q2if!#DT1S2j!xp3iQ2hO4S2kO2Q2kQ2j!xp3lQ2iQ1`!zT/2lO2S2m!xg=!tb,!xg1h!xg1n!xQ,A!xg&o!xg0A!xg&p!xg$n!xgGo!xg-p!xg$n!xgGo!xg-p!xgRk!s+$l!xg'm!vf$hf=O;O2S2q!t?36f<f!s@$r!#6h1B!#6h%s!#5h/=!#6h6=!#6h3=!#6h<B!#6h%t!s~5?!s~7l!s~4!#6h3s!#6h+t!#6h-!sT$!s[$!#6h-u!#6h2^Q16f;f:O2S2v!#6h+^!#6h/!#6e$6!#6hFQ27Q2r!#6e-u!#6e:!|i$@f>f?!|iE>!{,%?!|i&wO3S2xf=O2Q2xf=!|i3y!|i3xQ2wO4S2zO2Q2zQ2y!|i3{Q2x!|i3{O2S2|!|i=!tb,!|i1w!|i1}!|S,@!|i&~!|i0@!|i%30!|i$}!|iG~!|i,30!|i$}!|iG~!|i,30!|iRz!s+${!|i'|!vf$wf<O;O2Q2vO3g00nBS31!xJ$3!yV%Q13f0!sk,!w\1!xQ2@!vm%A!xQ%32O3S33Q32O4S3!#Zb$!y;433f?O2!s,$!xq235Q34O2Q34Q35!x[236!u;&!x[-36O2S37!sV$2f>O;S38!u-JA!u-%B!u-&9O3S3:Q39O4S3;!u-::f@O2!s,$!u-3<Q3;O2Q3;Q3<!u-3=!u-6=O2S3>!sV$9f?O;Q38f0!}\-11112401!}\3q!}\'14!wt$!ua+A!#ab$n_S3?!#A327!#;/4Q1<O5Q1?O2!sK@!#g<$uO1O1S3@!sX&S3A!s[Co!#gq&!#ep$3B!s,%C!sh+D!tEE!s['E!s[+F!tEFq!s[%G!s[+H!s[CrO1S3I!sV+J!t3FG!t3%K!s[+L!s[CHO1S3M!sV+N!sVCuO1S3O!sV+P!sVB3BO1S3Q!sV+R!t-CqO1S3S!sV+T!sVCGO1S3U!sV+V!vCF!xi&W!s[+X!z%F!s[&Y!s[+Z!s[CFO1!sS+!#n2$!s;%!}X1Q3Y!s73W!s73U!}o00Q3S!s73Q!s73O!s73M!s73K!s73I!s73G!s73E!s73C!s73@!s721!#3z00S3\O2Q3\!vZ&3[!s/'?Q3YQ!sC2Z!sC-W!sC3X!sC-U!sC3V!sC-S!sC3T!sC-Q!sC3R!sC-O!sC3P!sC-M!sC3N!sC-K!sC3L!sC-I!sC3J!sC-G!sC3H!sC-E!sC3F!sC-C!sC3D!sC-@!sC3A!sC,1DQ1vO1S3]!sK2!{@83]!#7E0!sg&IO1S3^!sgH^!sg'3\Q3^!y61!s401Q3]!sEA@!sEAC!sEAE!sEAG!sEAI!sEAK!sEAM!sEAO!sEAQ!sEAS!sEAU!sEAW!sEAY!sE@!#5:4!sJ4S3_!#@T9\f>!y,$!#R:/100S3`Q3_O2Q3_Q3`!st3a!#@T5a!sS%!#Ni$f;O3Q!#Dv%2!#Dv&2f0Q1_fCfAfBQ3=Q3:Q1`Q3>!#7a'!#Hm3!#Bv+!#Hm/39!#Hm/3b!uG$1Q17fC!#Hm$3c!#Hm/C!#Hm%dQ1lQ3b!uE-!#Hm:3c!#Hm,dQ1n!s]G0!s]$!#Hm'dQ!#HmCS3eO:S3fQ1_fDfBfC!wj6!#F&1B!v2%C!#F&%gO3S3hfAO2Q3hfA!t,3i!#Fw13hQ3gO4S3jO2Q3jQ3i!xJ3kQ3h!#M]13kO2!wk=!t_,!wk1g!wk1l!wU,D!wk&m!wk0D!wk&n!wk$l!wkGm!wk-n!wk$l!wkGm!wk-n!wkEO:Q3ff1!#H`D!#Rm$Bf@fAQ36Q33!{F$7!vY=!#MF+!vY12!vY1o!vC,B!vY&p!vY0B!vY&q!vY$o!vYGp!vY-q!vY$o!vYGp!vY-q!{FGrO:Q38O2Q16f=f<O2f1!#Kx%2!vK,!{[6!#:l0!#Pg,!#Kt<!sK/3@O5S3s!#D:%t!sQ@CO5S3u!sQ&v!sQ@EO5S3w!sQ&x!sQ@GO5S3y!sQ&z!sQ@IO5S3{!sQ&|!sQ@KO5S3}!sQ&~!sQ@MO5S40!sQ%41!sQ@OO5S42!sQ&3!sQ@QO5S44!sQ&5!sQ@SO5S46!sQ&7!sQ@UO5S48!sQ&9!sQ@WO5S4:!sQ&;!sQ@YO5S4<!sQ&=!yj@!#J[&S4>!sV&?!#J^~!#J^~!#J^r4@f?O2Q4@!#Z@/!s@$!#FQ1FO1Q4@!sR$!s?&4?!sH,3Y!sC3=!sC-W!sC3;!sC-U!sC39!sC-S!sC37!sC-Q!sC35!sC-O!sC33!sC-M!sC31!sC-K!sC2!}A+!#K4$!sC2|!sC-G!sC3z!sC-E!sC3x!sC-C!sC3v!sC-@!sC3t!sC-]!sC2!|<9!#K+43^!s_H!#J|'4@!#J|~!#J|~!#J|~!#J|~!#J|~!#J|L4BO2Q4BQ4A!s?3C!yR$!#D{/4C!#D{>!yo,d!s%LeQ3YQ4>O3S4DQ3Wg00o<S4E!sB/Q3YO4Q4<O2S4FO3S4GQ3UQ!sJ%!s[$Q4FQ3WO4Q4:O2S4HO3S4IQ3S!sJ'!sV%HQ3UO4Q48O2S4JO3S4KQ3Q!sJ'!sV%JQ3SO4Q46O2S4LO3S4MQ3O!sJ'!sV%LQ3QO4Q44O2S4NO3S4OQ3M!sJ'!sV%NQ3OO4Q42O2S4PO3S4QQ3K!sJ'!sV%PQ3MO4Q40O2S4RO3S4SQ3I!sJ'!sV%RQ3KO4Q3}O2S4TO3S4UQ3G!sJ'!sV%TQ3IO4Q3{O2S4VO3S4WQ3E!sJ'!sV%VQ3GO4Q3yO2S4XO3S4YQ3C!sJ'!sV%XQ3EO4Q3wO2S4ZO3S4[Q3@!sJ'!sV%ZQ3CO4Q3uO2S4\O3Q3]!sG'!sS%\Q3@O4Q3s!$6F$!#G&$4]Q1!#F7'!#Fx&!#Fn$4!#3Z-!$0Z5!#Fn9!s]B3rO:f=!#wb%2!#Qn+!#5_%!#F%<!#mb,!#F%<!sK/3@O5S4^!#?]%_!sQ@CO5S4`!sQ&a!sQ@EO5S4b!sQ&c!sQ@GO5S4d!sQ&e!sQ@IO5S4f!sQ&g!sQ@KO5S4h!sQ&i!sQ@MO5S4j!sQ&k!sQ@OO5S4l!sQ&m!sQ@QO5S4n!sQ&o!sQ@SO5S4p!sQ&q!sQ@UO5S4r!sQ&s!sQ@WO5S4t!sQ&u!sQ@YO5S4v!sQ&w!yj@!#F%+x!sV&y!#F%~!#F%~!#F%szf@O2Q4zf!sQ2S4{!vr&!#F%-z!sR$!s?&4y!sH,3Y!sC3w!sC-W!sC3u!sC-U!sC3s!sC-S!sC3q!sC-Q!sC3o!sC-O!sC3m!sC-M!sC3k!sC-K!sC3i!sC-I!sC3g!sC-G!sC3e!sC-E!sC3c!sC-C!sC3a!sC-@!sC3_!sC-]!sC2!|<9!#F%8!s_F!#F%+z!#F%~!#F%~!#F%~!#F%~!#F%~!#F%M|O2Q4|Q4{!s?3}!yR$!#F%0}!#F%>!yo,!#F%RxO3S4~Q3WQ!#E|/x!#E|%vO2S50O3S51!#E|,!sV$50!#E|%tO2S52O3S53!#E|+!sV%52!#E|%rO2S54O3S55!#E|+!sV%54!#E|%pO2S56O3S57!#E|+!sV%56!#E|%nO2S58O3S59!#E|+!sV%58!#E|%lO2S5:O3S5;!#E|+!sV%5:!#E|%jO2S5<O3S5=!#E|+!sV%5<!#E|$4hO2S5>O3S5?!#E|+!sV%5>!#E|$4fO2S5@O3S5A!#E|+!sV%5@!#E|$4dO2S5BO3S5C!#E|+!sV%5B!#E|$4bO2S5DO3S5E!#E|+!sV%5D!#E|$4`O2S5F!#E|-!sS%5F!#E|$4^!#E|-5!$[h&!#n>-!#n4$5!$Zu0!#E|9!#n43!s]B3eO:f>!#E|%!$1y2Q!$1t<!#m[,!#E{<!sK/!$1g+5H!sN@!$1M'5I!sN@!$1@'5J!sN@!$13'5K!sN@!$1''5L!sN@!$0v'5M!sN@!$0n'5N!sN@!$0f'5O!sN@!$0^'5P!sN@!$0V'5Q!sN@!$0N'5R!sN@!$0A'5S!sN@!$04'5T!yC@!#ET&!sS&U!#EQ~!#EQ~!#EQr5VO2Q5!$/+&5!$P\$!#D{&!sC2!$/5-W!sC3S!sC-U!sC3!$/R-S!sC3Q!sC-Q!sC3!$/o-O!sC3O!sC-M!sC3!$040!sC2M!sC-I!sC3!$0Q-G!sC3K!sC-E!sC3!$0n-C!sC3I!sC-@!sC3!$13-]!sC2!{`9!#D{7!s_G!#D{'5V!#D{~!#D{~!#D{~!#D{~!#D{~!#D{L5W!$/|85VfA!y,$!$&n/100S5XQ5WO2Q5WQ5!%3i25Y!$/|45Y!sS%3gf@O;f>!$TL%2Q1_fEfCfD!tL6!zq2C!zq%DQ!#>%>!sK/3@O5S5Z!#8/%[!sQ@CO5S5\!sQ&]!sQ@EO5S5!#]|%5_!sQ@GO5S5!#]|%5a!sQ@IO5S5!#]|%5c!sQ@KO5S5!#]|%5e!sQ@MO5S5!#]|%5g!sQ@OO5S5!#]|%5i!sQ@QO5S5!#]|%5k!sQ@SO5S5!#]|%5m!sQ@UO5S5!#]|%5o!sQ@WO5S5!#]|%5q!sQ@YO5S5!#]|%5s!yj@!#\~'5!#^%%5u!#>S~!#>S~!#>SsvfBO2Q5vfB!s@3!#\?,!~K+v!sR$!s?&5!#\D-Y!sC3!#\D-W!sC3!#\D-U!sC3!#\D-S!sC3!#\D-Q!sC3!#\D-O!sC3!#\D-M!sC3!#\D-K!sC3!#\D-I!sC3!#\D-G!sC3!#\D-E!sC3!#\D-C!sC3]!sC-@!sC3!$LP-]!sC2!|<9!#?%8!s_F!#?%+v!#?%~!#?%~!#?%~!#?%~!#?%~!#?%MxO2Q5xQ5w!s?3y!yR$!#\~/5y!#\~>!yo,!#\~Q5tO3S5z!#\~25t!#\~$5rO2S5{O3S5|!#\~+!sV%5{!#\~$5pO2S5}O3S5~!#\~,!sV$5}!#\~$5nO2S60O3S61!#\~,!sV$60!#\~$5lO2S62O3S63!#\~+!sV%62!#\~$5jO2S64O3S65!#\~+!sV%64!#\~$5hO2S66O3S67!#\~+!sV%66!#\~$5fO2S68O3S69!#\~+!sV%68!#\~$5dO2S6:O3S6;!#\~+!sV%6:!#\~$5bO2S6<O3S6=!#\~+!sV%6<!#\~$5`O2S6>O3S6?!#\~+!sV%6>!#\~$5^O2S6@O3S6A!#\~+!sV%6@!#\~$5\O2S6B!#\~-!sS%6B!#\~$5Z!#\~-6!$J-$1Q17fE!$D$$6D!$D$/E!$D$$6EQ1lQ6!#3'-!#]::6D!#]:+6EQ1n!s]G0!s]$!$D$&6E!$G[FS6FQ1!$v:0F!$w:$6G!$v:/0O!$w:5!s;$!$w:/!s8$!$w:8F!$w:$6H!s~5?!s~7l!s~4!$w:26GO!$w:&6HO1!sf2!s[$!$w:+pB0125!vA$Ag00oYS6IQ1Af0O2S6J!sb$AQ17!uu%2f0O!$9^$!s='H!s=-!#J;&IfGf!#`7'!#J;<!tt$?fHQ!#J;>!sK/3@O5S6K!#Co$6L!sQ@CO5S6M!sQ&N!sQ@EO5S6O!sQ&P!sQ@GO5S6Q!sQ&R!sQ@IO5S6S!sQ&T!sQ@KO5S6U!sQ&V!sQ@MO5S6W!sQ&X!sQ@OO5S6Y!sQ&Z!sQ@QO5S6[!sQ&\!sQ@SO5S6]!sQ&^!sQ@UO5S6_!sQ&`!sQ@WO5S6a!sQ&b!sQ@YO5S6c!sQ&d!yj@!#J;'6e!sV&f!#J;~!#J;~!#J;r6gfFO2Q6gfF!s@3h!vr&!#J;,6g!sR$!s?&6f!sH,3Y!sC3d!sC-W!sC3b!sC-U!sC3`!sC-S!sC3^!sC-Q!sC3\!sC-O!sC3!$m,-M!sC3!$m,-K!sC3V!sC-I!sC3!#dv-G!sC3!#dY-E!sC3!#d<-C!sC3!#cw-@!sC3!#cZ-]!sC2!|<9!#J;7!s_G!#J;'6g!#J;~!#J;~!#J;~!#J;~!#J;~!#J;L6iO2Q6iQ6h!s?3j!yR$!#J;/6j!#J;>!yo,!#J;Q6eO3S6k!#J;26e!#J;$6cO2S6lO3S6m!#J;+!sV%6l!#J;$6aO2S6nO3S6o!#J;+!sV%6n!#J;$6_O2S6pO3S6q!#J;+!sV%6p!#J;$6]O2S6rO3S6s!#J;,!sV$6r!#J;$6[O2S6tO3S6u!#J;,!sV$6t!#J;$6YO2S6vO3S6w!#J;,!sV$6v!#J;$6WO2S6xO3S6y!#J;,!sV$6x!#J;$6UO2S6zO3S6{!#J;,!sV$6z!#J;$6SO2S6|O3S6}!#J;,!sV$6|!#J;$6QO2S6~O3S70!#J;,!sV$6~!#J;$6OO2S71O3S72!#J;+!sV%71!#J;$6MO2S73!#J;-!sS%73!#J;$6K!#J;-7!#Dn$1f1!#J0/I!#J0$75Q1lQ74!z8-!#J09f1!#J/+75Q1n!s\G0f1!#J-+75!#J-FfDO!%B@0J!#J+$76!#I+,!t%$2!t%,17fJ!uG&7!$h=E78!#Jh2!uX$2!v@,77Q1l!|l3H!|l%IQ!|lS!#8D$!se,!#Ah-79O3S7:!}0379!}0%!sa53YO5O2S7;O3S7<!}D,!sj%7;!}D%!s^6W!s^%=O3S7>!}X,!sj%7=!}X%!s^6U!s^%?O3S7@!}l,!sj%7?!}l%!s^6S!s^%AO3S7B!~$,!sj%7A!~$%!s^6Q!s^%CO3S7D!~<,!sj%7C!~<%!s^6O!s^%EO3S7F!~P,!sj%7E!~P%!s^6M!s^%GO3S7H!~d,!sj%7G!~d%!s^6K!s^%IO3S7J!~x,!sj%7I!~x%!s^6I!s^%KO3S7L!#34+!sj%7K!#34$!s^6G!s^%MO3S7N!#3H+!sj%7M!#3H$!s^6E!s^%OO3S7P!#3\,!sj$7O!#3\$!s^6C!s^%Q!#3p/!sg$7Q!#3p$!s[6@O5!#4+/R!#3&>S7S!#Tl/!}<'m!}<-nQ!sjCT!#UF:!~q$3S7U!#3@+78Q!#UB07S!#U>-7T!#U:476O!#U:&7UO1!s^,7T!#U2+i292HcpB1129i2:2EL!s2$:f1!#To+G!#Z9$7Vg0103S7W!#Tx-HfFfG!#4|&!#Tx<F!w2%GQ!#Tx>!sK/3@O5S7X!#NT$7Y!sQ@CO5S7!#x`%7[!sQ@EO5S7!#x`%7]!sQ@GO5S7!#x`%7_!sQ@IO5S7!#x`%7a!sQ@KO5S7!#x`%7c!sQ@MO5S7!#x`%7e!sQ@OO5S7!#x`%7g!sQ@QO5S7!#x`%7i!sQ@SO5S7!#x`%7k!sQ@UO5S7!#x`%7m!sQ@WO5S7!#x`%7o!sQ@YO5S7!#x`%7q!yj@!#:6+!#xe%7s!#Tx~!#Tx~!#Txr7tfEO2Q7tf!ss2S7!#wk,!#Hw&7t!sR$!s?&7!#wp-Y!sC3!#wp-W!sC3!#wp-U!sC3!#wp-S!sC3!#wp-Q!sC3!#wp-O!sC3g!sC-M!sC3!#wp-K!sC3!#wp-I!sC3!#wp-G!sC3!#wp-E!sC3!#wp-C!sC3!#wp-@!sC3Y!sC-]!sC2!|<9!#Tx7!s_G!#Tx'7t!#Tx~!#Tx~!#Tx~!#Tx~!#Tx~!#TxL7vO2Q7vQ7u!s?3w!yR$!#Tx/7w!#Tx-S7x!#K52!yr,!#K5Q7rO3S7y!#Jq3r!#Jq$7pO2S7zO3S7{!#J],!sV$7z!#J]$7nO2S7|O3S7}!#JI,!sV$7|!#JI$7lO2S7~O3S80!#J5,!sV$7~!#J5$7jO2S81O3S82!#Iy+!sV%81!#Iy$7hO2S83O3S84!#Ie+!sV%83!#Ie$7fO2S85O3S86!#IQ+!sV%85!#IQ$7dO2S87O3S88!#I=+!sV%87!#I=$7bO2S89O3S8:!#I%+!sV%89!#I%$7`O2S8;O3S8<!#Hm+!sV%8;!#Hm$7^O2S8=O3S8>!#HY+!sV%8=!#HY$7\O2S8?O3S8@!#HE+!sV%8?!#HE$7ZO2S8A!#H1-!sS%8A!#H1$7X!#Gu-8BQ1iQ1mQ1pO:fCO3g010SS8C!#Fs+I!#S5$8D!#S5,pQ1pO3S8E!#RP,iQ1iO3S8F!s7'mQ1mO3S8GO2S8HO2S8I!#Gv1I!#Gv$8J!t%1!#v:0i!#v6/m!#Gv48DO!#Gv&8JO1!s^-!#I<,!&/W$z!#Gc+1f0O2S8KQ!#G]'0f2f!yo$LpB1000S8M!s>&1f0O3S8N!sd,2f1O2S8O!sd$S8P!sX%Q8P!sX&3f2O3S8Q!s>%g010m!t@%f1n20!~&'!&4>$000i2;1mpB012;i2<1n!s1$<S8R!u/&8MpB112;!s+$<S8Sf!#Wm$f2O3Q76g011MS8T!tK&K!wx$Q8If0Q8TQ8EQ8HQ6I!v}%O2!s:$FQ8G!s:$1Q1iO2!s1'mO2O4O4O4pB212:!s+$2O3!t^$9!s+$:!u{&7Vg011hS8U!#K<4!#4L$7xQ8!$zW$1!#ye%!}r$VQ1lQ8!$:7-!#~c+8VQ1n!sC90!sC$!#Z$4!zu%Q75Q1AQ!#{<'77!#{53L!tN$!#{50MfKf!#z''!#M;<K!#67$LQ!#M;>!sK/3@O5S8!#x;%8X!sQ@CO5S8!#x;%8Z!sQ@EO5S8!#x;%8\!sQ@GO5S8!#x;%8^!sQ@IO5S8!#x;%8`!sQ@KO5S8!#x;%8b!sQ@MO5S8!#x;%8d!sQ@OO5S8!#x6%8f!sQ@QO5S8g!sQ&h!sQ@SO5S8i!sQ&j!sQ@UO5S8k!sQ&l!sQ@WO5S8m!sQ&n!sQ@YO5S8o!sQ&p!yj@!#M;'8q!sV&r!#M;~!#M;~!#M;r8sfJO2Q8sfJ!s@3!#Gc&!#M;,8s!sR$!s?&8r!sH,3Y!sC3p!sC-W!sC3n!sC-U!sC3l!sC-S!sC3j!sC-Q!sC3!#}8,3O!sC3!#}3-M!sC3!#}3-K!sC3!#}3-I!sC3!#}3-G!sC3!#}3-E!sC3!#}3-C!sC3!#}3-@!sC3!#}3-]!sC2!|<9!#M;7!s_G!#M;'8s!#M;~!#M;~!#M;~!#M;~!#M;~!#M;L8uO2Q8uQ8t!s?3v!yR$!#M;/8v!#{5>!yo,!#M8Q8qO3S8w!#M828q!#M8$8oO2S8xO3S8y!#M8+!sV%8x!#M8$8mO2S8zO3S8{!#M8+!sV%8z!#M8$8kO2S8|O3S8}!#M8+!sV%8|!#M8$8iO2S8~O3S90!#M8,!sV$8~!#M8$8gO2S91O3S92!#M8+!sV%91!#M8$8eO2S93O3S94!#M8+!sV%93!#M8$8cO2S95O3S96!#M8+!sV%95!#M8$8aO2S97O3S98!#M8+!sV%97!#M8$8_O2S99O3S9:!#M8+!sV%99!#M8$8]O2S9;O3S9<!#M8+!sV%9;!#M8$8[O2S9=O3S9>!#M8+!sV%9=!#M8$8YO2S9?!#M8-!sS%9?!#M8$8W!#M8-9!%PS$1f1Q1lQ9!#3%-!#zi/n!sB90f1!#F49H!#z51N!#M~$9AQ!#z54!sg5S9B!#yi:!#y]3L!{<%MQ!{<S!#6l$!se,!#@8-9CO3S9D!{X39C!#y]-!sa/!#y]%9EO3S9F!{l,!sj%9E!#y]-!s^0!#y]$9GO3S9H!|$,!sj%9G!#y]-!s^0!#y]$9IO3S9J!|<,!sj%9I!#y]-!s^0!#y]$9KO3S9L!|P,!sj%9K!#y]-!s^0!#y]$9MO3S9N!|d-!sj$9M!#y]-!s^0!#y]$9OO3S9P!|x-!sj$9O!#y]-!s^0!#y]$9QO3S9R!}4-!sj$9Q!#y]-!s^0!#y]$9SO3S9T!}H-!sj$9S!#y]-!s^0!#y]$9UO3S9V!}\-!sj$9U!#y]-!s^0!#y]$9WO3S9X!}p-!sj$9W!#y]-!s^0!#y]$9YO3S9Z!~+-!sj$9Y!#y]-!s^0!#y]$9[!~@0!sg$9[!#y]-!s[0!#y]19\!~&1S9]!#yO7nQ!sP5^!#y5:N!#X=$9_!~@,9BQ!#X=09]!#X=-9^!#X=49AO1S9`!s4'_O1!sa,9^!$OD-!#y2$=2ED!s2$=!#y2-K!#T<$9aQ!#y,0LfJf!%-p'!#Rp<J!vZ%KQ!#Rp>!sK/3@O5S9!#v^%9c!sQ@CO5S9!#v^%9e!sQ@EO5S9!#v^%9g!sQ@GO5S9!#v^%9i!sQ@IO5S9!#v^%9k!sQ@KO5S9!#v^%9m!sQ@MO5S9!#v^%9o!sQ@OO5S9!#v^%9q!sQ@QO5S9!#vY%9s!sQ@SO5S9!$p;%9u!sQ@UO5S9!%O>%9w!sQ@WO5S9!%O9%9y!sQ@YO5S9z!sQ&{!yj@!#9^+|!sV&}!#Rp~!#Rp~!#Rpr9~fIO2Q9~f!t=2S:!#>q%!#Rp-9~!sR$!s?&9}!sH,3Y!sC3!%P{,3W!sC3!%Pv-U!sC3!%Pv-S!sC3!$sX-Q!sC3s!sC-O!sC3!#zf-M!sC3!#zf-K!sC3!#zf-I!sC3!#zf-G!sC3!#zf-E!sC3!#zf-C!sC3!#zf-@!sC3!#zf-]!sC2!|<9!#Rp7!s_G!#Rp'9~!#Rp~!#Rp~!#Rp~!#Rp~!#Rp~!#RpL:1O2Q:1Q:!s?4!yR%!#Rp/:2!#y,/:3!#J]2!yr,!#J]Q9|O3S:4!#JA3|!#JA$9zO2S:5O3S:6!#J,+!sV%:5!#J,$9xO2S:7O3S:8!#Iq+!sV%:7!#Iq$9vO2S:9O3S::!#I]+!sV%:9!#I]$9tO2S:;O3S:<!#II+!sV%:;!#II$9rO2S:=O3S:>!#I5+!sV%:=!#I5$9pO2S:?O3S:@!#Hy+!sV%:?!#Hy$9nO2S:AO3S:B!#He+!sV%:A!#He$9lO2S:CO3S:D!#HQ+!sV%:C!#HQ$9jO2S:EO3S:F!#H=+!sV%:E!#H=$9hO2S:GO3S:H!#H%+!sV%:G!#H%$9fO2S:IO3S:J!#Gm+!sV%:I!#Gm$9dO2S:K!#GY-!sS%:K!#GY$9b!#GE-:LQ1lQ1nQ1?O:fGO3g012HS:!'$f+fM!#R,$:N!#R,,?!#Qi2l!#G{/n!#G_:M!#G_$:O!sr1!wM$P!su1lO3S:Q!sx-nO3S:RO2S:SO2S:TO2S:U!#Gc%:NO1S:V!s4'OO1S:W!ss-!#HI%S:XO2Q8CQ:UQ:XQ8RQ8Sf!#IE$f2O3Q9_Q!#vz'O!ty$Q:T!#vz$:PQ:S!#vz&?O2!s:$QQ:R!#vo&l!#vz+n!#vz/=!#vz&!#v|/=!#I8%9aQ!#vw0!#I-$!~>%:3Q:L!s%&1s!wg%Q!wb%!wU0s!wU29@!wU/9@!wU5!wH0sQ!#L%1@!#L%/@!#L%,S:Y!se$!w1$!w%+9@Q9@!w%'ZO2Q:MQ:YQ:Z!t,$!#}E,8K!ud%21Q8LO1!#}5%:[!s7$NO!#LE&8O!sM$S:\!#|}%:\!sH$Q!sY'g012b!#|v@>1y!w/$>!s+$0S:]!t[&:[pB1!s>$1!s>$^!xp%gf6O3Q9`Q:]Q!s:$PQ1jf4!t{%!y%%P!y%$O1Q8T!s;,Q!|,$O!$$G&!s;+!sP$S:_!zD'!#710O!#71$PQ!#71R!#>d$!se,!#H0-:`O3S:a!#7M2:`!#Zh-!sa/!#Zh%:bO3S:c!#7a,!sj$:b!#Zh-!s^0!#Zh$:dO3S:e!#7u,!sj$:d!#Zh-!s^0!#Zh$:fO3S:g!#81,!sj$:f!#Zh-!s^0!#Zh$:hO3S:i!#8E,!sj$:h!#Zh-!s^0!#Zh$:jO3S:k!#8Y,!sj$:j!#Zh-!s^0!#Zh$:lO3S:m!#8m,!sj$:l!#Zh-!s^0!#Zh$:nO3S:o!#9%,!sj$:n!#Zh-!s^0!#Zh$:pO3S:q!#9=,!sj$:p!#Zh-!s^0!#Zh$:rO3S:s!#9Q,!sj$:r!#Zh-!s^0!#Zh$:tO3S:u!#9e,!sj$:t!#Zh-!s^0!#Zh$:vO3S:w!#9y,!sj$:v!#Zh-!s^0!#Zh$:x!#:5/!sg$:x!#Zh-!s[0!#Zh1:yQ:yO3S:zO2f!#6~$_Q:zf0!#6u%:y!#6u$!#6s-!$-{0!#7#0i2?1bn0112?01!#B5$f0f2!&xv%!sg%?!$/V-!sR43O!t//?!#;0/E!#;|%!'Qs+Q1|Q6FO1S:|!%,D3!s?&}!%,H0!s<&~!#<<:E!#<<$;!'Qp,:|!#7r1:}!#7r-:~!#\u4:!'Q_+;!'Q_+:}Q:~!#\r+ef@f1O6i2@2_H!v,$@!v9%f0O1!&|G$!s0,!s@$2!vM21!sD&?!sDG!s+$1f!t]'!'6L&5f4!y$$!'6I'!'5i%K!&~&-N!&~&2i2A1oi2B1z!'D%$A01!'D%$B!tG-A!teL!&S3$5i2C2t0!s2$Ci2D5roo!s5&Di2E5codes!s5$Ei2F4len!s4%Fi2G2t!#:9$Go").
Qed.

Lemma it_pre_go_herelp : forall ty lens codes root0 t0 c st,
  it_pre ty lens codes root0 t0 = PreGo c st -> HereLP c.
Proof.
  intros ty lens codes root0 t0 c st H.
  destruct (it_pre_go_ctx ty lens codes root0 t0 c st H)
    as [(_ & Hm & Hb & He) | [(_ & Hm & Hb & He) | (_ & _ & Hbe)]].
  - exact (leafpos_here_lens c Hm Hb He).
  - intros st'. exact (leafpos_here_dists c st' Hm Hb He).
  - exact (leafpos_here_same c Hbe).
Qed.

(** ** 4. THE THEOREM, for every [ty] *)
Theorem it_model_leafpos_any : forall ty lens codes root0 t0 out,
  0 <= codes ->
  (forall i, 0 <= i < codes -> 0 <= lens i <= 15) ->
  1 <= root0 <= 15 ->
  LeafPosT t0 ->
  it_model ty lens codes root0 t0 = Some out ->
  LeafPosT (o_tbl out).
Proof.
  intros ty lens codes root0 t0 out Hcodes Hlens Hroot0 Ht0 Hmodel.
  unfold it_model in Hmodel.
  destruct (it_pre ty lens codes root0 t0) as [ | temp | | c st] eqn:Hpre.
  - injection Hmodel as <-. cbn [o_tbl]. exact Ht0.
  - rewrite (it_pre_empty_shape ty lens codes root0 t0 temp Hpre) in Hmodel.
    injection Hmodel as <-. cbn [o_tbl].
    apply leafpos_tset; [apply leafpos_tset; [exact Ht0|]|];
      apply leafpos_marker; vm_compute; discriminate.
  - injection Hmodel as <-. cbn [o_tbl]. exact Ht0.
  - destruct (cov_pre ty lens codes root0 t0 c st Hcodes Hlens Hroot0 Hpre)
      as [Hctx Hinv].
    pose proof (it_pre_go_herelp ty lens codes root0 t0 c st Hpre) as Hhere.
    assert (Htbl : LeafPosT (s_tbl st))
      by (rewrite (it_pre_go_tbl ty lens codes root0 t0 c st Hpre); exact Ht0).
    destruct (it_loop (S (Z.to_nat codes)) c st) as [[st'|st'|tt]|] eqn:Hloop;
      try discriminate Hmodel; injection Hmodel as <-; cbn [o_tbl].
    + apply leafpos_finish.
      exact (leafpos_loop_g (S (Z.to_nat codes)) c (sw_cnt lens codes) st
               (ItBreak st') Hctx Hinv Hhere Htbl Hloop).
    + exact (leafpos_loop_g (S (Z.to_nat codes)) c (sw_cnt lens codes) st
               (ItOverflow tt) Hctx Hinv Hhere Htbl Hloop).
Qed.

(** The [it_wf] form the installer sites hold. *)
Corollary it_model_leafpos_wf : forall ty lens codes root0 t0 out,
  it_wf ty lens codes root0 ->
  LeafPosT t0 ->
  it_model ty lens codes root0 t0 = Some out ->
  LeafPosT (o_tbl out).
Proof.
  intros ty lens codes root0 t0 out (Hc & Hl & Hr & _) Ht0 Hm.
  refine (it_model_leafpos_any ty lens codes root0 t0 out _ _ _ Ht0 Hm); unfold MAXBITS in *; [lia|exact Hl|lia].
Qed.

(** ** 5. Write-back and the fixed tables *)
Lemma leafpos_shift : forall cs k, LeafPosT cs -> LeafPosT (fun i => cs (k + i)).
Proof. intros cs k H i. exact (H (k + i)). Qed.

Lemma leafpos_codes_wb : forall cs k t,
  LeafPosT cs -> LeafPosT t -> LeafPosT (codes_wb cs k t).
Proof.
  intros cs k t Hcs Ht i. unfold codes_wb.
  destruct (Z.leb k i); [exact (Ht (i - k)) | exact (Hcs i)].
Qed.

(* [tbl_of_list] builds RAW [mkCode] entries (no casts), so the check is raw too. *)
Definition lp3 (t : Z*Z*Z) : bool :=
  let '(op,_,val) := t in
  (Z.land op 240 =? 0) || negb (Z.land op 64 =? 0) || (1 <=? val).

Lemma distfix_lp : forallb lp3 distfix_list = true. Proof. vm_compute. reflexivity. Qed.
Lemma lenfix_lp  : forallb lp3 lenfix_list  = true. Proof. vm_compute. reflexivity. Qed.

Lemma tbl_of_list_lp : forall l, forallb lp3 l = true -> LeafPosT (tbl_of_list l).
Proof.
  intros l Hl i. unfold LeafPosE, tbl_of_list.
  destruct (nth (Z.to_nat i) l (0,0,0)) as [[op b] v] eqn:E.
  assert (Hlp : lp3 (op,b,v) = true).
  { destruct (Nat.ltb (Z.to_nat i) (length l)) eqn:Hlt.
    - apply Nat.ltb_lt in Hlt. rewrite <- E. eapply (proj1 (forallb_forall _ _) Hl). apply nth_In. exact Hlt.
    - apply Nat.ltb_ge in Hlt. rewrite nth_overflow in E by exact Hlt. injection E as <- <- <-. reflexivity. }
  unfold lp3 in Hlp. cbn. intros H240 H64.
  apply orb_true_iff in Hlp as [Hlp|Hlp]; [apply orb_true_iff in Hlp as [Hlp|Hlp]|].
  - apply Z.eqb_eq in Hlp. contradiction.
  - apply negb_true_iff, Z.eqb_neq in Hlp. contradiction.
  - apply Z.leb_le. exact Hlp.
Qed.

Theorem distfix_leafpos : LeafPosT distfix. Proof. apply tbl_of_list_lp, distfix_lp. Qed.
Theorem lenfix_leafpos  : LeafPosT lenfix.  Proof. apply tbl_of_list_lp, lenfix_lp.  Qed.
