(** * Gap7Strict — the STRICT declarative stream decoder, round 3:
    the lax [dec_stream_from] with the machine's header-accept guards,
    where the code-acceptance guard IS THE MACHINE'S OWN BUILDER.

    OWNER: an earlier development run.  (viii) round-3 per the chair's (c) ruling: the
    enumeration guards A2/A3/A4 are REPLACED by [build_accepts_b] — run
    [Inftrees.it_model] on the decoded lists at the machine's own call
    shapes and accept iff [o_ret = 0].  Grounds (chair record): the
    enumeration row-class bit twice in one round; a guard that is the
    machine's accept BY CONSTRUCTION ends the class.  A1 stays (the
    TOO_MANY caps live outside it_model, Inflate :1366 / inflate.c:900-905).

    DESIGN DECISIONS, STATED PLAINLY (q6 requirement (5)/(e)):
    - DEC-ONLY IS ABANDONED: this "declarative" decoder is NOT
      machine-independent — [build_accepts_b] references the machine's
      table builder.  That is the point: the premise side carries
      exactly the machine's acceptance, so no validation-asymmetry
      corner can exist between this decoder and the machine's header
      path.  It is a PREMISE-side artifact (one interface per
      consumer-need); the trusted declarative semantics are unchanged.
    - BUILDER CHOICE (q6 requirement (3)): [Inftrees.it_model], the
      LANDED spec-side builder — explicitly NOT any hash-qualified
      ItModel copy, so no ItGTblBridge re-pin is needed.
    - THE LIST->ZARR SEAM is spelled ONCE: [lens_of_list] below; every
      guard call goes through it.
    - CALL SHAPES (q6 requirement, verified): CL = CT_CODES/19/7
      (read_cl_lengths returns the scattered 19-slot layout,
      DeflateSpec:674 pins length 19); LEN = CT_LENS/nlit/9;
      DIST = CT_DISTS/ndist/6.  The machine's DIST call reads at the
      nlen offset of its lens area — as a function of the decoded [dst]
      LIST the offset is absorbed (the selection bridges via
      it_model_lens_ext's window agreement).
    - T0-INDEPENDENCE AS A LEMMA (q6 requirement): [it_model_tbl_ext]
      below — o_ret/o_bits/o_used do not depend on the initial table,
      so the guard's [tnone] instantiation decides acceptance for the
      machine's real call at its live cs table.  (ItGModelExt has the
      LENS-window twin; the t0 twin did not exist — ItGModelExt:456's
      own comment notes the real decoder does not pass tnone.)
    - THE ENOUGH OBLIGATION RELOCATES to the supply side (chair
      structure ruling): q5's wave delivers strict-success MODULO one
      NAMED lemma (emitted/valid lens pass the builder's space check);
      the universal theorem (valid => used <= ENOUGH; tight constants
      852/592, zlib's enough.c, DP-reflection class) is a separately
      commissioned item.  Under this guard the SELECTION's dyn arm is
      math-free.

    ROW TABLE (v3): A1 caps (guarded); ALL build-time causes — kraft,
    incompleteness incl. the CT_CODES exemption shape, and the row-5-bis
    ItOverflow/it_enough cause — are subsumed BY CONSTRUCTION in
    [build_accepts_b].  COVERED BY LAX SUCCESS (verified, unchanged):
    oversubscription (valid_lengths_b), rep-without-previous/overflow
    (rl_run:709 / read_lengths_fuel), missing-EOB + the mx=0
    PreEmpty-accept subtlety (hdecode over an empty code_table is
    None), truncations.  NON-GUARD: lit[256] <> 0 (derivable;
    re-assertion class).  CITE CONVENTION: "Inflate :N"/"Inftrees :N"
    are Rocq model lines; "inflate.c:N" is the C source.

    PA-EXPORTS: it_step_tbl_ext, it_loop_tbl_ext, it_model_tbl_ext,
    decode_dynamic_tables_strict_weaken, dec_blk_strict_weaken,
    dec_stream_strict_fuel_weaken, dec_stream_from_strict_weaken.

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Inftrees DeflateSpec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_Gap7Strict () := KReplay.lz_vm "##w4I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel4Base4zarr!t#ytblC56Stdlib6ZArith6BinInt1Z3eqb!tDr8Inftrees:it_findmaxK!vn+4Init9Datatypes3nat02!sEA1!to{7MAXBITS!t-{8it_count!wE<6to_natK!z,?1!y+w5zzeroI!w>;4bool00!sF<6option00I!vYz5ItOut!t-~ItPre00K!t-~re02!~0xtset!t#w7mkCodeT!zM@2!sD=8positive!sKI3!}-~_kraft!t/{=it_incomplete!yZ~Pre!#5U|9it_enough!#4N<shift!#95=lt!#95~!#95$in!w$~Pre03!t-~Pre04!t-~Ctx01!wf=subC!#<K;snd!#<I{it_sort!t-~_offs!#Ahx!#6^t!u/,CT_LEN!#?Z{5lbase!#6X{CT_DIS!#Ai|5d!u5~s4lex!xH|4dext!#;>F1!~m{4ItSt01K!#C<B1!#4>}Ou!tP0!#?#53!#CZz6ItStep!#N^s!#3{/loop!w#D2!tP{6x_roo!{%|6s_used!#?W~finish!#Jw15Logic3and!#K:3!sA%2eq!xE}5o_r!#8?|6o_bits!t,~used!vT85False!vq:4True00K!wP<1K!wP;1!#O~;3na!#Ns~!#@}$!t-|!#6>$0C8!t,b:Gap7Strict?!#39%_tbl_ext!t&o8with_tbl!|A:x!|A}6s_huff!}H|s_sym!t+~len!v9~n!#?L}6s_cu!#a`s!t,/drop!wA~low!t+~mi!xG|7s!#`[%!||78eq_ind_rK!#6j<!#Ne=ge!#SM{8it_model!#`{<list!#`{=4prod!#5mpLdecode_dynamic_tables_s!sC$K!tWA!#d>tits9read!#=?v;DeflateSpec?!t3$cl_lengths!y`23Nat3add!#T_;4and!y>s4Huff?valid!te'_b!#;Hobuild_accepts_!{N}CT_CODES!x/~<!x/$!x+45Lists7ListDef6firstn!sE;5skipn!~i+5!~h$8PeanoNa!xr%le!#ZS<6!tL%!|2=bool01!#4S76!#4S$!sB89False_ind!t%B2!v~~E!~u8".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* The list->zarr seam (ONCE), the t0-independence chain, the guard.   *)

Definition lens_of_list (l : list nat) : zarr := zlens l.

(** Replace a state's table, keeping every other field. *)
Definition with_tbl (st : ItSt) (t : ztbl) : ItSt :=
  {| s_huff := s_huff st; s_sym := s_sym st; s_len := s_len st;
     s_next := s_next st; s_curr := s_curr st; s_drop := s_drop st;
     s_low := s_low st; s_used := s_used st; s_min := s_min st;
     s_count := s_count st; s_tbl := t |}.

(** One trip's control flow and non-table fields ignore the table. *)
Lemma it_step_tbl_ext : forall c st t',
  match it_step c st with
  | ItCont r => exists u, it_step c (with_tbl st t') = ItCont (with_tbl r u)
  | ItBreak r => exists u, it_step c (with_tbl st t') = ItBreak (with_tbl r u)
  | ItOverflow _ => exists u, it_step c (with_tbl st t') = ItOverflow u
  end.
Proof.
  intros c st t'.
  destruct st as [h sy l n cu d lo u m cnt tb].
  unfold it_step, with_tbl; cbn
    [s_huff s_sym s_len s_next s_curr s_drop s_low s_used s_min s_count
     s_tbl].
  cbv zeta.
  destruct (Z.eqb _ 0); cbn [andb].
  - destruct (Z.eqb l (x_max c)); cbn [andb].
    + eexists; reflexivity.
    + destruct (Z.ltb (x_root c) _ && negb (Z.eqb _ lo))%bool.
      * destruct (it_enough _ _); eexists; reflexivity.
      * eexists; reflexivity.
  - destruct (Z.eqb l (x_max c)); cbn [andb];
      (destruct (Z.ltb (x_root c) _ && negb (Z.eqb _ lo))%bool;
       [ destruct (it_enough _ _); eexists; reflexivity
       | eexists; reflexivity ]).
Qed.

Lemma it_loop_tbl_ext : forall n c st t',
  match it_loop n c st, it_loop n c (with_tbl st t') with
  | Some (ItBreak a), Some (ItBreak b) =>
      s_used b = s_used a /\ exists u, b = with_tbl a u
  | Some (ItOverflow _), Some (ItOverflow _) => True
  | Some (ItCont _), Some (ItCont _) => True
  | None, None => True
  | _, _ => False
  end.
Proof.
  induction n as [|n IH]; intros c st t'; cbn [it_loop]; [exact I|].
  pose proof (it_step_tbl_ext c st t') as HS.
  destruct (it_step c st) as [r|r|t] eqn:E.
  - destruct HS as [u ->]. exact (IH c r u).
  - destruct HS as [u ->].
    split; [reflexivity | exists u; reflexivity].
  - destruct HS as [u ->]. exact I.
Qed.

(** THE BRIDGE: acceptance (and bits/used) ignore the initial table, so
    the guard's [tnone] run decides the machine's real call. *)
Lemma it_model_tbl_ext : forall ty lens codes root0 t0 t1,
  match it_model ty lens codes root0 t0, it_model ty lens codes root0 t1
  with
  | Some o, Some o' => o_ret o' = o_ret o /\ o_bits o' = o_bits o
                       /\ o_used o' = o_used o
  | None, None => True
  | _, _ => False
  end.
Proof.
  ltac2:(KReplay.run1z (kr_t_Gap7Strict ()) [] "#%`ap%1p%2p%3p%4p%5p'2g0000S10g000NS11Q10Q!s4$1gS12Q12g003@S13g003]S14g005@S15Q!s%Lg005_O1!s$=S16O1S17g006>S18g007^S19g009?S1:f3O1g009_S1;f4g00:=S1<O4S1=O3Q1;O2S1>g00;WS1?Q1?g00<7S1@g00<YS1Ap-0g00>9S1BQ1@Q1AO1Q1?Q1Bf0g00?YS1Cg00A9S1DQ1Df3Q1;g00BRg00CnS1Eg00DLS1FQ!s%1g00E1S1G!u9%HO1S1IO1S1J!s7%KO1Q1EQ1GO1Q1;O3S1LO3!s8,LO3O1S1M!t`$0Q1Bg00EVS1NQ17!sL,!s-'9Q1:f5!sp$f6Q!us%OO4S1P!u@%g00G7S1Qf8f0Q14!sj$8!s]&6!s]%7!s]&RO3S1SO3S1Tg00H]S1U!sj+J=S1Vf8g00K_S1W!tN,?!y'%L?S1X!s4%Q1XQ1Sf5O2!s,$n010!s#$2!yg%Yg00L\S1Z!xr$7O1S1[!su,SQ1RO4S1\O2Q1\Q1Y!se-101S1]O2S1^O2S1_g00N?S1`g00O_S1ag00Q?S1bf8f6f7Q1]Q1Sg00R_S1cQ1^!t3'O2g00S<S1dQ11Q11g00SYS1e!v0/g00U9S1fQ16!tj,Rg00VYQ1<!x+2gO4Q1<O5O3S1h!uz$1Q13!vK$X2S1iO2S1jg00YRS1k!sF1[0S1lO2S1mg00\QS1nQ1h!vP1!s401!se'jg00]oS1o!s7'mg00_LS1p!sgG0Q1jQ!z}$`iS1q!zt$K!}%'r!sI'mQ1;!ua$!{=%!sM%!{;&sO1S1t!s2%u!t>>0O:S1vg00aNS1w!sw$;!xG$;!wf$!t-%q!s%~!u#'xO1S1yO1!s$[S1z!yZ$\Q1Rf4O;O2!vv1!w+3Ui201xi213lftn1011!v,$211121!w[3g00bmS1{Q1Ag00cOS1|g00doS1}!u7$f4Q1;f3O4S1~O2Q!sO$Q1|!v^'!~o'!we+20f0O4O2S21!sS-E!sr1O2Q1@g00eMS22!#5U&g00fnS23!}S$:f7O1O1f1f0O3Q!sK,f0g00hNS24!#61%!t^,g00i0S25!#7@%jOS26f0!s2$knS27f0O1!th%8!th58Q1;!u/%i221ii233st0i243st'i251tn0112200031012!s'$410125Q!tZ&!w0/0!sQ$S29i261ci272s!sg%0000400!s_$0020126127!uT%p-0Q!#8\31Q!#75,Q!#709RO4!sU%Q1Qf9!#6l47!#3b$8!#6l$2:O3S2;O3S2<Q!#6g&Q1Vf9Q!#6]2Q!#6X-2;f6O2!s,$!#6X12=Q1ZQ!#6K,2;Q2:O4S2>O2Q2>Q2=!#6K12?O2S2@O2S2AQ1`Q1aQ1bf9f7f8Q2?Q2;Q1cQ2@!#67+Q!#62&Q!#6,$!uI,!#6$/2:Q!#5k-2B!#5K+9Q1iO2S2CQ!#5a-9Q1lO2S2DQ1nQ2B!#5WE2CQ!#5R'2DQ1p!s]G0!s]$!#56&2D!|N$!#4lB2EQ!#4g'2>!s+$?!s5$zQ2@!vu$:!~nES2FQ1U!~eC!{x-!~V&5!}b+S2GQ!~+7!sH/HQ1@!}]-Q!}}+8!}}:!|D'Q!}D79!}D+!}+XI!|y>g00mPS2Jg00mkS2K!#?&$nES2Lf0O1Q2Lf1O1O3Q2JQ!sD'ocS2M!sD%M!sD'!sA%11BS2N!sA%N!sA%O2O2S2Og012aS2Pi282o'!tt2800!~Q>0Q1CQ!#C}$2!x]$!#C&2S2QO1!~s-!#BN%Q1T!~,-_!|e'vQ!#;D8!#9K,3!#9KE!yXU4Q1;f2O4S2RO2Q!#8^;2O4O2Q29!#5v>2Pg013>S2S!x^5i291o!tl2901f0g013ZS2T!ws%!uy%O3S2U!xJ+!#6H2O3S2V!sA&20Q20O3S2WO2g0145S2X!sm%O2S2YQ2TQ2VQ2WQ!s=&!#4W&S2Z!s9&20O2O4O4!t=,2L!#<%120!xW&1!xW:[O4S2\!zV$!sa52QO4S2]!zm0Q2MQ!sW%MQ!sA'!s>%N!s>&N!s>&O2O2eQ!#IR>4!#6b$5!#9,%^O4S2_!z6%!z>,!{,7!zX&f0!zK&!#9^-!#8>'!#54F5!zWX!#4{94!z#%!#4x:!sE&I!#=>S!ud'1!#<r+:!#<r48!vk%9!vk&`O3S2aO3!#<o/:!#<oAaf7O2!s,$!#<o2b!#<o2aQ2`O4S2cO2Q2cQ2b!#<o2dO2S2eO2S2f!#<o+:f8f9Q2dQ2aQ1cQ2e!{>,!#<o2!uF,!#<o0`!#<o0g!#<Y+:!#<o%h!#<o/:!#<o%iQ1nQ2g!#<oFh!#<o,iQ1p!s]G0!s]$!#<o'iQ!#<oE!z^-c!s+$d!z^'e!vr$`!z^l6!z^A!sE-!#<U99!#HK$j!#<XR:!#<X^!#7X?OQ2P!#;=J!#36+!#@;9Q!#?i$2H!}VB2PQ!#8q6!#8l6!xu$<!x~$?Q!#<{?!}W-;!}WA!~Q29!|1%:!~Q&kO3S2lf8O2Q2lf8!}y3m!}y3lQ2kO4S2nO2Q2nQ2m!}y3oO2S2pO2S2q!}y,;f9f:Q2oQ2l!}y$p!}y=!tn,!}y1k!}y1r!}c,;!}y&s!}y0;!}y&t!}y$r!}yGs!}y-t!}y$r!}yGs!}y-t!}yGS2u!}|-n!s+$o!}|'p!vu$kf7!}|E!}g38Q1;f7!}g<!sE'S2v!}j=;!#GAV<!#GA`w!#Q<[!{l-<!{lP:!y|%;!{l&xO3S2yf9O2Q2yf9!{l3z!{l3yQ2xO4S2{O2Q2{Q2z!{l3|O2S2}O2!{i,<f:f;Q2|Q2y!{i$}!{i=!tk,!{i1x!{i1~!{S,<!{i%30!{i0<!{i%31!{i$~!{iF30!{i,31!{i$!s]E0!s]$!{i'31!{iH32!{i-{!s+$|!{i'}!vr$x!{i%S33!{lQ9!{l+S34!{o8!sH/5!{o;<!{oW=!{o`36!#:[k!#8u2!#73'!#4%F6!#4%Y6!#4%@6O4S37O2Q!~OA!#;uN!#M^+!tV%!s-'O3S38!#KE'f7f7O3S39Q2UO2!#M2&!sP&2S3:Q2TQ!sD$!sB%!#FO$Y!#M=7!uf&7Q1;f5O4S3;!#Lv+!sB/!uc$<!#Lt3!sU%MQ!sA'!#Lt&!s>%N!s>&!#Lt$2f!x'$!#>GA!xD$!|\G8!xD5!|K:8!x6<!sE-!zkA!#7\?!#5i&=f;f<!#7RD;!#5e$<!#7R$3=O3S3>f:O2Q3>f:!#7R13?!#7R13>Q3=O4S3@O2Q3@Q3?!#7R13AQ3>Q1c!#96-3AO2S3B!#7I<!tb,!#7I/3=!#7I/3C!#73+=!#7I%D!#7I/=!#7I%EQ1nQ3C!#7IFD!#7I,EQ1p!s]G0!s]$!#7I'EQ!#K/O3@!s+$A!yh&3B!vf$=!yhI:!yhA!sE-!#7/9=!#7/V>Q!#Ja~!#JaJ!}Z,!#:c2Q!#:9$35!|VB!#5cRV!#5K+8f8O3S3F!#5K%ZQ2TQ!s4$!#5;%8!#5;837!#5#$2v!#4k4!sA$M!sA+!#4k'!s>$N!s>&!#4k%jg014OQ32g014n!ycE9O;g016NS3G!#aR,!~%0!~v2<!}:%=!~v&HO3S3IQ3HO4S3J!sd$!#3`33If;O2!s,$!#3>2KQ3JO2Q3JQ3K!#3$2L!t{&!#3$-L!sS&Hf9O;Q3Gg017mf3f2f1f:O4!{4%p-0Q23!s<%!z}$p-0f0!sB05f4g019IS3Mf3f<O2S3NO3S3O!sT+2S!xu$Pi2:2i0i2;3st1!yK$:!{=';!s'+5S3P!z`5:0!tC-!t%/P!xO-6!#gY$6f2O1O3g01:^S3QQ12Q12Q2KQ3Gf1Q!tt$0O2O3i2<1upB012<O2O2!to$=1b!tg1!s'$=!tg&R!tgQPQ2Si2>2t0!sz6!s'$>S3S!sz8i2?1a!~X6?!tX$!wb3Q3M!w{$2O3!}#J200Q2XQ!zi$g01;8!zqJ>!zq%?!zq&TO3S3UQ3TO4S3V!zq:Uf=O2!s,$!zq3WQ3VO2Q3VQ3W!zq3X!zq6X!sS&Tf<O;S3YO1g01<WQ!s0&>5!s0'?S!s0'A2!s0'BQ!s0'D0!s0$Q26!s8'EN!s0'Fl!s0$f;O;O!yK02f;O2O3S3ZeQ3Zg01HLQ3GQ3N!vc$!wV-6f5f4O3S3[!|=88f7f!sn$\Q!{OE\Q!z2E\Q!yZ:!yUI6f5!#:8$!yNK!|@$2f1f2f0O6!~i3f3!#3,97f6!v5%]!unF]!unF]!una5f4f!|>Q3[!sg%O1!s-%!su+f0!uh8:f9!#I,$^!uhF^!uhF^!uha8f7f5!uhP!#>R+@!#@H-1!#@U8!#@R+;Q25f:!#72$0O1Q!$+U+!#@w4D!#@wDS3_!#@z<!ts:Q3^!ttH;!tt7S3`!tw5E!tw+S3a!tz>b!tz>!#B[D!u:023f9f8f6O3Q!uy@!#BCJ0i2@2HLpB112@!zt$!s%%!zz5;f:!#B\$c!zzFc!zzFc!zzX!v3%!z91!x6&3`Q!wM>!vp><f;f9!#HY:!y42=!{&IG!#H{^!y'S3c!u1H<!{?9d!u45F!{?-e!u7X!z=K!z7+3GQ3cQ!#6L;!z1>!#4>\?!x:II!x:_S3f!v+;!}'23PQ!{FA!u42@!u4IJ!#6LFg!trD3GQ2Sg01HjS3hQ2SepB012@S3i!s/$=!tV$3G!#Fd&Pf!#T'+0Q2P!sU+j!sU,S3kQ12Q3ji2A2tb!s?$A!s?%l!tz17!s'+5!#?R%!ul$PQ!tY1m!u6%901!#@%,2129!sG$?!tq'!y~?!s-+!#Jd74O1O3Q!#J_65!#J_$!#JZ/!#JU;!{1B3f!#Qt-!tJ%L!xf,>!tZ+Q27!ta$4S3n!#R82!s]%MQ!s@'!#R7%!s=%N!s=&!tw'!}M18!zY4!v4A5!v4<6!v43S3o!v7@!uz,g!uz@!{b&6!uz%6!uz%pO1S3q!u}:!sC$r!v$7!s@$s!v'G3k!yU$o!u{01!tY+!u{52Q3Mf7!u{1!sc$!$51-!#ab4!s/%3!#Mw%L!#Mw$MQ1<Q18O5Q1;O2!sK@!$I^$xO1O1S3t!sX&S3u!s[Cq!$O'&!$JA$3v!s,%w!sh+x!tEE!s['y!s[+z!tEFs!s[%{!s[+|!s[CtO1S3}!sV+~!t3FH!t3$40!s['41!s[CIO1S42!sV+3!sVCxO1S44!sV+5!sVB3vO1S46!sV+7!t-CsO1S4!xq'S49!sVCHO1S4:!sV+;!vCF!xi%4<!s[+=!s[?2!vk,>!t'CGO1!sS+!$97$!s;%!#UY0Q2!#f41Q4<!s73!#j?-100Q48!s736!s734!s732!s730!s723}!s73{!s73y!s73w!s73t!s721!tx2S4@fKO2Q4@fK!s@3A!vo%g01IFS4!#l#'Q4@!sW$!w5&4?!s/'BQ20!sC3>!sC,4<!sC3=!sC-:!sC3;!sC-8!sC39!sC-6!sC37!sC-4!sC35!sC-2!sC33!sC-!uA41!sC,3}!sC2!~]+4BQ3{!sC3|!sC-y!sC3z!sC-w!sC3x!sC-t!sC3u!sC,1EQ1yO1S4C!sK2!{s84C!#7k0!sg&JO1S4D!sgHD!sg'4@Q4D!yO1!s401Q4C!sE@!z`3!sE3w!sEAy!sEA{!sEA}!u0A0!sEA2!sEA4!sEA6!sEA8!sEA:!sEA<!sE@2!uOA!#5m4!sJ4S4EO2Q4EQ4A!s?3FQ4F!#@t+6f2!#@,$7!#Cu&f0!sB,3!sB%8!#@I65Q3Mf:!#@I2T!#@IPO!zs%PQ!#@I>!sK/!#@<+4G!sN@!#?z'4H!sN@!#?m'4I!sN@!#?`'4J!sN@!#?X'4K!sN?!#?K,L!sN@!#?C+M!sN@!#?;+N!sN@!#?3+O!sN@!#?'+P!sN@!#>{+Q!sN@!#>n+R!sN?!#>n,S!yC@!#>n1T!#>n~!#>n~!#>nsUfNO2Q4UfN!s@3V!vo&!#>i-U!sR$!s?'T!sH,20!sC3S!sC,4<!sC3R!sC-:!sC3Q!sC-8!sC3P!sC-6!sC3O!sC-4!sC3N!sC-2!sC3M!sC-!uA4L!sC,3}!sC3K!sC-{!sC3J!sC-y!sC3I!sC-w!sC3H!sC-t!sC3G!t|-C!sC2!|^9!#>a44D!s_H!#>Y+U!#>Y~!#>Y~!#>Y~!#>Y~!#>Y~!#>YMWO2Q4WQ4V!s?3XQ4XO3S4Y!#>@+5!#>@$:O1O3S4ZO2Q!$d`$4YQ4!$dM&4XO2f1O4O4i2B2_HpB012Bi2C2H!$%b$Cf1f0O2n20!t?%1012!tH&!$>j3!#Z\-1!#Z\$1O1O4S4[O1S4\Q!#Z_2Q!s?%]Q!#Z[/!s<&^Q!#ZW&!#a:%!#bj,12!#bj&!#@='!$$O&;!t1-fK!#Ag-1;!#Ac1!vb&1!uA6!#e6-!u8$_O1S4`!u86!s?$a!u83!s<$b!u88Af0!xT$12201!#d1&1!s'&!#d1-3j!#cyE12!#jy@S!#bn[!uy&HQ!$^5$S4c!#be:!s@'!ut&!#_c&!s=%!#_`50!#be63S!#aWF!w^/6O4S4dO1S4e!tf:!sC$f!ti7!s@$g!tlG!#aN$!z+3!#@?'!tH/4FfK!#Hm21;!z+?4\Q!u314]Q!u#-4^Q!ts'!{j9S!$;K2JfJO3S4h!$;K-!s4$!$;K%J!$;K54`!tS3a!tS0b!tS8!{,fi2D2ta!sQ$D!st21!st<]!#lN=!#oM8Q!#sN;!#}S@!#r7G2!#r7B3dQ!#ve?!#qQD3m!xd-3kQ!#pOH3i!w='0!w=2!wU41!s>%f0O!s0%@i2E1H!s1$E!s7'F3ST!sD%Fi2G3ST!ss%Gi2H1C!s1$Hi2I1N!s1$!$gE$=01!#:<$!s:$=!s:7!t~$1!}L%TQ!$Qy-4f4O3S4i!{/%!$Qi$!s4$!{/&4!$CT82R!#32%~!#4[2!sA&M!sA+!~q&!s>&N!s>&!{M$i2J1z!vE2J!vE'!u>7!yy-!$G51Q1>Q1CQ2[O1S4j!sB$!%2c>=O4S4k!sa'Qf6!$tr-2^O3S4lO3S4m!$aB/6!$aB@4lf3O2!s,$!#>u,000S4n!$=V14lQ2^O4S4oO2Q4oQ4n!#?O2pO2S4qO2S4r!$R8+6f4f5Q4pQ4lQ1cQ4q!#5u'!$PX3!$zn+!$`{0^!$PX/4s!u5$1Q13f6!$PX$4t!$PX/6!$PX$4uQ1nQ4s!uO1!s40!$PX&4t!$PX+4uQ1p!s]G0!s]$!$PX&4uQ!$PXES4!%'u,4o!s+$p!s5$zQ4qQ4oQ2^f2!%'uw2!#@?%!$Q49!sE-!$/O2!$Q4%5!$Q4V6Q!$%{^4!$j-XQ13!z,$;O2Q!|h/2_!|M,7!$~A/OO3S4x!$~,17!|JBxf4O2!s,$!|J3y!|J3xQ1OO4S4zO2Q4zQ4y!|J3{O2S4|!$jD-7f5f6Q4{!sc$cQ4|!|G=!%Nc+!%Ju0O!|G1}!|1,7!|G&~!|G07!|G%50!|G$}!|GG~!|G,50!|G$}!|GG~!|G,50!|GG!|D-z!s+${!|D'|!s8$O!|Dz3!|DA3!|DD6!|DW7Q!$ZR~!$ZRN!#:C%!%4t$!wp%!%VQ4!|p,!#:?'!#9}-!#8]'!#5SF1!#5S|0!#5S@!sE%4!$kXhe!vq+g01IcS51!$LB$f2f1O!$-o,51!$OM$f3!s>$!wfD!sn-0O5!t^G012900ei2K2t1pB012K!s+$>i2L5root!$NF$Li2M5codes!s5$Mi2N4len!s4%Ni2O2ty!s2$Oo").
Qed.

(** THE GUARD: the machine's own builder accepts the decoded list. *)
Definition build_accepts_b (ty : Z) (l : list nat) (root0 : Z) : bool :=
  match it_model ty (lens_of_list l) (Z.of_nat (length l)) root0 tnone
  with
  | Some o => (o_ret o =? 0)%Z
  | None => false
  end.

(* ------------------------------------------------------------------ *)
(* The strict chain: lax text + guards.                                *)

Definition decode_dynamic_tables_strict (bits : list bool)
  : option (list nat * list nat * list bool) :=
  match read_bits 5%nat bits with
  | None => None
  | Some (hlit, r1) =>
      match read_bits 5%nat r1 with
      | None => None
      | Some (hdist, r2) =>
          match read_bits 4%nat r2 with
          | None => None
          | Some (hclen, r3) =>
              let nlit := (Z.to_nat hlit + 257)%nat in
              let ndist := (Z.to_nat hdist + 1)%nat in
              let ncl := (Z.to_nat hclen + 4)%nat in
              match read_cl_lengths ncl r3 with
              | None => None
              | Some (cl, r4) =>
                  if valid_lengths_b cl 7%nat
                     && build_accepts_b CT_CODES cl 7 then
                    match read_lengths cl (nlit + ndist)%nat r4 with
                    | None => None
                    | Some (ls, r5) =>
                        let lit := firstn nlit ls in
                        let dst := skipn nlit ls in
                        if valid_lengths_b lit 15%nat
                           && valid_lengths_b dst 15%nat
                           && (length lit <=? 286)%nat
                           && (length dst <=? 30)%nat
                           && build_accepts_b CT_LENS lit 9
                           && build_accepts_b CT_DISTS dst 6
                        then Some (lit, dst, r5)
                        else None
                    end
                  else None
              end
          end
      end
  end.

Definition dec_blk_strict (bits : list bool) (acc : list Z)
  : option (bool * list Z * list bool) :=
  match read_bits 1%nat bits with
  | None => None
  | Some (bfinal, r1) =>
      match read_bits 2%nat r1 with
      | None => None
      | Some (btype, r2) =>
          let fin := Z.eqb bfinal 1 in
          if Z.eqb btype 0 then
            match decode_stored r2 with
            | None => None
            | Some (payload, r3) => Some (fin, acc ++ payload, r3)
            end
          else if Z.eqb btype 1 then
            match decode_symbols fixed_lit_lengths fixed_dist_lengths r2 with
            | None => None
            | Some (syms, r3) =>
                match resolve_lz syms acc with
                | None => None
                | Some out => Some (fin, out, r3)
                end
            end
          else if Z.eqb btype 2 then
            match decode_dynamic_tables_strict r2 with
            | None => None
            | Some (lit, dst, r3) =>
                match decode_symbols lit dst r3 with
                | None => None
                | Some (syms, r4) =>
                    match resolve_lz syms acc with
                    | None => None
                    | Some out => Some (fin, out, r4)
                    end
                end
            end
          else None
      end
  end.

Fixpoint dec_stream_strict_fuel (fuel : nat) (bits : list bool)
                                (acc : list Z)
  : option (list Z * list bool) :=
  match fuel with
  | O => None
  | S f =>
      match dec_blk_strict bits acc with
      | None => None
      | Some (fin, acc', rem) =>
          if fin then Some (acc', rem) else dec_stream_strict_fuel f rem acc'
      end
  end.

Definition dec_stream_from_strict (bits : list bool) (acc : list Z)
  : option (list Z * list bool) :=
  dec_stream_strict_fuel (S (length bits)) bits acc.

(* ------------------------------------------------------------------ *)
(* Weakening: strict success is lax success at the same value.         *)

Lemma decode_dynamic_tables_strict_weaken : forall bits lit dst rem,
  decode_dynamic_tables_strict bits = Some (lit, dst, rem) ->
  decode_dynamic_tables bits = Some (lit, dst, rem).
Proof.
  ltac2:(KReplay.run1z (kr_t_Gap7Strict ()) [] "#%`Zp%1p%2p%3p%4p'2g01KDS10g00;WS11O1Q10g014OS12!s3$Q!s-+1O1g00mkS13g00<7S14g01KdS15Q15!sQ02O1O2S16!s^'O2S17O1S18g01LDf3!sq$bmS19Q17g01MmS1:Q!sW,Q1:!sw3f2f1O4f0O4O2O3g01NMS1;g005@S1<Q!s%-g005_S1=O1!s$%S1>O1S1?f4O2Q14Q15g0000S1@!tn/AO1S1B!sF$AQ13Q18!s2'8f0!uW$!sU+!s9&!sD&Q1;Q1?f0O2S1C!sOD>!sO%D!sO;5!w:3O2S1EQ!vX$OkS1Fg01QVS1Gg009?S1Hf!se$>O2!t#%I!si6!t+&1!sl%QmS1Jg01RKS1Kf1!vU'?!vI%LO2S1Mg01SoS1Ng01UKS1Of1g00CnS1Pg00`iS1QQ1Qg00E1S1R!w+'SO3O2S1T!u>$!u%&VlS1Uf1Q1G!s%$Hf:O1Q!wu1!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%+L!#47&!#4?+V!s93!sG3W!sGA!s$~!s$~!s$~!s$~!s$_S1XO2!#5P%7!#5P%=!#7z$YO2f0O3S1Z!#7X@Q1J!s%1Kg01XTS1[Q1!t%'=O1Q1XO2S1\f1O3S1]Q1VO2!sR%Y3S1^!sR$!sC&_!sC$O2S1`g01YQS1ag01Z1S1b!sM$]O2!{HR!s%MX!vRE!s$;S1cO2O2Q1aQ!tw&_O2Q1W!s;%Ng00X2S1dQ1]Q1P!#:=$DLS1eQ1eQ!#:C&O1S1fO3!sW'[0S1gQ1_!sW$eQ1Q!sO+S1h!sM%9Q17Q!#@&B!tB$_!#@+&S1ig00hNQ!#A&$jn010!s#$20100i201pi212lsi222r5n2001120000121!s%$2Q1ji231xn10112300021!sJ%Q!sv542cli252r4!sq34125Q1j!sl5i265hcleni272r3!s^36127!s^:85hdisti292r2!s^38129!s^8S1ki2:4hliti2;2r1!s`3:12;S1l!sc8!wKJf5f4O4f3!wI%mO3!#CL21!#B{@!#CBA!#C8;E!sE$!#BVAQ1M!sS-!~QD`Q1i!xX4!y?:!y:F!y-L!xwL!xhNn!xZ7!xW`6f5O4f4!xW%oO3i2<1HpB112<f0!wv$!wp1!xu%l!t,K7f6O4f5!#K/$!sd'!xj31Q!uO;!t3I8f7O4f6!t3%!u2,!u+4k!swK:f9O4f8!u+';Q1?f1O2Q!#LBY!{Uc!#I|+Q!#Iw'\Q!#;<&!#;9RQ!#;4-@O!#;4&p!#:o$q!#;4&Q!#;/%!s>&r!#;/%!#9%,qO2Q!#9>3r!#9>-Q1dQ1qQ!#8u'Q1gQ1rQ!#8^QqQ1r!#8^&!~#~!~#~!~#3!zFK=f<O4f;!}S%s!#7+S!#6en!#Q//>!yL&!zB+S1t!zEF!z91A!z9+u!yy%v!z93!s>&w!#BB'x!yJLvQ1w!#?&+y!yM~!yM~!yM[>f=O4f<!ur%z!#5i-!#7u9!#4k~!#4k-t!#4ZNx!#3\,v!#3q6w!#3q3v!#3q1w!#3q'!xp~!xp|!x[I?f>O4f=!#<PC!~t~!~t&?O!~t4{!~tTB!sk&S1|!~\%}!~t3!s>&~!~t'2!{~KQ1}Q1~!~t+21!y&~!y&~!y&F@f?O4f>!#AGC!~Cx{!~CN20!~--}!~C7~!~C4}!~C2~!~C'!x?~!x?g!x'KBfAO4f@!#ES,>!#ESX!#E4]|!#h01=O1O2!#EEeEO!~<&22!}|$23!~<2!s>'4!#EE323!y5624!y5323!y5124!#EEQ23Q24!#EE~!#EEk!ygKEfDO4fC!#5K$5!#DtM!#8_bC!x\&!s5&;!yc5S26!#8pSF!yZ+7!yB%8!yZ3!s>&9!#8p':!xkL8Q29!#8p+;!xn~!xn~!xn2FfEO4fD!uI%<!#D=[!#3UT!xKH!#8Y':!~5-8!~J79!~J48!~J29!#8Y'!x$~!x$S!wkIGfFO4fE!#CMF!}McDO!}M0<O!}M6=!}MTG!s|&S2>!}5%?!}M3!s>&@!}M+A!}ML?Q2@!}M,B!xK~!xKxHfGO4fF!#BnF!|tV=!|tOA!|_-?!|t7@!|t4?!|t2@!|t+!wO~!wO=!w;KJfIO4fH!|`'F!zf&!sI$>O2!#B2$4Q1EO1S2C!vn'!wO0!#B:%!wNI!|s'2>!#L~-!#AsmJO!|p'D!|X%E!|p3!s>&F!#As4E!xY7F!xY4E!xY2F!#AsREQ2F!#As~!#AsB!y3KMfLO4fK!#3V$G!#AJ/E!#AJ+!#6\VHO!#6\/@!xs5S2H!#6\SK!xj+I!xR%J!xj3!s>&K!#6\'L!w{LJQ2K!#6\+M!w~~!w~dNfMO4fL!tx%N!#6K-E!vr8!#<6'!}zI!w`H!#6J'L!|Z-J!|o7K!|o4J!|o2K!#6J'!w=~!w=&!w$IOfNO4fM!#?o3!v251!{rDIO!{r0AO!{r6O!{rTL!s|&S2P!{Z%Q!{r3!s>&R!{r+S!{rLQQ2R!{r,T!w[~!w[OPfOO4fN!#?#2!{T9!{<5O!{<OS!{#-Q!{<7R!{<4Q!{<2R!{<+!v_o!vKKRfQO4fP!{$'Kf2Q1LO2Q11g0145Q11f0O2S2U!vO$1Q1Kf3!sH$!#=8$1!s=,5!s=-!vz/Jf1!ua$Of6Q1SO3S2!z>$!{k-6!{k,N!{k1F!{k25!#>TaQ!{t+W!{\%X!{t3!s>&Y!#>T4X!xM7Y!xM4X!xM2Y!#>TRXQ2Y!#>Tu!y#KWfVO4fU!~1%Z!x;1f!w~17!w~,O!w~1G!w~26O3S2[!#4kSR!wu+!$8P$2]!wu3!s>&^!#4k'_!w-L]Q2^!#4k+`!w1~!w1;XfWO4fV!tO%a!#4Z&i2=2Ev!s2$=f!|n-4!|n$S2bg01ZQS2c!|w4Q2c!|x&5!|x&d!|x25!wx,M!wx1E!wx24!|xbP!x%+e!wi%f!x%3!s>&g!|x5f!|x7g!|x4f!|x2g!|xSfQ2g!|xeS2h!xp\VfUO4fT!xp%iO3Q2V!v|$!#:=/f!#\A-Uf8Q1GQ2e!w-&H!w~27O3S2j!x%`S!x%+k!wi%l!x%3!s>&m!x%5l!x%7m!x%4l!x%2m!x%SlQ2m!#5{~!#5{AYfXO4fW!w~%n!#M$3Q1Uf9!wm$W!vr&I!wm28!|mH!w^1T!w^+o!wF%p!w^3!s>&q!w^+!vlJpQ2q!vlg!v[IZfYO4fX!v[%rO3S2s!#C++!vf1!#9&G!#Bk'_!z2-]!zG7^!zG4]!zG2^!#Bk'!#8_^2aO3Q2jQ!#Xx[!}V@U!xv+t!x^%u!xv3!s>&v!}V5u!v57v!v54u!v52v!}VSuQ2v!yh~!yh2[fZO4fY!yh%w!#WGU!w&4V!w&+x!vj%y!w&3!s>&z!#?`'{!v;LyQ2z!#?`+|!v>~!v>&\f[O4fZ!t>%}!#U_h!}//{!yc-y!yx7z!yx4y!yx2z!}/+!v-K!uqI]f\O4f[O!#TPM!x{4W!x{+~!xc$30!x{3!s>&1!x{'3!|8L30Q3!$m5'S33!usp^f]O4f\O!#RhM!xE-3!x0-30!xE631!xE330!xE131!xE'!uP6!u<K`f_O4f^!x1'!wb1X!wb&f!sB$!w\$1Q!#Qd,!sS0Y!sS'3!sS&!#Q{2!sT0[!xe'34f5O3S35!sZ-!vR:!#RL$!$6='!sn$\!sn+6f6O3S37!sn$S38!vk/!tH%!sI'9!w577!w549!w527!#7NQ39Q37!$PB&!wg\efdO4fc!{$%:!#UV42!v03]!v0+;f7O3S3<!v0&=!u1M!vN&!sg$Q3<!$QJ&S3>!u>\ffeO4fd!sm%?!#NN+>3Ev1!s3$>f!yB:Z!yp'4!yp&S3@Q!#Na6!#66/c!v7,!yz'A!sd&B!xh05!x}&S3C!s>0A!y$&S3D!y',5!y'$S3E!y-,A!y-$S3F!y1N5Q3A!$WT'3G!vt\dfcO4fb!sm%HO3Q38!}Z03=!}<5!yB-_!yB+If9O3S3J!}<Df1!|e3!sq%`!sq+Kf:O3S3L!vu+M!vu/!wX&!sK&N!}+4L!}+2N!}+SLQ3NO4f9!}+`ifhO4fg!vv%O!#Uc6f2!|]S!vF%a!vF+Pf;O3S3Q!v1'!s6&RO4f:!tG%S!u6\jfiO4fh!sm%T!||,?3Ev2!s3$?f!y&:^!to&!#M]$!|>$U!||A2c!#6h3!ye&V!xr+W!|i0J!|i+X!xh,V!|i&Y!xk,J!|i&Z!xnNVQ3J!$^2&S3[!va\hfgO4ff!sm%\O3Q3M!ur$!#=j8f0!{I3!vl%b!x]+]f<O3S3!#M=&S3_!uq+!vS&!sH&`!{h2^!{hS`Q3^!$Yd&!uu\kfjO4fi!uu%a!{h7Q2!xH$b!{lWc!v5+cf=O3S3d!{l'!s6&e!$UN'3f!u:\lfkO4fj!sm%gO3S3h!#Rk2!{31!{0/3!#mt&S3i!zc,!#mw$S3j!wf,!#mz$S3kO2Q!}i73TO3Q3_!yS;f0!xt0!v>%d!v>+lf>O3S3m!tF&n!tF+!vN&!sF&o!y;SmQ3o!$Su&!w#\mflO4fk!w#%p!y;2!y0Ye!up+qf?O3!u]'!s3$S3r!$Ot&S3s!u+\nfmO4fl!sm%tO3S3u!y,>!#fv%dQ3d!wJ&v!xj,e!xj&wO2Q!zg73gO3Q3n!xj8!xg&g!#36/f!uu+xf@O3S3y!t0&zO!#CDR!sg$Q3yO4f?!xT`ofnO4fm!vN%{!xThg!u]+|fA!xT,!s3$!$PB&S3}!u%\pfoO4fn!sm%~O3S40!xQ;!xN&gQ3!$l>$S41O2Q!yu73tO3Q3z!x;5f0!uzWh!uz'42fB!uz+!s3%O4fA!wz`qfpO4fo!uw$43!wzhi!t~+4fC!t~,!s3$O4fB!t~`rfqO4fpO4O2O3S45!wt23}Q3~O3f0pB012<!uD'j!s<$g01[1S46!s9&1!#]3$7p-0f0g012aS47g013>i2@1o!#[0$@0002!tw&i2A1e!t#$AS48g01HjS49Q43f0O6Q!sb$[MS4:Q45f0O2i2B2H0pB212B!t]%i2C1bn0112C01!un$1f1O1!sI$C!u$1!z4&g01[lS4;Q!z'A!uJ+48Q49Q3{!t`&Q4:Q40f0O2!tU/!tPPQ1JQ4;Q3vO2Q!#4m@!tS3p!tS-3u!tSd!tV&iO2Q3jO2Q!#<6@!t[3a!t[/h!t[Q!s+$?!ta$1Q3UQ4;!#Fc=4;Q3WO2Q3XO2Q3YO2Q3ZO2Q!#E763\!tw6O!tw-!#4044;!uk>!uL3!u-%!uR20f2!sL&?!uZ4>!uZ'@!uZA!u]&BO2Q3CO2Q3DO2Q3EO2Q3FO2Q!#Q^63H!ub6:!ub=4;Q3=O2Q!#VH63?!ub:>!ub<>!ub42!s+$1f1!}a%D1l!#`s'1!#`s$D12D!sK$0f0O!#7n'jQ2r!uA52w!uA5jQ2}!tw5!#3]&1!#gg&!z,,@!{b1jQ2aO3S4<!t;4n!t;-2s!{3V=!xW&2b!xW84;Q2dO2Q!#|C62i!ut6Z!#3v-<!wb8=!wb<=!tm45!s+$4!wb%!w]K!#97ILfKO4fJ!#97$!u?4G!x58N!x5W!s+$7!s+$6!y|'E1z!uE3E!uEaDfC!#<B&!uE65!uE8<!uE\9!s+$8!w_9!u@b<f;!#Wx&!u@51s!u@71z!u@\;!s+$:!u@x4f3O4f2!u@:m!u@8o!u@Q!s`%g01\Lf4O1!thK3f2O4f1!th%!#@Y$<i2F3rem!s3$Fi2G3dst!s3$Gi2H3li!s3%Hi2I4bits!s4$Io").
Qed.

Lemma dec_blk_strict_weaken : forall bits acc fin out rem,
  dec_blk_strict bits acc = Some (fin, out, rem) ->
  dec_blk bits acc = Some (fin, out, rem).
Proof.
  intros bits acc fin out rem H.
  unfold dec_blk_strict in H. unfold dec_blk.
  destruct (read_bits 1%nat bits) as [[bfinal r1]|]; [|discriminate].
  destruct (read_bits 2%nat r1) as [[btype r2]|]; [|discriminate].
  destruct (Z.eqb btype 0); [exact H|].
  destruct (Z.eqb btype 1); [exact H|].
  destruct (Z.eqb btype 2); [|exact H].
  destruct (decode_dynamic_tables_strict r2) as [[[lit dst] r3]|] eqn:ED;
    [|discriminate].
  rewrite (decode_dynamic_tables_strict_weaken r2 lit dst r3 ED).
  exact H.
Qed.

Lemma dec_stream_strict_fuel_weaken : forall fuel bits acc out rem,
  dec_stream_strict_fuel fuel bits acc = Some (out, rem) ->
  dec_stream_fuel fuel bits acc = Some (out, rem).
Proof.
  induction fuel as [|f IH]; intros bits acc out rem H;
    cbn [dec_stream_strict_fuel] in H; cbn [dec_stream_fuel];
    [discriminate|].
  destruct (dec_blk_strict bits acc) as [[[fin acc'] r]|] eqn:EB;
    [|discriminate].
  rewrite (dec_blk_strict_weaken bits acc fin acc' r EB).
  destruct fin; [exact H | exact (IH r acc' out rem H)].
Qed.

Lemma dec_stream_from_strict_weaken : forall bits acc out rem,
  dec_stream_from_strict bits acc = Some (out, rem) ->
  dec_stream_from bits acc = Some (out, rem).
Proof.
  intros bits acc out rem H.
  exact (dec_stream_strict_fuel_weaken (S (length bits)) bits acc out rem H).
Qed.

(* ------------------------------------------------------------------ *)
(* Requirement 6 (chair, adopted from the falsifier): the supply-side  *)
(* residue and its bridge FREEZE HERE, in the guard's own packet — a   *)
(* residue spelled downstream of its consumer is premise-band drift,   *)
(* and this round has paid for that class twice.  Both are STATEMENTS  *)
(* (the round's _STMT convention); neither is consumed by the heads.   *)

(** The per-entry cap (MAXBITS).  The sort window is the reason it is
    load-bearing: [it_offs] forms only offs[1..15] (Inftrees :398 seeds
    offs[1] = 0 and fills 2..15), and [it_sort] (:194) writes
    work[offs l] for EVERY nonzero length l — an entry > 15 reads the
    zarr DEFAULT offs = 0 and clobbers the low work slots.  Every
    supplier has the cap for free: CODES lens are 3-bit header reads
    (<= 7), LENS/DISTS lens come off the CL alphabet (<= 15), q5's
    emitted lens carry MAX_BITS/MAX_BL_BITS.  Uniform (not per-arm)
    premise: the CODES arm does not need it (it_enough has no CODES
    disjunct) but every CODES supplier satisfies it, and one premise
    keeps the statement one vocabulary unit. *)
Definition lens_capped (l : list nat) : Prop :=
  forall len, In len l -> (len <= 15)%nat.

(** THE NAMED ENOUGH RESIDUE (the separately-commissioned theorem's
    frozen target; q5's wave may discharge its emitted-lens instances
    instead — same text, restricted quantifier).  The loop from an
    accepted pre-state never overflows the machine's table budget.
    The CT_CODES arm is TRIVIAL by the it_enough CODES exemption
    (Inftrees :106 — no CODES disjunct, identically false) and is kept
    for call-shape uniformity.

    AMENDED r4 (2026-08-21, owner g1 + q6 ruling on g6's falsifier):
    the r3 text (pin , no entry cap) is FALSE — witness
    [1;2;2;47;47] at the LENS arm is kraft-invisible but sort-visible
    (the band capped [length l], never l's ENTRIES).  Machine-checked:
    g6's stmt_falsifier (FalsProbe.v , EnoughFitsDesign.v
    ) + the owner reproduction against the landed name
    (TreeFals.v , tree_stmt_falsifier, PA closed).  Repair =
    the [lens_capped] premise, spelled exactly as g6's
    EnoughFits_capped_STMT so their Tier-A pack re-points by name
    only.  [build_accepts_of_kraft_STMT] below carries its own
    per-arm entry caps (the sort window was never open there); its
    <=1 arm was SEPARATELY falsified and repaired in this same
    revision — kill #6, see its own AMENDED r4 note. *)
Definition EnoughFits_STMT : Prop :=
  forall ty (l : list nat) root0 c st,
    (ty = CT_CODES /\ (length l <= 19)%nat /\ root0 = 7
     \/ ty = CT_LENS /\ (length l <= 286)%nat /\ root0 = 9
     \/ ty = CT_DISTS /\ (length l <= 30)%nat /\ root0 = 6) ->
    lens_capped l ->
    it_pre ty (lens_of_list l) (Z.of_nat (length l)) root0 tnone
      = PreGo c st ->
    forall n t, it_loop n c st <> Some (ItOverflow t).

(** THE CHARACTERIZATION BRIDGE (machine-side; the one new lemma of the
    (c) layering — its body is expected from the landed staged-build
    corpus + GtItTotal's totality; g1 owns the proof, LATER PIECE):
    q5's kraft facts + the residue imply the guard.  The kraft premises
    are spelled EXACTLY as round 2's A2/A3/A4 (q5's citation check is
    GREEN against those shapes, and this bridge is what keeps their
    supply kraft-shaped under the (c) guard).

    AMENDED r4 (2026-08-21, owner g1; caught in the owner's own
    pre-grind enumeration, sixth premise-band kill): the r3 LENS/DISTS
    incomplete arm [forall len, In len l -> len <= 1] spelled zlib's
    "at most one CODE" class (inftrees.c's max==1/left>0 allowance) as
    "all LENGTHS <= 1" — witness [1;1;1]: cnt[1] = 3 over-subscribes,
    it_kraft = None, PreErr, ret -1, while the residue INSTANCE holds
    vacuously (no PreGo).  Machine-checked: TreeFals2.v ,
    bridge_stmt_falsifier, PA closed.  Repair: the arm gains the
    at-most-one-1-entry conjunct (filter spelling, no new imports);
    q5's degenerate supplies (zero or one distance code) satisfy it
    definitionally. *)
Definition build_accepts_of_kraft_STMT : Prop :=
  forall ty (l : list nat) root0,
    (ty = CT_CODES /\ (length l <= 19)%nat /\ root0 = 7
       /\ (kraft_sum l 7 = 2 ^ 7)%nat
       /\ (forall len, In len l -> (len <= 7)%nat)
     \/ ty = CT_LENS /\ (length l <= 286)%nat /\ root0 = 9
       /\ ((kraft_sum l 15 = 2 ^ 15)%nat
           \/ ((forall len, In len l -> (len <= 1)%nat)
               /\ (length (filter (Nat.eqb 1%nat) l) <= 1)%nat))
       /\ (forall len, In len l -> (len <= 15)%nat)
     \/ ty = CT_DISTS /\ (length l <= 30)%nat /\ root0 = 6
       /\ ((kraft_sum l 15 = 2 ^ 15)%nat
           \/ ((forall len, In len l -> (len <= 1)%nat)
               /\ (length (filter (Nat.eqb 1%nat) l) <= 1)%nat))
       /\ (forall len, In len l -> (len <= 15)%nat)) ->
    (* the residue INSTANCE at this l (q6 req-6 pass recommendation:
       the global EnoughFits_STMT composes only for the commission
       route; the instance serves BOTH the universal theorem (trivial
       specialization) and q5's emitted-lens discharges directly) *)
    (forall c st,
        it_pre ty (lens_of_list l) (Z.of_nat (length l)) root0 tnone
          = PreGo c st ->
        forall n t, it_loop n c st <> Some (ItOverflow t)) ->
    build_accepts_b ty l root0 = true.

Set Printing Width 2000.
Print Assumptions it_step_tbl_ext.
Print Assumptions it_loop_tbl_ext.
Print Assumptions it_model_tbl_ext.
Print Assumptions decode_dynamic_tables_strict_weaken.
Print Assumptions dec_blk_strict_weaken.
Print Assumptions dec_stream_strict_fuel_weaken.
Print Assumptions dec_stream_from_strict_weaken.
