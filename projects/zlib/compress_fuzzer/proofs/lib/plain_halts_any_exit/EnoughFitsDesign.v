(** * EnoughFitsDesign — the ENOUGHFITS bridge-lemma STATEMENT PACK
    (g6-bound lane, TL full commission, DESIGN STAGE for a5's fit-check).

    FROZEN TARGET: EnoughFits_STMT, Gap7Strict.v:356-370 at md5
    (g1's packet; restated VERBATIM
    below — this file never mints a respell; the repair finding goes
    back through g1+q6).

    HEADLINE FINDING (machine-checked, [stmt_falsifier] below):
    EnoughFits_STMT as frozen is FALSE.  The band carries no cap on the
    ENTRIES of [l], and uncapped lengths are invisible to it_kraft's
    [1..15] window but NOT to [it_sort]: a length-47 entry writes
    through [offs 47 = 0] (zarr default — it_offs never touches index
    47) into the LOW work slots, clobbering sorted symbols.  Witness
    [1;2;2;47;47] at the LENS band: kraft-complete (the 47s do not
    contribute), PreGo, and trip 0 reads the clobbered work[1] as the
    next length (47), opens a sub-table with curr' = 45, and
    [it_enough] fires: it_loop 2 = Some (ItOverflow _).
    REPAIR CANDIDATE (g1+q6's call, not minted here as frozen): add the
    per-arm entry cap ALREADY PRESENT in build_accepts_of_kraft_STMT's
    own premise band ([forall len, In len l -> (len <= 15)%nat]; the
    CODES arm needs none — it is overflow-immune, proven below).

    TIER-A (fit-check-frozen interfaces): the assembly, the regime
    split, the regime-b arm, the main arm, the CODES arm (PROVEN).
    TIER-B (working machinery, explicitly amendable during the grind):
    the juncture abstraction, the chain accounting, the invariant, the
    step/guard/seed statements.  Per the commission terms, no Qed is
    spent on TIER-A/B bridge lemmas here; the only Qeds are the
    falsifier (decisive evidence), the CODES arm (g1-sanctioned
    trivial), and glue. *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import EnoughDP.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_EnoughFitsDesign () := KReplay.lz_vm "##RTI47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel4Base4zarr!t#ytblI!t#q8Inftrees5ItCtx00!t-{4ItSt00!wU,4Init5Logic2eq!tG}5ItPre!xYt!t-+6it_preK!u5~re04C56Stdlib6ZArith6BinInt1Z3eqb!uR{:it_findmaxK!x#19Datatypes3nat02!sEA1!to{7MAXBITS!t-{8it_count!wE<6to_natK!#3m>1!~lw5zzeroI!w>;4bool00!zU~Pre02!#5>wtset!t#w7mkCodeT!ws@2!sD=8positive!sKI3!wc<6option!#4C|8it_kraft!t/{=it_incomplet!#5S~Pre!#3E|9it_enough!~>=shiftl!#6}<lt!#6}~!#6}$in!w$~Pre03!t-~Ctx01!v^=subC!#93;snd!#91{it_sort!t-~_offs!#D8x!#5xt!u/,CT_LEN!#<B{5lbase!#5P{CT_DIS!#>Q|5d!u5~s4lex!xH|4dext!#:XF1!~m{!#I|$!#7v{6x_typeC!#K'66eq_ind!#KG75False!#Kd94True00K!sB=1!t?89!s{$_ind!sE87f_equa!#9P=geb!sC=add!t`82eq01".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   0.  The frozen text, verbatim (provenance: Gap7Strict.v ,
       lines 73 and 356-370).
   ========================================================================== *)

(* lens_of_list: RE-POINTED to Gap7Strict's export (g1-r4 landed ). *)

(** The PRE-REPAIR text (falsified below; kept as the documentary
    witness).  The LANDED Gap7Strict.EnoughFits_STMT carries the repair
    (the lens_capped premise) — re-pointed at g1-r4 (). *)
Definition EnoughFits_STMT_unrepaired : Prop :=
  forall ty (l : list nat) root0 c st,
    (ty = CT_CODES /\ (length l <= 19)%nat /\ root0 = 7
     \/ ty = CT_LENS /\ (length l <= 286)%nat /\ root0 = 9
     \/ ty = CT_DISTS /\ (length l <= 30)%nat /\ root0 = 6) ->
    it_pre ty (lens_of_list l) (Z.of_nat (length l)) root0 tnone
      = PreGo c st ->
    forall n t, it_loop n c st <> Some (ItOverflow t).

(* ==========================================================================
   1.  THE FALSIFIER (machine-checked).
   ========================================================================== *)

Definition bad_l : list nat := [1;2;2;47;47]%nat.

Lemma stmt_falsifier : ~ EnoughFits_STMT_unrepaired.
Proof.
  intro H.
  destruct (it_pre CT_LENS (lens_of_list bad_l) (Z.of_nat (length bad_l))
              9 tnone) as [| t0 | | c st] eqn:E;
    [ vm_compute in E; discriminate
    | vm_compute in E; discriminate
    | vm_compute in E; discriminate | ].
  assert (B : CT_LENS = CT_CODES /\ (length bad_l <= 19)%nat /\ 9 = 7
              \/ CT_LENS = CT_LENS /\ (length bad_l <= 286)%nat /\ 9 = 9
              \/ CT_LENS = CT_DISTS /\ (length bad_l <= 30)%nat /\ 9 = 6).
  { right; left. split; [reflexivity|]. split; [cbn; lia|reflexivity]. }
  specialize (H CT_LENS bad_l 9 c st B E 2%nat).
  vm_compute in E. injection E as Ec Est. subst c st.
  match goal with
  | H : forall t, ?loop <> Some (ItOverflow t) |- _ =>
      let r := eval vm_compute in loop in
      match r with
      | Some (ItOverflow ?tt) =>
          apply (H tt);
          vm_compute; reflexivity
      end
  end.
Qed.

(* ==========================================================================
   2.  THE CODES ARM (g1-sanctioned trivial; proven NOW, cap-free —
       CT_CODES is overflow-immune because it_enough has no CODES
       disjunct, Inftrees:106).
   ========================================================================== *)

Lemma it_enough_codes : forall u, it_enough CT_CODES u = false.
Proof. intro u. reflexivity. Qed.

Lemma it_pre_go_type : forall ty lens codes root0 t0 c st,
  it_pre ty lens codes root0 t0 = PreGo c st -> x_type c = ty.
Proof.
  ltac2:(KReplay.run1z (kr_t_EnoughFitsDesign ()) [] "#%VYp%1p%2p%3p%4p%5p%6p'2g0000S10g000NS11Q10Q!s4$1gg003@S12g004`S13g006?S14g006YS15g0089f6f5f4f3f2O5g009XS16f1f0O2O3g00;8S17g00;US18g00=8S19Q!s%Lg00=WO1!s$=S1:O1S1;g00>6S1<g00?VS1=g00A7S1>f5O1g00AWS1?f6g00B5S1@O4O3Q1?O2g00COS1AQ1AQ14Q15!s/$5f0g00CoS1Bg00EOS1CQ1Cf5Q1?g00Fhg00HDS1Dg00HbS1EQ!s%1g00IGS1F!tn%GO1S1HO1S1I!s7%JO1Q1DQ1FO1Q1?O3S1KO3!s8,KO3O1S1Lg00IlS1M!wW$5g00JNS1NQ1;!sQ,!s-'=Q1>f7!su$f8Q1@O4S1OO4S1P!uE%g00KoS1Qf:f0Q18!sj$<!s]&8!s]%9!s]&RO3S1S!x%$MUS1T!sg+O5S1Uf:g00PWS1V!tK,A!yE%Q7S1W!s4%Q1WQ1Sf7O2!s,$n010!s#$2!z%%Xg00QTS1Y!xQ$;O1S1Z!su,SQ1RO4S1[O2Q1[Q1X!se-101S1\O2S1]!x%$S7S1^Q16g00TWS1_f:f8f9Q1\Q1Sg00V7S1`Q1]!t''!sZ$VTS1aQ11Q11g00W1S1b!u}/g00XQS1cQ1:!tb,Rg00Z1S1dQ1@!x%2eO4Q1@O5O3S1f!uu$1Q17!vF$[JS1gO2S1hg00\jS1i!sF1^HS1jO2S1kg00_iS1lQ1f!vK1!s401!se'hg00aGS1m!s7'kg00bdS1n!sgG0Q1hQ!zz$dAS1o!zq$J!|['p!sI'kQ1?!ua$!{:%!sM%!{8&qO1S1r!s2%s!t>>0O:g00dfS1t!st$?!x?$?!wf$!t'%o!s%~!t|'uO1S1vO1!s$[S1w!yZ$[Q1Rf6O;O2!vs1!w%3Ti201xi213lftn1011!v&$211121!wX56f4f3O2S1xO3Q14!|[%fES1yf5O1f:O3S1zi221HpB1122f0!#4W&BQ!#4E$4!vl$!#3J4Q16f3f2O2S1{!~/$gdS1|!sa$L!s+$5p-0f0g00h@S1}g00h]S1~Q1}Q1}i231ii241ti251ci262stn0112300040010124!}K$25126i271epB0127g00i9S20Q1xf0O6Q!t%$iUS21Q1zf0O2i282H0pB2128!sY$2!uI'!#5C%Q!#5>>6!}`%7Q1@O4O4!#4O$Q1Qf9!#53/OO3S22O3Q!#4r&Q1Uf9Q!#4h2Q!#4c-22f6O2!s,$!#4c123Q1YQ!#4V,22Q1OO4S24O2Q24Q23!#4V125O2S26O2Q1^Q16Q1_f9f7f8Q25!sc$`Q26!#4G+Q!#4B&Q!#4=$!#7s+!#480OQ!#3x-27!#3X+9Q1gO2S28Q!#3n-9Q1jO2S29Q1lQ27!#3dE28Q!#3_'29Q1n!s]G0!s]$!#3C&29!zP$!~yBQ!~t+2!{$$25!s5$wQ26!s8$Of5!|{F!|o5Q1{O3Q1P!yd%O1!yl'!yx0f0!yN,<!#;[4:!wE%;!#;[$2:O3S2;!yb2<!ybB;f9O2!s,$!yb3<!yb3;Q2:O4S2=O2Q2=Q2<!yb3>O2S2?!yb/<f:f;Q2>Q2;!yb$?!yb=!uC,!yb02:!yb1@!yL,<!yb&A!yb0<!yb&B!yb$@!ybGA!yb-B!yb$@!ybGA!yb-B!ybR=!s+$>!yb'!s8$2:f8!ybCS2C!ye:6f6f!~'$D!#7H&Q1yf7O1f<O3S2E!#7>+!y|'2CQ16f7f6O2O3Q1Qf=f1!yy3;!w\%<!#4u$3O3!ug$!#E\1!z/0?!z/A!t-2=!t-%>!{%&FO3S2Gf<O2Q2Gf<!zQ3H!zQ3GQ2FO4S2IO2Q2IQ2H!zQ3JO2S2KO2S2L!zT,?f=f>Q2JQ2G!zT$K!zT=!tn,!zT1F!zT1M!z>,?!zT&N!zT0?!zT&O!zT$M!zTGN!zT-O!zT$M!zTGN!zT-O!zTRI!s+$J!zT'K!vr$Ff;!#58D6f:f9O2S2P!z</;O1f@O3S2Q!#>T2TQ16f9f8O2S2RO3Q!#>0%T!#>0,Q!#={&Q1}!#=i=!#=d$S2SQ20Q2P!#=b%Q21Q2Qf0O2!#=W6!zj'>!zjP<!xz%=!zj&TO3S2Uf;O2Q2Uf;!zj3V!zj3UQ2TO4S2WO2Q2WQ2V!zj3XO2S2Y!#6=->f<f=Q2XQ2U!zg$Y!zg=!tk,!zg1T!zg1Z!zQ,>!zg&[!zg0>!zg&\!zg$Z!zgG[!zg-\!zg$Z!zgG[!zg-\!zgRW!s+$X!zg'Y!vo$Tf:!zg5Q!yu$2L!t8$!#4f3!w/'Af?f@!xpE?!w'%@!xp&]O3S2^f>O2Q2^f>!xp3_!xp3^Q2]O4S2`O2Q2`Q2_!xp3aQ2^Q1`!zT/2aO2S2b!xg=!tb,!xg1]!xg1c!xQ,A!xg&d!xg0A!xg&e!xg$c!xgGd!xg-e!xg$c!xgGd!xg-e!xgR`!s+$a!xg'b!vf$]f=O;O2S2f!t?36f<f!s@$g!#4E-=O1fBO3S2h!#4E2^Q16f;f:O2S2i!#4E+^!#4E/!#4B$~!#4EFQ20Q2g!#4B-h!#4B:!zF$@f>f?!zFE>!xb%?!zF&jO3S2kf=O2Q2kf=!zF3l!zF3kQ2jO4S2mO2Q2mQ2l!zF3nQ2k!zF3nO2S2o!zF=!tb,!zF1j!zF1p!z0,@!zF&q!zF0@!zF&r!zF$p!zFGq!zF-r!zF$p!zFGq!zF-r!zFRm!s+$n!zF'o!vf$jf<O;O2Q2iO3g00j4S2s!xJ$3!yV%Q13f0!sk,!w\1!xQ2@!vm%A!xQ&tO3S2uQ2tO4S2v!sd$!y;42uf?O2!s,$!xq3wQ2vO2Q2vQ2w!x[3x!u;&!x[/xO2S2y!sV$tf>O;S2z!u-JA!u-%B!u-&{O3S2|Q2{O4S2}!u-:|f@O2!s,$!u-3~Q2}O2Q2}Q2~!u-230!u-530O2S31!sV${f?O;Q2zf0!}\-11112401!}\3f!}\+4!wt$!ua+A!#X8$jQS32!#>h27!#8d4Q1<O5Q1?O2!sK@!#]G$uO1O1S33!sX&S34!s[Co!#]|&!#[{$35!s,%6!sh+7!tEE!s['8!s[+9!tEFq!s[%:!s[+;!s[CrO1S3!v+'S3=!t3FG!t3%>!s[+?!s[CHO1S3@!sV+A!sVCuO1S3B!sV+C!sVB35O1S3D!sV+E!t-CqO1S3F!sV+G!sVCGO1S3H!sV+I!vCF!xi&J!s[+K!z%F!s[&L!s[+M!s[CFO1!sS+N!{q$!s;%!}X1Q3L!s73J!s73!#NR00Q3F!s73D!s73B!s73@!s73>!s73<!s73:!s738!s736!s73!#^[00Q1!s{2S3OO2Q3O!vZ&3N!s/'2Q3LQ!sC2M!sC-J!sC3K!sC-H!sC3I!sC-F!sC3G!sC-D!sC3E!sC-B!sC3C!sC-@!sC3A!sC->!sC3?!sC-<!sC3=!sC-:!sC3;!sC-8!sC39!sC-6!sC37!sC-3!sC34!sC,1DQ1vO1S3P!sK2!{@83P!#7E0!sg&IO1S3Q!sgHQ!sg'3OQ3Q!y61!s401Q3P!sEA3!sEA6!sEA8!sEA:!sEA<!sEA>!sEA@!sEAB!sEAD!sEAF!sEAH!sEAJ!sEAL!sE@!#5:4!sJ4S3R!#@T83Of>!y,$f!v[2S3SQ3RO2Q3RQ3S!st3T!#@T5T!sS%!#LF$f;O3Q!#Dv%2!#Dv&2f0Q1_fCfAfBQ30Q2|Q1`Q3!u8+!#Hm4!#Bv+!#Hm0{!#Hm/3U!uG$1Q17fC!#Hm$3V!#Hm/C!#Hm$3WQ1lQ3U!uE-!#Hm:3V!#Hm+3WQ1n!s]G0!s]$!#Hm&3WQ!#HmCS3XO:S3YQ1_fDfBfC!wj6!#F&1B!v2%C!#F&$3ZO3S3[fAO2Q3[fA!t,3\!#Fw13[Q3ZO4S3]O2Q3]Q3\!xJ3^Q3[!#M]13^O2!wk=!t_,!wk03Z!wk1_!wU,D!wk&`!wk0D!wk&a!wk$_!wkG`!wk-a!wk$_!wkG`!wk-a!wkEO:Q3Yf1!#H`D!#Rm$Bf@fAQ2xQ2uQ1`Q2y!vY=!#MF+!{F1t!vY1b!vC,B!vY&c!vY0B!vY&d!vY$b!vYGc!vY-d!vY$b!vYGc!vY-d!{FGeO:Q2zO2Q16f=f<O2f1!#Kx%2!vK,!{[6!#:l0!#Pg,!#Kt<!sK/33O5S3f!#D:%g!sQ@6O5S3h!sQ&i!sQ@8O5S3j!sQ&k!sQ@:O5S3l!sQ&m!sQ@<O5S3n!sQ&o!sQ@>O5S3p!sQ&q!sQ@@O5S3r!sQ&s!sQ@BO5S3t!sQ&u!sQ@DO5S3v!sQ&w!sQ@FO5S3x!sQ&y!sQ@HO5S3z!sQ&{!sQ@JO5S3|!sQ&}!sQ@LO5S3~!sQ%40!yj@!#J[&S41!sV&2!#J^~!#J^~!#J^r43f?O2Q43!#Z@/!s@$!#FQ1FO1Q43!sR$!s?&4!#F2,3L!sC30!sC-J!sC2!xI+!#K4$!sC2{!sC-F!sC3y!sC-D!sC3w!sC-B!sC3u!sC-@!sC3s!sC->!sC3q!sC-<!sC3o!sC-:!sC3m!sC-8!sC3k!sC-6!sC3i!sC-3!sC3g!sC-P!sC2!|<9!#K+43Q!s_H!#J|'43!#J|~!#J|~!#J|~!#J|~!#J|~!#J|L45O2Q45Q44!s?36!yR$!#D{/46!#D{>!yo,d!s%LeQ3LQ41O3S47Q3Jg00jnS48!sB/Q3LO4Q3~O2S49O3S4:Q3HQ!sJ%!s[$Q49Q3JO4Q3|O2S4;O3S4<Q3F!sJ'!sV%;Q3HO4Q3zO2S4=O3S4>Q3D!sJ'!sV%=Q3FO4Q3xO2S4?O3S4@Q3B!sJ'!sV%?Q3DO4Q3vO2S4AO3S4BQ3@!sJ'!sV%AQ3BO4Q3tO2S4CO3S4DQ3>!sJ'!sV%CQ3@O4Q3rO2S4EO3S4FQ3<!sJ'!sV%EQ3>O4Q3pO2S4GO3S4HQ3:!sJ'!sV%GQ3<O4Q3nO2S4IO3S4JQ38!sJ'!sV%IQ3:O4Q3lO2S4KO3S4LQ36!sJ'!sV%KQ38O4Q3jO2S4MO3S4NQ33!sJ'!sV%MQ36O4Q3hO2S4OO3Q3P!sG'!sS%OQ33O4Q3f!$1X$!#G&$4!$ME$!#F7$!#Fx&!#Fn$4!#3Z-!$'l5!#Fn9!s]B3eO:f=!#w#%2!#Qn+!#5_%!#F%<!#mb,!#F%<!sK/33O5S4Q!#?]%R!sQ@6O5S4S!sQ&T!sQ@8O5S4U!sQ&V!sQ@:O5S4W!sQ&X!sQ@<O5S4Y!sQ&Z!sQ@>O5S4[!sQ&\!sQ@@O5S4]!sQ&^!sQ@BO5S4_!sQ&`!sQ@DO5S4a!sQ&b!sQ@FO5S4c!sQ&d!sQ@HO5S4e!sQ&f!sQ@JO5S4g!sQ&h!sQ@LO5S4i!sQ&j!yj@!#F%+k!sV&l!#F%~!#F%~!#F%smf@O2Q4mf!t_2S4n!vr&!#F%-m!sR$!s?&4l!sH,3L!sC3j!sC-J!sC3h!sC-H!sC3f!sC-F!sC3d!sC-D!sC3b!sC-B!sC3`!sC-@!sC3^!sC->!sC3\!sC-<!sC3Z!sC-:!sC3X!sC-8!sC3V!sC-6!sC3T!sC-3!sC3R!sC-P!sC2!|<9!#F%8!s_F!#F%+m!#F%~!#F%~!#F%~!#F%~!#F%~!#F%MoO2Q4oQ4n!s?3p!yR$!#F%0p!#F%>!yo,!#F%RkO3S4qQ3JQ!#E|/k!#E|$4iO2S4rO3S4s!#E|,!sV%r!#E|$4gO2S4tO3S4u!#E|,!sV%t!#E|$4eO2S4vO3S4w!#E|,!sV%v!#E|$4cO2S4xO3S4y!#E|,!sV%x!#E|$4aO2S4zO3S4{!#E|,!sV%z!#E|$4_O2S4|O3S4}!#E|,!sV%|!#E|$4]O2S4~O3S50!#E|,!sV%~!#E|$4[O2S51O3S52!#E|+!sV%51!#E|$4YO2S53O3S54!#E|+!sV%53!#E|$4WO2S55O3S56!#E|+!sV%55!#E|$4UO2S57O3S58!#E|+!sV%57!#E|$4SO2S59!#E|-!sS%59!#E|$4Q!#E|-5:Q1!#mU'!#E|'WQ1lQ5!~1/!#E|;!#n43!s]B3XO:f>!#E|%!$1y2Q!$1t<!#m[,!#E{<!sK/!$1g+5;!sN@!$1M'5<!sN@!$1@'5=!sN@!$13'5>!sN@!$1''5?!sN@!$0v'5@!sN@!$0n'5A!sN@!$0f'5B!sN@!$0^'5C!sN@!$0V'5D!sN@!$0N'5E!sN@!$0A'5F!sN@!$04'5G!yC@!#ET&!sS&H!#EQ~!#EQ~!#EQr5IO2Q5!$/+&5H!s/&!#D{$!sC2!$/5-J!sC3F!sC-H!sC3!$/R-F!sC3D!sC-D!sC3!$/o-B!sC3B!sC-@!sC3!$040!sC2@!sC-<!sC3!$0Q-:!sC3>!sC-8!sC3!$0n-6!sC3<!sC-3!sC3!$13-P!sC2!{`9!#D{7!s_G!#D{'5I!#D{~!#D{~!#D{~!#D{~!#D{~!#D{L5J!$/|85IfA!y,$!$&n/100S5KQ5JO2Q5JQ5K!st3L!$/|45L!sS%3Zf@O;!#>$$|!#\~%EfCfD!tL6!zq2C!zq%DQ!#>%>!sK/33O5S5M!#8/%N!sQ@6O5S5O!sQ&P!sQ@8O5S5!#]|%5R!sQ@:O5S5!#]|%5T!sQ@<O5S5!#]|%5V!sQ@>O5S5!#]|%5X!sQ@@O5S5!#]|%5Z!sQ@BO5S5!#]|%5\!sQ@DO5S5!#]|%5^!sQ@FO5S5!#]|%5`!sQ@HO5S5!#]|%5b!sQ@JO5S5!#]|%5d!sQ@LO5S5!#]|%5f!yj@!#\~'5!#^%%5h!#>S~!#>S~!#>SsifBO2Q5if!tp2S5!#\?,!~K+i!sR$!s?&5!#\D-L!sC3!#\D-J!sC3!#\D-H!sC3!#\D-F!sC3!#\D-D!sC3!#\D-B!sC3!#\D-@!sC3!#\D->!sC3!#\D-<!sC3!#\D-:!sC3!#\D-8!sC3!#\D-6!sC3P!sC-3!sC3!$LP-P!sC2!|<9!#?%8!s_F!#?%+i!#?%~!#?%~!#?%~!#?%~!#?%~!#?%MkO2Q5kQ5j!s?3l!yR$!#\~/5l!#\~>!yo,!#\~Q5gO3S5m!#\~25g!#\~$5eO2S5nO3S5o!#\~+!sV%5n!#\~$5cO2S5pO3S5q!#\~+!sV%5p!#\~$5aO2S5rO3S5s!#\~+!sV%5r!#\~$5_O2S5tO3S5u!#\~+!sV%5t!#\~$5]O2S5vO3S5w!#\~+!sV%5v!#\~$5[O2S5xO3S5y!#\~+!sV%5x!#\~$5YO2S5zO3S5{!#\~+!sV%5z!#\~$5WO2S5|O3S5}!#\~,!sV$5|!#\~$5UO2S5~O3S60!#\~,!sV$5~!#\~$5SO2S61O3S62!#\~+!sV%61!#\~$5QO2S63O3S64!#\~+!sV%63!#\~$5OO2S65!#\~-!sS%65!#\~$5M!#\~-66Q1!$Cj&E!$D$$67!$D$/E!$D$$68Q1lQ6!%;a0!#]:867!#]:+68Q1n!s]G0!s]$!$D$&68!$G[G12!$tl+0O1fFO3pB0125g00kKQ10fEO2f@f1O6i292_H!sD$9i2:2Hc!s2$:f0O1!$s~$!s0,!$t0$i2;1bn0112;01!tx%f1!sI&;!sI%!sDAi2<1z!s1$<f0O1!%'j/5f4!wM%!%'g&!%'/%D!$uk-E!$uk2i2=1o!%4T$=01!%4T$<00!tG+=!te41!te5!s+$!$Jo$5i2>2t0!s2$>i2?5roo!s5&?i2@5codes!s5$@i2A4len!s4%Ai2B2ty!s2$Bo").
Qed.

Lemma it_step_codes_no_overflow : forall c st t,
  x_type c = CT_CODES -> it_step c st <> ItOverflow t.
Proof.
  intros c st t Hty. unfold it_step; cbv zeta.
  rewrite Hty, it_enough_codes.
  repeat lazymatch goal with
         | |- (if true then _ else _) <> _ => cbv iota
         | |- (if false then _ else _) <> _ => cbv iota
         | |- (if ?b then _ else _) <> _ => destruct b
         | |- _ => discriminate
         end.
Qed.

Lemma codes_no_overflow : forall n c st t,
  x_type c = CT_CODES -> it_loop n c st <> Some (ItOverflow t).
Proof.
  induction n as [|k IH]; intros c st t Hty; cbn [it_loop];
    [discriminate|].
  destruct (it_step c st) as [st'|st'|tv] eqn:ES.
  - apply IH; exact Hty.
  - discriminate.
  - intros _. exact (it_step_codes_no_overflow c st tv Hty ES).
Qed.

(** The CODES arm of the (repaired) target, in final form. *)
Lemma codes_arm : forall (l : list nat) root0 c st,
  it_pre CT_CODES (lens_of_list l) (Z.of_nat (length l)) root0 tnone
    = PreGo c st ->
  forall n t, it_loop n c st <> Some (ItOverflow t).
Proof.
  intros l root0 c st HP n t.
  exact (codes_no_overflow n c st t (it_pre_go_type _ _ _ _ _ _ _ HP)).
Qed.

(* ==========================================================================
   3.  TIER-A: the fit-check-frozen interfaces.
       [lens_capped] COPIES build_accepts_of_kraft_STMT's own cap
       vocabulary (Gap7Strict.v:379-...); [band2] is the frozen band's
       two live arms.  The REPAIRED target [EnoughFits_capped_STMT] is
       the assembly's conclusion — marked REPAIR-CANDIDATE, to be
       ratified (or respelled) by g1+q6.
   ========================================================================== *)

(* lens_capped: RE-POINTED to Gap7Strict's export. *)

Definition band2 (ty : Z) (l : list nat) (root0 : Z) : Prop :=
  ty = CT_LENS /\ (length l <= 286)%nat /\ root0 = 9
  \/ ty = CT_DISTS /\ (length l <= 30)%nat /\ root0 = 6.

(* EnoughFits_capped_STMT: RE-POINTED — the landed Gap7Strict.EnoughFits_STMT
   IS the capped text (c1 diff identical); all uses go to the tree name. *)

(** A1 — regime split.  PreGo at a live band arm forces the root to be
    either the band's nominal R0 (9/6) or the degenerate root = max.
    (Internally: completeness bounds min through the Kraft mass —
    286 < 2^9 gives min <= 8 for LENS, 30 < 2^5 gives min <= 4 for
    DISTS — and the max = 1 incomplete exception lands in root = max.) *)
Definition regime_split_STMT : Prop :=
  forall ty l root0 c st,
    band2 ty l root0 -> lens_capped l ->
    it_pre ty (lens_of_list l) (Z.of_nat (length l)) root0 tnone
      = PreGo c st ->
    x_root c = root0 \/ x_root c = x_max c.

(** A2 — the degenerate arm.  root = max means no sub-table can open
    (opening requires root < len1, and under the cap the work array is
    sort-intact so len1 <= max), hence no overflow.  NOTE: the cap is
    LOAD-BEARING here too — the falsifier's regime-(b) sibling
    ([1;2;2;47;47] itself, r = mx = 2) overflows without it. *)
Definition regime_b_STMT : Prop :=
  forall ty l root0 c st,
    lens_capped l ->
    it_pre ty (lens_of_list l) (Z.of_nat (length l)) root0 tnone
      = PreGo c st ->
    x_root c = x_max c ->
    forall n t, it_loop n c st <> Some (ItOverflow t).

(** A3 — the main arm: root = R0 at a live band arm.  THE theorem; its
    body is the TIER-B machinery (juncture abstraction + chain
    accounting + peak-dominance invariant + the DP oracle cells). *)
Definition main_arm_STMT : Prop :=
  forall ty l root0 c st,
    band2 ty l root0 -> lens_capped l ->
    it_pre ty (lens_of_list l) (Z.of_nat (length l)) root0 tnone
      = PreGo c st ->
    x_root c = root0 ->
    forall n t, it_loop n c st <> Some (ItOverflow t).

(** A4 — THE ASSEMBLY, proven from the three interfaces + the CODES arm.

    *)
Section Assembly.
  Hypothesis A1 : regime_split_STMT.
  Hypothesis A2 : regime_b_STMT.
  Hypothesis A3 : main_arm_STMT.

  Theorem enough_fits_capped : EnoughFits_STMT.
  Proof.
    intros ty l root0 c st BAND CAP HP n t.
    destruct BAND as [B0 | B2].
    - destruct B0 as (Hty & _ & _). subst ty.
      exact (codes_arm l root0 c st HP n t).
    - assert (B : band2 ty l root0) by exact B2.
      destruct (A1 ty l root0 c st B CAP HP) as [HR | HR].
      + exact (A3 ty l root0 c st B CAP HP HR n t).
      + exact (A2 ty l root0 c st CAP HP HR n t).
  Qed.
End Assembly.

(* ==========================================================================
   4.  TIER-B: the working machinery (AMENDABLE during the grind; the
       fit-check freezes TIER-A, and these sketches show a5 what the
       proof will look like and what it consumes).

       ABSTRACTION DECISION (DESIGN.md section 3 for the full
       rationale): the model's per-code trips SIMULATE the DP's inner
       use-loop iterations one-for-one; a juncture (length boundary)
       corresponds to one examineF node, and the model's within-length
       position k matches k iterations of the DP's use-loop accounting.
       enough.c's drain(least) equals `least` use-loop accounting steps
       (proved-by-inspection: both consume one slot per code, opening a
       fresh 2^(len-root) sub-table when the current one fills), so ONE
       uniform per-code accounting step [chain_code] serves the whole
       replay.  zlib's UPFRONT lookahead charge (it_subsz) vs the DP's
       INCREMENTAL doubling is reconciled by the DEBT term below.
   ========================================================================== *)

(** Remaining symbols at lengths [len..mx] (counts of CODES — never
    used-symbols; the bt_force2 trap is structurally avoided because
    everything reads the counts array). *)
Fixpoint rem_syms_aux (n : nat) (cnt : zarr) (l : Z) : Z :=
  match n with
  | O => 0
  | S k => cnt l + rem_syms_aux k cnt (l + 1)
  end.
Definition rem_syms (cnt : zarr) (len mx : Z) : Z :=
  rem_syms_aux (Z.to_nat (mx - len + 1)) cnt len.

(** Free bit patterns entering length [len]: twice the Kraft residual
    after lengths [1..len-1] ([F(len) = 2 * kraft_left(len-1)];
    F(1) = 2, F(len+1) = 2*(F(len) - cnt len) — the DP's own
    left-child law with use = cnt len). *)
Fixpoint kleft_aux (n : nat) (cnt : zarr) (l acc : Z) : Z :=
  match n with
  | O => acc
  | S k => kleft_aux k cnt (l + 1) (2 * acc - cnt l)
  end.
Definition kleft (cnt : zarr) (len : Z) : Z :=
  2 * kleft_aux (Z.to_nat (len - 1)) cnt 1 1.

(** One per-code accounting step of the DP's use loop
    (enough.c:433-442 tail; = one drain slot). *)
Definition chain_code (subsz mem rem : Z) : Z * Z :=
  if rem =? 0 then (mem + subsz, subsz - 1) else (mem, rem - 1).
Fixpoint chain_codes (k : nat) (subsz mem rem : Z) : Z * Z :=
  match k with
  | O => (mem, rem)
  | S k' => let '(m, r) := chain_code subsz mem rem in
            chain_codes k' subsz m r
  end.

(** Descending one length level (enough.c:435-436: the recursion's
    arguments): pay one doubling of the current sub-table if it is
    still open. *)
Definition chain_descend (subsz mem rem : Z) : Z * Z :=
  (mem + (if rem =? 0 then 0 else subsz), 2 * rem).

(** The DP-trace accounting at the boundary of length [len] for the
    ACTUAL code (its counts), seeded at (root+1) with (2^root, 0)
    exactly as enough_phase seeds examineF. *)
Fixpoint chain_at_aux (n : nat) (cnt : zarr) (rt l mem rem : Z) : Z * Z :=
  match n with
  | O => (mem, rem)
  | S k =>
      let subsz := 2 ^ (l - rt) in
      let '(m1, r1) := chain_codes (Z.to_nat (cnt l)) subsz mem rem in
      let '(m2, r2) := chain_descend subsz m1 r1 in
      chain_at_aux k cnt rt (l + 1) m2 r2
  end.
Definition chain_at (cnt : zarr) (rt len : Z) : Z * Z :=
  chain_at_aux (Z.to_nat (len - rt - 1)) cnt rt (rt + 1) (2 ^ rt) 0.

(** The per-juncture DP maximum: examineF from a fresh done-set.  The
    pruning set only skips REVISITED junctures inside one walk, so an
    empty seed gives the true max-over-completions from this node.
    Fuel: enough_phase's own [Z.to_nat mx + 1]. *)
Definition dp_peak (mx rt syms left len mem rem : Z) : Z :=
  fst (examineF (Z.to_nat mx + 1) mx rt syms left len mem rem
        (0, PM.empty unit)).

(** The upfront-vs-incremental DEBT: zlib charges a sub-table's FINAL
    size 2^curr at opening (it_subsz lookahead); the DP pays one
    doubling per descent.  At a state inside a sub-table (drop <> 0),
    the un-descended part of the upfront charge is
    [2^curr - 2^(len - drop)]. *)
Definition debt (st : ItSt) : Z :=
  if s_drop st =? 0 then 0
  else 2 ^ s_curr st - 2 ^ (s_len st - s_drop st).

(** B2 — the invariant (SKETCH; conjunct list amendable).  At a state
    [st] on the loop trajectory of a code with original counts [cnt0],
    root R0 and findmax [mx], with [k] codes already placed at the
    current length: *)
Definition InvB (ty R0 mx : Z) (cnt0 : zarr) (st : ItSt) : Prop :=
  let len := s_len st in
  let k := Z.to_nat (cnt0 len - s_count st len) in
  let '(memB, remB) := chain_at cnt0 R0 len in
  let '(mem, rem) := chain_codes k (2 ^ (len - R0)) memB remB in
  (* i1: the model's charged space is covered by the DP accounting plus
         the current sub-table's un-descended upfront charge *)
  s_used st <= mem + debt st
  (* i2: the whole future stays under the band constant *)
  /\ dp_peak mx R0 (rem_syms cnt0 len mx) (kleft cnt0 len) len mem rem
       <= (if ty =? CT_LENS then ENOUGH_LENS else ENOUGH_DISTS)
  (* i3: debt justification — the remaining counts force the DP to
         descend the current sub-table to depth curr+drop, paying i1's
         debt (candidate spelling: it_subsz stability; amendable) *)
  /\ ((s_drop st =? 0) = false ->
      s_curr st
        = it_subsz 16%nat (s_count st) (s_drop st) mx
            (s_len st - s_drop st) (Z.shiftl 1 (s_len st - s_drop st))).

(** B3 — step preservation (SKETCH): one it_step from an invariant
    state lands in an invariant state (ItCont), breaks (ItBreak), or is
    REFUTED as overflow by B4.  Stated at trip granularity; the length-
    boundary/within-length split lives in the proof. *)
Definition step_preserves_STMT : Prop :=
  forall ty R0 mx cnt0 c st st',
    (* ctx coherence premises elided in the sketch: x_root c = R0,
       x_max c = mx, s_count-vs-cnt0 prefix agreement, work-integrity
       under lens_capped — spelled at grind time *)
    InvB ty R0 mx cnt0 st ->
    it_step c st = ItCont st' ->
    InvB ty R0 mx cnt0 st'.

(** B4 — guard discharge (SKETCH): at an opening from an invariant
    state, the freshly charged used' passes the guard, i.e. it_step
    cannot return ItOverflow. *)
Definition guard_discharge_STMT : Prop :=
  forall ty R0 mx cnt0 c st t,
    InvB ty R0 mx cnt0 st ->
    it_step c st <> ItOverflow t.

(** B5 — the seed: the initial PreGo state satisfies InvB, via
    (B5a) countF-positivity: a juncture reached by an actual code has
          countF >= 1, hence memo_nonzero, hence enough_phase WALKS it;
    (B5b) the walked max is enough_bound's value;
    (B5c) the two native_compute cells (LANDED, imported from
          EnoughCheck: c_286_9_15 / c_30_6_15). *)
Definition seed_STMT : Prop :=
  forall ty l root0 c st,
    band2 ty l root0 -> lens_capped l ->
    it_pre ty (lens_of_list l) (Z.of_nat (length l)) root0 tnone
      = PreGo c st ->
    x_root c = root0 ->
    InvB ty root0 (x_max c)
      (it_count (Z.to_nat (Z.of_nat (length l))) 0 (lens_of_list l) zzero)
      st.

(** The oracle cells this design consumes, c_286_9_15 (enough_run 286 9
    15 = Some (_, Some 852)) and c_30_6_15 (enough_run 30 6 15 =
    Some (_, Some 592)), are exported by EnoughCheck.  This file no longer
    imports EnoughCheck: the range-split proof of c_286_9_15
    (EnoughSplit.v) is built on the memo-soundness files, which import
    this one. *)
