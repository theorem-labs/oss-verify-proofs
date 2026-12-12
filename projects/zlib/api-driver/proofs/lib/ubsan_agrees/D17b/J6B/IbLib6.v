(* E24b, IbLib6 (       ): the patterns every inflateBack arm shares: in()'s refusal exit (in_fail), and (next) the
   PULL step across ib_in. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IbLib6 () := KReplay.lz_vm "#$92C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3J6B6IbCtx64ibstI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00!sH<4list00I!vRf5IBMEM!t:45Logic2eq00!w`W8ZlibSpec6zmodel<InflateState7ir_have!t#t3w_r!s{g7InfBack3b_wC9!svU7DslSpec8ZArmsGen7ib_instI!ssg8ib_outst!zi@Z01!v%riK!zM<prod01!zm=bool!t|/!sF82C!zA73notK!{nA1!{nhibctx00K!vSp!tl$!vUA0!wmo6refill!w0B!y0so!#7cf6bc_INPC8!|1VCatExec6wbytes!}iW2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!ufg5bc_CP!}x@!#9>G1C4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!vJ$!y@<3nat!tO/!sE71!vC=sub!vCksp!spg8IB_FRAME!u&<6moduloC!#>`?;bv_unsigned!ziW8PropExec4getr!vAkR0K!#@fC1K!#6]64True!#4R3!#6y%and00!vN<2le!sB>t!y2=pow!uokZP!#Dfgbc_S!sokW!uRkWN!#Br8or!#9&X!#6o8N!sqkNIN!upk!tcaU8InflRod6:rod6_clear!#8bY6MemRel4cell!tb]D6U6Segs6u8s6u_segs!#<pf!#G{1s_mod!#G{w!t|ylast!t#t8is_wsize!t$yhave!yaa5cell!voh6ZIface7arr_ge!viu9is_wind!#7TX!#OhCnex!xmwc_input!{mwc!w|ozlengthC!#B?;snd!sC=fst!#QOg9ibo_total!sumcalls!suh;ibo_stopped!swh5ibo_h!x5n;arr_of_li!#4zX!#;D2;ib_msg_addr!{%t6ic_msg!|%uLE!#>9g:ib_codept!uru:is_lenc!#;hv;is_dist!t'x!u/&bits!u/|bitsI!#82s!x9&!#YIh!t%91!#=|wcodes!{7g7ibfram!#>pa6mappe!#Vrg6ibarrs!#_O78eq_ind_r!#P672eq01!s^86!s^%C4!#OU%5Lists4List2In!u+g8ib_saved!#TI@7Z_to_bv!#56tBAD!s{t4TYP!#W2<3opp!#8NtSTOREDI!#U^<0!#;am9arr_slic!#5jg!#bL&7rest_inK!ynf!#oa%1!zb_!#P{+7ROD6_LO!stoHI!#_g;!#s'&2!#3c`=!#da$_insid!#Zn<>pow_pos_nonneg!sN<:pow!sJ'!~o'9micromega9SatDivModCZ_mod!sP&!s,&I!sW5:ZM!s1';!t8%!uW$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#ll<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!#gd<!ur%!t8J3!t8E3!wK<8B!uq&C!yt@CZ!sT$Checker_sou!#:p,!sX8=!sX0C!z0<4f!xs?3nat!#e9=6of_nat!uwE7!#P9;6!#Pv%!#pe]D!si%_!#mOH!#w:$2K!v\@!~+02!xvD5Psatz06!sOK!tLO1!#3R?3!sD@!}TG5!sJF3!sJF7!#=N75False!#3M7!y924!#8w`@cell_write_other!u%F6!tAaAcells!tBB!u\25!#B1<mul!#YG<app!s`<7add_0_l!sGC!#h3a?!w$-sameK!#qJ;!#r%82or!$%z99!y;$_ind!#PQucset!#_Z%!tJ77f_equal!#4/WStoreOk<!#@3%grow!#NWg=!#Lv$_!s~%".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (G06):         's step 1 *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(** in() answered 0 (        , Exits, 0x1194): s2 = 0, next = Z_NULL, ret = Z_BUF_ERROR, then inf_leave *)
Definition ifl_C : cfg := CFG [] [] [] [pcb_leave] [].

Lemma in_fail_run : forall (M : word -> option byte) (R : bvmap 5 word) (FR : Z),
  getr R 2 = zw FR -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
                (mkst R' (zw pcb_leave) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 0)) s6u_rom)
    /\ getr R' 18 = zw 0 /\ getr R' 26 = zw (-5)
    /\ (forall q, reg_in q [18; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR H2 HFR HFRa WF.
  unfold pcb_leave. symex_pc_lit.
  symex s6u_segs ifl_C 10%nat (@nil bool) (@nil (option expr)) [(2, EVar 32%nat)] [(32%nat, 2^63)]
    NoRegions [FR] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity| exact Hfr].
Qed.

(** an 8-byte store as two 4-byte ones (TYPE's fixed tables store lenbits / distbits together); copied from
    J6U/InflArmLib6 (Z_to_le_bytes_add, wbytes_sd_split), which this file does not import *)
Lemma ib_le_bytes_add : forall n k z,
  Z_to_le_bytes (n + k) z = Z_to_le_bytes n z ++ Z_to_le_bytes k (Z.shiftr z (8 * Z.of_nat n)).
Proof.
  induction n as [|n IH]; intros k z.
  - cbn [Nat.add app Z.of_nat Z.mul]. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Nat.add Z_to_le_bytes app]. f_equal. rewrite IH. f_equal. f_equal.
    rewrite Z.shiftr_shiftr by lia. f_equal. lia.
Qed.
Lemma ib_wbytes_sd_split : forall m a v,
  wbytes m (zw a) (Z_to_le_bytes 8 v)
  = wbytes (wbytes m (zw a) (Z_to_le_bytes 4 v)) (zw (a + 4)) (Z_to_le_bytes 4 (Z.shiftr v 32)).
Proof.
  intros m a v. change 8%nat with (4 + 4)%nat. rewrite ib_le_bytes_add, (AllocSim.wbytes_app m (zw a)).
  rewrite length_Z_to_le_bytes. change 4%nat with (Z.to_nat 4) at 3. rewrite <- (zw_add_nat a 4). reflexivity.
Qed.

(** ** The walk's memory across a serving in() (PULL with have = 0, ib_in answering bs <> []) *)
Section Pull.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Local Ltac cw2 H :=
    try unfold IB_FRAME in *; apply cell_write_other; [apply cell_write_other; [exact H| ..]| ..];
    rewrite ?length_Z_to_le_bytes; lia.

  Lemma ibmem_pull : forall (b : ibst) (I0 : Z) (M : word -> option byte) (bs : list Z),
    IBMEM v b I0 M -> ir_have (w_r (b_w b)) = 0 -> b_i b = (false, bs) -> bs <> [] ->
    IBMEM v (mkB (refill (b_w b) bs) (true, bs) (b_o b)) (bc_INP v)
      (wbytes (wbytes M (zw (bc_CP v + 12)) (Z_to_le_bytes 4 1)) (zw (bc_sp v - IB_FRAME + 144))
              (Z_to_le_bytes 8 (bc_INP v))).
  Proof.
    ltac2:(KReplay.run1z (kr_t_IbLib6 ()) [] "#83op%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3p'4g0000g0019S1!s-$WS11g002:S12g002XS13Q!s%1g003=S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g003bQ11Q12Q16!sY%<O1S1=pB1!tJ%4DS1>Q10O1g004dS1?p,1vf3f2f1O4g0060S1@Q!tn$6JS1Ag007cS1Bg0098S1Cg00:HS1Dg00;US1Ef4O3O1!su$<eS1FO3Q1@Q!sF$=CS1GQ1DQ1Ef5O3g00>SS1Hg00?3S1IQ!tW,?SS1Jf2O4!sL$@3S1K!sl$!sG%f!s;$LS1L!s5$O3O1p,!tX$@lS1Mp,1vO1Q!s/%Q!uG%g00B8S1Ng00CJS1OQ!t=,O2S1PQ1Eg00CjS1QQ1C!tr&9O3f6O2Q1HQ!tl0E=S1Rf6!v=$E]S1S!sV,O5g00FmS1T!tT%g00H8S1UQ1Uf7g00I;S1Vg00J@S1Wg00J]S1X!sQ+KgS1Y!xV+LES1ZQ!xY'[O1S1\O1S1]O2S1^O1S1_g00LjS1`g00MgS1aQ!s%'g00NFS1b!sb%c!s,%dQ1Y!sv%2S1eO3Q1VQ!tT$NeS1fg00OBS1g!t\+PLS1hO2S1iQ!td'!s%'ZQ!z9%jO1S1kO1S1lO1S1m!t6%nO2S1oO1S1pQ1`Q!te-Q1dO1S1qO1S1r!sS%sQ!vJ'O2S1tO3O4f0Q!z1'QYS1ug00R9S1vQ1:g00RcS1wg00SeS1x!t{+To!{K$Z!tm$!vQ&yO1S1z!uk'g00URS1{O3O2O2S1|!uL'!sT&}O2S1~Q1F!z2$UnS20g00VIS21Q1W!s%$!u|2!s%GZQ!x2,22O1S2!|+$S24O1S25O1S26O1S27O1!s$7S28Q1hO2!tJ:9O1S2!s'$:!sX,;O1S2<O2Q!x:'O2S2=Q!uE%eS2>Q!xS-WAS2?Q1}!t/$!t{%ZQ!tw%@O1S2AO1S2BO1S2CO2S2DO2S2EQ2!wh&Q1u!ss+!sh$7O1S2FO2S2G!vh$S2HQ21!sJ,!t:5!wl$2IO1S2JO1S2KO1S2LO2S2MO2S2NO2S2OO2S2PO2Q20Q2>Q1Fg00W^S2Q!uV,R!sB'WQ!s='Q1YQ!w$%SO2S2TQ!u4%U!u1,!sP/1!wM$VO2S2W!u1&XO2S2Y!tE1XhS2Z!tE,[!tE-Z!ss-!xn-!xI/S2\O2S2]!tY&^!tY-!sd'!v\%_!tQ&`O2S2a!tQ-Q!#35&O2S2b!tL,!s='!tL-\O1S2cO1S2dO1S2eO2S2f!tH&g!x--!s`'!us%h!tH&iO2S2j!us1Z1S2k!tM,l!us-k!yh+[:S2m!sK,n!t@&o!u9,!sE,Q2>!s4+!y2,!z3%pO2S2q!}b$2rO2S2sO2g00\DS2tQ21Q2TQ1fQ1iQ2<O2S2uO2!z$1!y3+O2Q!sX&]Q2uO2S2v!sP1Z!sP5fQ!sw4!w?,!sM,n!sM5!v?,!sM,T!t2-!tW'!tm6T!t2-!tT'!sM8!t2,!tT'!uc8!st5Z!v28!st4!v/9!sM3!v/1!z^+!#7t+2w!z^-!#;W+\^S2x!sK,y!y7&z!sS$1!y7$!sE-{!y:$!s7&Q2qO2S2|O2S2}O2S2~!tp,y!wy6T!u?5y!vK-!w<'!sM9!wy3!sM9!w'4!st:!v\4!sM01Q28!tg38!t&0!xC+!#8W02;!#3d,30!sr,!x26nQ!sG/!zf0!w@&g00]iS31!wE+3!xH+WQ!s='g00_4S33!sK,4!x1%35!sS$!x4'!sH,Q2>!s4+Q!~2&36!yG&!sM11F!t6+O2!#E|$S37O2S38O2S39!t{%32Q39!uM&34!xg5!si,O2S3:!sP-!xj3!sP1;!sP-!xm3!sP1<!sP,!xp4!sP1=!sz-!xs3!sP1>Q2!#F-&Q1NQ1PQ1EQ!#Eg-{O3fx!#Eg2Q1RfxO4Q!#E]'{O3O5!yv+Q!#ES$yQ1_Q!#C{$pQ!#BE$i209bx_SbelowpB1120i217bx_d_NW!s7$1i22!s7&C!s7$2i23!s7&S!s7$3i24!s7&Z!s7$4i25!s7&f!s7$5f!wv+0Q35Q38Q3:Q3;Q3<Q3=Q!ulDp+01@O3f|!uo7|!uo-!sO&!ur5}!ur5!ue%!uZ%!uO%!uD%!u9%!u-,!t}$20Q36Q37!u-UDO3p+01A!u16!s>%!u41D!u46p+01B!u7]!u-:20Q2=Q2P!u7CH!u7%E!u7:E!u72H!u7:F!u75f[!tP&20Q2EQ2O!tYCL!tY%I!tY:I!tY2L!tY:J!tY6!tP'20Q2HQ2N!tYCP!tY%M!tY:M!tY2P!tY:N!tY9!tP$20Q2RQ2Y!tYCT!tY%Q!tY:Q!tY2T!tY:R!tY6f!tP&20Q2UQ2X!tYCX!tY%U!tY:U!tY2X!tY:V!v49!tP$20Q2[Q2a!tYC\!tY%Y!tY:Y!tY2\!tY:Z!tY6m!tP&20Q2^Q2`!tYC`!tY%]!tY:]!tY2`!tY:^!v49!tP$20Q2bQ2j!tYCd!tY%a!tY:a!tY2d!tY:b!tY6t!tP&20Q2gQ2i!tYCh!tY%e!tY:e!tY2h!tY:f!v49!tP$20Q2lQ2s!tYCl!tY%i!tY:i!tY2l!tY:j!tY6{!tP&20Q2oQ2r!tYB20!tY%m!tY:m!tY120!tY:n!v49!tP$20Q2wQ2~!tYC4!tY$21!tY921!tY24!tY922!tY6x!tP&20Q2zQ2}!tYC8!tY%5!tY:5!tY28!tY:6!v49!tP-p+02;p+02:p+029!tfC<!tf%9!tf:9!tf2<!tf::!#=s5+027g00`>S3?p+02NO1g00aOS3@g00bRS3Ap+02O!#Vv/2VO2S3BQ1dg00c_S3Cg00e8S3D!u,0Q!#ev$O5Q3@Q!sn%P!#Wf0]O2S3E!sn%fMS3FQ!si2R!si5Q!#XQ3mO1S3GO2S3H!sq%gfS3I!sq3S!sq5R!#YD9ZQ1jO1S3J!#LZ$KO1S3LO2S3M!t-%i@S3N!t-3T!t-5S!#ZL;2IO1S3O!t-%PO1S3QO2S3RQ1s!#I2+5g00jZS3S!su&!#T=+!#bH&Q1aQ1bO1!#X%'g00k^S3T!#cZ$m1S3U!tv3V!tv&2O7Q!t%+UQ1W!sC$g00nLS3VQ1B!s\0WO3O1S3WO!}^$!tL21AQ3WO1Q10Q!tI'oeS3Xg011?S3Y!sp0XO3S3ZO1O1Q1WQ!t8%!s6%S3[f0O2O3i261jpB0126O7!vm,VQ1oQ1s!ty&WQ3[O2O!#Op$1Q1FQ1A!u+3Y!u+%\O1S3]!#QU$!#\|$3]Q1FO3Q2t!se&!#M6&!t'&XQ3VQ3\!#Q'$^!#OZ%WQ3^Q3!zr$_Q34!#R--!|z'!sR'3_Q2yO2!s$'Q20!u=,X!#_%,!#hb,5!sK3W!#^o13`!z<$12TS3a!w+$13gS3b!~o0G!us,ZO3S3cO3!vC'!t&/^Q1d!s^$0g014DS3d!sl/3cO3!xS,Fn010!s#$20000!twAFO2S3eQ1sg014aS3f!#4H/!ta$g!ucB1YQ2cO1S3hO2S3i!sr%60S3jQ!sbG18O1S3kO2S3l!vO%7?S3m!sb'!s_>!#X;'yO1S3nO1S3oO1S3pO1S3qO2S3r!t[%8PS3s!sw&!xS,O2!ys$IQ!vk1!wY/[O3O3Q1JO3Q!#iO'!x:$Q!x5=\O3O3S3tO2!#]D+3!}p,Z!#87,!~s3!#]b&!}K&19[S3uQ3t!~\%!#XD&!vm0ZQ!#iN-2eO2S3v!ul%;2S3wg01<BS3xQ!~42\!#3\%!w%0!ss11YQ24O1S3yO2S3zQ1s!#XI+5!v[&0Q3C!#4_2]!#x5&1=ZS3{!vZ%!t2+\!#6b<@!#]C&|O1S3}O2S3~!uA%>oS40p,1vg01@>S41!tB3^O3O1S42!vH$5!t?A29O1S43O2S44Q1sQ!t$+AZS45Q!skI!z;,Z!#m7$46!vn&1S47O2S48!{3%C7S49!s{%!syIZQ!sq/:O2S4;!sq%DSS4<!sq'10Q1@g01F0S4=Q!v05_!wL+GKS4>f0!zE1^!uG@!#tM&!|c$4?!t]'!tc'@O2S4A!s\$5O1S4BQ!#y8%!sg/!s/$!#;y$!sb/C!{D+HfS4D!u,3`!#;4+!{T%i271opB1127!}m'!$$1&1J@S4Ep!#B~%\O2g01KLS4F!zD$Q1iQ1hO3Q!s6%^!|4-S!s<+_!#A[,\!s<+`!#=O+!#nP'!sB'a!#6;,eO3g01LQS4Gp,1v!uB3dO3O1p+02bO3f9g01M\S4H!sF$!#DD0J!sK%4!sA$!#4A4f0O3S4IQ1JO3i281ipB0128g01N:S4J!sP$JO2!#44/eO3S4K!xw%6O1!#4m@4KO3S4L!#4`9c!#4`JQ3uQ4L!#4[&!#60LfO3O3S4M!tN:d!tNPM!#Aa%!#HqAg!#Hq$d!#Hq9d!#Hq1g!#Hq9e!#JY7!umIhO3O3!uj:g!ujO!t1=i!t1$!v/$g01NTS4N!sC$!sI-jO3!z5'!u%8!z;%OO2S4P!ty-!zA%f1!{18gO4S4Q!vf%6!z6?Q!uw3!tn5k!tn%!v8+j!x|PO!#3Q&!t|>hO4S4!xd$eO6!t7,i!wI]4R!w<'!#8@/j!#DwFjQ3`Q1d!yTDlO3S4S!#D\5j!#D\-!#@j14S!#DWLjQ3eQ1sQ!#DA1!tF$T!u,7i!sT$jQ!sD9l!uK$m!sD'!sA/r!s_$s!sA&!#B}-!}zAm!}z%j!}z:j!}z2m!}z:k!}z6A!to,l!w|Gm!w|JoO3S4U!w|6m!w|?U!w|Mm!w|9!tF$V!u,7!w|+!sD8!w|+V!w|1m!w|-V!w|2!si/n!v6I30O3S4W!v66n!v6?W!v6Mn!v68!tF%X!up4n!v6-!sD8!v6+X!v61n!v6-X!v6/!{2B31!{2%n!{2:n!{2131!{2:o!#:-7!tm'30!wUJ2!#:9$!un131!wR>!sd/3!#ML$!w_H31!w_93O3S4Y!wA331!w_-!sD8!w_+Y!w_031!w_-Y!w_0!sg/2!uXJ4!uXO2!uX94O3S4Z!u:42!uX-!sD8!uX+Z!uX12!uX-Z!uX,!z7C5!z7$32!z7932!z725!z7933!z7A4!vwJ6!vwO5!vw97O3S4[!vY45!vw-!sD8!vw+[!vw15!vw-[!vw-!se/6!tY98O3S4\!t;46!tY-!sD8!tY+\!tY16!tY-\!tY'!xPC9!xP%6!xP:6!xP29!xP:7!xPA8!ux9:O3!uW49!uu,!sQ/;O3S4]!sT7!v,+]!v,19!v,-]!v,+!sc/:!t99<O3S4^!t94:!t9-^!t91:!t9-!sA$!w>E=!w>%:!w>::!w>2=!w>:;!w>A<!uX9>!w>6=!uU,!sQ/?O3S4_!ue1=!ue-_!ue&!sq/>!sq9@O3S4`!sq1>!sq-!sA%!vVBA!vV%>!vV:>!vV2A!vV:?!vVA@!u89B!vV&!sN+A!u5,!sN/C!v~,10!#Wv$O0Q1O!s4%O2S4a!u4$0Q10f1f0O4g01OGO3S4b!t',EQ1WQ1if1O2S4cQ1sQ1vQ1:Q1wQ!$Q8+1PTS4dQ1zf!#:Q%S4eO5!#XS$!#Xg$i291r!s1$9!wl0B!t,%Q!#]#$f!t-$X!#F>6!sP+!#Zc$3pO1S4gO1S4hO2S4i!s`F3QO2S4j!sP$Y!#\93!#[\-!#\Q01[O1S4kO1S4lO1S4m!#[w0!#\%-n!tI;GO2S4oQ1s!$<t+!uU=9O1S4pO2S4q!#b;$Q:S4r!t%;qO2S4s!sO%ROS4t!vW@!s%%!uD%uO1S4vO1S4wO1S4xO2S4y!so%SeS4zQ4t!tv<!#b|${!vk$!#`59!#_|$S4|!s,%}O2S4~!u<;}O2S50Q1sQ4z!sx4ZQ!sk%O2O1S5!ta;2FO2S52!sj$A!t6;hO2S53!u,?!xi,\O1S54O1S55!xU-2S56!t+;kO2S57!t+94g!u~$58O2S59!sh;yO2S5:!u:$;!u^;SO2S5;!sJ$8!sJ;VO2S5<!x;%TBS5=!sO$g01UZS5>!sZ9eO2S5?!|-'Z!s%?2BO!{i95@!#4I-!z:12dO1S5AO1S5BO2S5C!}A13!}%-!}82l!t<9O1S5D!#p?0!s$9!#7wBE!#7w$B!#7w9B!#7w1E!#7w9C!#7w5U!#6`$Q!#6S-GQ!#6I$!#5|2!#5w5EQ!#5l?EQ!#5Q?EQ!#5F$!#4G3EQ!#4<?EQ4q!s^$r!s?5s!s?$t!s?5y!}t&!#3<5EQ!#31$!~^4EQ!~S%!~34EQ!~$:EQ!}u%!};4EQ!}0%!|j4EQ!|_:EQ!|T:EQ!|I$Q!|D&Q!|?2EQ!|4%!{R1EQ!{7%!zPJ!sw/F!xSAF!xSAF!xS;F!xSAF!xS;F!xS;F!xS@F!xS;F!xS;F!xS;F!xS;F!xS;F!xS;F!xS;F!xSAF!xS8F!xSN!#3{BI!#3{$F!#3{9F!#3{1I!#3{9G!#Dt@H!yrAI!yrAI!yr;I!yrAI!yr;I!yr;I!yr@I!yr;I!yr;I!yr;I!yr;I!yr;I!yr;I!yr;I!yrAI!yr8I!yrO!su/J!x2AJ!x2;J!x2AJ!x2;J!x2;J!x2@J!x2;J!x2;J!x2;J!x2;J!x2;J!x2;J!x2;J!x2AJ!x28J!x2L!~|CM!~|%J!~|:J!~|2M!~|:K!~|AL!yQAM!yQ;M!yQAM!yQ;M!yQ;M!yQ@M!yQ;M!yQ;M!yQ;M!yQ;M!yQ;M!yQ;M!yQ;M!yQAM!yQ8M!yQM!ss/N!wi;N!wiAN!wi;N!wi;N!wi@N!wi;N!wi;N!wi;N!wi;N!wi;N!wi;N!wi;N!wiAN!wi8N!wiJ!~:CQ!~:%N!~::N!~:2Q!~::O!~:AP!y0;Q!y0AQ!y0;Q!y0;Q!y0@Q!y0;Q!y0;Q!y0;Q!y0;Q!y0;Q!y0;Q!y0;Q!y0AQ!y08Q!y0K!sq/R!wNAR!wN;R!wN;R!wN@R!wN;R!wN;R!wN;R!wN;R!wN;R!wN;R!wN;R!wNAR!wN8R!wNH!}VCU!}V%R!}V:R!}V2U!}V:S!}VAT!xmAU!xm;U!xm;U!xm@U!xm;U!xm;U!xm;U!xm;U!xm;U!xm;U!xm;U!xmAU!xm8U!xmI!so/V!w,;V!w,;V!w,@V!w,;V!w,;V!w,;V!w,;V!w,;V!w,;V!w,;V!w,AV!w,8V!w,F!|rCY!|r%V!|r:V!|r2Y!|r:W!|rAX!xL;Y!xL;Y!xL@Y!xL;Y!xL;Y!xL;Y!xL;Y!xL;Y!xL;Y!xL;Y!xLAY!xL8Y!xLG!sm/Z!vj;Z!vj@Z!vj;Z!vj;Z!vj;Z!vj;Z!vj;Z!vj;Z!vj;Z!vjAZ!vj8Z!vjD!|6C]!|6%Z!|6:Z!|62]!|6:[!|6A\!x1;]!x1@]!x1;]!x1;]!x1;]!x1;]!x1;]!x1;]!x1;]!x1A]!x18]!x1E!sk/^!vO@^!vO;^!vO;^!vO;^!vO;^!vO;^!vO;^!vO;^!vOA^!vO8^!vOB!{XCa!{X%^!{X:^!{X2a!{X:_!{XA`!wn@a!wn;a!wn;a!wn;a!wn;a!wn;a!wn;a!wn;a!wnAa!wn8a!wnC!si/b!v/;b!v/;b!v/;b!v/;b!v/;b!v/;b!v/;b!v/Ab!v/8b!v/@!zuCe!zu%b!zu:b!zu2e!zu:c!zuAd!wN;e!wN;e!wN;e!wN;e!wN;e!wN;e!wN;e!wNAe!wN8e!wNA!sg/f!ul;f!ul;f!ul;f!ul;f!ul;f!ul;f!ulAf!ul8f!ul>!z:Ci!z:%f!z::f!z:2i!z::g!z:Ah!w3;i!w3;i!w3;i!w3;i!w3;i!w3;i!w3Ai!w38i!w3?!se/j!uQ;j!uQ;j!uQ;j!uQ;j!uQ;j!uQAj!uQ8j!uQ<!y\C!$\\$3!$\\93!$\\13!$\\93k!y\Al!vp;m!vp;m!vp;m!vp;m!vp;m!vpAm!vp8m!vp=!sc/n!u6;n!u6;n!u6;n!u6;n!u6An!u68n!u6:!x~B4!$ZP$3!$ZP93!$ZP14!$ZP93!$ZP@40!vU:41!vU:41!vU:41!vU:41!vU@41!vU741!vU;!sa/2!ts;2!ts;2!ts;2!tsA2!ts82!ts8!xHC!$Xa$42!xH94!$Xa14!$Xa94!$Xa@44!v:;5!v:;5!v:;5!v:A5!v:85!v:9!s_/6!tX;6!tX;6!tXA6!tX86!tX6!wjC!$W{$4!$W{94!$W{14!$W{94!$W{@48!uw;9!uw;9!uwA9!uw89!uw7!s]/:!t=;:!t=A:!t=8:!t=4!w4C!$Wq$4!$Wq94!$Wq14!$Wq94!$Wq@4<!u\;=!u\A=!u\8=!u\5!s[/>!szA>!sz8>!sz2!vVC!$Wq$4!$Wq94!$Wq14!$Wq94!$Wq@4@!uAAA!uA8A!uA3!s_5B!s_8B!s_0!uxC!$Ir$4!$Ir94!$Ir14!$Ir94!$Ir6!t~4!$Dh74!$Dh0!sW0!$?l74!$?l-!uUC!$?L$4!$?L94!$?L14!$?L94!$?L@4H!tv8!$:p-Q4!$\Z$F!s+$!&4>'g01V6Q10Q3X!%=W14MO3S5EO1S5FO1!%He%5EO1O1f0O4Q!&4p'i2:1zpB012:Q4J!uV,!sF&2!%HT44LO3S5GO1O1!uR$!%+1%!t`+WKS5HQ5G!sl-3S5IeQ5Ig01X_!w745!s|$!$7R94!$7R1!uO%JO5S5K!w06!$7X'S5L!&3l$Q1f!&,@/2:O1S5MO2S5NQ1nO2S5OO1S5P!w_$S5QQ1;Q20Q21g01YkS5R!$`C$f0O2S5SO2Q2>Q5Sg01[9S5T!|j$4HQ1=!tP&M!tP%f1O4S5U!s>$@Q1=f0g01\GS5VQ1<!%00'7S5W!sd%!sa$f1O1Q5Wp+01of1f!%ui&!tQ+1O2S5X!tQ&XQ!tL%eO2Q5Ug01\iS5Y!tQ&^!tQ$g01^5S5ZQ1}Q2CO2S5[!%|[&}O2S5\!%N$%2CO!%vB&2D!%</&!%vB%5]!%NM&!sY$^Q5>g01^]S5_!s}%f!uC%000i2;2Ha!uO$;S5`Q!sS$!t1'!s~/!sF$ag01_AS5b!%<h,VO2S5c!sY'!%vq/1F!sE&d!s4'W!tx3eQ!ua&LO2S5fQ!uV,L!uV,M!s\3g!tv&!uF&L!uF,!u@'h!u@1M!u@3iQ5b!%>g,FO2S5j!sT'Z!u;3!sE$k!s4'_!t]3lQ5b!&+C,!sT$m!wI'!&6V'Q!sh,G!sh3n!u}'pO2S5o!u}-p!u},q!s\3p!u}1p!u}5q!u}1q!u}3r!u0$X!x:0s!u0'X!u0,!x/+h!tR3t!sh$|!z%&u!sb'|O2Q5^!s4'~!s\3vQ10Q1Lg01`2S5wO1Q1>Q5wO1g01`^S5xQ10!|I%yg01a<S5z!#4Z&aZS5{g01b>S5|!s;'biS5}g01cHS5~Q5~g01chS60g01dHS61Q!sQ&Q5}Q!sG$Q!sB%lS62!$mA$eWS63!#7W$O2S64g01f:S65g01faS66!sA$4O2S67O4g01gDS68O7S69Q5VQ5~O1Q!t59Q!t0$Q!sx$gdS6:g01hKS6;!s<$7Q!tD&]O2S6<O3S6=O4Q68O7O8g01hn!sz+60O2S6>g01iPf0f2Q!%DV%RO!%RT%g01jBf0f2O2Q1RO3dg01jn!uJ%f1O3O4S6?i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1!yg$?S6@Q1!&1s%f!t]$A!xQ'Wf!%b'%6B!y{0?S6Cf0!yc+p+02fO2S6Di2@7__arith!t9$@i2A6__sat5!s6$Ai2B!s6%6!s6$Bi2C!s6%7!s6$Ci2D!s6%8!s6$Di2E!s6%9!s6$Ei2F7!s6$10!s7$Fi2G!s7&1!s7$Gi2H!s7&2!s7$Hi2I!s7&3!s7$Ii2J!s7&4!s7$Ji2K!s7&!tt%KS6EQ4Hg01kMS6FQ1dQ6F!v2$WQ1^g01klS6Gf!&JY$6H!&:V%4pO2S6IO2i2L1n!vz$LS6JQ5[Q5]Q5`Q5aQ5cQ5eQ5fQ5gQ5hQ5iQ5jQ5lQ5mQ!#35'!sn%K!#35+4!#35+6I!}'26L!#35/4!#3546M!#35/!sh0!sF$NQ5oQ5pQ5qQ5rQ5sQ5tQ5uQ!~,'Q!~$/Q5yQ!}l&Q5{!|$9!|?@!|/12eO2S6OO3S6PQ!}M$lLS6Q!sJ$!|P%}O2S6RQ12!$ks$3S6S!|X&S6T!}[J!tB%=!sy&4BO2S6UO3S6VQ6:Q!t=&RQ1:O3S6W!t,+XO8Q6>Q6?!|d%!|X%!|O%!|G'Y!|G'Wf!uC'Z!&5`$6[!yF&6B!t@&\!wA$S6]!|V1^!|V2dO2S6_!|K%!|A%!|7%!|,%!{{%!{q%!{f%!{[%!{P%!{E%!{:%!{/%i2M!{@&!|~%Mi2N!s7&!}#%NS6`g01loS6aQ1<Q1!u;$bg01mOS6cQ!&PA/6dO6S6eQ4HQ!{|+1K!#AS%1^!#AS%2O2S6f!zq%6fQ6HO2O2O!#3s$L!{tO!zT9p-0p-!$~L%!s%+g01n`S6gQ5wg01o@S6hg01olS6i!sD$20US6j!sR$rO2S6kQ!s?$Q!s:&qO2S6l!s4'bO2S6mO3O3g021>S6nO2!{o'O3!#:s+21jS6oQ10Q!#:y$!uo$pf1Q!s;%!sA/5O2S6qf3g022HS6r!#H]$4S6sf5!sI&4O2S6tO4O4!|pBg022fS6u!sB:3JS6v!sB7f7O6!|8B!#;W$3!x^+wQ65!}@'!$u84!%#Y4ZQ4v!$u;:O1S6xO2!#;N&7S6y!}v+!#3QW!#3H$8O2S6z!~#$7!t&&!s}D9!tGa4!v4$!vJ%j!uH+!szl2!y^${!s}h;!s+-z!vQ&5MO2S6|O3!va'<O2S6}O3S6~!vf$!uP%yO2S70!tT2g023nS7!tB:u!tpV=!tA$w!t6'!zy:8O6S72O7O6O8!s$,!#7E@i2O4__x2!s4$Oi2P4__x!#OU$Pi2Q4__x4!s4$Qi2R4__x5!s4$Ri2S4__p!#4_$Si2T4__p!sl%T!#4'7Q20f5Q2>f1Q!{H$2S73Q21Q28f!&FR'f2!s0+7O2S74Q74!#?8&WQ28!w\$!wQ%75f!%_}%!sF$f6!#Ba$76f7O2f<O2g024RS77!#>G-!s+D12?!s+$O!s+$P!s+$Q!s+$R!s+$!&CS$Tf!#:n$vQ1:f=O2S78!#A'$Q4B!#]T$1Q30Q78O2S79!#N&,!%nK'!#MG&7!&L'+f<p+03Zp+02fp+02np+036p+03BO!wx%!#;0eQ6bQ6dO6O7O6!#W,+M!#W,'7:Q5PQ1tf1O4Q5YQ7:Q5O!s6$!#:1d!xu$!#A_q~!#5%/S7;!#KXJ!s^$;!#;<$4oS7<!s=$7Q6|O3S7!#A<&1nO2S7>O3S7?!#Ka'!#@}A7!#JF$1Q75f0O2S7!#JF+Q1ff1!#3`$7B!t'&C!#JQ17Df0!y6+!xl%2S7E!xokS7F!#@#&s!#H}+5OQ!#Hx'7G!#F|%012LS7H!xgN6KQ6LQ6MQ!#GT~!#GT47Q65Q!#Fp+7I!#FpN7?!#8/&VO2S7JO3S7K!y4$W!x`LL!sf$>f0!#FT$7M!vu&7C!s|&N!#Jo2?S7O!xV2@O2S7P!xVk!s+$M!s+$NQ!#F3%tO2S7QQ6!%By$!#bk%O2S7RO6S7S!y-0!#F/'5OQ!#E},7G!#E}~!#E}%Q6gQ5wQ6h!#EU&l!#E^0!%i-$O2S7TQ6mO3S7UO3Q!#EV8!#E</!s+&tf5Q!#E3'f2Q6sO4f1!s9,!zLDy!#@Tk3n!#APt16!szv[!szL!#7&,!#A8m7?!#A80!#@u2!}YA!#@k$!#@c$!#@[$!#@S$!#@K$!#@C>73!#?v%5O2S7VQ!s%%!#8+$4!#?f,Q1ff5!#@,$1nO2f6O2f;O2Q!#?fK!#?`O!#?V$5O!#3e%WO2Q79!#cS,!#?W378!#3r'f<!#?I7!vT%!#?If7QQ7R!#?I$i2U2Hx!v~$Ui2V1!s1%VQ3?Q5QO1S7XeQ!s&-g025RS7YQ3AQ5LQ3BQ1d!&0a%5EO1S7ZO1S7[!#?y$Q!sN$!#pT$!sP%7[!#m`$p+01l!#@>~!#@>?9!#?iSQ67Q!#9o$\!#9iK]!s^$!#ba/!xz%^!#9^2_f0!y#+p+02lO2S7`!x\kS7a!#>_~!#>_h!#_51\O2S7bO3S7c!#>x1d!#>xO\Q6UO3S7e!#>m/S7f!x,CQ!#^N-!t\$g!#>x%h!#>x&!#Ji$S7i!#^N$7j!xC/!x@2jO2S7k!x@k!s+$!#>x%S7!|Vg6@Q6CQ!#`=lS7m!#_C,J!z>r6YQ!#bM3bO2!u3k!s+$!#Bw'!#NL$S7n!#ad/!&oo$1WQ3BQ6G!'2'$7oO2S7pQ1!&Hr%6HQ3BO2!#Hw&!#5Ei!}25!#Aj%p!#AW-S7q!#_dD6aS7r!#>#Uc!#X91!~8FwQ6OO3S7s!#Ot1tO7S7u!#?u+!t]We!#7M,wQ6<O3S7v!tkN7v!#3+%wQ6:Q!#80+7!#@BH!w\&!y$%7gf!#}0&Wf!&F^%7x!#Pt$yO2S7z!sO'iQ1Wf2!#Xa%{!sZ'Q7{!#3]%|Q7^O2!#8y0!#?e$!{`-!#3k-3bO3S7}!to$@i2W8!#s2%!#j>$Wi2X!s8'!#tA$Xi2Y!s8'!#tC$Yi2Z!s8&4!#tD$Zi2[!s8'!#tE$[i2\!s8'!}$%\i2]!s8'!#tG$]i2^!s8'!#tH$^i2_!s8'!#tI$_i2`!s8'!#lA$`i2a!s8'!u&%a!#XZ'=Q7aQ!#5@g7@Q7DQ!#O+lS7~!#NT+!#T9s7LQ!#Q<3>O2S80!u6k!s+$!#9B&81!#DI&S82!#W'0!zs%pQ5O!zi%7G!#53q!#IP,!#561!#4yC!#4]F!#\,$!#\3%w!#\3$83Q6}O3S84!#4>&85!#49k83Q7>O3S86!t'+!#g<;4O6S88!#3wJ!#M%%!vN+21Q7gQ1fQ7B!#eO$89O2S8:!#3p-Q1ff2!#]n$8;!#]n$8!sQ$=f3!#3j6!#L?$f!t'%W!xY$!'8u4p+03CO!~@%!#K]n=!$?Z$Q5Q!#JU'O5S8>eQ!s&'!sF2!&U&0Q5KO3S8?O1S8@O1S8AO5eQ!#Kz+E!sY$FQ7ZO1S8B!#Kr5!sH$8B!#Kr+k!#BBk!#INm8C!#IN~!#INJ!#H`-X!#G}F7hQ!#~z0Q!#G@y8DQ7mQ!#C?;EQ7oO2S8E!#C7/E!#C7~!#C7%!#5#D!#AIa!$+?$!#A;I!#A,$!$7?+!#A,P!#@_'6\Q!#@U&7|Q6B!#@J8Q!#@/&!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$!#Kf$!|P%!#>[-8CQ8DQ7~Q!#:T78E!#:T/E!#:T~!#:TN!#9ca!xS%!#9U,FQ!#9:\!#8|'6\Q!#8g$G!#8gHE!#8g~!#8g>!#7J%O5S8HeQ!s&'!sF23FQ8@O1!#8N0H!s@$I!#8N%I!#8N5!sH$8I!#8N+j!#]B~!#]Bu!#Y=$3GO2S8JO3S8K!#]MIQ!#]J3!sk%L!xz1!#:eoM!#:e~!#:eV!#PAD8K!#PA$8N!#t6OQ!#;E$!#9w$8L!#OP$8O!#t%3!#;X{P!#;X?H!#;X%Q!#;X/H!#;X~!#;X~!#;X-!wo%!#;XO!|B,!#;XY8O!#;X-8L!#;X~!#;X3MQ8P!#;X<Q!#;X/H!#;X~!#;X~!#;X1!xS%!#;X'!#;Uf8OQ8<O2!#;RHH!#;R~!#;R>!#:N%O5S8ReQ!s&'!sF23I!#;R5M!s@$N!#;R%S!#;R5!sH$8S!#;R+i!#;R~!#;R|LO2O3S8T!#;O\LO2S8U!#;O}V!#;O~!#;OyT!#;O%W!#;O]U!#;O%X!#;O~!#;O0Y!#;O?M!#;O%Z!#;O/M!#;O~!#;O~!#;O/W!#;OTT!#;ObX!#;O/U!#;O~!#;O3VQ8Y!#;O<Z!#;O/M!#;O~!#;O~!#;O2W!#;OtX!#;OMM!#;O~!#;O>!#:K%O5S8[eQ!s&'!sF23N!#;O5!'FX/!#;M5!sF1!#;S'h!#;S~!#;S|QO2S8\O3S8]!#;V\!sk$^!#;V}_!#;V~!#;Vy]!$2F$8`!#;V]^!$2G$8a!#;V~!#;V0b!#;V?RQ6GQ1sO1S8cO2S8d!#;^/R!#;^~!#;^~!#;^/`!#;^T]!#;^ba!#;^/^!#;^~!#;^3_Q8b!#;^<d!#;^/R!#;^~!#;^~!#;^2`!#;^ta!#;^MR!#;^~!#;^>!'ZV1S8eeQ!s&-g027ES8f!#;S%!'ZdC!'8V&UQ7ZO1O2S8g!#;y%!sj$!#;y$!slE8g!#<7+g!#3Af!yf2!$4|%!yk+!#7f@!$lL'!$lb$8h!yB$h!~o+!y;9Q2!uW-!sc'f!$&}kS8!#Su~!#Sun!$7:'8j!|aCS8kQ!#?5,f!w5$l!|M/S8mf0!yX+p!'L\$!vrmn!#??u!#4}V!#?7E67Q6wO3S8o!$FG/!#?zN67g028US8pQ10Q8h!sw$O3S8q!#@2O!#:b/!$FZ%!x%%rQ2D!$:S+g0298S8s!{u'f2O2S8tO2S8u!#@_3!#5~$f0!+@J,!xc-ZO3!xck!s+$!#@}'v!#@}>!#4g'!u:,!+BG,O2S8w!#A6-!+8M-!#A<r!yk5!$C3,!${u$3O2S8xO4S8!#FIDr!zD\!$[i$Z!#5s'z!$Bn$8{!~Z2|!#<oAoQ6:Q8z!#Ao'!#=e`q!#LJ+8z!$C@$8}!#CHG!s[&}!#]T%!$m{0!#>SOP!wr,!yX'f2Q2eO2f!+>a%8r!'%?$!#>p&uQ1Wf3!$C@$9!sJ&1WQ9!%0a$f1!#D58!s+$P!$CB/!|A63`!#?0/!#D\h@Q8iQ8nQ8v!#D_<w!#D_-!{y~!{y6!{_y!zi%!$>5-8z!$>5$91!$>5$92!z%H8!%&s0S93!{]n91!$>d$94!{]N94!#Q[$95!{]n8rQ1fQ8;Q2<!{S%1f!{h$!{^1Q1ff3!$?-$96!$?-$97!{i,7Q2V!{iGg!{i?f!{in!#Gs&@!'Xv$Q5Q!#FVGO7S98eQ98e!s^O!#G|'8@!|J$7eQ4HQ!%Wh1!s6+!t#%!$}x'L!%Z1'!%UP&99!w7$!%VQ'FO2S9:!tM4!'wR%29US9;Q10f0p+04KO3S9<O2S9=!tc$!'[?&!sI%1!t@$O3O!w}$!%Fm%9>!%U[%6O7i2b1l!s3$bQ!%[1%!tV+0!u1&99f0!t\9!tO%2S9?!tJ/!tB%1Q!t6,S9@!'^&%:!t4&!']@'!t4-!tI-!t;1f0Q!sg-1!+N/+!uE%A!$x?%!+SI'!%Xg%0f!t,%@!wF0N!wF5B!wF08tO2S9C!u`,!uM-M!'bV$O!%0H$:!#bv%7:!sg1!#B1+!#?n$9D!ss8L!sG$3S9E!#cN2MQ!sY-9E!#N<+T!uI%!#FCX!$rJ88j!#49A!$}j$!$[L&O7S9F!#5m'9F!#EdP0Q!wt&!v8%Q20Q8lQ2>f!#ET$9G!#EL:!xJ&f2!%Ie$212@O2!#U=+!$zE2!$z<$cO2Q!$z/5S9H!vUe!#N%F!vR'S9IQ88!%=>O!t,F8q!#J/'!#XjX!wC$!%7N,1O2S9JQ!#ga'2!{0/!+mY$9K!wg-!#Y;;>f!'jZ,2f2!|%+f1p+02KO!$[a$@S9L!$x6/!w^-!$cr-!s1%!#Uz$f3Q8x!%DbE!w}<!$TG85O6S9M!w<B!%DK$!%@6&S9N!%@;h7Q6{O3S9O!#PG[8qQ8hO3S9P!#P71!#>fN!y43!%=}$3Q9G!y7&Wf!xt$!#PR,Q9K!#YB+!%TY3!#>P4!y8,1!%>`'!~7+!y;2GO6!y;'Q!$SY$!$lw1[!#Vg&!#P',J!$mI7W!sP+!#GO%!#P]89CQ6G!%-Q'!{s$R!#PN-9C!#GM:!#GG-!#GA9!#G;+!#4^7!%/}1dO2S9SQ7TO3!#4l%S9T!s[4!%O:&9SQ!%N|$!sP&U!#5A+O3S9V!|c3!%0I&2!%0I,!|u56q!|u^9IQ9NO7S9W!|0C!#H#V9O!#QT/Q8|!%0-g!sw+S9X!sua!%Ju-5!%0}4!ujX!~:$!#S<I!#S-$!#8o+7!%0j`Q!z|2!#=L,4!#8e$Y!#SZ+1f5O2S9Z!#32$!s9$3!$p-$9[!#>4&>Q1Ff4O2S9\Q21Q75f6!#KE'1WQ1Wf4!#9r-5!t3%]!#ft,9^Q76!#46'76!$3`$9_Q9]!#KZ/!s+5!#4B6!%1T%!#?O,!%w`,!%IK&:!#4P+9!%IV'cp+03?O!$pf$!#^=S!#rF,9LQ9Q!$nt$!$lv17!#5?2sQ7H!$mH73!sP+!#L}%!#UW59R!#UW-!#5&n!#3o4!#=T,t!#3XK!#39~!#U`+!#U3/!#39\!%V-3!#36]!#4~+!#3-d!#VeI!#VW$!#3-{!~u+9ZQ1fQ96!#Vr,3!~j&!%<q'5!~`+9^!#W#%6!%<t+S9`!#?\+`Q2VO2!~ImX!~R2!~I4]!~If!#x=+!#T8$1O2S9ag02:2f1O1O6!#Q_+!%Ti&O3S9bQ!#PL<Q9aO3O5ei2c2H!+Q^$c!s+$6!#Wt+!#SZ:!#T00!s~-K!#Th1cO7e!#UD+JO2S9dp+01SO6Q9:g02:S!%KH+1S9!+3r'Q5QQ!#Wm59dQ!sz&!sK>!'~F$9;!y_$!#YF$!tL%3S9fO2S9gQ!#X;3!sO/KO3!u=0O7eQ5H!%?a$9hf0!tr/!#Ti-!&3u$8?O1S9i!#9_$j!tk41AQ9iO1S9k!tS-!&4v/!&7=;NO3S9l!#Y,%!&3<7K!&3<1NO3O5S9mO3S9nO!+WS/!s6%!+WP$!u],!#Zd5@!#YV%5OQ1sf0!#Wd&g02;4S9o!$#4%!sD$!s_,7~Q81O7Q9:Q!xB%!$$3&!+XJ$9:O5S9peQ9pe!sB4jO5!#^Q?!+Xx'9=O!+X[,9=!+X[:9:O2S9q!~_':!s_$S9r!+XL9!sU%sQ21Q9r!+XO/!up$b!#\s5!#WA%!tY&f0!tX/!tG-!#\`$t!tF-!t5&t!t55:g02<BS9uQ2{!u[,!tC,FO3S9v!t25!#SB,S9w!t9&S9x!t<-w!t<+S9yO2!$1cl!$#dT!#\D<!#Sq83O6!#;%,!$#kD!s+$!#QN&!wl$f1O2Q!$#n0!#Ph+|!v\+p+02O!#z7lg02<]Q9vQ9y!$5r~!%vC%yf2Q6p!#Ad,!#>J988!#]7Xw!#nY+6wQ64O3S9z!#>rG!#nY%zQ8zO3!sl08zO3!#?0+7!#]%Wtf!~'&f0!%G{$!#j+$!%;>+9{!xm%r!|w'!#\o59x!|t-!#:9&!xwl!u[$!#;J+!#4z+d!#4z/d!#3H9!sN$S9|!#3I4|!#3I/e!t$-g!t$0g!t$<gO2S9}!t$5}!t$2!#;I%!t/,k!t/0k!#7,;j!wN,j!s\$S9~!#7&:!sR&9~!tK2!+Ly34MO!+Ly$!&J_&L!+=d%4P!#:I%8p+01K!#;v2J!#>Q$4S:0p!&IF%!si+K!+>O=:0!+>B%!tX5N!tX2M!+8,/4I!#>J+!+7h3!tw,H!tw8KO4S:1p+04H!tw/L!+97=:1O!+9&?9u!#=r&!&@M,!%g7-5S:!&Pg+Q9b!v3/!tK$O2S:3O5S:4!sM0!ta&!#St%5S:5!sl1!+5g54OO3S:6O1S:7O5S:8!sX1!+2%&!sH%9O5S::!sH1!+-s&!sH%;O5S:<!sE-!+-j&!sE%=O5S:>O2S:?O2S:@O2S:AO2S:BO2S:C!#qN,!v56!#p|4!sL8!#q''Q!$%Ke8kQ8mQ6D!#43jS:D!$S;~!$S;J!&9IJ7\Q!$S,R!&8_$7^!$Rz4!%V}l!s+$!$8{&:EQ6EQ!&7T1!#]&+!y9'8cO2S:F!#g@-!&JB+O!$/mp!wV=!#UqV!wK&=!#=}HV!$,J1!wxE!#a9'!%w$%:G!#=Y%]O2S:H!#91':H!#`<$:I!$,N$!xE%!#k{,O1S:!wh%!$M>f!#_J+:DQ:EQ7FQ!%ux1!u/%:F!#^X-!xB|!$XBW!$=gV!#gW$!$36Iw!x\0S:KO7S:L!#\x_!z,%!$T3+!#E+E86!$4_$:MQ!$4_V!v~&!x=%6ZQ89!x=$f1f0O2S:NO2S:O!sE&7^Q8<!zQ+8<!zq&P!$4B:!$4<-!#sc,3iO3S:Q!zk-!$46h=Q:2eQ9uQ:4Q:B!#:n+!#=W$:3!#:b4!s@+!&_%%!zmf7]Q7_!#:SoR!#:S~!#:SU!%lOH6[Q!%k|0!#9y{S!#9y>3`!$zM$:T!$em/`!#9m~!#9mfe!#9mS!%e2,!#9mLQ:GQ4BO2Q!#9a&:IQ:G!#9W+Q!#9JxRQ:S!#9J<T!$e6/`!#9D~!#9DK!#7~D8!wlB!#7F$!%ixZ!#7&$8=!v?$P!%i5;Q!#6Ux4!#6U$5Q:A!#JE,!#L_-!#6Z%9o!#Ok2!sE&6EQ6`O7!s-%!xi<!&D4$7oO2!#?=/^!xq~!xqpF!xqG!%UdZ!xq&G!xq&!%U\;!xqx9uQ:8Q:@!#<D,eQ1sQ:7!#<D5!s@'!#Ot'E!#6c~!#:U?!$~H^2FO2S:UO3S:V!#NCN!&,m0!sk$W!#NM2!#>^mX!#R3~!#R3r!w%%:V!#F2%Y!#RAY1WQ:W!#EU%Z!#RL~!#RL0[!#?Q?e!#RF%\!#?Q/e!#?Q~!#?Qe!wJ&!#?QN!{u,!#?QN!#RC$!{u$]!$#s$!#?[-]!#?[~6O=Q:XQ:[!#?[<\!#?[/e!#9h~!#9hm!xHF!#P[I!#::$!xH-!#::U21Q:Z!#P1':PQ:W!#@5~!#@538!#@5$:Q:?!#:F,iQ1sQ:9!#:F5!s@'!#:F'A!#:F~!#:F{3hO2S:^O3S:_!#:F[!sk%`!#:F}a!#:F~!#:Fy_!#:F%b!#:F]!$68$S:c!#:F~!#:F0d!#:F?i!#:F%e!#:F/i!#:F~!#:Ffb!#:FT_!#:F[!{u%f!#:F4f!#:F~6O=Q:aQ:d!#:F<e!#:F/i!#:F~!#:F~!#:F/b!#:FT_!#:Fbc!#:F/`!#:F~!#:F3:!#:F$<Q:>!#:F,lQ1dQ:;!#:F5!s@'!#c+$|!#:C~!#:C|kO2S:gO3S:h!#:C\!sk$i!#:C}j!#:C~!#:Cyh!%'/$:k!#:C]i!#se%l!#:C~!#:C0m!#:C?l!#f6%n!#:C/l!#:C~!#:Cfk!#:CTh!#:C\!{u$o!#f@4o!#:C~6O=Q:jQ:m!#:C<n!#:C/l!#:C~!#:C~!#:C/k!#:CTh!#:Cbl!#:C/i!#:C~!#:C3<e!#::,rQ1sQ:=!#::5!s@'!#::${!#::~!#::|qO2S:pO3S:q!#::\!sk$r!#::}s!#::~!#::yq!#MW%t!#::]r!#MW%u!#::~!#::0v!#::?r!#MW%!%F%/3r!#::~!#::ft!#::Tq!#::\!{u$x!#MW4x!#::~6O=Q:sQ:v!#::<!%B'/!w{v!#::~!#:::t!#::Tq!#::bu!#::/r!#::~!#::3>eO4!s$,Q20Q:2Q:CO2ei2d4Csrv!sZ$di2e4Cinn!s4$e!$Fz+5Q!$I2;y!sL0!$2?$9d!'yz,!sc$!$Hz0!sY1!$Hw&5J!sB5!$Ha&!sB7!$H[&!sB&!s?,!$HU&!s?%O!$O='O2S:zeQ:z!uP$!u08!,er>!&Z%$:{!,es1!uV-!$M56{O3S:|!$M8>!v'8!$K|&!tC&}!v9=!sB7!$Kn'}!v9:!s?%!v9/e!-%3%1RQ1JO3S:~Q4N!s7'IQ1Ip-0!'y+$77i2f1bn0112f!u>'i2g1e!{`$gQ1{Q1Jf0O6Q77g02=7S;0Q!-#w':3!,yj-!%AN%b!$lrE!$mo1!-$w$f0O2i2h2H!%cl$hi2i1H!tV$iQ:~!tD,9?!tD69!tDRK!tD'!}o%S;1eQ;1!vX':|!-9cMQ9mO3O3S;!%3#-!thYQ;2!tf1!$iMB!$Qg%9Q3v!x}$wQ3xg02=VS;3Q3YQ9lO1S;4Q3uQ9<!t%$1!y]-99Q!-9F2S;5!#8c%b!t-+!vN$!t0/Q5F!sn/!sF&!sp2!tm;Q;3Q!t`$!wM,!sr%!tH$+01a!s|,M!s_0!'}P1OO3S;!-7I&!tY-N!tY5!$W`'!%G}'!,$d'S;7!$uT';8!tw3!tA2QO3S;9O1!u4&N!u4'S;:O5S;;!t4&;8!vv6<!#Jr%;7!t3&;:!#Jr2O!s@,!$B4l!#Jr~!#Jr&P!#JYV7x!#;}0f0!'9+'p+038O2S;!sd%!#Jaf;>!#Ja~!#JaK!#JVD!$0R+SO2S;?O3S;@!'340;A!#KON6P!#KO$;B!#KOS!'31'!tY$C!'31$;D!#Fk%7!#Fa$S;E!#Kd3!x:26O2S;F!x:k!s+$!#Kv&;G!|2f!%C76hO!%rxl;H!#Me,!'3=w!#Stm!s+$!'3-2;I!#Ow9v!#Ow$;J!#Ow/v!#Jz~!#JzK!#JoV;@!|4$!'Ie+tO7S;K!#Kk_!}0%!&o^PP!#KkX!w_%;Cf1O2Q7yO2S;L!s;'E!&25-7x!#K}8!%lx/!}y-hO3S;!y+%!#L@f!#Qj+;>Q!}zh!%?r6D!}zoN!#SY+!'/wxQ!'_Sl!s+$!}z'!'/b&;O!#Uk5;J!#Uk/!}o~!}o~!}o,!$b_+:KO7S;P!}of!#V\O!}oc!$a|$:NO2S;Q!}p,!#Vo,!}p?g!}p6mO3S;R!tG$!#W2p;;e!#FR,!#Fo/!#FX5!sF1!#F^$0!#jR~!#jR|yO2S;SO3S;!&`E]!sk$!&`E2!#Fon!&`E~!&`EK!#F%P;T!#F%%!&`ET!#El';U!#El%!&`E5!#EZzYQ;HQ!#AY;z!#AY%!&`E0z!#6h~!#6hK!#@hb!&`ET;!&`EY!#@V+!&`E/;!&`E:!#@;xVQ;YQ;NQ!#<:8!&`E0!xP~!xPOP!xPf!#;IO!xP\!#;6'X!#;6-!xP=!#:sw<eO4i2j2Zs!tk$ji2k2Zm!s2$k!$x%$n20!#fw$1012!#g$%!#f30!#\305F!#[v%J!#_h35Q!#[p5[O!#kw1!sv7Q9f!#^z-[!%;n0!sa83YQ8!-mZ&!sY'!#ce$7[Q3{O3S;\p+01af0!#b<,p!%;$$~Q1!-qY&!-oL%!#b:$]O1O2S;^!+h91LQ!-r3-Q45Q!sP'_!sP58Q1dQ49!sI$S;`!sG5;!sG$<!sG&aO!-q,%Q!-q$';6O1S;bO1S;cQ!-pt&S;d!-a}'4NQ4AQ!-p0$!-ob&Q!-o]34PO3S;eO1S;!v|$S;gO!'pU+!-oa,!to0M!v<1;c!-T`24M!v+5b!x+$!sM4!v%+b!#dr/!sD&!u~+!sD%!u{/;fO1S;hQ!-si34O!up<;9O1S;i!#hA$!u]5!#f@,B!uY2h!#pF09B!uW5f!uW2!sK$!uU+f!#gI1B!uS-f!uS5iO1S;j!uS2!#fL+P!#fL+k!#fL+l!xaHRO3O1S;m!u|;O2!+gi-O!v#2j!x34P!v%5m!xZ6P!v'-m!xZ4P!v,-m!v,4!u82S!u8%nO1!xl6R!u{HT!si%o!xyDp+04Q!uX5n!uX6Q!uX-n!uX4Q!uX-n!x_5oO1S;p!uF6S!uFHU!uF%q!uF9!z6,!yX+R!&5}3;r!xY2p!{51;r!u}5o!{Z3;r!u{-o!{Z1;r!uy-o!uy5q!x>4!t},T!t}3!v4HV!v4%s!{QIS!uV5q!xU6T!uX-s!xU4T!uZ-s!{/C!/;3$;t!{/8V!uYHX!si%u!xgB!y:$!u/-!,Mr34U!u/-t!wc5uO1S;v!tu6W!tuH!/;g$;w!tu7!z\6V!z\5x!z\2v!z72x!x+5u!z\4x!uy-u!z\2x!uw-u!uw5w!z\>X!z\XZ!v2%y!z\IW!u1-w!x+4X!u3-y!z5C[!tG%z!z58Z!u2H\!si%{!x>@!xg$!tg-z!vt5{O1S;|!tU6[!tUH]!tU%}!tU5!yk6Z!yk5~!yk2|!yF2~!yk5{!yk4~!w`-{!yk2~!uu-{!uu5}!yk>\!ykX^O!/461!yh=[!tj-}!yJC_!w0$<0O1S<!yM7^!tlH`!sl%2!wv6!$$A4]!#@s'<!wy,<4!wy1<1O2S<5O5S<!#J#,<4!x#4<0O!sQ$7O5S<8!sQ1!x,'!uU%9O5S<:!sH1!vG'!sH%;O5S<<!vM0<2!x9-S<=!x<3!,^6'S<>!x?Pa!x?'S<?!vQ1S<@O2S<AO2S<BO2!#by%<3!v?&<5!#bs2]!s@,!#bm$=!#bm~!#bm|}O2S<CO3S<D!#bm\!sk$E!#}\4!&x\,>O2S<!#_$kS<G!#c#~!#c#J!'/nP<D!#c#$<H!#c#S!'/n'<E!#c#$<I!$%m7!w7-<O2S<!$I^k!s+$!#c9&<K!$%mx36O2S<L!u&kS<M!$%p~!&Gd434O!+6/~6S<N!#gL9~!#gL$<O!#gL/~O!#w6~!#w6K!'43`!|<%!#gLO!#4y+!#azP!'43'<I!#gL-<!'p+%!|y,!s+$!+3::44O3S<!+/s-!#ggj<GQ!}1h!$$|6RO2S<!$PC-!}1bR!$%#~!&CV5P!}1z!$%6&<!$W{6<O!#kz/!|~p!'8a~!'8aA!}%%!'8ao<I!'8aM~!'8a:U!'8aw<6eQ9uQ<8Q<B!#D#+!#Fr$<!%M>3]!s@,!#D#$9!#D#~!#D#{43O2S<TO3S<U!#D#[!sk%V!#{o1!#CmnW!#Cm~!#CmyU!#Cm%X!#Cm]V!#Cm%Y!$#n4!#C[zZQ<MQ!#?H:44!#?H%[!#?H-44!#?H~!#?H~!#?H/X!#?HTU!#?HbY!#?H/V!#?H8Q!#?,xWQ<ZQ<RQ!#:r8[!#:r-!xPq!#:r~!#:rBX!#:rtY!#:rL44!#:r~!#:r5!%Mj$<:Q<A!#:r,8Q1dQ<9!#:r5!s@'!#:r$5!#:r~!#:r|7O2S<\O3S<!'`Q\!sk%^!#:r}!'`Q~!'`Qy<]!%:J$<!'`Q]<!+f[%<a!#:r~!#:r0b!#:r?8!%:J$<c!#:r/8!#:r~!#:r~!#:r/!'`IT<!'`Ib<!'`I/<^!#:r~!#:r3_Q<b!#:r<c!#:r/8!#:r~!#:r~!#:r2!'`It<!'`IM48!#:r~!#:r5!%N>$<<Q<@!#:r,;Q1dQ<;!#:r5!s@'!$o6~!$o6t!#:r1:O2O3S<d!#:o\:O2S<e!#:o}f!#:o~!#:oyd!#:o%g!#:o]e!#:o%h!#:o~!#:o0i!#:o?;!#:o%j!#:o/;!#:o~!#:o~!#:o/g!#:oTd!#:obh!#:o/e!#:o~!#:o3fQ<i!#:o<j!#:o/;!#:o~!#:o~!#:o2g!#:oth!#:oM;!#:o~!#:o5<e!ul$=!'s%$Q<>!$$T/<?!#:r%!'sG'_!sF3!#:x$2!$P%$!~;g!x`2!'s4PUQ6:Q6!#Xi&!w};Q21Q4!,i/$!'rrm<k!#=u~!#=u|@!#=u$l!#=u\@O2S<mO!#~J>@O!$t9l<n!#>+~!#>+ylQ!'rG$6U!w>'CO2O3O3S<o!#>?]mQ8s!{2$CO2S<pO2S<q!#>J5!#BIk!s+$!#>J'r!{Xf!$&d68!yDm!%,P~YQ6^Q!$+\l!s+$!$&O1!#BE9AQ!xZ%s!#BE/A!#BE~!#BE~!#BE/o!#BETl!#BEbq!#BE/m!$&LP6!&zL/!#B]h@Q<kQ<nQ!|qh!$&L6T!|qu!%+G{!$+Dl!s+$!$&71!#F[6s!#F[/A!#F[~!#F[~!#F[2o!#F[tq!#F[MA!#F[:W!#F[u@i2l2Ho!u0$!'oZ$7!%[=&i2m2T!&~A$mi2n2T!,v#$n!$oF'11!$oF1!sF$ii2o2T!'<k$o!sREp2T!yK%p!sREq2T!,eq$q!sR=i2r1a!u[$ri2s2H!$qK$sQ;\!$Kc+99!$IK%!$nP/Q99!$+a%!$n=/!s=$8Q1dQ!$n3/!s=$;!s=$!$n%%!$m_&Q9B!#Iu/!$m5:!s:%S<teQ<t!$ps&8AQ!0dt/!tz,!$NT&!$pe$nO1S<!$ZJ3!u8+!$O%,!sK8!$N{'!$Zo1!uK+4<!sB'1!$R>8!'CU/;6p!'&X$!'CE7LO4Q:6O5!$NS$!$Tj2!vL2!$O96!t:1ep+04!16394!16314PO3!tG'!$U5:!s:%eQ9u!}m&!/z>&!ti$!/z<FQ5Q!/mq3S<v!sF1!/b;1S<w!sF1!/WG'S<x!s@1!/M11S<!%bh0!/C]+S<z!s@1!/:g'S<{!s@1!/2O0S<|!sE1!/&w'S<}!s@0!-{}+S<~!s@1!-ua'S=!${00!-o{+S=1!s@1!-js'S=2!s@1!-fI'S=3!s@1!-bU'S=4!s@1!-_?'S=!{:$!-\a,!sF$!-Z6'S=!'I2,!-Z7+S=7O2S=8O2S=9O2S=:O2S=;O2S=<O2S==O2S=>O2S=?O2S=@O2S=AO2S=BO2S=CO2S=DO2S=EO2S=FO2S=GO2!yk+fy!#UW%3!tJ%p!'|g$WQ5Nf1O!v\%eO5Q!'9j$!09I,!%`a+!0pO-A!$};%1S=HO4S=I!sV+f3f2O4S=J!':N$!ss22V!sn&3!03T$=KO4S=LQ!sU:1Y!1&N$=M!tM01ZQ2!0s[&!sl$NO4S=O!sl?kO1S=PQ1YQ26O1S=QO4S=R!sX>3JO1S=S!tF,!08~&S=TO4S=U!sb?oO1S=!ua'4w!s]%WO4S=X!s]>4?O1S=Y!tA,!04^&S=ZO4S=[!tA?OO1S=\!sb&5!wf$S=]O4S=^!s]>2!u\$_!xK1J!vw,`O4S=a!sg;3h!x<'P!sU%bO4S=c!t>>54O1S=dQ4}O4S=e!v'?uO1S=fQ58O4S=g!sP?lO1S=!tY+K!tY%iO4S=j!s]%7!#6m'!s$3Q!'AZ$=i!'j;%f3Q=HO2O2f1!t8&!{A/4f3O4S=kO3g02?3S=l!tZ$0!s+$!#Kx&10f0f0i2t1pn200112t00012012:12:pB012gS=m!t$05f4O4S=nf0!0i='=Hf4O3Q!t2=1!t,?o!t,06f5O4S=pf1!t,+!~5&f6O3!s827!s8+=H!s3$4N!s3%Q10!vN,!+Au$f0!vN&!#CD$S=q!#aTD!'M4V3!tP$iO2S=rQ6:!s7'HO2S=s!#GR%S=t!slA=sQ6:Q!sV+!#b[>!u\&!t0&u!s4$H!y1'!#bn%f8f0O6!#DM&u2_!%r%$uf0O!,_X$i!s0,i2v3Hi!-SY$vf0O1!{1,=LQ=k!{B/=O!s73R!s73U!s73X!s73[!s73^!s73a!s73c!s73e!s73g!s73j!s7%!|n?!u]/n!u]3n!u]3n!u]3n!u]3n!u]3n!u]3n!u]3n!u]3n!u]3n!u]3n!u]3n!u]>!{{,5!{{%5!y@+!us-p!~'/=mQ=L!}V,7f6O4S=v!~]/K!}Q$!sX,o!sX08f7O4S=w!~0-2Vf8!}q+2Vf9!}~,K!s3$!}~&KQ!}\z!}Q0KO2S=x!#[hG=x!}NUK!#UQ$=K!}K3:!}K,!}E=!}>8O!wj%!zN0p!zN3p!zN3p!zN3p!zN3p!zN3p!zN3p!zN3p!zN3p!zN3p!zN@!uJ/v!uJ3v!uJ3v!uJ3v!uJ3v!uJ3v!uJ3v!uJ3v!uJ3v!uJ3v!uJ3v!uJ<!|p,!+Ky$f7!|p4OQ=w!|p3O!|>,9f8O4S=y!|p/N!|>$!|p0!sX-:f9O4S=z!|p-=Mf:!|c,Mf;!s3,N!s3$!|p&N!|p~!|p,NO2S={!|pI{!|pUN!|p&N!|p3<!|p\R!wj%!z;0w!z;3w!z;3w!z;3w!z;3w!z;3w!z;3w!z;3w!z;3w!z;>!u7/y!u73y!u73y!u73y!u73y!u73y!u73y!u73y!u73y!u73y!u7:!|J,!'HK%9!|J4RQ=z!|J3R!{p,;f:O4S=|!|J/Q!{p$!|J0!sX-<f;O4S=}!|J/Pf<!|=,Pf=!s3,Q!s3$!|J&Q!|J~!|J,QO2S=~!|JI~!|JUQ!|J&Q!|J3>!|J\U!wj%!z$0z!z$3z!z$3z!z$3z!z$3z!z$3z!z$3z!z$3z!z$<!t|/|!t|3|!t|3|!t|3|!t|3|!t|3|!t|3|!t|3|!t|3|!t|8!{|,;!{|%;!{|4UQ=}!{|3U!{J,=f<O4S>0!{|/T!{J$!{|0!sX->f=O4S>1!{|/Sf>!{o,Sf?!s3,T!s3$!{|&T!{|~!{|,TO2S>!+e2H>2!{|UT!{|&T!{|3@!{|\X!wj%!ym0}!ym3}!ym3}!ym3}!ym3}!ym3}!ym3}!ym:!ti->0!ti2!s72^!s73a!s73c!s73e!s73g!s73j!s7%!ti3!{V,=!{V%=!{V4XQ>1!{V3X!z|,?f>O4S>3!{V/W!z|$!{V0!sX-@f?O4S>4!{V/Vf@!{I,VfA!s3,W!s3$!{V&W!{V~!{V,WO2S>5!{VI5!{VUW!{V&W!{V3B!{V\[!wj%!yZ01!yZ31!yZ31!yZ31!yZ31!yZ31!yZ8!tV/3!tV33!tV33!tV33!tV33!tV33!tV33!tV4!{0,?!{0%?!{04[Q>4!{03[!zV,Af@O4S>6!{0/Z!zV$!{00!sX-BfAO4S>7!{0/YfB!z{,YfC!s3,Z!s3$!{0&Z!{0~!{0,ZO2S>8!{0I8!{0UZ!{0&Z!{03D!{0\^!wj%!yG04!yG34!yG34!yG34!yG34!yG6!tC/6!tC36!tC36!tC36!tC36!tC36!tC2!zb,A!zb%A!zb4^Q>7!zb3^!z0,CfBO4S>9!zb/]!z0$!zb0!sX-DfCO4S>:!zb/\fD!zU,\fE!s3,]!s3$!zb&]!zb~!zb,]O2S>;!zbI;!zbU]!zb&]!zb3F!zb\a!wj%!y407!y437!y437!y437!y44!t0/9!t039!t039!t039!t039!t00!z<,C!z<%C!z<4aQ>:!z<3!12e,EfDO4S><!z</`!yb$!z<0!sX-FfEO4S>=!z</_fF!z/,_fG!s3,`!s3$!z<&`!z<~!z<,`O2S>>!z<I>!z<U!+R'%=`!z<3H!z<\c!wj%!xy0:!xy3:!xy3:!xy2!su/<!su3<!su3<!su3<!su-!yn,E!yn%E!yn4cQ>=!yn3c!y<,GfFO4S>?!yn/b!y<$!yn0!sX-HfGO4S>@!yn-3hfH!ya+3hfI!yn,b!s3$!yn&b!yn~!yn,bO2S>A!ynIA!ynUb!yn&b!yn3J!yn\e!wj%!xf0=!xf3=!xf0!sb/?!sb3?!sb3?!sb+!yH,G!yH%G!yH4eQ>@!yH3e!xn,IfHO4S>B!yH-4}!xn$!yH0!sX-JfIO4S>C!#48-dfJ!y;,dfK!s3+4}!s3$!yH%4}!yH~!yH+4}O2S>D!yHID!yHT4}!yH%4}!yH3L!yH\g!wj%!xS0@!xS-!sO/B!sO3B!sO&!xz,I!xz%I!xz4gQ>C!xz3g!xH,KfJO4S>E!xz-58!xH$!xz0!sX-LfKO4S>F!xz/ffL!xz,ffM!s3+58!s3$!xz%58!xz~!xz+58O2S>G!xzIG!xzT58!xz%58!xz3N!xz\j!wj%!x@%!s</E!s<$!xT,!#wH$fK!xT4jQ>F!xT3j!wz,MfLO4!#8o-i!ww$!xQ0!sU-NfMO!#V`/hfN!xN,hfO!s3,i!s3$!#8l%i!xN~6:Q=r!xC'=t!#87GiO2Q=u!wi-P!wiR77Q;!$0n,L!wE%L!wE+!$0r%!sS$!&=6'002110!s3&!sF?1!sF31!sF~!sF~!sF~!sFd!x',2!x'%2!x'&!&VB&k!$BO%3O2S>HQ1!1T35Q!1T-$4!#=P$S>!-LS3PQ!s`%>!-LS%f1!$UI+!,;M~!#5R-!,;M'>JQ8!s-$!&Mz+!$bP:!/D+TQ7=!,_h$>L!#62&!,;^\!w^%1O2S>Mf!vx$NQ21Q75f!/p^+1WQ8;!wc%O!$Xz,!$N7&!$Y$4f4!xO$S>Pf4!+tZ+1p+03:!,;Y'>Q!wgq88!v`Bw!#9^/S>R!+{Sb7!wY$!/bC'2Q2KO1!+b8'!$pqN>L!%W\$>SQ6!,:vZ!xF0f!|v$1!wM&!#n_$f1Q2M!xC&WQ>!/7/$!,:kD!$^C%=if4O2!x>41!x>,U!&vK7^O!,:\JZO!,:\G!#31$4O2S>V!%Xe$>W!$ma->!%T}%!$cy4!$cs-!$cm$sQ!,+L-!,9m$9U!s/'T!#<6&!1oy$!z_&!,Z{D!z_:>JQ!z2G!$dLV!,c|$!,[a%=!,[S$>X!#B]G!{+%!,d/6!tn:!,9%D!/B+-!uCV!{k%!,8OO!#5`+!,+GU!xo,20Q>MQ!|=%!z,$9[!+NY,3O2O2Q!,7o'3!sL+!zS%1ff4Q5MO2f5O2S>Y!|m%!,7b&9_Q>YO2!|z4!}-=!,e0-f:!},,7p+03gp+02d!%$+$!/#A$!$hNG!%59,>QQ>U!$pm7:O!,7,J6O!,7,D>W!$nN-!}S/!/F;0!$mgS>!&cFC!,LVB!/S:$!yR0!#6lMB!/HO3>NQ2tf4!ua$NQ1WQ7B!1mG&!#6Z:!s+$T!#6`$1WQ>!%hH$!vP%!#<+1!#6g&!%4q,!$^l$;l!#A1'O5e!s;,1WQ1!$Tn$!sB'!sg$li2w2Fq!s2$w!#CA$!s+$7i2x1q!s1$xQ9uQ<vQ=G!#C$%5L!#6u$!%Z>$>ZQ!$dd,!#Bg2KQ!sF2!#Bm$r!%3$~!%3$>!#B@Y<\O3S>[!#<x'!y0A!s[$!%2x+Q7B!vI&\!xj1!/0vn>]!%2j~!%2jK!/]PO>[!#@w%^!#@w1!v}F!/]8&>\!%qU$>_!%2L4!/2ey>`!,}5>>Z!#?n%a!#?n/ZO!%-Q~!%-QK!#<pU!/?{$!#?#O!,de->b!#>>`!y2$!%/lO!}^,!%/lP!x1%7xQ1fQ1ff!/v@%>c!/3<$>d!#>9$!,fB%S>e!#:r&_!%0B->\O!%0BC!#;|-gO3S>!077$!%K|p>]Q>`!,{W;>a!#<w/!z\u!#3A<!xt^?!xtIK!xt2!#3UD!#CA->c!#7T%g!#<m$!s9%1nO2S>h!#MH+h!#3~%iQ>g!xa&!+rm%!xL&O1S>j!xG-!%Kqkv!%_b$wQ=F!#=$3hO2S>k!#=$Ak!#=$5n!#=$~!#=$u!#m}%!uf$lO3S>m!#=3]!sl$n!#=3}o!#=3~!#=3ym!#=3%p!#=3]n!|3&q!#=3~!#=30r!#=3?k!#=3%!%D^/>k!#=3~!#=3K!#;pbp!#;pTm!#;pX!#;B+!%D^/>n!#;B8Q!#;#xoQ>r!#;#<!%@H/!xPv!#;#qp!#;#Tm!#;#]hO2S>t!#;#$!#:t&>iQ>t!#:i+Q!#:\xw!#:\$xQ=E!#:\23QO2S>uQ1sQ4n!#:V5!s@'!#:P$j!#:P~!#:Pu8\O3S>v!#:E\!v=%w!#:E}x!#:E~!#:Eyv!#:E%y!#:E]w!#:E%z!#:E~!#:E0{!#:E?u!#:E%|!#:E/u!#:E~!#:E~!#:E/y!#:ETv!#:Ebz!#:E/w!#:E~!#:E3xQ>{!#:E<|!#:E/u!#:E~!#:Efy!#:ETv!#:E\!#5H$}!#:E4}!#:E~6O=Q<x!#:E$yQ=D!#:E3GO2S>~Q!%I%,!#:K5!sF1!#:Q$f!#:Q~!#:QvJO3S?0!#:Q]GO2S?1!#:Q|?2!#:Q~!#:Qx?0!#:Q$?3!#:Q\?!0/T%?4!#:Q~!#:Q/?5!#:Q?!&nv%?6!#:Q/~!#:Q~!#:Q~!#:Q-!wo%!#:QO!|C,!#:QY?4!#:Q-?1!#:Q~!#:Q2?2Q?5!#:Q;?6!#:Q/~!#:Q~!#:Qe!x'&!#:QN!x'-!#:QTGO2S?7!#:Q3?7!#:Q~6O=Q<y!#:Q$zQ=C!#aN3pO2S?8Q1sQ4r!#:K4!s@+!#:E$b!#aB~!#aB|pO2O3S?9!#:M\!vE%:!#:M};!#:M~!#:My9!#:M%<!#:M]:!#:M%=!#:M~!#:M0>!#:M>?8!#:M%?!#:M-?8!#:M~!#:M~!#:M/<!#:MT9!#:Mb=!#:M/:!#:M~!#:M3;Q?>!#:M<?!#:M-!xPv!#:Mq<!#:MT9!#:M\!#5H$@!#:M4@!#:M~6O=Q<z!#:M${Q=B!#Mx3qO2S?AQ1sQ4t!#:M5!s@'!#:M$^!#:M~!#:Mu:pO3S?B!#Ml]!v=$C!#:E}D!#:E~!#:EyB!#:E%E!#:E]!0h}%?F!#:E~!#:E0G!#:E?A!#:E%H!#:E/A!#:E~!#:E~!#:E/E!#:ETB!#:EbF!#:E/C!#:E~!#:E3DQ?G!#:E<H!#:E/A!#:E~!#:EfE!#:ETB!#Ml]qO2S?I!#:E4I!#:E~6O=Q<{!#:E$|Q=A!#Ml3xO2S?JQ!&&F+!#:J5!sE0!#:O$Z!#Mv~!#Mv|x!#Mv$K!#Mv]!vO$L!#:W}M!#:W~!#:WyK!#:W%N!#:W]L!#:W%O!#:W~!#:W0!0/S??J!#:W%!0/S/?J!#:W~!#:W~!#:W/!0/ST?K!#:Wb!0/S/?L!#:W~!#:W3MQ?!0/S<?!0/S/!xPv!#:WqN!#:WTK!#Mv]xO2S?R!#:W4R!#:W~6O=Q<|!#:W$}Q=@!#:W33O2S?SQ1sQ4~!#:R5!s@'!#:M$V!#:M~!#:Mu<TO3S?T!#:E]!v=$U!#:E}V!#:E~!#:Ey!+M&%?W!#:E]!+M&%?X!#:E~!#:E0!0-I??S!#:E%!+M&/?S!#:E~!#:E~!#:E/!+M&T?T!#:Eb!+M&/?U!#:E~!#:E3VQ?!0-I<?!+M&/!xPv!#:EqW!#:ETT!#:E]3O2S?[!#:E4[!#:E~6O=Q<}!#:E$~Q=?!#a=3}O2S?\Q1sQ5!#Mq6!s@'!#:E$R!#:E~!#:EvCO3S?]!#:E\!v=%^!#:E}_!#:E~!#:Ey!0,8%?`!#:E]!0,8%?a!#:E~!#:E0!0,8??\!#:E%!'Ke/?\!#:E~!#:E~!#:E/!'KeT?]!#:Eb!'Ke/?^!#:E~!#:E3_Q?!0,0<?!'Ke/!xPv!#:Eq`!#:ET]!#:E\!#5H$d!#:E4d!#:E~6O=Q<~eQ9uQ=0Q=>!#:E22FO2S?eQ1sQ4A!#:E5!s@'!#:E$N!#t\~!#t\vUO3S?f!#:E\!v=%g!#:E}h!#:E~!#:Eyf!#:E%i!#:E]!$sg$S?j!#:E~!#:E0k!#:E?!-A5%?l!#:E/e!#:E~!#:E~!#:E/i!#:ETf!#:Ebj!#:E/g!#:E~!#:E3hQ?k!#:E<l!#:E/!-F_~!-F_f!x'&!#:EOf!#:E\!#5H$m!#:E4m!#:E~6O=Q=!&zC$=1Q==!#Md3hO2S?nQ1sQ56!#:E5!s@'!#:E$J!#:E~!#:Ev^O3S?o!#Md]!v=$p!#:E}q!#:E~!#:Eyo!#:E%r!#:E]p!#:E%s!#:E~!#:E0t!#:E?n!#:E%u!#:E/n!#:E~!#:E~!#:E/r!#:ETo!#:Ebs!#:E/p!#:E~!#:E3qQ?t!#:E<u!#:E/n!#:E~!#:Efr!#:ETo!#Md]hO2S?v!#:E4v!#:E~6O=Q=1!#:E$2Q=<!#:E3kO2S?wQ1sQ59!#:E5!s@'!#:E$F!#:E~!#:EvgO3S?x!#:E]!v=$y!#:E}z!#:E~!#:Eyx!#:E%{!#:E]y!#:E%|!#:E~!#:E0}!#:E?w!#:E%~!#:E/w!#:E~!#:E~!#:E/{!#:ETx!#:Eb|!#:E/y!#:E~!#:E3zQ?}!#:E<~!#:E/w!#:E~!#:Ef{!#:ETx!#:E]kO2S@0!#:E3@0!#:E~6O=Q=!/8Z$=3Q=;!#:E3yO2S@1Q1sQ4!+,G3KQ!s@+!#:E$B!#:E~!#:Eu;SO3S@2!#:E]!v=$3!#:E|@4!#:E~!#:Ex@2!#:E$@5!#:E\@3!#:E$@6!#:E~!#:E/@7!#:E>@!/NZ%@8!#:E-@1!#:E~!#:E~!#:E-!wo%!#:EO!|C,!#:EY@6!#:E-@3!#:E~!#:E2@4Q@7!#:E;@8!#:E-!xPv!#:Ep!x'&!#:EN!x'-!#:ETyO2S@9!#:E49!#:E~6O=Q=3!#:E$4Q=:!#tJ3SO2S@!'X8$8!#:E5!s@'!#:E$>!#:E~!#:Ev?O3S@;!#:E\!v=%<!#:E}=!#:E~!#:Ey;!#:E%>!#:E]!/U0%@?!#:E~!#:E0@!#:E?:!#:E%A!#:E/:!#:E~!#:E~!#:E/>!#:ET;!#:Eb?!#:E/<!#:E~!#:E3=Q@@!#:E<A!#:E/:!#:E~!#:Ef>!#:ET;!#:E\!#5H$B!#:E4B!#:E~6O=Q=!/Oi$=5Q=9!#:E3VO2S@!'jD$=!#:E5!s@'!#:E$:!#:E~!#:Eu!#6L$D!#:E]!v=$E!#:E}F!#:E~!#:Ey!,@R%@G!#:E]!,@R%@H!#:E~!#:E0I!#:E?C!#:E%!-?-/@C!#:E~!#:E~!#:E/G!#:ETD!#:EbH!#:E/E!#:E~!#:E3FQ@I!#:E<!-9g/!xPv!#:EqG!#:ETD!#:E]!}L$K!#:E4K!#:E~6O=Q=5eQ9uQ5>Q=8Q1{Q9uQ=6Q=7!#:Q3eO2S@LQ1sQ5@!#:Q5!s@'!#:Q$2!#:Q~!#:Qu6OO3S@M!#:Q]!v=$N!#:Q}O!#:Q~!#:QyM!#:Q%P!#:Q]!#Ad&Q!#:Q~!#:Q0R!#:Q?L!#:Q%S!#:Q/L!#:Q~!#:Q~!#:Q/P!#:QTM!#:QbQ!#:Q/N!#:Q~!#:Q3OQ@R!#:Q<S!#:Q/L!#:Q~!#:QfP!#:QTM!#:Q]eO2S@T!#:Q4T!#:Q~6O=Q=6e!#:<25BO2S@UQ1sQ5D!#:<5!s@'!#:<$1!#:<~!#:<v!'&v$BO2O3S@V!#:D\!vE%W!#:D}X!#:D~!#:Dy!/pi%@Y!#:D]!/pi%@Z!#:D~!#:D0[!#:D?U!#:D%!/pi/@U!#:D~!#:D~!#:D/Y!#:DTV!#:DbZ!#:D/W!#:D~!#:D3XQ@[!#:D<!/q>/!xPv!#:DqY!#:DTV!#:D\!#5H$]!#:D4]!#:D~6O=Q=7!/6q/!s$;Q!65Y$Q5QO2S@^eQ!s&'!3{m&Q5NQ!3{^+!#;6&MO2O2O2g02?PS@_Q1t!0w6$f1Q@_!/qR$4MQ1_f1p+01`!+Z<$O5!0[G%U!s+$VQ4FQ5Q!sv&3e!s5&!66w%S@`eQ!s&'!t[+!&0P+!ta,2!3}<$!tTD_!tT@!3zD+SO3S@aeQ!s&/!tO,Z!tO6]!tOI^!tOA!t$'2\O3S@beQ!s&/!tO,k!tO6n!tOI]!tOA!6:T4S@ceQ!s&/!tU+!&[v+!tU-f!tUI\!tU@!+mB+eO3S@deQ!s&-g02@YS@e!zr$7ZQ!0w8%t!#B0~!#B0>!,#%-9!#=IF6AQ9J!#A50`!~\kS@!&9$~!&9$@!+}l+7d!#@IGh!1Fm&!37x$@g!4+r2!37\2!/%Pn@h!#:n;7GQ!5b>-4hO2S@i!#7_$3!17}$!#;#l!'$R^!#E1E6wQ7bO3S@jQ!&qJ-S@k!#A7B!':oC!t-'8\O3S@l!#<C/!#@sJ!s+$!2|i0@gQ>dO2S@mQ2tf3!#<:$f2!&Ca$@nQ7!%fB9!s+$!+pA+!ww%!-rT'!&pO,!2,2u!y[94~!yJ%!6bR;!s%14!5e]5S@oO2S@p!z3~!z3S!yPn!#Pd$@o!#Pd$q!yXh!yM3!v_%r!yMK!wz%!yM~!yM0!#:d'!#U{$1^Q1eQ@fQ@h!#Mp;6HQ!#4:,1!0M=~!0M=L!#HUWjQ6!3vZ-!yIA!#f>$!&~d,@s!#O$_!0k}%!zH'>l!'G_+!u+Al!s^$!0O5Y!#MF%g!+`5%Q6Z!&~Z%@t!xM'\!zu%4hO!'Qd$Q@n!0O];!#;e,!,7k/bO3S@u!zl-!#Ong!zK9!#5;&@p!zK~!zKP!y0rD!y0Kq!y0_!xo5}!xo+r!0UN<!xTup+01YO<O<Q!6]&%7ZQ5QO3S@veQ@ve!s='8@!s=$eOIi2y4Res!4=Y$y!4S765Gp+04!75u94!75u14!75u94!75u5ei2z3F9!'`^$zi2{3F48!s3${!,+<&1!'[X$!,+h5|2F!s2%|!,,<D}2F!s~%}!sRE~4F11!{m%~!tTD303F5!u6$30!sSE13F3!t$$31!sSE23F24!sS$2!sSE33F1!tU%3!sSE44F12!s4$34!sTE54F12!v\$35!sTE64F10!u,%6!w2D373F4!tW%7!sSE83F6!t$%8!sSE93F7!w1%9!sSE:3F8!uX%:!uXE;3F8!u&%;!t$E<4F13!w_%<!sTE=3Fsv!sS$=!tV=i3>3Chh!sM$>i3?4Cstp!s4$?!t0+0!t0;@4Ccal!sT$@!t^EA4Ctot!sT$A!sTC!s+$d!sLHe!tHEB4Cin!uL%B!sT=i3C4MincpB213Ci3D4Hlen!s4$D!sb$C!s+$D!v6?212ri3E4Marr!sT$Ei3F3Mm!sa%Fi3G3MmW!s3$Gi3H3MmS!s3$Hi3I3MmZ!s3$Ii3J3MmF!s3$Ji3K3Mf!st%Ki3L4Mtab!s4$Li3M3Mzs!s3$Mi3N4M!u]'Ni3O4Mctx!s4$Oi3P4Mrng!s4$Pi3Q3Mn!sA%Qi3R3M!+uL$3Ri3S3Mwc!s3$Si3T4Mw!sA&Ti3U3Mw!y?%Ui3V3Mw!tG%Vi3W5Mlas!xI%Wi3X5Mmode!s5$Xi3Y4Mrod!s4$YfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4!7r1$f0OEi3Z6bm_rodi3[7bm_modei3\7bm_lasti3]8bm_wsizei3^!s2$havei3_9bm_windowi3`6!s3%i3a5bm_ini3b7bm_nexti3c8!s:$rngi3d6bm_ctxi3e6!s<$pi3f5bm_zsi3g7bm_tabsi3h5bm_fri3i8bm_map_fi3j!s2'Zi3k!s2'Si3l!s2'Wi3m!s2'Ci3n7bm_arrsn4!y\%!ya%E113Z13[13\13]13^13_13`13a13b13c13d13e13f13g13h13i13j13k13l13m13ni3o3CI3!w5$oi3p3CI!#4h$p!~-Eq3CI1!sS$q!sS=i3r3CW!t/%ri3s3CW!t/%s!t/Et3CW!t/%t!t/?u3CC!t/%ui3v3CC!t/%v!t/Ew3CC!t/%w!t/?x3CS!t/%xi3y3CS!t/%y!t/Ez3CS!t/%z!#3P>{3CZ!t/%{i3|3CZ!t/%|!t/E}3CZ!t/%}!u8?~4Csp!#:^$~i404Csp!t>$40!t1D414Cs!4>i$41!sTE24Cs!4?M$4!#>yB0i433DNW!sS$3i443DNC!s3$4i453DNS!s3$5i463DNZ!s3$6i473DNf!s3$!28|$ui483N!{&%48!tpE93N!{J%49!sSE:3N!{J%4:!x/>4;6bx_NIN!sP$;i4<2O!uM%<i4=2O!u?%=i4>2O!uX%>i4?2O!uJ%?i4@3DI!sW%@i4A3DI!sL%Ai4B3DI!se%Bi4C3DI!sZ%Ci4D3DI!u~%Di4E2CI!s2$Ei4F3DC!ss%Fi4G3DS!s3%Gi4H3DS!t$%Hi4I3DZ!s@%Ii4J3DZ!s@%Ji4K3DZ!tB%Ki4L3Df!sM%Li4M3Df!sM%Mi4N3Df!sM%Ni4O3Df!ti%Oi4P2!tO&Pi4Q2C!sX%Qi4R2C!sW%Ri4S2C!sV%Si4T3Csp!s3$Ti4U4Cret!s4$UfPfOfNfMfLfKfJfIfHfGfFfE!#8gMQi4V6bx_reti4W5bx_spi4X5bx_ZPi4Y4bx_Si4Z5bx_CPi4[4bx_Wi4\!7`}$fZi4]!s1&Si4^!s1&Ci4_!s1&Wi4`!s1%ZSi4a!s1&Ci4b!s1&Wi4c!s1%SCi4d!s1&Wi4e!s1%CWi4f6bx_INPi4g!s;%Ifi4h!s1&Zi4i!s1&Si4j!s1&Ci4k!s1&Wi4l6bx_o_Zi4m!s0%Ci4n!s0%Si4o!s0%Wn1!{P+Q114V14W14X14Y14Z14[14\14]14^14_14`14a14b14c14d14e14f14g14h14i14j14k14l14m14n14o14;12512412312212!7`X$2128i4p3Hne!xA$pi4q3Hbi!s3$qi4r3Hh!||$4ri4s2HM!s2$si4t2bs!s2$ti4u1!s=%ui4v2I!sU%!'fy$fo").
Qed.
End Pull.

(** ** PULLBYTE's run (have <> 0): one byte off the unread input; the machine's next (FR + 144) moves with it *)
Definition pull1 (w : iw) : iw :=
  wset_r w (mkIR (ir_next (w_r w) + 1) (wrap32 (ir_have (w_r w) - 1)) (ir_put (w_r w)) (ir_left (w_r w))
                 (wrap64 (ir_hold (w_r w) + shl64 (arr_get (ic_input (w_c w)) (ir_next (w_r w))) (ir_bits (w_r w))))
                 (wrap32 (ir_bits (w_r w) + 8)) (ir_in (w_r w)) (ir_out (w_r w)) (ir_ret (w_r w))).

Section Pull1.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ibmem_pull1 : forall (b : ibst) (I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M -> 0 < ir_have (w_r (b_w b)) ->
    IBMEM v (bset_w b (pull1 (b_w b))) I0
      (wbytes M (zw (bc_sp v - IB_FRAME + 144)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))).
  Proof.
    intros b I0 M HM Hh.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    unfold IB_FRAME in *.
    set (M' := wbytes M (zw (bc_sp v - 256 + 144)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))).
    assert (HA : agree_out [(bc_sp v - 256 + 144, 8)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia|].
      rewrite length_Z_to_le_bytes. intros x Hx. cbn [in_franges]. lia. }
    assert (HMm : forall x : word, M x <> None -> M' x <> None) by (intros x Hx; apply wbytes_grows, Hx).
    assert (Rod : forall x : word, ROD6_LO <= bv_unsigned x < ROD6_HI -> M' x = M x).
    { intros x Hx. apply HA. unfold ROD6_LO, ROD6_HI in Hx. cbn [in_franges]. clear - Hx Csp1. lia. }
    assert (DjS : forall a n, bc_S v <= a -> a + n <= bc_S v + 7176 -> disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfS. lia. }
    assert (DjZ : forall a n, bc_ZP v <= a -> a + n <= bc_ZP v + 112 -> disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfZ. lia. }
    assert (DjC : forall a n, bc_CP v <= a -> a + n <= bc_CP v + 48 -> disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfC. lia. }
    assert (DjW : forall a n, bc_W v <= a -> a + n <= bc_W v + bc_WN v ->
                  disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfW. lia. }
    assert (DjI : forall a n, (bc_NIN v <= a /\ a + n <= bc_NIN v + bc_NN v)
                              \/ (bc_INP v <= a /\ a + n <= bc_INP v + bc_INN v) ->
                  disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx DNf DIf. lia. }
    assert (DjF : forall a n, (bc_sp v - 256 <= a /\ a + n <= bc_sp v - 256 + 144)
                              \/ (bc_sp v - 256 + 152 <= a /\ a + n <= bc_sp v) ->
                  disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx. lia. }
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    assert (Hh1 : wrap32 (ir_have (w_r (b_w b)) - 1) = ir_have (w_r (b_w b)) - 1) by (apply wrap32_id; lia).
    constructor; cbn [b_w bset_w b_i b_o pull1 w_s w_c w_r wset_r ir_next ir_have]; rewrite ?Hh1;
      try unfold IB_FRAME in *; fold M'.
    - intros x Hx. rewrite (Rod x Hx). exact (Mrod x Hx).
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mmode].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mlast].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mws].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwh].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwin].
    - eapply cells_agree_out; [exact HA | apply DjW; lia | lia | lia | lia | exact Mwc].
    - intros j Hj. cbv beta. pose proof (Min (j + 1) ltac:(lia)) as Mj. cbv beta in Mj.
      replace (I0 + (ir_next (w_r (b_w b)) + 1) + 1 * j) with (I0 + ir_next (w_r (b_w b)) + 1 * (j + 1)) by lia.
      replace (ir_next (w_r (b_w b)) + 1 + j) with (ir_next (w_r (b_w b)) + (j + 1)) by lia.
      eapply cell_agree_out; [exact HA | apply DjI; lia | lia | lia | exact Mj].
    - subst M'. rewrite Z.add_assoc. apply cell_write_same; lia.
    - split; lia.
    - destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinp]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinn]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Csrv]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ctot]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ccal]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cstp]|].
      eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Chh].
    - intros H. destruct (Minp H) as [Hl Hc]. split; [exact Hl|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Hc].
    - destruct Mzs as (Zm & Zs).
      split; eapply cell_agree_out; [exact HA | apply DjZ; lia | lia | lia | exact Zm
                                     | exact HA | apply DjZ; lia | lia | lia | exact Zs].
    - intros Hm. destruct (Mtab Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T1]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T2]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T3]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T4]|].
      intros o Ho. eapply cells_agree_out; [exact HA | apply DjS; lia | lia | lia | lia | exact (T5 o Ho)].
    - destruct Mfr as (Fsv & F136 & F80 & F88 & F72 & F64 & F40 & F104 & F128 & F120 & F16 & F24 & F32 & F56 & F112
                       & F8 & F0 & F48 & F96). unfold ibframe. unfold IB_FRAME in *.
      split.
      { intros q o Hq. pose proof (Fsv q o Hq) as Fq.
        assert (Ho : 152 <= o <= 248).
        { clear - Hq. cbn in Hq. repeat (destruct Hq as [Hq|Hq]; [injection Hq as _ <-; lia|]). contradiction. }
        eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact Fq]. }
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F136]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F80]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F88]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F72]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F64]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F40]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F104]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F128]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F120]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F16]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F24]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F32]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F56]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F112]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F8]|].
      split; [exact I|].   (*                    ibframe's FR + 0 conjunct is True at 1.4 *)
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F48]|].
      eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F96].
    - intros x Hx. apply HMm, MmF, Hx.
    - intros x Hx. apply HMm, MmZ, Hx.
    - intros x Hx. apply HMm, MmS, Hx.
    - intros x Hx. apply HMm, MmW, Hx.
    - intros x Hx. apply HMm, MmC, Hx.
    - eapply ibarrs_agree; [lia | lia | exact HA | apply DjS; lia | apply DjS; lia | exact Marr].
  Qed.

  (* the same store at FR + 144, for any new (next, have, input) over the same memory: a new I0' places them *)
  Lemma ibmem_nx : forall (b : ibst) (I0 I0' : Z) (M : word -> option byte) (w' : iw),
    IBMEM v b I0 M ->
    w_s w' = w_s (b_w b) -> ic_msg (w_c w') = ic_msg (w_c (b_w b)) ->
    cells s6u_segs M (I0' + ir_next (w_r w')) 1 1 (ir_have (w_r w'))
          (fun j => arr_get (ic_input (w_c w')) (ir_next (w_r w') + j)) ->
    0 <= ir_have (w_r w') ->
    (ir_have (w_r w') = 0
     \/ (bc_NIN v <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= bc_NIN v + bc_NN v)
     \/ (bc_INP v <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= bc_INP v + bc_INN v)) ->
    IBMEM v (bset_w b w') I0'
      (wbytes M (zw (bc_sp v - IB_FRAME + 144)) (Z_to_le_bytes 8 (I0' + ir_next (w_r w')))).
  Proof.
    intros b I0 I0' M w' HM Es Ems Hin Hh0 Hrng.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    unfold IB_FRAME in *.
    set (M' := wbytes M (zw (bc_sp v - 256 + 144)) (Z_to_le_bytes 8 (I0' + ir_next (w_r w')))).
    assert (HA : agree_out [(bc_sp v - 256 + 144, 8)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia|].
      rewrite length_Z_to_le_bytes. intros x Hx. cbn [in_franges]. lia. }
    assert (HMm : forall x : word, M x <> None -> M' x <> None) by (intros x Hx; apply wbytes_grows, Hx).
    assert (Rod : forall x : word, ROD6_LO <= bv_unsigned x < ROD6_HI -> M' x = M x).
    { intros x Hx. apply HA. unfold ROD6_LO, ROD6_HI in Hx. cbn [in_franges]. clear - Hx Csp1. lia. }
    assert (DjS : forall a n, bc_S v <= a -> a + n <= bc_S v + 7176 -> disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfS. lia. }
    assert (DjZ : forall a n, bc_ZP v <= a -> a + n <= bc_ZP v + 112 -> disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfZ. lia. }
    assert (DjC : forall a n, bc_CP v <= a -> a + n <= bc_CP v + 48 -> disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfC. lia. }
    assert (DjW : forall a n, bc_W v <= a -> a + n <= bc_W v + bc_WN v ->
                  disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfW. lia. }
    assert (DjI : forall a n, (bc_NIN v <= a /\ a + n <= bc_NIN v + bc_NN v)
                              \/ (bc_INP v <= a /\ a + n <= bc_INP v + bc_INN v) ->
                  disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx DNf DIf. lia. }
    assert (DjF : forall a n, (bc_sp v - 256 <= a /\ a + n <= bc_sp v - 256 + 144)
                              \/ (bc_sp v - 256 + 152 <= a /\ a + n <= bc_sp v) ->
                  disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx. lia. }
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    clear Min Mnx Mrng.
    constructor; cbn [b_w bset_w b_i b_o]; rewrite ?Es, ?Ems; try unfold IB_FRAME in *; fold M'.
    - intros x Hx. rewrite (Rod x Hx). exact (Mrod x Hx).
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mmode].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mlast].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mws].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwh].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwin].
    - eapply cells_agree_out; [exact HA | apply DjW; lia | lia | lia | lia | exact Mwc].
    - destruct Hrng as [H0|Hr]; [intros j Hj; lia|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Hin].
    - subst M'. apply cell_write_same; lia.
    - split; [exact Hh0 | exact Hrng].
    - destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinp]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinn]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Csrv]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ctot]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ccal]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cstp]|].
      eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Chh].
    - intros H. destruct (Minp H) as [Hl Hc]. split; [exact Hl|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Hc].
    - destruct Mzs as (Zm & Zs).
      split; eapply cell_agree_out; [exact HA | apply DjZ; lia | lia | lia | exact Zm
                                     | exact HA | apply DjZ; lia | lia | lia | exact Zs].
    - intros Hm. destruct (Mtab Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T1]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T2]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T3]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T4]|].
      intros o Ho. eapply cells_agree_out; [exact HA | apply DjS; lia | lia | lia | lia | exact (T5 o Ho)].
    - destruct Mfr as (Fsv & F136 & F80 & F88 & F72 & F64 & F40 & F104 & F128 & F120 & F16 & F24 & F32 & F56 & F112
                       & F8 & F0 & F48 & F96). unfold ibframe. unfold IB_FRAME in *.
      split.
      { intros q o Hq. pose proof (Fsv q o Hq) as Fq.
        assert (Ho : 152 <= o <= 248).
        { clear - Hq. cbn in Hq. repeat (destruct Hq as [Hq|Hq]; [injection Hq as _ <-; lia|]). contradiction. }
        eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact Fq]. }
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F136]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F80]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F88]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F72]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F64]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F40]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F104]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F128]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F120]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F16]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F24]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F32]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F56]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F112]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F8]|].
      split; [exact I|].   (*                    ibframe's FR + 0 conjunct is True at 1.4 *)
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F48]|].
      eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F96].
    - intros x Hx. apply HMm, MmF, Hx.
    - intros x Hx. apply HMm, MmZ, Hx.
    - intros x Hx. apply HMm, MmS, Hx.
    - intros x Hx. apply HMm, MmW, Hx.
    - intros x Hx. apply HMm, MmC, Hx.
    - eapply ibarrs_agree; [lia | lia | exact HA | apply DjS; lia | apply DjS; lia | exact Marr].
  Qed.

  (** in() answered 0: next = Z_NULL, have = 0, ret = rc (the walk's state at the in_fail exit) *)
  Lemma ibmem_null : forall (b : ibst) (I0 : Z) (M : word -> option byte) (rc : Z),
    IBMEM v b I0 M ->
    IBMEM v (bset_w b (set_ret (null_in (b_w b)) rc)) 0
      (wbytes M (zw (bc_sp v - IB_FRAME + 144)) (Z_to_le_bytes 8 0)).
  Proof.
    intros b I0 M rc HM.
    exact (ibmem_nx b I0 0 M (set_ret (null_in (b_w b)) rc) HM eq_refl eq_refl
             ltac:(intros j Hj; cbn in Hj; lia) ltac:(cbn; lia) ltac:(left; reflexivity)).
  Qed.
End Pull1.

(** ** The walk's memory across an arm's state writes: mode / last (S + 8 .. 16), the code tables (S + 120 .. 128)
    and the message (ZP + 48 .. 56) take their new values; every other cell is kept *)
Definition ib_updF (v : ibcv) : franges := [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)].

Section Upd.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ibmem_upd : forall (b : ibst) (I0 : Z) (M M' : word -> option byte) (w' : iw),
    IBMEM v b I0 M -> agree_out (ib_updF v) M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    ir_next (w_r w') = ir_next (w_r (b_w b)) -> ir_have (w_r w') = ir_have (w_r (b_w b)) ->
    ic_input (w_c w') = ic_input (w_c (b_w b)) ->
    is_wsize (w_s w') = is_wsize (w_s (b_w b)) -> is_whave (w_s w') = is_whave (w_s (b_w b)) ->
    is_window (w_s w') = is_window (w_s (b_w b)) ->
    cell s6u_segs M' (bc_S v + 8) 4 (is_mode (w_s w')) -> cell s6u_segs M' (bc_S v + 12) 4 (is_last (w_s w')) ->
    cell s6u_segs M' (bc_ZP v + 48) 8 (ib_msg_addr (ic_msg (w_c w'))) ->
    (is_mode (w_s w') = LEN ->
       cell s6u_segs M' (bc_S v + 120) 8 (ib_codeptr v (is_lencode (w_s w')))
       /\ cell s6u_segs M' (bc_S v + 128) 8 (ib_codeptr v (is_distcode (w_s w')))
       /\ cell s6u_segs M' (bc_S v + 136) 4 (is_lenbits (w_s w'))
       /\ cell s6u_segs M' (bc_S v + 140) 4 (is_distbits (w_s w'))
       /\ (forall o, is_lencode (w_s w') = CDyn o ->
                    cells s6u_segs M' (bc_S v + 1384) 4 4 1444 (arr_get (is_codes (w_s w'))))) ->
    (is_lens (w_s w') = is_lens (w_s (b_w b)) /\ is_work (w_s w') = is_work (w_s (b_w b))
     /\ is_codes (w_s w') = is_codes (w_s (b_w b)) /\ is_wnext (w_s w') = is_wnext (w_s (b_w b))
     /\ is_sane (w_s w') = is_sane (w_s (b_w b))) ->
    IBMEM v (bset_w b w') I0 M'.
  Proof.
    intros b I0 M M' w' HM HA HMm Hnx Hhv Hin Hws Hwh Hwin Cm Cl Cz Ct (Ea1 & Ea2 & Ea3 & Ea4 & Ea5).
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    unfold ib_updF in HA.
    (* every disjointness from the three written ranges, each with only the separations it needs *)
    assert (Rod : forall x : word, ROD6_LO <= bv_unsigned x < ROD6_HI -> M' x = M x).
    { intros x Hx. apply HA. unfold ROD6_LO, ROD6_HI in Hx. cbn [in_franges]. clear - Hx CS1 CS2 OS CZ1 OZ. lia. }
    assert (DjS : forall a n, (bc_S v + 16 <= a /\ a + n <= bc_S v + 120) \/ (bc_S v + 144 <= a /\ a + n <= bc_S v + 7176) ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx DZS. lia. }
    assert (DjF : forall a n, bc_sp v - 256 <= a -> a + n <= bc_sp v ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. unfold IB_FRAME in DfS, DfZ. clear - H1 H2 Hx DfS DfZ. lia. }
    assert (DjC : forall a n, bc_CP v <= a -> a + n <= bc_CP v + 48 ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DSC DZC. lia. }
    assert (DjW : forall a n, bc_W v <= a -> a + n <= bc_W v + bc_WN v ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DSW DZW. lia. }
    assert (DjI : forall a n, (bc_NIN v <= a /\ a + n <= bc_NIN v + bc_NN v)
                              \/ (bc_INP v <= a /\ a + n <= bc_INP v + bc_INN v) ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx DNS DNZ DIS DIZ. lia. }
    assert (DjZ : disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] (bc_ZP v + 56) 8).
    { intros x Hx. cbn [in_franges]. clear - Hx DZS. lia. }
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    unfold IB_FRAME in *.
    constructor; cbn [b_w bset_w b_i b_o]; rewrite ?Hnx, ?Hhv, ?Hin, ?Hws, ?Hwh, ?Hwin; try unfold IB_FRAME in *.
    - intros x Hx. rewrite (Rod x Hx). exact (Mrod x Hx).
    - exact Cm.
    - exact Cl.
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mws].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwh].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwin].
    - eapply cells_agree_out; [exact HA | apply DjW; lia | lia | lia | lia | exact Mwc].
    - destruct Mrng1 as [H0|Mr]; [intros j Hj; lia|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Min].
    - eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact Mnx].
    - split; [exact Mrng0 | exact Mrng1].
    - destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinp]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinn]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Csrv]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ctot]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ccal]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cstp]|].
      eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Chh].
    - intros H. destruct (Minp H) as [Hl Hc]. split; [exact Hl|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Hc].
    - destruct Mzs as (Zm & Zs). split; [exact Cz|].
      eapply cell_agree_out; [exact HA | exact DjZ | lia | lia | exact Zs].
    - exact Ct.
    - destruct Mfr as (Fsv & F136 & F80 & F88 & F72 & F64 & F40 & F104 & F128 & F120 & F16 & F24 & F32 & F56 & F112
                       & F8 & F0 & F48 & F96). unfold ibframe. unfold IB_FRAME in *.
      split.
      { intros q o Hq. pose proof (Fsv q o Hq) as Fq.
        assert (Ho : 152 <= o <= 248).
        { clear - Hq. cbn in Hq. repeat (destruct Hq as [Hq|Hq]; [injection Hq as _ <-; lia|]). contradiction. }
        eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact Fq]. }
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F136]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F80]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F88]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F72]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F64]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F40]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F104]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F128]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F120]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F16]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F24]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F32]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F56]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F112]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F8]|].
      split; [exact I|].   (*                    ibframe's FR + 0 conjunct is True at 1.4 *)
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F48]|].
      eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F96].
    - intros x Hx. apply HMm, MmF, Hx.
    - intros x Hx. apply HMm, MmZ, Hx.
    - intros x Hx. apply HMm, MmS, Hx.
    - intros x Hx. apply HMm, MmW, Hx.
    - intros x Hx. apply HMm, MmC, Hx.
    - apply (ibarrs_same v _ _ _ Ea1 Ea2 Ea3 Ea4 Ea5).
      eapply ibarrs_agree; [lia | lia | exact HA | apply DjS; left; lia | apply DjS; right; lia | exact Marr].
  Qed.

  (* ib_mframe: closed under composition; one store inside the frame, the state, the z_stream, the ctx or the
     window keeps it *)
  Lemma ib_mframe_refl : forall M, ib_mframe v M M.
  Proof. intros M. split; [intros x Hx; exact Hx | intros; reflexivity]. Qed.
  Lemma ib_mframe_trans : forall M1 M2 M3, ib_mframe v M1 M2 -> ib_mframe v M2 M3 -> ib_mframe v M1 M3.
  Proof.
    intros M1 M2 M3 [G1 A1] [G2 A2]. split; [intros x Hx; apply G2, G1, Hx|].
    intros x X1 X2 X3 X4 X5. rewrite (A2 x X1 X2 X3 X4 X5). exact (A1 x X1 X2 X3 X4 X5).
  Qed.
  Lemma ib_mframe_w : forall M (a : Z) bs, 0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (bc_sp v - IB_FRAME <= a /\ a + Z.of_nat (length bs) <= bc_sp v)
    \/ (bc_S v <= a /\ a + Z.of_nat (length bs) <= bc_S v + 7176)
    \/ (bc_ZP v <= a /\ a + Z.of_nat (length bs) <= bc_ZP v + 56)
    \/ (bc_CP v + 12 <= a /\ a + Z.of_nat (length bs) <= bc_CP v + 36)
    \/ (bc_CP v + 40 <= a /\ a + Z.of_nat (length bs) <= bc_CP v + 48)
    \/ (bc_W v <= a /\ a + Z.of_nat (length bs) <= bc_W v + bc_WN v) ->
    ib_mframe v M (wbytes M (zw a) bs).
  Proof.
    intros M a bs H0 H1 Hin. split; [intros x Hx; apply wbytes_grows, Hx|].
    intros x X1 X2 X3 X4 X5. apply wbytes_inside; [exact H0 | exact H1|]. unfold IB_FRAME in *. lia.
  Qed.
End Upd.
End FXG.
