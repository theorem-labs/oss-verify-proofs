(* mmap-port (C2p,            deflateInit2_ at a hook kind on the PLAIN image, mapped one to one from        's
   generic C2 files):        's recipe (                 with             , md5         ) run on the P fa file ZdInitRepP, its
   ranges located by content and its names converted by        's zdp_conv substitutions (                ).
          's comment follows as the U text. NEW. *)
(* (U)         (C2, deflateInit2_ at a hook kind;          ): ZdInitRepU's layer D generic in the hook kind: the z_stream
   segment 1 leaves (ZdInitRawHzP.zs_st_hz: the hook pointers za / zf, and bytes j0 / j1 deflateInit2_ never stores) as
   ZdInitRstHzP.zsrepI_hz (every counter / cursor cell a junk word of those bytes: zs_fields), and the state handed to
   deflateReset as srep_atI0_hz (init_srepI0's body,                 ). The twin, its scalars and arrays are ZdInitRepU's
   own (hook-free). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel Deflate DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p TrInit6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRepP ZdFrameP ZdInitCellP ZdInitRstP ZdInitRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdInitRstHzP ZdInitRawHzP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require PSpFrame.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdInitRepHzP () := KReplay.lz_vm "##RMI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:!sqZ4D17b2DP5DPImg5psegsC;!ssb2Zd<ZdInitRawHzP8zs_st_hzC56Stdlib6ZArith6BinInt1Z2lt!w|>Z01!w225Logic2eq00!sz<6modulo!s~@2!t`>e!sB<3add!sC=pow!t|83and!xcb5Cells8!xa$_at!sr`3Mem5wr_at!v`=of_n!t5b!u%%:!u%%size!ytostHzP9zsrepI_hz!t%oepHzP<!zw%fields!t+t9zs!t%&K!yF<1!#48F1K!#48:4list02I!x0e4cell00K!spk1C!#7o?7Z_to_bv!uPB!~v;x!txn2!xgg:!xg+P!}u$_rw8!s~r5st_C8K!#6#:!y;=!#:M&1I4!~g&9micromega:ZM!s1';!~|%!tw$!#:y-!w_80K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!}X%!tXK!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#BV-!sF81!t@A=!t@0C!y7<4find!|Ig8ZdFrameP9wr_at_sub!tD6;ZifyClasses7rew_iff!v#<3nat00C!|w<lengthK!se@2!sEA1!trB5mkrelC!~d77iff_sym!#>-24Znat5Nat2Z7inj_iff!sI>9is_nonneg!#>v;>pow_po!sN'!#7J74True!#CD=:pow!t6'!uh59SatDivModCZ_mod!sP&!s,&!#4&?2!};E!sIF3!#6f9x01!zZeSp8PSp!z[$5zjunk!{Ug;!#8x$CellP2sl!#:sy4!#:sv4!x?@3!#8}E8!#;CC!xbF7!#7BH!#7iI5!u,F5".
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** a junk C4: four bytes read as one little-endian word (PSpFrame.junk8_C8's 4-byte twin) *)
Lemma junk4_C4 : forall bs : list byte, length bs = 4%nat -> cells_bytes [C4 (Z_to_bv 64 (PSpFrame.zjunk bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. unfold le4. rewrite app_nil_r.
  assert (R : 0 <= PSpFrame.zjunk bs < 2^64).
  { unfold PSpFrame.zjunk. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdInitCellP.bytes_le_to_Z_nonneg bs) as N. rewrite bytes_le_to_Z_le_val in *.
    pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R. rewrite length_map, L in R. cbn in R. lia. }
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold PSpFrame.zjunk. rewrite <- L. apply PSpFrame.Z_to_le_bytes_to_Z.
Qed.

Local Notation zj := PSpFrame.zjunk.

(** the z_stream after the state store, field by field: every byte deflateInit2_ did not store read as a junk word *)
Definition zs_fields (j0 j1 : list byte) (S za zf : Z) : list cell :=
  [C8 (Z_to_bv 64 (zj (sl j0 0 8))); C4 (Z_to_bv 64 (zj (sl j0 8 4))); CB 4 (sl j0 12 4);
   C8 (Z_to_bv 64 (zj (sl j0 16 8))); C8 (Z_to_bv 64 (zj (sl j0 24 8)));
   C4 (Z_to_bv 64 (zj (sl j0 32 4))); CB 4 (sl j0 36 4); C8 (Z_to_bv 64 (zj (sl j0 40 8)));
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 (zj (sl j1 0 4))); CB 4 (sl j1 4 4); C8 (Z_to_bv 64 (zj (sl j1 8 8)));
   C8 (Z_to_bv 64 (zj (sl j1 16 8)))].

(** the bytes the field split reads, back together (by the 64 / 24 bytes' cases) *)
Lemma j0_merge : forall (j0 rest : list byte), length j0 = 64%nat ->
  sl j0 0 8 ++ (sl j0 8 4 ++ (sl j0 12 4 ++ (sl j0 16 8 ++ (sl j0 24 8 ++ (sl j0 32 4 ++ (sl j0 36 4
    ++ (sl j0 40 8 ++ rest)))))))
  = firstn 48 j0 ++ rest.
Proof. intros j0 rest L. do 64 (destruct j0 as [|? j0]; [discriminate L|]). reflexivity. Qed.

Lemma j1_merge : forall (j1 : list byte), length j1 = 24%nat -> sl j1 0 4 ++ (sl j1 4 4 ++ (sl j1 8 8 ++ sl j1 16 8)) = j1.
Proof. intros j1 L. do 24 (destruct j1 as [|? j1]; [discriminate L|]). destruct j1; [reflexivity | discriminate L]. Qed.

Lemma zs_st_fields : forall (m : mem) pv j0 j1 S za zf, length j0 = 64%nat -> length j1 = 24%nat ->
  rw_cells psegs m pv (zs_st_hz za zf j0 j1 S) -> rw_cells psegs m pv (zs_fields j0 j1 S za zf).
Proof.
  intros m pv j0 j1 S za zf L0 L1 H.
  assert (E8 : forall b o, (o + 8 <= length b)%nat -> cbytes (C8 (Z_to_bv 64 (zj (sl b o 8)))) = sl b o 8).
  { intros b o Hb. pose proof (PSpFrame.junk8_C8 (sl b o 8) (sl_len b o 8 Hb)) as E.
    cbn [cells_bytes] in E. rewrite app_nil_r in E. exact E. }
  assert (E4 : forall b o, (o + 4 <= length b)%nat -> cbytes (C4 (Z_to_bv 64 (zj (sl b o 4)))) = sl b o 4).
  { intros b o Hb. pose proof (junk4_C4 (sl b o 4) (sl_len b o 4 Hb)) as E.
    cbn [cells_bytes] in E. rewrite app_nil_r in E. exact E. }
  eapply InitMem.rw_cells_recast; [exact H | | |].
  - unfold zs_fields. cbn [cells_wf cell_wf]. rewrite !sl_len by lia. repeat split; auto.
  - unfold zs_st_hz, zs_fields. cbn [cells_bytes].
    rewrite (E8 j0 0%nat), (E4 j0 8%nat), (E8 j0 16%nat), (E8 j0 24%nat), (E4 j0 32%nat), (E8 j0 40%nat),
      (E4 j1 0%nat), (E8 j1 8%nat), (E8 j1 16%nat) by lia.
    cbn [cbytes]. rewrite !app_nil_r.
    rewrite (j0_merge j0 _ L0), (j1_merge j1 L1). reflexivity.
  - reflexivity.
Qed.

Section Hz.
Variables (za zf hdr : Z) (j0 j1 : list byte).
Hypothesis L0 : length j0 = 64%nat.
Hypothesis L1 : length j1 = 24%nat.

Local Ltac zsf HF WZ :=
  first
    [ apply cell_rw8; [eapply st_C8; [exact HF | reflexivity | lia | reflexivity] | eapply wr_at_sub; [exact WZ | lia | lia | lia]]
    | apply cell_rw4; [eapply st_C4; [exact HF | reflexivity | lia | reflexivity] | eapply wr_at_sub; [exact WZ | lia | lia | lia]] ].

(** the z_stream after the state store, as the entry form deflateReset takes *)
Lemma init_zsrepI_hz : forall (m : mem) pv S, rw_cells psegs m pv (zs_st_hz za zf j0 j1 S) ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 -> zsrepI_hz za zf m pv S.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdInitRepHzP ()) [] "#%C<p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1pB1000g002]S1>Q1>g003;S1?g004FS1@f2f1g005SS1Ap,2zap,2zfp,2j0p,2j1f0O5O4g006mS1Bg007IS1Cf2O2g007gS1D!s{%8AS1Ef3g008aS1F!tU&GO2Q1CO3g009?S1Hg009[S1If4g00:8S1JQ1F!uj$!ub&KQ1GO2S1LO2Q1JQ1K!sF$!ud$MO2S1NO2S1Of3Q1?Q1@f6f5Q!u-:4!u-&:US1Pg00;0S1QQ1@f7f6!sZ;5O5S1R!s]$<<S1S!sU&g00=CS1Tg00=cS1UQ1RO1O1!sN$?1S1V!ss,f8f7f6O5f0Q!t<%9f8!t<;7O5O4Q!t4%:f9Q1TQ1U!sS;8O5!tB+@Lf;f:!sC-9!sY0L0p,2L1f8O:!vE&;f:g00AjS1W!s\9!vJ&CES1X!sZ&<Q1If;!we'!zT&C`S1YQ1Y!wv&!s$%S1ZO1S1[O2S1\g00DES1]g00DeS1^g00EoS1_g00G9S1`Q19f:O2O1S1ag00G_S1bQ1^O1O3O4Q1P!tL2!xc$cQ1]Q1^Q1_Q!sg$!u-$!sj%dQ!se-S1e!sh5!u6,!u-$4!u-/fO2S1g!t+6f!t+%h!t+1i!t+A!t/%!{2,j!t5'k!s,%lO2S1m!t<2Q1CO2S1nO1S1o!t=,S1pO4S1qQ!zz$H?S1rQ1:!s%$!s/G!tu'AQ1If@!tu$6O1S1sO2!tN+f4O1!t?/t!wF/!s_-kO1S1u!s_/3!s_1v!s_:!v4/j!w=/w!ss'g00HYS1xf2!sx1y!sxC!s~+!w1&z!s,%{O1S1|!s2%}!u$/1!t-1~O4!t'5|O1S20!s\/0!s\021O4O2!s$%i202mspB0120O2i212ad!s4$1O2i222dt!s4$!sP$32to!s4$3O2i242ti!s4$4S22O2S23!u`$!xL`CO2Q!x,9G!uE,x!w}224!w':{O1S25!u~/!wd126!s_:7O1S27!t@/!w=128!w=7!x</z!y<-29O2Q!w:152r!w:%5O2i262a!vv%6O2i272n!s4%7O2i282a!w+%8O2i292n!s4%9S2:O2S2;!u6$BQ1Cf;O2!s3$DQ1>Q1Ef;Q!#:S'Q1H!~D&LO2Q1N!tU%S2<O2S2=O2S2>O2S2?O2S2@O2g00IcS2Af<Q1\f:g00K;S2Bf<f;Q!#6v/:!#6v-S2CQ1[f:f:f0g00LPS2DQ1;!vR$g00LjS2E!vl$aO2O2Q1bg00MLS2F!sE$N8S2GQ!s3'XS2HQ1>!s3$O6S2I!s3+TS2Jg00P8S2K!s;'PcS2Lg00QBS2MQ2Mg00QbS2Ng00RBS2O!#=n$RmS2P!v:$CO2S2Qg00SPS2RQ!s<&[O2S2SO4g00T7S2TO7g00TWQ!t6&Q2NO2S2Ug00U9f0f2Q2Dg00UkS2Vg00VKS2WO2Q1DQ!s6%kf0f2O2Q2WO3dg00WW!tJ%f!#7%$2Xi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<!x2$C!tu$f0i2=7__arith!sD$=Q2!xe':!xN':g00X6S2Y!w~%!z_%Z!zP%ZQ1\Q1Gf1g00YMS2[Q1Dg00Z4S2\g00ZSS2]Q1=!xT$O2S2^g00[3S2_Q!s%gg00[RS2`!|0,a!s1,b!|H,!s9'c!s95dO3!{P'TQ2^O1S2eQ25O3S2fg00\1S2gQ2\!sG$DQ2\O1Q1T!sX%O1Q2\Q!u^$\V!sk+!~@%Tf0O1!t%%2\f1f0O3g00]3!s1$2O3i2>1y!}7$>i2?1x!s1$?S2hQ2^Q2e!wL&2eO2Q2dQ25!s7'5O2O<p,2L1O4S2iQ2fQ!w:$!tX$!w0'0O2S2j!vnV!s%jd!w,5k!s95l!s93!s$CS2m!ws0jO1S2nQ1MO3S2oQ!wn@hQ2jQ2n!ve'nO2Q2mQ1M!{U'M!vv'0O4S2pQ2og00]VS2q!y'&r!|E&2eO2S2sQ2q!tO&t!s?'nO2S2ug00^;S2vQ!#I-&2w!#6U$Q1KO2S2x!}5'!sB$y!sB'LO2!#K^$!s+%S2z!sN'!s\${g00^cS2|g00_?S2}!t,%f1O3pB0000i2@2Ha!y\$@S2~Q2{Q2|!si'!t'/12@S30Q!to&MO2S31Q!td,!s7$2!td'N!td233!t#&!tO&M!tO,!tI&34!tI1N!tI35g00_cf!uw&36!sO%fCO2Q2y!s\'EfE!sF&7!tP38!wu$bQ2FO1Q!#87+`TS39Q1>f1O2S3:Q!#87%Q2J!#6u+LQ2M!s%$NQ!#7q&a2S3;!sx$3O2S3<Q2Rg00aUS3=Q1>Q3<Q2SO3S3>O4Q2TO7Q2UQ2X!#6g$!#6[$!#6R$i2A4__x1!u|$A!sw$Hf0Q1If0!#8^$3?!u?$12Af0fEO1!#6k$i2B6__sat9!s6$Bi2C7!s6$10!s7$Ci2D!s7&!sX%Di2E!s7&2!s7$Ei2F!s7&3!s7$Fi2G5cstr!sh%Gi2H4cstr!s4$Hi2I2L!s`%I!s+%Q!#3K%pQ2oQ2rQ2sQ2tQ2uQ2wQ2zQ2~Q30Q31Q33Q34Q35Q36Q!wK8Q!w<JQ!vy&>!#;u&!xV$@O3Q2RQ!w=,!sB$2ZO2O3S3A!wEB!w=/Q1IQ3?!#@A%If0!sk$S3B!wF7!w<%!w1%!v~%!vs%!vh%!v_%!vW%!vQ0!up3!#?I%!uuI2Q!u_$@!uI&S3C!uL;Q2yf!x4%=S3DO9O5Q1XQ1eQ2@Q!#B2$cp,2zaQ!#B0%2CQ1M!#B#'af0Q!#An+Q!#Ai%d!#Ai%!u7d!x'&MO2S3E!weBQ32!u?'!#?E'!u0%!#?H&Q!#?C%2ZQ1cQ1Gf1!zV~!zV;<!z@03EO3S3F!z8N!~O+!v3$G!z/n!}Z~!}Z@FQ!}O+!}9TG!}9%!}/p!{l-iQ2?!{l&gp,2zf!{l/f!#[>&zf!{l8h!{lrfO2S3H!{lC!#:{%fO!{t9f!{t8g!{t~!{tOHO3S3I!{tW!v;$J!{t~!{t~!{t0I!{t^J!{t~XQ1qQ2>!{t&mQ1C!{r/l!z3$C!{n8oO2O2S3K!{qnlO2S3L!{qJl!{q6!#De&O2S3M!{r1m!{r~!{rOLO3S3N!{rW!v<$O!{r~!{r~!{r0N!{r^O!{r~XQ23Q2=g00b8S3PQ1:Q22!#g}$g00bRS3Qg00ceS3Rp,2j0Q2cQ2bO3O1S3SO2S3TQ!s\%!#bNI@Q1If?Q!#gl/Q3TO1S3U!#`v,3V!#aW-!s['uO2Q!#gQ0!s@'wO2Q!#fq0!s@'}O2Q!#f',!s=&20!#aP1!w;$0!s-&1!s-&!s>'3!#k-%3QQ!u}+l!u}+WO2S3X!u}@!tc'?Q1If>!ut%!uY1!s@'!#jC-Q3XO1S3Y!v6/Z!s[7!ut5!s@'!ut2!s=&!utJ!ul31Q2`Q2a!ul%[O2S3\!ul7!tR'>Q1If=!uc7!s@'uO2Q!uH1!s@'w!#g%,Q3\O1S3]!u}/^!s[7!uc2!s=&!ucB!u[6b!xI+_O2S3`!u[-!tA'=Q1If<!uR7!s@'!uR5!s@'wO2Q!u71!s@'!#n--Q3`O1S3a!ul/b!uR+!sX&!uR:Q1nQ!#w'3sO2S3c!t|2!sC'uO2S3d!u#$S3!#uX5wO2S3f!u,$S3g!sF5}O2S3hQ3bO4S3i!sC120O2S3jQ1pO4S3kO2S3lO2S3mO2!#<q$3cQ3S!#<q-sQ3SQ3S!#<q63U!#Eaq!v5$n!#<nIs!#<n63S!#E_63!#NU~!#NUNnO3S3o!#<kV!v9$p!#<k~!#<k~!#<k,o!#<k]p!#<k~Q3eQ3m!{l&dQ3W!{l/uQ3WQ3W!{l8Y!{lr!~^$q!{lJu!{l8W!{l8d!{l~!{lOqO3S3r!{lW!v9$s!{l~!{l~!{l0r!{l^s!{l~XQ3gQ3lg00e8S3tf<Q3fQ3[g00fPS3u!{v+wQ3[Q3[!{v8]!{vrwO2S3v!{vJw!{v8[!$93%27O2S3w!|%5fQ1FQ14O1S3x!|1~!|1LvO3S3y!|1W!vL$z!|1~!|1~!|10y!xn&3xO2S3{!|<[z!sg$Q!#jb~!#jbW{!{7I3x!{7,S3|!}\+iQ3k!#:J%hQ3_!#:J-}Q3_Q3_!}R8a!}Rr}O2S3}!}RJ}!}R8_!#:J7h!#:J~!#:JM}O3S3~!}?W}O2S40!}?~!}?~!}?0~!#:J\40!#:J|!{c%j!#ah020!#ah'!#aPn20O2S41!{NI20!{N-!#a=13j!{>~!{>N41O3S42!{>V!v%%3!{>~!{>~!{>/42!{>^3!{>|O4!s$3Q1XQ2;Q2<!#XJ%2:!#^A5`!#Xv&44O2S45!#a@XC!#XC-45O1S46Q!#XC+47!#`d6GO2Q!$Dl0!#`g&5O2Q!$DM0!s@'7O2Q!$D-,!s='9!#Y965!s-&6!s-&7!s-&8!u}6b!#^R&48O2S49!#a@OCO2Q!uY1!s@'!$G^-Q49O1S4:!v6/;!s[6!ut6!s@'!ut2!s='!utI!ul6d!xk+<O2S4=!#a@F!uc5!s@'GO2Q!uH1!#`L&!$I|-Q4=O1S4>!u}/?!s[7!uc2!s='!ucA!u[6k!xI+@O2S4A!#a@=!uR5!s@'!uR5!#`L&5O2Q!u71!s@'!$L1-Q4AO1S4B!ul/CO!#a@2!uR9!#cd5!#l-'4DO2S4E!#a`4CO2S4F!uD2!sC'GO2S4G!uG$S4H!sF425O2S4I!uM$S4J!sF57O2S4KQ4CO4S4L!sC29O2S4M!x^-EO1S4N!up,O4S4OO2S4PO2S4Q!#ax&4FQ44!#Ef-CQ44Q44!#Ef646!#EfkQ!#E[IC!#E[644!#E[64F!#=C~!#=CL2QO3S4R!#E[V!yU$S!#=C~!#=C~!#=C,R!#=C]S!#Y#~Q4HQ4QQ3tf<Q4GQ48Q!#Xu,!s6$48!{a8:!{a$3D!zD-8Q!#WB54GQ!#W:~!#W:L@O3S4T!zDWGO2S4U!zD~!zD~!zD0TQ!#W/[4U!#W/u!#Ug+4JQ4P!#7#%IQ4<!#M&-5Q4<Q4<!zD8>O!#Ugo!#9i$V!#M?I5!#727<!#727I!#MO~!#MOMVO3S4W!#MOV!v9$X!{l~!{l~!{l0W!#72]X!#72~Q4LQ4O!#72%KQ4@!#72,27Q4@Q4@!{l8B!{lr7O2S4Y!{lJ7!{l8@!#8Z7K!#8Z~!#8ZL4YO3S4Z!{lW!v9$[!{l~!{l~!{l0Z!#8Z][!#8Z|!#8Q$MQ4D!#8Q-9Q4DQ4D!{c8N!{cr9O2S4\!{cJ9!{c8D!#8Q7M!#8Q~!#8QM\O3S4]!{cW!v9$^!{c~!{c~!{c0]!#8Q]^!#^z~!#^z2!v?]!vB4g00ge!uz$9Q1>f2O2f!|5+O4!v]'g00hCS4_!vb8!s=:!|jF3<!w,&g00hgS4`Q2MO1!sw;3CQ!sH'!t&G!$g+$!%-$%2S4a!t:&O8O8Q!t9B!yDF3<g00iIS4b!tB$!#s@$KO2S4cQ1<O3!y_%!sD%4cQ19O3!tO&S4d!tN`4ag00il!#Ut+S4e!sw`2Qg00jS!wU,S4f!sw'g00k:S4g!xh9fQ!s@;eQ4dO7!w4%!w8$!|W@i2J4__x!#\B$J!zh'HQ1Cf0O!$m^+f!#kh$!$mS'!}3%f1!%$K+!$r~$f3!%$j%B!s[&Q1!%%A&4O!%%A+f5!sM&O!#]f$!t#,!s+212A!s+$Jf0Q37fEf1f@fAfBO6!~>_!#j,0!%;f-<f;f:O5ei2K2H!sf%Ki2L2WZ!v?$Li2M2_H!s2$M!$yv$n20010!s#$12!s/&i2N1!t?%Ni2O2P!sW%Oi2P2P8!s2$Pi2Q2P!$rH$Qi2R2H!t/%Ri2S1S!s1$Si2T2pv!s2$Ti2U1m!s1$Uo").
Qed.

Lemma init_srepI0_hz : forall (m : mem) (L : N -> option block) (HA : Z -> option Z) S body bW bP bH bB
    (b0 bw bp bh bb : N) cs wr wb9 ml lv st0 pv W P H B (kW kP kH kB : nat),
  rw_cells psegs m pv (zs_st_hz za zf j0 j1 S) ->
  rw_cells psegs m S (ZdInitRawP.di_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  init_u64 (bor body) 56 0 = 0 ->   (* zlib 1.4 (STATEMENT CHANGE, as ZdInitRepU.init_srepI0): gzhead is not stored *)
  rw_cells psegs m W [CB kW bW] -> length bW = kW -> Z.of_nat kW = 2 * Z.shiftl 1 wb9 ->
  rw_cells psegs m P [CB kP bP] -> length bP = kP -> Z.of_nat kP = 2 * Z.shiftl 1 wb9 ->
  rw_cells psegs m H [CB kH bH] -> length bH = kH -> Z.of_nat kH = 2 * Z.shiftl 1 (ml + 7) ->
  rw_cells psegs m B [CB kB bB] -> length bB = kB -> Z.of_nat kB = Z.shiftl 1 (ml + 6) * 4 ->
  0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 -> 0 < S -> S mod 8 = 0 ->
  ((0 < S /\ S + 5968 <= AddrP.img_lo) \/ AddrP.img_hi <= S) -> S + 5968 <= 2^47 ->
  ((0 < W /\ W + 2 * Z.shiftl 1 wb9 <= AddrP.img_lo) \/ AddrP.img_hi <= W) -> W + 2 * Z.shiftl 1 wb9 <= 2^47 ->
  ((0 < P /\ P + 2 * Z.shiftl 1 wb9 <= AddrP.img_lo) \/ AddrP.img_hi <= P) -> P + 2 * Z.shiftl 1 wb9 <= 2^47 ->
  ((0 < H /\ H + 2 * Z.shiftl 1 (ml + 7) <= AddrP.img_lo) \/ AddrP.img_hi <= H) -> H + 2 * Z.shiftl 1 (ml + 7) <= 2^47 ->
  ((0 < B /\ B + Z.shiftl 1 (ml + 6) * 4 <= AddrP.img_lo) \/ AddrP.img_hi <= B) -> B + Z.shiftl 1 (ml + 6) * 4 <= 2^47 ->
  P mod 2 = 0 -> H mod 2 = 0 ->
  let D := twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B in
  dsk_blocks_hz hdr L D S (DSLayout.DSP pv W P H B) -> dsk_apart pv S (DSLayout.DSP pv W P H B) D ->
  srep_atI0_hz za zf hdr m L HA pv zstrm0 D S (DSLayout.DSP pv W P H B) 0.
Proof.
  intros m L HA S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B kW kP kH kB HZ HC HL HZ56
    HW LW EW HP LP EP HH LH EH HB LB EB WR WB ML LV P0 P8 PH S0 S8 IS SU IW WU IP PU IH HU IB BU P2 H2 D BLK APt.
  assert (I0 : 0 < AddrP.img_hi) by (vm_compute; reflexivity).
  pose proof (Z.shiftl_nonneg 1 wb9) as SW. pose proof (Z.shiftl_nonneg 1 (ml + 7)) as SHs.
  pose proof (Z.shiftl_nonneg 1 (ml + 6)) as SL.
  assert (SW1 : 0 <= Z.shiftl 1 wb9) by (apply SW; lia).
  assert (SH1 : 0 <= Z.shiftl 1 (ml + 7)) by (apply SHs; lia).
  assert (SL1 : 0 <= Z.shiftl 1 (ml + 6)) by (apply SL; lia).
  clear SW SHs SL.
  unfold srep_atI0_hz, dsk_wr, dsk_invI, dsk_bytes, dsizesUI, DS6p.ds6p_windowA, DS6p.ds6p_prevA, DS6p.ds6p_headA,
    DS6p.ds6p_pendA.
  change (ds_window D) with (blk_bytes (bor bW) (2 * Z.shiftl 1 wb9)).
  change (ds_prev D) with (blk_ush (bor bP) (Z.shiftl 1 wb9)).
  change (ds_head D) with (blk_ush (bor bH) (Z.shiftl 1 (ml + 7))).
  change (ds_pending_buf D) with (blk_bytes (bor bB) (Z.shiftl 1 (ml + 6) * 4)).
  split; [exact (init_zsrepI_hz m pv S HZ P0 P8 PH)|].
  split; [reflexivity|]. split; [exact S0|]. split; [exact S8|]. split; [lia|].
  split; [change (ds_gzhead D) with 0; unfold gzh_addr; reflexivity|].
  split; [exact (init_scalarsI m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia) HZ56)|].
  split; [exact (init_arrays m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia))|].
  split; [unfold tree_lens; repeat split; reflexivity|].
  split.
  { unfold dsk_rangesI. change (ds_status D) with 42. change (ds_pending D) with (init_u64 (bor body) 40 0).
    change (ds_bi_valid D) with (swrap32 (init_u32 (bor body) 5940 0)). change (ds_wrap D) with wr.
    change (ds_w_bits D) with wb9. change (ds_hash_bits D) with (ml + 7). change (ds_level D) with lv.
    pose proof (init_u64_range (bor body) 40 0). pose proof (swrap32_range (init_u32 (bor body) 5940 0)). lia. }
  split.
  { change (ds_w_bits D) with wb9. change (ds_hash_bits D) with (ml + 7).
    change (ds_w_size D) with (Z.shiftl 1 wb9). change (ds_w_mask D) with (Z.shiftl 1 wb9 - 1).
    change (ds_hash_size D) with (Z.shiftl 1 (ml + 7)). change (ds_hash_mask D) with (Z.shiftl 1 (ml + 7) - 1).
    change (ds_hash_shift D) with ((ml + 7 + 3 - 1) / 3). change (ds_lit_bufsize D) with (Z.shiftl 1 (ml + 6)).
    change (ds_pending_buf_size D) with (Z.shiftl 1 (ml + 6) * 4).
    unfold blk_bytes, blk_ush. rewrite !arr_len_init. rewrite !Z.shiftl_1_l.
    repeat split; try lia; f_equal; lia. }
  split.
  { unfold blk_bytes. rewrite !arr_len_init.
    split; intros i Hi; rewrite arr_get_init; apply init_u8_range. }
  split.
  { unfold DPImg.psegs. cbn [DSLayout.p_window].
    eapply blk_bytes_cells; [exact HW | exact LW | exact EW | lia | lia]. }
  split.
  { unfold DPImg.psegs. cbn [DSLayout.p_prev].
    eapply blk_ush_cells; [exact HP | exact LP | exact EP | lia | lia]. }
  split.
  { unfold DPImg.psegs. cbn [DSLayout.p_head].
    eapply blk_ush_cells; [exact HH | exact LH | exact EH | lia | lia]. }
  split.
  { unfold DPImg.psegs. cbn [DSLayout.p_pending_buf].
    eapply blk_bytes_cells; [exact HB | exact LB | exact EB | lia | lia]. }
  split; [exact BLK|].
  split.
  { cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf DSLayout.p_strm].
    unfold blk_bytes, blk_ush. rewrite !arr_len_init.
    pose proof HC as (_ & WS). change (Z.of_nat (cells_size (ZdInitRawP.di_ok body pv wr wb9 ml lv st0 W P H B)))
      with 5968 in WS.
    pose proof HW as (_ & WW). pose proof HP as (_ & WP). pose proof HH as (_ & WH). pose proof HB as (_ & WB').
    cbn [cells_size csize] in WW, WP, WH, WB'. rewrite ?Nat.add_0_r in WW, WP, WH, WB'.
    rewrite EW in WW. rewrite EP in WP. rewrite EH in WH. rewrite EB in WB'.
    (* r15: the z_stream's 112 bytes, from the stream's cells (all 112 bytes) *)
    pose proof HZ as (_ & WZ). change (Z.of_nat (cells_size (zs_st_hz za zf j0 j1 S))) with 112 in WZ.
    unfold DS6p.ds6p_SIZE. split; [exact WS|]. split; [exact WW|]. split; [exact WP|].
    split; [exact WH | split; [exact WB' | exact WZ]]. }
  split; [exact APt|].
  { change (ds_wrap D) with wr. change (ds_level D) with lv. change (ds_high_water D) with 0.
    cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
    unfold blk_bytes, blk_ush. rewrite !arr_len_init. unfold DS6p.ds6p_SIZE.
    repeat split; lia. }
Qed.

End Hz.
