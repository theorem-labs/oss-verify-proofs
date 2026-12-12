(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*              (ASan deflate): the arithmetic and cell lemmas the walks of DUA/Zd/A_diStmt's deflateInit2_ pieces use:
   U's DU/Zd/ZdInitRawU lemmas restated without the U image (the walker's forms of sllw / negw / addw and of the
   hash_shift division, the struct's pieces), and the 22-slot split of deflateInit2_'s carved frame. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_diStmt.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_dikitF () := KReplay.lz_vm "##J;I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list!sF45Logic2eq!s`>3nat00C!tg<length!sF23Nat;of_num_uintK!sE16!u1%4uint01!sC27Decimal!sD%7!sD@;!sD@8!sD@:!sD@1C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:!sqZ4D17b4DUAU6DAUImg5psegsK!xTA2I!u1_5Cells4cell00K!spk5!u&B!w5a7InitMem?!w8'_recastC<!w?d3Tr22Zd8A_diStmt:adi_piece!wM3!|[%3and01!tGv2slK!}Z@1!sEA2I!t}<0!{p@2!sD@6!sD@4!tC84True00!vCrkitF6sl_lenC!tD78eq_ind_r!tb3Peano2le!#5<33Nat3add!#6T<bool00C56Stdlib5Arith8!sw$Na!sf%lebK!sfA1!sf?6leb_le!z&82eq!xd4!w$/!|ca!}u%8!|^%wf!#8P;3appC4!u8'Lists4List;firstn_all2!sc,!sG%7ListDef6!sJ%!sE;5skipn!y>zcat!u,79app_nil_r!v\f;!v\%bytes!suf:!su%size!yJ+6Z!yK$6BinInt1Z3add!y&,!#>c5!wS=repeatC!#AE?7Z_to_bv!t1@1!wyv=adi_zbody!~@$!#6_t9!t/+I4ELinuxProcessSemantics?!s<2<MemImageType7Segment!~m-!wa36of_nat!xw\6Common;Startup_kit<!#;8'app!w<v;!#;5+!#>Kl!#4Ff6c!|c%!uiu<!z#,gz".
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma swrap_id32 : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

(** [negw] of a small int, as the walker writes it *)
Lemma negw_small : forall x, -2^31 < x < 2^31 -> bv_swrap 32 (0 - x mod 18446744073709551616) = - x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma sllw_1 : forall w, 9 <= w <= 15 -> bv_swrap 32 (1 ≪ (w mod 32)) = Z.shiftl 1 w.
Proof.
  intros w Hw. assert (C : w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15) by lia.
  destruct C as [->|[->|[->|[->|[->|[->| ->]]]]]]; reflexivity.
Qed.

Lemma sllw_128 : forall ml, 1 <= ml <= 9 -> bv_swrap 32 (128 ≪ (ml mod 32)) = Z.shiftl 1 (ml + 7).
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma sllw_64 : forall ml, 1 <= ml <= 9 -> bv_swrap 32 (64 ≪ (ml mod 32)) = Z.shiftl 1 (ml + 6).
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma hshift_val : forall ml, 1 <= ml <= 9 -> ((Z.land (ml + 9) 255 * 171) mod 18446744073709551616) ≫ 9 = (ml + 9) / 3.
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma shl1_range : forall w, 0 <= w <= 30 -> -2^31 <= Z.shiftl 1 w < 2^31.
Proof.
  intros w H. rewrite Z.shiftl_1_l. split; [pose proof (Z.pow_nonneg 2 w ltac:(lia)); lia|].
  apply Z.pow_lt_mono_r; lia.
Qed.

(** a small nonnegative literal's signed value (pc-inflate's A_iinitF: the shadow slow path's signed compare) *)
Lemma signed_small64 : forall x, 0 <= x < 2 ^ 63 -> bv_signed (Z_to_bv 64 x) = x.
Proof.
  intros x H. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64)%Z with (2^64)%Z. change (2 ^ 64 `div` 2)%Z with (2^63)%Z.
  ZBridge.mlia.
Qed.

(** `andi a2,a3,-8` on a windowBits in 8 .. 15 *)
Lemma land_m8 : forall w, 8 <= w <= 15 -> Z.land w 18446744073709551608 = 8.
Proof.
  intros w H. assert (C : w = 8 \/ w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; reflexivity.
Qed.

Lemma symend_val : forall x, Z.shiftl x 1 + x + -3 = (x - 1) * 3.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. lia. Qed.

Lemma lbs_range : forall ml, 1 <= ml <= 9 -> 128 <= Z.shiftl 1 (ml + 6) <= 2^15.
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; cbv; split; discriminate.
Qed.

(** what Deflate.di_bad = false says about the arguments (U's di_ok_facts) *)
Lemma adi_ok_facts : forall level wb ml st0, Deflate.di_bad level 8 wb ml st0 = false ->
  1 <= ml <= 9 /\ 0 <= st0 <= 4 /\ 0 <= Deflate.di_level level <= 9 /\ 8 <= Deflate.di_wb wb <= 15 /\ -15 <= wb
  /\ (Deflate.di_wb wb = 8 -> Deflate.di_wrap wb = 1).
Proof.
  intros level wb ml st0 H. unfold Deflate.di_bad, Deflate.di_chk, ZIface.MAX_MEM_LEVEL, ZIface.Z_FIXED,
    ZIface.Z_DEFLATED in H.
  unfold Deflate.di_level, Deflate.di_wb, Deflate.di_wrap, ZIface.Z_DEFAULT_COMPRESSION in *.
  repeat (match goal with
          | H : context [?a <? ?b] |- _ => destruct (Z.ltb_spec a b)
          | H : context [?a =? ?b] |- _ => destruct (Z.eqb_spec a b)
          | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
          | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
          end; cbn [orb andb negb] in *; try discriminate); lia.
Qed.

Lemma sl_len : forall b o n, (o + n <= length b)%nat -> length (sl b o n) = n.
Proof. intros b o n H. unfold sl. rewrite length_firstn, length_skipn. lia. Qed.

Lemma firstn_add' : forall {A} n m (l : list A), firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof.
  induction n as [|n IH]; intros m l; [reflexivity|].
  destruct l as [|x l]; [destruct m; reflexivity|]. cbn. f_equal. apply IH.
Qed.

Lemma sl_cat : forall b o n o' k, o' = (o + n)%nat -> sl b o n ++ sl b o' k = sl b o (n + k).
Proof.
  intros b o n o' k ->. unfold sl. rewrite firstn_add'. f_equal. rewrite skipn_skipn.
  replace (n + o)%nat with (o + n)%nat by lia. reflexivity.
Qed.

(** the grant as the struct's pieces *)
Lemma adi_pieces_split : forall (m : mem) S body, length body = 5968%nat ->
  rw_cells psegs m S [CB 5968 body] -> rw_cells psegs m S (adi_pieces body).
Proof.
  ltac2:(KReplay.run1z (kr_t_A_dikitF ()) [] "#'Kbp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VO1O1O1S13!s/%O1O1g002;Q10Q11Q!s>%S14O1pB1000g002]g003;Q14O1S15g003[S16g0045S17g004TS18Q14f0O2g0054S19g005SS1:g0060S1;g006NS1<g006lS1=g007JS1>g007hS1?!t^,O1S1@O3g008Fg009QS1Af3f2g00:aS1Bg00;AS1Cg00<KS1DQ1@f1!tG$=US1EQ1CO1O3O4g00>5Q1Af4f3Q1BQ1CQ!sS%2O2Q!sN+S1Fg00?JS1Gf2O1f0g00@hS1HQ16Q17Q!uO$g00ACS1I!tS$BYS1Jg00C8S1KQ!s%9J!uA,L!s/'MO1S1NO3S1OO2Q1N!uY$CWS1P!t9/Q1If2Q1NQ1LO3S1QO2!s0&RQ!sO8!tD/N!tD,S!s\&T!sf+U!sfES!sf,V!to$S1W!ty&S1X!sfE!s%/V!x?/!sz%Y!sp&Z!sz+[!szQY!sz5\Q1VO3S1]O2!s0&^!szQ!s%;\!t:3!tB,_!s1,`!v{&a!w,+b!tME`!sf,c!s\&d!sf+e!sfEc!sf,f!vg&g!vq+h!uuQf!uU5i!sp&j!sz+k!szQi!sz5l!s?$J!}#%mO2!s5/n!t+<lO1S1oQ1MO3S1pO2!s0&q!t]No!tX3r!w-&s!w8+t!suEr!sf,u!s\&v!sf+w!sfEu!sf,x!s\&y!sf+z!sfEx!sf,{!s\&|!sf+}!sfE{!sf,~!xB%20!xL'21!xLQ~O!vp0O1S2!sp'3!sz+4!szP22!sz55!sp&6!sz+7!szQ5!sz58!sp&9!sz+:!szQ8!sz5;!wL%2<!wV'2=!szD2;!sf,>!s\&?!sf+@!sfE>!sf,A!s\&B!sf+C!sfEA!sf,D!s\&E!sf+F!sfED!sf,G!s\&H!sf+I!sfEG!sf,JQ1`O3S2KO2!s0&L!zNQ!s%~!s%?2!#=y'!s${S2M!vp&N!vz+O!vzEM!sf,P!s\&!#?''2!#?'D2P!sf,SQ!u}D!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%^2SO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$iS2TO3S2UO2Q!s0%V!$gM~!$gMk!s%~!s%~!s%~!s%~!s%~!s%02T!zmE!s$~!s$>S2W!sKE!s$~!s$~!s$KS2XQ2WO3S2YO2!s0&Z!#3189Q1:Q1;Q1>!s%'!%3L02[!$xt%\!$x~']!spE<Q1=!sp4^!$q6%_!$q@'`!spB<g00D2S2aQ2a!su4b!sk&c!su+d!suCQ2ag00DP!sr4e!sh&f!sr+g!srF!vM7hQ1_O3S2iO2!s0&j!spD1;g00Dn!sr4k!w7&l!wA+m!srE=!vJ7n!sf&o!sp+pg00ELS2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2g00EhS3Ff2Q1JQ1Ng00GBS3G!v3$@Q17g00G`S3Hg00H:S3I!sM%O2S3Jf0O2i201npB0120!sY$!%&1%g00HQS3Kg00I1S3Lf1!%<x%IQS3MO3Q3Hf2f1O2!%=j$S3NQ3H!sK%Q16Q3KQ3L!sG%Q3MO3S3O!sO%Q3OQ3Hf3f2!sa'g00J1!s`%f1n20010!s#$12!s-%0i211m!tp$1!tv%S3P!ty&3NpB1!s>$1!s>$Qf0Q3JQ1@g00JTS3R!tW$MO2S3SO3i222H0pB2122!yG%f!wf$Tf1O6O4Q1HQ1RQ3EQ!vl%NQ1LQ!vg-Q3HQ3I!%<6%2S3Uf0O2!vX&3PQ!tK%UQ1@Q3SO3!t5&!t'0UQ3D!t'&S!t':S!t'&V!t'7V!t'?XQ3C!t'&VQ1N!t'7V!xg&W!t'7W!t'?[Q3B!t'&Y!t':Y!t'&X!t'7X!t'?^Q3A!t'&\Q1V!t'7\Q1VO2S3Y!t'7Y!t'?bQ3@!t'&`!w::`!w:&Z!t'7Z!t'?eQ3?!t'&c!t':c!t'&[!t'7[!t'?hQ3>!t'&f!w::f!w:&\!t'7\!t'?kQ3=!t'&i!t':i!t'&]!t'7]!t'?nQ3<!t'&!%=<'!t07!%=Y+2S3^!t57^!t5?qQ3;!t5&oQ1M!t07oQ1!~\$_!t'7_!t'?tQ3:!t'&r!xI:r!xI&`!t'7`!t'?wQ39!t'&u!t':u!t'&a!t'7a!t'?zQ38!t'&x!t':x!t'&b!t'7b!t'?}Q37!t'&{!t':{!t'&c!t'7c!t'>21Q36!t'&~!zS:~!zS&d!t'7d!t'?4Q35!t'%22!t'9!%?[$2S3e!t'7e!t'?7Q34!t'&5!t':5!t'&f!t'7f!t'?:Q33!t'&8!t':8!t'&g!t'7g!t'?=Q32!t'&;!x?9!%?v$2S3h!t'7h!t'?@Q31!t'&>!t':>!t'&i!t'7i!t'?CQ30!t'&A!t':A!t'&j!t'7j!t'?FQ2~!t'&D!t':D!t'&k!t'7k!t'?IQ2}!t'&G!t':G!t'&l!t'7l!t'?LQ2|!t'&JQ1`!t'7JQ1`O2S3m!t'7m!t'?OQ2{!t'&M!u0:M!u0&n!t'7n!t'?RQ2z!t'&P!t':P!t'&o!t'7o!t'?VQ2y!t'&SQ2T!t'7SQ2TO2S3p!t'7p!t'?ZQ2x!t'&XQ2W!t'7XQ2WO2S3q!t'7q!t'?]Q2w!t'&[!~]:[!~]&r!t'7r!t'?`Q2v!t'&^!w::^!w:&s!t'7s!t'?dQ2u!t'&b!t':b!t'&t!t'7t!t'?gQ2t!t'&e!t':e!t'&u!t'7u!t'?jQ2s!t'&hQ1_!t'7hQ1_O2S3v!t'7v!t'?mQ2r!t'&k!x?:k!x?&w!t'7w!t'?pQ2q!t'&n!t':n!t'&x!t'7x!t':g00JnO4!s$kg00KJS3y!%dt,NQ!%cL$!s7+LQ!%c2$!s7/T!s70NQ!%b+$!s7/Z!s70VQ!%`V$!sj/a!s73d!sj3g!s73j!s70!#FP%!%\d$!s<+MQ!%\?$!t$/s!s73v!s73y!s73|!tJ2!%YM$!s7/3!s736!s739!s{2!%VI$!s7/?!s73B!s73E!s73H!s70`Q!%Sf$!sH/N!s73!x,02TQ2U!s70WQ2Y!u13\!sj3_!s73c!s73f!s70_Q!#\\$!s{/l!s73oO!%kv,!s$kS3zO1eQ3yQ!%lg$!s3$GQ15Q2oQ15Q16Q15g00LVS3{!#]E%3!#Z,%3S3|Q!s</!%kt%3}!s<0!%kJ%3~!s<0!%jx%40!s<0!%j:%41!s<0!%iT%42!s<0!%hC%43!s<0!%gq%44!s<0!%gG%45!s<0!%fa%46!s<0!%e{-47!sA0!%e[%48!s<0!%dz%49!s<0!%dP%4:!s<0!%c~%4;!s<0!%cT%4<!s<0!%c&%4=!s</!%bD&4>!s<0!%a^%4?!s<0!%`x%4@!s<0!%`:%4A!s<0!%_h%4B!s<0!%_>%4C!s<0D!s<&D!s<0!%^B%4E!s<0!%]p%4F!s<0!%Zr%4G!s<0!%ZH%4H!s<0S!#v%$4I!s<0!#j>%4J!s<0!#ib%4K!s<0!#i-%4L!s<0!#hM%4M!s<0!#go%4N!s<0!#g;%4O!s<0!#f]%4Pf0!|yE!s$I!t-%f3!~I$4O1S4QO3O3i231lpB0123!}V%f2!}U+!ta&!}C+!}6+!}%+!|t+!|g+!|Z+!|M+!|@+!|3+!{~+!{l+!{_+!{R+!{E+!{8+!{'+!zv+!zi+!z\+!zO+!zB+!z5+!z$+!ys+!yf+!yY+!yL+!y?+!y2+!x}+!xp+!xc+!xV+!xI+!x<+4P!x?&!#k+$!s$kf0O3!wz/Q1I!#Aw$!#ei%NO2S4RO3S4S!x;~!x;~!x;~!x;V!};kf3!w}8h!w}$_Q4RO2S4TO3S4U!w}~!w}~!w}~!w}M!wti!wr:e!wr$LQ4TO2S4VO3S4W!wr~!wr~!wr~!wrD!wig!wg:b!wg'VO2S4XO3S4Y!wg~!wg~!wg~!wg;!w^e!w\:^!w\'XO2S4ZO3S4[!w\~!w\~!w\~!w\2!wSc!wQ:[!#>c%4ZO2S4\O3S4]!wQ~!wQ~!wQ~!wQ%!wHa!wF:XQ3IQ2WQ4\O2S4^O3S4_!wF~!wF~!wF{!w=_!w;:S!w;$TQ4^O2S4`O3S4a!w;~!w;~!w;r!w2]!w0:P!#88&`O2S4bO3S4c!w0~!w0~!w0i!w#[!v}:M!v}'bO2S4dO3S4e!v}~!v}~!v}`!vtY!vr:J!vr$`Q4dO2S4fO3S4g!vr~!vr~!vrW!viW!vg:G!z['fO2S4hO3S4i!vg~!vg~!vgN!v^U!v\:D!v\'hO2S4jO3S4k!v\~!v\~!v\E!vSS!vQ:A!vQ'jO2S4lO3S4m!vQ~!vQ~!vQ<!vHQ!vF:>!vF'lO2S4nO3S4o!vF~!vF~!vF3!v=O!v;:;!v;'nO2S4pO3S4q!v;~!v;~!v;&!v2M!v0:8!#P1&pO2S4rO3S4s!v0~!v0|!v#K!u}:5!u}'rO2S4tO3S4u!u}~!u}s!utI!ur:2!ur'tO2S4vO3S4w!ur~!urj!uiG!ug91~!ug'vO2S4xO3S4y!ug~!uga!u^E!u\:{!#5B&xO2S4zO3S4{!u\~!u\X!uSC!uQ:x!uQ'zO2S4|O3S4}!uQ~!uQO!uHA!uF:u!uF'|O2S4~O3S50!uF~!uFF!u=?!u;:r!u;'~O2S51O3S5!$#E~!$#E<!u2=!u0:o!u0$MQ51O2S53O3S54!u0~!u04!u#;!t}:l!t}$!$<:%53O2S55O3S56!u&~!u&'!ty9!tw:i!#6f%55O2S57O3S58!tr}!ti7!tg:f!tg'7O2S59O3S5:!tgt!t^5!t\:c!|G&59O2S5;O3S5<!t\k!tS3!tQ:`!tQ';O2S5=O3S5>!tQb!tH1!tF:\!tF$VQ5=O2S5?O3S5@!tFY!t=/!t;:Y!xd'?O2S5AO3S5B!t;P!t2,!t0:V!t0'AO2S5CO3S5D!t0G!t#'!s}:S!wd'CO2S5EO3S5F!s}>!st%!sr:N!sr'EO2S5GO3S5H!sr5f0!sg<J!uZ'GO2S5IO3S5J!sg+f0!s\,g00M3Q14Q5If2!si$!$Me+f0Q5I!$MZ31@Q5I!$N_86!$D0$MS!sw%g00N2Q14Q1Jf2!ud$2O3e!u;&5!s:$e!uC&1OQ5HO3g00NPS5K!u9%1N!u9%Q3R!t_$JO2O6O!#78&1QQ5FO3Q!sT%NQ1LQ1SQ5E!sT'U!sT1TQ5D!sT+S!sT$VQ5C!sT'V!sT1WQ5B!sT+V!t,$YQ5A!sT'W!sT1ZQ5@!sT+Y!sT$\Q5?!sT'X!sT1]Q5>!sT+\!t,$`Q5=!sT'Y!sT1aQ5<!sT+`!u-$cQ5;!sT'Z!sT1dQ5:!sT+c!sT$fQ59!sT'[!sT1gQ58!sT+f!u-$iQ57!sT'\!sT1jQ56!sT+i!sT$lQ55!sT']!sT1mQ54!sT+!$p6+1oQ53!sY'^!sY1pQ52!sY+oQ1MQ1rQ51!sT'_!sT1sQ50!sT+r!ua$uQ4~!sT'`!sT1vQ4}!sT+u!sT$xQ4|!sT'a!sT1yQ4{!sT+x!sT${Q4z!sT'b!sT1|Q4y!sT+{!sT$~Q4x!sT'c!sT020Q4w!sT+~Q1NQ22Q4v!sT'd!sT13Q4u!sT'!$lH$25Q4t!sT'e!sT16Q4s!sT+5!sT$8Q4r!sT'f!sT19Q4q!sT+8!sT$;Q4p!sT'g!sT1<Q4o!sT+;Q1LQ2>Q4n!sT'h!sT1?Q4m!sT+>!sT$AQ4l!sT'i!sT1BQ4k!sT+A!sT$DQ4j!sT'j!sT1EQ4i!sT+!$S'$GQ4h!sT'k!sT1HQ4g!sT+G!sT$JQ4f!sT'l!sT1KQ4e!sT+JQ1`Q2MQ4d!sT'm!sT1NQ4c!sT+M!t&$PQ4b!sT'n!sT1QQ4a!sT+P!sT$SQ4`!sT'o!sT1UQ4_!sT+SQ2TQ2XQ4^!sT'p!sT1YQ4]!sT+XQ2WQ2[Q4\!sT'q!sT1\Q4[!sT+[!xh$^Q4Z!sT'r!sT1_Q4Y!sT+^!u-$bQ4X!sT's!sT1cQ4W!sT+b!sT$eQ4V!sT't!sT1fQ4U!sT+e!sT$hQ4T!sT'u!sT1iQ4S!sT+hQ1_Q2kQ4R!sT'v!sT1lQ2!zp,k!u\$!$ak$!sT%w!sT/f2Q4QO3g00OjS5L!%/d%!sr,o!sE$Q!s@$Q2!wq$!#;6'PHS5MQ3zO1Q5MQ1FO1S5N!#;0,M!$Y$'Q!s>%!tO$g00QW!sT$O2O9i241HpB0124i251L!s1$5i264body!s4$6i271S!s1$7!s+$1o").
Qed.

(** zlib 1.4 (                 ): deflateInit2_ clears the grant after its first 8 bytes with
    __asan_memset(S + 8, 0, 5960) (read in the 1.4 link at + 0x1d8 .. + 0x1ec). The lemmas below cut the grant for
    that call and put it back as the struct's pieces over A_diStmt.adi_zbody. *)
Lemma adi_zbody_len : forall b, length b = 5968%nat -> length (adi_zbody b) = 5968%nat.
Proof.
  intros b L. unfold adi_zbody. rewrite length_app, length_firstn, repeat_length, L. reflexivity.
Qed.

(** the grant before the memset: strm's 8 bytes and the 5960 bytes the memset clears *)
Lemma adi_grant_split : forall (m : mem) S body, length body = 5968%nat ->
  rw_cells psegs m S [CB 5968 body] ->
  rw_cells psegs m S [CB 8 (firstn 8 body)] /\ rw_cells psegs m (S + 8) [CB 5960 (skipn 8 body)].
Proof.
  intros m S body L H.
  assert (H2 : rw_cells psegs m S ([CB 8 (firstn 8 body)] ++ [CB 5960 (skipn 8 body)])).
  { eapply InitMem.rw_cells_recast; [exact H| | |].
    - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn, L.
      split; [reflexivity|]. split; [reflexivity| exact I].
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
    - reflexivity. }
  apply Startup_kit.rw_cells_app in H2. exact H2.
Qed.

(** the struct's pieces with gzhead's (offset 56) read as the NULL pointer that its eight zero bytes are *)
Definition adi_pieces0 (b : list byte) : list cell :=
  [CB 8 (sl b 0 8); CB 4 (sl b 8 4); CB 4 (sl b 12 4); CB 8 (sl b 16 8); CB 8 (sl b 24 8); CB 16 (sl b 32 16);
   CB 4 (sl b 48 4); CB 4 (sl b 52 4); C8 (Z_to_bv 64 0); CB 8 (sl b 64 8); CB 1 (sl b 72 1); CB 7 (sl b 73 7);
   CB 4 (sl b 80 4); CB 4 (sl b 84 4); CB 4 (sl b 88 4); CB 4 (sl b 92 4); CB 8 (sl b 96 8); CB 8 (sl b 104 8);
   CB 8 (sl b 112 8); CB 8 (sl b 120 8); CB 4 (sl b 128 4); CB 4 (sl b 132 4); CB 4 (sl b 136 4); CB 4 (sl b 140 4);
   CB 4 (sl b 144 4); CB 48 (sl b 148 48); CB 4 (sl b 196 4); CB 4 (sl b 200 4);
   CB 2804 (sl b 204 2804); CB 2880 (sl b 3008 2880); CB 8 (sl b 5888 8); CB 4 (sl b 5896 4); CB 4 (sl b 5900 4);
   CB 4 (sl b 5904 4); CB 44 (sl b 5908 44); CB 8 (sl b 5952 8); CB 8 (sl b 5960 8)].

Lemma adi_zbody_gz : forall b, length b = 5968%nat -> cbytes (C8 (Z_to_bv 64 0)) = sl (adi_zbody b) 56 8.
Proof.
  intros b L. unfold sl, adi_zbody. rewrite skipn_app.
  rewrite (@skipn_all2 _ 56 (firstn 8 b)) by (rewrite length_firstn, L; apply Nat.leb_le; reflexivity).
  cbn [app]. rewrite length_firstn, L. vm_compute. reflexivity.
Qed.

(** the grant after the memset as the struct's pieces *)
Lemma adi_zpieces : forall (m : mem) S body, length body = 5968%nat ->
  rw_cells psegs m S [CB 8 (firstn 8 body)] -> rw_cells psegs m (S + 8) [CB 5960 (repeat (Z_to_bv 8 0) 5960)] ->
  rw_cells psegs m S (adi_pieces0 (adi_zbody body)).
Proof.
  ltac2:(KReplay.run1z (kr_t_A_dikitF ()) [] "#'s5p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VO1O1O1S13!s/%O1S14O1g002;Q10Q11Q13O1S15O1S16O1pB1!t'$7g002]S18g003;S19Q16O1S1:g003[S1;g0045S1<g004TS1=Q16f0O2g0054S1>g005SS1?g0060S1@g006NS1Ag006lS1Bg007JS1Cg007hS1D!tm'!tq%EO3g008FS1Fg009QS1Gf3f2g00:aS1Hg00;AS1Ig00<KS1Jg00C8S1KQ!s%7g00BYS1L!t+,M!s/'NO1S1Og00MSS1PQ16Q1Of1O3!u=$=US1QQ1IO1O3O4Q1FQ1Gf4g00ReS1Rf3g00SB!v\$O2Q1HQ1IQ1JQ1>Q1?Q1@Q1AQ!u\$D2S1SQ!uW3Tg00S`Q16g00T?S1UQ15g00TeS1VO2Q1TO3S1WO2S1XQ!tT+S1YO4g00UCf3f2O2Q1;Q1<Q!wB$g00VdS1Zf!t^&EO3Q19g00XAS1[O1Q17Q18Q19!sr$!s-'g00CWS1\Q1Ff4!w$&LVS1]Q1If1f0!up%!sE$5!sG%!v$$f5f4Q!uz&Y@S1^g00QWS1_f2!uW$2f1O4O2S1`!ye%Q!t0-f1!si%4f3Q1Rf2Q1^Q1_f!v8%2f0O4O2!t>+Q!tX%2!w[$4!zZ'aQ1`Q1Ff6!tV%!sI$3f2!sI,g00Y`!t='f0O5f0n20010!s#$12!s-%0i203cs2pB0120i213cs1!s3$1i221A!s1$2i231m!s1$3i244segs!s4$4!vb$!vx<Q1apB1120!s+$1!s+$2!s+$3!s+$4f0Q1Gf7f6!yR-OQ!zD+5O3S1bO2S1c!xo/dQ1Yg00@hS1e!zQ&!si$d!z`+7Q1Rf6!vt%Q1d!vu%Q1YO!x,&O6i251HpB2125!sZ&6f5!ve%!tZ94O3O2!tT,Q1YO3!zG$>5!tO+!sd%d!sB$S1fg00[9Q1Zf5!{V%gf0Q1e!zo2ACS1h!sK&Q1LQ1OO3S1iO2!s0$!yK$!sV,Q!sQ-OQ1MO3S1jO2!s0&k!sT>!~l/O!}9,l!sa&m!sk+n!skJl!sk,o!u'&p!u'&S1q!skJ!s%/o!~{/!t#%r!su&s!t#+t!t#Vr!t#5uQ1oO3S1vO2!s0&w!t#V!s%;u!t?3!tG,x!s1,y!w7&z!wA+{!tRJy!sk,|!sa&}!sk+~Q1\g00ELS20!uJb|!t6+2!uA52!wY&23!wc'24!t>U22!t#55!sB$L!~J$26O2!s5/7!t1@25O1S28Q1NO3S29O2!s0&:!tgR28!tb3;!v|%2<!w-'2=!szI2;!sk,>!sa&?!sk+@!skJ>!sk,A!sa&B!sk+C!skJA!sk,D!sa&E!sk+F!skJ!#=Y'S2G!xe&H!xo+I!xoVGO!w10O1S2J!su&K!t#+L!t#VJ!t#5M!su&N!t#+O!t#VM!t#5P!su&Q!t#+R!t#VP!t#5S!we&T!wo+U!woJS!sk,V!sa&W!sk+X!skJV!sk,Y!sa&Z!sk+[!skJY!sk,\!sa&]!sk+^!skJ\!sk,_!sa&`!sk+a!skJ_!sk,bQ1yO3S2cO2!s0&d!wxU!s%~!s%@2bO1!s$~!v?$e!vz&f!w++g!w+Je!sk,h!sa&i!sk+j!skJh!sk,kQ!v/D!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%^2kO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$iS2lO3S2mO2Q!s0%n!$g\~!$g\p!s%~!s%~!s%~!s%~!s%~!s%02l!zrE!s$~!s$>S2o!sKE!s$~!s$~!s$KS2pQ2oO3S2qO2!s0&r!#36=!%;<'C!s%'!%;702s!$yS%t!$y]'u!suJAQ1B!su4v!$qJ%w!$qT'x!suGAQ1SQ!%<}42!%-O%2!%-O'2{!suKg00DP!sw4!%-[%2!%-['2~!tnM!v\430Q1xO3S31O2!s0&2!suJ@g00Dn!sw43!wK%34!wU'35!sw>T!sJ&6!sT+7Q20O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2g00EhS3[!uN+LQ1Og00GBS3\!uo$EQ1<g00G`S3]g00H:S3^!%:8%2S3_f0O2i261npB0126!sY$<!vV%g00HQS3`g00I1S3af1!%G4%IQS3bO3Q3]f2f1O2!%@S%3cQ3]!sK%Q1;Q3`Q3a!sG%Q3bO3S3d!%Aq%3dQ3]!%Cv$!%@k'J1!s`%f1!%@e6!%@;$!tq%S3e!tt&3c!%?d,6S3ff0Q3_Q1Eg00JTS3g!tR$bO2S3hO3!%>]&!xx%!vM$O2S3if1O6O4Q1eQ1kQ3ZQ!vk-OQ1MQ!vf-Q3]Q3^!%=C%2S3jf0O!%BJ$6Q3eQ!tO%jQ1EQ!t?-!t00nQ3Y!t0/l!t0:l!t0&k!t07k!t0?qQ3X!t0/oQ1O!t07o!xp&l!t07l!t0?tQ3W!t0/r!t0:r!t0&m!t07m!t0?wQ3V!t0/uQ1o!t07uQ1oO2S3n!t07n!t0?{Q3U!t0/y!wN:y!wN&o!t07o!t0?~Q3T!t0/|!t0:|!t0&p!t07p!t0>20Q3Sg00JnS3q!s7$4Q3R!tA-22!w_9!%>&$2S3r!tA7r!tA?7Q3Q!t0/!%=s'!t57!%>8+2S3s!t:7s!t:?:Q3P!t:/8Q1N!t578Q1NO2S3t!t07t!t0?=Q3O!t0/;!wi9!%>m$2S3u!t07u!t0?@Q3N!t0/>!t0:>!t0&v!t07v!t0?CQ3M!t0/A!t0:A!t0&w!t07w!t0?FQ3L!t0/D!t0:D!t0&x!t07x!t0?IQ3K!t0/G!zv:G!zv&y!t07y!t0?LQ3J!t0/J!t0:J!t0&z!t07z!t0?OQ3I!t0/M!t0:M!t0&{!t07{!t0?RQ3H!t0/P!t0:P!t0&|!t07|!t0?UQ3G!t0/S!xX:S!xX&}!t07}!t0?XQ3F!t0/V!t0:V!t0&~!t07~!t0?[Q3E!t0/Y!t0:Y!t0%40!t0640!t0?^Q3D!t0/\!t0:\!t0&1!t071!t0?aQ3C!t0/_!t0:_!t0&2!t072!t0?dQ3B!t0/bQ1y!t07bQ1yO2S43!t073!t0?gQ3A!t0/e!u::e!u:&4!t074!t0?jQ3@!t0/h!t0:h!t0&5!t075!t0?nQ3?!t0/kQ2l!t07kQ2lO2S46!t076!t0?rQ3>!t0/pQ2!#@w6!#Qp$2S47!t077!t0?uQ3=!t0/s!#3<9s!#3<$48!t078!t0?xQ3<!t0/v!wN:v!wN&9!t079!t0?{Q3;!t0/!#C39!#RQ$2S4:!t07:!t0?~Q3:!t0/!#C39!#Rb$2S4;!t07;!t0>32Q39!t0-30Q1x!t06!#Ru$2S4<!t07<!t0?5Q38!t0/3!xX9!#S-$2S4=!t07=!t0?7Q20!t0-1T!#Io9T!t0&>!t07>!t0;3qO4!s$kg00KJS4?!%f{0iO2S4@!s:-MQ1jO2S4A!s:1mO2S4B!sb1pO2S4C!s:1sO2S4D!s:-oQ1vO2S4E!sv1zO2S4F!s:1}O2S4G!s:%g00\XQ1UQ14Q1VO2O1S4H!t9023O2S4!%iB-!#HE%26O2S4J!s?-NQ29O2S4K!t>02<O2S4L!s:1?O2S4M!s:1BO2S4N!s:1EO2S4O!t_1HO2S4P!s:1KO2S4Q!s:1NO2S4R!s:1QO2S4S!t21TO2S4T!s:1WO2S4U!s:1ZO2S4V!s:1]O2S4W!s:1`O2S4X!s:-yQ2cO2S4Y!sN1fO2S4Z!s:1!y>$[!s:,2lQ2!y&$\!s:-oQ2qO2S4]!uR1tO2S4^!sv1wO2S4_!s:1!y&$`!s:1!y&$a!s:-xQ31O2S4b!t2034O2S4c!s:1!xv$d!%o8+!s$kS4eO1eQ4?Q1gO1e!~M$:!#_/,21!#^}$4f!s>$;!s+$]!%os$]bS4g!to&!sX%6O!%o|+4hO2O1!sS%Q!sN&M!sN/!%oy%4i!sNB!%o\%4j!sN5!tF0!%o?%4k!sNB!%nf%4l!sN5o!sN/!%n5%4m!tnB!#e`%4n!sNB!#e7%4o!sN,f0!tv=!%ky&4p!s~5!~|&!sS-!%kM-4q!sX5N!sS/!%k:%4r!u$A!%jf&4s!sNB!%jI%4t!sNB!%j+%4u!sNB!%ig%4v!x8A!%iJ&4w!sNBJ!sN&x!sNB!%h@%4y!sNB!%gg%4z!u>B!%g6%4{!sNB!%fq%4|!sNB!%fT%4}!sNB!%f7%4~!sNB!%er%50!sN5y!sN/!%eU%51!svB!%bd%52!sNB!%bG%53!sN42l!sN/k!#~5$54!sN5!}`/!#rW&55!w~B!#r0%56!tnB!#qa%57!sNB!~X&58!sNB!~X&59!sN5x!sN-!#pB&5:!u>A!#oq&5;!sNA!#ok&5<!sN%Q!&5#$5=!#8eD!s$K!tK4!&&_&6O3S5>!tn2XO1Q5=O3S5?O3O3i271lpB0127!#9n%36!#9\1Q4h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/&!wT-!#:p%5@!sJ'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&5!#8Z&5!vQ'52!s/'!w-'54!s/'5!s/'6!s/'7!s/'8!s/'9!s/'!vk'5;f0O3!s$i!sy'>!s/&1W!xI&AO3O3!xD01W!xD{!x2~!x2~!x2bQ5<O3!s$i!sz'>!y-%!w|1!|@$!#Py%!#ul%OO2S5BO3S5C!xA~!xA~!xA~!xAV!}Dk!sw'>Q1WO3S5D!x9=0!x9$xQ5BO2S5EO3S5F!x9~!x9~!x9~!x9M!x0iQ!wx>2|!wx$MQ5EO2S5GO3S5H!wx~!wx~!wx~!wxD!wog!wm@y!wm'GO2S5IO3S5J!wm~!wm~!wm~!wm;!wde!wb@v!wb'IO2S5KO3S5L!wb~!wb~!wb~!wb2!wYc!wW@s!#?7%5KO2S5MO3S5N!wW~!wW~!wW~!wW%!wNa!wL@pQ3^Q2oQ5MO2S5OO3S5P!wL~!wL~!wL{!wC_!wA@k!wA$lQ5OO2S5QO3S5R!wA~!wA~!wAr!w8]!w6@h!#8P&QO2S5SO3S5T!w6~!w6~!w6i!w,[!w'@e!w''SO2S5UO3S5V!w'~!w'~!w'`!vzY!vx@b!vx$yQ5UO2S5WO3S5X!vx~!vx~!vxW!voW!vm@_!zg'WO2S5YO3S5Z!vm~!vm~!vmN!vdU!vb@\!vb'YO2S5[O3S5\!vb~!vb~!vbE!vYS!vW@Y!vW'[O2S5]O3S5^!vW~!vW~!vW<!vNQ!vL@V!vL']O2S5_O3S5`!vL~!vL~!vL3!vCO!vA@S!vA'_O2S5aO3S5b!vA~!vA~!vA&!v8M!v6@P!#Ps&aO2S5cO3S5d!v6~!v6|!v,K!v'@M!v''cO2S5eO3S5f!v'~!v's!uzI!ux@J!ux'eO2S5gO3S5h!ux~!uxj!uoG!um@G!um'gO2S5iO3S5j!um~!uma!udE!ub@D!#5`&iO2S5kO3S5l!ub~!ubX!uYC!uW@A!uW'kO2S5mO3S5n!uW~!uWO!uNA!uL@>!uL'mO2S5oO3S5p!uL~!uLF!uC?!uA@;!uA'oO2S5qO3S5r!uA~!uA=!u8=!u6@8!u6$NQ5qO2S5sO3S5t!u6~!u64!u,;!u'@5!u'$!$@b%5sO2S5uO3S5v!u0~!u0'!u#9!t}@2!#78&uO2S5wO3S5x!tx}!to7!tm@1!tm'wO2S5yO3S5z!tmt!td5!tb?1!#{J'yO2S5{O3S5|!tbk!tY3!tW@!#x4'{O2S5}O3S5~!tWb!tN1!tL@u!tL$oQ5}O2S60O3S61!tLY!tC/!tA@r!x|&60O2S62O3S63!tAP!t8,!t6@o!t6'2O2S64O3S65!t6G!t,'!t'@l!w|&64O2S66O3S67!t'>!sz%!sx@O!sx'6O2S68O3S69!sx5f0!smBL!ul'8O2S6:O3S6;!sm+f0!sb-S6<!se'!sb%6<Q3g!t;,1b!$1r$6=O2!$A|%6!sR'O3g00M3!s:0!ss$!$_~+f0Q6:!$_s31EQ6:!$_s6O6!u`'!t8&g00N2!tV$L!tC+O3Q6=O3!'FA$:Q6;!s5'!u#%iQ69!th$NPS6>!v1-1O!v1%!uV$<Q3_O2O6O!#~k&1jQ67O3Q!sY-OQ1MQ1lQ66!sY'j!sY1mQ65!sY1l!sY$oQ64!sY'k!sY1pQ63!sY1o!t7$rQ62!sY'l!sY1sQ61!sY1r!sY$uQ60!sY'm!sY1vQ5~!sY1u!t7$yQ5}!sY'n!sY1zQ5|!sY1y!uB$|Q5{!sY'o!sY1}Q5z!sY1|Q1MQ21Q5y!sY'p!sY04fQ5x!sY02!w-$22Q5w!sY'^!$G1%2!sa023Q5v!sa12!sa$5Q5u!sa'r!sY16Q5t!sY1!%+g+28Q5s!s^'s!s^19Q5r!s^18Q1NQ2;Q5q!sY't!sY1<Q5p!sY1;!v&$>Q5o!sY'u!sY1?Q5n!sY1>!sY$AQ5m!sY'v!sY1BQ5l!sY1A!sY$DQ5k!sY'w!sY1EQ5j!sY1D!sY$GQ5i!sY'x!sY1HQ5h!sY1G!w0$JQ5g!sY'y!sY1KQ5f!sY1!$bu$MQ5e!sY'z!sY1NQ5d!sY1M!sY$PQ5c!sY'{!sY1QQ5b!sY1P!sY$SQ5a!sY'|!sY1TQ5`!sY1S!uu$VQ5_!sY'}!sY1WQ5^!sY1V!sY$YQ5]!sY'~!sY1ZQ5\!sY1Y!sY$\Q5[!sY&40!sY1]Q5Z!sY1\!sY$_Q5Y!sY'1!sY1`Q5X!sY1_!sY$bQ5W!sY'!|C2cQ5V!sY1bQ1yQ2eQ5U!sY'3!sY1fQ5T!sY1e!t4$hQ5S!sY'4!sY1iQ5R!sY1h!sY$kQ5Q!sY'5!sY1mQ5P!sY1kQ2lQ2pQ5O!sY'6!sY1qQ5N!sY1pQ2oQ2sQ5M!sY'7!sY1tQ5L!sY1s!yG$vQ5K!sY'8!sY1wQ5J!sY1v!uB$yQ5I!sY'9!sY1zQ5H!sY1y!sY$|Q5G!sY':!sY1}Q5F!sY1!$xI$0Q5E!sY';!sY031Q5C!sY0!$wr%3Q5B!sY'<!sY14Q36!sY13Q1O!$v?&!sY%=!sY&5Ag00OjS6?Q16Q1WO2!sn,6Q5=O3Q!sA%3!w]$!#?x0gQ4@O!$YH,4A!s40B!s40C!s40D!s40E!s40F!s40G!s4,f!s=-I!sK0J!s40K!s40L!s40M!s40N!s40O!s40P!s40Q!s40R!s40S!s40T!s40U!s40V!s40W!s40X!s40Y!s40Z!s40[!s40\!s40]!s40^!s40_!s40`!s40a!s40b!s40c!s40d!$^u%!s$k!t%,1cO1Q!$_s$e!t9$HO1g00^lf5f4!z=,g00PHS6@Q4eO1Q6@Q1fO1S6A!#DK,@Q1gO1Q!s:%!{Y%1_!sN$O2O9i281JpB2128i292LZ!s2$9i2:2H!'hN$:i2;2H!%O/$;i2<1L!s1$<i2=4body!s4$=i2>1S!s1$>!s+$3o").
Qed.

(** deflateInit2_'s carved frame as its 22 eight-byte slots *)
Definition adi_slots (j : list byte) : list cell :=
  [CB 8 (sl j 0 8); CB 8 (sl j 8 8); CB 8 (sl j 16 8); CB 8 (sl j 24 8); CB 8 (sl j 32 8); CB 8 (sl j 40 8);
   CB 8 (sl j 48 8); CB 8 (sl j 56 8); CB 8 (sl j 64 8); CB 8 (sl j 72 8); CB 8 (sl j 80 8); CB 8 (sl j 88 8);
   CB 8 (sl j 96 8); CB 8 (sl j 104 8); CB 8 (sl j 112 8); CB 8 (sl j 120 8); CB 8 (sl j 128 8); CB 8 (sl j 136 8);
   CB 8 (sl j 144 8); CB 8 (sl j 152 8); CB 8 (sl j 160 8); CB 8 (sl j 168 8)].

Lemma adi_frame_split : forall (m : mem) A j,
  rw_cells psegs m A [CB 176 j] -> rw_cells psegs m A (adi_slots j).
Proof.
  intros m A j H.
  assert (L : length j = 176%nat) by (destruct H as [[WF _] _]; cbn [cells_wf cell_wf] in WF; tauto).
  eapply InitMem.rw_cells_recast; [exact H| | |].
  - unfold adi_slots. cbn [cells_wf cell_wf].
    repeat (split; [apply sl_len; rewrite L; apply Nat.leb_le; reflexivity|]). exact I.
  - unfold adi_slots. cbn [cells_bytes cbytes]. rewrite !app_nil_r.
    repeat (rewrite sl_cat by reflexivity).
    unfold sl. cbn [skipn]. apply firstn_all2. rewrite L. apply Nat.leb_le. reflexivity.
  - reflexivity.
Qed.
