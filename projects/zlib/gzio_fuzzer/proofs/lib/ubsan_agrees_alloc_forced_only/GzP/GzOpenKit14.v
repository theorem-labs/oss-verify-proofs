(* SPDX-License-Identifier: MIT *)
(** * GzP.GzOpenKit14 — gz_open's 1.4 state block, cut along its fields

    zlib 1.4's gz_state is 248 bytes: the head is 136 (pad0's four 4-byte runs at 4, 68 (junk), 76 (again) and 124),
    the z_stream's public part is at 136 and its 64 private bytes at 184.
    - [go_sh14]: the fresh block as gz_open's stores before the mode loop cut it (err at 120, msg at 128, mode at 24,
      size / want at 40 as one 8-byte store, direct at 64, level / strategy at 96 as one 8-byte store).
    - [go_full14]: the block after the loop, field by field; [go_junk14] holds the bytes gz_open has not written.
    - [go_cells_full14]: [GzOpenLoop.go_cells]' runs cut into [go_full14].
    - [pad0_14_4444]: [GzRel.pad0_14] on four 4-byte runs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzOpenKit.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzOpenKit14 () := KReplay.lz_vm "##8;I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz6GzDefs4gzst00I47Corelib4Init9Datatypes4li!sF%5stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3!ty25Logic2eq!u;>3nat00C!sE;6lengthK!se@2!sEA1!te83and!tG/5Lists7ListDef6firstnC!xBl5GzRel7pad0_14!uf<3app!tb;5skipn!x}=bool00C56Stdlib6ZArith6BinInt1Z3eqbC!zbs6g_mode!s~t7GZ_READ!t#j3Lib3Mem3le4C!|>@7Z_to_bv!vHwjunk!vHug_againK!#3,@1C!{k76eq_ind!|/84True!}p4!sB%5False!#3_-!s_4!t?99!s_$_ind!t~B2K!}k<1!x0A;bv_unsigned!{s<6shiftr!#5o=Z!tQ:2eq01".
Open Scope Z_scope.

Definition go_sh14 : list shp := [SB 24; S4; SB 12; S8; SB 16; S4; SB 28; S8; SB 16; S4; SB 4; S8; SB 112].

(** The bytes of a fresh 1.4 gz_state that gz_open has not written by the end of the mode loop. *)
Record go_junk14 : Type := mkGJ14 {
  hj0 : word; hj4 : list byte; hj8 : word; hj16 : word; hj28 : word; hj32 : word; hj48 : word; hj56 : word;
  hj68 : word; hj72 : word; hj76 : word; hj80 : word; hj88 : word; hj92 : word; hj104 : word; hj108 : list byte;
  hj112 : word; hj124 : list byte; hj136 : word; hj144 : word; hj148 : list byte; hj152 : word; hj160 : word;
  hj168 : word; hj172 : list byte; hj176 : word; hj184 : list byte }.

(** The block cell by cell (35 cells): the head (26), the z_stream's public part (8), its private 64 bytes;
    mode, direct, level and strategy given, size 0, want 8192, err 0, msg NULL. *)
Definition go_full14 (md dir lvl strat : Z) (J : go_junk14) : list cell :=
  [C4 (hj0 J); CB 4 (hj4 J); C8 (hj8 J); C8 (hj16 J); C4 (Z_to_bv 64 md); C4 (hj28 J); C8 (hj32 J);
   C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192); C8 (hj48 J); C8 (hj56 J); C4 (Z_to_bv 64 dir);
   C4 (hj68 J); C4 (hj72 J); C4 (hj76 J); C8 (hj80 J); C4 (hj88 J); C4 (hj92 J);
   C4 (Z_to_bv 64 lvl); C4 (Z_to_bv 64 strat); C4 (hj104 J); CB 4 (hj108 J); C8 (hj112 J);
   C4 (Z_to_bv 64 0); CB 4 (hj124 J); C8 (Z_to_bv 64 0);
   C8 (hj136 J); C4 (hj144 J); CB 4 (hj148 J); C8 (hj152 J); C8 (hj160 J); C4 (hj168 J); CB 4 (hj172 J);
   C8 (hj176 J); CB 64 (hj184 J)].

(** The block as the 1.4 mode loop leaves it ([GzOpenLoop.go_cells], unfolded), cut back along the fields. *)
Lemma go_cells_full14 : forall m A md dir lvl strat j0 j1 j2 j3 j4 j4b j5,
  rw_cells psegs m A [CB 24 j0; C4 (Z_to_bv 64 md); CB 12 j1; C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192); CB 16 j2;
                      C4 (Z_to_bv 64 dir); CB 28 j3; C4 (Z_to_bv 64 lvl); C4 (Z_to_bv 64 strat); CB 16 j4;
                      C4 (Z_to_bv 64 0); CB 4 j4b; C8 (Z_to_bv 64 0); CB 112 j5] ->
  exists J, rw_cells psegs m A (go_full14 md dir lvl strat J).
Proof.
  intros m A md dir lvl strat j0 j1 j2 j3 j4 j4b j5 H.
  apply (go_shape_at _ _ _ 14 112 j5 [S8; S4; SB 4; S8; S8; S4; SB 4; S8; SB 64]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 10 16 j4 [S4; SB 4; S8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 7 28 j3 [S4; S4; S4; S8; S4; S4]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 5 16 j2 [S8; S8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 2 12 j1 [S4; S8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 0 24 j0 [S4; SB 4; S8; S8]) in H; try reflexivity.
  cbn [list_repl app mk_cells shp_size] in H.
  eapply (ex_intro _ (mkGJ14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)). unfold go_full14. exact H.
Qed.

(** [pad0_14] on four 4-byte runs: the first and last runs as given, the second the model's junk when reading (the
    run itself otherwise), the third the model's again. *)
Lemma pad0_14_4444 : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (A B C D : list byte),
  length A = 4%nat -> length B = 4%nat -> length C = 4%nat -> length D = 4%nat ->
  firstn 4 (pad0_14 g (A ++ B ++ C ++ D)) = A
  /\ firstn 4 (skipn 4 (pad0_14 g (A ++ B ++ C ++ D)))
     = (if g_mode g =? GZ_READ then le4 (Z_to_bv 64 (g_junk g)) else B)
  /\ firstn 4 (skipn 8 (pad0_14 g (A ++ B ++ C ++ D))) = le4 (Z_to_bv 64 (g_again g))
  /\ firstn 4 (skipn 12 (pad0_14 g (A ++ B ++ C ++ D))) = D.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzOpenKit14 ()) [] "#%0[p%1p%2p%3p'2p200p201p202g0000f2f1f0O3g001HS10g001hg002KS11g002iS12Q!s%$g003NO1O1O1S13O1S14O1S15O1S16Q!s%'g0043S17g004MS18g004lS19Q15f3O2g005LS1:Q!s%'g005k!s|%O1S1;O3S1<Q!s%,0Q15Q17Q18Q!sk%0O2Q!sM%=g006JS1>!sF$6g006eS1?!sW$;g007DS1@f=f<f;f:g008\S1AQ15f1Q!s-%8!s-&7f6O3O3S1BO3O5S1CO3f1O3Q!t$'Q!s{-99S1D!s4%Q1CO3!vY$9WS1E!tQ%:7S1Fg00:TS1G!tK'O4g00;lS1H!ux$=ES1Ig00>XS1JQ11Q!w%'Q13!v%,Kg00?>S1L!sl,O2O1f8n010!s#$20000S1M!ty7Q!tt&!w0,Q1;!t',N!u3&Q1IQ1JQ!t;$@VS1O!t;1S1PO3!t$FN!t$,Q!t$&!vr$2O2O2i202LApB1120f7!x;/g00AoQ!yY%RO2S1S!xI&Tg00BOS1U!sQ$S!s+$8p-0f0g00BkS1Vg00CGS1Wi211nn01121!v0%!v:$S1Xi221epB0122g00CdS1YQ1;f0O6S1ZQ1Wg00D@S1[!vY7!yL+!y7%Q1RQ!y2'\O3Q1R!w8?;Q1\!vy%!w_@N!sM+!w%=Q!sJ&!vj,f0O2i231HpB2123!uV$!|1%6!|:5g00D_S1]Q15f2f0O3S1^!|L+_!uo9Af@f?f>!uo'!sb$!{t$S1`!|=&<!s-&;f:!|E%a!v9%bO3Q1`!v9Bb!uj%E!sE$FQ1G!t@'O4Q1HO2!zO+Q1L!sA,!{_$<!{_3c!v~Bb!{H0Q1O!sw1S1d!w@?!sd$!uY$!w@$!z~&0!w#/!v>&1!y$$S1e!v{+fQ!zy&!sL-2!sL&gO2!{6-Q1WQ1X!{#1121S1h!zz%Q!zu-i!sS$[!x#N!tA&jQ!wj'kO3Q1j!wjBk!vV%!v}C!sM&!vc@k!vc1f0O2!zxG!u6&6Q1^O3S1l!vw+m!us9EfDfCfB!us07!zK$S1n!zm&@!s-&?f>!zu%o!v1%pO3Q1n!v1Bp!zu4!tA&!zu7!sA+!zu$@!zu3q!vvBp!zu4!sw0S1r!w8?!sd$!uY$!zuC5Q1eO3S1s!v|+t!zu66Q1gO3S1u!zu5h!zu6v!zu5w!zu?!x$:jO3S1xQ!wj'yO3Q1x!wjBy!vV%!v}C!sM&!vc@y!vc1!zuR:Q1lO3S1z!vw+{!us9IfHfGfF!us0;!zK$S1|!zm&D!s-&CfB!zu%}!v1%~O3Q1|!v1B~!zu4!tA&!zu7!sA+!zu$D!zu220!vvB~!zu4!sw0S21!w8?!sd$!uY$!zuC9Q1sO3S22!v|'23!zu6:Q1uO3S24!zu5v!zu4!zr425!zr?!w}:xO3S26Q!wg&27O3Q26!wgA27!vS$!vzC!sM'!v`?!sJ%!v`,!zrR>Q1zO3!vq+8!up9MfLfKfJ!up0?!zE$S29!zg&H!s-&GfFO3!s$$5S2:O3Q29!v'B:!zl4!t>&!zl7!sA+!zl$H!zl1!vmB:!zi4!st0!w+?!sa$!uP$!zfC=Q22!vp-;!wA'=!vy9N!tR%!vy0@!s-&<!s-&8!s-&4Q1R!vz&3S2!#Bn&!#LE&HfGO3S2=!wB'>O3Q2<!wBB>!wB4!t_&!wB&S2?!wE0!sD+!~:%@f1!wHP>!wH4!sw2A!wK?!sd$fG!#K#+42LB!wQ$4fGQ1TQ1Z!}v?!w11!v^'Q1RQ!vS,B!vSGB!vS-2?Q2@Q1R!u}P!sg%!ucAB!uc1!~624!sM$!~6+!#IL9RfQfPfO!ys0D!y{=!ys-C!sZ'!#It&LfKO3S2D!vG'EO3Q2C!vGBE!yt4!t`&!yt+F!yt0!sD+!x{%GQ1`!vvPE!yu4!sx2H!w8?!sd$fK!~B04f0Q1fQ!#HR@!w,1!vZ,jQ!vN,I!vNGI!yo/FQ2GQ1j!uwP!sg%!u]AI!u]1!yoA!#HG9VfUfTfS!yo0H!yw=!yo-!#9;'!#Hn&PfOO3S2K!vG'LO3Q2J!vGBL!yo4!t`&!yo+M!yo0!sD+!xu%NQ1n!vvPL!yo4!sx2O!w8?!sd$fO!yo5tQ!#GL@!w,1!vZ,xQ!vN,P!vNGP!yo/MQ2NQ1x!uwP!sg%!u]AP!u]1!yoA!#GA9ZfYfXfW!yo0L!yw=!yo-Q!sZ'!#Gh&TfSO3S2R!vG'SO3Q2Q!vGBS!yo4!t`&!yo+T!yo0!sD+!xu%UQ1|!vvPS!yo4!sx2V!w8?!sd$fS!yo423Q!#FI@!w,1!vZ+26Q!vN,W!vNGW!yo/TQ2UQ26!uwP!sg%!u]AW!u]1!yo@!#FA:^f]f\f[!yo0P!yw=!yo-X!v;'!#Fh&XfW!sD&5S2YO3Q2X!vDBY!yl4!t]&!#F`6!sA+O2O1Q29!vmPY!yf4!su0!w+?!sa$!uQ$!yc2!#FAB_!t2%!vy0Q!s-&M!s-&I!s-&E!vy0Z!vy'!#FJ'fX!vy,[O3Q2Z!vyB[!vy4!t]&!vy7!sA+!vy%!#b801S2\!v|B[!v|4!sx0S2]!w#?!sd$!uW$!#F=%52LC!w,$5fW!#F=D!w,1!vZ4Q1R!v[/^!v[G^!uF$!umD!sM&!uS@^!uS1!}Z25!sM$!#F,Bcfbfaf`!y_0U!yg=!y_-_!v''!#F6+f\!v',`O3Q2_!v'B`!y`4!t^&!y`7!sA+!y`%C!y`3a!vqB`!y`4!sx0S2b!w3?!sd$!uW$!}a,5!#F$F!w$1!vU6j!vU/c!vUGc!y3%!ugC!sM&!uM@c!uM1!yZA!#Ep9gfffefd!yZ0Y!yb=!yZ-!sZ'!#Ey,f`!v',eO3Q2d!v'Be!yZ4!t^&!yZ7!sA+!yZ%J!yZ3f!vqBe!yZ4!sx0S2g!w3?!sd$!uW$!yZ2!#EkB!w$1!vU6x!vU/h!vUGh!y3%!ugC!sM&!uM@h!uM1!yZA!#E[9kfjfifh!yZ0]!yb=!yZ-i!v''!#Ed+fd!v',jO3Q2i!v'Bj!yZ4!t^&!yZ7!sA+!yZ%Q!yZ3k!vqBj!yZ4!sx0S2l!w3?!sd$!uW$!yZ1!#EVC!w$1!vU526!vU/m!vUGm!y3%!ugC!sM&!uM@m!uM1!yZ@!#EF:ofnfmfl!yZ0a!yb=!yZ-!#Rw%Q!#EO,fh!v',oO3Q2!#tfA2o!yZ4!t^&!yZ7!sA+!yZ%X!yZ1!vnBo!yW4!su0!w,?!sa$!uQ$!yT2!#EGBp!t2%!vz0b!s-&^!s-&Z!s-&V!vz0p!vq'!#At+f1!vz,qO3Q2p!vzBq!vz4!t^&!vz7!sA+!vz%Z!}V3r!v}Bq!v}4!sx0S2s!w$?!sd$!uW$!#EH%62LD!w-$6fg!#EHD!w-1!v[7!v{,5S2t!v\Gt!uG$!unD!sM&!uT@!sJ%!tP$!}^76!sN$!#EJBtfsfrfq!yb0f!yj=!yb-u!u|'!#A|-!#;@,vO3Q2u!v,Bv!yc4!t_&!yc7!sA+!yc%_!yc3w!vsBv!yc4!sx0S2x!w5?!sd&!#>p06!#ELF!w&1!vW9j!vW,y!vWG!#}e$!uiD!sM&!uO@!#~X%j!y^I!#EN9xfwfvfu!y^0j!yf=!y^-z!u|'!#B$-n!v,,{O3Q2z!v,B{!y^4!t_&!y^7!sA+!y^%d!y^3|!vsB{!y^4!sx0S2}!w5?!sd&n!y^5!#EPB!w&1!vW9x!vW,~!vWG!$$M$!uiD!sM&!uO@!$%@%x!y^I!#ER9|f{fzfy!y^0n!yf=!y^,30!u|'!#B+-|!v,+31O3Q3!#\-?;Q31!y^4!t_&!y^7!sA+!y^%i!y^232!vsA!t;'!y^-!sx0S33!w5>!sd'|!y^4!#ETC!w&1!vW826!vW,4!vWG4!t\$!uiD!sM&!uO@!sJ%26!y^H!#EV9p+01Ap+01@f~f}!yd0r!yl=!yd-5!v&'!#Ee,29!v3,6O3Q35!v3B6!yd3!te1!yj6!sG3O2S37O1S38Q2n!#EoN!tJ'!ys,!t%79O1S3:!wS?!sm%!up$!y|2;!uI,!sx$f|!#m:&3;!uj$E!tn7!wO%!s52!wF$s!s-&o!s-&k!s-&g!w^0!#`|&!#Bl-2<!sD'=O3!sz'EQ16f0!vz3B!u|/!|u'>!x&7=O3O3!w81!t%'!vr1!sy8?!vj7=!u='O3S3@O3Q3!$&HA3@!yW,f0Q3>Q2p!xsP!sf%3?!xP?!sJ%!vb$!|}&g00E?S3A!sZ&35!{P$S3B!t:-]!se$JQ14g00EZS3CQ1KQ37O2S3DO2!sG2FDS3EQ3Dg00FdQ13O1S3FO2S3G!sQ1Q3EQ3GQ!sB%H!sB6H!sB$O2!y&0IQ3IO3S3J!tn8Q!ti&9O2S3K!sz6K!t>&L!sB6L!sB&M!sB6M!tZ7NQ3NO3S3O!tW/f?Q26O3S3PQ3PO3S3QO2S3RO2g00GBS3S!w,%O2S3TQ3AQ3JQ3RQ!s=&IO2!s:$OQ3Q!s:'NO2!s1'PO2O4S3UO4O4!}#K!#5473P!u:'VO3S3!#us&3!$[5%Q3:!yT7V!s['X!s,%Y!#5nF!#q\$38!z|B!sM&!#4N?!sJ&P!z|'e!vJ$!zh-2nQ2nO3S3ZQ3RO2Q!w$&Z!w$,2nO2Q!v_B!v,+!uD6!uy$Q!uw'[!uwG!#pW$!#Wm@N!sM'!uwA[!uw3i271bn0112701020101pB2127!#;o;!#7e%!#74/q!s-&m!s-&i!s-&e!{T0!#uK0`!s-&\!s-&X!s-&T!sZ0]!sZ0O!s-&K!s-&G!s-&C!sZ-!s9&>Q24O3S3^!s>&5S3_O3Q3\!w3B_O!#<t+3;!#8`2!#:Z'O2O1Q3]!#6^O!t%&!#8_0!sx0!x%?!sd%!uF$!x%%!#@n0!$AQ3A!s-&=!s-&9!s-&!sF'1f0!vQ'O!$Ax'3`!$I]5B!vq+!s-%:!s-&!#4^&2!#[\'!sp&!$J%0!s1OV!$bD3!$Jf3!s7V!$KA33a!#Fp=p+01Ep+01Dp+01Cp+01!$SA0v!s-&!#DJ5!zx-b!sZ0e!s-&!#c\5!sZ-c!sZ0T!s-&!$&X5!sZ-d!s<&C!s-&?!s-&;!s-&7!s-&3f2!wl,S3e!s1&5S3fO3Q3b!{~BfO!{~,!#CQ'!vE3!#Ez9!sM5!|M%c!|MP!tP&!|M1!t%9!|V?!sm%!uv$!#JO7i281l!s1$8!s+$7!|8$2n101128!#5{$21127!sG'8i292d!sd%9!sSF:2d2!s2$:!sSF;2d!z}%;!sSF<2d0!s2$<!sS>fcO!sx%!#ka&3`Q!{v@!#\~$f!#Gi&!zc+3!#VH&3efl!yd,gO3Q3c!ydBg!yd3!t3'!#S@6!sA+!yL%d!yLPg!yL3!su1!y@?!sa$!uQ$!#o@7!y:R=2c!s_%=!sSF>2c!y:%>!sSF?2c!x@%?!sSF@2c!y:%@!y:?S!y:&4!y:Kbfaf`f_!y15!s/%f\f[!y9,hO3Q3!#{,A3h!y94!t2&!y97!sA+!y9%e!y9Ph!y94!su0!y9?!#|/$[!y9:4!y9RA2b!s_%A!sSFB2b!y9%B!sSFC2b!x?%C!sSFD2b!y9%D!y9?C!y9&0!y9KQfPfOfN!y03L!s-&KfJ!y8,i!#7I%!y8@i!y84!t1&!y87!sA+O2O1fL!y70!$=~A!t7'!y7-!st0!y7?!sa$!uP$!y770!y7RE2a!s_%E!sSFF2a!y7%F!sSFG2a!x=%G!sSFH2a!u0%H!y7?3!y7&6!s+$!#6,$!{x%0i2I1D!s1$Ii2J1C!s1$Ji2K1B!s1$Ki2L1A!s1$Li2M1g!s1$Mi2N2IS!s2$Ni2O2D!s2%Oi2P3ptr!s3$Po").
Qed.
