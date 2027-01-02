(* SPDX-License-Identifier: MIT *)
(** * GzA.GunHdA — PGzungetcA's word-form head and a read handle's model head on gzio's ASan image

    PGzungetcA's 1.4 walks state the head as [PGzungetcA.gunA_hd]: [GzRel.gz_head] with pad0's junk (68) and again
    (76) as word cells, the cells of GzR.RLook's [glk_hd].  [GzRel.gz_rel] states a read handle's head with
    [pad0_14 g p].  [gunA_hd_of] / [gunA_hd_to] convert, for PGzungetcOkA's composition: RLook's proofs, with
    [Zh_kit.rw_cells_recast] (asegs) for GzI.GiKit's [gi_cells_recast] (psegs), and its three pad0 lemmas restated
    here so that no plain-image file is required. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Mem Cells Step Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import PGzungetcA.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_GunHdA () := KReplay.lz_vm "##7FI99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit2Gz6GzDefs4gzst00I47Corelib4Init9Datatypes4li!sF%5stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3!ty25Logic2eq!u;>3nat00C!sE;6lengthK!se@2!sEA1!te83and!tG/5Lists7ListDef6firstnC!x7a5GzRel7pad0_14!u[<3app!tW;5skipn!xr=bool00C56Stdlib6ZArith6BinInt1Z3eqbC!zLh6g_mode!ssi7GZ_READ!st_3Lib3Mem3le4C!{j@7Z_to_bv!v#ljunk!v#jg_againK!~CA1C!{%76eq_ind!{E84True!}-4!sB%5False!~u/!s_4!t?99!s_$_ind!t~B2K!}%<1!wrA;bv_unsigned!{<<6shiftr!#5,=Z!tQ:2eq01".
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** pad0's model runs depend on its first 16 bytes only, cut in four (RLook's [glk_pad0_split]). *)
Lemma gunA_pad0_split : forall {ptr DS IS : Type} (g : gzst ptr DS IS) p, (16 <= length p)%nat ->
  pad0_14 g p = pad0_14 g (firstn 4 p ++ firstn 4 (skipn 4 p) ++ firstn 4 (skipn 8 p) ++ firstn 4 (skipn 12 p)).
Proof.
  intros ptr DS IS g p L.
  do 16 (destruct p as [|? p]; [cbn in L; lia|]).
  reflexivity.
Qed.

(** RLook's [glk_pad0_4444]. *)
Lemma gunA_pad0_4444 : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (A B C D : list byte),
  length A = 4%nat -> length B = 4%nat -> length C = 4%nat -> length D = 4%nat ->
  firstn 4 (pad0_14 g (A ++ B ++ C ++ D)) = A
  /\ firstn 4 (skipn 4 (pad0_14 g (A ++ B ++ C ++ D)))
     = (if g_mode g =? GZ_READ then le4 (wz (g_junk g)) else B)
  /\ firstn 4 (skipn 8 (pad0_14 g (A ++ B ++ C ++ D))) = le4 (wz (g_again g))
  /\ firstn 4 (skipn 12 (pad0_14 g (A ++ B ++ C ++ D))) = D.
Proof.
  ltac2:(KReplay.run1z (kr_t_GunHdA ()) [] "#%0[p%1p%2p%3p'2p200p201p202g0000f2f1f0O3g001=S10g001]g002@S11g002^S12Q!s%$g003CO1O1O1S13O1S14O1S15O1S16Q!s%'g003hS17g004BS18g004aS19Q15f3O2g005AS1:Q!s%'g005`!s|%O1S1;O3S1<Q!s%,0Q15Q17Q18Q!sk%0O2Q!sM%=g006?S1>!sF$6g006ZS1?!sW$;g0079S1@f=f<f;f:g008FS1AQ15f1Q!s-%8!s-&7f6O3O3S1BO3O5S1CO3f1O3Q!t$'Q!s{-8cS1D!s4%Q1CO3!vY$9AS1E!tQ%9aS1Fg00:>S1G!tK'O4g00;KS1H!ux$<YS1Ig00=aS1JQ11Q!w%'Q13!v%,Kg00>GS1L!sl,O2O1f8n010!s#$20000S1M!ty7Q!tt&!w0,Q1;!t',N!u3&Q1IQ1JQ!t;$?TS1O!t;1S1PO3!t$FN!t$,Q!t$&!vr$2O2O2i202LApB1120f7!x;/g00@bQ!yY%RO2S1S!xI&Tg00ABS1U!sQ$S!s+$8p-0f0g00A^S1Vg00B:S1Wi211nn01121!v0%!v:$S1Xi221epB0122g00BWS1YQ1;f0O6S1ZQ1Wg00C3S1[!vY7!yL+!y7%Q1RQ!y2'\O3Q1R!w8?;Q1\!vy%!w_@N!sM+!w%=Q!sJ&!vj,f0O2i231HpB2123!uV$!|1%6!|:5g00CRS1]Q15f2f0O3S1^!|L+_!uo9Af@f?f>!uo'!sb$!{t$S1`!|=&<!s-&;f:!|E%a!v9%bO3Q1`!v9Bb!uj%E!sE$FQ1G!t@'O4Q1HO2!zO+Q1L!sA,!{_$<!{_3c!v~Bb!{H0Q1O!sw1S1d!w@?!sd$!uY$!w@$!z~&0!w#/!v>&1!y$$S1e!v{+fQ!zy&!sL-2!sL&gO2!{6-Q1WQ1X!{#1121S1h!zz%Q!zu-i!sS$[!x#N!tA&jQ!wj'kO3Q1j!wjBk!vV%!v}C!sM&!vc@k!vc1f0O2!zxG!u6&6Q1^O3S1l!vw+m!us9EfDfCfB!us07!zK$S1n!zm&@!s-&?f>!zu%o!v1%pO3Q1n!v1Bp!zu4!tA&!zu7!sA+!zu$@!zu3q!vvBp!zu4!sw0S1r!w8?!sd$!uY$!zuC5Q1eO3S1s!v|+t!zu66Q1gO3S1u!zu5h!zu6v!zu5w!zu?!x$:jO3S1xQ!wj'yO3Q1x!wjBy!vV%!v}C!sM&!vc@y!vc1!zuR:Q1lO3S1z!vw+{!us9IfHfGfF!us0;!zK$S1|!zm&D!s-&CfB!zu%}!v1%~O3Q1|!v1B~!zu4!tA&!zu7!sA+!zu$D!zu220!vvB~!zu4!sw0S21!w8?!sd$!uY$!zuC9Q1sO3S22!v|'23!zu6:Q1uO3S24!zu5v!zu4!zr425!zr?!w}:xO3S26Q!wg&27O3Q26!wgA27!vS$!vzC!sM'!v`?!sJ%!v`,!zrR>Q1zO3!vq+8!up9MfLfKfJ!up0?!zE$S29!zg&H!s-&GfFO3!s$$5S2:O3Q29!v'B:!zl4!t>&!zl7!sA+!zl$H!zl1!vmB:!zi4!st0!w+?!sa$!uP$!zfC=Q22!vp-;!wA'=!vy9N!tR%!vy0@!s-&<!s-&8!s-&4Q1R!vz&3S2!#Bn&!#LE&HfGO3S2=!wB'>O3Q2<!wBB>!wB4!t_&!wB&S2?!wE0!sD+!~:%@f1!wHP>!wH4!sw2A!wK?!sd$fG!#K#+42LB!wQ$4fGQ1TQ1Z!}v?!w11!v^'Q1RQ!vS,B!vSGB!vS-2?Q2@Q1R!u}P!sg%!ucAB!uc1!~624!sM$!~6+!#IL9RfQfPfO!ys0D!y{=!ys-C!sZ'!#It&LfKO3S2D!vG'EO3Q2C!vGBE!yt4!t`&!yt+F!yt0!sD+!x{%GQ1`!vvPE!yu4!sx2H!w8?!sd$fK!~B04f0Q1fQ!#HR@!w,1!vZ,jQ!vN,I!vNGI!yo/FQ2GQ1j!uwP!sg%!u]AI!u]1!yoA!#HG9VfUfTfS!yo0H!yw=!yo-!#9;'!#Hn&PfOO3S2K!vG'LO3Q2J!vGBL!yo4!t`&!yo+M!yo0!sD+!xu%NQ1n!vvPL!yo4!sx2O!w8?!sd$fO!yo5tQ!#GL@!w,1!vZ,xQ!vN,P!vNGP!yo/MQ2NQ1x!uwP!sg%!u]AP!u]1!yoA!#GA9ZfYfXfW!yo0L!yw=!yo-Q!sZ'!#Gh&TfSO3S2R!vG'SO3Q2Q!vGBS!yo4!t`&!yo+T!yo0!sD+!xu%UQ1|!vvPS!yo4!sx2V!w8?!sd$fS!yo423Q!#FI@!w,1!vZ+26Q!vN,W!vNGW!yo/TQ2UQ26!uwP!sg%!u]AW!u]1!yo@!#FA:^f]f\f[!yo0P!yw=!yo-X!v;'!#Fh&XfW!sD&5S2YO3Q2X!vDBY!yl4!t]&!#F`6!sA+O2O1Q29!vmPY!yf4!su0!w+?!sa$!uQ$!yc2!#FAB_!t2%!vy0Q!s-&M!s-&I!s-&E!vy0Z!vy'!#FJ'fX!vy,[O3Q2Z!vyB[!vy4!t]&!vy7!sA+!vy%!#b801S2\!v|B[!v|4!sx0S2]!w#?!sd$!uW$!#F=%52LC!w,$5fW!#F=D!w,1!vZ4Q1R!v[/^!v[G^!uF$!umD!sM&!uS@^!uS1!}Z25!sM$!#F,Bcfbfaf`!y_0U!yg=!y_-_!v''!#F6+f\!v',`O3Q2_!v'B`!y`4!t^&!y`7!sA+!y`%C!y`3a!vqB`!y`4!sx0S2b!w3?!sd$!uW$!}a,5!#F$F!w$1!vU6j!vU/c!vUGc!y3%!ugC!sM&!uM@c!uM1!yZA!#Ep9gfffefd!yZ0Y!yb=!yZ-!sZ'!#Ey,f`!v',eO3Q2d!v'Be!yZ4!t^&!yZ7!sA+!yZ%J!yZ3f!vqBe!yZ4!sx0S2g!w3?!sd$!uW$!yZ2!#EkB!w$1!vU6x!vU/h!vUGh!y3%!ugC!sM&!uM@h!uM1!yZA!#E[9kfjfifh!yZ0]!yb=!yZ-i!v''!#Ed+fd!v',jO3Q2i!v'Bj!yZ4!t^&!yZ7!sA+!yZ%Q!yZ3k!vqBj!yZ4!sx0S2l!w3?!sd$!uW$!yZ1!#EVC!w$1!vU526!vU/m!vUGm!y3%!ugC!sM&!uM@m!uM1!yZ@!#EF:ofnfmfl!yZ0a!yb=!yZ-!#Rw%Q!#EO,fh!v',oO3Q2!#tfA2o!yZ4!t^&!yZ7!sA+!yZ%X!yZ1!vnBo!yW4!su0!w,?!sa$!uQ$!yT2!#EGBp!t2%!vz0b!s-&^!s-&Z!s-&V!vz0p!vq'!#At+f1!vz,qO3Q2p!vzBq!vz4!t^&!vz7!sA+!vz%Z!}V3r!v}Bq!v}4!sx0S2s!w$?!sd$!uW$!#EH%62LD!w-$6fg!#EHD!w-1!v[7!v{,5S2t!v\Gt!uG$!unD!sM&!uT@!sJ%!tP$!}^76!sN$!#EJBtfsfrfq!yb0f!yj=!yb-u!u|'!#A|-!#;@,vO3Q2u!v,Bv!yc4!t_&!yc7!sA+!yc%_!yc3w!vsBv!yc4!sx0S2x!w5?!sd&!#>p06!#ELF!w&1!vW9j!vW,y!vWG!#}e$!uiD!sM&!uO@!#~X%j!y^I!#EN9xfwfvfu!y^0j!yf=!y^-z!u|'!#B$-n!v,,{O3Q2z!v,B{!y^4!t_&!y^7!sA+!y^%d!y^3|!vsB{!y^4!sx0S2}!w5?!sd&n!y^5!#EPB!w&1!vW9x!vW,~!vWG!$$M$!uiD!sM&!uO@!$%@%x!y^I!#ER9|f{fzfy!y^0n!yf=!y^,30!u|'!#B+-|!v,+31O3Q3!#\-?;Q31!y^4!t_&!y^7!sA+!y^%i!y^232!vsA!t;'!y^-!sx0S33!w5>!sd'|!y^4!#ETC!w&1!vW826!vW,4!vWG4!t\$!uiD!sM&!uO@!sJ%26!y^H!#EV9p+01Ap+01@f~f}!yd0r!yl=!yd-5!v&'!#Ee,29!v3,6O3Q35!v3B6!yd3!te1!yj6!sG3O2S37O1S38Q2n!#EoN!tJ'!ys,!t%79O1S3:!wS?!sm%!up$!y|2;!uI,!sx$f|!#m:&3;!uj$E!tn7!wO%!s52!wF$s!s-&o!s-&k!s-&g!w^0!#`|&!#Bl-2<!sD'=O3!sz'EQ16f0!vz3B!u|/!|u'>!x&7=O3O3!w81!t%'!vr1!sy8?!vj7=!u='O3S3@O3Q3!$&HA3@!yW,f0Q3>Q2p!xsP!sf%3?!xP?!sJ%!vb$!|}&g00D2S3A!sZ&35!{P$S3B!t:-]!se$JQ14g00DMS3CQ1KQ37O2S3DO2!sG2E7S3EQ3Dg00EWQ13O1S3FO2S3G!sQ1Q3EQ3GQ!sB%H!sB6H!sB$O2!y&0IQ3IO3S3J!tn8Q!ti&9O2S3K!sz6K!t>&L!sB6L!sB&M!sB6M!tZ7NQ3NO3S3O!tW/f?Q26O3S3PQ3PO3S3QO2S3RO2g00F5S3S!w,%O2S3TQ3AQ3JQ3RQ!s=&IO2!s:$OQ3Q!s:'NO2!s1'PO2O4S3UO4O4!}#K!#5473P!u:'VO3S3!#us&3!$[5%Q3:!yT7V!s['X!s,%Y!#5nF!#q\$38!z|B!sM&!#4N?!sJ&P!z|'e!vJ$!zh-2nQ2nO3S3ZQ3RO2Q!w$&Z!w$,2nO2Q!v_B!v,+!uD6!uy$Q!uw'[!uwG!#pW$!#Wm@N!sM'!uwA[!uw3i271bn0112701020101pB2127!#;o;!#7e%!#74/q!s-&m!s-&i!s-&e!{T0!#uK0`!s-&\!s-&X!s-&T!sZ0]!sZ0O!s-&K!s-&G!s-&C!sZ-!s9&>Q24O3S3^!s>&5S3_O3Q3\!w3B_O!#<t+3;!#8`2!#:Z'O2O1Q3]!#6^O!t%&!#8_0!sx0!x%?!sd%!uF$!x%%!#@n0!$AQ3A!s-&=!s-&9!s-&!sF'1f0!vQ'O!$Ax'3`!$I]5B!vq+!s-%:!s-&!#4^&2!#[\'!sp&!$J%0!s1OV!$bD3!$Jf3!s7V!$KA33a!#Fp=p+01Ep+01Dp+01Cp+01!$SA0v!s-&!#DJ5!zx-b!sZ0e!s-&!#c\5!sZ-c!sZ0T!s-&!$&X5!sZ-d!s<&C!s-&?!s-&;!s-&7!s-&3f2!wl,S3e!s1&5S3fO3Q3b!{~BfO!{~,!#CQ'!vE3!#Ez9!sM5!|M%c!|MP!tP&!|M1!t%9!|V?!sm%!uv$!#JO7i281l!s1$8!s+$7!|8$2n101128!#5{$21127!sG'8i292d!sd%9!sSF:2d2!s2$:!sSF;2d!z}%;!sSF<2d0!s2$<!sS>fcO!sx%!#ka&3`Q!{v@!#\~$f!#Gi&!zc+3!#VH&3efl!yd,gO3Q3c!ydBg!yd3!t3'!#S@6!sA+!yL%d!yLPg!yL3!su1!y@?!sa$!uQ$!#o@7!y:R=2c!s_%=!sSF>2c!y:%>!sSF?2c!x@%?!sSF@2c!y:%@!y:?S!y:&4!y:Kbfaf`f_!y15!s/%f\f[!y9,hO3Q3!#{,A3h!y94!t2&!y97!sA+!y9%e!y9Ph!y94!su0!y9?!#|/$[!y9:4!y9RA2b!s_%A!sSFB2b!y9%B!sSFC2b!x?%C!sSFD2b!y9%D!y9?C!y9&0!y9KQfPfOfN!y03L!s-&KfJ!y8,i!#7I%!y8@i!y84!t1&!y87!sA+O2O1fL!y70!$=~A!t7'!y7-!st0!y7?!sa$!uP$!y770!y7RE2a!s_%E!sSFF2a!y7%F!sSFG2a!x=%G!sSFH2a!u0%H!y7?3!y7&6!s+$!#6,$!{x%0i2I1D!s1$Ii2J1C!s1$Ji2K1B!s1$Ki2L1A!s1$Li2M1g!s1$Mi2N2IS!s2$Ni2O2D!s2%Oi2P3ptr!s3$Po").
Qed.

(** RLook's [glk_runs_len]. *)
Lemma gunA_runs_len : forall p : list byte, (16 <= length p)%nat ->
  length (firstn 4 p) = 4%nat /\ length (firstn 4 (skipn 4 p)) = 4%nat
  /\ length (firstn 4 (skipn 8 p)) = 4%nat /\ length (firstn 4 (skipn 12 p)) = 4%nat.
Proof. intros p L. rewrite !length_firstn, !length_skipn. lia. Qed.

(** A read handle's model head as [gunA_hd] (RLook's [glk_hd_of]). *)
Lemma gunA_hd_of : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                          direct how start eof past level strategy reset skip seek err msg p pad1,
  g_mode g = GZ_READ ->
  rw_cells asegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1) ->
  rw_cells asegs m A (gunA_hd have nxt pos mode fd path size want inp outp direct (g_junk g) how (g_again g) start eof
                        past level strategy reset skip err msg (firstn 4 p) (firstn 4 (skipn 12 p)) pad1).
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 Hm H.
  assert (L : (16 <= length p)%nat) by (eapply head_cells_pad0_len; exact H).
  destruct (gunA_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  rewrite (gunA_pad0_split g p L) in H, W.
  destruct (gunA_pad0_4444 g _ _ _ _ L1 L2 L3 L4) as (E1 & E2 & E3 & E4).
  unfold gz_head in H, W. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl in H, W.
  eapply rw_cells_recast; [exact H| |].
  - unfold gunA_hd. cbn [cells_wf cell_wf] in W |- *. tauto.
  - unfold gunA_hd. cbn [cells_bytes cbytes]. reflexivity.
Qed.

(** Back: a [gunA_hd] whose junk / again words are a read handle's is that handle's model head (RLook's
    [glk_hd_to]). *)
Lemma gunA_hd_to : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                          direct how start eof past level strategy reset skip seek err msg p pad1,
  g_mode g = GZ_READ -> (16 <= length p)%nat ->
  rw_cells asegs m A (gunA_hd have nxt pos mode fd path size want inp outp direct (g_junk g) how (g_again g) start eof
                        past level strategy reset skip err msg (firstn 4 p) (firstn 4 (skipn 12 p)) pad1) ->
  rw_cells asegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1).
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 Hm L H.
  destruct (gunA_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  rewrite (gunA_pad0_split g p L).
  destruct (gunA_pad0_4444 g _ _ _ _ L1 L2 L3 L4) as (E1 & E2 & E3 & E4).
  eapply rw_cells_recast; [exact H| |].
  - unfold gz_head. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl. unfold gunA_hd in W. cbn [cells_wf cell_wf] in W |- *.
    rewrite le4_length14. tauto.
  - unfold gz_head, gunA_hd. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl. cbn [cells_bytes cbytes]. reflexivity.
Qed.
