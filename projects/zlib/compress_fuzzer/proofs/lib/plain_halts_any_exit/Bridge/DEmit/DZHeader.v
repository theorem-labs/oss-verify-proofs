(** * Bridge.DEmit.DZHeader — pair D9 of PAIRS.md: the zlib header and trailer, S5 vs RT.

    S5 ([Z/Deflate.v:248], [:289]) writes the header (or trailer) bytes, then
    flushes and decides its return inside the same function; RT
    ([Deflate.v:1149], [:1190]) writes the bytes in [zlib_header] and leaves
    the flush to [deflate_body], while [deflate_trailer] flushes itself.  S5's
    own [DeflateSafe] already splits both functions at the flush
    ([zhdr_st], [trailer_st] and their [_eq] lemmas); the pairs follow that
    split.

    Delivered:
    - [pair_zlib_header]: S5's [deflate_zlib_header] against RT's
      [zlib_header] followed by [deflate_body]'s flush and pending test: the
      states keep [dst_rel] (with [last_flush = -1] when bytes stay pending)
      and S5's early return is [Some Z_OK] exactly when RT's queue is non-empty;
    - [pair_deflate_trailer]: S5's [deflate_trailer] against RT's: the same
      return code, and the states keep [dst_rel];
    - the byte kit: [wrap32] does not change the bytes [putShortMSB] takes
      ([u8_shiftr8_wrap32], [u8_land_wrap32]), and [hrel], the simulation of a
      run of [put_byte]s on both sides.

    Side conditions: no symbol pending ([sym_next = 0]), [room s 8] for the
    header and [room s 10] for the trailer (the bytes plus [bi_flush]'s two),
    and [fp_ok] (BrFlush's integer premises for the flush).

    Ownership: a worker (group D).  Reviewer: a worker. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require DeflateState Trees DeflateLz Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrBits BrFlush.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DEmit Require Import BrDFlush DTrStored.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_DZHeader () := KReplay.lz_vm "#,/tI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit6Bridge8IRelDefl2DS=deflate_state00!t2uRD3DSt!t$xT3T!t$$47Corelib4Init9Datatypes4lis!sF07Numbers7BinNums1Z00C9!tfr7dst_rel!te25Logic3and!tBv8geom_rel!t$t6lz!s~ybw!s~$!y+v5ts_bw!t$vD4d_ts!yGusy!x&y8tree!t$ystrm!{K<2eq00!wFuDS;ds_sym_nextK!~4?1!tLk5DEmit9DTrStored3bw4!t&q8DZHeader3t!zsy7setD_ts!v1{8bw4_proj!x`w>ds_pending_out!#;Iv5cstrm!zoy7ds_strm!}7d1Z6ZIface3arr!txw9ds_window!y>{4set4!y:~!y:$buf!t1w:!t1,!wC{bi!u3{;!t+%valid!zGm7arr_lenC56Stdlib6ZArith6BinInt1Z2le!#8l8or00!s\>t!trrgetC!tV78eq_ind_!|]vRT6set_bw!#4^c4Spec8PngModel8ZBitsOut2BW00K!#E7;1!y]w8ds_lev!#C:wC8dg!t'|D5d_cfg!|i{strategy!v5w;dg!t-~!#8D%_bi!#>\l!u4/9dg!t+|!u2'size!u2}!t+y!u2'mask!u2}!t+yDS<ds_hash!yM|<dg!t/~!u8/!yS{!u8+!yV{!u8+!yY{!u8+!y\{=!wJ+hift!u9w=!wK+!t0y!#EO$lit_buf!y`{>dg!t1~!u<$C!#Ge0!{{|Cdg!t6~!t6'!#Hz$sym_end!u=w:dg!t,}!{~%good_match!{~{!t0~2DSAds_max_lazy!u>}Adg!t4~!t4%!wV%nice!wV~dg!t0~!~@'max_chain_length!~@{!t6~!t6&!#At$statu!#?evD8d!t'|!#[W$wrap!u/w6d!t%z!{l%last_flus!yRwD;d!t/$!t-%!#UWd<D!#u-$State!#8`~2DS:set!#Z]~set!#\k~?!t--!u:{<!vA&!#\rj!xM0!#Be2!t,r!#8P1!t+v!#<|,!t+r!#WF/!t&r!#[V+!t#r!#>}5!t0r!#;W7!xGv!#KE,!t+r!#Og0!t'{bi!#{5e!t';!}bw!#YN,!t$x!v/w!#]^,!zAv!#=L,!t+r!#@Y'!}Sv!#P63!t2r!#s92!xAv!#Dr%!t$r!#=C3!t-c!#=C&S5FieldsJ!u1+__!t:~!t:$O!xX2!t?~!t?%T!yq6!tD~!tD&H!|7&!t8~!t8&N!~O0!t>~!t>&J!#4i'!t:~!t:0bits!t:~!t:0mask!t:~!t:&M!#;V-!t=~!t=3!vh~!vh-M!#@6-!{g~!{g-!#BS+!#3W~!#3W+!#Dw2!tD~!tD&R!#GG3!tB~!tB&I!#Id&!t9~!t9&L!#K{,!yI~!yI-!#N?+!t>~!t>-!#P]+!t>~!t>&O!#R|0!t?~!t?&K!#Yd+!t;u!#AE1!#Xj/!u?sF!#AA8!vOx!vB-!t;~ldsP!#A9B!t@tD!#A56!t4tJ!#A1<!y/xw!vX~!vX'F!#A%8!t6z!#=83!#9:w!#@y8!t9}!v\~!v\&I!#@q;!{Kx!#@m9!#3/w!#@i?!t@tN!#@e@!t>tE!#@a7!t5tH!#@]:!y5x!#@Y9!t:x!#@U9!t:tK!#@Q=!t;tG!#@M9!t7d!#@I1!#s<-!{@w!#@H-!t5zJ!#@G6!t:zO!#@F;!t?zC!#@E/!t3zI!#@D5!y&~w!vU~!vU&E!#@B1!t5~!#@A-!t5zH!#@@4!t8~!t8$!vY~!vY%H!#@>4!{D~!#@=2!~}~!#@<8!t?zM!#@;9!t=zD!#@:0!t4zG!#@93!y0~!#@82!t9~!#@72!t9zJ!#@66!t:zF!#@52!t6j!#}D2!t%&!$1/h!z-9!#@6/!t7yL!#@89!t<yQ!#@:>!tAyE!#@<2!t5yK!#@>8!y4}w!v[~!v[+G!#@B4!t7~!#<f0!t7yJ!#@F7!t:~!#@H3!t:~!#@J3!{R}!#@L5!#39|!#@N;!tAyO!#@P<!t?yF!#@R3!t6yI!#@T6!y:}!#@V5!t;}!#@X5!t;yL!#@Z9!t<yH!#@\5!t8%!$P9u=l!%-%&s!$c1xD4d_l!$UU{prev!t&{hea!xKl7IRelArr7arr!%BIyD9l!%3<r!t+/7l!w4{!t&%!w4$!x8v>d!v4'!$jC{8ds_ins_h!v:{in!$[nv!v:%block_start!#3fz!t1$!t0zDS?ds!#8S%!$ec{D;l!t2&len!u:w=!#4y%!$TPk!%6r%6wrap32!v1w<!~n&!u$%!v2vB!xF+available!z_{!t5$!t4$!u?w!$[~%!|q|;l!t-~!#3+%!wO%!#3+~!t1%!u;|<ds_looka!#9^x!{v%!t/~!%H$%rev!#5=}:!~2&!#5<y9!#;n$e!yZy9l!t+}!%01%igh_water!yW{high!t/%!#8Qd!$do4!u5,!t+r!xG-!t$r!{[3!t,r!~t1!u2v!#66-!t,r!#9M/!t&r!#<j6!zPv!#A%o!$`i0!#DC2!xJv!#G`-!t,r!#Jp+!t#r!#R6k!s~6prev!w-w!#N|-!#4gu!#S9%9!#7xi!#et-!u0&_s!$5P+!#~/{!vD-!t?~!t?&H!}s'!t8~!t8,head!t8~!t8&I!}&'!wv~!wv-!#3D,!t?~!t?&P!#5e1!t@~!t@&N!#8,/!t>~!t>&S!#:P4!tC~!tC&L!#<q,!yL~!yL-!#?6,!t?~!t?&M!#AT-!uV~!uV-!#Cr,!t?~!t?&J!#F5'!{v~!{v-!#HO+!t>~!t>&F!#9u8!t6tK!#9q=!t;tD!#9m6!t4x!{X4!t4tE!#9e7!wfx!#9a:!#5fw!#9];!}ux!#9Y9!#6z}!#9U8!t?tH!#9Q:!y8x!#9M:!t;tI!#9I;!uNx!#9E:!#6mw!#9A5!{Zx!#9=9!#4Pw!#99-!$Co}!#983!t:zC!#97/!t3~!{E,!$L2}!#95,!wb~!#943!t:zK!#937!$L7}!#922!t9zN!#91:!$Q-~!#90/!y3~!#9/3!t:zH!#9-4!uL~!#9,3!t:zE!#9+1!{S~!#9'2!z;~!#9&1!$<A|!#9+6!t<yE!#9-2!t5}!{G0!$Dj|!#920!wj}!#946!t<yM!#96:!$Do|!#985!t;yP!#9:=!$In~r!x#~!x#+L!#9>9!t<yJ!#9@7!uP}!#9B6!t<yG!#9D4!{a}!#9F5!$K&zT:ts_symnex!$'aw;sym_buf_ge!$,ovT9!u5%buf!&M?;3add!&^B?2!sD=8positive01!sKG3!x}d!$#n6!&`V%!t&s!&TY-!t%r!&\{1K!&n6@1I4!x%&9micromega:ZM!s1';!x>%!te$00K!sR56VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!&q`<uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!|RI2!tAD3Op205!t=E1K!v?A!sF=6option!tZK3!vhF3!x;<8B!sJ&!sH6!{H-CZ!sT$Checker_soundK!&mF:1!y2=bool!&X<3!sF31!tZA=!tZ0C!{z<4fin!#;DtO!#3?0!#;E$!s7'!#MjvL!#6_,!t<~!t<&K!uU>!#@Aw!t;'!t7~!$dB+!vb4!#E6w!v^4!#StyF!v]3!#\A~!v\0!t7zL!v[:!#FFxH!v]6!#Md}!v_3!#GVy!$]h$dyn_ltree_fc!#FSv5tr!t$z8ts_tree!&D>vT4TK_L!$QRwHEAP_SIZE!x@~!x@&d!'08yr!t$x!u4,d!zN~4TK_D!#Mv<mu!uPx7D_CODES!vT~!vT&!w`y=ds_bl_!#3-~TK_B!}$x8BL!wC}!v7/d!$fT{bl_coun!#Vtw:ts_bl!t,zDS8MAX_BIT!wDx!$Pt%!&S_vT7t!t&{!$wo$dep!$e3wT8t!t'|!&Uj%!%5K$ode!zN{max!t,y!u7%d!u7~!${3&!t1~!~r%heap_!$j_w!wJ%heap!$kfy!u5+max!u5~p!t,x!&n&$opt!wC{9t!t,$!$~@}static!yS~!t0$!u7z:!#rd&!#Iox!#4,$!t,%!#hsu!t%z!xD2!u/v!{W'!t%r!#;P+!t#r!#3j/!t&{!v/v!#@a'!u&v!#Du'!t&r!#;82!{Cvd!t+~!#@`/!t+v!#J>,!t+~fc!t+s!#Pg3!t-~!u6~!#X[+!t-~!u6h!#:,&!#aD&P!t/2!#lC~!#lC$!t@1dl!t@~!t@2d!uZ~!uZ9d!uZ~!uZ1N!}]0!t>~!t>6!uV~!uV0!#6A+!t>~!t>-d!t>~!t>3O!#:~0!t?~!t?&L!#=C,!t<~!t<&!${A%p!uN~!uN-!#Ao&!t<~!t<3max!t<~!t<&I!#FH&!t9~!t9&K!#H^+!|{~!|{-!#Jy+!uS~!uS-!#M<%!y9~!y9-!#<P;!t<~!#7@5!t<|d!uR~!uR5d!uR~!uR,J!#<@<!t:~!uN~!uN-!#9_9!t:xd!t:~!t:/K!#<0=!#:nw!#<+7!t8tD!#<$6!uFx!#;|7!t8}!#;x2!t8tE!#;t7!t5tG!#;p9!|[x!#;l9!uKx!#;h6!}lx!#;d4!$qM}!#;c4!t;~!#;b4!t;~!t;,!uP~e!#E]%!#;`2!t9~!t9'!uL~!uL'!#952!t9~d!t9~!t9-J!#;\6!$B9}!#;[0!t7zC!#;Z/!uD~!#;Y0!t7~!t7$!#;X'!t7zD!#;W0!$I?}!#;V/!|S~!#;U2!uI~!#;T/!t6zM!#;S:!$sl|!#;U7!t=~!#;W6!t=~!t=+!uT~!uT%K!#;[8!t;~!t;&!uP~!uP,!#985!t;}d!t;~!t;0L!#;c9!$S?|!#;e3!t9yE!#;g2!uH}!#;i3!t9~!#;k2!t9yF!#;m3!$ZQ|!#;o2!|c}!#;q5!uM}!#;s2!t8%!$6hvcs!$\w$i!$>Dxcs!%,|$!t-z8cs_inpu!+J9m9arr_slic!&80w5zs!v%xRD6d!+VO$!t%v7zs_doneC!$q`:3ap!'{?xzs_ou!$Qjw9c!t%$pu!&;Mxz!{^&!u4z<!|f+!t/xRD:zs_total!~v}!t,$!{sz;!u5'!wF~!u6%!wFz8zs_adl!&8+v!#64$!t'z!wA%d!~w&!wA{data_typeI!#8Ed!$<[1!s3%_!+{<%!wDxput_byte!$hp;6shiftr!sF<4land!uqs!+id'!s~r!+i`t7arr_se!#>2m5wrap8!#CPwstrm!#CM$!#lp%!#]0{!t84!#G,w!u<'!uI4!|8uL;putShortMSB!t-k!+vZ1As5_!t4-_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module DZ := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.Deflate.
Module DSf := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.DeflateSafe.

(* ------------------------------------------------------------------------- *)
(* 1.  Bytes                                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma mod32_mod8 : forall y, (y mod 4294967296) mod 256 = y mod 256.
Proof.
  intros y. pose proof (Z.div_mod y 4294967296 ltac:(lia)) as D.
  replace (y mod 256) with ((y mod 4294967296 + (y / 4294967296 * 16777216) * 256) mod 256) by (f_equal; lia).
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma shiftr8_mod32 : forall y, (y mod 4294967296 / 256) mod 256 = (y / 256) mod 256.
Proof.
  intros y. pose proof (Z.div_mod y 4294967296 ltac:(lia)) as D.
  assert (E : y / 256 = (y mod 4294967296 + (y / 4294967296 * 65536 * 256) * 256) / 256) by (f_equal; lia).
  rewrite Z.div_add in E by lia. rewrite E. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma u8_wrap32 : forall y, Base.u8 (wrap32 y) = Base.u8 y.
Proof.
  intros y. unfold Base.u8, wrap32. change 4294967295 with (Z.ones 32).
  rewrite Z.land_ones by lia. change (2 ^ 32) with 4294967296. apply mod32_mod8.
Qed.

(** S5 hands [putShortMSB] [wrap32 (adler >> 16)], RT [adler >> 16]: the two
    bytes agree. *)
Lemma u8_shiftr8_wrap32 : forall y, Base.u8 (Z.shiftr (wrap32 y) 8) = Base.u8 (Z.shiftr y 8).
Proof.
  intros y. unfold Base.u8, wrap32. change 4294967295 with (Z.ones 32).
  rewrite Z.land_ones by lia. rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 32) with 4294967296. change (2 ^ 8) with 256. apply shiftr8_mod32.
Qed.

Lemma u8_land_wrap32 : forall y, Base.u8 (Z.land (wrap32 y) 255) = Base.u8 (Z.land y 255).
Proof. intros y. rewrite !u8_land255. apply u8_wrap32. Qed.

Lemma bw_put_byte_u8 : forall c c' b, Base.u8 c = Base.u8 c' ->
  ZBitsOut.bw_put_byte c b = ZBitsOut.bw_put_byte c' b.
Proof. intros c c' b E. unfold ZBitsOut.bw_put_byte. rewrite E. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  A run of byte writes on both sides                                    *)
(* ------------------------------------------------------------------------- *)

(** RT's frame: only the bit writer of the [TSt] changed. *)
Definition tbw (ts ts' : RT.TSt) : Prop := ts' = RT.set_bw (RT.ts_bw ts') ts.

Lemma tbw_refl : forall ts, tbw ts ts.
Proof. intros ts. unfold tbw. destruct ts; reflexivity. Qed.

Lemma tbw_trans : forall a b c, tbw a b -> tbw b c -> tbw a c.
Proof. unfold tbw. intros a b c E1 E2. rewrite E2 at 1. rewrite E1 at 1. destruct a; reflexivity. Qed.

Lemma tbw_put_byte : forall ts c, tbw ts (RD.put_byte c ts).
Proof. intros ts c. reflexivity. Qed.

Lemma s5_putShortMSB_eq : forall s b,
  DL.putShortMSB s b = DS.put_byte (DS.put_byte s (Z.shiftr b 8)) (Z.land b 255).
Proof. intros s b. reflexivity. Qed.

Lemma rt_putShortMSB_eq : forall ts b,
  RD.putShortMSB b ts = RD.put_byte (Z.land b 255) (RD.put_byte (Z.shiftr b 8) ts).
Proof. intros ts b. destruct ts. reflexivity. Qed.

(** From [s0]/[ts0], S5 reached [s] and RT reached [ts] by byte writes only,
    the queues agree, and [k] more bytes fit. *)
Definition hrel (s0 : DS.deflate_state) (ts0 : RT.TSt) (s : DS.deflate_state) (ts : RT.TSt) (k : Z) : Prop :=
  bw4 s0 s /\ tbw ts0 ts /\ bw_rel s (RT.ts_bw ts) /\ room s k.

Lemma hrel_start : forall s ts k, bw_rel s (RT.ts_bw ts) -> room s k -> hrel s ts s ts k.
Proof. intros s ts k Hb Hr. split; [apply bw4_refl|]. split; [apply tbw_refl|]. split; assumption. Qed.

Lemma room_put_byte : forall s c k, room s (k + 1) -> room (DS.put_byte s c) k.
Proof.
  intros s c k (Hpo & Hr). unfold room, DS.put_byte. cbv zeta. s5bw. rewrite arr_len_set.
  split; [exact Hpo | lia].
Qed.

Lemma hrel_put_byte : forall s0 ts0 s ts k c c', 0 <= k ->
  hrel s0 ts0 s ts (k + 1) -> Base.u8 c = Base.u8 c' ->
  hrel s0 ts0 (DS.put_byte s c) (RD.put_byte c' ts) k.
Proof.
  intros s0 ts0 s ts k c c' Hk (F & T & B & R) E.
  split; [eapply bw4_trans; [exact F | apply bw4_put_byte]|].
  split; [eapply tbw_trans; [exact T | apply tbw_put_byte]|].
  split; [|apply room_put_byte; exact R].
  unfold RD.put_byte. cbn [RT.ts_bw RT.set_bw]. rewrite <- (bw_put_byte_u8 _ _ (RT.ts_bw ts) E).
  apply br_put_byte; [exact B|]. destruct R as (Hpo & Hr). split; [exact Hpo | lia].
Qed.

Lemma hrel_putShortMSB : forall s0 ts0 s ts k b b', 0 <= k ->
  hrel s0 ts0 s ts (k + 2) ->
  Base.u8 (Z.shiftr b 8) = Base.u8 (Z.shiftr b' 8) -> Base.u8 (Z.land b 255) = Base.u8 (Z.land b' 255) ->
  hrel s0 ts0 (DL.putShortMSB s b) (RD.putShortMSB b' ts) k.
Proof.
  intros s0 ts0 s ts k b b' Hk H E1 E2.
  rewrite s5_putShortMSB_eq, rt_putShortMSB_eq.
  apply hrel_put_byte; [exact Hk| |exact E2].
  apply hrel_put_byte; [lia| |exact E1].
  replace (k + 1 + 1) with (k + 2) by lia. exact H.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  Frames of [dst_rel]                                                   *)
(* ------------------------------------------------------------------------- *)

Ltac and_hyps := repeat match goal with H : _ /\ _ |- _ => destruct H end.
Ltac and_goal := repeat match goal with |- _ /\ _ => split end.
Ltac rel_unfold :=
  unfold dst_rel, geom_rel, lz_rel, bw_rel, pend_rel, sym_rel, tree_rel, strm_rel,
         DS.sym_buf_get, DS.cs_output in *;
  cbv zeta in *.
Ltac rt_proj :=
  cbn [RD.d_cfg RD.d_status RD.d_wrap RD.d_lastflush RD.d_ts RD.d_ls RD.d_strm
       RD.setD_status RD.setD_strm RD.setD_ts RD.setD_wrap RD.setD_lastflush RD.setZ_adler
       RD.zs_in RD.zs_done RD.zs_out RD.zs_availout RD.zs_totalin RD.zs_totalout
       RD.zs_adler RD.zs_datatype] in *.

(** A bit-writer step on S5 against a [set_bw] on RT, no symbol pending. *)
Lemma dst_rel_bw4 : forall s s' t ts' pre_out pre_in,
  dst_rel s t pre_out pre_in -> DS.ds_sym_next s = 0 -> bw4 s s' -> tbw (RD.d_ts t) ts' ->
  bw_rel s' (RT.ts_bw ts') ->
  dst_rel s' (RD.setD_ts ts' t) pre_out pre_in.
Proof.
  ltac2:(KReplay.run1z (kr_t_DZHeader ()) [] "#/TVp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2g0000S10Q10g001Tg002nS11g004HS12g004hS13O1Q12Q13O1g005FS14f5f3f1f0O4g006_S15g007:S16f6f4O2Q!s7$8TS17!s7/9lS18f6g00;DS19g00<^S1:f4O1O1!sK'>7S1;!s\/?PS1<!s7%g00@jS1=f6f4f2f1O4O2!s$%g00BDS1>Q13g00B^S1?f7!u#$D>S1@O3g00D\S1Af8f7!sU$F8S1BQ1:f7O1f6O2Q18f9Q19f7!tZ%4f:g00GSS1Cf8f9O2f7f6O4pB1000!s+5f0Q16f8!sp%5Q17f9f7!s2&!t#%!t:&!u`&Q1;!sH-<!s2'=f9f7f5f4!uQ,!su&:f8!su+:!su&8!su0!sH,<!s2'=f:f8f6f5!su'Q!vA$Q1?f;O1Q1@O3Q1Af<f;O2Q!v,%;O1f:!v,%=Q19f;!v,'>Q1Cf<f=O2f;f:!v$A7f<!sk%5!sn'!t%&!t}-=!tC%!t}$!s2&=f=f;f9f8!t},!sg$>!sg&<!sg0>f<!sg+!s2&=f>f<f:f9!sg%!ud,?!ud-@f?!ud+?O1f>!ud%AQ19f?!ud'BQ1Cf@fAO2f?f>!udA8f@!to&>!to0A!t7%!to$!s2&=fAf?f=f<!to'!sO$Bf@!sO+!s2&=fBf@f>f=O4!u>/C!u>-DfC!u>+CO1fB!u>%EQ19fC!u>'FQ1CfDfEO2fCfB!u>A;fD!sk%!tW$E!t,%=fEfCfAf@!tW%!sA$FfD!sA%FfDfBfAO4!tp,G!tp-HfG!tp+GO1fF!tp%IQ19fG!tp'JQ1CfHfIO2fGfF!tpA<fH!sk%=fIfGfEfD!tI/J!tI-KfJ!tI+JO1fI!tI%LQ19fJO1!~a$HofNfMf2O3!uN$!#3C%JPS1DfMO1Q1DfNO1!sD'g00L3S1Eg00MOS1F!sI%F!sI2NkS1Gg00P9S1H!sI%H!sI'!tv'!s<$?!s<%!{N-!sE%!tB$Q1DfO!s~,Q1E!t8&Q1F!s?1G!t-&Q1H!s?'!t5'!s<$?!s<%!t3%4fOQ1CfMfNO2fLfKO4f0!tF,P!tF%Q!tF4Q!tF%R!tF4!s?$H!s?'!tF'!s<$?!s<%!uS/E!sk&Q1FfS!sr4!s?$H!s?'!sr'!s<$?!s<%!u8%SQ1CfQfRO2fPfO!u8+!t'$T!t'%U!t'4U!t'%V!t'1!s<$?!s<%!tu,G!sP&Q1HfW!sW1!s<$?!s<'4fWQ1CfUfVO2fTfS!tZ+!sh$X!sh%Y!sh1Y!sh%Z!tp/0fZg00QWS1If[g00S4S1JfZO1g00TWS1K!s2&V6S1L!s2&WTS1M!sm$5O!z|0Y4S1N!t;$!si$O2Q!s5+[O1O!{R%g00ZFS1OQ1Kf[O1Q!t1%O2!si%ZbS1Pg00[<S1Qf0Q1Kf\!sD%!sW'f0!#6\+g00[XS1R!t3&\O1f!uR$!s7']!s7%O3!}|%i201ipB112!sj&4f[Q1CfYfZO2fXfWO4f?!v5&\Q1If]!s|&!tU&Q1L!s,%M!tc$!ut/!u`,]!uo1^O1O2S1S!sR&!u<$^!sx%!sP&3Q1PQ!uc'_!uc-^!uc1!uM,_!u^3`!s7%S1T!ua'!u\/!tq+S!te,_!wV+!t;&_!tb%^!tb6`!tb-_!tb3T!tT,a!w41!tQ'Q14f_Q1Cf]f^O2f\f[!~Y/N!u9,!vU/a!tn3b!tn%a!tn6c!tn-b!vR;c!vR3d!vR'U!u#5!tC'c!tC%b!tC6d!tC-c!tC3U!t5,e!v37Q14fcQ1CfafbO2f`f_!v1%!st$e!tC%d!tC6g!tC-f!u`;g!u`3h!tQ7g00\jS1VQ11g00]HS1WQ19fdO1Q1:fe!t7%1Q14fgQ1Cf0ffO2fdfcO4i213ts'pB0121g00^cQ18fgf0O2g00`@S1XQ16fhQ1CQ1Wf!sv$!u/$S1YfgO2S1ZO2S1[!w,$7fhQ!s6%\!s6$8fhQ19Q1Y!sW%]!s;$;!sK+^!s6$<!s6+_Q1=!s3$fefdO4S1`O2S1aO2S1bO2S1cO2Q1VQ10Q1Ifi!v'&Q1K!s,%L!s,%MfhO1O5S1d!sO$!#4~+`[S1efjO1g00b8S1fg00cUS1g!sW$1S1h!#5V0doS1i!sV&fOS1jQ!sQ,k!sQ1goS1l!sQ&iMS1m!sQ-n!sQ1jkS1o!sQ&lIS1p!sQ-q!sQ1mgS1r!sQ&oES1s!sQ-t!sQ010cS1u!sQ%12DS1v!sQ-w!sQ13eS1x!sQ&5FS1y!sQ-z!sQ16gS1{!sQ&8HS1|!sQ-}!sQ19iS1~!sQ&;KS20!sQ,21!sQ1<mS22!sQ&>PS23!sQ-4!sQ1@3S25!sQ&A[S26!sQ-7!sQ1CCS28!sQ&DbS29!sQ-:!sQ1FAS2;!sQ&GcS2<!sQ-=!sQ1IES2>!sQ&JkS2?!sQ-@!sQ1LQS2A!sQ&N3S2B!sQ-C!sQ1OUS2D!sQ&Q=S2E!sQ-F!sQ1ReS2G!sQ&TCS2H!sN$!sI0U`S2I!sI&W<S2J!sI5XWS2K!sI&Z9S2L!sI'>!#7\/j!}]$2MQ27!#D}&!s$CS2N!t7+Q1ef1O1Q1fQ1gfi!uF%O!tX-Q1i!sG%j!sG-P!sG0l!sG%m!sG-Q!sG0o!sG%p!sG-R!sG0r!sG%s!sG-S!sG0u!sG%v!sG-T!sG0x!sG%y!sG-U!sG0{!sG%|!sG-V!sG0~!sG$!{k%!sG&W!sG/22!sG%3!sG-X!sG05!sG%6!sG-Y!sG08!sG%9!sG-Z!sG0;!sG%<!sG-[!sG0>!sG%?!sG-\!sG0A!sG%B!sG-]!sG0D!sG%E!sG-^!sG0G!sG%H!sD$!s?/I!s?%J!s?4K!s?%L!s?'!vn%!z_'1!z_%_Q2Y!z_Ki222HgpB1122i232!#;1%3Q1V!|&%[YS2`g01]4S2ag01^SS2bg01`3S2c!#9\'O2S2d!#9a%O2S2e!#9f%O2S2fO1S2g!u5$!{s0g01aWS2hQ2aQ2bQ2cfk!|t-iQ1K!s2'jQ1L!s2'kQ1M!s2'lO1Q2OO3S2m!t#-iQ!s?%PO3S2n!s?-l!s?&QO3S2o!s?-o!s?$S2pQ2RO3S2q!sB-r!s[&SO3S2r!s?-u!s?&TO3S2s!s?-x!st&tQ2UO3S2u!sB-{!s[&VO3S2v!s?-~!s?&WO3S2w!x`-2!st&xQ!{i3!sX&YO3S2y!s?+f1Q2ZO3S2z!sR-;!sR&[O3S2{!s?->!s?&\O3S2|!s?-A!s?&!{82!s<&!{,2!s<&!{-&S2}!sC-I!sC&!{2&S2~!sC-K!sC&!{69!sC$O2S30!u\%31!zr%S3!s'$!{H&S34!{C;!{='41z!{<$4!{<+c8S35Q!zY$36Q!zY+!y^%!yK%!y8%!xz%!xg%!xT%!x>%!x'%!wp-f1!wg$S37!s?$!wW,Q2`Q2kO1S38!w`%39Q!u%C!t|2dWS3:!t|$!tyhQ35!t`&;!u&&<!u&,39!s2$!y;$!y$-f!xz%S3=Q3!#3aA!u98f5S3>!u9h!t{5!to+[O3S3?!u02Q3:!ud$!u6&@!u6$S3AO2S3B!u<RgSS3C!u<8!tR+PO3S3D!uIhQ3>!u0&!uO$EQ!t~;S3F!u%<hoS3G!u%2!t{+OO3S3H!t?-C!t?&!u<$IQ!s~>jHS3J!s~7Q3G!sk&!t+$K!uK$I!v/c3E!u/0\O3S3LQ3A!v/9!s$%!u-8kjS3M!u-2!tsvQ3J!u|&!ty$!t5%@!u:0^O3S3OQ3!u8>!u>>mNS3P!u>b!tY+WO3S3Q!uK?!u84Q3M!uW&!u>$R!u>4S3S!uAJnlS3T!uA\!u;+VO3S3U!to-P!to&!uT$VQ3SO2S3W!taG20IS3X!taP!tU+TO3S3Y!tn2Q3T!t[&!tt$ZQ3WO2S3[!tYF1fS3\!#:I%]!t\PQ3X!tC&!tb$^!tu0UO3S3_Q!tQH3CS3`!v+J!t/+SO3S3a!sK$!tH,Q3\!#9q%b!tQ&c!tQ&S3d!tTB4]S3e!tT>!tH+QO3S3f!ta2Q3!#<u$!tg&gQ3dO2S3h!tA@67S3i!wB&j!tD>Q3e!t'&!tJ$k!t]0RO3S3lQ!t9B7QS3m!uT>!s{-Q3i!vc&n!t+&!wF$3g!w3,3c!s+$Z!s+$V!s+$!~7F3R!sJ$}!s+$!#C-+f!#C$+S3pQ!#Be&!s$C!u]88oS3q!u]D!uGw!uA+!#E`&3!|8/m!x-&!u^+s!u^$S3tO!ua[:GS3u!uan!u7+YO3S3vQ!unOQ3q!uW&!ut+wQ!uRZGg02;kS3x!|#&yQ1G!uUkQ3u!tv&!u[$zQ!u[J3!#=$$s!sl&1N!vI$O2S3{!sq&|!u`EO!ud+i251a!ui$5!x=+=JS3}!x=n!uSG!xa+!#Mq&3!}L$!ud7Q3x!vX$O2S4!#MF%4!}_$S4!umL!{#/Q2`Q2eO1S43!ufo!#QM$!uf@Q3}!xr&!ul'44Q4!u@$5O2S46!u%%S47!uDN35!uD&8!uDd7Q!uD+!t~%2`Q2jO1S49!#OG$4:Q!tjQ:!tj$!tgc!v[&5!t[&!#OB%4!wC-4:!s2$!wC/=Q!vn'!u#O>!u#h!ti6?!ti,!uE&:!uE$!#N{$4!t|%S4>O2S4?!u&QC!u&9D!u&c!tv&>!tv&[O3S4@Q!tl;S4A!to;G!to3!#NW1j!#NW&4BQ!sl=J!sl2!sf&G!sf&OO3S4C!u4$B!upc4!}p%LQ4>!uc9!s$%!tt7M!tt2!taq!uj&J!uj&\O3S4!xV$4=!sW$OQ45!u$?!u+;P!u+cQ!u+?!tq/!u8&M!u8&^O3S4E!u+4S4F!u/IT!u/]!#Mg1j!#Mg&4GQ4FO2S4H!tOGX!tOQY!tO,!tI&T!tI&VO3S4IQ4HO2S4J!tGE\!#8E%K!tJK!t>&X!t>&TO3S4L!sE$_Q!t?G`!u`Ka!s>$L!tB-\!#7`%M!#M1$4N!t?&S4O!tBAe!tB?f!tB,!t6&!#:M$!#Lw$4PQ4OO2S4Q!t/?i!vd&R!t29!s~&e!s~&QO3S4S!tE$lQ!t#Am!u0>!si%!t&&i!v:&T!#L`$4!zU$4P!vb,4!sf%I!s+$G!s+$!|vF4E!s+$4!sP$!#B4$pQ4!#LO[Q3q!uGD!u1x!#L91j!#L9-4V!uH$S4WO!uKZu!uKovQ!uKJ!uE&q!uE&!#L#&4XQ!u@ZGQ3x!{/&Y!#Kz+!uC_!tq&u!tq&YO3S4ZQ!uVJ4X!s+$VQ!#KbP!uG$!#K]%Q3}!wan!u1G!#KG$!u1+!uw%!#KG+!#w?$4[!v&&\O2O2S4]O!uRO!z5'2`Q2dO1S4^!uUo!#KG$!uU;!x?&}!x?&!#KG'_Q4]O2S4`O2S4a!u%%S4b!uDN35!uD&c!uDc!#KG$!uD%!t~%2`Q2iO1S4d!#KG%eQ!tjQ:!tj$!tgc!v[&5!t[&f!#KG%g!t},4e!s+$!wC-3=Q!vn'!u#O>!u#h!ti5!#KG$!ti%!uE&:!uE$!#KG%h!t|$S4iO2S4j!u&QC!u&8!#KG$!u&_!tv&>!tv&[O3S4kQ!tl;S4l!to;G!to2!#KG2i!#KG'mQ!sl=J!sl2!sf&G!sf&OO3S4n!u4$m!upc4!#B-$LQ4i!uc9!s$%!tt7M!wS3!tap!uj&J!uj&\O3S4o!sE$h!u$$OQ4`!u$?!u+;P!u+b!#KG%!u+:!tq/!u8&M!u8&^O3S4p!u+4S4q!u/IT!u/\!#KG2i!#KG'rQ4qO2S4s!tOGX!tOP!#KG$4!z~/T!tI&VO3S4tQ4sO2S4u!tGE\!#8E%v!tJK!t>&X!t>&TO3S4!#Ep$_Q!t?G`!u`J!#KG%!$+E-\!#7`%x!#KG%y!t?&S4z!tBAe!tB>!#KG$4!x5/!#:M$!#KG%{Q4zO2S4|!t/?i!vd&}!t29!s~&e!s~&QO3S4!#dX$lQ!t#Am!vL?!$3q,3i!v:%50!#KG$51!sH${!vb,4y!s+$t!s+$r!s+$!|vF4p!s+$_!s+$XQ1!#KG$\!xS/!s$=!uG7q!uGD!u1w!#KG2i!#KG-52!uH$S5!$?:G!uK7u!uKn!#KG%!uKF!uE&q!uE&!#KG&54Q!u@Z!#KG$dO1S55!#KG,!uC^!tq&u!tq&YO3S56Q!uVJ54!s+$2!#KGb!wal!u1G!#KG$!u1+!uw%!#KG+iO1O2S57!v&&8O2O2S59O!uRO!z5'2`fi!uQq!#KC%!uQ:!x;&}!x;&!#KC&5:Q59O2S5;O2S5<!t}%S5=!u@N35!u@g!#K?$!u@%!tz%2`fkO!$D_%5>Q!tbQ:!tbg!vR&5!tV%XO3S5?!tt,5>!sP$!w6-3=Q!va'!tzO>!tzg!th5!#K5%!#`'-:!u@%]O3S5@!tz$S5AO2S5!$?ROQ3C!u$7!#K3%!u$^!tt&>!tt%[O3S5CQ!tj;S5D!tm;G!tm1!#K10!t'%PO3S5EQ!sj=J!sj1!sd&G!sd%OO3S5F!u/$E!ukc5!#Nh$LQ5!$>nQQ3M!tr1!t`q!uh&J!uh%\O3S5G!sD$!#qO$OQ5;!t~?!u&;P!u&a!#K'$!u&;!tp/!u6&M!u6%^O3S5H!u&4S5I!u,IT!u,[!#K%0!t[%WO3S5JQ5IO2S5K!tMGX!tMO!#K#%y!tG-T!tG%VO3S5LQ5KO2S5M!tEE\!tEO!t9&X!t9%TO3S5!}5%_Q!t:G`!t:I!#Jx$5!}K/\!t@%UO3S5O!t:&S5P!t=Ae!t==!#Js$!t=%!t1&!#:%%SO3S5QQ5PO2S5R!t,?i!t,=!sy&e!sy%QO3S5S!tE$lQ!szAm!sz=!sh%!t$&i!t$%RO3S5T!sD$Q!vR,5O!s+$L!s+$J!s+$!|[F5H!s+$:!s+$!#m+$pQ!#A7$!s$E!uB7q!uBC!u0w!#Jg0!vD%!#Jf'U!uF$S5VO!uIZu!uIm!#Je$!uIG!uC&q!uC%!#Jd'WQ!u>ZG!$w@'G!u>f!tl&u!tl%YO3S5XQ!uPJ5W!s+$U!#J_`!y}n!u0F!#J^%!u0'!uu%2M!$iiM!yo6!$j`'!#KE%Y!uF~!uF2!x-&}!x-%!$ly,!wc,v!uJEO!uN4!t$'1!#7+%fQ1gfgO1O!$mg/1!#6C%j!sD9l!sD%m!sD9o!sD%p!sD9r!sD%s!sD9!~$&v!sD9x!sD%y!sD9{!sD%|!sD9~!sD$!$sc$!sD422!sD%3!sD9!#M}$!$s]$!sD$S5!$s<08!sG%9!se9;!sD%<!sD9!#KJ$!$sW$!sD5A!sD%B!sD9D!sD%E!sD9!#H[$2H!sA$!s?/I!s?%J!s?4K!s?%L!s?'!s<$5YQ5Z!$zxK5[f0i261H!z0$6!|R,!$rU$5\f7O6Q3}g02>d!$s/-5]O1g02@D!s;-O6Q3xQ5]O1S5^g02B0!sX0_O6Q3uQ!s`&Ca!s`2q!s@'EW!s@2m!s@'GA!s@2i!t<&`g02I1!t<0aO6Q3e!s`'J]!s`2`!s@'LI!s@2\!sz&bg02N5!sz0cO6Q3X!s`'Od!s`2T!s@'QS!s@2P!s@'SB!s@2M!s@'U2!s@2J!s@'Vh!s@2G!s@'X\!s@2C!s@'ZG!s@2>!s@'\5!s@2:!s@']e!s@25!v$&dg02_U!v$0eO6Q2!vb%S5fg02aF!sF0gO!yL&c3Q!$yJ-5h!t9$dO!s</O!yN%hO1S5ig02f7!sZ1jO!yO%!sb%gd!sb3q!sA'iV!sA3m!sA'k<!sA3i!t@&kg02lh!t@1lO!yS%!sb%nP!sb3`!sA&308!sA3\!s}&mg031`!s}1nO!yV%!sb%3K!sb3T!sA'56!sA3P!sA'6a!sA3M!sA'8M!sA3J!sA':?!sA3G!sA';o!sA3C!sA'=!vn4>!sA'?@!sA3:!sA'@l!sA35!v2&og03BX!v21p!y`&!sG$qg03DE!sG1rO!ya%3EnQ!%#y-5s!t<$GI!s</O!ya%sO1S5tg03I0!sZ1uO!ya%!sb%J\!sb3q!sA'LM!sA3m!sA'N2!sA3i!t@&vg03O]!t@1wO!ya%!sb%QD!sb3`!sA'Rk!sA3\!s}&xg03TR!s}1yO!ya%!sb%V<!sb3T!sA'Wf!sA3P!sA'YP!sA3M!sA'[;!sA3J!sA'\l!sA3G!sA'^[!sA3C!sA'`A!sA3>!sA'aj!sA3:!sA'cU!sA35!v2&zg03e@!v21{!ya&!sG$|g03f!ty0S5}O!ya&hTQ2f!%A=&2S5~!t<$j1!s</O!ya%~O1S60g03kZ!sZ061O!ya%!sb%mH!sb3q!sA'o;!sA3m!sA&40b!sA3i!t@&2g042O!t@13O!ya%!sb%48!sb3`!sA'5a!sA3\!s}&4g047J!s}15O!ya%!sb%96!sb3T!sA':!t|4P!sA'<N!sA3M!sA'>!uu4J!sA'?n!sA3G!sA'A_!sA3C!sA'CG!sA3>!sA'E2!sA3:!sA'F!sw45!v2&6g04HL!v217!ya&!sG$8g04J:!sG19O6Q5[!#F0,eQ1IfjQ!#KE$Q1!#Bz$1L!s,%MfiO1O5S6:O1Q!%Gj/Q1iQ!s<%!%GU-Q1l!s<&!%G@-Q1o!s<$S6;Q!%G-/Q1r!sU&!%Fq-Q1u!s<&!%F\-Q1x!sk&<Q!%FJ/Q1{!sU&!%F5-Q1~!s<%2!#HQ1!sk&=Q!%Ef/Q25!sU&!%EQ-Q28!sU&>Q!%E?/Q2;!sU&!%E&-Q2>!s<&!%Dm-Q2A!s<&!%DX-Q2D!s<&!%DC-Q2G!s<&!%D:2Q2I!s@&J!s@4K!s@&L!s@'!uw%!%47&6:!xi%?!%D%M!#O5$efhf;!yG4!y1%fQ1g!%PF%2Q1:!yv%fhO2S6@O1S6A!#M01!#OR'!s@4!#ON'!s@4!#OJ'!s@4!#OF'!s@4!#OB'!s@4!#O>'!s@4!#O:'!s@4!#O6'!s@3!#O2+!s@4!#O-'6AO1S6B!sC0!#O&'!s]4!#N~'!s@4!#Nz'!s@4!#Nv'!s@4!#Nr'!s@4!#Nn&Q6@!s@2!#No&!s@5!#Np&!s@+!s=$5YQ6B!yhRQ16fifgO2!s/$Q6@!z&,`O1Q1XQ1\Q1cQ1!%Ua$!%U>/!{9'H!%Ay$g04KdS6Cg04MFS6D!zA$1S6E!x00NQ13g04N_S6F!s^%Q!%TR$!sL7P;S6G!sL'x!sL+g04QWS6H!tI&g04RoS6IQ!tB,JQ1@Q6EO4Q15Q6HQ!t:%g04TMS6K!sO-LQ1@!tO'!sS+!%Ok%4UiS6M!sS-N!sS$x!sS,!t|$g04WES6OfjO1Q!ud0g04XhS6P!su&ZES6Q!su-R!sQ1[aS6S!sQ&]DS6T!sQ-U!sQ1^fS6V!sQ&`JS6W!sQ-X!sQ1ajS6Y!sQ&cLS6Zg04d]S6[!sY+O1S6\!s[1f>S6]!s[&geS6^!t--_!sQ1iGS6`!sQ&jgS6a!sQ-b!sQ1lGS6c!vD%Zg04mjS6d!tT0e!sV1oLS6f!t%%50mS6g!t%-!%\-052NS6!%\-%541S6j!sQ-!%\-055PS6!%\-%56nS6m!sQ-n!|Z'g058LS6!%\'%59nS6p!sN-q!|tGS6r!|961!{3$6CQ6!~q$O1S6s!{a4Q6F!sO&!%T2$!sG6G!sG'x!sG,!{x%1O1Q!{s%!t-&t!{s$s!{s/!sJ$K!sJ-u!{n&1!{n1!sN$M!sN-v!{i&1!{i0Q6O!sQ%!uA06P!s;%Q!sf-!#?%/6S!sG%T!sG-x!sG0V!sG%W!sG-y!sG0Y!sG%ZQ!{7%i!ya'!#?x/6]!sL%^!sm-{!sG0`!sG%a!sG-|!sG0c!t6+d!t60!#@r/6f!sL%g!sm-~!sG0!%Z2$!z]%!sG%70!sG0!%Z2$!zS%!sG&!#8/+6!%Z/$!zI%!sD&2!zIGi273HlzpB1127pB!%TB-5;OS73!%$Y'!zr7!%PC$74O2!xO$S75!zL4F!sJ&6O2Q2pO3S77!sJ4!%O@$S78O2S79Q2tO3S7:!z&&74Q!zf,S7;!s='6Q!zY%2pO4S7<!s='8Q!zH%2tO4S7!$p4,6O!%Ol$!tw%!$-d,6P!s?&wO3S7!#p<,6S!s?&xO3S7!$$Y,6V!s?&yO3S7A!s?-Y!s?&zO3S7!$ik,6]!s?&{O3S7!$'\,6`!s?&|O3S7!$VO,6c!s?&}O3S7!#zM,6f!s?&~O3S7F!s?-!%W8%70O3S7!$Ya,6!%W8%!yF,f1Q72O3S7H!y8E!y1-4!y1+<mS7I!y12!xk%!xM%!x+%!ws%!wb%!wQ%!w>%!w'%!vp%!v]%!vJ%!v7%!u|%!ui%!uV%!uC-f!u=%S7J!uS&73!%+4$!uF%K!uFZ>GS7L!uF~!uF1!u@+!wp$M!s9+Q7I!uC&!uY$NQ7KO2S7O!uIX?fS7P!uI~!uI'!uC'!zN%Q!uC-L!uC&!u\$RQ7OO2S7S!uAVACS7T!uA~!u;-!||$!$2G,7!%IT%!uT%VQ7SO2S7W!u9TBbS7X!u9z!u3+|O3S7Y!u3-!%J+%!uL%ZQ7WO2S7[!u1RD>S7\!u1t!u'+{O3S7]!u'-!%Jl%!uD%^Q7[O2S7_!u%PEaS7`!u%n!t{+zO3S7a!t{-!%K-$!u<&bQ7_O2S7c!tyNG?S7d!tyh!ts+yO3S7!$fr,7!%KY%!u4%fQ7cO2S7g!tqLH_S7h!tqb!tk+xO3S7i!tk-d!tk&!u+$jQ7gO2S7k!tiGQ!%Q_$!t_5!t$&9!&'9$!ti1!#>b,f!#F#%!tv4Q7h!tc&!t|$lQ7kO2S7m!vLHJ>S7n!vL>!tk'Q3b!tl@Q3b!tm/!v_+wO3S7oQ!t\FGg05KWS7p!t\&G!t\<3{!t\:f1!t[=Q7n!vD&!ta$q!ta$S7rO2S7s!tg:5!tg+LoS7t!tg8!ta+2pO!#LL37p!tB$S7uO2S7v!u,$S7w!u0,!u&%!#DH'!vs'u!u>-S7xQ!tpB3g05NGS7y!x78!t_0t!t_&zO2S7!u'%S7|!sS$!te0Q7z!#F0/}!sC$xQ!xJ/sO3S7~Q7r!xHFOfS80!v_2!vY+!sp$81!t1$!tZ-!v;%!#Gt+82!sB$!tY3Q7y!xH&!sm$3!t_&S84!vQ?Q!%Wb$!#JF480!vA%85!#JF&8!$Us,7{!}]+!tr&Q85!ts07!v_2!}n$!tZ:!~y'73!%%$'!t_%!tA1Q3nO3S88!tE,!t44Q3nO4S89!v:,8!tt%q!s+$l!s+$j!s+$f!s+$b!s+$^!s+$Z!s+$V!s+$R!s+$NQ!#H;XQ7I!u@8!u25!tyl!#H%-j!#H%&8:!u4YL!u4~!u42!#Go1j!#Go&8;Q8:O2S8<!u7WP!u7~!u7+!#G]1j!#G]&8=Q8<O2S8>!u/UT!u/~5Q!#GK2j!#GK&8?Q8>O2S8@!u#SX!u#{!#G91j!#G9&8AQ8@O2S8B!twQ\!twu!#G#1j!#G#&8CQ8BO2S8D!toO`!too!#Fm1j!#Fm&8EQ8DO2S8F!tgMd!tgi!#F[1j!#F[&8GQ8FO2S8H!t_Kh!t_c!#FI1j!#FI&8IQ8HO2S8J!tWH!%JX$!tR5!t$&v!#;j&!t\/!#@f,!#FI&!ti/!sa&h!tc&xO3S8KQ8JO2S8L!v:Gn!v:>!tf'Q4M!tg@Q4M!th0oQ!tJFGQ7p!tJ&G!tJ<3{!tJ:!#F2'!tI1!u$&n!v,&wO3S8M!t\$S8NO2S8O!tb:!#F2%Q7t!tb8!t\+3n!#F,8jO1S8PO2S8Q!u$$S8R!u',!#F,,3n!#F,'8P!u9-S8SQ!tkB!#C8$!#@~;!#F$+!tZ$TO2S8U!#A9%V!sS$!t`0Q8T!#A9/W!sC$SQ15Q7~Q8N!x+D80!vH31!s+$!t:/2!s+$!t%-!wf&y!wf&sO3S8X!t<&S8Y!ut@!%P@$!t:%!ui/80!ui&Z!#EP'!$%W,8U!|d+R!up'Z!#EP/\!v/2!#EP$Y!us>!#Al$d!wP0!tA0Q4TO3S8]!v%-!t43Q4TO4S8^!v:,8X!s+$M!s+$K!s+$I!s+$G!s+$E!s+$C!s+$A!s+$?!s+$=!s+$;!#EP^!u@6!u25!tyk!#EP/i!#EP'_!u4YL!u4~!u41!#EP2i!#EP'`Q8_O2S8a!u7WP!u7~!u7'!#EP2i!#EP'bQ8aO2S8c!u/UT!u/~!#EP4i!#EP'dQ8cO2S8e!u#SX!u#z!#EP2i!#EP'fQ8eO2S8g!twQ\!twt!#EP2i!#EP'hQ8gO2S8i!toO`!ton!#EP2i!#EP'jQ8iO2S8k!tgMd!tgh!#EP2i!#EP'lQ8kO2S8m!t_Kh!t_b!#EP2i!#EP'nQ8mO2S8o!tWH!%Da$!tR5!#:O%Q!#;j'!t\-!#@1,!#EP'!ti-!tc&h!tc&xO3S8pQ8oO2S8q!v:Gn!v:>!tf'Q4x!tg@Q4x!th/7oQ!tJF!#EP$d!#@J/!tJ43{!tJ:!#EP+!tI0!v,&n!v,&wO3S8r!t\$S8sO2S8t!tb:!#EP-!tb6!t\,T!#EP8iO1S8uO2S8v!u$$S8w!u',!#EP,4T!#EP+u!u9-S8xQ!tkB!#C8$!#@~;!#EP+!tZ$yO2S8z!#A9%{!sS$!t`0Q8y!#A9/|!sC$xQ!#EP%s!x+D80!vH3!#EP$!t:/!#EP$!t%-!wf&y!wf&sO3S8}!t<&S8~!ut@!%JI$!t:%!ui/80!ui%90!#EP&9!%#l,8z!|d+!#cz&90!#EP-92!v/2!#EP$~!us>3Q73fi!wO/!t@1Q50O3S9!tD-!t34Q50O4S94!v9,8}!s+$!vi%p!s+$n!s+$l!s+$j!s+$h!s+$f!s+$d!s+$b!s+$`!#EO\!u?7!u15!txk!#EN,f!$+z'95!u2YL!u2~!u20!#EL0f!$+f&Q95O2S96!u2WP!u2~!u2&!#EG0f!$+O&Q96O2S97!u&UT!u&~!#EB1f!$+8&Q97O2S98!tzSX!tzy!#E=0f!$'y&Q98O2S99!trQ\!trs!#E80f!$'b&Q99O2S9:!tjO`!tjm!#E30f!$'K&Q9:O2S9;!tbMd!tbg!#E-0f!$'4&Q9;O2S9<!tZKh!tZa!#E%0f!$&u&Q9<O2S9=!tRH3!yV>!#:%%!#cS'!t\/!#?b,!#E%'!ti-!tc&hf!$&u&Q9=O2S9>!v5Gn!taE!%>z%!tf@!sJ'!tk-7oQ!tQFGQ7p!tQ%G!tQ<3{!tQ>!$&e+!tP4!v7&nf!$&h&!t_$S9?O2S9@!te:!#E/+!te7!t_+50!#E-6!tP$2!t|+S9A!u#,!#E',50!$&\+!sZ$!u92S9BQ!toB3Q7y!#@a<!#E2&!t^%S9C!#@p%D!sO$!tc0!sL&!#@t/E!sG$!$;M$~Q9?!x2D80!vK1!#E1$!t=/!#E1$!t$/!wd&yf!$&+&!t7&S9F!un@!%Dd+6r!uh380!wH&!$Rr09C!|e+A!ul&!sP%Q!$TU3!v+/!|{$!t\:4!tI31!%8G$2S9G!$Vg%!%4,$9H!y?56F!sR%!$f[%O3S9I!sJ4G!sJ'x!sJ'J!tr&!t9%!$Vm%!t4$Q1@Q9H!u;+!t-%!$Vj%!sG+!t;&!sK+!$d2$!$Vg$!sK,x!sK,!t]%6O!sN$!u>16!#AE$!$Vd$!%4}36S!sD%T!sD9V!sD%W!sD9Y!sD%!$V[&!sG%!sI1]!sI%^!sg9!#;P$!$VU$!sD5c!t,+d!t,;f!sI%g!sg9!z=%!$VL$!sD5!$l6$!$VI$!sD+!sA%!$l7$!$VF$!sA&!|g1!s$7S9Kf0!z0$6Q5`Q5aO6Q80!%1l%5Q@!%1l07y!s@'Rl!s@2t!s@'T!%5d17p!s@'V!%3>17n!s@'X1!s@15bQ5cO6Q7h!sH'Y!%4<17d!s@'[M!s@2!%6|&5]?!s@2\!s@'^o!s@2!%6v&5`!%6v17!%6v&5bR!s@2!%6v&5dC!s@2L!s@'f!%6v17I!s@'gc!s@23!s@'iO!v&2kQ5l!w\&h!sH$k!%0~27y!sA'lg!sA3t!sA'nT!sA3p!sA&60:!sA3n!sA'!%3l0O6Q5mQ5n!wa&!sI%3G!sd3d!sA'54!sA3!%53&66b!sA3\!sA'8N!sA3!%5,&6!%3q37!%5,&6;i!sA3!%5,&6!%3q37L!sA'?A!sA3I!sA'@n!sA33!sA'B!sw35vQ5w!wk&s!sI$DB!%,t17y!sA'Ei!sA3t!sA'G!%-R27p!sA'I:!sA3n!sA'J_!sA25xQ5y!wk&!sI%LE!sd3d!sA'N1!sA3!%3=&6O^!sA3\!sA'Q!%5q27!%37&6S9!sA3!%37&6Tb!sA3!%37&6VN!sA3L!sA'X8!sA3I!sA'Yd!sA33!sA'[K!sA262Q63!wk&~!sI$]!%-N27y!sA'^!%+A27t!sA'`M!sA3p!sA'b4!sA3n!sA'c[!sA264Q65!wk&!sI%eC!sd3d!sA'g!%3E27!%1G&6h`!sA3\!sA'j!tx4!%1A&6l?!sA3!%1A&6mj!sA3!%1A&6oX!sA3L!sA&71D!sA3I!sA'3!%0H273!sA'4!v439K!#@821H!%+N$9LO2Q!$yo5Q6F!sG&MO2Q6;!sG6!%'w$S9NO2Q6<!sG%6HQ9LQ!$yK39MQ!$y6$6;!s:,NQ!$xu$6<!#@H0!%+B$!tb16P!s<&!'G</6S!s<&!'FG/6V!s<&!'<g/6Y!s<&!'D</6]!s<&_!#?t0!s<&b!#?l0!s<&e!#?_0!s<&!%3&/6!%3&%!$vQ/Q6!%3&%!$v<+Q6!%3#$Q!$v#H!#FJ$!%-[&!xD/!#F?&Q6@O1S9OO1S9!'KJ%!#E}$!#E_59O!#E[%P!#E[5!sC'!#EW;!sG+!#ES;!'Lr/!#ES+9O!#EO:!s@4!#EK'!s@4!#EG-!sC$!#EC9!s_4!#E?'!s@4!#E;-!sy6!#E7'!s_4!#E3'!s@4!#E/'9O!#E'79O!#E#H!xf&Q17!%,Y&7!%,Y-7e!'fq$XQ1]Q1bf0Q1]e!s5$^Q1aQ1!%,h7?!$}H$76HS9Q!%4v&1S9!|p'!'b>$@!sO&!'`a%!s2$Q!'W9$O!'f7&3!sS+f0O2S9S!'aB%?!#O>$!'a4&g077gS9Tflf1O2g079GS9UQ1:fjO1f1O2S9VO3S9W!'bd05Q1Og07:eS9XQ9XQ!'Y\$!tR+g07;BS9Yg07;`S9Zg07<ES9[!uC%\O2Q2MO2S9]Q1Q!uE39XQ1DfkO1Q1K!#Q:%22!#T,&^!tU%!wI'S9_!v[01O1Q!vV%!$yU$9`!vV51!vV-1!u&%1!vV3!vL-2!vL/Q9Tf3f1O2Q!vB%k!vB'a!'e}25!uA&!v:%!t6/Q!uv%_O2!us,1!us12!us%2!us'!s/$!up1i284Hsym!t>$8pB!${Z+Q!'P-$!v81!$zZ$9bQ!v049b!tH&bf!u{<Q!'Pg-lQ1J!wU'c!wj+S9dQ1L!s2'eQ1M!s2'f!v_2!ss0mQ1Jfl!ut%K!s/'L!s/'M!s/%!w7%aO3S9g!w+=xf!v{+30!v{+!uU+XQ1DQ9fO1S9hQ1K!s1$O2S9iQ22!s3+j!w'1!v{-!#`u%g07<jS9k!$_X'!w,-f1!v|$S9l!w#/!y6%mQ1Of1Q38!w%8f!t<$Q!uT1S9n!uW2!se$!uX3!t-%oQ!u2EQ!'N\$!y//9k!$^3$9p!u1&q!y21pO2S9r!tR$p!u3&S9s!y959kQ9e!xV&!u<3t!u</!uz&!wm5!t8$u!sN$if2!{T3!wO8>FS9v!wO2!u7%!tq%!tH1Q3;!tI,S9w!tL$S9xQ!tD&XQ9hf2O2Q35!uB$S9y!tTH?aS9z!tTD!t6-f2Q9v!t1&{O2Q!t6FGQ!'2w$!uZ?wQ3!st$!uD+z!t2&|Q9{O2S9}!t8$S9~!t;%S:!t>7!$#X'3!uD315Q!xx'!#3/+!w%4!}:,40O2Q:!zM?9k!$J+'!t7&!|G'!|='49!t7+!{r13;!sB$!t8-9oQ!uP'!tA>!'-p$!{h3jO1S:!}s&:!}T%!{h':1O2S:3Q1OQ:!t^'S:!#B5$!{h4d!{h9:5Q!{h1!u12!{h%!t8%6!sN$}!{hGQ9v!v^2!u2%!tl%!tC1Q4!vO-S:7!tG$S:8Q!t?&XQ9|!{c+dO1S:9!tOGz!tOD!t1-!{^&!t+$:O2Q!t1FGQ!&n[$!uU>:7!{^%!u?,z!t2&;Q::O2S:<!t8$S:=!{^'>O!{^>^!uD315Q!xn'!{^,!v|4!{^-[O2Q!t28!{^/d!{^AdO!{^94;!sB$!t8-9oQ!uP'!tA>!&k/$!{^3iO1S:?!{^&!$}4$!{^+?O2S:A!un$?!t^&S:!#n+$!{^4c!{^:CQ!{^2!u11!{^&!t8$D!t8$<!{^H!#\{$!wn-!u1$!tk%!tB1Q4f!tC,S:E!tF$S:FQ!t>%9XQ:;!{]+cO1S:G!{]Jd!tOA!t1-f2!#AZ+:HQ!t0FGQ!&Rp$!uT>:E!{\&D!{\-c!#GY,S:I!t9$S:J!{]'KO!{]=!&OD+!tC/15Q!xq'!{a-!w$3!{a,57O2Q!t68!{a,!t61!{`4!&M[$O!z+$LQ!{g6f!sI+!tB-9oQ!u^'!tK>!&O_+!{o1fkO!#8K&!$4[$!{k'!sA%!#Dn%!sM%!tn/!&=j$!{t2!#F0$!{s6OQ!{s1!u=6!#AA%!tD&S:P!wB$I!#8[Hz!x02!uA$!tr%!tJ1!&P/'!tO/S:Q!x,&!tC%HQ35!uA%!zkD!#l/$!zo-!tH7:Q!zo&P!zo+fl!zn-!t=+S:R!zo'SO!zo=!&3\$!t?@!zV$!sk8!#3O'@!x,&!#I5$0Q!#Sm,9SQ1Of0!#S\7!#I+&!xW&!#Ry3!#R5&f0O2Q!#Qi2Q!{]+!{G2:Q!#a<&J!yz,T!{B$R!wK?!#OK'@!#RY%!#{t$:U!#RY2@O2S:V!s4&!%a0$!uN8!sP&WO2S:X!#RV+kf!we$Y!#RY%i!#RY$O3S:Z!uw3!z%+!%bu&!t;&!{R&YO2S:[!#R\&!t;$\!sZ&1Dfj!y,%!#Uf$!#VV$O2S:]!ve5!un,!w~,!uW/!x#1:X!wq9:\!wj2!t%1`!t%6!~c+!t%-!#QP3:TQ:\!x&4!+?f+!wu'j!#]k,!u61m!t33!wR+o!#6s$!wO$m!wO'!wL?m!wL%m!wL,!z&+!t4'!wJ/n!wJ%n!wJ'n!~h3!t|6n!t|<p!t|-n!t|Gn!t|%n!t|6n!t|6o!t|%o!t|'o!t|1!x>1Q!vR&!w:8`!sb%!u<7!#W]/qQ1Jfp!t>$1K!s/'L!s/'M!s/%!ul-o!ulD35!u=$!tP'!ul2o!ul39zfp!ul/35!tB%!z'5!wk1p!wk<s!t}-q!wkGq!wk%q!t}6q!wk6r!t}%r!wk'r!wk6!t`1t!t`-r!t`Gr!t`%r!t`6r!t`6s!t`%s!t`'s!t`/!yK6q!yK<sO!yKGuQ1Jft!y9%K!s/'L!s/'M!s/%!uj-s!yKGs!yK%s!uj6sO!yK5t!uj/35!tB%!yK5!wO1v!tc-t!wOGu!wO%u!tc6u!wO6v!tc%v!wO'v!wO4!t&-v!t&%v!t&6v!t&6w!t&%w!t&'w!t&,!xQ6u!xQ<wO!xQGyQ1Jfx!x?%K!s/'L!s/'M!s/%!vl-w!xQGw!xQ%w!uh6wO!xQ5x!uh/35!tB%!xQ5!vq-x!vq%x!t/6x!vq6z!t/%z!vq'z!vq/X!vq3x!vq<!s^$O2S:^!vtB|Q1Jf{!vt'!s/&L!s/'M!s/%!vt-z!vt7S:_!vw3z!vw%z!un6!tj+`!vz0{!uq/35!tH%!t4%S:aO2S:bO2S:cO2f=Q1XQ:^Q:cf9!s1$_Q:b!u\'!#L_$Qf1Q1@O!#j99}Q1Jf|!ul'!s/&L!s/'M!s/%f2!ul+{O1f2O2O3!+T~%@f3O2Q1Qf4!t3$p-0!#c7$A@S:dg07A`S:eO1Q12Q:eO1g07BLS:f!tq$!s+,g07BjS:gQ13O1f1g07CH!'l~%O4f1Q!s@&!s21g07CfS:h!+v=%7DDS:ig07DhS:j!s;'ESS:kg07F2S:lQ:lg07FRS:mg07G2S:nQ!sQ&Q:kQ!sG$Q!sB%VS:o!tg%HA!s-&dS:pQ:pQ9ZQ!#sj$O1O2S:qg07IIS:rg07J0!zT%O2S:s!tp$JSS:tO7g07K3S:uQ:lO1Q:i!tE7Q!t\9Q!tW$Q:sg07KUQ:qO4Q:tO7Q!st&g07L<S:v!sb7f3O6O8O8g07L`!sG,mO2S:wg07MBf0f2g07N4g07NNS:xg07NnS:y!yG%!s6$ON!#mS$Q:yO3dg07P:!u]%f1O3O4S:zi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__p!s4%=!yX%Q:WQ9mf!|j,!|p'<!s+$=!#F_'!{51p+01BQ1Jp+01A!{;&!s2-L!s2-M!s2+f6!{D'p+01@!+zQ$O3f6f1f2O4i2>7__arith!u4$>i2?2H!$C&$?!s+$6f1f0O2n20010!s#$12!s/&i2@2Hi!sL$@!s+$0!}\$`Q:af1Q:\p-0Q:dQ!|1/!{G'Q!{@&!yDZQ:rQ:s!yB2Q!y=:2O6O8Q:wQ:z!x1%!w}%!wt%!w^,:\f1!wR-=!#80+zf|!#4c${!#4c&|!#6,&!vS'A2Hc!sq$AO4!s$%i2B2H5!s:$Bi2C2H4!s2$C!vm21!vm,!w5%i2D2H3!s2$D!sREE2H!&_I$E!sR+1!sR;F2H!zE%F!sRB8Q1?fiO1fNO6Q!&Y/%5^Q5_O6Q9z!$Di%7PY!$Di1dQ5eO6Q9k!sH'RJ!sH2fQ5gO6Q5iQ5j!sr&h!sP$T!&Q329v!sA'Ue!$A42oQ5p!t6&!sI%W!$CI25qQ5rO6Q5tQ5u!t7&s!sQ$Y!$=s29v!sA'Z!$=s25zQ5{!t7&!sI%\L!sI3|Q5}O6Q60Q61!t7&!$9a$^5!$9a2v!sA'_c!$=226Q67!t7&!sI%a!$<9268Q69O!%=A-!wh$Q!#WI4?!#U~%1O!sJ'!#WN+S:!&w]$!#WQ0!$+g%O2S:|Q!#W04!#Ve+!t%'!#VG+S:}!#AE$S:~!tj/!$;H$;!#[U/!tn%;0!tj%;0Q6>!#D=,!t_0Q1I!+SC'Q!#Wo$Q!+S9$Q!+S4%5S;!$,H'!#6%&1I!$&7'Q!#^S$!$&,%!$&$&5!#@o$V!#DZ=6=!te$!#@Y$6?O!#b0&!u,'!$%:$;1!t1$!s-$O2Q22!s0&!#DQ0!t,$8!$:3&!v?1!w_$9QQ1:!$:7$;2!#Ch&!wi+:|!sT&!#[v&!&B:%4!#X@&2fjO2!#F|7!w\'!tP&Q1;!$5u&;!$5u-8e!+{?$XQ1_Q1`Q1!$5f06Hg07c8S;3f!$5h$d\S;4g07f6S;5Q!$5p$g07gSS;6O2S;7O1S;8Q1@g07hlS;9!$;d&g07jJS;:!sn&knS;;Q!sU%<!v|$!sP/mHS;=!xZ$;4Q!t6/nlS;>O2S;?O1S;@Q1@Q9Xg080ES;AQ9YQ:p!#@J%S;Bg080bO2Q9Y!s:%2S;C!t3,82>S;!#^f$;;Q!sw%E!tX$!sK/3bS;F!tX685DS;GO2S;HO1S;I!tX%Q;AQ!tF$6^!tF1J!sy-8;S;K!tF+!se$L!tF$!sK/9]S;!{M$g08;=S;NQ!$9|';O!um+<\!t3/P!sf->9S;Q!sf&?US;R!sf-S!w638A1S;T!sT&BNS;U!sT-V!sT/!zL$g08CkS;W!sW&EMS;X!sW&Q!xt%!+c?-g08FlS;Z!uh%!sO,!x5$[!sO1HNS;\!sO3!w+$]!sO1J1S;^!tN&KQS;_!u#-`!sQ1M0S;a!sQ&NPS;b!sQ-c!sQ1OoS;d!sQ&QNS;e!sQ-f!sQ1RlS;g!sQ&TNS;h!sQ-iO!&=V'8UmS;j!sN&WLS;k!sN-l!$@mDS;m!wk%Q;3f1!zD/i!w3+nO1S;o!xB1Q;:!sU%;Q!sF%p!sF3=!su6!wY$qO1S;r!{o1Q;D!su+!sF$s!sF3F!su6!x#$tO1S;u!{F1Q;K!su+!sF$v!sF3M!sF%NQ!$?&';w!sJ$!$H]+;Q!sJ%R!sJ-x!u\3T!sJ%U!sJ-y!{64Q;W!sM%X!vw1!&=T/;Z!sJ3!vL$!&=W/;\!sJ3!uy$!&=Z/;^!sJ%_!ta-!&=U/;a!sG%b!sG-!&=U/;d!sG%e!sG,<!$qs/;g!sG%h!sG-!$H0+;j!sD%k!sD-!&=UEi2G3HtrpB112GpB!&=S-8XkS<!&=S+!zq-!&8Z$!z[,S<!z^,!sB&!zW+S<5!zZ+!sB&!zD+S<6!zG+!sB&!z@+S<!%W1&;!&>>$Q!z,,S<8!z0+!sB&!z%+S<!%\n&;M!sB&!yy+S<!&>P&;Q!sB&!yq+S<!%wK&;T!sB&!yi+S<!'w&,;W!sE&zO3S<!&>\,;Z!s?&{O3S<!%{k,;\!s?&|O3S<!&#J,;^!s?&}O3S<!&>\,;a!s?&~O3S<!&>\,;d!s?%<0O3S<!$tN,;g!s?&!y$+f1Q<2O3S<C!xrC!xk-4!xk+ZFS<D!xk2!xU%!x?%!x%%!wk%!wU%!w?%!w%%!vk%!vU%!vB%!v/%!ut%!ua%!uN%<!&2%/<1O3S<E!uK&<!&=/%!u>%F!u>X[dS<G!u>~!u>'!u8+!w`$!'0?,<D!u;&!uQ$IQ<FO2S<J!uARGg08]?S<K!%~,'!uAY6Hf!{@1L!uQJQ<!+d[%!uW%MQ<JO2S<N!u<J!&&2'8^XS<O!wWb6HQ<K!t]%!uB/P!uB?!wg'!|b%QQ!u1L!yb,`4S<R!ybc!ts:!tm+!~j$!%d=,<O!u_&!u-$T!u-$S<U!u1NGg08aPS<V!yR\!yL%!#6&,W!uADQ<R!u-&!uG$XQ<UO2S<!%dg'S<Z!u/>5!u/+bhS<[!u/V!u%%!#8I,!%J~&<V!tf&!uE-]Q!t\F3g08dDS<^!xpV6HQ<[!tF&!tb-_!sH$]!s+$!vk4!y$+|O3S<`Q!vZ,!ty>!zk,ecS<a!zkW!tc:!t]+{O3S<b!s9+Q<^!uO&!tv$c!tv$S<d!tyNgAS<e!tyh!ts+zO3S<f!ts-a!ts&!u4$gQ<dO2S<h!tqHGg08h_S<i!zEP!z?%!#?~,j!u%>Q<!+em%!u/%kQ!ti,S<l!tl:!|3,j=S<m!tlJ!tf%!#B&,n!s<%Q<!+f&$!u&0oQ<lO2S<p!tOBk[S<q!tOD!tI%!#Ci,r!tI'!+c[%!te/sQ<pO2S<t!tG@m;S<u!tG>!tA%!#EH,v!tA'!+bE%!t]/wQ<tO2S<x!t?>n[S<y!t?8!t9%!#Fw,z!t9'!+a`%!tU/{Q<xO2S<|!t7;90;S<}!t72!t1%!#HF,~!t1'!&<\%!tM-=0Q!t+:!#B7$eO!#IM0<!+]b%!t,-=1Q15Q=0!uZ${!s+$w!s+$s!s+$o!s+$!#354k!s+$g!s+$c!s+$X!s+$T!s+$M!s+$IQ!#EnVQ<D!u/2!tq~!#E\-j!#E\&=2!u+WG!u+~!u++!#EJ1j!#EJ&=3Q=2O2S=4!u/RGQ<K!%}\'!u/ZL!u/E!#E5+j!#E5&=5Q=4O2S=6!u#J!{?+O!w0b!#E0%j!#E00=7!u=@QQ!twL!y%+R!twb!ta<!#Di1j!#Di&=8!tt$S=9!twNGQ<V!xq]W!tw?!#DT+j!#DT&=:Q=9O2S=!%T&'S=<!tr>!#6'%Q<[!trW!#D?-j!#D?0==Q!tGF!#A1$!x4T!#D:%j!#D:0=>!s`$=Q!vQ9`Q=!'pp;!yu7a!tgV!tQ<!#Cs1j!#Cs&=?!td$S=@!tgMe!tgi!#Ca1j!#Ca&=AQ=@O2S=B!t_HGQ<i!yRQj!t_9!#CL+j!#CL&=CQ!tT,S=D!tW:!{'+m!tWK!#C7-j!#C70=EQ=DO2S=F!t:Aq!t:E!#Bz-j!#Bz0=GQ=FO2S=H!t2?u!t2?!#Be-j!#Be0=IQ=HO2S=J!t&=y!t&8!#BP/j!#BP0=KQ=JO2S=L!sz;}!sz2!#B;/j!#B;1MQ!so:!#>n$dO!#B;4j!#B;1N!u/$M!s+$K!s+$I!s+$G!s+$EQ!y~8=C!s+$A!s+$?!s+$:!s+$8!s+$5!s+$3!#B;\!u/0!tq}!#B;/i!#B;'O!u+WG!u+~!u+'!#B;2i!#B;'PQ=OO2S=Q!u/R!#B;$d!{'0!u/R!#B;$!u/A!#B;+i!#B;'RQ=QO2S=S!u#J!#B;-!w0`!#B;%i!#B;1T!u=?<QQ!twL!#B;-!y%a!ta:!#B;2i!#B;'U!tt$S=V!twN!#B;$!xqZ!#B;%!tw:!#B;+i!#B;'WQ=VO2S=X!t_'S=Y!tr>!#B;-!trT!#B;/i!#B;1ZQ!tGF!#?Q$!x4T!#B;%i!#B;1[!sH$Z!s+$!vQ4<`Q!v3,!tg>!#B;-!yuU!tQ:!#B;2i!#B;'\!td$S=]!tgMe!tgh!#B;2i!#B;'^Q=]O2S=_!t_H!#B;$!yRN!#B;%!t_4!#B;+i!#B;'`Q!tT,S=a!tW:!#B;-!tWH!#B;/i!#B;1bQ=aO2S=c!t:Aq!t:D!#B;/i!#B;1dQ=cO2S=e!t2?u!t2>!#B;/i!#B;1fQ=eO2S=g!t&=y!t&8!#B;/i!#B;1hQ=gO2S=i!sz;}!sz2!#B;/i!#B;1jQ!so:3Q<!&4O'!sn%!#B:%i!#B:1k!u-$!ye%h!s+$!{:$=d!s+$!}%$!}G6`!s+$^!s+$\!s+$!#6c$U!s+$R!s+$P!#B:Z!u-1!tp}!#B9,fk!#B8'l!u&WG!u&~!u&&!#B70!u#%1O3Q=lO2S=m!u&RGQ<!'br%G!u&Z!#B2%!u&@!#B2&!t|%0O3Q=mO2S=n!tzJ!#B-+!v~a6HQ<!$FK$!#B+-o!u7?<QQ!tuL!#B++!xub!t`:!#B'0!u>%~O3!to$S=p!trNGQ<V!xe[!#A~%!tr:!#A~&!tl%}O3Q=pO2S=!&I}'S=r!tm>!#Az+!tmU!#Ay,!tL%!#Ax,sQ!tEF3Q<^!x$U6HQ<[!t?%!#Av,t!sG$s!s+$!vI4<`Q=!+pl5!te4!#Av+!ygV!tP:!#Au0!u-%|O3!t_$S=u!tbMe!tbg!#Ap0!t\%{O3Q=uO2S=v!tZHGQ<i!yDO!#Ak%!tZ4!#Ak&!tT%zO3Q!tO,S=w!tR:!#Ag+!tRI!#Af,!t7%!$C:+=wO2S=x!t5Aq!t5C!#Aa,!t/%!$Dc+=xO2S=y!t,?u!t,=!#A\,!t#%!$F;+=yO2S=z!s}=y!s}7!#AW,!sw%!$GT+=zO2S={!su;}!su1!#AR,!so%!$Ht+!sj7!sQ$;!#AN$!$H8'gO!$F,%=|O1!se+!sR&!$E\%;Q!sC7=!so6>O2S=}!sR&!$Iu/!so'!sC6F!so6GO2S=~!sR&!$Io/!so'!sC6!+]0$!$Il$!&17'!$Ii0!sG$R!sG1!$If/!sG$U!sG8!|7%;W!sJ%X!v\/!$I`1!sG2>!sG2\!sG3G!sG2!#75$!$IZ$!&/y3;!#5l$!$IW$!sD5!&DR$!$IT$!sD5g!sD%h!sD0!sA%j!sA%k!sA-!~Z/!s$7S>0!&0['<}!$f2%91[!$f20<!&0S&93!&-y1<!+@O&95!&-y1<!+@O&97!&091<!+@O&98!&,i1<i!s@':!+>q1<!+@I&9<!&-y1<a!s@'>3!s@2^!s@'?!t63[!s@'AT!s@2V!s@'C!+@%1<R!s@'D!&3O1<O!s@'FZ!s@2K!s@'HH!s@2!+@C&9J!u+3D!s@'K`!s@2!&1#&9MP!s@2}!$i|%9O=!$i|1<!&0w&9Pk!sA3!+?&&9RY!sA3!+?&&9T!&092<!+?&&9V5!sA3i!sA'W!+=+2<!+>|&9Y!+=+2<a!sA'[9!sA3^!sA'\!$lo2<[!sA'^R!sA3V!sA'`!+@t2<R!sA'a!&2'2<O!sA'cL!sA3K!sA'e!+?o2<!+>v&9f]!sA3D!sA'hF!sA3!&1M&9j2!sA3}!$m~%9k!+942<!&1E&9mH!sA3!+=Z&9o5!sA3!+=Z&:0!&/02<!+=Z&:2O!sA3i!sA'4!&1{2<!+=T&:5e!sA3a!sA'7!+<:2<^!sA'9!+<:2<[!sA':g!sA3V!sA'<!sw4R!sA'>!ui4O!sA'?!&2l2<K!sA'AG!sA3!+=N&:Bm!sA3D!sA'D!&5D2<!&1s&:F@!sA3}!$r$%:Gh!$r$1<!&1k&:IW!sA3!+<2&:KF!sA3!+<2&:M!$s_2<!+<2&:Nd!sA3i!sA'PQ!sA3!+<+&:R>!sA3a!sA'Sk!sA3^!sA'U!&0j2<[!sA'W!u34V!sA'Y!&2w2<R!sA'Z!sw4O!sA'\!&3p2<K!sA']!+;~2<!+;~&:_V!sA3D!sA'a@!sA3!&2A&:bm!sA2>0!#B['!&,h$;8!#BH3!s?&<!#BD3!s?&@!#B13!s?&E!#B,3!s?&I!#Ar3!s?&L!#An3!s?&O!#Af3!s?&S!#A^3!s?&V!#AV6!sB&!-PL/;Z!s<&!-Ox/;\!s<&!-G:/;^!s<&`!#A,0!s<&c!#@}0!s<&f!#@u0!s<&i!#@m,!s9&!$jTE!#G]$!$vt&!x+-!#F#,;2!#G]$>1!#G]=!sC7=!sk2>O2S>2!#GY=!sC7F!sk2GO2S>3!#GU=!sC7!#GU';2!#GQ=!sC+!#GM6!sC3!#GI2!vD&!#GE8!ut&!#GA8!uL&!#G=8!${1+!#G92!s@4!#G5'!s@4!#G1'!s@'!#G,1!s=%!yBJQ1<!${f&<!${f-Ge!-z9$V!-x4%iO1!s0$!%$Z%g0:dWS>4Q1!+8U$1S>5!%$^%!sE&f6S>6!sE-!/0D&OQ9XQ>5Q!s7%NQ13g0:gVS>8!sS-9O2S>:!%%W7NQ13Q!sS%k!sS%!$8E%!tK+!-lo%!sJ%lO1!-lt$S><!%$`$><!${v%!s%8!%=W'!s$-S>=!vP&!%%o0>!/6a+:i3S>!wN$>9!uT&4g0:jGS>?g0:kaS>@fh!#LD0!sb+m<S>AQ!sG'g0:nXS>BQ13feQ!s{+1@Q>5O4O3!sg6o5S>C!sg+Q!sb%fg0;0PS>D!vv+!sb/3g0;1nS>E!tF-;3NS>F!sU-!sS/4oS>G!sS/6NS>H!sS:7nS>I!sS/9NS>J!sS::oS>K!sS/<LS>L!sS0!sP&=iS>M!sP/?IS>N!uV/!{Q8!y0,>4f1O1!s806!s809X!sJ&!s?-!z0&!s5%!zR?!&6k&!zJ7f3!zE'O!zE&OQ!ymC!xk'!-cG$!tf14Q>?Q>@fi!yj7Q!ye%i!x|/!ss1!v&,!yh6Q!yc%!se/gQ>Df!yY3Q!yT%!sN&!+;:$!sD/G!sD-H!sD4I!sD-J!sD4K!sD-Lf!xu-Q!xp%!sA&Nf!xf>i2H3Hst!vy$Hi2I1!%?M$I!x~/!#52%O1S>PO2S>Q!y1/!sC-RO2S>S!y<-PQ>R!y4-!sQ-TO2O2S>U!y?5>:!y38;!y/%V!y/&V!y/6S>W!y29T!tX&4S>X!y%&g!y%>g!xB-d!sj,1@Q>PO4S>Y!x|<!s`/eQ!#3\$!ug&Z!y+7!sV&F!sN-[!y45!sL&H!sL-\!y<5!sL&J!sL-]!yD5!sL&L!sL-^!yL2!sI&N!sI-_!yT;S>`!#[j'1FfhO1fCO6Q>`Q15Q!y>%!y#%!xX%!wg5!wV&!%:C$>a!wZ:a!vt/!wE;!sK,fQ!w57!sF$!v}4!s<$!vm4!s<$!v]4!s<$!vM1!s9$!v=<!|d%eQ1=fifg!/#m$!s3$Q6@fffeO4!sH&fOO1!%IO&!#BK%!':[$!#t-$!/%/&:Q1ZO!#6p%!,oW%eQ14!/$s,ei2J2Hb!wY$Ji2K1!s1%K!/'E%fIO2fdfJO6i2L3_!%NG%Li2M2_!+zw$M!%NM<!xV%i2N3Lp!s}%N!sSEO1E!s1$O!%OM>P3Esn!sM$Pi2Q2Ew!s2$Q!t+ER3Est!s3$R!sSES3Epo!s3$S!sS?2126!v^'T1T!s1$Ti2U1F!s1$Ui2V3H!t}&V!s+$!vX%G!tPC!s+$8!tvEW3Hb!ux%W!syH7!sLH2!tGEX6pre_i!uQ%Xi2Y7pre_ou!w$%Y!s+$1i2Z1!s7%Z!s+$3i2[1s!s1$[o").
Qed.

(** The header's last two writes: [adler] reset, [status := BUSY_STATE]. *)
Lemma dst_rel_hdr_finish : forall s t ts pre_out pre_in a st,
  dst_rel s (RD.setD_ts ts t) pre_out pre_in ->
  dst_rel (DS.set_status (DS.set_strm s (DS.cset_adler (DS.ds_strm s) a)) st)
          (RD.setD_status st (RD.setD_strm (RD.setZ_adler a (RD.d_strm t)) (RD.setD_ts ts t))) pre_out pre_in.
Proof.
  intros s t ts pre_out pre_in a st H. rel_unfold. rt_proj.
  autorewrite with s5f_status s5f_strm s5c_adler.
  and_hyps. and_goal; first [assumption | reflexivity].
Qed.

Lemma dst_rel_last_flush : forall s t pre_out pre_in v, dst_rel s t pre_out pre_in ->
  dst_rel (DS.set_last_flush s v) (RD.setD_lastflush v t) pre_out pre_in.
Proof.
  intros s t pre_out pre_in v H. rel_unfold. rt_proj. autorewrite with s5f_last_flush.
  and_hyps. and_goal; first [assumption | reflexivity].
Qed.

Lemma dst_rel_wrap : forall s t pre_out pre_in v, dst_rel s t pre_out pre_in ->
  dst_rel (DS.set_wrap s v) (RD.setD_wrap v t) pre_out pre_in.
Proof.
  intros s t pre_out pre_in v H. rel_unfold. rt_proj. autorewrite with s5f_wrap.
  and_hyps. and_goal; first [assumption | reflexivity].
Qed.

Lemma pend_zlen : forall s t pre_out pre_in, dst_rel s t pre_out pre_in ->
  RC.zlen (ZBitsOut.bw_out (RT.ts_bw (RD.d_ts t))) = DS.ds_pending s.
Proof.
  intros s t pre_out pre_in H. destruct (dst_rel_bw _ _ _ _ H) as ((_ & Hp & _ & Hsl) & _).
  rewrite <- Hsl. change RC.zlen with (@zlength Z). rewrite arr_slice_length. lia.
Qed.

Lemma flush_sym_next : forall x, DS.ds_sym_next (DL.flush_pending x) = DS.ds_sym_next x.
Proof. intros x. rewrite flush_pending_shape. bw6_fields. reflexivity. Qed.

Lemma fp_ok_bw4 : forall s s', bw4 s s' -> fp_ok s -> fp_ok s'.
Proof.
  intros s s' F Hok. destruct (bw4_proj _ _ F) as (_ & Est & _ & _). destruct F as (_ & L & _ & _).
  unfold fp_ok in *. rewrite Est, L. exact Hok.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The header                                                            *)
(* ------------------------------------------------------------------------- *)

Lemma putShortMSB_strstart_strm : forall s b,
  DS.ds_strstart (DL.putShortMSB s b) = DS.ds_strstart s /\ DS.ds_strm (DL.putShortMSB s b) = DS.ds_strm s.
Proof. ltac2:(KReplay.run1z (kr_t_DZHeader ()) [] "##>9p%1p'2g0;@jS10g004hS11g00\jS12Q10g0;BJS13Q13f1g0;CgS14f0g07;BS15g07HdS16Q!s%$g07<ES17O1!s$%S18O2S19O2g0;DGS1:f0Q!s[$;`S1;Q!s%6!sb+!sj,<O2S1=O2S1>!t_$06_S1?g00BDS1@Q11g04iGS1Af0O1Q1Af2O1O3Q1@g00L3S1Bg00MOS1C!sF%C!sF%O2i201dpB0120Q1!tp$eS1Dg0;F=S1Eg01`3S1Fg01^SS1GQ1F!uw$GUS1H!tC$0S4S1If1O1g00TWS1J!s2%;HgS1KQ19O1O4S1LO2S1Mg07:eS1NQ1JQ1MO1Q15!uc%2S1OO2S1PQ!s}$Q1IQ1PO1!sN$!s-$KQ1=O1S1QO4O2S1RO1Q1DQ1?Q!ur$Q1AQ!tk$!s+%f2!sm+f2!sl$!s,%KQ14f1Q18O2O1!so%SQ!t\&S!t\1TO2S1U!t\-UO1S1V!sQ$U!sr&:f1Q1<O2O1S1W!su%X!su'X!su/O2!wY1Q1Bf0!wJ+S1YO2i211c!wM$1Q12!vx$5BbS1ZQ!ub%1!ub+f0!sq+S1[!st%Q1E!tA&!xF-21z!sw$2!sw%Q1O!sm/Q1Z!vN$!uZ+Vf0Q!u='\!t~4!t0$\!t00!t'+g00NkS1]g02;kS1^!xI$S1_Q1]!t=;f0Q1T!t=+`!t=9`!uG231a!tB$3!uG$D!sJ$P!xw3!uL2^!xH&!t;'!t80Y!u;&!w9&!sc$P!w4,!v{/U!uq9!wo$7>FS1af1!wn1!st$GQ!yx$!~O$!x{+S1b!ug9b!t3;!ub%M!ub6!t/&Q1a!{I%!z1:!u`7M!u`9S!tS?!u[%!tR2S!t9B!v8/!t8,!t~%!t72g00`@!t%+!s_%Af1!vF0!s<%C!s<%g07N4S1c!sW$!sP%2Q1c!sP$!sI%2O4Q1Zg02>dS1df1Q!#4:$eO1g05`dS1f!s:&O6!uv$!s?$;J7S1g!s?-Zg02c3S1hQ1M!w6&1!w6/S1iO2S1jO1g06:?S1k!sO$i!s}+!s@$;KaS1l!s@/a!t?'MG!t</Q1dQ!#5c+_!}r$QO4S1mO2S1nO1Q1f!sG$m!t/+!s;$g!s;/^Q!t}&OO2S1oO1g02f7!s8'!tL&!s=$7Ue!s=/Z!s_$R!#4z&R!u_1pO2S1qO1Q1k!sK$p!tQ+!s;$l!s;/!#7F1!s?%S1r!xF6CQ!s=%!xG&O2e!se1>!sZ9>!sZ1g0;O4f1f0O2g0;PT!s1%O6i241b!yz$4i251s!s1$5o").
Qed.

Lemma hdr_finish : forall s t pre_out pre_in X TS,
  dst_rel s t pre_out pre_in -> DS.ds_sym_next s = 0 -> fp_ok s -> hrel s (RD.d_ts t) X TS 2 ->
  dst_rel (DS.set_status (DS.set_strm X (DS.cset_adler (DS.ds_strm X) DL.adler32_init)) DS.BUSY_STATE)
          (RD.setD_status DS.BUSY_STATE
             (RD.setD_strm (RD.setZ_adler DL.adler32_init (RD.d_strm t)) (RD.setD_ts TS t))) pre_out pre_in
  /\ DS.ds_sym_next (DS.set_status (DS.set_strm X (DS.cset_adler (DS.ds_strm X) DL.adler32_init)) DS.BUSY_STATE) = 0
  /\ room (DS.set_status (DS.set_strm X (DS.cset_adler (DS.ds_strm X) DL.adler32_init)) DS.BUSY_STATE) 2
  /\ fp_ok (DS.set_status (DS.set_strm X (DS.cset_adler (DS.ds_strm X) DL.adler32_init)) DS.BUSY_STATE).
Proof.
  intros s t pre_out pre_in X TS Hrel Hsn Hok (F & T & B & R).
  pose proof (dst_rel_bw4 _ _ _ _ _ _ Hrel Hsn F T B) as H1.
  pose proof (fp_ok_bw4 _ _ F Hok) as Hok1.
  destruct (bw4_proj _ _ F) as (_ & _ & _ & Esn).
  split; [apply dst_rel_hdr_finish; exact H1|].
  unfold room, fp_ok in *. autorewrite with s5f_status s5f_strm s5c_adler.
  split; [rewrite Esn; exact Hsn|]. split; [exact R | exact Hok1].
Qed.

(** The header bytes, before the flush.  S5 computes the header word from its
    own fields, RT from [d_cfg] and [ls_strstart]; [dst_rel] makes them equal,
    and [h + (31 - h mod 31)] is RT's [h + 31 - h mod 31]. *)
Lemma pair_zhdr_st : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> DS.ds_sym_next s = 0 -> room s 8 -> fp_ok s ->
  dst_rel (DSf.zhdr_st s) (RD.zlib_header t) pre_out pre_in
  /\ DS.ds_sym_next (DSf.zhdr_st s) = 0 /\ room (DSf.zhdr_st s) 2 /\ fp_ok (DSf.zhdr_st s).
Proof.
  intros s t pre_out pre_in Hrel Hsn Hroom Hok.
  pose proof Hrel as (Hg & Hlz & Hbw & _ & _ & Hst).
  destruct Hg as (Glv & Gst & Gwb & _).
  destruct Hlz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Lss & _).
  destruct Hst as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sad & _).
  destruct Hroom as (Hpo & Hr).
  unfold DSf.zhdr_st, RD.zlib_header. cbv zeta.
  rewrite <- Glv, <- Gst, <- Gwb, <- Lss, Sad.
  match goal with |- context [DL.putShortMSB s ?h] =>
    match goal with |- context [RD.putShortMSB ?h' (RD.d_ts t)] =>
      assert (Eh : h' = h) by (rewrite <- Z.add_sub_assoc; reflexivity); rewrite Eh; clear Eh end end.
  match goal with |- context [DL.putShortMSB s ?h] => set (h5 := h) end.
  clearbody h5.
  destruct (putShortMSB_strstart_strm s h5) as (Ess & Est). rewrite Ess, Est.
  match goal with |- context [RD.setD_status ?x _] => change x with DS.BUSY_STATE end.
  match goal with |- context [RD.setZ_adler ?a _] => change a with DL.adler32_init end.
  destruct (negb (DS.ds_strstart s =? 0)); cbv beta iota;
    (eapply hdr_finish; [exact Hrel | exact Hsn | exact Hok |]).
  - apply hrel_putShortMSB; [lia| |reflexivity|reflexivity].
    apply hrel_putShortMSB; [lia| |apply u8_shiftr8_wrap32|apply u8_land_wrap32].
    apply hrel_putShortMSB; [lia| |reflexivity|reflexivity].
    apply hrel_start; [exact Hbw|]. split; [exact Hpo | lia].
  - apply hrel_putShortMSB; [lia| |reflexivity|reflexivity].
    apply hrel_start; [exact Hbw|]. split; [exact Hpo | lia].
Qed.

(** The pair: S5's [deflate_zlib_header] against RT's [zlib_header], the
    flush and the pending test [deflate_body] runs after it. *)
Theorem pair_zlib_header : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> DS.ds_sym_next s = 0 -> room s 8 -> fp_ok s ->
  let t2 := RD.flush_pending (RD.zlib_header t) in
  let nz := negb (RC.zlen (ZBitsOut.bw_out (RT.ts_bw (RD.d_ts t2))) =? 0) in
  dst_rel (fst (DZ.deflate_zlib_header s)) (if nz then RD.setD_lastflush (-1) t2 else t2) pre_out pre_in
  /\ snd (DZ.deflate_zlib_header s) = (if nz then Some Z_OK else None)
  /\ DS.ds_sym_next (fst (DZ.deflate_zlib_header s)) = 0.
Proof.
  intros s t pre_out pre_in Hrel Hsn Hroom Hok. cbv zeta.
  destruct (pair_zhdr_st s t pre_out pre_in Hrel Hsn Hroom Hok) as (H1 & Hsn1 & Hr1 & Hok1).
  pose proof (dst_flush_pending _ _ _ _ H1 Hsn1 (or_intror Hr1) Hok1) as H2.
  pose proof (flush_sym_next (DSf.zhdr_st s)) as Hsn2. rewrite Hsn1 in Hsn2.
  rewrite DSf.deflate_zlib_header_eq. cbv zeta.
  revert H2 Hsn2.
  generalize (DL.flush_pending (DSf.zhdr_st s)) as s2.
  generalize (RD.flush_pending (RD.zlib_header t)) as t2.
  intros t2 s2 H2 Hsn2.
  rewrite (pend_zlen _ _ _ _ H2).
  destruct (negb (DS.ds_pending s2 =? 0)); cbn [fst snd].
  - split; [apply dst_rel_last_flush; exact H2|]. split; [reflexivity|].
    autorewrite with s5f_last_flush. exact Hsn2.
  - split; [exact H2|]. split; [reflexivity | exact Hsn2].
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  The trailer                                                           *)
(* ------------------------------------------------------------------------- *)

Theorem pair_deflate_trailer : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> DS.ds_sym_next s = 0 -> room s 10 -> fp_ok s ->
  exists t', RD.deflate_trailer t = RD.DfRet (snd (DZ.deflate_trailer s)) t'
    /\ dst_rel (fst (DZ.deflate_trailer s)) t' pre_out pre_in
    /\ DS.ds_sym_next (fst (DZ.deflate_trailer s)) = 0.
Proof.
  intros s t pre_out pre_in Hrel Hsn Hroom Hok.
  rewrite DSf.deflate_trailer_eq. unfold RD.deflate_trailer. cbv zeta.
  match goal with |- context [RD.flush_pending (RD.setD_ts ?X t)] =>
    assert (HR : hrel s (RD.d_ts t) (DSf.trailer_st s) X 2);
    [| revert HR; generalize X as TS; intros TS HR] end.
  { pose proof Hrel as (Hg & _ & Hbw & _ & _ & Hst).
    destruct Hg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gwr & _).
    destruct Hst as (_ & _ & _ & _ & _ & _ & _ & _ & Sti & _ & Sad & _).
    destruct Hroom as (Hpo & Hr).
    unfold DSf.trailer_st. cbv zeta. rewrite <- Gwr, Sad, Sti.
    destruct (DS.ds_wrap s =? 2); cbv beta iota.
    - do 8 (apply hrel_put_byte; [lia| |apply u8_land255]).
      apply hrel_start; [exact Hbw|]. split; [exact Hpo | lia].
    - apply hrel_putShortMSB; [lia| |reflexivity|reflexivity].
      apply hrel_putShortMSB; [lia| |apply u8_shiftr8_wrap32|apply u8_land_wrap32].
      apply hrel_start; [exact Hbw|]. split; [exact Hpo | lia]. }
  destruct HR as (F & T & B & R).
  pose proof (dst_rel_bw4 _ _ _ _ _ _ Hrel Hsn F T B) as H1.
  destruct (bw4_proj _ _ F) as (_ & _ & _ & Esn1).
  pose proof (fp_ok_bw4 _ _ F Hok) as Hok1.
  assert (Hsn1 : DS.ds_sym_next (DSf.trailer_st s) = 0) by (rewrite Esn1; exact Hsn).
  pose proof (dst_flush_pending _ _ _ _ H1 Hsn1 (or_intror R) Hok1) as H2.
  pose proof (flush_sym_next (DSf.trailer_st s)) as Hsn2. rewrite Hsn1 in Hsn2.
  revert H2 Hsn2.
  generalize (DL.flush_pending (DSf.trailer_st s)) as s2.
  generalize (RD.flush_pending (RD.setD_ts TS t)) as t2.
  intros t2 s2 H2 Hsn2.
  assert (Ew : DS.ds_wrap s2 = RD.d_wrap t2)
    by (destruct H2 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gw & _) & _);
        exact Gw).
  rewrite <- Ew.
  destruct (0 <? DS.ds_wrap s2); cbn [fst snd].
  - exists (RD.setD_wrap (- DS.ds_wrap s2) t2).
    pose proof (dst_rel_wrap _ _ _ _ (- DS.ds_wrap s2) H2) as H3.
    split; [|split; [exact H3 | autorewrite with s5f_wrap; exact Hsn2]].
    rewrite (pend_zlen _ _ _ _ H3).
    destruct (negb (DS.ds_pending (DS.set_wrap s2 (- DS.ds_wrap s2)) =? 0)); reflexivity.
  - exists t2. split; [|split; [exact H2 | exact Hsn2]].
    rewrite (pend_zlen _ _ _ _ H2). destruct (negb (DS.ds_pending s2 =? 0)); reflexivity.
Qed.

Print Assumptions pair_zlib_header.
Print Assumptions pair_deflate_trailer.
