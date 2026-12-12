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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel Deflate DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Segs6p TrInit6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import ZdRepP ZdFrameP ZdInitCellP ZdInitRstP ZdInitRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require ZdInitRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import ZdInitRstHzP ZdInitRawHzP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require PSpFrame.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdInitRepHzP () := KReplay.lz_vm "##SFI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3!ty25Logic2eq00!u;<3nat00C!sE;6lengthK!se@2!sEA1!t+<3appC;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DP2Zd;ZdInitCellP2sl!t9,5Lists7ListDef6firstnK!x:A!tx3!v_%6eq_ind!v{84True!v}4!sB%5False!xl/!s_4!t?99!s_$_ind!t~B2K!x_;1!x_<6option!u&/!zS4Z00C9!w]U3Lib4Step8rw_cellsC:!xK]5DPImg5psegs!y;b<!y;%RawHzP8zs_st_hzC56Stdlib6ZArith6BinInt1Z2lt!}h>Z01!s`<6modulo!sd@2!tF>e!sB<3add!sC=pow!zA83and!x:]5Cells8!x8$_at!sm[3Mem5wr_at!vV=of_n!t0]!tw%:!tw%size!yFjstHzP9zsrepI_hz!s|jepHzP<!zD%fields!t#o9zs!s|&K!y$<1!#9DF1I!wT`4cell00K!skf1C!#<Q?7Z_to_bv!#;D9x!tSi2!wkb:!wk+P!|`$_rw8!sym5st_C8K!#8CB1I4!}8&9micromega:ZM!s1';!}M%!tX$00K!sR56VarMap1t!sp8!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eK!#=14!#;m,uni!t\?4ki!{u%!tXK!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#@93!sF31!t@A=!t@0C!y7<4find!{bb8ZdFrameP9wr_at_sub!t?6;ZifyClasses7rew_iff!sMB5mkrel!#Bv77iff_sym!#:e24Znat5Nat2Z7inj!t3$!sI=9is_nonneg!#;U;>pow_po!sND:pow!sJ'!uL59SatDivModCZ_mod!sP&!s,&!~<@2!{ME!sIF3!#Eu9x01!xl`Sp8PSp!xm$5zjunk!#7At4!#7Aq4!w5@3!#6,E!#8'D!wXF7!#4JH!#4qI5!u,F5".
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** a junk C4: four bytes read as one little-endian word (PSpFrame.junk8_C8's 4-byte twin) *)
Lemma junk4_C4 : forall bs : list byte, length bs = 4%nat -> cells_bytes [C4 (Z_to_bv 64 (PSpFrame.zjunk bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. unfold le4. rewrite app_nil_r.
  assert (R : 0 <= PSpFrame.zjunk bs < 2^64).
  { unfold PSpFrame.zjunk. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd.ZdInitCellP.bytes_le_to_Z_nonneg bs) as N. rewrite bytes_le_to_Z_le_val in *.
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
Proof. ltac2:(KReplay.run1z (kr_t_ZdInitRepHzP ()) [] "#,JEp%1p%2p%3p%4p%5p%6p'2g0000S10g000Pg0013g001QS11Q!s%$g0026O1!s$'S12O1S13Q!sN$2[S14g0035S15g003TS16Q12f1O2g0044S17Q!s%~!s%~!s%%g004SS18!uu,9!s1,:!s1,;!s1,<!vK,!s9'=!s95>!s1,?!s1,@!sO5A!s93!sI5BO3Q10Q12Q14Q15Q!wI%0O2Q!sA%4!ws%52S1CQ12g005OS1Df1Q18Q1:O3Q!s>$Q!s9%:Q19!s92;!s95<!s_5=!s95>!s_5?!s95@!s_$f3O!s$2Q!t}'6]S1E!sV$Af1!sP'i201LpB1120f!up0g007<Q!zf%FO2S1G!u~$g007\S1H!sN$G!s+$5p-0f0g0088g008TS1Ii211nn011210002001!|-%Ji221epB0122g0091S1KQ1Bf0O6Q1Ig009MS1L!w2%!uS+Q1F!w%4!s:$!w&2!s:$;!s:6<!sb6=!s:6>!sb6?!s:6!w0AQ!w''Q1F!sL'f0O2i231HpB2123!uw$!z%%3!w:29lS1M!~Z$f0O3S1N!z>+!zY3Q!sN%3!sN%O!zf0!t~-!sK$4f1O3S1P!vf6P!vf6P!vf6P!vf6P!vf6P!vf6P!vf6P!vf+8!vfDP!sL'!zg&1!u~62!w5$S1Q!v#+H!vI4!sI&RO2!zw-Q1IQ1J!zk1121S1S!zf%Q!za/Q!z\6!w$%!t&&T!w%6T!w%6T!w%6T!w%6T!w%6T!w%6T!w%6T!w%NT!sL'f0O2!zdA!uh&6Q1NO3S1U!z`C8Q1OO3S1V!za@9!xU$S1W!v_6W!v_6W!v_6W!v_6W!v_6W!v_6W!v_6W!v_+=!v_DW!sL'!zb>7Q1QO3S1X!zb=8Q1RO3S1Y!zb5S!zb6Z!zbO9!xU$S1[!w%6[!w%6[!w%6[!w%6[!w%6[!w%6[!w%6[!w%N[!sL'!zbL;Q1UO3S1\!zbC=Q1VO3S1]!zb@>!xU$S1^!v_6^!v_6^!v_6^!v_6^!v_6^!v_6^!v_6^!v_+B!v_D^!sL'!zb><Q1XO3S1_!zb==Q1YO3S1`!zb5Z!zb6a!zbO>!xU$S1b!w%6b!w%6b!w%6b!w%6b!w%6b!w%6b!w%6b!w%Nb!sL'!zbL@Q1\O3S1c!zbCBQ1]O3S1d!zb@C!xU$S1e!v_6e!v_6e!v_6e!v_6e!v_6e!v_6e!v_6e!v_+G!v_De!sL'!zb>AQ1_O3S1f!zb=BQ1`O3S1g!zb5a!zb6h!zbOC!xU$S1i!w%6i!w%6i!w%6i!w%6i!w%6i!w%6i!w%6i!w%Ni!sL'!zbLEQ1cO3S1j!zbCGQ1dO3S1k!zb@H!xU$S1l!v_6l!v_6l!v_6l!v_6l!v_6l!v_6l!v_6l!v_+L!v_Dl!sL'!zb>FQ1fO3S1m!zb=GQ1gO3S1n!zb5h!zb6o!zbOH!xU$S1p!w%6p!w%6p!w%6p!w%6p!w%6p!w%6p!w%6p!w%Np!sL'!zbLJQ1jO3S1q!zbCLQ1kO3S1r!zb@M!xU$S1s!v_6s!v_6s!v_6s!v_6s!v_6s!v_6s!v_6s!v_+Q!v_Ds!sL'!zb>KQ1mO3S1t!zb=LQ1nO3S1u!zb5o!zb6v!zbOM!xU$S1w!w%6w!w%6w!w%6w!w%6w!w%6w!w%6w!w%6w!w%Nw!sL'!zbLOQ1qO3S1x!zbCQQ1rO3S1y!zb@R!xU$S1z!v_6z!v_6z!v_6z!v_6z!v_6z!v_6z!v_6z!v_+V!v_Dz!sL'!zb>PQ1tO3S1{!zb=QQ1uO3S1|!zb5v!zb6}!zbOR!xU$S1~!w%6~!w%6~!w%6~!w%6~!w%6~!w%6~!w%6~!w%N~!sL'!zbLTQ1xO3S20!zbCVQ1yO3S21!zb@W!xU$S22!v_522!v_522!v_522!v_522!v_522!v_522!v_522!v_+[!v_C22!sL'!zb>UQ1{O3S23!zb=VQ1|O3S24!zb5}!zb525!zbOW!xU$S26!w%66!w%66!w%66!w%66!w%66!w%66!w%66!w%N6!sL'!zbLYQ20O3S27!zbC[Q21O3S28!zb@\!xU$S29!v_69!v_69!v_69!v_69!v_69!v_69!v_69!v_+`!v_D9!sL'!zb>ZQ23O3S2:!zb=[Q24O3S2;!zb425!zb6<!zbO\!xU$S2=!w%6=!w%6=!w%6=!w%6=!w%6=!w%6=!w%6=!w%N=!sL'!zbL^Q27O3S2>!zbC`Q28O3S2?!zb@a!xU$S2@!v_6@!v_6@!v_6@!v_6@!v_6@!v_6@!v_6@!v_+e!v_D@!sL'!zb>_Q2:O3S2A!zb=`Q2;O3S2B!zb5<!zb6C!zbOa!xU$S2D!w%6D!w%6D!w%6D!w%6D!w%6D!w%6D!w%6D!w%ND!sL'!zbLcQ2>O3S2E!zbCeQ2?O3S2F!zb@f!xU$S2G!v_6G!v_6G!v_6G!v_6G!v_6G!v_6G!v_6G!v_+j!v_DG!sL'!zb>dQ2AO3S2H!zb=eQ2BO3S2I!zb5C!zb6J!zbOf!xU$S2K!w%6K!w%6K!w%6K!w%6K!w%6K!w%6K!w%6K!w%NK!sL'!zbLhQ2EO3S2L!zbCjQ2FO3S2M!zb@k!xU$S2N!v_6N!v_6N!v_6N!v_6N!v_6N!v_6N!v_6N!v_+o!v_DN!sL'!zb>iQ2HO3S2O!zb=jQ2IO3S2P!zb5!#{R52Q!zbOk!xU$S2R!w%6R!w%6R!w%6R!w%6R!w%6R!w%6R!w%6R!w%NR!sL'!zbLmQ2LO3S2S!zbCoQ2MO3S2T!zb@p!xU$S2U!v_6U!v_6U!v_6U!v_6U!v_6U!v_6U!v_6U!v_+t!v_DU!sL'!zb>nQ2OO3S2V!zb=oQ2PO3S2W!zb5Q!zb01!zb$X!zbOp!xU$S2Y!w%6Y!w%6Y!w%6Y!w%6Y!w%6Y!w%6Y!w%6Y!w%NY!sL'!zbLrQ2SO3S2Z!zbCtQ2TO3S2[!zb@u!xU$S2\!v_6\!v_6\!v_6\!v_6\!v_6\!v_6\!v_6\!v_+y!v_D\!sL'!zb>sQ2VO3S2]!zb=tQ2WO3S2^!zb5X!zb6_!zbOu!xU$S2`!w%6`!w%6`!w%6`!w%6`!w%6`!w%6`!w%6`!w%N`!sL'!zbLwQ2ZO3S2a!zbCyQ2[O3S2b!zb@z!xU$S2c!v_6c!v_6c!v_6c!v_6c!v_6c!v_6c!v_6c!v_+~!v_Dc!sL'!zb>xQ2]O3S2d!zb=yQ2^O3S2e!zb5_!zb6f!zbOz!xU$S2g!w%6g!w%6g!w%6g!w%6g!w%6g!w%6g!w%6g!w%Ng!sL'!zbL|Q2aO3S2h!zbC~Q2bO3S2i!zb?p+01@!xX$S2j!vb6j!vb6j!vb6j!vb6j!vb6j!vb6j!vb6j!vb'p+01D!veDj!sO-!zk>}Q2dO3S2k!zk=~Q2eO3S2l!zk5f!zk6m!zkN!w2&gO3S2n!w26n!w26n!w26n!w26n!w26n!w26n!w26n!w2Qn!sO-!ztKp+01BQ2hO3S2o!zwB!t'$Q2iO3S2p!zzCE!xj$S2q!vn6q!vn6q!vn6q!vn6q!vn6q!vn6q!vn6q!vn/I!vnDq!sO-!zz=p+01CQ2kO3S2r!z}<!vZ&lO3S2s!{$5m!{$6t!{$RE!xp$S2u!w86u!w86u!w86u!w86u!w86u!w86u!w86u!w8Qu!sO-!{$OGQ2oO3S2v!{$FIQ2pO3S2w!{$CJ!xp$S2x!vn6x!vn6x!vn6x!vn6x!vn6x!vn6x!vn6x!vn/N!vnDx!sO-!{$AHQ2rO3S2y!{$@IQ2sO3S2z!{$5t!{$6{!{$RJ!xp$S2|!w86|!w86|!w86|!w86|!w86|!w86|!w86|!w8Q|!sO-!{$OLQ2vO3S2}!{$FNQ2wO3S2~!{$CO!xp$S30!vn530!vn530!vn530!vn530!vn530!vn530!vn530!vn/S!vnC30!sO-!{$AMQ2yO3S31!{$@NQ2zO3S32!{$5{!{$533!{$RO!xp$S34!w864!w864!w864!w864!w864!w864!w864!w8Q4!sO-!{$OQQ2}O3S35!{$FSQ2~O3S36!{$CT!xp$S37!vn67!vn67!vn67!vn67!vn67!vn67!vn67!vn/X!vnD7!sO-!{$ARQ31O3S38!{$@SQ32O3S39!{$433!{$6:!{$RT!xp$S3;!w86;!w86;!w86;!w86;!w86;!w86;!w86;!w8Q;!sO-!{$OVQ35O3S3<!{$FXQ36O3S3=!{$CY!xp$S3>!vn6>!vn6>!vn6>!vn6>!vn6>!vn6>!vn6>!vn/]!vnD>!sO-!{$AWQ38O3S3?!{$@XQ39O3S3@!{$5:!{$6A!{$RY!xp$S3B!w86B!w86B!w86B!w86B!w86B!w86B!w86B!w8QB!sO-!{$O[Q3<O3S3C!{$F]Q3=O3S3D!{$C^!xp$S3E!vn6E!vn6E!vn6E!vn6E!vn6E!vn6E!vn6E!vn/b!vnDE!sO-!{$A\Q3?O3S3F!{$@]Q3@O3S3G!{$5A!{$6H!{$R^!xp$S3I!w86I!w86I!w86I!w86I!w86I!w86I!w86I!w8QI!sO-!{$O`Q3CO3S3J!{$FbQ3DO3S3K!{$Cc!xp$S3L!vn6L!vn6L!vn6L!vn6L!vn6L!vn6L!vn6L!vn/g!vnDL!sO-!{$AaQ3FO3S3M!{$@bQ3GO3S3N!{$5H!{$6O!{$Rc!xp$S3!$~W53!$~W53!$~W53!$~W53!$~W53!$~W53!$~W53P!w8QP!sO-!{$OeQ3JO3S3Q!{$FgQ3KO3S3R!{$Ch!xp$S3S!vn6S!vn6S!vn6S!vn6S!vn6S!vn6S!vn6S!vn/l!vnDS!sO-!{$AfQ3MO3S3T!{$@gQ3NO3S3U!{$5O!{$6V!{$Rh!xp$S3!$~u53!$~u53!$~u53!$~u53!$~u53!$~u53!$~u53W!w8QW!sO-!{$OjQ3QO3S3X!{$FlQ3RO3S3Y!{$Cm!xp$S3Z!vn6Z!vn6Z!vn6Z!vn6Z!vn6Z!vn6Z!vn6Z!vn-21!vnDZ!sO-!{$AkQ3TO3S3[!{$@lQ3UO3S3\!{$5V!{$6]!{$Rm!xp$S3!%#;53!%#;53!%#;53!%#;53!%#;53!%#;53!%#;53^!w8Q^!sO-!{$OoQ3XO3S3_!{$E21Q3YO3S3`!{$B22!xp$S3a!vn6a!vn6a!vn6a!vn6a!vn6a!vn6a!vn6a!vn/6!vnDa!sO-!{$@20Q3[O3S3b!{$?21Q3\O3S3c!{$5]!{$6d!{$Q22!xp$S3!%#Y53!%#Y53!%#Y53!%#Y53!%#Y53!%#Y53!%#Y53e!w8Qe!sO-!{$N24Q3_O3S3f!{$F6Q3`O3S3g!{$C7!xp$S3h!vn6h!vn6h!vn6h!vn6h!vn6h!vn6h!vn6h!vn/;!vnDh!sO-!{$A5Q3bO3S3i!{$@6Q3cO3S3j!{$5d!{$6k!{$R7!xp$S3!%#w53!%#w53!%#w53!%#w53!%#w53!%#w53!%#w53l!w8Ql!sO-!{$O9Q3fO3S3m!{$F;Q3gO3S3n!{$C<!xp$S3o!vn6o!vn6o!vn6o!vn6o!vn6o!vn6o!vn6o!vn/@!vnDo!sO-!{$A:Q3iO3S3p!{$@;Q3jO3S3q!{$5k!{$6r!{$R<!xp$S3!%$=53!%$=53!%$=53!%$=53!%$=53!%$=53!%$=53s!w8Qs!sO-!{$O>Q3mO3S3t!{$F@Q3nO3S3u!{$C!xp%S3v!vn6v!vn6v!vn6v!vn6v!vn6v!vn6v!vn6v!vn/E!vnDv!sO-!{$A?Q3pO3S3w!{$@@Q3qO3S3x!{$5r!{$6y!{$R!xp%S3!%$[53!%$[53!%$[53!%$[53!%$[53!%$[53!%$[53z!w8Qz!sO-!{$OCQ3tO3S3{!{$FEQ3uO3S3|!{$CF!xp$S3}!vn6}!vn6}!vn6}!vn6}!vn6}!vn6}!vn6}!vn/J!vnD}!sO-!{$ADQ3wO3S3~!{$@EQ3xO3S40!{$5y!{$541!{$RF!xp$S4!%$y54!%$y54!%$y54!%$y54!%$y54!%$y54!%$y542!w8P42!sO-!{$OHQ3{O3S43!{$FJQ3|O3S44!{$CK!xp$S45!vn65!vn65!vn65!vn65!vn65!vn65!vn65!vn/O!vnD5!sO-!{$AIQ3~O3S46!{$@JQ40O3S47!{$441!{$68!{$RK!xp$S4!%%?54!%%?54!%%?54!%%?54!%%?54!%%?54!%%?549!w8Q9!sO-!{$OMQ43O3S4:!{$FOQ44O3S4;!{$CP!xp$S4<!vn6<!vn6<!vn6<!vn6<!vn6<!vn6<!vn6<!vn/T!vnD<!sO-!{$ANQ46O3S4=!{$@OQ47O3S4>!{$58!{$6?!{$RP!xp$S4!%%]54@!w86!%%]54!%%]54!%%]54!%%]54!%%]54@!w8Q@!sO-!{$ORQ4:O3S4A!{$FTQ4;O3S4B!{$CU!xp$S4C!vn6C!vn6C!vn6C!vn6C!vn6C!vn6C!vn6C!vn/Y!vnDC!sO-!{$ASQ4=O3S4D!{$@TQ4>O3S4E!{$5?!{$6F!{$RU!xp$S4!%%{54!%%{54!%%{54!%%{54!%%{54!%%{54!%%{54G!w8QG!sO-!{$OWQ4AO3S4H!{$FYQ4BO3S4I!{$CZ!xp$S4J!vn6J!vn6J!vn6J!vn6J!vn6J!vn6J!vn6J!vn/^!vnDJ!sO-!{$AXQ4DO3S4K!{$@YQ4EO3S4L!{$5F!{$6M!{$RZ!xp$S4!%&A54!%&A54!%&A54!%&A54!%&A54!%&A54!%&A54N!w8QN!sO-!{$O\Q4HO3S4O!{$F^Q4IO3S4P!{$C_!xp$S4Q!vn6Q!vn6Q!vn6Q!vn6Q!vn6Q!vn6Q!vn6Q!vn/c!vnDQ!sO-!{$A]Q4KO3S4R!{$@^Q4LO3S4S!{$5M!{$6T!{$R_!xp$S4!%&_54!%&_54!%&_54!%&_54!%&_54!%&_54!%&_54U!w8QU!sO-!{$OaQ4OO3S4V!{$FcQ4PO3S4W!{$Cd!xp$S4X!vn6X!vn6X!vn6X!vn6X!vn6X!vn6X!vn6X!vn/h!vnDX!sO-!{$AbQ4RO3S4Y!{$@cQ4SO3S4Z!{$5T!{$6[!{$Rd!xp$S4!%&}54!%&}54!%&}54!%&}54!%&}54!%&}54!%&}54\!w8Q\!sO-!{$OfQ4VO3S4]!{$FhQ4WO3S4^!{$Ci!xp$S4_!vn6_!vn6_!vn6_!vn6_!vn6_!vn6_!vn6_!vn/m!vnD_!sO-!{$AgQ4YO3S4`!{$@hQ4ZO3S4a!{$5[!{$6b!{$Ri!xp$S4!%'C54!%'C54!%'C54!%'C54!%'C54!%'C54!%'C54c!w8Qc!sO-!{$OkQ4]O3S4d!{$FmQ4^O3S4e!{$Cn!xp$S4f!vn6f!vn6f!vn6f!vn6f!vn6f!vn6f!vn6f!vn-32!vnDf!sO-!{$AlQ4`O3S4g!{$@mQ4aO3S4h!{$5b!{$6i!{$Rn!xp$S4!%'^54!%'^54!%'^54!%'^54!%'^54!%'^54!%'^54j!w8Qj!sO-!{$N30Q4dO3S4k!{$E32Q4eO3S4l!{$B33!xp$S4m!vn6m!vn6m!vn6m!vn6m!vn6m!vn6m!vn6m!vn/7!vnDm!sO-!{$@31Q4gO3S4n!{$?32Q4hO3S4o!{$5i!{$6p!{$Q33!xp$S4!%'d54!%'d54!%'d54!%'d54!%'d54!%'d54!%'d54q!w8Qq!sO-!{$O5Q4kO3S4r!{$F7Q4lO3S4s!{$C8!xp$S4t!vn6t!vn6t!vn6t!vn6t!vn6t!vn6t!vn6t!vn/<!vnDt!sO-!{$A6Q4nO3S4u!{$@7Q4oO3S4v!{$5p!{$6w!{$R8!xp$S4!%'d54!%'d54!%'d54!%'d54!%'d54!%'d54!%'d54x!w8Qx!sO-!{$O:Q4rO3S4y!{$F<Q4sO3S4z!{$C=!xp$S4{!vn6{!vn6{!vn6{!vn6{!vn6{!vn6{!vn6{!vn/A!vnD{!sO-!{$A;Q4uO3S4|!{$@<Q4vO3S4}!{$5w!{$6~!{$R=!xp$S5!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55!%'d550!w8P50!sO-!{$O?Q4yO3S51!{$FAQ4zO3S52!{$CB!xp$S53!vn63!vn63!vn63!vn63!vn63!vn63!vn63!vn/F!vnD3!sO-!{$A@Q4|O3S54!{$@AQ4}O3S55!{$5~!{$556!{$RB!xp$S5!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55!%'d557!w8Q7!sO-!{$ODQ51O3S58!{$FFQ52O3S59!{$CG!xp$S5:!vn6:!vn6:!vn6:!vn6:!vn6:!vn6:!vn6:!vn/K!vnD!sO/!{$AEQ54O3S5;!{$@FQ55O3S5<!{$456!{$6=!{$RG!xp$S5!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55>!w8Q>!sO-!{$OIQ58O3S5?!{$FKQ59O3S5@!{$CL!xp$S5A!vn6A!vn6A!vn6A!vn6A!vn6A!vn6A!vn6A!vn/P!vnDA!sO-!{$AJQ5;O3S5B!{$@KQ5<O3S5C!{$5=!{$6D!{$RL!xp$S5!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55E!w8QE!sO-!{$ONQ5?O3S5F!{$FPQ5@O3S5G!{$CQ!xp$S5H!vn6H!vn6H!vn6H!vn6H!vn6H!vn6H!vn6H!vn/U!vnDH!sO-!{$AOQ5BO3S5I!{$@PQ5CO3S5J!{$5D!{$6K!{$RQ!xp$S5!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55L!w8QL!sO-!{$OSQ5FO3S5M!{$FUQ5GO3S5N!{$CV!xp$S5O!vn6O!vn6O!vn6O!vn6O!vn6O!vn6O!vn6O!vn/Z!vnDO!sO-!{$ATQ5IO3S5P!{$@UQ5JO3S5Q!{$5K!{$6R!{$RV!xp$S5!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55S!w8QS!sO-!{$OXQ5MO3S5T!{$FZQ5NO3S5U!{$C[!xp$S5V!vn6V!vn6V!vn6V!vn6V!vn6V!vn6V!vn6V!vn/_!vnDV!sO-!{$AYQ5PO3S5W!{$@ZQ5QO3S5X!{$5R!{$6Y!{$R[!xp$S5!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55Z!w8QZ!sO-!{$O]Q5TO3S5[!{$F_Q5UO3S5\!{$C`!xp$S5]!vn6]!vn6]!vn6]!vn6]!vn6]!vn6]!vn6]!vn/d!vnD]!sO-!{$A^Q5WO3S5^!{$@_Q5XO3S5_!{$5Y!{$6`!{$R`!xp$S5!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55a!w8Qa!sO-!{$ObQ5[O3S5b!{$FdQ5\O3S5c!{$Ce!xp$S5d!vn6d!vn6d!vn6d!vn6d!vn6d!vn6d!vn6d!vn/i!vnDd!sO-!{$AcQ5^O3S5e!{$@dQ5_O3S5f!{$5`!{$6g!{$Re!xp$S5!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55h!w8Qh!sO-!{$OgQ5bO3S5i!{$FiQ5cO3S5j!{$Cj!xp$S5k!vn6k!vn6k!vn6k!vn6k!vn6k!vn6k!vn6k!vn/n!vnDk!sO-!{$AhQ5eO3S5l!{$@iQ5fO3S5m!{$5g!{$6n!{$Rj!xp$S5!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55o!w8Qo!sO-!{$OlQ5iO3S5p!{$FnQ5jO3S5q!{$Co!xp$S5r!vn6r!vn6r!vn6r!vn6r!vn6r!vn6r!vn6r!vn-43!vnDr!sO-!{$AmQ5lO3S5s!{$@nQ5mO3S5t!{$5n!{$6u!{$Ro!xp$S5!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55v!w8Qv!sO-!{$N41Q5pO3S5w!{$E43Q5qO3S5x!{$B44!xp$S5y!vn6y!vn6y!vn6y!vn6y!vn6y!vn6y!vn6y!vn/!'W#C5y!sO-!{$@42Q5sO3S5z!{$?43Q5tO3S5{!{$5u!{$6|!{$Q44!xp$S5!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55!%'d55}!w8Q}!sO-!{$O6Q5wO3S5~!{$F8Q5xO3S60!{$C9!xp$S6!'jl4Q6!'jm4!s:$;!s:6<!sb6=!s:6>!sb6?!s:6!vn,!'WEC61!sO-!{$A7Q5zO3S62!{$@8Q5{O3S63!{$5|!{$564!{$R9!xp$S6!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56!%'d565!w8Q5!sO-!{$O;Q5~O3S66!{$F=Q60O3S67!{$C>!xp$S68!vn68!vn68!vn68!vn68!vn68!vn68!vn68!vn/!'WcC68!sO-!{$A<Q62O3S69!{$@=Q63O3S6:!{$464!{$6;!{$R>!xp$S6!%'d56<!w86!%'d56!%'d56!%'d56!%'d56!%'d56<!w8Q<!sO-!{$O@Q66O3S6=!{$FBQ67O3S6>!{$CC!xp$S6?!vn6?!vn6?!vn6?!vn6?!vn6?!vn6?!vn6?!vn/!'X%C6?!sO-!{$AAQ69O3S6@!{$@BQ6:O3S6A!{$5;!{$6B!{$RC!xp$S6!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56C!w8QC!sO-!{$OEQ6=O3S6D!{$FGQ6>O3S6E!{$CH!xp$S6!'~o56!'~o56!'~o56!'~o56!'~o56!'~o56!'~o56F!vn/!'XGC6F!sO-!{$AFQ6@O3S6G!{$@GQ6AO3S6H!{$5B!{$6I!{$RH!xp$S6!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56J!w8QJ!sO-!{$OJQ6DO3S6K!{$FLQ6EO3S6L!{$CM!xp$S6M!vn6M!vn6M!vn6M!vn6M!vn6M!vn6M!vn6M!vn/!'XeC6M!sO-!{$AKQ6GO3S6N!{$@LQ6HO3S6O!{$5I!{$6P!{$RM!xp$S6!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56Q!w8QQ!sO-!{$OOQ6KO3S6R!{$FQQ6LO3S6S!{$CR!xp$S6!+/056!+/056!+/056!+/056!+/056!+/056!+/056T!vn/!'Y'C6T!sO-!{$APQ6NO3S6U!{$@QQ6OO3S6V!{$5P!{$6W!{$RR!xp$S6!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56X!w8QX!sO-!{$OTQ6RO3S6Y!{$FVQ6SO3S6Z!{$CW!xp$S6!+/N56!+/N56!+/N56!+/N56!+/N56!+/N56!+/N56[!vn/!'YIC6[!sO-!{$AUQ6UO3S6\!{$@VQ6VO3S6]!{$5W!{$6^!{$RW!xp$S6!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56_!w8Q_!sO-!{$OYQ6YO3S6`!{$F[Q6ZO3S6a!{$C\!xp$S6!+/l56!+/l56!+/l56!+/l56!+/l56!+/l56!+/l56b!vn/!'YgC6b!sO-!{$AZQ6\O3S6c!{$@[Q6]O3S6d!{$5^!{$6e!{$R\!xp$S6!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56f!w8Qf!sO-!{$O^Q6`O3S6g!{$F`Q6aO3S6h!{$Ca!xp$S6!+0256!+0256!+0256!+0256!+0256!+0256!+0256i!vn/!'Z,C6i!sO-!{$A_Q6cO3S6j!{$@`Q6dO3S6k!{$5e!{$6l!{$Ra!xp$S6!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56m!w8Qm!sO-!{$OcQ6gO3S6n!{$FeQ6hO3S6o!{$Cf!xp$S6!+0P56!+0P56!+0P56!+0P56!+0P56!+0P56!+0P56p!vn/!'ZKC6p!sO-!{$AdQ6jO3S6q!{$@eQ6kO3S6r!{$5l!{$6s!{$Rf!xp$S6!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56!%'d56t!w8Qt!sO-!{$OhQ6nO3S6u!{$FjQ6oO3!z}Ck!xm$S6!$'%56!$'%56!$'%56!$'%56!$'%56!$'%56!$'%56!$'%/!'ZfC6v!sO-!z}AiQ6qO3!zz@jQ6rO!#w146s!zw4!ztRk!xd$S6!+4t56!+4t56!+4t56!+4t56!+4t56!+4t56!+4t56w!w/Qw!sO-!ztOmQ6u!w=+g00:L!vA-!t+'!sT+n!wv/!#4$,!s1+_!s1,Z!s1,U!s1,P!s1,K!s1,F!s1,!t<-<!s1,7!s1,!u3,3m!s1,h!s1,c!s1,^!s1,Y!s1,T!s1,O!s1,J!s1,E!s1,@!s1,;!s1,6!s1,1!s1+2l!s1,g!s1,b!s1,]!s1,X!s1,S!s1,N!s1,I!s1,!zh,2?!s1,:!s1,5!s1,0!s1+1k!s1,f!s1,a!s1,\!s1,W!s1,R!s1,M!s1,H!s1,C!s1%f}!s-&x!s-&s!s-&!y;&f!y8&f!y5&f!y2&f!y/&f!y+&f!y%&f!x~&f!x{&f!xx&f!xu&f!xr&f2f!&X]3!s$~!s$:p+052O3O2!|q%i242j0!s2$4i253b6!s?%5f1f0O2i261li271bn10112601020121127126f0O!#4a$!sh+83b6!s9%8!sh%!s^J93b6!s3%9!s^P:3b59!s3$:!s^P;3b5!&/H$;!s^P<3b57!s3$<!s^P=3b!%0J%=!s^P>3b5!+77$>!s^P?3b5!$1L$?!s^P@3b5!#6|$@!s^PA3b5!yP%A!s^PB3b5!s9%B!s^PC3b5!s3%C!s^PD3b4!yF%D!s^PE3b!&5h%E!s^PF3b4!yF%F!s^PG3b4!yF%G!s^PH3b4!yF%H!s^PI3b4!yF%I!s^PJ3b4!yF%J!s^PK3b4!yF%K!s^PL3b!&B:%L!s^PM3b4!s3%M!s^PN3b3!yF%N!s^PO3b3!yF%O!s^PP3b3!yF%P!s^PQ3b3!yF%Q!s^PR3b3!yF%R!s^PS3b3!yF%S!s^PT3b!'GX%T!s^PU3b3!yF%U!s^PV3b3!s9%V!s^PW3b3!s3%W!s^PX3b2!yF%X!s^PY3b2!yF%Y!s^PZ3b2!yF%Z!s^P[3b2!yF%[!s^P\3b!+J?%\!s^P]3b2!yF%]!s^P^3b!#J+%^!s^P_3b2!yF%_!s^P`3b!#ND%`!s^Pa3b!s3&a!s^Pb3b1!yF%b!s^Pc3b1!yF%c!s^Pd3b1!yF%d!s^Pe3b1!yF%e!s^Pf3b1!yF%f!s^Pg3b1!yF%g!s^Ph3b1!yF%h!s^Pi3b1!yF%i!s^Pj3b1!s9%j!s^Pk3b1!s3%k!s^Pl2b!yE%l!s]Pm2b!yD%m!s]Pn2b!yC%n!s]Po2b!yB%o!s]Pp2b!yA%p!s]Pq2b!y@%q!s]Pr2b!y?%r!s]Ps2b!y>%s!s]Pt2b!s8%t!s]Pu2b!s2%u!s]N!s+$7!sWHi2v4res!'m^$!+j_$4o").
Qed.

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
  ltac2:(KReplay.run1z (kr_t_ZdInitRepHzP ()) [] "#%C<p%1p%2p%3p%4p'2g000PS10g0013S11g001QS12Q!s%1g0026S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g00:fS1;Q10Q11Q!sP%<O1S1=O1pB1000g00;HS1>Q1>g00;fS1?g00<lS1@f2f1g00>4S1Ap,2zap,2zfp,2j0p,2j1f0O5O4g00?IS1Bg00?eS1Cf2O!ts$[S1D!s{%@CS1Ef3g00@cS1F!tU&GO2Q1CO3g00AAS1Hg00A]S1If4g00B:S1JQ1F!uj$!ub&KQ1GO2S1LO2Q1JQ1K!sF$!ud$MO2S1NO2S1Of3Q1?Q1@f6f5Q!u-:4!u-&BWS1Pg00C2S1QQ1@f7f6!sZ;5O5S1R!s]$D9S1S!sU&g00E;S1Tg00E[S1UQ1RO1O1!sN$FdS1V!ss,f8f7f6O5f0Q!t<%9f8!t<;7O5O4Q!t4%:f9Q1TQ1U!sS;8O5!tB+H:f;f:!sC-9!sY0L0p,2L1f8O:!vE&;f:g00ISS1W!s\9!vJ&JiS1X!sZ&<Q1If;!we'!zT&KDS1YQ1Y!wv&!s$%S1ZO1S1[O2S1\g009lS1]g00KiS1^g00LnS1_g00N3S1`Q19f:O2O1S1ag007<S1bQ1^O1O3O4Q1P!tL2!xc$cQ1]Q1^Q1_Q!sg$!u-$!sj%dQ!se-S1e!sh5!u6,!u-$4!u-/fO2S1g!t+6f!t+%h!t+1i!t+A!t/%!{2,j!t5'k!s,%lO2S1m!t<2Q1CO2S1nO1S1o!t=,S1pO4S1qQ!zz$NYS1rQ1:!s%$!s/G!tu'AQ1If@!tu$6O1S1sO2!tN+f4O1!t?/t!wF/!s_-kO1S1u!s_/3!s_1v!s_:!v4/j!w=/w!ss'g00O3S1xf2!sx1y!sxC!s~+!w1&z!s,%{O1S1|!s2%}!u$/1!t-1~O4!t'5|O1S20!s\/0!s\021O4O2!s$%i202mspB0120O2i212ad!s4$1O2i222dt!s4$!sP$32to!s4$3O2i242ti!s4$4S22O2S23!u`$!xL`CO2Q!x,9G!uE,x!w}224!w':{O1S25!u~/!wd126!s_:7O1S27!t@/!w=128!w=7!x</z!y<-29O2Q!w:152r!w:%5O2i262a!vv%6O2i272n!s4%7O2i282a!w+%8O2i292n!s4%9S2:O2S2;!u6$BQ1Cf;O2!s3$DQ1>Q1Ef;Q!#:S'Q1H!~D&LO2Q1N!tU%S2<O2S2=O2S2>O2S2?O2S2@O2g00P8S2Af<Q1\f:g00QKS2Bf<f;Q!#6v/:!#6v-S2CQ1[f:f:f0g00:LS2DQ1;!vR$g00R[S2E!vl$aO2O2Q1bg00S=S2F!sE$00S2GQ!s3&SiS2HQ1>!s3$TGS2I!s3+eS2Jg00UIS2K!s;'V4S2Lg00VSS2MQ2Mg00W3S2Ng00WSS2O!#=n$X>S2P!v:$CO2S2Qg00XaS2RQ!s<&[O2S2SO4g00YHS2TO7g00YhQ!t6&Q2NO2S2Ug00ZJf0f2Q2Dg00[<S2Vg00[\S2WO2Q1DQ!s6$\<f0f2O2Q2WO3dg00\h!tJ%f!#7%$2Xi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<!x2$C!tu$f0i2=7__arith!sD$=Q2!xe':!xN':g00]GS2Y!w~%!z_%Z!zP%ZQ1\Q1Gf1g00^YS2[Q1Dg0035S2\g003TS2]Q1=!xT$O2S2^g0044S2_Q!s%gg004SS2`!|0,a!s1,b!|H,!s9'c!s95dO3!{P'TQ2^O1S2eQ25O3S2fg00_@S2gQ2\!sG$DQ2\O1Q1T!sX%O1Q2\Q!u^$_e!sk+!~@%Tf0O1!t%%2\f1f0O3g00`B!s1$2O3i2>1y!}7$>i2?1x!s1$?S2hQ2^Q2e!wL&2eO2Q2dQ25!s7'5O2O<p,2L1O4S2iQ2fQ!w:$!tX$!w0'0O2S2j!vnV!s%jd!w,5k!s95l!s93!s$CS2m!ws0jO1S2nQ1MO3S2oQ!wn@hQ2jQ2n!ve'nO2Q2mQ1M!{U'M!vv'0O4S2pQ2og00`eS2q!y'&r!|E&2eO2S2sQ2q!tO&t!s?'nO2S2ug00aJS2vQ!#I-&2w!#6U$Q1KO2S2x!}5'!sB$y!sB'LO2!#K^$!s+%S2z!sN'!s\${g0088S2|g00b2S2}!t,%f1O3pB0000i2@2Ha!y\$@S2~Q2{Q2|!si'!t'/12@S30Q!to&MO2S31Q!td,!s7$2!td'N!td233!t#&!tO&M!tO,!tI&34!tI1N!tI35g00bVf!uw&36!sO%fCO2Q2y!s\'EfE!sF&7!tP38!wu$bQ2FO1Q!#87+cGS39Q1>f1O2S3:Q!#87%Q2J!#6u+LQ2M!s%$NQ!#7q&ceS3;!sx$3O2S3<Q2Rg00dHS3=Q1>Q3<Q2SO3S3>O4Q2TO7Q2UQ2X!#6g$!#6[$!#6R$i2A4__x1!u|$A!sw$Hf0Q1If0!#8^$3?!u?$12Af0fEO1!#6k$i2B6__sat9!s6$Bi2C7!s6$10!s7$Ci2D!s7&!sX%Di2E!s7&2!s7$Ei2F!s7&3!s7$Fi2G5cstr!sh%Gi2H4cstr!s4$Hi2I2L!s`%I!s+%Q!#3K%pQ2oQ2rQ2sQ2tQ2uQ2wQ2zQ2~Q30Q31Q33Q34Q35Q36Q!wK8Q!w<JQ!vy&>!#;u&!xV$@O3Q2RQ!w=,!sB$2ZO2O3S3A!wEB!w=/Q1IQ3?!#@A%If0!sk$S3B!wF7!w<%!w1%!v~%!vs%!vh%!v_%!vW%!vQ0!up3!#?I%!uuI2Q!u_$@!uI&S3C!uL;Q2yf!x4%=S3DO9O5Q1XQ1eQ2@Q!#B2$cp,2zaQ!#B0%2CQ1M!#B#'af0Q!#An+Q!#Ai%d!#Ai%!u7d!x'&MO2S3E!weBQ32!u?'!#?E'!u0%!#?H&Q!#?C%2ZQ1cQ1Gf1!zV~!zV;<!z@03EO3S3F!z8N!~O+!v3$G!z/n!}Z~!}Z@FQ!}O+!}9TG!}9%!}/p!{l-iQ2?!{l&gp,2zf!{l/f!#[>&zf!{l8h!{lrfO2S3H!{lC!#:{%fO!{t9f!{t8g!{t~!{tOHO3S3I!{tW!v;$J!{t~!{t~!{t0I!{t^J!{t~XQ1qQ2>!{t&mQ1C!{r/l!z3$C!{n8oO2O2S3K!{qnlO2S3L!{qJl!{q6!#De&O2S3M!{r1m!{r~!{rOLO3S3N!{rW!v<$O!{r~!{r~!{r0N!{r^O!{r~XQ23Q2=g00dkS3PQ1:Q22!#g}$g00eES3Qg005OS3Rp,2j0Q2cQ2bO3O1S3SO2S3TQ!s\%!#bNI@Q1If?Q!#gl/Q3TO1S3U!#`v,3V!#aW-!s['uO2Q!#gQ0!s@'wO2Q!#fq0!s@'}O2Q!#f',!s=&20!#aP1!w;$0!s-&1!s-&!s>'3!#k-%3QQ!u}+l!u}+WO2S3X!u}@!tc'?Q1If>!ut%!uY1!s@'!#jC-Q3XO1S3Y!v6/Z!s[7!ut5!s@'!ut2!s=&!utJ!ul31Q2`Q2a!ul%[O2S3\!ul7!tR'>Q1If=!uc7!s@'uO2Q!uH1!s@'w!#g%,Q3\O1S3]!u}/^!s[7!uc2!s=&!ucB!u[6b!xI+_O2S3`!u[-!tA'=Q1If<!uR7!s@'!uR5!s@'wO2Q!u71!s@'!#n--Q3`O1S3a!ul/b!uR+!sX&!uR:Q1nQ!#w'3sO2S3c!t|2!sC'uO2S3d!u#$S3!#uX5wO2S3f!u,$S3g!sF5}O2S3hQ3bO4S3i!sC120O2S3jQ1pO4S3kO2S3lO2S3mO2!#<q$3cQ3S!#<q-sQ3SQ3S!#<q63U!#Eaq!v5$n!#<nIs!#<n63S!#E_63!#NU~!#NUNnO3S3o!#<kV!v9$p!#<k~!#<k~!#<k,o!#<k]p!#<k~Q3eQ3m!{l&dQ3W!{l/uQ3WQ3W!{l8Y!{lr!~^$q!{lJu!{l8W!{l8d!{l~!{lOqO3S3r!{lW!v9$s!{l~!{l~!{l0r!{l^s!{l~XQ3gQ3lg00fSS3tf<Q3fQ3[g00gfS3u!{v+wQ3[Q3[!{v8]!{vrwO2S3v!{vJw!{v8[!$93%27O2S3w!|%5fQ1FQ14O1S3x!|1~!|1LvO3S3y!|1W!vL$z!|1~!|1~!|10y!xn&3xO2S3{!|<[z!sg$Q!#jb~!#jbW{!{7I3x!{7,S3|!}\+iQ3k!#:J%hQ3_!#:J-}Q3_Q3_!}R8a!}Rr}O2S3}!}RJ}!}R8_!#:J7h!#:J~!#:JM}O3S3~!}?W}O2S40!}?~!}?~!}?0~!#:J\40!#:J|!{c%j!#ah020!#ah'!#aPn20O2S41!{NI20!{N-!#a=13j!{>~!{>N41O3S42!{>V!v%%3!{>~!{>~!{>/42!{>^3!{>|O4!s$3Q1XQ2;Q2<!#XJ%2:!#^A5`!#Xv&44O2S45!#a@XC!#XC-45O1S46Q!#XC+47!#`d6GO2Q!$Dl0!#`g&5O2Q!$DM0!s@'7O2Q!$D-,!s='9!#Y965!s-&6!s-&7!s-&8!u}6b!#^R&48O2S49!#a@OCO2Q!uY1!s@'!$G^-Q49O1S4:!v6/;!s[6!ut6!s@'!ut2!s='!utI!ul6d!xk+<O2S4=!#a@F!uc5!s@'GO2Q!uH1!#`L&!$I|-Q4=O1S4>!u}/?!s[7!uc2!s='!ucA!u[6k!xI+@O2S4A!#a@=!uR5!s@'!uR5!#`L&5O2Q!u71!s@'!$L1-Q4AO1S4B!ul/CO!#a@2!uR9!#cd5!#l-'4DO2S4E!#a`4CO2S4F!uD2!sC'GO2S4G!uG$S4H!sF425O2S4I!uM$S4J!sF57O2S4KQ4CO4S4L!sC29O2S4M!x^-EO1S4N!up,O4S4OO2S4PO2S4Q!#ax&4FQ44!#Ef-CQ44Q44!#Ef646!#EfkQ!#E[IC!#E[644!#E[64F!#=C~!#=CL2QO3S4R!#E[V!yU$S!#=C~!#=C~!#=C,R!#=C]S!#Y#~Q4HQ4QQ3tf<Q4GQ48Q!#Xu,!s6$48!{a8:!{a$3D!zD-8Q!#WB54GQ!#W:~!#W:L@O3S4T!zDWGO2S4U!zD~!zD~!zD0TQ!#W/[4U!#W/u!#Ug+4JQ4P!#7#%IQ4<!#M&-5Q4<Q4<!zD8>O!#Ugo!#9i$V!#M?I5!#727<!#727I!#MO~!#MOMVO3S4W!#MOV!v9$X!{l~!{l~!{l0W!#72]X!#72~Q4LQ4O!#72%KQ4@!#72,27Q4@Q4@!{l8B!{lr7O2S4Y!{lJ7!{l8@!#8Z7K!#8Z~!#8ZL4YO3S4Z!{lW!v9$[!{l~!{l~!{l0Z!#8Z][!#8Z|!#8Q$MQ4D!#8Q-9Q4DQ4D!{c8N!{cr9O2S4\!{cJ9!{c8D!#8Q7M!#8Q~!#8QM\O3S4]!{cW!v9$^!{c~!{c~!{c0]!#8Q]^!#^z~!#^z2!v?]!vB4g00i6!uz$9Q1>f2O2f!|5+O4!v]'g00iTS4_!vb8!s=:!|jF3<!w,&g00j8S4`Q2MO1!sw;3CQ!sH'!t&G!$g+$!%-$%2S4a!t:&O8O8Q!t9B!yDF3<g00jZS4b!tB$!#s@$KO2S4cQ1<O3!y_%!sD%4cQ19O3!tO&S4d!tN`4ag00k=!#Ut+S4e!sw`2Qg00kd!wU,S4f!sw'g00lKS4g!xh9fQ!s@;eQ4dO7!w4%!w8$!|W@i2J4__x!#\B$J!zh'HQ1Cf0O!$m^+f!#kh$!$mS'!}3%f1!%$K+!$r~$f3!%$j%B!s[&Q1!%%A&4O!%%A+f5!sM&O!#]f$!t#,!s+212A!s+$Jf0Q37fEf1f@fAfBO6!~>_!#j,0!%;f-<f;f:O5ei2K2H!sf%Ki2L2WZ!v?$Li2M2_H!s2$M!$yv$n20010!s#$12!s/&i2N1!t?%Ni2O2P!sW%Oi2P2P8!s2$Pi2Q2P!$rH$Qi2R2H!t/%Ri2S1S!s1$Si2T2pv!s2$Ti2U1m!s1$Uo").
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
