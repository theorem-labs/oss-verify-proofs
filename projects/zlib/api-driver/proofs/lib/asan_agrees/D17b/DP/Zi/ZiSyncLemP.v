(* mmap-port             ZI_SYNC_P's lemmas (split out of ZiSyncP so the theorem's file stays short): the
   model cut at +0x13c (pre_sync / sync_tail), both exits in the model and on the twins, the search loops,
   and the memory facts of the tail's stores. NEW.
                    , zlib 1.4: the two search loops are re-cut for the plain 1.4 image; the hooked row
   V14.inflateSync_m's cut and the tail's representation lemma live in DP/Zi/ZiSync14P. The 1.3.1 row's lemmas stay
   for their citers (DU/Zi/ZiSyncLemU cites the image-free ones by name). *)
(*                      (      G10, r2): decimal addresses: 6 literal(s) of r2a held an 11-15 code or data address in DECIMAL, which       's rs2 relabel
   (hex only) left unchanged;                           wrote them by rs2's own map (11-15 twin -> r2 twin, same
   file, name and size; offset kept): 6 as symaddr ((SymR2P.s_<sym> + 0x<off>)%Z) (AddrP form first, SymR2P since rs5 added the symbols). *)
(*           decmap: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require SymR2P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq InflateSync InflateInvW.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP ZRepP ZRepLawsP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZSeqSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP.   (*      ZiStmtDP ZiStmt2DP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require IS6P ZiRepP ZiLawsP ZiEndWalkP ZiEndWalkPProof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require ZiKillP.   (*      ZiKillP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.   (* bf / bt, apart_of_pointwise, rclient_range_statics *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require Import ZiApiKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zi Require ZiResetU ZiReset2Rep ZiUpdU.   (* the reset kit: rk_upd / rw_upd / zrk, ir2_post *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require ZiReset2RepP ZiReset2KitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZiSyncLemP () := KReplay.lz_vm "##MXI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul78eq_ind_rC45stdpp9bitvector;definitions7bv_wrap!tz>N02!sjA8bv_swrap!sMA;bv_unsigned!tcBZ_to_bv!uO83iff!v5G!w~=6modulo!x&=sub!sC=addC4!sC1:!s,%_dec;Z_lt_le_dec!zL26Specif7sumbool00K!zl<!u2=7div_mod!v99not!{i82eq!{h>3mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!ud;1!u~29Datatypes:comparison!v2>7!sL%e!sG<>pow!uq$nonneg!w=84True!t3>:pow!sf&K!t};4list02I!z1'9micr!v1$:ZM!s1';!t#%Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol01!#6|?!unL5!sOK7!w<N!u3D2!sGC3!t<N2!sRN1!zFB!|e=!sF%!z:76VarMap1t!u+8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!x9C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!{L8!t|35!sJF4K!uHL1!yh>5PExpr!}2F3Op2!x38!sp2!~C=!v>%!t8J5!sm<6option!yI8!vC37!t;I!v?F!upF5!sIE4!u&F3!z><8B!sJ&!sH6!~3-CZ!sT$Checker_sou!zs?!#?u7!sF31!t@A=!t@0!sR6!}c&4f!|N5!#;t$5False!|K8!va27!#<@;9mod_small!#E8@:bv_modulus!sOA@!#Ea%!#F8+99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib3Mem4sx32!u1<4la!#Ay=4ones!um=land_!sI@7add_0_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** a lw of a 32-bit count, tested against zero: the sign extension does not matter *)
Lemma sx32_u0 : forall n, 0 <= n < 2^32 -> (bv_unsigned (sx32 (Z_to_bv 64 n)) = 0 <-> n = 0).
Proof.
  intros n Hn. unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (2 ^ (Z.of_N 32 - 1)) with 2147483648.
  rewrite (Z.mod_small n) by lia. split; intros H; Z.div_mod_to_equations; lia.
Qed.

(** the model on the Z_BUF_ERROR path: no input and less than a byte in the bit buffer *)
Lemma sync_m_buf : forall iv s zc, Inflate.inflateStateCheck s = false -> ZIface.zlength (zc_input zc) = 0 -> is_bits s < 8 ->
  InflateSync.inflateSync_m iv s zc = (s, mkZRet 0 [] (zc_strm zc) Z_BUF_ERROR).
Proof.
  intros iv s zc CK N0 B8. unfold InflateSync.inflateSync_m. cbv beta zeta. rewrite CK, N0, (proj2 (Z.ltb_lt _ _) B8). reflexivity.
Qed.

(** the model in two phases, as the machine runs it: [pre_sync] (outside SYNC: mode SYNC, the bit buffer's whole bytes
    drained and searched), then [sync_tail] (the input searched, then Z_DATA_ERROR or the reset). The text is
    InflateSync.inflateSync_m's, cut where the machine meets at +0x13c. *)
Definition pre_sync (s : inflate_state) : inflate_state :=
  if negb (Z.eqb (is_mode s) SYNC) then
    let s := iset_mode s SYNC in
    let k := Z.land (is_bits s) 7 in
    let s := iset_hold s (Z.shiftr (is_hold s) k) in
    let s := iset_bits s (is_bits s - k) in
    let '(s, buf) := InflateSync.sync_drain (S (Z.to_nat (Z.shiftr (is_bits s) 3))) s [] in
    let s := iset_have s 0 in
    let '(got, _) := InflateSync.syncsearch (is_have s) buf in
    iset_have s got
  else s.

Definition sync_tail (iv : ivariant) (s : inflate_state) (zc : ZCall) : inflate_state * ZRet :=
  let z := zc_strm zc in
  let input := zc_input zc in
  let '(got, len) := InflateSync.syncsearch (is_have s) input in
  let s := iset_have s got in
  let z := ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + len)) z in
  if negb (Z.eqb (is_have s) 4) then (s, ZIface.mkZRet len [] z Z_DATA_ERROR)
  else
    let s := if Z.eqb (is_flags s) (-1) then iset_wrap s 0
             else iset_wrap s (Z.land (is_wrap s) (Z.lnot 4)) in
    let flags := is_flags s in
    let in_ := zs_total_in z in
    let out := zs_total_out z in
    let '(s, z, _) := Inflate.inflateReset iv s z in
    let z := ZIface.zs_set_total_in in_ (ZIface.zs_set_total_out out z) in
    let s := iset_flags s flags in
    let s := if iv_16 iv then (if Z.eqb (is_wbits s) 0 then iset_wbits s 15 else s) else s in
    let s := iset_mode s TYPE in
    (s, ZIface.mkZRet len [] z Z_OK).

Lemma sync_m_split : forall iv s zc, Inflate.inflateStateCheck s = false ->
  (ZIface.zlength (zc_input zc) =? 0) && (is_bits s <? 8) = false ->
  InflateSync.inflateSync_m iv s zc = sync_tail iv (pre_sync s) zc.
Proof.
  intros iv s zc CK NB. unfold InflateSync.inflateSync_m, sync_tail, pre_sync. cbv beta zeta. rewrite CK, NB. reflexivity.
Qed.

(** the byte syncsearch expects (got < 2 ? 0 : 255), as the machine computes it: sltiu / addi -1 / andi 255 *)
Lemma expect_val : forall g, 0 <= g <= 3 ->
  Z.land (Z.land (Z.b2z (Z.land (bv_swrap 32 (g + 0)) 18446744073709551615 <? 2) + -1) 18446744073709551615) 255
  = (if g <? 2 then 0 else 255).
Proof. intros g Hg. assert (E : g = 0 \/ g = 1 \/ g = 2 \/ g = 3) by lia. destruct E as [ -> | [ -> | [ -> | -> ] ] ]; vm_compute; reflexivity. Qed.

(** one round of syncsearch_loop, below 4 *)
Definition ss_next (g b : Z) : Z :=
  if b =? (if g <? 2 then 0 else 255) then g + 1 else if negb (b =? 0) then 0 else 4 - g.
Lemma ss_step : forall b rest g j, 0 <= g <= 3 ->
  InflateSync.syncsearch_loop (b :: rest) g j = InflateSync.syncsearch_loop rest (ss_next g b) (j + 1).
Proof. intros b rest g j Hg. cbn [InflateSync.syncsearch_loop]. rewrite (proj2 (Z.ltb_lt g 4)) by lia. reflexivity. Qed.

Lemma swrap32_small : forall x, -2^31 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ (Z.of_N 32 - 1)) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

(** the other arm (a byte got did not expect): snez / subw 4,got / addi -1 / and *)
Lemma uneq_val : forall g b, 0 <= g <= 3 -> 0 <= b ->
  Z.land (Z.land (Z.b2z (0 <? b) + -1) 18446744073709551615) (Z.land (bv_swrap 32 (4 - g)) 18446744073709551615)
  = (if negb (b =? 0) then 0 else 4 - g).
Proof.
  intros g b Hg Hb. destruct (Z.eq_dec b 0) as [->|NB].
  - assert (E : g = 0 \/ g = 1 \/ g = 2 \/ g = 3) by lia. destruct E as [ -> | [ -> | [ -> | -> ] ] ]; vm_compute; reflexivity.
  - rewrite (proj2 (Z.ltb_lt 0 b)) by lia. rewrite (proj2 (Z.eqb_neq b 0)) by exact NB. reflexivity.
Qed.

(** the resumed count's `got > 3` test: sext.w of the sign-extended count, compared unsigned *)
Lemma sx32_le3 : forall g, 0 <= g < 2^32 -> (bv_unsigned (sx32 (sx32 (Z_to_bv 64 g))) <= 3 <-> g <= 3).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiSyncLemP ()) [] "#%%np%1p%2p%3p%4p%5p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?g002\S16g003:S17g003_S18O1O1S19Q16Q17!s%1!sB&:O1S1;!s2%<O1S1=O2S1>O2O2S1?g004DS1@Q!t_$4bS1Ag005HS1B!sk$!sX$CO1S1Dg005fS1EQ1B!s>&Fg006MS1GQ!sD$77S1HQ1DQ1EQ1FQ!s=$Q!s8$f1O2S1IO2S1JO2S1K!tL%LO2S1MO2!tK%7]S1NQ12f0Q!u^$86S1O!u=+PO2S1QQ12f2Q!s3%RO2i201zpB0120Q!u:$Q1A!tC$K!s{$Q!sv$!s:'EQ1Ff0!tH%S!sj$Q1RO2!se5!t|%T!sg8Q1SO2O2!se9f1!sZ+g008[S1Ug009;S1VQ!s1%XS1WQ1UQ!s7$Q1W!ub$!x$4!s%_CO1!s$QS1XO1S1YO1S1ZO2!t^'!s6$[O1S1\O2Q!s@/!s%~Q1[!u#E!s$=S1]!s,%^O1S1_!u-+!u8,_!x%5g00:5f1!sG$g00:\S1`Q1!s8'!xm$Z!y$%aO2Q!sB%2!sB/!x}$!y>%!xG,!xS03!sU$S1b!tY4!tm<2f3!s0$O!{u$5!si&g00;<S1c!t;?4!s|9!t8:S1dQ12f5!s3$pB1000S1eQ12f4!sF&f!t;?5!t;FS1g!t>,!t1'hQ1dg00;WS1iQ!sG&S1jg00<8S1kg00<QS1l!|^$_Q13O3S1mO1S1nQ!s<&!t]76!t]HoQ1Wg00<kS1pQ1_g00=HS1qQ1o!sV$O!ue%!s3'O3!u&'rg00=eS1s!sC'S1tQ15Q13!s4&uQ11!vL$3!vO<7!tpHv!sw&wO2!t/$w!tZ&!tX'xg00>LS1yQ!sQ+z!sO$!vI$2S1{!tX$!s7%!tX:8!tXH|!t,&}O!{U%}!t/$!tX,~g00?3S20Q!sQ'21Q1m!wk'q!tJ99!t+%2!tMC2!vx%!xn$!t@&24g00?YS25Q!sD&S26!t@-!ud::!sw&7!t@C8!s=%28!t@,9Q1qQ!s?&S2:!t5?;!vsF!sn&;!sn$i!sh3<!shAS2<Q1k!uc'\!|$%2=O1S2>!s<'!sw1=!sw<S2?!sS$p!so$qQ2?!sL$O!{f$!s3+!u~,@Q1s!s>'S2A!{a'!s4$B!{a1!tQ1>!tQ>C!sg&DO!{Q$2D!tE&!tC'EQ1yQ!sL+F!tC$!um$2S2G!{L'\!tC6?!tC>H!su&IO!{<$2I!{<12JQ20Q!sL+KQ2=!{7-!t51@!t5>L!s=&!z|-MQ25Q!s?&S2N!t$-!u74A!t$>O!s=%2O!t$,P!x1$!s?%S2Q!sz9B!sz<!s^&R!zT'!sX'C!sX7S2SQ!#703fD!sQ2S2T!yv'_!tk$T!sc$O!yv%!s3'!u8,U!yv$!s>%S2VQ!#6N9fE!t64W!sZ&XO!y[%X!t&&!t$'Y!y[$!sL'ZQ!#5v9fF!t$4[!sZ&!s8$2Q2\!y@2]!y@$!sL'^!#5Q7fG!s}4_!w?&!y0-`!y0$!s?%S2a!#5%7fH!sp4b!sp%2b!sp,c!w3$!s?%S2d!sj3I!x@9e!#4>'fJ!y$/fQ!#3`,fK!tE&g!#3@0g!sS$!xH&!s3'!t`,h!xH$!s>%S2iQ!#353fL!s~&j!sJ&k!x8&k!sr&!sp'l!x8$!sL'mQ!~b4fM!sp&n!sJ&o!x$&o!x$2p!x$$!sL'q!~B2fN!sm&r!vG&!wp-s!wp$!s?%S2t!}z2fO!s`&u!s`%2u!s`,v!vK$!s?%S2w!sZ,P!w8/xQ10f5g00@?S2yg00@YS2zg00A?S2{!#6r&O2Q2BeS2|O1S2}!u|$4Q15f0!sD&S2~f=Q2yQ2zQ!s\&!}3&ueS30O1S31!wL+f8!w6$f!#;'$O2S32fEQ!t&$33!sL,@!sL%@!t1'34fMQ!sr%5!sL,H!sL%H!sr+6g00A`Q19Q1=O2S37!#91&9O2S38!xw'=!xb%13Q1>!wn+39!s/':!sN'!s\$;g00BHS3<g00Bd!t&%f1O3pB0000i212HapB0121S3=Q3;Q3<!sf'!t'+pB1!sF$>f1!vG19!vG$38eO1S3?Q39p-0!ws$!s%9g00CHS3@g00ChS3Ag00DTS3Bg00E@S3C!sI%EiS3D!s1%FRS3EQ!s%Cg00G1S3FO1O1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO2S3RQ!tN$Q!tI$Q3OO2S3Sg00GPS3T!t\%H9S3U!s1&ZS3V!#Sz$2S3W!s\'MO2S3XO3O3O3S3YQ3B!s@'FO2S3Z!s7$!u]&I8S3[!s1&aS3\!vA$_O2S3]!s['PO2S3^O3S3_!tl'T!s+$U!s+$VQ1^!tO%`!sX'LO2S3aO3!sU'[!s+$!sw+KO2S3bO3!sn'!s^+JO2S3c!u/%O3S3d!tx+!sH'!w8/QO1S3!xb$fO1S3gO1S3hO2S3i!tu1!v6+fO2S3jO3S3k!s9'IO2S3lO3O3!t9-!t}%!v%%\O2S3m!tM-F!ub%nO3S3o!sX1mQ3ZO3S3p!so76Q1O!s%~1!#Yr'3qO1!s$WS3rO1S3sO1S3tO1S3u!u`%v!us'gO2S3w!xD3vQ3R!s:6!sY%NO2S3x!sE6a!s:6!y$$!s4+l!xu'!s$'!wg$Zg00JJS3yg00K6S3z!vz$OQ1!#_$'3{g00KWS3|!sp$!zb$!x4%}Q18!zs,3sO1O2O4O3S3~!xk-j!s/'SQ3xO3S40!tI'!y8:6!sq$S41O2!zd7EQ3hO1S42O1S43O1S44O1S45O1S46O2S47!v%,!sd$42O2S48!t^4RQ3^!v&1Q3yQ!ux%3qQ!uf06Q1]O1O2!uh,!z>~!wD$!uz%9O1!s$`!wV$g00L8S4:!|T:7!s%~17Q!u:d1!|E$4;!~k$!u:'n!uC04;!y@'HO2S4<!{s3!ub'!tZ$2Q3c!sG,!#5%045O2S4=!sE548!s:,i!s\-wO3S4>!|g1g00LdS4?O2!{H4]Q!z]/!#7T&!t'/!#8%'iO3S4@!#7y,w!zk0!{G-!|,246O1S4AO1S4BO1S4!#dA$2!ug:CO2O3Q3j!t#$!y:;3t!wJ%DQ3nO3S4E!wD1D!#7N$4F!yx~!yx;3u!ySD!s$C!#3m'GO2S4GO3Q!#>'&Q4?O2!#IB$!s-&!xA7!sd&eO2S4H!x8,_!x&-S!x$347!wV:4O2S4IO3Q3x!wY8]!wI&J!s='!#;c1mQ!u8%!sZ2!#8n+4=!s/'!#5i7!s/%^!tM&!s$1!v,6O2O2g00MPS4KQ3AO1!{e$N0S4L!s5$g00NPS4M!t?$!s+,g00NnS4NQ10f8O2f4g00OLS4OQ10O1O4f2Q!sC%6O2O4f1!sb/!s@&9O2f5Q!sX,3!s>&7O2O4O4S4Pg00OjS4Q!sH$g00PHS4Rg00PlS4S!s;'QWS4Tg00R6S4UQ4Ug00RVS4Vg00S6S4WQ!sQ&Q4TQ!sG$Q!sB%ZS4X!sB:T>S4Y!u[%TiS4ZQ10!#ZP$4[g00ULS4\g00V3S4]!w3$qO2S4^O4g00VVS4_O7Q!t&9Q!s}$Q4^g00W6S4`Q!t'&\O2S4aO4Q4_O7O7S4bg00W]S4cQ4UO1Q4R!su9R!u8:X?S4d!sY9!tg@ag00XcS4eQ4[!t\'6S4fQ!tW+!se>g00YJS4g!sp$!v8$18O2S4h!u\'ZO2S4iO3Q4eQ!sM$g00YmS4j!tJ%!s['OQ1:O1O2O3Q4^O3S4k!tY'8S4lQ!v2CW!unV[Q4\!tM&3{O2S4m!tA&!s^BmQ!x2,_O2S4n!x2-oQ!x,XQ!x$XnQ!w{3p!w{KZPS4q!zV%Q!we0Q!w`&n!w`';!w[%mO3!wX-r!wX~!wX$1!#I@%2S4s!w]Is!w]$!|^/t!wR[!{aI!vN'm!v_9!{A+7!uC+!{F&s!vi0u!vi~!vi%7!vi+v!tF&S4wg00[3S4x!sk7f;O6S4yO7S4z!vb[!zHIQ!zC&s!vb$S4{!zF=:O2O3S4|Q4v!v^0}!tpD!tN@v!vG$!~+%PO2S4~!vB'50!t$ah!zO$i!z|+!v,Hh!t]$!tR,1O8!s$5g00[!y'-VO2S52g00\9f0f2Q2yg00\kS53g00]KS54O2Q1lQ!s6%kf0f2O2Q54O3dg00^W!ur$3f1O3O4S55i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!$$6$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__x9!s4$=i2>4__p!tL%>!#^1@!#`|+6O2S56Q15f6!#aM&57Q2=g00_6S58!#`M%59!#gk+!#hF&!#gh%f:O2S5:f8O2S5;!#d\'5<Q11Q!t%+!#b&$5=Q1mQ!s|,!#hi'V!#x1&5!#u''_f;O2S5@f8!#hZ,5AQ57Q!t\+27!tU,;O2!sQ1!#ht+f7O2f?O2S5CQ!tB+!t8%5@f9!s[/DQ12f9!{g%5EQ15!#{4%Q12f:!$%:,!s+\125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!$+x$M!#<X$5Ff9f@f8fGf?fNfFfMfYf7f>f6fEf5fLf4fSfTfUODi2?7__arith!zd$?i2@7__sat21!s7$@i2A!s7&0!s7$A!s='B2H!sI%Bi2C2H6!s2$Ci2D3H1!s?%Di2E3H1!s@%Ei2F2r2!s2$Fi2G2q!s2%Gi2H3H19!s3$Hi2I3H18!s3$Ii2J3H17!s3$J!sk'K3H15!s3$Ki2L2r!t9%Li2M2q!s2%Mi2N3H14!s3$Ni2O3H13!s3$Oi2P3H1!tG%P!tr'Q3H1!uR%Qi2R2r!s2%Ri2S2q!s2%Si2T2H!tq%Ti2U2H!tp%Ui2V2H!to%V!s+$Ci2W2H!tn%Wi2X1r!s1$Xi2Y1q!s1$Yi2Z2H!tk%Zi2[2H!tj%[i2\2H!ti%\!s+$Bi2]2H!tP%]i2^1H!}s$^Q1fQ1jQ1rQ1tQ1xQ1zQ1~Q21Q24Q26Q29Q!$$V$!$#l$2<Q2@Q2AQ2EQ2FQ2JQ2KQ2MQ2NQ2PQ!#yB$!#xh$2SQ2UQ2VQ2YQ2ZQ2]Q2^Q2`Q2aQ2cQ!#sr$!#sP$2fQ2hQ2iQ2lQ2mQ2pQ2qQ2sQ2tQ2vQ!#ob$2x!s+$}Q2~Q31Q32Q33Q34Q35Q36Q37Q3:Q3=Q3>Q!#kK&!#4CA3@Q3A!#][+1;!#][&!#`8,4!#[[%!#Q~,!#Q8'S!#Xe5x!s:6b!s:6l!#Po+<Q3n!#PC,!#_A1!#@P%!#_F0_!#_A~!#_A0O!#V1g!va2w!#SH+40!#Tf1Z!s/'!#iT&4G!#ed'!#SX%!#Un,H!#T:3x!s/'X!s/'aQ!#lC+!w#+!t?,!#Uh1]!#Uh-4>!sC'k!t@4!x:+^!#XQ,!#UP7!t;7^!s/'S!t>$!s\,3Q!#Uq'Q!#Ul%Q4PQ!#TF%!#AG;b!#HA~!#HA+v!#HA+!#P6+!tID!#K{D!#JPD!#H|[y!#D\G!#PY&S5G!#Da-!#HIx!#H;-|Q4h!#G},!tIC!#GBE!u~:wQ!#K:9<O6S5H!ul-!#Fz6Q52Q5!#9}$!#9I$!#9[$!#E%$!#Dy$!#Dq$!#Di$!#Da$!#DY$:!#D{$!#Ds$!#Dk$!#Dc$i2_4__p!#F1$_!#7WD!#Bi-1bQ!#D++Q!#C`-9!#D^/_f:O2f7!#BR-I!#C/+5!$#c$5!$%Z&!#Cp+!sg$5:!s`/Q11f>!sU&!$%S$5IQ12f8!$Gl%!s{'9O2fBO2Q5E!#C<~!#C<8!s+$_!#CB$YQ1>!$-M$13fMO2!#CI1YfMf7f>!#CG/XOD!xE$?!s+$@!s+$A!s2-B!s+$C!s+$!sP%E!s+$F!s+$G!s+$H!s+$I!s+$J!sJ-K!s+$L!s+$M!s+$N!s+$O!s+$P!sz-Q!s+$R!s+$S!s+$T!s+$U!s+$!#AN%!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$!#A+%!s+$]!#@y$O4i2`2Hs!s4$`f0O!w{%Zf3O2Q1cQ1eQ1hQ1d!#AF~!#AF~!#AFB!#AIHBQ!$'=%!#yk$!$%>-i!#:_3!#<V'b!#<V,!sX-n!#t8%!#@f'~!#;V5!#kg'4I!#<i3j!#<Z,R!#<U3!#r=243O2S5!#l^'!#q%&!#s;-!st%!#|x't!#o;$w!#=],!#Bd3;!#{#3X!#{#03VQ3r!#@y5!tb%B!#sW'!th,i!#tR'!v-,!#rr'!#s:'4G!u@3!#Dj,!#ot2AO2S5KO3!#}A,!#Ak6@!sy03]Q3jO!$/4,4H!te3!sO,!#yJ,!$,T4!tg-!sW+!#G7+5K!tN'I!uy-!s/%!#pa&4H!xQ2!u90!#pV%!#p\/!#Adz!#ipDo!#A,~!#A,M!#a_D}!#?;e!#@^?iQ4\Q4h!#_W3!#@/O5H!#C/Eg00_S!s4$!#ao$9O2Q1F!#Av'S5L!tN/!#@~8=O6!#@n4!#@rz!#@j$i2a4__p!#_u$a!#71G57Q5<Q5=Q!#\r%BQ5CQ5DQ5E!#:P%!uq$1fDQ15f:Q!$k&$fF!#?Y[!#?em!s+$af0Q12fY!$bA&Q13fYO2Q!#\9JfXO!#?6$!#?r~!#?r~!#?rC!#Ym~!#Ym~!#YmBQ10!#7<&!#7:+!$#q,1O2S5Mf1!$#t+!#7VB!#4Nhv!#4N3!~~93!~~%!~lF!#im'QQ1af3!|T:>!{p%M!{p$fYfTfUO!#`=$!#H5~!#H5~!#H5E!s-$`f0O1i2b1si2c1ln211112b01021112c!s'$!s^$bQ1Uf1Q1_O2g00`6!s2$!yt5!yq75M!#>,C!#wn\!#:r&S5NQ!#9R0!#:c9NQ5GO7!yTC!yK$?!#PA+1!#Q>$!uw%!$P?/5f0f5f4O!sk%?i2d6__sat!#hh$di2e!s6%!#fT$e!s<%O3O6!$yD0V!s/$FQ1W!s87TQ1qg00`YQ1FO1!$RR$5O!#RA$!s,7!$s<&1!#nw%PO2e!$z\6!s2/T!#C8'!sd$!sZ&Jg00aBS5Q!${P%O6Q1LQ!s5$Q1K!s6%!$}p+Q1M!tU%Q!s3+!u^+!$~U%b1S5RQ5RQ1I!#bY$!t=-i2f2Hg!wH$fi2g1!s1%go").
Qed.

(** the same test as the stepper leaves it (sext.w as swrap of the unsigned value, then masked to 64 bits) *)
Lemma got_le3 : forall g, 0 <= g < 2^32 ->
  (Z.land (bv_swrap 32 (bv_unsigned (sx32 (Z_to_bv 64 g)) + 0)) 18446744073709551615 <= 3 <-> g <= 3).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiSyncLemP ()) [] "#%+Lp%1p%2p%3p%4p%5p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002\S17g003:S18g003_S19O1O1S1:Q17Q18!s%1!sB&;O1S1<!s2%=O1S1>O2S1?O2O2S1@g004DS1AQ!tb$6MS1Bg005HS1C!sk$!sX$DO1S1Eg00b1g0077S1FQ1Ef1O2S1GO!s,$H!sg%7]S1IQ!uF$c1S1Jg005fS1KQ1C!sr&L!uY%MQ!uB$86S1NQ!s%~!s%~!s%$!w'&OO1!s$WS1PO1S1QO1S1RO1S1S!sZE!s$AS1TO2!x|$!tk,UO2Q12f2Q1UO2S1VO2i201zpB0120Q!xj'8[S1WQ1KQ1LQ1HO2S1XQ16Q!yr&!xq$YO2S1ZO2S1[Q10Q!xX$f0!s}&\Q1VO2!s{24bS1]Q1E!s~'B!s2$GO2S1^O2S1_O2!sp+Q1WQ1MQ1ZO!tx%!sv4Q!sq$!z5%`!s]1!t+%!t8%MO2O2!sm>f1!sb/g009;S1a!s1&XS1b!sx$a!s+$bf0!|i7!s%_DO1!s$QS1cO1S1dO1S1e!xK&8Q!s6%fO1S1gO2Q!s@/!s%~Q1f!u#E!s$=S1h!s,%iO1S1j!u-+!u8,j!w|5g00:5f1!sG$g00:\S1kQ1!s8'!x4$e!y'%lO2Q!sB%2!sB/!x}$!yA+!xG&!xS03!sU$S1m!tY4!tm<2f3!s0$O!{h$5!si&g00;<S1n!t;?4!s|9!t8:S1oQ12f5!s3$pB1000S1pQ12f4!sF&q!t;?5!t;FS1r!t>,!t1'sQ1og00;WS1tQ!sG&S1ug00<8S1vg00<QS1w!|Y$jQ13O3S1xO1S1yQ!s<&!t]76!t]HzQ1bg00<kS1{Q1jg00=HS1|Q1z!sV$O!ue%!s3'O3!u&'}g00=eS1~!sC'S20Q15Q13!s4&1Q11!vL$3!vO<7!tpG2!s=%S23O2Q15Q2!t/%!v\+24g00>LS25Q!sQ+6!tX$!vI$2S27!tX$!s7%!tX:8!tXH8!t,&9O!{U$29!t/$!tX,:g00?3S2;Q!sQ+<Q1x!wk'|!tJ99!t+&=!tMC>!s=&3!wL+2?g00?YS2@Q!sD&S2A!t@-!ud::!sw&B!t@CC!s=%2C!t@,DQ1|Q!s?&S2E!t5?;!vsF!sn&F!sn$t!sh3<!shAS2GQ1v!uc'g!|$%2HO1S2I!s<'!sw1=!sw<S2J!sS${!so$|Q2J!sL$O!{f$!s3+!u~,KQ1~!s>'S2L!{a'!s4$M!{a1!tQ1>!tQ>N!sg&OO!{Q%O!tE&!tC'PQ25Q!sL+Q!tC$g!{L&R!{L'g!tC6?!tC>S!su&TO!{<%T!{<2UQ2;Q!sL+VQ2H!{7-!t51@!t5>W!s=&!z|-XQ2@Q!s?&S2Y!t$-!u74A!t$>Z!s=%2Z!t$,[!x1$!s?%S2\!sz9B!sz<!s^&]!zT'!sX'C!sX7S2^Q!#703fD!sQ2S2_!yv'j!tk$_!sc$O!yv%!s3'!u8,`!yv$!s>%S2aQ!#6N9fE!t64b!sZ&cO!y[%c!t&&!t$'d!y[$!sL'eQ!#5v9fF!t$4f!sZ&!s8$2Q2g!y@2h!y@$!sL'i!#5Q7fG!s}4j!w?&!y0-k!y0$!s?%S2l!#5%7fH!sp4m!sp%2m!sp,n!w3$!s?%S2o!sj3I!x@9p!#4>'fJ!y$/qQ!#3`,fK!tE&r!#3@0r!sS$!xH&!s3'!t`,s!xH$!s>%S2tQ!#353fL!s~&u!sJ&v!x8&v!sr&!sp'w!x8$!sL'xQ!~b4fM!sp&y!sJ&z!x$&z!x$2{!x$$!sL'|!~B2fN!sm&}!vG&!wp-~!wp$!s?%S30!}z2fO!s`%31!s`%31!s`+32Q1|Q!s?&S33!sZ,P!w8-34Q10f5g00@?S3!s-$YS36g00A?S37!#6r&O2Q2MeS38O1S39!u|$4Q15f0!sD&S3:f=Q35Q36Q!s\&!}3%21eS3;O1S3<!wL+f8!w6$f!#=Z$O2S3=fEQ!t&%>!sL,@!sL%@!t1+?fMQ!sr%@!sL,H!sL%H!sr+Ag00A`Q1:Q1>O2S3B!#91&:O2S3C!xw'>!xb%13Q1?!wn+3D!s/'E!sN'!s\$Fg00BHS3Gg00Bd!t&%f!w1$0000i212HapB0121S3HQ3FQ3G!sf'!t'+pB1!sF$If1!vG1:!vG$3CeO1S3JQ3Dp-0!ws$!s%9g00CHS3Kg00ChS3Lg00DTS3Mg00E@S3N!sI%EiS3O!s1%FRS3PQ!s%Cg00G1S3QO1O1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O2S3]Q!tN$Q!tI$Q3ZO2S3^g00GPS3_!t\%H9S3`!s1&ZS3a!#U0$2S3b!s\'XO2S3cO3O3O3S3dQ3M!s@'QO2S3e!s7$!u]&I8S3f!s1&aS3g!vA$jO2S3h!s['[O2S3iO3S3j!tl'_!s+$`!s+$aQ1i!tO%k!sX'WO2S3lO3!sU'f!s+$!sw+VO2S3mO3!sn'!s^+UO2S3n!u/%O3S3o!tx+!sH'!w8/\O1S3pO1S3qO1S3rO1S3sO2S3t!tu1!v6+qO2S3uO3S3v!s9'TO2S3wO3O3!t9-!t}%!v%%!~A$x!tM-Q!ub%yO3S3z!sX1xQ3eO3S3{!so77Q1S!sa%|!st'rO2S3}!vE3|Q3]!s:6!sY%YO2S3~!sE6l!s:6!w%$!s4+w!vv'!s$'!uh$eg00JJS40g00K6S4!#X]$NQ1!#aj'42g00KWS43!sp$!#Yb$gO2S44Q19!xt-!v8$O4O3S45!vl-u!s/'^Q3~O3S46!tI'!w9:7!sq$S47O2!xe7PQ3sO1S48O1S49O1S4:O1S4;O1S4<O2S4=!v%,!sd$48O2S4>!t^4]Q3i!v&1Q40Q!ux&OQ!uf07Q1hO1O2!uh,!#_<%!s%z8!uz&?O1!s$`!wV$g00L8S4@!w3:8!s%~18Q!u:d1!|E$4A!|l$!u:'y!uC04A!y@'SO2S4B!{s3!ub'!tZ$2Q3n!sG,!#3&04;O2S4C!sE54>!s:,t!s\-}O3S4D!|g1g00LdS4EO2!{H4hQ!z]/!#5U&!t'/!#6&'tO3S4F!#5z,}!zk0!{G-!|,24<O1S4GO1S4HO1S4I!v`%!ug:IO2O3Q3u!t#$!y:<R!wJ%JQ3yO3S4K!wD1J!#5O$4L!yx~!yx<!#jDc!#3m+RO2S4MO3Q!#<+&Q4EO2!#GC$!s-&!xA7!sd&pO2S4N!x8,j!x&-^!x$34=!wV::O2S4OO3Q3~!wY8h!wI&P!s='!#9d1xQ!u8%!sZ2!#8n+4C!s/'!#5i7!s/%i!tM&!s$1!v,6O2O2g00MPS4QQ3LO1!{e$N0S4R!s5$g00NPS4S!t?$!s+,g00NnS4TQ10f8O2f4g00OLS4UQ10O1O4f2Q!sC%6O2O4f1!sb/!s@&9O2f5Q!sX,3!s>&7O2O4O4S4Vg00OjS4W!sH$g00PHS4Xg00PlS4Y!s;'QWS4Zg00R6S4[Q4[g00RVS4\g00S6S4]Q!sQ&Q4ZQ!sG$Q!sB%ZS4^!sB:T>S4!#C3%TiS4!#8}$3O2S4ag00ULS4bg00V3S4c!sA$OO2S4dO4g00VVS4eO7Q!t&9Q!s}$Q4dg00W6S4fQ4!#<},gO4Q4eO7O7S4hg00W]S4iQ4[O1Q4X!su9X!u8:X?S4j!sY9!tg@gg00XcS4kQ4a!t\'6S4lQ!tW+!se>g00YJS4m!sp$!v8%9O2S4n!u\'eO2S4oO3Q4kQ!sM$g00YmS4p!tJ%!s['NQ1;O1O2O3Q4dO3S4q!tY'8S4rQ!v2C]!unVaQ4b!tM&42O2S4s!tA&!s^BsQ!x2,jO2S4t!x2-uQ!x,XQ!x$XtQ!w{3v!w{KZPS4w!zV%Q!we0Q!w`&t!w`'<!w[%sO3!wX-x!wX~!wX$1!#{C%2S4y!w]Iy!w]$!|^/z!wR[!{aI!vN's!v_9!{A+8!uC+!{F&y!vi0{!vi~!vi%8!vi+|!tF&S4}g00[3S4~!sk7f;O6S50O7S51!vb[!zHIQ!zC&y!vb$S52!zF=;O2O3S53Q4|!v^/54!tpD!tN@|!vG$!~+%UO2S55!vB'56!t$an!zO$o!z|+!v,HnQ4bQ!tR-7O8!s$5g00[W!sl,\O2S58g00\9f0f2Q35g00\kS59g00]KS5:O2Q1wQ!s6%kf0f2O2Q5:O3dg00^W!ur$3f1O3O4S5;i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#~7$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__x9!s4$=i2>4__p!tL%>!#\2@!#^}+6O2S5<Q15f6!#_N&5=Q2Hg00_6S5>!#^N%5?!#el+!#fG&!#ei%f:O2S5@f8O2S5A!#b]'5BQ11Q!t%+!#`'$5CQ1xQ!s|,D!#lD'!#v2&5E!#l4'f;O2S5Ff8!#f[,5GQ5=Q!t\+2B!tU,;O2!sQ1H!u\,7O2f?O2S5IQ!tB+!t8%5Ff9!s[/JQ12f9!{g&KQ15!#y5%Q12f:!$#;,!s+\125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!$&y$M!#<X$5Lf9f@f8fGf?fNfFfMfYf7f>f6fEf5fLf4fSfTfUODi2?7__arith!zd$?i2@7__sat21!s7$@i2A!s7&0!s7$A!s='B2H!sI%Bi2C2H6!s2$Ci2D3H1!s?%Di2E3H1!s@%Ei2F2r2!s2$Fi2G2q!s2%Gi2H3H19!s3$Hi2I3H18!s3$Ii2J3H17!s3$J!sk'K3H15!s3$Ki2L2r!t9%Li2M2q!s2%Mi2N3H14!s3$Ni2O3H13!s3$Oi2P3H1!tG%P!tr'Q3H1!uR%Qi2R2r!s2%Ri2S2q!s2%Si2T2H!tq%Ti2U2H!tp%Ui2V2H!to%V!s+$Ci2W2H!tn%Wi2X1r!s1$Xi2Y1q!s1$Yi2Z2H!tk%Zi2[2H!tj%[i2\2H!ti%\!s+$Bi2]2H!tP%]i2^1H!}s$^Q1qQ1uQ1}Q20Q24Q26Q2:Q2<Q2?Q2AQ2DQ!#~W$!#}m$2GQ2KQ2LQ2PQ2QQ2UQ2VQ2XQ2YQ2[Q!#wC$!#vi$2^Q2`Q2aQ2dQ2eQ2hQ2iQ2kQ2lQ2nQ!#qs$!#qQ$2qQ2sQ2tQ2wQ2xQ2{Q2|Q2~Q30Q32Q!#mc$34!s+$9Q3:Q3<Q3=Q3>Q3?Q3@Q3AQ3BQ3EQ3HQ3IQ!#iL&!#4CA3KQ3L!#][,<!#][%!#`8-4!#M6$!#VC-_Q!#Q8%^!#Xe5~!s:6m!s:6w!#Po+BQ3y!#PC,!#_A2!#@P$!#_F0j!#_A/T!tq4}!#QX+46!#Rv1e!s/'!#ee&4M!#ct'!#Qh%!#S~,N!#RJ3~!s/'c!s/'lQ!#hT+!u7,!t?+!#Sx1h!#Sx-4D!sC'v!t@4!vJ+i!#Va,!#S`7!t;7i!s/'^!t>$!s\,3Q!#T%'Q!#S|%Q4VQ!#RV%!#?W;h!#FQ~!#FQ+|!#FQ+!#NF+!tID!#J3D!#H`D!#G4Z50!#BlG!#Ni&S5M!#Bq-!#FYw!#FK-53Q4n!#F5,!tIC!#ERE!#J49}Q!#IJ9<O6S5N!ul-!#E26Q58Q5;pB212!#7Y$!#7k$!#C9$!#C1$!#C%$!#By$!#Bq$!#Bi$:!#C3$!#C'$!#B{$!#Bs$i2_4__p!#DA$_!#5gD!#@y-1mQ!#B<+Q!#Ap-9!#Bn/jf:O2f7!#@b-O!#A?+5!#{t$5!#}k&!#B$+=Q1bQ5@!s`/Q11f>!sU&!#}d$5OQ12f8!$C}%!s{'9O2fBO2Q5K!#AL~!#AL8!s+$_!#AR$YQ1?!$&^$13fMO2!#AY1YfMf7f>!#AW/XOD!xE$?!s+$@!s+$A!s2-B!s+$C!s+$!sP%E!s+$F!s+$G!s+$H!s+$I!s+$J!sJ-K!s+$L!s+$M!s+$N!s+$O!s+$P!sz-Q!s+$R!s+$S!s+$T!s+$U!s+$!#?^%!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$!#?<%!s+$]!#?1$O4i2`2Hs!s4$`f0O!w{%ef3O2Q1nQ1pQ1sQ1o!#?V~!#?V~!#?VB!#?YG3MQ!$#N%!#w{$!#}O-t!#:_3!#<V'm!#<V,!sX-y!#rH%!#>v'5!#;V5!#iw'4O!#<i3u!#<Z,]!#<U3!#pM249O2S5!#jn'!#o9&!#qK-!st%!#{0'R!#mK$}!#=],!#@t3<!#y73c!#y703aQ1P!#wI&!tb4H!#qg'!th,t!#rb'!v-,!#q&'!#qJ'4M!u@3!#Bz,!#n+2GO2S5QO3!#{Q,!#Ak6F!sy03hQ3uO!$'E,4N!te3!sO,!#wZ,!$%e4!tg-!sW+!#EG+5Q!tN'O!uy-!s/%!#nq&4N!xQ2!u90!#nf%!#nl/!#Adz!#h$Du!#A,~!#A,L!#_oD!#^GD!#]gboQ4bQ4n!#]g3!#C/PN!#C/Eg00_!#s<$!}?%:O2Q1L!#Av'S5R!tN/!#@~8=O6!#@n4!#@rz!#@j$i2a4__p!#^,$a!#71G5=Q5BQ5CQ!#[&%HQ5IQ5JQ5K!#:P%9O2Q11fDQ15f:Q!$k|$fF!#?Y[!#?em!s+$af0Q12fY!$^R&Q13fYO2Q!#ZIJfXO!#?6$!#?r~!#?r~!#?rC!#W}~!#W}~!#W}BQ10!#7<&!#7:+!#~%,1O2S5Sf1!#~++!#7VB!#4Nh|!#4N3!~~93!~~%!~lF!#g}'\Q1lf3!|T:>!{p%M!{p$fYfTfUO!#^M$!#H5~!#H5~!#H5E!s-$`f0O1i2b1si2c1ln211112b01021112c!s'$!s^$bQ1Wf1Q1jO2g00`6!s2$!yt5!yq75S!#>,C!#u~\!#:r&S5TQ!#9R0!#:c9TQ5MO7!yTC!yK$!$N4,1!#Q>$!uw%!$LP/5f0f5f4O!sk%?i2d6__sat!#fx$di2e!s6%!#dd$e!s<%O3O6!$o=0]Q1LQ1b!$u^&!s8/`Q1|g00`YQ1LO1!$N`$5U!#R>$!s,4!$v:-2f1!#m/%VO2e!$vp9!s2%`!#C3%!sd,!sZ&^g00aBS5W!$wd%O6!$xW&F!s+$_!tH%W!s3+!uN+[!sn0JQ1Xg00cOQ1YO1!y[$cmQ1XQ1Y!#4:4!#3}$!yL,!xvF!#?T$YO2!#3J&!xM:!$Q]&YO2f!wY%?!wS%bQ1HQ13!th$dPQ1HO1O6i2f2Hg!y%$fi2g1!s1%go").
Qed.

(** slli / srli 32 of a sign-extended count: the count again *)
Lemma zext_sx32 : forall n, 0 <= n < 2^32 -> Z.land (bv_unsigned (sx32 (Z_to_bv 64 n))) 4294967295 = n.
Proof.
  intros n Hn. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_half_modulus. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296.
  rewrite (Z.mod_small n) by lia. Z.div_mod_to_equations. lia.
Qed.

(** syncsearch's result: got stays within 0..4, the count within the list *)
Lemma ss_loop_range : forall l g j G N, InflateSync.syncsearch_loop l g j = (G, N) -> 0 <= g <= 4 ->
  0 <= G <= 4 /\ j <= N <= j + ZIface.zlength l.
Proof.
  unfold ZIface.zlength. induction l as [|b l IH]; intros g j G N E Hg; cbn [InflateSync.syncsearch_loop] in E.
  - injection E as <- <-. cbn. lia.
  - destruct (g <? 4) eqn:G4.
    + apply Z.ltb_lt in G4. apply IH in E; [cbn [length]; lia|].
      destruct (b =? _); [lia|]. destruct (negb (b =? 0)); lia.
    + injection E as <- <-. cbn [length]. lia.
Qed.

(** the z_stream after the tail's three stores (next_in, avail_in, total_in), the rest kept *)
Lemma zsrep_tin_cur : forall (m m' : mem) pv S z (ni ai tin : word),
  ZRepP.zsrep m pv S z -> (forall x, pv + 24 <= x < pv + 112 -> m' (wa x) = m (wa x)) ->
  rw_cells psegs m' pv [C8 ni] -> rw_cells psegs m' (pv + 8) [C4 ai] -> rw_cells psegs m' (pv + 16) [C8 tin] ->
  ZRepP.zsrep m' pv S (ZIface.zs_set_total_in (bv_unsigned tin) z).
Proof.
  intros m m' pv S z ni ai tin ZS AGS N0 N8 T16. unfold ZRepP.zsrep, ZRepP.zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni0 & ai0 & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 24 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2. eapply rw_cells_agree; [exact H|]. intros x Hx. apply AGS. lia. }
  destruct z as [ti to ad dt ms]. cbn [ZIface.zs_set_total_in zs_total_in zs_total_out zs_adler zs_data_type zs_msg] in *.
  split; [apply T; [exact C1| lia| cbn; lia]|]. split; [apply T; [exact C2| lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia]|]. split; [apply T; [exact C4| lia| cbn; lia]|].
  split; [rewrite Z_to_bv_bv_unsigned; exact T16|]. split; [apply T; [exact C6| lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia]|]. split; [apply T; [exact C8| lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; split; [rewrite Z.add_0_r; exact N0|]; split; [exact N8|];
          split; [apply T; [exact D3| lia| cbn; lia]|]; split; [apply T; [exact D4| lia| cbn; lia]| apply T; [exact D5| lia| cbn; lia]]|].
  pose proof (bv_unsigned_in_range _ tin) as TR. unfold bv_modulus in TR. change (2 ^ Z.of_N 64) with (2^64) in TR. lia.
Qed.

Lemma unsigned_lit8 : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof. intros b Hb. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. exact Hb. Qed.

(** ** the input search loop (syncsearch's do-while over next_in). zlib 1.4, the plain image (                 ;
                   P inflateSync, inflate+0x1c0c): + 0x178 .. + 0x1b8, exit + 0x1bc; a2 = next_in, a3 = a4 = the count so
    far, a5 = avail_in, a6 = 4, a1 = got; each round reads one byte (a7) and the byte got expects (t0). (1.3.1:
    + 0x168 .. + 0x1a8 with a3 = next_in, a4 = a5 = the count, a6 = avail_in, a7 = 4, temporaries t0 / t1.) *)
Section ILoop.
  Context {rc : runConstT}.
  Variables (ra sp gp tp t1 t2 s0 s1 a0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
  Variable m : mem.
  Variables (inp : Z) (input : list Z).
  Hypothesis MI : mem_inv psegs m.
  Hypothesis INB : bytes_at psegs m inp (to_bytes input).
  Hypothesis INR : Forall (fun b => 0 <= b < 256) input.
  Hypothesis INL : ZIface.zlength input < 2^32.
  Hypothesis INH : inp + ZIface.zlength input <= 2^64.

  (* x5 = t0 and x6 = a7 are the round's two temporaries; x11 = a1 = got; x14 = a3 and x15 = a4 = the count *)
  Notation ST pc x5 x6 x11 x14 x15 :=
    (MS (mkR ra sp gp tp x5 t1 t2 s0 s1 a0 x11 (Z_to_bv 64 inp) x14 x15 (Z_to_bv 64 (ZIface.zlength input)) (Z_to_bv 64 4) x6
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).

  Lemma isearch_loop : forall (K : nat) (j g : Z) (x5 x6 : word) (Q : machine_state -> Prop),
    Z.to_nat (ZIface.zlength input - j) = K -> 0 <= j < ZIface.zlength input -> 0 <= g <= 3 ->
    (forall G N (y5 y6 : word), InflateSync.syncsearch_loop (skipn (Z.to_nat j) input) g j = (G, N) ->
       evt psegs Q (ST (symaddr ((SymR2P.s_inflateSync + 0x1bc)%Z)) y5 y6 (Z_to_bv 64 G) (Z_to_bv 64 N) (Z_to_bv 64 N))) ->
    evt psegs Q (ST (symaddr ((SymR2P.s_inflateSync + 0x178)%Z)) x5 x6 (Z_to_bv 64 g) (Z_to_bv 64 j) (Z_to_bv 64 j)).
  Proof.
    induction K as [K IH] using lt_wf_ind; intros j g x5 x6 Q HK Hj Hg KONT.
    assert (NL0 : 0 <= ZIface.zlength input) by (unfold ZIface.zlength; lia).
    destruct (skipn (Z.to_nat j) input) as [|b rest] eqn:ESK.
    { exfalso. apply (f_equal (@length Z)) in ESK. rewrite length_skipn in ESK. cbn in ESK. unfold ZIface.zlength in *. lia. }
    assert (RB : 0 <= b < 256).
    { rewrite Forall_forall in INR. apply INR. rewrite <- (firstn_skipn (Z.to_nat j) input). apply in_or_app. right. rewrite ESK. left. reflexivity. }
    (* the byte at next_in + j, as a read-only cell *)
    assert (RJ : ro_cells psegs m (inp + j) [C1 (Z_to_bv 8 b)]).
    { split; [cbn; tauto|]. cbn [cells_bytes cbytes app].
      pose proof INB as BS. unfold to_bytes in BS. rewrite <- (firstn_skipn (Z.to_nat j) input) in BS.
      rewrite map_app in BS. apply bytes_at_app in BS. destruct BS as [_ BS].
      rewrite ESK in BS. cbn [map] in BS.
      change (Z_to_bv 8 b :: map (Z_to_bv 8) rest) with ([Z_to_bv 8 b] ++ map (Z_to_bv 8) rest) in BS.
      apply bytes_at_app in BS. destruct BS as [BS _].
      rewrite length_map, length_firstn, Nat.min_l in BS by (unfold ZIface.zlength in *; lia).
      rewrite Z2Nat.id in BS by lia. exact BS. }
    (* add a7,a2,a4 ; lbu a7,0(a7): the address as one atom, for the stepper's base + offset matcher *)
    zstep. remember (inp + j) as IJ eqn:EIJ. zstep. cbv beta.
    rewrite (unsigned_lit8 b) by lia.
    (* sext.w t0,a1 ; sltiu t0,t0,2 ; addi t0,t0,-1 ; zext.b t0,t0 *)
    zstep. zstep. zstep. zstep. rewrite (expect_val g Hg).
    rewrite (ss_step b rest g j Hg) in KONT.
    (* + 0x1ac, where both arms meet: addi a4 ; addi a3 ; bgeu a4,a5 (the input is done) ; bltu a1,a6 (got < 4) *)
    assert (TAIL : forall g' (y5 y6 : word), ss_next g b = g' -> 0 <= g' <= 4 ->
              evt psegs Q (ST (symaddr ((SymR2P.s_inflateSync + 0x1ac)%Z)) y5 y6 (Z_to_bv 64 g') (Z_to_bv 64 j) (Z_to_bv 64 j))).
    { intros g' y5 y6 EG RG. rewrite EG in KONT. zstep. zstep. zstep.
      assert (ESK1 : skipn (Z.to_nat (j + 1)) input = rest).
      { rewrite Z2Nat.inj_add by lia. rewrite Nat.add_comm, <- skipn_skipn, ESK. reflexivity. }
      if_cases KE; zify_cond KE.
      - (* the input is done: rest = [] *)
        assert (RN : rest = []).
        { apply length_zero_iff_nil. apply (f_equal (@length Z)) in ESK1. rewrite length_skipn in ESK1.
          unfold ZIface.zlength in *. lia. }
        apply (KONT g' (j + 1) y5 y6). rewrite RN. reflexivity.
      - zstep. if_cases KG; zify_cond KG.
        + (* got < 4: another round *)
          rewrite <- ESK1 in KONT.
          apply (IH (Z.to_nat (ZIface.zlength input - (j + 1))) ltac:(lia) (j + 1) g' y5 y6 Q eq_refl ltac:(lia) ltac:(lia) KONT).
        + (* got = 4 *)
          assert (G4 : g' = 4) by lia. rewrite G4 in *.
          apply (KONT 4 (j + 1) y5 y6). destruct rest; reflexivity. }
    (* beq t0,a7 *)
    zstep. if_cases KB; zify_cond KB.
    - (* the expected byte: addiw a1,a1,1 *)
      zstep. rewrite (swrap32_small (g + 1)) by lia.
      apply (TAIL (g + 1)); [unfold ss_next; rewrite KB, Z.eqb_refl; reflexivity| lia].
    - (* snez a7,a7 ; subw a1,a6,a1 ; addi a7,a7,-1 ; and a1,a7,a1 ; j *)
      zstep. zstep. zstep. zstep. zstep. rewrite (uneq_val g b Hg ltac:(lia)).
      apply (TAIL (if negb (b =? 0) then 0 else 4 - g)).
      + unfold ss_next. rewrite (proj2 (Z.eqb_neq b _)) by (intros E; apply KB; symmetry; exact E). reflexivity.
      + destruct (negb (b =? 0)); lia.
  Qed.
End ILoop.

(** ** the drain buffer's search loop (the same do-while over the stack buffer). zlib 1.4, the plain image: + 0xfc ..
    + 0x138, exit + 0x144; a4 = the buffer, a2 = its byte count, a3 = the index, a5 = 4, a1 = got; each round reads
    one byte (a6) and the byte got expects (a7). (1.3.1: + 0xec .. + 0x12c with a5 = the buffer, a3 = the count,
    a4 = the index, a6 = 4, temporaries a7 / t0.) *)
Section BLoop.
  Context {rc : runConstT}.
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
  Variable m : mem.
  Variables (B : Z) (bl : list Z).
  Hypothesis MI : mem_inv psegs m.
  Hypothesis BB : bytes_at psegs m B (to_bytes bl).
  Hypothesis BR : Forall (fun b => 0 <= b < 256) bl.
  Hypothesis BL : ZIface.zlength bl <= 4.
  Hypothesis BH : B + ZIface.zlength bl < 2^64.

  (* x5 = a7 and x17 = a6 are the round's two temporaries; x11 = a1 = got; x14 = a3 = the index *)
  Notation ST pc x5 x11 x14 x17 :=
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 x11 (Z_to_bv 64 (ZIface.zlength bl)) x14 (Z_to_bv 64 B) (Z_to_bv 64 4) x17 x5
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).

  Lemma bsearch_loop : forall (K : nat) (j g : Z) (x5 x17 : word) (Q : machine_state -> Prop),
    Z.to_nat (ZIface.zlength bl - j) = K -> 0 <= j < ZIface.zlength bl -> 0 <= g <= 3 ->
    (forall G N (y5 y17 : word), InflateSync.syncsearch_loop (skipn (Z.to_nat j) bl) g j = (G, N) ->
       evt psegs Q (ST (symaddr ((SymR2P.s_inflateSync + 0x144)%Z)) y5 (Z_to_bv 64 G) (Z_to_bv 64 N) y17)) ->
    evt psegs Q (ST (symaddr ((SymR2P.s_inflateSync + 0xfc)%Z)) x5 (Z_to_bv 64 g) (Z_to_bv 64 j) x17).
  Proof.
    induction K as [K IH] using lt_wf_ind; intros j g x5 x17 Q HK Hj Hg KONT.
    assert (NL0 : 0 <= ZIface.zlength bl) by (unfold ZIface.zlength; lia).
    destruct (skipn (Z.to_nat j) bl) as [|b rest] eqn:ESK.
    { exfalso. apply (f_equal (@length Z)) in ESK. rewrite length_skipn in ESK. cbn in ESK. unfold ZIface.zlength in *. lia. }
    assert (RB : 0 <= b < 256).
    { rewrite Forall_forall in BR. apply BR. rewrite <- (firstn_skipn (Z.to_nat j) bl). apply in_or_app. right. rewrite ESK. left. reflexivity. }
    assert (RJ : ro_cells psegs m (B + j) [C1 (Z_to_bv 8 b)]).
    { split; [cbn; tauto|]. cbn [cells_bytes cbytes app].
      pose proof BB as BS. unfold to_bytes in BS. rewrite <- (firstn_skipn (Z.to_nat j) bl) in BS.
      rewrite map_app in BS. apply bytes_at_app in BS. destruct BS as [_ BS].
      rewrite ESK in BS. cbn [map] in BS.
      change (Z_to_bv 8 b :: map (Z_to_bv 8) rest) with ([Z_to_bv 8 b] ++ map (Z_to_bv 8) rest) in BS.
      apply bytes_at_app in BS. destruct BS as [BS _].
      rewrite length_map, length_firstn, Nat.min_l in BS by (unfold ZIface.zlength in *; lia).
      rewrite Z2Nat.id in BS by lia. exact BS. }
    (* add a6,a4,a3 ; lbu a6,0(a6) *)
    zstep. remember (B + j) as BJ eqn:EBJ. zstep. cbv beta.
    rewrite (unsigned_lit8 b) by lia.
    (* sext.w a7,a1 ; sltiu a7,a7,2 ; addi a7,a7,-1 ; zext.b a7,a7 *)
    zstep. zstep. zstep. zstep. rewrite (expect_val g Hg).
    rewrite (ss_step b rest g j Hg) in KONT.
    (* + 0x130, where both arms meet: addi a3 ; bgeu a3,a2 (the buffer is done) ; bltu a1,a5 (got < 4) ; j *)
    assert (TAIL : forall g' (y5 y17 : word), ss_next g b = g' -> 0 <= g' <= 4 ->
              evt psegs Q (ST (symaddr ((SymR2P.s_inflateSync + 0x130)%Z)) y5 (Z_to_bv 64 g') (Z_to_bv 64 j) y17)).
    { intros g' y5 y17 EG RG. rewrite EG in KONT. zstep. zstep.
      assert (ESK1 : skipn (Z.to_nat (j + 1)) bl = rest).
      { rewrite Z2Nat.inj_add by lia. rewrite Nat.add_comm, <- skipn_skipn, ESK. reflexivity. }
      if_cases KE; zify_cond KE.
      - assert (RN : rest = []).
        { apply length_zero_iff_nil. apply (f_equal (@length Z)) in ESK1. rewrite length_skipn in ESK1.
          unfold ZIface.zlength in *. lia. }
        apply (KONT g' (j + 1) y5 y17). rewrite RN. reflexivity.
      - zstep. if_cases KG; zify_cond KG.
        + rewrite <- ESK1 in KONT.
          apply (IH (Z.to_nat (ZIface.zlength bl - (j + 1))) ltac:(lia) (j + 1) g' y5 y17 Q eq_refl ltac:(lia) ltac:(lia) KONT).
        + assert (G4 : g' = 4) by lia. rewrite G4 in *. zstep.
          apply (KONT 4 (j + 1) y5 y17). destruct rest; reflexivity. }
    (* beq a7,a6 *)
    zstep. if_cases KB; zify_cond KB.
    - (* addiw a1,a1,1 *)
      zstep. rewrite (swrap32_small (g + 1)) by lia.
      apply (TAIL (g + 1)); [unfold ss_next; rewrite KB, Z.eqb_refl; reflexivity| lia].
    - (* snez a6,a6 ; subw a1,a5,a1 ; addi a6,a6,-1 ; and a1,a6,a1 ; j *)
      zstep. zstep. zstep. zstep. zstep. rewrite (uneq_val g b Hg ltac:(lia)).
      apply (TAIL (if negb (b =? 0) then 0 else 4 - g)).
      + unfold ss_next. rewrite (proj2 (Z.eqb_neq b _)) by (intros E; apply KB; symmetry; exact E). reflexivity.
      + destruct (negb (b =? 0)); lia.
  Qed.
End BLoop.

(** sync_tail when the search did not find the pattern *)
Lemma sync_tail_err : forall iv s1 inb z G N, InflateSync.syncsearch (is_have s1) inb = (G, N) -> G <> 4 ->
  sync_tail iv s1 (mkZCall inb 0 z)
  = (iset_have s1 G, ZIface.mkZRet N [] (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z) Z_DATA_ERROR).
Proof.
  intros iv s1 inb z G N ES G4. unfold sync_tail. cbv beta zeta. cbn [zc_input zc_strm]. rewrite ES.
  cbn [is_have iset_have]. rewrite (proj2 (Z.eqb_neq G 4) G4). reflexivity.
Qed.

(** pre_sync's projections: SYNC; flags, wrap, check, head and the blocks kept *)
Lemma pre_sync_keep : forall s,
  is_mode (pre_sync s) = (if negb (is_mode s =? SYNC) then SYNC else is_mode s)
  /\ is_flags (pre_sync s) = is_flags s /\ is_wrap (pre_sync s) = is_wrap s /\ is_check (pre_sync s) = is_check s
  /\ is_head (pre_sync s) = is_head s /\ is_wbits (pre_sync s) = is_wbits s
  /\ is_self_blk (pre_sync s) = is_self_blk s /\ is_window_blk (pre_sync s) = is_window_blk s.
Proof.
  intros s. unfold pre_sync. destruct (negb (is_mode s =? SYNC)); [| repeat split].
  cbv zeta. rewrite ZSeqSync.sync_drain_sd.
  cbn [is_hold is_bits iset_hold iset_bits iset_mode is_mode].
  destruct (ZSeqSync.sync_sd _ _ _ _) as [[h b] buf]. cbn [fst snd].
  destruct (InflateSync.syncsearch _ buf) as [got x]. destruct s; repeat split.
Qed.

(** the twin's pre_sync keeps the model's search count: in SYNC by SEQ's last conjunct (the respec); outside it
    the drain reads hold / bits only *)
Lemma pre_sync_have : forall s1 s2, InflateIeq.SEQ s1 s2 -> is_have (pre_sync s2) = is_have (pre_sync s1).
Proof.
  intros s1 s2 SQ. pose proof SQ as (CORE & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HV).
  unfold InflateIeq.icoreq in CORE.
  injection CORE as Emode _ _ _ _ _ _ _ _ _ _ _ _ Ehold Ebits _ _ _ _ _ _.
  unfold pre_sync. rewrite Emode. destruct (is_mode s1 =? SYNC) eqn:MS; cbn [negb].
  - apply HV. apply Z.eqb_eq. exact MS.
  - cbv zeta. rewrite !ZSeqSync.sync_drain_sd. cbn [is_hold is_bits iset_hold iset_bits iset_mode].
    rewrite Ehold, Ebits.
    destruct (ZSeqSync.sync_sd _ _ _ _) as [[h b] buf]. cbn [is_have iset_have].
    destruct (InflateSync.syncsearch 0 buf) as [got x]. reflexivity.
Qed.

(** the -3 exit in the model, both twins: the search from the same count, then Z_DATA_ERROR; the states stay SEQ
    (ZSeqSync.SEQ_inflateSync on the two calls) *)
Lemma sync_err_seq : forall ist st' inb z G N,
  InflateIeq.SEQ ist st' -> InflateInvW.WCL ist ->
  Inflate.inflateStateCheck ist = false -> (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false ->
  InflateSync.syncsearch_loop inb (is_have (pre_sync st')) 0 = (G, N) -> G <> 4 ->
  InflateSync.inflateSync_m ivar_16 ist (mkZCall inb 0 z)
    = (iset_have (pre_sync ist) G, ZIface.mkZRet N [] (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z) Z_DATA_ERROR)
  /\ InflateIeq.SEQ (iset_have (pre_sync ist) G) (iset_have (pre_sync st') G).
Proof.
  intros ist st' inb z G N SQ WC CKF NBUF ESS G4.
  pose proof SQ as (CORE & _). unfold InflateIeq.icoreq in CORE.
  injection CORE as Emode _ _ _ _ _ _ _ _ _ _ _ _ _ Ebits _ _ _ _ _ _.
  assert (EH : is_have (pre_sync st') = is_have (pre_sync ist)) by (apply pre_sync_have; assumption).
  assert (ES1 : InflateSync.syncsearch (is_have (pre_sync ist)) inb = (G, N)) by (unfold InflateSync.syncsearch; rewrite <- EH; exact ESS).
  assert (ES2 : InflateSync.syncsearch (is_have (pre_sync st')) inb = (G, N)) by (unfold InflateSync.syncsearch; exact ESS).
  assert (CK2 : Inflate.inflateStateCheck st' = false) by (unfold Inflate.inflateStateCheck in *; rewrite Emode; exact CKF).
  assert (NB2 : (ZIface.zlength inb =? 0) && (is_bits st' <? 8) = false) by (rewrite Ebits; exact NBUF).
  assert (M1 : InflateSync.inflateSync_m ivar_16 ist (mkZCall inb 0 z)
               = (iset_have (pre_sync ist) G, ZIface.mkZRet N [] (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z) Z_DATA_ERROR)).
  { rewrite (sync_m_split ivar_16 ist (mkZCall inb 0 z) CKF NBUF). exact (sync_tail_err ivar_16 (pre_sync ist) inb z G N ES1 G4). }
  assert (M2 : InflateSync.inflateSync_m ivar_16 st' (mkZCall inb 0 z)
               = (iset_have (pre_sync st') G, ZIface.mkZRet N [] (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z) Z_DATA_ERROR)).
  { rewrite (sync_m_split ivar_16 st' (mkZCall inb 0 z) CK2 NB2). exact (sync_tail_err ivar_16 (pre_sync st') inb z G N ES2 G4). }
  destruct (ZSeqSync.SEQ_inflateSync ivar_16 ist st' (mkZCall inb 0 z) SQ (fun _ W0 => proj2 (proj2 (WC W0)))) as (_ & SQ2).
  rewrite M1, M2 in SQ2. cbn [fst] in SQ2. split; [exact M1| exact SQ2].
Qed.

(** the search's `got == 4` test as the stepper leaves it *)
Lemma got_eq4 : forall g, 0 <= g < 2^32 ->
  Z.land (bv_swrap 32 (bv_unsigned (sx32 (Z_to_bv 64 g)) + 0)) 18446744073709551615 = 4 -> g = 4.
Proof.
  intros g Hg. rewrite Z.add_0_r. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_half_modulus. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 / 2) with 2147483648. change (2 ^ 64) with 18446744073709551616.
  rewrite (Z.mod_small g) by lia. destruct (Z_lt_le_dec g 2147483648) as [Hs|Hs]; intros H; Z.div_mod_to_equations; lia.
Qed.

(** pre_sync always lands in SYNC *)
Lemma pre_sync_ck : forall s, Inflate.inflateStateCheck (pre_sync s) = false.
Proof.
  intros s. unfold Inflate.inflateStateCheck. destruct (pre_sync_keep s) as (EM & _). rewrite EM.
  destruct (is_mode s =? SYNC) eqn:E; cbn [negb]; [apply Z.eqb_eq in E; rewrite E|]; reflexivity.
Qed.

(** ** the reset arm (got = 4): inflateReset on wrap & ~4 (0 when flags is -1), flags kept, wbits 0 -> 15 (iv_16), TYPE *)
Definition wr_sync (s : inflate_state) : Z := if is_flags s =? -1 then 0 else Z.land (is_wrap s) (Z.lnot 4).
Definition w15 (w : Z) : Z := if w =? 0 then 15 else w.
Definition sync_ok_st (s : inflate_state) : inflate_state :=
  iset_mode (iset_flags (ZiReset2Rep.ir2_post s (wr_sync s) (w15 (is_wbits s))) (is_flags s)) TYPE.
Definition sync_ok_zz (s : inflate_state) (z1 : zstrm) : zstrm :=
  ZIface.zs_set_total_in (zs_total_in z1) (ZIface.zs_set_total_out (zs_total_out z1) (ZiResetU.zrk (iset_wrap s (wr_sync s)) z1)).
Definition sync_ok_z (s : inflate_state) (z : zstrm) (N : Z) : zstrm :=
  sync_ok_zz s (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z).

(** the flags test (beq against -1, 64-bit) and the wrap mask (andi -5), as the stepper leaves them *)
(* zlib 1.4: the hooked row's cut (enter14_pre, sync14_buf / sync14_miss / sync14_hit, sync14_reset_run) lives in
   DP/Zi/ZiSync14P *)

Lemma flags_m1 : forall f, -2^31 <= f < 2^31 -> Z.land f 18446744073709551615 = 18446744073709551615 -> f = -1.
Proof.
  intros f Hf H. assert (E : Z.land f 18446744073709551615 = f mod 2^64) by (change 18446744073709551615 with (Z.ones 64); apply Z.land_ones; lia).
  rewrite E in H. Z.div_mod_to_equations. lia.
Qed.

Lemma and5_mod : forall w,
  bv_unsigned (Z_to_bv 64 (Z.land (Z.land w 18446744073709551615) 18446744073709551611)) mod 2^32 = Z.land w (Z.lnot 4) mod 2^32.
Proof.
  intros w. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  replace 18446744073709551611 with (Z.lnot 4 mod 2^64) by reflexivity.
  change 18446744073709551615 with (Z.ones 64). rewrite (Z.land_ones w 64) by lia.
  apply Z.bits_inj'. intros n Hn. destruct (Z.lt_ge_cases n 32) as [Lt|Ge].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.land_spec. rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma wr_sync_range : forall s, -2^31 <= is_wrap s < 2^31 -> -2^31 <= wr_sync s < 2^31.
Proof.
  intros s Hw. unfold wr_sync. destruct (is_flags s =? -1); [lia|].
  apply ZiUpdU.land_signed32; [exact Hw| reflexivity].
Qed.

(** a word whose low 32 bits are an int's: its zero extension is zero iff the int is *)
Lemma low32_zero : forall (a : word) v, bv_unsigned a mod 2^32 = v mod 2^32 -> -2^31 <= v < 2^31 ->
  (bv_unsigned a mod 2^32 = 0 <-> v = 0).
Proof. intros a v E Hv. rewrite E. split; intros H; [Z.div_mod_to_equations; lia| subst v; reflexivity]. Qed.

Lemma reset16 : forall s z, Inflate.inflateStateCheck s = false ->
  Inflate.inflateReset ivar_16 s z = (ZiResetU.rk_upd (ZiResetU.rw_upd s), ZiResetU.zrk s z, Z_OK).
Proof.
  intros s z CK. assert (CK' : Inflate.inflateStateCheck (ZiResetU.rw_upd s) = false) by exact CK.
  unfold ZiResetU.rw_upd in CK'. unfold Inflate.inflateReset. rewrite CK. cbv zeta.
  unfold Inflate.inflateResetKeep. rewrite CK'. unfold Inflate.auxp. change (iv_aux ivar_16) with true. cbv beta iota zeta.
  unfold ZiResetU.rk_upd, ZiResetU.zrk, ZiResetU.rw_upd. reflexivity.
Qed.

(*                    the 1.3.1 row's found path in the model (sync_tail_ok, sync_ok_seq) is gone: it stated the
   PURE row InflateSync.inflateSync_m's reset arm through ZiReset2Rep.ir2_post, whose 1.4 text also moves the
   requested pair, so the two no longer agree (build q16, l.505), and the driver's row at 1.4 is the HOOKED
   V14.inflateSync_m. Its found path is DP/Zi/ZiSync14P's sync14_hit / sync14_reset_run / sync14_fin_seq *)

(** a new have keeps the ranges when it fits 32 bits *)
Lemma isk_ranges_have : forall s g, ZiRepP.isk_ranges s -> 0 <= g < 2^32 -> ZiRepP.isk_ranges (iset_have s g).
Proof. intros s g R Hg. destruct s. unfold ZiRepP.isk_ranges in *. cbn in *. intuition. Qed.

(** a C4 cell holds the low 32 bits only *)
Lemma cell4_recast : forall (m : mem) a (x : word) v, rw_cells psegs m a [C4 x] -> bv_unsigned x mod 2^32 = v mod 2^32 ->
  MemRel.cell psegs m a 4 v.
Proof.
  intros m a x v H E. apply CellBridge.rw_cells_C4_cell in H. apply CellBridge.cell_ov in H. apply CellBridge.cell_ov.
  rewrite H. f_equal.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.Z_to_le_bytes_mod 4 (bv_unsigned x) 32) by (change (Z.of_nat 4) with 4; lia).
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.Z_to_le_bytes_mod 4 v 32) by (change (Z.of_nat 4) with 4; lia).
  rewrite E. reflexivity.
Qed.

Lemma rw_C4_recast : forall (m : mem) a (x : word) v, rw_cells psegs m a [C4 x] -> bv_unsigned x mod 2^32 = v mod 2^32 ->
  0 <= a -> a + 4 <= 2^64 -> rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a x v H E A0 A1. pose proof H as (_ & HW). split; [| exact HW].
  apply (CellBridge.cell_ro_cells_C4 psegs); [exact (cell4_recast m a x v H E)| lia| lia].
Qed.

(** the tail's stores, as the stepper leaves them: avail_in - count (subw), the count zero-extended (slli / srli 32),
    total_in + count *)
Lemma avail_sub_mod : forall n N, 0 <= N <= n -> n < 2^32 ->
  bv_unsigned (Z_to_bv 64 (bv_swrap 32 (bv_unsigned (sx32 (Z_to_bv 64 n)) - N))) mod 2^32 = (n - N) mod 2^32.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiSyncLemP ()) [] "#$Tfp%1p%2p%3p%4p'2g0000S10Q10g000NS11g000iS12g001ES13f0O2S14Q12f0f1O2O!s@$cS15f2g002?g002\S16g003:S17g003_S18O1O1S19Q16Q17!s%1!sB&:O1S1;!s2%<O1S1=O2S1>!t0$4DS1?!te%4bS1@g005HS1A!sf$!sS$BO1S1Cg005fS1DQ1A!s>&Eg009;S1Fg006MS1GQ!sL$77S1HQ1CQ1DQ1EQ!s=$Q!s8$f3O2S1IO2S1JO2S1KO2O2S1Lf2!s/%MO2!tW%<QS1N!s1%8[S1Of0Q1>O2Q1OQ1Ff4!sn%P!s:$S1QO3i201zpB0120Q!uC$Q1@!tD$K!sx$Q!ss$!sd$@!tg-Ff0f3O!tJ$!t,&QO3!sl5!t<%R!sn>!s5/f0O2O2!s~Af3!ss1O!sj$Og009XS1S!s4%!s+'Sf0!xH7!s%_BO1!s$SS1TO1S1UO2!t['!s6$VO1S1WO2Q!s@/!s%~Q1V!tzE!s$CS1X!wh%!u+&!u6,X!s5+OQ1P!s1$!y$3Ff3f!zk$Y!x28Q!x,54!t57!tM@f0!tD'g00:5f3!sF$g00:\S1ZQ1!s8'Q12Q1U!z&%Q!s?%4!s?/4O2!tpH5!tp84!tp>Q1Ff5f4O2O3f0Q15!si&g00;WS1[!t;?6!t;85!t;>S1\g00<8S1]!uE'WQ13O3S1^O1S1_!u[-!tC:7!tC86!tC9S1`Q1Sg00<kS1aQ1Wg00=HS1bQ1`!y&%!y7%!s3'O3pB1000S1cg00=eS1d!sC'S1eQ15Q13!s4&fQ11!wc$3!wYB8!u#87!u#;g!t-&hO2!t>$h!ti&!tg'ig00>LS1jQ!sQ+k!sO$!vg$2S1l!tg$!s7%!tg@9!tg88!tg;m!t<&nO!zS%n!t>$!tg,og00?3S1pQ!sQ+qQ1^!x@'b!tY?:!tY89!tY;r!s8&3!wv,sg00?YS1tQ!sD&S1u!tL-!v#@;!tL8:!tL;v!s8&v!tL,w!uV$!s?%S1x!tAE<!tA8;!tA9!s}&y!s}$[!sz<=!sz8<!u=;zQ!};,X!};&{O1S1|!s<'!t6:>!t68=!t64S1}!sd$a!t-$bQ1}!sP$O!}%%!s3'!vc,~Q1d!s>'S20!||'!s4$1!||1!th:?!th8>!th52!u{&23O!|t$2!t6%!{3+24Q1jQ!sL+5!tZ$!vC$2S26!|o'X!tZ?@!tZ8?!tZ67!t4&!}0$2Q28!|g129Q1pQ!sL+:Q1{!|b-!tL:A!tL8@!tL6;!yy&!|Z,2<Q1tQ!s?&S2=!t?-!ue=B!t?8A!t?6>!t?%2>!t?,?Q1bQ!s?&S2@!t9BC!t98B!t94!su&A!|E'!so4D!so8C!so/S2BQ!#:4+!sh4E!sh8D!ub+C!{g'W!uX$C!sP$O!{g$!s3+!u},DQ1d!s>'S2EQ!#9Z2!tM4F!tM8E!tM+F!sq&GO!{L%G!tA&!t?'H!{L$!sL'IQ!#922!t?4G!t?8F!t?+J!sq&KO!{1%K!{12L!{1$!sL'M!#8m0!t<4H!t<8G!t<+N!sA&!zy-O!zy$!s?%S2P!#8P0!t/4I!t/8H!t/+Q!sA%2Q!t/,R!x7$!s?%S2S!t%<J!t%8IO!yr0T!#7x1fK!s\7S2UQ!#7;3fL!sQ2S2V!#6l/2V!sc$O!z'%!s3'!u?,W!z'$!s>%S2XQ!#6a9fM!t64Y!sZ&ZO!yl%Z!t&&!t$'[!yl$!sL'\Q!#6/9fN!t$4]!sZ&^O!yU%^!yU2_!yU$!sL'`!#5`7fO!s}4a!sW$!y>0b!y>$!s?%S2c!#597fP!sp4d!sp%2d!sp,e!w3$!s?%S2f!sj3Q!x@9g!#4C'fR!y$/h!#3t-fS!tE&i!#3M0i!sS$!xH&!s3'!t`,j!xH$!s>%S2k!#3M4fT!s~&l!sJ&m!x8&!#C>$!w6,n!x8$!sL'o!~~5fU!sp&p!sJ&q!x$&q!x$2r!x$$!sL's!~W2fV!sm&t!vG&!wp-u!wp$!s?%S2v!~02fW!s`&w!s`%2w!s`,x!vK$!s?%S2y!sZ,X!w8/zQ10f5g00@?S2{g00@YS2|g00A?S2}!#If&O2Q1feS2~O1S30!u|$4Q15f0!sD&S31f=Q2{Q2|Q!s\&!}3%21eS32O1S33!wL+!#H2$5f8!sK&S34fEQ!t&%5!sL,@!sL%@!t1+6fMQ!sr%7!sL,H!sL%H!sr+8fU!sr&9!sL,P!sL%P!sr+:g00A`Q19Q1=O2S3;!#BM&9O2S3<!yE'=!y0%13Q1>!x<+3=!s/'>!sN'!s\$?g00BHS3@g00Bd!t&%f1O3pB0000i212HapB0121S3AQ3?Q3@!sf'!t'+pB1!sF$Bf1!vm19!vm$3<eO1S3CQ3=!x>$!s%Bg00CHS3Dg00ChS3Eg00DTS3Fg00E@S3G!sI%EiS3H!s1%FRS3IQ!s%=g00G1S3JO1O1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO2S3TQ!t>$Q!t9$Q3RO2S3U!s:1QO2S3V!s:1PO2S3W!s:1MO2S3X!s4'JO2S3YO3!s$'g00L8S3ZQ!uV'I8!s-&a!v4$WO2Q3YO3S3[!sI+GPS3\!s1%H9!s-&Z!#bS$2S3]!t9'IQ3S!s9%^O3!tb'\!s+$]Q3TO3S3_!s=4UO3S3`!s=4VO3S3a!s='W!sF4!t@%NO2S3b!t;,!ul+LO2S3c!ul,!ur,dS3d!yC%DQ3EQ3F!sb'!ti+!t[+a!tD4W!uN6XO3Q!w#/Q!vz'Q!v`'Q3^!s/'!xU+!xJ+!x?2OO2!s7'b!s:'KO2S3e!uA1Q!u<%g00MPS3fQ3EO1O3O3S3gg00N0S3h!s:$g00NPS3i!so$!s+,g00NnS3jQ10f8O2f4Q!s2%<O2O4f2!sQ'!s:$:O2f6g00OLS3kQ10O1O4O4f1!sv/!sQ&9O2f5Q!sL+f3!sD0;O2f7!sD,O4O4S3lg00OjS3m!s<$g00PHS3ng00PlS3o!s;'QWS3pg00R6S3qQ3qg00RVS3rQ3nQ!sL&Q3pQ!sB$Q3rg00X?S3s!sB:SZS3t!sB:T>S3u!v@%TiS3vQ!{{&S3wg00XcS3xQ!s<&3O2S3yO4g00VVS3zO7O6S3{g00W]S3|Q3qO1Q!t79Q!t2'YJS3}!s1%V3S3~!t#$!#l?%2S40!t:'UO2S41O3Q3xQ!sW'YmS42!v}$wQ!s`,7g0086S43!#m+&44O1O2O3!sJ,43!t2+1S45!t9%6O3O4Q!u<$8S47Q!u7+!w$8!s=<!w:8!u|@!uY'XO2S48!uW$y!tX'6S49Q!viJZPS4:Q10Q46Q!vI0Q!vD%48!ux&43Q!uk%!v2,;O2S4;!ux0<!ux[{!u#H!ti'!u$%;!ti,!xi'=O3!u=8!x[+43Q1:!u=044O2S4>!u=0?!u=Z!w>J!u7'>!w9E!zO'!w>/:O2S4@!u#0A!u#Bg00S6S4B!y~Vyg00ULS4C!tM'8O2S4D!tK&S4E!uaBDg00W6S4FQ3w!u$'7S4G!y@~!tF$@!xr=5!vl$4D!va0H!t_D!t=@0Q4FQ41!sw&!srC!wPYQ4CQ4=!t1+!t^@=!sS$0!w8+!vTJDQ3x!z]'0Q4=!vA0IO8!s$/g00[W!ss,rO2S4Jg00\9f0f2Q2{g00\kS4Kg00]KS4LO2Q1NQ!s6%kf0f2O2Q4LO3dg00^W!ys$3f1O3O4S4Mi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!#s=$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__x9!s4$=i2>5__x10!s5$>i2?!s5$!t\%?i2@!s5$!t]%!#_s$!s%D^g00_6S4N!#J8%4O!#Q|+!#RW&!#Qy%f<!#j{$!#Ng'4PQ1{Q!sa,Q!#X9'!#k`'!#W~%!sa$9!sa/RQ!t8-Q1Ff:!#t-,!t?';!#o=$!s\,SQ!t3/9!t32:!#qU$!sU,T!#M^+4!#M^$4!#M^&4U!tO+f9!t@,:!#tA$!si,VQ15!#ti'!ss'9O2Q12f9!tk$!#x-%f8!ta$!v?1W!#M2'!s+G125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0f:fAf9fHf@fOfGfVfNfafbfUf?fFfMfTf4f[f\f`ODi2A7__arith!{E$Ai2B7__sat25!s7$Bi2C!s7&4!s7$C!s='D2H0!s2$Di2E2H!sU%Ei2F3H1!s?%Fi2G3H1!s@%Gi2H3H2!s@%Hi2I2r3!s2$Ii2J2q!s2%Ji2K3H2!s3%Ki2L3H22!s3$Li2M3H21!s3$M!sk'N3H19!s3$Ni2O2r!sR%Oi2P2q!s2%Pi2Q3H18!s3$Qi2R3H17!s3$Ri2S3H16!s3$S!tr'T3H1!u_%Ti2U2r!t?%Ui2V2q!s2%Vi2W3H1!tr%Wi2X3H1!t:%Xi2Y3H1!sM%Y!s+$Fi2Z2H!tq%Zi2[2r!uw%[i2\2q!s2%\i2]2H!tp%]i2^2H!to%^i2_2H!tn%_!s+$Ei2`2H!tm%`i2a1r!s1$ai2b1q!s1$bi2c2H!tj%ci2d2H!ti%di2e2H!th%e!s+$Di2f1H!s1$fi2g2HspB012gf0O!{K%U!}E%\Q1cQ1eQ1iQ1kQ1oQ1qQ1sQ1uQ1wQ!#v-%!#Z?$zQ1~Q20Q24Q25Q29Q2:Q2<Q2=Q2?Q!#4<$!#l@$2BQ2DQ2EQ2HQ2IQ2LQ2MQ2OQ2PQ2RQ!#ep$!#e7$2UQ2WQ2XQ2[Q2\Q2_Q2`Q2bQ2cQ2eQ!#`A$!#_w$2hQ2jQ2kQ2nQ2oQ2rQ2sQ2uQ2vQ2xQ!#\1$2zQ10Q30Q31Q33Q34Q35Q36Q37Q38Q39Q3:Q3;Q3>Q3AQ3BQ!#WRKQ3gQ!#O9%Q3lQ!#ME%!#=&;!#=LD!#F]C!#DhD!#C1CQ!#AQD!#@:fg00_!x@$!#Jg%9O2Q1EO3S4X!#@R2!#>62Q4JQ4!~J%!{+%!{>%!#<?$!#<7$!#</$!#<#$!#;w$!#;o$:!#<9$!#<1$!#<%$!#;x$!#;o$!#;fM4PQ4RQ4SQ4TQ4UQ!#8]'>O2Q!#8+~!#8+a_f`OD!vM$A!s+$B!s+$C!s2-!sD%E!s+$F!s+$G!s+$!~r%I!s+$J!s+$K!s+$L!s+$M!sJ-N!s+$O!s+$P!s+$Q!s+$R!s+$S!sz-T!s+$U!s+$V!s+$W!s+$X!s+$!#6%%!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$!#5]%!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!#5;%!s+$f!#50+i2h1si2i1ln211112h01021112i!s'$!sV$hQ1OQ1YQ1WO2g00`6S4Y!s6%!~}<!#]F%!#\K'c!s/'e!#\m%Q3dO2Q!#[R'!#35+!#Yy,2O2f1!#Yy+S4Z!#3QB!#H2B4FQ!|u+S4[!#JL}0!#JLH0!sS$D!#N^,\!~],!tL]:!uf'0O3S4]!tZI]Q!#P:0!#3yJ!~z'5!$FO%S4^!#DG+2O2S4_Q12f2!$Iu$S4`!#qz,Ff2f3O2S4a!#kd$4a!#Ee%!#31:f0f6f7f4f5O4S4!{N%Ai2j6__sat!#=g$ji2k!s6%!#?7$k!s<%O3O6Q1Of!#o7$Q4Y!s0$!{%Le!#d&0IQ3JO1!#hN%!{6=!zrE!zEF!y&D!#UcD!{a$8!xJ[4^Q!w}%4_Q15f2!#{m/!wk5Q!w_'!w?%!wK5!#uL'!$K%$!$K2$E!$#b&!s;5RQ1bg00`YQ1EO1!#qZ$4cO2O2Q!s,%f!s1,!s,'!$Mr'Y!zT&dO3e!tI4!$L[5Q1R!sy'!so,!sd&Jg00aBS4e!$MY%O6Q1LQ!s5$Q1K!s6%!$P%+Q1M!t`%e!s3+!us/!sO/!tV+!$P~%b1Q1IO1!tU,!tW0i2l2Hn!wi$li2m2HN!s2$mi2n1!s1%ni2o1!sH%oo").
Qed.

Lemma land32_small : forall N, 0 <= N < 2^32 -> Z.land N 4294967295 = N.
Proof. intros N HN. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. exact HN. Qed.

Lemma tin_wrap : forall t N, 0 <= N < 2^32 -> bv_unsigned (Z_to_bv 64 (t + Z.land N 4294967295)) = ZIface.wrap64 (t + N).
Proof.
  intros t N HN. rewrite (land32_small N HN). rewrite Z_to_bv_unsigned. unfold ZIface.wrap64, bv_wrap, bv_modulus.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
Qed.

(** the struct cells the inlined inflateReset overwrites, any old values (H_ir2RunP.ir2_oldP's struct part, the
    one-word stores at +8 / +12 / +20 / +28 / +88 as single C4s) *)
Lemma sync_old_cells : forall (m : mem) S p s,
  IS6P.is6_scalars m S p s -> wr_at psegs m S 7176 ->
  (exists v, rw_cells psegs m (S + 8) [C4 v]) /\ (exists v, rw_cells psegs m (S + 12) [C4 v])
  /\ (exists v, rw_cells psegs m (S + 24) [C4 v]) /\ (exists v, rw_cells psegs m (S + 32) [C4 v])
  /\ (exists v, rw_cells psegs m (S + 48) [C8 v]) /\ (exists v, rw_cells psegs m (S + 56) [C8 v])
  /\ (exists v, rw_cells psegs m (S + 72) [C4 v]) /\ (exists v, rw_cells psegs m (S + 76) [C8 v])
  /\ (exists v, rw_cells psegs m (S + 96) [C8 v]) /\ (exists v, rw_cells psegs m (S + 104) [C4 v])
  /\ (exists v, rw_cells psegs m (S + 120) [C8 v]) /\ (exists v, rw_cells psegs m (S + 128) [C8 v])
  /\ (exists v, rw_cells psegs m (S + 160) [C8 v]) /\ (exists v, rw_cells psegs m (S + 7160) [C8 v]).
Proof.
  intros m S p s SC WS.
  assert (C4of : forall A v, MemRel.cell psegs m A 4 v -> S <= A -> A + 4 <= S + 7176 -> exists x, rw_cells psegs m A [C4 x])
    by (intros A v C A1 A2; eexists; eapply ZiKillP.cell_rw_C4; [exact C| exact WS| lia| lia]).
  assert (C8of : forall A v, MemRel.cell psegs m A 8 v -> S <= A -> A + 8 <= S + 7176 -> exists x, rw_cells psegs m A [C8 x])
    by (intros A v C A1 A2; eexists; eapply ZiKillP.cell_rw_C8; [exact C| exact WS| lia| lia]).
  assert (C44of : forall A A' v1 v2, MemRel.cell psegs m A 4 v1 -> MemRel.cell psegs m A' 4 v2 -> A' = A + 4 ->
                    S <= A -> A + 8 <= S + 7176 -> exists x, rw_cells psegs m A [C8 x]).
  { intros A A' v1 v2 C1 C2 EA A1 A2. subst A'. eexists. apply ZiReset2KitP.rw_cells_join44P.
    apply (proj2 (ZiReset2KitP.rw_cells_cons2P _ _ _ _ _)). split; [eapply ZiKillP.cell_rw_C4; [exact C1| exact WS| lia| lia]|].
    cbn [csize]. replace (A + Z.of_nat 4) with (A + 4) by lia. eapply ZiKillP.cell_rw_C4; [exact C2| exact WS| lia| lia]. }
  split; [eapply C4of; [exact (IS6P.is6_mode _ _ _ _ SC)| lia| lia]|].
  split; [eapply C4of; [exact (IS6P.is6_last _ _ _ _ SC)| lia| lia]|].
  split; [eapply C4of; [exact (IS6P.is6_havedict _ _ _ _ SC)| lia| lia]|].
  split; [eapply C4of; [exact (ZiReset2KitP.is6_dmaxP _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6P.is6_total _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6P.is6_head _ _ _ _ SC)| lia| lia]|].
  split; [eapply C4of; [exact (IS6P.is6_wsize _ _ _ _ SC)| lia| lia]|].
  split; [eapply C44of; [exact (IS6P.is6_whave _ _ _ _ SC)| exact (IS6P.is6_wnext _ _ _ _ SC)| lia| lia| lia]|].
  split; [eapply C8of; [exact (IS6P.is6_hold _ _ _ _ SC)| lia| lia]|].
  split; [eapply C4of; [exact (IS6P.is6_bits _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6P.is6_lencode _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6P.is6_distcode _ _ _ _ SC)| lia| lia]|].
  split; [eapply C8of; [exact (IS6P.is6_next _ _ _ _ SC)| lia| lia]|].
  eapply C44of; [exact (IS6P.is6_sane _ _ _ _ SC)| exact (IS6P.is6_back _ _ _ _ SC)| lia| lia| lia].
Qed.

(** the drain's bit arithmetic: lwu of the 32-bit count, andi -8 *)
Lemma bits_u : forall b, 0 <= b < 2^32 -> bv_unsigned (zx32 (Z_to_bv 64 b)) = b.
Proof.
  intros b Hb. unfold zx32. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite (Z.mod_small b (2^64)) by lia. rewrite (Z.mod_small b (2^32)) by lia. apply Z.mod_small. lia.
Qed.

Lemma land_m8 : forall b, 0 <= b < 2^64 -> Z.land b 18446744073709551608 = 8 * (b / 8).
Proof.
  intros b Hb.
  replace 18446744073709551608 with (Z.shiftl (Z.ones 61) 3) by reflexivity.
  replace (8 * (b / 8)) with (Z.shiftl (Z.shiftr b 3) 3) by (rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia).
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, !Z.shiftl_spec by lia.
  rewrite Z.testbit_ones by lia.
  destruct (Z.lt_ge_cases i 3) as [L3|G3].
  - rewrite (Z.testbit_neg_r (Z.shiftr b 3) (i - 3)) by lia.
    replace (0 <=? i - 3) with false by (symmetry; apply Z.leb_gt; lia). apply andb_false_r.
  - rewrite Z.shiftr_spec by lia. replace (i - 3 + 3) with i by lia.
    replace (0 <=? i - 3) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
    destruct (Z.lt_ge_cases i 64) as [L64|G64].
    + replace (i - 3 <? 61) with true by (symmetry; apply Z.ltb_lt; lia). apply andb_true_r.
    + replace (i - 3 <? 61) with false by (symmetry; apply Z.ltb_ge; lia). rewrite andb_false_r.
      rewrite <- (Z.mod_small b (2^64)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** ** the drain's frame: the 4-byte search buffer is bytes 4 .. 7 of the frame's 8-byte pad *)
Lemma munch_add_sync : forall (m m' : mem) a b S, munch [(a, b)] m m' ->
  munch [(a, b); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m'.
Proof. intros m m' a b S H. eapply munch_weaken; [| exact H]. intros x Hx. cbn [outside] in *. tauto. Qed.

Lemma frame_split4 : forall (m : mem) A j rest, rw_cells psegs m A (CB 8 j :: rest) ->
  exists p b4 b5 b6 b7, length p = 4%nat /\ rw_cells psegs m A (CB 4 p :: C1 b4 :: C1 b5 :: C1 b6 :: C1 b7 :: rest).
Proof.
  intros m A j rest H. pose proof H as ((WF & _) & _). cbn [cells_wf cell_wf] in WF. destruct WF as (LJ & WFR).
  destruct j as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 j]]]]]]]]]; cbn [length] in LJ; try discriminate LJ.
  exists [x0; x1; x2; x3], x4, x5, x6, x7. split; [reflexivity|].
  eapply rw_cells_recast; [exact H| cbn [cells_wf cell_wf length]; repeat split; first [exact WFR| exact I| reflexivity]| reflexivity| reflexivity].
Qed.

Lemma frame_join4 : forall (m : mem) A p b4 b5 b6 b7 rest, length p = 4%nat ->
  rw_cells psegs m A (CB 4 p :: C1 b4 :: C1 b5 :: C1 b6 :: C1 b7 :: rest) ->
  rw_cells psegs m A (CB 8 (p ++ [b4; b5; b6; b7]) :: rest).
Proof.
  intros m A p b4 b5 b6 b7 rest LP H. pose proof H as ((WF & _) & _). cbn [cells_wf cell_wf] in WF.
  eapply rw_cells_recast; [exact H| | | ].
  - cbn [cells_wf cell_wf]. rewrite length_app, LP. split; [reflexivity| tauto].
  - cbn [cells_bytes cbytes]. rewrite <- app_assoc. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma zx32_u : forall v, bv_unsigned (zx32 v) = bv_unsigned v mod 2^32.
Proof.
  intros v. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  apply Z.mod_small. pose proof (Z.mod_pos_bound (bv_unsigned v) (2^32) ltac:(lia)). lia.
Qed.

Lemma land1_mod32 : forall x, Z.land (x mod 2^32) 1 = Z.land x 1.
Proof. intros x. change 1 with (Z.ones 1). rewrite !Z.land_ones by lia. Z.div_mod_to_equations. lia. Qed.

Lemma tin_bv : forall t N, 0 <= N < 2^32 -> Z_to_bv 64 (t + Z.land N 4294967295) = Z_to_bv 64 (ZIface.wrap64 (t + N)).
Proof. intros t N HN. rewrite <- (tin_wrap t N HN). rewrite Z_to_bv_bv_unsigned. reflexivity. Qed.

(** the reset arm's z_stream reads the state only through the new wrap *)
Lemma sync_ok_z_wr : forall a b z N, wr_sync a = wr_sync b -> sync_ok_z a z N = sync_ok_z b z N.
Proof. intros a b z N E. unfold sync_ok_z, sync_ok_zz, ZiResetU.zrk. cbn [is_wrap iset_wrap]. rewrite E. reflexivity. Qed.

(** srep_inf_at after the tail's stores: have (S + 156), next_in / avail_in / total_in (pv .. pv + 24) *)
Lemma srep_at_have_tin : forall (mX m2 : mem) L HA pv z s S W h0 G N (ni ai : word),
  ZiRepP.srep_inf_at mX L HA pv z s S W h0 ->
  munch [(S + 156, S + 160); (pv, pv + 24)] mX m2 -> wmono psegs mX m2 ->
  0 <= G < 2^32 -> 0 <= N < 2^32 ->
  rw_cells psegs m2 (S + 156) [C4 (sx32 (Z_to_bv 64 G))] ->
  rw_cells psegs m2 (pv + 0) [C8 ni] -> rw_cells psegs m2 (pv + 8) [C4 ai] ->
  rw_cells psegs m2 (pv + 16) [C8 (Z_to_bv 64 (zs_total_in z + Z.land N 4294967295))] ->
  ZiRepP.srep_inf_at m2 L HA pv (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z) (iset_have s G) S W h0.
Proof.
  intros mX m2 L HA pv z s S W h0 G N ni ai SAt MU WM RG RN HV N0 N8 T16.
  pose proof SAt as (ZS & GZ & SC & _ & _ & RG0 & _ & _ & APt & IV).
  pose proof IV as (S8 & (S0 & _) & SHI & _). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SHI.
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _ & PVH).
  destruct APt as (APS & APW). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in APS, APW.
  pose proof (munch_agP _ mX m2 MU) as AGm.
  assert (HC4 : MemRel.cell psegs m2 (S + 156) 4 G).
  { apply (cell4_recast m2 _ _ G HV). pose proof (zext_sx32 G RG) as E. change 4294967295 with (Z.ones 32) in E.
    rewrite Z.land_ones in E by lia. rewrite E. symmetry. apply Z.mod_small. exact RG. }
  eapply srep_inf_at_updWP with (Wr := [(S + 156, S + 160); (pv, pv + 24)]);
    [exact SAt| exact AGm| exact WM| | | | | | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
    | reflexivity| | exact IV].
  - intros x Hx. cbn [outside]. split; [lia| split; [lia| exact I]].
  - intros WNZ x Hx. destruct (APW WNZ) as (APWP & APWS). cbn [outside]. split; [lia| split; [lia| exact I]].
  - rewrite <- (tin_wrap (zs_total_in z) N RN).
    eapply zsrep_tin_cur; [exact ZS| | rewrite Z.add_0_r in N0; exact N0| exact N8| exact T16].
    intros x Hx. apply AGm; [lia| cbn [outside]; split; [lia| split; [lia| exact I]]].
  - exact GZ.
  - eapply is6_fupdWP; [exact SC| lia| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; lia| exact AGm|].
    unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdWP].
    fupdWP_go ltac:(exact HC4).
  - apply isk_ranges_have; [exact RG0| exact RG].
Qed.

(** ** the reset arm's state on the twin side *)
Lemma sync_ok_proj : forall a, is_mode (sync_ok_st a) = TYPE /\ is_wrap (sync_ok_st a) = wr_sync a
  /\ is_flags (sync_ok_st a) = is_flags a /\ is_wbits (sync_ok_st a) = w15 (is_wbits a).
Proof. intros a. repeat split; reflexivity. Qed.

Lemma isk_ranges_sync : forall s, ZiRepP.isk_ranges s -> ZiRepP.isk_ranges (sync_ok_st s).
Proof.
  intros s RG. pose proof RG as RG0. unfold ZiRepP.isk_ranges in RG0.
  destruct RG0 as (_ & _ & RW & _ & _ & _ & _ & _ & RB & _).
  pose proof (wr_sync_range s RW) as WRR.
  assert (W15 : 0 <= w15 (is_wbits s) < 2^32) by (unfold w15; destruct (is_wbits s =? 0); lia).
  unfold ZiRepP.isk_ranges in *. unfold sync_ok_st, ZiReset2Rep.ir2_post. ZiReset2Rep.ir2p.
  unfold HEAD, SYNC, TYPE. ZiResetU.conj_map2 RG.
Qed.

Lemma isk_inv_sync : forall s S W, ZiRepP.isk_inv s S W -> (W <> 0 -> is_wbits s <> 0) -> ZiRepP.isk_inv (sync_ok_st s) S W.
Proof.
  intros s S W (I1 & I2 & I3 & I4 & I5 & _) KW. unfold ZiRepP.isk_inv. unfold sync_ok_st, ZiReset2Rep.ir2_post. ZiReset2Rep.ir2p.
  split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|].
  split; [intros WNZ; unfold w15; rewrite (proj2 (Z.eqb_neq _ _) (KW WNZ)); exact (I5 WNZ)|].
  split; [left; reflexivity|]. split; intros H; exfalso; apply H; reflexivity.
Qed.

(* zlib 1.4: the tail's lemmas after the hooked inflateReset returned (isk_ranges_fin, isk_inv_fin, srep_at_fin) live
   in DP/Zi/ZiSync14P *)
(** ** the drain arm (outside SYNC): the bit buffer's whole bytes, low first *)
Fixpoint drain_bytes (h : Z) (n : nat) : list Z :=
  match n with O => [] | S n' => Z.land h 255 :: drain_bytes (Z.shiftr h 8) n' end.

Lemma sync_sd_drain : forall n h acc,
  ZSeqSync.sync_sd (S n) h (8 * Z.of_nat n) acc = (Z.shiftr h (8 * Z.of_nat n), 0, acc ++ drain_bytes h n).
Proof.
  assert (STEP : forall f h b acc, ZSeqSync.sync_sd (S f) h b acc
                   = if Z.leb 8 b then ZSeqSync.sync_sd f (Z.shiftr h 8) (b - 8) (acc ++ [Z.land h 255]) else (h, b, acc))
    by reflexivity.
  induction n as [|n IH]; intros h acc.
  - rewrite STEP. change (8 * Z.of_nat 0) with 0. change (8 <=? 0) with false. cbv iota.
    rewrite Z.shiftr_0_r, app_nil_r. reflexivity.
  - rewrite STEP. rewrite (proj2 (Z.leb_le 8 (8 * Z.of_nat (S n)))) by lia. cbv iota.
    replace (8 * Z.of_nat (S n) - 8) with (8 * Z.of_nat n) by lia. rewrite IH.
    rewrite Z.shiftr_shiftr by lia. replace (8 + 8 * Z.of_nat n) with (8 * Z.of_nat (S n)) by lia.
    cbn [drain_bytes]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma drain_bytes_len : forall n h, ZIface.zlength (drain_bytes h n) = Z.of_nat n.
Proof. unfold ZIface.zlength. induction n as [|n IH]; intros h; [reflexivity|]. cbn [drain_bytes length]. rewrite Nat2Z.inj_succ, IH. lia. Qed.

Lemma drain_bytes_range : forall n h, Forall (fun b => 0 <= b < 256) (drain_bytes h n).
Proof.
  induction n as [|n IH]; intros h; cbn [drain_bytes]; constructor; [| apply IH].
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

(** the drain loop's arithmetic as the stepper leaves it (srl / srli on 64-bit values, sb of the low byte) *)
Lemma land64_id : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof. intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx. Qed.

Lemma shr_range : forall x k, 0 <= x < 2^64 -> 0 <= k -> 0 <= Z.shiftr x k < 2^64.
Proof.
  intros x k Hx Hk. rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; [lia| apply Z.pow_pos_nonneg; lia]|].
  apply (Z.le_lt_trans _ x); [apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|]; pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk); nia| lia].
Qed.

Lemma byte_of : forall x, 0 <= x < 2^64 -> Z_to_bv 8 (bv_unsigned (Z_to_bv 64 x)) = Z_to_bv 8 (Z.land x 255).
Proof.
  intros x Hx. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). change (2 ^ Z.of_N 8) with 256. rewrite (Z.mod_small x) by lia.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2^8) with 256. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma hold_drain0 : forall h b, 0 <= h < 2^b -> 0 <= b -> Z.shiftr (Z.shiftr h (b mod 8)) (8 * (b / 8)) = 0.
Proof.
  intros h b Hh Hb. rewrite Z.shiftr_shiftr by (pose proof (Z.mod_pos_bound b 8 ltac:(lia)); lia).
  replace (b mod 8 + 8 * (b / 8)) with b by (Z.div_mod_to_equations; lia).
  rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. exact Hh.
Qed.

Lemma bytes_at_firstn : forall (m : mem) A l k, bytes_at psegs m A l -> bytes_at psegs m A (firstn k l).
Proof. intros m A l k H. rewrite <- (firstn_skipn k l) in H. apply bytes_at_app in H. destruct H as [H _]. exact H. Qed.

Lemma frame_buf : forall (m : mem) A p c4 c5 c6 c7 rest, length p = 4%nat ->
  rw_cells psegs m A (CB 4 p :: C1 c4 :: C1 c5 :: C1 c6 :: C1 c7 :: rest) -> bytes_at psegs m (A + 4) [c4; c5; c6; c7].
Proof.
  intros m A p c4 c5 c6 c7 rest LP ((_ & HB) & _). cbn [cells_bytes cbytes app] in HB.
  change (p ++ c4 :: c5 :: c6 :: c7 :: cells_bytes rest) with (p ++ ([c4; c5; c6; c7] ++ cells_bytes rest)) in HB.
  apply bytes_at_app in HB. destruct HB as [_ HB]. rewrite LP in HB. change (Z.of_nat 4) with 4 in HB.
  apply bytes_at_app in HB. destruct HB as [HB _]. exact HB.
Qed.

(** pre_sync outside SYNC: SYNC, hold >> bits, bits 0, have = the search over the drained bytes *)
Lemma pre_sync_drain : forall s, is_mode s <> SYNC -> 0 <= is_bits s < 2^32 -> 0 <= is_hold s ->
  pre_sync s = iset_have (iset_bits (iset_hold (iset_mode s SYNC) (Z.shiftr (is_hold s) (is_bits s))) 0)
                 (fst (InflateSync.syncsearch 0 (drain_bytes (Z.shiftr (is_hold s) (is_bits s mod 8)) (Z.to_nat (is_bits s / 8))))).
Proof.
  intros s MS B H. unfold pre_sync. rewrite (proj2 (Z.eqb_neq _ _) MS). cbn [negb]. cbv zeta.
  rewrite ZSeqSync.sync_drain_sd. cbn [is_hold is_bits iset_hold iset_bits iset_mode is_mode].
  replace (Z.land (is_bits s) 7) with (is_bits s mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  assert (E8 : is_bits s - is_bits s mod 8 = 8 * Z.of_nat (Z.to_nat (is_bits s / 8)))
    by (rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia).
  rewrite E8.
  replace (Z.shiftr (8 * Z.of_nat (Z.to_nat (is_bits s / 8))) 3) with (Z.of_nat (Z.to_nat (is_bits s / 8)))
    by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; rewrite Z.mul_comm, Z.div_mul by lia; reflexivity).
  rewrite Nat2Z.id, sync_sd_drain. cbn [app].
  rewrite Z.shiftr_shiftr by (pose proof (Z.mod_pos_bound (is_bits s) 8 ltac:(lia)); lia). rewrite <- E8.
  replace (is_bits s mod 8 + (is_bits s - is_bits s mod 8)) with (is_bits s) by lia.
  destruct (InflateSync.syncsearch _ _) as [got x]. cbn [fst]. reflexivity.
Qed.

(** srep_inf_at after the drain's stores (mode SYNC, hold 0, bits 0, have G) and frame-only changes *)
Lemma srep_at_drain : forall (m mX : mem) L HA pv z s S W h0 SPz G,
  ZiRepP.srep_inf_at m L HA pv z s S W h0 ->
  munch [(SPz + -64, SPz); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX -> wmono psegs m mX ->
  S + 7176 <= SPz + -64 -> (pv + 112 <= SPz + -64 \/ SPz <= pv) ->
  (W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> ~ (SPz + -64 <= x < SPz)) ->
  0 <= G < 2^32 ->
  rw_cells psegs mX (S + 8) [C4 (Z_to_bv 64 16211)] -> rw_cells psegs mX (S + 96) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs mX (S + 104) [C4 (Z_to_bv 64 0)] -> rw_cells psegs mX (S + 156) [C4 (Z_to_bv 64 G)] ->
  ZiRepP.srep_inf_at mX L HA pv z (iset_have (iset_bits (iset_hold (iset_mode s SYNC) 0) 0) G) S W h0.
Proof.
  intros m mX L HA pv z s S W h0 SPz G SAt MU WM SF PVF WAP RG C8 C80 C88 C140.
  pose proof SAt as (ZS & GZ & SC & _ & _ & RG0 & _ & _ & APt & IV).
  pose proof IV as (S8 & (S0 & _) & SHI & _). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SHI.
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _ & PVH).
  destruct APt as (APS & APW). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in APS, APW.
  pose proof (munch_agP _ m mX MU) as AGm.
  pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ C8) as K8. pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ C80) as K80.
  pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ C88) as K88. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ C140) as K140.
  rewrite !unsigned_lit in K8, K80, K88 by lia. rewrite unsigned_lit in K140 by lia.
  eapply srep_inf_at_updWP with (Wr := [(SPz + -64, SPz); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)]);
    [exact SAt| exact AGm| exact WM| | | | | | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
    | reflexivity| | exact IV].
  - intros x Hx. cbn [outside]. repeat split; lia.
  - intros WNZ x Hx. destruct (APW WNZ) as (APWP & APWS). pose proof (WAP WNZ x Hx) as NF. cbn [outside]. repeat split; lia.
  - apply (ZRepLawsP.zsrep_agree m mX pv S z ZS). intros x Hx. apply AGm; [lia| cbn [outside]; repeat split; lia].
  - exact GZ.
  - eapply is6_fupdWP; [exact SC| lia| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; lia| exact AGm|].
    unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdWP].
    (*                          speed (proof only; FOR G10, author          ), as          's ZiSyncFinP: the field goals
       need only these; `try`: the full context otherwise *)
    try clear - K8 K80 K88 K140 S0 SHI APS PV0 PVH SF PVF.
    fupdWP_go ltac:(first [exact K8| exact K80| exact K88| exact K140]).
  - unfold ZiRepP.isk_ranges in *. cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits
      is_wsize is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode
      is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was
      is_self_blk is_reqwrap is_reqbits iset_have iset_bits iset_hold iset_mode]. unfold HEAD, SYNC. ZiResetU.conj_map2 RG0.
Qed.

