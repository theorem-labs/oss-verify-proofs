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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require SymR2P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq InflateSync InflateInvW.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP ZRepP ZRepLawsP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZSeqSync.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP.   (*      ZiStmtDP ZiStmt2DP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require IS6P ZiRepP ZiLawsP ZiEndWalkP ZiEndWalkPProof. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require ZiKillP.   (*      ZiKillP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.   (* bf / bt, apart_of_pointwise, rclient_range_statics *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiApiKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiResetU ZiReset2Rep ZiUpdU.   (* the reset kit: rk_upd / rw_upd / zrk, ir2_post *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiReset2RepP ZiReset2KitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiSyncLemP () := KReplay.lz_vm "#$W%I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul78eq_ind_rC45stdpp9bitvector;definitions7bv_wrap!tz>N02!sjA8bv_swrap!sMA;bv_unsigned!tcBZ_to_bv!uO83iff!v5G!w~=6modulo!x&=sub!sC=addC4!sC1:!s,%_dec;Z_lt_le_dec!zL26Specif7sumbool00K!zl<!u2=7div_mod!v99not!{i82eq!{h>3mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!ud;1!u~29Datatypes:comparison!v2>7!sL%e!sG<>pow!uq$nonneg!w=84True!t3>:pow!sf&K!t};4list02I!z1'9micr!v1$:ZM!s1';!t#%Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol01!#6|?!unL5!sOK7!w<N!u3D2!sGC3!t<N2!sRN1!zFB!|e=!sF%!z:76VarMap1t!u+8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!x9C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!{L8!t|35!sJF4K!uHL1!yh>5PExpr!}2F3Op2!x38!sp2!~C=!v>%!t8J5!sm<6option!yI8!vC37!t;I!v?F!upF5!sIE4!u&F3!z><8B!sJ&!sH6!~3-CZ!sT$Checker_sou!zs?!#?u7!sF31!t@A=!t@0!sR6!}c&4f!|N5!#;t$5False!|K8!va27!#<@;9mod_small!#E8@:bv_modulus!sOA@!#Ea%!#F8+99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib3Mem4sx32!u2<4la!#Az=4ones!un=land_!sI@7add_0_rI!uf@2bv!#M]3!}-50!#NE=N00!vBW6Malloc<!s,%Blocks5blockI:!stU8ZlibSpec6zmodel6ZIface5zstrm00!syg<InflateState=i!s3%_state00C;!t/U4D17b2DP2Zi6ZiRepP;srep_inf_at!z6[5Frame5munch!~`=prod!~`?!sF$1!tRbwmonoC:!v8]5DPImg5psegs!tZ[4Step8rw_cellsI!uH[Cells4cell00K!skf2!skg1C!|9m;zs_total_in!wz`ZRepP8z!{1$hz!sqfgzh_addrC!}{s7is_head!}sb4IS6P;is6_scalars!xIXJ6S8ISLayout7is_ptrs!xOi!uj09iset!ull:is6_array!}VX2E16MemRel5!}T$!{5n7arr_len!v_w_window!t|sget!#9=h:isk_ranges!swi=isk_blocks!~1iHOOK_HDR!tmi6isk_wr!ssi9isk_apar!wSj7isk_inv!yDn?zs_set!#7U_!t%:6wrap64!#3}zave!#c68or!#Azj7IS_SIZE!u9g4Prog3blk!v-t=!#3L'_!t,w8is_wbits!t$ysize!t$ynext!t$yhave!|7n<!#Ae'out!s~rdata_typ!t~o8zs_adler!#mF9x00!#7~d5zmsgP!#4=nzs_msg!#[^C!#pN<3opp!#3_a9ZiApiKitP9munch_agP!#M0`7outside!#VZ^2wa!uNb:ZiSyncLemP<cell4_recast!s}m9zext_sx32!#tm76!#zQ$!sB<sym!#E+`4cell!xllA!#TL,_updWP!#^459SatDivModCZ_mod!#rM%!#rT8!#s<-!#Ss[9LiaTuning9zify_done!#bQE6!~Mgsrep!yEm=!#PC$tin_cur!s~m8tin_wra!~gm:is6_f!xr%!#OSb6q_strm!#3X`=disjoint_from!#5d;6of_na!#<Pt7is_mode!t#xlas!u$y!y%$!t#s;is_havedic!#@Xxflags!v-xdmax!u%xchec!#Fcxtotal!}9d8q!#U%m!vu4hold!t#x!#IWw9is_length!t%xoffse!|#yextra!xzd<codeptr!#bQx:!v|%c!#6&v;is_dist!t'x!u/&!z1x!u/'!#Qg{!w6y7is_n!#bAv!u%$di!#;<y!#Rgj!v&5!#Tjv7is_san!u$yba!#:5u6is_was!}8xreq!#@Cw!t&&bitsK!#`-:1!s@<2!#G~k6!#Gz$!#zV;3nat!#a_c!#nx+layout!sug8is6_va!#o%o3ar!#uJxlen!#Doxwor!#Cmxcode!#9nxself_blk!#P|l?!#q4+_have".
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
  ltac2:(KReplay.run1z (kr_t_ZiSyncLemP ()) [] "#%+Lp%1p%2p%3p%4p%5p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002\S17g003:S18g003_S19O1O1S1:Q17Q18!s%1!sB&;O1S1<!s2%=O1S1>O2S1?O2O2S1@g004DS1AQ!tb$6MS1Bg005HS1C!sk$!sX$DO1S1Eg00b1g0077S1FQ1Ef1O2S1GO!s,$H!sg%7]S1IQ!uF$c2S1Jg005fS1KQ1C!sr&L!uY%MQ!uB$86S1NQ!s%~!s%~!s%$!w'&OO1!s$WS1PO1S1QO1S1RO1S1S!sZE!s$AS1TO2!x|$!tk,UO2Q12f2Q1UO2S1VO2i201zpB0120Q!xj'8[S1WQ1KQ1LQ1HO2S1XQ16Q!yr&!xq$YO2S1ZO2S1[Q10Q!xX$f0!s}&\Q1VO2!s{24bS1]Q1E!s~'B!s2$GO2S1^O2S1_O2!sp+Q1WQ1MQ1ZO!tx%!sv4Q!sq$!z5%`!s]1!t+%!t8%MO2O2!sm>f1!sb/g009;S1a!s1&XS1b!sx$a!s+$bf0!|i7!s%_DO1!s$QS1cO1S1dO1S1e!xK&8Q!s6%fO1S1gO2Q!s@/!s%~Q1f!u#E!s$=S1h!s,%iO1S1j!u-+!u8,j!w|5g00:5f1!sG$g00:\S1kQ1!s8'!x4$e!y'%lO2Q!sB%2!sB/!x}$!yA+!xG&!xS03!sU$S1m!tY4!tm<2f3!s0$O!{h$5!si&g00;<S1n!t;?4!s|9!t8:S1oQ12f5!s3$pB1000S1pQ12f4!sF&q!t;?5!t;FS1r!t>,!t1'sQ1og00;WS1tQ!sG&S1ug00<8S1vg00<QS1w!|Y$jQ13O3S1xO1S1yQ!s<&!t]76!t]HzQ1bg00<kS1{Q1jg00=HS1|Q1z!sV$O!ue%!s3'O3!u&'}g00=eS1~!sC'S20Q15Q13!s4&1Q11!vL$3!vO<7!tpG2!s=%S23O2Q15Q2!t/%!v\+24g00>LS25Q!sQ+6!tX$!vI$2S27!tX$!s7%!tX:8!tXH8!t,&9O!{U$29!t/$!tX,:g00?3S2;Q!sQ+<Q1x!wk'|!tJ99!t+&=!tMC>!s=&3!wL+2?g00?YS2@Q!sD&S2A!t@-!ud::!sw&B!t@CC!s=%2C!t@,DQ1|Q!s?&S2E!t5?;!vsF!sn&F!sn$t!sh3<!shAS2GQ1v!uc'g!|$%2HO1S2I!s<'!sw1=!sw<S2J!sS${!so$|Q2J!sL$O!{f$!s3+!u~,KQ1~!s>'S2L!{a'!s4$M!{a1!tQ1>!tQ>N!sg&OO!{Q%O!tE&!tC'PQ25Q!sL+Q!tC$g!{L&R!{L'g!tC6?!tC>S!su&TO!{<%T!{<2UQ2;Q!sL+VQ2H!{7-!t51@!t5>W!s=&!z|-XQ2@Q!s?&S2Y!t$-!u74A!t$>Z!s=%2Z!t$,[!x1$!s?%S2\!sz9B!sz<!s^&]!zT'!sX'C!sX7S2^Q!#703fD!sQ2S2_!yv'j!tk$_!sc$O!yv%!s3'!u8,`!yv$!s>%S2aQ!#6N9fE!t64b!sZ&cO!y[%c!t&&!t$'d!y[$!sL'eQ!#5v9fF!t$4f!sZ&!s8$2Q2g!y@2h!y@$!sL'i!#5Q7fG!s}4j!w?&!y0-k!y0$!s?%S2l!#5%7fH!sp4m!sp%2m!sp,n!w3$!s?%S2o!sj3I!x@9p!#4>'fJ!y$/qQ!#3`,fK!tE&r!#3@0r!sS$!xH&!s3'!t`,s!xH$!s>%S2tQ!#353fL!s~&u!sJ&v!x8&v!sr&!sp'w!x8$!sL'xQ!~b4fM!sp&y!sJ&z!x$&z!x$2{!x$$!sL'|!~B2fN!sm&}!vG&!wp-~!wp$!s?%S30!}z2fO!s`%31!s`%31!s`+32Q1|Q!s?&S33!sZ,P!w8-34Q10f5g00@?S3!s-$YS36g00A?S37!#6r&O2Q2MeS38O1S39!u|$4Q15f0!sD&S3:f=Q35Q36Q!s\&!}3%21eS3;O1S3<!wL+f8!w6$f!#=Z$O2S3=fEQ!t&%>!sL,@!sL%@!t1+?fMQ!sr%@!sL,H!sL%H!sr+Ag00A`Q1:Q1>O2S3B!#91&:O2S3C!xw'>!xb%13Q1?!wn+3D!s/'E!sN'!s\$Fg00BHS3Gg00Bd!t&%f!w1$0000i212HapB0121S3HQ3FQ3G!sf'!t'+pB1!sF$If1!vG1:!vG$3CeO1S3JQ3Dp-0!ws$!s%9g00CHS3Kg00ChS3Lg00DTS3Mg00E@S3N!sI%EiS3O!s1%FRS3PQ!s%Cg00G1S3QO1O1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O2S3]Q!tN$Q!tI$Q3ZO2S3^g00GPS3_!t\%H9S3`!s1&ZS3a!#U0$2S3b!s\'XO2S3cO3O3O3S3dQ3M!s@'QO2S3e!s7$!u]&I8S3f!s1&aS3g!vA$jO2S3h!s['[O2S3iO3S3j!tl'_!s+$`!s+$aQ1i!tO%k!sX'WO2S3lO3!sU'f!s+$!sw+VO2S3mO3!sn'!s^+UO2S3n!u/%O3S3o!tx+!sH'!w8/\O1S3pO1S3qO1S3rO1S3sO2S3t!tu1!v6+qO2S3uO3S3v!s9'TO2S3wO3O3!t9-!t}%!v%%!~A$x!tM-Q!ub%yO3S3z!sX1xQ3eO3S3{!so77Q1S!sa%|!st'rO2S3}!vE3|Q3]!s:6!sY%YO2S3~!sE6l!s:6!w%$!s4+w!vv'!s$'!uh$eg00JJS40g00K6S4!#X]$NQ1!#aj'42g00KWS43!sp$!#Yb$gO2S44Q19!xt-!v8$O4O3S45!vl-u!s/'^Q3~O3S46!tI'!w9:7!sq$S47O2!xe7PQ3sO1S48O1S49O1S4:O1S4;O1S4<O2S4=!v%,!sd$48O2S4>!t^4]Q3i!v&1Q40Q!ux&OQ!uf07Q1hO1O2!uh,!#_<%!s%z8!uz&?O1!s$`!wV$g00L8S4@!w3:8!s%~18Q!u:d1!|E$4A!|l$!u:'y!uC04A!y@'SO2S4B!{s3!ub'!tZ$2Q3n!sG,!#3&04;O2S4C!sE54>!s:,t!s\-}O3S4D!|g1g00LdS4EO2!{H4hQ!z]/!#5U&!t'/!#6&'tO3S4F!#5z,}!zk0!{G-!|,24<O1S4GO1S4HO1S4I!v`%!ug:IO2O3Q3u!t#$!y:<R!wJ%JQ3yO3S4K!wD1J!#5O$4L!yx~!yx<!#jDc!#3m+RO2S4MO3Q!#<+&Q4EO2!#GC$!s-&!xA7!sd&pO2S4N!x8,j!x&-^!x$34=!wV::O2S4OO3Q3~!wY8h!wI&P!s='!#9d1xQ!u8%!sZ2!#8n+4C!s/'!#5i7!s/%i!tM&!s$1!v,6O2O2g00MPS4QQ3LO1!{e$N0S4R!s5$g00NPS4S!t?$!s+,g00NnS4TQ10f8O2f4g00OLS4UQ10O1O4f2Q!sC%6O2O4f1!sb/!s@&9O2f5Q!sX,3!s>&7O2O4O4S4Vg00OjS4W!sH$g00PHS4Xg00PlS4Y!s;'QWS4Zg00R6S4[Q4[g00RVS4\g00S6S4]Q!sQ&Q4ZQ!sG$Q!sB%ZS4^!sB:T>S4!#C3%TiS4!#8}$3O2S4ag00ULS4bg00V3S4c!sA$OO2S4dO4g00VVS4eO7Q!t&9Q!s}$Q4dg00W6S4fQ4!#<},gO4Q4eO7O7S4hg00W]S4iQ4[O1Q4X!su9X!u8:X?S4j!sY9!tg@gg00XcS4kQ4a!t\'6S4lQ!tW+!se>g00YJS4m!sp$!v8%9O2S4n!u\'eO2S4oO3Q4kQ!sM$g00YmS4p!tJ%!s['NQ1;O1O2O3Q4dO3S4q!tY'8S4rQ!v2C]!unVaQ4b!tM&42O2S4s!tA&!s^BsQ!x2,jO2S4t!x2-uQ!x,XQ!x$XtQ!w{3v!w{KZPS4w!zV%Q!we0Q!w`&t!w`'<!w[%sO3!wX-x!wX~!wX$1!#{C%2S4y!w]Iy!w]$!|^/z!wR[!{aI!vN's!v_9!{A+8!uC+!{F&y!vi0{!vi~!vi%8!vi+|!tF&S4}g00[3S4~!sk7f;O6S50O7S51!vb[!zHIQ!zC&y!vb$S52!zF=;O2O3S53Q4|!v^/54!tpD!tN@|!vG$!~+%UO2S55!vB'56!t$an!zO$o!z|+!v,HnQ4bQ!tR-7O8!s$5g00[W!sl,\O2S58g00\9f0f2Q35g00\kS59g00]KS5:O2Q1wQ!s6%kf0f2O2Q5:O3dg00^W!ur$3f1O3O4S5;i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#~7$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__x9!s4$=i2>4__p!tL%>!#\2@!#^}+6O2S5<Q15f6!#_N&5=Q2Hg00_6S5>!#^N%5?!#el+!#fG&!#ei%f:O2S5@f8O2S5A!#b]'5BQ11Q!t%+!#`'$5CQ1xQ!s|,D!#lD'!#v2&5E!#l4'f;O2S5Ff8!#f[,5GQ5=Q!t\+2B!tU,;O2!sQ1H!u\,7O2f?O2S5IQ!tB+!t8%5Ff9!s[/JQ12f9!{g&KQ15!#y5%Q12f:!$#;,!s+\125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!$&y$M!#<X$5Lf9f@f8fGf?fNfFfMfYf7f>f6fEf5fLf4fSfTfUODi2?7__arith!zd$?i2@7__sat21!s7$@i2A!s7&0!s7$A!s='B2H!sI%Bi2C2H6!s2$Ci2D3H1!s?%Di2E3H1!s@%Ei2F2r2!s2$Fi2G2q!s2%Gi2H3H19!s3$Hi2I3H18!s3$Ii2J3H17!s3$J!sk'K3H15!s3$Ki2L2r!t9%Li2M2q!s2%Mi2N3H14!s3$Ni2O3H13!s3$Oi2P3H1!tG%P!tr'Q3H1!uR%Qi2R2r!s2%Ri2S2q!s2%Si2T2H!tq%Ti2U2H!tp%Ui2V2H!to%V!s+$Ci2W2H!tn%Wi2X1r!s1$Xi2Y1q!s1$Yi2Z2H!tk%Zi2[2H!tj%[i2\2H!ti%\!s+$Bi2]2H!tP%]i2^1H!}s$^Q1qQ1uQ1}Q20Q24Q26Q2:Q2<Q2?Q2AQ2DQ!#~W$!#}m$2GQ2KQ2LQ2PQ2QQ2UQ2VQ2XQ2YQ2[Q!#wC$!#vi$2^Q2`Q2aQ2dQ2eQ2hQ2iQ2kQ2lQ2nQ!#qs$!#qQ$2qQ2sQ2tQ2wQ2xQ2{Q2|Q2~Q30Q32Q!#mc$34!s+$9Q3:Q3<Q3=Q3>Q3?Q3@Q3AQ3BQ3EQ3HQ3IQ!#iL&!#4CA3KQ3L!#][,<!#][%!#`8-4!#M6$!#VC-_Q!#Q8%^!#Xe5~!s:6m!s:6w!#Po+BQ3y!#PC,!#_A2!#@P$!#_F0j!#_A/T!tq4}!#QX+46!#Rv1e!s/'!#ee&4M!#ct'!#Qh%!#S~,N!#RJ3~!s/'c!s/'lQ!#hT+!u7,!t?+!#Sx1h!#Sx-4D!sC'v!t@4!vJ+i!#Va,!#S`7!t;7i!s/'^!t>$!s\,3Q!#T%'Q!#S|%Q4VQ!#RV%!#?W;h!#FQ~!#FQ+|!#FQ+!#NF+!tID!#J3D!#H`D!#G4Z50!#BlG!#Ni&S5M!#Bq-!#FYw!#FK-53Q4n!#F5,!tIC!#ERE!#J49}Q!#IJ9<O6S5N!ul-!#E26Q58Q5;pB212!#7Y$!#7k$!#C9$!#C1$!#C%$!#By$!#Bq$!#Bi$:!#C3$!#C'$!#B{$!#Bs$i2_4__p!#DA$_!#5gD!#@y-1mQ!#B<+Q!#Ap-9!#Bn/jf:O2f7!#@b-O!#A?+5!#{t$5!#}k&!#B$+=Q1bQ5@!s`/Q11f>!sU&!#}d$5OQ12f8!$C}%!s{'9O2fBO2Q5K!#AL~!#AL8!s+$_!#AR$YQ1?!$&^$13fMO2!#AY1YfMf7f>!#AW/XOD!xE$?!s+$@!s+$A!s2-B!s+$C!s+$!sP%E!s+$F!s+$G!s+$H!s+$I!s+$J!sJ-K!s+$L!s+$M!s+$N!s+$O!s+$P!sz-Q!s+$R!s+$S!s+$T!s+$U!s+$!#?^%!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$!#?<%!s+$]!#?1$O4i2`2Hs!s4$`f0O!w{%ef3O2Q1nQ1pQ1sQ1o!#?V~!#?V~!#?VB!#?YG3MQ!$#N%!#w{$!#}O-t!#:_3!#<V'm!#<V,!sX-y!#rH%!#>v'5!#;V5!#iw'4O!#<i3u!#<Z,]!#<U3!#pM249O2S5!#jn'!#o9&!#qK-!st%!#{0'R!#mK$}!#=],!#@t3<!#y73c!#y703aQ1P!#wI&!tb4H!#qg'!th,t!#rb'!v-,!#q&'!#qJ'4M!u@3!#Bz,!#n+2GO2S5QO3!#{Q,!#Ak6F!sy03hQ3uO!$'E,4N!te3!sO,!#wZ,!$%e4!tg-!sW+!#EG+5Q!tN'O!uy-!s/%!#nq&4N!xQ2!u90!#nf%!#nl/!#Adz!#h$Du!#A,~!#A,L!#_oD!#^GD!#]gboQ4bQ4n!#]g3!#C/PN!#C/Eg00_!#s<$!}?%:O2Q1L!#Av'S5R!tN/!#@~8=O6!#@n4!#@rz!#@j$i2a4__p!#^,$a!#71G5=Q5BQ5CQ!#[&%HQ5IQ5JQ5K!#:P%9O2Q11fDQ15f:Q!$k|$fF!#?Y[!#?em!s+$af0Q12fY!$^R&Q13fYO2Q!#ZIJfXO!#?6$!#?r~!#?r~!#?rC!#W}~!#W}~!#W}BQ10!#7<&!#7:+!#~%,1O2S5Sf1!#~++!#7VB!#4Nh|!#4N3!~~93!~~%!~lF!#g}'\Q1lf3!|T:>!{p%M!{p$fYfTfUO!#^M$!#H5~!#H5~!#H5E!s-$`f0O1i2b1si2c1ln211112b01021112c!s'$!s^$bQ1Wf1Q1jO2g00`6!s2$!yt5!yq75S!#>,C!#u~\!#:r&S5TQ!#9R0!#:c9TQ5MO7!yTC!yK$!$N4,1!#Q>$!uw%!$LP/5f0f5f4O!sk%?i2d6__sat!#fx$di2e!s6%!#dd$e!s<%O3O6!$o=0]Q1LQ1b!$u^&!s8/`Q1|g00`YQ1LO1!$N`$5U!#R>$!s,4!$v:-2f1!#m/%VO2e!$vp9!s2%`!#C3%!sd,!sZ&^g00aBS5W!$wd%O6!$xW&F!s+$_!tH%W!s3+!uN+[!sn0JQ1Xg00cPQ1YO1!y[$cnQ1XQ1Y!#4:4!#3}$!yL,!xvF!#?T$YO2!#3J&!xM:!$Q]&YO2f!wY%?!wS%bQ1HQ13!th$dQQ1HO1O6i2f2Hg!y%$fi2g1!s1%go").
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
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Mem.Z_to_le_bytes_mod 4 (bv_unsigned x) 32) by (change (Z.of_nat 4) with 4; lia).
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Mem.Z_to_le_bytes_mod 4 v 32) by (change (Z.of_nat 4) with 4; lia).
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
  ltac2:(KReplay.run1z (kr_t_ZiSyncLemP ()) [] "#4Jnp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g00e2S10g005HS11g003:S12Q!s%1g003_S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g00eUS1;Q10Q11Q!sP%<!sa%=pB1000S1>Q1>g00f7Q1;g00fUO1!sA%g0!sF$?Q1;Q1?!s<'Q1?g00gcg00i6Q1?!s%1:Q!tD$jWS1@f=f;f:f9f8f7f6f5f4O9g00kig00CHS1Ag00lmS1B!sc%O2S1Cg00mMS1D!s9%g009XS1Ef7g002\S1F!u{+86S1GQ!s%&!u}$HO1S1IO1!s$%S1JO2Q1Ef7Q!s\'!s%-G!s+$!vc&KO1S1LO1S1MO1S1NO1S1O!sA%PO2O4Q1AQ1CQ!tc'f:Q1Ef:!s}1G!st+QO1S1RO1S1SO1S1TO2S1UO4g00MPS1VQ1CO1S1WO3O3f>f=O3g00mmg00o1S1Xf?f>!s9$0NS1Yg000iS1Zg001ES1[f6O2g001cS1\f6g002?S1]!tX'!tO&^!s6$!xy$_O2S1`O2O2S1aQ1ag0109S1bQ1XfAQ1Ef;Q!vE%Ag011?S1cg012DS1dg00b1S1eg0077S1fQ19f8O2O1O1Q1VQ1cO1O3O4Q!sr%BQ1Ef?Q1[!sr$Q!sm$3IS1gf7!sV8CQ1Ef@!tv$!zQ$h!s^'Q1d!sY:DQ1EfA!sY$!{Q$i!sY,gQ!tn$Q1Eg014NS1jf@O1g00c2S1k!wp&G!s%~!w@'lO1S1mO1S1n!zE'!s$SS1oO2!s$$!u{0f8Q1@fFfDfCfBfAf@f?!yS$9Q1Yg015eS1p!zO-G!s+'!s//G!{i1!t{$qO1S1rO1S1sO1S1t!tc;u!|S=!s5/s!sf9O1S1vfGfCf@fBO6!u&%70S1wfDg018;S1xfAO1f>O3!sC%9TS1yfGf@g01:dS1zfCf?O2g01;oS1{fAf>!}P%Yg01=JS1|fGf@fA!sf&0<8S1}g00<QS1~Q1?!z[%3O1g01>YS20Q1XfH!zA&!s=$0FRS21g00G1S22!sO$?]S23Q1?g01A0S24fBO1!tR$BKS25Q1?Q!s:'O7!#5r&Yg01C^S26fAO1!s5%DoS27g01FCS28fE!x+%O5!sC%GNS29fG!xA&C!s='H[S2:!vN$?fAO4g01IkS2;!sb&3!y9&!s$+Q1@fGfFfE!vn$K9S2<g01LTS2=Q1EQ1jfCO1f=O2O1fC!u9$MfS2>fBf>O2!s{&9f0Q1pQ1uQ1vfIfEfBfD!wr$Q1wfGQ1xfDO1!w$&Q1yfJfCQ1zfFfBO2Q1{fDfA!wY&Q1|fJfCfD!sR&}Q!wJ%B!wJ&Q!wE%KfC!wE'Q21Q22O1Q!w6$Q24fEO1O2Q!w++E!w+2Q26fD!w#$Q27Q28fH!|%%!v^$Q29fJ!|9&F!s8&:fF!s6$DO4Q2;!sS&!vf6!ud$HQ1xfEO1fB!ud+KfDQ1zfGfC!ud%EfB!ud-KfDfE!ud2C!ud1LfD!ud=F!ud1F!ud6E!ud/IfEfD!yD&Q29fK!s6%fG!ud+G!s6$E!ud%!sS%3!yJ5KfJfIfHQ2<Q!y@+G!xT$2O1fGO2Q2>!xP%!sj&!y;$wfJQ1x!sO$!xQ'yfNfGQ1zfJfF!v?%HfE!v?-NfGfH!v?2F!v?1OfG!v?=I!v?1I!v?6H!v?/LfHfG!xk+9fN!s6%fJ!v?+J!s6$H!v?%!sS%3!x{6yfOfHQ1zfK!v,$1{fIfF!uO-OfHfI!uO2G!uO1PfH!uO=J!uO1J!uO6I!uO/MfIfH!xV+9fO!s6%fK!uO+K!s6$I!uO%!sS%3!xf3OfNfMfL!xf0KO1!wy$1fK!xf%!x9$!sh&!xf$yfQfJQ1zfMfI!v&%KfH!v&-RfKfL!v&2J!v&1SfK!v&=M!v&1M!v&6L!v&/PfLfK!xA+9fR!s6%fN!v&+N!s6$L!v&%!sS%3!xQ4|fSfLfM!u/2K!u/1TfL!u/=N!u/1N!u/6M!u//QfMfL!wy+9fS!s6%fO!u/+O!s6$M!u/%!sS%3!x11SfRfQfP!x10OO1fI!x1$O!x1%NfJO2!sf&!x1$|fUfNfO!ub2N!ub1WfO!ub=Q!ub1Q!ub6P!ub/TfPfO!wY+9fV!s6%fR!ub+R!s6$P!ub%!sS%3!wi2!tw'O!tw1XfP!tw=R!tw1R!tw6Q!tw/UfQfP!wI+9fW!s6%fS!tw+S!s6$Q!tw%!sS%3!wY/WfVfUfT!wY0SO1fM!wY$S!wY%RfNO2!sd&!wY$!uR'Q!uR1ZfR!uR=T!uR1T!uR6T!uR/XfTfS!w9+9fZ!s6%fV!uR+V!s6$T!uR%!sS%!uR-!sx$U!sx/YfUfT!v:+9f[!s6%fW!sx+W!s6$U!sx%!sS%3!vJ,[fZfYfX!vJ0WO1fQ!vJ$W!vJ%VfRO2!sb&9f0Q26fW!tS/\fXfW!u;+9f^!s6%fZ!tS+Z!s6$X!tS%!sS%3!uK-!sl$]fYfX!u/+9f_!s6%f[!sl+[!s6$Y!sl%!sS%3!u?'_f^f]f\!u?0[O1fU!u?$[!u?%ZfVO2!s`&!u?$!tG$_!u|%!tG+bf\!s8$^!tG+^!s6$\!tG%!sC$!tG'!sW$cf]!s<$_!sW+_!s6$]!sW%!sC$O3!tv%cfbfaf`!tv0_O1fY!tv$_!tv%^fZO2!s^&!tv$9fe!uX&a!t2+b!s8$`!t2%`f_f^!t2%!sC$c!s8$a!sC%af`f_O3Q1@fgfffefd!tM0cO1f]!tM$c!tM%bf^O2!s\&!tM$:fe!u,$c!sv%dfcfbO3f0Q2;fefdfc!#4w%~!#V&$8[S2?feQ!#P^$[!sC&YQ1\Q1[feO2S2@g01OAS2AQ1ZQ1Efeg01O[S2BO2S2C!#LT6!s%28O1S2D!#LR72EO2!s}$!skD!s%%!#N[-QO1S2FO1S2GO1S2H!t/7!t7,I!uC%J!#5w'ZQ2CQ1]Q!#US%!#OW'KO1S2!s'$LO1S2MO1S2NO2S2O!s_$g007]S2P!#41%d!vS$S2Q!s6$;g01PiS2RO1g01R6S2SffO1g00W]S2TQ2RO1!xh'1}Q2!u9$U!w9'ZQ1[g01SUS2VfgO1!v9%!s2%Q1FQ!t_%W!u8+~Q1?!#57+!sW$S2X!uJ&!si'!x@+2@Q!x1,Q2XO2S2YQ!wG$!v4'ZQ2YQ2O!#4s&!#5s,A!yG'1ToS2ZffO1!uo&[!sF$U!t\'!sA%!tc+f!tQ%!u%+}Q2[O1S2\!ug%g01VIS2]!uX$2Z!uk+g01WcS2^!s>0!t_+2\Q1\Q!sD2!tO']fhO1Q2^fhO1O3!sX%!s+%!uM'!#45&lfkfjfi!|n0hO1fb!|n$h!|n%gfcO2!}?%!#9r$!t4%?fg!|A:hO2S2_!w1,hQ!|7%`Q!{R'2I!sK%a!zI/`Q!yv&Q!yq+g!w$&b!yq%!yS$Q2SfiO1Q!yb6bO1S2c!yb/Q2Vfj!y]-jO1Q!yU<!sO$S2d!yU,j!yU1!uJ1dO2S2e!yU&a!yU+e!yU@Q2Z!u4$!uN%f!sA$c!sA1!t^+i!yP5fO1S2g!vP']!uF%Z!uY-^!s90!yF,g!yF&!sW1!yF'k!yF%k!yFA!xQ-iO2S2h!v,,i!xQ&i!xQ/!sK$j!xQ/i!xQ5h!v%&k!xQ2j!xQ9kO1S2l!xQ3k!xQ-k!xQ?!sO$S2m!xQ,k!xQ1!uJ1mO2S2n!xQ&j!xQ+n!xQDj!xQ+o!sA$l!sA12d!xE1oO1S2p!xE,!u:$Z!uM-^!s90!xE,p!xE&!sW1!xE'l!xE%l!xE=Q1@fpfofnfm!~c0lO1ff!~c$l!~c%kfgO2fjfifh!~c%!xx'kO2!vQ,k!xu$!xr/k!yS-!sV$l!sV/l!sV4l!yE-1Efm!sG&!yL3l!v|&q!yL2n!yL9qO1S2r!yL3o!yL-o!yL?!sO$S2s!yL,o!yL0!uP%m!uP/mQ2sO2S2t!uS/m!v''ZQ2t!yZDn!yZ+u!sA$r!sA1!tl+n!#3,4uO1S2v!yf,!uT$Z!ug-^!s90!yf,v!yf&!sW1!yf'p!yf%p!yfAtfsfrfq!yf0pO1fj!yf$p!yf%ofkO2fnfmflO9!sl%f0!vg&n!vg/o!y94o!y91p!y9:o!v[&w!y92q!y99wO1S2x!y93r!y9-r!y9?!sO$S2y!y9,r!y96p!uP/pQ2yO2S2z!uS/p!y9-z!y9Dq!y9+{!sA$x!sA1!tl+q!y95{O1S2|!y9,!uT$Z!ug-^!s90!y9,|!y9&!sW1!y9's!y9%s!y9?!x$'q!x$:p!uJ&}!x$2r!x$9}O1S2~!x$3s!x$-s!x$?!sO$S30!x$,s!x$6q!x$/qQ30O2S31!x$/q!x$,31!x$Dr!x$'3!ur%~!sA12y!wt032O1S33!wt,!uH$Z!u[-^!s90!tD+33!wt&!sW1!wt't!wt%t!wt;Q1@fxfwfvfu!~,0tO1fn!~,$t!~,%sfoO2frfqfp!#8m$!vF$s!xO:s!uq&4!xO2u!xO834O1S35!xO3v!xO-v!xO?!sO$S36!xO,v!xO6t!xO/tQ36O2S37!xO/t!xO-7!xODu!xO+8Q1YQ35!sA1!tl+u!}Q438O1S39!x[,!uT$Z!ug-^!s90!x[,9!x[&!sW1!x['w!x[%w!x[;fb!#r$+|fxfufw!#r$%bQ1Xf}Q1EfyQ1FQ1sO1S3:O!#|92fv!#yw2!sd8!uU$;!sd4Q1u!se1S3<!sh:!#Rj'HO1S3=O1O1S3>O1S3?!s}6!td2S3@!s}:OO1S3A!sh6[!sh3B!sh7!$#B6jfx!wi$!v4ENO1S3C!si4g01Y=S3D!snL!v:'2K!#UO'3E!s},d!s}+ZUS3F!s}RSO1S3G!s{%H!tz7[mS3I!s{:g01]AS3JQ!$1k%!}_%!$2C$g01][S3Kg01^cS3LfyO1!s<$`5Q1?f0O2S3MO3!tf&~Q1EfzQ1FQ3GO1S3N!zI50!wy3OO4O2i202mapB0120!|~%3J!$3D$!s/H!v7'p+01CQ1Ef~Q!$-;+Q1gf4!tB1P!vk-!sZ/!$-7/3!sZ1Q!sZ:T!t6/!uR2R!sZ:_!t6/!$0R/S3SO4!sW5!yV/F!yV,!tJ00!sn1UO4!#3G&i212rs!v|$1O2i222ao!s4$!sB$32n!s4%3O2i242ai!s4$!w\$52n!s4%5!w\%1!#86&!|O'Q1\!s2&!#7l%3;O2S3V!#65'!sW'!|8'Q1\!s2&Q!sL7I!sL-I!sL7g01`W!#^Z,n!#9;$WO1S3XQ!|G'!sf$!s2$Q3!#9u+\Q1[fyO!#:&-?fy!#X{-Z!|g&!t,%hO2S3YO2!tR&!s$?Q1@f}f|f{fz!#=#/yO1fsO2O1!tF$2>fxftO2!#=P$!#=#$!xY'@Q1Ef{Q!#7e6x!~h<p+01AQ1Ef|!w?$Q!#7@/!sC/?O2Q!#6^/!sC/AO2Q!#69/!sC-!#6<9{!#4M=!t%/!#674Q3D!sdL!#5v4Q3F!sdL!#5_4Q3I!sd;!#5U8Q3KQ3Lf|O1O1Q!#5?+p+01BQ1Ef}Q3NO2Q!#4s$!#4mgFQ1E!t,&[O2Q!#4Y3!sF-hO2Q!#4E3!sF-TO2Q!#413!sF-_O2Q!#3u0!sC,3!sc$!#3J,!#3D&!#3>&!#38&!#32&!#3+:{!#3+,{!~S:D!sL,!s2%!~y:!sL,I!sL8!~_%!sL,!s2$!~_4|O!~_1|!~_4|Q!~TLY!y#5!}>8!sC'!}>8!sC'!}>8!sC&!}>:|!{rB!t%'!}>9!sdK!}>9!sdK!}>9|!}>V}!}>6!#;i%!}>sG!{q&C!}>:!sF-!}>8!sF-!}>8!sF-!}>5!sC,!}>l|!}>-|!}><|!}>-!sL;I!sL-I!sL8!}>%!sL,!s2$!}>4}O!}>1}!}>4}!}>IQ1@!z,$p+01Ap+01@f~!#<s/}O1fwO2O1!tB$2>f|fxO2f{fzfy!#<s0D!w?&@!}}:E!sF&A!~$:!sF-!~'8!sF,!~-9!tJ$!|eB!t2-!~48!sjR!~:8!sjR!~@8!sj>!~C?!sy$!~F6!#::,!~IrJ!t$&F!~I:!sF-!~I8!sF-!~I8!sF-!~I5!sC,!~Ik!w>+!~L%!s5&!~O9!sR0!s5+!~U9!sR1I!sR;!~[$!sR1!s5'!~a3p!xY$!~d0!s9$!~g3!s;%!~jJY!yI8!}d8!sF-!}d8!#Ab,!}d<A!|4B!t2-!}d<!sjN!}d<!sjN!}d<A!}dYB!}d6!#:`,!}drK!t$&G!}d:!sF-!}d8!sF-!}d8!sF-!}d5!sC,!}doA!}d1A!}d?A!}d1A!}d?A!}d1A!}d?A!}d1A!}d9BO!}d4B!}d7B!}dG!#=N%!t>$!s\$!uH$C!#=Q-!tB%1f{O2O1!tO'2>!tp$f|O2p!#>+$f}!#=]0H!tU&D!~W:I!sF&E!~W:!sF,!~W=D!}#B!t2-!~W<!sjN!~W<!sjN!~W<D!~WYE!~W6!#:n,!~WrN!t$&J!~W:!sF-!~W8!sF-!~W8!sF-!~W5!sC,!~WoD!~W1D!~W?D!~W1D!~W?D!~W1D!~W?D!~W1D!~W9EO!~W4E!~W7E!~WIY!yG8!}B8!#At,!}B<E!{jB!t2-!}B<!sjN!}B<!sjN!}B<E!}BYF!}B6!#:L,!}BrO!t$&K!}B:!sF-!}B8!sF-!}B8!sF-!}B5!sC,!}BoE!}B1E!}B?E!}B1E!}B?E!}B1E!}B?E!}B1E!}B9FO!}B4F!}B7F!}BE!#<q%Jp+01!tm$Hp!yF$!#<q1F!#<k$@!#<t&F!#<t'!t7$A!#<w$!#=U$p+01B!#<}0L!t_&H!~A:M!sF&I!~A>H!|iB!sj,!~A=!sjN!~A<!sjN!~A<H!~AYI!~A6!#:6,!~ArR!t$&N!~A:!sF-!~A8!sF-!~A8!sF-!~A5!sC,!~AoH!~A1H!~A?H!~A1H!~A?H!~A1H!~A?H!~A1H!~A9IO!~A4I!~A7I!~AGY!yE7!|x=I!{HB!z1-!|x<!sjN!|x<!sjN!|x<I!|xYJ!|x6!#9l,!|xrS!t$&O!|x:!sF-!|x8!sF-!|x8!sF-!|x5!sC,!|xoI!|x1I!|x?I!|x1I!|x?I!|x1I!|x?I!|x1I!|x9JO!|x4J!|x7J!|xC!#<9%Np+01Mp+01!y`$K!#<92J!#<0$D!#<9&J!#<9'!#>]%2p!#<u'p+01F!#<90P!t]&L!}w>K!|GBQ!sj&M!}w>L!sjM!}w<!sjN!}w<L!}wYM!}w6!#9J,!}wrV!t$&R!}w:!sF-!}w8!sF-!}w8!sF-!}w5!sC,!}woL!}w1L!}w?L!}w1L!}w?L!}w1L!}w?L!}w1L!}w9MO!}w4M!}w7M!}wE!#@+7!|2=M!{FB!sj-!|2<!sjN!|2<M!|2YN!|26!#8\,!|2rW!t$&S!|2:!sF-!|28!sF-!|28!sF-!|25!sC,!|2oM!|21M!|2?M!|21M!|2?M!|21M!|2?M!|21M!|29N!|25N!|27N!|2A!#;%%Rp+01Qp+01Pp!yB$!#;%1N!#:x$H!#;%&N!#;%'Mp!#FZ$p!#;e'p+01J!#;%0T!t[&P!}1>O!|EBU!sj&Q!}1>P!sjM!}1<P!}1YQ!}16!#7n,!}1r!xL'V!}1:!sF-!}18!sF-!}18!sF-!}15!sC,!}1oP!}11P!}1?P!}11P!}1?P!}11P!}1?P!}11P!}19Q!}15Q!}17Q!}1C!#>N7!{D=Q!{DB!sj-!{D<Q!{DYR!{D6!#7$,!{Dr[!t$&W!{D:!sF-!{D8!sF-!{D8!sF-!{D5!sC,!{DoQ!{D1Q!{D?Q!{D1Q!{D?Q!{D1Q!{D?Q!{D1Q!{D9R!{D5R!{D7R!{D?!#9M%Vp+01Up+01Tp!y@$!#9M1R!#9D$L!#9M&R!#9M'Qp!#D6$p!#:1'p+01N!#9M0X!tY&T!|C>S!|CBY!sj&U!|C>T!|CYU!|C6!#6:,!|Cr^!t$&Z!|C:!sF-!|C8!sF-!|C8!sF-!|C5!sC,!|CoT!|C1T!|C?T!|C1T!|C?T!|C1T!|C?T!|C1T!|C9U!|C5U!|C7U!|CA!#<p7!zV=U!zVYV!zV6!#5L,!zVr_!t$&[!zV:!sF-!zV8!sF-!zV8!sF-!zV5!sC,!zVoU!zV1U!zV?U!zV1U!zV?U!zV1U!zV?U!zV1U!zV9V!zV5V!zV7V!zV=!#7q%Zp+01Yp+0!vw%W!#7q2V!#7h$P!#7q&V!#7q'Up!#Aj$p!#8U'p+01R!#7q0\!tW&X!{U>W!{UYY!{U6!#4^,!{Urb!t$&^!{U:!sF-!{U8!sF-!{U8!sF-!{U5!sC,!{UoX!{U1X!{U?X!{U1X!{U?X!{U1X!{U?X!{U1X!{U9Y!{U5Y!{U7Y!{U?!yhEZ!yh6!#3p,!yhrc!t$&_!yh:!sF-!yh8!sF-!yh8!sF-!yh5!sC,!yhoY!yh1Y!yh?Y!yh1Y!yh?Y!yh1Y!yh?Y!yh1Y!yh9Z!yh5Z!yh7Z!yh;!#6=%^p+01]p+01\p!y<$!#6=1Z!#64$T!#6=&Z!#6='Yp!#?F$p!#6y'p+01VO9f0!zgD\!zg6a!u$&]!zgtf!t$&b!zg:!sF-!zg8!sF-!zg8!sF-!zg5!sC,!zgo\!zg1\!zg?\!zg1\!zg?\!zg1\!zg?\!zg1\!zg9]!zg5]!zg7]!zg=!xi^g!t+&c!xi:!sF-!xi8!sF-!xi8!sF-!xi5!sC,!xio]!xi1]!xi?]!xi1]!xi?]!xi1]!xi?]!xi1]!xi9^!xi5^!xi7^!xi9!#4P%bp+01ap+01`p+01_!#4P2^!#4G$X!#4P&^!#4P']p!#<i$p!#54'p+01Z!#4P'!yhXi!u'&e!yh:!sF-!yh8!sF-!yh8!sF-!yh5!sC,!yho`!yh1`!yh?`!yh1`!yh?`!yh1`!yh?`!yh1`!yh9a!yh5a!yh7a!yh;!ur4a!ur1a!ur?a!ur1a!ur?a!ur1a!ur?a!ur1a!ur9b!ur5b!ur7b!ur7!|Z&fp+01ep+01dp+01c!|Z3b!|Q%\!|Z'b!|Z+!}7$]!|Z%!}>%p!|z$!%T6&!vq-c!vq1c!vq?d!vq1d!vq?d!vq1d!vq?d!vq1d!vq9e!vq5e!vq7e!vq9!uD4e!uD1e!uD?e!uD1e!uD?e!uD1e!uD9f!uD5f!uD7f!uD5!y5&!wv$ip+01hp+01g!y53f!y+%`!y5'f!y5+!yj$a!y5%!yq%p!yU$!y50!v4%g!vC1g!vC?h!vC1h!vC?h!vC1h!vC9i!vC5i!vC7i!vC7!tn4i!tn1i!tn?i!tn1i!tn9j!tn5j!tn7j!tn3!x1&np+01mp+01lp+01k!x13j!x$%d!x1'j!x1+!xf$e!x1%!xm%p!xQ$!x11!u^$k!um1k!um?l!um1l!um9m!um5m!um7m!um5!t@4m!t@1m!t@9n!t@5n!t@7n!t@1!w,%22p+021p+020p+01o!w,3n!v|%h!w,'n!w,+!wb$i!w,%!wi%p!wM$!w,,!u?+o!u?1o!u?821!u?421!u?621!u?3!sj-2!sj52!sj72!sj/!v%&6p+025p+024p+023!v%22!ux&l!v%&!t:$!v%$!v^$1m!v%$!ve&!vI%9!%_l&!s{$!ti55!ti75!ti1!sX16!sX76!sX,!uA&:p+029p+028p+027!uA36!u8%0!uA'6!uA+!uv$1!uA%!u}%p!ua$!uA$!tW-8!tW79!tW/Y!%UX'!t`$Q1FQ1tO1S3Z!t+%7O2!sE,7Q2B!s=%:!um%!&0a%!tk$!t4$O1!sy3;Q!sq;!%Ue%!ta$O1O2O2S3!wJ$;!t'$!sk/8!tG+!sk&!sO%8!yr%!%W4&!vs$!v>$=p+02<!tM%!vs2:!vj%4!vs':!vs+!wP$5!t5%!wW%p!w;$9p+01D!t^0<!uK+9!uK/9!tu+<!v>49!v>:>!sq+:!sq/:!v>0<!v>'\!sY$!v>4;!w_/!v>$!sO$;!v>/g01a!&YX2!se+!&Zb%!s3&!&Z'6!tz%!u&'1T!sI%WO3O!z:$Bp+02Ap+023O4Q!#Z%%ZQ1[f0O2Q1\f0!|:&g01bGS3]!tX9=!tX$S3^!s6,PO2S3_!t^8@!sL&@!t^$S3`!ta+S3af1O!%[P$!x{$Dg01cMS3bf2O1!xh%EQ!s4'!%[c0i261xpB1126g01dL!uU$!xg+!tn%cQ1e!#k[$p!xs%O1S3dp!y\'0g01ec!s5+2!tX&?Q1kg006MS3eQ19Q3dO2Q1o!y`'3g01g7S3f!sP%Q!sK%!t7/:O2O1O2S3gg00cPQ1_!#7Z$?!t,%f0p!xd$3i271zpB0127f0Q2?Q3gQ1`O2S3hg00cn!s6$_Q1Vg00ChS3iO1g00N0S3jQ!s3&OLS3kQ1?!s3%jS3l!s3'SZS3mg00PlS3n!s;'QWS3og00R6S3pQ3pg00RVS3qg00T>S3r!&3>$TiS3s!t}$[O2S3tg00ULS3uQ!s<&_O2S3vO4g00VVS3wO7g00[WQ!t6&Q3qO2S3xg00\9f0f2g00@?S3yg00\kS3zg00]KS3{!w6%!s6%kf0f2O2Q3{O3dg00^W!tO%f1O3O4S3|i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:!{=%!tz&}f0i2;7__arith!sG$;O3O6!x]&3h!w|%3g004D!zt&;!wv-!#7N%<!wd$O3!wy%g01gSQ!#7k';!sC$!s0$g00`6!s:'p+024O3O4!xO$!yB4;!yB%!sc$f0O6i2<1E!tp$<!s+%O6g01goS3~!#UE$2BQ3cQ21!s%-!|+$S40O1S4!s0$!zh&5g01i!s2$Dp+02Cp!~`0@p+02?!#6w2?!}+%!|:%43!s9%!sj$>!#7#%!s'$:O2S44p!#7k0!s'$Q3ap+026f!#7g$!#3k,!#4C&!&gN1LO1S45O!%Zr&46!v#$!#4<%!s[;!s%-2GO!&8Y+47!s1,!#9n%g00;<S49Q1}!tX0?!#3'$4:!#41$\f1!s?,PO2S4!#7>$1S4<!s^$!sd&p+02B!sY3!%P{$S4=!sY'>g00BHS4?O2S4@g01jMS4A!t+&hO2S4B!z`%!s9$!#9I%!$#;$S4C!s4&!yo%!%8\$!#8n&!s+%S4Dg00A`S4E!%ZG'4F!#AV$Q1^O2S4GQ4C!s7&3Y!sd'S4H!s/'I!tA'!sT$JQ4?g00BdS4K!sx%f1!{O$000i2=2H!%bz$=S4LQ!sS$!sd&3YO2S4M!tj+!sI$NQ!te%2NO2S4OQ4G!uG'N!vU$!s1$O!tb,P!s/'Q!t&&!tR%2N!tR,!tL'R!tL02OO2S4S!tL1T!tL&!~Y$4UQ4GQ3}!v9'`!tD,V!s/'W!tD01_!tD5X!tD01`O2S4Y!tD1Z!tD&3;O2S4[!uj,!%mg$!wN%V!tL,\!s/']!tL03;!tL5^!w81VO2S4_!tL1`g00;WS4!}1$H!x~&b!#@h'Q1!&4;%4cO1S4d!#@~+IQ1Eg00<kS4eQ1hg00=HS4f!sA&!z6$!zE&!s5%S4g!#5X$!u3%!sW$eS4i!sH/j!w3'!s4$k!#?J'!so&!$b|$S4l!v6%4l!{F0S4mg00>LS4n!sS/o!sz$!u<$2S4p!#Kn&h!sz&!$}=$S4q!|X%4q!sO$!sz,rg00?3S4s!sS/tQ4!&:?&!uh%L!#HV+!s_'ug00?YS4v!sF,S4w!s_,!tM%!$ZN$!s0$!sa,xg01k>S4yg01kZS4z!sP,S4{eS4|Q4{f4Q3yg00@YS4}g00A?S4~!v['O2Q4keO1S50!vc3!$R\$S5!#Or%5!#OC$O2S52f1!ye$Jf9f0f1O2i2>1!}t%>S53!yb$_!yN$>S54f:Q3yQ4}Q!tD&^!tD%GeS55O1S56Q4\f4!sw&>!sw%!sr'7!sr$Y!sr'8f?Q!s[%9Q4Vf7!s[&C!s[1:!s[$S!s[';fD!s[&<Q4Pf:!s[&H!s[1=!s[$M!s['>fI!s[&?Q4Hp-0p-0!#Ev&VQ3iO1Q!#AX+NPS5@!#@f$NnS5AQ1?f!vG$Bf1Q!#Ar%O4S5CQ!#Ar+PHS5D!#@]+oQ3p!s%$qg00S6S5E!sB7Q3m!s=9!#B4%YJS5F!s1%V3S5G!t}$3O2S5H!#B7%46O2S5IO3Q3uQ!sG&!&zf%2S5JO4Q!#BJ&3S5K!t;7f4O6S5LO7Q2TQ3p!uC$X?S5M!th8!u>:!t%:5O6S5N!u\@Q5Jg00W6S5OQ!ub$Q!uR+1PO2O3S5P!u<&S5QO7O6O8Q3xQ3|!#C\$!#CP$!#CG$i2?4__x1!xr$?i2@4__x!y$%@i2A4__p!sB%Ai2B4__p!sB%B!x}1!#>-%f0!v{$f1O2f!#U`$f4Q1\f2Q1Ef1!#>-$5R!#>l%_6S5!#9J+!#6d&?!s+$@!s+$A!s+$B!&+}&p+02\Q1JO2f!#;#$fN!s<+!#?l$fN!s4$fMO5!#ET$i2C7__sat24!s7$Ci2D!s7&3!s7$Di2E2z!#F&$Ei2F!sC&2!s7$Fi2G!s7&1!s7$G!sN'H!s=&0!s7$Hi2I!s7%1!vt%I!sN'J!s=&!w9%Ji2K!s7&7!s7$K!sN'L2H!sq%L!#Au2N!ug%@!ug%@!s<,P!#BU$O1S5Tei2M2H!uY%Mi2N2H!uT%Ni2O2H!uC%Oi2P2H!u>%P!t:%i2Q1H!s1$Q!t]-J!u9-!sD%!um%F!s+$D!s+$Ci2R!uy&!w0%RQ49Q4>Q4?Q4BQ4DQ4FQ4IQ4LQ4NQ4OQ4QQ4RQ4TQ4UQ4WQ4XQ4ZQ4[Q4]Q4^Q4`Q4bQ4hQ4jQ4mQ4oQ4rQ4tQ4uQ4wQ4xQ4|Q4{Q50Q!#6v&53Q54Q!#66,57Q58Q!#5j,5:Q5;Q!#5F,5=Q5>Q5?Q4H!zu'?Q1AQ3ig00L8S5Ug00E@S5V!#3D$EiS5WQ1?Q42O2S5XQ!s?$Q!s:&0O2S5Y!s4&!#J<&2S5ZO3S5[O3S5\g00LdS5]O2S5^!t8%Q5U!sm021Q4!x1$_O2S5`!sB'!s~+!tH$aO3O3Q!sn%b!#6y&!s:$!#6}%Q5@!s]$Bf!s1+AQ1?f3O2S5cf3!#6~+O4S5d!#7$&Q!#6{8Q!#6vU!#45&!#6K$KO2S5eQ!#6a'!#6Q&!#5'BQ!#4~+e!#7R&8O2S5fO3!si&!#6q+!u4;!t2@3t!t2$e!#5t'g!suBg01lfS5h!v0\!#7?&3ZO2S5iO3S5j!v3$e!v3I!v,1!#N^2!s/%tO1O1S5k!#N_,5lO2S5mO3S5n!t=$H!v_6M!xmmH!xW[!#:W'TO2S5oO3S5p!wd+q!#:Z$S5rO8!#:a<!#:Y$!#:Q&S4__x!#V:$SQ!~F,!#:@&2!#:@'!#Pg&f2!#94%!#J_&f3!#b/,f2!x%&sf4!#PN%Ef4Q5l!#;%$O!#ie$Zf3!sE%\f4Q1Ef3!#aJ$2O2Q!#;&3!#;6<S!#]I$\!#:e$_fMp+01]fRO6!u_$;!#6y$!#7,,E!#7?,G!s8-!#7]$I!s8-!#7{$K!s8-L!#Sq/Q!#9X2Q!u8+O1S5te!sZ$M!s+$N!s+$O!s+$!#9@%!s+$!#9;S!s+$RQ4yO4O4Q!#d444:Q4;!#cr7BQ4=!#ce'f1O2S5uei2T2Hx!xh$T!s+$6!#hB/<!#hB'?!un,>!#XR4!#h9-!%mn$!s$$f5!&64$!#i#0C!#i#'!#V\&!#X&%!sl/!%cv$2S5v!sY$O!#i#2@!ye$!sk-!sO%@!zS'!tA1D!tA+@!tA/@!tA0B!tA'w!sY$!tA4A!tA+!sk&!sO%A!sO$!#h^:B!#j8-B!#j8<!%qh%2E!#j80f3O2f0!tU0F!uB+B!uB/B!uB0!%[|$!sL$F!u?4D!u?+C!sh/C!sh0E!sh,!v%%!#]=4E!#]=$5xf6!y#%6!s?,PO2S5y!{r%!#]:2H!sV3H!#4y%z!|J'{Q4?O2Q!#],$!%Ws$S5|!tH$[!tk%2Q!#\z1!%gz$S5}!#\}15~!#B6Tap!#Q~+60Q!#W<-OQ1EQ4eQ1h!#TH%O!#Rn&2?!s5/!#Ss'61Q!#W&$!s@%S62Q!#Vw4P!sB&3!#6N$63!sl&!sj'4Q!#Vr$!sN'5Q!#Vg4!$uQ$S6!vz$ZQ66!#Vg067Q!#Vb$!sN'8!#Vb2!$mt,!sZ'9Q!#V]$!sA%S6:!#V]2!%,%$!s0$!s\,;Q4yQ!#VS$!sF%S6<eS6=Q6<Q!#V-4T!sI&>!ur&>!ur&S6?!#F6q!#F<+!#E&5!s%25_O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO2S6F!sj06BO2S6GQ5ZO3S6H!#EU&6I!tA&!s/+!tJ241O2S6JQ!sY-K!sY'K!sb3!s/,!sJ4!s}26DO2S6L!s:1AO2S6M!tq$!t;+N!so'N!t%<!tMG!sJ6!s\Y!sJ5!tp|!vQ+6J!vF1CO2S6OQ5aO3S6P!vI+Q!s^4M!s^1@O2S6R!s{-YO3S6S!w4-T!si4FQ!t0-U!tq'!s/+!sW'!tK6GQ5\!s`+V!s`3!sN,L!sW-!#M/,6W!sY'W!tD4V!tD3!s/,U!sSN!zR,X!tR-[O3S6X!tU+Y!u0?!sN-Z!sN'Z!t>4!si4!uI+!sr,O!wz-[!u|+!s_4Y!t'4!tF5!sS8!#Pr+!s$~!s$T!#RN2!s+$!#R:%f2!#RS%4O2S6[O4!#Rj+cf5!sB&5O2S6\!#ED$!#RbA!#OX^5mO3S6]!#b=,QO2S6^!#OXM6^!sa'lO2O3S6_!#O+/S6`O7S6a!#RkB!u=^eQ5iO3S6bQ3uQ!u2J!tt&!#Se'6cO7S6d!ttD!#Q$U6^!#Q$S6_!#Rb'S6e!tcDM!tcWg00XcS6fQ3t!t;'6S6!#VdBQ!#W-C!#W}G!y4,h!t?D!s=9!tx/!w[96dQ6aO7O8!z9w!z'%!u>+!sSB]!z'0!#X#y!#WL1J!}D%i!z;1!#k'&S6jO8!s$/!#WYF!#WQ$i2U4__x4!s4$Ui2V4__x5!s4$VQ!#C}1!#WB'0Q5lO2S6kf3!#Lk&!#W/$f0!#M?/f3Q3ZO2!#Wh-f5O2f3O2S6lO!#Wj&5!sm%\f3Q1Ef5f6O2S6m!#Q:$~Q1?f!$?}$!#Wy'!#X}%!#Lo$Q1[!#6^$n!sS&!$=:$S6o!sV-!#R$+f9!#YN$6pf!$=A'f:f;O2S6qf9!u517!u^&r!sR'6qf7O2!#J0+!sQ&6pf!$@a%6r!sj&!#[?'8!#jg$9!uX%9!s9&!#jd%!#ZD@!s+A!#Zb1!s+$U!s+$Vf0!#Q=/cO1O2S6sp+02ap+02efSp+02bfMfNfRfTf`p+01cfWfXO=!y@$!#[:z!#Qc%T!v3%E!v3%E!s<,!#mt'!#[?~49Q5{Q4?Q5|Q!#R9U60Q61Q62Q64Q65Q67Q68Q69Q6:Q6;Q!#Na'!#N9y!#N?66L!#Lh-t!#B/&t!sN3!#Dp+O!#My%u!s\+v!s\'v!t+4FQ!sN-w!sN'!s/>v!s/F!snX!tb/!#Hg2OQ5X!#C6%!tx%x!sd'x!sd3!u~,L!#ID0y!sY'!s/>x!s/<!#Jt/!#GN&!#L$/z!sP?!u5%!sP&{!t''!s/+z!s84!tO>L!#M#-|!sN'|!sN4F!#J;-}!sN=J!w+-[O3S6~!s\'70!tT<!#Un'6EO1O2S71Q!s^-2!sU371!t3-!v<5!tW+Z!#Hh,!sq%3!v93!tc+!sA+!t=+!tF?!yb-6J!t004!t#3!x~+!sA,2!v#3!tT,!s\+v!sS4!{\4!sS>!s\,v!sS4!sn5!sS>!#3%'}!#N2~!#N2s!#y[-6O2f7!#yX+f2Q!#N<0!sQ-7O2!#z'-f7Q!#NKI!#Hpl!#CM%hO2S75Q!#Hv0!#Dn'!#D@@eQ6fQ!$3%&Ym!zx$5!#Nl&HO2O3!s3'5O2S76!#zZ+8S77!#Npwn!#Nb06cO7S7!#Hpw!#z[$!t9-`O7S79!t9C!#N,D!#M:D!#LCE!#M\`76!y#0S7:!#M\{79Q78!#M\0r!#JX0!#J\P!#JT$!#JL$i2W4__x6!s4$Wi2X4__x7!s4$XQ!#@T74c!#F~'S7;!#I5%3!#m3'!}n$6!#lu+!#Ju-5l!#Ju%6!'Mn+5sf5!#HT%m!#{j/6!#{j/6!#I9&!t?&7!#J{16n!#Jt%8!sI+!#wi$!s3&;!#KS2Y!#I|+<!#Jq'<f=O2S7<!#Jq2;!#Jq$7=!sR'7<f;!#Jq8;!sG&=!#Jq-!#Kr$Q1\f;Q1U!#Jbb!#JnI!s+$W!s+$Xf0!#oQ%!%#/%!#n?$!s3&!#K&,b!#K&$efC!#K+1p+01jfWfXOA!ym$!$#E~W!#K%2W!$#E,!$#B~!$#B;5xQ5y!#z\7HQ5z!#zR+6O2ei2Y4APW!|t%Yi2Z4APWP!s4$Zf1f0O2n200100001012!s/$0!$<~$>!$#u-i2[3WNZ!s3$[Q!$bx$!$\Y%f!s+$!$Z|,Q1kp!$i_$!+;`%S7>O2!'f~$mJp!$[s&Ap!$$B$<!$+i$@O2O!#VA$7g01nRp!$\C/@p!$[O&!u_$!$p6%7>!xx$!uw$!#P%,A!wh$!$%U2AQ3Z!t^%f3f1!$=B~!$=Bu!#Nq7!#FY&5`!#KI-!sM4!#Fw'R!#Kp/7!sw'7!$>J+DT!#F=,SO3!sl+g00I8!s-&a!tZ$hO2!su$!sF+GPS7!$Lu%H9!s-&Z!$Jz&7AQ6L!sS'!#Hl+!sW$Q7AQ6JO3!#l~%!tp+O2!#E02!#CX=6[f2!#B~,5!s2-!sU16\!#CO/!sO-!#CTD!#A:E!$?#b4O2S7BQ5o!$?#%!#b/H5H!$9N+7B!#iu$7C!#b=5D!tm[7Bg00_SS7DQ!#Eb+^O2S7EQ1<!wc%uQ!sD%7EQ19O3S7F!u3'!tN_!#gH$7B!srg!#EE$!tt,1Q2MO1O3S7G!t,J!#C/D!#BZE!#F<U7C!$AqN!u]%B!xo6E!wGX!#qw/7H!zKG!xk+O7!#DKhQ!#5d1!#Cu65!#CY$!#Cu'!#dq'2!$4I$7I!$A5+5s!#::$J!#D@'!%%E,\Q1[!#hB,6Q5lO!'Z+&!sB$7O2Q6o!#Bs+8!#hu$!$~E'f9!#E7$8!#BV+!#D?'\f8!${K%!#BBp!#B6'\!#B6-\!$2:'\p+02_fNfCfMfUfZp!%XQ&]p+01dfR!#f8z!ut'!$BG'!ut%!#ew~49Q4<Q4@!$TB~!$TByQ5b!s/'^!$RR8!$Q~~e!#9r+!#z@Ob!#9dK!#Rl,!#s{$!~nM!~\-J!}?&1!#M1-4!}<%2!}<+2!#OM'!}<,Ef3!#mR$!$K}1!#p_G!$K}7_!$_d'!$K}~LQ5T!|A~!|A$!$]]~!$]]n!$kY>Q!$k0+!|-pp!#|$1L!#}N[5NQ!$U7&!{bLA!s+$!$hK;!#:}$K!$hN;!sE$L!{F9!$hI<!{C&!|6%!$hA&_!#M_%!$TZ'!$hA&!yd-!{Th!$T%~!$T%&5ue!%0=%!$S?&!%65%!ua$@Q1[O!%5n$!%]b%2Df0Q!%|=&p!%?Y$!%|0-!#Qx$p!%DI%2@g00dQp!$SV%6!sm,!#R4$!sp08!sp1f0i2\2N!#T;$\!%E>,=Q43g01oj!%/w1p+022O3O6p+01fg02!%:P%!t=$!%/[%=Q1zp!#SV&<O2S7MQ1{p!%0C&;O2S7NQ1{Q!%0I$!s6$Op+01b!$O+%=!#hP%P!#=i$!s9$!$O+4!#P-$!$O%17Q!$O%Y!&vy$S7R!$O%/G!$O%2!$PI$O2Q5}!$Nw,7S!$Nw%!$Ph%7T!$Nw5!%$_%7U!#Cf$7U!u60S7V!$Nw%!sN'W!$Nw/4g!#9f$4g!$Nj07X!$Nj%!%$F%7Y!$Nj2!&d6,!sZ'Z!$Nj%!%#~%7[!sZ-qp+02K!sR,\!$N`+!%#Y%7]eS7^Q7]!$N`5!%#C%7_!u[&!%{#$O2S7`!#@Tk!#702AQ1?f1O2S7a!#7:B!#>U,7H!#5oB!t;$\!%DE'Z!#>H%!#5%-!#=1$Zp+01[O!$rg$!#FWs!{i'L!#FK~RQ7PQ!|KV7RQ7SQ7TQ7VQ7WQ7XQ7YQ7ZQ7[Q7\Q!y<+!xl}!xbE!#<_?!$;+$!#TH4!s[G!#Q3'!y^GZQ6k!#OB%Z!#;u$5l!#Op%!yg:V!yg~E!}b%!tQ+!yo~!t>,=!+,E$!t>$f1Q49Q2AQ1!%W4%g022QQ7MO1S7bQ7bO3S7cg023YS7dQ3a!sj+1[O2S7eg024eS7fQ6BO1S7gO3S7hO2S7iQ!%DR'CQ7eQ6BQ7bO5S7!%au%!tB15ES7kQ7OO1S7lQ7kQ7NO1S7mO3S7nQ!tH2!t-$oQ7f!$yL$7pO3S7qO2S7r!tC0oQ42Q7lO5S7sO2S7t!tF56^S7u!tF&vQ7u!tF&wO3S7x!tF3FQ1RO1S7yO2S7zQ!tF%{O2S7|!tF0z!tF$vO5S7}O2S7~!tF587S80!tF%81Q80!tF%82O3S83!tF3iO2S84!t>%85O2S86!t>/84Q42Q81O5S87O2S88!t>59PS89!t>&:Q89!t>&;O3S8<!t>3TO2S8=!t>&>O2S8?!t>0=!t>$:O5S8@O2S8A!t>5:mS8B!t>&CQ8B!t>&DO3S8E!vv6rO1S8FO2S8G!tF&HO2S8I!tF0G!tF$CO5S8JO2S8K!tF5<GS8L!tF&MQ8L!tF&NO3S8O!tF3_O2S8P!t>&QO2S8R!t>0P!t>$MO5S8SO2S8T!t>5=`S8U!t>&VQ8U!t>&WO3S8X!t>23CO2S8YQ!|3$8ZO2S8[!t>0YQ6BQ8VO5S8\O2S8]!t>5?:S8^!t>&_Q8^!t>&`O3S8a!t>3NO2S8b!t>&cO2S8d!t>0b!t>$_O5S8eO2S8f!t>2Q1x!t9&g!s1$!t9$hO3S8i!t93:O2S8j!t9&kO2S8l!t90j!t9$gO5S8mO2S8n!t932V!t9&o!s1$!t9$!w^$q!yD6!$~W'5O1S8rO1O1S8sO1S8tO2S8u!xA&vO2S8w!tV0u!xA$oO5S8xO2S8y!tV4Z!tV&z!s1$!tV${O3S8|!ui3?O2S8}!t9&~O2S90!t90}!t9$zO5S91O2S9!#5L2Q2!x7&93!s1$NO1S94O3S95!ui<I!ua$96O1S97O2S98!tN%99O2S9:!tN/98Q42Q93O5S9;O2S9<!tN4]!tN&=!s1$!tN$>O3S9?!ua3AO2S9@!t9&!s3$B!t90@!t9$=O5S9CO2S9D!zw5@T!#9K$9EQ9EO3S9F!t33EO2S9G!yY%9HO2S9!~\09GQ6BQ9EO5S9JO2S9!~\6A^S9!~\&9MQ9!~\&9NO3S9!~\33!t1$P!t>&QO2S9!~\09P!t>$MO5S9SO2S9!~\6C7S9!~\&9VQ9!~\&9WO3S9!~\4TO2S9Y!vc&ZO2S9!~\09Y!vc$VO5S9\O2S9!~\6DPS9!yK'_Q9!yK'`O3S9a!yK8!+hz$S9bO2S9c!tK&dO2S9e!tK0c!tK$_O5S9fO2S9g!tK5EkS9h!tK&iQ9h!tK&jO3S9k!uc3!uV$l!t>&mO2S9n!t>0l!t>$iO5S9oO2S9p!t>5GFS9q!t>&rQ9q!t>&sO3S9t!~s?q!%2='9uO2S9v!tU&wO2S9x!tU0v!tU$rO5S9yO2S9z!tU5H`S9{!t/'!,;[4!s51!+A[$O1S9|!%3l+!s$,S9}!spE!~<%~!sf8:0!uf$g02InS:1!v<$O4S:2Q9{Q9}Q!sF&Q:1!vL$O4S:3O3S:4!vN<2Q1m!t,,5O2S:6!{z%:7O2S:8!vN/:6Q6BQ:2O5S:9O2S::!#3Z2!tU0g02KJS:;!tu+<!tu3;!tu+=O3S:>!tu52DO1S:?O2S:@!tf&AO2S:!#4//:@!tf$<O5S:CO2S:!#4/5LgS:E!ye%:FQ:E!ye%:GO3S:H!v=88s!v3%IO2S:J!y[%:KO2S:L!tK0JQ42Q:FO5S:MO2S:N!tK5NCS:O!tK&PQ:O!tK&QO3S:R!{2>!#:z$!tU%SO2S:T!tU&UO2S:V!tU0T!tU$PO5S:WO2S:X!tU5O`S:Y!tU&ZQ:Y!tU&[O3S:\!tU83>!tK%]O2S:^!tK&_O2S:`!tK0^!tK$ZO5S:aO2S:b!tK5Q:S:c!tK&dQ:c!tK&eO3S:f!tK59|O1S:gO2S:h!tF&iO2S:j!tF0h!tF$dO5S:kO2S:l!tF5RSS:m!tF&nQ:m!tF&oO3S:p!tF6~O1S:qO2S:r!tF&sO2S:t!tF0r!tF$nO5S:uO2S:v!tF5SmS:w!tF&xQ:w!tF&yO!#IV&3!vn%O2S:z!t'/3!vk%xO5S:{O2S:|!|t31E!~$9!+zR&!%i7+!s$&2S:}Q4e!sT$4O1S:~g02UFS;!#KJ$O2O2S;1Q1EQ!sN%:~Q;!#KZ$!sA%2O3S;!u-+_!}?%;4O2S;5!u10_Q6BQ;1O5S;6O2S;7!v65V_S;8!v6%;9Q;8!v6%;:O3S;;!wV248O2S;<!wN%;=O2S;>!t>/;<Q42Q;9O5S;?O2S;@!t>5X8S;A!t>&BQ;A!t>&CO3S;D!}2>!%l',;EO2S;F!tU&GO2S;H!tU0F!tU$BO5S;IO2S;J!tU5YQS;K!tU&LQ;K!tU&MO3S;N!#7E>2Q!%F1/;OO2S;!#K|%;QO2S;!#@F/;P!tZ$LO5S;SO2S;!#@F5ZiS;!#@F%;VQ;!#@F%;WO3S;X!tZ6MO1S;YO2S;Z!tF&[O2S;\!tF0Z!tF$VO5S;]O2S;^!tF5\ES;_!tF&`Q;_!tF&aO3S;b!#?%2;O2S;!#@A%;dO2S;!#@A/;c!t>$`O5S;fO2S;gQ4!xq$hO2S;iO2S;jO2S;kO2S;lO2S;mO2S;nO2S;oO2S;pO2S;qO2S;rO2S;sO2S;tO2S;uO2S;vO2S;wO2S;xO2S;yO2S;zO2S;{O2S;|O2S;}O2S;~O2S<0O2S<1O2S<2O2S<3O2S<4O2S<5O2S<6O2S<7O2S<8O2g02]aS<9Q7iQ7jQ49Q7cQ7hQ3yQ1?Q7b!%<d$2!#{'%Q7eQ7gO2S<:Q3^!#]K$3_Q7e!#{&&!sO%<:p!%@1+3`!sF&S<;!%<B$!#b1~!#b1~!#b1,!$}w\!$u0'tO3S<<Q75O3S<=Q3uQ6i!$%'HPQ3uQ<<!$%'+!#bEC!x-+!#wV$[O2S<!%;'$!s8&JO2S<!%G2'f0!%At$<@Q<>!#mk%!#bc+O!%\|$!#b^r!tr-p!#mH$!tu$!%x/$S<B!s>,!t{$!%Df/L!t~&DQ<A!$1T~!$1T%!{/$!{,~!{,q!$$3W!{G]JQ5i!$D/O!%#8%!$$k&O7S<E!$$k+!tWV!|\%!$2aJ!u++oO3S<F!|j2!$%\H!w-&!{%'f1!#Q$$<G!#s%&6kf!#@I$<H!}C01!{L&!#wL$!$2[&7IQ<I!#zb/!$%]'!}:%]!}?$fPO3S<!zz%!}Dy<Bp+0!#n\+!s3$!#ef$<K!|y~!|y+!$%^$7heO4O3Q49Q7tQ<8Q<9Q7rQ7s!s8$nQ7q!#:M&m!#:M2oQ7pO2S<L!#:M/o!#:M1L!#:M1!sF$S<M!#:M~!#:M~!#:Mu!#:E$N!$MT%:~O2S<OO3S<P!#:XTN!#:X\hO2S<Q!tN$Q!#:N&<@Q<Q!#:D~!#:D@!ta$R!v1&SQ!#:7&<DQ<R!#:&~!#:&&M!#:&~!#:&~!#:&J!#8\bP!#8\M!#8N%N!#8NX!#8'4!y3$T!y3$!#8'-T!#8'8Q!#7s~Q<S!#7s,<K!z]~!z]+!#7f%q!#7f+~Q<7Q<9Q7|Q7}!s8$xQ7{!#7f&w!#7f2z!#7f%U!#7f/z!#7f1U!#7f1!sF$S<V!#K5~!#K5~!#K5vs!w#$yO2O3S<WQ!#7c$X!#7cTW!#7c[7yO2S<Y!#7c4Y!#7c~!#7c?!ta%Z!#7c%[!#7c/Z!#7c~!#7c&V!#7c~!#7c~!#7c~!#7c-X!#7cTW!#7ci!y3%\!#7c3\!#7c~!#7c;[!#7c1Z!#7c~!#7c-{!#7c'88Q<6Q<9Q86Q87!s8$3Q85!#7c%82!#7c1!$2A$2S<]!#7c-84!#7c1]!#7c0!sF%S<^!#7c~!#7c~!#7c{1i!#7c$_!#7c%`!#7cT_!#HH\iO2S<a!#7c4a!#HH~!#HH@!ta$b!#7c%c!#7c/b!#7c~!#7c&^!#7c~!#7c~!#7c~!#7c-`!#7cT_!#HHj!y3$d!#7c3d!#7c~!#7c;c!#7c1b!#7c~!#7c,85!#7c+AQ<5Q<9Q8?Q8@!s8$<Q8>!#7c&;!#7c2=!#7c%e!#7c/=!#7c1e!#7c1!sF$S<f!#7c~!#7c~!#7cmp!#7M%g!#7MS!&;Q'!#7MO7K!#7C37K!#7C~!#7C@TO2S<h!#7C%i!#7C/h!#7C~!#7C&f!#7C~!#7C~!#7C~!#7C-g!#7CS!zV-!#7C[7L!#792!$lH$!#79~!#797i!#791h!#79~!#79->!#79+KQ<4Q<9Q8IQ8J!s8$EQ8H!#79&D!#792G!#79%j!#79/G!#791j!#791!sF$S<k!#Gv~!#Gv~!#Gv{8F!#Gv$l!#7O%m!#GvTl!#Gv[8FO2S<n!#Gv4n!#7Y~!#7Y?!ta%o!#7Y%p!#7Y/o!#7Y~!#7Y&k!#7Y~!#7Y~!#7Y~!#7Y-m!#GvTl!#Gvi!y3%q!#Gv3q!#7c~!#7c;p!#7c1o!#7c~!#7c-H!#7c+TQ<3Q<9Q8RQ8S!s8$OQ8Q!#7c&N!#7c2P!#7c%r!#7c/P!#7c1r!#7c1!sF$S<s!#7c~!#7c~!#7cvvO3S<t!#7[%u!#7[Tt!#XS\_O2S<v!#7[4v!#H6~!#H6@!ta$w!#7[%x!#7[/w!#7[~!#7[&s!#7[~!#7[~!#7[~!#7[-u!#7[Tt!#XSj!y3$y!#7[3y!#7[~!#7[;x!#7[1w!#7[~!#7[-Q!#7[+]Q<2Q<9Q8[Q8\!s8$XQ8Z!#7[&W!#7[2Y!$F+%z!#7[/Y!#7[1z!#7[1!sF$S<{!#H@~!#H@~!#H@{3C!#H@$|!$2m%}!#7cT|!#7c[3CO2S<!,vE%!#7c-~!#7c~!#7c?!ta$=!$4E%=1!#7c-=0!#7c~!#7c&{!#7c~!#7c~!#7c~!#7c-}!#7cT|!#7ci!y3%2!$C_2=2!#7c~!#7c:=1!#7c0!z]~!z]'!#7c%Z!#7c+fQ<1Q<9Q8dQ8e!s8$aQ8c!#7c&`!#7c2b!#7c$=3!#7c/b!#7c0=3!#7c1!sF$S=4!#7c~!#7c~!#7c|NO2O3S=5!#7c$=6!#7cS=5!#7c\NO2S=7!#7c3=7!#7c~!#7c@!ta$!'gD$S=9!#7c/8!#7c~!#7c%!za$!#7c~!#7c~!#7c~!#7c&!z`%!#7cO!z`-!#7ca!y3$:!#7c3:!#7c~!#7c;9!#7c18!#7c~!#7c-c!#7c+nQ<0Q<9Q8lQ8m!s8$iQ8k!#7c&h!#7c2j!#7c%;!#7c/j!#7c1;!#7c1!sF$S=<!#7c~!#7c~!#7c|:!#7c$=!#7c%>!#7cT=!#7c\:O2S=?!#7c4?!#7c~!#7c@!ta$@!#7c%A!#7c/@!#7c~!#7c&<!#7c~!#7c~!#7c~!#7c->!#7cT=!#7cj!y3$B!#7c3B!#7c~!#7c;A!#7c1@!#7c~!#7c-k!#7c+yQ;~Q<9Q8wQ8x!s8$qQ8v!#7c&p!#7c2u!#ib$=C!#7c/u!#7c1C!#7c1!sF$S=D!#zG~!#zG~!#zG|t!#7c$E!#ij$=F!#7cTE!#7c[8tO2S=G!#ij3=G!#7c~!#7c?!ta%H!#ij$=I!#7c/H!#7c~!#7c&D!#7c~!#7c~!#7c~!#7c-F!#7cTE!#7ci!y3%J!#ij2=J!#7c~!#7c;I!#7c1H!#7c~!#7c-v!#7c'92Q;}Q<9Q90Q91Q49Q8|Q8~!#7c&{!#7c2}!#7c%K!#7c/}!#7c1K!#7c1!sF$S=L!#HH~!#HH~!#HH|?!#7c$M!#7c%N!#7cTM!#HH\?O2S=O!#7c4O!#HH~!#HH@!ta$P!#7c%Q!#7c/P!#7c~!#7c&L!#7c~!#7c~!#7c~!#7c-N!#7cTM!#HHj!y3$R!#7c3R!#7c~!#7c;Q!#7c1P!#7c~!#7c-~!#7c+<Q;|Q<9Q9:Q9;!s8$5Q99!#7c%94!#7c1!%d-$2S=S!#7c-98!#7c1S!#7c0!sF%S=T!#7c~!#7c~!#7c{97!#7c$U!#7c%V!#7cTU!#7c[97O2S=W!#7c4W!#7c~!#7c?!ta%X!#7c%Y!#7c/X!#7c~!#7c&T!#7c~!#7c~!#7c~!#7c-V!#7cTU!#7ci!y3%Z!#7c3Z!#7c~!#7c;Y!#7c1X!#7c~!#7c,99!#7c+DQ;{Q<9Q9BQ9C!s8$?Q9A!#7c&>!#7c2@!#7c%[!#7c/@!#7c1[!#7c1!sF$S=\!#HH~!#HH~!#HH|A!#7c$]!#7c%^!#7cT]!#HH\AO2S=_!#7c4_!#HH~!#HH@!ta$`!#7c%a!#7c/`!#7c~!#7c&\!#7c~!#7c~!#7c~!#7c-^!#7cT]!#HHj!y3$b!#7c3b!#7c~!#7c;a!#7c1`!#7c~!#7c-A!#7c+KQ;zQ<9Q9IQ9J!s8$FQ9!$e3&9E!#7c2G!#zO%c!#7c/!$e31=c!#7c1!$e3$=d!#7c~!#7c~!#7c|E!#7c$e!#zO%f!#7cTe!#7c\EO2S=g!#zO4g!#7c~!#7c@!ta$h!#zO%!$uf/=!$uf~!$uf&!za$!#7c~!#7c~!#7c~!#7c'f!#7cTe!#7cj!y3$j!#zO3j!#7c~!#7c;!$up1=!$up~!$up-9!$e3+9TQ;yQ<9Q9RQ9S!s8$OQ9!$e3&9!$e32!&:U$2S=k!#7c/!$e31=k!#7c1!$e3$=l!#7c~!#7c~!#7c|H!#7c$m!#7c%n!#7cTm!#7c\HO2S=o!#7c4o!#7c~!#7c@!ta$p!#7c%q!#7c/p!#7c~!#7c&l!#7c~!#7c~!#7c~!#7c-n!#7cTm!#7cj!y3$r!#7c3r!#7c~!#7c;q!#7c1p!#7c~!#7c-!$e;+9]Q;xQ<9Q9[Q9\!s8$XQ9!$e;&9!$e;2!&Iz$2S=s!#7c/!$e;1=s!#7c1!$e;$=t!#7c~!#7c~!#7c|T!#7c$u!#Y,%v!#7cTu!#7c\TO2S=w!#Y,4w!#7c~!#7c@!ta$x!#Y,%y!#7c/x!#7c~!#7c&t!#7c~!#7c~!#7c~!#7c-v!#7cTu!#7cj!y3$z!#Y,3z!#7c~!#7c;y!#7c1x!#7c~!#7c-!$e;+9gQ;wQ<9Q9eQ9f!s8$aQ9d!#7c&!$e;2!&Y:$2S={!#7c/c!#7c1{!#7c1!sF$S=|!#zO~!#zO~!#zO|b!#7c$}!#7c%~!#7cT}!#7c[9bO2S>0!#7c3>0!#7c~!#7c?!ta%1!#7c$>2!#7c->1!#7c~!#7c&|!#7c~!#7c~!#7c~!#7c-~!#7cT}!#7ci!y3%3!#7c2>3!#7c~!#7c:>2!#7c0!z]~!z]'!#7c%d!#7c+pQ;vQ<9Q9nQ9o!s8$kQ9m!#7c&j!#7c2l!#7c$>4!#7c/l!#7c0>4!#7c1!sF$S>5!#7c~!#7c~!#7cmj!#7M$>!$ubT5j!#H2\ZO2S>7!#7M4!$ub~!$ubA!ta$8!#7M%!$ub/>!$ub~!$ub&!zK$!#7M~!#7M~!#7M~!#7M&>!$ubT!z`-!#7M[<G!#7C2<G!#7C~!#7C;!$uX1>!$uX~!$uX-9m!#7C+zQ;uQ<9Q9xQ9y!s8$tQ9w!#7C&s!#7C2v!#7C%!&^$/9v!#7C1!&^$1!sF%S>;!#H$~!#H$~!#H$|uO2O3S><!#7Y%!&^0T>!&^0\9uO2S>>!#7Y4!&]t~!&]t@!ta%!&Ma%>@!#7Y/?!#7Y~!#7Y&;!#7Y~!#7Y~!#7Y~!#7Y-=!#7YS><!#H$j!y3$A!#H$3A!#7c~!#7c;@!#7c1?!#7c~!#7c-w!#7c'::Q;tQ<9Q:8Q:9!s8$4Q:7!#7c%:3!#7c1!'+b$2S>B!#7c-:6!#7c1B!#7c0!sF%S>C!#7c~!#7c~!#7c{:5!#7c$D!#z/$>E!#7cTD!#7c[:5O2S>F!#z/3>F!#7c~!#7c?!ta%!'_|%>H!#7c/G!#7c~!#7c&C!#7c~!#7c~!#7c~!#7c-E!#7cTD!#7ci!y3%!&l@3>I!#7c~!#7c;H!#7c1G!#7c~!#7c,:7!#7c+DQ;sQ<9Q:BQ:C!s8$>Q:!$T6&:=!#7c2@!#7c%J!#7c/!$T61>J!#7c1!$T6$>K!#7c~!#7c~!#7c|!$uX$>L!#7c%M!#7cTL!#7c\?O2S>N!#7c4N!#7c~!#7c@!ta$!,@Z%>P!#7c/O!#7c~!#7c&K!#7c~!#7c~!#7c~!#7c-M!#7cTL!#7cj!y3$Q!#7c3Q!#7c~!#7c;P!#7c1O!#7c~!#7c-!$T6+:NQ;rQ<9Q:LQ:M!s8$HQ:K!#7c&G!#7c2J!#Y,%R!#7c/J!#7c1R!#7c1!sF$S>S!#7c~!#7c~!#7c|I!#7c$T!#Y,%U!#7cTT!#7c\IO2S>V!#Y,4V!#7c~!#7c@!ta$!$w;$S>X!#7c/W!#7c~!#7c&S!#7c~!#7c~!#7c~!#7c-U!#7cTT!#7cj!y3$Y!#Y,3Y!#7c~!#7c;X!#7c1W!#7c~!#7c-K!#7c+XQ;qQ<9Q:VQ:W!s8$RQ:U!#7c&Q!#7c2T!#7c%Z!#7c/T!#7c1Z!#7c1!sF$S>[!#7c~!#7c~!#7c|S!#7c$\!#7c%]!#7cT\!#7c\SO2S>^!#7c4^!#7c~!#7c@!ta$!$w;$S>`!#7c/_!#7c~!#7c&[!#7c~!#7c~!#7c~!#7c-]!#7cT\!#7cj!y3$a!#7c3a!#7c~!#7c;`!#7c1_!#7c~!#7c-U!#7c+bQ;pQ<9Q:`Q:a!s8$\Q:_!#7c&[!#7c2^!#7c%b!#7c/^!#7c1b!#7c1!sF$S>c!#7c~!#7c~!#7c|]!#7c$d!#7c%e!#7cTd!#7c\]O2S>f!#7c4f!#7c~!#7c@!ta$g!#7c%h!#7c/g!#7c~!#7c&c!#7c~!#7c~!#7c~!#7c-e!#7cTd!#7cj!y3$i!#7c3i!#7c~!#7c;h!#7c1g!#7c~!#7c-_!#7c+lQ;oQ<9Q:jQ:k!s8$fQ:i!#7c&e!#7c2h!#7c%!&lJ/:h!#7c1!&lJ1!sF%S>!&lJ~!&lJ~!&lJ|:g!#7c$!&lJ%>!&lJT>!&lJ\:gO2S>!&lJ4>!&lJ~!&lJ@!ta%!&lJ%>!&lJ/>!&lJ~!&lJ&>!&lJ~!&lJ~!&lJ~!&lJ->!&lJT>!&lJj!y3%!&lJ3>!&lJ~!&lJ;>!&lJ1>!&lJ~!&lJ-:i!#7c+vQ;nQ<9Q:tQ:u!s8$pQ:s!#7c&o!#7c2r!#7c%!&lJ/:r!#7c1!&lJ1!sF%S>s!#7c~!#7c~!#7c|q!#7c$!&lR%>!&lRT>!&lR\:qO2S>!&lR4>!&lR~!&lR@!ta%!&lR%>!&lR/>!&lR~!&lR&>!&lR~!&lR~!&lR~!&lR->!&lRT>!&lRj!y3%!&lR3>!&lR~!&lR;>!&lR1>!&lR~!&lR-:s!#7c+|Q;mg02^;Q:zQ:{f0!s>%;7Q;lQ<9Q;5Q;6!s8$3Q;4!#7{%;2!#7{1!+=l$2S>!&lj/3_!#7{1!&lj1!sF%S>!&lj~!&lj~!&ljnP!$36%|!#7eS!-nF'!#7eO<@!$3+3<@!#7[~!#7[7<D!$2w%}!#7N-<D!#7N~!#7N&!&l=~!&l=~!&l=~!&l=-!zI%!$dtPP!#7Nd5R!$2m25!&%G~!&%G;>}!#7D0!zS~!zS'!#7D$;4!#7D';@Q;kQ<9Q;>Q;?!s8$;Q;=!#7+&:!#7+1!+LZ$2S>~!#7+-;<!#7+1~!#7+0!sF%S?0!#H%~!#H%~!#H%u5fO3S?1!#Gy$?2!#7:S?1!#Gy[48O2S?3!#Gy3?3!#Gy~!#Gy?!ta%4!#Gy$?5!#7Q-?4!#7Q~!#7Q%!zY$!#7Q~!#7Q~!#7Q~!#7Q&!z`%!#7QO!z`-!#Gy`!y3%6!#Gy2?6!#7[~!#7[:?5!#7[0!z]~!z]'!#7[%=!#7[+JQ;jQ<9Q;HQ;I!s8$DQ;G!#7[&C!#7[2F!#7[$?7!#7[/F!#7[0?7!#7[1!sF$S?8!#X^~!#X^~!#X^{;!%pZ$?9!#7c%:!#7cT9!#7c[;EO2S?;!#7c4;!#7c~!#7c?!ta%<!#7c%=!#7c/<!#7c~!#7c&8!#7c~!#7c~!#7c~!#7c-:!#7cT9!#7ci!y3%>!#7c3>!#7c~!#7c;=!#7c1<!#7c~!#7c-G!#7c+TQ;iQ<9Q;RQ;S!s8$NQ;!%pZ&;M!#7c2!'Vg%??!#7c/!%pZ1??!#7c1!%pZ$?@!#7c~!#7c~!#7c|O!#7c$A!#7c%B!#7cTA!#7c\OO2S?C!#7c4C!#7c~!#7c@!ta$D!#7c%E!#7c/!#Xs~!#Xs&!za$!#7c~!#7c~!#7c~!#7c'B!#7cTA!#7cj!y3$F!#7c3F!#7c~!#7c;E!#7c1!#X}~!#X}/!%pZ+;^Q;hQ<9Q;\Q;]!s8$XQ;[!#7c&!%pZ2!+z-$2S?G!#7c/Z!#7c1G!#7c1!sF$S?H!#7c~!#7c~!#7c|Y!#7c$I!#7c%J!#7cTI!#7c\YO2S?!+0d4?!+0d~!+0d@!ta%!+&a$S?M!#7c/L!#7c~!#7c&H!#7c~!#7c~!#7c~!#7c-J!#7cTI!#7cj!y3$N!#7c3N!#7c~!#7c;M!#7c1L!#7c~!#7c-[!#7c+gQ4?Q<9Q;eQ;f!s8$bQ;!%pZ&;a!#7c2!%pZ%?O!#7c/!%pZ1?O!#7c1!%pZ$?P!&%?~!&%?~!&%?|;!#7c$Q!#7c%R!#7cTQ!#7c[3;O2S?S!#7c4S!#7c~!#7c?!ta%!+l{$S?U!#7c/T!#7c~!#7c&P!#7c~!#7c~!#7c~!#7c-R!#7cTQ!#7ci!y3%V!#7c3V!#7c~!#7c;U!#7c1T!#7c~!#7c-!%pZ&!s5$!s$cg02^US?W!-+n%Cp!,D/$AQ1B!,CF$_eS?XO2S?Y!-\9%?XQ1[Q6B!-\P$!s=0hQ42!s=57y!s=81i!s=9T!s=88F!sT9_!s=83C!to83N!s=9:!s=88t!t&9?!s=897!sT9A!s=9E!tX9H!s=9!v299b!t&9Z!sT9u!s=8:5!tA8:?!s=9I!sk9S!s=9]!s=9g!s=9q!xQ9J!s=9P!to848!sT8;E!s=9O!s=9Y!vw9;!s=&VQ?Y!-znhQ1AQ1?Q7b!s/'m!s/'w!s/&82!s/';!s/'D!s/'N!s/'W!s/'`!s/'h!s/'p!s/'{!s/&94!s/'>!s/'E!s/'!sw'9!sw'9!sw'9j!s/'s!s/&:!u3':=!s/'G!s/'Q!s/'[!s/'e!s/'o!s/'y!s/&;!uW';:!s/'C!s/'M!s/'!t^';aQ1VQ1?!wDzl!s/'v!s/&81!s/'!tk'8!tk'8!tk'8V!s/'_!s/'g!s/'!ud'8z!s/&9!tC'9!vT'!wD,!sw'9!sw'9!sw'9i!s/'r!s/&:!vT':<!s/'F!s/'P!s/'Z!s/'d!s/'n!s/'x!s/&;!uW';9!s/'B!s/'L!s/'!t^';`!wDoO6eQ!#9o1g02`Dg02aSS?ZQ7NQ7M!s>$O3Q?ZQ7O!s6,O6eO<Q3yg02b`S?[g02cop+02>O1O2Q3yQ!s:$eH!s:5fa!s:2!/?j%!s8+2Rg02h;!s:0!35a+!s=+g02iXp!0Jn'p!1SG%23O4p+01IONi2]3HC!0,S$]i2^3AGm!s3$^i2_3APWpB012_i2`3AP!-]c$`!-q+'11!-p{$!-q+'i2a3PVH!sM$ai2b4_H1!-Eq$b!-qa1!s[-!sF$Qi2c3PV!s3%c!sSEd4_H1!04<$d!t^=!sT'e4_H1!04x$e!sTEf4_H1!s4%f!sTEg3_H9!s3$g!sSEh3_H8!s3$h!sS'1!sS<i3_H!-~y$i!sSEj3_H!/#\$j!tUEk3_H!/Ke$k!sSEl3_H!-J3$l!sSEm3_H!x`%m!sSEn3_H!x2%n!sSEo3_H!x1%o!v+Ep3_H!s3%p!sSEq2_!zq%q!tT?!#G=$012pi2r3SHI!s3$r!u/C!t#%i2s2S!s8%s!sX21!sX3!u#Et2S!y[%t!u#Ci2u2IV!sR$ui2v3APt!s3$v!s_+0!u,>n!sLHo!sLCi2w3RG!s3%w!syHp!sLHq!yKEx2SC!s2$x!sREy2G!-~\$y!sREz2Z!#5c$z!wt?!wH%{3T1!}P%{i2|2N!x%%|!s+$\i2}2H!wg%}i2~2RN!s2$~i302RGpB0130i312WM!s2$1i322MU!s2$2i333SA!x?$3!}&%!}]%5i341!sn$34i351!sm%5i362h!u8$36i371W!s1$7i381!uB$38i391s!s1$!#5#$7i3:2pv!s8$:i3;2HA!s2$;i3<1L!s1$<i3=2m!}{$3=i3>2mX!s2$>o").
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

