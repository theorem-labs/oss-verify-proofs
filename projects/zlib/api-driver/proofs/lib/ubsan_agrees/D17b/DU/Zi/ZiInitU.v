(* reloc14 0990c122b49f227e8c59c55158e1afa7 *)
(* pc-inflate            (Part D, ZI2_U's init_ field, on env14 / set-16 + the variant batch + r12): the U twin of
   mmap-port's ZiInitP (                 ): ZiStmt2DU.inflateInit__stmtU (r12's block premise) on the concrete
   ZiRepU.srep_inf, over the graded UBSan build (AddrU.f_inflateInit_, inflateInit2_'s body inlined). mmap-port's text with
   the U names; the walk is U's: the frame first, then the version / size / NULL checks, two UBSan alignment checks
   (strm, then the state), the zalloc hook (HookRawU), the denied branch (Z_MEM_ERROR, the z_stream as it was), the
   granted branch's stores and        's inflateReset2 run (H_ir2RunU.ir2_run_keep), the epilogue. The twin of the
   model's state reads the grant's own bytes ([init_st (bor body) b]); [seq_init] makes it SEQ to the G0 state. NEW.
                    , zlib 1.4 (the walk re-read against the 1.4 image, AddrU.f_inflateInit_ = inflate+0x450, 356 bytes):
   the grant is zeroed by memset (+ 0x7c), so the model reads the zero oracle and the twin is the model's own state
   ([init_st (fun _ => 0) b]); strm and mode are stored, then wrap / reqwrap (S + 16) and reqbits / wbits (S + 64)
   as two 8-byte stores, then `jal inflateReset` (+ 0xcc; H_ir2RunU.ir_run_keep): no inflateReset2 call and no
   window test in this function at 1.4. The statement is unchanged. *)
(*           decmapU: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require SymR2U.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool FMapPositive.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import HookU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import HookRawU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU ZiStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU ZiInitCellU H_reset2U H_ir2RunU H_uwrunU HookRawUProof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiResetU ZiUpdU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require U2Kit F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiInitU () := KReplay.lz_vm "#%RjI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib4Step8rw_cellsC:!slU4D17b2DU5DUImg5psegsC<!sn]3Tr22Sp8ZiStmtDUDfresh_zstream!tv%'C!vM15Logic3iffK!vf;4list02I!vFZ5Cells4cell00K!skf5!tx<3nat!yL/!sE71!uw,5Lists7ListDef6repeatC!{@@7Z_to_bv!{C>Z01!u\g1!xxoBU_FA_ZALLOC_HOOK''!t,oA!t,%FREE!t+&!ycB1I!zD8and00C56Stdlib6ZArith6BinInt1Z3add!sC<6of_natC!w@`5csize!y7,7Classes9MorphismsDiff_impl_subrelationC;!vi]2Zi>ZiCopyWalkULem>!#3Y&_cons2!t\?NReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4impl!sk?B!u{-_proper!sU5>!sU+_Prop@and_iff!tt+!yA=uni!}f0!tO5F!tO/!uH8!sY4@!sY1f!sS@Fr!w#,!uU$_proxy!sY?I!sY,!sc0!s\7?R!yX'!s6%=iff_!xB+!#3j?2!#3jf!#<OG1!{Eb7ZiInitU2zb!|7q9recast_CBK!#3T;!#3o84True!#>V-!sB-2eq!s@4!#9910K!s{=1K!s{;1!#4J`8!~r%wf!tj<!#6Y$0!t5a;!t5%bytesI4!#6k%9micromega:ZM!s1';!#7$$!t0$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKindI!#3v@!t\=4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op201!v8<8B!u&&C!xa@CZ!sT$Checker_sou!vm?bool!|:4!sF31!t@A=!t@0C!y]<4find!#FY78eq_ind_r!#7[>5flip!#<Y?Iiff_flip!#><4!s\,!#<,1flip!tb86!tb%!}`[7InitMem?!#>h'!#5`$!~Xa:!sq%size!#L;V8ZlibSpec6zmodel4Prog3blk!y7=prod00I!t;f<InflateState7codeptr00!u>g:!t%&Ieq6icoreqC!u#s9iset_back!t%zsane!t%znext!t%t=!t%$distcod!u0u<!t,$len!t+x!x<&its!t%zhold!t%{ea!t%{dmax!t%t:!t%$flags!zCzhavedict!v4zlas!t%{m!{Cw!w7%total!t&zw!#3Xw!t&&hav!v2{w!#<#j!#4Y5req!#3Vw!u0&!t&x!u0+wrap!{Iz!t%x;!t%%indow!t't?!t'-_blk!w=w_of_oracl!zMu7lay_re!#gR<!#k:&2!tIg6ZIface8arr_mak!uEu4HEAD!#Y]?3K!vat!#Et&1!#M0A!vapinit_u64!#XA8o!#GRi!t<132!z>uLENLENS!#g,;2le!sB>tC!w9<andb!#hH<leb!v>n7arr_get!syss!syp4parr!v1>t!v1pzlength!yHuorder_lK!#Q<@1!u_+5FSets<FMapP!#d1%;!s/'Map1t!sPK3add!xPskey!tMK5empt!sTL!#Y6$!~at16!x?t8CODE!~b$!t$f!#U3,3WDW!#9WtSYNC!#6r75False00!#[f79!sC$_ind!#e,?1!#dgE8!sJF6!sJF:!sJF2!#diA2!sjF!uJG3!$'W<!#nu+!#h`@3!t5F5!#e+H3!sMI5!{puis!#I2y7is!#[zx!u%$!#NCw!t$$!#NAw!t$$next!}a83no!#^>w!#JBq!#9;-len!u$t9!u$+!#>p<pow!#g2;:comparison!$+0=7!sL%eK!smG3!#|^D;!#}8&it!#}4EBPreOrder!#}9+!tx<;le_preorder!#:Gq:live_che!#gUu8is!t$m!u&-;!u&$!#Cil!t%-9hlen_li!#3Zu7is!#_+x9is!v'y!w-%off!#J%i!u+4!t%m!u+-8!u+$wa!#:gt6is!s~k!}84extra!}8x!t$l!u&-<!}8'!#b#z!t&o!u--=!u-$dist!u/x;is!t'p!{<4dyn!y:x!#tjx7is_n!#>^v!u%$di!#oSu7is_!#E$w7!{:%!#H+xwor!#=Tyode!u%v!#Y<$a!#6Gw!u%zis!$$'k!#U}-SEQ!#a|;3fst!$-Ms=i!s3%_state!$/Vh!#J,%5zstrm!#fzh7!u&&Ai!u2-C!#E|w6iv_lay!yIvvar_!#]Jh!w$&6!w$%!sxn>Z_STREAM_ERROR!v{xaux!#jH<neg!#jH=eqb!#6/x!#x9i!vd&<zs_set_adle!#i[<4la!#dDo@!tD&data_type!t&n:!t&&msg!s|n8MSG_NULL!szn?!tx&total_in!w#v!t%%ou!#ovoZ_OK!$R&i7init_s!#\A23Nat;of_num_uint!#X616!#cs$4uint!#y537Decimal!sD%9!sD@3!sD@8!sD@!$Q=[3Mem2w!$J@+!$dl$4List=!$di$!#Rr&!#4%:6!sF3!$eW1firstn!t/7;!sA%_all2!#kU2Peano2le!#\f,5!~e$8!s@$Na!w]$7le!$[41!tK15skip!tJ87!s@$_0!yQb;!yQ%CellU2sl!yP6!$cf64Znat5Nat2Z6inj_!#{e4!sH-7inj_!$dS?to!$dSZ2E16MemRel4cell!v'n3bor!uK9Z2Nat2id!t;ad7ZdLawsU:cell!sE%!u5n9piece_u32!$/{C!$RJ6;Zify!#cU+w_iff_rev!#=8<max!snB5mkrel!sKEapp!sK68ZifyInst@!$jq$_!yK%_eq!sxB7!u5&!#k-78!uN%f!teC6!te$2!sLB3inj!u1?7Inj_Z_Z!~p?!|}$!ty77iff_sym!|xCiff!sI>9is_nonneg!x9<8max_spec!sH<>pow_po!spD:pow!sJ&!#t|5!$`C:2!#uPC5Psatz!#yW7!sO84!sO6!$]B&3Pol!$]@E!sp&2!u>N!$_NE7!#>7i6u32_!$i?c!#3F664!tql64!tqy16!tql16!tqe8ZiResetU!$^F+split8!#6:<div!#E$V!tC$3J6U3IS6;is6_scalars!$q;WJ6S8ISLayout7is_ptrs01!tfd:is6_arrays!vwb6ZiRepU:isk_ranges!#6j59SatDivModCZ_div!#4,%!#4XB7div_mo!#@2<3mul!#@O<modulo!sF<=mod_pos_bound!sMAneg!sM25!#9;$PreOmega1Z;div_0_r_ext!sL>mod!sL+!#H'Y9LiaTuning9zify_done!|{j4ist0!yt]D6U6Segs6u8s6u_segs!u[[:CellBridge@!}i+C8!s/$!%0E@;bv_unsigne!$jT[6MState<!sn'_lit!ze=ad!xB$!uaq4_!#Gbe6ZiUpd!#FL%eqm3!#;qN!$5NF7!#<=D5!#=]J!sOL7!wQ=mul_0_r!$NHs!#eo11!#^6s;iarr_u16_of!t'{32!t'Z!#92/9is6_lensA!sqiworkA!#:phcodesA!#5bi:arr16_zero!sxn32!sx%!#:q;opp!|bE6!$W/=N!z\v7is!$hMx;!#wx%!$jUw8is!$l^y7is!$ncx8is!$jPy7is!$rlx7is_!$,?~!$%3w!$+:&!$&8{back!#3=j!#gg%_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
(*           speed (     step 1): lia without the div/mod cleanup pass *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** ** the fresh z_stream (dsl.c's new_stream), field by field *)
Definition zb (n : nat) : list byte := repeat (Z_to_bv 8 0) n.

Lemma fresh_split : forall (m : mem) pv, rw_cells psegs m pv fresh_zstream_cells' ->
  rw_cells psegs m pv [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 U_FA_ZALLOC_HOOK'')] /\ rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 U_FA_ZFREE_HOOK'')]
  /\ rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 104) [C8 (Z_to_bv 64 0)].
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiInitU ()) [] "#+tKp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q!sJ%:O1S1;O1pB1000g002]S1<g003;S1=g004AS1>f1f0g005IO4g006jS1?Q1=Q1>f2f1g007CS1@g007cS1Ag008hS1Bg009mS1CQ!s%~!s%~!s%%g00:LO1!s$%S1D!s1,E!s1'!s$;S1F!sIC!s$SS1Gg00:kS1HQ1;g00;JS1IQ1:g00<0S1JO2S1KQ1GO3S1LO2S1MQ1@Q!wZ$<NS1NQ1IQ19g00=SO2O1S1O!sF%Q!sA-?2!sA%P!sA2Q!t,%QO1S1R!sB'BQ1FQ!t\$Q1KQ1FO3S1SO2S1Tg00@PS1UQ1AO1O3S1VO3S1WO3S1XO3S1YO3S1Z!yg$A0S1[!yg,!t&'MQ!sd-\O4!sH'g00AKS1]!z9$AhS1^g00BHS1_Q1M!vE%`O2Q1YO4O2S1aO2g00CLS1b!sh&3f2Q1ZO4Q!tD+!s8$\O4S1c!s8'Q1]f2Q1`O2S1d!ss$S1eO2f0O3i205lemmapB0120g00D=S1f!u2%MQ1OQ1XO5f0O2Q1aQ1?Q1e!t9-Q1d!uX'O!uX/g!uX+3Q1]!sL$^Q1_Q1O!uJ%hO2Q1X!uJ%i!uJ$EZS1jp-0!s%%i211BpB1121Q1?g00FUS1k!sB%!s7%G<S1lO4S1mQ1[g00GZ!sc+!s^%!~d%Q!s\'!s>%!s8$?Q!sq-Q1?O4S1n!v`$g00HIS1o!s\2!tT%Q1m!xP$I;S1pg00I[S1q!sM7?g00JN!t,%O2S1rQ1nQ1mQ!sT'!sK%Q1r!s+$lQ1bO8O8O7S1s!vS&4f3!x1&tg00K;S1u!uo+Kn!s1+LdO3S1vQ1t!w5+4Q1]f3!xY&w!xY$!wu,4Q1wQ1gO4S1x!sV-!s<$hO2S1y!w[$S1z!y2$;!y%%Q1f!xW&OQ1PQ1W!x}'[Q1cQ1iO2!u>$z!t60y!y,'P!y,/{!tv0!sL$!y,%P!y,%|O2Q1W!y,%}O2Q!y$-!wM/!t8$!vJ'5f4!vJ&~Q!vE'Q1vQ1~!uq/5Q1]f4!v6%20!u{%21!sC-Q20!u{%2!zX%S23!uZ%21!sl/22Q1{O4S24!sb02Q1|O2S25!u5$S26O2S27!u8<n!sy$o!t&$!u%-21O4Q23Q27f0O;!wF/!vp%PQ1RQ1V!wF-t!s+$xQ1}O2!wN%26!t}05!wN'R!wN-28O!u515!wN'R!wN$29O2Q1V!wN$2:!wNJ6f5!wN%2;!uK1;!wN/6Q1]f5!wN&<!wN&=!sF1Q2<!wQ&>!w3&?!sD0>!w3&@!w3&AO2S2B!wt&!sr$2?!sx/2@Q!uh-!sj%@Q!u[0CO2S2D!wvE=!uQ1=O4Q2BQ2D!s^C?!s^1?O4Q2AQ2C!xV%!xX/!wz%RQ1T!ww+!x],~!zO,24Q2:O2!xe%[Q2;!w&5^Q1GO1S2EO2S2F!w2$!w/3F!sL$EO1S2GO2S2H!w7$!sL3HQ!sD%I!vf5I!sA$!vf&!t['!sG%7f6!sV&!s8+Q1]f6g00MTS2J!#C<$2KO2!#=n'N2Q1QO1S2L!zl/M!sj5Q2J!#D^'O7S2NQ!#Da%2OO1S2PO1S2Q!t#'Q1BQ1Dg00O\Q1DO1O2S2!{u0S!t/:6O1S2TO2!u=8!tQ&!t:%UO1S2V!sP?7O1S2WO2Q!uE@Q2NQ14!#AW%2XO1S2YO2Q!tp<2!s]-2!uz+Z!s,%[O1S2\O1S2]!u:B!u5$^O1S2_!sPA!t<+!w8+!t9%`!s,%a!sd?8O1S2bO2!zG2!tX1X!so%cO2!zH2!sM1\!sM%d!t|KZO1S2e!s[%f!s,%g!wRG!sZ%!sW%h!wOA2^!sM%i!tb+!t_?OO!#G/+2j!sY&!|P%!s$=f0!s{&8f7Q!#Dt$!tY'9Q1]f8Q!~J%k!w%29!}a$k!}|&l!vx2!sD%l!sD&m!u3/!sA%m!~B=:Q1]f9!tE&n!tE2:!sd$n!t#&o!tE2!sD%o!sD&p!tE/!sA%p!tE1!s`,;f:!xd2;Q1]f:Q2K!xB4!s@'Q!x'4!s@'!~>5!s@'V!s@<W!t6<Y!t6<]!st<_!s@<a!s@<!|V5!s@'!|I5!s@'d!st<g!uF<h!uF<!{N2!s='!{2T<Q1]f;!yY$!uH2=Q1]Q1]f<!sC%!y?%q!uS2!sK$2q!sD&r!ta/!sA%r!y];>!t,&=!t,/s!t,2!sK$2s!sD&t!t,/!sA%t!t,/!s^,?f>!w22?Q1]f>!zb7!s@'!zb5!s@'!zb5!s@'V!s@<W!t6<Y!t6<]!st<_!s@<a!s@<!zb5!s@'!zb5!s@'d!st<g!uF<h!uF<!zb2!s='!zbT@!yA&?!yA,!u62A!sH%Q1]f@!sK-!yM%u!tS/!sP$2u!yM9B!sm,A!sm4v!sm/!sP$2v!sm,!sk,CfB!vb2CQ1]fB!z:7!s@'!z:5!s@'!z:5!s@'V!s@<W!t6<Y!t6<]!st<_!s@<a!s@<!z:5!s@'!z:5!s@'d!st<g!uF<h!uF<!z:2!s='!z:TD!y%,C!y%2!t-/E!sM+Q1]fD!sP4!y='g00PfS2wfFfEQ1GQ1L!#P0,!s/$2!s8'2R!sA3!sJJ28O3S2xO3S2yO3S2zO3S2{O3S2|O3S2}O3S2~O3S30O3S31f=g00R>S32g00RYS33Q1[Q!s+$g00S5S34g00SOS35Q1DQ1DO3S36!sJ+!s+1!s>733O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2g00SnS3?Q32!sa$>Q!s2&6Q3=g00TJS3@Q!tX$O2S3A!sN'<Q!sZ,;!s2-:!sf-9Q!sV,8!sJ-7!s2-3!s2$?O4O4S3BO4!s$1g00TdS3CQ31O1eQ3@g00UkS3DQ1;O1S3Eg00VKS3F!sG$O2Q!tz&GO2O9!y@&FfEQ31O4Q2wfG!yL0F!|F%!#3,$!s''S3GQ1FQ1S!xi6!xR$3HO3S3If1!u9&!wL%38O2!uq-8!uq$!uF$Q3CQ3I!u5%Q3EQ3F!s5$!t{,F!t{-GQ3GQ3IO4Q1!#U[&HfG!u6%!}%+HfG!{q/HQ1]fG!#U7$30O4O2S3JO2Q!#db'IfH!sh2IfH!sh$S3K!s8'Q1]fH!sk$S3L!sn$S3M!#db$!#T\+HfG!{W$LQ2~O5f!u;$JQ1?Q3M!t'-Q3L!#3E%!t%+Q3L!#Yj%2LO1O1S3NO2Q2~!t|%OO!#YjHJf!#TA$S3P!#V_/3P!t;+JQ1]fI!u>&Q!u>$!th,JQ3Q!th$S3R!sV-Q3QQ3NO2S3S!ta$S3T!#aG2!uJ%L!xs$}!#WH+3KQ!u3%?Q3T!t60S!#5}%!t3-S!ux'!#\d$3UO2Q2}!ux%V!uxJKfJ!ux&W!ux1W!u^/KQ1]fJ!u{&X!uh&Y!sC-Q3X!uh&Z!uh&[!uG&Y!sl/3Z!u<$S3\!sb0ZQ3UO2S3]!u5$S3^O2S3_O!#\<B3Y!u%1YO4Q3[Q3_!#a42!v]%R!z$$|!w3-P!s+$RQ3VO!#a4%3^!t}0]!{}/!tz%]!{~%2|!w-%`!w-JLfK!w-&a!u'1a!w-/LQ1]fK!w-&b!w-&c!sF1Q3b!w1&d!vk&e!sD0d!vk&f!vk&gO2S3h!uh&!sr$3!#n@,LQ3f!tg&i!sm0f!tT&j!ua$S3kO2S3lO2S3m!w_Ec!uZ1cO4Q3hQ3m!s^Ce!s^1eO4Q3gQ3l!#`u4!wc$1!xA%{!xA-W!z3,3\Q3`!#>K$!xI$k!ul0j!xI/!ui%j!xI&{!xI%n!xIJMfL!v`&o!u51o!xI/MQ1]fL!vs&p!xI&q!sF1Q3p!xI&r!xI&s!sG3r!xL&!#M`$S3u!sD0t!t-&v!w{&wO2S3xO2S3y!v>&!t@$!s}%3u!t'/3!#GD$S3z!sx0v!sx&{!v5$S3|O2S3}O2S3~O2S40!xzEq!v31qO4Q3yQ40!s^Cs!s^1sO4Q3xQ3~!s^Cu!s^1uO4Q3wQ3}!yZ'!y\/!xv$!#9v%z!y\-aQ!|;23iQ3n!#E1&!yd$|!v[0{!#:>-!vX%{!x9$Q2z!yd$41!ydJNfM!wO%42!u?042!yd/NQ1]fM!wb%43!yd%4!sF2Q43!yd%45!yd%46!sG35!yd%47!tA&8!sG37!t1&9!sG&:!sD09!sD&;!y3%4<O2S4=O2S4>O2S4?!vl%!tf%!tK%!t0%4:!t6/4;!u6&@!t'0;!u3&A!va$S4BO2S4CO2S4DO2S4EO2S4F!z=D44!vd14O4Q4?Q4F!s^C6!s^16O4Q4>Q4E!s^C8!s^18O4Q4=Q4!#oHB4:!s^1:O4Q4<Q4!#oH'!zw1!z1%!#>}$y!zw-oQ!~C83zQ41!#M2+Q1?Q4B!wJ0A!#?E-!wG%A!y3$Q2y!{#%G!{#JOfN!yC&H!uI1H!{#/OQ1]fN!yV&I!xo&J!sF1Q4I!xr&K!{#&L!sG3K!{#&!|B'N!sG3!|2'O!sG&P!sG3O!sG&!#CN%4R!sD0!#CN%4S!zC&TO2S4!t@$VO2S4WO2S4X!{M&!u4$!tq%!tV%!t;%4R!tA/4!#CN$S4Y!t60S!u>&Z!w5$S4[O2S4\O2S4]O2S4^O2S4_O2S4`!{XEJ!w=1JO4Q4XQ4`!s^CL!s^1LO4Q4WQ4_!s^CN!s^1NO4Q4VQ4^!s^C!#HA04PO4Q4UQ4]!s^CR!s^1RO4Q4TQ4\!|8/!|:/!{D%!#>i$x!|:,4!#4K?4@Q4G!#VN-!|B$[!x90Z!#?%-!x6%Z!#?%%x!|B%a!|BJPf!z^'b!uS1b!|B/PQ1]f!zn'c!zn&d!sF1Q4c!zq&e!z#&f!sG3e!z&&g!tA&h!sG3g!t1&i!sG&j!sG3i!sG&k!tR&l!sG3k!tR&m!tR&n!sD0m!tO&o!{S&pO2S4qO2S4rO2S4sO2S4tO2S4u!wp&!uZ$!u?%!t|%!ta%!tF%4n!tL/4o!u'&v!tA0o!u$&w!wa$S4xO2S4yO2S4zO2S4{O2S4|O2S4}O2S4~!|sEd!wn1dO4Q4uQ4!#@+B4f!s^1fO4Q4tQ4}!s^Ch!s^1hO4Q4sQ4|!s^Cj!s^1jO4Q4rQ4{!s^Cl!s^1lO4Q4qQ4z!s^Cn!s^1nO4Q4pQ4y!}S1!}U/!|W$!#I@%8!}U-H!s+$!#6S?4YQ4a!}[/!}]&x!y$0w!}]/!x}%w!}]&8!}]$50!}]JQfP!yt%5!$3>05!#XZ/QQ1]fP!z/%5!#c~$S53!sF1Q52!|1%54!|1%55!sG34!|4%5!$+3$S57!sG36!t1&8!sG&9!sG38!sG&:!tR&;!sG3:!tR&<!tR&=!sG3<!tR&!#qB$S5?!sD0>!t-&@!|c%5AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5G!xF%!v$%!ue%!uJ%!u/%!tl%!tQ%5!$3E,QQ5!$3E/!tI%@!x/1HO2S5IO2S5JO2S5KO2S5LO2S5MO2S5N!~,D53!x>13O4Q5GQ5N!s^C5!s^15O4Q5FQ5M!s^C7!s^17O4Q5EQ5L!s^C9!s^19O4Q5DQ5K!s^C!$8a05;O4Q5CQ5J!s^C!$6n05=O4Q5BQ5I!s^C!$6n05?O4Q5AQ5H!~e3!~g/!}a$!~g%!$6x34bQ!#8WI4vQ50!~r1!~t%!yU-!#f/'P!#f/75O!#d`%!zB-O!#OG-!zB%O!#OG$3H!zB%PO!#dP,R!t50Q!t59Q!t52RQ5!#E\%5R!sn/5!#E\%5S!t;$S5T!#du2!to%!#J,$xO5f9O2Q5PQ1?Q5T!t-0!#a|/!t'%!#EQ$!#@A&5U!#5bIS!uX0R!uX9V!uE&!#b:05W!tQ+!sl$5V!uV&X!uV$!u#,SQ5X!#4I%Y!sW0X!#4F%Z!#4$%[!#e52!ua%!#9K35RQ!uW%?Q5[!t60!#CR/!t3%Z!#3j0\!v7JT!v70S!v79]!v7&^!v71^!ut/!so$5]!v:&_!v#&`!sD0_!v#&a!v#&b!u^&`!sm/5a!uS/!s_%a!uS1c!#5yD`!ty1`O4Q5bQ5c!#eC2!vk$!}}:5W!s+$YQ5\O!$+z/TfS!tr&!ut/fS!vM&d!}4&!v91dQ2JQ14O1S5eO2S5f!#y@1!sL%fQ!sD%g!t/6Q5g!t0&h!sD8h!sD&i!tN8i!t$&j!tF8j!sD&k!t$8k!t$&l!wa5l!y?&!#{'5!sl,UfT!s~2UQ1]fT!sb&M!s@7!$$24!s@'!$$24!s@'V!s@<W!t6<Y!t6<]!st<_!s@<a!s@<!$$24!s@'!$$24!s@'d!st<g!uF<h!uF<!$$21!s='!$$2K3!s_&VfU!td2WQ1]fV!y;&m!tg2W!y>$m!yw&n!tk2!sD%n!sD&o!t#6Q5o!t$&p!sD8p!sD&q!tF8q!t$&r!tF8r!sD&s!t$8s!t$&!$7o/!sA%t!{]GXQ1]fW!sk&u!tm2X!sn$u!tO&v!tm2!sD%v!sD&w!tm2!sD%w!t$&x!sD8x!sD&y!tF8y!t$&z!tF8z!sD&{!t$8{!t$&|!v5/!sA%|!v5;!sj,YfX!s|2YQ1]fX!~j7!s@'!~j5!s@'!~j5!s@'V!s@<W!t6<Y!t6<]!st<_!s@<a!s@<!~j5!s@'!~j5!s@'d!st<g!uF<h!uF<!~j2!s='!$3vSZQ1]fY!x&7[Q!#?:$Z!sC%!yg%}!t]2!sK$5}!sD&~!uW2!sD%~!z,%60!sD760!sD&1!tM761!t$%62!tF76!td&63!t$83!t$&4!vG/!sA%4!{ME\!uu&[!uu-65!tU2!sK$65!sD&!$XO2!sD%6!tU&7!sD87!sD&8!uu2!sD%8!t$&9!tF89!sD&:!t$8!$M7$S6;!uu/!sA%;!uu9!sh,]f\!sz2!v&$\!y>7!s@'!~B5!s@'!~B5!s@'V!s@<W!t6<Y!t6<]!st<_!s@<a!s@<!~B5!s@'!~B5!s@'d!st<g!uF<h!uF<!~B2!s='!~BT^!{1&]!{1,!t@2_Q!#Ja'^!sK-!yu%<!uI2!sS$6<!yu&=!sD8=!sD&>!uk2!sD%>!t$&?!tU76?!sD&@!t$8@!t$&A!v9/!sA%A!{=C`!u],_!u]4!$Gl2!sS$6!$Gm$S6C!sD8C!sD&D!u]2!sD%D!t$&E!u]2!sD%E!sD&F!t$8F!t$&!$;1/!sA%G!u]7!sf,af`!sx2aQ1]f`!}r7!s@'!}r5!s@'!}r5!s@'V!s@<W!t6<Y!t6<]!st<_!s@<a!s@<!}r5!s@'!}r5!s@'d!st<g!uF<h!uF<!}r2!s='!}rTb!zq,a!zq2!t|2cQ!#U`-b!sS4!ye$H!s[76H!sD&I!u]2!sD%I!zg&J!ua2!sD%J!sD&K!t$8K!t$&L!v'/!sA%L!{,Ad!uE0c!uE9M!tC2!s[$6M!sD&N!uE2!sD%N!u#&O!uE2!sD%O!sD&P!t$8P!t$&Q!uE/!sA%Q!uE5!sd,efd!sv2eQ1]fd!}J7!s@'!}J5!s@'!}J5!s@'V!s@<W!t6<Y!t6<]!st<_!s@<a!s@<!}J5!s@'!}J5!s@'d!st<g!uF<h!uF<!}J2!s='!}JTf!zY0e!zY7!u+2g!sX/Q1]ff!s[9!ys$R!uO2!sc$6R!zW&S!uS2!sD%S!sD&T!tG76!#ZF$S6U!uu/!sA%U!zu?h!u,3g!u,>V!u,2!sc$6V!tg&W!u,2!sD%W!sD&!#P`2!sD%!#Pa$S6Y!u,/!sA%Y!u,3!sb,if!#_D2iQ1]fh!|z7!s@'!|z5!s@'!|z5!s@'V!s@<W!t6<Y!t6<]!st<_!s@<a!s@<!|z5!s@'!|z5!s@'d!st<g!uF<h!uF<!|z2!s='!|zTj!zA3i!zA<!tr2k!s`2Q1]fj!sc=!zG%Z!uE2!sk$6Z!sD&[!v?2!sD%!#P0$S6\!ug/!sA%\!ze=l!tm6k!tmC]!tm2!sk$6]!sD&^!tm2!sD%!#IG$S6_!tm/!sA%_!tm1!s`,mfl!sr2mQ1]fl!w-7!s@'!|R5!s@'!|R5!s@'V!s@<W!t6<Y!t6<]!st<_!s@<a!s@<!|R5!s@'!|R5!s@'d!st<g!uF<h!uF<!|R2!s='!|RTn!z%6m!z%A!t`2o!sh5Q1]fn!skB!zU%!#KU2!ss$6!#KV$S6!#s4/!sA%a!zU;p!tU9o!tUHb!tU2!ss$6!#GN$S6c!tU/!sA%c!tU/!s^,qf!#i=2qQ1]fp!|&7!s@'!|&5!s@'!|&5!s@'V!s@<W!t6<Y!t6<]!st<_!s@<a!s@<!|&5!s@'!|&5!s@'d!st<g!uF<h!uF<!|&2!s='!|&Tr!yi9q!yiF!uD2s!sp8Q1]fr!ssH!zE$d!uK/!sx$6d!zE9t!t=<s!t=Me!t=/!sx$6e!t=,!t;,uft!s83Q1]ft!{Z7!s@'!{Z5!s@'!{Z5!s@'V!s@<W!t6<Y!t6<]!st<_!s@<a!s@<!{Z5!s@'!{Z5!s@'d!st<g!uF<h!uF<!{Z2!s='!{ZTv!yQ<u!yQK!tV/w!su;Q1]fv!sxM!z55x!sq0w!$-[76f!vf2!s[$6!$&f%6g!vj2!sD%g!sD&h!u>/!sA%h!tW,O!#9s/yf!#wN2yQ1]fx!{j7!s@'!{j5!s@'!{j5!s@'V!s@<W!t6<Y!t6<]!st<_!s@<a!s@<!{j5!s@'!{j5!s@'d!st<g!uF<h!uF<!{j2!s='!{jLT!s_&z!yq0y!yq7!tj2{!{A3z!s[8!yo%i!u52!sc$6!$19%6!$l</!sA%j!z5;|!tE3{!tE>k!tE2!sc$6k!sD&!$1t/!sA%!$1t/!s^,}f|!wz2}Q1]f|!v67!s@'!{R5!s@'!{R5!s@'V!s@<W!t6<Y!t6<]!st<_!s@<a!s@<!{R5!s@'!{R5!s@'d!st<g!uF<h!uF<!{R2!s='!#8>S~!yY3}!yY<!tX1p+01@!sc2Q1]f~!sf=!z$%!%J5-!sk+6m!z'8p+01A!t35!s]%!t6Bn!t62!sn$6n!t6,!t40B!sI%!s>5!t=&A!{E6!sF2Q!vA7!sF-T!tF8!sF,V!sFBW!tNBY!tNB]!t-B_!sFBa!sFB!{{4!sF2!|%4!sF2d!t-Bg!uvBh!uvB!|A1!sC2!|GSp+01C!zX9B!zXA!tR2D!sk5!sn&C!snC!{/,<Q1Ug00WUS6oO1Q3DQ6oO1g00XAQ1<f1O2S6pg00X_S6qQ1<!sB$Y=S6rg00YaS6s!s;'ZLS6tg00ZkS6uQ6ug00[KS6vg00[kS6wQ1<g00\VS6xQ1<Q!s+@g00]9!tk$3O2S6yg00]\S6zQ1<!uQ$O3S6{Q!s6&KO2S6|O3S6}Q!s-%~!s-%70!sI&!~5$71O3S72!s\'QO2S73O3S74g00^?S75!tV072Q!sX%6!ss$O4Q1pO7g00^fQ!uk&Q6vO2S77g00_Hf0f2!%;R$`:S78g00`ZS79O2Q34Q!s6$a:f0f2O2Q79O3dg00af!uY$Jf1O3O4S7:i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125Q1<Q3!x@%!y&3f0!vT$S7!$0q$S7!vT&7!$&/%7!$%q%7?!v6&!#7E&7!$%l%7!#4s$O3pB1125f0p+01EO1i267__arith!ta$6!tP;!zn%!#?I;7!%It%!tD&B!ze,O3g00bES7C!s~8!t%&E!t%>D!{Z-1<!|M,Gf!$8I$i271z!va$7f1!tM$D!u|&Ef0O6!sW,FQ7E!|D-Q!|?/Q6pQ!|-&Q6r!y7,tQ!{r$Q6vQ!{h$!ys'!zX'2TO2S7FO3S7GQ75Q74!z#&Q77Q7:!xw%!xk%!xb%!xZ67!%TK$S7HQ7@!wi1GO1!w^>!uK%!#Lm67I!#9k$!wV&!#}B$!v4$O3Q!wQ:!t>$!st9J!sf,!wI0I!wI&!wD0J!uD&K!wD1HQ7K!wDj6~!wD'VO2S7LO3S7M!wD$G!wDV=!sm&NQ7H!wD1I!wD=!uH%!vK1S7O!#=a$!w<&O!sA&T!w<<!t3$!sl4P!s^,!w40K!w47P!u4&Q!w41JQ7Q!w4k}!w4'WO2S7RO3S7S!w4$M!w4V!sm'TQ7N!w41K!w4:!uE%!vC+S7U!#AG$!w+&!#zI&V!w+9!t$$!sd/V!sV,!v|0M!v|7V!t|&W!v|1LQ7W!v|k!#;M']O2S7XO3S7Y!v|$S!v|V;!sm&ZQ7T!v|1M!v|7!uB%!#9Q$[!#DU$!vt&!$Ev%2W!vt6!su$!s\&\!sN,!vl0O!vl7!$B'$S7]!vl1NQ7]!vlky!vl'j!u/%5Q7Y!vfTf0!#DD$7Z!vb1O!vb4!u5%!sS$!v9+N!z+&]!vY3!si$!sC,!vN0Q!vN5!sU&jO2S7^!vP1PQ7^!#:hm|O3S7_!vK$6!#:]X!|h$`Q7A!vO1Q!#:]C!$n{87!#rJ%!zK&a!#Fy+!#:]@!$nb87b!#Ga,!w;/S!w;1>!t;$!#rY%7c!w91RQ7c!#:]l!#>p$d!w9$_!#:RXTO2S7eQ7`!w91S!#:R@!$oJ2S7f!#>h/f!sA,!#:R=!$m#2S7g!w;-!w%/U!~f7g!u4&h!w%1TQ7h!#:Rl!#>U$i!w%$d!#:GXVO2S7jQ7e!w%1U!#:G=T!#9a-k!#>M/!$'M%!#>M:!t$$!sd/l!sV,!vq0W!vq7!$%l$S7m!vq1VQ7m!#:Gl!#>:$n!vq$i!#:<XWO2S7oQ7j!vq1W!#:<:V!#9^%p!#>2/!#|D&V!#:<9W!s\&q!sN,!va0Y!va7q!tl&r!va1XQ7r!#:<si!#:<'n!#:<WiO2Q7o!vb1Y!#:<7!$`c%!v9+!$bE%!#=o4!si$!sC,!vN0[!#:<8Y!t&$S7s!vP1ZQ7s!#6%m3O3S7t!vK$2!#6%XQO2S7uQ7?!vO1[!#6%@Z!#5;3v!#RC/!#tr,!#6%=[!sl4w!s^,!w'0!xG$S!w'+L!t3$w!u4&x!w%1\Q7x!#^0%!#IUlJQ2[O1S7yO2S7zO3S7{!w<$t!#6<W!sm%|Q7u!w<1]!#6<=\!#5V-}!si$!w4'}!va&Q!#6<<]!sd/~!sV,!w+0_!w+1!~Y%~!t|%80!w+1^Q80!w+k{!w+-`O1S81O2S82O3S8!~g%{!#6OW!sm%4Q7|!w+1_!#6O:^!#5q$85!sa$!v^&85!vL%7y!#6O9_!s\&6!sN,!vt0a!vt686!tl&7!vt1`Q87!vtk!#6O'h!#6O&83!#6OWhO2Q84!vb1a!#6O7!$Z>%!v9+!$[^%81!#6O6a!sC,!vN0c!vN5!sU&hO2S88!vP1bQ88!~Lm7FO3S89!z3$0!#AOXTO2S8:Q7>!vO1c!~9>b!}S-8;!#EJ-8;!#5t+!~9;c!sd/<!sV,!vs0ef0Q2M!vs+X!t'$!t|'=!vq1dQ8=!#mi%!#AOfLO3S8>!z>$9!#AOXVO2S8?Q8:!vq1e!}~;!$XI$S8@!#E:-8!$i=$!#E:8!su$!s\&A!sN,!va0g!va1!}~%!#tO$S8B!va1fQ8B!vak!}~+g!}~+>!}~XgO2Q8!#=~1g!}~8f!sS%!v9+f!yy&V!}~7g!sC,!vN0i!vN5!sU&gO2S8C!vP1hQ8C!z3n!}~$DQ75Q6~!z3Y!|$$EQ7=!vO1i!z3;!$UZ$S8F!}v0F!}v>!su$!s\&G!}n:k!#E4/p+01U!s~$G!to&H!vd1jQ8H!#H_sd!z6+D!z6XdO2Q8E!ve1k!z68j!sS%!v<+j!yq&T!z67k!sC,!vQ0m!#H_8k!t&$S8I!vP1lQ8I!vPtc!vP'6}!vPXcO2Q7<!vP1m!vP8!$Rz&]!s6,b!z-8!si$!sC,!vP0of0Q1{!y{/!sX-cO2S8J!vS1nQ8J!$$C%!vSd!s+My!#_t$8K!#z[$8L!s-&M!s>&N!s-&O!s>&P!s-&Q!~m&RQ!#{M18Q!sX&S!#{M-!#3-M!s%7f!%0,%8T!#wJ$8U!s-&!%=C%8!%:<%8X!s>&Y!s-&Z!~1&!%1|%Q8!%1}$S8!#gn$!x|1o!#at?!s%+!ws%2K!$%X5!s:0S8]!#4e/]!#4e=!t49!$UhG8^!s=-!z@-21!}j1g!tS$^!v/&_!z;020Q8_!}hj8PQ7zO3S8`Q75Q8R!xpU8Y!#M5%aQ8[!wi021!wiF!uF%!vX@S8b!#OS-8!#f/%2T!waE!tT$!t+Cc!sv,!wY03!#6E4Q8c!ud&d!wY12Q8d!wYkO!#D`%e!wY$`!wYV!%?p$S8fQ8a!wY13!wYC!uC%!vP;S8g!#E$/!$LB$!#P$8!s|33!s|>h!sn,!wI05!wI7!$on$S8i!wI14Q8i!wIkN!#cT$8j!wI$e!wIVW!#af$8kQ8f!wI15!wI@!u@%!vH6S8l!#cl-8!#g#&V!wA?!t>$!st9m!sf,!w907!w97m!uD&n!w916Q8n!w9kMQ7XO3S8o!w9$j!w9VV!#y7$8pQ8k!w917!#`Z?26!v@2S8q!#{5-8!#gO&W!w1<!t3$!sl4r!s^,!w%09!w%7r!u4&!#d]028Q8!#d]j8L!#\T,fO1S8tO2O3S8u!w9$o!w9VUQ8tO2S8vQ8p!w919!#UD<28!vH,S8w!si$!w1'w!za&]!#UD;29!sd/x!sV,!w%0;!w%7x!t|&y!w%1:Q8y!w%kK!w%'_O2S8zO3S8{!v|$u!v|V!%[;$S8|Q8v!v|1;!#NB92!%Gg%8}!$HE$!vt&!%LZ$!ut$!#NB62!$>7%8~!sN,!vl0=!vl7~!tl%9!#dE02<Q90!#Jmsa!#N?'{!#JmWaO2Q8!#d302=!#Jm62!t;%!v9,!#\=&_!#Jm52=!sC,!vN0?!#N?72=!t&$S91!vP1>Q91!#CUm3O3S92!vK$S!#CUW2QO2S93Q8\!vO1?!#CUI>!#9g6!}k-94!#p8-94!sK,!#CUF?!t+C5!s=-!w[/A!w[1x!tK$5!ud&6!wY1@Q96!#CUmFO3S97Q75Q92!#CUXTO2S98Q93!wY1A!#CUF@!vP<S99!#Lc-9!%TK$!$CPA!s|&A!s|>:!sn,!wI0C!#3N59!&{#$S9;!wI1BQ9;!#CUmLO3S9<!wI$7!#CUXVO2S9=Q98!wI1C!#CUCB!vH7S9>!#Gp-9!&vu&T!#CUBC!st9?!sf,!w90E!w97?!uD&@!w91DQ9@!#CUmRO3S9A!w9$<!#CUXWO2S9BQ9!#b`02E!#CU@D!v@2S9C!#G`-9!v`&!#G`=!t3$!sl4D!s^,!w%0G!w%7D!u4&!$P402FQ9E!#CUsYO2S9FO3S9G!w4$A!#CPW!sm%HQ9B!w41G!#CP=F!vC,S9I!$aa$!w+&!$O|&W!#CP<G!sd/J!sV,!v|0!$Ol69J!t|&!$Ol02HQ9K!#CPl7XO3S9L!vq$G!#CEX]O2S9MQ9!$Oa02I!#CE:!%R3%9N!#KF-9!%Od$!ui$!#CE7I!s\&O!sN,!va0!$OA69O!tl&P!va1JQ9P!#CEl8z!#C=$9L!#C=W_O2Q9M!vZ1K!#C=7J!#Fn,!s6&!}b$!$GM62K!sC,!vF0M!#C=8K!#Fg%!$Rc02LQ9Q!#>bl6|O3S9RQ75Q8Q!#>bX!xr$SQ8!$Jv02M!#>bFL!#9L6!sy&!&%h%!zK&T!sK,!#>bCM!s|>U!s=-!wK/!$OB0p+01K!tF$!$T8$S9V!wL1NQ9V!#>emFO3S9W!zq$R!#>eXTO2S9XQ9S!wL1O!#>eCN!vK7S9Y!#C$/Y!va,!#>e@O!st9Z!sf,!w<0!$P05Q9!#kV%9[!w91PQ9[!#>emLO3S9\!w9$W!#>eXVO2S9]Q9X!w91Q!#>e@P!v@2S9^!#Bp/!#kp&!$_G?2Q!sl4_!s^,!w%0S!w%7_!u4&`!w%1RQ9`!#>el82O3S9a!w%$\!#>ZW81O2S9bQ9]!w%1S!#>Z=R!v8,S9c!$8_-9!#k8&!$_<<2S!sd/d!sV,!vq0!$Of69d!t|&e!vq1TQ9e!#>ZmRO3S9f!vq$a!#>ZXWO2S9gQ9b!vq1U!#>Z:!%^O%9h!#FK/!#jX%!$8o4!s\&!#65&i!sN,!va0!$OV69i!tl&j!va1VQ9j!#>Zl7X!#>Z%f!#>ZW]O2Q9g!vZ1W!#>Z7V!#B',!s6&!}W$!$Kk62W!sC,!vF0Y!#>Z8W!#A|%k!vH1XQ9k!#:4m3O3S9lQ75Q8P!#:4XQO2S9mQ8Y!vO1Y!#:4CX!#9>8n!#Za/!#|O,!#:4@Y!st9!#|%-!w;/[f!$@W-p+01[!t>$o!uG&p!w<1ZQ9p!$@Xi8M!#{^$9q!za$l!#:7W7yO2S9rQ9m!w<1!$P%@2Z!#9I3s!#{F-9!%MB%!#ZD=!t3$!sl4t!s^,!w+0!$P%1!~a%t!u4&u!w%1\Q9u!w%kL!#>:%v!w%$q!#:7W!#<+$wQ9r!w%1!$On=2\!#9Q-x!#>2/!#me%!#zn:!t$$!sd/y!sV,!vq0!$On69y!t|&z!vq1^Q9z!vqkK!#>&%{!vq$v!#:7W!#<+$|Q9w!vq1!$O[:2!%f'%9}!#=z/!#n2%2!$_+92!#A]$S9~!sN,!va0!$O[69~!tl%:!#n21`Q:!$SQkyQ9F!#:7%!#n&XYO2Q9!#n&1!$OS72`!#Y#,!s6&K!$OS:2a!sC,!vF0!$OS82a!#Xp$:!#n&1bQ:1!#5ymFO3S:!#n&$O!#5yW2TO2S:3Q8!#I21c!#5y@!&+X2S:4!#M=-:!&@z&!$n#?2!&'#2S:5!s^,!w'0!$Oc0p+01i!t6$5!u7&!#mU1dQ:6!$HYi8L!#:#$:7Q75Q:!#mUVU!#7q$:8Q:!#mU1e!#5|=d!#5>,:9!#9w-:!#m=&!$n&<2!&#G,S::!sV,!vt0!$Ov6::!t|&!#l}1fQ:;!vqkK!#9o$:<!vq$!#l}V!&ZU$S:=Q:!#l}1g!#5|:!$uR$S:!#le/:>!#9g=!su$!s\&?!#9_9!$P15Q:!#lM%:!#lM1hQ:@!$SYl7R!#5|$:<!#5|WWO2Q:!#lF1i!#5|7!#L^-!s6&KO!$SQ92i!sC,!vF0kf!$SQ62!#LW%:A!vH1jQ:A!}vn3O3S:BQ75Q8N!#@tXQO2S:CQ8W!vO1k!}v>!%~u,S:D!#H}-:!%@B,!}v;!%}l,S:E!sV,!vs0!$P60p+025!t-$E!u#&F!vt1lQ:F!#T0mFO3S:G!zA$B!}yYTO2S:HQ:C!vt1m!}y;!$;y$S:!%@M/:!%@M>!su$!s\&!%@592o!#T05:!%@5%:!#oG1nQ:K!#T0mL!}y&G!}yXVO2Q:!#o@1o!}y8n!#5J,!s6&KO!$W<92o!sC,!vF/31!#T08o!#5C%L!vH030Q:L!z'm6|O3S:M!}y$M!z'Y!xr$NQ8V!vO031!z':3!$Rc%:!#fG%!z'&O!#@<+!z'73!$Ks$S:P!sN,!vc03!}i4?!s~$!&Ck%:!#oJ032Q:Q!z-n!#H#%:M!z-XTO2Q:!%Bu033!z-732!}W-!s6&!#D=8!si$!sC,!vI05!z-833!}P&R!vH14Q:R!vHn3!vH%8!#v6XQO2Q8U!vH15!vH8!$6I-!s6&K!yv8!si$!sC,!vH07f!#ZE12G!sX,QO2S:S!vK16Q:!&CY%32!sm-!sA%!vc%!%^i+37!ss&!$H5%2MO4S:T!sI;!%ct&S:U!sI;TO!%]6$S:V!sI;V!sI+W!sI;!%c}&S:X!sI;!%d$&S:Y!sI;!%d'&S:Z!sI;!%d-&S:[!sI;!%d1&S:\!sI;bO!%d4$S:]!sI;!%d7&S:^!sI;!%d:&S:_!sI;!%d=&S:`!sI;!%d@&S:a!sI;!%dC&S:b!sF8!%dF&S:cO2S:dO2S:eO2S:fO2S:gO2S:hO2S:iO2S:jO2S:kO2S:lO2S:mO2S:nO2S:oO2S:pO2S:qO2p+02PQ32Q:TQ:qp+02L!s4$UQ:pf0!s1$VQ:of2!s1$WQ:nf6!s1$XQ:mf<!s1$YQ:lfD!s1$ZQ:kfN!s1$[Q:jfZ!s1$\Q:ifh!s1$]Q:hp+02j!s4$^Q:gfx!s1$_Q:ffz!s1$`Q:ef~!s1$aQ:dp+01E!s4$bQ:cp+01Mp+01W!'vC2!s$3i283C1!#3@$8i291H!s1$9i2:3C16!s3$!#3d$9!s2/i2;3C24!s3$;!sE-!s26i2<3C3!t0%<!sE-!s2Bi2=3C3!tO%=!sE-!s2Ni2>3C40!s3$>!sE-!s2Zi2?3C48!s3$?!sE-!s2fi2@3C5!uc%@!sE-!s2ri2A3HZF!s3$A!s9'B3HOP!s3$B!sX-!s2&i2C3C8!uj%C!sE-!s26i2D3C9!xV%D!sE-!s2Bi2E3C9!uq%E!sE-!s2Ni2F4C10!zL%F!sF-!s2\0!s2$012Ef1f0O2n211100001012!s/$00!sF$!sR%D!sLHC!sLB@!s+$?!srH>!sLH=!sLH<!sLH;!sLH:!sL'0!sL?8!sLCi2G3C8'!s3$G!sSEH2C!s2%H!sR=i2I3H!#4`%I!s+/i2J3H6!s?%J!s+XI!s2'0!s2$012B!vKHA!sLCi2K3HZA!s3$K!syHJ!sL?!{N+!s+2!t9%L2pv!s2$Li2M1m!s1$Mo").
Qed.

(** and back, for a call that leaves it as it was *)
Lemma fresh_join : forall (m : mem) pv,
  rw_cells psegs m pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 12) [CB 4 (zb 4)] -> rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 36) [CB 4 (zb 4)] -> rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 U_FA_ZALLOC_HOOK'')] -> rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 U_FA_ZFREE_HOOK'')] ->
  rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 92) [CB 4 (zb 4)] -> rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 104) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m pv fresh_zstream_cells'.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiInitU ()) [] "#${Zp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q!sJ%:O1S1;O1pB1000g002]S1<g003;S1=g004AS1>f1f0g007CS1?g007cS1@g00<NS1Ag00;JS1BQ19g00<0S1CO2S1DO1S1Eg00@PS1FQ1@O1O3S1GO4Q1=Q1>f2g00AKS1Hf1g00MTS1I!tb&JO2Q1?Q!t1$N2Q!sq%KQ!sl-L!sl+3Q1Hf2Q1I!v%+O7S1MQ!v+'NO1S1OO1S1P!s|-8hS1Qg009mS1RQ!s%'g00:LO1!s$%S1Sg00O\Q1SO1O2S1T!tO/U!tO+4Q1Hf3!tO$!w6$VO2Q!u\-5Q1Hf4!tn'!tW$WO1S1X!sM16Q1Hf5!sM$!ww$YO2Q!u\-7Q1Hf6!u\+Q1MQ14!tv'ZO1S1[O2Q!td-8Q1Hf7!sW-!sZ%2!v6+\!sd']O1S1^!t\19Q1Hf8!sd'!t~$_O1S1`!sM1:Q1Hf9!t34!wC'!vh,a!s^1;Q1Hf:!s^$!zW$b!w`'Q1AQ!y_'=SO2O1S1c!w=/d!sj+<Q1Hf;!tJ'Z!t6%e!so7?2!so%f!so/g!so+=Q1Hf<!so']!so%h!u#1>Q1Hf=!u_4\O1S1i!u],j!w{1?Q1Hf>!w{1!sT-k!wx1@Q1Hf?!sT'_!sJ%l!tV1AQ1Hf@!tV4N!w2/m!sY&g006jS1n!sa&BfA!v9'E!s/'K!s/'T!sA4!sJJGO3S1oO3S1pO3S1qO3S1rO3S1sO3S1tO3S1uO3S1vO3S1wO4S1xg00A0S1y!tf/GO4S1z!s8'Q1HfAg00AhS1{g00BHS1|Q1E!uV%}O2S1~Q1vO4S20O2O2g00bcS21p-0Q1np-0p-0g00G<S22f0f1O2i201ypB0120i211x!s1$1S23g00cES2!v~'CfBQ1wO4Q!tm+!s8$GO4S25!s8'Q1HfBQ!tV$26!tV&7O2f0O7i225lemma!t/$2g00D=S28!u[%E!vk$uO5Q1nQ20!t2,BQ1~!yN$S29!uz-!s<${Q1|Q1K!uq$2:O2S2;Q1uO4S2<!uq&EZS2=!uk%p-0i231BpB1123Q1ng00FUS2>!sB%!s7%d;!sS+Q22O4S2?O4S2@Q1yg00GZ!sD+!sl%!#8f$Q!sj'!s>%000!u;$!t#,Q1nO4S2A!vZ$g00HIS2B!s\2!tb%Q2@!z[$I;S2Cg00I[S2D!sM6!t{$JN!t,%O2S2EQ2AQ2@Q!sT'!sK%Q2E!s+$?Q!xo'Q23Q24O4O8O8O7S2FQ25g00K;S2G!u|+Kn!s1+LdO3S2HQ25O4S2IQ27!xm-Q26!wa&J!xn-Q26Q!wT%K!wT&LO2S2Mf0O;!xi%Q28!xF&K!|I$t!xe&<!xe/2;!~_$S2N!xe/2;!xe'T!xe%OO2S2PQ1tO4S2QO2O2Q!x`-!vw/Q1yQ!uf$Q2IQ2M!s5$J!uD0K!t@&R!uD0KQ!t3%S!t3&TO2S2UO2S2V!t9:A!t&$BQ2JQ!vt'Q2HQ2JO4S2WQ2LQ2Uf0O;!v-12;!v'$EQ1s!v-&Q!v-0P!|z&X!v-0P!|{&YQ1sO4S2Z!uyMV!uy,2R!v#0S!t9&[!v#0S!t9&\!t9&]O2S2^O2S2_O2S2`!v+FWQ2UQ2_!sPCR!vV1RO4S2aQ2TQ2^!vV%!vX2P!vU$EQ1r!vX&Z!vX0Y!uE&b!vX0Y!uE&cQ1rO4S2d!vXM`!vX32[!v^0\!t?&e!v^0\!t?&f!t?&gO2S2hO2S2iO2S2jO2S2k!vcI_Q2j!vcFaQ2^Q2i!sPC[!w51[O4S2lQ2]Q2h!w5'!w72Y!#7X&q!w7&d!w70c!~u&m!w70c!~u&nQ1qO4S2o!w7Mk!w792e!w=0f!tE&p!w=0f!tE&q!tE&rO2S2sO2S2tO2S2uO2S2vO2S2w!wBIjQ2v!wBIiQ2u!wBFlQ2hQ2t!sPCe!wl1eO4S2xQ2gQ2s!wl,!wn2c!#6a&p!wn&o!wn0n!#5G%y!wn0n!#5G%zQ1pO4S2{!wnMw!wn?2p!wt0q!tK&|!wt0q!tK&}!tK&~O2S30O2S31O2S32O2S33O2S34O2S35!wyIvQ34!wyIuQ33!wyItQ32!wyFxQ2sQ31!sPCp!xK1pO4S36Q2rQ30!xK/!xM2n!#9$&o!xM&{!xM0z!#45$37!xM0z!#45$38Q1oO4S39!xML35!xME2|!xS0}!tQ&:!xS0}!tQ&;!tQ&<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3C!xXH34Q3B!xXH33Q3A!xXH32Q3@!xXH31Q3?!xXE36Q30Q3>!sPC|!y&1|O4S3DQ2~Q3=!y&1!y+2z!#;T&G!y+%39!y+/38!#MK-!y%$38!wV$!s>$O2S3E!x~KC!x~K3:!y+/3;!tQ/!y%$3;!tQ1FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2!x}IBQ3L!x}IAQ3K!x}I@Q3J!x}I?Q3I!x}I>Q3H!x}E3DQ3=Q3G!sPB3:!yO03:O4Q3<Q3F!yL3!yN138!yN'!#U`%5Q1<Q1Fg00WUS3MO1g00UkS3NQ!s3&XAQ1<f1O2S3Og00X_S3PQ1<!sB$Y=S3Qg00YaS3R!s;'ZLS3Sg00ZkS3TQ3Tg00[KS3Ug00[kS3VQ1<g00\VS3W!s1%]9!tR$3O2S3Xg00]\S3Y!s9$PO2O3S3Zg00^?S3[Q!sY$!s+'XQ!sM&!yJ$\O3!s6'IQ14O1S3]O2S3^O3O4Q2CO7g00^fQ!tw&Q3UO2S3_g00_Hf0f2g00TJS3`g00`:S3ag00`ZS3bO2g00S5S3cQ!s;$a:f0f2O2Q3bO3dg00af!tC$Cf1O3O4S3di244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!wm$7!uP$c!sx$Hf0!uy$S3eQ1H!s6&!ub$fQ!uR%gO3!y1$7f0fBO1i287__arith!t%$8!sp,A!sp$!sm&A!sm$!sj$O3g00dYS3h!sO&B!tA&i!s6$!~,'DfC!~+&!s8+Q1HfC!so%!#[8$!sR,0!#Zt%!sR00!u&&j!so6Q3j!uP&k!sD8k!sD&l!t93!sD$l!t$&m!tE6Q3m!sD&n!t$8n!t$&o!#4[-!sA%o!uS&GO4O2!s$3i291z!wx$!z{%F!|=$Q!|E&Q3OQ!|4&Q3Q!z1,SQ!{x$Q3UQ!{n$!{04V!{W%pQ!{R,ZQ!{%-Q3_Q3d!yo%!yc%!yZ%!yR9VO2S3q!uC$e!x\&!yE+CO1!y:3B!sX$!sU$i!sU&Q!y-+C!su&r!y-0EfD!vu2EQ1HfD!y-7!s@'P!#a+'!sl,0!sl43f!t#6!s<$!wv$s!t'6Q3s!xZ&t!t/3!sD$t!sD&u!t$8u!t$&v!xx/!sA%v!xx?!xsuX!xs%w!xs-pQ3\!xsZXO2S3x!u>$q!u>$!xs-D!xs5C!sX$!sU$r!sU&!xs,D!su&y!xs0FfE!vp2FQ1HfE!xs7!s@'!xs5!s@'!#mT+!t-,!y5%S3z!sU/3f!t&43g!s{6Q3g!xg&{!tu6Q3{!xg&|!xg/!sA%|!xg~!xg6Y!xg%}!xg-w!xg]YO2S3~!u>$x!xg3E!xg5D!sX$!sU$y!xg4E!su%40!xg0GfF!vp2GQ1HfF!xg7!s@'!xg5!s@'!xg5!s@'X!s@5f0!t-43j!t#6Q3j!xk%41!t'6Q41!xk%4!#m{/!sA%2!xk~!xk6[!xk$43!xk-}!#8I\[O2S44!uw$~!#8I2F!xk5E!sX$!um$0!#8I3F!su&5!xk0HfG!vp2HQ1!s;$!xk5!s@'!xk5!s@'!xk5!s@'X!s@<Y!t65!#?a3!#?A$!se2!#?L'!s6'l!xT~!xT1^!xT%6!xT,43!xT]^O2S47!w}$4!xT3G!xT5F!sX$!sU$5!xT4G!su&8!xT0IfH!v]2IQ1HfH!xT7!s@'!xT5!s@'!xT5!s@'X!s@<Y!t6<[!t65!#8x&4!#Rl,I!#?2+!s6's!x^~!x^1`!x^%:!x^-6!#7y\`O2S4;!x/$7!#7y2H!x^5G!sX$!sU$8!#7y3H!su&<!x^0JfI!v`&=!s;-Q1HfI!xa,S4>!sC5!xd'S4?!sC5!xg'S4@!sC5!xj'S4A!sC5!xm'S4B!sC5!xp'S4C!sC5!$'X&S4D!uV/0!xz/J!y2'!xz~!xz+a!wG%!xw+:!xw]a!xE&;!xt3I!xt5H!sU,<!xt4I!sC$S4E!xt0KfJ!}D2KQ1HfJ!~T7!s@'!~T5!s@'!~T5!s@'X!s@<Y!t6<[!t6<^!st<!$1+1K!xs&!xc;g00R>S4FQ!{k%!{T%!{=%!z~%!zg%!zP%!z9%!yz0!vw&!|m$!#;k$S4H!sC+4!#GT$S4IO2S4JO2S4KO2S4LO2S4MO2S4NO2S4OO2S4PO2fHQ4FQ4>Q4PfG!s1$?Q4OfF!s1$@Q4NfE!s1$AQ4MfD!s1$BQ4LfC!s1$CQ4KfB!s1$DQ4JfA!s1$HQ4If@f?O4!s$3!y=$!#=Z$f0O6i2:1H!yg$:Q!#V:$H!w-&!sG&!sB0G!wd%3]!sB6F!xB%!sB8E!xx&!sz7D!yV&!sB7C!z4%!sz8B!zj%!sB3yQ1zQ1yQ29!s+$N!s+$X!s+$b!s+$m!s+$yQ1yQ37Q3E!y83e!yK5Q1xQ!$3+'!$/C&jO2S4Q!$2b6oO3S4RO3S4SO4S4T!yO,CQ4Q!#5C%U!su-Q4Q!#u4$4VQ4RO4S4W!tE$!$'u0!sW&!#Z6&!tN$XQ4S!{v/DQ4X!t/&Y!sV-Q4X!t/&Z!t/&[!$1D$!{u$2Q28!ti&!#sm$!#nF%4W!u00V!#70%\!u00V!#rH$4]!#ls$4^O!#nFD4Y!#ca/4YO4S4_Q4[!u?0Z!t>&`!u?0Z!t>&a!t>&bO2S4c!$,l0!t{%T!#j\-4^!uB0]!#34-!u?%]!#i1/4d!u<G4_Q4cQ1yQ4`!u10a!t,/!u-%a!t,1e!#irC4`!vC1`O4Q4bQ4e!$,J2!uE%!#fr6!#:thk!#@p$fQ!#eu;j!sH%g!#Ff\kO2S4hQ!#d3'!{C$i!#]iHk!#;B%Q!#]i6!t#$j!#;B/!#]=&!t2$k!#\U2!#K#3E!#K#+!s6'k!#9S,!#?+tl!vl%l!#?/,f!vx]lO2S4m!v?$h!vn3!#[d8l!vn&j!vn4D!su&n!vn0!#Zv&!$Ca&S4o!sC5!$CP&S4pQ1yQ3!$@X&F!#B~0!vlum!#Br1l!#Br\m!v7&m!#Br2!#Yc8!sU'n!#Br3E!sC$S4q!vf0!#X[&jO!#YQ:kO!#YQ:!$G'1G!#A6/!vs&4FQ!w`%4p!wf5!xF$r!#@F%s!sC+4q!s9&tO2S4uO2f7!sn$pQ4uf6!s1$sQ4tf5f!#?E-r!#>$;k!#=d74X!#=]54U!s+$\Q4dO!#=,+Q4Tg00e5S4vQ1!#nu%w!#<j&QQ!$Q`,!s%~!s%rS!$Kb+!s$AS4w!sKE!s$QS4xg00:kS4yQ1;Q1BQ1:Q1CO2S4zQ4xO3O2S4{!$O},4|f1Q4FQ3cg00SOS4}Q4x!sP$g00RYS4~Q3`Q!s<$!#vW$nS50O4g00TdS51Q4|O1eQ3`Q3NQ1;O1S52g00VKS53Q1wO1O2!sf%g00fES54!s;&O!$Im&DfCQ4|O4Q!xo%EQ4kQ4S!xp,4wQ!uA%4zQ4w!u6$55!u6-56!u6'!ts$w!sK$Q!u+,wO2Q50O4Q51Q56!tz&52Q53Q4S!tm,Q54!s6&!th+!tY$56O4!#DZ+Ff!$Op&4{!tq'c!s/'f!$P3+56O3S57O3S58O3S59O3S5:!~G/FfE!um$S5;!}p2{Q1|Q4{!x;$5<O2S5=Q59O4S5>!#Ds<GfFQ!t/1GfF!t/&?!#3b0!sz%@!sz&A!#Df2!tg${Q1cQ58!#BI$5!#V:,FQ5=Q1dO4S5B!u--!s<$!$I7$c!u/%CO2S5DQ58O4S5E!#DrE5?!#AU/5?O4S5FQ5!#V`,GQ5@!tK&G!uJ-Q5@Q!t>%H!t>&IO2S5J!#Dr0!u0%cQ1fQ57!uO&E!uO0DQ1gO4S5K!uO0D!uO'f!uO%LO2S5MQ57O4S5N!uOI5FQ5JQ1yQ5G!uD0H!t@&O!uD0HQ!t3%P!t3&QO2S5RO2S5S!#E9A5G!vb1GO4S5TQ5IQ5R!#E<2!ug%f!zl&!v-%N!v-0M!#9x-!v'%M!#Fs$56O4O2S5U!usKS!us,5O!uy0P!#;,/!t3$P!t31VO2S5W!#H,C5GQ5TQ5RQ5W!sPCO!vD1OO4Q5QQ5V!$KK4!u|%EQ!#3x,!#HYoeO2O3S5X!#HY<b!#?P$!#@qZeO2S5Y!#HV+b!#TH%!#msCeO!$,R&E!s\/!#mz/!t'$Z!#A&/HfG!#7t$!s8,Q!#Vf$!sj$d!s@0f0!{f$!sR/!#fw0HQ3s!xv&!#D}zh!wH%[!wH,5X!w5]hO2S5\!{+$Y!w-3!#lM8h!w-%5Z!w#4G!su&]!w#0IfH!#7}%!#R_,!#j~&!w&'S5_!sC5!x@$gO4S5`Q1yQ4!#;,&IQ3f!w'r4g!vm-[!vmW4i!v4$\!vc3!#jR8j!vc&]!vc4H!#O}$5a!vc0JfI!zd2!#a8&!zd5!s@'!v]'!s@5!$jW1Jf0!vm74FQ!wy%!wb%5`!wh5!x]$b!#Ho$5c!sC+5a!sv$S5dO2S5!}'$fO2f4!sy$_Q5ff=!s1$`Q5ef<!s1$cQ5df;f3!#a[-5b!#a:;eO!#`>9F!~Z,!#IC05;!s+$B!s+$KQ5U!ub%!#_R'!u3&FfEg005IO4ei2;3B!xc&;i2<3B6!s3%<i2=3H!s@&=i2>3H!s@&>i2?4C104!va$?i2@3C9!yA%@i2A3C9!v{%Ai2B3C88!s3$Bi2C3COP!s3$Ci2D3CZF!s3$Di2E3CZA!s3$Ei2F3C5!st%Fi2G3C4!sg%Gi2H3C40!s3$Hi2I3C3!sM%Ii2J3C3!tC%Ji2K3C2!tj%Ki2L3C1!sM%Li2M3C1!sM%Mi2N3C8'!s3$Ni2O2C!t$%Oi2P2pv!s2$Pi2Q1m!s1$Qo").
Qed.

(** ** the fresh grant's bytes: a slice of them, and any 8 / 4 bytes read as one cell *)
Lemma piece_cb : forall (m : mem) A (b : list byte) (o n : nat), rw_cells psegs m A [CB (length b) b] ->
  (o + n <= length b)%nat -> rw_cells psegs m (A + Z.of_nat o) [CB n (ZiInitCellU.sl b o n)].
Proof. intros m A b o n H L. destruct (H_uwrunU.cb_split3 m A b o n H L) as (_ & H2 & _). exact H2. Qed.

Lemma cells4_val : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_size cs = 4%nat ->
  rw_cells psegs m A [C4 (Z_to_bv 64 (bytes_le_to_Z (cells_bytes cs)))].
Proof.
  intros m A cs H Sz. pose proof H as [[W _] _].
  eapply rw_cells_recast; [exact H| cbn; tauto| |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z_to_le_bytes_mod by (cbn; lia).
    rewrite <- (cells_bytes_length cs W) in Sz. rewrite <- Sz. apply ZiInitCellU.le_roundtrip.
  - cbn [cells_size csize]. rewrite Sz. reflexivity.
Qed.

Lemma cells8_c8 : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_size cs = 8%nat -> exists v, rw_cells psegs m A [C8 v].
Proof.
  intros m A cs H Sz. pose proof H as [[W _] _].
  exists (Z_to_bv 64 (bytes_le_to_Z (cells_bytes cs))).
  eapply rw_cells_recast; [exact H| cbn; tauto| |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z_to_le_bytes_mod by (cbn; lia).
    rewrite <- (cells_bytes_length cs W) in Sz. rewrite <- Sz. apply ZiInitCellU.le_roundtrip.
  - cbn [cells_size csize]. rewrite Sz. reflexivity.
Qed.

Lemma cells4_c4 : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_size cs = 4%nat -> exists v, rw_cells psegs m A [C4 v].
Proof.
  intros m A cs H Sz. pose proof H as [[W _] _].
  exists (Z_to_bv 64 (bytes_le_to_Z (cells_bytes cs))).
  eapply rw_cells_recast; [exact H| cbn; tauto| |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z_to_le_bytes_mod by (cbn; lia).
    rewrite <- (cells_bytes_length cs W) in Sz. rewrite <- Sz. apply ZiInitCellU.le_roundtrip.
  - cbn [cells_size csize]. rewrite Sz. reflexivity.
Qed.

(** the same with the value (cells4_val's 8-byte twin) *)
Lemma cells8_val : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_size cs = 8%nat ->
  rw_cells psegs m A [C8 (Z_to_bv 64 (bytes_le_to_Z (cells_bytes cs)))].
Proof.
  intros m A cs H Sz. pose proof H as [[W _] _].
  eapply rw_cells_recast; [exact H| cbn; tauto| |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z_to_le_bytes_mod by (cbn; lia).
    rewrite <- (cells_bytes_length cs W) in Sz. rewrite <- Sz. apply ZiInitCellU.le_roundtrip.
  - cbn [cells_size csize]. rewrite Sz. reflexivity.
Qed.

(** a 4-byte cell holds its value's low 32 bits only *)
Lemma c4_low : forall (m : mem) A v w, rw_cells psegs m A [C4 (Z_to_bv 64 v)] -> v mod 2^32 = w mod 2^32 ->
  rw_cells psegs m A [C4 (Z_to_bv 64 w)].
Proof.
  intros m A v w H E. eapply rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r, !CellBridge.le4_Z_to_bv.
  rewrite <- (Z_to_le_bytes_mod 4 w 32), <- (Z_to_le_bytes_mod 4 v 32) by (cbn; lia).
  rewrite E. reflexivity.
Qed.

(** ** zlib 1.4: inflateInit_ zeroes the state (zmemzero), so the grant's bytes are never read. A zero block's byte
    oracle is 0 everywhere *)
Lemma nth_zb : forall n k, nth k (zb n) (Z_to_bv 8 0) = Z_to_bv 8 0.
Proof. unfold zb. induction n as [|n IH]; intros [|k]; cbn [repeat nth]; first [reflexivity| apply IH]. Qed.

Lemma bor_zb : forall n a, ZiInitCellU.bor (zb n) a = 0.
Proof. intros n a. unfold ZiInitCellU.bor. destruct (_ && _); [rewrite nth_zb; reflexivity| reflexivity]. Qed.

Lemma u16_zb : forall n base i, init_u16 (ZiInitCellU.bor (zb n)) base i = 0.
Proof. intros n base i. unfold init_u16. rewrite !bor_zb. reflexivity. Qed.
Lemma u32_zb : forall n base i, init_u32 (ZiInitCellU.bor (zb n)) base i = 0.
Proof. intros n base i. unfold init_u32. rewrite !u16_zb. reflexivity. Qed.
Lemma u64_zb : forall n base i, init_u64 (ZiInitCellU.bor (zb n)) base i = 0.
Proof. intros n base i. unfold init_u64. rewrite !u32_zb. reflexivity. Qed.

(** the model: inflateReset2(strm, 15) on a state with a valid mode and no window is pure: zlib 1.4's four stores
    (wrap, reqwrap := 5; wbits, reqbits := 15), then inflateReset *)
Lemma ir2_init_m : forall {St : Type} (hooks : zhooks St) (s : inflate_state) (z : zstrm) (g : St),
  Inflate.inflateStateCheck s = false -> is_window_blk s = None ->
  Inflate.inflateReset2 ivar_16 hooks s z DEF_WBITS g
  = Prog.MRet (Inflate.inflateReset ivar_16 (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s 5) 5) 15) 15) z, g).
Proof.
  intros St hooks s z g CK WB. unfold Inflate.inflateReset2. rewrite CK. rewrite WB. reflexivity.
Qed.

(** ** the state inflateInit_ leaves: the oracle's fresh state (zlib 1.4's model reads the ZERO oracle), no window,
    HEAD, then inflateReset2(15)'s pure part *)
Definition init_pre (g : Z -> Z) (b : Prog.blk) : inflate_state :=
  iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap
    (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) g b) None) (arr_make 0 0)) HEAD) 5) 5) 15) 15.
Definition init_st (g : Z -> Z) (b : Prog.blk) : inflate_state := fst (fst (Inflate.inflateReset ivar_16 (init_pre g b) zstrm0)).

(** inflateReset's state does not read the z_stream *)
Lemma reset_fst : forall s z z', fst (fst (Inflate.inflateReset ivar_16 s z)) = fst (fst (Inflate.inflateReset ivar_16 s z')).
Proof.
  intros s z z'. unfold Inflate.inflateReset, Inflate.inflateResetKeep.
  destruct (Inflate.inflateStateCheck s); [reflexivity|].
  destruct (Inflate.inflateStateCheck _); reflexivity.
Qed.

(** inflateReset on inflateInit2_'s state: init_st, the stream's totals and msg cleared and adler = wrap & 1, Z_OK; over
    an abstract oracle *)
Lemma reset_init : forall g b, Inflate.inflateReset ivar_16 (init_pre g b) (zs_set_msg MSG_NULL zstrm0)
  = (init_st g b, mkZS 0 0 1 0 MSG_NULL, Z_OK).
Proof.
  intros g b. unfold init_st. rewrite (reset_fst (init_pre g b) zstrm0 (zs_set_msg MSG_NULL zstrm0)).
  unfold init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity.
Qed.

(** two oracles give SEQ-equal states: every core field is set, and HEAD reads no other *)
Lemma seq_init : forall g g' b, InflateIeq.SEQ (init_st g b) (init_st g' b).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiInitU ()) [] "#$]sp%1p%2p%3p%4p%5p'2g002]S10Q10pB1000Q!s2-g00gNS11g00R>S12g00S5S13g00h[S14Q!s%]0Q10O2!s'Ug002;S15Q11O1!s?2i;S16O2Q!s'%!sb21O2S17g00jVS18g00klS19g00mGS1:g00nbS1;g010=S1<g011\S1=g013:S1>g014US1?g0160S1@g017KS1Ag018fS1Bg01:BS1Cg01;aS1Dg01=<S1Eg01>WS1Fg01@3S1Gg01AOS1Hg01BkS1Ig01DGS1Jg01EeS1Kg01GAS1Lg01H_S1MQ!si$J:S1Ng01KWS1Og01M8S1Pg01NVS1Qf1f0O3g01OoS1R!v6&g01PQS1SQ10g00<0S1TQ1TO3S1U!sC$QeS1V!vS$MTS1Wg00O7S1Xg0011S1Yg001VS1ZO1O1S1[O1S1\O2Q!s'%WQ1X!s%'!sH&]O1S1^O1S1_O2Q!s'%T!s'6V!s5/g01S;S1`!sl%!t#%Y!s%O!tK&aO1S1bO1S1cO1S1d!s<%eO1!s$3S1f!tb4g01SYS1gQ1T!tS%!s0,T!tb&!tl&!tv'S1hO1Q18Q19Q1:Q1;Q1<Q1=Q1>Q1?Q1@Q1AQ1BQ1CQ1DQ1EQ1FQ1GQ1HQ1IQ1JQ1KQ1LQ!xH$Q1NQ1OQ1PQ1Qf2f0O3Q!x/+Q1U!vO+!wA,!v|N!u#,Q!um6Q!uhQiO1S1jO3S1kg00A0S1lQ!~e$`:S1mg01U4S1ng00`ZS1oO3S1pQ13!z;$1UTS1qf!t#%dO1S1rQ1TO3Q1qf3Q!s3&S1sO3!#3z$S1tQ1lg01VhS1uQ1pQ1pO2S1v!sw+WBS1wf!yF/!zJ%!ze$xO1S1y!x^'z!t9&wf3Q!s3&S1{!t9,|Q1lQ!tz'Q!s|2Y!t,-!z%&}O1S1~!yf+20!t--!s3&S21!t-+22!t-EX!s%4}O1S23!z}5O1S24!t?/!s3%S25!t?,6!t??XQ!u2/7!sq/!s3%S28!sq,9!u2B^!sq,:!sq/!s3%S2;!sq,<!tdB!sq-=!sq/!s3%S2>!sq,?!sq'l!st3eO1S2@!se/!s3%S2AO3S2B!sY6!tO+c!tO,C!sh/!s3%S2DO3S2E!sh<!sk%bO1S2F!sp,G!sp/!s3%S2HO3S2I!tW;!se/J!se/!s3%S2KO3S2LO2S2MO2S2NO2!v7'O!tl-!#6G7[O1S2PO!ye0QQ2QO3S2R!sc@XQ1aO1S2SO1S2T!sf/UQ2UO3S2V!sf7X!s/1x!tI/!se%WQ2WO3S2X!se-!#:F%2Y!s:-Vg01XVS2ZO3S2[!s9$lg01YoS2\Q1Tf0O2S2]g01ZKS2^f!vw$4!vS,_O2O2S2`!su'm!#3N$ZgS2ag01[ES2bQ1Tg01[bS2c!sD%]5S2dQ10Q!s+~!s+-1mg01^HQ10O1g01_XS2e!tb%`5!t_%aHO2S2fO2g01baS2g!#A~'!#C6'!sB$cA!sk$Q2g!sD2Q2f!s5$TpB0000O4g01ck!t'%dWS2hQ1TO1!x/$c!tS$ejS2i!ss$O4O4Q1S!t}$f!vt$n010!s#$20!#DW$AKS2j!x,$!#97&S2kQ1W!{:%4Q2jQ!s6%!sC'l!sC$T!sC+l!sC/mQ1T!s>&m!s>/n!s3$b!s[+n!sC/o!s3$]!sC+o!sC/p!t=$S!sC+p!sC/q!s3$}!sC+q!sC/r!s`$P!sC+r!sC/sQ1\!s>&s!s>/t!s3$x!s[+t!sC/u!s3$a!sC+u!sC/v!s3$~!sC+v!sC/w!s3$!#:/&!sH&w!sH/x!t|$3!sC+x!sC/y!s3$!#Aq'2z!sK&y!sK/{!sK']!t2-{!sH/|!s3+!sC%!s6,2Q1_O4S2}f1O3S2~O2Q2eQ2~Q2Q!};$30Q15!zS%g01fXS31!yk$hQ2~O1Q!z,'3S32f0g01gES33f4!t`'!#5~'SO1S34!#3P'35Q2~O3S36i201xi211vn1011!z\$21012101Q36!zu-101!~i%Q!tc-Q32f0Q33f5Q!sz+7!sp77!sp1!#:?&i221jpB112!#7?&38!#4w1hYS39O3S3:!up$]Q1uQ2^f!}/$!uI$2S3;!s8&wf5!#4u&!v]%<!#4r-Q2aQ2bQ1Tf!sB$=Q2ef2!w0+>!uK-!w'&f2!w&1?!ub,f2O3S3@!ua40Q3@!~J1!vS'!t-/!so&6!so+A!so7A!so1!vR'!vX'31i!vX$!#>&&3!#=I'mQ1oQ1oO3S3C!tA$lQ2]Q!#88$T!ud%D!v79!vl$EQ2ef1Q2W!sQ%F!v761!v71G!#9:&!z62!#:i%XQ!#<70!zB%H!{Z$3I!uq7I!vb9!tY/!tB&5Q!so'J!so7J!vb<!vW-K!vW$0Q!v45!v&'!vU%!tL3T!t@61T!t@1S3LQ3L!tF1S3M!#=$$j3Q1iO1S3N!{X/kFS3OO3S3PQ2L!tr'QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2g00TJS3bQ17Q1jO2Q12Q1tQ3aQ1pg00dYS3c!v%$n!s+$mp-0f0g01l\S3dg00RYS3ei241bn01124!ui'i251epB0125g00SnS3fQ1of0O6S3gQ3dg01m9S3h!uj'sQ1qf4!#LJ&O3f0O2i262H0pB2126i271H!sv$7!tq$|Q3`Q1vp-0g00@PS3ig00WUS3jO1g00UkS3kQ!s3%1mXS3l!#>d%0X_S3m!#>q&n6S3ng00YaS3o!sH'ZLS3pg00ZkS3qQ3qg00[KS3rg01nZQ!sN&Q3pQ!sD$Q!s?$o>!s?4g01ob!s<620FS3sO5g020f!su6sO5O6S3tQ3tO7Q1RQ3qO1g021JS3u!tM7f2O6O8g00^!su-rO2S3vg00_Hf0f2Q3b!~q%O2!~|%g00a:f0f!{8$oO!x:$a!#@z%f1O3O4S3wi284__ff!wI$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__p1!wm$;p-0Q1vf1!{[-;f0!x^'{!#32%z!x^'1O2i2<7__arith!sw$<!#BS$Q12Q22Q3_Q1pQ!yS$Q!yN+21!#F6%0!yN-!yH%!yC,26Q3^!sc75!sc&4!sc?9Q3]!sc78!sc&7!sc?<Q3\!sc7;!sc&:!sc??Q3[!sc7>!sc&=!sc?OQ3ZQ1p!s2$BQ2N!sl4A!sl&@!sl4!sZ$EQ2M!sZ4D!sZ&C!sZ9IQ2L!sZ4H!sZ&G!sZ5!sQ3KQ2_!sG%S3x!sJ%O4O4O4!xw-RQ3Y!{4$0Q2Q!#4^$2VQ3X!s:'U!s:&XQ3W!s:'W!s:&YQ3V!s:&1TO2S3yQ12Q38Q3UQ!#M:$2`Q3c!sF$V!s+$0p-0f0Q3dg021nS3z!s6'Q3eQ3di2=1pn0112=00031000!#8G&S3{!sG$>1z!sG$>0003001012=!s'$!#5s$S3|Q3fQ2Zf2O6!v+0!#=+0Q2!te$2}!#>j$}!#DS$3}!#@I'~!#=84Q3}!#=9/40!#C-,3}O3S41!#C-541!#Cx8!t0-!sp'6!sp,2!sp72!#Cx2!#7}$?2H1!xM$?!u{$!zu%2!z{,3BQ3TQ!#Cs'3<!w[:Q!wV/{Q3d!wQ/!w-'00!s?'!wI:Q3fQ39f3!wF@f3!w8$f3!w7'43!#AI53!w614!#Ci,3O3S45!#>k545!#@v7!t-/!so'7!so+6!so76!#@v2!w4%@2H!}#%@!uf$!w:/3!w:-KQ3SQ!#DZ$3Dp-!uO%iQ3jO1Q!#<:'22S!s>$!#<=$f1g00XAQ10f1O2O4Q!#<H%Q3n!#;n8231!s?90Y=S47!sB:[kS48!#k\$]\Q!}s'49g023Ug00]9!s;$!#OH%2S4:O4g00I;S4;O7Q!s~9Q!sy$Q4:g024<Q49O4Q4;O7!#<b+Q!#<]93O6O8Q3vQ3w!#;_$!#;S$!#;J&A4__x!#;J$A!#;P,0Q3Df2!#;S,A!#;Y2!#EF'!#K[&!#HJ$4<!#JS1!#Fo&2O3S4=!xw7=!yh9!so66!so+>!so7>!yh42f1O3!#=4-!y^+!#7G%3MQ3R!ue%!#6i%3LO2!sR/!sL$NQ3QQ12Q1lQ2\Q1Tg024cS4?!#G2$4@O2S4AQ2\Q4@Q1WQ1yO1S4BO2S4CO2!#P+'g026=!sY$!#ST'3S4D!sF$!t#,7VS4E!t#&FO2S4G!t#$Fg0290S4H!sA&IO2S4JO2S4K!sg2:JS4L!sL&MO2S4N!sg$MQ!sZ%OO2S4PQ1lg02;d!x=&4IQ1TO3S4QO1S4RQ2^Q4E!#ofq3f1!#of~!#of_4SO1S4TQ4HQ!s1%UO2S4V!v<'L!v%r4f2!v%~!v%bWO1Q4EQ4WO1S4X!#Tr0S4Y!}M$1p-0g02<!{5'!{H,=\S4Z!s1%>oS4[!vn$O2g02@JQ2zQ4?!w$&\O2S4]O3Q1u!w,'UQ1TO3!s4,4]!#Xd$Q1lQ4Q!s>'Z!s+$[!tH$O2S4^!s\$S4_O!#=l/112401S4`O2S4aO2S4bO2S4cO2Q12Q4AQ4CQ13g02@gS4dg02AMS4eQ1TQ4@!t~$AnS4fO3Q3cQ4dQ!sA&\O2!s4$d!#B92B1cn0112B!#=M$!#3G'5S4gQ3fQ4ff0!#=J'3df0O2S4h!#G//4AeQ13!t;&4@Q4BO2Q!tQ14\!s<&!sz2!sp3CeO4!u]$DQ4c!#Ds&!x[,2Q4KQ4b!s/$GQ4Jg02BTS4iQ10Q2\g02CB!s1+D7O3S4jQ4FO4Q!sI'Q4jQ4IO4S4k!t7&PQ4a!s/$NQ4O!sN1MO4Q!sN+YQ4`Q4RQ4!#FZ&4X!#6o,!#7=%4QQ4_Q3yQ3y!#Gy$!s$%Q3P!#B:+!#Ea$3O!vu+x!uy/!s]/!s$;!zu$k!#\q'g02D\!{6&o!zE'g02F6S4l!#~Js!#5b~!#5bamO1Q4l!}o%!~\&!vC$u!vF+GP!vF2mg02Hkg02JD!#9p%n!sE&O2!vg+K]S4oQ!t,%o!t,5!sm&M8Q!sc+!sa+NSS4p!sa&p!sa<On!sa6QFS4q!sa&q!sa<R^!sa6T8S4r!sa&r!sa<UR!sa6VnS4s!sa&s!sa<XJ!sa6YgS4t!sa&t!sa<[D!sa/!#6~+\\S4u!sd&u!sd&!sF/^6S4v!sF&v!sF6_OS4w!sF&w!sF+!sC&`iS4x!sC&x!sC&S4yO2O2!#zF&!sr+Q!#8U&bBS4zQ1h!y}$!#7d%z!#7d%!tJ-!sV+c[S4{!sV2{!sV>e4S4|!sV2|!sV;Q4[!sQ+^!sD0nQ2ZO!s1$!#hK,4xQ4W!so$!{,&!#R8%4z!#>Ps3!~o~!~ob}O1!un%g02fNf!xc$~O3!v&{5!v&~!v&c50O1Q4~O3!#j>/!{b5nQ39!yd%!#r^$!#rO&4xQ50!yg~!yg+5f4!vc~!vc`O1f2!yT}6!uo~!uoh!#Gx0!#r6-!#8--gg!#8--!#4C-g02iA!#4E9|Q4}O1f1!v},|!z-$f1!zp2!t@/!#5H0T!s|5[!#Ops2!wi~!wic!v[-[!w,$!v[5Q1lQ!#uX'4nQ3OO3Q4y!sI%!#;T$!s$Aeg02jZS51Q1iQ1hO2eQ51g02kmS52g02lJS53g02mkS54Q52Q14Q53Q54O2S5!#Xe$m!s:$5Q10O2S56g02o>S57!w>;g030\S58g0324S59O1!$E#PS5:!$39$!tM%2g!t^%Q5:g033MS5;O4g034_S5<O4Q1mQ56Q57!x~,5:!w^2S5=!sx9=Q5;O4Q!sn$!sE51mQ53g0369S5>Q59O1!z\$m!sE$!s7'!zj8!sI1!zx45=!te&?!yu<S5@!yx%5@!#hD2!z1IS5A!z4-5A!sl1S5B!{1-5B!#iP454g037QS5Cg037oS5Dg038LS5EQ5?O1S5F!t5$O1g039eS5Gg03;=S5HQ5F!tG,g03;[Q1Tg03=7g03>Mg03?a!s8%A<Q1TQ5;!zi'S5IO2Q5!$$n-1!$8j$3BXS5JO4!tu1!#jc2O3Q52!xI'2Q!z|+!y5&!#3+958!wm$!$Qq$!zbMK!yh9K!yh-!zX6K!zX4L!sn9L!zXEQ!zSrL!t`&M!zS>N!zS&N!zS[O!zS/O!zS3P!zS/P!zS7Q5CQ5DQ5EQ5MO1S5Q!zD&Q5GQ5HQ5Q!t-/!ye9Q!y`G!#5~&3ChS5Rf2f0O2Q5R!y<$2O2!$'I$4i2C2g'!s2$Ci2D1g!s1$Do").
Qed.

(** the fields the post reads: the grant's id, no window, no header, an empty window *)
Lemma init_st_self : forall g b, is_self_blk (init_st g b) = b.
Proof. intros g b. unfold init_st, init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st_wblk : forall g b, is_window_blk (init_st g b) = None.
Proof. intros g b. unfold init_st, init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st_head : forall g b, is_head (init_st g b) = 0.
Proof. intros g b. unfold init_st, init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st_wsize : forall g b, is_wsize (init_st g b) = 0.
Proof. intros g b. unfold init_st, init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.

(** ** the oracle's readers: ranges, shifts, and the arrays it builds *)
Lemma wrap8_rng : forall x, 0 <= wrap8 x < 256.
Proof. intros x. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.

Lemma u16_rng : forall g base i, 0 <= init_u16 g base i < 2^16.
Proof.
  intros g base i. unfold init_u16.
  pose proof (wrap8_rng (g (base + 2 * i))). pose proof (wrap8_rng (g (base + 2 * i + 1))). lia.
Qed.

Lemma u32_rng : forall g base i, 0 <= init_u32 g base i < 2^32.
Proof.
  intros g base i. unfold init_u32.
  pose proof (u16_rng g base (2 * i)). pose proof (u16_rng g base (2 * i + 1)). lia.
Qed.

Lemma u64_rng : forall g base i, 0 <= init_u64 g base i < 2^64.
Proof.
  intros g base i. unfold init_u64.
  pose proof (u32_rng g base (2 * i)). pose proof (u32_rng g base (2 * i + 1)). lia.
Qed.

Lemma u16_shift : forall g base i, init_u16 g base i = init_u16 g (base + 2 * i) 0.
Proof.
  intros g base i. unfold init_u16.
  replace (base + 2 * i + 2 * 0) with (base + 2 * i) by lia. replace (base + 2 * i + 2 * 0 + 1) with (base + 2 * i + 1) by lia.
  reflexivity.
Qed.

Lemma u32_shift : forall g base i, init_u32 g base i = init_u32 g (base + 4 * i) 0.
Proof.
  intros g base i. unfold init_u32, init_u16.
  replace (base + 4 * i + 2 * (2 * 0)) with (base + 2 * (2 * i)) by lia.
  replace (base + 4 * i + 2 * (2 * 0) + 1) with (base + 2 * (2 * i) + 1) by lia.
  replace (base + 4 * i + 2 * (2 * 0 + 1)) with (base + 2 * (2 * i + 1)) by lia.
  replace (base + 4 * i + 2 * (2 * 0 + 1) + 1) with (base + 2 * (2 * i + 1) + 1) by lia.
  reflexivity.
Qed.

Lemma arr_get_init : forall {A : Type} n (f : Z -> A) i, arr_get (arr_init n f) i = f i.
Proof. intros A n f i. unfold arr_get, arr_init. destruct (_ && _); [rewrite PositiveMap.gempty|]; reflexivity. Qed.

(** zlib 1.4's state after inflateInit_, field by field: the stores' values, zero elsewhere (the three arrays read the
    zero oracle), the requested pair (5, 15) *)
Definition ist0 (b : Prog.blk) : inflate_state :=
  mkIS HEAD 0 5 0 (-1) 32768 0 0 0 15 0 0 0 (arr_make 0 0) None 0 0 0 0 0 (CDyn 0) (CDyn 0) 0 0 0 0 0 0 0
       (iarr_u16_of (fun _ : Z => 0) 152 320) (iarr_u16_of (fun _ : Z => 0) 792 288) (iarr_u32_of (fun _ : Z => 0) 1368 1444)
       1 (-1) 0 b 5 15.
Lemma init_st_eq : forall b, init_st (fun _ : Z => 0) b = ist0 b.
Proof. intros b. reflexivity. Qed.

Lemma arr16_zero : forall off n i, arr_get (iarr_u16_of (fun _ : Z => 0) off n) i = 0.
Proof. intros off n i. unfold iarr_u16_of. rewrite arr_get_init. reflexivity. Qed.
Lemma arr32_zero : forall off n i, arr_get (iarr_u32_of (fun _ : Z => 0) off n) i = 0.
Proof. intros off n i. unfold iarr_u32_of. rewrite arr_get_init. reflexivity. Qed.

(** ** the twin's exact part after zlib 1.4's inflateInit_ (the twin IS the model's state: both read zeros): the
    written fields from their cells, every other field and the three arrays from the memset's zero bytes.
    [mb] is the memory right after the memset, [m'] the memory at the return. Cells as the 1.4 code leaves them:
    inflateReset's (H_ir2RunU.ir_new) and inflateInit_'s own (strm; reqwrap at S + 20; reqbits, wbits at S + 64) *)
Lemma init_rep : forall (mb m' : mem) S pv b,
  rw_cells psegs mb S [CB 7176 (zb 7176)] ->
  (forall x, S + 36 <= x < S + 48 \/ S + 84 <= x < S + 96 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
             \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m' (wa x) = mb (wa x)) ->
  0 <= S -> S + 7176 <= 2^64 -> 0 <= pv < 2^64 ->
  rw_cells psegs m' S [C8 (Z_to_bv 64 pv)] -> rw_cells psegs m' (S + 8) [C8 (Z_to_bv 64 16180)] ->
  rw_cells psegs m' (S + 16) [C4 (Z_to_bv 64 5)] -> rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 5)] ->
  rw_cells psegs m' (S + 24) [C8 (Z_to_bv 64 18446744069414584320)] ->
  rw_cells psegs m' (S + 32) [C4 (Z_to_bv 64 32768)] ->
  rw_cells psegs m' (S + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 56) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 15)] -> rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 15)] ->
  rw_cells psegs m' (S + 72) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 96) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 104) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 120) [C8 (Z_to_bv 64 (S + 1384))] -> rw_cells psegs m' (S + 128) [C8 (Z_to_bv 64 (S + 1384))] ->
  rw_cells psegs m' (S + 160) [C8 (Z_to_bv 64 (S + 1384))] ->
  rw_cells psegs m' (S + 7160) [C8 (Z_to_bv 64 18446744069414584321)] ->
  IS6.is6_scalars m' S (ISLayout.ISP pv 0) (iset_head (init_st (fun _ : Z => 0) b) 0)
  /\ IS6.is6_arrays m' S (init_st (fun _ : Z => 0) b)
  /\ ZiRepU.isk_ranges (init_st (fun _ : Z => 0) b).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiInitU ()) [] "#0:Lp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;S1:Q10Q11Q!sM%;O1S1<O1S1=pB1!t@$>Q1>g002]S1?Q1?g00gNS1@g003;S1Ag004AS1Bf4f2g007CS1Cg007cS1Dg008hS1Eg03E7g03EVg03F3S1Fg03FQQ!s-%og03GMO1!s$,S1Gg00O\Q1GO1S1HO2g00@PS1IQ1DO1O3O4!tX$1VhS1Jg00A0S1Kg01YoS1Lg00AKS1Mf4g00MTS1N!v9+O7S1OQ!v5%PO1S1QO1S1RO1S1SO2f0O2g01ZKS1Tf0Q1Mf4Q!sc'!s%'OQ!vz'UO1S1VO1S1WO1S1XO1S1YO2O2O2Q1JQ1KQ1L!sj3O!s+-!sm&ZO1S1[O1S1\O1S1]O1S1^O1S1_!t_%Q!tZ4X!s_%`!t:EOQ!tt%aO1S1b!vz'c!t#;!s^/!u^,dO1S1e!wa,f!tFB!si%!yd$g!sX%h!s,%i!tFA2Q!u}%jO1S1kO1S1lO1S1mO1S1n!tB?^!t,%o!uMJ!s%%b!z+/p!s1,q!t8'!uQ:!s%8!vA$rO1S1sO1S1tO1S1u!sv%v!t6/w!tqD!sU0x!tZ%!s$,g00S5S1yQ1=f6g03GkS1zf!sT$f7Q!s1'O3!}q%i201xpB1120Q!{|$<0S1{f4O2S1|!uT&5Q1xO2g02@JS1}!t]'!xh&~!s6$8O1S20O2S21!v6,{f5!u>%5Q21!vO%AQ1Bf8f7Q1CQ!~Y$<NS22g00;JS23Q19f6O2O1Q!}{0!s[$9Q1Mf8!t;$5O1S24O2!sk%Q22Q!sa$!|Q7O!s8-OQ1eO1S2!se$6O1S27!vg,!vm&28O2S29!tP8:Q1Mf!t4%!sd$:!tP'g00N2S2;!tU-ZO1S2<O2S2=!sr/S2>!su+;Q1Mf:!sT$jO1S2?O2Q!sE-<Q1Mf;!sE$WO1S2@!uf?!s%}O!s%o26!w73!s$~!s$&S2A!s,%BO2S2C!xH8=Q1Mf<!vn$7O1S2D!w2,;!w2I!{f$EO1S2F!tM3GO1S2HO2S2I!tK8>Q1Mf=Q1Y!xO6{O2S2J!yX1K!s`+?Q1Mf>!ti$tO1S2LO2Q!sE-@Q1Mf?Q20!uD9!{r$MO2S2N!t/1O!sh+AQ1Mf@!sT$hO1S2PO2Q!sE-BQ1MfA!v9'RO1S2QO1S2R!tV1CQ1MfB!sM$lO1S2S!t^0JO1S2T!tN/U!s`+DQ1MfCQ1`!sw1EQ1MfD!wY1a!w7,VO2Q!sk-FQ1MfEQ1f!v~6!s?$!#6\1!s+%\!x53WO2!#4H9GQ1MfFQ1NQ!xp%X!t78FQ!si>HQ1MfGQ1n!sa8G!sa?IQ1MfHQ1q!~~9OQ!{f'YO2S2Z!sj1g03HjQ1<!sW$;!z-$Q1GO3Q1yg00SOS2[g03ILQ1<Q1!{&$\!sF$S2]eQ2]g00bES2^g00UkS2_Q1<O1S2`Q1HQ2`!to&MfK!tg&1EQ1Gg03IlS2a!sy$Gf0O3O2!ta/i211lpB0121Q2^Q!ssA!#;o$!sc,!s^%fGQ!t-'Q1HO3g03JK!s6+!s|$[Q1GQ!uS$JkS2bf0Q1GO2i221n!sj$2g03KE!#E1$2cQ2\f0O6O4O6g03KiQ1<g00:LS2d!t/'LG!vB'O6!tz&LfJ!uo2Lc!tN$d!vb$O2S2e!{^/fO4S2geQ2g!tq/Q2bg03N1S2h!s`&2S2if0O2!tw%Q!tm%1O6Q2bQ2iQ2\O2S2jfF!#=T%Lg00AhS2kQ2iO1S2lO2Q21O2!t&$[!sK%Q2kf1O1Q2kf0O1O2Q1xO2S2m!sJ'KQ2bf1!w4%LQ2kf2!sS%1O1O2S2n!#?2$!sB&!so02bf2f1O2!#JG%2oQ2nQ2bf3f2!s;'g03NHS2p!t/%f0n20010!s#$12!s-%0i231m!ug$3!um'!th$2opB1!s;$1122f0Q2h!t%%S2q!v'$^Q1?!uW&3!tf%2!uW%?Q1Lf0Q2lO2i241z!s}$4!sW/Q2d!sX$!xt&r!s\'!su&4!su%3O1!#C7$!sg%f1Q2lg03NjS2s!ww'O6!su$qO1Q2s!tn%O6O3i252H0pB2125i261H!si$6i271w!s1$7i281f!s1$8!ug'm!xU$h!vt%Q2i!vd'!ux$7!s+$8!tv'{f0O2S2t!xx&1!~p$4O1S2u!xR+v!sS$!#FG&Rf!zV$w!#EX-Q2wQ2u!#Fq&yQ1=fT!#Dv'fU!s1+S2x!#E+&!#E#$S2yg00dYS2zQ1?Q2kg03OMS2{!vS$1S2|Q1?g03OmS2}Q1BfTQ1MfS!#Mx$09mS2~Q!s%,d!sZ$30O1S3!s0$2g01WBS33g03Q0Q1HO1S34f0Q1{O3O5!vU'^Q1?f3!x%+f0Q!ut+!sI%f1Q2|g03R?S35!yT&36O6!xY'|!sW,!st&4!st$!vU-Uf1O2S37!vU037!vU3W!vJ,38fX!s4-9O3S3:!v[/!tj,kQ2{f4!sN%;Q35f4!wk$3<O6!tS0T!sQ&5!sQ%=O2S3>!t`1>!t`$S3?!tc-V!tU-@Q38O3S3A!tX/g03R]S3BfVfUQ3>Q32Q33Q34Q3=!w1$g03SofVfTQ2f!{X%Q1H!tW&f9g00TJS3CQ1:Q1DO1g03UDQ1DQ2eO!w0$Df8g03UfS3E!{A$d!u:'2S3!#4r${g03VQS3G!#Jq%S3HO2S3Ig03VnS3JQ2[!yv$b!}c$LQ2p!tU${Q3C!v?${O2S3K!s}&Q3Hg03WSS3L!s[$[!x:&2{Q1?f!w=%0!so$?Q!t@%!~:'0S3Mg03X8f5f5!t&%f5O2O<S3NO<S3Og03XeS3P!yO&3=!w4&Q!yR%!s<&H!ye,S3RQ3J!yc'L!tO/!s4$!|,%YLQ1L!#5s$O1i291y!sJ$9!tc'SQ3QQ1M!sd/3Mf5O1S3TO1S3U!t?$g03YjS3V!t<'!s%/!sb0!s1:M!sS&!un$g03ZP!to+[3Q1M!to&4!vK&!#7M%S3WQ3=Q3UQ3L!w2,!~k$!w&%!t:72[!x$&!#9<&!u`'X!x2+TQ!w:%YQ2uQ2u!sV'!w5$ZOBQ1xQ1x!xn'!w0$[O<f1O4S3\Q3RQ!wk'fUQ2lO2S3]!#;Z$!s;'1MQ1{Q2rO2S3^!#;w%S3_!wt>3SQ3]!sc&!wO-^O1S3`O2Q!w@_3WfUfU!z1&UO2S3aQ2lQ3`!vtO3XQ2iQ3^Q3V!#9B&!s`,g03[W!se&2kQ1MQ!#:\%{Q3KQ1GQ2r!w&'!v2$bOBS3cO<S3dOBQ21Q21!sF'!vH$eQ1y!s4%Q21O3eS3fO<f8O4S3gQ3_Q3PQ2j!vU$^!tA$\O1S3hO2S3iQ!~/9!u1%cQ2\Q3h!t:&!sX%jO<S3kf:O4S3lQ3i!t'$]!tO&3hQ2rO3S3m!s~,1yQ2[!#=q%yQ1?O1!v+%g03\7!u/'!#@V/3!sZ%!{J$3g03\T!{U&!{M%!}A&!tj'j!vO'bO<S3nf=O4S3oQ3mg03]7S3p!#?8$3q!#54$!vq&rQ3p!v#&s!s?&!uV%tg03]\Q1{f;O2S3u!#]w&T!s9&!u`'G!sI+vf;!#G}$KQ1Lf!#IN&!sL%v!#;e$2O2S3w!s[&<O2S3x!xu%^>S3yQ1~Q20O2S3z!t6%Q1~O2S3{!u$'!#9L$!s1$!x^$|!#9#'000S3}!sN&!s\%~g00RYS40g03^fS41!t,%f1!v]$000i2:2Ha!vc$:S42Q3~Q40!t9'1!#@p/:S43p-0!zw'Cg00WUS44g03_JS45g03`6S46!uC%`_S47!s1%aH!#g4$S;S48!#]T$2S49g03aiS4:!xb$!#?L%2S4;O3Q!s;&dO2S4<O3S4=g03bRS4>O2Q1CQ44Q45Q!t9$!sR&30O2S4?Q4=O3Q!sM%IQ44O1O3O3Q2_!s2$g022SS4@!s]$@!#jK$XAS4AQ1?f2O2S4Bf2g01mXS4C!z\$O4f1Q!s2+g00X_S4D!s5$g01n6S4Eg00YaS4F!s;&0ZLS4Gg00ZkS4HQ4Hg00[KS4Ig01nZS4JQ!sQ&Q4GQ!sG$Q4Ig0231S4K!sB90Y=S4L!sB:[kS4M!uA%]\S4N!wb${O2S4Og024<S4Pg00]9S4Q!sA$4O2S4R!uB$I;S4SO7S4TQ!t,9Q!t$$Q!s`&3O2S4Ug00^?S4VQ4RO4Q4SO7O7Q!u0;21JS4W!sB7f4O6S4X!tGBUQ4VQ4O!t7+O7g01OoS4YQ4HO1!sdBOg023US4ZQ4U!si&S4[O8g00^f!s_,IO2S4\g00_Hf0f2Q3Cg00`:S4]g00`ZS4^!}y%!s6$a:f0f2O2Q4^O3dg00af!w8%f1O3O4S4_i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!}9$>i2?4__x!#<e$?i2@4__p!sB%@!}2-!#44,1!#3f&f!~4$O2Q1Kf!s9+!#3x'!~1%f!|p$`!~3->!s+$?!s+$@f0Q1Lf@!yV&af@f3f4O4i2A7__arith!u&$Ai2B9__sat7162!s9$Bi2C!s9+3!s9$Ci2D5z7161!s5$Di2E5H!s5+Ei2F5cstr!#NC$Fi2G4cstr!s4$GS4bi2H4LBD!sE%Hi2I2L!s`%Ii2J3SZ!s?%Ji2K3Hf!s3%KO4f6!#@6'2f1O3fOf7O>f0Q3E!#8#&>!v''!#I/$3HO2S4cO2!#?G@1{!#=#%3>Q4c!#?9bTfT!#?9%TO2Q3=Q3H!#?6R!#Gx&!#Bl$4dOBS4eO<Q!#BC%!#>%$!#=&$oQ3mQ3qQ3rQ3sQ3tQ3uQ3wQ3xQ1?Q3zQ3}Q42Q!#8'/?!#6d37!s+$9Q4?O3S4f!s=';Q!#7G$gO3S4hQ!#7G=!z9$iQ4h!#7G=Q!#7B,Q!#7=$3O2f2Q!#757S4jQ!#73%Q4E!~h9!#6m7!#4^9Q!#5_I2!#:b'kQ!#5_GQ!#5Z95O6S4l!tBBk!#5Z3Q!#5U'!uk:[Q!#5wIQ4Zg00\VS4mQ!#6n%kO3S4n!t<'8O8Q4\Q4_!#4|$!#4p$!#4g$!#4_$!#4W&L4__x!#Bq$L!#4]$S4o!yg1!#4c,!#Ra&?f1f2!#4c&3!s9'!#4c+4`!}a,2f3O2S4p!#?z,!#4s6L!#4y$S4qf0Q!#4r%_f4fZO6!#4k$!#4^$!#4Q$!#4H$!#4?$!#46$!#4-$!#3{$!#3u$!#3n$!#3g&!#3O%3?!#K{,Q4c!#Ln$4r!s<%!#Kq@?Q4r!#3Ga!#44%4e!#NB&Z!#J%+!~cbQ!~]9?Q4g!}o4S4s!}p3B!}W1t!}WD!z_@!zT%kQ!#@e$!w&%uO3Q4Z!s9&1xO2S4v!zm&!|#D!t;FUQ4vO3S4w!|&$3c>S4!vA$!t>&~O2S4yQ19O3S4z!#?<'{!}$J!t2%nQ!u<+z!|xR!we&2v!z9%f1!uy&|!#J+$4}!zQ'p!#X:$!#I:/!|>2f0!|&$:fYO4!|&gO9i2M2Ag!s6$Mi2N2H!#A<$Nf3Q36O6Q!#bJ$SQ2w!#]a'f3!#ak%Q!#c1$!s;%4!s;$!u`$!sY$UQ1MfTf5O2Q32f0!#bA%!#bP$g03caQ1G!s[&!t5+!#cY%4!sZ$Q1{O5!#>f%6!s+'012M!s+$Ni2O2F!|q%O!s+$8!tJ$tQ2vQ2y!u-21{O5!vr2!vx'!s]'!wc'!$%b$!wh$~!x%$!#ah&Sf3O2S50!#a[/50!sW$!#aX+Q2xQ3@!#fY151!vI&2|!v?40O2!#f6,~Q32O1S5!s'$3O1S54O1S55g01UTS56Q!#f2H4O2S57!#f52Q!#f#1!u`'!#f#:Vf1O2S58!uh18!uh339fY!#dE+59O3S5!#et83;Q!#e_3UQ3=O2S5;!t41;!u;&<!t7$!#fl0Q3BfWfVQ5;Q55Q!v3$!#e5,dofWfU!#e56:Q3Df9Q3EQ3FQ3IQ3OQ!#b^/!t?$=!#b^2!x~+5>!#8u@5=!sY$U!sY%!#8}b!#a>$YQ24Q24!#[u&!tp$?!#`A+!#`6&5@Q5>!#`6+V!#`6$5A!#`6-VQ!#`'+5B!uABA!sX&!#_seVfV!#G`%VO2S5C!#_s&!#^J,fO<f9O4S5DQ5B!#^,%3iQ3kf;O4S5E!#]>+3mQ3nf>O4S5FQ3mQ4b!#53<f7!#HB&55f1O3fPf8!#Jx05;O!#Jx,U!#Jx$5G!#JxK5;Q5G!#c3ga!#Jq%4dOBS5HO<Q!xA%!v0%!ux%!uh%!#>OF4oQ!#B'-`f4f[!#B'o5<!#B'-5G!zX&I!#B'E5<Q5I!|+c!w?%5H!|+&!{y$!#B',!vZ_!tY%!#A]-!#AHp!vG$J!#?2%!#A=K!#@<R!t0+!#@<Y4~Q!#@#/4!#@#F`f:fZ!#@#j!s0$M!s+$!#?s1TQ50!#8G'!#?s2!s;%!#?s2V!~>$f5O2Q55!#?s4fD!#?s5!#=6%4!sZ$!#?sA!s+$!#?m04~Q51!u$2!#?mM1~!#9m'K!wZ$!#zW'!#?m$L!#;u0L!sW$!#;r$!#z-/S5M!#?b5!v-&0O2Q30g01gES5N!#?BH!tg+!sI%!#??6!sI+!#??:W!#??$O!u:1O!u:,!#??$59fZ!$Gj3!#?9EV!#?9%P!t-1P!#J&$5Q!t1$5!#?93XfWQ5PQ30Q!v&$!#?9,gRfXfV!#?96;Q3Df:!#?9;!t?%R!#?91!xJ-S!#6'AR!sY$U!sY%!#?9j1~Q1~!#x>&!tp$T!#?95UQ5S!#?9+W!#?9%V!#?9-W!#?9-W!uABV!sX&!#?9eWfW!#?9%WO2!#?69:O4S5XQ5W!#?6/<O4S5Y!#?62?O4S5Z!#?6C8!#`R'0f1O3fQf9!#?61P!#?6-V!#?6%[!#?6LPQ5[!#BNf5C!#?6/\O<Q!x>%!v0%!ux%!uh%!#?6Uaf4f\!#?6pQ!#?6/[!zU&]!#?6FQQ5]!#?6c!w?$5\!|%&!{v$!#?6-!vZ^!tY%!#?6vy!#?'~Q4n!t0,!#?'Y5K!#?'/1~!#?'Faf:f[!#?'~!#?'$UQ5L!#89'!#?'3N!#?'6W!~3$!#Wx$0!#?'4hg!#?'5!#<W%4!sZ$!#?'T5KQ5M!u$2!#?'>g03j5S5^fRQ1MfQ!#ED%_Q28fH!$L3'RQ5_!$Oz,9O1S5`!$Qk1g03kMS5aQ28Q1}Q1~Q2DO2S5bO2S5cO2S5dO1S5!$Gy-5f!$M?$>!xl$!$9l$_!sC$Q1K!tI&!w0$CQ1Df!$MV%!$+S$S5g!sb%!sN'5f4!sF&3!$ND55Q1Mf4Q2kg00BHS5h!$@q$O!sz'2f!t^$i!$5v$1000S5j!tS:!t'44Q1Mf3Q2kQ5hf2!s~&5gO4O2!tk65iO3O4S5k!t6%Q5k!t6,6f5!sN&4!t666Q1Mf5!t6&4!u603f2O3!u3,g00D=f4f3f2!vM$5f1!$I+8P2cs!yU$Pi2Q2c!#C$$Qi2R2c!#z/$Ri2S1A!s1$S!s+$3S5l!wx85j!yg$P!s+$Q!s+$R!s+$S!s+$3S5mf0!#`>%!y|&nQ5`Q!y$,f1O6!v&,TQ5n!yy&5`!yK/o!v/+TQ1MQ5n!v0%Q5`!#\<$pO2Q5f!wD%!ss'!#Hh$!tE&qQ!sj-U!sj$qQ!s]+Q1Kg03kjS5rfVfUg03m7S5sfTQ1{O2g0160S5tg03ChS5u!u~${!$05$fSO2S5v!sN$!sn'nBS5wfVfUQ5vO3g03oNS5xQ5vO1O2O2f0!tU&!#30$!#ML$!tl-XQ1M!#B&%!s@$!ts+5^fYQ1MfXQ2@O2S5yQ2BfL!s^+YQ5y!}V-CO1S5z!}g2Q5aQ2BQ!}W%{O2S5|O1S5}!w2/~!z=$5lQ!x'$[Q1MfZ!t@%60Q5zQ!sT,!x'1[Q60!x''z!sw-61!tq+[Q1MQ60!x''z!x'$62O2Q5~!x'1\Q1Mf[!tE&3Q!sj-\!sj$3Q!s]+Q1KQ5rf]f\Q5sf[!wQ$Q5tQ!wo2ZO2S64!wo,Q5w!sZ$64O3Q5xQ64!we2^Q1Mf]!tQ$!tN/_!we&^!s@&!tU+5^f`Q1Mf_Q2RO2S65Q1{fM!s^+`Q6!~G&Q2T!w]61{!w]%66O2S67O1S68!vd/9!w]0bQ1Mfa!t8&:Q2TQ!sT,!w]1bQ6:!$_b-b!v^$:!wJ&2T!wJ%;O2Q69!wJ1cQ1Mfb!t2&<!sj/c!sj$<Q!s]+!wJ&dfcQ5sfb!wJ;aO2S6=!wJ1dfcQ6=!wJ&=!wJ2eQ1Mfd!tQ$!tN/f!wJ&e!s@%!tU,5^fgQ1MffQ1qO2S6>Q2Y!wJ-gQ6>!wA-ZO1S6?!|17Y!wR&!z=$AO1S6B!wR/C!wR0iQ1Mfh!t@&DQ6?Q!sT,!wR1iQ6D!t=&6?!sw/E!tq+i!vy$D!we&6?!we%FO2Q6C!we1jQ1Mfi!tE&GQ!sj-j!sj$GQ!s]+!we&kfjQ5sfi!we;hO2S6H!we1kfjQ6H!we&H!we2lQ1Mfk!$co$!tN-m!we&l!s@&!tU+!#P6'm!#P6$6I!#P6-m!#P6,6J!#IF@6I!sX&!#P6emfm!#P6%m!#P6;PO4Q6J!#P3/RO4!#P02UO4!s0$!#Ia$qQ3rg040_S6K!~=,L!#Oa&{O2S6M!#Oz&!sB$N!s4&!~b%O!#C@-S6PQ6K!#7c'6Q!sQ&2BO2S6RQ!sb+5!s~$S!sb1TQ!$Do%DO2S6UQ!$Dd+DO!$Dd&!s~%V!s_1W!$D#%!$DO%D!$DO+!va$:S6X!sH&6N!#E9,:S6Y!t}$!|W'Z!t>'YO2S6[!t},!|q%\!tD1]!sb$8!sb&^!sb'8O2S6_!ua-cO2S6`!sb1a!#Mn-g041PS6b!ss,cg02;d!$HH%5bQ1{O3S6dO1S6!$M7'8Q1Mg0421S6fQ5b!t6$g042NS6g!sp,h!$K2$!tD%ig042nS6j!sF,kQ6VQ!#\\%{Q6h!w/%6h!sE&l!#EL'6mg043US6n!sc,oQ1T!tm&2S6p!sn$!s7$!sn%LQ6h!}^%!sk+qg044<S6r!sk,sQ6!u`+c!u`$!sS'tg044bS6u!sS,v!sS,6hQ28!sS,wg00SnS6xg045HS6y!s[,zeS6{Q6zQ6b!xZ,|Q!vi,YQ1MQ!vd%6@O2Q6g!sN,}!v_/~Q6j!sA+70!vZ1}!vZ&}!sE&!$i3+72Q6n!s^,3Q!vJ0}!vJ&}!vJ174Q6r!s[,5!up-@!vE/76Q6u!sN,7!sN-}Q2Y!sN,8Q6xQ6y!sQ,9eS7:Q79!v6$!}i&7;!v6-B!v6,5{!v6&!sN'<!v6-7=!v6$!sA'>!v607<!v6%7<!sE&?!uY,@!v6$!s^'A!v60!s^%LQ7<!v62B!v6$!s['C!yU-{!v60D!v6$!sN'E!sN,7<Q2B!sN,F!v6'!sQ'GeS7HQ7GQ6b!#3y'7I!v6,1{!yF-6!v6%!sN+J!v6/KQ6j!sA,L!v61J!v6&J!sE&M!uY,NQ6n!s^,O!v61J!v6&J!v62PQ6r!s[,Q!xv-6!v60RQ6u!sN,S!v6-J!sN0T!v6&!sQ+UeS7VQ7U!uz$!$6D$!#[P+AQ1?f1O2S7W!#[Z+!$4`H!$4J$NQ1VO1S7XO2O3Q4V!sG'!sM'!#re$uO3!#[i'!#Z[>!sy$!wt%Mf0Q7XO2Q1MQ5!$jy%!$rV$>f0p+01TO!$Hj$A!sX+p+01S!s[+!s6'!#s@$!se$ei2T3H2!$J]$Ti2U3H2!sk%Ui2V3H2!#Xh$Vi2W3H1!#ZZ$Wi2X3H18!s3$Xi2Y3H17!s3$Yi2Z3H1!#Y>$Zi2[3H15!s3$[i2\3H1!#\1$\i2]3H1!$Kg$]i2^3H1!tP%^i2_3H1!tP%_i2`3H1!tP%`i2a2H!tO%ai2b2H!tN%bi2c2H!tM%ci2d2H!tL%di2e2H!tK%ei2f2H!tJ%fi2g2H!tI%gi2h2H!tH%hi2i2H!tG%i!s+$!sb%6i2j8__sat!$MJ&ji2k!s8'!sb%ki2l!s8'!t$%li2m!s8'!tF%mi2n!s8'!t$%ni2o!s8'!u&%oi2p!s8'!uH%pi2q!s8'!uf%q!s+$!#_M;!yB,m!xe-fm!xb/!$x1+1Mfn!s@,!s;$AQ1Bfpf0Q5f!%#4%4!%+o$n!sv$S7Yf0!$}w'oQ7Y!#S4$!#EB'o!#EB$7Z!#EB-o!#EB,7[!#EB@7Z!sX&!#EBeofo!#EB%o!#EB;RO4Q7[!#EB/T!#EB4W!#EB3Q6LQ6PQ6QQ6TQ6UQ6WQ6XQ6YQ6ZQ6]Q6^Q!#AS0Q6cQ6iQ6kQ6mQ6oQ6qQ6sQ6tQ6vQ6wQ!#=o%|Q6~Q70Q72Q73Q74Q75Q76Q77Q78Q!#;'$7;Q7=Q7>Q7@Q7AQ7BQ7CQ7DQ7EQ7FQ!#8?$7IQ7KQ7LQ7NQ7OQ7PQ7QQ7RQ7SQ7TQ!#5S;!#5I]sO1S7\!#5I9!$&E%@!sE%!#5QZ\!{5+0!#Ud$!#5X4V!#5X7U!sb-!s6%!se-e!sW$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$!u=%`!s+$a!s+$!#te$c!s+$d!s+$!t:%!$Bl$!$B~$!$Zi$!#3w/!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!$]`$!~oLo!v`/o!uy/!~o0p!s@,Q!~o+rf0Q5~!~o+A!sO%7\O2S7]!~o-qQ7]!#Z>$!~o+q!~o&^!~o/q!~o/!$s[A7^!sX&!~ofqfq!~o&q!~o<TO4Q7_!~o0V!~o5Y!~o~!~o~!~o~!~o2!%>M'PO1S7!#g`$7aO1S7b!#3+@R!#3+`b!#3+-R!#3+7X!#3+7W!sb-!s6%!se-!#3+~!#3+~!#3+Sq!v`/q!uy/!#3+/r!s@,Q!#3+'tf0Q69!#3+'<!sO%7bO2S7c!#3+,sQ7c!#ax$!#3+'s!#3+%d!#3+-s!#3+-e!#3+Ad!sX&!#3+esfs!#3+%s!#3+;VO4Q7e!#3+/X!#3+4[!#3+~!#3+~!#3+~!#3+7!%[c+7f!~~@1qO2O3S7g!#3%\f!#3%,1q!#3%7Z!#3%7Y!sb-!s6%!se-!#3%~!#3%~!#3%Ss!v`/s!uy/!#3%/t!s@,!s;$!~Y$vf0Q6C!#3%'7!sO%7fO2S7h!#3%,uQ7h!#i<$2^g02lJS7ig046TS7jfsO1Q7i!#k,%wfvQ5sfu!#k,&!$@}$!#jq+wfvf0O3Q5x!%5a$O2i2r1i!tO$rg00R>S7kQ5rfvfuQ5sft!#a<$7lQ5tQ!t;&!sw%S7m!sz&vfu!sA&O3S7nQ5x!s5'1S7oO2Q7kQ2}g047`S7pfvQ1M!to&S7qQ55ftO5Q1KQ2}Q!sE,24O2S7rQ32g01QeS7sO5S7t!sN4!#NE$u!$^A&S7v!sq5:O2S7wQ32Q2<O5S7x!sI5@O2S7y!sl,z!t75\O2S7{Q32Q!%+_&5S7|!sq5DO2S7}!t<$HO5S7~!sI41NQ1kO1S80!$HH+S81!sN5YO2S8!sI-3!t<5LO2S84!sI,!vh6PO2S86!t_$MO5S87!sI5RO2S88!uu+89!uu5bO2S8:!sI,;!sl5SO2S8<!sI,=!up8!%Xk-Z!y;$8>!#5C%8?!v//@!se5`O2S8A!sI,B!tS5VO2S8C!tS,D!sl5cO!$eT'S8E!ts8uO1S8F!sN/G!uC>OQ1r!#7X'8H!s]/I!s]5fO2S8J!u;$M!u'&WO2S8KQ6fQ2!|$&8!xG$!wv$N!u[5XO2S8OQ55Q!sI%P!t45i!tT/Q!u3Ag!u3,R!s]/S!s]:2QO1S8TO1S8U!sV/V!t5AQ!t5,W!s]/X!s]:7a!sS%Y!sS/Z!t2@!#H%$!s]%[!s]/\!s]5nO2S8]!vc,^!sI5qO2S8_!sl$N!~R'8`!sN47!xA$aQ!~z08b!sv5w!ta/c!xF5?O2S8dQ!#4X&8e!sI50O2S8fQ!~++gQ4!s9$hO2S8iO2S8jO2S8kO2S8lO2S8mO2S8!ub$oO2S8pO2S8!uN$rO2S8sO2S8tO2S8uO2S8vO2S8wO2S8xO2S8yO2S8zO2S8!zR$|O2S8}O2S8~O2S90O2S91O2S92O2S93O2S94O2S95O2S96O2S97O2S98O!$S-&uQ!$?R$7pfwf0Q55fu!$?K&g048mS99!#;^$u!$%G$ftO2S9:fmO5Q!$>b$vfuQ55g04:AS9;Q19Q9:O2!$@f'!s9%!sb%u!$So$!$@k&xfw!$Xi1fug04:kS9<fu!#HK+v!#HK$9=!#HK-v!#HK,9!$jDA9=!sX&!#HKevfv!#HK%v!#HK;YO4S9?Q9>!#HN/[O4S9@!#HQ2^O4S9A!#HT~!#HT~!#HTY!$JK9!%/=9[!%=VDP!$JO,7S9B!$K<'9B!$J]B!tz$KQ2t!$ZT$2!%zg%KQ4`Q1Tf1!s8&!#qd$!#HR-\!#``$!#k&$AQ!#sw&p+01[O2Q1T!s0$!se&ei2s3H2!#kE$s!s+$!#HY~!#HYP!#HSk!%d8$!~;$wfv!#3T%f!$KD/Q7qg04<7S9CfuO1O6Q7kQ7tQ98g04<XS9DQ1BfvQ7rQ29fN!#3m+Q7rQ32!#3V&9O2S9E!#3l+E!#3],Q1Mfw!#F-$9F!$~H228Q9<Q28!$S70!#vd2!%,r$!zo,K!$S;UO!%,W+28O2S9G!%+7&9H!saA9G!{82!{$;Q1KQ6_Q1TQ28!z#&!w4&Ai2t6__sat!s6%ti2u!s6%!#PG$u!wq/!#6c%4!#;R$28O5g04=lS9IfxQ9FQ28Q7sf0!$`M%6gQ7sQ5bO2O2O6!xJ1kQ7vQ97Q!x4+uQ5df6!x4/u!x4,5dO2S9J!x4,J!x447XO2S9K!x435cQ9<Q5c!#5s0!#5mV!%Pz-Q44g04?=S9L!%4@&iQ4fO3!%4Q,<Q!%PJ$>!#3,$!%4S'9M!$YdNE!yfYPQ!%3,%yQ11Q17!tH%N!yn+O!$Yd+!zp]k!#W['XO7O8S9P!$[+C!s=8g04?i!tTU9N!%?q06S9Q!$\3H9G!#Z4'g04@MS9R!sw'UO3!%?[$9S!$\F'!uLYQ9H!%8O`!w'$!wz+!sr,[O8S9T!te-9BO8!$^<J!s+$!%Nz,!$/#,f2O2f3!$-='9UQ6dg01l!$;l%S9V!#Y1%28Q!$0=&!sZ'S9W!$,~&Q!$;r%!%[O%S9X!s>&!t6+!sV$YQ1Tf3!#4:%S9Z!#;}'!$_d7!s+$@f0Q6lQ6hQ5cf5f6f9!$ff&Q1KQ6`Q1TQ5c!#<6&!s@$!#\HF!%RX$ui2v!#5N$!#=>$vi2w!s6%!#<y$wi2x!s6%!$%>$x!#5n47X!#5n$5cO5Q!#5i$K!$;I$!#5i'7JO2S9[!#5d5xQ96!#5d+wQ2=fk!#5d-w!#:r,=O2S9\!#5d+\Q!#:r3:O2S9]!#:r3<Q9<Q2<!#:r~!#:r4<O2S9^!{-+!}P@^!#:oM!$6u$2!$:,%2<!#:w1!xK/O2S9_!#:f3:!#:f%<!wv+]!sm$<!#:a-2!$;,$O2S9`!w~6zQ95!w~,yQ2CfG!w~/y!w~-CO2S9a!w~,a!w~5@O2S9b!w~4B!w~$B!w~~!w~6BO2S9c!#9&'d!x%Bc!#?rNR!wy$B!wy@!wv4@!wv&B!wv+bQ2B!|n%!|c8|Q94!wc,{Q5|f4!wc/{!#?I,|O2S9e!wc,e!wc47\O2S9f!#?I3{Q9<Q5{!#ND5!wu/!#MHE!#?I1!#?3,i!s/'fg04A0S9g!#:Z$AYS9h!sW$!&CHW2G!#Yj&!s$@2Q4<O3O3O!%N039i!#@[M!#>^ZQ!#=nKcQ4VQ!#=Ped!#<J+!#<Wj9UQ!#</+BQ!#;v-RQ!#;j'!#;NK7?Q7<Q5{f5f6f;!#;N/SQ1TQ5{!#;NZ!s+$v!s+$w!s+$!#;06\!#;0%{!}@+fQ5{!#_%&!#6=-!s9&!#6B'j!}]6~Q93!}],}Q2Ifh!}]/}!#6B,IO2S9k!}],k!}]42DO2S9l!#6B3HQ9<Q2H!#6B~!#6B4HO2S9m!#6B'n!{#Bm!#;ET!t0$oQ1TQ2H!#6MPD!#6M%H!x3+l!sj$H!#;E/H!#O$;81Q92fUQ80!vfE!vOK80O2S9p!#{UA!ur&80!ub,!tQbm!wE$pQ!%@L5!tQ>MQ8!%QG$Q1x!tY/!%7V,v!uI&q!%7V/9q!s]$!ws$sf1!#cI+w!#cI%r!#cI-w!#cI-s!#cIAr!sX&!#cIewfw!#cI%w!#cI;ZO4S9tQ9s!#cI/\O4S9u!#cI2_O4S9v!#cI~!#cI~!#cI9!#=K,!z@3t!#cOZ!ziE4UQ9pO3S9w!#T91!sa@kQ4P!{R'w!{R$!#3p,!#;q&J!tyu!$-p%S!$/7$!t~X!sl,YO2!u-0!t~}_!t~h`!t~0S9x!u%~1cO2S9yO3S9z!u/0S9{!u2Wf!u22|!u2~1iO2S9}O3S9~!u21:0!u2Wn!u21:!{A~Q1oO2S:2O3S:!yGU7g!tt-4!#_4$!s$'!#EBW!#9s'0!#9s$:5!&&v$Tf1Q1MQ:5!#9s'!&oI/1!}X$!%ud$Tf2!s9&Y!sP9_!sP5!&s%%S:6!sS3c!sS5!&r6%S:7!sS3i!sS5!&qG%S:8!sS3o!sS5!&pb%S:9f3!s1%O!#qM1!#Gr1!sv'p+01^Q1wO2fW!sy%W!s<,!&p+%S::fW!s9$fV!%=_&!tb/p+01]!vf%V!sj%V!s<,!vi6!s@&_!sV8`!sV<c!sV8f!sV<i!sV8n!sV<!{5$;!sY6!&t_2!s=&w!t-8!&sX3S:<!$>\~!$>\~!$>\IO2i2y2Hx!}I$!&Mu$0O4Q7kQ83Q91Q!$%\%Q82Q2Jfg!#LT,!$8<$!#LT%JO2S:=!#LT':=Q!#LT21YO!%[65Q9<Q1{!#LQ~!#LQ-!#kA&S:>!sVE!#LF,S:?!#[eAMQ3|O2S:@!#`[9:A!#L<2!v-&Q1!%E]3!wC$5Q90!wC,4Q2Jff!wC/4Q55Q!w8A2L!w88!tY5!sO&!tY;7Q8~!#RL'86Q2Nfd!tY/6!#RL,NO2S:B!td,B!td5PO2S:C!#RL3MQ9<Q2M!#RL~!#RL4MO2S:D!xT+E!saA:D!#RLT!t0$FQ1TQ2M!#fn@:G!w^4P!#RO%M!#RO&:C!sm$M!#RO/M!#WR&:H!#RR59Q8}!x+,8Q2Jf@!x+/8Q32!y_CRO2S:I!%~y4!yb7!$=+,!u&&IQ1{!#cz<8;Q8|!to,:Q67f2!to/:!yu,67O2S:!#|E+:!#|E5bO2S:!#|E366Q9<Q66!#N{&!#cz:!#MUN!#b&~!#b&T4O!#b&h:>!#b&~?Q1{!#b&/M!#b&VMQ7JQ66!#b&5OQ1TQ66!#b&~7b!{H%66!{H+K!%$p$!{H;=Q8{!{H,<Q2Jfb!{H/<!}9FSO2S:L!}9IS!}94L!}9A@Q8zfUQ8?!#^Vm?O2S:M!#Jt'!#^V@?!#^Vp:M!#^VT?!#^VD!uI$N!#^V/:N!#^V0!#\H$!#\8$!#\$~!#\$~!#\$>!#\'~!#\'?:MO3S:O!#X'Y:O!#\'QX!s@;!#X\<!#Vj<!#Tx<:4Q4l!#SD+S:P!#6_Ni2z4__p!%\I$z!wd1!#SX,!zu$Q!#SX0Q!#SX-f3Q1JQ!#Rd$!#R=$!#Qn$:9f4!#Lz-R!#7::!s+$zf0Q::!#QS2S!#QS7!#Pg%S:S!#QS+5S:!#M|$AQ!#N4~!#N4~!#N4M!#N-5BQ8y!#Ii+AQ2Jfa!#8u-A!#IiD1`!#IiI!sO&!#Ii:DQ8x!#:P+CQ2Jf`!tY/C!#:PEVO2S:U!#:PHV!#:P3U!#:P@EQ8wfVQ1c!#:Pf9y!#:EH!'OA$!s9$!#quhy!&KO+!#:EI1!&RI$!#:E>1cO2S:V!#:E0V!$lW$!#:E~!#:E~!#:E~!#:EI!#h^N9z!$u:-!#9e,!#8-P!#7~@!xV%W!#7~0W!xV+Q!#7UBQ!#6m~!#6m~!#6miGQ8vfVQ8F!#FsmFO2S:X!#FsIF!#FsqX!#3TS8F!#3TC!uI%Y!#3T0Y!#3T~!#3T~!#3T~!#3TO!#FsIXO3S:Z!#FsZZ!#44~!#44%!y6%[!#440[!#44~!#44~!#44~!#448IQ8ufVQ8H!#44mHO2S:\!#44IH!#44q\!#44TH!#44D!uI$]!#440]!#44~!#44~!#44~!#44v\O3S:^!#44Z^!#44~!#44&!y6$_!#440_!#44~!#44~!#44~!#448NQ8t!%7j&{Q1!${?'!#Jp%fO2S:`!%+5+v!%+5$:af0O2S:b!#OF&!si&8K!si/!s_$!#Oj+!#R@+J!%~H%8KO2S:cf_!#Pp-J!#yS+:cO2S:dO!$|#5Q:a!#VF$!$Qs41f!#Ri4:aQ9<!s+$?Q9>Q!$yj$!$yZ~!$yZ~!$yZr{!#mGC!'$f,!#vw\!$3N0!y^%fO3S:g!#3aG:g!#w&1!#nRD!v-$!#MK&x!$E-%Q4`!#wL+1Mf2!tY&!%y6%:h!$z|2!${&1]p+01Wp+01XO!$d_$A!sv/p+01\!sy&i!sy&i!#nT/!${1~!${1~!${1ES:j!#[$,!#3?$:a!#\W31MQ8K!%8Q$:kQ9CQ8KO1S:lO6Q8Lg04BBQ2uO1S:m!${R$8PQ8s!#4T<2XO2S:n!t;$!#4@An!#4@9OQ:cf^!#45-O!su$!#4&+!#3o52X!#3o7!uz1n!uz::kQ!ug&Q!u]+QQ8rfVQ1i!#]rg}!#]rIi!#]rq}!#]rTi!#]rDiO2S:o!#D60o!#D6~!#D6~!#D6~!#D6O!$EFN9~!#]r~!#]r&!xV$p!#CV0p!#CV~!#CV~!#CV~!#CV8SQ8qfVQ8R!#PdmRO2S:q!#PdIR!#Pdqq!#PdTR!#PdD!uI$r!#3T0r!#Pd~!#Pd~!#Pd~!#PdvqO3S:s!#PdZs!#Pd~!#Pd&!y6$t!#440t!#44~!#44~!#44~!#448VQ8pfVQ8U!#44mUO2S:u!#44IU!#44qu!#44TU!#44D!uI$v!#440v!#44~!#44~!#44~!#44vuO3S:!$gzZ:w!#44~!#44&!y6$x!#440x!#44~!#44~!#44~!#448XQ8ofVQ8W!#44mWO2S:!$+dI8W!#44q!$+dT8W!#44D!uI$z!#440z!#44~!#44~!#44~!#44vyO3S:{!#44Z{!#44~!#44&!y6$|!#440|!#44~!#44~!#44~!#448ZQ8nfVQ8Y!#44mYO2S:!#Z~I8Y!#44q!#Z~T8Y!#44D!uI$~!#440~!#44~!#44~!#44~!#44v}O3S;0!#44Y;0!#44~!#44&YO2S;1!#44/;1!#44~!#44~!#44~!#448\Q8mfVQ8[!#44m[O2S;2!#44I[!#44p;2!#44T[!#44D!uI$3!#44/;3!#44~!#44~!#44~!#44u;2O3S;4!#44Z4!#44~!#44&!y6$!%,:0;5!#44~!#44~!#44~!#448^Q8l!$,D=nO2S;6!#wnE!sK$!#wn6]Q:cf]!#wn-]!#wnD1n!#wnD!te&!#wnH`Q8k!$XS+_Q2Zf9!tb/_!${>,ZO2S;7!tm+;7!tm5qO2S;8!${>3YQ9<Q2Y!${>~!${>4YO2S;9!|t&S;:!saA;9!${>M6[Q1TQ2Y!%NYO1q!${0%Y!$[G&;8Q2Y!&49&!${5-!s9&!%Nc<bQ8j!w},aQ6Af0!w}/a!$yF,AO2S;;!w},;!w}47fO2S;<!$yF3@Q9<Q6@!#8l5!#8f/!#8BD!#4P+!%v#O!$yF~!xc+!$yFf;:!$y9+!%\JwY!$yF/[!$yFV1Q6}Q6@!%pr5\Q1TQ6@!$yF~7f!$yF%@!{b+!yp$!%\J+!%\268cQ8ifVQ1w!#D9l1wO2S;=!#D9H!,0<$!s9$!#D9h=!$,GTw!#D9C!uI%!+fJ0;>!#D9~!#D9~!#D9XQ!#D6~!#D6<=O3S;?!#D6/S;@!#D9M?!#D99!$wZ~!$wZI!v79!uTJw!uI+O!%Lfl!{O%A!#FR0A!#FR+!$x4>!sn,1!~5%!sW$Tf2Q4|!se%!s$'!#6C=!$wq-!%JF&!#GE~!#GE~!#GE`eQ8h!#?g+dQ2=fj!#?g-dQ32Q!&$]A?O2S;B!&$]6!%}l4?!%}l2;B!%}l'!%}Y68gQ40!to,fQ2Nfe!to/fQ32Q!%BdA0O2S;!%Bd6!%?m50!%?m2;!%?m+!%?Z36xO4!s$e!&`f&7lQ5tg04BcS;DQ7sQ1{Q2<Q1!%qq'Q2HQ!'qi$1{Q2M!s2+g01P!+P=$!'<B$S;EQ4YQ1@O1!sV,!sP'SYS;FQ1{O1Q!s-'!sJ1!sP'4DDS;G!s}%!'Hn$Q8Y!%zj&mO1O1S;HO3S;IQ!sM2!&\=2OQ1W!%zR-S;J!sJ&8!'V&$;KO3S;Lg04Ea!spC]!sp1M!&Wr0!s/'!&]R&!sO,NO3S;O!#Ha'!vq'1{fs!z@$MOVS;PQ!&dt$eQ7meQ7kQ7nQ7oQ7kg04G>!&e%0;QQ1Kg04HI!s>2Rg04IT!s;2SO!&h/$!&K&+;HO2S;TO2S;U!#QX5yQ!$Wf$xQ1oO2Q6fQ1~f2O2S;VO2S;W!'ly/!#>V~!#>V~!#>VHQ!#>SD!#=}G!#md%2Q!&>Q$4y!&>L$;X!&%t$!&r&&:3Q!s9$!#C^@!#;2-!to'!&qu+1MQ1o!w{&1O2S;YO2S;ZO!&r2,oO2Q;Y!&r2+!#:B$f0!#:9%O2S;!#9X$!&r=0]!t&0!xz$\!#;|$MQ:;Q!s3$!&rE~!&rE~!&rETwQ!vs-w!vs,S;]O3!#8a%!|S%!vS$!|J%^O2!|v,zf0!'u3+0124S;_fWQ;^!%xF+x!%xF$;`!%xF-x!%xF,;a!%xF@;`!sX&!%xFexf!,%$%fx!%xF;[O4S;bQ;a!%xF/]O4S;c!%xF2`O4S;d!#Jh~!#Jh~!#JhACQ44Q9LQ4<!&N{0?O!&N{5;e!#3a'!&]=_!+eW83O6S;fO7S;g!#W{H!$bb-!#4b/UO3S;hO3S;i!#X?,!#4TC!#HZ'KQ2t!#4C$j!#R~%;Z!#GU5@f0Q1TfXQ;HO2fXfW!$ar+!$ao%!#45+WO2S;kO2S;l!#Vx&!#4'~!#4'~!#4'D!|h%!|X%!|H~!|H~!|HE!{rg;f!{GB!&f1$N!t>$HO2S;m!#SG5!#Z+Ei!+3Y4!{xRf1Q;T!#8%&Q;Z!+D[-!{}7LQ1{fX!{}'S;!y[%A!sf'l!sf,!#<x~!#<x~!#<xK!#U0,y!~r03O2S;oO2O2S;p!#]k0p!+GW'fv!&5w-z!#<W%q!#<W-z!#<W-r!#<WAq!sX&!#<Wezfz!#<W%z!#<W;]O4S;sQ;r!#<W/_O4S;t!#<W2bO4S;u!#}T~!#}T~!#}TG!&LJ4:Q1?Q54O2S;v!s:&9g!s+$!&LH$~O2S;w!sN'!yB$xO3!&KY%Q4>O2S;y!s|:!yw$z!s|0!sq+32!&2=$!sn,!sk&!st+!s/0!#>B&!s$'S;{!#K,+j!#bZ~!#=w6RO3S;|!tV%}!$$'Z}Q4y!#bp7!u:n!#@0$!,#z&S;~!sVBRQ4PQ!#847!#dU9l!#dU~!#dU0!#C<86O6!#d#+S<0!#rdO!,$+%!s+$z!|84!#d>+;^O2S<!$8x0<1!+VS,KQ!&e%&;H!#dP&5!&0</2!&,}$3!sh%3!s9&!,}n62!%U1$!sP2f!sP9i!sP5n!sP9o!sP5!&,e%f6O!#ej'S<2!#u8?!,&0%!s+$zf!&1t0a!&1t7a!&-H'!sS3S!sS8!%_t%fZ!#Sm$afVfYO7S<!#FZ'!&0=0`!&2M7`!&2M;`!&2M7`!&2M;`!&2M7`!&2M;`!&2M7`!&2M;`!w`%!sV5!&2J6`!&2J7`!&2J6<4!#jL~!#jL~!#jLZ;Wf0!#f}&g01[bS<5Q1?Q;If1O3S<6g04J`S<7Q8YQ;H!s;%8!#h-$7pfxQ;]Q30Q!s[$g02bBS<9Q!#ffPQ!#fV;Q!#fQFQ;IQ;LQ!#d38u!#d3'<:O1!u4%;O5e!u57Q<9Q7jfuO1!sP%O5ei2{2H!'K6${!s+$rQ;QeQ7kQ;RQ;S!#5G%!#d%'KO2S<<O2S<=!#d%@!,vt7V!#fZ1<>O2!#Zy$<?!#dE~!#dE~!#dE~!#dEG!#NF$<>O2S<@Q!#dB2!sS+<@O!#dMh<>!#`7$<AO!#dC+!x8%!#dC3Q!#d8<<>Q!#d-+!s>'!sm%!#d8~!#d8~!#d8Z!vh-w!vh,S<B!#d83<>!|=&CO2Q;_fWQ<C!#W}~!#W}~!#W}|!#`7V<@Q;hO3S<D!#W/V!#_w'<A!#_w?K!#_w:<>Q;kO2S<E!#_m~!#_m~!#_m~!#_m~!#_m~!#_m~!#_m1KO2S<F!#_mW<D!#_mf<!+>G%1MQ<A!#_m>Q!#_[1<E!#_[~!#_[~!#_[e<>Q!#_Q%<G!#_Q/<G!#_Q0!#]C$!#]3$!#\{~!#\{~!#\{K!#Zc~!#Zc6<@Q!#ZU%<H!#ZUY<H!#ZUg!#Z$H!~G7!#X1y<CO2S<I!#X10I!#X18K!s8$!#V$NQ!#Tm'!#QN~!#QN~!#QN\<?!#QN+!#N]%;L!#N~$JQ<7Q;JQ;K!s6%K!#QD,<B!#QD-c[S<LQ!#O`+M!#O`-!sQ-Q<L!#O`2!#OZ0Re!xg&!#OQ'NO2S<!s'$O!#OQ?2W!$4T$2uf2O2S<PO2S<Q!$<c/!$4T~!$4T~!$4T~!$4T;f!#gw&u!$4T$<R!$4T1gQ!s9$!#O,a2W!w{&1O2S<SO2S<T!#O7,!xD$<S!#O7M!sw+VO2S<U!#OA2!sw%U!#OA~!#OA~!#OAZ!vr,w!vr,S<V!#OA32WQ!|I%WO!$4S22!$4S,fYQ<W!#OY~!#OY~!#OY~!#OYT!|x0U!#>=$X!#Od`T!#Od?N!#Od:!|I+W!#D9$Y!#Ok~!#Ok~!#Ok~!#Ok~!#Ok~!#Ok~!#Ok1NO2S<Z!#OkX!&<G5!#OkUN!#Ok+T!$c~+!#OkE!%6u,!#Ok~!#Ok~!#Ok[!~]+!'%P%S<[!#Or0!&9a+!#Or~!#Or~!#Or\!$+q1!$,d7!yQ$!$,V3<\!$D6,!sc%z!sG$!$DA/!s]%!$DA%!sU$!s^+!s/0!$,@2!$,=~!$,=5!#:J-R!$-j%<]!#QcZ]!$i+:!#QcvZ!#Qc~!#Qc0WO2S<^!#Qc0^!$h-,!#Qc,N!#Qc~!#Qc~!#Qc~!#Qc<Q!#Qc4O!#Q%$_g04L2Q;MQ;N!s8%`!#Qe-VQ32!#Qe'e4S<a!#Qe,b!#Qe/!sQ,Q<a!#Qe@SeO4!$i@$!xm%28!'|T$<c!s4&1N!$an&!#yz0!-}k5<dO2S<e!y6%!su$g04MD!,Jd%1NQ25O1S<fO2S<gO1S<!,%e$S<iQ!,-l$<gO2S<jO2S<k!sj+Q<h!'jC$<l!'i?%!sM%mO2S<nQ1KQ!sS2!-K=+<oQ1T!#}z'!s]%pO2S<q!sW&!'Up'5bO2S<rO2S<sQ1KQ:@!s+,1KQ!'&r'!sN%tO2S<u!sB&6MQ6VO2S<v!tZ$!s+-!se%!s>5!s+%!sa%!uo%!#?W$wO2S<x!sH$x!s`?!sl6L!sl,yO2S<zQ!v0/!+=:&2S<{!t@$N!v0/|O2S<}!sy$q!t#-?Q;U!si&1{Q<6!~i$Q<6!,O{&:O2S<~O!$s-0rS=!$3z$?Q<!'-W,<!+~;%<JQ!sY71!sY'O!sY-_!sY&_!%1s%!sY1!yz%!#Y_-g02=\S=3!u0$E!#>?%=4!sx-!||%E!|@$=!//Y$Q=5!zW$FO1S=6!t557!se$!-T/$0O2S=8!s4&!{:&{O2S=9O2S=:O2S=;O2S=<O2S==O2S=>O2S=?O2S=@O2S=AO2S=BO2S=CO2S=DO2S=EO2S=FO2S=GO2S=HO2S=IO2S=JO2S=KO2S=LO2S=MO2S=NO2S=OO2S=PO2S=QO2S=RO2S=SO2S=TO2S=UO2S=VO2S=WO2S=XO2S=YO2S=ZO2S=[Q7kQ<cQ<e!%'K`9GQ4ZQ!+0X'!%'@;<c!%+ch!t>%!$'#%dO!%KFC<e!tF'!#52$<kQ=Z!s/$iQ<j!,;~%<fO2S=\!,;~+<fO2Q<j!#:g-S=]!,;s/<f!,;s3=^!-Y>/<g!yZ0:S=_!ur`g04MaQ1?!+-1/25O!{'$`O2S=a!v:$O!v2Di!%<L6Q=\Q=]Q=^Q!tvbQ4OQ4PQ=`!tVDj!%=|74S=b!wh$nQ=Y!s/$lQ<m!tmm!vE%!'|W,!tm;l!vE~1!'}Z&!vEFm!vE9!{5'XQ!vN&qQ=W!s/$oQ<p!vNs!}%%!#<@+=c!u-Do!v^~1?Q=c!v^Jp!y};d!vL$sQ=VQ7kQ9oQ<r!taD9n!t7<9!ug+!#P4/!y;amQ4P!+4L-!u[;r!y;=:@Q=UQ7k!'JM$!t^D:>!t4<6M!t4'S=e!%KAO:?!s{<3|!wf;f!u4'TQ!s2%<uQ=S!s;$FQ<t!tCEE!tC<:F!wru!'Hv$!wrFt!~/>vQ=R!wr&6VQ=e!tmP9O!x%=V!w+;g!tF'QQ!s2,P!s2&:@Q=O!wD'vQ=N!sJ-M!s2-L!s2-K!s2'xQ=J!uB&<wQ=e!#9Mf!#RZ'!v}=w!#>1+S=h!tX'IQ!s2&vQ=H!t|-G!s2-F!s2-E!s2-D!s2-C!s2'zQ=B!uT'y!uThZ!uTGy!#@_1}Q=A!s/${Q<|!#8Dx!#JT+=i!tnD{!#8D~?Q=i!#8DI|!|s>qQ=@Q!#8M%vQ=?!xA&=0Q=>Q!#L^$!#}6-!#}Z,!#K{&0124S=!#Do&!+;$$!,Yl':!#Jp$1{!sU$S=k!#Dw-!,Yi0:!#Dt2!#Dq0~!#Dq0!vYE!#\E8!'\fI!+L9-6O1!#]e/!w,:!#Q+$=k!%ZP8S=lQ<6Q<8O6!#Vk/7kQ=1Q==Q!#P+$!w2+=jQ=lQ<JQ<K!sX62Q=<!sX$O!wd;!#P-&0124!#7~P!vV<9O!y{?v!{S8<_Q<`!u767Q=;!{&$4!%PK~!%PK~!%PKP!w;3!-lT,7W!-ah-!s2/!wZ,!#dhu!-jo,!#dh';f!%'zT!#m_%{O2O2f!#z?9!#Vl3WO3S=m!#Vl%mQ!#Vd$fWfV!&g04!sZ+VO3S=n!sZ&n!sZ&!#dY~!#dY~!#dYI!|F48Q=:!#>zf!%i<%0!#V5D=8!#DM'!#80$1{!#80$6MQ=:!#7u;!-~N$!#7u;=9!#7uR!#7[Lg04ND!$42CQ=:!#;]8!s$eQ!#bF'7sQ7s!#zT$7sg01kFS=oO2O2Q=[O2e!sO/g02JDQ;PO1S=p!sY%=pQ!sT&!sN+<hg04Nb!sN&q!{t&qQ<g!sN538L!sN&r!sN&r!sN84P;!sN&s!sN&s!sN9QX!sN&t!sN&t!sN41{g04S2!sN&u!sN&u!#:,%!sN12F6!sN&v!sN&v!%gL%!sv2TK!sN&w!sN&w!sN824c!sN&x!sN&x!tF990!sN&y!sN&y!sN97V!sN&z!sN&z!sN9:J!sN&{!sN&{!sN84Ue!sN&|!sN&|!uf9W>!sN&!,l}%=}!tF9K]!sN&~!sN&~!sN9NS!sN%>!#~6$Q>0!sN9T8!sN&!#u9$Q>1!sN,g00i;S>2p-0g04XW!sP$Q<O!~P$0i2|3ofsn01!-6>$31012|!%S3$KQ!s\'Z3!s\1!sU:!t`-Vn!t`&!$xS$Q>3!u09Yg!sN&4!sN&4!sN9\\!sN&!#i`%>5!sN9^!zX&>!#lP%>6!sN9_O!sN&7!sN&7!sN9`i!sN&8!sN&8!sN9iA!sN&9O!~`$>9!#yB&!sN+<hg026=!sN&!#H-%>:!}h9[P!sN&;!sN&;!}h82QF!sN&!+]p%><!tn/!#o\1!sr&<;!#nv5!sV&!#oN/M!sV&M!sV>!#oK-b!sV&b!tR&!sV6!#?`,=3!#xL$>oS>=!$uQ~!$uQQt!$uQ&!,A0$!vi&!uX%5Q1?Q>=!#zJ+>>!w>&>Q!#q$4!s_$!~d$!/F9&=|!#pz%=}O2!s$ieQ7o!#{=$!-/R1sO2g04\ifsO1O6i2}6C7160!#AU$}!s+$6i2~4C7!#Ai%~!s:&304C2!-UW$30!s:'13C8!s9%!+x:$!#J8$}i32!s}%apB013!-Bw$2n21110!s#$12!s/&i335!sP$!sk$3!sk'!s2%012~i344C72!so%4!so'0!so653C72!sa$!#CB,35!s_$0i364C24!sm%6!t^?73C24!sa$7!sm-7!s_$1i383C8!sl%8!sl?92C8!s_$9!sk-9i3:2J!tr%:i3;2J!sJ%;i3<2J!tC%<i3=2NB!s2$=i3>2SZ!s2$>i3?2L!vE%?i3@2B'!s2$@i3A3LBD!s3$A!tg$3i3B4C!vr$013Bi3C4C128!s4$Ci3D4C!-aY%3Di3E4C104!s4$Ei3F3C9!x2$3Fi3G3C8!sN%G!s+$5i3H3C6!so%Hi3I3C6!s`%Ii3J3C5!s`%Ji3K3C4!sM%Ki3L3C32!s3$L!s+$7i3M3C!tP&Mi3N3C1!s`%N!s+$9i3O2C!sE%Oi3P3PVR!s3$Pi3Q2SH!s2$Qi3R2S!sK%Ri3S2A!tr%Si3T1B!s1$Ti3U1b!s1$Ui3V2pv!s2$Vi3W1S!s1$Wi3X2m'!s2$Xi3Y2m!sU%Yo").
Qed.

(** a z_stream cell across the prologue's stores (the frame and strm->msg) *)
(*           speed (     step 3, clear-before-lia): the lia sees only the z_stream's placement and the frame bounds (its
   certificate over the whole context was the main Qed's cost: stub bisection, rounds zq1 / zq2) *)
(* the facts are found by their shapes at run time (Ltac checks `clear -` names when a tactic is defined) *)
Ltac clr_fr2 H1 H2 := match goal with ATL : ATOP <= ?lo, LOSP : ?lo + _ <= _ |- _ => clear - H1 H2 ATL LOSP end.
Ltac clr_pvb_fr := match goal with PVB : (_ + 112 <= ATOP /\ _) \/ _ |- _ =>
                     match goal with ATL : ATOP <= ?lo, LOSP : ?lo + _ <= _ |- _ => clear - PVB ATL LOSP end end.
Ltac clr_pvb2 H1 H2 := match goal with PVB : (_ + 112 <= ATOP /\ _) \/ _ |- _ => clear - H1 H2 PVB end.
Ltac zs_to_m0 C MU WM := eapply rw_cells_transport; [exact C| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes;
                                                    first [solve [clr_pvb_fr; lia]| lia]].

(** memset_spec with Z arguments, a zero fill, and the post handed to a continuation (ZiCopyWalkUProof.memset_Z0's
    text, which lives in a section over the hook premises). zlib 1.4's inflateInit_ / inflateInit2_ zero the fresh
    state with it.        's ir2_run_keep0 (the 1.3.1 no-window run without a wbits premise) is gone with its need:
    at 1.4 the wbits cell is a memset zero, and inflateInit_ calls inflateReset itself *)
Lemma memset_Z0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (D n : Z) (junk : list byte),
  0 <= D -> D + n <= 2^64 -> 0 < n < 2^64 ->
  rw_cells psegs m D [CB (Z.to_nat n) junk] -> mem_inv psegs m ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     munch [(D, D + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' D [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
     evt psegs Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 0) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_memset) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 DH N0 DST MI K.
  eapply evt_cut.
  { eapply F_memset.memset_spec with (junk := junk);
      rewrite ?(unsigned_lit D), ?(unsigned_lit n) by lia; [exact DST| exact MI]. }
  cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & DC).
  subst ms'. rewrite ?(unsigned_lit D), ?(unsigned_lit n), ?(unsigned_lit 0) in * by lia.
  change (0 mod 256) with 0 in DC.
  eapply K; eassumption.
Qed.

Section InitU.
  Context {rc : runConstT}.

  (** a z_stream cell across a hook call: the z_stream is a client block, off the hook's statics *)
  (** r13: the z_stream lies in a heap block of LB ++ LBL, or in the caller's frame (at or above the entry sp): a
      client range / write / address goal for its cells, by the case at hand *)
  Ltac plc PLC := let pb := fresh "pb" in let PBin := fresh "PBin" in let PB0 := fresh "PB0" in
    let PB1 := fresh "PB1" in let F0 := fresh "F0" in let F1 := fresh "F1" in
    destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)];
    [ right; right; exists pb; cbn [fst snd]; simpl_sizes; split; [first [exact PBin| right; exact PBin]| first [solve [clear - PB0 PB1; lia]| lia]]
    | left; cbn [fst snd]; simpl_sizes; first [solve [clr_fr2 F0 F1; lia]| lia] ].
  Ltac zs_over_hook C RP PLC := eapply rpres_rw_cells; [exact RP| exact C| plc PLC
                                                     | simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX;
                                                       first [solve [clr_pvb2 Ha HX; lia]| lia]].
  Hypothesis ZAD : zalloc_hook_denied.
  Hypothesis ZAG : zalloc_hook_granted.

  (** ZiStmt2DU.inflateInit__stmtU on ZiRepU.srep_inf with the premise asked for at         the z_stream lies in a block
      of LB ++ LBL (r9's rule), in place of `rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE'` *)
  Definition inflateInit__stmtU2 : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv : Z) (errv : word),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      rw_cells psegs m pv fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE' <= ab)) ->
      pv + ZSTRM_SIZE' <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist)
                              /\ ZiRepU.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells'
                          /\ exists ma, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma
                                       /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 U_ZLIB_VERSION_STR') (Z_to_bv 64 ZSTRM_SIZE') a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATEINIT_) fc None m (seg_rom psegs)).

  (*           speed: the Ltacs the moved suffixes define, hoisted *)
      Ltac tr5 C MU5 WM5 ARB := eapply rw_cells_transport; [exact C| exact MU5| exact WM5|
                        cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
      Ltac zc8 ZBl LZ S o NM :=
        let P := fresh "P" in
        pose proof (cells8_val _ _ _ (piece_cb _ S (zb 7176) o 8 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
        change (bytes_le_to_Z (cells_bytes [CB 8 (ZiInitCellU.sl (zb 7176) o 8)])) with 0 in P;
        let z := eval vm_compute in (Z.of_nat o) in change (Z.of_nat o) with z in P; rename P into NM.
      Ltac zc4 ZBl LZ S o NM :=
        let P := fresh "P" in
        pose proof (cells4_val _ _ _ (piece_cb _ S (zb 7176) o 4 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
        change (bytes_le_to_Z (cells_bytes [CB 4 (ZiInitCellU.sl (zb 7176) o 4)])) with 0 in P;
        let z := eval vm_compute in (Z.of_nat o) in change (Z.of_nat o) with z in P; rename P into NM.
      Ltac mv6 X MU6 WM6 ARB :=
        match type of MU6 with munch _ _ ?mm =>
        match type of X with rw_cells _ _ ?A ?cs =>
          let Y := fresh "Y" in
          assert (Y : rw_cells psegs mm A cs)
            by (eapply rw_cells_transport; [exact X| exact MU6| exact WM6|
                  cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia]);
          clear X; rename Y into X
        end end.
        Ltac tr7 C MU7 WM7 ARB := eapply rw_cells_transport; [exact C| exact MU7| exact WM7|
                        unfold H_reset2U.ir_body_W; cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
        Ltac tr37 C MU37 WM37 ARB := eapply rw_cells_transport; [exact C| exact MU37| exact WM37|
                        cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
        Ltac zs_m7 K m0 m3 MU WM RP3 PLC MU37 WM37 ARB :=
          match type of K with rw_cells _ _ ?A ?cs =>
            let C := fresh "C" in let C' := fresh "C" in
            assert (C : rw_cells psegs m0 A cs) by zs_to_m0 K MU WM;
            assert (C' : rw_cells psegs m3 A cs) by zs_over_hook C RP3 PLC;
            tr37 C' MU37 WM37 ARB
          end.

  (**           speed (     step 4): the suffix of init__U2 from its POST seam, a Section lemma of its own (own Qed) *)
  Lemma init__U2_post :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv : Z),
    forall (errv : word),
    forall (HP : RHEAP st (LB ++ LBL) m),
    forall (LBL0 : lbl_rel (d_blocks d) LBL),
    forall (m0 : mem),
    forall (AR : rw_cells psegs m0 PAEF_BLOCK [C1 (Z_to_bv 8 1)]),
    forall (NC : rw_cells psegs m0 (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
    forall (EL : rw_cells psegs m0 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
    forall (rest : list byte),
    forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
    forall (EXT : rw_cells psegs m0 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegs m0),
    forall (ATL : ATOP <= lo),
    forall (LOSP : lo + 16384 <= bv_unsigned sp),
    forall (SPAB : bv_unsigned sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : bv_unsigned sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : bv_unsigned ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (PV8 : pv mod 8 = 0),
    forall (PV0 : 0 < pv),
    forall (PLC : (∃ b : block, In b (LB ++ LBL) ∧ blk_addr b <= pv ∧ pv + 112 <= blk_addr b + blk_size b) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab),
    forall (PVAB : pv + 112 <= ab),
    forall (PVB : pv + 112 <= ATOP ∧ (pv + 112 <= AddrU.img_lo ∨ AddrU.img_hi <= pv) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab ∧ ab <= 2 ^ 47 ∧ AddrU.img_hi <= pv ∧ ATOP <= pv),
    forall (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]),
    forall (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64]),
    forall (K0 : rw_cells psegs m pv [C8 z64]),
    forall (K8 : rw_cells psegs m (pv + 8) [C4 z64]),
    forall (K12 : rw_cells psegs m (pv + 12) [CB 4 (zb 4)]),
    forall (K16 : rw_cells psegs m (pv + 16) [C8 z64]),
    forall (K24 : rw_cells psegs m (pv + 24) [C8 z64]),
    forall (K32 : rw_cells psegs m (pv + 32) [C4 z64]),
    forall (K36 : rw_cells psegs m (pv + 36) [CB 4 (zb 4)]),
    forall (K40 : rw_cells psegs m (pv + 40) [C8 z64]),
    forall (K56 : rw_cells psegs m (pv + 56) [C8 z64]),
    forall (K88 : rw_cells psegs m (pv + 88) [C4 z64]),
    forall (K92 : rw_cells psegs m (pv + 92) [CB 4 (zb 4)]),
    forall (K96 : rw_cells psegs m (pv + 96) [C8 z64]),
    forall (K104 : rw_cells psegs m (pv + 104) [C8 z64]),
    forall (ERRh : rw_cells psegs m RERRNO [C4 errv]),
    forall (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0),
    forall (WM : wmono psegs m m0),
    forall (ST : stk psegs m0 lo (bv_unsigned sp + -32)),
    forall (junk : list byte),
    forall (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64]),
    forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32),
    forall (ERR0 : rw_cells psegs m0 RERRNO [C4 errv]),
    forall (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)]),
    forall (HP0 : RHEAP st (LB ++ LBL) m0),
    forall (AUX0 : rauxv_ok m0 ab),
    forall (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab),
    forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
    let ist1 : inflate_state := init_st (λ _ : Z, 0) (Z.to_N (d_alloc_n d)) in
    forall (q1 : bptr),
    forall (pst3 : PState),
    forall (ms3 : machine_state),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    forall (FR' : bvmap 5 word),
    forall (fc' : bv 32),
    forall (m3 : mem),
    forall (errv3 : word),
    forall (A1 : Z),
    forall (FRM3 : frm0 fc'),
    forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3),
    forall (SO3 : ps_so pst3 = ps_so st),
    forall (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
    forall (body1 : list byte),
    forall (S : Z),
    forall (ES : S = A1 + 32),
    forall (BODY1 : rw_cells psegs m3 S [CB (7176%nat) body1]),
    forall (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d)),
    forall (MI3 : mem_inv psegs m3),
    forall (ST3 : stk psegs m3 lo (bv_unsigned sp - 32)),
    forall (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3]),
    forall (AUX3 : rauxv_ok m3 ab),
    forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3),
    forall (RA1 : 0 < A1),
    forall (RA2 : A1 mod 16 = 0),
    forall (RA3 : 0 <= 32 + 1 * 7176),
    forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
    forall (RA5 : A1 + (32 + 1 * 7176) <= AddrU.img_lo ∨ AddrU.img_hi <= A1),
    forall (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3])),
    forall (PVS : pv + 112 <= S ∨ S + 7176 <= pv),
    forall (ARB : hide ((pv + 112 <= S ∨ S + 7176 <= pv) ∧ (pv + 112 <= ATOP ∧ (pv + 112 <= AddrU.img_lo ∨ AddrU.img_hi <= pv) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab ∧ ab <= 2 ^ 47 ∧ AddrU.img_hi <= pv ∧ ATOP <= pv) ∧ S = A1 + 32 ∧ 0 < A1 ∧ A1 + (32 + 1 * 7176) <= ATOP ∧ (A1 + (32 + 1 * 7176) <= AddrU.img_lo ∨ AddrU.img_hi <= A1) ∧ ATOP <= lo ∧ lo + 16384 <= bv_unsigned sp ∧ 140735332483072 <= ATOP ∧ 0 < pv)),
    forall (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]),
    forall (t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m : word),
    forall (m5 m6 : mem),
    forall (MI5 : mem_inv psegs m6),
    forall (ST5 : stk psegs m6 lo (bv_unsigned sp - 32)),
    forall (ZZA5 : rw_cells psegs m6 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (MU5h : hide (munch [(S, S + 7176)] m3 m5)),
    forall (WM5h : hide (wmono psegs m3 m5)),
    forall (LZ : length (zb (7176%nat)) = 7176%nat),
    forall (ZBh : hide (rw_cells psegs m5 S [CB (7176%nat) (zb (7176%nat))])),
    forall (MU6 : munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); (S + 16, S + 24); (S + 64, S + 72)] m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (Z56m : rw_cells psegs m6 (pv + 56) [C8 (Z_to_bv 64 S)]),
    forall (C0 : rw_cells psegs m6 S [C8 (Z_to_bv 64 pv)]),
    forall (CM : rw_cells psegs m6 (S + 8) [C4 (Z_to_bv 64 16180)]),
    forall (C16 : rw_cells psegs m6 (S + 16) [C8 (Z_to_bv 64 21474836485)]),
    forall (C64 : rw_cells psegs m6 (S + 64) [C8 (Z_to_bv 64 64424509455)]),
    forall (Q12 : rw_cells psegs m6 (S + 12) [C4 z64]),
    forall (Q24 : rw_cells psegs m6 (S + 24) [C8 z64]),
    forall (Q32 : rw_cells psegs m6 (S + 32) [C4 z64]),
    forall (Q48 : rw_cells psegs m6 (S + 48) [C8 z64]),
    forall (Q56 : rw_cells psegs m6 (S + 56) [C8 z64]),
    forall (Q72 : rw_cells psegs m6 (S + 72) [C8 z64]),
    forall (Q80 : rw_cells psegs m6 (S + 80) [C4 z64]),
    forall (Q96 : rw_cells psegs m6 (S + 96) [C8 z64]),
    forall (Q104 : rw_cells psegs m6 (S + 104) [C4 z64]),
    forall (Q120 : rw_cells psegs m6 (S + 120) [C8 z64]),
    forall (Q128 : rw_cells psegs m6 (S + 128) [C8 z64]),
    forall (Q160 : rw_cells psegs m6 (S + 160) [C8 z64]),
    forall (Q7160 : rw_cells psegs m6 (S + 7160) [C8 z64]),
    forall (C88 : rw_cells psegs m6 (S + 88) [C8 z64]),
    forall (Z16m : rw_cells psegs m6 (pv + 16) [C8 z64]),
    forall (Z40m : rw_cells psegs m6 (pv + 40) [C8 z64]),
    forall (Z48m : rw_cells psegs m6 (pv + 48) [C8 z64]),
    forall (Z88m : rw_cells psegs m6 (pv + 88) [C4 z64]),
    forall (Z96m : rw_cells psegs m6 (pv + 96) [C8 z64]),
    forall (ZZF5 : rw_cells psegs m6 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]),
    forall (FR5 : rw_cells psegs m6 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (C16a : rw_cells psegs m6 (S + 16) [C4 (Z_to_bv 64 5)]),
    forall (C16b : rw_cells psegs m6 (S + 20) [C4 (Z_to_bv 64 5)]),
    forall (C64a : rw_cells psegs m6 (S + 64) [C4 (Z_to_bv 64 15)]),
    forall (C64b : rw_cells psegs m6 (S + 68) [C4 (Z_to_bv 64 15)]),
    forall (SPZ : bv_unsigned sp + -32 = bv_unsigned sp - 32),
    forall (m7 : mem),
    forall (z11 z12 z13 z14 z15 : word),
    forall (MU7 : munch ((bv_unsigned sp + -32 - 32, bv_unsigned sp + -32) :: (S + 68, S + 72) :: H_reset2U.ir_body_W pv S) m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (MI7 : mem_inv psegs m7),
    forall (N68 : rw_cells psegs m7 (S + 68) [C4 (Z_to_bv 64 15)]),
    forall (NEW7 : H_ir2RunU.ir_new pv S m7 5 z64),
    forall (ST7 : stk psegs m7 lo (bv_unsigned sp)),
    ∃ (t0'0 t1'0 t2'0 a1 a2 a0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6m) TEmpty) (Some z15) TEmpty) (Some t2m) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some z11) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7m) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0m) (TNode (TNode TEmpty (Some s5) TEmpty) (Some z64) (TNode TEmpty (Some t4m) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6m) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some z12) (TNode TEmpty (Some t3m) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1m) (TNode (TNode TEmpty (Some s6) TEmpty) (Some z14) (TNode TEmpty (Some t5m) TEmpty))))) FR' (ret_pc ra) fc' None m7 (seg_rom psegs) = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc (zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) ∧ frm0 fc'0 ∧ sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}) = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}))) ∧ d_alloc_n d <= d_alloc_n (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |})) <= d_alloc_n d + ZI_TICKS ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}))) ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP pst3 (LB ++ NL ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |})) ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' ∧ - (2147483648) <= zr_rc (zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK) < 2147483648 ∧ zr_rc (zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK) = Z_OK ∧ Permutation.Permutation (map fst nb) (inf_blks ist1) ∧ ZiRepU.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm (zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) ist1 ∧ is_head ist1 = 0.
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM ST junk Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 ist1 q1 pst3 ms3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS ARB ZZA3 ZZF3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m6 MI5 ST5 ZZA5 MU5h WM5h LZ ZBh MU6 WM6 Z56m C0 CM C16 C64 Q12 Q24 Q32 Q48 Q56 Q72 Q80 Q96 Q104 Q120 Q128 Q160 Q7160 C88 Z16m Z40m Z48m Z88m Z96m ZZF5 FR5 C16a C16b C64a C64b SPZ m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 N68 NEW7 ST7.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
        (* ---- the post ---- *)
        unfold hide in ZBh, ERR3h, MU5h, WM5h. unfold RERRNO in ERR3h.
        assert (EI : ist1 = init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) by reflexivity.
        set (L1 := (q1, A1, req_fa 1 7176) : block).
        destruct NEW7 as (N8 & N16 & N24 & N32 & N48 & N56 & N72 & N80 & N96 & N104 & N120 & N128 & N160 & N7160
                          & P16 & P40 & P48 & P88 & P96).
        (* the three steps since the hook (the memset, the init stores, inflateReset) as ONE write set *)
        assert (MU37 : munch [(bv_unsigned sp - 64, bv_unsigned sp - 32); (pv + 16, pv + 24); (pv + 40, pv + 64); (pv + 88, pv + 92);
                              (pv + 96, pv + 104); (S, S + 7176)] m3 m7).
        { eapply munch_trans; [eapply H_ir2RunU.munch_sub; [| exact MU5h]; intros x H; cbn [outside] in H |- *; lia|].
          eapply munch_trans; [eapply H_ir2RunU.munch_sub; [| exact MU6]; intros x H; cbn [outside] in H |- *; lia|].
          eapply H_ir2RunU.munch_sub; [| exact MU7]. intros x H. unfold H_reset2U.ir_body_W. cbn [outside] in H |- *. lia. }
        assert (WM37 : wmono psegs m3 m7) by (eapply wmono_trans; [exact WM5h| eapply wmono_trans; [exact WM6| exact WM7]]).
        (* the write set lies in the grown heap's client blocks (or the frame below sp) *)
        assert (WK37 : Forall (rclient_write_ok (L1 :: LB ++ LBL))
                         [(bv_unsigned sp - 64, bv_unsigned sp - 32); (pv + 16, pv + 24); (pv + 40, pv + 64); (pv + 88, pv + 92);
                          (pv + 96, pv + 104); (S, S + 7176)]).
        { constructor; [left; cbn [fst]; clear - ATL LOSP; lia|].
          do 4 (constructor; [plc PLC|]).
          constructor; [right; right; exists L1; split; [left; reflexivity| unfold L1, req_fa; cbn [blk_addr blk_size fst snd]; clear - ES; lia]|].
          constructor. }
        assert (HP7 : RHEAP pst3 (L1 :: LB ++ LBL) m7) by (eapply DU.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU37| exact WM37| exact WK37]).
        assert (AUX7 : rauxv_ok m7 ab).
        { eapply rauxv_ok_frame; [exact AUX3| exact MU37| exact WM37|]. unfold RAUXV_CELL.
          repeat (constructor; [cbn [fst snd]; clear - PVAB PVB ES RA1 RA4 RA5 ATL LOSP SPAB AL; lia|]). constructor. }
        assert (ERR7 : rw_cells psegs m7 RERRNO [C4 errv3]) by (unfold RERRNO; tr37 ERR3h MU37 WM37 ARB).
        assert (AEF7 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m7 (dd_tick d)).
        { destruct AEF3 as (E1 & E2 & E3 & (rst & RL3 & E4)). unfold PAEF_BLOCK, PAEF_EXT in *.
          split; [tr37 E1 MU37 WM37 ARB|]. split; [tr37 E2 MU37 WM37 ARB|]. split; [tr37 E3 MU37 WM37 ARB|].
          exists rst. split; [exact RL3|].
          (*           speed (    ): the 4096-byte extension cell's size stated once, not recomputed by simpl_sizes *)
          match type of E4 with rw_cells _ _ _ ?cs => assert (SZ4 : Z.of_nat (cells_size cs) = 4096) by reflexivity end.
          eapply rw_cells_transport; [exact E4| exact MU37| exact WM37|].
          cbn [disjoint_from]. rewrite !SZ4. clear - ARB. unfold hide in ARB. lia. }
        (* the client addresses the run keeps: off the z_stream, the fresh block and the frames *)
        assert (CLI : forall a, rclient_addr (LB ++ LBL) (bv_unsigned sp) a -> ~ ziiX pv a ->
                        ~ (pv <= a < pv + 112) /\ ~ (A1 <= a < A1 + 7208) /\ ~ (bv_unsigned sp - 80 <= a < bv_unsigned sp)).
        { intros a HC HX. split; [intros H; apply HX; left; exact H|]. split.
          - pose proof (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 (req_fa 1 7176) (bv_unsigned sp) a HP3 HC ltac:(clear - ATL LOSP; lia)) as NF.
            unfold req_fa, HookU.HOOK_HDR in NF. clear - NF. lia.
          - destruct HC as [H|[(H & _)|(b & Hb & Hr)]]; [clear - H; lia| clear - H AL ATL LOSP; lia|].
            pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _).
            clear - Hr R4 ATL LOSP. lia. }
        assert (RP7 : rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m3 m7).
        { eapply rpres_of_munch'; [exact MU37| exact WM37|]. intros a Ha HC HX. destruct (CLI a HC HX) as (NA1 & NA2 & NA3).
          cbn [outside]. clear - NA1 NA2 NA3 ES. repeat split; try exact I; lia. }
        (* the z_stream's cells at m7 *)
        assert (OPQ7 : rw_cells psegs m7 (pv + 80) [C8 (Z_to_bv 64 0)]).
        { assert (C : rw_cells psegs m3 (pv + 80) [C8 (Z_to_bv 64 0)]) by zs_over_hook ZOP RP3 PLC. tr37 C MU37 WM37 ARB. }
        assert (Y0 : rw_cells psegs m7 pv [C8 (Z_to_bv 64 0)]) by zs_m7 K0 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y8 : rw_cells psegs m7 (pv + 8) [C4 (Z_to_bv 64 0)]) by zs_m7 K8 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y24 : rw_cells psegs m7 (pv + 24) [C8 (Z_to_bv 64 0)]) by zs_m7 K24 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y32 : rw_cells psegs m7 (pv + 32) [C4 (Z_to_bv 64 0)]) by zs_m7 K32 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y104 : rw_cells psegs m7 (pv + 104) [C8 (Z_to_bv 64 0)]) by zs_m7 K104 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y56 : rw_cells psegs m7 (pv + 56) [C8 (Z_to_bv 64 S)]) by tr7 Z56m MU7 WM7 ARB.
        assert (Y64 : rw_cells psegs m7 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]) by tr37 ZZA3 MU37 WM37 ARB.
        assert (Y72 : rw_cells psegs m7 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]) by tr37 ZZF3 MU37 WM37 ARB.
        (* isk_wr r7 (pc-inflate): the z_stream's 112 bytes are writable at m7, piece by piece (the padding at 12 / 36 / 92
           carried as the other fresh cells are) *)
        assert (WZ7 : wr_at psegs m7 pv 112).
        { assert (Y12 : rw_cells psegs m7 (pv + 12) [CB 4 (zb 4)]) by zs_m7 K12 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          assert (Y36 : rw_cells psegs m7 (pv + 36) [CB 4 (zb 4)]) by zs_m7 K36 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          assert (Y92 : rw_cells psegs m7 (pv + 92) [CB 4 (zb 4)]) by zs_m7 K92 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          apply ZiRepU.wr_at_strm_parts;
            [exact (proj2 Y0)| exact (proj2 Y8)| exact (proj2 Y12)| exact (proj2 P16)| exact (proj2 Y24)| exact (proj2 Y32)
            | exact (proj2 Y36)| exact (proj2 P40)| exact (proj2 P48)| exact (proj2 Y56)| exact (proj2 Y64)| exact (proj2 Y72)
            | exact (proj2 OPQ7)| exact (proj2 P88)| exact (proj2 Y92)| exact (proj2 P96)| exact (proj2 Y104)]. }
        (* the state struct at m7: the init stores' cells, inflateReset's, and the memset's zeros elsewhere *)
        assert (AG : forall x, S + 36 <= x < S + 48 \/ S + 84 <= x < S + 96 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
                             \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m7 (wa x) = m5 (wa x)).
        { intros x Hx. assert (X0 : 0 <= x < 2^64) by (clear - Hx ES RA1 RA4 AH; lia).
          transitivity (m6 (wa x)).
          - apply MU7. rewrite wa_unsigned by (clear - X0; lia). unfold H_reset2U.ir_body_W. cbn [outside].
            clear - Hx PVS ES RA4 ATL LOSP. repeat split; try exact I; lia.
          - apply MU6. rewrite wa_unsigned by (clear - X0; lia). cbn [outside].
            clear - Hx PVS ES. repeat split; try exact I; lia. }
        assert (C0' : rw_cells psegs m7 S [C8 (Z_to_bv 64 pv)]) by tr7 C0 MU7 WM7 ARB.
        assert (N20 : rw_cells psegs m7 (S + 20) [C4 (Z_to_bv 64 5)]) by tr7 C16b MU7 WM7 ARB.
        assert (N64 : rw_cells psegs m7 (S + 64) [C4 (Z_to_bv 64 15)]) by tr7 C64a MU7 WM7 ARB.
        destruct (init_rep m5 m7 S pv (Z.to_N (d_alloc_n d)) ZBh AG
                    ltac:(clear - ES RA1; lia) ltac:(clear - ES RA4 AH; lia) ltac:(clear - PV0 PVB AH; lia)
                    C0' N8 N16 N20 N24 N32 N48 N56 N64 N68 N72 N80 N96 N104 N120 N128 N160 N7160) as (IS1 & IS2 & IS3).
        assert (WA5 : wr_at psegs m5 S 7176).
        { eapply rw_cells_wr_at; [exact ZBh|]. change (Z.of_nat (cells_size [CB 7176 (zb 7176)])) with 7176. lia. }
        (* the post, conjunct by conjunct *)
        do 16 eexists. exists m7, errv3, [(Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state))], [L1].
        split; [reflexivity|]. split; [exact FRM3|].
        split; [rewrite d_alloc_n_sd; reflexivity|].
        split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by (clear - AN0 AN1; lia); unfold ZI_TICKS; clear - AN0 AN1; lia|].
        split.
        { intros b0 Hb. cbn [map fst In] in Hb. destruct Hb as [<-|[]]. rewrite d_alloc_n_sd. cbn [zg_tick].
          rewrite m32_small by (clear - AN0 AN1; lia). rewrite Z2N.id by (clear - AN0; lia). clear - AN0 AN1. lia. }
        split; [cbn [map fst]; constructor; [intros []| constructor]|].
        split; [unfold L1; cbn; repeat split|].
        split; [eapply DU.RMalloc_iface.RHEAP_perm; [exact HP7| cbn [app]; apply Permutation.Permutation_middle]|].
        split; [exact SO3|].
        split; [unfold dd_tick in AEF7; exact AEF7|].
        split; [exact MI7|]. split; [exact ST7|]. split; [exact ERR7|]. split; [exact AUX7|].
        split.
        { eapply rpres_trans; [eapply rpres_trans|].
          - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| clear - AL ATL; lia].
            constructor; [right; cbn [fst snd]; clear - LOSP; split; lia|
                          constructor; [left; cbn [fst snd]; intros a Ha; unfold ziiX, ZSTRM_SIZE'; left; clear - Ha; lia| constructor]].
          - eapply rpres_weaken; [exact RP3| clear - LOSP; lia| auto| intros a Ha; right; exact Ha].
          - exact RP7. }
        cbn [zr_rc zr_strm zret0].
        split; [unfold Z_OK; clear - AN0; lia|]. split; [reflexivity|].
        rewrite EI.
        split; [unfold inf_blks; rewrite init_st_self, init_st_wblk; cbn [map fst oblk]; apply Permutation.Permutation_refl|].
        split; [| apply init_st_head].
        unfold ZiRepU.srep_inf, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x, ZiRepU.srep_inf_x_hz.
        (* the twin is the model's own state: zlib 1.4 zeroes the grant, so neither reads its bytes *)
        exists (init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))). split; [split; [apply seq_init| reflexivity]|].
        exists S, 0, 0. unfold ZiRepU.srep_inf_at, ZiRepU.srep_inf_at_hz.
        split.
        { unfold ZRepU.zsrep, ZRepU.zsrep_hz. cbn [zs_total_in zs_total_out zs_data_type zs_adler zs_msg].
          split; [exact Y56|]. split; [exact Y64|]. split; [exact Y72|]. split; [exact OPQ7|].
          split; [exact P16|]. split; [exact P40|]. split; [exact P88|]. split; [exact P96|].
          split; [exists 0; split; [reflexivity| exact P48]|].
          split; [exists (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0);
                  split; [rewrite Z.add_0_r; exact Y0| split; [exact Y8| split; [exact Y24| split; [exact Y32| exact Y104]]]]|].
          clear - PV0 PV8 PVB AH. repeat match goal with |- _ /\ _ => split end; lia. }
        split; [rewrite init_st_head; exact eq_refl|].
        split; [exact IS1|]. split; [exact IS2|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [exact IS3|].
        split.
        { unfold ZiRepU.isk_blocks, ZiRepU.isk_blocks_hz. rewrite init_st_self, init_st_wblk. split; [| exact eq_refl].
          unfold ZRepU.grant_at, ZRepU.grant_at_hz. exists L1. split; [cbn [bmap app]; rewrite N.eqb_refl; reflexivity|].
          unfold L1, ZiRepU.IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR, req_fa. cbn [blk_addr blk_size fst snd]. clear - ES. lia. }
        split.
        { unfold ZiRepU.isk_wr. split; [| split; [intros H; exfalso; apply H; reflexivity| exact WZ7]].
          unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE.
          eapply wr_at_transport; [eapply wr_at_transport; [exact WA5| exact WM6]| exact WM7]. }
        split; [unfold ZiRepU.isk_apart, ZiRepU.IS_SIZE, ISLayout.isl_SIZE; split; [exact PVS| intros H; exfalso; apply H; reflexivity]|].
        unfold ZiRepU.isk_inv, ZiRepU.IS_SIZE, ISLayout.isl_SIZE. rewrite init_st_wblk, init_st_wsize.
        split; [clear - ES RA2; lia|].
        split; [clear - ES RA1 RA5; lia|].
        split; [clear - ES RA4 AH; lia|].
        split; [split; intros _; reflexivity|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [left; reflexivity|].
        split; intros H; exfalso; apply H; reflexivity.
  Qed.

  (**           speed (     step 4): the suffix of init__U2 from its STOR seam, a Section lemma of its own (own Qed) *)
  Lemma init__U2_stor :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv : Z),
    forall (errv : word),
    forall (HP : RHEAP st (LB ++ LBL) m),
    forall (LBL0 : lbl_rel (d_blocks d) LBL),
    forall (m0 : mem),
    forall (AR : rw_cells psegs m0 PAEF_BLOCK [C1 (Z_to_bv 8 1)]),
    forall (NC : rw_cells psegs m0 (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
    forall (EL : rw_cells psegs m0 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
    forall (rest : list byte),
    forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
    forall (EXT : rw_cells psegs m0 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegs m0),
    forall (ATL : ATOP <= lo),
    forall (LOSP : lo + 16384 <= bv_unsigned sp),
    forall (SPAB : bv_unsigned sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : bv_unsigned sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : bv_unsigned ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (PV8 : pv mod 8 = 0),
    forall (PV0 : 0 < pv),
    forall (PLC : (∃ b : block, In b (LB ++ LBL) ∧ blk_addr b <= pv ∧ pv + 112 <= blk_addr b + blk_size b) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab),
    forall (PVAB : pv + 112 <= ab),
    forall (PVB : pv + 112 <= ATOP ∧ (pv + 112 <= AddrU.img_lo ∨ AddrU.img_hi <= pv) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab ∧ ab <= 2 ^ 47 ∧ AddrU.img_hi <= pv ∧ ATOP <= pv),
    forall (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]),
    forall (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64]),
    forall (K0 : rw_cells psegs m pv [C8 z64]),
    forall (K8 : rw_cells psegs m (pv + 8) [C4 z64]),
    forall (K12 : rw_cells psegs m (pv + 12) [CB 4 (zb 4)]),
    forall (K16 : rw_cells psegs m (pv + 16) [C8 z64]),
    forall (K24 : rw_cells psegs m (pv + 24) [C8 z64]),
    forall (K32 : rw_cells psegs m (pv + 32) [C4 z64]),
    forall (K36 : rw_cells psegs m (pv + 36) [CB 4 (zb 4)]),
    forall (K40 : rw_cells psegs m (pv + 40) [C8 z64]),
    forall (K56 : rw_cells psegs m (pv + 56) [C8 z64]),
    forall (K88 : rw_cells psegs m (pv + 88) [C4 z64]),
    forall (K92 : rw_cells psegs m (pv + 92) [CB 4 (zb 4)]),
    forall (K96 : rw_cells psegs m (pv + 96) [C8 z64]),
    forall (K104 : rw_cells psegs m (pv + 104) [C8 z64]),
    forall (ERRh : rw_cells psegs m RERRNO [C4 errv]),
    forall (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0),
    forall (WM : wmono psegs m m0),
    forall (ST : stk psegs m0 lo (bv_unsigned sp + -32)),
    forall (junk : list byte),
    forall (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64]),
    forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32),
    forall (ERR0 : rw_cells psegs m0 RERRNO [C4 errv]),
    forall (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)]),
    forall (HP0 : RHEAP st (LB ++ LBL) m0),
    forall (AUX0 : rauxv_ok m0 ab),
    forall (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab),
    forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
    let ist1 : inflate_state := init_st (λ _ : Z, 0) (Z.to_N (d_alloc_n d)) in
    forall (q1 : bptr),
    forall (pst3 : PState),
    forall (ms3 : machine_state),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    forall (FR' : bvmap 5 word),
    forall (fc' : bv 32),
    forall (m3 : mem),
    forall (errv3 : word),
    forall (A1 : Z),
    forall (FRM3 : frm0 fc'),
    forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3),
    forall (SO3 : ps_so pst3 = ps_so st),
    forall (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
    forall (body1 : list byte),
    forall (S : Z),
    forall (ES : S = A1 + 32),
    forall (BODY1 : rw_cells psegs m3 S [CB (7176%nat) body1]),
    forall (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d)),
    forall (MI3 : mem_inv psegs m3),
    forall (ST3 : stk psegs m3 lo (bv_unsigned sp - 32)),
    forall (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3]),
    forall (AUX3 : rauxv_ok m3 ab),
    forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3),
    forall (RA1 : 0 < A1),
    forall (RA2 : A1 mod 16 = 0),
    forall (RA3 : 0 <= 32 + 1 * 7176),
    forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
    forall (RA5 : A1 + (32 + 1 * 7176) <= AddrU.img_lo ∨ AddrU.img_hi <= A1),
    forall (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3])),
    forall (PVS : pv + 112 <= S ∨ S + 7176 <= pv),
    forall (ARB : hide ((pv + 112 <= S ∨ S + 7176 <= pv) ∧ (pv + 112 <= ATOP ∧ (pv + 112 <= AddrU.img_lo ∨ AddrU.img_hi <= pv) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab ∧ ab <= 2 ^ 47 ∧ AddrU.img_hi <= pv ∧ ATOP <= pv) ∧ S = A1 + 32 ∧ 0 < A1 ∧ A1 + (32 + 1 * 7176) <= ATOP ∧ (A1 + (32 + 1 * 7176) <= AddrU.img_lo ∨ AddrU.img_hi <= A1) ∧ ATOP <= lo ∧ lo + 16384 <= bv_unsigned sp ∧ 140735332483072 <= ATOP ∧ 0 < pv)),
    forall (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]),
    forall (t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m : word),
    forall (m5 : mem),
    forall (MI5 : mem_inv psegs m5),
    forall (ST5 : stk psegs m5 lo (bv_unsigned sp - 32)),
    forall (Z56m : rw_cells psegs m5 (pv + 56) [C8 z64]),
    forall (ZZA5 : rw_cells psegs m5 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (MU5h : hide (munch [(S, S + 7176)] m3 m5)),
    forall (WM5h : hide (wmono psegs m3 m5)),
    forall (LZ : length (zb (7176%nat)) = 7176%nat),
    forall (ZBh : hide (rw_cells psegs m5 S [CB (7176%nat) (zb (7176%nat))])),
    forall (C0 : rw_cells psegs m5 S [C8 z64]),
    forall (CM : rw_cells psegs m5 (S + 8) [C4 z64]),
    forall (C16 : rw_cells psegs m5 (S + 16) [C8 z64]),
    forall (C64 : rw_cells psegs m5 (S + 64) [C8 z64]),
    forall (MU6 : munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); (S + 16, S + 24); (S + 64, S + 72)] m5 m5),
    forall (WM6 : wmono psegs m5 m5),
    forall (UNT : hide (rw_cells psegs m5 (S + 12) [C4 z64] ∧ rw_cells psegs m5 (S + 24) [C8 z64] ∧ rw_cells psegs m5 (S + 32) [C4 z64] ∧ rw_cells psegs m5 (S + 48) [C8 z64] ∧ rw_cells psegs m5 (S + 56) [C8 z64] ∧ rw_cells psegs m5 (S + 72) [C8 z64] ∧ rw_cells psegs m5 (S + 80) [C4 z64] ∧ rw_cells psegs m5 (S + 96) [C8 z64] ∧ rw_cells psegs m5 (S + 104) [C4 z64] ∧ rw_cells psegs m5 (S + 120) [C8 z64] ∧ rw_cells psegs m5 (S + 128) [C8 z64] ∧ rw_cells psegs m5 (S + 160) [C8 z64] ∧ rw_cells psegs m5 (S + 7160) [C8 z64] ∧ rw_cells psegs m5 (S + 88) [C8 z64] ∧ rw_cells psegs m5 (pv + 16) [C8 z64] ∧ rw_cells psegs m5 (pv + 40) [C8 z64] ∧ rw_cells psegs m5 (pv + 48) [C8 z64] ∧ rw_cells psegs m5 (pv + 88) [C4 z64] ∧ rw_cells psegs m5 (pv + 96) [C8 z64] ∧ rw_cells psegs m5 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))] ∧ rw_cells psegs m5 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])),
    evt psegs (λ ms' : machine_state, implM psegs (match (Some q1, d).1 with | Some p => modify (λ d0 : DS, sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (λ (pr : () * DS) (s' : PState) (ms'0 : machine_state), implM psegs ((modify (λ d0 : DS, sd_alloc_n d0 (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}));;; ret (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) pr.2) s' (λ (r : option inflate_state * ZRet * DS) (st' : PState) (ms'1 : machine_state), let '(os, zr, d') := r in ∃ (t0'0 t1'0 t2'0 a1 a2 a0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) ∧ frm0 fc'0 ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' ∧ - (2147483648) <= zr_rc zr < 2147483648 ∧ match os with | Some ist => zr_rc zr = Z_OK ∧ Permutation.Permutation (map fst nb) (inf_blks ist) ∧ ZiRepU.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist ∧ is_head ist = 0 | None => zr_rc zr ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rw_cells psegs m' pv fresh_zstream_cells' ∧ ∃ ma : Z, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma ∧ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms'0) ms') (MS (mkR (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m (Z_to_bv 64 S) (Z_to_bv 64 7176) (Z_to_bv 64 S) a1m a2m a3m a4m a5m a6m a7m (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FR' (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x80)%Z))) fc' None m5 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM ST junk Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 ist1 q1 pst3 ms3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS ARB ZZA3 ZZF3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MI5 ST5 Z56m ZZA5 MU5h WM5h LZ ZBh C0 CM C16 C64 MU6 WM6 UNT.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
      (* and a0,s0,7 ; sd s0,56(s2) ; bnez a0 (UBSan: the state is 8-aligned) *)
      zstep. zstep. zstep.
      first [br_f_by BA2 ltac:(apply BA2; apply land7_mod8; clear - ES RA1 RA2 RA3 RA4 RA5; lia); try clear BA2 | idtac].
      (* mv a1,s2 ; ld a0,64(s2) ; lui ; add ; sd s2,0(s0) ; sw a2,8(s0) ; beqz a0 (zalloc is set: the inlined
         inflateStateCheck passes) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. bf B8.
      (* li a0,5 ; li a2,15 ; sll ; sll ; add ; add ; sd a0,16(s0) (wrap, reqwrap := 5) ; sd a2,64(s0) (reqbits,
         wbits := 15) ; mv a0,a1 ; jal inflateReset *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      match type of MU6 with munch _ _ ?mm => rename mm into m6 end.
      (*           speed: the hidden cells, back at m6 under their names (one munch, clear-before-lia) *)
      unfold hide in UNT.
      destruct UNT as (Q12 & Q24 & Q32 & Q48 & Q56 & Q72 & Q80 & Q96 & Q104 & Q120 & Q128 & Q160 & Q7160 & C88 & Z16m & Z40m
                       & Z48m & Z88m & Z96m & ZZF5 & FR5).
      mv6 Q12 MU6 WM6 ARB. mv6 Q24 MU6 WM6 ARB. mv6 Q32 MU6 WM6 ARB. mv6 Q48 MU6 WM6 ARB. mv6 Q56 MU6 WM6 ARB.
      mv6 Q72 MU6 WM6 ARB. mv6 Q80 MU6 WM6 ARB. mv6 Q96 MU6 WM6 ARB. mv6 Q104 MU6 WM6 ARB. mv6 Q120 MU6 WM6 ARB.
      mv6 Q128 MU6 WM6 ARB. mv6 Q160 MU6 WM6 ARB. mv6 Q7160 MU6 WM6 ARB. mv6 C88 MU6 WM6 ARB. mv6 Z16m MU6 WM6 ARB.
      mv6 Z40m MU6 WM6 ARB. mv6 Z48m MU6 WM6 ARB. mv6 Z88m MU6 WM6 ARB. mv6 Z96m MU6 WM6 ARB. mv6 ZZF5 MU6 WM6 ARB.
      mv6 FR5 MU6 WM6 ARB.
      (* the two 8-byte stores as their int halves *)
      first [ match type of C16 with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] => pose proof (ZiResetU.rw_cells_split8 _ _ v C16) as H16 end
            | match type of C16 with ?T => idtac "INIT-C16" T end; fail ].
      apply rw_cells_cons2 in H16. destruct H16 as (C16a & C16b).
      cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in C16b. replace (S + 16 + 4) with (S + 20) in C16b by lia.
      apply (c4_low _ _ _ 5) in C16a; [| reflexivity]. apply (c4_low _ _ _ 5) in C16b; [| reflexivity].
      first [ match type of C64 with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] => pose proof (ZiResetU.rw_cells_split8 _ _ v C64) as H64 end
            | match type of C64 with ?T => idtac "INIT-C64" T end; fail ].
      apply rw_cells_cons2 in H64. destruct H64 as (C64a & C64b).
      cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in C64b. replace (S + 64 + 4) with (S + 68) in C64b by lia.
      apply (c4_low _ _ _ 15) in C64a; [| reflexivity]. apply (c4_low _ _ _ 15) in C64b; [| reflexivity].
      (* inflateReset:        's run re-cut on the 1.4 code (H_ir2RunU.ir_run_keep): reqbits = wbits, nothing freed *)
      assert (SPZ : bv_unsigned sp + -32 = bv_unsigned sp - 32) by lia.
      eapply (H_ir2RunU.ir_run_keep FR' fc' (bv_unsigned sp + -32) lo pv S
                ltac:(clear - LOSP; lia) ltac:(clear - SPAB AB; lia) ltac:(clear - PV0 PV8 PVB AH; lia)
                ltac:(clear - ES RA1 RA2 RA4 AH; lia) ltac:(clear - PVB ATL; lia) ltac:(clear - ES RA4 ATL; lia)
                ltac:(clear - AL ATL; lia) ltac:(clear - ES RA5; lia) ltac:(clear - PVB; lia) PVS)
        with (W := 0) (rb := 15) (wbits := 15) (rqw := 5) (za := (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z))) (zf := (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z))) (mode := 16180)
             (p96 := Z_to_bv 64 0).
      + unfold H_reset2U.ir2_pre. rewrite SPZ.
        split; [exact ST5|]. split; [exact MI5|]. split; [exact Z56m|]. split; [exact ZZA5|]. split; [exact ZZF5|].
        split; [apply (proj2 (rw_cells_cons2 _ _ _ _ _)); split; [exact C0| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; exact CM]|].
        lia.
      + exact C16b.
      + exact C64a.
      + exact C64b.
      + exact C88.
      + lia.
      + lia.
      + lia.
      + lia.
      + intros (NE & _). apply NE. reflexivity.
      + exists (Z_to_bv 64 5). exact C16a.
      + unfold H_ir2RunU.ir_old.
        split.
        { apply (cells8_c8 _ _ [C4 (Z_to_bv 64 16180); C4 (Z_to_bv 64 0)]); [| reflexivity].
          apply (proj2 (rw_cells_cons2 _ _ _ _ _)). split; [exact CM|].
          cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]. replace (S + 8 + 4) with (S + 12) by lia. exact Q12. }
        split; [eexists; exact Q24|]. split; [eexists; exact Q32|]. split; [eexists; exact Q48|].
        split; [eexists; exact Q56|]. split; [eexists; exact Q72|]. split; [eexists; exact Q80|].
        split; [eexists; exact Q96|]. split; [eexists; exact Q104|]. split; [eexists; exact Q120|].
        split; [eexists; exact Q128|]. split; [eexists; exact Q160|]. split; [eexists; exact Q7160|].
        split; [eexists; exact Z16m|]. split; [eexists; exact Z40m|]. split; [eexists; exact Z48m|].
        split; [eexists; exact Z88m| exact Z96m].
      + intros m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 ST7 N68 NEW7.
        match type of FR5 with rw_cells _ _ ?A ?cs => assert (FR7 : rw_cells psegs m7 A cs) by tr7 FR5 MU7 WM7 ARB end.
        apply implM_prefix'.
        replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0xd0)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0xd0)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        (* beqz a0 (taken) ; li a3,0 ; mv a0,a3 ; ld ra / s0 / s1 / s2 ; addi sp ; ret *)
        zstep. bt B9. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR7 ST7 (bv_unsigned sp). zstep. zstep.
        apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done.
        exact (init__U2_post d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM ST junk Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 q1 pst3 ms3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS ARB ZZA3 ZZF3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m6 MI5 ST5 ZZA5 MU5h WM5h LZ ZBh MU6 WM6 Z56m C0 CM C16 C64 Q12 Q24 Q32 Q48 Q56 Q72 Q80 Q96 Q104 Q120 Q128 Q160 Q7160 C88 Z16m Z40m Z48m Z88m Z96m ZZF5 FR5 C16a C16b C64a C64b SPZ m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 N68 NEW7 ST7).
  Qed.

  (**           speed (     step 4): the suffix of init__U2 from its GRA seam, a Section lemma of its own (own Qed) *)
  Lemma init__U2_gra :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv : Z),
    forall (errv : word),
    forall (HP : RHEAP st (LB ++ LBL) m),
    forall (LBL0 : lbl_rel (d_blocks d) LBL),
    forall (m0 : mem),
    forall (AR : rw_cells psegs m0 PAEF_BLOCK [C1 (Z_to_bv 8 1)]),
    forall (NC : rw_cells psegs m0 (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
    forall (EL : rw_cells psegs m0 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
    forall (rest : list byte),
    forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
    forall (EXT : rw_cells psegs m0 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegs m0),
    forall (ATL : ATOP <= lo),
    forall (LOSP : lo + 16384 <= bv_unsigned sp),
    forall (SPAB : bv_unsigned sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : bv_unsigned sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : bv_unsigned ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (PV8 : pv mod 8 = 0),
    forall (PV0 : 0 < pv),
    forall (PLC : (∃ b : block, In b (LB ++ LBL) ∧ blk_addr b <= pv ∧ pv + 112 <= blk_addr b + blk_size b) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab),
    forall (PVAB : pv + 112 <= ab),
    forall (PVB : pv + 112 <= ATOP ∧ (pv + 112 <= AddrU.img_lo ∨ AddrU.img_hi <= pv) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab ∧ ab <= 2 ^ 47 ∧ AddrU.img_hi <= pv ∧ ATOP <= pv),
    forall (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]),
    forall (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64]),
    forall (ZKh : hide (rw_cells psegs m pv [C8 z64] ∧ rw_cells psegs m (pv + 8) [C4 z64] ∧ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] ∧ rw_cells psegs m (pv + 16) [C8 z64] ∧ rw_cells psegs m (pv + 24) [C8 z64] ∧ rw_cells psegs m (pv + 32) [C4 z64] ∧ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] ∧ rw_cells psegs m (pv + 40) [C8 z64] ∧ rw_cells psegs m (pv + 56) [C8 z64] ∧ rw_cells psegs m (pv + 88) [C4 z64] ∧ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] ∧ rw_cells psegs m (pv + 96) [C8 z64] ∧ rw_cells psegs m (pv + 104) [C8 z64])),
    forall (ERRh : rw_cells psegs m RERRNO [C4 errv]),
    forall (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0),
    forall (WM : wmono psegs m m0),
    forall (ST : stk psegs m0 lo (bv_unsigned sp + -32)),
    forall (junk : list byte),
    forall (FR0 : rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64]),
    forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32),
    forall (ERR0 : rw_cells psegs m0 RERRNO [C4 errv]),
    forall (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)]),
    forall (HP0 : RHEAP st (LB ++ LBL) m0),
    forall (AUX0 : rauxv_ok m0 ab),
    forall (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab),
    forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
    evt psegs (λ ms' : machine_state, implM psegs (match Prog.mbind (Prog.MRet (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)), {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |})) (λ p : option (Prog.blk * (Z → Z)) * zghost, match p.1 with | Some (b, _) => λ s : zghost, Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_fa G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (λ _ : Z, 0) b) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) DEF_WBITS s) (λ p1 : inflate_state * zstrm * Z * zghost, (let '(s12, z, ret) := p1.1 in if negb (ret =? Z_OK) then λ s13 : zghost, Prog.mbind (Prog.MRet ((), {| zg_tick := zg_tick s13; zg_sched32 := zg_sched32 s13; zg_cfg := zg_cfg s13; zg_log := ZF b :: zg_log s13 |})) (λ p3 : () * zghost, ZIface.sret (None, zret0 z ret) p3.2) else ZIface.sret (Some s12, zret0 z ret)) p1.2) | None => ZIface.sret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_MEM_ERROR) end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(os, zr, d') := r in ∃ (t0' t1' t2' a1 a2 a0 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a0) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' ∧ - (2147483648) <= zr_rc zr < 2147483648 ∧ match os with | Some ist => zr_rc zr = Z_OK ∧ Permutation.Permutation (map fst nb) (inf_blks ist) ∧ ZiRepU.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist ∧ is_head ist = 0 | None => zr_rc zr ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rw_cells psegs m' pv fresh_zstream_cells' ∧ ∃ ma : Z, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma ∧ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 112)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z))) fc None m0 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP ZKh ERRh MU WM ST junk FR0 Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1.
    pose proof (@ATOP_lo rc) as AL.
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
      cbn [Prog.mbind fst snd].
      rewrite ir2_init_m by reflexivity.
      cbn [Prog.mbind fst snd].
      (* inflateReset's result by reset_init, over the model's ZERO oracle (zlib 1.4's zmemzero) *)
      match goal with |- context [Inflate.inflateReset ivar_16 ?s0 ?z0] =>
        change (Inflate.inflateReset ivar_16 s0 z0)
          with (Inflate.inflateReset ivar_16 (init_pre (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) (zs_set_msg MSG_NULL zstrm0))
      end.
      rewrite reset_init.
      set (ist1 := init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))).
      cbn [negb Z.eqb Z_OK ZIface.sret].
      apply evt_done. cbn [rev app zg_log replayD].
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
      cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A1
                  & E4 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4. rewrite USP in RP3, ST3.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      (* the grant: its block, the state struct S = A1 + 32 and its 7176 junk bytes *)
      pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
      unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
      unfold HOOK_HDR in *.
      change (Z.to_nat (1 * 7176)) with 7176%nat in BODY1.
      assert (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3])) by exact ERR3.
      (* the new block lies apart from the z_stream's block (a client block of the old heap) *)
      assert (PVS : pv + 112 <= A1 + 32 \/ A1 + 32 + 7176 <= pv).
      { apply apart_of_pointwise; [lia| lia|]. intros a Ha Hb.
        apply (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 _ (bv_unsigned sp) a HP3); [| lia| unfold req_fa; lia].
        plc PLC. }
      remember (A1 + 32) as S eqn:ES.
      pose proof (@ATOP_hi rc) as AH.
      (* the placement facts, hidden: the context's other lia calls do not split their disjunctions *)
      pose proof (conj PVS (conj PVB (conj ES (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0))))))))) as ARB0.
      match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      (* the z_stream's cells the walk reads and inflateReset overwrites, at m3 *)
      assert (K56' : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K56 MU WM.
      assert (Z56 : rw_cells psegs m3 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_over_hook K56' RP3 PLC. clear K56'.
      assert (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]) by zs_over_hook ZZA RP3 PLC.
      assert (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]) by zs_over_hook ZZF RP3 PLC.
      assert (K16' : rw_cells psegs m0 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K16 MU WM.
      assert (Z16 : rw_cells psegs m3 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_over_hook K16' RP3 PLC. clear K16'.
      assert (K40' : rw_cells psegs m0 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K40 MU WM.
      assert (Z40 : rw_cells psegs m3 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_over_hook K40' RP3 PLC. clear K40'.
      assert (Z48' : rw_cells psegs m3 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_hook Z48 RP3 PLC.
      assert (K88' : rw_cells psegs m0 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K88 MU WM.
      assert (Z88 : rw_cells psegs m3 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_over_hook K88' RP3 PLC. clear K88'.
      assert (K96' : rw_cells psegs m0 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K96 MU WM.
      assert (Z96 : rw_cells psegs m3 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_over_hook K96' RP3 PLC. clear K96'.
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegs m3 A cs)
          by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      (* beqz a0 ; mv s0,a0 ; li a1,0 ; mv a2,s1 ; jal memset (zlib 1.4's zmemzero of the whole state) *)
      zstep. bf B7. zstep. zstep. zstep. zstep.
      eapply memset_Z0 with (D := S) (n := 7176) (junk := body1);
        [clear - ES RA1; lia| clear - ES RA4 AH; lia| lia| exact BODY1| exact MI3|].
      intros t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x80)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x80)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      (* what the walk needs across the memset: the frame, the stack, the z_stream's cells *)
      match type of FR1 with rw_cells _ _ ?A ?cs => assert (FR5 : rw_cells psegs m5 A cs) by tr5 FR1 MU5 WM5 ARB end.
      assert (ST5 : stk psegs m5 lo (bv_unsigned sp - 32)).
      { eapply stk_transport_disjoint; [exact ST3| exact MU5| exact WM5|]. cbn. clear - ARB. unfold hide in ARB. lia. }
      assert (Z56m : rw_cells psegs m5 (pv + 56) [C8 (Z_to_bv 64 0)]) by tr5 Z56 MU5 WM5 ARB.
      assert (ZZA5 : rw_cells psegs m5 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]) by tr5 ZZA3 MU5 WM5 ARB.
      assert (ZZF5 : rw_cells psegs m5 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]) by tr5 ZZF3 MU5 WM5 ARB.
      assert (Z16m : rw_cells psegs m5 (pv + 16) [C8 (Z_to_bv 64 0)]) by tr5 Z16 MU5 WM5 ARB.
      assert (Z40m : rw_cells psegs m5 (pv + 40) [C8 (Z_to_bv 64 0)]) by tr5 Z40 MU5 WM5 ARB.
      assert (Z48m : rw_cells psegs m5 (pv + 48) [C8 (Z_to_bv 64 0)]) by tr5 Z48' MU5 WM5 ARB.
      assert (Z88m : rw_cells psegs m5 (pv + 88) [C4 (Z_to_bv 64 0)]) by tr5 Z88 MU5 WM5 ARB.
      assert (Z96m : rw_cells psegs m5 (pv + 96) [C8 (Z_to_bv 64 0)]) by tr5 Z96 MU5 WM5 ARB.
      clear FR1 Z56 Z16 Z40 Z48' Z88 Z96.
      (* the memset's own facts, hidden from the stepper: it is to find one munch / wmono ending at m5 *)
      assert (MU5h : hide (munch [(S, S + 7176)] m3 m5)) by exact MU5.
      assert (WM5h : hide (wmono psegs m3 m5)) by exact WM5. clear MU5 WM5.
      (* the zero block, and the cells of it the walk stores into or inflateReset overwrites *)
      change (Z.to_nat 7176) with 7176%nat in ZB. change (repeat (Z_to_bv 8 0) 7176) with (zb 7176) in ZB.
      assert (LZ : length (zb 7176) = 7176%nat) by (unfold zb; apply repeat_length).
      assert (ZBl : rw_cells psegs m5 S [CB (length (zb 7176)) (zb 7176)]) by (rewrite LZ; exact ZB).
      assert (ZBh : hide (rw_cells psegs m5 S [CB 7176 (zb 7176)])) by exact ZB. clear ZB.
      zc8 ZBl LZ S 0%nat C0. rewrite Z.add_0_r in C0.
      zc4 ZBl LZ S 8%nat CM. zc4 ZBl LZ S 12%nat Q12. zc8 ZBl LZ S 16%nat C16.
      zc8 ZBl LZ S 24%nat Q24. zc4 ZBl LZ S 32%nat Q32. zc8 ZBl LZ S 48%nat Q48. zc8 ZBl LZ S 56%nat Q56.
      zc8 ZBl LZ S 64%nat C64. zc8 ZBl LZ S 72%nat Q72. zc4 ZBl LZ S 80%nat Q80. zc8 ZBl LZ S 88%nat C88.
      zc8 ZBl LZ S 96%nat Q96. zc4 ZBl LZ S 104%nat Q104. zc8 ZBl LZ S 120%nat Q120. zc8 ZBl LZ S 128%nat Q128.
      zc8 ZBl LZ S 160%nat Q160. zc8 ZBl LZ S 7160%nat Q7160.
      clear ZBl.
      pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); (S + 16, S + 24); (S + 64, S + 72)] m5) as MU6.
      pose proof (wmono_refl psegs m5) as WM6.
      (*           speed (    ): the cells the five stores below neither read nor write, hidden from the stepper across them
         (it carries every visible cell over each store: 4 s u a store), and carried to m6 after the stretch by MU6 *)
      pose proof (conj Q12 (conj Q24 (conj Q32 (conj Q48 (conj Q56 (conj Q72 (conj Q80 (conj Q96 (conj Q104 (conj Q120
                  (conj Q128 (conj Q160 (conj Q7160 (conj C88 (conj Z16m (conj Z40m (conj Z48m (conj Z88m (conj Z96m
                  (conj ZZF5 FR5)))))))))))))))))))) as UNT0.
      match type of UNT0 with ?T => assert (UNT : hide T) by exact UNT0 end.
      clear UNT0 Q12 Q24 Q32 Q48 Q56 Q72 Q80 Q96 Q104 Q120 Q128 Q160 Q7160 C88 Z16m Z40m Z48m Z88m Z96m ZZF5 FR5.
      exact (init__U2_stor d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM ST junk Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 q1 pst3 ms3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS ARB ZZA3 ZZF3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MI5 ST5 Z56m ZZA5 MU5h WM5h LZ ZBh C0 CM C16 C64 MU6 WM6 UNT).
  Qed.

  (**           speed (     step 4): the refused-zalloc branch of init__U2 (Z_MEM_ERROR), a Section lemma of its own (own Qed) *)
  Lemma init__U2_ref :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv : Z),
    forall (errv : word),
    forall (HP : RHEAP st (LB ++ LBL) m),
    forall (LBL0 : lbl_rel (d_blocks d) LBL),
    forall (m0 : mem),
    forall (AR : rw_cells psegs m0 PAEF_BLOCK [C1 (Z_to_bv 8 1)]),
    forall (NC : rw_cells psegs m0 (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
    forall (EL : rw_cells psegs m0 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
    forall (rest : list byte),
    forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
    forall (EXT : rw_cells psegs m0 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegs m0),
    forall (ATL : ATOP <= lo),
    forall (LOSP : lo + 16384 <= bv_unsigned sp),
    forall (SPAB : bv_unsigned sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : bv_unsigned sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : bv_unsigned ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (PV8 : pv mod 8 = 0),
    forall (PV0 : 0 < pv),
    forall (PLC : (∃ b : block, In b (LB ++ LBL) ∧ blk_addr b <= pv ∧ pv + 112 <= blk_addr b + blk_size b) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab),
    forall (PVAB : pv + 112 <= ab),
    forall (PVB : pv + 112 <= ATOP ∧ (pv + 112 <= AddrU.img_lo ∨ AddrU.img_hi <= pv) ∨ bv_unsigned sp <= pv ∧ pv + 112 <= ab ∧ ab <= 2 ^ 47 ∧ AddrU.img_hi <= pv ∧ ATOP <= pv),
    forall (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))]),
    forall (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((AddrU.f_fa_zfree_hook + 0x0)%Z)))]),
    forall (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64]),
    forall (ZKh : hide (rw_cells psegs m pv [C8 z64] ∧ rw_cells psegs m (pv + 8) [C4 z64] ∧ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] ∧ rw_cells psegs m (pv + 16) [C8 z64] ∧ rw_cells psegs m (pv + 24) [C8 z64] ∧ rw_cells psegs m (pv + 32) [C4 z64] ∧ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] ∧ rw_cells psegs m (pv + 40) [C8 z64] ∧ rw_cells psegs m (pv + 56) [C8 z64] ∧ rw_cells psegs m (pv + 88) [C4 z64] ∧ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] ∧ rw_cells psegs m (pv + 96) [C8 z64] ∧ rw_cells psegs m (pv + 104) [C8 z64])),
    forall (ERRh : rw_cells psegs m RERRNO [C4 errv]),
    forall (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0),
    forall (WM : wmono psegs m m0),
    forall (ST : stk psegs m0 lo (bv_unsigned sp + -32)),
    forall (junk : list byte),
    forall (FR0 : rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64]),
    forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32),
    forall (ERR0 : rw_cells psegs m0 RERRNO [C4 errv]),
    forall (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)]),
    forall (HP0 : RHEAP st (LB ++ LBL) m0),
    forall (AUX0 : rauxv_ok m0 ab),
    forall (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab),
    forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true),
    evt psegs (λ ms' : machine_state, implM psegs (match Prog.mbind (Prog.MRet (None, {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (d_alloc_n d)] |})) (λ p : option (Prog.blk * (Z → Z)) * zghost, match p.1 with | Some (b, _) => λ s : zghost, Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_fa G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (λ _ : Z, 0) b) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) DEF_WBITS s) (λ p1 : inflate_state * zstrm * Z * zghost, (let '(s12, z, ret) := p1.1 in if negb (ret =? Z_OK) then λ s13 : zghost, Prog.mbind (Prog.MRet ((), {| zg_tick := zg_tick s13; zg_sched32 := zg_sched32 s13; zg_cfg := zg_cfg s13; zg_log := ZF b :: zg_log s13 |})) (λ p3 : () * zghost, ZIface.sret (None, zret0 z ret) p3.2) else ZIface.sret (Some s12, zret0 z ret)) p1.2) | None => ZIface.sret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_MEM_ERROR) end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state), let '(os, zr, d') := r in ∃ (t0' t1' t2' a1 a2 a0 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a0) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' ∧ - (2147483648) <= zr_rc zr < 2147483648 ∧ match os with | Some ist => zr_rc zr = Z_OK ∧ Permutation.Permutation (map fst nb) (inf_blks ist) ∧ ZiRepU.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist ∧ is_head ist = 0 | None => zr_rc zr ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rw_cells psegs m' pv fresh_zstream_cells' ∧ ∃ ma : Z, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma ∧ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z)))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 112)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (symaddr ((AddrU.f_fa_zalloc_hook + 0x0)%Z))) fc None m0 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP ZKh ERRh MU WM ST junk FR0 Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1.
    pose proof (@ATOP_lo rc) as AL.
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
      cbn [Prog.mbind fst snd].
      eapply evt_cut.
      { eapply ZAD with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
      cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2
                            & E1 & FRM' & HP' & ALLOCINJ' & MI' & ST' & ERR' & AUX' & RP').
      subst ms1. rewrite USP in RP', ST'.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegs m2 A cs)
          by (eapply rpres_rw_cells; [exact RP'| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      (* beqz a0 (taken) ; li s0,-4 ; j ; mv a0,s0 ; ld ra / s0 / s1 / s2 ; addi sp ; ret *)
      zstep. bt B6. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR1 ST' (bv_unsigned sp). zstep. zstep.
      apply evt_done.
      cbn [rev app zg_log replayD zg_tick].
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      (* the z_stream at m2: fresh as it was, msg = 0 *)
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      assert (FRESH2 : rw_cells psegs m2 pv fresh_zstream_cells').
      { unfold U_FA_ZALLOC_HOOK'', U_FA_ZFREE_HOOK''.
        apply fresh_join.
        - assert (C : rw_cells psegs m0 pv [C8 (Z_to_bv 64 0)]) by zs_to_m0 K0 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 8) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K8 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 12) [CB 4 (zb 4)]) by zs_to_m0 K12 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K16 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 24) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K24 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 32) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K32 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 36) [CB 4 (zb 4)]) by zs_to_m0 K36 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K40 MU WM. zs_over_hook C RP' PLC.
        - zs_over_hook Z48 RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K56 MU WM. zs_over_hook C RP' PLC.
        - zs_over_hook ZZA RP' PLC.
        - zs_over_hook ZZF RP' PLC.
        - zs_over_hook ZOP RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K88 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 92) [CB 4 (zb 4)]) by zs_to_m0 K92 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K96 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 104) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K104 MU WM. zs_over_hook C RP' PLC. }
      assert (MSG2 : rw_cells psegs m2 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_hook Z48 RP' PLC.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM'|].
      split; [apply sd_alloc_n_selfx|].
      split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by lia; unfold ZI_TICKS; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP'|].
      split; [reflexivity|].
      split; [unfold dd_tick in ALLOCINJ'; exact ALLOCINJ'|].
      split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|].
      split.
      { eapply rpres_trans.
        - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
          constructor; [right; cbn [fst snd]; split; lia| constructor; [left; cbn [fst snd]; intros a Ha; unfold ziiX, ZSTRM_SIZE'; left; lia| constructor]].
        - eapply rpres_weaken; [exact RP'| lia| auto| intros a Ha; right; exact Ha]. }
      cbn [zr_rc zr_strm zret0 zs_msg zs_set_msg zc_strm]. split; [unfold Z_MEM_ERROR; lia|].
      split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact FRESH2|].
      exists 0. split; [reflexivity| exact MSG2].
  Qed.

  Theorem init__U2 : inflateInit__stmtU2.
  Proof.
    unfold inflateInit__stmtU2. intros until errv.
    intros HP LBL0 ALLOCINJ ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZSF PV8 PV0 PVBLK PVAB.
    destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
    unfold ZI_STACK_U in LOSP. unfold ZI_TICKS in AN1. unfold ZSTRM_SIZE', U_ZLIB_VERSION_STR', U_INFLATEINIT_ in *.
    (* the z_stream's block: off the image, below ATOP *)
    rename PVBLK into PLC.
    assert (PVB : (pv + 112 <= ATOP /\ (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv))
                  \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2^47 /\ AddrU.img_hi <= pv /\ ATOP <= pv)).
    { destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)]; [left| right; lia].
      pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP PBin) as (QB0 & QB1 & QB2 & QB3 & QB4). lia. }
    destruct (fresh_split m pv ZSF) as (Z0 & Z8 & Z12 & Z16 & Z24 & Z32 & Z36 & Z40 & Z48 & Z56 & ZZA & ZZF & ZOP & Z88 & Z92 & Z96 & Z104).
    clear ZSF.
    (* the cells the prologue only keeps, hidden from the stepper *)
    assert (ZKh : hide (rw_cells psegs m pv [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 104) [C8 (Z_to_bv 64 0)])) by (unfold hide; tauto).
    clear Z0 Z8 Z12 Z16 Z24 Z32 Z36 Z40 Z56 Z88 Z92 Z96 Z104.
    assert (ERRh : hide (rw_cells psegs m RERRNO [C4 errv])) by exact ERR. clear ERR.
    unfold U_FA_ZALLOC_HOOK'', U_FA_ZFREE_HOOK'' in *.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    unfold zliftD. apply implM_getD'. unfold Inflate.inflateInit2_m.
    apply implM_prefix'.
    (* addi sp,sp,-32 ; sd ra / s0 / s1 / s2 *)
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
    (* li a3,-6 ; beqz a1 ; li a4,112 ; bne a2,a4 ; lbu a1,0(a1) ; li a2,49 ; bne a1,a2 ; beqz a0 ; andi a1,a0,7 ;
       bnez a1 (UBSan: strm is 8-aligned) *)
    zstep. zstep. bf B0. zstep. zstep. bf B1. zstep. zstep. zstep. bf B2. zstep. bf B3.
    zstep. zstep. first [br_f_by BA ltac:(apply BA; apply land7_mod8; first [solve [clear - PV8 PV0 PVB; lia]| lia]); try clear BA | idtac].
    (* ld a3 = zalloc ; sd zero,48(a0) ; beqz a3 ; ld a1 = zfree ; beqz a1 ; mv s2,a0 ; ld a0 = opaque ; lui ;
       addw s1 (= 7176, kept for the memset) ; li a1,1 ; mv a2,s1 ; jalr a3 (the zalloc hook; ra = + 0x6c) *)
    zstep. zstep. zstep. bf B4. zstep. zstep. bf B5. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* the hook's PRE at m0 *)
    (*           speed (     step 3): the prologue's arithmetic over the few facts it uses, the full lia as fallback *)
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      by (rewrite unsigned_lit by (first [solve [clear - LOSP ATL AL SPAB AB; lia]| lia]); clear; lia).
    unfold hide in ERRh.
    assert (ERR0 : rw_cells psegs m0 RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERRh| exact MU| exact WM| cbn [disjoint_from]; unfold RERRNO; simpl_sizes;
        first [solve [clear - LOSP ATL AL PVB; lia]| lia]]. }
    assert (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)]).
    { constructor; [left; cbn [fst]; first [solve [clear - LOSP ATL; lia]| lia]| constructor; [| constructor]].
      plc PLC. }
    assert (HP0 : RHEAP st (LB ++ LBL) m0) by (eapply DU.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| exact WOKS]).
    assert (AUX0 : rauxv_ok m0 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; first [solve [clear - LOSP ATL AL PVB SPAB AB; lia]| lia]|
                    constructor; [cbn [fst snd]; first [solve [clear - LOSP ATL AL PVB SPAB AB; lia]| lia]| constructor]]. }
    assert (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab).
    { unfold hook_preR. rewrite USP.
      split; [exact HP0|].
      split; [unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
              exists rest; split; [exact RL| exact EXT]|].
      split; [exact ERR0|]. split; [exact AUX0|]. split; [exact MI|].
      split; [match type of ST with stk _ _ _ ?h => replace (bv_unsigned sp - 32) with h by (clear; lia); exact ST end|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_U; first [solve [clear - LOSP; lia]| lia]|].
      split; [first [solve [clear - SPAB LOSP; lia]| lia]|]. split; [exact AB|].
      split; [first [solve [clear - SP16; lia]| lia]|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [first [solve [clear - AN1 AN0; lia]| lia]|]. exact CFG. }
    unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log].
    destruct (allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:GB1.
    - (* the state's zalloc is refused: Z_MEM_ERROR *)
      exact (init__U2_ref d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP ZKh ERRh MU WM ST junk FR0 Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1).
    - (* the state's zalloc is granted *)
      exact (init__U2_gra d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB PVB ZZA ZZF ZOP ZKh ERRh MU WM ST junk FR0 Z48 USP ERR0 WOKS HP0 AUX0 HPR1 GB1).
  Qed.
End InitU.

(** the hook steps from malloc's contract (pc-inflate's HookRawPProof), as ZiSetdictPProof discharges them *)
Section Discharge.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.

  Theorem init__U2_ok : inflateInit__stmtU2.
  Proof. exact (init__U2 HookRawUProof.zalloc_hook_denied_ok (HookRawUProof.zalloc_hook_granted_ok MALLOC)). Qed.

  (** the record field's own statement (ZI2_U's zi2_init_), at the concrete representation, by conversion *)
  Theorem init__U_ok : ZiStmt2DU.inflateInit__stmtU ZiRepU.srep_inf.
  Proof. exact init__U2_ok. Qed.
End Discharge.
