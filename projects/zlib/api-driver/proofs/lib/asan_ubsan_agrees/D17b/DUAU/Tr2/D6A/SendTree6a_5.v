(* AU port of the 11-15 text D17b/Both/D6A/SendTree6a_5.v (md5         ): module paths and names by the port rules;
   image literals by AddrAU name (    rules    x1). Proof using pins: 12. Speed edits are proof only; closed types
   compared with the pre-speed text. *)
(* RETARGET     (                               ,                         ):    x1 : the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                2 border Require(s) re-pointed at the twin's D17b/ texts, 18 line(s) changed; nothing else differs *)
(*        (seat of the Both/ layer): send_tree's walk on the both image, part 5, made by                          from the ASan text and the path tool's EVENTS files. What the both code changes (both-patched.dis l.135671-       and l.136201-       for REPZ_3_10's code, l.135880-       and l.136301-       for REPZ_11_138's, l.136225-      , l.136313-      , l.136405-       and l.136389-       for the count bits): the cut points, the registers, the order of the reads; S's alignment cell, the bl_tree's base and the addresses of bl_tree[17]'s / bl_tree[18]'s cells are frame cells; behind the code bi_valid stands in t4 and a0 and the shadow address of bi_valid in t5; all four shadow offsets hold (SHRA). No contract is changed. The other comments are the ASan text's. *)
(* reloc14 30ea1e638147f74a5e992ef1bb71aec7 *)
(* assembled by                *)
(* unit-d            (ASan trees.c): send_tree on the dsl ASan image, part 5: the runs of zeros, REPZ_3_10 and REPZ_11_138. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import CompressBlk6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require SendTree6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrAlign6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SendTree6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.   (*                           's open-assert closers, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SendTree6a_5h.   (*                   helper split: z138aA / z138bA by z138aA_h / z138bA_h *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_SendTree6a_5 () := KReplay.lz_vm "#%_JC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b4DUAU3Tr23D6A<SendTree6a_12CI!uw25Logic3and00C9!tDZ2E17BitsLib2BR!u3n6Segs6a8s6a_segs!z+>Z02!vT{4PURE!v;_6MemRel9!s7$_out!xN|GI!t%{3GIF!w#|FRMS!t'{7Z3REGSAC!~6x;ds_bi_validC56Stdlib6ZArith6BinInt1Z2le!zx@1!s`>t!u-l9SendModel7sb_room!~j82ex00I!{T[4LibA5ExecF7mstepsF00C8!u9[PropExec4mkstK!#8,C!#9B,!uH-4True01!#4Ft7s6a_rom!wil5Trees9send_bits!y-<3sub!sC=add!|\{6G!|[$!yP:q!#<O=4bool!#9[`9SymEx2Tac6reg_in!u\{5CLOBIK!uAA2!{=fgetr!u;{9FRMS_keep!#:Ze4cell!v/<3nat!#C&-!sE71C!}u@;bv_unsigned!#5IlTreeModel4toff!#6Iu4BINV!#Dax7tree_id00!u-l6ZIface3arrC!u&~fc!t+~_dl!v-s7arr_len!u+y>ds_pending_buf!{Cv9!v6$lens!u8y9!#@s$buf!#9j<pow!tKy:!v],!#Kgf3BRH!sn_8DSLayout8dsl_SIZE!sth=p!y:/!#<M8or!#<,`!#7q%;sub_franges!vpg6BR_out!u}h;dsl_scalars!swh:dsl_array!svi9dsl!wp$A!wPf6mappedC!#TA7notK!#WSB2!x-g8BR_cells!uHf5!so%!#7Fvge!yy`7TreeMem9!x{%!#9<n!#7/+5tsize!tuofcK!#?C~d03!z<86eq_in!#R0<>pow_pos_nonnegI!#N5<0!sj<:pow!sf&K!#Jm:1!#Jm;:comparison!t2>7!sL%e!#IA<list01I4!sg&9micromega:ZM!s1';!s|%!wC$!#LP>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#V#3!uq31!vX<8B!uJ&C!yI@CZ!sT$Checker_sound!#P^A1!sxA=!sx0C!y]<4fin!#9I88!~3%_!#Iry=ds_bl_!#Hr&!#R4l:TreesApi6a:call_frame!t/n;!t/'F6a:ST_FRAME6a!#cu{Htt2!#Gp<mul!sC<6modulo!th{8amem_bndC>!t/x53FXG4Walk4HAS5C;!t4h7!#By$A:HIGHMEM_LO!#^={SHM_of!t,{<!sL$_GIF_!#l8}SHM!w@kShadowA4shz!#tc{6K!#l-$!}D{SHR!#IC_:!#bt$Expr2zw!~6=div!sC<8ltb_spec!#=%;8BoolSpec!#@|=3ltb!#8g59SatDivModCZ_div!#BS%!s,&!sWCmod!sW1!#@2E8!#=?D4!#=?H5!#;{+5Lists7ListDef6Forall02I!#K|^!x%%8sideco!#{Jb!st+c_deno!#Ku_!#ia+3mkEC!#e0;app!#FZA2!tUi6NoVals!#4C{stF!vNjF0'K!y&o1K!$/6?5Instr;branch_!sX$3K!#3Uh4e!#Ft$!sto!uDU5!vlp5!tNT!uvqA!tNG5aluop07!tHp;!stp!yzq8!$$-?!t:q:!yfp3!stf6region!|&V1!v8p=!stp<!stp4!v:T!#=xI3!#BZjed!#@$E5!sJF3!#:#h=symex_read_le!#[\?!$1w<6of_nat!sF<9mod_small!#CN5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#W88!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#HW;3na!#^Y8!#F_17!$+Md3rdn!#lrC1!$H=:?!s<26BvBase=bytes_le_to_Z!#CVm7TrApi6a6ubt_S8!t$|1!t$v7ubt_pb!t%w8ubt_win1!#t-g8p_window!txv9ubt_strm!tyi6p!ss$!tw~m8!#92i5zalu!#Ti<4lxo!#dc\!u>$3D6U!#L_+u_1;srl_check0u!t%r8mod16_up!wAn9!#[0$Sym6sh0_rd!t&x<sh_apart_sub!#6a5!#qJ:2!#?QC5Psatz06!sOK2!tLN1!#=r?3!#?XE7!#v?75False00!#<%75proj!#gl<6ltb_ge!sFAl!#?><7add_0_r!u3F6!};j6szwrap!stj<!st%!#AR$!#=DD6!#_;<o!#YY-!#\s81!#[}e9scs!#[~n=!tj%_of_rev!#|P73and!u2a!t=,7pins_ok!#yJ<prod!$P$]!#K[60K!t<A1C!x#:3nth!~iK5!sOK7!y}E5!t_,7!#EE%?Relation!#Hw+flexivity!sTEBPreOrder_R!s]&!~R=;le_preorder!vW<!$&6-2!#NYjvv!y{i8vb_goa!$3$m;LmatchModel8pb_range!#{f~!#{f$fc!vyj3vf!}wj8f!vz'!~nirg!su$!#kee!#Z=&!#kcf7flat_ok!#jp<snd!t6f6sok!t5@fs!$fD{6sta_mc!t,{7sta_pbl!t-~a_SPH!t-{8!t-%47!#A3<div_mo!$:]<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#:1J4!#:1=3P!$3;$!#V<H>Riscv!sE+8store_ok!#34h>!#^j$!s{'!#G52Peano2l!$>L54Znat5Nat2Z6inj_le!#Z|A7!#^F%!#G@<to_na!#Bci8!#5\%!#6S\!$j/,6acc_in!sqg<rng_acc_litZ!$1c~!$1c%RF'!t4~!t4+S!$4#~!$4#&RS!uB~!uB,P!#9}_7!zA%F7accs!}]b!sr'8run_accsC=!uu~stCA!}3i;entry!%%h$!#<w;6length!v>g<symexF!$C3%!#?&d9sym!%'v%1!#A}fs!v-$00K!srm!#uVp7!#}2M3I!w#p!#E2f3run!%0f=N00!$o%@5bv_eq!#Fcfreg!~Sc!xW+_reg!#J2jchanged!stjsr_pins!u\f5sr_i!#Imginv!w?i4s_pc!snf9mem!#\Ed!vF+_log!#u/[7CatExec6wbytes!#tgRZ_to_le_!sc%!$@S<or!|vA4BvWf!#8?_!$d$%<BR_st!$oA&!$n|xse!t/+!u$f=!u$%!$ov&!u%x;set!$q$n8!u&&b!t}y?!t}-!x6p!$hK-set!s~s5wrap8!w#g>!{,+!%9=$!w,x<!{/&!t1$!$f-9x!#h[`!uF'7BR_eqs!%:Xv4upd4!#xv=a!#\'`:Bits!t7$25sb_n!%6b<6shiftr!yks6wrap16!xqy8Buf_!$oGc!xS&:upd4_congrC3!#8<$7tactics<f_equal_help!v@s4parr!xRj8byte0!#Cza!sv-7nb_eqm2!$#6d?CompressBlk6u_1!#vL%16_mod!t,u9byte1_eq!u1v9srl_eq64'!#EM_!w++;!v#,'!w~jB!%BO'_flush_eq!#d'z9PURE_se!#i[a!$}D$@!s7$_out_!#CX%!#DHbD!#T<$_!#Cq0!txf!%-2,_here!szfA!sz/late!~u`!#LF+:!%E2$_sub!yvjA!yv,keep_eq".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the sites' stops (see part 1's header) *)
(*       , the both image: the cut points f + 0x13c (loop head), 0x128 (latch), 0x1a4 (emit), 0x1e8 (repeat loop),
   0x3c0 (behind its send), 0x47c (emit cases), 0x9bc (REP_3_6), 0xb70 (behind its code), 0x494 (REPZ), 0xd38 /
   0xe98 (behind REPZ_3_10's / REPZ_11_138's code), 0xfd8 (the next counts) *)
Definition stCA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [(0%nat, 65536); (1%nat, 65536); (2%nat, 65536)] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x13c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x128)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x1a4));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x1e8)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x3c0)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x47c));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x9bc)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xb70)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x494));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xd38)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xe98)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xfd8))] [].
(* U's VB *)
Definition VBS : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 17); (36%nat, 2 ^ 63); (37%nat, 600); (38%nat, 600);
   (39%nat, 16); (40%nat, 65536); (41%nat, 200); (42%nat, 65536); (43%nat, 200); (44%nat, 10); (45%nat, 2 ^ 63);
   (46%nat, 200); (47%nat, 65536); (48%nat, 2 ^ 64);
   (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 64); (52%nat, 2 ^ 64); (53%nat, 2 ^ 64); (54%nat, 2 ^ 64);
   (55%nat, 2 ^ 64); (56%nat, 2 ^ 64); (57%nat, 2 ^ 64); (58%nat, 2 ^ 64); (59%nat, 2 ^ 64); (60%nat, 2 ^ 64);
   (61%nat, 2 ^ 64)].

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (t : tree_id) (mc : Z) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation SP := (sp - 192).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).
Local Abbreviation L i := (Len ds t i).
Local Abbreviation BC c := (arr_get (ds_bl_tree_fc ds) c).
Local Abbreviation BL c := (arr_get (ds_bl_tree_dl ds) c).

Hypothesis HH : SendTree6a_1.STHa F mem0 mem S p PBL ds ra sp t mc RNG.

Let HLb : BRH F S p PBL := SendTree6a_1.sta_L _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HCF : call_frame F mem S PB PBL sp ST_FRAME6a := SendTree6a_1.sta_fr _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Ht : t = TL \/ t = TD := SendTree6a_1.sta_t _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hmc : 0 <= mc /\ mc + 1 < tsize t := SendTree6a_1.sta_mc _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15 := SendTree6a_1.sta_len _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536 :=
  SendTree6a_1.sta_dl _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbC : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 2 ^ 15 :=
  SendTree6a_1.sta_bc _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbL : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16 :=
  SendTree6a_1.sta_bl _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := SendTree6a_1.sta_pbl _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HUB : UBT S p := SendTree6a_1.sta_ub _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := SendTree6a_1.sta_AS _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAP : amem_rng PB PBL := SendTree6a_1.sta_AP _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSPH : HIGHMEM_LO + ST_FRAME6a <= sp := SendTree6a_1.sta_SPH _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSP47 : sp <= 2 ^ 47 := SendTree6a_1.sta_SP47 _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRI : rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) := SendTree6a_1.sta_RI _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - ST_FRAME6a) ST_FRAME6a := SendTree6a_1.sta_RF _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := SendTree6a_1.sta_RS _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) := SendTree6a_1.sta_RSs _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRP : rng RNG PB PBL := SendTree6a_1.sta_RP _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRPs : rng RNG (shadow_of PB) (Z.of_nat (nshz PB PBL)) := SendTree6a_1.sta_RPs _ _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation PURE := (SendTree6a_1.PURE PBL ds).
Local Abbreviation GI := (SendTree6a_1.GI S p PBL).
Local Abbreviation GIF := (SendTree6a_1.GIF S p PBL sp).
Local Abbreviation CI := (SendTree6a_1.CI F mem0 S p PBL ds).
Local Abbreviation FRMS := (SendTree6a_1.FRMS S sp t mc).
Local Abbreviation KREGSA := (SendTree6a_1.KREGSA S sp).
Local Abbreviation HREGSA := (SendTree6a_1.HREGSA S sp).
Local Abbreviation DREGSA := (SendTree6a_1.DREGSA S sp).
Local Abbreviation E2REGSA := (SendTree6a_1.E2REGSA S sp).
Local Abbreviation RREGSA := (SendTree6a_1.RREGSA S sp).
Local Abbreviation RBREGSA := (SendTree6a_1.RBREGSA S sp).
Local Abbreviation R6REGSA := (SendTree6a_1.R6REGSA S sp).
Local Abbreviation R6BREGSA := (SendTree6a_1.R6BREGSA S sp).
Local Abbreviation ZREGSA := (SendTree6a_1.ZREGSA S sp).
Local Abbreviation Z3REGSA := (SendTree6a_1.Z3REGSA S sp).
Local Abbreviation GREGSA := (SendTree6a_1.GREGSA S sp).
Local Abbreviation JREGSA := (SendTree6a_1.JREGSA S sp).
Local Abbreviation CLOBI := SendTree6a_1.CLOBI.
Local Abbreviation KP := (SendTree6a_1.KP).
Local Abbreviation SHP := (SendTree6a_1.SHP).
Local Abbreviation stF := (SendTree6a_1.stF ds t).
Local Abbreviation SHM_of := (SendTree6a_1.SHM_of F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation agree_GIF_GI := (SendTree6a_1.agree_GIF_GI F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation PURE_send := (SendTree6a_1.PURE_send PBL ds).
Local Abbreviation Htt2 := (SendTree6a_1.Htt2 F mem0 mem S p PBL ds ra sp t mc RNG HH).

(* the footprint: each object, and each object's shadow in the division form the checks compute *)
Lemma HRF' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 192) 192.
Proof using HRF. exact HRF. Qed.
Lemma HRS' : rng RNG S 5968.
Proof using HRS. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HLb HRSs. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRSs]. Qed.
Lemma HRPd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HLb HPBL HRPs. pose proof HLb as (_ & HPB & _). apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRPs]. Qed.
Lemma HAS5 : amem_rng S 5968.
Proof using HAS. exact HAS. Qed.
Lemma HAF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (sp - 192) 192.
Proof using HSP47 HSPH. pose proof HSPH. pose proof HSP47. unfold amem_rng, SHB, HIGHMEM_LO, ST_FRAME6a in *. lia. Qed.
Lemma div2_as_div8 : forall X, X / 2 ^ 1 = (X * 4) / 2 ^ 3.
Proof using . intros X. change (2 ^ 1) with 2. change (2 ^ 3) with (2 * 4). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.
Lemma div4_as_div8 : forall X, X / 2 ^ 2 = (X * 2) / 2 ^ 3.
Proof using . intros X. change (2 ^ 2) with 4. change (2 ^ 3) with (4 * 2). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.

Local Ltac nf := cbn [SendTree6a_1.stF].
(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations
   (w55 Ltac profile: 72 percent of InitBlk6a's run-320 sentence was that tactic generalizing every division in the
   context). The 11-15 tactics stay as the fallback of each first [..]. *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  (*           one-pass form (      ): same context as the             repeat form, one scan *)
  let rec go := match goal with
                | H : ?T |- _ =>
                    lazymatch type of T with Prop => idtac end;
                    tryif is_arithZ T then (revert H; go; intro H) else (clear H; go)
                | _ => idtac
                end in go.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
Local Ltac symexF_acc_hook0 ::=
  nf; rewrite ?div2_as_div8, ?div4_as_div8; lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => acc_div HRPd
      | _ => acc_div HRSd
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [p_pending_buf p] => acc_by HRP
      | context [S] => acc_by HRS'
      | _ => acc_by HRI
      end
  end.

Local Ltac umod1 := first [ rewrite zmod64_neg by lia; lia | rewrite Z.mod_small by lia; lia ].
Local Ltac umod := first [ umod1 | match goal with Hc : _ \/ _ = _ |- _ => destruct Hc; umod1 end
                         | match goal with Hc : _ < _ \/ _ |- _ => destruct Hc; umod1 end ].
Local Ltac zc :=
  change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *;
  repeat (rewrite (szwrap_small 32) by lia);
  first [ lazymatch goal with
          | |- _ mod _ = 0 => keep_mod_facts; Z.to_euclidean_division_equations; lia
          end
        | zcond_close
        | umod ].

(* a shadow byte of one object apart from a store into another (sh_sep's match cannot take one range twice) *)
Local Ltac sepA :=
  first [ apply (sh_apart_sub S 5968 S 5968 _ _ _ HAS5 HAS5); lia
        | apply (sh_apart_sub (p_pending_buf p) PBL S 5968 _ _ _ HAP HAS5); lia
        | apply (sh_apart_sub S 5968 (p_pending_buf p) PBL _ _ _ HAS5 HAP); lia
        | apply (sh_apart_sub (p_pending_buf p) PBL (p_pending_buf p) PBL _ _ _ HAP HAP); lia
        | apply (sh_apart_sub S 5968 (sp - 192) 192 _ _ _ HAS5 HAF); lia ].

(* U's st_read: a tree or bl_tree halfword through its cells fact *)
Local Ltac st_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = pb ?tt ?i =>
      match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
        eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
  end.

(* by the goal's shape: an access, a shadow read, a cell read, a pin, a shadow byte apart from a store, a bound *)
Local Ltac side_closer :=
  try solve [ lazymatch goal with
    | |- acc_in _ _ => symexF_acc
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 3 + 2147450880)) 1 = Some bs /\ _ => nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 1 + 2147450880)) 1 = Some bs /\ _ => rewrite div2_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 2 + 2147450880)) 1 = Some bs /\ _ => rewrite div4_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ _ _ = Some bs /\ _ => first [ nf; st_read | nf; symex_read_auto ]
    | |- getr ?rs ?r = zw _ =>
        first [ rewrite zw_u; reflexivity
              | match goal with H : getr rs r = zw _ |- _ =>
                  rewrite H; first [ reflexivity | f_equal; nf; lia
                                   | lazymatch goal with |- zw ?a = zw ?b =>
                                       lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                         apply bv_eq; vm_compute; reflexivity end end end ] end ]
    | |- _ / 2 ^ 3 + 2147450881 <= _ \/ _ => sepA
    | |- _ <= _ / 2 ^ 3 + 2147450880 \/ _ => sh_sep
    | |- context [_ / 2 ^ 3] => nf; first [ lia | div_lia0 ]
    | |- context [_ / 2 ^ 1] => nf; first [ lia | div_lia0 ]
    | |- context [_ / 2 ^ 2] => nf; first [ lia | div_lia0 ]
    | |- _ => first [ assumption
                    | rewrite zw_u; reflexivity
                    | nf; first [ assumption | lia
                                | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
                    | nf; symex_store_auto
                    | nf; symex_sok_auto
                    | nf; zc
                    | intros; nf; apply pb_range ]
    end ].

Local Ltac run fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBS in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs stCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (SendTree6a_1.stF ds t) F0' RNG
      (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
(*                    (proof only): the symexF open-assert block below is copied WORD FOR WORD from the placed AU
   D17b/DUAU/Tr2/D6A/InitBlk6a.v (         , =            's ASan InitBlk6a ed.2 block); run_open / scm are this
   text's own run with symexF_open and the match run puts after symexF. *)
(*             (     /     , proof only;                   /       ): the OPEN-ASSERT split for E1/SymEx2F's symexF,
   as       's                  (placed) does it for SymEx2Tac's symex. symexF_open = SymEx2F.symexF WORD FOR WORD with
   its six side-condition asserts LEFT OPEN as goals 1-6 (scs, pins, vb, fb, rg, acc) and the main branch (symexF_sound,
   R HR Hfr Hms) finished in the same sentence. Asserts 1-5 are SymEx2's scs_denot / pins_ok / vb_goals / fb_goals /
   rg_goals, so L1SymSplitE1's l1sx_ob_* (= symexF's branch tactics word for word) close them; obF_acc = symexF's acc
   branch word for word. run_open = this text's run with symexF_open; scm = the match run puts after symexF, applied to
   each assert's leftover goals in the same context symexF would. *)
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac obF_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obF_acc_pre :=   (*                     obF_acc up to its per-goal `try symexF_acc` *)
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBS in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs stCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (SendTree6a_1.stF ds t) F0' RNG
      (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

(* U's open_br, with the shadow facts (SHM) and every cell in rdn form (the read hook is sh_rd) *)
Local Ltac open_br HB HP HAG HAG0 :=
  let P1 := fresh "Pbinv" in let P2 := fresh "Pfc" in let P3 := fresh "Pdl" in let P4 := fresh "Plen" in let P5 := fresh "Plens" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5);
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P1 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5940; dsred in C5936; dsred in Cpb;
  unfold cell in C40, C16, C5936, C5940;
  let TDl := fresh "TDl" in let BLc := fresh "BLc" in let BLd := fresh "BLd" in
  pose proof (arrays_dl s6a_segs _ _ _ t Har) as TDl; pose proof (arrays_fc s6a_segs _ _ _ TB Har) as BLc;
  pose proof (arrays_dl s6a_segs _ _ _ TB Har) as BLd; cbn [toff tsize] in BLc, BLd;
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.tree_dl_set_bi_buf in TDl; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.tree_fc_set_bi_buf in BLc;
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.tree_dl_set_bi_buf in BLd;
  try rewrite (P3 t) in TDl; try rewrite (P2 TB) in BLc; try rewrite (P3 TB) in BLd;
  cbn [tree_fc tree_dl] in BLc, BLd;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  clear Hsc Har;
  let Hmc' := fresh "Hmc'" in pose proof Hmc as Hmc';
  let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof HCF as Hcf'; destruct Hcf' as (_ & _ & _ & HfS & HfP); unfold dsl_SIZE, ST_FRAME6a in HfS, HfP;
  let Htt2' := fresh "Htt2'" in pose proof Htt2 as Htt2';
  let BS := fresh "BS" in pose proof (SendTree6a_1.amem_bnd _ _ HAS5) as BS;
  let BP := fresh "BP" in pose proof (SendTree6a_1.amem_bnd _ _ HAP) as BP;
  let HSPH' := fresh "HSPH'" in pose proof HSPH as HSPH'; unfold HIGHMEM_LO, ST_FRAME6a in HSPH';
  let SH := fresh "SH" in pose proof (SHM_of _ (agree_GIF_GI _ _ HAG0 HAG)) as SH;
  let S1 := fresh "SH" in let S2 := fresh "SH" in destruct SH as (S1 & S2).

Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold SendTree6a_1.GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold SendTree6a_1.KREGSA; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] ]
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | assumption | f_equal; lia | f_equal; f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.
Local Ltac sregs HR Hfr :=
  unfold SendTree6a_1.SHRA; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption | let A := fresh "A" in symex_reg HR r as A; rewrite A; reflexivity ]
  end.

Local Ltac sregsB HR Hfr :=
  unfold SendTree6a_1.SHRB; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption | let A := fresh "A" in symex_reg HR r as A; rewrite A; reflexivity ]
  end.

Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                           | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_congr; lia
                           | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_up; lia
                           | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.land16_mod; first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_congr; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia;
                             first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_congr; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_up; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.wrap16_id'; lia
                          | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.land16_wrap16; first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_congr; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_up; lia]
                          | rewrite wrap16_mod'; first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_up; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_congr; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.land16_range ].
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia | apply Z.mod_small; lia ].
Local Ltac bv_flush r HR :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  nf; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
Local Ltac bv_keep r HR :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  nf; repeat (rewrite (szwrap_small 32) by lia); lia.
(* the ASan forms: subw's shift amount is sign-extended (szwrap 32), so strip it before srl_eq64' *)
Local Ltac st_flushA :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ nf; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | nf; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | nf; vcongr] ]
  | lia
  | nf; rewrite ?(szwrap_small 32 (0 - ds_bi_valid _ + 16)) by lia; apply srl_eq64'; [vrange | vwrap | lia]
  | nf; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia ].
Local Ltac st_keep :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | nf; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | nf; vcongr]]
  | first [reflexivity | nf; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

Local Ltac site_fin Hms HR Hfr HB HP HAG tst tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [pure_fin HP | ag_tower HAG] ]
                 | tregs ]
      end
  end.

Local Ltac cnt_reg HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity
  end.

Local Ltac hregs H := destruct H as ((K11 & K13 & K14 & K15 & K20 & K23 & K27 & K2) & P9 & P26 & P31 & P30 & P17 & P6).

(*       , the both image: UBSan's checks leave side goals the ASan text's closer does not know: the shift bound of
   a send (U's srl_check0u), a pointer's sign and wrap (0 < pending_buf: the contract's UBT, through HUB) *)
(* round 3: a count's bits are sent as (count + 65536 - c) mod 2 ^ 16: the wrap is taken off first *)
Local Ltac ub_mod16 :=
  repeat match goal with |- context [?a mod 2 ^ 16] =>
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_up a (a - 65536)) by lia; rewrite (Z.mod_small (a - 65536)) by lia end.
Local Ltac ub_side :=
  try (open_ubt HUB);
  solve [ assumption
        | nf; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.srl_check0u; lia
        | nf; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.srl_check0u by lia; zcond_close
        | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
        | nf; zcond_close
        | lia
        | nf; ub_mod16; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.srl_check0u; lia
        | nf; ub_mod16; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.srl_check0u by lia; zcond_close ].
Local Ltac ub_close := try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => ub_side end).

Local Ltac zregs H :=
  destruct H as ((K11 & K13 & K14 & K15 & K20 & K23 & K27 & K2) & (P1 & P17 & P18 & P16) & P21 & P9 & P26 & P31).
Local Ltac z3regs H :=
  destruct H as ((K11 & K13 & K14 & K15 & K20 & K23 & K27 & K2) & (P1 & P17 & P18 & P16) & P21 & P9 & P26 & P31 & P29 & P10 & P30).

Definition ZPS : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  KP ++ SHP ++ [(21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1)); (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40); (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41)].
Definition SH40 : expr := EAdd (EShr (EAdd (EVar 32) (ELit 5940)) 3) (ELit 2147450880).

Local Ltac z_post HR Hfr tbv :=
  split; [unfold SendTree6a_1.Z3REGSA; split; [kregs HR Hfr|]; split; [sregs HR Hfr|];
          repeat split; first [solve [tbv] | reg1 HR Hfr]
         | fr_weak Hfr].
(*       , the both image: behind the code bi_valid stands in t4 and in a0, the shadow address of bi_valid in t5 *)
Definition Z3PS : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  KP ++ SHP ++ [(21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1)); (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40); (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41); (29, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35);
                (10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35); (30, SH40)].

(* ---- a run of zeros, its code: REPZ_3_10 (count k + 1 <= 10) or REPZ_11_138, from f + 0x494 to after the bi_valid
   store (f + 0xd38 / f + 0xe98), with bi_valid in t4 and a0 ---- *)
Lemma z10aA_lt : forall regs m0 m s regs0 n nl k,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> FRMS m0 regs0 -> ZREGSA regs n nl k -> 0 <= n <= mc -> 0 <= nl < 65536 ->
  2 <= k <= 9 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s (BL 17) ->
  16 - BL 17 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s -> let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (BC 17) (BL 17) in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x494)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xd38)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s2
    /\ (Z3REGSA R n nl k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s2) /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HAP HAS HCF HLb HPBL HRF HRP HRPs HRS HRSs HSP47 HSPH HUB HbC HbL Hmc.
  intros regs m0 m s regs0 n nl k (HB & HPu & HAG) HAG0 HF HR0 Hn Hnl Hk Hroom CC0. cbv zeta.
  pose proof (SendTree6a_1.FRMS_keep F mem0 mem S p PBL ds ra sp t mc RNG HH m0 m regs0 HAG HF) as HFm.
  destruct HFm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F64 & F56 & _ & _ & _ & F24 & _ & _ & F0). unfold cell in F64, F56, F24, F0. rewrite Z.add_0_r in F0.
  open_br HB HPu HAG HAG0. zregs HR0.
  pose proof (HbC 17 ltac:(lia)) as VC. pose proof (HbL 17 ltac:(lia)) as VL.
  assert (EC : pb (ds_bl_tree_fc ds) 17 = BC 17) by (apply pb_small; lia).
  assert (EL : pb (ds_bl_tree_dl ds) 17 = BL 17) by (apply pb_small; lia).
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - BL 17) (ds_bi_valid s)) as [CF|CF]; [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - run_open 200%nat [false; true; true; false; false; false; false; false; false; false; false; true; true; false; false; false; false;
        false; true; true; false; false; false; false; false; false; false; false; true; false]
        [RVal (ELit 0); RVal (EAdd (EVar 32) (ELit 2748)); RVal (EAdd (EVar 32) (ELit 2818)); RVal (ELit 0);
         RVal (ELit 0); RVal (EApp1 2 (ELit 17)); RVal (EVar 35); RVal (EAdd (EVar 32) (ELit 2816));
         RVal (ELit 0); RVal (EApp1 1 (ELit 17)); RVal (ELit 0); RVal (EVar 47);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (EVar 33); RVal (ELit 0); RVal (ELit 0)]
        ZPS [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; k; 0; 0; 0; SP; 0; ds_bi_buf s].
    6: obF_acc_pre. 42: (try symexF_acc; scm). 41: (try symexF_acc; scm). 40: (try symexF_acc; scm).
    39: (try symexF_acc; scm). 38: (try symexF_acc; scm). 37: (try symexF_acc; scm). 36: (try symexF_acc; scm).
    35: (try symexF_acc; scm). 34: (try symexF_acc; scm). 33: (try symexF_acc; scm). 32: (try symexF_acc; scm).
    31: (try symexF_acc; scm). 30: (try symexF_acc; scm). 29: (try symexF_acc; scm). 28: (try symexF_acc; scm).
    27: (try symexF_acc; scm). 26: (try symexF_acc; scm). 25: (try symexF_acc; scm). 24: (try symexF_acc; scm).
    23: (try symexF_acc; scm). 22: (try symexF_acc; scm). 21: (try symexF_acc; scm). 20: (try symexF_acc; scm).
    19: (try symexF_acc; scm). 18: (try symexF_acc; scm). 17: (try symexF_acc; scm). 16: (try symexF_acc; scm).
    15: (try symexF_acc; scm). 14: (try symexF_acc; scm). 13: (try symexF_acc; scm). 12: (try symexF_acc; scm).
    11: (try symexF_acc; scm). 10: (try symexF_acc; scm). 9: (try symexF_acc; scm). 8: (try symexF_acc; scm).
    7: (try symexF_acc; scm). 6: (try symexF_acc; scm). 5: L1SymSplitE1.l1sx_cut_sok.
    20: (L1SymSplitE1.l1sx_go; scm). 19: (L1SymSplitE1.l1sx_go; scm). 18: (L1SymSplitE1.l1sx_go; scm).
    17: (L1SymSplitE1.l1sx_go; scm). 16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm).
    14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm).
    11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
    8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
    5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_ob_fb; scm). 3: (L1SymSplitE1.l1sx_ob_vb; scm).
    2: (L1SymSplitE1.l1sx_ob_pins; scm). 1: L1SymSplitE1.l1sx_cut_sc. 60: (L1SymSplitE1.l1sx_go; scm).
    59: (L1SymSplitE1.l1sx_go; scm). 58: (L1SymSplitE1.l1sx_go; scm). 57: (L1SymSplitE1.l1sx_go; scm).
    56: (L1SymSplitE1.l1sx_go; scm). 55: (L1SymSplitE1.l1sx_go; scm). 54: (L1SymSplitE1.l1sx_go; scm).
    53: (L1SymSplitE1.l1sx_go; scm). 52: (L1SymSplitE1.l1sx_go; scm). 51: (L1SymSplitE1.l1sx_go; scm).
    50: (L1SymSplitE1.l1sx_go; scm). 49: (L1SymSplitE1.l1sx_go; scm). 48: (L1SymSplitE1.l1sx_go; scm).
    47: (L1SymSplitE1.l1sx_go; scm). 46: (L1SymSplitE1.l1sx_go; scm). 45: (L1SymSplitE1.l1sx_go; scm).
    44: (L1SymSplitE1.l1sx_go; scm). 43: (L1SymSplitE1.l1sx_go; scm). 42: (L1SymSplitE1.l1sx_go; scm).
    41: (L1SymSplitE1.l1sx_go; scm). 40: (L1SymSplitE1.l1sx_go; scm). 39: (L1SymSplitE1.l1sx_go; scm).
    38: (L1SymSplitE1.l1sx_go; scm). 37: (L1SymSplitE1.l1sx_go; scm). 36: (L1SymSplitE1.l1sx_go; scm).
    35: (L1SymSplitE1.l1sx_go; scm). 34: (L1SymSplitE1.l1sx_go; scm). 33: (L1SymSplitE1.l1sx_go; scm).
    32: (L1SymSplitE1.l1sx_go; scm). 31: (L1SymSplitE1.l1sx_go; scm). 30: (L1SymSplitE1.l1sx_go; scm).
    29: (L1SymSplitE1.l1sx_go; scm). 28: (L1SymSplitE1.l1sx_go; scm). 27: (L1SymSplitE1.l1sx_go; scm).
    26: (L1SymSplitE1.l1sx_go; scm). 25: (L1SymSplitE1.l1sx_go; scm). 24: (L1SymSplitE1.l1sx_go; scm).
    23: (L1SymSplitE1.l1sx_go; scm). 22: (L1SymSplitE1.l1sx_go; scm). 21: (L1SymSplitE1.l1sx_go; scm).
    20: (L1SymSplitE1.l1sx_go; scm). 19: (L1SymSplitE1.l1sx_go; scm). 18: (L1SymSplitE1.l1sx_go; scm).
    17: (L1SymSplitE1.l1sx_go; scm). 16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm).
    14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm).
    11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
    8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
    5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_go; scm).
    2: (L1SymSplitE1.l1sx_go; scm). 1: (L1SymSplitE1.l1sx_go; scm).
    all: ub_close. all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flushA)
      ltac:(z_post HR Hfr ltac:(first [bv_flush (29%bv : reg) HR | bv_flush (10%bv : reg) HR])).
  - exfalso; clear - CC0 CF; lia.
Qed.

Lemma z10aA_ge : forall regs m0 m s regs0 n nl k,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> FRMS m0 regs0 -> ZREGSA regs n nl k -> 0 <= n <= mc -> 0 <= nl < 65536 ->
  2 <= k <= 9 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s (BL 17) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s <= 16 - BL 17 -> let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (BC 17) (BL 17) in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x494)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xd38)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s2
    /\ (Z3REGSA R n nl k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s2) /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HAP HAS HCF HLb HPBL HRF HRP HRPs HRS HRSs HSP47 HSPH HUB HbC HbL Hmc.
  intros regs m0 m s regs0 n nl k (HB & HPu & HAG) HAG0 HF HR0 Hn Hnl Hk Hroom CC0. cbv zeta.
  pose proof (SendTree6a_1.FRMS_keep F mem0 mem S p PBL ds ra sp t mc RNG HH m0 m regs0 HAG HF) as HFm.
  destruct HFm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F64 & F56 & _ & _ & _ & F24 & _ & _ & F0). unfold cell in F64, F56, F24, F0. rewrite Z.add_0_r in F0.
  open_br HB HPu HAG HAG0. zregs HR0.
  pose proof (HbC 17 ltac:(lia)) as VC. pose proof (HbL 17 ltac:(lia)) as VL.
  assert (EC : pb (ds_bl_tree_fc ds) 17 = BC 17) by (apply pb_small; lia).
  assert (EL : pb (ds_bl_tree_dl ds) 17 = BL 17) by (apply pb_small; lia).
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - BL 17) (ds_bi_valid s)) as [CF|CF]; [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - exfalso; clear - CC0 CF; lia.
  - run_open 200%nat [false; true; true; false; false; true; false; false; false; false; false; false]
        [RVal (ELit 0); RVal (EAdd (EVar 32) (ELit 2748)); RVal (EAdd (EVar 32) (ELit 2818)); RVal (ELit 0);
         RVal (ELit 0); RVal (EApp1 2 (ELit 17)); RVal (EVar 35); RVal (EAdd (EVar 32) (ELit 2816));
         RVal (ELit 0); RVal (EApp1 1 (ELit 17)); RVal (ELit 0); RVal (EVar 47)]
        ZPS [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; k; 0; 0; 0; SP; 0; ds_bi_buf s].
    6: obF_acc_pre. 22: (try symexF_acc; scm). 21: (try symexF_acc; scm). 20: (try symexF_acc; scm).
    19: (try symexF_acc; scm). 18: (try symexF_acc; scm). 17: (try symexF_acc; scm). 16: (try symexF_acc; scm).
    15: (try symexF_acc; scm). 14: (try symexF_acc; scm). 13: (try symexF_acc; scm). 12: (try symexF_acc; scm).
    11: (try symexF_acc; scm). 10: (try symexF_acc; scm). 9: (try symexF_acc; scm). 8: (try symexF_acc; scm).
    7: (try symexF_acc; scm). 6: (try symexF_acc; scm). 5: L1SymSplitE1.l1sx_cut_sok.
    12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm).
    9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm).
    6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_ob_fb; scm).
    3: (L1SymSplitE1.l1sx_ob_vb; scm). 2: (L1SymSplitE1.l1sx_ob_pins; scm). 1: L1SymSplitE1.l1sx_cut_sc.
    25: (L1SymSplitE1.l1sx_go; scm). 24: (L1SymSplitE1.l1sx_go; scm). 23: (L1SymSplitE1.l1sx_go; scm).
    22: (L1SymSplitE1.l1sx_go; scm). 21: (L1SymSplitE1.l1sx_go; scm). 20: (L1SymSplitE1.l1sx_go; scm).
    19: (L1SymSplitE1.l1sx_go; scm). 18: (L1SymSplitE1.l1sx_go; scm). 17: (L1SymSplitE1.l1sx_go; scm).
    16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm). 14: (L1SymSplitE1.l1sx_go; scm).
    13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm).
    10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm).
    7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
    4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_go; scm). 2: (L1SymSplitE1.l1sx_go; scm).
    1: (L1SymSplitE1.l1sx_go; scm).
    all: ub_close. all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep)
      ltac:(z_post HR Hfr ltac:(first [bv_keep (29%bv : reg) HR | bv_keep (10%bv : reg) HR])).
Qed.

Lemma z10aA : forall regs m0 m s regs0 n nl k,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> FRMS m0 regs0 -> ZREGSA regs n nl k -> 0 <= n <= mc -> 0 <= nl < 65536 ->
  2 <= k <= 9 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s (BL 17) ->
  let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (BC 17) (BL 17) in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x494)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xd38)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s2
    /\ (Z3REGSA R n nl k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s2) /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HAP HAS HCF HLb HPBL HRF HRP HRPs HRS HRSs HSP47 HSPH HUB HbC HbL Hmc.
  intros regs m0 m s regs0 n nl k HCI HAG0 HF HR0 Hn Hnl Hk Hroom.
  destruct (Z_lt_le_dec (16 - BL 17) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s)) as [C|C]; [exact (z10aA_lt regs m0 m s regs0 n nl k HCI HAG0 HF HR0 Hn Hnl Hk Hroom C) | exact (z10aA_ge regs m0 m s regs0 n nl k HCI HAG0 HF HR0 Hn Hnl Hk Hroom C)].
Qed.

Lemma z138aA : forall regs m0 m s regs0 n nl k,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> FRMS m0 regs0 -> ZREGSA regs n nl k -> 0 <= n <= mc -> 0 <= nl < 65536 ->
  10 <= k <= 137 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s (BL 18) ->
  let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (BC 18) (BL 18) in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x494)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xe98)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s2
    /\ (Z3REGSA R n nl k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s2) /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HAP HAS HCF HLb HPBL HRF HRP HRPs HRS HRSs HSP47 HSPH HUB HbC HbL Hmc.
  intros; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SendTree6a_5h.z138aA_h; eassumption.
Qed.

(* ---- a run of zeros, its count bits: send_bits (k + 1 - 3, 3) / send_bits (k + 1 - 11, 7), through the bi_valid
   store to f + 0xfd8 ---- *)
Lemma z10bA : forall regs m0 m s regs0 n nl k,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> FRMS m0 regs0 -> Z3REGSA regs n nl k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s) -> 0 <= n <= mc ->
  0 <= nl < 65536 -> 2 <= k <= 9 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s 3 ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xd38)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xfd8)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (k + 1 - 3) 3)
    /\ (GREGSA R n 0 nl /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HAP HAS HCF HLb HPBL HRF HRP HRPs HRS HRSs HSP47 HSPH HUB Hmc.
  ltac2:(KReplay.run1z (kr_t_SendTree6a_5 ()) [] "#FP\p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1CQ1>g005TS1DQ!s%$g0062S1Ep,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsf6f5f4O9g007MS1Fg007hS1Gg008oS1Hg00:JS1I!uH71!s/-!s%5!sA+!uo&JO1S1KO1S1LO1!s$/S1M!s71!s;%NQ!tD9!s{%MO1S1O!s\5PQ!tz<!sT6Q!v;<f6f5O;Q!v/$:hS1R!vR/5O3g00<ES1Sg00=R!sa1O3S1Tf7f6O3O2Q!sI$>m!wA4spO4S1Up,3memf8!sx$@IS1V!sP%2spp,1tp,2mcf9f6O6g00AfS1W!sF+f;!x'%g00CFS1Xf8O1O7!u%%DhS1Yg00EDS1Zf7O2S1[Q1Yf7!sw$O2O2Q1FQ1[g00EbS1\f7!w4=!s%+!ze$]!v`1^!s/'_O1S1`!t$+Y!sv'!xl&af7O2!tP$!s?$1Q!{o%bO1S1!t^$g00F>S1d!wE&<!sM'!sf&e!v?$GYS1fQ1>!s%$fQ!{g$!ug%H3S1gQ1Hp,3RNGg00IAS1hp,2fxfBg00JHS1iQ1<!u]11!s21!zw+1!s54!~A$jO1S1k!us,lO1!s$9S1mg00JkS1nO3S1of@g00KGS1pO5Q!te'1Q!t`<!tf5!t9>qQ!t4%rf0Q1pO5S1sO4!wK$!~ZCAf0g00LaS1tf?g00N:S1ug00NWS1vf;!th$3O1O2Q1e!s'%3O9!w6%O4S1w!zI,1f=Q1Zf<O6Q16Q15O1S1xg00PSS1yg00PmS1zg00QMS1{!tD$RZS1|!xe$T8S1}O3S1~Q1y!#5Q$TXS20f3f1O2S21Q20fDf1O2O3!#5P$i201rpB1120O2O2O2i212m'pB0121O2i221R!s3$2O2!sX%!s+Gf0Q1GQ1HQ1NQ1PQ!~{?8f7!~{$Q!~v18O3Q1SQ1Tf:f9!~\%!sI39!sI+;f:!s2&!~c'<O3Q!~^8=f:O6Q!~Y/?f:f9f8Q1Xf<!~T&!}&$Zf;O2S2!|x$;!~J022Q1\f;Q!}Z1af;!}M%;Q!}=%Q!}8+@!x^$Q!|~7Q!|y-!{5+FQ1ofD!z@$Q!z@LEf0Q1tfCQ1uQ1vf?!z1<Q!z+1AQ1Zf@O6Q1xQ!yN'Q!y@%H!y@/!y;/!y5'!y0Y!x40;!x4+>f=!x42?!x4;@f=!x42Bf=f<f;Q1Xf?!x41>O2S23Q1Yf>!x413Q1\f>!x44>!x4%>!x44CQ!#69%U_!wQ03me!#:24dsp,2ra!u-1!xU%p,2HHfFfEfCf7f5OB!uZ9EfCO6!#3$$WAS24Q1HfFQ1vQ1u!sP$!#9\3KO1S25O1S26O1S27O1O1S28O2S29!#5p3jO1S2:O1S2;O1S2<O1O1O2S2=g00XIS2>Q!s%7g00XhS2?!t%%@O1S2AO1S2BO1S2CO1S2DO1S2EO1S2Fg00YGS2GQ1<Q20fDQ1iQ15!zU'!#6h$2H!yg$5!wW$!uY,!u#3k!t?%IO1S2J!tw%KQ2FQ!t'88O1S2L!t-&M!t-H!#8s$4O1S2NO1S2OO1S2P!#8f%2S2Q!t;9c!t3&R!t3H2Q!t'%SO1S2TO1S2U!t-'V!uC<2Q1bO1S2WO1S2X!t>&Y!uKK!sa$Z!#;$'2S2[!t8;2Z!wZ+\!t,G2W!wZ%]!t$'^!t$<!ug$_!t'&`!u2K!x5$a!u2/b!t0<!wv$!wT'd!t0?]!sq%e!w7<k!u}+f!txK!s%%!#B<$2gO1S2hO1S2iO1S2j!u3'k!u3<!}<$l!tC&m!yaK!t6$nO1S2oO1S2p!t6'q!t6<!~y$r!t6&s!uSKJO1S2tO1S2u!wP,v!v]<L!v]+w!t0>27!sn%x!t{<uO1S2y!sq&z!sq?I!sq%{!ta<1Q2t!wb%|!sv&}!sv?U!sv%~Q2FQ1vp,1Sg00Z1S30p,1t!sC$31!sc;!yu%32Q2F!#9c$!w$:;O1S33O2S34!t6,!wB-!#G\,!#46'1S35!s/'6O2S37!tT;pO1S38O2S39!t+$Z!sO;6O1S3:O2S3;!sO$I!tH0!s%;!{E$3<O1S3=!t]%>!}]+!tn&?O1S3@O1S3A!tJ;TO1S3BO2S3C!uyC11!~A$!t,,D!s1&2S3E!w%;:O1S3FO2S3G!t-51Q!sj/H!sj72rO2S3I!tj8!}9%JO1S3!s'$K!sr,L!t^;9O1S3MO2S3N!uf:!sr%O!sr,P!tf8LO2S3Q!uJ8!sb-RO5!tS3ZO2S3S!s_8!u7-TO5!|,$!s$J!#FTLKQ1ofI!#FTQJ!#FT$H!#FT%D!u&$!#FTEFQ1ZfE!#FT7Mf!u^$U!#FWFf0!vc&HQ2=!#3h/FQ!#@J4IQ!#?}1GQ!#?g4IQ!#?51GQ!#?#4IQ!#>R1GQ!#>44IQ!#=e1GQ!#=R4IQ!#=01GQ!#<r4IQ!#<K1GQ!#<54IQ!#;}1GQ!#;j4IQ!#;01GQ!#:r4IQ!#:E1GQ!#:/4IQ!#9]1GQ!#9J4IQ!#9:1GQ!#8|4IQ!#8l1GQ!#8Q4IQ!#8A$!#8&0IQ!#7r8IQ!#7_$!#7&0IQ!#6o6IQ!#6\$!#5a0IQ!#5N$!#4o0IQ!#4\$!#4A0IQ!#46$!#3c0IQ!#3P$!#3,0IQ!~z%!~_-IQ!~T%!~9U!s{'J!{?3H!{?6J!{?3H!{?6J!{?3H!{?6J!{?3H!{?6J!{?3H!{?6J!{?3H!{?6J!{?3H!{?6J!{?3H!{?6J!{?3H!{?6J!{?3H!{?6J!{?3H!{?6J!{?3H!{?6J!{?8J!{?:J!{?8J!{?8J!{?8J!{?8J!{?8J!{?8J!{?8J!{?5J!{?X!#:PLOQ1ofM!#:PQN!#:P$L!#:P%H!#:PJJQ1ZfI!#:P7Q!#Y~J!#:M'L!}g3J!}g6M!}g3K!}g$S3V!sN4V!sN3Y!ss6[!sK3\!sK6^!sK3`O2S3W!sN4b!sN3dO2S3X!sN4e!sN3f!tC6k!sK3mO2S3Y!sN4q!sN3s!ss6v!sK3w!sK6x!sK3zO2S3Z!sN4{!sN3}O2S3[!sN4!}y6M!}y:M!}y8M!}y8M!}y8M!}y8M!}y8M!}y8M!}y8M!}y5M!}yZ!sy'N!{&3L!#9k5N!{#3L!{#6N!{#3L!{#6N!{#3L!#9k5N!z|3L!#9k5N!zy3L!zy6N!zy3L!#9k5N!zv3L!zv6N!zv3L!zv6N!zv3L!#9k5N!zs3L!#9k5N!zp8N!zp:N!zp8N!zp8N!zp8N!zp8N!zp8N!zp8N!zp8N!zp5N!zpV!#9iLSQ1ofQ!#9iQR!#9i$P!#9i%L!#9iJNQ1ZfM!#9i7U!#9iSP!}@3N!}@6Q!}@3O!}@6Q!}@3O!}@6Q!}@3O!}@6Q!}@3O!}@6Q!}@3O!}@6Q!}@3O!}@6Q!}@3O!}@6Q!}@3O!}@6Q!}@3O!}@6Q!}@3O!}@6Q!}@8Q!}@:Q!}@8Q!}@8Q!}@8Q!}@8Q!}@8Q!}@8Q!}@8Q!}@5Q!}@X!sw'R!zI3P!zI6R!zI3P!zI6R!zI3P!zI6R!zI3P!zI6R!zI3P!zI6R!zI3P!zI6R!zI3P!zI6R!zI3P!zI6R!zI3P!zI6R!zI3P!zI6R!zI8R!zI:R!zI8R!zI8R!zI8R!zI8R!zI8R!zI8R!zI8R!zI5R!zIT!#8aLWQ1ofU!#8aQV!#8a$T!#8a%P!#8aJRQ1ZfQ!#8a7Y!#8aST!|q3R!|q6U!|q3S!|q6U!|q3S!|q6U!|q3S!|q6U!|q3S!|q6U!|q3S!|q6U!|q3S!|q6U!|q3S!|q6U!|q3S!|q6U!|q3S!|q6U!|q8U!|q:U!|q8U!|q8U!|q8U!|q8U!|q8U!|q8U!|q8U!|q5U!|qV!su'V!yz3T!yz6V!yz3T!yz6V!yz3T!yz6V!yz3T!yz6V!yz3T!yz6V!yz3T!yz6V!yz3T!yz6V!yz3T!yz6V!yz3T!yz6V!yz8V!yz:V!yz8V!yz8V!yz8V!yz8V!yz8V!yz8V!yz8V!yz5V!yzR!#7kL[Q1ofY!#7kQZ!#7k$X!#7k%T!#7kJVQ1ZfU!#7k7]!#7kSX!|J3V!|J6Y!|J3W!|J6Y!|J3W!|J6Y!|J3W!|J6Y!|J3W!|J6Y!|J3W!|J6Y!|J3W!|J6Y!|J3W!|J6Y!|J3W!|J6Y!|J8Y!|J:Y!|J8Y!|J8Y!|J8Y!|J8Y!|J8Y!|J8Y!|J8Y!|J5Y!|JT!ss'Z!yS3X!yS6Z!yS3X!yS6Z!yS3X!yS6Z!yS3X!yS6Z!yS3X!yS6Z!yS3X!yS6Z!yS3X!yS6Z!yS3X!yS6Z!yS8Z!yS:Z!yS8Z!yS8Z!yS8Z!yS8Z!yS8Z!yS8Z!yS8Z!yS5Z!ySP!#6uL_Q1of]!#6uQ^!#6u$\!#6u%X!#6uJZQ1ZfY!#6u7a!#6uS\!{{3Z!{{6]!{{3[!{{6]!{{3[!{{6]!{{3[!{{6]!{{3[!{{6]!{{3[!{{6]!{{3[!{{6]!{{3[!{{6]!{{8]!{{:]!{{8]!{{8]!{{8]!{{8]!{{8]!{{8]!{{8]!{{5]!{{R!sq'^!y+3\!y+6^!y+3\!y+6^!y+3\!y+6^!y+3\!y+6^!y+3\!y+6^!y+3\!y+6^!y+3\!y+6^!y+8^!y+:^!y+8^!y+8^!y+8^!y+8^!y+8^!y+8^!y+8^!y+5^!y+N!#6#LcQ1ofa!#6#Qb!#6#$`!#6#%\!#6#J^Q1Zf]!#6#7e!#6#S`!{T3^!{T6a!{T3_!{T6a!{T3_!{T6a!{T3_!{T6a!{T3_!{T6a!{T3_!{T6a!{T3_!{T6a!{T8a!{T:a!{T8a!{T8a!{T8a!{T8a!{T8a!{T8a!{T8a!{T5a!{TP!so'b!x]3`!x]6b!x]3`!x]6b!x]3`!x]6b!x]3`!x]6b!x]3`!x]6b!x]3`!x]6b!x]8b!x]:b!x]8b!x]8b!x]8b!x]8b!x]8b!x]8b!x]8b!x]5b!x]L!#51LgQ1ofe!#51Qf!#51$d!#51%`!#51JbQ1Zfa!#517i!#51Sd!{,3b!{,6e!{,3c!{,6e!{,3c!{,6e!{,3c!{,6e!{,3c!{,6e!{,3c!{,6e!{,8e!{,:e!{,8e!{,8e!{,8e!{,8e!{,8e!{,8e!{,8e!{,5e!{,N!sm'f!x63d!x66f!x63d!x66f!x63d!x66f!x63d!x66f!x63d!x66f!x68f!x6:f!x68f!x68f!x68f!x68f!x68f!x68f!x68f!x65f!x6J!#4;LkQ1ofi!#4;Qj!#4;$h!#4;%d!#4;JfQ1Zfe!#4;7m!#4;Sh!z^3f!z^6i!z^3g!z^6i!z^3g!z^6i!z^3g!z^6i!z^3g!z^6i!z^8i!z^:i!z^8i!z^8i!z^8i!z^8i!z^8i!z^8i!z^8i!z^5i!z^L!sk'j!wg3h!wg6j!wg3h!wg6j!wg3h!wg6j!wg3h!wg6j!wg8j!wg:j!wg8j!wg8j!wg8j!wg8j!wg8j!wg8j!wg8j!wg5j!wgH!#3ELoQ1ofm!#3EQn!#3E$l!#3E%h!#3EJjQ1Zfi!#3E7q!#3ESl!z73j!z76m!z73k!z76m!z73k!z76m!z73k!z76m!z78m!z7:m!z78m!z78m!z78m!z78m!z78m!z78m!z78m!z75m!z7J!si'n!w@3l!w@6n!w@3l!w@6n!w@3l!w@6n!w@8n!w@:n!w@8n!w@8n!w@8n!w@8n!w@8n!w@8n!w@8n!w@5n!w@F!~OMsQ1ofq!~ORr!~O%p!~O&l!~OKnQ1Zfm!~O8u!~OTp!yh3n!yh6q!yh3o!yh6q!yh3o!yh6q!yh8q!yh:q!yh8q!yh8q!yh8q!yh8q!yh8q!yh8q!yh8q!yh5q!yhH!sg'r!vq3p!vq6r!vq3p!vq6r!vq8r!vq:r!vq8r!vq8r!vq8r!vq8r!vq8r!vq8r!vq8r!vq5r!vqD!}YMwQ1ofu!}YRv!}Y%t!}Y&p!}YKrQ1Zfq!}Y8y!}YTt!yA3r!yA6u!yA3s!yA6u!yA8u!yA:u!yA8u!yA8u!yA8u!yA8u!yA8u!yA8u!yA8u!yA5u!yAF!se'v!vJ3t!vJ6v!vJ8v!vJ:v!vJ8v!vJ8v!vJ8v!vJ8v!vJ8v!vJ8v!vJ8v!vJ5v!vJB!|cM{Q1ofy!|cRz!|c%x!|c&t!|cKvQ1Zfu!|c8}!|cTx!xr3v!xr6y!xr8y!xr:y!xr8y!xr8y!xr8y!xr8y!xr8y!xr8y!xr8y!xr5y!xrD!sc'z!u{8z!u{:z!u{8z!u{8z!u{8z!u{8z!u{8z!u{8z!u{8z!u{5z!u{@!{mLp+01@Q1of}!{pR~!{p%|!{p&x!{pKzQ1Zfy!{p7p+01B!{sT|!xQ8}!xQ:}!xQ8}!xQ8}!xQ8}!xQ8}!xQ8}!xQ8}!xQ8}!xQ5}!xQB!sa'~!uc:~!uc8~!uc8~!uc8~!uc8~!uc8~!uc8~!uc8~!uc5~!uc>!{4PDQ1o!ya$!{7Qp+01C!{:$p+01A!{=&|!{=K~Q1Zf}!{=;F!{=S!tR%!xE8!uR%!xH6!s?&!xK5!s?&!xN5!s?&!xQ5!s?&!xT5!s?&!xW5!s?&!xZ5!s?&!x]2!s<&!x`>!se-C!ud;C!ud;C!ud;C!ud;C!ud;C!ud;C!ud;C!ud8C!ud<!{DPH!{D&F!{DUG!{D+E!{D%p!{O%!{GH!u9%1Z!x#$!{M;J!{MWE!xL;F!xL;F!xL;F!xL;F!xL;F!xL;F!xL;F!xL8F!xL>!sc-G!uI;G!uI;G!uI;G!uI;G!uI;G!uI;G!uI8G!uI:!zmPL!zm&J!zmUK!zm+I!zm,E!zmNG!zm&F!zm;N!zmWI!x1;J!x1;J!x1;J!x1;J!x1;J!x1;J!x18!%94:!sa0K!u-;K!u-;K!u-;K!u-;K!u-;K!u-8K!u-8!z7PP!z7&N!z7UO!z7+M!z7,I!z7NK!z7&J!z7;R!z7WM!wn;N!wn;N!wn;N!wn;N!wn;N!wn8!%,?8p!#B[$R!vu2NO3!%lZ$[IS3\!sC&+01O!zN$g00\aS3]Q1yg00^AS3^g00_US3_p+01Pf0O2Q3_!#KB$0O2S3`O3i232t'!v_$3Q1FQ!se$Q!s`$a3S3a!s`-a!s`-b!wA$!sZ&1y!&-}$bQS3c!s1%ciS3d!ti%1O2!tx%O3g00eNS3e!s?+!zRTU!zR&S!zRUT!zR+R!zR,N!zRNP!zR&O!zR;W!zRN!x,/Q!#3U$!wA'Q!wv%S!w<%`!w0/!sI,a!sI-!wS5Q!wN$Q!wI%R!wI/Q!wD%R!wD,!tG4T!tGET!tGHS!tG6!s:$!xcRY!xc&W!xcUX!xc+V!xc,R!xcNT!xc&S!xc;[!xcO!w/1V!w/EW!w/HV!w/6V!w/'!sz4X!szHW!sz6!s:$!x%P]!x%&[!x%U\!x%+Z!x%,V!x%NX!x%&W!x%;_!x%X!vb$Z!vbHZ!vb6!s:$!sU9[!sU6[O1!w7Pa!w7&_!w7U`!w7+^!w7,Z!w7N\!w7&[!w7;c!w7N!v=5]!v=6^O1f=!#6K/_!v|&!&'`%Q1X!uR$!u7%Y!s5,Q3M!|-'!sR'g00fkS3f!sW-\Q!s5+g00hKS3gQ1a!sb$S3h!sg+!sd&hhS3i!t=0!s5+!u-&!#;8Tf!x?&d!x?Ue!x?+c!x?,_!x?Na!x?&`!x?;h!x?O!wX1b!wX1b!wX8!wD&c!wS1cO1Q!wC2!w/&c!w>1c!w>3!t$4d!t$1d!t$<d!t$1d!t$/!x>Pj!x>&h!x>Ui!x>+g!x>,c!x>Ne!x>&d!x>;l!x>W!vY%f!vh1f!vh<g!vh1g!vh/p,3HLbg00jI!v,%!u~/!vG&!st&p,1SO2S3j!s5$!%|q&kQS3kO2S3lQ!}`%1IQ3=O1S3mO2S3nO2O2S3o!so/g00l_S3pp,1pO1O2S3q!sy%Q!s:'!tn'S3rQ3nO2S3sO2S3t!#HB$n2S3u!uF$l!sX+!uW&r!ts%O2S3v!sS&LS3wp,1!%v\'!%z{$xQ2LO!#>>$!sD01!%yC0!%{+%<!%z~$yO1S3zO1S3{O1S3|!s<%}O2S3~Q1a!svA1Q3z!%wu%1S40O2S41!sE$7O1S42O3!s`'!u{23!x~%S43O2S44O2S45!{fPo!{f&m!{fUn!{f+l!{f,h!{fNj!{f&i!{f:21!#>PNoQ45!w%$tQ44!uzO23!uz%21!uzT22!uz'20!uz,l!uzNn!uz&m!uz;5!uzO!uq%FQ3vQ43!uzP7!uz&5!uzU6!uz+4!uz+20!uzM22!uz%21!uz;9!uzOvQ43g00o[!&KRG!u7$!uo$!wL%<!~w$10fS46!sg0!sN$!sa'+025O8!sQ%27S47!#V=$!sH&!sD$!wN%e!s3%1!sQ%3GS48!sQ-p!sQ-!t$$!tr++026!#V\%14VS49!t++Q3k!#3Q$!s:&!~p4Q1=g015`S4:!vf$A!sz&f0O1g0169S4;Q1@O1S4<O3O1S4=Q!sQ++028f1O1Q!sB%!w8%i241x!w=$4!w=%!s$'!tU$!vE47!vE/6!vE$Q!v@+7!v@'6!v@/6!v@$Q!v;+7!se,!v;97!uz/7!v667!v67Q!ua29!ua4!u\5!|TP<!|T&:!|TU;!|T+9!|T,5!|TN7!|T&6!|T;>!|TN!xD59!xD/8!xD2:!xD'9!xD/9!xD2:!se'9!xD::!x0/:!xD6:!xDG<!xDH!u4-;!u4':!u4/:!u42;!u4':!u4:;!tx/;!u46;!u4G=!u4D!zPP@!zP&>!zPU?!zP+=!zP,9!zPN;!zP&:!zP;!$/BN!wt+=!wt'<!wt/=!wt2>!wt'=!wt:>!w`/>!wt6>!wtG@!wtF!tq'>!tq2?!tq'>!tq:?!t]/?!tq6?!tqGA!tqB!yeP!$,a%2!$,aT2!$,a'2A!ye,=!yeN?!ye&>!ye;!$,jN!wY%@!wY2B!wY'A!wY:B!wE/B!wY6B!wYGD!wYD!tb-C!tb'B!tb:C!tN/C!tb6C!tbGE!tb@!y;P!$'X%2!$'XT2!$'X'2!$'X+2!$'XM2!$'X%2!$'X:2!$'XN!wJ+E!wJ'D!wJ:F!w6/F!wJ6F!wJGH!wJB!tG6G!t3/G!tG6G!tGGI!tG>!xiP!$%T%2!$%TT2!$%T'2!$%T+2!$%TM2!$%T%2!$%T:2!$%TN!w/4I!vs/J!w/6J!w/GL!w/@!sq'K!t,6K!t,GM!t,<!x4P!$#Q%2!$#QT2!$#Q'2!$#Q+2!$#QM2!$#Q%2!$#Q:2!$#QN!vY%M!vm6N!vmGP!vm>!so'O!soGQ!so:!w\PT!w\&R!w\US!w\+Q!w\,M!w\NO!w\&N!w\;V!w\TQ!vWGT!vW:g016!#U7LS!vU$p!yl$<Q!$+4,2SQ3xQ2F!#d'$2RO!$MI-!sF%!#aO&MO2S4>Q!#7o,!sQ43~Q2@!#eG$!sq841Q2B!#k#$!sF%g017hS4?!sh,!t%&!w`'Q2>Q2?!v@'g0191S4@!#q:'!sl$2O7O!#>v,!t>+T!uQ0S!t^4TQ!uE@T!uE0!se8!uE-!sF%!u@+T!u@BQ!u;/S!u;/!{xP!$#p%2!$#pT2!$#p'2!$#p+2!$#pM2!$#p%2!$#p:2!$#pN!vt+V!w{0U!w<4W!w{AW!w{0V!se7!w{-V!w{1W!w{OV!w{1!t2-X!tqAX!tq0W!sF6!tq/W!tq1X!tqOW!tq,!ylP!$%[%2!$%[T2!$%['2!$%[+2!$%[M2!$%[%2!$%[:2_!ylWZ!wYA[!wY0Z!sF6!wY/Z!wY1[!wYOZ!wY/!t0-\!tP0[!tP4\!tP0[!tP1\!tPO[!tP'!y%P!$'M%2!$'MT2!$'M'2!$'M+2!$'MM2!$'M%2!$'M:2c!y%W^!w80]!w84_!w80^!w81_!w8O^!w8,!t--`!t-0_!t-1`!t-O_!t-%!x>Pe!x>&c!x>Ud!x>+b!x>,^!x>N`!x>&_!x>;g!x>Wb!vn0a!vn1c!vnOb!vn%g01:IS4A!si&d!u<$+02cp,1tfVO6!t,,dQ1vQ31Q1aO2S4BQ42Q2@g01;WS4C!&|/$!t0'a!si+!uI$7g01=0!sm&e!t1'dg01>>S4DfW!t5/e!#Bj'0Q4DO1O2S4E!t;%Q4C!s9$!t5'_!te%4D!t4%Q!u=+f!t2'eQ4DfX!t,/fQ1vQ4E!u<$!s|9a!s_'!u2+?^S4F!$9='!t+$tO2Q3^!s},hQ!v0'Q!v'1f0O2S4GO7i251a!xB$5f!$Hf'!sp%S4Hf|!'#i%!ty-g!sz;Q4H!uf%F!$?}'2g!u#$!tb0iQ37!sf&1!'%c$Z!$#_$IQ4GO7!tZ,!$J|$!sg$S4Jp+01B!wA%!t[-h!ss,4I!tU'J!tU/a!u~&!tU3j!yN$7!yN&K!sk-!tS0a!tS/Lf~!tP4iQ!sc0!tP%L!wi&@:S4MQ1aQ3mO2S4NQ1\Q1Z!tB&O!$/1&mO2!s?&3nO!'@%%S4P!s/'Q!sN&!s\%Rg01@bS4Sg01A>S4T!t,%f1O3pB0000i262H!xA%6S4UQ4RQ4S!t9'!t-+!~9$6S4VQ!to%!wQ&:O1S4WO1S4XO2S4YQ!tt+4X!tt,gQ1a!s7$S4Z!u#,[!s/'\!tB&!tj%4X!tj,!td']!td0!sk,!td'^!td&!#Lg$_!tT,3M!tT,hO2S4`!tC'a!s/'b!tL03M!tL5c!v21h!tL3df1g01AbS4eg01B<S4fg01BbS4g!wN'O2Q4OeS4hO1S4iQ4af4Q4hO1Q4[f7!s0$S4jQ4PQ1Dg01CCS4kg01CcS4lO1g01DOS4mQ!s3'oS4nQ1Df1O2S4og01EMS4pQ1D!sE$EkS4qg01FOS4r!s;'G:S4sg01GYS4tQ4tg01H9S4ug01HYS4v!tG%IDS4w!s1&gS4xQ1DQ13O2S4yg01JJS4z!s9$!'&u'!'1f&4{O2O3g01JmS4|Q!sk$!s+'yQ!s\%36O2S4}O3!s6&!z^%~O3O4g01KTS50!{k$L4Q!u-&Q4uO2S51g01LVf0f2Q4eQ1zg01MHS52O2S53Q1y!s9&hf0f2O2Q52O3dg01NT!t4$Zf1O3O4S54i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!xu$:!sr$y!s+$vf0Q4{O2Q1v!s3%36O2!xU%3!y&$:f0p,1SO1i2;7__arith!sz$;i2<9__sat5946!s9$<i2=!s9+4!s9$=i2>!s9+2!s9$>i2?!s9+1!s9$?!s?'@!s?+3!s9$@!sk'A!s?+5!s9$A!t?%!u=+p,1S!u?$S55Q4K!x-$O3S56!w}$K!s+$!#4e&lf0!#4d1g01OQS57p,2dsO1O2S58O7i2B1z!vP$Bf1Q55f0!#5S-kQ55!sm,58O7p,3HmcQ1!$<H'2mcO2S59!}l$v!s6$!#@>,!#98&O2S5:O2S5;p,3HCFg01Q5!#AF$!'Kt&!#ZP1p,2spg01RVS5<!'MU%!tC$5<!sA$O2Q1Y!s0$Q!$=A%5=Q!$:c,!'KZ%5<O2S5>Q5<O3S5?Q!#_A$!tC$Q!s=+@!s_$!$=/&5>!t&,p!$='&5A!sG'r!sG0!#Le+!sL$BO2S5CO2S5DO2S5E!#DgN3!$89%3!$89T3!$89'3!$89+2!$89M2!$89%2!$89:3!$89N5=Q5EQ1FQ5?Q5D!uzP!$89%3!$89T3!$89'3!$89+3!$89M3!$89%3!$89:3!$89N!uq&FQ5@Q5C!uzP;!uz&9!uzU:!uz+8!uz,4!uzN6!uz&5!uz;=!uzO!uq%FQ5AQ5B!uzP?!uz&=!uzU>!uz+<!uz,8!uzN:!uz&9!uz;A!uzOAQ5Bg01T8!u00!'ZBWO=Q!#6w%vQ!'It&g01UUS5FQ4!#6l-O2!#=U$5G!sX&!#IA'!#D7$!'FN-!'R2,1O1S5HO2S5I!s^$!$ks$1V2S5J!t@+!#>G$5KQ1ZO3S5L!t_$!$JK,!'NV'1S5M!s\+!v?%O2S5Ng01VRS5Op,!$K}8!sl%;!td/!st%Pg01X3S5Q!#p{$!$O6-Q5PO2S5RQ4ZO2S5SO2S5TQ5!#pO2p,3HAP!se&q!#7v%!sY%UO2S5Vp,4HSPH!t#%g01YYQ5<O2!#9i%S5Wg01[3!x9ep+03Bg01\R!sriC!sw$p+033!~Q$OAO?g01^7!st2+03!$'q$g01_SS5X!#>$$3C!vc'4Q!s:,!v[2O!#sYO3!$'0%3!$'0T3!$'0'3!$'0+3!$'0M3!$'0%3!$'0:3!$'0N!v/+E!vC6F!vC6Fg01`gS5Y!td+p+03!#}{$g01bFS5Z!sA$!s<$2!|y'=!tj&IQ2dO2g01ccS5[Q1ZO1!zp%!sK2RO2Q5[!v<&!'KO,!sU:z!sU$!v<$!sH9!'WH'3<O1S5\!'WC$5]!s^+B!s^B11Q2n!}a%^!sc&_!tr&X!vJ$!sB%`!sk@2NO1S5a!sf&bO2Q!sW%!sT:iO1S5!'_P%5d!v0'g01dmS5eQ41!$Z{&eO2S5fO2S5g!#3{3!s%C3@!#4;2!#4G0h!s,%iO2S5jO1S5k!$XK&!s$'!|HP!$-g%3!$-gT3!$-g'3!$-g+3!$-gM3!$-g%3!$-g:3!$-gKp+036Q!{k2K!xj5L!yW-!v[$!'bY%5m!x<%5\O1S5n!s_@2tO1S5o!s_&p!s_%3~O1S5q!s_AnO1S5!'bc%5s!s_%4>O1S5t!s_AhO1S5u!s_&v!t@&xO1S5w!s_72`!t&&!y@$x!sI8!ug&3MO1S5y!sI8}!v2&!{]$z!{~2!tm+!|L'{!sT%29O1S5|!zR1Q1FQ!#45+M!#454MQ2!|^'!#407M!#401H!#40@M!#40-G!sH9!#3r,F!sH:!#3W/J!}-%}!sP8bO2Q!sA%!s>1!uK$!}Wa!$42%3!$42T3!$42'3!$42+3!$42M3!$42%3!$42:3!$42K!sH%f0!v?0NQ!}-%!|~6OQ!|h%q!sA8!|J$t!sA8!|+$!{|6!'5x$Q!{t7!'4|$Q!{l7!'3[$Q!{d4OQ!{V%!{N6!sM/P!u<=P!u<=P!u<=P!u<=P!u<=P!u<:P!u<7Q!}b0Q!uK5Q!}bBQ!}b2L!}bAQ!}b/K!sH9!}b-J!sH:!}b0N!}b%~!sP8!}b$~!v%2Q!}bh!$:8%3!$:8T3!$:8'3!$:8+3!$:8M3!$:8%3!$:8:3V!}b`R!{1=S!{1=S!{1=S!{1=S!{1=S!{1:S!{1;!sK/T!tw=T!tw=T!tw=T!tw=T!tw:T!tw5Q!}$0U!u-5U!}$BU!}$2P!}$AU!}$/O!sH9!}$-N!sH:!}$0R!}$$60!sP8bO2Q!sA%!s>1!}$fX!}$&V!}$UW!}$+U!}$,Q!}$NS!}$&R!}$;Z!}$`V!zl=W!zl=W!zl=W!zl=W!zl:W!zl9!sI/X!tZ=X!tZ=X!tZ=X!tZ:X!tZ3Q!|F0Y!ti5Y!|FBY!|F2T!|FAY!|F/S!sH9!|F-R!sH:!|F0V!|F%!sP9!|F$1!u}2Y!|Fh\!|F&Z!|FU[!|F+Y!|F,U!|FNW!|F&V!|F;^!|F`Z!zO=[!zO=[!zO=[!zO:[!zO7!sG/\!t==\!t==\!t=:\!t=1!{d1]!tL5]!{dB]!{d2X!{dA]!{d/W!sH9!{d-V!sH:!{d0!$0|$62!sP8!{d$2!u{2]!{dh`!{d&^!{dU_!{d+]!{d,Y!{dN[!{d&Z!{d;b!{d`^!z2=_!z2=_!z2:_!z25!sE/`!sx=`!sx:`!sx/!{&1a!t/5a!{&Ba!{&2\!{&Aa!{&/[!sH9!{&-!tA:!{&1^!{&%3!sP8!{&$3!uy2a!{&hd!{&&b!{&Uc!{&+a!{&,]!{&N_!{&&^!{&;f!{&`b!ym=c!ym:c!ym3!sC/d!s[:d!s[,!zH1e!sj5e!zHBe!zH2`!zHAe!zH/_!sH9!zH-^!sH:!zH0b!zH%4!sP8!zH$4!uw2e!zHhh!zH&f!zHUg!zH+e!zH,a!zHNc!zH&b!zH;j!zH`f!yP:g!yP;h!yP5h!yPBh!yP2c!yPAh!yP/b!sH9!yP-a!sH:!yP0e!yP%5!sP8!yP$5!uw2h!yP=!v,/i!v,5i!v,Bi!v,2d!v,Ai!v,/c!sH9!v,-b!sH:!v,0f!v,%6!sP8!v,$6!v,2i!v,9!|UPl!|U&j!|UUk!|U+i!|U,e!|UNg!|U&f!|U;n!#zbN!xm+k!xm5lQ2H!w2%5gO1S67!w'5l!#o`,aO1S68!#my$69!s_&eQ3~Q5fO2S6:O1S6;!sj72Y!sT+4>!sT&<O1S6=!x&2!t='3M!t5&>!t5,x!s_&?O1S6@!#A;8m!{7Bm!{72h!{7Am!{7/g!sH9!{7-f!sH:!{70j!{7%A!sP8!{7$A!v32m!{7e40!{7&n!{7Uo!{7+m!{7,i!{7Nk!{7&j!{7:42!#8f_n!{+%!z|7oQ!zf$!zS7o!zS%!z@4oQ!z2$!yw:40!sx<40!sx940!sx/!s[31!zoA41!zo2l!zo@41!zo/k!sH9!zo-j!sH:!zo0!$'`$6B!sP8!zo$B!uh21!zof4!zo%42!zoT43!zo'41!zo,m!zoNo!zo&n!zo;6!zo_42!yZ=3!yZ:3!yZ?4!s[:4!s[,!sY35!z5B5!z5140!z5A5!z5/o!sH9!z5-n!sH:!z5/42!z5%C!sP8!z5$C!uf25!z5f8!z5&6!z5U7!z5+5!z5+41!z5M43!z5%42!z5;:!z5`6!y=:7!y==8!y=B8!y=23!y=A8!y=-4!sH:!y=,41!sH:!y=05!y=%D!sP8!y=$D!uf28!y=;!se19!urB9!ur24!urA9!ur/3!sH9!ur-!sj:!ur16!ur%E!sP8!ur$E!ur29!ur7!|/P!%[T%4!%[TT4!%[T'4!%[T+4!%[TM4!%[T%4!%[T:4!%[TN!v5/;!xZB<!xZ27!xZA<!xZ/6!sH9!xZ-5!sH:!xZ09!xZ%F!sP8!xZ$F!xZ2<!xZ9!sc1=!uP28!uPA=!uP/7!sH9!uP-6!sH:!uP0:!uP%G!sP8!uP$G!uP2=!uP5!{&P!%\-%4!%\-T4!%\-'4!%\-+4!%\-M4!%\-%4!%\-:4B!{&Z?!x82:!x8A@!x8/:!sH9!x8-9!sH:!x80!+vC$6H!sP8!x8$H!x82@!x87!sa1A!tw/;!tU7A!tw/:!sH:!tw0>!tw%I!sP8!tw$I!tw2A!tw3!z/P!%\P%4!%\PT4!%\P'4!%\P+4!%\PM4!%\P%4!%\P:4F!z/ZC!w_/=!w=7D!w_/!sH;!w_0A!w_%J!sP8!w_$J!w_2D!w_5!s_1E!tS/>!tS7E!tS2B!tS%K!sP8!tS$K!tS2E!tS1!y2P!$X=%4!$X=T4!$X='4!$X=+4!$X=M4!$X=%4!$X=:4J!y2ZG!w;/@!w;7H!w;2E!w;%L!sP8!w;$L!w;2H!w;3!s]1I!t/2!$VC$6M!t/5I!t/&M!t/2I!t//!xBP!$T7%4!$T7T4!$T7'4!$T7+4!$T7M4!$T7%4!$T7:4N!xBZK!vo2HO!#Ho7L!vl%!sM+I!sM'!sJ1!vx/!sg1M!sg2J!sg6!$NM,!w_P!$N?%4!$N?T4!$N?'4!$N?+4!$N?M4!$N?%4!$N?:4R!w_ZO!vO2L!vO6P!vO,g01eJQ1uQ3M!u&$S6N!s_&NO1O2g01elS6OQ1\Q!s@1Q1Y!s5,Q6N!sR$fPS6P!sO2O3Q!s:/O!sc%zQ!s{2P!s{1P!s{&!x?PW!x?&U!x?UV!x?+T!x?,P!x?NR!x?&Q!x?;!+PwL1!v70QO1O2p+04>g01fmS6Q!#it+R!%3e&xO2S6!%3s&!sB%T!s4&6?O!,Q@/S6UQ4NQ4QQ4UQ!%7A+!xj$V!%5[+!s7%W!%5^%!sy%X!sh'Y!s/'Z!%5^/1e!%5^36[!sH&6T!up-6S6\Q4YQ4\Q4]Q4^Q6QQ41!t4&]!tP&41O2S6^Q!u@+5g!u@3_Q6Q!#n1+`!v+'~O2S6a!s_,6:!s_3b!t@$!#n<&c!t@'>O2S6d!s_-<!s_3eQ4_Q4bQ4cQ4dg01g^S6f!$u+16g!tW'!s=&O2Q4!wq'5KO2S6h!s|1if2!%7v$6jQ4af8!s3&kQ4[f;!s3&lQ6Yf>!s3&m!%8E$Q4kQ4lO1Q!%86%Q4oQ!%7z+hOS6n!%5m+sQ4t!s%$uQ4q!s=9!%7x%i3S6o!t,$!%7&$MO2S6p!%7$&!y/$qO3S6rg01iVS6sQ4yO4Q50O7S6tQ4;Q4tO1Q6tO8Q51Q5!%4P$7!%6/$!%5~$!y5$:S6u!sy$\Q6Nf0O2S6v!s3&!xj$w!yI-:S6xf0!{z&dO1fBO2S6y!%5x&C!%4e&5!%5R$Ci2D!s9+0!s9$Di2E!%53'!tU%E!%5R,!%5q%!%5d-!%5W-i2F!sc+!u@%F!si%i2G!s?+9!s9$G!t='H!tP+!%6|$H!ti'I!s?+!%6|$I!~P0RO1O2eO1!$y6$!%^h$4R!yt&!#4f$O2g01j=S6zg01j^S6{g01klS6|Q1Hp+04Tg01m8S6}p+04Vg01nBS6~!xM%n_S70Q1Dp,1SQ!s0$!%MT+!s5&!tA$S!s6+!tf%!s6,3!s/&!%6h$!s1%+04Q!sU'Z!s:,P!s1,O!sE2!s/629!s833f!tI'4k!zp$O3!s$Ag01o?S71O3g020LS72!#83$!%K5$73g021hS74O4S75O3S76g0232S77Q1}g024@S78g0252S79Q!,[99!s%^FO1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7!sg$GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7Ug026@S7VQ5rO1S7WO4S7XQ70Q6{Q!v/'7NS7YQ7V!$pR$7ZQ7UO4S7[!sM%g028@S7\Q!vKD!tA%]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gQ3:Q2FQ7VQ3!v3$hO4S7i!tt29NS7jg02:@S7kg02;NS7lg02<:S7mQ3Mg02=HS7nQ79Q!t:%oQ7!%c?$2Q3!,`J$7!&SV$7qO2S7rg02>VS7sQ7UQ7Vg02?dS7t!#>N$1O2O3S7u!si$ZO1O4S7v!t`'\g02@BS7wQ!t=&!wA$x!u7$}!t0%y!#6E$7zQ5i!v=$?O1!sr/{!uT/Q7j!sB'!sJ/|!t>+Q7xQ3}Q2@!wK,!vY%}O1S7~O1S80O4S81!wy+APS82g02B^S83Q!tx&!tp%MO1S84O2S85!ts%86Q5!#}x$1Q!$zC%87O3S88Q83!tI$!$cT$!%0L,3yO!$zw+89O3S8:O2S8;!u%,!s|%!uq58<!sJ'!uV'82Q!tr3B!vd$8=!to&>Q5iQ!tb%?Q!t8%@!t8->!t8:A!t83!vh&B!z+$9Q!|7$8BO4S8C!sH1M!sH'RO1S8DO4S8E!wx1YQ7nQ8DQ8BO2S8FQ!sK%G!zs2CjS8HQ7sg02D\S8I!xU+8DO2S8JQ8IQ8F!zf'!z7$S8KO2S8LO2S8M!uD/N!tO08HQ8D!sE/O!vl38F!v\&P!v\,Q!v\&R!v\-P!v\:S!wn:z!su,TQ83!t6$ZQ1aO3S8UO2S8V!sV-T!t?&W!ss78Q!sW%X!sC7?!sC&Y!sC7:!sC&Z!w[7FQ!va%[!w[&\!vW37sQ!wA&[!sQ&]O2S8^!ut/_!t<'!vv5[!vv&`!v#,a!u]&b!sS-a!tr&c!w2-`!w2:d!w2:!{z-40!{z%e!tL&f!tL,g!t8&h!sc-g!t`&i!tL-f!tL:j!tL3!{l%40Q2B!#8[$8k!w/1jQ7mQ33g02EjS8lQ3FQ7ng02G8!#4w+UO2Q!#3n$mO2O2S8n!s[%Q8mO2S8oO4S8p!x-4ZQ8nO4S8q!tb4!|a&HFQ8l!sm$!tE&!#7e$Q7t!%'f$8rO1!t>%sO2S8t!u7&u!sv,4kQ6{O1O3S8vO3S8wO3S8xO3S8yO3S8zO3S8{O3S8|O3S8}O3S8~O3S90O3S91O3S92O3S93O3S94O3S95O3S96O3S97O3S98O3S99O3S9:O3S9;O3S9<O3S9=O3S9>O3S9?O3S9@O3S9AO3S9BO3S9CO3S9DO3S9EO3S9FO3S9GO3S9HO3S9IO3S9JO3S9KO3S9LO3S9MO3S9NO3S9OO3S9PO3S9QO3S9RO3S9SQ6RQ!#Or16VQ6ZQ6[Q!#N]2]Q6_Q6`Q6bQ6cQ!#Lt0Q6gQ6iQ6jQ4aQ6kQ4[Q6lQ6YQ!#KlEQ!#Kg9!#Jd,!#Kr>!#KY%5rO2S9Tg02I8S9U!#KT+!#KFBQ1DQ6vQ1YQ5rf1!#OR,12:!#K3'eO1fCO!#Ju$;!#I8$!#IW$!#Iv$!s+$!#JaG!s+$F!s\-G!sn-H!t$-IQ1Yg02I_S9VQ75Q7WO2Q!s1&UO2S9WO2eQ!#Ib+!s?$XO4eQ6z!{'$6Q7[Q9R!xP~!xP-p-0!xSXg02JiS9X!sB:KMS9Y!sB7f3O6S9Z!y/ByQ9UQ6p!#QM&9[O7S9\!ylJ!sc$!yr&\O2S9]!ygJi2J4__p!%a5$JS9^!v;&1Ff1Q1Yf0!#SS$9_O2S9`Q1Yf1!t0$!z7/!s+$JS9af0!#Z&&!zF'O2!s2,p+033O!#PN$!zU~!zU2Q9W!zH'ZO2S9b!zH6[!zH1iQ9Qg02L1S9c!sN+!'?~&Q3Ap+037Q!%aw$3AQ!%da'3Af0O3!vh$B!#4Z~!#4Z,!{&2g02MES9d!y>&!{4&!#4?E3AO2S9eQ4|Q9e!yQ&!yO;!ud+Q3AO3f!#WR$!x?~!x?05J!tG$gQ1aQ5FQ2Lg02McS9f!#Q^$9gO2S9hO2S9iO2g02NCS9jQ3AQ9ig02NfS9kQ1!&{u'!ul$lQ1\!sH%O2S9m!#lA$!s<+!t9-!,qj$9nO2S9oO2S9p!t1$OQS9qQ9lQ9m!s+$pg02P:S9r!s4$lQ4ep-0Q9lO2O3g02P`S9s!yK$DQ1\Q1Df!#bY$4!s4%Q1Dg02QES9tQ1\f1f0O2O1i2K1y!sM$K!sS%S9u!wH%Q4e!x/'Q9iQ9og02QcS9v!t1'!s%-3g!t=0!s18!sJ$!y/$e!tY%RIS9w!tg+RlS9xQ3g!tg&4O2i2L1m!sc$Li2M1n!s1$MS9yQ1aQ1a!tn&1aO2S9zQ9hQ9nQ!tl85F!tlE!sJ$!tl+Q!tg'Q9xQ5F!tb,!t]%!tX'{!x&%!sZ&!x3%|Q9g!yT%SPS9}g02T5S9~!t\,9fQ9f!tT:9~!tN'ff0O!#j$&4S:0Q2!y?$9|O<S:1OBOBS:2O<O6!~nr!#iz$!zI$:3!#iz+9nO!%xW&9o!#7K&S:4!s/'5!#it/9n!#it3:6!%xT/!sk,!#i|%:7Q4iQ:4f5!#fV$:8Q4aQ6lQ4[Q6mQ6YfA!s?&9!#4M5Q!#4H2!#<:8!#4_F1ZO2S::Q9U!#4_,!s^@9eQ6sg02TTS:;!so$~Q1<O3S:<!#;r&!#5I=!~p433O2S:=O2O2!#5Y&i2N!#dU'!sk%N!#4j,D!#5H,!#5`$!#5lk!s+$Ni2O!tM+!%ua$OO4O3O6S:>O8Q1fQ4m!&xt$:?Q:?!#zW&?Q:?O1S:@g02U7S:!&0f%4U!$6K$Q9VQ!#ek$WQ6!|-$!#eaGT!#ea1T!#eaBRQ!#ea4Q!s1,PQ!#ea[TO!#eaKQ71O3Q73Q74O4S:BQ7gO2S:CQ3:O2O1Q2FO4g02V=S:DQ:?f0O2S:!$E<&Dg02V_S:Ff0O1Q9VQ:BQ7hO2O3O2i2P2bs!|s$P!#?g5i!#?g0vQ9Pg02W\!#xJ,HUBO3S:G!#<l%5!&]F$2LO2S:HQ1ZO3S:Ig02Y6!s[5J!~r%p!'77$:Kg02ZP!sM5L!&+r&!%wC'S:Mg02[k!sR5!&1'%g02]G!sT,Og02^U!sT5P!sT+`2S:Q!sW,Rg02a>!sW5S!u]+Q!sU'!ub&T!ub&U!#B_%5J!#{E+UQ7pO2S:VQ1`O2S:W!&/5$:X!y+$!wi&b[S:YQ7lf0g02chS:!#F,&ZO1Q!#d]&2O3!t6$!wx$BS:[!t<&:WQ:[g02dFQ:W!s^&YO1!#8+%6f!t|3\!#6G%!uj,!s7&!sE%!#y0&:T!#w]1:!&1b&5uO2!#8-+!s4$!&35-5uO2S:_!#89+!&1p%!#86/5u!#862!#83/!se,!#83$Q6f!yr-aQ3jQ!tw,H!tw3b!#Fb~mQ4PfB!#9H%cQ:`Q!#TKW!#9]W~Q!#TG-S:d!#NAL1cO2!s^+eO7S:f!#O-'!tZW!#;-$!#{$%!&3507pO2O3S:g!tI'!{_$hO3S:i!tQ+j!t,BiQ6sQ!#;[+0Q2hO1O3!#;]'!#W<F!#G{%a!#5j$k!#PJ$1cO2S:lO2S:m!#HE+!}f$f1!u2$!u#&nO2S:oQ1\Q:n!zO$!#X%2p+04lp+04]!#X#/O!#;M,!#K=}!s+$!#=c$Oi2Q!#<U'!&4K$Qi2R!s9+!v=%!#Wp&:\Q:^Q:aQ!|6~!|6&!|%~!|%2!zM%!|%-pQ9[O7S:q!{L+:q!yJNZ!yJ%rQ9_O2S:s!s>,1O2S:t!#Vt$3MO2S:u!#^29m!#V^$;!#^5~!#^54!s+$!y-&O4Q:XQ9jQ:WQ3h!xn~!xnp!#4HD!#3DT19O1O3S:v!#3GO!#3$$!~c+!'QQ$!~c5i!#=A$!xU~!xUB3O6Q5JQ:V!#?C%wg02eaS:xQ:VQ:W!xg~!xgY!x'AgQ!&E_':iQ:h!#8D'!}tF!&Cn+!#BU$yQ1vQ1uQ:yQ1`!#8%%O3!x'0O!$2v$!w~~!w~@!u%%:YQ7lQ:wQ!#D%'Y!#D%5ei2S6USTRM!up%Si2T!s6%!u:%Ti2U5UWIN!s5%Ui2V4UPB!s4%Vi2W3US!s3%Wi2X3US!sm%X!tS&!#br%u!#jG+!#tn%2S:zO3!#JA3v!#JA0{Q9Og02g9S:{!sN'p!&&F$Q3~f~!#jh~!#jhd!#3r;pQ9ZO7S:|!#9@+p!#3CB!s+$JS:}!#i1'Q:r!#91$~Q:t!#hx5;0!#hx$5R!'[t$;1p,!&\2$j!#hn~!#hn4S;2!#gO~!#gO<Q!#gJO::Q6s!#mu&PO2S;!#3+B!#Kk%5P!#Xl+!un-!vp~S;4!vp'!&Yx&2jO1S;5O2S;6!#Ma+;5!#Ma1!sH%7!#Ma';8!s/'9!#Md/;5!#^t3;:!#Mg/!sk,!#^t%;;!xN~!xN%:9Q;8!}Es!#tbC!#KR&;3O3S;<Q9U!#>G/4WO1O3S;=!#DX&;>O7!#u$H!ss52j!ss%?!#u0I!~u&;@!#u$0!#:O$!{+%A!&?k$;B!#TE%vf1!s@&C!x33!#3A'Df0Q3j!#36%!#Uy$!{D+!#`}4!#:u~B212OS;E!$%M~!$%MK!#SiW!#S9$!&^>1}O2S;FO3S;G!yM+H!yCBGQ6sQ;!#fFD!#KA1f0!&]0%!tB$IO2S;JQ1\Q;IQ;A!#EU%!&]>,!sj$!#4v~!#4v/KO:Q1fQ!#f&-:@Q!#eu6:BQ7zO2S;LQ5i!#c-$!$5&$O4Q!#b|+Q!#bw0!#?T';MO3S;NO2!#b|;{!#?a0|Q9N!#r4&!|M$O!t/'zQ!#@I7|O4eS;P!si,81Q9MQ!#|K-!&zW+4SO1!s0,p+01f!#|Y&!sE+!#ES'!#f_'!#|g~!#|g7!#HB]4yQ4|!#SE+!$V/A;Q!ue+f0!u]%1!s>$Rf0!uv&eO1!z[~!z[6Q5J!ws/!#{h,9fQ2@O1S;SO2S;TO2S;UO2Q9j!sV-;UQ!#|s/!s?'O2S;VQ!'z>&!sQ&O2S;W!#}%$!sC3!tF/1aO2S;XO2S;YO2S;ZO2Q9qQ;VQ;W!s+$ZQ9r!s/$V!#|~%;VO2O3Q!#|y<9u!zO7!#|]&!u',Q;UQ;YQ!#|_^!#{r'9zQ;TQ;X!#{g_!#{6'9|Q;S!s}$}Q!#zyJ:0Q2@!tY%O<S;[OBOBS;\!#za{!wz%]!#Bv,!&uh+;Y!#Bk+^!s/'_!#Bk0!&u]4;`!#Bk0Y!#Bk2aQ4iQ;^Q!#zZ3Q!#zS$!#L?q!~jC6sQ!#Xx'S;bO7S;c!#AZ';c!$b0C;d!xE$FQ:rQ1\f0!#W=$;!%fw%:!$+t$!#YE5S;f!#3H'h!#^|$2!#YM/!#z[~!#z[3!s+$!#zN%!#zK$!#;?IxO2S;gQ3}!#;?$@!#;:=80!#w3$!#;/:81!#;//8;Q9Lg02hUS;h!#Sb%!#Si&4>Q4>Q!&^C%89O2S;iQ5QQ5Q!#Bl~!#Bl~!#Bl26pO3S;j!zW+k!#BaAj!#BaaMO2S;lO2S;mQ1\Q;l!#Ba~!#BaIn!x;~!x;M;k!vjE;m!vF~!vFDo!#BS~!#BSi!#K+0!}i%!{I$qQ9U!zw,!zuF!#PQ%89O2!zb$!w@~!w@DrO<!&{h%!#5h$75Q86O2S;sQ87O2S;t!s?,!#6%$u!|y&v!#RR&Q;u!v,&w!s4$sQ5iO2S;xO2!#5y5;!#5y0<Q9KQ!#b`44>f~Q;2Q;4Q;EQ;n!#L9N!u6%y!#L99!#Ko>8<!#Ko3JQ!#K>/@Q9IQ!#7s33xQ4>Q!#7g~!#7g~!#7g:!#SU%BO2S;zO3S;{!#7r'|!#7rA{!#7ra!tB$}O2S;~Q1\Q;}!#7r~!#7rH<0Q;oQ!|>8>O2S<1!|>%<2Q!|$'!{u%<1!{u%<3!{u8@!{u1AQ9H!{u63x!{u/<0!{uP!tm$4!{uWA!{u4G!{u1CQ9F!#T5/!'\W+!#Ld$!s0'!+?=$!#T5%!sE+1!#T5'!$=I&!#T5~!#T57;QQ!#Rg$!tP$!#Rg~!#Rg<!v-+9i!#RI%!s8-!#RI0!s?'O2S<5Q1\!sc2S<6!#I+$!sC4oO2S<7!#R3$<5Q<6!s+$7Q9r!s/$5!#R3%<5!#R3E!xM5!#R3&!tm,!$Oq$Q!$KBw:3Q:5Q:6Q!$J'&!#NH:p-0!s%/Q!#Rm170Q4lg02j7S<8g02jcS<9!$=:$kLS<:Q1DQ2DO2S<;Q!s?$Q!s:&CO2S<<!s:1!|e&2S<=!s9'?O2S<>O3S<?O3S<@O3g02l5S<AO2!#7b&O3Q!$Y1+laS<B!sz$!s+4!'Dx$5O2S<Cf5!#q4&O4S<Df2!s5/Ef5!sY&!s;&f5!sc&3O2S<FO4S<GO4f1!sL4!s\94O2S<HO4S<IO4O4S<J!$20}x!vV$hO2S<K!#9c&<L!#BwF<K!sd&17O2S<MO3Q9UQ!#mO'O7S<N!%5}+!#o'P!$e&87O6S<O!s[R8O6S<P!s[R9O6S<Q!u|B!#vZ$MO2S<R!vj,19O2S<S!vj+TO7!v'%U!v'Z!x4Mn!$?i+<V!uQ;:O6S<WO7S<X!t_Z:p!t&;;O6S<YO7S<Z!t&C!#IpI~O3S<[Q9UQ<M!uR+\!$4nC!#ZaH!#Ad+S<]O8!s$'!#Aq@i2Y4__x!#=Y$Yi2Z4__x!#<0$Zi2[4__x4!s4$[i2\4__x5!s4$\!s+$Ji2]4__p!sd%]i2^4__p!sd%^i2_4__p!sd%_i2`4__p!sd%`!#6VA!$<+'3O2S<^!#L_%!/xI$<_Q4ZO2O2S<`Q1Ff6Q1Ff7Q1Ff8Q1YQ5M!#5:$a!%Hw$S<b!st,4O2S<cf:O2S<dQ1FQ<^f<!#vw'4Q1aO2!sd%e!s[,!s6$fQ1\f5Q!$X{$!$J\-!s+8!#wR&Y!s+$Z!s+$[!s+$\!#wj$!s+$]!s+$^!s+$_!s+$`!$+B$!#;K$h!'2w'2S<gQ;1Q5LQ5IQ5G!%F9+!'3H+1S!sS%!sc-+01Yp+01[p+02mp+031fEO!#?_$!#_E~!#_Ek;gQ3B!$W['!#_:<B!#_:AC!#GH0EQ9E!#EI-!'t40!vr,+01j!#EG&!'hw'!#EF'!s8&!#EE~!#EE@!$X0&!#ED~!#ED8!v''!#EC'!s7,!#EB%3qQ1\!sO1S<!&H\%!sB3oO2S<!sp$qQ3qQ<h!s+$iQ9rQ3!s8$!#E-$3q!#E-E!x23!#E+&!$[T'!#E'~!#E'Z!#E1=Q<8!#DR&!#Do1@O2S<jQ!#DF$kO3Q!#DA8!#D60E!#C~-!#CF;<Ff5Q<HO4!#C4$l!#C4Y<O!#;[I!#BI3S<mO7S<n!#=fY!#AT<<Q!s@<WQ!#@h+o!tGC!#>MD!t5;L!#?Q:<O6S<p!$3a,!#B3y1jO2S<q!w0+r!t_;=O6S<s!t_E!#H$FqQ4~!xR%!#A+,!%34+!#@;-!$5iGY!#@,$!#?}$!#?u-!#?m$!#?e$!#?]$!#?U$i2a4__p6!s4$ai2b4__p!'r'$b!}DH1Ff5!#eM&!#?l$u!$6w$<vO2S<w!#?j-Ff9Q!#?e+x!#?0+!s6$y!05s$!s:'6O2S<zf=O2S<{Q1FQ<zf?!#?y'!'t4$!sK%|!sD%Q1\f6!#?oJ!#?ua!s+$a!s+$bf0Q!#?l$3s!#?o,q!#?r'p,1S!#@H2!#<:/!#?r+i!#?w/B!xM$!#?w~!#?woM!#?wED!#?wAE!#?w0GQ9D!$L[~!$L[3!#fw5!#Uz-!zf$}f1!#Uk-~!#Tb~!tb$!0IM%2S=0!#3&&=1!#4L:4O6S=2O7S=3!$BkH!#hh1=0O3S=4!t7+5!#3~MJS=6!#3%,FQ:t!vQ$=7!$`t$1vf1!s7%8O2!};:JS=9!#Ic-e!#Ic,=:!s;,!|P/2nO4S=!|7%!#i&~!#i&-=<Q1Y!#ht&DO2S==!s4'FO2S=>!{D6G!{D1NQ9CQ:GQ:IQ:JQ:KQ:LQ:MQ:NQ:OQ:PQ:RQ:SQ!$uc%zQ52Q1z!+MD&DQ:ZQ1zQ1Df!&KG'Q1Zn010!s#$20000S=?!sJ%Q6PQ!,/x,!vd&!$>a$=@!%rv+S=A!ss<O2Q1ZO3O1i2c1b!x^$c!th&1}!th4!sk&=?!s]+!sX%S=BQ!%rR$2!x@$CQ6S!$t0+!&]b$2L!#7i2S=D!$_[;!~_0QQ4!$wD%=EQ6^!t$0!s@&!t$3F!%q+%!s\%GQ6a!t^1~!s\8H!%q%%!s\%IQ6d!t:1>!s\8J!#4?D!$T}Dg02m?S=K!#?[U!$sL$!x\,LQ4|Q::!#Xl&6!$UH<y!s`-!x?$g02mcS=M!uQ%!$U^/!#M|~!y{71Z!y{+eS=N!{S9Y!uh%O!uu/Pg02n@S=Q!sz$zQ=PQ1}O3!x5$!{#'@!x2'!s<0OO2!sZ'A!sZ$!sJ%g02n[S=RQ!t6/Q=CQ!z~J=EQ=FQ=GQ=HQ=IQ!yFI!#MEQ!#M<$BO2S=S!#M<$=T!#M:1S=U!#M=8!s+/H!#jI/=Vf5Q<DO4!#jP-!#M_6GO4O4S=W!#;|B!#;eB6s!#d;&S!#d;+=X!#Hc_!s}&!$uR'=Y!#L^CU!#L^\<WO7S=!#MGZ=1Q<YO7S=[!#=}H=LQ9UQ!#=o'!#Jt~!#cKD\!#bR&=\!s3&!}F$]Q!#J3$<ff;O2S=^!s3&=O2S=_!}7/1vf5f6O2S=`!#bT~!#bT-j!#?o-a!#bT/!%26'!#Ii5j!#@9,fBfDp+01]p+02o!%RQ$?S=b!w7$!#6:~B212IO4O6!#6>8z!y7$P!#?-=c!#6`+Q6PQ!%8V0=dQ!#6A+dQ52O3S=eQ:!#8j%Q:MQ=e!#5w'o;!se1!#5u~l!$Ii[!~Y-=Y!$HuC=f!{=,0O2S=gQ=]!z=/S=h!#bx,fDO2S=i!si$!xe~!xe'S=j!xh3!x`%d!x`>kQ!xc/!sq$S!s+$T!s+$U!s+$V!s+$W!s+$X!t0,!#G-%MO2Q:z!yK&!#G00N!#G00OQ9B!#G0G!yB~!yBi!#BtVy!#Bd1!%&/F=g!w2%f!#Bl$Q!#Bg&!z3/Q!yy~!yy0!xh,!#BS'!yNX==!yF;OO4eS=l!yI-RQ9AQ;h!#Om+!&@P%!$7;$!#D-4!$1O$=m!$>L$!+-3$!$>O~!$>O/!#;J/!#V_8<}f1Q<FO4S=n!#VPY!#Uk<5O6S=oO7S=p!#c<e=0!#}E$=q!#WK,1!#G|'r!#Au's!#}UB=5!#@CA4Q6s!#WB,rO3S=t!#}c'!#@MUJ!#?u0FQ:tf3O2S=!$>v%f!+KL$!s:%v!#bl$f2!s?$!s:%wO2S=xQ1\Q=w!s=%4O2S=y!#bT5!#?]6Jf0Q=:!#z0/!#Ws3fBO6S=z!u>$!#Wu~!#Wu/{!$Ay;PO2S=|Q87O!$Av2=|!$@H$!$As6R!#800SQ9@!$As,!}m2Q=mf}!#xu~!#xu,:}Q;0f0Q3s!w<0f!%+K~!%+K5=!uf~!uf0=fQ=hf0!#5v&4HPBLO!%;h~!%;h3S=!%3x&;6Q;9Q;:Q!%%k~!%%k5!#6t6!#f6Z=2!#4bC!$:|0!#N^I!s]%!%%7OY!#5%3Ff2Q<!}Z&=8!%$v8Y!#47'3q!#nL6O!tC%!#n6:!y9x!s+$!%%+&>0Q={!$M]OPO2!$MZVS!$MZ3?!$MZ0VQ9>!$-g%=mQ1D!#5r+6:!$Pb$>1f0!$Yc'!#?\4TO1O2S>!#9K$S>3!sa&5iO2S>4O!&X>&B!$W^+!#5p23~!tI$v!s+$!sk$5Q5Q!#@N%;KQ=<!$Wz~!$Wz0!|X9!#@>D!#>G,!#?EF4!#?E$>6Q9UQ!#>,+!#>%M!#=x,!%1p%1aO2f2O2S>7!ws&=8!s;$!#nS$3O2S>!#nS<Z!#6>&!#=I5fB!|?0!#6L~!#6L$>9O<!y#'ZO2S>:g02o[S>;Q=mO1S><O6!#=[27zO2S>=!zr&>!se$>!se&!#|C'!s9$!yy$@Q1vQ>=!zf&A!#=w7V!#=w0WQ9=!$_d5~!$_d/;K!#?L1>>!#?9-!t8:W!}]4<!}]1XQ9;!}]:<!ui&B!}]'!}:&<!uR&C!}:G4>Q=mQ!}/0nQ=<Q!wP$>:Q!w8-;tQ!vo'>@Q!$e>9X!uG4:!uG1YQ99!uG:?!uG&D!uG2?!uG&E!#3[Gx!uG3<0!uG:<2!uG/!$^h9Y!uG48!uG1ZQ97!uG6;i!u<-4>!u1-!#5&o!#bmB!#jC:EO2S>F!$8v3jQ<>O3S>GO3S>H!$8p&!si2!s^6!$W<1AO2S>IQ<j!%sg'!sn7!s\+>IQ<=!sM+S>J!sP6>G!sE+K!sE&!s/,J!s/4K!#la+!%uA1!#llB!$%E$6O2S>Lf6!#l`,!s2-S>Mf2Q<H!#lv,!s+&C!sM1Nf3!s5,O4!#9DB!$9<Cg030<S>O!#R>^!#R3$JO2S>PO3S>QQ!%k'+!sB%bO2S>R!#vR%28O2S>SO3S>T!#:N%!t8A>RQ9UQ!$'W'!$8\D!uEW!%GN$!t`P!&D[+!t`~!um+!t`BQ!t`R!$>|[!#rtB9UQ!#W}+>UQ!$?6F!z#Gr!$=U'>P!v1+!s}&!v}Xq!$1B+=0!#X~$>V!w3H!s[%>V!t`+!%+M'!#s3-!#s7\i2d4__x!$>g$d!#L#%B!#sEXDQ<b!#98%=yQ1uf5!}7$O2Q1Yf5f!'4Z$3!#Zp+5PO2Q1uf6!sM-6!sM33!%OD$>Wf4!#AG&f4f6!#[R$O!$l$$cf=!s0%1[!$?2,!#Dw$f9!st/7!%#%$1vf8f9O2S>X!#BD'>X!#EO'7!$}F$>YO!$?ZL!#u%Hd!#OK$!s+$!#u/Aa!#u/,>Z!$X]7p,2sp!#G$/a!$Xr2+01Tp+01Up+01Vp+02^p+02fp+02jf>!$?s/!#hGl!#B[1w!#B[/v!#@:7Z!#F60\Q96!$>a~!$>aG!#W2C!$<{V=4Q=LO3S>[!#4h'\!$<{O>]!u%,!$<q+Q=!'L7,S>^!#V`<S>_Q!$<D~!$<D4!~p$!$<6'[!xn8\!xn1_Q95!$<3_!$;j1!$;U/>!+%U,S>a!$;bD!w@$!$;],=BQ!$4?'!$4&/>b!s3/c!#|o+>c!$423>`!$426>bO!$42&>a!$42,Q=RQ!t+/!$4,~!$4,E!$3Q,!$2SD!$1vD!$1If!$1&D!$0cP!}W+!$0c~!$0cC=\Q!$0O$=^Q!$0;2Q=!{/0d!$0B~Q!$/6~!$/6M>c!$%T<>e!}h+eQ=dQ!$&?3=kQ!sJ/!t?$!$%uR^!$%u<_!$%u34Q!#{d/bQ93!#{d?=!'qk,S>f!#{\~!#{\X!#b4E!#zjC!#ywD>\!#KIA[Q6sQ!#yin=uQ!#yN/Q=w!wP/gO2S>hQ1\Q>gQ!#yLLQ!#x}~!#x}5>i!#x};`O2S>j!#]<%k!#y$1>j!#]=%l!#=27b!{>1cQ92!#^E85e!st$2!#:E,5fO2S>m!tG$!#^Z0>m!#zE'!wW$B!|$5!s53>f!#^_$!{x%!{~&>i!#^b9>k!#EN-!uR:c!uR1dQ91!#{W=>ff}Q=}Q=~Q>0Q>i!#ouO`!#ouXd!#`T30!#`T0hQ8~!wV:g!x_&n!wA-5j!#bjF41!#bj2!%H2~!%H2~!%H2740O2S>oO3S>!&q5'>q!#3|Ap!%H2`!tB%rO2S>sQ1\Q>r!%H2~!%H2H>t!|K:!#3@+!}w$u!y_&v!|a/1vQ>u!#3@%w!|l8h!|l1iQ8}!#nL441!#nL/>t!#nL2v!#nL/!t89!&YE08jQ8|!%RC61!%IL->t!}vP!v#$x!}yWj!}y38{!}y1kQ8z!%'%/!,lt+!%I,$!s0'p+01b!~K&!sE-!&=0'!&__&!%',~!%',?!&xU+1S>!'L$%!z0-!#Pt~5J!v1-!%u82BO1S>zO2S>{O2S>|!%'P$!sV,>|!%Im/!s?+O2S>}Q1\!sQ0O2S>~!#\a$!sC3!tF/42O2S?0O2S?1O2S?2!%'{$>}Q>~Q>}Q?2Q9r!s5$}!%'{%>}!%'{D!y+6!%}q&!u',Q>|Q?1!%u8k>{Q?0!%u8k>zQ42!%u8RBQ4!,cl$D!vv&3O<S?4OBOB!%-ZdMQ1aQ?0!&_^-!s4$!%u'$?!'0D'S?5!#T=%!%u$-?0!&_S??!'1'06!|d<:8Q?5Q!%u4i!&TH,!%A\`!&OL-:!&[jS!&U1$!%u%'!&pV$F!#C}&!#Gc+!#3A'!%u-%6O2S?!&Yb$!$4a:!#3$$!$4a}!${qQ40!#8g$B!&1:>UO2S?7!${t?k!#:i0pQ8y!#8@&vQ1u!#4M1!#hz$?8!sF$!t?$5Jf0Q:=O2S?9Q5J!s\3T!s\+!%&4$!#8vg!,sk$3O2S?:!,sk,3!|R+:=!|R,;!s/'<!,sh03!%~W3?=!&i,0!uK$>!|[/S??!|^7f!ul3b!vJ-@!so$!}T'@O2Q?>!s4&!vM5d!vM2!#O_/f3!,t[%af6!s0%?;f<!&i3$?AQ4[f?!s3&B!~,$c!#;q-!t:5i!t:2!#D:-O!z^-H!{<-!{N%!{fx!s+$Qg030`S?CQ3FQ?8O2S?Dg031nS?E!s9%!#?H~!#?H,!$v>A!#x|C!&L='3FO2S?F!#v~&!$us;!&JG$F!&L=+S?G!vI-!#He~?H!vs'!&L@$uQ3F!#W6,?IO2S?J!#:K,IO!&LH0!sH%K!}&,L!s/'M!#:Y0I!}&5N!#:\0K!#:\0S?O!$I[~!$I[&?L!#;=z!y>?g033BS?P!yI$!#;?,3<O1O3S?QO2S?R!#P^+!$,Q$::Q4yO3!&&^$?S!#}oG?SQ6sQ?Q!#<;KS?T!#<>+1Yg033eS?U!#EG&\O2S?VO1S?W!#3\'f!#5I+!&6`%?XQ?V!#<i2S?YQ!#<YA!{Lx!s+$!#<Y+!&`9&5JQ?D!#89%Z!s4$8!s4&[O3e!#ec0nO2S?\!s4'oO2!&Ea48p!#<=0qQ8x!#<=%!#;{%YQ?9!'Ew%012B!sC2f0!sB/!#q+$!#pxr!{QZ|!#o5H?SQ9UQ!'IUK!s+$!#dL&:~!v>$X!'I79!'I4%!#<P&!z'&]!s8,p+030!$Yz/!ygr!tm$8!tm$eQ?[Q9j!yF%!wpT?:Q?<Q?=Q!#?78!#Ho';!#Ho+!#Hi|!$4hE!#3nO!%cq,!#I'L!#8N%!#3A+!#A61!'V>1!${?$2S?^!su$!#UL4!#H~wO3O6Q?DQ!#?s'!}XvQ?!tM/!zym?JQ?MQ?NQ?O!u,yBQ?LQ?TQ?YQ!w\0I!uEw!s+$!#wk-1YQ?Z!}P&1YQ?\Q!'SP68q!#^[3w!#^[0uQ8v!#Lo,!#XC'8rO2S?_!s>$\Q?CQ33!#i]$!#LU+!#7x0!sQ&!zs+!sI/!#iT~!#iTJ!$=`E!&:l+rO2O3S?`!%4J/!#h`E\!#h[$!v[%af0O!#hM%Q!#`<~!#`<5!wv$Q?_O2!}r$3Q?_!#Jg~!#Jgw3!%9Z'!#JdB3!&o{~!&o{6!#T}e1uQ3!+hn,S?b!#^^/b!#K92bO2S?c!#K9+d!#^i6b!#^i@c!#^iMd!#^i~!#^i0!#<Q@!#JM4=!#JM$eO2Q9UQ?`!#=AH!~&$?e!#=AX?UQ3n!%;J$!#5q&f!#=P%f!-BW%!#=P-Q!#_C~!#_CI6Q!#VT%_O2S?g!#=Z&_Q!#R]'!#;h-!#Q'~!#Q'~!#Q'CQ!#P`$!y<Q!#PGNh!y?1WQ!y0-!#Ou6i!#Ou~!#OuM!#=k%Q?g!#=l'SO1O2eQ1!#OZ'tO2Q!'s168u!#?=2!'{9%Q;Pg034BS?j!sB%O2O6!s$}g034cS?k!tj/!'|t%XQ9SO3O4S?leQ?lg0360S?mQ6{!uB,UQ:BO3Q!+%P2u!s84!'~j&!+#5'!+$=+!sJ+!+$r&!+%G'!+%d'!sJ,!+&d&!+'9'!+'V+!++4'!++F'!+,+&!+,Z+!sn+!+-14!+-`4!+/7&!+/T'!sA,!+0G&!+0t'!tL,!+1z&!+3/'!+3]'!+40+!sn+!+4m&!+5B+!sA+!+6B&!+6o'!+8I&!sJ,!+9Y+!+:V'!++z'!+=q%Q7X!yp'O3!s$}S?nf0O4Q!y_+UQ:BQ?nO4S?oeQ?og037DS?pQ1!+Wj,XQ5mO2S?q!-#L64XQ5pO2S?rQ5qO3S?s!sG6sO2S?tQ5tO3S?u!sG6vO2S?vQ5wO3S?w!sG52`O2S?xQ5xO3S?y!sG6!tp$zQ5yO3S?{!sG6}O2S?|Q5zO3S?}!tR6{O2S?~Q5|O3S@0!sh6HO2S@1Q67O3S@!+^}3XQ69O2S@3Q6;O3S@4!sh6YO2S@5Q6=O3S@6!sh6>O2S@7Q6@O3S@8!sh6dO2S@9Q5!+{x&S@:!sL6RO2S@;!#sZ$p+04S!#B^+!s[%<!s[6zO2S@=!+gb%R!sN%>!vF6]O2S@?!sN&Q!sN%@!sN6_O2S@A!+^]+UO1O1S@BO3S@C!sV6bO2S@DQ!sG%E!sG6!ur$FQ5kO3S@GQ4SO2S@!w[$IO2S@JO2S@KO2S@LO2S@MO2S@NO2S@OO2S@PO2S@QO2S@!v;$!sb$TO2S@UO2S@VO2S@WO2S@XO2fyQ?pQ?sQ@Xfu!s1$uQ@Wfq!s1$wQ@Vfm!s1$yQ@Ufi!s1${Q@Tfe!s1$}Q@SfaQ?pQ@0Q@Rf`!s1$2Q@QfY!s1$4Q@PfU!s1$6Q@OfQ!s1$8Q@NfP!s1$:Q@MfL!s1$<Q@LfH!s1$>Q@KfD!s1$@Q@Jf@!s1$CQ@If<!s1$EQ@Hf8!s1$GQ4Sf7Q1n!&+|$!s$C!w2,?qQ5[Q!'k?'X!'k?NU!'k?1U!'k?B!st'!'k?-R!s1,!+RA2Q!'k?LUO!'k?Y@YQ7Z!+}O2?r!v3&@YQ7y!sD4t!sD,85!sD4v!sD-=!sD4x!sD-e!sD4z!sD-4!sD4|!td-VQ5iO1S@!u25~!sL-g!sD3@1!t0-f!sD43!sb-z!sD45!sb-6!sD47!sD->!sD49!u20!'2n$!sI2;!sI-!+OB$_O1!+DS$@[!sT4=!sT-9Q7aO1S@\!sL4?!sL-o!sD4A!sD-UO2O1S@]!sG0DQ!s72F!tr08fQ@ZO2S@^!t%&4S!$,x$!s$CS@_eQ@_eg037_S@`Q@Y!}4%70g038mS@a!#s\$9MS@bO2S@cg03:[S@dQ1DQ@bQ5lQ7ZO4Q70Q@cQ!s=,oQ7y!s=6rQ85!s=6uQ8=!s=52_Q8e!s=6lQ84!s=6|Q@!tX61aQ7g!s=6!$Y;%8f!sB568Q7z!t/6XQ86!s=53MQ8>!sT6c!+H,+!tK4cQ@[!sY6yQ@\!v<6\Q7o!s=6^Q7U!s=6a!s=9cQ@^O4Q4kQ@cO!#CrIS@eO3S@feQ@fQ?pQ!-^I%\p,!-_65!s%~!s%I_O1!s$~1S@gO1S@hO2S@iO2S@j!}F$!&Ew3!sH%kO2S@l!sH&!$2l%ip+04VO1O2S@mQ!&d\'V!s[+nO2S@!01~/!#:p%!s[&pQ!$BJ'VO1Q68O2S@qO2S@r!t81!sT$s!t1$!t&'tO2S@!#G$$FQ59!x4$!-vA&!va+!-e}$W!um1vO2S@wO2S@x!t4/p+04TO2S@yQ1\!s3$Q!sQ%zO2S@{!u<1ZO2S@|!#_V&MO2S@}O2S@~!sx3SO2SA0!sx&S!'p9$A1O2SA2!sQ3RO2SA3!sQ&R!u?1!3Z|'SA4O2SA5O2SA!#Fv$FQ!tW+!t+%7O2SA8!sB3!s^%9O2SA:!sB35aO2SA;O2SA<!u^02!sV$=Q1\Q29!w?%A>O2SA?Q1FQ!so+!wl&f!xI,A@Q!'>#'VO1!th&AO2SAB!s[/g03;;SACQ1DQ2?Q71Q1ZO4SADO2SAEQ1\QA!/&d&@g!uv%FO2SAGO2SAH!tM0!sk&!+Ua&!sp'IO2SAJ!sp$IQ!sc%KO2SAL!sc7@!s^,MO2SAN!s^$M!s^&OO2SAP!s^7A!s^,QO2SAR!s^$Q!s^&!xr$T!s^7B!s^,UO2SAV!s^$U!s^&WO2SAX!s^7C!s^,YO2SAZ!s^$Y!s^&[O2SA\!s^7D!s^,]O2SA^!s^$]!s^&_O2SA`!s^7E!s^,!yA$b!s^$a!s^&cO2SAd!s^7F!s^,eO2SAf!s^$e!s^&gO2SAh!s^67:!s^,iO2SAj!s^$i!s^&kO2SAl!s^7;!s^,mO2SAn!s^$m!s^&oO2SAp!s^7<!s^,qO2SAr!s^$q!s^&sO2SAt!s^7=!s^,uO2SAv!s^$u!s^&wO2SAx!s^7>!s^,yO2SAz!s^$y!s^&{O2SA|!#NU$A}O2SA~O2SB0O2SB1O2SB2O2SB3O2SB4O2SB5O2SB6O2SB7O2SB8O2SB9O2SB:O2SB;O2SB<O2SB=O2SB>O2SB?O2SB@O2SBAO2SBBO2SBCO2SBDO2SBEO2SBFO2SBGO2SBHO2SBIO2Q?pQ3jQ@i!#rv~!#rv,!%a9&!'fY+m!%a4~!%a44!$qV~!$qV3!#i\T!#iQ9!'a$B!%=s$!#o='SBJO7SBK!%-xK!#vm'@hO2SBL!sn+M!$48HSBN!$qa&!'`]%;A!'l2$BOO2SBP!$Pi$@h!$4O6SBQ!'`K-!y$~!y$8O4Q?pQ@lQBI!{t$qQ@k!{t~!{t7!%j/1i!{y~!{y~!{yD!%%}A!%N=5!&a;>!&`RC!&_SD!&^TD!&8R=YO7SBR!sg[rQ<pO7SBS!trD!&\B+BM!%-e~2`!s+$a!woE<w!%-k0vf6!&sm'!&sZ$!~G0!s+;!%-f[!s+$a!&Z['!&ZXa!&ZS'!|S%!#3|~!#3|4oQB!#cG$mQ@n!#3|~!#3|5<g!v@-+031!#3}~!#3}~!#3}J!#3wD=T!#3w3SBT!#3z+!'1\C!'/uD!%;'D!''{D!'&<,!~r,!~pr!~^?`Q<bQ<d!~[&3!~[%4!~[%4!#?&%U!~Xqf0!&~lcfEO!zi%!~A~!~A6rQBG!s/$pQ@q!~A~!~A71!$O_&h!$O_%!s5,!$l/$!#HJ~!#HJ~!#HJw\!#GVT68!$?E'!#GPJV!to&9`!#G;$68!#G;8Wf!+vu0hO1!x-~!x-G!{7&uQBF!s/$sQ@t!#Dk~!#Dk;!#7f9=!%kL+!#D_6!&,MZ:pQ=2!&zd[=o!#O;;!&>086O6SBX!#Dg;!'#hA<!%iT0SBY!&~@$!u4Z:pQ<P!&/oJ!%f,%!&n@'BZ!#:8Q!#Ep;SB[!#Ej9FQ:rf!%a[$f4!&zq%Ff6Q!';<$2O2SB!2ue$!%a}$yf8!$s\'1vf3f!&+8%!#:CC!#Ec;SB]!#::15S!#E]/p+01Z!#9|+O:!us$!#BC~!#BC~!#BCP!'1g;!%vY%g03;WSB^!s1%<@SB_Q1!%+k%B`Q>IO3!sX&!sJ$QB`Q<jO3Q<>!#r]&!'2BGH!&ca2F!%uBD!{w:BXQ!+;4/!sdQ!$V<E=0g03<iSBa!s:$z!v-,bQ<M!ui$9UQ4}!$E_&!#3-<!s@;PQ!~sb>U!u?HrQ=LO3Q6s!'/H+!#46_QO!&=#L6sQ!#]\'!#GG_!#4A5SBc!#GD<Ff4Q!+?_$!#gE$vf2Q5FQ42!#3p$!/p<%!'Hp'!#4K/cQ!$[@$!-;{,f5!sD+^f:!$T|%vf4f5O2SBd!#SoB!#H7<!#4~5SBe!#4x-3j!/]~'!#w+$!#5';1m!#50$!#4F$!#?s~!#?s4xQBEQ?pQ59Q@w!#H+~!#H+55:!/\'&Hmc!&KK~!&KK5Bf!#8%~!#8%T=S!#B[@!&t:<4!&,g,Bg!s51hf2!&t614!&Y`$BiO4!'1C-!#7t\!#7PV=0Q9!,B6'HO2SBj!#75D!'B&&!#ahZP!$hJI=LO3SBkQ6s!&-cN!tD;V!#6vM!#m_/v!&x&+Bl!#7#rm!#7#@1F!,Eh%H!#6k$5!#D=%!-<=-f7!#6J%!-QC,SBnf!#75,f9!#Wy$3!uD$!#6_fo!#6_%9Q5L!%}|01S!#6l0!#6Z2!#3^$!#6Z~!#6Z4{QB!$G9$yQ@z!#W`~!#W`7p+04f!0%I%!s2%+04W!#p%~!#p%~!#p%M!{61!#o~7!&?='?!#G&K!s+%D!'+%/Bpf2Q<I!#G:b!#EB<!#6D@rQ9UQ!#69DP!#69cQ!#HGH!#69%qQ6s!&9'+!tDE!'k'[<Y!#6NC!#Tz0r!t[-!#6S&!#rixSBs!zTB!#Sq%!%p[$!#6g&!#S~&4O2SBt!#6j+8!#6j%!%mL,!&7B,ff:O2SBuQ1Ff<Q1Y!#TE&SBv!#gx%v!#FdY!#sOASBw!#_K&p+04fO2!#7DL4f!#7I1!#4M$!#3{$!#7N~!#7N4~QBC!s/$|Q@}g03=LSB!&Fh$Yg03>:!s1,oO3SBy!$3l$BzQ4eQ4fg03?TO2SB{O4SB|Q?pQA2QBB!s/$0QA1!#8H~!#8H6\p+04eQ1`!#8F$e!$>n$!$2D~!$2D~!$2D~!$2DQ!%[3%h!#3V'}!#3V-}!#i7J~!$1a/\f0!4dS'\f!$C\%C!}S5JSC1!|{/eO2SC!xO~!xOA!|H%A6QBA!s/$3QA5!xc~!xc~:dQ9Z!x6-!+|GKC3!x6+Q:kf1O2!+|D8C4!#Bm'dQ1!#Bk%dp+04U!}K~!}K~!}K~!}K9:e!#MXVA4!#saRC5!}P/:l!}I'A4!#sh7C6!}F&a!x@$!xG~!xGB!}C&8QB!$k=$|QA7QBzQB{O4SC7!sC$:QB?!sC'9!sC,8!sC$<QB>!sC';!sC,9!sC$?QB=!s/$=QA>!#:j~!#:j,!yWX!#U5F!'Tu'2!s%O1!s%R^O1!s$aSC:O2Q>S!#h{%!'Mm'C;!#sPN!&`C%y!so$SC<!{tJSC=!#A$$Q1vQC:!&`p$C>f0O2SC?!#r[&uf1!s@&@!%0&1CAf0!&S=$+01XO!,{w~!,{w4!z^~!z^~!#Kr&!'zM+CB!xXIC<!#kr1!%F]EYf0!'so$CCQ1\QC@!$J73!x/',5HSP47O2SC!w3%!#eu~!#eu-CE!#5'%:QB<Q!#4U%BQB;!s/$@QAA!#G|~!#G|7!+m&+Q3hO2!+m92!#=a~!#=a~!#=a~!#=a4;b!#GYVCF!#=/-;eO2Q!#GH8G!$1j'!wd+!wp~!wpG!{,&HQB:!s/$EQAGQ!#Pl&QByQADO4QB{!sN&LQB!#<d$JQAK!sN1I!sN/PQB!{z%NQAO!sN1M!sN/TQB!#>>$RQAS!sN1Q!sN/XQB6!s/$VQAW!sN1U!sN/\QB5!s/$ZQA[!sN1Y!sN/`QB!s/%^QA_!sN1]!sN/dQB3!s/$bQAc!sN1a!sN/hQB2!s/$fQAg!sN1e!sN/lQB1!s/$jQAk!sN1i!sN/pQB0!s/$nQAo!sN1m!sN/tQA~!s/$rQAs!sN1q!sN/xQA}!s/$vQAw!sN1u!sN/|Q4S!s/$zQA{!sN1y!sN'!%/?@SCH!sE?O!%/X&!$dL%g03@:SCI!%/Z%Y!%/ZNV!%/Z1V!%/ZBTQ!%/Z4S!s1,!,t:2Q!%/ZLVO!%/ZYCJQ7QO2SCK!#~;$CKQ@!2&|+!$gi&CIQCJQ7RO2SCL!sO&L!sO>SO2SC!0x+%CM!sO>TO2SCN!sO&N!$@=$!sO8]O2SCO!sO&O!sx>^O2SCP!sO&P!#s-$!sO8_O2SCQ!sO&Q!sO>`O2SCR!sO&R!+,d$!sO8aO2SCS!sO&S!5=1-!sO2bO2SCT!sO&T!#NH$!sO8cO2SCU!sO&U!sx>dO2SCV!sO&V!sx>eO2SCW!sO&WQ5a!sO;fO2SC!%k~%CX!w7>}O2SCY!sO&Y!tI>~O2SCZ!sO&Z!uC=2>Q7~O1SC[O2SC\!sW&\QAF!sW=C[O1SC!y;$^!sW&^!sWA]O1SC!xr$`!sW&`!sWA_O1SC!xQ$!%]L%Cb!sWAaO1SC!x0$d!sW&d!sWAcO1SC!wg$!%Sb%Cf!sWAeO1SCgO2SCh!sW&h!sWAgO1SCiO2SCj!sW&j!sWAiO1SCkO2SC!#UD$QCl!sWAkO1SCmO2SC!-22%Cn!sWAmO1SCoO2SCp!sW&p!sWAoO1SCqO2SCr!sW&r!sWAqO1SCsO2SCt!sW&t!sWAsO1SCuO2SCv!sW&v!sW'!%7{J!s$9SCweQCweg03ADSCx!{}$0Q@a!&E\$O2SCyQ@d!&Ej%7QQ@hO4SCzQ70Q!s@0R!s@&{!s@4S!s@&|!s@4TQ68O4SC}!s@4]!sZ&~!s@4^Q@vO4SD0!s@4_!s@&1!s@4`Q3MO4SD2!s@4aQ1`O4SD3!s@4bQA4O4SD4!s@4c!sZ&5!s@4d!sZ&6!s@4eQ5aO4SD7!s@4f!u`%D8!s@4}!st&9!s@4~!tP&:!s@3C[QAFO4SD;!s@4]!s@&<!s@4_!s@&=!s@4a!s@&>!s@4c!s@&?!s@4e!s@&@!s@4g!s@&A!s@4i!s@&B!s@4k!s@&C!s@4m!s@&D!s@4o!s@&E!s@4q!s@&F!s@4s!s@&G!s@4u!s@&HQ4kQCyO1SDI!#@^B!s$?SDJO2SDKeQDKQ?pQ1!+c,+Q!-t^,Q2?f0O4SD!#@j%DL!#:<%SDMpB!1dM$F!sc=!%1u$!sh%!#@Z%DN!sh+O!sh%SDP!sk@@!sf%!#?w%DQ!sf+R!sf'S!%&|$DTO2!$KV$BSSDUQ4Hf0O2QDMepB0124Q?pQDPQDTQ1DQDUg03D1!t6$!tq$2QDO!sO/SQ4S!sO%Q!12L'!sM%R!sM'!#H>&SDV!u82g03EUSDW!#Gc%[!#GcNX!#Gc1X!#GcBVQ!#Gc4U!s1,!#H&2Q!#GcLX!#GcZDX!yP%3SD!#A7%DY!w~&!yM9DWQDX!yG-3SD!#AG%DZ!s_G@!sZ%[!sZ&[!sZ1!#:;&SD\eQD\eg03F`SD]!we&Z!weOW!we2W!weCU!we6T!s1,S!we]W!we\^Q!#3g12?Q1`O!#9\3!%<o&!sB8@!s=%!#47&SD_O2SD`eQD`Q?pg03GoSDa!%e%%YQDXQ@dg03I=SDbQ1zQ83Q!-|I$38O3SDcQ1}O4SDdO4SDeQ1FQ!sc3Q!s^&T!sP&fO4SDg!sP?:!sP&hO4SDi!sP?8!sP&jO4SDk!sP??!sP&lO4SDm!sP?Q!sP&nO4SDo!sP?U!sP&pO4SDq!sP?a!sP&rO4SDs!sP?g!sP&tO4SDu!sP?!-|2$}!#oE&1Q3{!#md%DvO3SDwQ52O4SDxO4SDy!spEBQ3:O3SDz!s^&{O4SD|!s^A!-wK%!$3k%3SD}!sc&~O4SE0!scE!',N&aO3SE1!sc%E!s'$3!u$D40Q89O3SE4!s^&5O4SE6!#9M$E7O2SE8O2SE9O2SE:O2SE;O2SE<O2SE=O2SE>O2SE?O2SE@O2SEAO2SEB!%<S$!#4U$3!sW$CQ1YQ39!&GX$ED!#n2~!#n2b!#s7P!#u{$C<!&12&!vB$EO3SEF!#sBJEG!si$!#s,'vQC@!-Ne$!#s'0EH!#s',Z!#s'~!#s'q!&FBU!&0H`!#rhJ!x'38!&oM$U!&Eo,!#r{EC!{C$!w}&8!&^c%!x$/Q!#rh/!&/;~!&/;9SEI!#ci%!yx'9VQDX!-Uj$EJ!zt&KO!'PC&EJ!u?,O2eg03JISELQDXQDcO2eQ1zp-0g03KTSEM!#3W%DdO3SENg03L1SEO!#3{,g03M;SEP!sO0QO4Q!sy%EQO2!';9,101eQDeeQ?pQDgQEB!#3R+>4O2SERQ1YQ>1!#3R%!-|:&!zM0!ze-!#3Ra4P!zM%!$D}+!zM3!$[30!s632!s65}!#Gb%ET!{-C!#{\V!#4E-<KQ;FO3SEU!$Kw&!$IlA!t$F!&q//!5m<&O3SEV!t23:pO8SEWO8!$K2ZL!$zc0!umL!&Ed'5iO2SEXO3SEY!#~d&EZO8SE[!$x1NSE\!$Jl,!|Q&f1!,}C$E]O2SE^Q6TQ<y!~T%SE_!s/%Q!$wf$3O2SE`!s`,!'6-%!#3&%SEa!$J59JSEb!%PG'Q6:f9p+02oO!-dA$!#8H~!#8H,g03MX!/Y{/!1KAYSEcQ5;g03O7!suidQ1\Q1Z!'\='Eeg03PW!t'ifQ5Wg03R!tzjg!1[6'4ZO2SEh!#74'p!-I{$SEi!$@@%!1^R&O2SEjQ1FQEi!$K#%!#Ov&SE!'+A'a!se&!sb'!6'j%SEl!#7q%!#Ny$_O!/Q80SEmQ1!+G&$!3%'+4`O1!3%'+SEn!#9$,Xp!'_m$!#8q%!s5'!#o`%SEo!sR,!#N`$!2|a%\!s5,!,rW%SEp!sR-!tl$!2|804!2|8/SEqQ!%oF$;1O2SErQ3tQ5;Q5NQ5TQ5VQ1YQC>!vy$O2SEsQ!/T<-kO!sZ$tg03SXSEu!/\^'Ev!'Lo+5fQ1ZO3SEwO1SEx!v6'~Q1vQ5FQ5fQ6:O2Q5J!sd,yO!/aD'SEzg03T9SE{!sF,|Q6X!u[,Ey!v$%Ey!sE$!~V,}g03T`SE~!s`+F0Q1\!t`&2SF1!sk$!s7$!sk%YQEy!sB$!sk+F2g03UGSF3!sk,4QEw!u=&6:!uS$!sS'5g03UmSF6!sS,7!sS,EyQ3~!sS,8!sd$!s=$1DQEu!/^i1F9!vb,1a!vb%F:O1!v_'!sS+!ve$1aQ5e!sh3;O2Q5K!vk-F<QE{!sL3=Q4OQ1FQ6h!v&$K!s=$!uw,>QE~!sY3?!~y$!tc$!#l@$!s4$5!#@p%!1Vy$!si-@QF3!si3AQF!uT'F;!vc0BQF6!sT3C!sT,5K!sC+!sZ,!sk%!sC$1DQ:8Q!,{l,!uE%SFEf=!$X,$Q!1sN$!yC%Q6XeSFFO1SF!1Z&&1Zf8O2SFHQ1\f8!x6&IO2SFJ!#A=G!#H^9!$^s2!+#J2I!%/#'VSSFK!s1%W<!sQ$!-Q$&SFL!%-m%!%:>&!%/+%_Q1!/$?$!+$]$FMO3SFNO!$g14SFO!#B9I3!$gN0F!'}o-f3!#BF+FP!$6;Y!#?WFx!uN$!}d$!&Lj&SFRQ=oO7SF!%X8C!s=:!+Z7VEV!+Z71SFT!#AqHEU!-Y0+!%19$EVQ4yO3SFUQFQO3SFV!#L}+!#CRXBX!#NHF<KQ;3!,Yg3!#O2N!&bg+7!#O23SFWO8SFX!$hOU!$hC&!|02E`QEw!+]d'SFY!#5e&vf3Q3}O2!#9:'f!~@$!+m]$F[!~v'!$hN'>W!,R'%!#=L$f3!+Qw$!'3d,F\!#DS'!$gh<!$g\%f0!&+>$fD!~z&]fDp,1SfEf;fJfNO8SF!&k>%i2e7__sat!/jt%ei2f!s7&!/j/$fi2g!s7%!/kQ%gi2h!s7&!'1~$hi2i!s7&!#W9$ii2j!s7&!$>6$ji2k!s7&!w9%ki2l!s7&!#FJ$li2m!s7&!&U9$mi2n!s7&!wf%ni2o2H!tQ%oi2p2H!s`%pi2q2r!s>%qi2r2q!s2%ri2s2H!uK%si2t2H!sn%ti2u2H!t3%u!sh'v2H!tg%v!s+$0i2w1q!s1$wi2x2H!u=%xi2y2H!uZ%yi2z2H!uw%z!tc'{1!#G`${SF_i2|2CF!yM$|i2}5HSPH!6PS$}i2~2BP!s2$~i302BSpB0130i315Htt2!sM$31i324Hmc!s4%2i334HPB!s4%3i343HS!s3%4i353Hpd!s3$5i363Hbb!s3$6i373Hbv!s3$7i384Plen!s4$8i395Hroom!s5$9i3:2Hk!s2$:i3;3Hnl!s3$;i3<2H!sZ%<i3=!$Kc$pB213=i3>4HSP!uj$3>i3?4HPBL!s4$?i3@3Hmc!s3$@p+04Gp+04Fp+04Ef5p+02k!'}G'bp+02ap+02]p+02Yp!+s{%1Kp+01Jp+01Ip+01Hf6O@QESe!#Wr8zO2SF`!#OZ$Fa!#Wr'F`!|Z,O2e!#Vr%8T!#Wm'Q!#Wh+fO3SFbQ!#Wc/Q!#W^+!sE$c!#W^'Fc!#W^5g!#W^$iQEAQ?pQ6dQ1YQ;i!#WS$Fd!$Jd~!$Jde!''BJ!#;C$!+1'+!$JrG!td&!''B$!#SJ'!#J_$Fe!#5/3J!%{z/oO3SF!21@$!#cy~!#cy~!#cyI!x'\!%{CJ!+6v$!#;],g!$OzIFh!tj&BP!#:F%1!+3?$!{C%i!x15SFj!%{--32O3SFk!t%$!#d;~!#d;?!#3D8xO2SFl!$Bh'!#3A$l!uU/m!#3D,:!#3D6hO3!#3A;hO3SFn!#3A+n!#3A5i!#3A$kQE@!#cy,C!t]%>B!tU&o!#cv~!#cvF!#c=~!#c='6pO3SFp!#b12!#b+/!#`SP!uG,FeQ!#`/'!#_b<!#__,<f8!#__~!#__9QEcQ5;QEdQEeQEfQ5WQEgQEhQEjQEkQElQEmQEnQEoQEpQEqQ!#Xj4EsQEtQEu!05E'FqQ!#X0'4>!#X0,<!#X0$!sN+r!#TC-sQE{!sA,t!#X'/F!$Ah%Fr!#X'0FuQE~!s[,vQ!#Ws-!s[%YQFr!#T71wQF3!s[,x!#Wn,<!#T1/yQF6!sN,z!sN,FrQ4>!sN,{!s_$!s=$1DQF9QF<QF=QF>QF?QF@QFAQFBQFCQ!#TO4FEQFGQ!#SXp!#R9,!#QKD!#PL[!#O^JFpQ4|Q!#OB6!#M:q!#M-1MO2Q!#Lr,!#LHNQF!'8>-!+-h$!#>S$g!s+$!2G\$!,+w$j!s+$!#9c$l!s+$m!s+$n!s+$o!s+$!2I?$!#Ia$r!s+$s!s+$!2IH$u!sJ-!#J8%!s+$w!s+$x!s+$!'3d$z!sz-{!u~$|!s+$}!s+$~pB0130!s+$1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$!w4$3!w4$3;!s+$<pB213=!s+$>!s+$?p!#H5tFo!#H5886O2SF!+|9&!#;o&|!#H278!#;l6j!#;l=jO3SF}!#;l+}!#;l5k!#;l$mQE?!#;l,E!#;l%!'Mx%F~!#;l~!#;l~!#;lO;zO3SG0!#;lw!#Hr-BO2SG1O2SG2!#<%Q?fA!#<%~!#<%~!#<%%!0N/&G3!#<%+3x!#<%,?!#m3%!sN'4!#<%,G5QE{!sA,6!#<%/G!&+m$QG4!#<%0G7QE~!s[,8!#<%/!s[%YQG4!#<%0G9QF3!s[,:!#<%,?!#<%-G;QF6!sN,<!sN,G4Q3x!sN,=!s_$!s=$!#<%~!#<%~!#<%|G0!#<%~!#<%<B!#<%~!#<%~!#<%~!#<%~!#<%W~!#<%9>O2SG>!#<%0G>!#<%7?!#<%6l!#<%=lO3SG?!#<%'G?!#<%5m!#<%$oQE>!#<%+!+@-'!$Nr'!$SS'O2SG@!#3/%A!u,2A!u,,SGB!#<\_6Q!tM6b!tM%C!tM$!#6/&CO2!0[Y,!u+7d!s]%D!#6P/!|<&!#=l9f9!'tz$GEQ4[Q?AQ!'Va$6Y!%Ud1!}Q0!s%%!%]=:=S!+uT-!#u2,GF!#u21!s+/=V!-0f/!-0r6Bp!-0m+}f5Q<F!#u:%GG!#?U~!t>$SQ<qO3SGH!#?U?!#ruP!tLF!-JR+GIQ<O!%^P\!-2,X!tp@!-LO-2aO2SGJ!#td'O7O7SGK!t|C!&RmD!&RN,E!&2|%O8SGL!#9\S!&R/o!}:%<_O!#D@,!%mX$!%~+%!-/$%1Ff:Q!%^`$6O2SG!6_Z$2!sR$f!-G\$!s0$>!~D+1vf5!$;#/!s+5SGN!#;9?!&RqP!$3?'k!$3?+SGO!&4O0U!&Gf8!s`,!#4>8!$3H$GPQ5fO2f8p+01\p+01^p+030p+034!&SK/!+%?-!#F]$!#d8w!#GGn!uk5l!uk%Q!#7b$!#G\'!sO5m!sO%R!#Gt+5eQGR!#7c%Q5J!s3,!#A&'E{!s;'!#Gs/!+,L$!t-2n!t-%S!#:b%!%%U%GT!#8l/QE~Q!sI&!#H8/!sx8o!sx%U!sx&V!#H[%V!#H[/QF3Q!sI&!#H,+!y575!0Nw$GW!#;+%!#Hu'QF6Q!s<'!sh,!t_651!sh%X!sR%GX!sh+5eQ!s<'!sb;2!sb%Y!sL+!#I\~!#I\G!#<E7=S!s/&F!tI$FLQ>IO3SGZ!#<e&jQ!$2h$!#<^5[!#<^@2!#<^A!$31&5!se1C!$31/!s_-!#<z$\!$36YFRQ<OO7SG]!#L,~1DQGH!#L,:!#<BS!$1LFS!-Hj4!%siE!&fC+FW!#;9$^!%rYi!#:o8FQ<cf5O2SG_!#N5/5f4O2SG`Q1vQF!-BH$Ga!$18-8!#G:$f5f3O2!$1>05!$=u$Gb!,',-!$1R2!#:r&c!#;/1!#:xIf0Q3qQF]fD!~>3G!#:n&!$1o%MfWO;SGd!vO$!#On~!#On~!#On~!#OnpGB!#On9PO2SGe!#Mg1e!#On7Q!#On6n!#On=nO3SGf!#On+f!#On5o!#On$qQE=!'y:%G@!{i&:r!t^&=O!,1n$!t^%!wJ$!$_/,G@O2SGg!u2'@!sR,SGh!$-b~!$-b/!#Ey>!-1K9Bh!-1%?4QBiO4SG!s'$j!#7mY:pQBXO7SGk!#5:C!+}Tp!&V;&!#5{Y!#J2ASGl!#J5BFQ:r!#6+$mQ!-jq1!&%Q&SGnQ!-jS%cf<O2SGo!yj&B!+}?@!#5d<!#IXASGpf0Q!--C1!#IF,!#I=,!--=-p!&$y&!-->->SG!#5@$!%_;~!%_;-Gr!$3M~!$3MA!#Of>!|n;p!|n8!-aB$!-}N$Gs!|fZ!-a@K!,Kz%!zG$t!-aK2GuO7SGv!}QDo!#Thd!t|@!,yF$G!+}C&SGw!#CBH!,a_$!$6|+Gx!&5'~!xtB!-]f/2!#A4%SGyO2SGz!'%$%<e!#8u%Bd!#8u+!~GX!-9vD!'$i=!&u@/m!~G2^p+01`p+032fJO>SG{!vY$!$9Z~!$9ZC!#<F$!vn$|Q>;QG@O1SG}O6!#?96FO2SG~!sU%H0O2SH!18Q&G~!#=3,H!#?B-U!#?B6p!#?B=pO3SH3!#?B'H3!#?B5q!#?B$sQE<!#h25G!,>n-H!#uN$SH5!#AA0H5!#h&,H6!#h&eGC!tE/7!#RN%!ti$H7!#gz4G!7Rs-5!#goKQ!#ghU!#g7,!#fA~!#fA$GH!&C5$H8!#fA?!#b9~!#b9L1vQ<!4l-,!#bF-!#a4o!#`wZGP!y;2!#`l~!#`l~!#`lCG!2iv,SH9!#]+%!#`d,G!3~Y,SH:Q!#`\-H:!|P&Q5J!s3,!#`\-!s;&!#`\5G!'xu,SH;!#34%<!#`T$H<!}Q0QE~Q!sI&!#`T5G!2bi,SH=!sp&!#hB%H>!#`L3!sI&!#`L2GW!sm/?!#3N%!#`D/!s<'!#`D1G!2_/,SH!#vS$QH@!#`<-!s<'!sZ,Y!yx2Q!#`1~!#`1P!#_?,!#^,D!#]f~vQ1DQH8!#]f:!#[z~DQ!#[p0QG!6G;-!#[j,!#ZxZQ!#ZI~!#ZI~!#ZI~!#ZIwH6!#ZI9`O2SH!$%21HA!#ZI7a!#B,6r!#B,=rO3SHB!#B,+B!#B,5s!#B,$uQE;!#B,+5jO2SHCQ1YQ>n!#A]%D!#A]A!#AQ$!#Ac/!#YlE4j!$@?~!$@?T>oO3SHE!$@?mSHFp!$@B640O2SHGO2SHH!$@BFSHI!$@E+5gf<p!$@E?!#=d$!$UH~!$UHb!1e%%HJ!$UH,1!#=q,g!$UH%!sN'!%&e-HLQE{!sA,M!#=r/H!%}m%HK!#=W/SHNQE~!s[,O!#=]/!s[%YQH!%&Y1HPQF3!s[,Q!#<f,g!$@E-HRQF6!sN,S!sN,HKQ4!%&G+HT!s_$!s=$!$@E~!$@E~!$@E|HE!$@E~!$@E;40!$@E~!$@E~!$@EISHUp!#<5~!#<5~!#<5/D!#<59!}'$V!$vZ$HW!#<8+V!#<87g!#<86tO3SHX!#<;;!sE$Y!#<;+Y!#<;5u!#<;$yQE:Q!+-5$6a!tX%p,1SQDv!tY+SHZ!u=&3}!s>$SH[!zP$zg03W]SH\!tT+5q!009$52O3SH]O2!%WQ~!%WQt!#o&=JO7SH^!~A+!$<q\!0KE+H_!#fAJzQ1D!w@&`!%Xb2!%]iDHaQ1!#t~&BOO2SHbQ1FQE!/Za&1!x[/!#3M-SHc!,V/$!$st$2SH!#HQ-!#a@~!#a@9Q?pQH[QH]!%c9~!%c9,!yX3!#l:%!y]+!x,@;FQ9UQH!+`@'!wk:QH[!+ld~!+ld4SHeg03X]SHf!}n+!0M?$!%&,~!%&,oH_!$|SIHg!t=&:~QE^!#;i3JSHhQ!%%?~!%%?~!%%?~!%%?U!#4\$;G!-T0$HiQ!%f8N!wu'j!tu&!%%J&QE]!#p55!x,-kQ!%%8~!%%8FQ9kg03Z2SHl!%zF'2@!#=l%!%rl+2SHmQ9s!%zS%HlQ9f!&|B$ZLSHn!%{$+!sX&!,Yc%!#^d+o!0MV,!#5T~!#5Tj!-$n$4~!#5TCm!#5T~!#5T6pO4SHqQ1!4&]&3~!6Bk$f0O2SH!$|p%HrQ1vQ3~Q;SO2SHs!#A>$tp!5:;$g03ZnSHu!sh3!wp$vO2SHw!sk$vQHsO2SHxO2Q1FQ!s<+!t%%1!/W6&HyQ9qQHwQHx!sJ4!,]B,aO1SHzO2SH{O2Q9tQHwO1!,`V@HvQHv!yc&!tg%|QHsQH{!,_N81v!,_ND1!s_'!1RI41v!1RI9H}Q3~Q3!1QU&3~O2Q;SQHzQ;[!,_A$f0O4QHy!{@~!{@/1!#ZS7!/SVx;GQ!-K~L=0Q6sQHi!$C_4!%O1:r!swG!,sV,SH~!#QQH!y%'!{H$;If!%ax$!-=^$;I!#5%$I0!#a@$FQ1Y!/Sf$Q1\f2Q;C!{>$I1!#QK4f0!|:&DO2SI2p,1SfBO3SI!&bt~!&bt3i3A3Hx0pB213ASI4O2i3B2HxpB013B!{P%O8!&\:2Q!%9}$3}O2SI5!#Nw'Fl!#Gg-!~G$!#M6%Q!#M1-[QI5O1SI6g03[USI7Q1uQDv!0Va%SI8!#MN%!#Od%!#OA/DwO4!#Ol4xO3SI9!#Ol;!sE$:!#Ol'I:!#Ol5y!#Ol$|QE9!#Ol&S!#Ol,3:!uN01Y!&/|%2SI;!uY6w!/_j$52O3SI<!#Od~!#Odv!#OEh!0G5'I=!#OEIEE!#O:SQ1DQ!#O+$G!$Lx&1!ws/!}-/Q!#Nt~!#NtJI;QI!#@F~!#@Fk;zQ9UQEE!#@FBI;!,<Z~!,<Z5!#Nl-xQ2F!#Nl~!#NlpI=!#IuII>!#Nl+G!#Ie6I?!#Nl~!#Nl~!#Nl~!#Nl]{!#\J%2LO2SI@O3SIA!#NwVIB!#Nw2G!/cy$!#Nw:IC!#Nw~!#NwJQ!#Nr-F!#Nr0!v1%D!#Nr4Q!#Nm5Ho!1pp,!#N]~!#N]pI@!#5=CD!#N]~!#N]5IEO4!#NZ,xQ!#NP1xQ9gO2SIFO2O2!#NM%Q!#NH+x!#LU$IG!#M\%IFO2SI!'Ut$Q!s<+!so%!/jE$O2SIIQ9qQIGQIH!sJ3!#Lg,2LO1SIJO2SIK!#N>$IG!#N>HH|QIFQIK!#N3_H}Q3xQ3x!#MZ&xO2Q9gQIJQ:1!#MZ,II!#MZ~!#MZ~!#MZ>{!#MZSIA!#MZ4!#LiX}!#Li0}!~x&!6'G$!#LQ6Q!#L:~!#L:4pB213A!#Sx$!#L&DBO2SIM!#L&-!#IZ1!#IO7[QIMO1Q!#Kz$3:!0CI%!#Kw>z!#Kw6{!$1w={O3SIN!#Kt+N!#Kt5|eQ?pQE0QE8!$eB2!$eE'>b!#Kw01!54p,SIO!uS3ZQ5[f0!uR+!#`@'Z!#NS$P!uZ-!vy$!$f6$FQ!$f-$H4!vX/O!vX8G@!-Bh/!#M3$Q!#M3~!#M3@!$JOA!$x~+@!/,+1>H!$x`1O3SIR!$@I+s!#v]\GuO7SI!+\:D!$fap!sH:!$\',!#Yl:!'^#A>[!$\E0ITO!/o]~!/o]E!|+$GyO2SIUQ<bQBuQ!$gR$Gbf6O2SIV!|=,=`!~}%>d!#P\2!s+;!$,I6!/oLSm!%2O,IW!-yC9!$\iLp+036fJO?SIX!v~$!#R^~!#R^DOQIQ!#DG~!#DGj!+G&%L!#DGCO!#R^~!#R^@G@!#HO'!$lA~!$lAj!#5oD!$j`~!$j`+!#5-,IT!#4;~SIY!v<B!$iF8!#==+Z!#PF0!#3xmSI[Q!$h_~!$h_F!#Q02!0s'&!#Q5-!v'-\!#Q:L!s94!#QD~!#QDr!#3{E\!#QD~!#QD6]O4SI^!#QG+=O!#QG1=OQ9f!x1+1SI_!#Pc$p+02:!#QQ-=@!#QQ%`!#Po+=@QI_O2SIaO2SIb!#Du%!sG'>!&Uv$IcQ9qQI`QIbQ!sc2!#P0-!yF&1SIdO2SIe!#QY%`!#QYLaQIe!#QYb=@Q=@!#QY%=@O2QI_QId!-Y>R!{,6SIf!#RD-c!#d,~!#d,/!#B5?DQ!#G#,!%@c4>Nf6!/KM$!$}^6>M!/KD0SIg!#SCv!$}`2KO2SIhO3SIi!#S\S!sr%Ii!$oa$Ij!#Sj4!#9r:!%T&C!uQ:GIQ<Y!%Vf[!#@yEI!+#u&!/H%jIh!/FG'!+7''!#JoC!#}]G!/#31O8O8SIk!#=Z_!/G5c!#JT%vf0f3O2SIl!#X|/I!3zx,SIm!#S0%!0_</!%W'/zf;O2Q<{Q!0^X$1Y!0;r$Q1\f6!%C\$!5l6%!#>Y:SIn!#>bK!/F#D!#KM=!#K{2QI2!#KP'fB!#KM4@SI!$QV$!#[\~!#[\HG|Q!%%0'FQ!%$j/!wr,p!#X#DH0O1Q!#Xp/!#[L3}!#[L6~!#[L=~O3SIq!#[L+q!#[L4E0!#[L$3QE7!#Z'%!#Qn$H4O2QG!0t@%Hm!u&94!#Z'5r!#Z'~!#Z'_!#YUO!#Y6~!#Y6p!#7=E!/JY+IsQGx!#Y6~!#Y6E!#Y'-!#Xy->d!#dx'=`!%Hr0!#Y%zQ!#Wu~!#WuJHmQIrQHp!#TD-H4!#C?'!#Bz~!#Bz:!w|3!#T/-!%J[C!%J<~!%J<7IsO!%J<~It!v<BGmQ!%Ir$!%Ih'IZO!%IhxIuQ!%Hv~!%Hv4!#[X~!#[X~!#[X~!#[XC!#FWE>[!#Im%v!$+Q1!#\8~w!vtB!#\84I!6$A-!#\5|x!#\5~!#\5H!#W?->b!#W?1>bQ!#W2;>`!#W2%y!#VM+>`!#W2%zO2SI{!#D$%!sG1!vv+!#W?$|Q9qQIyQI{!sO3!#W&$}!#W&%y!#W&LzQI}!#W&b>`Q>`!#W&%>`!#W&'!#V?0|!#V?~!#V?Y!#UVxIj!#U=Zj!~N$!#U:4!#Q&~!#Q&LIm!#Py0m!z]1Q!#OplQ!#Ny~!#NyO!$'W-IpO2QH2!#L]?Ip!$$h+!4f3,!$'A?E1!#Ns5E2!#Ns<E2O3SI~!#Ns+~!#Ns53!#Ns$6!+16%1FQ6^QFdO2SJ!71H&!'V}$2SJ1!uB6x!/3z$52O3SJ2!$P%~!$P%~!$P%_!/O++J3QFg!$w`EJ4Q!$OO'HHQFi!$wF1J5!$OC~!$OCKJ1QJ!2V/~!2V/k>oQ9UQ;p!#nfBJ1!#nf~!#nf5J6!#NH-!/Mp$!$OF~!$OFoJ3!$JDIJ7!t=&:~QHH!#8+3JSJ8!$OF~!$OF~!$OF~!$OF\>pQBbO3SJ9!$O;VJ:!tu&!$O;'HGQ42!$O;<J;!$O;~!$O;WB!#}+042O2SJ<!#}#LBQ42Q?3!#|u~!#|urBb!#55C<!#55~!#556=O4SJ>!#L\+41!#L\141Q>zO2SJ?O!wi$@!$OA341!#Lb$JA!#Kp%J?O2SJ!,F%%!s<+!sr%4!+6O&JCQ9qQJAQJB!sJ3!#K>,42O1SJDO2SJE!#Lb$JA!#LbKJ?QJE!#Lbb41!s%$!/V9$1O2Q>zQJDQ?4!#Lb,JC!$OA~!$OA~!$OA=>p!#LLSJ9!#LA4!$OAW>r!#KH/>r!~~&!+=a$!$OA~!$OAOSJG!$ODI40O2SJHO2QF!3UF%!#HZ7[QJHO1SJI!#Jy%89!/Un%SJJ!#Jw>4!#Jw65O3SJK!#Jz;!sE$L!#Jz'JL!#Jz56e!+TbAg03\5SJM!t1/!+AN$!t4$O2SJNQDdQ70QJNQDf!s/'h!s/'j!s/'l!s/'n!s/'p!s/'r!s/'t!s/'x!s/'{!s/'~!s/&E2!s/'5Q4kQJNO1O3SJOO!+-8;SJPO4SJQeQJQQ6zQ@a!s%$bQ1DO2SJRQ9~O2SJSQJSQ@aQ!s7$p-0f0!sM+p-0f1g03]DSJT!4Aj%@dQ1=Q9~Q!3LB1a!+2%N^!+2%1^!+2%B\Q!+2%4[!s1,!+1x<!+2%C^O!+2%YJUf1!/}S$O1f!3Z^$3C1si3D1kn200112K00012113C13D!s:&5!s:&2K12M!|k$5SJVQ@d!wG%Q@d!wB%!+1X$O4Q2FO4SJWQ70!wo$!sN5zQ5iO!#pX'O4SJX!sS=xQ3}O4Q2@O4SJY!sN&!s/+!sW586!t+4Z!sS=>!sS4[!tY@B!uV+\!sN@M!sN+]!u%'!sW=8P!tT4^!sS=FQ1Z!sS1_!t1'!ve'!uh+!uD+!tL+!t^+!u-81IQ11Q!7]D%J`!t51a!u@F`!u@4b!u@@!#ZL%!sX0c!sX=f!t,4d!uE?40O4Q2BO4SJe!vB4!yb+!si'JeQ4kQJSO1SJfO3SJgO3SJhO3SJiO3SJjO3SJkO3SJlO3SJmO3SJnO3SJoO3SJpO3SJqO3SJrO3SJsO3SJtO3SJuO3SJvO3SJwO3SJxO3SJyO3SJzO3SJ{O3SJ|O3SJ}O3SJ~O3SK0g03^OSK1!#4p%29Q28!3nD%9gg03_!#fy&9gO2SK2QI!2y@~!2y@~DQC<Q9UQ!+2['!#NqFEFQI@!,$E%w!sj&>S!#fD-!#@t?Q!#@k'1uf0!,#G$K3Q1vQK3!%1/$K!&R['QK4!$wJ$!sD%!0WG$O2!#@~$!+3d%!0'q~!0'q4O:Q!#:y73;!1ke%O2eSK5Q!#;FC\!#;FNY!#;F1Y!#;FBWQ!#;F4V!s1,!+Fh2!#;FMY!#;FLSK6!#;I0K7Q7gO2!3`b-O2SK8eQ!s&'6z!~i$VQJXQJ~Q!}:+1vQ5e!%pz$fO2SK9!%b:$K:Q!/`4$5e!s+$!&,o-K!&+o%K<QK9O!,M,,SK=Q>!$+x+I_g03aFSK>!~4&I_O2SK?QI]!%po;!#FS&p+04[O2SK@!'{W%[!'|;+KAQ1FQK@!'|;%!+LW&SKB!se'a!se&!sb'!'|;&K!+7G&!xk%`O!'|;1K!22+'!'|;,aO!'|;-KE!#HG,!yI$!'{g$?]O2SK!#Hd,!xC%!7y;04!7y;+SK!'rc+!t]&!7x<04!7x</SKH!%sk8!'{l-!&l]$KIQEu!x@-!%s~+!s;$!%t#'!x&$!3eJ%!sP%!%t$-KLQE{!sB-!%t%0K!%t%%K!%t%1KNQE~!s\-!%t&0!s\%YQK!%t&1KPQF3!s\-!%t',K9!%t'-KRQF6!sO-!%t+,KKp,1S!sP,T!sa$D!t:$DQEvQEzQE|QE}QF0QF2QF4QF5QF7Q!'{d4!{F+U!%wX+K;!vW-!'Mz%!sN+V!vV/WQE{!sA,X!vU1!+q<%KV!vU2YQE~!s[,Z!vT1!&oB%K!&oB0SK[QF3!s[,\!v&-!'Mz/K]QF6!sN,^!sN-VQK;!sN,_!s_$!s=$!%wXZfEQFFO1SK`!uk+f@!#Sm$!&6S$O2SKafM!sL&!2Bi,H!sL%H!sL+c!#=~0!#>>,!#>2-!#=x,!#yi<!&o/<!'{Q&Q<j!&oA2<=O3QFM!#6q&!0|\RGZ!sc4!$v:-Kd!$V97!&^=&!+>k27!$V5&Lf7!&oK0f!,dY7H!sM/!sd+<C!sd1!'|g'!t53!0|V$7O2SKe!t?3O4SKf!#[TY!,cSC!''G$:O2SKgQ6sQ!+?2'SKhO7SKi!$5+B!s=:!%}-J!3h^-GJ!'zb$=LO3!'|F5=rO3QKgO3SK!'j\+SK!$?3C!#y:\!$Zb%kO2SKl!#E,GKl!vc0O7SKm!v`~!vZ1F!vU90O3QKlO3SKn!#nQ+!vR~!yh$OO2SKo!yb+pQ<W!$[6D!v$bGJ!uu,FUQKoO3SKq!uj5!uSWEY!#JC+=0QEXO3SKr!#K1MK!-4O%!sl+EY!s/&!{i%=r!/~q$=LO3!#KG,SKsO8O8SKt!$>8edi3E4__x!&&O$E!s:$!&xh@!#f>%f7!$[[$!#8y&u!&-e,u!'3}%P!#Eo-!#=R'f4O2SKvf8!#=H-!/J4$[Q1\f7!sz+x!&/a/7!++315O2SKyf9O2SKz!&yy,QFHf<O2!sb+f9!sZ,6O2SK{f:!&N3,!#;D%vf6!#HD%|!t;%!s3%}!#Nk+}!uB1!sN$Q1uf8!$^`$!$5R-!$A&0SK~!s5/!s+2!$5rG3E!#x1$!s+$]f0Q1\f!'1n$SL!,Cx%fDO2SL1fDfKfRp!+,w$LfSf;fJf:fQf9fXO?SL!+]?-!&2_R!&2S%i3F3H1!%_c$Fi3G3H15!s3$Gi3H2r!t0$3Hi3I2q!s2%Ii3J3H1!zT$3Ji3K3H1!zg$3Ki3L3H16!s3$L!sk'M3H1!{5$3Mi3N2r1!s2$Ni3O2q!s2%Oi3P3H13!s3$Pi3Q3H1!t:%Qi3R3H1!sM%R!tr'S2H9!s2$!0kP$!&4`rL!0@n$!&4`~!&4`=Hp!&4e'f6p+02lp+02gp+02c!&4e'^p+02Z!%0r'L!&4e1f7O@!#UT:>!$`B/O2SL4e!#UY>K7Q7z!0bf5O2SL5eQ!s&&SL6!#Ro,YQJ}!#Ro'!#J|$P!&$d%;Sg03blSL7!#Qy%;SO2QHp!#]+~!#]+b!3VXB!%|M$!%lE'SL8!#\GI;JQ1YQI0Q;AO2SL9!#[u-!0`g~!0`g6!yF9!&8P$O2eSL:!y<CxO2SL;!3BC-O2SL<eQ!s&&SL=!y:1|Q!s80ZQJ{!#Y=+K:QK=Q>C!#XK,QK>Q!#X;@KAQKBQKCQKDQKEQKFQKGQ!#U?:KIQKJQKLQKMQKNQKOQKPQKQQKRQKSQ!#RN1FqQFsQFtQFuQFvQFwQFxQFyQFzQ!'vI1KUQKWQKXQKYQKZQK[QK\QK]QK^Q!#OwfQK`QKaQKbQ!#O7p!#MV,!#KTD!#JUD!#I,D!#G_~!#G_06p!#G_$!#GF6!#BVhp!#BNOKuQKwQ!#AG->YQ!#A+,!#?HrQ!#>ffpB213F!s+$G!s+$H!s+$!$&4$J!s+$K!s+$L!sJ-M!s+$N!s+$O!s+$P!s+$Q!s+$R!sz-!#=awp!#=^~!#=^~!#=^FC!#<|0!#=[B86!#=[9>eQ!s&&SL?!#75,[QJz!#753E!#75~!#75MG3QG5QG6QG7QG8QG9QG:QG;QG<Q!'qU1!#75~!#75~!#75~!#75~!#75D;z!#75~!#75f!#QV$BO2!#7<~!#7<~!#7<~!#7<~!#7<~!#7<~!#7<+E!#7<Q>!#7<9@eQ!s&&SLA!#7<,\QJy!#Mq4x!$'w$QL7Q!$'j~!$'jg!3PgB!%{:$!#Md,B!#MdJ~Q1YQIL!#Md%C!#Md~!#MdXw!$&U&!y+<L;!30_-O2SLDeQ!s&&SLE!xw-]QJx!xw4!307$!xw~!xwpk!#9#F;j!$19'!15_R;m!#`|%;l!$0i$!15S~!15SF!y+9t!y+HM!y+0FeQ!s&&SLG!~}1wQ!y>0^QJv!$,s1!$1/+!#bR$H!#dM$LIQ!$,x-3r!$,^,LJ!sR&KQLH!$,x/LL!s{&=O!sI$!sr&M!$-30dRSLN!#D\qEu!u?3O!+9>,!s@'!$#K'!u-$!35s-!sZ%P!#i/,LQQE{!sG3R!$#W/L!,t[%LP!$#W0LSQE~!sa3T!$#]/!sa%YQLP!$#]0LUQF3!sa3V!$#;+LH!$#c-LWQF6!sT3X!sT-!1B7+!sZ,Y!sk$!sC$!$&p$!'oX44!x<%!+{b$!'tH=55!sO%[Q!':j-L[!v,&Q5J!s3,!#Ar'E{!s;'!'tHC56!t-%\!uQ&]!w6&]!w60QE~Q!sI&!'tHC5!;~?$L^!sx&_!wM&_!':z3!sI&!'tHA8!su%`!sR%!';&0!s<'!'tH@9!sh%a!sR%L!'5e+5eQ!s<'!sb;:!sb%b!sL+EuQ!}T+c!x#,LJ!{a-K!w_&!sN'd!{[/e!we$!sA'f!{U1!,uc%Ld!wE0SLg!wH$!s['h!{O1!%Bf%Ld!{O2i!w'$!s['j!zs-K!{I0k!vi$!sN'l!sN-dQLJ!sN,m!s_$!s=$!#N~~!#N~@!#vU<!s%$!/3{B!$/a+!'w\/!$-h'!$/O9!2+j$7:O2!s702F!s7+!$/q'!$0O+<O3!'x^'!$/j6Ln!$/jG!$/`'9!$/9,4!$-h/8O2!sD/!$/~5!s{'9!s6&Ke!'x|0!$/q39!t/09!t/5O4SL!&xcZ<YQKhO7SLp!#Rd~!$/61!$&%%WO2SLqQ>P!$/A,!$/$-Lr!#Tj~!#TjMLq!u%'tO2SLsO3SLt!#Tx:!wFQKp!%a#G!u=bLq!t|$q!$/M~!$/M%Ls!$+j&!3C%iLs!2+R=K!%L/'SLu!#Y8li3T4__x!#Sp$Ti3U4__x!#Sx$!'1L$!%9,0!#5eF1Ff9QFIO2SLv!$,;27!/f1$!$&v/v!$'e-SLw!$@-+!/&,%!'S{$O2SL!#Z_09f8O2SLy!sl$yf;O2SLz!$+V2Zf:O2SL{f>!$,9-;!sZ${f<!$,/0L{fA!$+o&f;Q1aO2!/;K$!$,J&8!#Fz%|!tN$!s3&!$,J+L!$,J1L!$,J&:!/I}$!$,J<!s+/SL!#\vi3T!s+$U!#]&-!s+$^!&1~,5V!$Lb+QL0Q!$,i&!#?|2V!+&-,!$,~1fafeODSM!${'-!#^+~!#^+~!#^+~!#^+~!#^+yLM!#^+QP!#^+8M1eQ!s&'!#Qp+_QJu!1h4&OQ1D!t'8f0!sr1!w%$B!#RO+!zf'!%m-%=O!#QN,p,3HRP!#QL%!%7G~!%7G2!s%%!#Y$2!1u@~!1u@+!2p9B!&@|$!%u3'SM2O!1uCm=xQ1Y!1u%Pf0QGO!&>f/k!&>f034fHO6SM!-Wp~!-Wp4!{y:=O!{y3!+2P%ZO2Q>;!sF$O6!|6CFO2SM!+hU%!|925eQ!s&'!$ax/tQ!$6A/ZQJsQ!#wv2rQ!#gr2qQ!#b32pQ!#\?/aQJo!#bE3!&sV%J`O2SM6!#xa-L7!|]~!|]4Q1!$m;s!1qr7J`O2O3SM7!$IFMM7!$IF'!1qw\!w$%!/a[&vQM!84Z-!#cT~!#cT\[QM6!#8dJL;!vy%!{I29eQ!s&'!zk0n!zk1bQJm!#87+LIQ!#bi'>!#Xl%5iO2SM:!z_0!#bdrLOQLQQLRQLSQLTQLUQLVQLWQLXQ!#_]7L!%d?-5!#_R2L[!#e1,M!$ci,5eQM!$ag$!#Zi$!s3+!#_J-!s;&!#_J5L!7Hx,SM!'r~$SM=!#Z{$M=!#Z{/QE~Q!sI&!#_B5L!8bR,SM!,2F%M!1wI%M?!#_:3!sI&!#_:2L!28W-M!'r>&!#_2/!s<'!#_21L!%Y1,SMA!sJ%MA!#_&-!s<'!sZ,!2@t-MB!sD+LcQLeQLfQLgQLhQLiQLjQLkQLlQ!#\K~!#\Kk!#ZO,!#XID!#X&D!#Vh~!#VhPt!#XX+!#VZ5!#RBn!s+$Tp!#R2^LvQLwQ!#Q60QLy!~F-!#Q0,!#N}~!#N}$Q!#N%~!#N%~!#N%~!#N%~!#N%~!#N%&M:!#N%Q`!#N%9CeQ!s&'!#<9+cQJl!#MJ;>b!#MJ~!#MJ~!#MJj!2CdB!%|r$!#MJ,D!#MJn>h!#D+%>g!#3Y,!2CZM!#M0~!#M0L>b!{$KM!70v/!z}1EeQ!s&'!z},dQJk!$EA25j!#C}-!$EA~!$EAAHJQHLQHMQHNQHOQHPQHQQHRQHSQ!'vQ1!$EA~!$EA~!$EA~!$EA~!$EAD>o!$EA~!$EAk40!$EA~!$EA~!$EA~!$EAeSM!,s-%p!#?;~!#?;~!#?;=k!#6X0G!#?9Cf!#?99HeQ!s&&SMI!#7=,eQJj!$?I41Q2BQ>zQ!$l0'>zO2QJ=!#[y~!#[yb!2N#B!%qI$!$EJ+MJ!#[1I>sQ1YQJF!$EJ$MK!#Zn~!#ZnX!&'q$O2eSML!#Zg>!29B,O2SMMeQ!s&&SMN!#c00iQ!$rK2h!$l70dQJgQ!y`3fQMNQ?j!s8%!1SHXg03f8SMO!#>f&7Q!%SU%WQK0O3SMPO3SMQeQMQQ4eQ4m!%Si$MRQMPO2Q1yQMRg03gDSMSQ1Hg03hQSMT!{s$!s%~!s%~!s%~!s%~!s%TCuO1!s$~!s$~!s$~1O1SMUQ52Q70Q!2xt$!s/~!s/~!s/34kQ1z!%Sy&SMVO3!s$ISM!%Ua$?Q@bO1Q:DQ@bQ7hO2SMX!s?6!5QR'MY!sD580O2SMZ!s?/!sM1!s[8B!$=>$!s<2D!s<1!sn?!s|77U!sf44k!s4'O1O3SM[!v/;\g03j2SM]Q1mQ@eQDJg03kDSM^Q!%Z-JZ!%Z-1Z!%Z-BX!sU'!%Z-,W!s1,!-~W2!%Z-MZO!%Z-LM_O2SM`QJPO5O7Q!#8i$adQMag03kdSMbp,2fxQ1HQMTQMUQMWQM\!vB%QJPp+04^!v?I[!v?2[!v?CY!v?6X!s1,W!v?][!v?OcQ71!%]E$Q1m!77I%\Q1pg03m5SMd!|0$qO1SMeQ70!zH$9!#T>$!s4%@^!s='g!sF-AO1SMf!s7-BO1SM!sH+nQ86Q@Z!{8%!s7%7z!1Ma$Mh!s:'r!se-FO1SMi!tA'[!s@'!6ie&!s4%Z!s/&8]!s8'y!s8'5!s/'=!sA'U!s8'm!s/'6!t>,7DO1SMj!s@'e!t>99Q7GO1SMk!sN'4!s@-IO1SMl!s7-JO1SM!t;'@\!s/'!u'+L!s/'s!sA'!vx+oQ4k!~F%3!s$a!1Pm$nDSMng03oPSMo!6n'+8s!/&#$MnQ!s=%!6{<%kQ7lQ7rQ8mO3!sH/!-zx,2!#ZA%7mQ2LQ7wg040\Q8lQ3MQ80O2Q7kg041jSMpQ7qQ7UO3SMqO2SMr!'ZP&!tI2!6xu$nQ8!5au$aO1!sJ1!-}&$!tF'Mr!sf>8K!t,5!uP$!s\$4kQMn!#6>$s!vI/SMtQC!z#$CyQ!/Bl'!/B['!/BJ'!/B9'!/B$'!/Ao'!/A^'!/AM'!/A<'!/A''!/@r'!/@a'!/@P'!/@?'!/@-'!/?u'!/?d'!/?S'!/?B'!/?1'!/>x'!/>g'!/>V'!/>E'!/>4'!/={'!/=j'!/=Y'!/=H'DH!s/&!/0h-AF!/0h<!sB8@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=87:!s=9;!s=9<!s=9=!s=9>!s=9!ve97!vI97!vI97!vI97!vI97!vI97!vI97!vI:G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=%!/ET`!s$cSMuQ70QDbQDc!s/&8T!s/':!s/'8!s/'?!s/'Q!s/'U!s/'a!s/'g!sw'w!s/'z!s/'}!s/&E1!s/'4Q4kQDb!#5h$v!td,w!ty5Q7!&7U&DbO2SMxQ!/4&$!tB%8:!w%%!s=3U!s=6a!s=<!sk7:!sT9?!s=98!s=9T!t&9T!sT9Q!sT9?!s=98!s=%4kQMxO1SMy!vZ5!v`&Mw!vc&JSQ@!vc$zQ@d!s4%QJe!1b0'!s=0d!7+n,M{!sE4b!1d-0!sB0^!sB>]Q8D!s=6\Q8B!s=6[!sp>Z!sB>YQ80O4SM|!s@4X!uM/}!sE4WQ7hO4SM~!vv$zO1SN0!vv:9SN1Q?n!#[g%4eQ@ag042VSN2Q4m!2&R$2SN3Q@dQ!s9,Q!s[$O4SN4!#[m$N3g043eSN5!#J>+52!#JA%!#Mc,Q!#M^$McO2QJPO5SN6Q!2'a&8QN4O3dQ53g044lSN7Q16f0O1Q16f1O!$6V$yQ16f2O1f1f!8qf&DQ2Gf3f2O2!s/%!7@b$N!62F%!sI,2f1!sI%!&;n$!sc%6f3O1!sA$!$Y$&N9QN8!sB&4O1!t$$!sB&g045Jf2!tJ%f0n20!&CQ&12!s-%0i3V2b!#j=$Vi3W2b!#jO$WpB012MSN:Q!uM4N9pB113V!s+$WpB1!sO$;f0Q1<Q1oQ5[Q1mO1SN<!+LE&m!w;%!uM$!sK%!uO$Q1<QN<O2O3d!3{_%{SN=!>:Z$f3f2Q56QMRQMP!s+$!#aK&!&,H$_!&,HN\!#O#1\!#O#B!#NN2!#O;,p!#R_5!#O#M\O!&AhYN>f0O3i3X1!-aS$Xf1QMS!z|6N6O7f0O6ON!7`R,Fg045nSN?QN>g0479SN@QN1O1SNAf!8yZ&!$@4$zQ!>7/$48CSNBg049QQ@eg04:_O2SNCQNAO2O2Q1}O3SN!&'D$=Q20!zn%SNE!2'j%!<hs%SNF!#u/,0!tY%;hSNG!&J<%]QN>QN1O4!7b<:_!#Qq%!<k?$SNH!sC'f0Q!1wX$!uJ$=2SNI!uJ&JO2O1g04>:SNKQN>!se$g04?GSNL!sJ&MO3!sw$O!:L3%!{X$!uO$!vT,QN?!z-&`!z-O]!z-2]!z-C[!z-6!z95!z-W]!z-\NQ!y10!xX+!xO+!8ju5!vQ$!xG'^QNN!xG@!8mK%4!8mK&!xD3NQ!x7%QNKQNN!sy&!w}9!7h}Ob!tF&`!yg&O!7i$Oaf!7i$&_Q!6la'!$IK,!7i$C]!&6&%\!7i$:d!|W%PO3SNQ!v}/!uh-!7nG1!zk1b!zkO_!zk2_!zkC]!zk6\!s1,[!zk]_!zk\R!zk=NP!zb>`QNR!zb5NO!zK5R!zK/R!sb&!zK3!wL0c!wLO`!wL2`!wLC^!wL6]!s1,\!wL]`!wL\SQNAf1!wL5!{@+e!#39AaQNS!#39?c!}q&a!#390!24h&NS!wl/S!sy&!wl1!#31O!;;[%4!;;[$SNT!#31O!;;^'4!;;^+4!;;^M4!;;^%4!;;^:4h!#31$!=~|J!zZ+e!zZOb!zZ2b!zZC`!zZ6_!s1,^!zZ]b!zZ\VQNAf3!zZ60f6!vc%WQ!vf3!zZ0d!vY&f!vYOc!vY2c!vYCa!vY6`!s1,_!vY]c!vY\X!#5x5T!}2+4!}2'X!}2/!ud$d!}25!wC47!wC%Y!{7&i!#3$Ae!wL&g!wLOd!wL2d!wLCb!wL6a!s1,`!wL]d!wL\Z!#5o?g!#4W%e!#5o0!2Bu&NZ!wc/!0j/$!wc1!#5mO!;E2%4!;E2$SN[!#5mO!;E5'4!;E5+4!;E5M4!;E5%4!;E5:4!;E5O!zN19!zN%\!sp&k!s5%]!zQ>h!zQ&j!zQOg!zQ2g!zQCe!zQ6d!s1,c!zQ]g!zQ\^!~w6[!z:+8!z:'^!z:/^!vQ%!z:2!vm-i!vm&k!vmOh!vm2h!vmCf!vm6e!s1,d!vm]h!vm\_!~@@k!}&&i!~@1!2MS&N_!w+/_!sP%!w+-!~>Pn!t:&l!~>&`!~>Pm!~>+k!~>,g!~>Ni!~>&h!~>:50!~>N!yo+k!yo&m!yoOj!yo2j!yoCh!yo6g!s1,f!yo]j!yo\a!}^6`!yX+<!yX&!v<%n!v<Ok!v<2k!v<Ci!v<6h!s1,g!v<]k!v<\b!|G/bp!{]$!|G0!|29!;Pn%4!;Pn$SNc!vo+=Q5[!$0#$Ndg04@PSNeQ!s%4!sb%5qg04AXSNfQ2@g04BUSNgQ?CQ3M!uO&l!|A$:YQMp!|Y&h!7$w$Nh!&az,3O2SNi!#_W$jQ5wQNfQ2FQ!&df'l!+9Z-O2O3!$IN%GQ!%,Z&N!+5,'Q!so%!sl;a!sg,H9!s_15JQ5eQNi!3'E%2LO2SNkO2QNk!s['q!sV$@!7%4%5JQNh!0gF$!3Vv1!um%3MO!'-\$3Q5x!s`$B!2}w%!36u'l!36u%!t/&!w{%SNl!'6p+!{]/!wl2!{]+o!{]Ol!{]2l!{]Cj!{]6i!s1,h!{]]l!{]\mQMe!{]+m!zL%Mt!{]C5!9,Z%4!9,Z$SNn!vo+>QNdQ!{P;n!xh,!{F2m!{F4i!{F&o!v}&m!{F'!7DS$Nq!zX6m!{F3SNr!{I'R!{I$SNs!{L2!t3$t!{O8m!{O+SNu!{R&:O1SNv!{U6pQ!{J-SNw!{M9o!{M8m!{M0SNx!{P>m!{P-SNy!wq+!#;M$ef0O1QNlQ4FQ1DQN!'@[$!x391!x3&o!x3&z!x3+?!x3?o!x3<n!x34j!x3&{!u3&n!x3'|!wd%}!w<6n!#4S5!uL%!w|-|!#4J9n!#4J2;!#4J7|Q!#4?C{!wp8n!#4?Jn!#4?6pB012Bf0QGRQ>;QGRO1O6!#4I0!|XB!{5$GRO1Q!zr+uO3QNvQ!z0+!yS'!y1,QN:Q!#wA'rQNd!#w9&qO!#w91r!#w9+dO!#w90!#B]&1!?,l$qQ1ng04C2!s4%O2dO3QNdO3SO0Q56Q1=QNd!sV$!z;9!:Q`%51!#FG0Af0!z7;51!z7;!-`S$!z70l!z7%O!3z&%!sH$3O2!0G2$3S!yR750!#;d6GW!yW1!s@'!sd9!z8/?!z87!z3&!z8?!&y`%!z82!uZ&!z8E!tW$!z89cf1Q1rf0!z22!w\-2!w\&0!w\1@!yM$!w]:0!~n<o!w]4k!w]&4!|4&o!w]'5!w]%6!~16o!w]8U!w]25!w]9!sd%!w]/=!w]85!w]E4!~o8o!~oKo!w]8!#Y5$G!;89J51!xP%;g04CUSO7!s_I,3HLb!xN$!|V%!|M21O1O2SO8!wq0m!wq&9!ym&1!wq':f0O>!u&K!y:&2!vo,O:O2SO;O3SO<g04DfSO=!td%5JQO:!6s8$O>O2SO?!u^$FGSO@!u^N!tA&3!#34;2!zU4n!7Z]%X!sE'!u_$A!zR%BQ!to%2!to$A!'+5&OC!~Z,2!za/SOD!v@RQOB!zx,ODO2O3g04GYSOEQOC!s8%;!%0T~!%0T~!%0TS!%jTE!&oQ%4!/u:$OF!%N-GOF!1^a1!%11l!%Gi$1uQ=wf!y2$GO2Q1\QOG!20y7!%Wf:!%d|'E!%d|+!%Wx-5E!%Wx1NfbO!3G7-!$sB~B212I!uc0!&#[4!#Zw$!s;'O2SO!'+L$QOH!uF'O2g04I;SOI!~1Q!~4&5!~4<4!~4350!~4/4!~4'J!#=V94!}z1K!~[%LQOE!~^&4!~^$J!~^&QOKO2SOMQL!v&$L!5b@/ONQOJf1!'`H~!'`HN!{}@=4!&{4+4yQOF!7Y+I!|&%!{s'yQ1DQ<u!%W5$1uQ<uf0O2SOOO!#`0$!{Y+!6dN&5F!{2-O!0R$~!0R$3f0OB!#7DOLQ5[QLZ!#?X1J!#7N%JHSOPQOMg04KnSOQQ1DQ3dQOMO1QONg04MFSORQOJ!%%~$O;Q!#:mR!{e,6!{e<5!{e41!{e/5!{e'S!{e:5!{e1T!#Af&L[!um2!sg$SOUQOP!|&,5!|&$S!|&+TO2SOVQ!v',VO1!|5$!;B,+O2QORQOS!%,4%OW!tZ2aO2SOX!#<8SU!#<8,X!u;$OEQOW!s3%!#<3~!#<3~!#<3}>[!#<3%Y!#<3HY!#<3~!#<3$>g!#<3$!0ok%OZ!#<3XH!#<39H!#<31Qfe!#<3~!#<3AM<!#9//!0q{%O[!#;v+Q!#;qU!#38+8!#38;7!#3833!#38-7!#38&\!#3897!#380]!#38'^!#381!sg@!~E$^!#3Z$_!}b$!#3],7Q5JQO\!#3]']O2SO`!#3],`!#3]%^!#3]2\!#3]$QO^O2SOaQM>!w3$>!w30b!#Od&\!#Od+SOc!#=O~!#=Om>[!#=O0Y!#=O\1vQ<u!x;/d!#=_'Od!#=_$e!#=_;I!#=_~!#=_p_Q5[QM>!z^2c!#8u$PQOa!yq-aO1QOb!yc$c!#=P+7!}AZ!}D&9!}D<8!}D44!#T/%f!}G&8!}G'g!|^:8!}G1h!}G+`!ug2!sg@!}G$!#rY%[QM@!#X}7g!|?/j!}t%k!}q'!}w-8!}w$g!}w+hO2SOl!w+-l!}w&`!}w3g!}w'iO2SOm!sY-m!sY%M@!sY3j!#?1&n!#ZT,f!#_37!w4%!#ZT$SOo!#?LSk!#Wv,o!yU%=QOn!t@$!#lQ$O2O;g04N\SOp!yJ]!yM&:!yM<9!yM45!yM&q!ua&9!yM'r!xd:9!yM1s!yM+a!yM2!sg@!yM$t!yM+A!yM8r!yM/u!sS%!#_O4q!wy89!wy0v!s,%w!w>$!z549!sn$r!z5+sO2SOx!yZ-x!z5&a!yZ3r!z5'tO2SOy!sY-y!z5&A!sY3u!sY&5JQOv!#[d'z!#em29!#a6'SO{!z/Tw!#b6+O!;G_%4OoSO|QOz!s8%;g04QRSO}!$1WK5!;58%5!;58T5!;58'5!;58+5!5<W-O~!$1WB5!;5;%5!;5;:5!;5;IfKQO}!ucD>!uc&<!#iQ0LQ!?u0'!utM=!ut+;!ut,7!$4JHL!z_%!uq%8!uq30fN!$kw$!uw$@!uwA!#334!#36%;!#36;!&Zu$P0!#39/6!#39$P!#p;&!4d;$2SP2O2SP3O3SP4!~V6:!#3?/P5O2SP6O3SP7Q5[QLb!~a1!ss%8O3SP9!ss;aO2SP:O2SP;O3SP<Q5[QMB!#3Q6P!#pV,SP=O2SP>O3SP?!#3W5P!#p_$SP@!#3Z2:!#3Z-PAO2SPBO3SPC!#pk;:!4=5&PDO2SPEO2SPFO3SPGQ?p!z9;=!z9&;!z91KQ1rQPG!z:R<!sY$!z;$:!z;,6!z;2SPH!z>$SPIO9SPJ!zD3K!z<$!zD&7O6SPK!zG03U!zA&?!zA5SPLO2SPMO2f:Q?pQPJQPM!uu$!#5#IPGQPI!?{$5QPIO3SPN!?uS$!uc'O3SPOO2g04QlSPP!t1LO|!#8k8:!y&$2!y&&QO2Q!zy%R!#8;+PR!#8n%b!#JN-PSQORQP2O1SPTO4O2Q!zj%U!s_-U!#8t%B!s_0V!s_$=O1SPWO4SPX!#8}$P!#mc$SPYO2QPEO2QPIf!#|+$Cg04S8SP!wf$:!t/&!t5'!zG'!|H,ORg04TPg04TnSP[!s[%PHO2SP\Q1IQ3>O1O!u/$]O4SP^QP5!sZ%V;SP_g04V[SP`QP\O!6[{%1SPaO4SPbQ1vQP!9w@,SPcQP_QP`QPHO1SPdQ1ug04X2SPe!|d/O2SPf!z^%!|I-1eO2QP!z^$gO5Q1C!z,$C!wr<;Q5J!#4q2;!#A%37!#4n%!$:i%!sH$3O2SPi!#>@&!#3m';!#4b-O2SPj!x'-j!x'%!#iN4!tA$SPk!#>91Pi!#>9%!t,1!$2P$P!#Fe,Pl!t$+Pk!vj/m!sx2!#53%i!#z+,!#?C'!#4~+!$;2$SPn!#4~2;!#4~,!uq'!#4o1;!#y},!$xZ$Y1!%mt$Yg04YQSPo!yT&XQPbQP:QPcQPYQPfQPEQPgg04Z`SPp!uP$^!zW:PSQPTO4SPqQPVO3!sF&!z5$O3QPWQPaQ!si%!sl$!#3c$!sL'qO2!sW+O2QPVQP5QPpg04[=SP!#Rm%!sa1!s+%SPs!s_%O1!s-+PqQP^Q4eQ!s_'Ps!t</!vN$!tX%!sG'!uB5!u7+!}06O3QPTQP]!uE,!sn&!ta't!sb3O2SPuQPuQPS!}w-!$0_$P!2?q%QPuO2!#W'~!#W'kOFQ4|!+NH,!#VxROO!%,[%!#VV4L!#VV/SP!%qF$!%i[~!%i[-8g04\RQP2QP\g04]bSPwQP0!#A}+QP1QPH!#52,!%nV~!%nVJ!#gV9!5%ij!4sb'!+nEEPxQ1!5%\3!-&_$!#fA,SPyf!4W\%5L!#ef$!1En~!1En5g04_1SPz!xH,p+03DO2Q:x!xR&!xH~!xHL!#l?@!8Qp,!#lE$BkQ6qO3!8Q{LSP{!}L,!8Qt'!#a<$!#:N+|!#LH%!8R',SP}f0p!#k6%B!}X~!}X33SP!#F+$DQP@Q5JQPH!#;^$Q0O3eO8!sB'QQP\O3eSQ1O3O8O8!#6V~!#6VlYQ4|QBq!#6V[eQBn!#6W0Q!#6@~!#6@9`P!#6@$Q!wC%Q!=?;$!#>#&QPVQPWO4QPb!4uW%3^!#?^$O3e!}+~!}+j<!#kG,Bk!,/]-!%}jE!&0d&!11s$SQ2Q1vQP!=mT,!x''!#;V-!7Hq~!7Hq5!|O&:QPcO3eg04alQP@!#;<0E{!#Sf$!wu~!wu/!wr3!+oQO!4ci$!83g'!wl;Q4`!+oQ~!+oQ4O3!&n>%Q0!y2,Pn!5Kq,P~QPdg04cHQPHO1O!5xQ~!5xQ4!#?WT!9rf-!sH99\!$$Q_!-lX%!4m5'9[!$#qK!$#e&6vQ1Ff2Q:uO!&|K'!}3%!-b2$Yf!#Ma%!$#`:!4~c&Z!#@N+!#|+'LO1fj!#@\$!t\%!ya~!ya0!5,C&PYQPfO3SQ3eQQ3e!yw&P!#8q+!#x,$!#O~/!#TL'!z6+!#7&~!#7&g?`Q4|!8~L26q!53z%!#75Q?a!#A&+e!#SO'!#7,'!xT,!#7,~!#7,;DQPgO3eQPE!4gv%PD!4gv~!4gvB?hQ?i!v4+O!#G]$!9#w0!,'Q4!v?x!s+$!,'Q%!56,,PE!vO$SQ4eQQ4eO=QPIg04d!#_9%PHQ1!#?K~!#?K-6uQ!:$N+!~z%!#LS~!#LS4Q1\Q1uQP!9gF%Q5!#`9-eO4O6O>Q?pQPNQPOg04f4SQ6!#hG1!vQ&!$RN$!#>+~!#>+L!$:[]q!$:MG6qQ!9\7-!#>r=1FQ6WQ1YQ1e!#9+%!,/U~!,/U5Q7Q!+Zq,!xH%!#LY~!#LYN!#>B9!#H+B!31~/Q!&Rq+Q8!,'>PYQQ!%cM$>7!$>=4!6^%05M!}S$!,'7~!,'750000!@dC'!|z%1eO3eO8g04gVSQ9!#ov+CQ41QPFQ!s:/?Q3~QPB!s:0<QMBQP>!s:09Q3xQP;!s:07QLbQP8!s:04!sN$6!s:-p+05;!t4$3!$`k$!yp~!yp-HgQHh!1=\-3QO3SQ!3aD~!3aD3SQ;Q56Q9~Q2@Q9!1?a$vQ3~!9WW'!,@$%012MSQ!,=J`!,Pr^HjQHk!1;r/TO3SQ!ul%!#=#:A!v>-!#=#wQ1YQHs!vA$SQ>eSQ?QM^Q1@QP3O2SQ@g04hjSQAQ2@!#~a$QBO6!w603wQ1T!w6-3!w1'Cg04j@SQ!%&H$5PQ!%u@$!~S$O2SQEQ@d!~a&!$H~'!$G<$4Q4kQQEO1SQFO3SQG!/63$!#Fm~!#FmK;H!#F,D;J!#Ek&p!5{`~!5{`8QHQ1Y!w9$3~O2!#ZF~!#ZFLL8!vSEL9!vS~!vSB!{l&5RO2eO7!{9,;SO3eSQIQQ@QQBO6O9!vm~!vm/I>QI?Q!#6G~!#6G6J!~7'F!#6G,x!#6G8K!#6G~!#6G?IBQICQ!#67~!#67JIF!v1$eSQL!#64&6O2SQMQQAQ2F!$-7$QN!#6/+F!#6/,x!#6/3OQ!#6&+QG!-u,$!#5J~!#5JL|!#5JE~!}u~!}uE!#5G$x!#5G~!#5GOB!#5GEC!#5G~!#5GDIF!#5G2xQ9gO3eSQPQQMQQN!#5G~!#5G1GlQGp!$`m-L!-fx,QQ!0P%D!$#v/p+02=p+02?p+03Qp+03UO>SQR!ut$!w&~!w&0!~S&!$@g%!#6P'Pk!#6P6!#6M~!#6M@YQI[!0HhL5O!w-2@p+02Bp+03TflO>SQ!&w%$!#7?~!#7?C!'C2$I_O2SQT!#7J$!#7G&8O2SQUQQA!$F80QV!#7L+!ww,!{~%!ww,!#7Q%g04kTSQW!#F?'!#7\%O4SQXQQG!tK%QQ!#FW2QQF!sA&!|c~!|c-=6Q=9f0QQQ!|293UO4SQY!vV$!#4#~!#4#1!$<l'Lb!#7V~!#7V3!#XV8!78>OM2!$ouN!tC,!77M$>^Q!77<L!ws0fiO4SQZ!t7$!wp~!wp3QTQ3rO2eO7O5!{s&!|f%3eQQUQQVO6O9Q!#Df-QKQ!#AC+;O2SQ[!#AC&:O2SQ\!#AC-QOQQPQQ[QQ\!#H&~!#H&2tQIuQ!#8Z~!#8ZMm!#8Z~!#8ZTwQIxQ!#7h~!#7hMMB!#7h%]!#7h0>O2SQ^!#7h/=O2SQ_!#7h=m!#7h1QQWQ!#7Q$!t4$!#7Q8!sA%!zS~!zS->]Q>_Q!#72~!#72AMB!#72~!#72wD!#72^1vQ>!=@F-!#7?>Q!#6x~!#6x9]!#6x3!{v%3eQQ^QQ_!#6x$!#d%,Q<Q!#`K+BO2SQ`Q!#`F%AO2SQa!#`F-QCQQIQQ`QQa!#6x~!#6x1J7QJ8!#W|~!#W|5!uj'B!#6s+41!#Wy8b!#6v~!#6v?J:QJ;!#Wy~!#WyKJ?!#g2%c!#6n'FO2SQd!yb$BQPEO2SQe!yb,B!#6d+!vv,!#Wy'f!#Wy041Q>z!#TO~!#TOK>q!#TOD>s!#Wy~!#WyH41!#Wy~!#WyNMJ!vPEMK!#Wy~!#WyDJ?!#Wy1!-+q$3eSQgQQdQQeO6O9O4!3O_$PKQPLQ?p!<mX-fKO3SQ!,\^$!$jH$XQ5!5^9'Qi!s?-VQ5[QO~!s?%j!s<'Z!5]=$!%5v$SQkO2SQl!2uE%!$rb&K!5ce$Qm!5ce3fK!5cb$Qn!5cb$Qo!sD3sO2SQp!5c_$Qq!sD3vO2SQr!5c\$Q!5dF,3W!5cO$Qt!s:-Y!5cB$Q!5dM,3[!5c5$Qv!s}0{O2SQw!5c/$QxO2SQyO2SQzO2SQ!sB$|O2SQ}O!6uu$!5_#%5=!<fg$1=!sr%f0!ue$!yD$cSQ~p+01_QQmfCQ5mQ4e!&[\$Q5mQ70Q1xQ2H!s/&!<qs+4O!AS1$!s?4J!s?:2g!s?15b!sa4K!sH&SR0!sB&6>!s/'9!sv4o!sv2_Q4kQ1xO1SR!%vZ7SR!%``$2O6Q?pQQoQQ}!vC3p!vC2q!vC+R3p+01[QQnfCQ5p!vC-pQ!t#2qQQ|!t#3s!t#2t!t#,4p+01WQQpfCQ5s!t#-s!t#3sQQ{!t#3v!t#2w!t#,5p+01SQQrfCQ5v!t#-v!t#3tQQz!t#22`!t#2x!t#,6p+01OQ3WfCQ2`!t#,2`!t#3uQQy!t#3!zG3y!t#,7p!?#H$YfCQ2!zG-2m!t#3vQQx!t#3}!t#2z!t#,8p!?/\$[fCQ2}!t#-}!t#/!vy2{!sv2|!sv,9p+01FQQwfCQ5{!vy-{!sv-O!-/K/QQhe!u1$iQQl!u13d!t92!#5=&!t>':fqQ3XfCQ2d!u3-d!v43jQQk!t%3R!t%5vp!%%O$!$R_'!t8+fmQ3VfCQ2R!t5-R!vB=2z!t+3p!%;F&!sw&iQ3ZfCQ2z!sw-z!vC4QPKe!${\$fEf1g04liSR;f1QR2Q1|Q53f0O5O2i3Z2HrpB013!%Kg$0!v~,i3[4HBR!,K>$[i3\3HB!'\=$\!s9%pB!'sY$!s8C3\i3]3Hms!s3$]!sK-]i3^4__r!2MA$^!tV$]i3_4Hin!2Nw$_!058$n211100001012!s/$0!&-\${i3`3Hf!u9%`!sSEa2HR!sR$a!sRC!s+$2!sL'0!sL-124000i3b!78|$3bi3c5Hacc!uW%ci3d4Hac!uK%di3e4Hsok!s4$ei3f3Hfb!s3$fi3g3Hv!s3%gi3h5Hpin!sk%hi3i4Hsc!wD%ii3j3Hs!sx%j!s+$!#@$$|!&s^$!2nS&QO!;PK%!6&B$!6$@'S!&1[%U!&1[NR!&1[1R!&1[B!:Z:2p!;A1+p+04N!sE2Q!&1[LRO!&1[YR<O3SR=Q77Q52Q78Q7UQ7WO4SR>Q!5~r2!6#>'!6#t'1Q!6#G1!;,W%!3;?&89O3SR?O2SR!6$Y&8jQ8vO3SRAO3SRBO3SRCO3SRDO3SREO3SRFO3SRG!#Fu~!#FuK!$@jV!:z>%!7_I'RH!'mGIyQ6sQ9!7cg&O!$/\E1Yf0!{5$SRI!$q;$5r!#Wo0Q6!6F^~!6F^4!64Q$R<!6rQ$RJ!s4'WO!7-=0SQR<QR>!64\+R=Q7[QR!0,[~!0,[,Q9^Q!:|t3d!$[%+4d!4#'~!4#'<1YQ!vR,Z!vR7!:|q-R=Q7{QRE!71i+S!#Su&3~!89:~!89:7!2Z'+!5N+~!5N+5SRKQ!::k'!86T~!86T7Q;@Q!:5B1Y!uv0!$Xw~!$Xw9SRLQ!:/}BTQ5[Q>A!'q>-!6}V5:zO3SRM!#^e%P!zN6{!zN1|QRDQ!:/O'!{0&!']}'RNQRN!6h|/!sk%|O4eSRO!sn,81QRC!78&+!>>^/4RO1!s0,p+01!$d0&!sE,1!$a,&!s9%S!9<1~!9<1Bf!#3c&!#X`~!#X`4!:-9'R!:,6%!:,s+R!:,s:R!wl%PQ!-3b'!sc'SR!=7}%!sC4YO2SRR!77K$RPQRQ!s+$RQ9r!s/$P!77K%RPO2O!:,]G!xM0!%5S%!tm-!:,]%!:'1w;]Q;_Q;`Q!:%rC;dQ!:#=,g!#8}$1!$dPA!x3%!xK%!~Wx!712F!~W$!9ot$!:#2C75!:#2>!}r$!:#2-R=Q7iQRB!}o0!;7u06Q!:|R&!tnC!87S%!-?g1!tv<!:y7&!#4W;i!tv0R@QRA!7G|73~!7G|/QH!7Uq4R<!0{z$RS!0{g$!s<+7xO2SRT!vw%!+Y#&RT!7v>&QRS!+%3$!#AC6@!tn08jQ8v!#=o541f}Q!#;7$RL!7HZC!#83$w!#834!#7y>!7HG-!#7y$!6PS&ROQ!6PN$R=!'|+6!6Hv+!w8%0!sQ$>QRGO3O4SRUeQRUQ!6OR$76!#Jk3!6Ng&!#JI'!#Jt+1!sS3!#KR+[!t6,!6KX;SRV!6Jf0TQ75QRVO4SRWeQRW!#ew-p+04W!#ez$RX!6Ja7W!#e}$RY!#e}$RZ!sG6sO2SR[!#f$$R\!sG6vO2SR]!#f'$R^!sG52`O2SR_!#f8$R`!sG6!tp$a!#fE$Rb!sG6}O2SRc!#fR$Rd!tR6{O2SRe!#fX$Rf!sh6HO2SRg!6Ja$Rh!sG569O2SRi!6Ja$Rj!sh6YO2SRk!6Ja$Rl!sh6>O2SRm!6Ja$Rn!sh6dO2SRo!#kN,Rp!sL6RO2SRq!#\Z'4R!#\Z0SRr!s[6zO2SRs!6J9/Rt!vF6]O2SRu!sN&P!sN%v!sN6_O2SRw!tS$Xp!6py%1SR!x0$y!sV6bO2SRzQ!sG%{!sG6!ur$|!6Ja$R}!3de$R~O2SS0O2SS1O2SS2O2SS3O2SS4O2SS5O2SS6O2SS7O2SS8O2SS9O2SS:O2SS;O2SS<O2SS=O2SS>O2SS?O2fxQ?pQRZQS?ft!s1$\QS>fp!s1$^QS=fl!s1$`QS<fh!s1$bQS;fd!s1$dQS:!6JV$RfQS9f_!s1$hQS8fX!s1$jQS7fT!s1$lQS6!6JV$RnQS5fO!s1$pQS4fK!s1$rQS3fG!s1$tQS2fC!s1$vQS1f?!s1$yQS0f;!s1${QR~f7!s1$}Q4Sf6!6JaURXQ!&e|$:B!6Gr5RY!sD-!6Gr3R[!sD,!6Gr4R]!sD-=!sD4_!sD-!6Gr3Ra!sD-4!sD4c!sD,!6Gj4ReQ5[Q:!=jd1RgQ5[Q>x!s<2iQ5[Q;L!s<2k!s<$y!s<2mQ5[Q<4!s<2!}Q$;M!s<2q!tp-!6F}3!}&$!sD'!6Fu3!|x$!w:'!6Fu3!|n%?7O1SS!<\9/RzQ!s72|!t4-!6FbSSAeQSAeQ@`Q:B!}E%@eO3SSBeQSBQ?pQ!6=a$!6=E7!BFR$SCQ!6=E'U!6=E&SDO2SSE!s[0!#34$!s[&!3Jm$!s8'!6=E$SGO2SSH!t>$u!s+$!6/W&!6;<,@vO2SSIO2SSJ!sJ$!6;m&!6;5-`O2SSKO2SS!67A/!#5W$2SSM!sQ&Q!6:i$SNO2SSO!sl$8Q!6:+'!6:_$!6:>=!uB&!#JJ,UO!4u`%S!t6$RQB;O2SSSO2SSTO2SSUO2SSVO2SSWO2SSXO2SSYO2SSZO2SS[O2SS\O2SS]O2SS^O2SS_O2SS`!60A~!60AJlO!4[s~!4[s~!4[s=QBNQ!6+w1!u^~!u^7!$'0$@lQS`Q!6+w~!6+wLhO!4aL~!4aL~!4aL@!s%/!#TO&!s%$!9@L?Bg!0,]/!5K/,f1QGi!5Jc^<m!,EHD!/j`f!%J2E!5Yb'!sr+!5xqa!/WOXFf4!8o5$!/k,$=\Q!5x`Y!0$->!$`VE!{t,1Xp!5W[%2l!8vK&!$?l-!~~~!~~/SEQS_!s/$CQSD!~~~!~~7!-jw'!?`K,!s8-!7I?3!#39~!#39~!#39M1DQ!6'h~!6'hY!,Y'<!#wtE!5eE6!6+V{!~iE!6+_,BvQ!6+Gr!~k+!#FP-!?hy$!6+_Pg!#3+4!{v$!{L%!#3&~!#3&4HQS^!s/$FQSG!#3&~!#3&8!#IF$gO!6+b/!#3#%5!#Dk~!#Dk~!#Dk@VQ!6&O3g!#|P,!us~!us>!#E$%uQS]Q!6&O~!6&O4QB[Q!5zwFY!|<,!5zw~!5zw~!5zw>QBcQ!5o|Q!v0+1l!v5%!uK%!yH~!yH6xQS\Q!5o|'!5mB~!5mB-QBmQ!5ciQ!vG/!vA%!#6g~!#6g4JQS[Q?pQA0QSI!#6g~!#6g7p+04e!v&$!5RI~!5RI~!5RIJQBsQBwf0QC!5YYNe!y92!v=%!#=#~!#=#9@~QSZQ!5Xk$SLQSY!yJ$3QSK!yJ~!yJ8\p!'v<$`!5NF~!5NF~!5NFJQB~Q!5V00!5Kh~!5KhGSOQSX!s/$MQSN!u}~!u}/C3Q!5T0,c!5T0'!|/$T!xh~!xh~!xhBC5Q!5QR0!ui~!uiC!55N%8QSWQ!5QA'SV!5CY&<QSUQ!5Pw'ST!s/$!5Pw~!5Pw1C=Q!5Ku/W!%kS~!%kS5!5Ff,SS!v3&SR!5Ff%SPQSQ!#5w~!#5w7!$4S+!&dk$!$4b1!|?~!|?~!|?BFQ!5Di3!#L+$!us~!usDO4Q!5>&PQCIQ@Y!5;6$SaO2Q1\QSa!5519@Y!5;6$S!52L%Sb!sO>SO2SSc!sO&c!sO>TO2SS!-<0%Sd!5;69@Y!5;6$Se!sO&e!sx>^O2SSf!sO&f!5:e9@Y!5;6$Sg!sO&g!sO>`O2SS!53W%Sh!%qY%!sO7aO2SSi!sO&iQ!57w8@Y!5;6$S!53x%Sj!58q9@Y!5;6$Sk!sO&k!sx>dO2SS!54A%Sl!sx>eO2SSm!sO&m!5;69@Y!5;6$S!54b%Sn!w7>}O2SSo!sO&o!tI>~O2SS!55'%Sp!uC=C[O2SSq!sO&!7+/$!sO9!y'$!/}-%Sr!sO>!xZ$s!sO&s!sO>!x1$!55m%St!sO>!w`$!<1}%Su!sO>!w7$!566%Sv!sO>gO2SSw!sO&w!sO>iO2SSx!sO&x!sO>kO2SS!4N~%Sy!sO>mO2SSz!sO&z!sO>oO2SS{!sO&{!sO>qO2SS|!sO&|!sO>sO2SS}!sO&}!sO>uO2SS~!sO&~Q!59vhT0eQT0eQCxQ@YQDJO2ST1eQT1Q!5+J3QDWQD^!5%V&T!tt$\QT2!5$uC^!$AT&!s_%!8N=%T3!s_G!5%V$T!3f&%T4!5%V9T5eQT5eQD]QCJQD_O2ST6eQT6Q?p!4vA+XQD^QDfO4ST7Q!4vZ-!s?$!4vZ'R!4{p%T8O4ST9!sP5DdO4ST:!s?6tO4ST;!s?6xO4ST<!s?5E5O4ST=!$9q$T>O2ST?O2ST@O2STA!$'B$ERQ!4jF~!4jF-QE\Q!4c<6n!3mX~!3mXM!y5'p+04YO2STB!#Km%Y!#W{%O2STCQ1FQTB!#Qq%!516&ST!yt+a!se&!sb'!/bH&TEQ1!$W|$!/b$,^O!/b$-T!}N-!#f#$_!#f3$Y!s5,!#;g%ST!/ac-fp!4`1&Q!#D`'`O!/b7'TH!sR-ip!4`='>ZO2STI!/a}9!tC'i!$q,%STJQF!#p0$!,R,j!,R#K!2Lp$p+04Dp+02jp+02ep!2Ln&`p+02\p+02Xp!2rF&!2Ln,p+01Gf5O?!4DO9^!4DO$TK!$OF%!sD$vQTK!2Lp4^!4DL/!4D>-!}#$!4D0'^!4D07T7eQ?pQT9QT!4D0$aQ!4C}~!4C}-!&'742nO3STL!{z$!}0~!}0/ST!%R?~!%R?@FhQ!4?W11O3ST!$Yr$!uv%!%BW~!%BW9!zL9xO2STO!2+H$TPO2STQ!zR'O!4?],TR!zU,R!3ml6T8!0ZE-!#8a$P!sB-STS!zn+TS!zn69!zn%:QT@Q?pQECQ!50n~!50n/EGQ!5-S/Y!#Ua~!#Ua5!5%M7^!5%M$TT!50R%!w\'T!5%J/!vp&!5%E,QEN!wN3!5$r&^!5$r7T:!w@%;QT?Q?pQHCQ!2m]~!2m]-QHFQ!2jO6n!2jO~!2jOMTCQTDQTEQTFQTGQTHQ!#:`:TJQ!2`Kq!#:N~!#:N6!2`C8^!$cG$TU!#:N1U!#:N7!2`@,!2`2-!zD$!2_|'^!2_|7T;!zD%<QT>!zD$ZQ!29E7XQ!2_P/TV!0eg~!0egAHaQ!2[n-1O2ST!9Eo$!#83~!#83?!vY$[QTVQHe!0`#+!@+>&!#;Z~!#;ZAHjQHkQ!#;J~!#;JFQ!2Lm$!2L=$=f1QI!-SM%!0Kg7!#;Q-!2@vCXQ5[QTPO1Q!2@^:!#MW$!2@^,!2@P-!sC$!2@B'^!2@B7T<!|2%=!0o1%!0n~$!0M?4X!0ns0TX!|2~!|2CJ4QJ5Q!{}~!{}LJ1QTXQ!0h~-X!0h~~!0h~2!%bv%!#G+~!#G+4!xe~!xeB:QJ;!~M~!~MJ!0`H$!0_z$=f1Q!0W6HTO!0W6$TYO2QTR!~P%!|u8[QTYO1Q!0V{:!#B]$!0V{,!0Vm-!sC$!0V_'^!0V_7T=!0V_2Q!0VJ'!sf$7!0V60T8!s8'!0VQ'!0Uj,!0U<-STZO4ST[eQT[!,tk&!0Tn?!,|_>NNf!0Qz1!0QpQT\!0Iy6WQJiO3ST]O3ST^!/Sf3!0=B-!-5KD!3-{'!#Xh4_!#Xh0_!#Xh2!A:h04!A:h+ST`!#Xh2a!#Xh0a!#Xh,a!#Xh2!A76'!s5+!$P$&O2STb!#XzAj!#Xz'cQ!/q=q!#ERK!2~q,p!2~o[?O:Q!/pg;Fa!-'H1TdeQ!s&'!zv%T\QJYQT]Q!/k=7I6!/j}&TeeQ!s&&STf!sc-WQJiQ!0Hk:EKO!/?1'TgeQ!s&'!tJ/JhQ!sw0dQJg!-=:a!zm+T_QT`QTaQ!y#;TcQ!-1pq!xm~!xm:!-1G;HW!xm3heQ!s&'!w7,!-&R$!-'z6JI!-'m&TieQ!s&'!-&z$T\!%,t0!,H$+D!#4;'XQT^O3STjO3STkeQTkQ4eQMRQTjO!-&E%!,ES270Q!9uK$MVO3STl!s7$!,uY8Z!s40XQ!,u4&STm!,N:5K6O2QTZO5O7Q!t_%ndQTnQ!,r>3TlQT!sa'TZp+04]QM_!,oj5[Q1pQMdQ!,o]K!,oU'M!,oo-C!sX+79Q2D!s40E!s4+!,oAKMq!s8'!,oA<8>!sS'!,pY&!,oA'!,o9B!,o14!,o%'!,ny=79Q7M!tz,!=Zs&1eO1O2STo!sV'!vQ+qQ!,o6l!,lC+!,o+$ToO4QMsO3STpQC[Q!,_5'!,_+'R!,^r&!,_G+!,^`,MvO3STq!t00!,]X0R?O4QMyO3QT!wT$MzQ!,Y|'M~!s/'!,X-&M}Q!,WN,9STrQRV!|Z&4eQ!,W'3!sF$O4STs!|S%N3Q!,V~1!{%%!{j0`!{b$STt!%7#'8QTs!,Vv$Q!,S45Tj!,S45^!%__%Mc!%]60Tu!%I/&!,P^6!t\%Tt!,P^6QN?QTuQN@QTrO1STv!,PT7QNBQNCQT!$,r%}O3ST!-fj$!,Jf,`!,2QA\QTuQTr!+r$<^!~6&\!'fc0!,CA&TuQNI!tu&xO!+jP%Tu!sX%NL!s@&!+_Z+O2O!,Ou=N>Q!uc0TwQ!,R@3!u2,]!sV$!u23!,Qy7Q!tk,!,Qg%Q!tc:!+~IO!@Uw%4!@Uw$STz!+~IO!@Uz'4!@Uz+4!@UzM4\!0[_'!,1a9cf1O2ST{O!,1dI!wN'JU!wN4!yn+!st3!wY0_!sa$!wY3Tz!wY4JU!wY-JU!sb%!wY4!y,'RQTv!,Fz,TwQ!,Nz0Q!,K=3!y,5!,K=+!,FO'R!y,/!,K=%!tR2!x}P!@V^%4!@V^$ST|!x}P!@Va'4!@Va+4!@VaM4!@Va%4!@Va:4g!x}%}!x}J!,FO'd!%mqNa!%mq1a!%mqB!,BU2p!-2[,!,Rp5Q!%mqLaO!%mqXQTv!,FL,!{c,WQ!vZ3!z70cQNV!{c6|!z7+!,CT'V!z7/V!sb%!z74!tK2Y!,GhBNX!{\6!,Dy+!,@<'X!tK/!wi$d!tK1!{ZPi!{Z&g!{Z&~!{ZPh!{Z+f!{Z,b!{ZNd!{Z&c!{Z5!,?>2!#5M<!w,/!,@&&j!#<#Ag!|&&i!|&Of!|&2f!|&Cd!|&6!,Gq=!|&Nf!|&ZSU0!{J6~!y}+!,@#&U0!y}-U!#4,$!y}3!,Cn/N^!z}6!,A#+!,<y'^!z}/!,A#%!s~-!z{P!#K{&k!z{%U1!z{Pl!z{+j!z{,f!z{Nh!z{&g!#7W:o!,<yVj!zX&l!zXOi!zX2i!zXCg!zX6f!s1,e!zX]i!#7\[!yU3U1!yU+!,<v&Na!yU/a!xk%!yU0!z=/!,=^+=!,#\'!vy%!+x&:k!xg$!+pS-g!+PL,!sE$!7Vw$!+uh,!+ub'k!'Qc%!sE$!t^%SU2!,6j8!ti/!uQ&b!,3{-!,<Z%Tp!uQ:!,7R+!,&/'j!ta6l!ta5!zL%!,/x$U2QN~Q!,$i=!,/d,@!,$R%}!t56n!t57!+}1<!,+=,?!+|r&q!s}6m!s}6!}Z%!+1IHp+04!,77$!+LSRp+05!}y%QO5!+@eOO6!++S$4oQ5JQO5!+G]'Q!+GXPO3!+,C%0!sn$2!#g[&U3!v>+!,&{$eO2SU4!+BYS!{#-U4!w#$O|QU3!s3%;Q!+BON6!+8W%4!wj$!+BOO5!#7&&53!#7&+o!'r:,U5!#7,B51!+8>%0!+BO:8!+BOIC!+BOF5!uc&!zO%!{-+D!+BOV4!ut+2!ut,n!#9xHD!y2%!#9x$o!+BO4F!+BO,7!+BODO<!}6551!yv+6O2SU7O3SU8Q!+>P<!??y%52!v:1CQ1rQU8!v;R3!sY$t!xP&!v<'!?@42SU9!v?$SU:O9SU;!vE3C!yg&!vE$nO6SU<!vH3E!vH-!?@F5SU=O2SU>O2f3Q?pQU;QU!5,}$!||JU8QU:!+>V6U:O3SU?!+>V+3QU8O3SU@O2Q!+>QJU8QO|QO?QU6O2QU:!+<X&Q!+<S$1!+1Y%1O!4qO,Q!+<:$1QU9O2SUAQU6!+:U2C!xt,2!#7+'!#^O'YQ!+6N$!t+0!t66!s0,O>Q!t6$QU6Q4eQ3^!sV,O2Q!B7<%!sr5O3e!%|v&i!sU0!s8/!sB-3eQPwQO8!#=e$!tH%9QU!,1d,!$'b~!$'b,PxQ!++r,C!$lc$Q!$D5~!$D55!++m'1!tN%;!++m$!v0%!u~~!u~/{Q!+&h&?!+&h~!+&h6!y>&5JQO9!$t-$5JQU!s1%!+&j-!zZ$O3SUBeQ!s&'!z3%!|b$!sK%!zy$O3eO=QU:g04n:!{g%U9!'f/~!'f/0!&CyW!&CL,!6&]96t!;]DHRIQ6w!;]:7!{O/fa!{L~!{L74:Q1\Q!'gc'1O1O2O1!'ge,U?QU@Q!'g`3!x&&p+04eQ!'c-1!#3n$!xD~!xD,!'zl9!%^24!0'Q&1Q4o!8%h0!8%tN!'h#@rQ6s!2a=,!%]Y^Ih!&Jl/!'|F+Z!'{XUYf!$-Y$f3!z;5!s+$!'{<&!+Ky&DO!1FJ0!xF&DO1fBfb!'{D~!'{D4!'dx51Q!'dx%!'cS+3QO<Q41QU7!s:-p+052Q3~QO;p!#fH$!$_V~!$_V<3HO3SU!uF%!~6~!~60!&~a-!$K'~!$K'C!$__/KO3SU!t}%!$?l~!$?l@Q>!&{,&O;O2SUE!'%i%O:O2SUF!'%i4UEQUF!'%i~!'%i7!yG~!yG>BQ!'%I~!'%IG!y7~!y7J!'%>'U7O2SUG!'%>%!#O/$H!'%>-QfQQgQUGQUH!&y\-U<QU=Q!&y\1CO3SU!@z`'=Q20fC!&5>$UJQ!&5>+UK!sI3RO2SULQ5[QU5!sI%M!sF0zO2SUN!&4V%!-s^$UOO2SUP!&yz1C!&:~$UQ!&yz4C!&:{$UR!&:{$US!sD3sO2SUT!&:x$UU!sD3vO2SUV!&:u$UW!u73`O2SUX!&:r$UY!sD3!ta$Z!&:o$U[!sD3}O2SU\!&:l$U]!tC0{O2SU^!&:f$U_O2SU!t7$aO2SUbO2SUcO2SUd!&z@14!&z@$!&z&$VQUQf;!&z&A!&y7'!&x|+!&xs&5_!s/']Q!&x[0SU!#_b$!&p@%USQUd!tV3pO2Q!&x=$RQURf;!&x=2!si2UQUc!si3sO2Q!&x#$NQUTf;!&x#2!si2WQUb!si3vO2Q!&wi$JQUVf;!&wi2!si2YQUa!si22`O2Q!&wS$FQUXf;!&wS2!si2[QU`!si3mO2Q!&w=$BQUZf;!&w=2!si2]QU_!si3}O2QR8f}QU\f;!&v|2!sf-!uv2{O2QR9f|QU^f;!&vc2!s],!%=E1UIe!tW$KQUP!tW3dO2QR:fhQUJf;!&vH2!u?2MQUO!sf3!&vH:0!&vH7dQULf;!&vH2!uf<!&vH7!,dd$!sw&`QUNf;!&vH2!v$3QU<!&vH&=f1QR;f1QUe!&vC-pB!&v=6pB!&u\2!s+$!&uU-!&uG%!s+$_!&t>F!&u8D!sL$!&u2c!tl$!&tF$!&tt%!s+$!&uE$f!s+$g!s+$h!s+$i!s+$j!s|$|f0O1n200212c!s}%2!t-$!s'$i3k2b!t,%!/Wf$ci3l3P!$JP%li3m3P1!s3%m!tm7!u;/i3n3P!#J'$3n!sSEo3P!$KY%o!sSEp3P2!$Kh$p!sSEq2P!tT%q!sREr3P2!tT%r!sSEs3P1!tT%si3t3P1!$M?$t!&{,Du3P1!$Mr$u!sSEv2P!ta%v!sRC!u%Ew2K!{v%wi3x3K2!tS%x!t#+0!s_;y3K2!#an$y!t4Ez3K2!y<%z!uUE{3K1!$Q&$!u6F|3K1!$Q]$|!sSE}3K1!u&%}!tUE~3K1!w,%~!t$C!sF=i403SH!sm$40i413SH!sZ$41!sZ+!w$4i422SHpB21!AR=%}!s+$~!}<$!}B%1i433HfP!sq$3i443HfS!s3$4!s~=!uO&453_!t`&5!sSE63_!u$&6!sSE72_H!sR$7!uT?84Hcf'!uV$8!uD$2i493BLd!s9$!6Z#${!s2%i4:3BLc!s3$:i4;3TDl!s3$;!sR,4:!s8%i4<3Cpb!tN$<i4=5C594!u1%=!u1E>5C59!$X3$4>!y`D4?3C!~H%4?!sSE@3C!tW&@!sS?2125i4A3_H!}H$4Ai4B2M!xR%B!t4EC2M!xq%C!sRCp!xj1!sL?6!sLH7!tlED3Har!sS$D!syG3j!sL'1!vH:!tG%i4E2HD!s2$E!s~H3!sLH4!sL=i4F3HL!z}%F!sS$!$^^%!yzC!sL$!|#@G4HBI!t$%Gi4H5Plens!uR$!|d$38!{,EI3Pdl!sY$I!sSEJ3Pfc!sS$J!sSEK5Pb!'7K%4K!u<?L3HP!u;%Li4M4_H!|7&Mi4N3F48!s3$N!xM?!t?%O4_H!#8V$4O!yvEP4_H!#8W$4P!t&EQ4_H!#8X$4Q!t&ER4_H1!}J%R!t&ES4_H!#9/$4S!sTET4_H!#Aw$4T!sTEU3_H9!sS$U!sSEV3_H!w4%V!sSEW3_H7!sS$W!sSEX3_H!xC%X!sSEY3_H!x5%Y!sSEZ3_H!x4%Z!sSE[3_H!x3%[!sSC!sL$A!sLH5!sLH6!sLH7!sL=i4\3HFm!|7$\pB!/u`8i4]3HR!y5%]i4^2HF!s2$^i4_4HAG!s@%_i4`3HAG!s3$`i4a3HPu!s3$!#Jw'0!~6<b2HB!sR$b!tz+!#4o>Di4c2!6jM$4c!s>$Mi4d5regs!t[%!,6_$C!sA$Li4e2m!s>%ei4f4reg!#5#$fo").
Qed.

Lemma z138bA : forall regs m0 m s regs0 n nl k,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> FRMS m0 regs0 -> Z3REGSA regs n nl k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s) -> 0 <= n <= mc ->
  0 <= nl < 65536 -> 10 <= k <= 137 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s 7 ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xe98)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xfd8)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (k + 1 - 11) 7)
    /\ (GREGSA R n 0 nl /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HAP HAS HCF HLb HPBL HRF HRP HRPs HRS HRSs HSP47 HSPH HUB Hmc.
  intros; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SendTree6a_5h.z138bA_h; eassumption.
Qed.

End Walk.
End FXG.
