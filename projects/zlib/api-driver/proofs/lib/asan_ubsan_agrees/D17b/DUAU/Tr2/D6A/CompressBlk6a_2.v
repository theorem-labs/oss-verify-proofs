(* AU port of the 11-15 text D17b/Both/D6A/CompressBlk6a_2.v (md5         ): module paths and names by the port rules;
   image literals by AddrAU name (    rules    x1    x1). Proof using pins: 15. Speed edits are proof only; closed
   types compared with the pre-speed text. *)
(* RETARGET     (                               ,                         ):    x1    x1 : the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                                    ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                   1 border Require(s) re-pointed at the twin's D17b/ texts, 4 line(s) changed; nothing else differs *)
(* b4 (seat of             ): compress_block on the both image, the literal, the latch and the loop's head, made by                           from the ASan text and the runs' files of                  What the both code changes (both-patched.dis l.133535-      ): the code points (a send's bi_valid store stands behind the join of its paths: the literal's site ends at the latch); the 144-byte frame; lc in x27 and dist in x26; the literal reads the frame cell SP + 24 (SPLA). The other comments are the ASan text's. *)
(* reloc14 dafd00bfa393508e962baf09a46d66b2 *)
(* unit-d            (ASan trees.c): compress_block on the dsl ASan image, part 2: the literal site, the symbol read
   and the back edge. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod BitsLib
  TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import CompressBlk6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmall6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrAlign6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CompressBlk6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.   (*                           's open-assert closers, qualified only *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_CompressBlk6a_2 () := KReplay.lz_vm "#%/~C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b4DUAU3Tr23D6A?CompressBlk6a_12CI!uz25Logic3and00C9!tGZ2E17BitsLib2BR!u6n6Segs6a8s6a_segs!z/>Z02!tGn;TreesRodA6a@trees_rod_clearA!wg~4PURE!wN_6MemRel9!s7$_out!yd~2GI!t+~3GIFC56Stdlib6ZArith6BinInt1Z2le!xz@1!s`>t!sB<3add!sC=pow!ue~6KREGSA!}U82ex00I!y+[4LibA5ExecF7mstepsF00C8!#5?ZPropExec4mkstK!#6sC!#80,!uH-4True01!#31t7s6a_rom!#89;4bool00!xU=ltbC!#8Tw;ds_sym_next!xU:q!#7'`9SymEx2Tac6reg_in!zn~5CLOBIK!w,A2!y}fgetr!wWl=!u<'Model3PBB!t%l9Send!s}$4BINV!#?0x7tree_id00!u-l6ZIface3arrC!u&~fc!t+~_dl!t+y>ds_lit_bufsize!w;s7arr_len!u3}pending_buf!#5+|bi_valid!t0y9!t0%!u8|:!vE,!#G$f3BRH!sn_8DSLayout8dsl_SIZE!sth=p!xz/!#9v8or!#9v`!#ES%;sub_franges!vpg6BR_out!u}h;dsl_scalars!swh:dsl_arrays!#9AlTreeM!s0$tree_len!t{i9dsl!xu$A!xUf6mappedC!#P_7notK!#StB2!uJh<!x@$!#B6%!uMf4cell!u2<3nat!#W7-!sE71!zhnym_buf!w&86eq_ind!|pg8BR_cells!v^f5!so%!#;pvget!#U:yBlength_code!v$%A!t8z:trodA_ok6a!y=`!sy'>tr_!u3-!u+n:!t1'6a3R6a!#<kx=!w?/a!#Z`zdist!xJ0!w@g<tr_!t#+!#B;z!u/+!v:{Bextra_lbits!v<o>tr_!t%-!yTz!u3/!v@|base!|r+!v@q!t%-!v@z!u3/!yZ~tra_d!yZ}d!yZ~!yZ%d!yZ~6a@!wM$!~+%!#40p!t#+!#40y!u/,a!#d+~SHM_of!t0~<!sO$_GIF_!#i,~13SHMC;!t,h7ShadowA4shz0!szr3shz!#aT~EREGS!{K_:!#cR$Expr2zw!#f,<div!sC=sub!u[~8amem_bndC>!t2{23FXG4Walk4HAS5!xsk!#K$$A:HIGHMEM_LO!#5NsApiF6a:CB_FRAME6a!wl<8ltb_spec!#kz;8BoolSpec00!#N8+5Lists7ListDef6Forall02I!#L0^!z2%8sideco!#{Yb!st+c_deno!#QR_!#lH+3mkEC!#Q5;app!#kY<lis!#Qr>!sF%1!tui6NoVa!#Om]!ym$3D6U!{w0u_13cbF!vhjF0'K!yDo5K!#5Fh4expr0:!stp3!stp2!stp1!wLp1K!$40?5Instr;branch_!sX$2!#ttA!sxU5!#6Mm9!#=H$Sym6sh0_rdC4!#6G%9micromega9SatDivModCZ_mod_nonneg!s,&!#6x;6modulo!sF<>pow_pos!sn&I!#}`<!#|><:pow!tV'!u/Bdiv!u/1I!sW5:ZM!s1';!t8%!v|$!$7B=!#5,$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!{f%!t|D5!sJF4K!uHL!tA77EnvRing5PE!~B%!stC3Op203!spE!}d>!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!$-g72eq01!srA=!sr0C!zH<4find!{,@!w'J5!w'E!wNF7!$'bd3rdn!#JBjed!#n-C1!$Er:?!s<26BvBase=bytes_le_to_Z!#?[h=symex_read_le!#lF78!#lF$_r!x<I!$:I<3mul!#8J<of_na!$:j<9mod_small!zP6;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!vb9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#sB?!#LOC1!#KYe9scs!#KZn=!tj%_o!xs$!#5^73and!#Jzj7pins_ok!#;o<prod!$A$]!#E{60K!t<A1C!x#:3nthK!#8O?!#@W/2!~TD5Psatz06!sOK2!tLN1!#9V?3!uZ,7!{:&?Relation!~l,flexivity!sTEBPreOrder_R!s]&e!#4?;;le_preorder!xh<:comparison!wx>!sL/2!#;0D4!#:Bjvv!{gi8vb_goa!#|Tm;LmatchModel8wb_range!t+yp!t+s!#j,$TabA!#yB-bound!t2u?!#w8+!t0zA!#u&-!t2{!#rt-!u>~!#pf'!wT{!#n\+!t0%!}_i3vf!#:Ii8f!}`'!#;@hrg!su$!#cke6region00K!srm!#Ea<7div_mo!$Xl<=mod_po!y@'!sM@neg!sM25!#Bn$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#<<J4!#8~=3P!#[t$!#;='!$\G43!t6K5!sOK7!#RNE7!#;'D5!#Z|75False!#i~g7flat_ok!#i3<s!}wa!zK'sok!t5@fs!#Fui8!}D&!~;]!$_A,6acc_in!sqg<rng_acc_litZ!#tJ~!#tJ+RS!#u[~!#u[,RS'!x'_7!x'%F7accs_ok!srg8run_accsC=!ux~XG4cbCA!zxi;entry!$sU$!|7<6!$3^%!vAf<symexF!#^f%!~Be9sym!$uc%1!#;Rfs!v-$!#P@`!ti5!#64f3run!$x==N00C!$ja?;bv_unsigned!sPA5bv_eq!#87freg!|jc!w_+_reg!#Asjchanged!stjsr_pi!$S^`!u\&5sr_i!#;Aginv!w?i4s_pc!snf9mem!#\Xd!vF+_log!{+A4BvWf!#kP9x!#ZC-!#eG1tra!x:h6s!$Pu$!yzh:!$q<$_sub".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*      step 1: carried word for word from the placed ASan twin (        ) by           *)
Unset Lia Cache. Unset Nia Cache.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the sites' stops: the loop head, END_BLOCK, the literal and match entries, after each bi_valid store, and the
   distance code's table index *)
Definition cbCA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.FBc [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xcc)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xeb4));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x338)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x174));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xb64)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x51c));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x740)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x978))] [].

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (LT DT : Z) (lfc ldl dfc ddl : arr) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation LB := (ds_lit_bufsize ds).
Local Abbreviation sn := (ds_sym_next ds).
Local Abbreviation SP := (sp - 144).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).

Hypothesis HH : CompressBlk6a_1.CBHa F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG.

Let HLb : BRH F S p PBL := CompressBlk6a_1.cba_L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HCF : call_frame F mem S PB PBL sp CB_FRAME6a := CompressBlk6a_1.cba_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HT := CompressBlk6a_1.cba_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT : 0 <= LT /\ LT + 1144 <= 2 ^ 63 := CompressBlk6a_1.cba_LT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT : 0 <= DT /\ DT + 120 <= 2 ^ 63 := CompressBlk6a_1.cba_DT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsn : 0 <= sn /\ sn + 3 < 2 ^ 31 := CompressBlk6a_1.cba_sn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLBr : 0 <= LB < 2 ^ 32 := CompressBlk6a_1.cba_LB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := CompressBlk6a_1.cba_PBL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := CompressBlk6a_1.cba_al _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPB0 : 0 < PB := CompressBlk6a_1.cba_pb0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT0 : 0 < LT /\ LT mod 2 = 0 := CompressBlk6a_1.cba_lt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT0 : 0 < DT /\ DT mod 2 = 0 := CompressBlk6a_1.cba_dt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlfc15 : forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 2 ^ 15 :=
  CompressBlk6a_1.cba_lfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdfc15 : forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 2 ^ 15 :=
  CompressBlk6a_1.cba_dfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSPH : HIGHMEM_LO + CB_FRAME6a <= sp := CompressBlk6a_1.cba_SPH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSP47 : sp <= 2 ^ 47 := CompressBlk6a_1.cba_SP47 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := CompressBlk6a_1.cba_AS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAP : amem_rng PB PBL := CompressBlk6a_1.cba_AP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HALT : amem_rng LT 1144 := CompressBlk6a_1.cba_ALT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HADT : amem_rng DT 120 := CompressBlk6a_1.cba_ADT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRI : rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) := CompressBlk6a_1.cba_RI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - CB_FRAME6a) CB_FRAME6a := CompressBlk6a_1.cba_RF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := CompressBlk6a_1.cba_RS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) := CompressBlk6a_1.cba_RSs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRP : rng RNG PB PBL := CompressBlk6a_1.cba_RP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRPs : rng RNG (shadow_of PB) (Z.of_nat (nshz PB PBL)) := CompressBlk6a_1.cba_RPs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRTAB : rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO) := CompressBlk6a_1.cba_RTAB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRLTs : rng RNG (shadow_of LT) (Z.of_nat (nshz LT 1144)) := CompressBlk6a_1.cba_RLTs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRDTs : rng RNG (shadow_of DT) (Z.of_nat (nshz DT 120)) := CompressBlk6a_1.cba_RDTs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRLT : rng RNG LT 1144 := CompressBlk6a_1.cba_RLT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRDT : rng RNG DT 120 := CompressBlk6a_1.cba_RDT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation PURE := (CompressBlk6a_1.PURE PBL ds).
Local Abbreviation GI := (CompressBlk6a_1.GI S p PBL).
Local Abbreviation GIF := (CompressBlk6a_1.GIF S p PBL sp).
Local Abbreviation CI := (CompressBlk6a_1.CI F mem0 S p PBL ds).
Local Abbreviation KREGSA := (CompressBlk6a_1.KREGSA S sp LT DT).
Local Abbreviation SHM := (CompressBlk6a_1.SHM S p PBL LT DT).
Local Abbreviation SPLA := (CompressBlk6a_1.SPLA S sp).
Local Abbreviation cbF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.cbF lfc ldl dfc ddl).
Local Abbreviation SHM_of := (CompressBlk6a_1.SHM_of F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation agree_GIF_GI := (CompressBlk6a_1.agree_GIF_GI F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation PURE_send := (CompressBlk6a_1.PURE_send F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).

(* the footprint: each object, and each object's shadow in the division form the checks compute *)
Lemma HRF' : rng RNG (sp - 144) 144.
Proof using HRF. exact HRF. Qed.
Lemma HRS' : rng RNG S 5968.
Proof using HRS. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HLb HRSs. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRSs]. Qed.
Lemma HRPd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HLb HPB0 HPBL HRPs. pose proof HLb as (_ & HPB & _). apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRPs]. Qed.
Lemma HRLTd : rng RNG (LT / 2 ^ 3 + 2147450880) ((LT + 1144 - 1) / 2 ^ 3 - LT / 2 ^ 3 + 1).
Proof using HLT HRLTs. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRLTs]. Qed.
Lemma HRDTd : rng RNG (DT / 2 ^ 3 + 2147450880) ((DT + 120 - 1) / 2 ^ 3 - DT / 2 ^ 3 + 1).
Proof using HDT HRDTs. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRDTs]. Qed.
Lemma HRTABd : rng RNG (addr! (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code)) 425.
Proof using HRTAB. exact HRTAB. Qed.
Lemma HAS5 : amem_rng S 5968.
Proof using HAS. exact HAS. Qed.
(* the frame, in high memory *)
Lemma HAF : amem_rng (sp - 144) 144.
Proof using HSP47 HSPH. pose proof HSPH. pose proof HSP47. unfold amem_rng, SHB, HIGHMEM_LO, CB_FRAME6a in *. lia. Qed.
(* the static tables, _dist_code through base_dist's redzone *)
Lemma HATAB : amem_rng OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code 3392.
Proof using DT LT S. unfold amem_rng, SHB, HIGHMEM_LO. lia. Qed.
(* symex folds a table's shadow address (A + 4 i) / 8 into (A / 4 + i) / 2: back to the division by 8 *)
Lemma div2_as_div8 : forall X, X / 2 ^ 1 = (X * 4) / 2 ^ 3.
Proof using DT LT S. intros X. change (2 ^ 1) with 2. change (2 ^ 3) with (2 * 4). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.
Lemma div4_as_div8 : forall X, X / 2 ^ 2 = (X * 2) / 2 ^ 3.
Proof using DT LT S. intros X. change (2 ^ 2) with 4. change (2 ^ 3) with (4 * 2). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.

Local Ltac nf := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.cbF].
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
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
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
      | context [LT] => acc_div HRLTd
      | context [DT] => acc_div HRDTd
      | context [S] => acc_div HRSd
      | _ => nf; acc_div HRTABd
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [p_pending_buf p] => acc_by HRP
      | context [LT] => acc_by HRLT
      | context [DT] => acc_by HRDT
      | context [S] => acc_by HRS'
      | _ => nf; acc_by HRI
      end
  end.

Local Ltac umod1 := first [ rewrite zmod64_neg by lia; lia | rewrite Z.mod_small by lia; lia ].
Local Ltac umod := first [ umod1 | match goal with Hc : _ \/ _ = _ |- _ => destruct Hc; umod1 end
                         | match goal with Hc : _ < _ \/ _ |- _ => destruct Hc; umod1 end ].
Local Ltac zc :=
  change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *;
  repeat (rewrite (szwrap_small 32) by lia);
  rewrite ?srlw_not_zero by lia; rewrite ?srlw_not_zero_mod by lia;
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
        | apply (sh_apart_sub LT 1144 S 5968 _ _ _ HALT HAS5); lia
        | apply (sh_apart_sub LT 1144 (p_pending_buf p) PBL _ _ _ HALT HAP); lia
        | apply (sh_apart_sub DT 120 S 5968 _ _ _ HADT HAS5); lia
        | apply (sh_apart_sub DT 120 (p_pending_buf p) PBL _ _ _ HADT HAP); lia
        | apply (sh_apart_sub OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code 3392 S 5968 _ _ _ HATAB HAS5); lia
        | apply (sh_apart_sub OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code 3392 (p_pending_buf p) PBL _ _ _ HATAB HAP); lia
        | apply (sh_apart_sub S 5968 (sp - 144) 144 _ _ _ HAS5 HAF); lia ].

(* by the goal's shape: an access, a shadow read, a cell read, a pin, a shadow byte apart from a store, a bound *)
Local Ltac side_closer :=
  try solve [ lazymatch goal with
    | |- acc_in _ _ => symexF_acc
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 3 + 2147450880)) 1 = Some bs /\ _ => nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 1 + 2147450880)) 1 = Some bs /\ _ => rewrite div2_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 2 + 2147450880)) 1 = Some bs /\ _ => rewrite div4_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ _ _ = Some bs /\ _ => first [ nf; cb_read | nf; symex_read_auto ]
    | |- getr ?rs ?r = zw _ =>
        match goal with H : getr rs r = zw _ |- _ =>
          rewrite H; first [ reflexivity | f_equal; nf; lia
                           | lazymatch goal with |- zw ?a = zw ?b =>
                               lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                 apply bv_eq; vm_compute; reflexivity end end end ] end
    | |- _ / 2 ^ 3 + 2147450881 <= _ \/ _ => sepA
    | |- _ <= _ / 2 ^ 3 + 2147450880 \/ _ => sh_sep
    | |- context [_ / 2 ^ 3] => nf; first [ lia | div_lia0 ]
    | |- context [_ / 2 ^ 1] => nf; first [ lia | div_lia0 ]
    | |- context [_ / 2 ^ 2] => nf; first [ lia | div_lia0 ]
    | |- _ => first [ assumption
                    | nf; first [ assumption | lia
                                | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
                    | nf; symex_store_auto
                    | nf; symex_sok_auto
                    | nf; zc
                    | intros; nf; tab_range ]
    end ].

Local Ltac run fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
Local Ltac run_open fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symex_dbg s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6a_rom)
  end.

(* U's open_br, with the shadow facts (SHM) and every cell in rdn form (the read hook is sh_rd) *)
Local Ltac open_br HB HRC HP HAG HAG0 :=
  let P1 := fresh "Ppb" in let P2 := fresh "Pbinv" in let P3 := fresh "Pfc" in let P4 := fresh "Pdl" in
  let P5 := fresh "PLB" in let P6 := fresh "Psn" in let P7 := fresh "Plen" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5 & P6 & P7); unfold PBB in P1;
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P2 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let Csn := fresh "Csn" in let Csb := fresh "Csb" in
  pose proof (dsl_sym_next _ _ _ _ _ _ _ _ Hsc) as Csn; pose proof (dsl_sym_buf _ _ _ _ _ _ _ _ Hsc) as Csb;
  dsred in Csn; dsred in Csb; try rewrite P6 in Csn; try rewrite P5 in Csb; clear Hsc;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5936; dsred in C5940; dsred in Cpb;
  unfold cell in Csn, Csb, C40, C16, C5936, C5940;
  let TL1 := fresh "TL1" in let TL2 := fresh "TL2" in let TD1 := fresh "TD1" in let TD2 := fresh "TD2" in
  destruct (HT _ _ HB P3 P4 HRC) as (TL1 & TL2 & TD1 & TD2);
  let HLT' := fresh "HLT'" in pose proof HLT as HLT';
  let HDT' := fresh "HDT'" in pose proof HDT as HDT';
  let Tlc := fresh "Tlc" in let Tdc := fresh "Tdc" in let Txl := fresh "Txl" in let Tbl := fresh "Tbl" in
  let Txd := fresh "Txd" in let Tbd := fresh "Tbd" in
  pose proof (length_code_cellsA _ _ trodA_ok6a HRC) as Tlc; pose proof (dist_code_cellsA _ _ trodA_ok6a HRC) as Tdc;
  pose proof (extra_lbits_cellsA _ _ trodA_ok6a HRC) as Txl; pose proof (base_length_cellsA _ _ trodA_ok6a HRC) as Tbl;
  pose proof (extra_dbits_cellsA _ _ trodA_ok6a HRC) as Txd; pose proof (base_dist_cellsA _ _ trodA_ok6a HRC) as Tbd;
  cbn [tr_length_code tr_dist_code tr_extra_lbits tr_base_length tr_extra_dbits tr_base_dist R6a] in Tlc, Tdc, Txl, Tbl, Txd, Tbd;
  let SH := fresh "SH" in pose proof (SHM_of _ (agree_GIF_GI _ _ HAG0 HAG)) as SH;
  let S1 := fresh "SH" in let S2 := fresh "SH" in let S3 := fresh "SH" in let S4 := fresh "SH" in
  let S5 := fresh "SH" in let S6 := fresh "SH" in let S7 := fresh "SH" in let S8 := fresh "SH" in
  let S9 := fresh "SH" in let S10 := fresh "SH" in let S11 := fresh "SH" in
  destruct SH as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11).

Local Ltac wr_tower MS MP :=
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in
              intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [ apply MS; lia | apply MP; lia ]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold CompressBlk6a_1.GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold CompressBlk6a_1.KREGSA, CompressBlk6a_1.EREGS; repeat split;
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
            first [reflexivity | f_equal; lia | f_equal; f_equal; lia | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia ].
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia ].
Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq64'; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
(* the ASan forms: subw's shift amount is sign-extended (szwrap 32), so strip it before srl_eq64' (apply would otherwise
   unfold szwrap trying to match 0 - bv + 16) *)
Local Ltac st_flushA :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ nf; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; eapply nb_eqm2; [lia | rbm | nf; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; eapply nb_eqm2; [lia | rbm | nf; vcongr] ]
  | lia
  | nf; rewrite (szwrap_small 32 (0 - ds_bi_valid _ + 16)) by lia; apply srl_eq64'; [vrange | vwrap | lia]
  | nf; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia ].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

Local Ltac site_fin Hms HR Hfr HB HRC HP HAG MS MP tst tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clearA_wr _ _ HRC); wr_tower MS MP
                                 | split; [pure_fin HP | ag_tower HAG] ] ]
                 | tregs ]
      end
  end.

(* ---- the literal: send_bits (lfc[lc], ldl[lc]), from +0x26c to the bi_valid store's successor at +0x740 ---- *)
Lemma lit_siteA_lt : forall regs m0 m s sx lc,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> 0 <= lc < 256 -> 0 <= sx /\ sx + 3 < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ldl lc) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ldl lc <= 15 ->
  KREGSA regs sx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lc -> SPLA m ->
  16 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ldl lc < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s -> let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get lfc lc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ldl lc) in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x338)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xb64)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s2
    /\ (KREGSA R sx /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CompressBlk6a_1.CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HALT HAP HAS HDT HLBr HLT HLT0 HLb HPB0 HPBL HRF HRLT HRLTs HRP HRPs HRS HRSs HSP47 HSPH HT Hlfc15 Hsn.
  intros regs m0 m s sx lc (HB & HRC & HP & HAG) HAG0 Hlc Hsx Hroom Vdl HK P27 HSPL CC0. cbv zeta.
  open_br HB HRC HP HAG HAG0.
  destruct HSPL as (L16 & L24 & L32). unfold cell in L16, L24, L32.
  destruct HK as ((P11 & P15 & P31 & P13 & P16 & P17 & P2) & P12 & P5 & P30 & P8 & P19 & P22 & P23 & P29).
  assert (Edl : pb ldl lc = arr_get ldl lc) by (apply pb_small; lia).
  pose proof (Hlfc15 lc ltac:(lia)) as Vfc.
  assert (Efc : pb lfc lc = arr_get lfc lc) by (apply pb_small; lia).
  pose proof HLT0 as (HLTa & HLTb). pose proof HPB0 as HPB0'.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS. pose proof (CompressBlk6a_1.amem_bnd _ _ HAP) as BP.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HALT) as BL.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - arr_get ldl lc) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - run_open 160%nat [false; false; false; false; false; false; false; false; false; false; false; false; false;
      false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false]
          [RVal (ELit 1); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 2 (EVar 39)); RVal (ELit 0); RVal (EVar 36);
           RVal (EApp1 1 (EVar 39)); RVal (ELit 0); RVal (EVar 47); RVal (ELit 0); RVal (ELit 0); RVal (EVar 34);
           RVal (EVar 33); RVal (ELit 0); RVal (ELit 0)]
          (CompressBlk6a_1.KPA ++ [(27, EVar 39)])
          [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; lc; 0; sx; sn; 0; SP; 0; 0; ds_bi_buf s] (ds_pending_buf s).
    6: obF_acc_pre. 37: (try symexF_acc; scm). 36: (try symexF_acc; scm). 35: (try symexF_acc; scm).
    34: (try symexF_acc; scm). 33: (try symexF_acc; scm). 32: (try symexF_acc; scm). 31: (try symexF_acc; scm).
    30: (try symexF_acc; scm). 29: (try symexF_acc; scm). 28: (try symexF_acc; scm). 27: (try symexF_acc; scm).
    26: (try symexF_acc; scm). 25: (try symexF_acc; scm). 24: (try symexF_acc; scm). 23: (try symexF_acc; scm).
    22: (try symexF_acc; scm). 21: (try symexF_acc; scm). 20: (try symexF_acc; scm). 19: (try symexF_acc; scm).
    18: (try symexF_acc; scm). 17: (try symexF_acc; scm). 16: (try symexF_acc; scm). 15: (try symexF_acc; scm).
    14: (try symexF_acc; scm). 13: (try symexF_acc; scm). 12: (try symexF_acc; scm). 11: (try symexF_acc; scm).
    10: (try symexF_acc; scm). 9: (try symexF_acc; scm). 8: (try symexF_acc; scm). 7: (try symexF_acc; scm).
    6: (try symexF_acc; scm). 5: L1SymSplitE1.l1sx_cut_sok. 21: (L1SymSplitE1.l1sx_go; scm).
    20: (L1SymSplitE1.l1sx_go; scm). 19: (L1SymSplitE1.l1sx_go; scm). 18: (L1SymSplitE1.l1sx_go; scm).
    17: (L1SymSplitE1.l1sx_go; scm). 16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm).
    14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm).
    11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
    8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
    5: (L1SymSplitE1.l1sx_go; scm). 4: L1SymSplitE1.l1sx_cut_fb. 14: (L1SymSplitE1.l1sx_go; scm).
    13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm).
    10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm).
    7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
    4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_ob_vb; scm). 2: (L1SymSplitE1.l1sx_ob_pins; scm).
    1: L1SymSplitE1.l1sx_cut_sc. 56: (L1SymSplitE1.l1sx_go; scm). 55: (L1SymSplitE1.l1sx_go; scm).
    54: (L1SymSplitE1.l1sx_go; scm). 53: (L1SymSplitE1.l1sx_go; scm). 52: (L1SymSplitE1.l1sx_go; scm).
    51: (L1SymSplitE1.l1sx_go; scm). 50: (L1SymSplitE1.l1sx_go; scm). 49: (L1SymSplitE1.l1sx_go; scm).
    48: (L1SymSplitE1.l1sx_go; scm). 47: (L1SymSplitE1.l1sx_go; scm). 46: (L1SymSplitE1.l1sx_go; scm).
    45: (L1SymSplitE1.l1sx_go; scm). 44: (L1SymSplitE1.l1sx_go; scm). 43: (L1SymSplitE1.l1sx_go; scm).
    42: (L1SymSplitE1.l1sx_go; scm). 41: (L1SymSplitE1.l1sx_go; scm). 40: (L1SymSplitE1.l1sx_go; scm).
    39: (L1SymSplitE1.l1sx_go; scm). 38: (L1SymSplitE1.l1sx_go; scm). 37: (L1SymSplitE1.l1sx_go; scm).
    36: (L1SymSplitE1.l1sx_go; scm). 35: (L1SymSplitE1.l1sx_go; scm). 34: (L1SymSplitE1.l1sx_go; scm).
    33: (L1SymSplitE1.l1sx_go; scm). 32: (L1SymSplitE1.l1sx_go; scm). 31: (L1SymSplitE1.l1sx_go; scm).
    30: (L1SymSplitE1.l1sx_go; scm). 29: (L1SymSplitE1.l1sx_go; scm). 28: (L1SymSplitE1.l1sx_go; scm).
    27: (L1SymSplitE1.l1sx_go; scm). 26: (L1SymSplitE1.l1sx_go; scm). 25: (L1SymSplitE1.l1sx_go; scm).
    24: (L1SymSplitE1.l1sx_go; scm). 23: (L1SymSplitE1.l1sx_go; scm). 22: (L1SymSplitE1.l1sx_go; scm).
    21: (L1SymSplitE1.l1sx_go; scm). 20: (L1SymSplitE1.l1sx_go; scm). 19: (L1SymSplitE1.l1sx_go; scm).
    18: (L1SymSplitE1.l1sx_go; scm). 17: (L1SymSplitE1.l1sx_go; scm). 16: (L1SymSplitE1.l1sx_go; scm).
    15: (L1SymSplitE1.l1sx_go; scm). 14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm).
    12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm).
    9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm).
    6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_go; scm).
    3: (L1SymSplitE1.l1sx_go; scm). 2: (L1SymSplitE1.l1sx_go; scm). 1: (L1SymSplitE1.l1sx_go; scm).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_flush nf) ltac:(split; [kregs HR Hfr | fr_weak Hfr]).
  - exfalso; clear - CC0 CF; lia.
Qed.

Lemma lit_siteA_ge : forall regs m0 m s sx lc,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> 0 <= lc < 256 -> 0 <= sx /\ sx + 3 < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ldl lc) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ldl lc <= 15 ->
  KREGSA regs sx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lc -> SPLA m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s <= 16 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ldl lc -> let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get lfc lc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ldl lc) in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x338)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xb64)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s2
    /\ (KREGSA R sx /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CompressBlk6a_1.CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HALT HAP HAS HDT HLBr HLT HLT0 HLb HPB0 HPBL HRF HRLT HRLTs HRP HRPs HRS HRSs HSP47 HSPH HT Hlfc15 Hsn.
  intros regs m0 m s sx lc (HB & HRC & HP & HAG) HAG0 Hlc Hsx Hroom Vdl HK P27 HSPL CC0. cbv zeta.
  open_br HB HRC HP HAG HAG0.
  destruct HSPL as (L16 & L24 & L32). unfold cell in L16, L24, L32.
  destruct HK as ((P11 & P15 & P31 & P13 & P16 & P17 & P2) & P12 & P5 & P30 & P8 & P19 & P22 & P23 & P29).
  assert (Edl : pb ldl lc = arr_get ldl lc) by (apply pb_small; lia).
  pose proof (Hlfc15 lc ltac:(lia)) as Vfc.
  assert (Efc : pb lfc lc = arr_get lfc lc) by (apply pb_small; lia).
  pose proof HLT0 as (HLTa & HLTb). pose proof HPB0 as HPB0'.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS. pose proof (CompressBlk6a_1.amem_bnd _ _ HAP) as BP.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HALT) as BL.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - arr_get ldl lc) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - exfalso; clear - CC0 CF; lia.
  - run_open 160%nat [false; false; false; false; false; false; false; true; false; false; false]
          [RVal (ELit 1); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 2 (EVar 39)); RVal (ELit 0); RVal (EVar 36);
           RVal (EApp1 1 (EVar 39)); RVal (ELit 0); RVal (EVar 47)]
          (CompressBlk6a_1.KPA ++ [(27, EVar 39)])
          [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; lc; 0; sx; sn; 0; SP; 0; 0; ds_bi_buf s] (ds_pending_buf s).
    6: obF_acc_pre. 17: (try symexF_acc; scm). 16: (try symexF_acc; scm). 15: (try symexF_acc; scm).
    14: (try symexF_acc; scm). 13: (try symexF_acc; scm). 12: (try symexF_acc; scm). 11: (try symexF_acc; scm).
    10: (try symexF_acc; scm). 9: (try symexF_acc; scm). 8: (try symexF_acc; scm). 7: (try symexF_acc; scm).
    6: (try symexF_acc; scm). 5: L1SymSplitE1.l1sx_cut_sok. 13: (L1SymSplitE1.l1sx_go; scm).
    12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm).
    9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm).
    6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm). 4: L1SymSplitE1.l1sx_cut_fb.
    14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm).
    11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
    8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
    5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_ob_vb; scm).
    2: (L1SymSplitE1.l1sx_ob_pins; scm). 1: L1SymSplitE1.l1sx_cut_sc. 21: (L1SymSplitE1.l1sx_go; scm).
    20: (L1SymSplitE1.l1sx_go; scm). 19: (L1SymSplitE1.l1sx_go; scm). 18: (L1SymSplitE1.l1sx_go; scm).
    17: (L1SymSplitE1.l1sx_go; scm). 16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm).
    14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm).
    11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
    8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
    5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_go; scm).
    2: (L1SymSplitE1.l1sx_go; scm). 1: (L1SymSplitE1.l1sx_go; scm).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_keep nf) ltac:(split; [kregs HR Hfr | fr_weak Hfr]).
Qed.

Lemma lit_siteA : forall regs m0 m s sx lc,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> 0 <= lc < 256 -> 0 <= sx /\ sx + 3 < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ldl lc) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ldl lc <= 15 ->
  KREGSA regs sx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lc -> SPLA m ->
  let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get lfc lc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ldl lc) in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x338)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xb64)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s2
    /\ (KREGSA R sx /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CompressBlk6a_1.CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HALT HAP HAS HDT HLBr HLT HLT0 HLb HPB0 HPBL HRF HRLT HRLTs HRP HRPs HRS HRSs HSP47 HSPH HT Hlfc15 Hsn.
  intros regs m0 m s sx lc HCI HAG0 Hlc Hsx Hroom Vdl HK P27 HSPL.
  destruct (Z_lt_le_dec (16 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ldl lc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s)) as [C|C]; [exact (lit_siteA_lt regs m0 m s sx lc HCI HAG0 Hlc Hsx Hroom Vdl HK P27 HSPL C) | exact (lit_siteA_ge regs m0 m s sx lc HCI HAG0 Hlc Hsx Hroom Vdl HK P27 HSPL C)].
Qed.

(* ---- the back edge at +0x740: sym_next's shadow check, reload, sx += 3, to the loop head or END_BLOCK ---- *)
Lemma lt_blkA : forall regs m0 m s sx,
  CI m0 m s -> agree_out GIF mem m0 -> 0 <= sx /\ sx + 3 < 2 ^ 31 -> KREGSA regs sx ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xb64)) : word) m s6a_rom)
           (mkst R (if sx + 3 <? sn then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xcc)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xeb4)) : word)) m s6a_rom)
    /\ KREGSA R (sx + 3) /\ (forall r : reg, reg_in r CompressBlk6a_1.CLOBI = false -> getr R r = getr regs r).
Proof using HAP HAS HDT HLBr HLT HLb HPB0 HPBL HRS HRSs HSP47 HSPH HT Hsn.
  ltac2:(KReplay.run1z (kr_t_CompressBlk6a_2 ()) [] "#25%p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cg0062p,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsf3f2f1O9g007PS1Dg007kS1Eg0092S1Fg00:MS1G!u971!s/-!s%5!sA+!u`&HO1S1IO1S1JO1!s$/S1K!s71!s;%LQ!tD9!s{%KO1S1M!s\5NQ!tz<!sT6O!v;<f3f2O;Q!v/$:kS1Pf3O1!s5%<SS1Q!va/2O3g00>3S1Rg00?@!sp1O3S1Sf4f3O3O2O2Q!sK$@^!wR4spO4S1Tp,3memf5O3!t<%B=S1Ug00BYS1Vf3O2S1Wg00C7S1Xg00CSS1Yf3!ul$!w2,ZO2g00D0S1[!v-'!s@&\!sP'!s%+!s?&]O1S1^O1S1_O1S1`O2S1aO2!so%MS1b!u#%2spp,2LTp,2DTf8f4O6g00EoS1cQ1>!s%$Dg00FIS1dQ1Fp,3RNGg00GWS1ep,2fxf:g00H^S1fQ1<!wt-1!wz72!yg1!s++!|q$gO1S1hO1S1i!u:%j!xP3!xZ/kg00IAS1lO3S1mf8g00I]S1nO5Q!th'0g00K7S1o!}$%KWS1pQ1Yf6Q1ZO2S1qg00L4S1r!xf$O1O2Q!u<61!s/1!uQ/!to@sQ!tj%tQ!v991!sr1!vH2i!t%=!t,%u!t,&vn010!s#$20000f8Q1nO5O4Q1DQ!xT90Q1qO6Q16Q15O1S1wg00MVS1xQ1og00N0S1y!vZ$O=S1z!yH$P^S1{O3S1|Q1x!vl%Q>S1}f2f1O2S1~Q1}f<f1O2O3!#4m$i201rpB1120O2O2i211RpB0121O2!sH%!s+/f0Q1EQ1FQ1LQ1NQ!~#?5f4!~#$Q1Pf6!}z$Q!}u1!|y$RQ1Sf7f6!}['!sU$7!sU76!sU+8f7O3!~0$Q!}n+9!}n$Q1UQ1Vf7O2Q1XQ1Yf7!yX$Q!|`%!w,:<f8O6Q!|V-Q!|Q-!zb+>Q1mf<Q!zv1Q!zq$Q!zl%:!zl%20Q!zg0tQ!xi4<!xiF20O6Q1wQ!x8'Q!x&%@!x&/!w},!wxAPf9!vp79!vp+;f:!vp%!sI3:!sI+<f;!s2&!w9'=!w9/;O2S21!w<&;!w<F@f<!w<FBQ1mf@!w<?>!w<&2!w<D@!w<G2!w<8D!w<W!vg0<!vg+?f>!vg2@!vg/>!zz%2!v]BCf?O6f4!t42A!#:\&RES23fB!#<%&S`S24!}N&B!xV$g00U8S25Q1xg00VXS26g00WlS27fCf0O2Q27!sz%0O2S28O3i221t!ur$!y>$!sa$Q!s\$YJS29!s\'9!s\-:!vQ$!sW&1xQ1Cg00ZhS2;!ti$2;!ww'3!sG+Q1r!u,%r!sB-!s`&\MS2<!s1%]eS2=fBO1O2!#>+&O2!s$'!ylDGQ1mfE!yl?C!yl&>!ylDE!ylG>!yl8I!ylAf0Q23fD!}p%!x,+EO!wE0Q27fF!w@%8!w4/!sF,9!sF'!wT5Q2;fE!wO>E!wO7Q!wJ$Q2=fE!wE;!t}-F!t}5G!t}BG!t}?F!t}>F!t}AF!t}7!yBDKQ1mfI!yB?G!yB&?!yBDI!yBG?!yB8M!yBE!w9'H!w95J!w9BJ!w9?I!w9>I!w9AI!w99!tk1K!tkBK!tk?J!tk>J!tkAJ!tk5!x|DOQ1mfM!x|?K!x|&@!x|DM!x|G@!x|8Q!x|E!w#-M!w#BN!w#?M!w#>M!w#AM!w#7!tI1O!tI?N!tI>N!tIAN!tI3!xHDSQ1mfQ!xH?O!xH&A!xHDQ!xHGA!xH8U!xHN9fQ!v]?Q!v]>Q!v]AQ!v]5!t#-R!t#>R!t#AR!t#1!w\DWQ1mfU!w\?S!w\&B!w\DU!w\GB!w\8Y!w\D!v;+T!v;>U!v;AU!v;3!sa-V!saAV!sa/!vtD[Q1mfY!vt?W!vt&C!vtDY!vtGC!vt8]!vtJ1rfX!uuAY!uu/fA!#;R+Z!ve&!#H+%g00_JS2Df[!uF%UQ!s2%Q1GQ19O1S2E!{T+!sY,`lS2F!sY'XQ!s2%Q1[Q1\Q2EO2S2G!s\+!sY&bLS2H!t4-!s2$!to&!#9`H`Q1mf^!wj?\!wj&I!wjD^!wjGI!wj8b!wjE!ul&Q2Df]!vu-]O1Q!vm5Q2Ff^!vh-^O1Q!v]2Q2H!sI'U!s2&!vX1!st1_!st-_!st9_!st-_!st/!wLDdQ1mfb!wL?`!wL&J!wLDb!wLGJ!wL8f!wLNFfa!v0-a!v09b!v0-b!v0/p,3HLbg00cm!#Zy$!#Zr-!u2&!sn&p,1SO2S2K!s5$Yp,1Sg00e5S2LO2S2M!|0&!#c~%_O1S2NO1S2OO2S2PO2O2S2Q!sw/g00fCS2Rp,1pO1O2S2S!t%%Q!s:'!tv'S2TQ!si'U!#R+$gV!uE$M!sR+!uV&T!tu%O2S2V!sP%h0S2Wp,1F!u'&!#i004O1S2XO1S2YO1O1S2!xL$!#fM$8O1S2\!#7{$!si>!#bd4gO1S2]O1S2^O1S2_!#aR%2`!#a]'2aO2S2bQ1!t,B1Q!s[/cO2S2d!sE$7O1S2eO3!s`'!vQ2!#B^%S2fO2S2gO2S2h!{dDiQ1mfg!{d?e!{d&i!{dDg!{dGi!{d8k!#AJDQQ2h!vU$UQ2g!uNDmQ1mfk!uN?i!uN&j!uNDk!uNGj!uN8o!uNE!uE%DQ2VQ2f!uNDqQ1mfo!uN?m!uN&k!uNDo!uNGk!uN8s!uNEVQ2fg00i?!#grHqfpfkO<!}v%jJS2l!s^/fq!sU'fpO8!sK%k[S2mQ1F!sB%fp!u?$g00lkS2nfp!#^W&nHS2o!sM'p!sM&Q1R!tY-fqO!#_;%oWS2p!sw%Q2L!}^&pfq!|z4Q1=g010aS2q!v7$A!sq'0O1g011:S2rQ1@O1S2sO3O1S2tQ!sQ'!v\$1Q!s?%!va%i231x!vf$!#Y\,!#7y&!v%2r!v%+q!v%$Q!u|%!s=$fq!uU%2nfq!#\D%o!sC'p!sC'!ur1r!u\+r!um3r!um7Q!u@/t!u@4!u;5!{:DvQ1mft!{:?r!{:&u!{:Dt!{:Gu!{:8x!{:E!wO1t!wO+s!wO/u!wO$t!wO+t!wO/u!sV$t!wO7u!w>+u!wO3u!wODw!wOH!tq'v!tq$u!tq+u!tq/v!tq$u!tq7v!t`+v!tq3v!tqDx!tqD!y@DzQ1mfx!y@?v!y@&v!y@Dx!y@Gv!y@8|!y@E!w,$x!w,$w!w,+x!w,/y!w,$x!w,7y!vt+y!w,3y!w,D{!w,F!t\$y!t\/z!t\$y!t\7z!tK+z!t\3z!t\D|!t\B!xaD~Q1mf|!xa?z!xa&w!xaD|!xaGw!xa7p+01A!xdEnf{!vs/}!vs$|!vs7}!vb+}!vs3}!vsCp+01@!vvD!tS'~!tS$}!tS7~!tB+~!tS3~!tSGA!tS@!xICp+01CQ1m!sp$!xO?~!xO&x!xOC!sp,!xRBx!xR;E!xREoQ1F!t7$p,1p!wQ$!vy6p+01B!vk'!s3$!w#2!s:$!w&GD!w&B!tG6C!t3/C!tG6C!tGGE!tG>!xIGG!xI&!#w'>!xq&!xL$y!xLG!#w1Gy!xL;!#w4D!vj4E!vV/F!vj6F!vjGH!vj@!sq'G!t,6G!t,GI!t,<!woGK!wo&I!woB!#u[&z!woG!#u^Gz!wo;!#uaE!v<$I!vP6J!vPGL!vP>!so'K!soGM!so:!w?GO!w?&M!w?B!#sv&{!w?G!#syG{!w?;Q!w?JM!v:GP!v::g011\!#O|/+01Op!#Ov&+01NfIO9g012nS2|!#6n%O!#Xx6!#Yy'2_O1S2}O1S2~!$<I,30O2S31g0146S32Q!s%'g014US3!$B?$34O1S35O1S36Q1r!tO$O1O5g0154!tv3P!tv/OfJO9Q!tq+P!#[r9!ta17O2S38Q!t\-Q36O1S39O1S3:O1S3;O1S3<!#^U-Q2;!t?$O1O2!th$6ES3=!#jY$!tI$O1Q1C!tY,RQ31Q36f0O5i241z!x0$4f!#k%,ffO6!sV,Q!sV%!yx-5Q!t-%!tG%Q!t-2SQ38Q!tq1f0O2O5!t7+!#p0'fk!t7/R!s_5!#p[,!uR&a!#V2G!tV$!sz$p+01MO<!}r$!tp,2[Q3<Q2H!sI$!uH$!sF1!ws&2EO2S3>!sR$!t`&!sQ42bQ34Q2F!sq;2dQ36Q2D!sF+g017nS3?!sH,!uc'1GQ13O1!xe$3!|N'g0197S3@!#oS$!sl'2O7!#CV/!t>'T!uQ0S!t^4TQ!uE@T!uE0!se7!uE/!sF%!u@+T!u@BQ!u;/S!u;/!#5iFX!#5i%V!#5iAT!#5i$3A!#5iFV!#5iE3A!#5i:Z!#5iD!vW'V!w^0U!vw4W!w^AW!w^0V!sF7!w^-V!w^1W!w^OV!w^1!t2-X!tqAX!tq0W!sF7!tq-W!tq1X!tqOW!tq,!yOG\!yO&Z!yOBX!yO&B!yOGZ!yOGB!yO;^!yOMZ!w<A[!w<0Z!sF7!w<-Z!w<1[!w<OZ!w</!t0-\!tP0[!tP4\!tP0[!tP1\!tPO[!tP'!xdG`!xd&^!xdB!#|6%3C!xdG!#|9F3C!xd;b!xdM^!vs0]!vs4_!vs0^!vs1_!vsO^!vs,!t--`!t-0_!t-1`!t-O_!t-%!wyGd!wy&b!wyB!#|c%3D!wyG!#|fF3D!wy;f!wyMb!vQ0a!vQ1c!vQOb!vQ%p,2HT!v6$!sh$!ws$p+0!sw%Bp!}I$6Q1D!t4,d!uL$Q2eQ34!#E?&!$ak-8O1S3E!#EE+FO1S3G!tJ%p,3lfcO2S3HO7!s|1Q1Y!t#%1\O2S3I!t/&!s`/dlO2S3J!s`3!w#$!t^1^O1S3KO1S3L!se+d!tG%MO7!tD4D!tD'N!tD'!s]-!tD%O!#:L-!sf+e!v&/3GQ!uM4eQ!u@0!u23e!u2/3LQ!tl1eQ!t_0O!#:+Li!{K&g!{KB!#|J%3P!{KG!#|MF3P!{K;!#|PD!un+g!vtCh!vtAh!vt@h!vt:!sg-i!t-Ai!t-@i!t-6!wzGm!wz&k!wzB!#~v%3Q!wzG!#~yF3Q!wz;o!wzMk!vQAl!vQ@l!vQ8!se-m!se@m!se4!w6F21!w6&o!w6B!$$^%3R!w6G!$$aF3R!w6:23!w6Mo!v0?20!v04p,3HLT!te$!$5o$2LTO2S3!$4m%!#6y%!#V5&3F!#7d&TO2Q2PO2S3U!$6x$D!sk0D!sk$V!sk+D!sk/KO1S3W!sn%X!sn+YO2g01:O!ty&3g01<9S3Z!{B$O4!u;,3g01=[g01>oS3[!#:s4!#X4,;!t3%\O1S3]!#7a$g01@IO2O7g01Am!sy&4Q!t6%j!t6/4g01CUQ!t1>!t#%^O1S3_!t++Dg!t+&FI!so&5!t+&k!t+/5g01H3!t+%2eQ36!sz$!#[}$]O1S3`O1S3aO1S3b!t&+IG!t&&Jk!sm&6!t&&l!t&/6g01LU!t&/!sj-Mi!sj&OM!sU&7!sj&m!sj/7g01Q7!sj0L!sj+RK!sj&S!#n4%28!sj&n!sj/8g01UW!sj:V!tV'XK!#Y@/3mem!#YF1,2dsp,2ra!|C2!#>u$!#>A$!#=`$!#=/$!~3%p,2HHp+029g01Ym!t3~p+02:!t8$!zk$!y`%EOCg01[U!t54!s~'+029O6Q1Dg01]4S3c!vT&:!#`96!$wq'2^!#`B+!}C'd!#3_$!sh,!#Cw'!#d4%!sE2!~4%3T!s>6DTQ3X!su4!t[32!$>b0!s>21!$=i$3eO1S3fO1S3g!u&3!u4/hQ3]!t@M!$}x1!s5$!t8%!$zm?S3jQ3_!t5S!s8'!u7%S3kO1S3l!t-9m!ss03!$@y+3n!uTU!t8%o!t89pQ!syI!sv/!u':q!x\J!sq/!td:r!sq$g01^HS3s!ss+!v6/3a!sS'tO4O2!s$3!#=4F>!#=4$2<!#=4@2!$zp%3u!#=4E2!$zsF3u!#=4:@!#=4D!vz'<!~9$!}f4=!}fA=!}f:=!}f:=Q!|b7=Q!{i7=Q3m!ye5=Q!y{7=Q!yF7=Q!xi&Q!xd+!s{%!xR:!sa->!unA>!un:>!un:>!un8>!un8>!un8>!un8>!un8>!un5>!un;!{@GB!{@&@!{@B!$~t%3v!{@G!$~wF3v!{@;D!{@M@!x9AA!x9:A!x9:A!x98A!x98A!x98A!x98A!x98A!x95A!x9=!s_-B!uM:B!uM:B!uM8B!uM8B!uM8B!uM8B!uM8B!uM5B!uM9!z^GF!z^&D!z^BB!z^&w!z^GD!z^G!$:X:2H!z^MD!wp:E!wp:E!wp8E!wp8E!wp8E!wp8E!wp8E!wp5E!wp;!s]-F!u3:F!u38F!u38F!u38F!u38F!u38F!u35F!u37!y{GJ!y{&H!y{BF!y{&!$<%F!ss&!y{B!$<%:2L!y{MH!wV:I!wV8I!wV8I!wV8I!wV8I!wV8I!wV5I!wV9!s[-J!tq8J!tq8J!tq8J!tq8J!tq8J!tq5J!tq5!yGGN!yG&L!yGBJ!yG&!$<|F!ss&!yGB!$<|:2P!yGML!w<8M!w<8M!w<8M!w<8M!w<8M!w<5M!w<7!sY-N!tY8N!tY8N!tY8N!tY8N!tY5N!tY3!xmGR!xm&P!xmBN!xm&!$=zF!ss&!xmB!$=z:2T!xmMP!v|8Q!v|8Q!v|8Q!v|8Q!v|5Q!v|5!sW-R!tA8R!tA8R!tA8R!tA5R!tA1!x=GV!x=&T!x=BR!x=&!$>xF!ss&!x=B!$>x:2X!x=MT!vd8U!vd8U!vd8U!vd5U!vd3!sU-V!t%8V!t%8V!t%5V!t%/!weGZ!we&X!weBV!we&|!weGX!weG|!we;\!weMX!vL8Y!vL8Y!vL5Y!vL1!sS-Z!si8Z!si5Z!si,!w5G^!w5&\!w5BZ!w5&}!w5G\!w5G}!w5;`!w5M\!v48]!v45]!v4/!sQ-^!sQ5^!sQ'!v]Gb!v]&`!v]B^!v]&~!v]G`!v]G~!v];d!v]M`!ut5a!ut,Dg01_[S40!tP2+02!#\K%!tH&!tE%Q1fQ15Q1GQ1IO1S41!%`#$42O2g01a<S43!u3$!%7]-!sc74O1S44!sc&5O2Q43Q38O1S46!s_=3L!sW&7!sW$!uS$!t7?2\!sV&8!t/%2EO1S49!th@3fO1S4:!s_&;!th&1O1S4<!uIAhO1S4=!s_&>!s_%1Yg01bFS4?Q38!%+:&ZO2S4@O2S4A!#dP9!s%>1!s%?2N!#e$74B!s=7!sE,C!s,%DO2O1S4E!u]@2]O1S4F!u]&G!u]'Q4?Q2dQ!uM%HQ!sr'IO3!x89b!sg&J!sg/31!sg&K!sg$S4LO1S4MO!$x@3!}iEf!}i&d!}iBb!wU&N!}iGd!}iF4N!}i;h!}iAp+02PQ!}>7f!}>5g!z6-gO1S4O!vn&P!|$%,2L!}98!s^/^O1S4Q!s^&R!|0&dO1S4S!s_>`!sW&T!sW&bO1S4U!t8A1Q1HO1S4VO1S4W!sg&X!|i&>O1S4Y!sg=2E!sW&Z!t@&[O1S4[!t@@3!~G$!~\']!s_%4DO1S4^!zP2!s\+!sT'_!sT$g01bcS4`!wP$!#qF0!#r|'S4aO2S4!ux$c!%Z[2!t2/hQ42!w^'!#5q8hQ!#5[$6!sA8!#5E+d!sc:8O2Q!#5/6hQ!#4q$<!sA8>O2Q!~M7hQ!~7%!}t3hQ!}f%!}HXj!}H&h!}HBf!}H&d!}HGh!}HGd!}H;l!}HB!s>$f0!uz0iQ!|rCjQ!|\%S!sA8!|F$U!sA8!{x$Y!sA8!{b$[!sA8!{D$!{<3jQ!{-%!zU@k!tw=k!tw=k!tw=k!tw=k!tw:k!tw5!sa3l!|LDl!|L=l!|L/h!sc:!|L;l!|L=l!|L=l!|L:l!|L_n!|L&l!|LBj!|L&e!|LGl!|LGe!|L:30!|LVm!z1=n!z1=n!z1=n!z1=n!z1:n!z1Eo!tZ=o!tZ=o!tZ=o!tZ:o!tZ3!s_230!{cC30!{c<30!{c/l!sc:!{c:30!{c<30!{c<30!{c930!{c^32!{c%30!{cBn!{c&f!{cF!ss&!{cBf!{c;4!{cU31!yl<32!yl<32!yl<32!yl932!ylC3!t==3!t==3!t=:3!t=1!s]34!{%D4!{%=4!{%-30!sc:!{%;4!{%=4!{%=4!{%:4!{%_6!{%&4!{%A32!{%&g!{%G4!{%Gg!{%;8!{%V5!yO=6!yO=6!yO:6!yOA7!sx=7!sx:7!sx/!s[38!zGD8!zG=8!zG/4!sc:!zG;8!zG=8!zG=8!zG:8!zG_:!zG&8!zGB!&>5%4h!zGG!&<5F4h!zG;<!zGV9!y2=:!y2::!y2?;!s[:;!s[,!sY3<!yeD<!ye=<!ye/8!sc:!ye;<!ye=<!ye=<!ye:<!ye_!$A<%3!$A<A3!$A<%4i!yeG!$A<F4i!ye;@!yeV=!xm:>!xm=?!xmD?!xm=?!xm/;!sc:!xm;?!xm=?!xm=?!xm:?!xm=!sg1@!ugD@!ug=@!ug/<!sc:!ug;@!ug=@!ug=@!ug:@!ug9!{TG!$AP%3!$APA3!$AP%4j!{TG!$APF4j!{T;!$APD!ur/B!x2DC!x2=C!x2/?!sc:!x2;C!x2=C!x2=C!x2:C!x2;!se1D!uC=D!uC/@!uC7D!uC=D!uC=D!uC=D!uC:D!uC7!zMG!$A?%3!$A?A3!$A?%4k!zMG!$A?F4k!zM;H!zMPF!wf=G!wf/C!wf7G!wf=G!wf=G!wf=G!wf:G!wf9!sc1H!t~/D!t~7H!t~=H!t~=H!t~=H!t~:H!t~5!ydG!$A$%3!$A$A3!$A$%4l!ydG!$A$F4l!yd;L!ydPJ!wI/F!wI7K!wI=K!wI=K!wI=K!wI:K!wI7!sa1L!tZ=L!tZ=L!tZ=L!tZ:L!tZ3!x{G!$@\%3!$@\A3!$@\%4m!x{G!$@\F4m!x{;P!x{PN!v}=O!v}=O!v}=O!v}:O!v}5!s_1P!t==P!t==P!t=:P!t=1!x:G!$@%%3!$@%A3!$@%%4n!x:G!$@%F4n!x:;T!x:PR!v`=S!v`=S!v`:S!v`3!s]1T!sx=T!sx:T!sx/!wXG!$?D%3!$?DA3!$?D%4o!wXG!$?DF4o!wX;X!wXPV!vC=W!vC:W!vC1!s[1X!s[:X!s[,!vvG!$>U%3!$>UA3!$>U%4p!vvG!$>UF4p!vv;\!vvPZ!u~:[!u~,g01c@S4!&%x$3dg01dd!wL%!&8S-Q3dO2S4r!&8N/!$12$sO1S4tO2S4u!{f$4!&&Z2p,3HAP!sz&S!&7g$Q!sS%p,4HSPH!t6%g01fMg01ggO2!v1$!%&^$sn!vH$UQ1V!v}/S4v!&hh$!s;,!wL$Q1aO2S4wO2g01iI!wh&!$5=&!$YM/g01ikS4yQ1XQ!s@1!t=$!s}+4xO2Q1p!sJ2O3!xo,]!tI&!sh/oQ!t$%!sH%!$<z%4z!t5>z!~LIe!zT&c!zT8f!z7<c!z7F!t{%a!t{$!zA;g!zAB1!ul,_!ul&{!w=2jOS4|g01k0S4}g01l>S4~!$>K$3bg01mJS5!u&$dg01nTS51!%&9$o1S52Q!%p1%!s0$!%CH+!s5&H!u7$!s6,!%]@&!s6'D!sF0!us$!s1+D!s1&Q1V!s/2p+03`!s:'r!sy1!sS+4b!se;Q1Vg01oQS53Q1CO1O3!s$,S54!s5/!s$'g0201S55!s0$1>S56!%'6:!%Ev$3aO1O5g022TS57O4S58O3S59g023^S5:g024lS5;g026:S5<g027HS5=!%c]0!s%_<O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5Vg028VS5WQ30!~}$5!%V7%5YQ4D!tn$3O1Q5WQ1VO1O4S5ZQ52Q4}g029dS5[Q1{g02;2!sI'!sQ/\!sQ%Q5:Q5VQ30Q36Q!vXD!tf%]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO4S5h!t@'[g02;dS5ig02<DS5jQ5<Q5=Q!sW%k!tt$Z!ug%lQ!sb%mQ53Q4}O1O3S5nO3S5oO3S5pg02=6!|s'!#7{%Q31p+01Vg02>RS5q!{v%1\O2S5rQ!%;3%V!s7&s!&II&2?CS5t!sR,O!&v+/S5ug02?cS5vQ1\Q2OO2S5w!~s$!sp'x!s~&2OO!&}l$VQ2P!sl3yQ5sg02@KS5zg02@gS5{!sw%f1O3pB0000i252HapB0125S5|Q5sQ5z!t''!sx/!sF$}Q!ta%!y/%~Q!tV+!#7d$!tV$4@O2S60!tY061!t#&!tO%1Z!tO,!tI&62!tI0!sk%!#5y-5S64Q5!&?N%\O2S65!#<O&V!s7$!s1&5t!sI+!v-266!u4&4tO2S67!u4,4t!u4,u!s\38!u104t!u159!u11u!vT26:g02AKS6;!$Gx'6<!u/'dO2Q63!sa'H!tK3=!w7'GQ1:O1S6>O2S6?!u1,6>!u1+!#?@$!sH%@!so3A!u<06>!u<5B!u<0!sh0!sF$CQ6;!$IH'6!#?7&31O2S6E!u:-K!tI3F!s_$8!s_&G!s_'8!up0A!s\3H!up'`O2S6I!z%-`!uh,a!s\3J!y~1`!u]5K!u]0!sh0!sF$L!tF&2EO2S6M!tF,2E!|y,G!tF3N!tF02E!tF5O!|i1G!tF3P!{C$2!%Uo&6QQ3VQ!#38&!{<$!sB'!tJ3Rp-0Q1CQ53g02B<S6SO1g02BhS6TQ!s3&CHS6UQ1Cf!wu$Vg02CfS6WQ1C!sE$DDS6Xg02DhS6Y!s;'ESS6Zg02F2S6[Q6[g02FRS6\g02G2S6]Q!sQ&Q6ZQ!sG$Q!sB%VS6^!sB:H:S6_Q1Cg02HeS6`!#=p$O2S6ag02IHS6bg02IoS6c!sA$3O2S6dO4g02JRS6eO7S6fg02K2S6g!t27f3O6S6hO7S6iQ2rQ6[O1Q6fO8g02KV!sX,!w%$jg02L8f0f2g02LjS6kQ1oQ5iO2S6lQ1!'8`$2MDf0f2O2Q5iO3dg02N!w4$1Vf1O3O4S6mi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!y0$9i2:4__p!s4%:S6n!x<&!#I%&f0O2S6o!x#%p!s:&!s3$q!yW-9!s+$:S6rf0Q1UQ4r!%Lj$6sp,1Sp+03=O3i2;7__arith!tX$;i2<9__sat5941!s9$<i2=!s9+2!s9$=i2>!s9+3!s9$>i2?!s9+4!s9$?i2@!s9+5!s9$@i2A!s9+6!s9$Ai2B!s9+7!s9$Bi2C!s9+8!s9$Ci2D!s9+9!s9$Di2E!s9'50!s9$Ei2F!s9+!u4%Fi2G!s9+!u4%Gi2H!s9+!u4%Hi2I!s9+!u4%Ii2J!s9+!u4%Ji2K!s9+!u4%Ki2L!s9+!u4%Li2M!s9+!u4%MQ5rQ5uQ5wQ5yQ5|Q5}Q5~Q61Q62Q64Q65Q66Q67Q68Q69Q6:Q6<Q6=Q6?Q6AQ6BQ6CQ6DQ6FQ6GQ6HQ6IQ6JQ6KQ6LQ6MQ6NQ6OQ6PQ6QQ6RQ53!~A$Q!~I,NOS6t!{M&!~?%Q!}F9Q!}A$Q!}1$NmS6uQ!}G%3dO2S6vO4Q6eO7Q6jQ6m!uP$!u|%!uo%8!#5a%3dO2f!wW%;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$!w'+!#;d&3WO1S6wO2!#;a,w!#;a2wO2S6x!#6>0!#;^0w!#7_2!#;[0x!#7\0!xR~!xR-!#8,'!xX0Q6V!xN,X!xN9!#7I7Q6h!y#@g02OTS6y!y2$dQ6vO3S6zQ6bg02P7S6{!s?$!#7a$\O2S6|Q10Q4sO1O3S6}!yM&O7!#6}+!z<@zQ6bQ!s{&!sp$3WO1O3!sm'8!z>;!#6<$!#64$!#61'f1!wp$Yf0!{+&~!#Xv%!s=&1!s=$!x63!#6;%f0Q2Kp,1SfLO!#30$!{8~!{85i2N!#3P'!#5K$Ni2O!s9'6!|r%O!#3c~!#3c3!z4B!yu:!x]@d!x]$!ys+!#3w$0O2S70O3S71!xf&S72!soA71Q6uQ6z!z,,!y>@!#<@'f0!y5&!tB$3O2S74Q1XQ73Q6~!#B:%129f0p,1SO!#9M$!xu~!xu5O:Q1cQ6T!&d9$75Q75!#es&?Q75O1S76g02PZS77!#QB%c!$nX&2Q`S78Q!#[@$eQ51!x0$!#[6Fb!#[6Ab!#[6VaQ!#Z88Q55O3Q!#Z-CbO1O5Q57O4S79Q5YO2!$nE%!#W3&O4g02RjS7:Q75f!x?$;!#e~%Cg02SLS7<f0O1Q78Q79!#W6'2O3O2i2P2bs!y3$PO2eQ!#^|+Q58Q5ZO4eS7=Q4|Q4}Q59Q5\Q5oQ6k!uZ%O2!t4%Q78!sU$!t$'S7>Q7>O3!sv4\!sv$?!sv-hQ5ng02TI!sN+!&?51!s0,p+02Ag02U]S7@Q!#_#/1C!tW&!s9+f0O3!uM$4!#31~!#31R!~rAg02V;S7AQ6d!#?\A!~+-xQ1Cf0!ue%!}i%!#dR,!}o~!}o;Q5t!w_/[Q1\g02VbS7BQ2\g02W?S7C!&F7$7DO2S7EO2S7FO2g02W_!sb-7Fg02XBQ1DQ!#kj%!sA-O2S7GO2!sC7!#@t$!t=$Q2eO2S7HO2S7IO2S7J!t5$XmQ4vQ7G!s+$Jg02YVQ4vQ4vQ6kp-0Q4vO2O3g02Z<!w&$C!t/$Cf!#AC$3!s4%!|l%ZaQ1Xf!&FA$1i2Q1y!sJ$Q!sP'!{,5!|L'!#l,,7FQ7Ig02[?S7K!t@'!s%/[!tL0!s19[!sS&!t,$g02[eS7L!tv+\HS7MQ1[!ty&4O2i2R1m!sc$Ri2S1n!s1$SQ1\Q1\!tr'\O2Q7EQ7HQ!tf87B!tfE!sJ$!tf+Q!ta'Q7MQ7B!t\,!tW%!tR&2\Q2!tR'2!tR$DQ2eg02\lg02]QS7N!tS-!s%$!tK:N!tE'Cf0O1!t5&3Q36Q2e!t/'eO2O<OBOBO<O6!#34q!#Hg$7H!#H_-!s4$!#H_$7I!#HT=7H!#HT?!sb0125!#4H`!#GaPf!#4yA!#@g01ZO2O3Q6u!#F_/1_!#F_,S7O!#GQ-!tEZd!t24:!t20P!#GpD!t~$DQ6o!#t'$f0!#x[,7Q!#3w$6q!~R$Q6@!#\t/!#6{1!#yj$O!#T-$!#7%~!#7%3!s+$N!s+$OO4O3O6O8Q1cQ!#A|-76Q!#Ao2!#>^&VO2Q30!#?H$6O4Q!#?4+Q!#?/0g!#?&$!vW$!#>|6hO4eS7R!#>+,!#mi'f0Q1X!#>u&lO2S7S!s4'gO2S7T!su6mO4eg02^0S7U!sw%O2S7VO6!s$%g02^QS7W!sZ0!#oc$ZQ5pO3O4S7XeQ7Xg02_^S7YQ4}!t2,cQ79O3S7!#r,%!tz$!s/%!#pR'\!sv-!#p$&O3O3S7[O3S7\f0O4Q!tO+cQ79Q7\O4S7]eQ7]g02a2S7^!$%w/fQ4PO2S7_Q!$|h<3fQ4RO2S7`Q4SO3S7a!sG6TO2S7bQ4UO3S7c!sG6XO2S7dQ4YO3S7e!sG6ZO2S7fQ4!uB$g!sG6]O2S7hQ4^O3S7i!sG6_O2S7jQ4cO3S7k!sG62O2S7l!$Ne-S7m!sN65O2S7nQ46O3S7o!sG67O2S7p!$AI%b!so%q!sN68O2S7rQ4!xH$s!sG6;O2S7tQ4<O3S7u!sG6>O2S7vQ4EO3S7w!sG6GO2S7xQ4IO3S7y!sG6JO2S7zQ4MO3S7{Q5zO2S7|O2S7}O2S7~O2S80O2S81O2S82O2S83O2S84O2S85O2S86O2S87O2S88O2S89O2flQ7^Q7aQ89fh!s1$cQ88fd!s1$eQ87f`!s1$gQ86f\!s1$iQ85fX!s1$kQ84fW!s1$mQ83fS!s1$oQ82fO!s1$qQ81fK!s1$sQ80fG!s1$uQ7~fC!s1$wQ7}f?!s1$yQ7|f;!s1${Q5zf:Q1lO4!s$?!vB,!{]$Q!#Ni'f!#NiNc!#NiAc!#NiVb!#Ni`c!#Ni+8:Q5=Q5aO1S8;O2!~517`!un&8:Q5<Q5VQ5WQ2cO!xp$<!sT4b!sT7a!sT%=!sT4d!sT7EO1S8>O2S8?!sW4f!sW7!#~J$8@!sT4h!sT-W!%93$8A!sL4j!sL-!$$o&5fO1S8BO1S8CO1S8D!s\4l!s\05bO1S8E!sL4n!t~637!t~%F!sT4p!sT-k!sD4r!sD,8>!sD4t!sb-X!sD4v!tV1;Q8!$PQ$Q8AO2S8G!sW4x!sW4<!sW/H!sW4z!sW1Y!sO&I!sO&5zO2!s$?S8JeQ8Jeg02aMQ8:!|r&2g02b[S8K!#J8$c;S8LO2S8Mg02dIS8NQ1CQ8LQ4OQ8;O4Q52Q8MQ!s=,QQ8<!s=51`Q8=!sT6WQ8?!s=52EQ8@!sT6\Q8A!t&6\Q8D!sT61Q8E!s=64Q8F!s=53LQ5k!tX6\Q8>!sk6!xa$!s=5=Q8G!s=6FQ8H!tA6bQ8IO4Q53Q8MO1!#3`6!s$,S8OO3S8PeS8QQ8PQ7^Q!$A3%Xp!&9f6!s%~!s%]3!&;C'S8R!s,%SO1S8TO!%N$=O1S8UO1S8V!sLA!s$CS8WO1S8XO2S8Y!#Hy$!$Cq%!&gg,!sE%ZO2S8[!sH&!$#r%Hp+03d!#3N$\!sZ$!s8'!s[&]O2S8^!s[1!&t/+S8_!s[$!#:+'1GQ8VO1S8`O2S8aO2S8b!sc1D!t@-c!sc$!s8'Q4\O2S8dO2S8!#C3$DQ3S!xy$2LT!t^&fO2S8g!sD'V!sD%D!sD'hO2S8i!t?01VO2S8j!#tb&!uF$kO2S8l!sM&!sB+1GQ!x#%mO2S8nO2S8o!sq/!#;4$2S8pQ1X!s3$!%L@&!%T:B!s%+!%T+@!x>%qO2S8rO2S8!#CC$!#[35GQ!yR%tO2S8uO2S8v!uC33LO2S8wO2S8x!v-04bO2S8!$HF$b!vU&zO2S8{!v-612Q8!&M&$8|O2S8}O2S8~!t:4_O2S90O2S91!vs7TO1S92O2S93O2S94!t^/g02diS95Q1CQ33Q55Q1VO4S96O2S97Q1XQ96Q!tK$98O2S99!uC0!s^&!$?G&!sc':O2S9;!sc$:!sc&<O2S9=!sc74!s^,>O2S9?!s^$>!s^&@O2S9A!s^75!s^,BO2S9C!s^$B!s^&DO2S9E!s^76!s^,FO2S9G!s^$F!s^&HO2S9I!s^79!s^,JO2S9K!s^$J!s^&LO2S9M!s^7:!s^,NO2S9O!s^$N!s^&PO2S9Q!s^7;!s^,RO2S9S!s^$R!s^&TO2S9U!s^7<!s^,VO2S9W!s^$V!s^&XO2S9Y!s^65>!s^,ZO2S9[!s^$Z!s^&\O2S9]!s^7?!s^,^O2S9_!s^$^!s^&`O2S9a!#KH$9bO2S9cO2S9dO2S9eO2S9fO2S9gO2S9hO2S9iO2S9jO2S9kO2S9lO2S9mO2S9nO2S9oO2S9pO2S9qO2S9rO2S9sO2S9tO2S9uO2S9vO2S9wO2S9xO2S9yO2S9zO2Q7^Q2KQ8Y!#ka~!#ka36nQ6rf0Q!$2&+@!#z~~!#z~:!uj~!uj4!$%i~!$%i5!$$T52NO1O3S9{!#z?'S9|!$%II!#`\$`Q1C!#7A$9!$&3&S9~!$%GW6~!'lG&:0!#`P$!s~$:1!$%;=!y>~!y>AO4Q7^Q8[Q9z!|>$SQ8Z!#ty~!#tyRX!$%+Ua!x@$!#u3'!$??-!#elEX!$=]%Q!$=I0f0!$`v,4HPB0!#eJ~!#eJ:!~5~!~57!s%+Q!#qI152Q6Sg02eES:2g02f1S:3!#OO$fZS:4Q1CQ39O2S:5Q!s?$Q!s:&5O2!s1'3O2S:6O3S:7O3g02gCS:8O2!x}'O3!$;m,goS:!we$!s+/!$<#%f5!s6'UQ1Cf5O2S::f5!sE'O4O4S:;f2!sF&4O2S:<O4f1!s7&!tV$=O4!#4\Z!$FY87O6S:>!#o#J!$Gg$HO2S:?O3Q6bQ!$7B7!tgQ!|3Cb!tF&2YO2!#5J&:@!uG;8O6S:A!t\F!}RE:?!}R4!uPy1!+bC%2S:B!uX+C!uX;9O6S:D!td~!td'2!td+E!td+F!td;:O6S:G!td-9~O8!s$'!#4~@i2T4__x!#pI$Ti2U4__x!$--$Ui2V4__x4!s4$Vi2W4__x!'F\$W!#:u$i2X4__p!sd%Xi2Y4__p!sd%Yi2Z4__p!sd%Z!#30>1Df5Q1!$=}$f3O2!$=y'!#E&%!}f%H!+]G'!s7$Q1DQ:Hf:!s0+<!sD$f5Q8X!#zi0!s+8!#<N&T!s+$U!s+$V!s+$W!#<f$!s+$X!s+$Y!s+$Zf0Q3UQ3YQ6sQ2S!$mD$!&kn%DT!#Rl$!#8M&fLp+03@!#8T$L!&uJ$!&v=$O!#8H$!#=W~!#=W:^Q9y!s/$\Q8]!#Fo~!#Fo;1U!#Wp$47!&[B'2!s8-+03D!#G/~!#G/~!#G/M!{q@!#;~%Q:2!#;[0:O2S:I!s:16O2S:JQ:7O3O3Q!#;_8Q!#;Z4::f6!#;U/!sn$Kf6!#;U-f2Q!#;H%!#;>]:A!#:{G!#5H$8O2S:LQ!#:{l:@Q!#7Q]:G!$FwF!#:E'!#;;hL!#;;`!#:V<;O6S:M!t#]!#9q;<O6S:N!#9q9!#M2GT!#9c$!#9[$!#9S$i2[4__x6!s4$[!#9a$!#9Y$!#9Q$!#9I$i2\4__p!#:/$\!|gE1Df6!#9]%4!#9]7!{n$Of8!s:$f:Q1Uf2f5!sJ%X!+p@'DQ:Of=!s0+?!#9m$6!#9mH!#9sH[!#9y:!s+$\!#:#'!#Yh$!#6?'O2!#:9+!%,H3!#:B+!sU'!#:C&+03D!#Kv%!#:H/!#6^$!#:H~!#:H:bQ9x!s/$_Q8a!#:H~!#:H<!#j]-6@O2!s5,p,4HLBr!#ZP~!#ZP~!#ZP~!#ZPA7P!$\3K!#Yh-`!#KA'!#YbUXf0!$:|%!#Y^%`!$[p98_!xQ~!xQM!{h&eQ9w!s/$cQ8d!#C2~!#C2?D!#30%!$v%$!s5+p+03I!#c8~!#c8~!#c8~!#c8_!$_/$!{Y$2E!{Y,!|@V4\!|@_Uf0!+W8'Xf!#xN$!|@8!#9t%D!#9t+!y8~!y8J!|M&gQ9vQ7^Q3SQ8f!|M~!|M=3U!%>D%3HLT!|:~!|:~!|:~!|:c!$h=1T!$NT$bQ!#lL,!#Eg/!$n2[!'KB&O2Q!#kc93S!xW~!xWG!{Y&iQ9u!{Y$VQ8h!{Y~!{Y>!'N<$!#Dr$!{Y~!{Y~!{Y~!{YrX!{Y|X!{YEV!xW~!xWG!{Y&lQ9t!s/$jQ8kg02hMS:P!uG$Ug02i;!s1+j0O3S:Q!$#v$:RQ6kg02jUg02k;O2S:S!sw&oQ9s!sw'nQ:RQ!s@+sQ9r!s/$pQ8r!#KX~!#KX>1Yp+046!$Zf+!s5$p+03g!#KT~!#KT~!#KT~!#KTBOO7S:T!#KWUq!#B=]7QO2S:U!#KS%q!#B9>!xL$!xS~!xSH!{f&vQ9qQ7^Q4vQ8u!{f~!{f=4w!$bo3!{Z~!{Z~!{Z~!{Z&!{;Xt!{;Y!{1+t!{1:4v!w~~!w~L!{,&xQ9p!#8/&w!#8//{Q9o!s/$yQ8z!$-\~!$-\~!$-\&!#>j$!$np$!&t,o!s%5!$M2$!s$_S:VO2!#Qp&aO2S:W!#lp%!$0m4!#|,Cg02kaS:X!{E&:WO3S:Y!{?J!#>n$Q1YQ:V!tY$f0O!%VD&4`f1!tm&Z!$p82p,2spfK!$1c~!$1c~!$1cJ!zhwd!#rI/!xWI:YQ6uQ!$<2'!xDIf0Q4u!#l7$:Z!#kr0!x2,p,5HSP47!x8~!x8<!#46%~Q9n!#4P&}!#4P-91Q9m!s@&90!s@04Q9l!s@'3!s@09Q9k!s/$7Q98Q!#GC&Q:QQ96O4!sN,=Q9j!s/$;Q9<!sN1:!sN/AQ9i!s/$?Q9@!sN1>!sN/EQ9h!s/$CQ9D!sN1B!sN/IQ9g!s/$GQ9H!sN1F!sN/MQ9f!s/$KQ9L!sN1J!sN/QQ9e!s/$OQ9P!sN1N!sN/UQ9d!s/$SQ9T!sN1R!sN/YQ9c!s/$WQ9X!sN1V!sN/]Q9b!s/$[Q9\!sN1Z!sN/aQ5z!s/$_Q9`!sN1^!sN'!$n3B!s$;!$M\-g02lDS:[!$nM%g!$nMNd!$nMAd!$nMVc!$nM`d!$nM+:\Q5UO2S:]!~+&]!~+$!#wn%!$PT&:[Q:\Q5]O2S:^!sO&^!sO>^O2S:_!sO&_!sO>_O2S:!%bO%:`!#n[$!sO8`O2S:a!sO&a!#ej$!sO8aO2S:b!sO&b!tI>bO2S:c!sO&c!sO>cO2S:d!sO&dQ3]!sO;dO2S:e!sO&eQ8m!sO;eO2S:f!sO&f!#Lp$!sO8fO2S:g!sO&g!#E+$!sO78BO2S:h!sO&hQ3L!sO;CO2S:i!sO&i!ul=32Q8CO1S:jO2S:k!sW&kQ8|!sW=:jO1S:lO2S:m!sW&mQ3_!sW>lO1S:nO2S:o!sW&oQ92!sW>nO1S:pO2S:q!sW&q!taApO1S:rO2S:s!sW&s!sWArO1S:tO2S:!#:~&u!sWAtO1S:vO2S:!%X^%:w!sWAvO1S:xO2S:y!sW&y!sWAxO1S:zO2S:{!sW&{!sWAzO1S:|O2S:}!sW&}!sWA|O1S:~O2S;0!sW%;0!sWA~O1S;1O2S;2!sW&2!sW@;1O1S;3O2S;4!sW&4!sWA3O1S;5O2S;6!sW&6!sW'!$u5B!s$;S;7eQ;7eg02mNQ:\Q52Q8KQ7NQ1CO2S;8Q8N!s4%Q5UQ8XO4S;9Q52Q!s@0]!s@&:!s@4^!s@&;!s@4_Q8`O4S;<!s@4`Q4\O4S;=!s@4a!st&>!s@4b!s@&?!s@4cQ3]O4S;@!s@4dQ8mO4S;A!s@4eQ8qO4S;B!s@4fQ8tO4S;C!s@38BQ3LO4S;D!s@4C!tj&E!s@3:jQ8|O4S;F!s@4lQ3_O4S;G!s@4nQ92O4S;H!s@4p!st&I!s@4r!s@&J!s@4t!s@&K!s@4v!s@&L!s@4x!s@&M!s@4z!s@&N!s@4|!s@&O!s@4~!s@&P!s@3;1!s@&Q!s@43!s@&R!s@45!s@&SQ53Q;8O1S;T!#>T6!s$ES;UO2S;VeS;WQ;VQ7^Q1!%p1+!#?7DfO1Q33f0O7S;X!}e&X!#;p%S;!$6+$!%$N$!s|T!$nu$!t%%!&%;%;Z!#8s%S;!$7A$3S;\!t+Y4!t#%!#A3%;]!t#+^!t#'_!t#Y5!t#%!#@i%;`!t#+a!t#'b!t#Y6!t#%!#@G%;c!t#+d!t#'e!t#Y9!t#%!#?}%;fQ3b!t#%g!t#'h!t#Y:!t#%!#?[%;i!#@+%S;j!t#'k!t#Y;!t#%l!t#&lQ1G!'Fw$;m!t/%n!t/'o!t/Y<!t/%p!t/&p!$zi&1!+E6%O1S;q!t9%r!t9's!t9X5>!t9%!&/O%;tQ1GQ3`O1S;u!t/%v!t/'w!t/Y?!t/%x!t/&x!$},,!s%>IO1S;y!#\X9;z!ti%{!ti'|!$sI$;}O2S;~O2S<0O2S<1O2S<2O2S<3O2S<4O2S<5O2S<6O2!$b`$n]!ty,f0O2Q;YepB!%Sp$^Q;\Q<6!sO$30;S<7!ue%!sN%[!sN/_Q<5Q1CQ!sI%dl!sI%^!sI/bQ<4!sI+d!sl'a!sI/eQ<3!sI,!sl'd!sI/hQ<!u0%31Yf0O1Q;g!sE/kQ<!&CV$33=!sE%j!sE/oQ<0!sE%4_!sE%n!sE/sQ;~!sE%6C!sE%r!sE/wQ;}!sE%7g!sE%v!sE/|Q5z!sE%9K!sE%{!sE'!#Ri:!yg2g03:mS<!%As&i!#RLNf!#RLAf!#RLVe!#RL`f!#RL+<9!#:E$3S<:!{o%<:!#:E%!#:B8<8Q<9!#9{,3S<;!s_&;!#6x%!s_@4!sZ%!$^K$Q<<!sZG5!sZ%=!sZ&=!sZG6!sZ%!&9c%<>!sZG9!sZ%!$MH$Q<?!#8?%!sZ@:!sZ%@!sZ&@!#7r%!sZ@;!sZ%A!sZ&AQ!#7E$!sZ@<!sZ%B!sZ&BQ!#6f$!sZ?5>!sZ%C!sZ&CQ!#69$!sZ@?!sZ%D!sZ&DQ!#5&$!sZ&!#K/:S<EeQ<Eeg03!|5+h!|5Oe!|5Be!|5Wd!|5ae!|5+Q!#E?133!+$x$!s=3!%2p%92!sB64!s=95!s=96!s=99Q3b!s=6:Q3L!s=6;Q;m!s=6<Q;q!s=55>Q;u!s=6?Q;zO4Q!#Go;2S<FeS<GQ<FQ7^g03=GS<H!%Z8%gQ<9Q8Ng03>US<IQ1og03?aS<JQ!&Nd$!#<b$!'f~%<KO3S<LQ1{O4S<MO4S<NQ1DQ!su3Q!sp$Q<J!&NZ%!#t221Q2}!#=-/<OO3S<P!t#&QO4S<R!{2$Q7^!{e&4LO!&':%Q4KQ<KO2!&^7,;O1S<SO2S<TO2S<U!#o|&!#op,!#p0-!$egu!{A$!$eU$!#p01!$dW-2O2f1!$yV73!s<'=f3!$du/!s40!#pzC!$apYb!$dx01Q2XO1O2S<VQ70O3S<W!$b6J!t8F!%hc-!-YW&O3S<X!t24fO8O8!$bPY!tXF<V!t@&S<Y!$b}:5O6!$c{u6!s|1!weL!$=T&4DO2S<ZO3S<[!#u\'!$d]U!$dC&!$cx2!}$$1Yf!%it%!&Mm+f!&JJ1Q1DQ1Wf!'|=%1Wf6!}\&!se$3!&&}$2!$cJK!$c8%!$b~$!%:<%,2LTQ4Kf7p+03B!$GM%!&AO$!#wF~!#wF3g03@mS<\!&Qh'<]!,H8&CQ4@Q1VO3S<^O1S<_!s<&31Q1YQ7BQ4@Q4KO2Q5t!sd,`!&f0+S<ag03ANS<b!sF,cQ6!-#V,<!#TF%<`!sE$!vr'S<dg03B5S<e!s`,fQ1X!t`&2S<!%M+$!s7$!sk%UQ<`!sB$!sk,hg03B\S<i!sk,jQ<^!uS'K!uS$!sS'kg03CBS<l!sS,m!sS,<`Q31!sS,n!sd$!s=$1C!#7=T!#77,!%y6$!#84$o!%y9+<S!v7%1VQ<T!z%1S<p!%y</<S!&SK3<q!%y?/!sh0!sF$r!$w4_!$w12!$v~%g03ChS<s!s1%DQ!s-%E!%'9'<tQ:5O3!s\'Jg03EP!sK%F9Q1!%~H%:6O3S<u!#Ai%!$wdE!#9b&2Q:;!$w@$!%4W=:<!%4M0!#:#~!#:#+uQ!#8U'S<v!#5x+!%/4bhO2S<w!#9W&:>O7!#9OE!s=8g03Fb!t\U<XQ7AQ6a!#7T&6S<x!#8OH<W!s`$y!xn%GFS<y!sw&6dO3S<zQ<w!&F\-!#:JY!$|XG<VQ6v!$|Mj<Y!$|M_CQ!%3x/!#=1S!$zl0!$SAM<K!$SA&!#@Y+<O3S<{!#<y/!$z^^!#=3/B!$zP+!s+$!$zHB!#9,$:Hf6!#4{&Q<^g03Gi!#5m&!&y6$CQ1Yf5Q30O2!#:E'f2O2f6!#:8+Q1Df8!#HE$f5!&LY$!${;+:O!%5T'O!%5T$!s0$>!#Hw&f6!#Hv$!#7>2!s+>!$zwB!$zqD6s!%gO$fBQ4@O2fB!#?'%!$z\%fCfGfHfUp+03H!$zL/!#>m$;i2]7__sat!&\%%]i2^!s7&!&MZ$^i2_!s7%!&[}%_i2`!s7&!&>c$`i2a!s7&!$8V$ai2b!s7&!$F9$bi2c!s7&!&[u$ci2d!s7&!&[s$di2e!s7&!yN%ei2f!s7&!yY%fi2g!s7&!tx%gi2h!s7&!tx%hi2i!s7%!&OR%ii2j!s7&!tx%ji2k!s7&!tx%ki2l!s7&!tx%li2m!s7&!tx%!{2%0i2n1q!s1$ni2o2H!sT%oi2p2H!sq%pi2q2H!t6%qi2r2H!tS%ri2s1!#BJ$sQ<Ue!#`\%!#Db%Q7!#X5$YO2S<}!#Dn%!#O^%<}!yf,O2eg03HFS<~Q<9Q<LO2eQ1op-0g03IQS=0!#Q;&MO3g03InS=1!#Q\,g03K8S=2!sL-S=3O4Q!sv%=3O2!''5,101eQ<NeQ7^Q<R!$7&%6E!tf%p,1SQ<O!tg&!$W{~!$W{li!#KCN!&SJ'!$O?O!&h%&!&Xt%0O!&8/1!~-%!%\t/B!$T@~!$T@~!$T@,<oQ<pQ<qQ!#DiE!x'Y!%[|K!#:U1O!#:U&!#:G,!$TWN!$\D$Yf1!{S,!x>8!%[t+!%B'~!%B';!s+$!&=I'!#3b6VO2S=4!#R9&!#3b$=4!uL,O2e!~e&<P!#3]'Q!#3X+QO3Q!#3S/Q!#3N+QO3S=5!#3N+5!#3N5Re!#o?%g03KU!sn/!$1U$!sq$O2S=6Q<MQ52Q=6Q<QQ53Q=6!%|%$S=7O4S=8eS=9Q=8Q4|Q8K!s%$LQ1CO2S=:Q7NO2S=;Q=;Q8KQ!s7$p-0f0!sM+p-0f1g03LdS=<!':2%8NQ1=Q7N!&@U+!#gR$o!#gRNl!#gRAl!#gRVk!#gR`l!#gR'f1!$TF$O1f!&N{%t1si2u1kn200112Q00012112t12ui2v1a!s?&v!s?'Q12S!|&$vS==Q8N!v|%Q8N!vw%!#di$O4!#h>&O4S=>!x6$;!sS7VQ30O4Q36O4S=?!xU$;O1S=@O3S=Ag03MoS=B!'>s&YQ4?!wG$4@O2S=!#[R$!s=$`Q4?!s+$rQ1G!#PY&=D!sO&EQ=CO2!s@,Q4L!#j-'7!#j9'O1S=Fg03O@!&O9%=F!#:q~!#:q4!#5f4!&t$O!$]I'!ut&GQ6bQ=G!#O_&!#5D9!~b$!,Ft%!sc+!&t2~!&t2;<\!xJ+Q!#\5&!&-q$!#\6&!x4$!'3Y%!xH%H!#H},<b!sf,!#\,-=!&S/%=H!#\,/Q<e!t>-!#[p,!sV%UQ=H!#[p/Q<i!sV-!#[9&=C!#[f,Q<l!sI7Hp,1S!sJ+=C!s;%Q1CQ<]Q<aQ<cQ<dQ<fQ<hQ<jQ<kQ<mQ!#\+1<\Q!{5&!v:+Q=D!v9-E!#_I$!{Z+I!v80!sc+!v70I!v7&I!v73!t:,!v6/I!v6&I!v63!sU,!uj+E!v51!sH6IQ=D!v3,E!s:&!#^ga!#]G^1!#]S=4!s;$?O!s72>!s723<!s7+<s!s+$tQ:IO3Q!#]A&!#]C'!%Vf7;O!#^l2Q!%kf'!sv,J!sv7!#^;&!%V{@!#^+/9!#qO%7O2O4f4!#]y+f2!sV@9!sV$9!#^_/1!t6F8!s^$!#_?,!#rW'!sP,!sf&K!t,1!#_\]!#_/D:M!#6VA!%g:&4!&nS$=J!#`9/!#_4\Q!#^DJ!$kX%!#tT,2]O2S=K!#]#$=GO3!#^e'Q!#^`':BO3Q=J!#^]N!va[!#bjLJO2S=!%Y_'!s^@=L!w-~!w-8!v_%=KQ70!vp9EO3Q=L!vp~!vpU;yO2S=M!#f\'N!vF~!vF'=K!v;-zQ=M!#eYd!ufF=K!yM+!#yO8=!#zM]!{$M4!$~%'!tV;>!tV~!tV,7!tVD?!tV1!t?V<[!#|n+:EQ<ZO3S=N!}tH!|Z&N!#4L$!sl+<[!su'X!s+$BQ6d!#4q%!y[,!#gk/!#gqc[i2w4__x7!s4$wi2x4__x!s`%xi2y4__x!sh%!&vr$!#hIZ!s%/60!%cK%Xf9!#B:1!#hN&4`Q1Yf7!#g~$!#K`+!#h['4O2f:!#CJ,!#C?,!#hH$Xf:!t%:1Yf9!#iQ15O2f;!st421f?!se4f;!s],6O2f<!#j0/Q21fA!#ie$21fC!s0+!/I&%!#Xt$9!$''$=OQ1Yf:!s3&P!#Vn+P!ug1!sN$Q4`f;f9!v'/O2O2!#j\K!#jnT!$VL$w!s+$!-nz$y!#Zf$!s+$!#k-A1XfN!#FP$!wY%@O2f@fGfN!#k91AfHfOfEfFfLfMfSfTp+03U!#kC/!#M4$!#N&$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!'LZ$g!s+$!'Jk$i!s+$j!s+$ki2z2r!#h[$zi2{2q!s2%{i2|3H1!#]=$|i2}3H1!#i5$}i2~3H1!sM%~i303H10pB2130i312H9!s2$1i322r!s>%2i332q!s2%3i342H8!s2$4i352H!}c$35i362H!}u$36i372H5!s2$7i382H4!s2$!#l<$!#Q4$n!s+$o!s+$!'Nz$!#k;$r!s+$sO:Q!#ZY5M!#Vw+O2eQ!#Z{Cj!#Z{Ng!#Z{Ag!#Z{Vf!#Z{`g!$L^+=Q!'7>8O2S=ReQ!s&'4|Q=;Q==Q=?Q=@Q!#YU&!us$3d!'5O%7Dg03Pi!'%-&D!#XX~!#XXr!#XH$!%`\%eO2S=S!#XSM2e!'MZ~!'MZD!%3T~!%3TJ!#>j8!'D4B!#=p$71Q=S!#>2%!'D?Q74!#8p%73!wM$!'D3~!'D3P!#3N5<Q36!#3kC=Q!'%?3O2S=TeQ!s&'7U!}D%O2!'#d$3RRS=U!sw&=Q!#di%=>Q=AO3S=VO3S=WeS=XQ=WQ6kQ6T!#da%YQ=VO2S=ZQ1xQ=Yg03S^S=[Q1Fg03TkS=\Q5IQ5iQ52Q1oQ1{!s/&5iQ53Q1o!#j|&]!s>$?Q8LO1Q7:Q8L!'B0+!sA6g!#V|$!s<&!sk'^g03VOS=_Q1kQ8OQ;Ug03WaS=`!#6kKh!#6kAh!#6kVg!#6k9O2Q=7O5S=aO7Q!w'%bdQ=bg03XAS=cp,2fxQ1FQ!vd%=]Q=^!uN%Q=7p+03l!uKIi!uKBi!uKWh!uK:S=dQ55!#99DiO1O5S=eQ57Q1k!+&m%jQ1ng03YRS=f!xo$sO1S=gQ52!xe$=!&aV%!s4+!#jb&!s9&8D!sB-5!sP06!sK,F!s=-:!sK0;!sK,>!s=,5>!sK,!tY'8;!s/'E!s/'?!sX-C!so,<!s/'@!s/'A!sO-G!t%,X!s=-I!te/5J!st,G!s/'H!sF-M!sT0N!s40O!s40P!s40Q!s~,I!s='l!s8'=Q53!|l%3!s$aS=hQ53g03ZaS=iO1Q:pQ!$Xa$!%%0'!%$w'!%$f'!%$U'!%$D'!%$3'!%#z'!%#i'!%#X'!%#G'!%#6'!$~}'!$~l'!$~['!$~J'!$~9'!$~$'!$}o'!$}^'!$}M'!$}<'!$}''!$|r'!$|a'!$|P'!$|?';S!s/&!$^/-8|!$^/<!sB84!s=95!s=96!s=99!s=9:!s=9;!s=9<!s=85>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=%!%+KZ!s$cS=jQ52Q<IQ<L!s/'PQ53Q<I!#>[&kQ53!$'r%<IO2O1S=l!sH'Q52Q8KQ=;Q8LO2S=mQ8N!s4%Q=?Q5g!ug%!s=0>!+4J+Q53Q=m!t6'nO9S=oQ7\!#B+%6kQ8Kg03[mS=pQ6T!'Ar$2S=q!st$!s9+Q!s[$O4S=rO2Q1xQ=qg03]<S=s!#>A+5i!#>D%!#@r,Q!#@m$=d!#?5'tQ!'C%&8Q=rO3dQ6lg03^CS=uQ16f0O1Q16f1O!&x4$xQ16f2O1f1f0!'Fl&g03^aS=vf3f2O2Q!s/$1O2O3S=w!#Z5&!#vP$v!04q$!s/%0O2!sh&6f3O1!sA$!$VX&=xQ=w!sB&4O1!t$$!sB&g03_Kf2!tO%f0n20!$18&12!s-%0i392b2pB0139i3:2b1!s2$!#^v$SS=yQ!uR4=xpB1139!s+$!#YV$SS=zf0Q1<Q1mQ43Q1kO1S={!'UI&kO!'`c&=v!sK%!uO$Q1<Q={O2O3dO!$B2$sS=|f6f5f4f3f2Q7@Q=YQ=V!s+$!#Gm&!#UA$m!#UANj!s6,!#C/7!sF+!#C/Ni!#UA`j!#UA,}f0O3i3;1l!wC$;S=~f1Q=[!z_7tO7f0O6ON!+Gu-g03_oS>0Q=}g03a:S>1Q=oO1S>2!z:%DQ1!y:%oQ!0<2$3bDS>3g03cRQ8Og03d`O2S>4Q>2!$8[${O3S>5!sZ$!+GF,!-U[%S>6!#`$,0!tP%eiS>!'Oe&kQ=}Q=oO4!+I_:!-X/%3!-W:$S>8!+Ib,!':?$!uA$g3S>9!uA&:O2O1g03h;S>;Q=!t^$kg03iHS><!sJ&=O3!+J$%!#bN&!+I/$!+KB/>0!y[&n!y[Ok!y[Bk!y[Wj!y[ak!y[,>>Q!x[0!x&44!,Ds%S>?!x&2Q!w}+lQ>>!w}@!,GB%3!,FM$S>@!w}4>>Q!wp%Q>;Q>>!s|&!w^9!+OxFo!t@&m!t@&A!+O{-t!s@,!+ObFk!+Ob>41!+Ob6S>BO!+W$/!yX040!yXOm!yXBm!yXWl!yXam!yX-C!yXC2!yX'D!yX<nQ>C!yX?40!x>&n!x>&E!yX5C!yX/C!s|&!yX3!wM01!wMOn!wMBn!wMWm!wMan!wM-FQ>2f1!wM6}!#>k$!wS&!#>w&>G!wS<oQ>F!wS@!-c}%3!-c0$S>H!wS+1!wS'F!wS/!s|'!wS1!}}F43!t8%41!t8&I!}}3!s@&!}}Go!}}@5!}}9J!}}0!yP+3!yPN40!yPA!sF,!yPOo!yP`40!yP-KQ>2f3!yP86!yP-6!yP'L!yP;42!v=&4!v=O1!v=B1!v=V40!v=a1!v=-M!{r@4!z`&2!z`&N!z`+4!{r'M!{r/M!sS%!{r4!wA47!wA-7!wA'O!wA<3!wA&5!wAO2!wAB2!wAW1!wAa2!wA-P!wA@5!wA&!vg%S>Q!wA+5!wA'P!wA/P!sS%!wA0!#43F7!t6&5!t6&R!#4335!#43J43!#43?9f1O2S>S!#464T!#?50!yA1!s]$Q>SO3S>U!y8<6!y8&8!y8O5!y8B5!y8W4!y8a5!y8-V!y8@8!x$&6!x$&W!x$+8!y8'V!y8/!&=I$!y83!vb-7!vb&9!vbO6!vbB6!vbW5!vba6!vb-X!vb@9!vb&7!vb&Y!vb+9!vb'X!vb/X!sS%!vb-!|rG;!t4&9!t4&Z!|r49!|rL7!|r@=!#>#8[!#>#0!x_'9!x_&;!x_O8!x_B8!x_W7!x_a8!x_-\!x_@<!wQ&:!wQ&]!wQ+<!x_&!v1%<!v1O9!v1B9!v1W8!v1a9!v1-^!{%/^!uu%!{%0!vJ9=!vJ&;!vJ&_!vJ+=Q43!#v/$>`!sH,O4S>a!+2=+!s{-!sa3!w,+=!w,O:!w,B:!w,W9!w,a:!w,-bQ=g!w,+b!v6%53Q=iO1O3S>c!w5B!,Wr%4!,V}$S>d!vR+>Q!w,%!,W?&!~=%ef0O1Q>aQ=yQ!#bI'tQ>`!#bA&s!#bA2t!#bA'>`!#bA/!#3M&!0uR$sQ1lg03jQS>e!s7%O2dO3Q>`O3Q7@Q1=Q>`!sV$!u?9@!u?&>!u?&f!u?+@f0!s?,O4i3<1bpB013<S>gf1Q1tf0O6!s~;?!s~&=!s~&h!s~+?!#6E%!s@%O4g03k4S>i!#7@CA!sy&?!sy&j!#7@3?!#7@K=!+sn$>!,Kc:4C!#7C8l!#7C&f@Q7^!|F1!vY-!t^&>!t^D@!t^&!'uK$S>mO6S>n!ta1}fB!#HP,B!tg5S>oO2S>pf0Q7^Q>nQ>o!tk$D!sh,@!+/z$>q!+/z-S>r!sK3RO2S>s!+/z$>t!sD3TO2S>u!+/w$>v!sD3XO2S>w!+/t$>x!sD3!uU$y!+/q$>z!sD3]O2S>{!+/n$>|!sA0_O2S>}!+/h$>~O2S?0O2S?1O2S?2O2S?3O2S?!%K?&!s_-!sC$5!+0$/?6!sK35O2S?7!+/}$?8!sD37O2S?9Q43Q>mO1S?:O3S?;!sL38O2S?<!+/x$?=!sD3;O2S?>!+/u$??!sD3>O2S?@!+/r$?A!sD3GO2S?B!+/o$?C!sA0JO2S?D!+/i$?EO2S?FO2S?!sX$HO2S?IO2S?!sL$K!%Y5$>rQ?4!~r&!yb%!y+%!s6$xQ1=f0!y4/!~J%p+01GQ>qf8Q4PQ!+o,$1yQ4PQ52!ze$!-C3'XO!-Ho$!s?&47Q53Q1w!#uV%?!0Ot%O6!tY$tQ?3!tY3R!tY2S!tR/CQ>sf8Q4R!tR-RQ!s|2vQ?2!s|3T!s|2U!s|'f~Q>uf8Q4T!sy-T!sy3xQ?1!sy3X!sy2Y!sy+zQ>wf8Q4X!sy-X!sy3zQ?0!sy3Z!sy2[!sy+vQ>yf8Q4Z!sy-Z!sy3|Q>~!sy3]!sy2^!sy+rQ>{f8Q4]!sy-]!sy0!sp1_!sp2c!sp+qQ>}f8Q4_!sp-_!sp-!%qa/7^Q?6Q?K!t,32!zA6D!zA-fmQ?5f8Q42!t4-2!uy2?8Q?J!t$35!t$26!sy+iQ?7f8Q45!sy-5!sy3;Q?Ig03kNQ1=Q?9!#AC/@!#ACN=!#ACA=!#ACV<!#AC`=!#AC'g03klQ=!-D'$O2O1Q?:f<Q47O!+S^$=Q?:!v2$?;!w#&43Q>kO1S?M!x#1!#:k%!,iI$!x/,!sl'MO2Q1}fA!t7$f0O6i3=1ApB213=!w7$=Q?H!x238!x229!x2+aQ?<f8Q48!x2-8!x23?Q?G!sy3;!sy2<!sy+]Q?>f8Q4;!sy-;!sy3AQ?F!sy3>!sy2E!sy+YQ?@f8Q4>!sy->!sy3CQ?E!sy3G!sy2I!sy+UQ?Bf8Q4G!sy-G!}v>J!sp2M!sp+TQ?Df8Q4J!sp-J!}v:!}z$>ne!#@'$f:f1g03m6f1Q?LQ1zQ6lf0O5O2i3>2Hr!t/$>pB0120O4S?NO4O4i3?3Hms!x`$!$LK$si3@4__rc!s:$@!s\$?i3A4Hinv!s4$A!+Wv$n211100001012!$+3%!t+$si3B3Hf!t?%B!sSEC2HR!sR$C!sRC!s+$1!sL'0!sL-123000i3D1e!u-$Di3E5Hacc!uQ%Ei3F4Hac!uK%Fi3G4Hsok!s4$Gi3H3Hfb!s3$Hi3I3Hv!s3%Ii3J5Hpin!sk%Ji3K4Hsc!$\u$Ki3L3Hs!sx%Li3M2CL!u<$M!$-X$!,K2/{O2!+P-,!+N;'!+N%'!,?g+Q1{Q5jQ!,?E&?O!$2@'3S?PO3S?QO3S?RQ!+h~1?QQ!+h@1?PQ!+QL-!sp,!&t2$7TQ7S!+Q64?OO4eQ!+P~+Q!+Py9?RO3O4S?SeQ?SQ!+Pt$!+Pd'?OQ7[O3S?T!+P;5?TO4S?UeQ?UQ!+8R$!&=}$!%u]$!%;{$!$Q5$!$Pz&!$-625!$Pp01{!$Pp/?VQ=^Q!$N$+?WdQ?WQ!$M{3!sN%!$M{0!$L@$!$Kq5Q!$Kl%uO1S?XQ=h!#QQ&Q:pQ=jQ=kQ!$9[,=nO9S?YQ?T!#KP%6kQ!$8T3!sF$O4S?ZO!$8T%Q!$8O1!u@&!$83-?Z!$83$Q!$4D9!$1\5!sl'!$1\6Q>0Q=}Q>1Q?YO1S?[!$1R7Q>3Q>4Q?[O!$1>'?\Q!$1#3Q!$0z0?Y!#T[1!$0`7Q>9!tJ&]!#US&!$0V%Q><!s@&^!$0QI>>Q!u80?\Q!$,pB!ts5!$,V7!tk,!$,V&!tc:!#cV;!$,<0vp!$,<-!$+?:>C!uF5!$%^A!uF5!$%D7!uF-!$%D%!uF4!tR'FQ?[!#~z,?\Q!#~]B!tR5!#~C7!tR-!sb&!tR2!vj=I!vj3!#~%+!#}+4>KQ?[!#zb,?\Q!#zE?>M!u86!#wa7!u8-!#wa%!u84!t@+!#wD>>P!t@6!#t`7!t@-!#t`%!t@0!vP=R!vP4!#tF'!#sF4?\Q!#s2?>V!t~6!#pN7!t~-!#pN%!t~2!#pN/>X!s~6!#mj7!s~-!#mj%!s~-!u|=Z!u|4!#mP'!#lS<>\!td6!#io4>^!td/!#gM%!td0!sf/!#g32uO1S?_p!#g3-?`!#g3J>bQ?X!tI%!#dT7!#d:/!t4%!#d:6?`!#d:/vQ?!#PS$CQ1uO!#d:1v!#d:'?_!#d:=uQ1lQ!#d5%u!#d5$?_!#d5'?_Q!#c>$v!#c>3!#b|0!wq$!#b|&Q!#bw:!#b]0!sZ$!#b]'!#a]L!s^$!#a]'>pf0Q!#GQ$!#GJ-!#GB-p!#G:Gp!#G3Gp!#G,g!#G$$!#Fw$!#Fo$!#Fg$!#F`$!#FY$!#FP$!#FH$!#FA$p!#F;'n200213<!s}%2!t-$!s'$i3N2b!t,%N!s+$<i3O4Hsn'!s4$Oi3P5HSPH!s5%Pi3Q2BP!s2$Qi3R2BS!s2$Ri3S3P!%/}$3Si3T3P2!#Lm$T!#JKDU3P2!$P'$U!sSEV3P1!t5%V!sSEW2P8!sR$W!vx7!sR1X3P3!s3$3X!sSEY2P5!sR$Y!tSEZ3P1!uU%Z!t#E[2P!sR%[i3\3P17!s3$\!t4+0!s_;]3P16!sS$]!t4E^3P1!we%^!sSE_3P3!$T^$_!ucE`3P1!v8%`!sSEa3P1!t$%a!tUC!sF=i3b4SH1!x%%bi3c3SH!y7%c!s[+!vT<d3SH!y8%d!v#Ee3SH!wV%e!sSEf3SH!wV%f!sSEg3SH!vT%g!sSEh3SH4!sS$h!sSEi3SH!xX%i!sSEj3SH!z<%j!sSEk3SH!x'%k!sSEl3SH!wh%l!x8?m2S!#4z$mi3n3Tbd!s3$ni3o3Tx!s3%oi3p3Tbl!s3$pi3q3Tx!s3%qi3r3Td!#Tl$ri3s3Tl!s3%si3t4HDT!#4r$ti3u4HL!s4&ui3v3TD!um%vi3w3TD!uM%w!yUEx3TL!s`%x!uzEy3TL!t$%y!sS?212vi3z3Cp!#xW$zi3{5C594!v^%{!tdE|5C593!z;%|!tfE}3C!#3@%}!sSE~3C!tW&~!u;D403CsbpB2140i413Csn!s3$1!s9%!s2%i423_!za%42i432MP!s2$3!tZD442MS!sR$4!sRE53_!{A%45!sSE63_!{A%46!sSE73_!{A%47!sSE82_H!sR$8!sRC!w&$L!sL'1!w&:!sr%i492HD!s2$9!tRE:4HPB'!sT$:!sTE;3HS!sS%;!sS=i4<3HL!|_$4<i4=3Hpd!sZ$=i4>3Hb!{0$4>!zyD4?3Hb!uK%?!sS=i4@4HBI!t=%@i4A4Plen!s\$Ai4B3Ps!s3%B!t>EC3PLB!sS$C!sSED3Pdl!sS$D!sSEE3Pfc!sS$E!sSEF5Pb!#ea%4F!sUEG3P!~{%4G!wZ?H3HP!vC%Hi4I2HK!sY$Ii4J3Hsx!s3$Ji4K4HAG!{#%Ki4L3HAG!s3$Li4M2H!}C%M!tbEN3HRC!sS$N!sSEO2H!w<%O!{G+!sR<P2!tz&!tY$2t!s+$Ri4Q2m!u+%Qi4R4reg!|A$4Ro").
Qed.

(* ---- the symbol read at the loop head (+0xc8): sym_buf, three shadow-checked bytes, to the literal (+0x26c) or the
   match (+0x148), with s9 = lc and s8 = dist ---- *)
Lemma head_blkA : forall regs m0 m s sx,
  CI m0 m s -> agree_out GIF mem m0 -> 0 <= sx -> LB + sx + 1 + 1 + 1 <= PBL -> sx + 3 < 2 ^ 31 ->
  KREGSA regs sx ->
  let dist := sym_dist s sx in
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xcc)) : word) m s6a_rom)
           (mkst R (if dist =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x338)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x174)) : word)) m s6a_rom)
    /\ KREGSA R sx /\ getr R 27 = zw (sym_lc s sx) /\ getr R 26 = zw dist
    /\ (forall r : reg, reg_in r CompressBlk6a_1.CLOBI = false -> getr R r = getr regs r).
Proof using HAP HAS HDT HLBr HLT HLb HPB0 HPBL HRP HRPs HRS HRSs HSP47 HSPH HT Hsn.
  intros regs m0 m s sx (HB & HRC & HP & HAG) HAG0 Hsx Hroom Hsx3 HK. cbv zeta.
  open_br HB HRC HP HAG HAG0.
  destruct HK as ((P11 & P15 & P31 & P13 & P16 & P17 & P2) & P12 & P5 & P30 & P8 & P19 & P22 & P23 & P29).
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS. pose proof (CompressBlk6a_1.amem_bnd _ _ HAP) as BP.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  rewrite sym_dist_eq, PLB. rewrite sym_lc_eq by (first [exact Ppb | rewrite ?Plen, ?PLB; lia]). rewrite PLB.
  pose proof (wb_range (ds_pending_buf s) (LB + sx)) as W0.
  pose proof (wb_range (ds_pending_buf s) (LB + sx + 1)) as W1.
  pose proof HPB0 as HPB0'.
  destruct (Z.eqb_spec (wb (ds_pending_buf s) (LB + sx) + wb (ds_pending_buf s) (LB + sx + 1) * 2 ^ 8) 0) as [CD|CD].
  - run_open 60%nat [true; false; false; false; false; false; false; false; false; true]
        [RVal (ELit 0); RVal (EAdd (EVar 33) (EVar 35)); RVal (ELit 0); RVal (ELit 0);
         RVal (EApp1 0 (EAdd (EVar 35) (EVar 41))); RVal (ELit 0);
         RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 1)));
         RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 2)))]
        CompressBlk6a_1.KPA
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; 0; sx; sn; 0; SP; 0; 0; 0] (ds_pending_buf s).
    6: (obF_acc; scm). 5: L1SymSplitE1.l1sx_cut_sok. 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
    8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
    5: (L1SymSplitE1.l1sx_go; scm). 4: L1SymSplitE1.l1sx_cut_fb. 14: (L1SymSplitE1.l1sx_go; scm).
    13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm).
    10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm).
    7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
    4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_ob_vb; scm). 2: (L1SymSplitE1.l1sx_ob_pins; scm).
    1: L1SymSplitE1.l1sx_cut_sc. 18: (L1SymSplitE1.l1sx_go; scm). 17: (L1SymSplitE1.l1sx_go; scm).
    16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm). 14: (L1SymSplitE1.l1sx_go; scm).
    13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm).
    10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm).
    7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
    4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_go; scm). 2: (L1SymSplitE1.l1sx_go; scm).
    1: (L1SymSplitE1.l1sx_go; scm).
    all: try (nf; rewrite lor_shl8 by (first [apply wb_range | lia]); lia).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|].
    regs_of HR Hfr.
    let A := fresh "A" in symex_reg HR (26%bv : reg) as A; rewrite A; nf.
    rewrite lor_shl8 by (first [apply wb_range | lia]). reflexivity.
  - run_open 60%nat [true; false; false; false; false; false; false; false; false; false]
        [RVal (ELit 0); RVal (EAdd (EVar 33) (EVar 35)); RVal (ELit 0); RVal (ELit 0);
         RVal (EApp1 0 (EAdd (EVar 35) (EVar 41))); RVal (ELit 0);
         RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 1)));
         RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 2)))]
        CompressBlk6a_1.KPA
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; 0; sx; sn; 0; SP; 0; 0; 0] (ds_pending_buf s).
    6: (obF_acc; scm). 5: L1SymSplitE1.l1sx_cut_sok. 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
    8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
    5: (L1SymSplitE1.l1sx_go; scm). 4: L1SymSplitE1.l1sx_cut_fb. 14: (L1SymSplitE1.l1sx_go; scm).
    13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm).
    10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm).
    7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
    4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_ob_vb; scm). 2: (L1SymSplitE1.l1sx_ob_pins; scm).
    1: L1SymSplitE1.l1sx_cut_sc. 18: (L1SymSplitE1.l1sx_go; scm). 17: (L1SymSplitE1.l1sx_go; scm).
    16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm). 14: (L1SymSplitE1.l1sx_go; scm).
    13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm).
    10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm).
    7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
    4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_go; scm). 2: (L1SymSplitE1.l1sx_go; scm).
    1: (L1SymSplitE1.l1sx_go; scm).
    all: try (nf; rewrite lor_shl8 by (first [apply wb_range | lia]); lia).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|].
    regs_of HR Hfr.
    let A := fresh "A" in symex_reg HR (26%bv : reg) as A; rewrite A; nf.
    rewrite lor_shl8 by (first [apply wb_range | lia]). reflexivity.
Qed.

End Walk.
End FXG.
