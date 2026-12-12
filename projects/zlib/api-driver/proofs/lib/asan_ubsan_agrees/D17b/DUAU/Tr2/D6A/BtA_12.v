
























From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtSepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_11.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_BtA_12 () := KReplay.lz_vm "#%1EC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arrI!vD=Z00C<!t@Z4D17b4DUAU3Tr23D6A5BtA_12CI!u<l>BuildTreeM!uK$bt_updC;!u%h7ShadowA4shz!u}o6Segs6a8s6a_segsC9!t%Z2E18DSLayout8dsl_SIZEC>!twm!wv%3FXG4Walk3GFR!za25Logic2eq!zYu7arr_len!}{>Z02!t^83and00C56Stdlib6ZArith6BinInt1Z2le!s{@1!uAxget!t`>t!tBl9!{u+5tsizeC8!t#[PropExec4getrK!#4mC!#6&,!wR-4True01C!se@4BvWf!{n_:SymEx2Expr2zw!w-<3add!w/v4toff!s~l<DeflateState=sd_max_length!t2}extra_base!#4=_TreesRod3EXP!#61m:!s~'6a3R6a!tq_7BitsLib2BR!ton;!to'A6a@trees_rod_clearA!t}_6MemRel9!s7$_out!#<~tGB!tof6mapped!}0=sub!w6tApiF6a:BT_FRAME6a!#:<9x00I!uY[4LibA5ExecF7mstepsF00!#6Remkst!#?;t7s6a_rom!#:`wset!s~s6wrap16!#@C~GLR!#G~;4bool00!{f_9!#9p$Tac6reg_in!uB~5CLOBHK!uDA2!tO~8GFR_keep!#38e4cell!uB<3nat!#Mo-!sE71!#3t<div!sC=pow!#;'hSTP!w3~8ci_shz12!#;5f3BRH!#K/g=p_pending_buf!#6o8or!|ba!y8&;sub_franges!uzg6BR_out!u}h;dsl_scalar!#O#h:dsl_arrays!#Exu9tree_len!t{i9dsl!xu$AC!#N>7notK!#WrB!{=`<!#UO'Lib9BRT_cells!z3f5!sod!tj07dsc_off!#G3sApi6a:call_frame!#5E;>pow_pos_nonnegI!#Nc<!#S8<:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!s{;6modulo!swCdiv!sw1!#;F<list01I!sw5:ZM!s1';!tT%!wI$!#_X=!sr%0K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula08!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01!t|F6!sJF4K!uHL!tA77EnvRing5PExpr!wF8!sI22!sIE1!tbD3Op203K!vaA1!wH<8B!uJ&C!zW@CZ!sT$Checker_sound!#YH72eq!#Yb3!#D321!t:A=!t:0C!zg<4find!#Q$s3apz!|I@!xjF4!#fcj!#:o$A8amem_rng!{+F5!sJF!zZF7C!#QJe3rng!#EZ}6HRSd12!#Gr<mul!#@=[!tM$3D6U=!#;x'6u_19toff_mod4!t$s;elems_range!#_1x8sd_!t3$!u1ttsize!t&&!#G2^TreeMem6hv_get!#<:A!#6=6!#<::2!#6FC5Psatz!#8w7!sO8!tLO!#7lI5!vZg2h!#Pk<7div_mo!#^G<=mod_pos_boun!sMBneg!sM25!uA$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!wDK4!#4p=3Pol!#{b>1Z!#5W7!t685!sOK7!#6uE7!xuI!#9WE5!#GO75False00!uq,5Lists7ListDef6Forall02I!#KP^!#\A$8sidecond!#SSa!st'c_deno!#R]_!#^'+3mkEC!#Z<;app!t5i6NoVal!#6Ls3stF!u~jF0'K!xZo5!st_!#u],4e!#F~$!sto3!stp:!stp1!wLp1K!$3,?5Instr;branch_!sX$2!sXT6!uvp9!stp>!uDT1!tNp=!stp8!stp;!z$p3!stf6region!ztV3!sXT5!#_Je<cell_read_at!#ax78eq_ind_r!#\+<of_na!$/y<9mod_small!#R=5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!uv9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#\9;3nat!#{af3rdnC!}gi2ed!#hVC1!$D@:?!s<26BvBase=bytes_le_to_Z!#Xkm9!$>n$Sym6sh0_rd!#LmM3!#LFf7hv!}K$!#UD<ltb!sC<8ltb_spec!y7<8BoolSpec!#h8=4lxor!{y8!|b$nd!sB89False!sE$!#XZ|:tree_evenA!xdx<sh_apart_sub!#K#B1!#J1e9scs!#J2n=!tj%_of_rev!#cB73and!u2a!t=,7pins_ok!#iR<prod!$1q]!#>;60K!t<A1!#4hjvv!vDi8vb_go!#MZ^!#^/2;LmatchModel8pb!#_5%!{x`3DUA!{w$J6A;SymSplitF6a9symF_todo!#56f8hv!#a2q!v%0wb!#b8~!$BC,it!#Ros8stree_dl!z}j3vf!~Dj8f!z~'!#3;hrg!su$I!#HDl!#Z<f7flat_ok!#YI<snd!t6f6sok!t5@fs!$DPt:sh_top_bn!$YQr3SHB!#CEJ>Riscv!sE+8store_ok!yni>symex_!s{'!#as2Peano2l!$&B54Znat5Nat2Z6inj_le!$RI@;bv_unsigned!#H~A7!#LH%!#MZ<to_na!#><i8!|h&!}_]!#u,,6acc_in!sqg<rng_acc_litZ!#>j;:comparison!#=z=!sL/1!sLH3!sLH!$=9`!wI%F7accs!{7b!sr'8run_accs!#Gv}4btCh!z:i;entry_state!#52;6!$XR%!v=f<!~L$F!$''%!#7=d9sym!u4%!#_-q4!#;-fs!v|$00K!srm1I!vSp!#<qf3run!$o1=N00!#7?@5bv_eq!#>Jfreg!}~c!w5+_r!$m8a!#Aq,changed!stjsr_pi!$D~`!u\&5sr_i!#ATginv!w?i4s_pc!snf9mem!#TQd!vF+_log!#`/[7CatExec6wbytes!#^uRZ_to_le_!sc$!$:79x!#SF`!$G`/6BRT!#L?a!$O_&7BR_eqs!$]Tl!$yn1<!$yn$_congr!$g|yC!$g|2_wr!v:`RomRead<wr_ok_!y&&!swf:!sw%refl!zidD!#>1$_!z:0!|X`!#o#$@!s7$_out!uof!sz'!$WT,_her!$vw\7StoreOk<!tj%_grows!#pu;tra!#7+g6s!$zB$3!#;k$7tactics<f_equal_hel!$+Ci:!$dW$_sub".
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac symex_read_hook ::= bt_read_hook.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (PBL : Z) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word) (sp sa : Z).
Variable (t : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_id).
Variable (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p).
Local Abbreviation T := (S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t).
Local Abbreviation E := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.sd_elems t).
Local Abbreviation U := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.BuildTreeModel.bt_upd ds t).

Hypothesis HH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Let HLb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH F S p PBL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges F S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.call_frame F mem S PB PBL sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 511 <= sa <= sp - 480 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_rF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t <= 2904 /\ 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t <= 573 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff_tsize t.

Local Abbreviation GB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.GB S sa).
Local Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation LOC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.LOC S sa t).
Local Abbreviation L1REGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.L1REGS S sa t).
Local Abbreviation P2REGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.P2REGS S t).
Local Abbreviation stF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF t).
Local Abbreviation FB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.FB.
Local Abbreviation tsize_elems := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.elems_range t).
Local Abbreviation toff_mod4 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.toff_mod4 t).

Lemma ci_shz12 : forall m1 m X, CI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Proof using HH RNG ds mem ra. exact (BtA_1.ci_shz F mem0 mem S p PBL ds ra sp sa RNG HH). Qed.
Lemma HRSd12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using F HH HLb PBL ds mem mem0 p ra sa sp. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact (bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH)]. Qed.


Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shz12 _ _ _ HC HZ) as HSZ; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in HSZ;
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  clear Hsc Har;
  let HFf := fresh "HFf" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in let Hsp' := fresh "Hsp'" in
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in Hsp', HFf, HfS, HfP;
  let APS := fresh "AP_SP" in assert (APS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz S 5968 PB PBL) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz; lia);
  let APF := fresh "AP_FS" in assert (APF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz (sp - 4608) 4608 S 5968) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz; lia);
  let APP := fresh "AP_FP" in assert (APP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz (sp - 4608) 4608 PB PBL) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz; lia);
  clear HD HfS HfP;
  let BS := fresh "BS" in
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in X; lia);
  let BF := fresh "BF" in
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47) by (pose proof HAF as X; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in X; lia);
  let HAS5 := fresh "HAS5" in assert (HAS5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968) by exact HAS;
  let HAS5' := fresh "HAS5'" in assert (HAS5' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968) by exact HAS;
  let HAF5 := fresh "HAF5" in assert (HAF5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (sp - 4608) 4608) by exact HAF;
  let HRS5 := fresh "HRS5" in assert (HRS5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968) by exact HRS;
  let HRF5 := fresh "HRF5" in assert (HRF5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 4608) 4608) by exact HRF;
  let HRSd := fresh "HRSd" in pose proof HRSd12 as HRSd;
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa'.

Local Ltac run C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.


Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => bt_side_closer
  end.
Local Ltac k_zb v := lazymatch v with ?u + _ => k_zb u | ?u - _ => k_zb u | _ => v end.
Local Ltac k_one := first [ (vm_compute; discriminate) | lia ].
Local Ltac k_acc :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?A, _) =>
      lazymatch A with
      | ?X / 2 ^ 3 + _ =>
          let bX := k_zb X in
          match goal with
          | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R (?P / 2 ^ 3 + _) ((?P + ?L - 1) / 2 ^ 3 - ?P / 2 ^ 3 + 1) |- _ =>
              let bP := k_zb P in constr_eq bP bX;
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | k_one | ];
              let HX := fresh "HX" in assert (HX : P <= X /\ X < P + L) by (split; lia);
              clear - HX; Z.div_mod_to_equations; lia
          end
      | _ =>
          let bA := k_zb A in
          match goal with
          | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R ?lo _ |- _ =>
              let bl := k_zb lo in constr_eq bl bA;
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | k_one | split; lia]
          end
      end
  end.
Local Ltac k_mod8 :=
  first [ assumption
        | lazymatch goal with |- ?b mod 8 = 0 =>
            match goal with H : b mod 32 = 0 |- _ => clear - H; Z.div_mod_to_equations; lia end end ].
Local Ltac k_sep_shsh :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + ?c1 <= ?b / 2 ^ 3 + _ \/ ?b / 2 ^ 3 + ?c3 <= ?x / 2 ^ 3 + ?c2 =>
      let bx := k_zb x in
      match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz ?a _ ?b' _ |- _ =>
        constr_eq b' b; let ba := k_zb a in constr_eq ba bx;
        let HH := fresh "HH" in
        assert (HH : x / 2 ^ 3 + c1 <= b / 2 ^ 3 + c2 \/ b / 2 ^ 3 + c3 <= x / 2 ^ 3 + c2)
          by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.shsh_sep _ _ _ _ _ _ _ _ H);
              [slin | k_mod8 | slin | reflexivity | reflexivity]);
        clear - HH; lia
      end
  end.
Local Ltac k_sep := first [ sep_fast | k_sep_shsh ].
Local Ltac k_kit :=
  lazymatch goal with
  | |- _ \/ _ => k_sep
  | |- forall _, _ => intros; bt_nf; first [apply pb_range | apply hv_range | apply wb_range]
  | |- 0 <= _ / 2 ^ 3 + _ /\ _ => sh_top
  | |- (_ /\ _) /\ _ /\ _ => split; [split; blia | split; [lia | sto_fast]]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ _ => cbv beta iota; symex_cbn; bt_nf; bt_vfix; k_acc
  end.
Local Ltac go_k := solve [unfold SymSplitF6a.symF_todo; k_kit].
Local Ltac go_o := SymSplitF6a.symF_go; scm.
Local Ltac bt_run_open C vb fuel dirs rds pins pv stf RNG :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    SymSplitF6a.symF_open s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals stf F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_open C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run_open C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.


Local Ltac is_keepZ T :=
  lazymatch T with
  | ?A /\ ?B => is_keepZ A; is_keepZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz _ _ _ _ => idtac
  end.
Local Ltac keepZ :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_keepZ T then fail else clear H
         end.

Local Ltac is_keepZr T :=
  lazymatch T with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ => idtac
  | _ => is_keepZ T
  end.
Local Ltac keepZr :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_keepZr T then fail else clear H
         end.


Local Ltac bt_acc_hook_k :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?A, _) =>
      keepZr;
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG _ _ |- _ =>
            eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
            [reflexivity | lia
            | repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end; Z.div_mod_to_equations; lia ] end
      | _ => match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG _ _ |- _ =>
               eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
               [reflexivity | lia | lia] end
      end
  end.
Local Ltac bt_acc_hook_kf := first [ bt_acc_hook_k | bt_acc_hook ].
Local Ltac symexF_acc_hook0 ::= bt_acc_hook_kf.




Local Ltac bt2_zbase v := lazymatch v with ?u + _ => bt2_zbase u | ?u - _ => bt2_zbase u | _ => v end.
Local Ltac is_keepZr3 T :=
  lazymatch T with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ => idtac
  | _ => is_keepZ T
  end.
Local Ltac keepZr3 :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_keepZr3 T then fail else clear H
         end.
Local Ltac bt2_div := repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end; Z.div_mod_to_equations; lia.
Local Ltac bt_acc_hook_k3 :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?A, _) =>
      keepZr3;
      lazymatch A with
      | context [?X / 2 ^ 3] =>
          first [ match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (?Y / 2 ^ 3 + _) _ |- _ =>
                    lazymatch X with context [Y] =>
                      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
                      [reflexivity | lia | bt2_div] end end
                | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG _ _ |- _ =>
                    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
                    [reflexivity | lia | bt2_div] end ]
      | _ =>
          let bA := bt2_zbase A in
          first [ match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ?lo _ |- _ =>
                    let bl := bt2_zbase lo in constr_eq bl bA;
                    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
                    [reflexivity | lia | lia] end
                | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG _ _ |- _ =>
                    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
                    [reflexivity | lia | lia] end ]
      end
  end.
Local Ltac bt_acc_hook_k3f := first [ bt_acc_hook_k3 | bt_acc_hook_kf ].
Local Ltac symexF_acc_hook0 ::= bt_acc_hook_k3f.


Lemma tree_evenA : forall x, 0 <= x -> (S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t + x * 2 ^ 2) mod 2 ^ 1 = 0.
Proof using F HH HS8 PBL RNG ds mem mem0 p ra sa sp.
  intros x Hx. pose proof HS8 as H8. pose proof toff_mod4 as H4.
  change (2 ^ 2) with 4. change (2 ^ 1) with 2. clear - H8 H4 Hx. Z.div_mod_to_equations. lia.
Qed.

Local Abbreviation ML := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.sd_max_length t).
Local Abbreviation BASE := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.sd_extra_base t).
Local Abbreviation xbits := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GenBitlenModel.xbits t).


Local Ltac nf_in H :=
  let T := type of H in let T' := eval cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF] in T in symex_recast H T'.


Local Ltac vclose :=
  lazymatch goal with
  | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _ |- _ => fail
  | |- _ => bt_nf; bt_vfix; rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia; rewrite ?Z.mod_small by lia;
            first [ bt_apz_lia | sh_sep | split; bt_div_lia0 | symexF_acc_hook0 ]
  end.



Local Ltac ubs V :=
  lazymatch goal with
  | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _ |- _ => fail
  | |- _ => cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; rewrite ?V;
            repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
            first [ lia | cbn; lia | cbn; discriminate ]
  end.



Definition GFR (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 344) 8 ((S + 5304) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 328) 8 (2 ^ 64 - 1 - (S + 3008))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 288) 8 (S + 5912)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 336) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t).

Lemma GFR_keep : forall m1 m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GB m1 m -> GFR m1 -> GFR m.
Proof using F HH PBL RNG ds mem mem0 p ra sp.
  intros m1 m HAG (C344 & C328 & C288 & C336). unfold GFR.
  split; [|split; [|split]];
    (eapply BtA_1.spill_keep with (1 := HH); [exact HAG | lia | lia | eassumption]).
Qed.





Definition LOCH (m : word -> option byte) (Fv FBa mc : Z) : Prop :=
  GFR m
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 176) 8 Fv /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 184) 8 (FBa / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 240) 8 FBa /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 256) 8 0
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 272) 8 (2 ^ 64 - 1 - T) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 312) 8 (S + 5304)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 368) 8 FBa /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 280) 8 ((S + 2976) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 304) 8 T /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 160) 8 (FBa + 32)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 168) 8 mc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 208) 8 (S + 2976)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_11.LOCZ S sa m.

Lemma g_joinA : forall m m' Fv FBa mc,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_10.LOCG S sa t m Fv FBa mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_11.ZW S sa) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_11.LOCZ S sa m' ->
  LOCH m' Fv FBa mc.
Proof using F HH Hcf Hsa PBL RNG ds mem mem0 p ra sp.
  intros m m' Fv FBa mc HG HAG HZ.
  unfold BtA_10.LOCG, BtA_2.LOC2, BtA_3.LOC3, BtA_5.LOCM, BtA_10.LOCP in HG.
  destruct HG as (C176 & C184 & _ & _ & _ & C240 & _ & C256 & _ & C272 & C312 & _ & C344 & C368 & C336 & C280
                  & (C304 & C288) & (_ & C160 & _) & (C328 & _) & (C168 & C208)).
  pose proof Hcf as (Hsp' & _ & _ & HfS & _). pose proof Hsa as Hsa'.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in Hsp', HfS.
  unfold LOCH, GFR.
  repeat match goal with |- _ /\ _ => split end; try exact HZ.
  all: (eapply (cell_agree_out s6a_segs (BtA_11.ZW S sa)) with (1 := HAG); [| lia | cbn; lia | eassumption];
        intros x Hx H; unfold BtA_11.ZW in H; cbn in H; lia).
Qed.


Lemma LOCH_keep : forall m1 m Fv FBa mc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GB m1 m -> LOCH m1 Fv FBa mc -> LOCH m Fv FBa mc.
Proof using F HH PBL RNG ds mem mem0 p ra sp.
  intros m1 m Fv FBa mc HAG HL. unfold LOCH, GFR, BtA_11.LOCZ in HL |- *.
  destruct HL as (HG & HL).
  repeat match goal with H : cell _ _ _ _ _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end.
  1-10: (eapply BtA_1.spill_keep with (1 := HH); [exact HAG | lia | lia | eassumption]).
  all: (eapply BtA_1.spill_keep with (1 := HH); [exact HAG | lia | lia | eassumption]).
Qed.

Lemma ml_rangeA : 7 <= ML <= 15.
Proof using. clear - t. destruct t; cbn; unfold MAX_BITS, MAX_BL_BITS; lia. Qed.
Lemma base_rangeA : 0 <= BASE < 300 /\ BASE < E.
Proof using S sa. pose proof elems_range. destruct t; cbn in *; unfold LITERALS, L_CODES, LENGTH_CODES in *; lia. Qed.
Lemma xbits_rangeA : forall n, 0 <= xbits n < 16.
Proof using S sa.
  intros n. unfold GenBitlenModel.xbits. destruct (BASE <=? n); [|lia].
  pose proof (extra_lbits_bound (n - BASE)). pose proof (extra_dbits_bound (n - BASE)).
  pose proof (extra_blbits_bound (n - BASE)).
  destruct t; cbn [sd_extra_bits]; lia.
Qed.




Definition GBASE (R : bvmap 5 word) (MC : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 573 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 573 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor (S + 2976) (-1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor T (-1))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5920) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 3008) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ML
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw MC /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2976) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw BASE /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.EXP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa.

Definition GLR (R : bvmap 5 word) (MC h ovf : Z) : Prop :=
  GBASE R MC /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (573 - h) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (4 * h) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ovf.

Local Ltac gregs HR Hfr := unfold GLR, GBASE; bt_regs_of HR Hfr.


Definition GHD : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1034)).
Definition btCh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [GHD] [].

Definition VBh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 2 ^ 63); (36%nat, 2 ^ 64)].
Definition PPh : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5304)); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3008)); (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33);
   (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2976)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35)].



Definition HRD : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5304)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5912))].
Definition CLOBH : list reg := [1; 6; 7; 10; 11; 13; 15; 26; 28; 31]%bv.

Lemma hA : forall regs m1 m FC DL HP HL HM DP BC OL SL MC,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> GFR m1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len HP = 573 -> 1 <= HM <= 571 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get HP HM < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5304) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 3008) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2976) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ML -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw MC -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw BASE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.EXP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0xf40)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1034)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U FC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set DL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get HP HM) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 0)) HP HL HM DP BC OL SL MC)
    /\ GLR R MC (HM + 1) 0
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBH = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HH HLb HRF HRS HS8 Hcf Hsa Htt mem ra.
  ltac2:(KReplay.run1z (kr_t_BtA_12 ()) [] "#8'qp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1CQ!s%$g005BS1DQ1D!s7%Q!s2&Dg005`S1Ep,1Fp,4mem0p,1Sp,1pp,3PBLp,2spp,2saf;f:g0074S1Fp,2dsp,1tf9f8f7f6f5f4f3f2f1f0O<O:g008SS1Gg009gS1Hf<p,1Sg00;BS1IO4g00<PS1Jf=O1g00=oS1K!t]%>IQ1Df:O2g00?aS1LQ11!vH$1!s%-!vH$M!us%N!s,%O!s,%PO3g00@?S1Qg00@ZS1RQ1L!w-$f9O2Q1Rf9Q!s{&!s~%!sf$!sc%SO2O2Q1QQ1Rg00A6S1Tg00ATS1UQ1Df<f:O3S1V!tj$BlS1WQ1Vg00CHS1Xp,1tO1!sg%K!wq%DaS1YfBg00EhS1ZQ15!tH-1!xj+[O1S1\O1S1]g00FKS1^g00FgS1_!sY$]O2dO3!tC$GJS1`g00HTS1ap,1S!sw$!yc+1!uM-1!s;'!zE$bO1S1c!t>%d!s,%eO1S1f!us,gO2S1hO1S1iO3!u:%Q1YfCQ!u0,cO1S1jQ1^Q!ti&j!ti&Q1`Q!t_7!th5!t\$kO1S1lO1S1m!tL'n!tW,oO2S1pO1S1q!tW/D!tW-!s~/!vd&rO1S1sO1S1tO1S1u!tt-u!tt4g00I1S1v!w{'S1wO1S1x!t>/EQ!wy0!v`$yO1S1z!t%-z!uwH!wR%!ug${!t|%|!ue'O1S1}O2S1~O1S20!tO/FQ!yJ3rO1S2!s[%22!tT,22!tT/!wF8!s%>1!s%F\O1S23O1S24!u'&25!u8,!s$CS26!s,%7O1S28!uZ/G!uZ1!sG$9O1S2:!uU-:!uU,p,2saO1!si/H!y-1[O1S2;O1S2<!si-<!si,g00JI!xg&1S2=!sr/I!t]1sO1S2>O1S2?!sr-?!sr,f=!tZ1J!sf-4O1S2@!s^-@!tR0Km!tR,A!sj/K!sj-!tO$B!sj-B!sj0MQg00NZS2C!sr$2O1S2DO3f?Q!#7xHKfJQ!#7s-IfHfGfFfEfDfCfBfAf@O<O:Q1Qg00P4S2EQ1H!~@=!yf:2>!x}3FO!y:6G!zy=1Q2FO1S2H!s\5I!t]<!sT7J!v4<fK!v$0J!v&5O<O;!v$%Q;S2KfKO1!s5%RcS2Lg00T!sy&2saO2S2MfLfKO3g00UDS2NfKg00VNS2O!wG$g00VkS2PO2S2QQ2PO3O2O2g00XMS2RQ1>Q1>Q2RQ1B!s%$Qg00XgS2SQ1Hp,3RNGg00Z5S2Tp,2fxfP!yK$<!v'-1!wY'1!vs:!sA+kO1S2U!v?%V!vJ,W!v]3!s=%XQ1^O3S2YfNg00[<S2ZO5Q!tV'1!tV4!t;2!wa%!t&:[!t&&\f0Q2ZO5S2]O4Q1Q!{5JOf0!x30Mg00\VS2^Q1DfLQ!#=[$KfI!w[$]nS2_Q1TO1O4fK!x_1!{[,_ES2`f1fDQ1af!z&%3O1O2Q1TO4Q16Q15O1S2aQ1Kg00`dS2bg00aDS2cf0g00bQS2d!xF$d2S2eO3S2f!~I,3f1O2S2gQ1YfRf1O2O3!#CK$i201rpB1120O2O2O2i212m'pB0121O2i221R!s3$2O2f0Q!}N%2GQ2IQ!{J?M!v=0L!um3fC!{J&Q2KfN!{E$Q2LQ2MfOfNO3Q2NfNQ!zl-!sP&O!sP/PfO!sP%O!sP,Q!{77Q!{2-!yU+TQ2YfR!xj$Q!xjQS!xj2QQ!xe%P!xe&OfMO3Q!x`,OfNfM!uy,!x`&Q!x[$HQ1afM!x[32aQ!x&+!wy%V!wy/!wt/!wn'!wi/KfQ!vF/SfR!vF%R!vF-!sD+TfS!sD%S!sD'!vbMXQ2YfV!vbWW!vb2U!vb&T!vb&SfQ!vb0SfRfQfP!vj'!vb0LQ1afQ!vbEZ!vbO!v:$VfU!v:%V!v:'g00dRfXfWf1fJO4Q1JfW!#7C&f6S2hQ1HfXQ1a!u]$!#4J01Q1y!#41-iO2S2jg00g>S2kQ!s%7g00g]S2l!sW%mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sQ1ag00h<S2tQ1hg00hYS2u!tR'!#F:$2v!#?W&!s6&wO2S2xO2S2yQ27O2S2zO5!vy$!uA<d!u7'{O2S2|Q2sQ2O!s%$uQ!t-&;O1S2}O2S2~!w^,S30Q1pO2S31!t1C!s%'29O1S32!vR+33O1S34O2S35Q!uh$!#K`:!s2%{O1S36O!#8J037O2S38O5!tOD!wu-O2S39Q2sg00i6Q!#A<&S3:O5O2!#3~N]Q2Yf[!|BW\!|B2Z!|B&Y!|B&XfV!|B0XfWfVfUfT!|L%!|B0QQ1afV!|BE_!|BO!vl$ZQ2j!y%$!y^0[Q!y?%!xi1[Q!x5%!wS-[Q!w,$Q!vw+!sS+\!si8\!si5\!si0!w`MaQ2Yf_!w`W`!w`2^!w`&]!w`&\fZ!w`0\f[fZfY!wh'!w`0UQ1afZ!w`Ec!w`T^!v_8_!v_5_!v_1!sQ+`!sQ5`!sQ-!w0MeQ2Yfc!w0Wd!w02b!w0&a!w0&`f^!w00`f_f^f]!w8'!w00YQ1af^!w0Eg!w0Tb!vG5c!vG-g00j?fefd!uA0cfbfa!u#1O<fYfXO5Q1GQ1Hfd!#5C$I!vO%!#BhJe!t40d!t65!#Bh,e!#>v-ffe!#;D$e!#Bh/!xTLjQ2Yfh!xTWi!xT2g!xT&f!xT&efc!xT0e!uM1!xT0^Q1afc!xTEl!xTLZ!wALg!u<0f!tv3f]!wA-h!wA/ifh!wA%h!#G'5i!sP/jfi!sP%i!#G'VnQ2Yfl!wiWm!wi2k!wi&j!wi&ifg!wi0ifhfg!uy,!wi0bQ1afg!wiEp!#G'Pk!vF/mfl!vF%l!#G'6nfm!sD%m!#G'TrQ2Yfp!vbWq!vb2o!vb&n!vb&mfk!vb0mflfkfj!vj'!vb0fQ1afk!vbEt!#G'Spfo!v:%p!v:'p,3HLbg00kc!u]%!uV/!uw&QQ1RQ1Tp,1SO2S3;!s5$!#C4%IO2S3<!#D]+24O1S3=O2S3>O2O2S3?!sj/g00lkS3@p,1p!uQ%RQ1aQ!s7'!tE&2S3AQ!sf'!#Wm%n>S3CQ1RQ3<Q!sf13A!th%O2S3D!sS&XS3!w}$!#E+1c!#D,$!s5$8O1S3FO3Q1QQ!sS8!#E\036O1S3G!#EL$!#[j+2Q2v!sjA1Q!sU01L!#c6$3IO3!sZ'!uu23!x4%S3JO2S3KO2S3L!{&MwQ2Yfu!{&Wv!{&2t!{&&s!{&&rfp!{&0rfqfpfofn!{4%!{&0kQ1afp!{&Ey!{&N3?Q3L!w1$BQ3K!v0M{Q2Yfy!v0Wz!v02x!v0&w!v0&vft!v00vfuftfs!v8'!v00oQ1aft!v0E}!v0O!v#$1QQ3DQ3J!v0Lp+01@Q2Yf}!v3W~!v32|!v3&{!v3&zfx!v30zfyfxfw!v;'!v30sQ1afx!v3Dp+01B!v6ODQ3Jg00og!#=sH~!uG0}f|f{!u,1O<S3MfFO<Q1Qg0112S3N!t%/f~!sx'Q3MO8!sL%2CS3OQ1H!sC%Q3M!w+$g013SS3PQ3M!#Vl%150S3Q!sO'p!sO'Q2L!u$-f~!#3m$2N!su&1I!s7,!#3H3Q1=g016?S3R!vf$A!sl'0O1g016XS3SQ1@O1S3TO3O1S3UQ!sQ++01Af1O1Q!sB%!#b:&31x!w=$!#4M%!s$'!z=$!v'0!yu$!v-+!vx/~!vz5O<S3V!vP$Q!vK$!sc+Q3V!u}%3PQ3V!#>>$!vD$!sH'p!sH+!vG0!sE$!v9'!st,!vM,!{d%!vP6Q!u{2B!u{4!uv5!}&PEQ2!{1$C!},Vp+01D!}01!tr$!}3%!wz$!}6%!uU$f}!}9/!s9%!wC0!}<0xQ1af}!}<HG!}<O!y+4B!y+7!u2$!tq6fwO<!y/2C!x9%!uy2!sg;O<S3W!yZ,W!yZ2C!yZ%W!yZ:C!yF/C!yZ6C!yZGE!yZG!uY/D!uY7C!u^>O<S3X!u\,X!u\2D!u\%X!u\:D!uH/D!u\6D!u\GF!u\D!|6PI!|6&G!|6ZH!|65F!|6,E!|6,!s'$B!|93!s<$!w99!|E0|Q1!t=$B!|HHK!|HO!x|'F!x|7E!tsBf{O<!y#+!u~3!sgGO<S3Y!y^2G!y^%Y!y^:G!yJ/G!y^6G!y^GI!y^E!uL8G!uQJO<S3Z!uO2H!uO%Z!uO:H!u;/H!uO6H!uOGJ!uOB!|,PM!|,&K!|,ZL!|,5J!|,,I!|,,!zA%!|,3!x}&!w8@!|6/!s7$!|9&F!|9HO!|9O!x{4I!tsKp+01@O<!x~2K!#:>6J!t#P!}5'!yc4K!yO/K!yc6K!ycGM!ycC!uE/L!uE7K!uJP!uE<L!u1/L!uE6L!uEGN!uE@!|$PQ!|$&O!|$ZP!|$5N!|$,M!|$,Lp+01J!|$3!s<$!vzB!|$3E!|$&J!|$HS!|$O!xq'N!xq7M!u#Kp+01D!xq<O!x]/O!xq6O!xqGQ!xqA!tG7P!t3/P!tG6P!tGGR!tG>!z8PU!z8&S!z8ZT!z85R!z8,Q!z8,Pp+01N!z83!s<$O!sA$p!xK;!z83I!z8&N!z8HW!#bKO!ws2R!w_/S!ws6S!wsGU!ws?!sq+T!t,6T!t,GV!t,<!xxPY!xx&W!xxZX!xx5V!xx,U!xx,T!vx'!xx0!s<$S!sA$p+01Qp!y46!xx3M!xx&R!xxH[!xxO!t?$V!wY6W!wYGY!wY=!so+X!soGZ!so:!xHP]!xH&[!xHZ\!xH5Z!xH,Y!xH,X!vS$!xH3!s<$W!vn%+01Up!x\6!xH3Q!xH&V!xHH_!xHTZ!wCG]!wC:g017:!#`/G!vR0\p+01[!tL$p+0!u0%!v:BfcOG!#_Q$8MS3[!#;^%\Q1wQ3IQ2mQ!$Y?&!wJ,[O2S3\O7Q1QQ!sX/aQ1wQ2vO2S3]!sc<ZO2S3^!sc5p!sX$oQ1P!sR,YO2S3_!t76!|C%!$H$-!$Y,+3`O2S3a!xD'Q2kQ2lO1!t#0VO2S3b!t#5~Q2v!u,$LQ19O1S3c!sZ,UO2!sW%2h!tX@2Q1e!$5g0dQ2op+01X!$,g,!sf&h!sA&W!sA438Q2sp+01T!s\5!$W}:!#q:$!v$,eO2S3f!sn&S!$''&!wt,!$Yp%19V!wl%O2Q3FO2S3g!te&R!$3d$!s$1!vS0]!y??\!vQ'!sU-!y15!ya4]!x|0!yC4]Q!xLBW!tE6!xI+3cQ!xh'!v++]Q!wj+Y!w42]!wj,!x,3]!wj,U!sA5f!x,-!s>/!vy'S!vy5!#6pOb!#6p%`!#6pYa!#6p4_!#6p+^!vl,]p!~Q$!#6p1!s<$!#3uA!#6p2V!#6p%[!#6pGd!#IFN!xW'_!zM?^O2S3h!y12`!zP7!sK5!#4N7]O2S3i!sw5!z]8!{-4`!zS1_!zS2`!zS,\!yu2`!zS,[!sA4!zS+X!sA5!zS'W!zS/`!zS,V!zS6!u%/aQ!#8$=_O2S3j!u[2a!~&1!vw3a!vK;\!sn5!vK/^!vK2a!vK,]!um2a!vK,!vf3a!vK,Y!sA5f!vf-!s>/g!#7Z+!}v^f!}v&d!}vZe!}v5c!}v,b!w],!sT$_!}v3!s<$`!sA$p+01^p!~26!}v3Z!}v&_!}vHh!}vWc!yw?aO2S3k!y/2d!yw1!sE5!yw:h!sn5!yw/i!yw2d!yw,`!yA2d!yw,_!sA4!yw+\!sA5!yw'[!yw/d!yw,Z!yw4!u#/e!#4B8bO2S3l!uS2e!u|;!}e3e!u|1h!u|2e!u|,a!uF2e!u|,!v?3e!u|,]!sA5f!v?-!s>/g!#58+!|s\j!|s&h!|sZi!|s5g!|s,f!w<,ep+01c!|s3!s<$d!sA$p+01bp!}/6!|s3^!|s&c!|sHl!|sWg!yP9d!#Am3h!yM;!yv3h!yM1k!yM2h!yM,d!xo2h!yM,c!sA4!yM+`!sA5!yM'_!yM/h!yM,^!yM2!t}/i!#DpBc!v%4i!uX1l!uX2i!uX,e!tz2i!uX,!us3i!uX,a!sA5f!us-!s>/g!#3s+!{}Zn!{}&l!{}Zm!{}5k!{},j!vf,ip+01g!{}3!s<$h!sA$p+01fp!|96!{}3b!{}&g!{}G20!{}Wk!y+CeO2S3m!y/2l!y/1m!y/2l!y/,h!xQ2l!y/,g!sA4!y/+d!sA5!y/'c!y//l!y/,b!y/0!t{/m!t{0!uO+f!#R93m!u,,i!tO2m!u,,!uH3m!u,,e!sA5f!uH-!s>/g!~^,!{4W22!{4%20!{4Y21!{45o!{4,n!vE,mp+01k!{43!s<$l!sA$p+01jp!{H6!{43f!{4&k!{4H4!{4Wo!xY9h!xY320!xY,l!w{120!xY,k!sA4!xY+h!sA5!xY'g!xY-20!xY,f!xY-!sa/1!tZ,m!s|21!tZ,!tu31!tZ,i!sA5f!tu-!s>/g!}2,!z3V6!z3&4!z3Z5!z3423!z3+22!ww+2!yF$o!z32!s<$20!sA$p+01np!zG6!z33j!z3&o!z3H8!#cwN!vu'3!x-,o!wP24!x-,!sA5!x-+l!sA5!x-'k!x-/4!x-,j!x-+!s_/5!t=+20!sz25!t=,m!sA5f!tX-!s>/g!{o,!yCT:!yC&8!yCZ9!yC57!yC,6!yC,5!wK$!yC3!s<$!s0$3p+022p!yW6!yC3n!yC%23!yCH<!yCW7!wi,2!wN28!wi+!x+48!wi,o!wi/8!wi,nO5!x~49!sx,1!sx29!sx+!t;$!s>/g!zp,!xaR>!xa&<!xaZ=!xa5;!xa,:!xa,9p+027!xa3!s<$8!sA$p+026p!xu6!xa222!xa&7!xaH@!xaW;!wL,3!wL2<!wL,3!wL/<!wL+22O5!xD2=!s[,4!s[/=!s[,!ss$!x#NB!x#&@!x#ZA!x#5?!x#,>!x#,=!v/$!x#3!s<$<!sA$p+02:p!x;6!x#36!x#&;!x#HD!x#W?!w/,6!w//@!w/,6O5p,3Hcfg01:g!vL%3memp,!$$Q3!vP$Q2P!#?p$1QQ1RQ2P!s<$O2Q1R!sF%3>O2S3nO2S3oQ1!$a<'!$e4%S3p!uz$N!t4%!s=,q!sR$!$cV&2Q!sx,p!$cR'r!sG'A!sG0!tu+!sL%sO2S3tO2S3uO2S3v!y^PG!y^&E!y^ZF!y^5D!y^,C!y^,B!wN$!y^3!s<$A!sA$!x-$p+02>p!yw1!y^3;!y^&@!y^HI!#ElNoQ3v!w^$pQ3u!vfPK!vf&I!vfZJ!vf5H!vf,G!vf,Fp+02D!vf3!s<$E!sA$p+02Cp!vz6!vf3?!vf&D!vfHM!vfO!v]$1QQ3qQ3t!vfPO!vf&M!vfZN!vf5L!vf,K!vf,Jp+02H!vf3!s<$I!sA$p+02Gp!vz6!vf3C!vf&H!vfHQ!vfO!v]$1QQ3rQ3s!vfPS!vf&Q!vfZR!vf5P!vf,O!vf,Np+02L!vf3!s<$M!sA$p+02Kp!vz6!vf3G!vf&L!vfHU!vfOrQ3sg01<HS3wQ2vQ!$tM$xQ1WQ1T!$+:%y!$tN$!sB$!s?&3>O2!t/+000S3z!sK&!sY%{g01=0S3|g01=LS3}!t&%f1O3pB0000i242Ha!tX$4S3~Q3{Q3|!t6'!t'/124S40Q!tl%2wO2S41Q!ta+2w!ta+2xO2S4!td143!t#&!tO%2w!tO,!tI&44!tI0!sk%5!tL16g01>0S47!#;P$FO2S48Q!$x:%T!s7$!$wh&1>aS49!sN-:!vF24;g01?AS4<Q1h!t=&=!so&1hO2S4>Q45!t\'y!sd3?Q47!zH$!xx$:O1S4@O2S4A!sX%!sA$O2S4B!sh&!sD%C!s4'9!sb%!s<%D!t'3E!w+'}O2S4F!w+-}!w+,~!s\3G!w%1}!w%5H!w%1~!xL3I!%ir,1@2S4Jg01@RS4KO1g01A>S4LQ!s3'^S4M!sP%B<S4NQ1Df2O2S4Of1Q!s5%3O2S4PO4S4Qg01BZS4RQ1D!sd$C8S4Sg01C\S4T!s;'DGS4Ug01DfS4VQ4Vg01EFS4Wg01EfS4XQ!sQ&Q4UQ!sG$Q!sB$FJS4Y!sB;nS4Z!tt%GYS4[!s1%H<S4\!u_$!tq$]g01H_S4^!s9$!$|F4|!$2&/4_O2S4`O3S4ag01IBS4bQ!su&!%F5%2S4cO4g01IiS4dO7Q!tn9Q!ti$Q!td$Q4c!sk'1!sk+eO3S4fQ4bQ4]O4Q4dO7O7S4gQ3SQ4VO1Q4gO8g01JI!t,,WO2S4hg01Jkf0f2g01K]S4iQ2bg01L7S4jO2S4kQ1K!s9&Wf0f2O2Q4jO3dg01M!%oh$Tf1O3O4S4li254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!z3$8i294__x!#5A$9i2:4__x3!s4$:!z++!#Dr%1af0Q!v}%mf1!~&&af1!yn%nf0O2O2!sR,1!sR&o!u5$!s:%2!z3%!%1/$!{D/8!s+$9!s+$:f0!#9F$!#Gs,!$<r$OO4i2;7__arith!uF$;i2<8__sat345!s8$<i2=!s8'6!s8$=i2>!s8'7!s8$>i2?!s8'8!s8$?i2@!s8'9!s8$@i2A!s8&50!s8$Ai2B!s8'1!s8$Bi2C!s8'2!s8$Ci2D!s8'3!s8$Dg01MbS4qp,1SQ4_!$@|24S4reQ4rQ3xQ3zQ3~Q40Q41Q43Q44Q46Q48Q4;Q4=Q4?Q4AQ4EQ4FQ4GQ4HQ!~q+4J!~W$Q!~_&Q!~Z$Q4Of1g01O7S4s!z>$O4S4tQ!~F&Q4S!{]9!~$8!|3K!}0$uQ4bg01OUS4v!s?$]Q!}u833!}p/wO2S4xO3S4y!|]&S4z!tFB]!}5$c!sV+{O7!}5,!u?]yQ!tW%|!t,2}Q4zO7O8Q4hQ4l!}%%!|u%!|l%!|d%!|\%!|K04oQ2Of0Q!u[%~!{x$f0f1O2S50!|E-Q2Of1!sL%5!s-'2!|p$53!|S'!|g%54Q5!|U:f!#Bw%2spf<O!zE%;!|'%!{w%!{k%!{_%!{S%!{G%!{;%!{/%!z{%Q4qQ!%fv%!t\&5Q4w!{1&O4S56eQ56!zz`!z}7Q!zcx!#7R$!ys+57Q!yFH}Q57!xcK!#6984nQ!xb$!xY'!x:%4p!x0<!#5_;!xA%4!xAc!x4$!#48458eQ58p,3HASg01P8S5!#C'$1IO2!xSB!#AJ$1LQ1mO1S5:O2S5;!#AR+5:!#AR+uQ2v!s7$S5<!#A]15=!#A]/5:!#A]35>!#A]/!sh0!sF$?!z-;p-0!s%%!z18NQ1D!}F%@!z;Yg01QPS5A!sB:R4S5B!sB7f3O6S5C!zzBa!zz$^Q1D!%_>$5D!#?Y'Q!tB9Q!t=:4O6S5E!t=Fg01RXS5F!s7$!tH%vO2S5GQ10!xT$O3S5H!|\+I!tZ$!|[+!vY9!ty:!t[A!#91$TO2S5J!#BM/S5K!u\;5O6S5L!t_-!vC;KQ5IO7S5MO8!~ACi2E4__p!#Ar$Ei2F4__p!#Ar$Fi2G4__p!#Ar$G!z%03CQ1Qf1!~Q$m!x+$O2Q1Qf2!s8&5<O2S5N!s=&!{>%!zH%Of4!s:/2O2S5PQ1RQ54!s\&Q!|N1!#3J,E!s+$F!s+$Gf0!#93$!#7_&2S5R!#bV$5S!s@$!%uK4!s%A1!s%R!sk8;O1O1S5T!#>C,5U!#ID-!s$WS5V!#d-$Q3;p,1Sf<p+01]O6!#62^i2H!#C\&!#6z$Hi2I!s8'!y@%Ii2J1X!s1$JQ1Q!#RV%5R!wo&WO2p,3HAFQ59!#fB%!#6PB5;Q5=Q5>Q!#5%Y!#4wZ!|9<!#4RB|Q4bQ!#4GFE!soH!#3a&!#3^{x!#3S/Q!#35F!sw@!#4L%!#?G&!#F9F!u[/8!#?IGE!#3v$!#3n@1aQ4~!#C7%X!#3y25X!zR$!#3v,4wf1O2!#3s/Q2Of2!sh$O2S5YQ1Rf2!{1&Z!#3zK3n!t>$VQ55!#[B&!s1$S5[!#@Y%fN!}Oa!}C%!}7%!}2,5[!#oP'!u%%\!}4&SQ!#@_%!#5Z$]!s;']!}R,55!ul$p,3HRSg01S;S5^!#dM$!s`'3!sC$FQ!s>'!sZ&3g01TC!s<,1aQ2t!sZ$2xO2S5_!#=P%`!#I^$Q2tQ2OQ5!$p@,S5a!sR&bQ5_O2!s@/c!tE%S8Q1K!yV$:Q1T!s:%tt!w}'!$e6021O1S5d!#5p+eQ!&>7,5f!s\'a!s=+g01UeS5gQ3IQ!&C_0!%ui3!&0?+!t&%hO2S5i!tW-3O1!sj-S5j!s?$!$Qc'PO2S5kO2S5lO2S5mO2g01VB!sE'!uZ%9!th+Q3IO2S5n!uk$g01W\!sP'!t?+1Q29O1!u;$Y8S5o!tI'!zB$!s4&!sO$O!uK%g01ZW!t>0!tl,aQ5gQ2vQ!sl/!wR'!w;%sa!tI$!tv%D!te$S5p!t]&!#MI&1LQ25O1S5qO2!#bS&5r!z[&a!sM/!#;b2\O1S5sO1S5t!w&,u!}D%v!u4&\3p+02`p+02^!#HT&!#9H,!#96/!#90$7!vn3w!}L&!y-,!s7&3I!}h,nO2S5x!#Hv0y!#4%'!s%2Q!#Lj'1!#c4+]>S5zQ4Kg01]^S5{g01^JS5|!sD%_3S5}Q1DQ2qO2S5~Q!s?$Q!s:&mO2S60!s4'lO2S61O3S62!xv$_\S63O2!#;C&O3!#XR2!#XX&6!s1'NQ1Df6O2S64f4Q!#Xh+65O4f!s]+Pf6!sQ&5O2S66O4O4!#<=B!#HVP8O6S67!#:XX!#YL$!#bo$7O2S68!#GL%5qO2S69O3S6:Q!#d$+4O2S6;!#G\&6<!tb;9O6S6=!#<_]!s~::O6S6>!s[R;O6S6?!s[R<O6S6@!v]B!v3%[O2S6A!#Mn+1PO2S6B!#?\,!#?^x!#>e%!x2$68Q4xO3!w`+C!uN;=O6S6D!t_~!v4'bO2S6E!t_+F!t_;>O6S6G!y?]K!#AUBg01`HS6HQ6A!#E$+!#Pm{5eO2S6I!v#-rO2S6J!v#+!#Px;?O6S6!#PxH!#D?B6HQ!z>-S6MO8!s$,!#\mLi2K4__x4!s4$Ki2L4__x5!s4$Li2M4__x6!s4$M!#E$4i2N4__p!sb%Ni2O4__p!sb%Oi2P4__p!sb%Pi2Q4__p!tN%Qi2R4__p!tV%RS6N!#8nLQ1Qf6!#<#'f1!#4s%Of2O2S6Pf7O!s/$QQ1Qf9Q1Qf:Q1Qf;Q1Rf5!}k$!#FJ/!#F9$3!#F9&6Rf=!#SJ-8O2S6Sf?!s:/4O2S6TQ1Wf4f8!sq-5e!sU%UfB!sU/6O2S6VQ1Wf6!tM&!#G51!s+;!#`m1!s+$K!s+$L!s+$M!#Gk4!s+$N!s+$O!s+$P!s+$Q!s+$RS6Wf0Q5mQ5SQ5\Q5jQ5iQ5fQ5vQ5p!#`G$!#@`'!#=w%!$&~$!#?\$!$&`&hp+02fO3S6Xf8f<fDp!$\\%2[!#E5$O!#H6$;i2S7__sat2!#pD$Si2T!s7&!#pC$Ti2U!s7%3!#pB$Ui2V!s7&!#pA$Vi2W!s7&!#p@$Wi2X!s7&!#hx$Xi2Y!s7&!#Sr$YO!&Uz$Dg01`oS6Y!#A++O!$Og,!s8&3O3g01b6S6Z!#~y'6[!%2k&DQ2x!#C2$6\O1S6]!#D$&h!#Cz&xQ2yO2Q49!sd,^!$+V+S6_g01bWS6`!sF,aQ4!z<-6!td$WQ6^!sE$!y4'S6bg01c>S6c!s`,dQ1W!t`&2S6e!sk$!s7$!sk%RQ6^!sB$!sk,fg01ceS6g!sk,hQ6\!uS'y!#J3$!sS&ig01dKS6j!sS,k!sS,6^Q1h!sS,l!sd$!s=%D!#WA;!#E'-!}w+5zQ4KQ5{!#C?0pO2S6mQ!#Cl&e1S6n!s1&ZS6o!s1%f;S6p!#LS&6q!sb'nO2S6rO3S6s!s{1!$bM$O2S6tg01fYS6u!so%gBS6v!u0$FO2S6wQ!#DT$xO3S6yO3O3Q63O2!ty:oO2S6z!s:&6r!s/'0Q!sf%{!sf,!#E>'!#E@-!#nmDS!#=+W6HQ!#eU$!#eJ%!&GN&O3S6|!#:8'}!#W[fe!su+~!#:EAeQ6HQ!tM+O7O8!#=+B!s=9g01gkS70!u%U6|g01hOS71Q5!#=7&O6S72!tW,!u8@!#zK'!#C}$gO2S73O3Q71Q!$,Z&i6S74!t:%Q4]O3S75Q4e!#C/'!ujE!wQ^!#ye'76!u?Bu!#\1/S77!#]Wh!v>%]Q5DO3S78!t,+9!sdA78!zo324!zj$7:!#@b+7;!#@\RQ!#3m'!#6d,f3O2S7<Q1Wf3!#6e/Q6\g01iYS7=!#5/%7>!#82&af3!x\$!#89'f2O2S7?f4!#8/+Q1QQ7<!t3$af3Q4_O!#^5$O2S7@!#83+!sC$27O2S7A!#8=$7!&2M&!#>9Ff0f7p,1Sf8f<f=fL!#^C&i2Z6__sat!#;@$Zi2[!s6%!vB%[i2\!s6%!sV%\i2]!s6%!$-V$]i2^!s6%!#=6$^i2_!s6%!#=5$_!s+$0i2`1q!s1$`i2a2H!#<f$ai2b2H!#='$bi2c2H!#=H$ci2d2H!#=e$di2e1!#_U$e!#BN,zO2S7BQ1WQ2z!u|&g01j6S7Cg01jWS7Dg01keS7E!$Rn%eg01m1S7Fp+02gg01n;S7G!yP$zQ!%rc%!s0$Q1w!s9&+02`!sD'2sa!sE&31Q4J!zP$O3O3S7HO3!#>A%nXS7I!s0$oeS7Jp!$Ds%dp+02cp+02bp+02_!#>t$6g0219S7KO4S7LO3S7Mg022CS7Ng023QS7O!&X`7!s%asO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kQ2iQ2sg024_S7lg025mS7mQ7lQ7OQ!sY%ng027;S7oQ1gO1O2S7p!$DZ$7qQ7oQ27O1S7rO2S7sO4S7tQ5zQ7DQ7NQ7qQ27!uj$lO1Q7o!$Hx%S7u!sJ%g028IS7vQ2eg029WS7w!sL'!sT/x!sx-nQ1gQ2o!tl$!u=$yO4S7z!sH'vQ4jg02:IS7{!si$!#_J$!'%c$7|O1S7}Q!sZ%~!s|-kQ2{Q2sQ!x^%!v9$80O1S81O4S82!t+/Q7{Q81g02;;S83Q7y!#{f$84O4S85!sz-!vc%lQ7nQ84O2S86!t_$oO1S87O2!va%88!v@989!sp'!us-86Q1oQ2og02<IQ2mQ7yO2S8:O4S8;!tr,!vk$=WS8<g02>IS8=!vs,OQ!xp$8>O2S8?Q8=Q7lQ8>Q83Q8:!u@$O2S8@!vY'3!vV$8AO2S8BO4S8C!t5/Q!t0$?WS8DQ8DQ8=Q8@Q8>O2!s1$:!uE+2O2Q!sj%E!uY/F!sr2Q8>!sE/G!sE07wg02@e!#h2'8@O2S8H!sW/I!wC3!u>%2vO1!w5+J!w5:K!w52g02B3S8Lg02CAS8MQ7kQ34!#f122!#zV,S8NO3S8OQ8MQ8@Q2vQ3IO3S8PO2S8Q!t,&8LQ8M!{}&!#i3%!&~i$8RO3S8SQ!sU%T!xk3!s^&!{c$3`O3S8U!sQ&V!xf2DMS8W!z5$y!w:&X!{V%8Y!w51WQ7}Q8XO4S8Z!sj2E?!v9$PO1S8[!sJ&\!v{-!v%$2s!{C&7oQ37!~v$8]O4S8^Q4JQ7DO1O3S8_O3S8!u#$aO3S8bO3S8cO3S8dO3S8eO3S8fO3S8gO3S8hO3S8iO3S8jO3S8kO3S8lO3S8mO3S8nO3S8oO3S8pO3S8qO3S8rO3S8sO3S8tO3S8ug02F1S8v!#9f&!&a='Q2zp+02:g02GAS8wQ1DQ2!#9`$!#MY$zf0O3i2f1zpB012f!#Lm/!#M,/!#}<?5wQ5yQ1!#},@!#B,A71Q!#B]'!#Ag@!u6,1af0!#@$$8xQ8xO3!#?d$f0Q2yO!#=h$!#vj$S!s+$T!s+$U!s+$V!s+$W!s+$!$$X$Yi2g!#T:%!tC%gi2h!s7&!tN%hi2i!s7&!#?j$iQ49!w,$!$7L$gQ3Fg02G_S8y!#;7$8zO2S8{O2S8|O2g02H?S8}Q2zQ8|g02HbS8~Q1QQ!#?7'8|O2S90!#Yy$!s<+!t--!#OY$91O2S92O2S93!s~$IMS94Q7BQ90!s+$3g02J6S95Q7BQ7BQ4ip-0Q7BO2O!sA$\S96!#EC&WQ1Df!$9%$3!s4%Q1Dg02KAQ1Wf1f0O2O1i2j1y!sJ$j!sP%S97!yx%Q4i!yb%O2Q8|Q92g02K_S98!t-'!s%-2u!t:0!s18!sJ$!yc$i!tV%LES99!td+LhS9:Q2u!tg&4O2i2k1m!sc$ki2l1n!s1$lS9;Q2vQ2v!tn'vO2S9<Q8{Q91Q!tl85g!tlE!sJ$!tl+Q!tg'Q9:Q5g!tb,!t]%!tX'=!x#%!sZ&!x0%>Q8z!yF%MLS9?g02N1S9@!t\,8yQ8y!tT:9@!sr&8yf0O!$_f&3S9AQ2sQ3FQ9>O<OBOBS9BO<O6!~6Z!$@6$!z'%C!$@-+91O!$@-&9!#I{1S9D!$?{/91!$?{39E!$?{/!sh0!sF$F!#3VH!#QB87;!#O|B!#OAR<O3S9G!#UY-!#4LD!#JL&8x!vH%8x!#JI%!#Ml/1!#4j$9H!sK%9HQ2~O!$Fb1f0Q2yf=O2!#4|R!#4q$!#4f$!#4[$i2m!#4l%!#MH$mi2n!s7&!#MI$nO4O3O6O8Q2RQ4L!&K7$9IQ9IQ!#~=%?Q9IO1S9Jg02NPS9K!#9i%f!'@h$g02OVS9LQ!#LZ$hQ!#LUDaQ!#L5&Q7IO3Q!#L'+e!#L00`p+02_O6Q7KO4S9MQ7kO2S9NQ2iO2O1Q2sO4g02P`S9OQ9If0O2S9P!#d}+2QBS9Qf0O1Q9LQ9MQ7sO2O3O2i2o2bs!x'$oO2eQ!#Nv+Q7LQ7tO4eQ7CQ7DQ7MQ7uQ8tg02R?S9R!sN'!$WT&1hp+020!#<3^!$:=[!#q?<5CO7S9S!{},K!$6:HS9T!#o%&!#W/&!vr$Uf!~n$VQ5O!#UI3ES9Wf0Q5S!$\u&k!$SY/!zwZS9X!#@#_!$L-3!$%>$!#@%H!#by$4`!#@%A!#5f%4_O2f0!uigY!$P4+5tO1S9ZO2!#7%,ZO!$P109ZO2S9[!#740!#710Z!#712!#7-0[!#7-0!{+~!{+UC!$K?$9\!#c|IaQ4b!#`+/5tO1!#cX-!$>zF!{c'f1Q5NO2S9]Q!$]4$!vI2!{a&f0!$Gl&L!{[g!s+$m!s+$nS9^!#Hh}!$#/W]!#dl/73O3S9_!#dl&9`!sdA9_!|b$a!sV+a!#IjGQQ1Rf0!#Il$1gO2S9bO2S9cQ1WQ9bQ4mO2S9d!wb$128!$`h$!#I}T!wQ5S9eO:Q2RQ!#;R-9JQ!#;E2!#9O&qO2!$Dv$!%UI'O4Q!#:&+Q!#9}0!#V,'3S9f!#CP%!#:#6u!#:#0xQ8s!#D3%1TO2!t%'L!sR$!sz'S9gQ9gO3!ss4xO4eS9h!sv-zQ8rQ!#PR,!%A~'`!s'$f]Q8w!#by'1!#N@%p+02af0O!$Ty$!#PM~!#PM?4]Q71!$Kd,!#PMHf0!u0%!yC&+02k!yDgQ49!vC%!#Nt-8yQ2oO1S9iO2S9jO2S9kO2Q8}!sQ%9kQ!#Oo$1RQ1T!s:$O2S9lQ1W!sG'O2S9m!#Do$!s>-!#P$/IO2S9nO2S9oO2S9pO2Q94Q9lQ9m!s+$pQ95!s/$l!#Ov%9lO2O3Q!#Oq<97!xp,!z'%!tj&Q9kQ9oQ!#OK^!#N^'9<Q9jQ9n!#NS_!#Mz'9>Q9iQ3IQ9?Q!#MeKAQ2oQ3I!#N_&IO2!#MU$!#MRW!#ML%n!#=F/n!#MI+o!#=;>n!#=;@o!#=;2!|OM!$8Tr!$N-+9q!$Us/S9r!#93G!sl%SO2S9s!sa+tO7S9u!$8nh!$#6/:O1O3S9v!#O/V!u`%!#F}$w!#9{%!u-$xO2S9yQ1QQ5OQ1Wf1!}G&4@O2S9z!#O34p+02mp+02c!#O8f!s+$!#>b%!#Nz-!#:FI!zR$g!#:F$o!#:A>y!#M@$!#:9;z!#:90~Q8q!#Dm~!#DmU!yn%{!#DmI!z^-7|O2S9|!#Dh[!y9%}Q1Rf1!ss$!#Dg7!y{,!#9}$2!s,$p+02aO3S9~!yAeQ1R!#>[&yO2S:0!s4'}O2S:1!xC6~!xC082Q8p!#>^-!'Eg&Q3!%P>%!#h,$31!uq$!y[$31!#>Yc!${I-!#>edv!s+,9GQ9qO3S:2!#FD+!#4@%oO2S:3O3S:4O3S:5Q71Q:5!#hiQ2OQ3!#F%&!sw$6O2S:7Q:7!#?Y,!#Evi!s+$!~e&Q49Q31Q8|O2Q8}!s1%!#?B-Q31O2S:8Q1W!sN'S:9!#?>$!s<+92O2S::!#>~$:8Q:9!s+$:Q95!s/$8!#>~%:8!#>~C!y8%!#<G&1!#gJ&Q!#bv_!y+/9CQ9DQ9EQ!#an`!#9_ZaQ4bQ!$1k'S:;O7S:<!$3`e!z0+S:=!sVA:5Q6HQ!#c%T9UQ!$vS$3>O2S:!s'$?!y?,!{$+1!{$$O2S:@O2S:AQ1WQ:@!#c27!#[=&o!#:|ri2p!#c1$4!#YS$pi2q!s7&!|O%q!#;FONQ2{!#al'!#;>;81!#;>@82!#5y05Q8o!{8B!%FL%vO2S:BQ3yQ3{!#Ze/!s@%C!#DP0S:!#js02v!#js3:!#js0!sh0!sF$F!#6aL!$Q88!$D;1!$D0+u!s+$!$D}$IO2S:GQ60O3!$E&$:HO3S:I!$D>1S:J!$bY2O!$b,+!#`+$f3Q4PO4O4S:K!}s[LQ7!$XW\76!$Wl:6O6S:L!$a-r7O6S:MQ9t!$ZYx!$ZN$!$[f'S:NQ67O7S:O!#AKH!$Ci$4]!#G|02!$H4+:PO3!$`;+!#<F+cQ:3O3!#_c,!$@cR!#B3%B!$wq,B012N!$Xx9Qf!%8@$o!$t~$:Q!#:{$5Pf!%lX$f7!$wG$!+7--Q5ef5O2S:Rf9O2S:S!s:$gf4!|X$S:!#5d,5!#5d%O!$@K8!#Cb0!$Wd-!$WR5!$W7$!#D'0oO2Q5SQ3;!$W,,1S!s@$fN!%vZ&2e!$Vk%!#6_$!#6ek!s+$!%L;$q!#D`+84O2!s1'1O2!#5_55!#5_09Q8nQ!#p-5!&Z}&Q5gp+02`!v|$O2!#AX%Up+020Q9XQ9YQ!#cxC:BQ:DQ:EQ!#51=!#4}3!$_:5!#5-':HQ63O2S:V!s:%g02S[S:WQ61!#5M,1Q6z!$R>%!$R@:!$pZ-!#4z%2!$p-%4O2S:XO4S:Y!$pM-5Q!$pC$S:Z!#5AY:M!#TxX!$jw$;Q69!}s%!$fC+:[!~~$O7S:\!$O#}!tO'!$lH-:]Q6=O7S:^!#6`ZKQ6>O7S:_!u0w!#X=%!$Q1':!#idA4cQ4bQ!#X2+:a!#80[:NQ6?!$Qoa!#l%/!#l/'!#8+$cQ:PO3O3S:bQ!#Lq$!u\,d!#E\Ac!#lB0:e!#8:+!#8<SK!s+$L!#8H;B012O!$jKBQf5!#8+%2Of2Q5qO!%Xb$:ff6!#FN$gQ1QQ6Rf8O2S:h!#8t%:O2S:!%&{1!}o%jQ1Rf4!#[A$:k!#92$6U!$jR+f5!#59$f5Q5gf6!#92%l!#57'mO2S:nQ1WQ:m!sM%4_O2S:!sC$p!#9G?!#9M<!$j3-!$j,;!$ip/vQ5p!$iZ5p+02mp,1Sf?fKp!&7b%2c!#9_%!%2z$!#]Dl!#p^M88!#p^;!#p?>89!#p?3mQ!#oY-8;Q8lg02TG!#o[+pQ1Pp!$RN&`Q:Ufm!#o;~!~[9!#d-,6M!#O3F!#ba0!$pv1!#oD+p+02a!#NXf!v1`6NQ!$qAh!z^$kO3S:qf=fAfIp!&?M%2`!$qA0!ua~!#?lK!#4C%!$,a3t!#]QH:c!$eH'Q:4!#7U&!$n<$IO2S:rQ4c!#H4,!#6nF!#5~&!$G1%!#]C$5gf1!#Bu-Q1aQ:6Q5gQ3!&&{$2!#]V&!#48$!#iI&,1S!#iHs;!#3&F!#E$/a!u1/!#iM<!$8sAQ!yq%aO8S:s!#UW0!#4cL6!tTD!sO&:!#VcA;!#H&0CQ8k!#eB%!{p+!#4\$O3S:t!y$$!$wf'b!$:Y$USS:uQ1TQ1wO2S:v!$Uf'1Tn010!s#$20000S:w!s[%Q:u!v{$wQ5gf0!vt&S:!'f9/!sj:!'+e$012fg02V0S:y!tH'g02VRS:z!#X@%!t[%{Q1RQ1w!$w}$:|Q:vO3Q:vQ2bQ:zQ:{Q:|!uG2f1!u6>}!u65!vF,f!x\$O3S:~!uI';0!#tw,;1!uL@f1!t^$yQ!s[12Q!uI%!s</!#>z,Q;0O2Q;1O3S;3!tf9!zz$eO3S;4!tf+5!t1/6!v,&1W!sd,6X!sR+!&AT,S;8!tJ07O2S;9!v`,!s?':}!uH&!sy/!t_+i!td$O3S;:!t3+!&=`,S;<!#N\y!#NeD!$z&/rO2S;=!#NZ+!$z&+u!xs$GQ6tO3S;>!$DQ%!%@MH5!s1&66f5!%@C,;?O4S;@!sE+!s+%:Xf3!sK/Af!$>_'!%@VF!#Hy@!#Hs,6EQ6;O3S;B!#8L&\!uy$9O2S;C!#I-%Q6HQ9q!#8R&!#K&Y!#PY^4e!#PY+!$uc';D!#PY%!#]n}!%BO';E!#PK$;F!#Ql~!ub&!#Ql-;GQ6>!uZ\6FQ6?O7S;H!sg^@!%@B~;C!yn'!%ARF!wE-6G!%<I-!#Ot{B012P!s+$Q!s+$R!#3aJ!#5X%af4f2O2Q5gf3!#?,'!#7v'6Q!#a`+4O2S;I!+rG$QQ6Rf;!s0&Sf=O2S;J!#PK&Tf!}T$K!%;I&;KfA!#bQ-!sD$Lf>O2fD!#OcC!#Oum!s+$!%:|/f0!#8q4!us'!s2$W!#8k'37p+035O3S;M!%Vs-;NQ5SQ5WQ5\Q5m!#IC,;M!#I=5f=fGfKfSfTp!&U]&j!#I+%E!#Dup!x{$df0O1!#;_/;O2S;O!#IUk!$P2B!%12V9qQ!%1,0!$PK<!x#1TO3Q!%'Z&!$P\f!vm9i2r1bn200212r!#Aa%11000!s'$i2s2b!tJ%s!s+$r!s`$e!wO$:|Q;2Q;3Q!#@h';8Q!#@5/T!#@0+!#?Sl!wlx5JQ71!#<d+!wlET!|h,!wl~!wl'Q!{Km!#6LD!#C+2~!#jU,tO3S;P!#BcK4!#B>+!%\$-;QO4S;R!sE+4P!#BNm;BQ4b!}#,!#AwZL!s@;;DQ:M!#A?];E!#wZ$;S!sg[GQ6=!#@2_!#@pE!#@QD!u6-6@!#>Ye!#>SH!#>JD!%:#$!&A;$TO2!#gi'6P!#gX$Q1QQ;If8!#>7':O2S;T!#>,+7O2S;Uf<O2S;V!#>Q%>O2S;W!s3$!s@$fA!#={i!#=uG!#=o/TQ1TO3O1!#=?9!#=<5A!#=<0!#=7$B!#4Zz!#9C;!sO$!#9=3!sUHQ!%Qz$!#Xq%2S;Xf1O6!v3,!#X@6Q!%:aA!#[g%`O8S;Y!#S#'!+`H/!#VE=e!tK,!#|C%?!#|N+BO2!sJ%!#[L1C!#[L0FQ8j!#[L%!#[:0g02W6S;[Q;[!uN,:xQ1w!td>!sP+f0!{_&!u5;!#G9-!yb%!wU$fQ:y!v\,:t!v2+\!tG%!#Xo%!s4&!#[7$;\O2Q:u!s<'O!#Xj9!wB$aO!#Ha+wO2!#X\5!sV+!ww$b!sV+S;]!tC0]O2!wE,!vE%!#[z-:~!#\w$;^!uzO!#Y=:e!u7$!tZ-_!v,&y!t7,`!u@&!s7&!#3O$Q:~O2Q;^O3S;a!vC$4!sU&b!ur,6X!s:&c!s[&6XO2S;d!uV3!#[9,!u1;;:!sq&e!#>jpQ1!&L^;!$%V/!s<'5@!#=d0!s4/!#=p_6EQ6H!#=pc6FQ5C!#|m-EO!&+wOS;f!#9m,W!||+QQ5Of2O2f4!#8K9!#89%S;g!#7v-!xM1!#4'3!xR+Q;NQ;Mf=p+02jO!tr%!#MuzTQ;:O2S;h!#EK|Q1!#aQ6:WQ6z!$0w/5~!$0w5!zE85@f5Q;AO4f5Q;@!z%E6!#\JC!#`eK!%og%kO2S;iQ6JO3S;j!#`p%6E!$&m&;kQ6HQ;j!#`hz6<!#`0`6C!#E-^!#\kFi!#_M'l!$1R$;m!tz[K!$/j0!#EX0!#]1}!{/D7<!#\z+5f3O2S;nQ:TO2S;oQ;nO!$?d&QQ:f!%pK%!#ES$6Sf<O!#\F,7O2S;pf>O2f@!#E=c!#\:G!#4E=T!#4@6!$,d0!#[m?AfGfSp!#EU,A!#4oz!#EUQ!#?9&_O2Q;`Q;aQ!#=4';cQ!#<v5T!#<q;!#<flQ;fQ!#8t7T!#8o~!#8oI;h!tb4!y40S;q!t`$S;rg02WTS;s!sT$q!|/%p-0f0Q7=Q3|Q7=n0112f00030!#B~$!s'$i2t1e!tA$tQ1^!%3;$6Q7=g02X0Q7=f0O2S;!&k#$b!sN$cQ3RQ;rO1S;ueQ;ue!y#\!#KVH!#KG2!#Hz1;Z!#HzIQ;YQ!#H{R!#KA4EO2Q9g!#K97F!#K90GQ8i!$k\a!#5V>!$Uv2tQ62!#[s3S;v!#=W1!$G/0!#[p/wO4S;x!$G7Z!#Zc;:[!#Zc%S;y!#;7v!&/?%!$Ao';z!#[;%{!t<C!$FnD!$FO[5!#;{$S;|!#ZzC!tu,!#d|V!$jk+cO3S;}!#ix1!#[q~!#=;FQf4!#<n%5!#O8$~!#<d+2O2S<0f7O2S<!&Fj'TQ2Of4!&OE$<2O2f9O2S<3Q1QQ7<f;O2S<!sx$6Tf=O2S<5!sv,6O2S<6!sJ%!#gc'af6!t0%8Q!#lU/!#\<~!#=w%!#[{5!$<C+!$Vj,!$<;$fJ!$<=$!#=J$!&O{$!$<8`!#4i2>!#4i<G!#4i0IQ8h!#X|/!sn%49Q:x!,EQ,!#9z$<9!#6,%!y$$fg02XOQ:t!$@B_9TQ9Wf0Q1WQ:q!#v3,Q:q!#\7$!%=GeO2!#9Q&!uT+;ZQ!uD+e!v[1H!v[&!vY4I!vY1KQ8g!$Z%:!#X=%;!$3O&Q2v!$yp$!$Y{~!#Gc:!#9<8!$1}&!$2N$7PO2S<:O3!#n^+:HO3S<;!&-196n!s+$o!s+$pQ17!w{$!sh-6t!t836r!$i2&<<O3S<=!&-L?!#XZ-!$3:$4f7!#:c+f2Q:XO4S<>!$iU6!s6%NQ1D!~q%?!$3u/<@!$3FdeQ71!#N:+!#N/Z=!#;NW!$Zy%J!$2o+!$hJ'<AQ6>!#pV^z!t`Y!$h_&!#TM$:r!#Tl&8O2S<BO3S<C!$i:%!&E~$hO2S<!&e:&S<E!#<2$<F!#S0~!vU+!$3b-<GQ6@O7S<H!#>>]DO7S<I!w9[l!#vyAiQ6HQ<!&Gx,<J!xL]!&L[/!xYX!$]{3;}!$;~&e!#Z4&<KQ5GO3S<L!w-+M!s}A<L!$]{0<N!$]{-!#V~aMi2u4__x!sR%u!#@}f!s%+KQ1Df2f6O3Q1Qf8Q!$^V'4!$^V$5!#@h$O2S<O!#@P+3O2S<P!#AA&af3!$On%7O2S<QO2!|0$f;O!%bw/2Of6!&J0%!$^Y&6Tf?O2S<R!sL+!#AL$SQ1Wf;f:!tG%TQ1QQ;p!&Iw+f7!#:F&af7f8!$7B$9!#kS&<U!${t$<VO2Q1WQ<V!sN$!$_:$<WO!&JJL!#B9B!&JP-u!#BKJ!#Xo'l!$_X&!#ml&op+02mO3S<X!#?1'!#Bi,!#uF$!sK&2!#Bx0>f?fC!$`+,b!$X7l!s+$!$`+O2t!#?,/:s!#?,-Q2x!%Q|H1T!$ShZJ!$aMXK!$aM3f!$aM0QQ8e!#wB0!'8?%!&5b$8NO2S<YQ1aQ:x!zA&ZO!'Am%Q:x!$Z/$<[Q35!zB%012ffAQ56!#B'M4<p!&o3&Q3;!'MU+5_!{<1!#BT6<Q!&oA%!sZ'aO2!sh-b!sh2!%+4E!#3a;!$NT77SO2S<\!s:1RO2!$Ny0sO2S<]Q<<!$NY-!sv2!sk3QO2S<^!$OL+!#CA2zO3S<_Q6t!sz%!#C@J65f2!#C:,!#C0466O4S<`!#BlE!'@U\!#>5$A!'@[$<a!s-$!#VG/!slBuQ4bQ<!#:8&!#Cs\!&jD^6A!#Cs'!%YC,!#=>E!us+!#BV$uO2S<b!%+a+!$PI~!&NM,<c!#E,^eQ!#Dl&!#Da'Q!&lN_!#D[E!x^+!$Q1^76!#p_0!sdU!$Q-~!$VF+!x;B8!#EW1!t`Z<c!$R>1!~1]!%J0&8NO2O3S<d!#Ej24f!#xx&8!#Ej'eQ5G!$l5,!t5E<eQ:r!}'&!tF134O2S<fO3S<g!|Y,8!#F/l!#Eyk!'Mi'<!'/-$!'WZ&4oQ<!&h?&!#v8$!#F4$5!#F4$!sL%f1!s9&uO!&hm,;I!#F6+4Q!#F++9!#F+37!#F+&;!s?-f5O2S<h!#F@'V!$Tr+Q1Wf9!#Ft+;LfB!'YC-8!x^$!#F8+9f:!#F8$;!#F8'i!#>u%j!#>u'<i!&~D%af8!w~$!#F=S!#FCN!#F=KW!#F@&p!#F$/!#FK+34p+03!{D$k!%9g0,2safAfDfHfPfQp!+1Z&g!#F05!'3P_i2v!'=s&!zx%vi2w!s8'!&;m$wi2x!s8'!&-9$xi2y!s8'!&-:$yi2z!s8&6!#rN$z!s+$J!#rN'!xN$!#C~$;Z!x/&l!x/+;Z!#C~%m!#C~%e!{;,!%Xx%kO2S<n!y4+!#`W%@O2S<o!sv&p!y#,o!sv&q!s4$n!y'+!#FN3Q!#a#0TQ8d!#F<7Q2yQ8RO2S<rQ!#F/&<[Q2z!#E|+g02Z5!#aY%!#a`'h!uU$\!#IL$!s1%3IO2f<f<Q9e!$2E~!$2E6!#sg-:H!$P\B:Yf1Q<`O4S<s!%;`s<A!%;$&<t!#X9]=O7S<u!#:LZ!$hC$S<v!sgC!#rXD!#D@:~!#=wG!u9-<M!#9Wi!#9QAS<w!#9TE!%7m/3!#9/$4O2S<x!%7m%<yQ1QQ<0f8O2S<z!#8j/5!&zz&<{f:O2S<|Q!#rX$<O2S<}!#8i%>!#8X$<6!$1=$Rf6!#8M%<8Q5gf8Q:CO2S<~O2S=0!~I%=1!#8-K!$1QaS=2!#nx$!#Vm,!%JB$!#ri8<X!#Vr0!#Vp8!$1;q!$yE~!$yE6!#3V5m!#mb$=!$$B3=4!#l^@6!#k{,=5!#la%!#3~&=6!#3~Y!#NG<<A!#Jv%S=!#OL[>Q<FO7S=!&pjC!#h@D!#gy[6G!#F]Ae!#IH/S=9O7S=:!#6i]LO7S=!&Ho+!#H'FKQ:rO3S=<Q4b!#fw+!#Gg~!#Gg3B!$u%U!'1_+<x!'1K%==!'1K&!#F#%2!#fL%!$]q$5hO2S=>!#ec%=?!sb${f<O2S=@!#5K%>O2S=AQ1Qf@Q1Wf6!#gY%=B!#5T%BO2S=!#?U&=0!#@P$=!$%+$!#en$=E!#5Mk!'18S!%X|+TQ<XO2S=F!#ez,!%>}%!#eh6!#5hH!#eZr<!#EP1rQ!#EE&<m!#C<%!#E:4qO2S=GQ8RO2Q!#D|&!#Dq$=G!'VZ%!#Dq5T!#dA3c!#dA0VQ8b!#E'53a!#Dx-1h!#Dx+!#7v~!{Z=!#7P,!#6vD!#6;D!#5t~!#5t+!#5$D!#4a-!'a<9!%g98@O!'$dA!#5,$!&Ao'!#5/~!#5/@i2{4__p!sv%{!xdR=Q=?Q=@Q=AQ=BQ=CQ3CfDQ1RQ!#4%&1g!#SWO!#4$s!s+${!&'-$3!#Un%!#pD%<!$0K/O2Q5mQ!#4Fp!%&,q!#4D03a!#4D-!~`%!#4D4nO2S=HQ3`!#4D4H!wc+!#4D3V!#R70YQ8a!$7'_1!&Cg_!#_E-9qO3S=I!#`3'!%SfB!&JU,!$9]'=J!zN$!&D&q1RQ!&0i'8XO2S=K!vx6Y!vx1ZQ8`!$IPa!v{C!#5/8!&5gJ=IQ4bQ!&5\X9}!#@}%!$dP,S=L!&5b9Q!&5Bj=KQ!&5+68Z!wA1\Q8_!wA~!wAk!'RH+!wAU=LQ1P!w2~!w2$!{X&[!#3O7\!w:1!&{q'!&9E-!-S|&Q38p+022!&9E&!&6Q,38!&Px~!&PxI!#lP17O2O3S=MQ71Q=M!#4?L!$Jk&0!si$S=NQ=N!&8gtQ49Q38!&8[+8!&8[38O2S=OQ1W!sN'S=P!#YC$!s<+92O2S=Q!&8[$=OQ=P!s+$QQ95!s/$O!&8[%=O!&8[E8Q38!&8[&8!&8[h!&8Oi!&7[g!xq-!~3@M!&7XU!&7B-1af1!yP&RO2Q1WQ=R!&77?mO!&K5~!&K5BN!#j\$!&6mB]!%_0A^O4eg02[WS=S!#3S$O2O6!s$Qg02\8S=T!t#/!'1Z%tQ8uO3O4S=UeQ=Ug02]E!s?$!tT'fQ9MO3!sU&8^!s/'!'2C&!'2p'!'3;'!'3n+!'4A'!'4S&!'53'!sA,!'6L&!'79'!'7s'!'8C'!'9@'!':X+!se+!';B&!'<='!'<p+!'=K'z!s\3!'?:&Q7t!#7<&!$12&!s$KS=Vf0O4Q!vr+fQ9MQ=VO4S=WeQ=Wg02^YS=X!xb$=!+aH%i!/4-&]!/'T$=YO2S=ZQ!/>U$Q!sR9j!sR&[O2S=\Q1qO3S=]!sU<u!sU&^O2S=_Q1xO3S=`!sU<z!sU&aO2S=bQ20O3S=c!sU;22!sU&dO2S=eQ28O3S=f!sU<:!sU&gO2S=h!/9[-S=iQ3|O2S=jO2S=kO2S=lO2S=m!$T|$VQ=XQ=]Q=mp+02U!s4$`Q=lp+02T!s4$cQ=kp+02S!s4$fQ=jp+02R!s4$iQ3|p+02QQ1^O4!s$,!tw,=ZQ1`Q9!&}L&i!&}LEb!&}L;fp+!%k\-ap+02`!&}L&=nQ7pO2O1!xR/=\!tM&=n!'D#&7O2S=o!sO4_!sO,8>!sD4b!sm37oQ1}!#EE$!tC5e!sT-r!sD4h!sD-k!sD&3|!#M>$!s$%S=qeQ=qeg02_4Q=n!vX%5zg02`BS=r!%7q$`bS=sO2S=tg02b0S=uQ1DQ=sQ1]Q7pO4Q5zQ=tQ!s=,jQ=o!s=6uQ8>!s=6zQ=!sk622Q7r!s=6:Q7kO4Q4JQ=t!~E1S=vO3S=weQ=wQ=XQ!+<A%W!%?<$!+@>R!s%~!s%0!+@N&S=x!'E#+!s$5S=y!s,%z!sL?!s$ES={O1S=!}_$}!#AZ$!#<~+wO2S=~Q1WQ1wQ!sJ$>0O2S>1!sM/p!&a-$S>2!&l-%c!v{11Q11Q!/%i+!tC$>3O2S>4O2S>!#vE$QQ4B!wa$2sa!t8&6O2S>!,%,&!&Ts'!t%%=!/J%$>8O2S>9O2S>:!#3s$>;O2S><O2S>=O2Q=XQ3;Q=}!$e=g!'+-+n!$e0f!#N_~!#N_;!#D395CQ:;O7S>>!#o,I]Q6H!#JL%!wt%?!#p^&>@!#O4O1Qf1Q:>O2S>!'B7$!sv$!#O=4!'#n'!wFlO4Q=XQ>1Q>=Q=XQ=~Q>0!$z$}!$yZ,!$y5D!$xRD!$w^~!$w^+!$w?O!#JhE;}!#uAj!$=v`;~Q<1Q<3Q<4Q<5Q<7!#5H%<8!#fMe!$uJm@fDfLfM!{Z$!$uJm!{Lm!vq,!$%/4!$S4%_!s8'r!$o#$>BO!%{;=!&Xe^!#R@V!$kD46AO3S>!$MK3!t'W!&Gz$!$mx'Q:L!$PE_:MQ5I!sd\5KQ67!$60O!uR@;}Q6HQ!#8F'!~'Z!&G,UQf3!#?b&af1!$#T%2O2S>D!$#W%!sE'!#eo$!%L1$O!$I#'6Q!&Y3,!%^s%;If!+h+&af4f5O2!#9}0!~]I!&F#D3;Q5kQ5f!&>I61SfD!~I1<!~Ie!#;'%5Q><!s/$2Q>!'@R~!'@RS9r!%Qr1K!#>|QQ9wf1O2!'HE7f0Q1Rp+02nQ1S!#Q+$np!&6&$!vxe!#j~~!#j~c!#B~->3O2!#k-ZWf1!sf$!vz:!|q'!vx$!w#s!zy&7Q>;Q=XQ4BQ>6!#:Xw!#:[5zQ>B!%=}4>E!$<a1;Rf1Q;wO4S>F!%=hs!xO@!+NZ%!$cU'!%>:%>G!#8kY6C!%=e$>!&1_^=O7S>!$}a[E!$JR$>J!~k0!#DQw!xx>!%<:&1RQ6Of0!$y{$O2S>KQ1QQ5Yf7O2S>LQ1QQ<hf9O2S>MQ1QQ:Rf;O2S>NQ6T!#Ddp!&X43p!%o|2!#Dm$f@fL!#94-=!}9e!|}{!|W-!|Gv:M!$&UG!+SD&!$lA1S>O!{i[!$g2D!+kv0S>P!t9C!|]E!|>->@!|>~!|>Af5!$,e$!+N<$!$cy'S>Q!$dR$5ZO2S>RQ>MQ>NQ1Wf4!#B?V!|8L[Q5r!|8~!|85!#:K%:Q3|Q=XQ:8Q>9!|LZ!${:6Q!#>lW!#Zl,:=!#>:O>AQ:A!#>37!#Y{'20!'Znr!vN~!vNI!'g5,!~#@!'3a$!#B<%8!#B<YVQ!'37$>8!#B=9!#bM'20O3S>S!w3qO4!#pH/!#fO-g02bPS>T!#pH%j!#pHEc!#pH;gp!#pM/bp+02a!#pH&>UQ7gO2S>!%5C%>V!~t$!#hU1>TQ>UQ7hO2S>W!sO&W!sO>iO2S>X!sO&X!#F~$!sO8jO2S>Y!sO&Y!sx=80O2S>!'h&%>Z!xb%2!#pI/S>[eQ>[eg02cZQ>UQ5zQ=r!'Sq$O2S>\Q=u!'T#%7gQ=|O4S>]Q5zQ!s@0h!s@&^!s@4iQ>3O4S>_!s@4j!sZ&`!s@380Q>8O4S>aQ4JQ>\O1S>b!#p+,>cO2S>deQ>dQ=X!#7r$!um&!x,,ip!+Z|&!x7$!&,N$Q2lf0O8S>e!v1&eQ1LQ=xO1S>f!v+%g!{,$3S>h!s|$!t&O!%5K$!t/%i!t/&iQ!t#'j!t#'k!t#Tm!sz%l!sz&l!&mi%S>m!sz'n!szTn!sz%o!sz&oQ1LQ5TO1S>p!t&%q!t&'r!t&To!t&%s!t&&s!uz+t!sz'u!szTp!sz%v!sz&v!x#$zO1S>!$gw$>!/F\%S>y!t&Tq!t&%z!t&&z!t~+{!sz'|!#q[%}O2S>~O2S?0O2S?1O2S?!}1$Dg02diS?3!t5$f0O2Q>g!%iq$3g02fGS?4Q2nQ>hO2eQ=XQ>kQ?2Q1DQ!sY%h!sY%j!sY&Q!sT&k!sT'nQ?1!t4%g!u1$g!sV%m!sV2n!sV'rQ?0!sV%i4!ua$!sV%q!sV2r!sV'uQ>~!t\,c!sT%t!sT2u!sT'yQ>}Q1DQ6`!$zX$g02jR!#@;$f0O3Q>w!#tf_!#;G2!&J52!#kvB!#;&+wO2S?!'ORBQ!&iv$>w!'x:hO3Q>x!vX'=XQ!yS$!vz%g02l6!vF+2Q>{!w$2|O2e!$+G1!#;%%!{6,g02mOS?6!#;+%l!#;+Ee!#;+;!{x8!#;+&?7!#6/$3S?8!|&%?8!|&&!|#%!|x3?6Q?7!#5_,3S?9!s_&9!s_Gm!sZ%!#cX%?:!&|&+!sZ=n!sZ%;!sZ&;Q!#4o$!sZ@o!sZ%<!sZ&<!tjGp!sZ%!,n_%?=!yF$!sZBq!sZ%>!sZ&>!t61!$-@0O2S??eQ??eg02nZ!xL&k!xLFd!xL<!xG,fp!&An'!xL&!#<d22lQ>f!s=6!+JE%!sB8mQ1P!s=6nQ>p!s=6o!sk9pQ>w!s=6q!sT%!#>8-!s$$2S?@eQ?@Q=Xg02oiS?A!$:G%jQ?7Q=ug0317S?BQ2bQ8OQ2eO4S?CO4S?!wg$!sU3Q!sP&S!sP&EO4S?F!sP?U!sP&GO4S?H!sP?MQ!+R9$8RO3S?I!s^&JO4S?K!s^B6Q1o!$,e,1Q!0RK,?LO3S?M!su&NO4S?O!suBJ!tU,P!s^&QO4S?R!s^?!sP'SO4S?T!sPA4jO4S?UO4S?V!#;s$?WO2S?XO2S?YO2S?ZO2S?[O2S?\!$-_$!|9%3!,@n%<YQ2~O2!#ZX~!#ZXK!#blD!#bMD!#XOO!$#hE!%>r+!#Xy~!#Xy7>KQ>L!#XP&!w{$1af4!%5Y%!#aj~!#aj=BfNp+020!#aj~!#ajG!%TXB!zD^!#`^C!#_mq!zD@!%GU$!$RC+!zD~!zD:QQ!#_n+!%Dv%8NO2!,~o3!#_v~!#_v1DfPp+022!zDm!s+$!#X9,!#?8&!$ll$?7!%@F$?]!}4&!v$%Q?]!v%,O2eg032CS?^Q?7Q8OO2eQ2bp-0g033NS?_!#7\%?CO3g033kS?`!#7},g0355S?a!sL-S?bO4Q!sv%?bO2!&5/,101eQ?DeQ=XQ?FQ?\g035RS?!,'p$7Q8R!#yf~!#yf<S!#6ZN!$wX+!#^HR!#5d&1!+9x$?d!#^R6Q!#^BfS?e!vh~!vh>!+BCI!+=[$!#m;+!vhP]Q1WQ?d!,nQ2!#f<2fO!$%7h!+\8$36nO2S?f!+;}&aQ!-QN-O2S?gO7Q?4Q2oQ!+_e%RQ<r!|s&O!+xU-!}T,qO2S?h!,[~'!}T%h!%+p$!}T&!|W&8S!}O+Q!}J,EO3Q!}E0Q!}@,EO3S?i!}@,i!}@6F!}@%HQ?[Q=XQ4>Q!$yM$2~O2Q!yY\!#lIw!$:=F!$k`'`O2!$:7$!#9x,!#m-P!#9&$1!${}$!-811!#m=62!#m=r!#7u8!zB$j!$}M%!yG'j!tt,!yG-U!yG7G!yG>GO3S?k!yG,k!yG6H!yG%KQ?ZQ?c!%&'$!#Pw$!'@U$!%Xt&?l!'XE$?m!#7}G!&zdm!$-e5r!%DK$?n!$B+;!'ePC!'d5D!$Jf~!$Jf+!#~J:`!%fF^:N!&,6$?o!#;MN!'aT'O!$Kkb!'8'N!xnG:gQ:hQ:iQ!%OJ$1!$@r+5O2!%OV&;Lf@O2S?p!|r,1af6Q5gf7!%OY$?qO!'`K%?r!#Db?!#DnH!'7=M!%@{&p+03!'tZ$!$Lz,!'`P<32!$AU%!%`B-h!&xFxS?s!~2~!~25!'~s,!}d~!}d-!$-|:>!$J{G!%ZO\@Q!'m9F!}aK!'k_$!#BF,!}a~!}a]1Qf:Q5QO2!}h%f>!'jn%!'};$?pQ1WQ?rQ!-432!}=~!}=0!$CF,32!'}8'!}B~!}BRQ?fQ!#ET0!#5%'2tQ?m!,QH$?t!#E>1t!#E>-!#Ew888O2S?u!s_2u!#Ew6?I!#?V6J!#?V=JO3S?v!#?V+v!#?V5K!#?V$OQ?Y!#a;+?m!tZ,lQ?L!tZ&Q!#4Ag!+5$I!#4>-!$Z&^!$WO_!+3N]:M!#3nG!+2?J!#HO$:!&Gc&?L!#HO5!#3}W!#3q6!#3V8Qf3Q5N!#=s$5O!+1f/3!#3Q&!+1R$!#>%$4Q5gf5!#>%%wO2!y_,!#3^Q!#3R5!#3@64!+1R4+034p,1S!&p1$4p!'Lv,;!#3%p!s+$!+1R%!#Jx786O2S?x!+4N%!|l'x!v3,!~H-M!~H7N!~H>NO3S?y!~H,y!~H6O!~H%RQ?X!%=U%;4!xF%!#4|/<Z!#4|%z!,%6$?{!t|,z!#4F-!yB$f!#3;+!&@B';5!%l3$?|!sp&}!#551}!sm,Q6ZQ!sN+~Q!,cL+aQ;7!sm%@0Q!,cW+tQ@0!sT%@1O2Q49!s6'O!,c_+@2Q6`!sN,3!,cZ/49!t&$;!t&&4!sK&!{3$WQ@5!,cp0@6Q6cQ!sL+7Q!,c`-!sq%1!'4F3jp+02h!'6R+!t8%8!sj&!1KG$Q@9Q!,d=/@:Q6gQ!sL+;!,d8,t!t59kp+02i!t53<!&@&%!,dj+@=Q6jQ!s?&S@>!t$,!u7;l!u<$!t$3?!t$%@?!t$,@!wW$!s?%S@A!sz6:q!&F53S@BQ1DQ6Z!}]+!%d8$@C!&cJ+3I!&u@$@DO!--P'!sS'!x{%3I!v7$!sh1EO2Q5n!xy/FQ6`!sL3G!$,8%!&,%$QQ5xQ1WQ5n!+h$$!wW+HQ6c!sa3IQ1W!tk&!yj%!s4$5n!xB%!-1J$!si-JQ6g!si3KQ@!%E8&@E!wn0LQ6j!sT3M!sT,5n!sC+!sZ,N!sk$!sC%D!#=3/!#=#$!#=9-!#=3;!#=,2!#E%A!'Q=;m!$]M+!&Ds1;>!,hN$@O!#~w&!'Q^G!&DQ%!'m%'P!&Dx-!&Dz-!$^D$!&`p/!s\+:X!s=/O!&a+F!s=9!,hmD!$UHC!&^O$MO2S@PQ!,hKhQ!,gSP;kQ5G!,gH,Q75Q@P!+Iv,S@Q!#MpZ!$r7H!$_^:l!'5;G!'4GD!'S#,79!#NN~!$W9C!,ff%f6Q1Wf!#9P0Q!,fJ,Q;o!&2]'7?f6O!,fA/<!$r{'6Vf:O2Q!'RY$;U!#Y^$!#oX&6!#=D$@R!#O$~!#O$$!&%f$!&:B'Bp+03@O3S@S!&%x2W!%sY'fDO2f!$5H$@!#wa+fEfIfJfVf_p!/0%%35!%#?&i2|!&9$%!,NM%|i2}!s8'!&9^$}i2~!s8'!&9^$~i30!-n{&0pB2130i31!s8'1!s8$1i32!s8'2!s8$2i33!s8'3!s8$3i34!s8'4!s8$!,i=$!&<:5i352r!t:%5i362q!s2%6i372H!tv$37i382H!u<$38i392H!z8$39i3:2H!zJ$3:i3;2H!t:%!#Ek$!$@J$`!s+$a!s+$b!s+$c!s+$d!s+$eQ?~Q@2Q@3Q@6Q@7Q@:Q@;Q@=Q@>Q@@Q!#=&$!#<_$@CQ@FQ@GQ@HQ@IQ@JQ@KQ@LQ@MQ!#9=~!#9='!|,6!#9C>!&sb$qQ6mO3S@T!#9Q3rQ!#9CX6!#8e+!#9C>=5!&-8-!s\+66!+#v-!#9C~!#gHF@P!$G2&6!#98G!#8%\!&tSY[!vR$JQ!%-E4!&tP_6?!#;1GiQ4`!tF%!$ic,!#:=]!#lo\6D!$kYAEQ!-=u:!#w<M8R!#Uk;O!&QB~!&QBN4!#:i&7!#;Q7!#m;%f3O2Q?w!#JU&!#;_$7!#;_/!&0z-!&pH&!$0R$5hO2!&0w$Q1Qf<Q1RQ<W!,{A%Q;W!&0o'8f!#QL,f6!#QK+!#</i!&OtJ!#=Z$@S!#d#+lQ5fQ1WfDQ2x!#;~/!%0|2!#</7!#d'-|!s+$}!s+$~pB21!-:+$!-9y$!-9n$!-9c$!#;#<!sD$!#:C$!#:U$!#:g%!s+$9!s+$:p!#:UQO4!&q?%!+<J%2S@Uf6O6!#W32!#PY-!$_>D!sr%8!#{i&@V!#Qp%W!#Q-%X!#W-0@X!#e=0!#ZR5JO2S@Y!s]2Y!#et7P!#ZR6Q!#ZR=QO3S@Z!#ZR'@Z!#ZR5R!#ZR$TQ?W!#ZR8!&Py-!t^$S@[!}D$f!#f$~!#=hN<]Q=!&n@:!'2>+z!&ni%!&mi<!&3yf!#8&:!'-o;<E!#:G`<G!&f{HM!t-Z5K!'-8$@!+g'Z6~Q=9!#;[\z!&fL0!#@X\!'+S+@]!sVA!&6S%!%qT-!#;'~!#;'W==Q1QQ<0Q1QQ=>!&dC+<{f;O2S@^Q!-6@$6Tf>O2S@_!#O8$Q1Wf7!#:X'Q;p!+:-,1TQ<VO2S@`!#45%<U!#]W$2!%s^0!#:W~!#:W2!'&d5!&6E4!#P6'6!#kj$3S@!-k++p,1SfFfJfR!#kh,i!#kh%!&bm$!#khwS@bQ!#9h2@W!#81+V!vz/S@c!#8k7@O2S@d!#9Z%e!sc,d!sc1f!$8?'!#8q7S!#8q=SO3S@g!#8q+g!#8q5T!#8q$VQ3|!#8q2@[!u,&!-'?$2S@hQ!/G5%38AS@i!tD&kQ1`Q<ZO1S@jQ2mO4Q4j!1F6$!#9A%!%hC$!uv%?|!u`+;5!u`/!t@$!t/&Q!t&+jQ1`Q?|O1!t#,S@kO2Q@bQ=XQ@hQ@k!$mt~!$mtAGQ4bQ:r!#K\&!$mi:@h!$mafg039!$_X,|Q2m!$<e~!$<eCtQ?n!#SC<!&fRD!&eoD!&ePD!&e1f!#;D^!+MDF!u<-@]!#9ek!$1ZGS@l!xIH<yQ<zQ<|Q<}Q!#9E&f@!#9>'=O2Q@`!#8so!$1WGS@m!&dL%k!#aR5!&dO8!&u@0!&u9;!#8lq!#GU~!#GU9!&dQ5I!#]bH;Q!'5i2PO!-w:Z!%EV<<E!+AF`67!%`ub!+AC]>!#FVb?!#Y{P<L!'Kt$@n!#Yv9!$e0qB012PS@o!~yC!%Om+!%bD,!%9@$5h!%O|&!$1>$!%b,,!+Y3$f;Q1Wf5!+B<+:!-mY%R!#ZI'Q1a!sG%Q?q!#}{'v!#Y>J!#3j<!&q+B@p!&bN-@a!#Y22!#Xw&!#EB2J!#E>5!,%sq!s+$!,<T&8~g03:VS@q!$|i'2!$;c&!'s_%!#Dn$rQ96!${r%@qQ8yQ1Rg03;0!s]+!sU'!$]t%!'t%'2m!,k+$O<!#A}~!#A}@!%m6$5G!#A}Cr!%0`g4Q1=!{;&@0g03;RS@sQ1<f0O2S@tO!$1A$tQ1aQ@0Q8yQ2mO1S@uO2S@vO2O2p!1LT$g03<<S@w!sr'4Q!sm%1O2S@xO2S@y!sp$x!sp$4Q!sh%zO2S@{!#Fn%!sG1!&\S$O2S@|Q94Q@yQ@{!sJ3!,p5-vO1S@}O2S@~O2Q95!sX$y!&H@%@yO2Q1K!s1%Q@yO3e!&HOB@xQ@x!y8&@xO2Q@zQ@~!,q081a!,q0D!sJ$Q1!-@]61a!-@]9A0!vI$4!tU'4O!,z\&!s=$O3eQ@uQ@}!,qxR!{M+SA1!,qq$f0O4Q@|!#Gi|!vT7!#]v4:Q!'iW;<^Q!'hpF!'hN-Pf7Q!'h&H!#YcV!'@m/!#mS&6AO3!%y,%;i!+tY&5GO3SA2Q!'LRM!,>a$!s|$A2!'A^-!#=\\!#s};:[!#`#`:N!v^^6A!'Jk6?!t]_]!'1|H!$~=C!'fU[:N!'fUH{!xsHa!#`+z!'eNGSA3!~'K!#AQ&!#@Y%0f4O2Q:l!$@C&A4!'FD$Wf1Q1aQA!#81+Q!'f#&<x!#`n,!#\='af6Q!'eZ5<{f=O2Q<RQ<!+]-&5ef:O2!'e,-!$1f$Wf8Q!'dV~!'dVDSA5!#`s7!+s_,!$YQ5!#<2%?O!$YV$!+sO%p!+sM2!&}fqi3<3Hx!#u2$<O2i3=2HxpB013=!#9:$O8O4O4!#a',@cQ!#]G<@W!#]G-O!#r}&@f!sZ?eO1g03<cQ2OQ3I!y@%1!si0!#`v08PO4!#aF4U!#aF=UO3SA6!#aF'A6!#aF5V!%JP4O4g03=C!sz/!%Zu$!s}$O2SA7Q?CQ5zQA7Q?E!s/'G!s/'J!s/'N!s/'Q!s/'S!s/'UQ4JQA7O!&V_3SA8O4SA9eQA9Q7CQ=r!s%$sQ1DO2SA:Q9@O2SA;QA;Q=rQ!s7$!+?1$!sM'p-0f1g03>RSA<!/Uh%=uQ1=Q9@!'hB+7F!$kS$!%GGDk!%GG;op!%~8&mp!$NG&i!%GG%f1O2!-^'$f!-\F$3>1si3?1kn200112j00012113>13?i3@1a!s?%3@!s?&2j12l!zR$@SA=Q=u!uc%Q=u!u^%Q7kQ2iO4Q2sO4SA>!vy$;!sN7qQ27O4!'jv+SA?!sS=nQ1gO4Q2oO4SA@!sN=kQ2{!tK+A!sN<88!tK4B!sS=6Q1o!tK+C!sN=J!s{4D!sS=@Q2vO4!}V$SA!zm%;Q!vN+!v&+!ucA34!uc+F!zz$;O1SAGO3SAHO3SAIO3SAJO3SAKO3SALO3SAMO3SANO3SAOO3SAPO3SAQO3SARg03?]SAS!/]]-!-k/%8zf?!-_v&zO2SAT!#Ng~!#NgF!%&b%FO2SAU!#NrB!#Q`,3F!%Xa1_i3A!,wN$1!#6y$Ai3B!s7&!$,8$Bi3C!s7&!$,C$Ci3D!s7&!$,N$Di3E!s7&!$@L$Ei3F!s7&!$,L$Fi3G!s7&!$,W$Gi3H!s7&!$,b$Hi3I!s7&!$,m$ISAV!%5ue1!,O9@!#]fPE!#EHX!,:'$]!'l%+!#H\K!%~['4]!%~[3AW!#CpC!t+@yQ!''8+!/8M&2iO2O3SAX!toI!#JG$XQAU!uO&!$R&/!#DWJE!#Ca,Qf!#{t&!%C:$!'bc20!%}h-AY!#B_&1Q1af2!u5$SA!'xz+AZ!0GO$52!#Bc/!#B?0Ef0!#i5/p,3HsaO4SA[!|6/!|'%!{x%!{m%!{b%!{W%!{L%!{A%!{6%!{'%O:Q!#;7B2m!#;7Ef!#;7;!#;$$p!$5e&!&fX$!%`~&A\!%E4$A]!-dt-O2SA^eQ!s&&SA_Q7CQA;QA=QA?QAQQ!#5[+`Q5cQ2z!#]Y'8y!#8/'1SA`f>!#5m%A`O2SA!2of$3@nSAbg03ATSAcg03B:SAdO3Q;sQAbQAc!s+$b!#>`$3|Q7=Q7=i3J1cn0113J!+Vp$0!wr$!+Ve&Ad!+Ve%Q!+VY%!%e=&!#52,A`O2dSAe!$h^$!%IW$hO2SAfQ1WQ1hQ5RO2SAg!#7b_1!%;i?9`!{\AQ1DQ9c!zA%!-WemAh!uJ~9a!uJFd!uJs!$pO$AfQAgO2Q6Z!x=$2xO2SAi!$m:'!xR%!$m0&5_O2Q!0Rg%!sP%j!$g-,AkQ6`!sB-l!$m&/Aj!#bQ$Aj!$ll0AmQ6c!s\-n!$lm/!s\%RQAj!$ft0AoQ6g!s\-p!$k7+5_!$fo-AqQ6j!sO-r!sO,A!s>$!sP,s!sa$D!t:$DQ6[Q6_Q6aQ6bQ6dQ6fQ6hQ6iQ6kQ!/Qr16Z!+-+&SAt!$pl+5a!vW-b!$pV$!sN+u!vV/vQ6`!sA,w!vU1u!vU&u!vU2xQ6c!s[,y!vT1u!vT&u!vT2zQ6g!s[,{!vS-b!vS0|Q6j!sN,}!vR-uQ5a!sN,~!s_$!s=$1!$Wy/!#aRM!/Rg7!$WF2tO3Q6xO!$W1/!sn2!,XS'!$jJ5s!sc4!#bG<!$W`,6!$WY-66f3Q<?O4SB0O!$W8|6!-@9A6A!$iJ/SB1!$iM~!$iM&!#AY$!#`g$8!0MM$B2!'Ds$B!$i^-!/Q{'eO3SB4Q6A!/Q{M!vR\!$A2E!-'\+B5!w#BJ!$mK~!$mK<68Q!/Um/!vk-cO3SB6Q6J!vk~!vkP!,\Y&!#h-$!v>~!v>$68!$pX/6;!u}7!uDW78!#Hp/5DO3SB7!#HhMB7!{j$!sl,78!su'!,^^']O3!sK$!#Jz,SB!#fo~!#6y=4!#ei&Wf7!#9F/!$[f+2OQ:!19A,SB9!#:e'f4O2SB:f8!$[j,!$\Y%S!#eb$2xO2SB;!$\d6f7!/X[15O2SB<f9!ss4;K!/0{$!sh0f!tU-6O2SB=f:!$qz01RQ@R!t7%27O2SB!$qq&aQB>!#~J,1a!sN%Q2Of8f6O!+si,O2!#gqM!#gkUf0Q1WfA!vE$Q7<f3f:fAp,1Sf4f;fBf8f9f?f@fFfG!$&O-!#Lk&i3K2r!#V1$Ki3L2q!s2%Li3M3H!#V$%Mi3N3H!#VF%Ni3O3H!#Vd%Oi3P3H!#W&%Pi3Q2H!$\G$Q!s+$!$\kqi3R2HX!s\$R!#Na:2z!+K~-O2e!#O0>A\!-xd8O2SB?eQ!s&'?4Q2pQB?O2eSB@!#N5,@QAP!#N5'p,!++H'2oQ9if!/=c&9iO2SBAQ1KQAbg03B`SBBQ!#Mr,BB!#Mr-!+}_-!#MmPSBC!#Mp-9iO2dSBDQ=XQAf!#p}&h!s>$Q5RO2Q!#KH~!#5AF9_!+<R+a!#^NA!#K}+!u?%9b!$L2$4m!|l$!#L5q!yu9iQ2o!ykH!-l11O2SBEeQ!s&'!yf&E!yf$F!yf-AQAOQ!#cR2|!#cR'ATQ!#_D~!#_D@!#]Ow{O2O3SBG!#;eNG!#]Ol!#\y4{O2SBH!#83+H!#\yFQ!#\b~1aQA]!-^V-O2SBIeQ!s&'!yT,BQAN!#[K2!$kT,p!%gs+f!%=2&1oO2SBJ!#93$!#;$$K!#[|'A`f>QAaQ!#Z:/BJO2SBLQ1WQBJ!#Z:$BM!$2$~!$2$0!#N^$!-Od5r!#NC%!&p>/BN!%PY+!%hW~!%hWM!$+4:`!+P;^:N!$gt$B!%Pb+:dO!$RJ~!$RJ&!wwD!%gX'1QQ:j!,B-&6Uf>O2SBPQ:n!#AKc!$cvG!%fq$3!%fq+!%\R@3p,1SfE!$Qu$!&Os$!'4ml!s+$!%fl&BQ!|L~!|L9V!$Q\5!|-~!|-g6?Q:aO7SBR!sgC!{j/e!{j~!{jYf<Q:kO2SBSQBPQ:p!{c~!{c0!%X}-3!{hcSBT!{kq!#g]$BLQBMO2QAiQAkQAlQAmQAnQAoQApQAqQArQ!#d~2Z!#:y3n!#:y-!#:v$!%VZ-!sR0o!#;M0UQ!%Vm-BU!#R'%Q49!s3,!#P''6`!s;'!%Vd5!t4/30!t41V!#R/%!&go%BW!#S:06cQ!sI&!%Vq7!s~-!-J-/SBX!s~&Y!#@K$BY!#e}/Q6gQ!sI&!%V_4!s{-2!s{1!%[Y$!#fE,Q6jQ!s<'!%VM3!sn-3!sn1[!sX%B[!sn+2tQ!s<'!sh94!x751DQAtQAvQAwQAxQAyQAzQA{QA|QA}Q!#g_<!#6A-!}X9!#5x2WQ6t!#?F,!+op'1!,4P'!+p>'<:!s/']!#h02!,^h$!-w/$w!+pM,!#gX'!#h?4!%SZ>sQ!0<t$!#h?5SB\O!,5U>!,4|$8O2!,IA-!#h[%SB]f1Q!#hN~Q6>!#IP@<B!#hN1^!#a8~!#a8%!#h2-B4Q<B!#d7~!#d7N!,76'B_Q!#kP~!#kP+[!s+,68!#gJ&;!$P`&:3O3SB`!vL-6!#kJ~!#kJ,B5!$N\$!#g3~!#g36!#j2N!xWW!'0W$B`!#RUGB`Q6HQB!&}{'!#JC+!#fp0!#frfi3S4__x!sR$3S!#A4/!#66@!#g'$9Q!#e~6!#fl$B:!#em7Q1Wf9!#:Y%a!#fb6!#eT$<~O!-^7+B<!#e~/!0AJ-:O2SBbf>!#fj9B=f;!#f`2!s@%1af9Q5gf:!#:W0c!#=<%c!sG%4_O2SBd!sG%!tB$B>Q1af8!#SC%!%+{+Be!#gE0!sN$Q2Of9f7O!#gE3SBf!#D8C!#DDN!#gN,3S!#DV-!#gT$C!w7&gQ<hf5f<fCp+0!3N?$f6f=fDf:f;fAfBfHfIfJ!+]+-!#Wg;K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$!#g<w!sV$!#g6;BK!#g6P!-o<7O2SBheQ!s&'!#`N%hO2!#Yu-CQAM!#g33BJ!#g3'BAQ!#eb$BL!y:'J!#eb,!#On~!#On2!#Xf~!#XfY!#O?O!#:lE:c!#h%4!#Ot~!#OtU!#Oj$!xy%:m!#iD$:o!#s2E!#OzaQ!#N}t!}4<J!#ix'!}/D!-k`1O2SBieQ!s&'!}&&i!}&1DQAL!%;C%6XQ1D!t29?{!~'1!wp$f!#dY5@!0'A$!#d0@@0O2SBjQ1WQ@0!#d0%k!}rkQ<wQ!+mo&!%Aw'5!#Td$3SBl!+n%GBl!$|&0EfI!#Tu,!&;1&!+n%qSB!%:r~!|X8!+]1~!+]1~!+]1O<N!#Cio!&DOHB!+j4Q!+[r41WQ=1Q!+hf~!+hfNBl!|>,!+[C@!|JIDSBn!|Mq!#^A%jQBk!#^AW!&1A130p+02n!&1A0!#^M6!s^3!/F'%!&1y0BoQ!#^Y/o!#^Y-o!#^Y6o!#^Y<!t@32!t}$O3SBp!tC1q!#E|%r!#HR%r!#^h4q!#^h<!t533!uT$!uO3s!t2&t!#I/$Bt!#^t4s!#^t9!t/&<k!sx1u!#^q7u!#^q9!sk&Bl!sk1v!#^n%v!#^n/v!#^n3!se&@a!xU5!#^k~!#^k%!%&27!#^K1!$G$'@TQ!0t3$!#]U+!#]K5B]!%w51!#]P$9O2!&1Y/!$Fs$!#]H~!%soA;C!$Bo~!$Bo6!#]E1;C!#]E~!#]EM!,#/'Q!#`D~!#`D'!#]B-!#]H'6;!%//'6J!%///Bw!#]M/!#`s~!#`s+B_Q6@!#]M~!#]M9A!#]M~!#]M+w!#]MHw!#]M~!#]M0pB013Si3T4__x!sR$3TpB!#]SK!#]V':Q!#\r6!#]V'!#\c4BbQ1Wf:!#:70!s_+<V!s_$<!#\b/!s_%<Sf?!#]:<<!#]:5!,K\$WQ<jQ!#\o%!#[z~!s+$TpB!#\$/!#[v,!#<F+!#\%$O3SBx!#Ap0!#\76!%z@,!#\7~!#\7a!%z@$!17y%2SByf7O6!#Qu;!%zL;!$kj7!%zL%f!%zL'!#>0%z!#=L$!#\h4!#S>CJ!#]G9{eQ!s&'!#SC%{!#SC0EQAK!#SCA!%g=%!#S93!#]u&@0Q2mQ@u!$F&'@uO2Q!$Du0@uO2dQ=XQBjQ1RQ@v!#^-%!#P=~!#P=~!#P=~!#P=d!#7:?!%WJ$!,;u~!,;uGSB|!#Pj`RQ1aQ=!%SH$!#Pr~!#PrCSB}Q!#OptO:Q!#3z>Bz!%:B%!~{F@!#3g%!sX+SB~eQ!s&'!~v&~!~v1>QAJQ!$xm2IQ!$Qp2HQ!$KB/FQAG!$KB2!+xL$!$KB~!$KB~!$KB:<fO3SC0!#A<G!s[%C0!$K:}34O2SC1!#t$'C1!$K:~!$K:M!+r{,O2SC2eQ!s&'=S!yL%!+rF<g03CFSC3!t'&A\!%8;+ARO3SC4O3SC5eQC5Q4iQ4L!%7m$C6QC!%Vv%C6g03DRSC7Q1Hg03E_SC8Q2k!s%u80O1SC9O1!s$WSC:Q4jQ5zQ2bQ2e!s/&!s8+!sA5!s/n4JQ2bO!+rx=SC;Q5zQ1?Q=sO1Q9OQ=sQ7s!$3}$!s<2!0VZ'C<!sD6y!sZ781!s<1!s`78:!sJF]!$4z$!s<&!%Ea5C=g03G?SC>Q2XQ=vQ>cg03HQSC?Q!%0RAg!%0R'O2QA8O5O7Q!z<%@dQC@g03I1p,2fxQ1HQC8QC:QC;QC=!t4%QA8!$>h$!t1?h!t1+SCAQ7I!#Dr,lp!&kw&jp!'fB'O6Q7KQ2X!2[e%mQ2Zg03JBQ7oQ2[O1SCBQ5z!w>$O!#o/$!s4%8DQ=pQ7oQ!1P=&1SCC!v}%!sR&m!sR+7OQ2n!s40o!s40p!s|,[!t,,8>Q!sx2s!s\,k!s/'lQ!18:$4@O2Q7oQ>w!yO%D!so'X!sg,7S!t757OQ7U!s~,lg03KQ!z@'!z&%7}!tT/7W!u2/7X!s40Y!s40Z!s4+=o!s/'p!sF-]!sT0^!tk,>!s=-`!sK,!tc&!s4&r!s/'mQCDQ1LQ5sO1SCE!t{0d!t10e!u_-!13$&eO1!{X%!{U$3!s$aSCFQ5zg03L_SCGg03Mk!16r%2m!17|+Q4JQCGO1O3SCHQC9Q!'kn$!++2'!+'y'!+'h'!+'W'>aQ!'mz58!'mz=!sB7m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=87P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=%!'tQ3!s$^Q5zQ?BQ8O!s/'S!s/'U!s/&?I!s/'M!s/'P!sJ'!s/-4JQ?B!}m%I!t15!%[Q$?BO2SCJQ!'q~$!t3%8!'ww%!s=0S!s=9O!s=%4JQCJ!#4>&QCI!t/&A;Q=sO2SCKQ=u!s4%QAFQ8]!sp&!s=/D!#3w,!sB3CQ8:!s=6B!sY>AQ8!s=7@Q7y!s=6?!sp>>Q7s!uY&K!#6q59SCLQ=V!#F+%4iQ=rg03O7SCMQ4L!,6>$2SCNQ=uQ!s9,Q!s[$O4SCO!#F2%Ng03PF!#?0+4j!#?3%!#@G,Q!#@B$CA!#?v%SC!xT$!t2$8QCOO3dQ4kg03QMSCQQ16!-H^$6f1O!,$E$KQ16f2O1f!+0s$!#c2$@s!/GH%!s/$!0s~$CR!#bb&!sI'!%Mm$!s/$0O2!sc&6f3O1!sA$!%<2&CSQC!'&p$6f4O1!t$$!sB&g03Qk!5TY%3f0n2!-xo%0012!s-%0i3U2b2pB013Ui3V2b1!s2$VpB012lSCTQ!uM4C!#c7$U!s+$VpB1!sO$Uf0Q1<Q2YQ1`Q2XO1SCV!#]>%2XO!%z<'s!sK%!uO$Q1<QCVO2O3d!2U9%e!5V^+Q8wQC6QC4!s+$!#Kb&!%b^$0!%NMEi!%NM;m!#Cr0!&]9$!%NM&CWf0O3i3W1!%a{$Wf1QC7!y;7PO7f0O6ON!2y]+1Qg03ROSCXQCWg03SZQCLO1SCY!xk%QQ2aQ!%iL$!5>t$3Tdg03V2Q=vg03W@O2QCY!#c/$eO3SCZ!vU$=Q1Y!x|%SC[!,:r$3!s5$!xV'!wJ$0!tM%XISC\!%hS%nQCWQCLO4!2{;930!#FT%n!2{;%!s@%f0Q!,6y$!u;$YS!u;&]O2O1g03Z[SC^QCW!s_$g03[h!sG&_O3!sn$O!-6z'!2yG$!v?/QCX!x3&1!x3Fj!x3<n!x81!#fx$!x3+`Q!w90!vf+!v]+3!v]8Q!vX+oQC`!vX@1!vX&o!vX:`Q!vN%QC^QC`!sy&!v?9!3$5N33!tF%31!so$SCa!3$8S32f!3$8230!3$8+o!'8p+!w&$l!3$82!w@2!#MF+!&fo,!3$82g!3$8%l!$M~-!3$8:35!{Q%b!wf1!vQ-!3$;0!yn23!ynFl!yn;!$1A$!%n`+!uT%!yn+c!yn=!t}3!ye/31QCc!ye5Ca!yN5c!yN/c!sb&!yN3!uf04!ufFm!uf<1!uk1!xA%!uf+dQCYf1!uf5!wq+6!|VA32QCd!|V@4!{6&2!|V11!v-'d!v-/d!sy&!v-1!|NP7!t>&5!|N&e!|NU6!|N54!|N+33QBp!|?0!$62$!w-2!|S3!|?3k!|?%30!|?H9!|?%f!|?J!yQ+6!yQFo!yQ<3!uS0!uI&!+@7&CYf3!yN51Yf!yH$Q!tz3!yK05!tm&7!tmE30!tm<4!tr0!w=&!{@+g!}E6e!z=+4!z='g!z=/g!tk%!z=3!uZ57!%j/$!wb$:!|0B!+J1%38!ucF1!uc<5!uh1!z#%!uc+h!}9@8!{y&6!}915!uz'h!uz/h!sP%!uz0!}7P;!t<&9!}7&i!}7U:!}758!}7,7Q@a!}716!v@6!}K3!}73o!}7&4!}7H=!xS5!}4<!yB29!yB-<!yBB9!yB&;!yBF4!yB<8p!0#g&6!v,,!yB+j!|#6i!y'+8!y''j!y'/j!tk%!y'1!u//:!u/&<!u/F5!u/<9!u41!x;%!u/+k!{K@<!z5&:!{K19!uF'k!uF/k!sP%!uF-!{IP?!t:&=!{I&l!{IU>!{I5<!{I,;!$20+:!v2$!#C&1!s<%!vM2!{l3!{X233!{X&8!{XHA!{XN!xu+<!xu&>!xuF7!xu<;!uX1!uN%!#9n'!z{4l!x[+<Q!,_J,3?!tSF8!tS<<!tX1!w$%!zJ+m!yd/mp!xz$!yd0!yO9@!yO&>!yO&n!u1+=Q1`!#n,%og03]1SCp!sP%!0N@&!$5$23=!tu1!xw%!$5$$39!$5$0O1g03^9Q2mQ1TO2SCq!ty+SCr!&Rh+!vu/!tj2!vu+@!vuF9!vu<!u'8!vu+sQCB!vu+s!uv%CH!vuDA!vu&?!~Z1>QCoQ!ve%?!ve=>!te1!|c%!ve&:!ve3Q!vX-!|%%!/X4$CrQCTQ!#Xr'\QCo!#Xj&[!#Xj2\!#Xj+o!#Xj/!#9&&Z!sM$[!5xz&<!sj$dO3QCoO3Q8wQ1=QCo!}d$!v-9C!v-&A!y}&t!v1+@f0!v0&A!v0=@!vP$!v:+!{k%!v0&<!v08SCu!v3+012rf1Q2\f0O6!tp;!3eC%3@!wx1?!vY$!tn$@!tn=!ti,!w}$!#30$!tn&;!wx?!{G1!v4-!tE,!v546Y!t<+<O2!t&=SCv!|V9!t53u!{3BD!v9&B!x'&w!sf+A!tu,B!tu9!v8$=O2SCx!zvJvQ!/\,$Cx!zk$!ta9!55z%3!55z$SCy!ta+B!ta,CQ@j!t51012ff0!#:i+!tl&3SCzfN!y22!u]JCz!uN=g03_6SC{!#=^L!3f%%3!3f%Y3!3f%43!3f%+3CQ@S!#=L+SC|p!'Y]&Ap!|t5!#5o,O<SC}!#=R0!3ex%3!3ex,SC~!#=U=!3e{IfBQC{!vFDF!vF&D!}d1CQ!5}u'!vWRE!vW5C!vW,B!yI,!vH$?O3SD0!#A70!vaBp+03:O<SD1!vf+C!s:$!vf&?!vf-D!#A=51YfE!#I-,H!vlA!{h+!zl2!u=+!tw$>O3SD3!#6<6D4Q=X!{u1!|q2D4!w,WDQD4!w-3!5@'+3AQD!#E,1!voBp+039O<O:SD!3wj$`f!{6$9!vt&!%pS,SD6!vt$SD7!vw3D!vw-!5@I5SD8O2SD9O2f0Q=XQD5QD9p!3m#$E!4iPH!wR%!un2p!yLJ!u[';g03_P!4jiI3HLbp,3HFS!~l1p!$TB&!tML!yW0D0!$QN/D:QD0Q1Tf0!${$k1!$Yj'!$CN2Q!%ljH<L!$^5+!s+%!/I{':r!2Va$3!/'40!$LIJ!tj,1!$p0-a!3P5%D;Q5gf!#=$/!sI&D;Q>D!|q'3!yl$!$K0/!#:2-Np+03LO3!$X|/O!,?1~!,?1L!wh/!&Lol!1_|G!&LM'O7SD!-<c+D<!$GMH!w~'!1L-$W!wx%!#V1$!0|/%f!$G69f0!&c\,!wk'!~0$JO3!|H$!wcgON!#3RJ!#8%%DQ1`QD:!#?W&D1O;Q=X!skRE!#8n2@S!~=1=!#8_'>QC}!5ny&QD>O1SD?!s4$LQ2Mp+03FQD>O3SD@Q2NQD>!4%<'DAO2SDBO2g03``!tlI!t<$QC}f0g03al!#4p4DQC|Q!#@N,!#4{+!#5$+!#5,+!#52+!#57+!#5<+!#5A+;Q4iQ1Cp+03DO2!s3%QC|!s1'!t7$!s3&!#:M$!s3/@!sM/?!s3/>!sM/=!s3/<!s3/;O2OPO>Q=XQD?QDBg03cQp!wl$D>p+02Ig03e!t|$E!s=&=QCqg03f!wG$EO1Q!'%6'!xC/B!#HI/SDCQ!'%B0DCQ8yQC?Q1@QCqO2SDD!%Di&Q;sQ9@QDDQ9@!t$6!{v+!t_$C!$|+1DE!&lb%2O2SDFO2SDGQ1WQDF!tD$E!2?,'!#@F'lf0Q2mg03g\!#Up'DH!'Mc+!tI7!#C#$!tI3I!'$v$!'&?'DIQ@!&U:%p+01bf2Q!''f$!ta2@uO2SDJO2SDK!~}%!sG22!''Q&DLQ94QDGQDK!sk4}O2SDM!''A$DGQDG!''A%DGO!''A&!s=$!''AEDFQD!2CI&DFO2QDJQDM!''A_A0QDEQDE!s|'E!#Uf'!s=$!'&h+!'&//DL!#=ykA3Q!&sI9!xD+Sp+03QO3!&sXE@!&sX'cfgfop+02!|E$F!&sXxpB!&sQ$!s-$=p!&sQ,!v>l@lQ!'F^&!v/+Op+03MO3SDN!%=;,SDO!'Fs?DN!$q'0_fcfkflp!4'@%3B!'FsxSDPQ8wQ9@Q2mQ9@!}r&DC!~P+!'=]%012l!vTf!1l]4@oQ!'=`0!vf+!y1$OO3SDQO!'=r9DQ!vS1efnp+02!wH$D!'=r~!'=r%!vL&=!#4;%!-TQ$eQDDQDHO6SDSO8!,_5$D@QDAg03i2!#<r&!#8f,p+02EQDPQDS!wR03EQ2M!wR-!-^Y$lg03j!5\6%!$Bx&1DQ1DO2SDTQ=u!#3i%!3G6$!6A/1!3F~+DUO2QDU!$AA$DTO1O3!u?%!%F?s!{_&!{\M!{Z4!/4zr!%I6%D=O2SDVeQDV!0=ulB|QB}!{6/DN!%?XJ!v'ID!v'tQDRQ5RO2e!s2&3<O2eO7!z>'!{D$3!{<+O9!#@J+2Q!#@/1!3_s%O2O2g03kZ!{D%3GQ1`QDIO1!#|-$F!'>w%5!#7:/DAe!'$y$i3X4HBT!&D:$Xi3Y3H!%Q_$3Y!|Z$7QD8!'bo&!#Uo&B!6cu+21O1!-T:$DWO2SDXQ1`!2f5$DYO3SDZ!s_;1r!s_+[O2SD\Q!sW%]!sW<3!sW+^O2SD_Q1`Q;[Q1~!$`#'2O1SD`O3SDa!sl<[!sl+bO2SDc!sl'w!sl1dO3SDe!ul<!tZ,fO2SDgQ1`Q3fO1SDhO3SDi!s_2=!uY$j!-YZ$Dk!sD3!uF$l!-YI$Dm!tC82<!t>&nO2SDoQ2=O3SDp!sR9?!sR&qO2SDrQ1`p+039O1O3SDs!tK3aO2SDt!-Z?$Du!sw9@!sw&vO2SDwQ2AO3SDx!sR9B!sR&yO2SDzQ2DO3SD{!tD3dO2SD|!-[-$D}!sA0gO2SD~!-Zr/E0O2SE1O2SE2O2SE3O2SE4O2SE5O2SE6O2SE7O2SE8O2SE9O2SE:O2SE;O2SE!0Os&!t1-YO2SE!#wp$OQ1PQD6O2!t7%>!yO<2Q2;O!{T+E?O2SE@Q1`Q!+R<$!si,A!sf85d!sa+BO2SE!#bb$T!sY%DO2SEE!,Hf$DZQE<g03lhSEFQ1=Q!|b%!#w}'E!#w}E>!#w};!#]u1!#OU$!#w}&EGg03mFSEHQCFQDWO2O2O1QDYf>QDWO!'Rk$=QD!v]$IO6QDZ!#u<%DY!uh$KQ1=f0!~$$pB012rSEJQEI!v/&DY!s@$eSEKQ1YfC!t0$f0O6i3Z1!$vD$Z!ux$]QE;Q!us&!-]f&EGQ!te&[!te0[O1Q!tZ%]!tZ,EJQ!t2+[!t2%!t,-aQE:!t,'_!t,4^!t,'`f>QD^!ul,`O2SELO6QDa!t8'`!ul0`!ul'QEL!ui'`!s=$e!tZ&^!tZ4eQE9!tZ'c!tZ4b!tZ'df>QDb!tZ,dO2SEMO6QDe!tZ'd!tZ0d!tZ,M!tZ'd!s=$!tZ'b!tZ4iQE8!tZ'g!tZ4f!tZ'hf>QDf!tZ,hO2SENO6QDi!tZ'h!tZ0h!tZ,N!tZ'h!s=$!tZ'f!tZ4kQE7!st&!#hO$EQ=[O2!s~/1q!s~'p+031QDjf:Q=[Q4i!$TE$Q=[Q5zQ2aQD^!s/'!s8+b!s/&!~>,b!}V&!s?4k!s?1DW!s/&=Y!s/&EB!s/'?!sJ'fQ4JQ2a!$m}8SEO!#=L$O6!ub$mQE6!ub3^!ub2x!ub/0QDlf:Q=^!ub-^Q!s|2pQE5!s|2Dn!s|12=!s|-2lQDof:QDn!s|,Dn!s|3sQE4!s|3q!tz2`p+03:!#Gj'!t'$kQDrf:QDq!t'-q!t'3uQE3!v#3a!u%20!s|/oQDtf:Q=a!v#-a!s|3xQE2!u%3v!s|2A!s|/jQDwf:QDv!tz-v!s|3{QE1!s|3y!s|2D!s|/iQDzf:QDy!s|-y!s|3}QE0!ux3d!s|28!s|/nQD|f:Q=d!ux-d!s|/!ss2g!wr4!#<S&!sz,mQD~f:Q=g!sz-g!sz-!'Fl2!s$,Q=XQE>QEE!#3M%E=!#3M2=Y!sj$1!#e8%2O!-fH$3>O2Q7|O2O1SEPf>Q=Y!#3g'EP!u?$!#3?$E!s6$!y<+!sk1?!sk&SEQO1SER!u`1!#>&%C~!#=?$!uf%g03nPSESQ1D!sw'`QEQ!#>V&2O2SET!#[X%1!0Pl%Q1`O2SEU!#mDb!&_l`!&mm$5J!&mm%|O!%WP$!-9U$BQ=I!#r$I!uP$!#qn&!vi$f0!vf&!u|&=J!#qU+f0p+03J!&`=g8!xB'R!w;$TO1!#8`'=Y!#8`2EAQED!ym'@!ym3E?!ym,!%J8$!&?u$>Q9zO2Q>wO2!0R9%CEO2SEV!z$%Wf>QE?!z$,W!z$/@QEW!z$/!s~/?!s~,SEXQEVO2SEYO1SEZ!z32!#DL$!z31Q!z-3Y!#Ds&!z-$[QEUQ6ZQ!t#&!+pu+EVQ1TO3SE\O!+pu'!t`'@!t`/]!s>%QEVQ2tQE]!sn$!%g_$!s3+O!#}c%Q6`!s;'Q!+pw$!uD%^!#Q,%!%gj'!t6%A!t6/_!sR&`!sb%E`!t&&!t$'cQ!sI&!sD$!u4$!#HZ$!s4$!s}/B!s}/a!s}&bO2Q1RQEbQ!%gE2!sI&QE!%gE0!sr%C!sr/c!tN&!%g?/!s<'E!%g?0!se%D!se/d!sO&d!se+2tQ!s<'!s_2E!z'-!sF'!'2ZL!%n;L!%h/L!+azX!#4y4!2A_$4@!2_'$4C!y?&9zO!%Iz/!2AN/4@!2^{@!sb/124!#6,0!#cF3!tP%CE!2`U-!s4$E^!tP<CE!tP@EV!tP1!%M#A!+d$Dz!&JV+v!s[$LQ=yO1O2Q6!$}u&!'3t,:W!&JR+!sa$5{Q;P!&d<3O!+dM@2!s6&=5!&JB-!3~N3!'3}&6!+d;g!%hnB!2`|15s!#RD$!08i&!%J4_!0U-%\Q1DQ32O2SEf!%J1GEfQ6HQ!tR+!%gN^!0l7UEe!0l%1!%V8H!%h3%!0Sp$cQ9vO3Q?5O!'283E!',3%Ef!%hZd!/py<:[!0<q`:]!0<G^;l!+2CN]Q71!$4L,!%PS&!'0L0!%Y}~N!#3UA!#<N$!3w4&!#;}/E\!0o/'!#=|-f3!#9V,!#=v&f2O2!+e@/<OQ@^Q;J!s`%f5!#?@%!/a0$!&F=,3!#65-!s+8!%ZU[f0!&c/-f[!$-D$!&c+,41f\f`fap!6@y&Pp+031!#sD/!4AGdv!s+$w!s+$xi3[2r!'/>$[i3\2q!s2%\i3]3H2!s3%]i3^3H2!#za$^i3_3H2!'/W$_i3`3H!%iF$3`i3a3H1!%ie$ai3b2r!sY%bi3c2q!s2%ci3d3H!'^]%di3e3H!'^{%ei3f3H!'_A%fi3g3H!'__%gi3h3H!'_}%h!s+$!%k\~!%k\?!#Hk+ZQ1`QE[!#Hk,E?!#Hk/!#Hb%C!#Hb3B!#OQ,TO1f>QEBO!#H:&!#d+&2SEgO6QED!#O9,T!$1%%!#Gl+!#dW$!#Gd&g!tj&!sR+!sG'!to'B!to/!#;1%D7e!$Ew$f<f1g03nmf1QEOQ2dQ4kf0O5O2i3i2HrpB013i!t:$0!#R9+i3j3Hms!sy$ji3k4__r!vP$3k!s:%!vV%!s8'0!sL$l4Hinv!s4$l!#q=$n2111000010121!'2A,ei3m3Hf!tL%m!sSEn2HR!sR$n!sRC!s+$2!sL'0!sL-123!sL$212ti3o5Hacc!uX%oi3p4Hac!uX%pi3q4Hso!u`%qi3r3Hf!yK$3ri3s3Hv!s3%si3t5Hpin!sk%ti3u4Hsc!|E%ui3v3Hs!sx%vi3w3BS!%]g$wi3x2V!s2%xi3y4Hsa'!s4$yi3z3Ht!vt%zi3{2H!s2%{i3|3Htm!s3$|i3}4Htt!sZ%}i3~4HS8!s4%~i404HRS!{=$40i414HRF!|;$41i424HRS!s4%2i434HA!sB&3i445HAS5!sm$44i454HA!sQ&5i462BF!s2$6i472BS!s2$7i485AP_F!}O$48i49!s5$!sD%9i4:5AP_S!sD%:i4;3HfPpB014;i4<3HfS!s3$<!wr+0!xl:4=2_H!sR$=!sRE>3HFf!sS$>!sSE?4Hsp'!sT$?!sT?2!sT$@3Cmc!sS$@i4A5Cstat!s5$A!t8EB4Cop!sT%B!z[7!sT1C3Chm!sS$C!sSED3Chl!sS$D!sSEE3CBC!sS$E!sSEF3CD!wx%F!}YD4G3CH!sS%G!sSEH3CDL!sS$H!tUEI3CF!u&%I!sS=i4J1C!z%$Ji4K3_H1!sX$Ki4L2M!tf%L!t9EM2M!zT%M!sREN3_H!s3$4N!sSC!sL$=!syEO3HT!v5%O!sSEP3Har!sS$P!tNG3v!w]?213@!tt%i4Q2HD!s2$Q!tSER4HPB!|P%R!sTES3HS!sS%S!x8?T3HL!#48$Ti4U2MF!sY$Ui4V3HAG!s3$V!sf+!}%<W3HR!yM%W!sSEX2HB!sR$X!vD+!sR4i4Y3HSZ!tg$Yi4Z4C336!s[$Zi4[4C288!s4$[!si=!t='\4C3!#H9$4\!w]?!sT%]4C344!sT$]!x3A!z%&Ki4^4HAG!z]%^!uuC!sL$N!sLH=!uR?!#5}$_3P12!sS$_i4`2P5!s2$`i4a3P2!s3%ai4b3P1!uI%bi4c2P9!s2$ci4d3P!#KQ$4di4e3P2!~#%ei4f3P2!sY%fi4g3P2!uU%gi4h3P1!t$%hi4i2Hn!s2$ii4j3H!#6G%ji4k3HLh!s3$ki4l2H!y`%li4m2HZ!s2$mi4n2H!yK%ni4o2M!s2%oi4p2S!}P%pi4q2O!s2%qi4r2!#6N%ri4s2!#6,%si4t2HM!s2$ti4u2H!sV%ui4v2!#5|%vi4w2!#5[%wi4x2!#5:%xpB012ki4y2m!uq%yi4z4regs!s4$zo").
Qed.




Definition GL : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1028)).
Definition GBd : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x10e4)).
Definition btCa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [GL; GBd] [].


Definition VBa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 2 ^ 63); (36%nat, 600); (37%nat, 16);
   (38%nat, 2 ^ 64); (39%nat, 600); (40%nat, 2 ^ 64)].
Definition GAP : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 573); (6, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 573); (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ESub (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 573) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34)); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34) 2);
   (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3008)); (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33); (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37); (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36);
   (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35)].



Definition GAR : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34)));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34))))].
Definition CLOBA : list reg := [10; 16; 17; 18; 19; 22; 23; 26; 29; 30]%bv.


Definition GLB (R : bvmap 5 word) (MC h ovf n bits : Z) : Prop :=
  GLR R MC h ovf /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (4 * n) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (T + 4 * n)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0.

Definition GLX (R : bvmap 5 word) (MC h ovf n bits : Z) : Prop :=
  GLR R MC h ovf /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (xbits n) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (4 * n) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (T + 4 * n)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0.

Local Ltac gregs2 HR Hfr := unfold GLB, GLR, GBASE; bt_regs_of HR Hfr.


Local Ltac if_red :=
  repeat match goal with
         | |- context C [if true then ?a else ?b] => let G := context C [a] in change G
         | |- context C [if false then ?a else ?b] => let G := context C [b] in change G
         end.


Local Ltac ubsg Vh Vn Vd :=
  lazymatch goal with
  | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _ |- _ => fail
  | |- _ => cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; rewrite ?Vh, ?Vn, ?Vd;
            repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
            first [ lia | cbn; lia | cbn; discriminate ]
  end.


Local Ltac gfin Vh Vn Vd :=
  try (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF]; rewrite ?Vh, ?Vn, ?Vd;
       repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
       first [ reflexivity | lia
             | f_equal; repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
             | f_equal; Z.div_mod_to_equations; lia ]).

Lemma gA : forall regs m1 m FC DL HP HL HM DP BC OL SL MC h ovf,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> GFR m1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len HP = 573 -> 1 <= h <= 572 -> 0 <= MC < 600 -> 0 <= ovf < 600 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get HP h < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get HP h) < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DL i < 65536) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DL = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  GLR regs MC h ovf ->
  let n := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get HP h in
  let ld := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DL n) in
  let bits := if ML <=? ld then ML else ld + 1 in
  let ovf' := if ML <=? ld then ovf + 1 else ovf in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1034)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if MC <? n then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1028)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x10e4)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U FC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set DL n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 bits)) HP HL HM DP BC OL SL MC)
    /\ (if MC <? n then GLR R MC h ovf' else GLB R MC h ovf' n bits)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBA = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HH HLb HRF HRS HS8 Hcf Hsa Htt mem ra.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC h ovf HC HZ HG HLh Hh Hmc Hov Rn Rd RDL LDL HR0. cbv zeta.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (GFR_keep m1 m HAG0 HG) as (C344 & C328 & C288 & C336).
  clear HAG0.
  open_ci HC HZ.
  pose proof HR0 as ((P13 & P6 & P1 & P7 & P31 & P20 & P24 & P14 & P25 & P21 & P5 & P12 & P27 & P9) & P15 & P28 & P26).
  pose proof ml_rangeA as Hml.
  assert (Vh : hv HP h = arr_get HP h) by (apply hv_get; lia).
  assert (Vn : pb DL (arr_get HP h) = arr_get DL (arr_get HP h))
    by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]).
  assert (Vd : pb DL (arr_get DL (arr_get HP h)) = arr_get DL (arr_get DL (arr_get HP h)))
    by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]).

  assert (Vn' : pb DL (hv HP h) = arr_get DL (arr_get HP h)) by (rewrite Vh; exact Vn).
  pose proof (RDL (arr_get HP h) Rn) as Vnn.
  pose proof (RDL (arr_get DL (arr_get HP h)) Rd) as Vdd.

  assert (P7' : getr regs 7 = zw (2 ^ 64 - 1 - T)).
  { rewrite P7. rewrite <- (zw_mod (Z.lxor T (-1))). rewrite lxor_m1_mod64 by lia. reflexivity. }
  destruct (Z.leb_spec ML (arr_get DL (arr_get DL (arr_get HP h)))) as [Cb|Cb];
    destruct (Z.ltb_spec MC (arr_get HP h)) as [Cl|Cl]; if_red.
  - (run_open btCa VBa 64%nat
        [false; false; false; false; false; false; false; false; true; false; false; true]
        GAR GAP [S; T; h; sa; MC; ML; 2 ^ 64 - 1 - (S + 3008); ovf; 2 ^ 64 - 1 - T] FC DL HP DP BC).
    6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
    66-73: go_k.
    63-65: go_o.
    62: go_o.
    61: go_o.
    59-60: go_o.
    58: go_k.
    57: go_o.
    56: go_k.
    55: go_o.
    50-54: go_k.
    14-49: go_o.
    10-13: go_o.
    7-9: go_o.
    1-6: go_o.
    3: (try vclose).
    2: (try vclose).
    1: (try vclose).
    all: try ubsg Vh Vn Vd.
    nf_in Hms. rewrite ?Vh, ?Vn, ?Vd in Hms.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)] ltac:(split; [gregs2 HR Hfr | bt_fr_weak Hfr]).
    all: gfin Vh Vn Vd.
  - (run_open btCa VBa 64%nat
        [false; false; false; false; false; false; false; false; true; false; false; false]
        GAR GAP [S; T; h; sa; MC; ML; 2 ^ 64 - 1 - (S + 3008); ovf; 2 ^ 64 - 1 - T] FC DL HP DP BC).
    6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
    66-73: go_k.
    63-65: go_o.
    62: go_o.
    61: go_o.
    59-60: go_o.
    58: go_k.
    57: go_o.
    56: go_k.
    55: go_o.
    50-54: go_k.
    14-49: go_o.
    10-13: go_o.
    7-9: go_o.
    1-6: go_o.
    3: (try vclose).
    2: (try vclose).
    1: (try vclose).
    all: try ubsg Vh Vn Vd.
    nf_in Hms. rewrite ?Vh, ?Vn, ?Vd in Hms.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)] ltac:(split; [gregs2 HR Hfr | bt_fr_weak Hfr]).
    all: gfin Vh Vn Vd.
  - (run_open btCa VBa 64%nat
        [false; false; false; false; false; false; false; false; false; false; true]
        GAR GAP [S; T; h; sa; MC; ML; 2 ^ 64 - 1 - (S + 3008); ovf; 2 ^ 64 - 1 - T] FC DL HP DP BC).
    6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
    65-72: go_k.
    62-64: go_o.
    61: go_o.
    60: go_o.
    58-59: go_o.
    57: go_k.
    56: go_o.
    55: go_k.
    54: go_o.
    49-53: go_k.
    14-48: go_o.
    10-13: go_o.
    7-9: go_o.
    1-6: go_o.
    3: (try vclose).
    2: (try vclose).
    1: (try vclose).
    all: try ubsg Vh Vn Vd.
    nf_in Hms. rewrite ?Vh, ?Vn, ?Vd in Hms.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)] ltac:(split; [gregs2 HR Hfr | bt_fr_weak Hfr]).
    all: gfin Vh Vn Vd.
  - (run_open btCa VBa 64%nat
        [false; false; false; false; false; false; false; false; false; false; false]
        GAR GAP [S; T; h; sa; MC; ML; 2 ^ 64 - 1 - (S + 3008); ovf; 2 ^ 64 - 1 - T] FC DL HP DP BC).
    6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
    65-72: go_k.
    62-64: go_o.
    61: go_o.
    60: go_o.
    58-59: go_o.
    57: go_k.
    56: go_o.
    55: go_k.
    54: go_o.
    49-53: go_k.
    14-48: go_o.
    10-13: go_o.
    7-9: go_o.
    1-6: go_o.
    3: (try vclose).
    2: (try vclose).
    1: (try vclose).
    all: try ubsg Vh Vn Vd.
    nf_in Hms. rewrite ?Vh, ?Vn, ?Vd in Hms.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)] ltac:(split; [gregs2 HR Hfr | bt_fr_weak Hfr]).
    all: gfin Vh Vn Vd.
Qed.

End Walk.
End FXG.
