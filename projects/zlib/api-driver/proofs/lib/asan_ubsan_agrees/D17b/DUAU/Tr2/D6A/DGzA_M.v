
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_R0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DGzA_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DGzA_9.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DGzA_M () := KReplay.lz_vm "#%]wC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF6a!w}25Logic3and!vJp!uJ+5FRMSD!t$w4SPL!t#x7SPLD176!t&n6DGzA_95EXSP0!s~tJ!s~$L!xH82eq00C8!}?[PropExec4getrK!~sD!#40=1Z!#4%-!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!sC=add!sC=div!sC=powC!#5dw9ds_gzhea!th=2le!w]@1!thyCds_pending_buf_size!tr>t!tTy:!v>$index!t/l8GzHeader8gzh_hcrc!#7VrApiF6a:gzx_cellsA!vW<6modulo!|%_6MemRel4cell!#4JnSegs6a8s6a_segsK!#>n:3nat!~z4!sE21!x'ztext!}l=opp!tF{ime!t%u6gzh_os!t#u=gzh_extra_len!{Ty8gzx_bufA!u5u9!u5+!xZ<4land!uO~strA!ybzna!ybw;gzh_comment!#?@9x00I!#3~Z4LibA5ExecF7mstepsF!#@6gmkst!#4st7s6a_rom!#6ee9!s7$_out!#5H;4list02!#Mw;4prod00K!sFA1!t-B!#>5y;set!#<`s!t05!#?@%!wW_8DSLayout6p_strm!w6=bool00!t:_9!#EU$Tac6reg_inK!t;A2!#Qnw<region_facts!vYh8p_windo!#Gx=mul!#Fy|w!#E,$!xtjprev!srkhead!uny<ds_hash!uqm=p!#Hx-!u+y>ds_lit_buf!u-dZ!w,'zp_ou!#CG<6of_natC!#]@;length!#K@ycs_out_rev!t/y7ds_strm!y|zcs_avail!w$$!wtg5zp_in!t|l6ZIface7arr_len!u|y8cs_input!#76w5dsh_K!#`{x6dka_fr!u-x9dsh_flush!u2~hiC;!t'h7!z=%A:HIGHMEM_LO!{6\3D6S@DeflSlow6_1_free6wf_lbs!w1x6dsh_wfI!#R|?0C4!#5X%5Lists4List2I!#Ngy;gzx_r!#W>%!#cRnKitDA@disj_zrf_of_gzxD!#YR}apartA!#IKe<!u'$franges!u#y<!w<$egionsAC!#l37notI!#Ij@!#JR<!#qk&1!{+sPremA8nul_lenA!#PX8or!#H+]!}I+BlkApi6!}I$3ZRF!u@x7gzx_shA!t'x:aslice_ok!zS]!#S_,3rng!#6BjShadowA3shz!#<X[!sy,6DAUImg5pseg!|>o8Callee6a8!sS$wi!#5Yn9!t'%F6a<win_shad_!w$n!#:D%8amem!s~n9!x$%WrA3sh!#Ne34Znat5Nat2Z9is_nonneg!#9D'9micromega9SatDivModCZ_mod!sP&!sWJdiv!sW2!#I$:>pow_po!tX'!#357!#s7$0!sj<:pow!sf+!tg4:ZM!s1';!s_%!vz$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#83<uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!#=%C2!x}<8B!v7&!sH6!{N-CZ!sT$Checker_sound!#|y72eq!#am>bool01!t:A=!t:0!sR6!|D&4fi!#k6o!#Dl%6shz_mD!x+I5!~Q@1!tlu9shz_shz0D!#CG78eq_ind_!vU,!#7L'div9Zplus_mod!#=jq4shz0!ucu7cell_m!ua97and_!#4y4!sC%5False!#F'3!#D[+2!s@<1!t<86!vw%!vu88Zmod_0_l!#I}^7BitsLib2BR!#Olw2Fd!s~yRZ!#er}!#g?$!#^:{p!#_@~!#f>$!#P$d5cells!#^3wge!#_~h;zsl_scalars!swh9zsl!#^ts<!#OI,a:zsl_outA!$@yo!#Yl,RZmisc!t&x3CST!v6{5rod!v1z3GD!$3+f6mapped!#6kf6BR!#hjc!#oh&;d!{jj!sw':dsl_array!~[m9TreeM!s0$tree_len!t{i9dsl_pendA!suh8dsl_SIZE!#U0nRtCellsA9rt!$:r&!#[x^3DS68ds6!tv%!#5Lf8z!ul'!#B}h6StackA8stk_!#C$m5AUB218Ck6aStmt<ck_tabs_!#D3q!$PE-r!#Y~p!t%-!$$_%s_amem!#5Mw8!#4^$_i!#L95;ZifyClasses;rew_iff_rev!#EZ2Peano2lt!siB5mkrel!#Z@=6inj_l!#zm<3fs!sC-!#ly$7ListDef3nth!s_=snd!$MV@;bv_unsigne!#Ntu<ds6a!$KM%D!t,u=!t,&indexD!#:ce:fields_nth!#8{ll!s1$!#7#lvals!#rv69nth_error!$@[<ones!sD<9land_one!$Ha,!z'16Forall02I!w2_!$5I$8sidecond!$6?`!st+c_deno!w-`!$73+3mkE!|d=app!t5i6NoVals!ssi2F!$:$i3F0'K!xOo5!st_!$Z?,4e!#`t$!sto3!stp:!stp1!wLp1K!$n3?5Instr;branch_!sX&!tNo3!stf6!#>V$!uBV!yLq;!|xi=symex_read_l!$^C<9mod_small!sI<7div_mo!$`{<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_!$Xv-!sL5!#_i$!sL%!#A[@9and_morph!sOB6eq_iff!#e?8!#C/$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#D,DappK!#j|?!#t`/2!#i\C5Psatz!#r'7!sO8!sxL5!sOK7!uFN1!s{K4!#pd=3Pol!$m]A3!#le?!#t`F7!#mvH!#r\E5!sIE4!$W|d3rdnC!#5-h2ed!%#{:?!s<26BvBase=bytes_le_to_Z!#Ncn!#n~$Sym6sh0_r!#jAx8apart_ij!v_`FillWinMem5!sv$!#Wb_!$4\3:zr!$8%&!|~N3!vNn7DGzA_R06DGS_lG!#J7B1!#IAe9scs!#IBn=!tj%_of_rev!#sh73and!u2a!t=,7pins_okI!#?Vn0!~Dkvv!u\i8vb_go!#L&k8f!sup7rg!su$I!#EHl!#Q[f7flat_ok!sqf6sok_ok!#YJoGzA_M:sh_top_leS!#8^J>Riscv!sE+8store!u]b!x:,>!#GJ$!s{'I!#_j8!$8F5!#_G3e!#C/A7!#`y%!$[}<to_na!#4Ei8!zb&!{Y]!$CX,6acc_in!sqg<rng_acc_litZ!ua_7!ua%F7accs!x}b!sr'8run_accs!#PZe3cfg01!#3%e5aview!$lvj;entry!%?k$!vQg<!|N$F!$8+%!ude9sym!%AY%!v[g6s!uf$00K!srm!tfg!u]-!#8If3run!%E#=N00!#kn@5bv_eq!#9zfregs!#9zj_reg!#=Ijchang!$##`!st-sr_pi!#|4`!~<'sr_id!vMginv!w?i4s_pc!snf9mem!#H8d!vF+_log!#R2[7CatExec6wbytes!#QBRZ_to_le_!sc$!$FB9x!#Kea!#s&$>!s7$!$qx%flC>!sxZ!#B`;3FXG4Walk>DI_s!%%j'E!t8~!t8&!$x:%!#wPu<AF_!xG%_ZD!y:dD!$wE$_!xc0!xIf:in!$f&u!uy'frame_keep3D!x:~;spill!t6$!$Jl<tra!#5sg6s!$?Uc!#7[+:!%/$$_sub".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac symex_read_hook ::= sh_rd.

Lemma sh_top_leS : forall x, x <= 2 ^ 64 -> x / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof. intros x Hx. assert (x / 2 ^ 3 <= 2 ^ 61) by (apply Z.div_le_upper_bound; lia). lia. Qed.
Lemma sh_bot_leS : forall x, 0 <= x -> 0 <= x / 2 ^ 3 + 2147450880.
Proof. intros x Hx. assert (0 <= x / 2 ^ 3) by (apply Z.div_pos; lia). lia. Qed.
#[local] Ltac symex_auto ::=
  try solve [ lazymatch goal with
              | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (sh_top_leS x); lia
              | |- 0 <= ?x / 2 ^ 3 + 2147450880 => apply (sh_bot_leS x); lia
              end
            | assumption
            | reflexivity
            | (lazymatch goal with |- ?G => symex_arith_prop G end); lia
            | symex_ret_auto
            | symex_read_auto
            | symex_store_auto
            | symex_sok_auto
            | lia
            | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 256).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a.
Hypothesis HF : DKF RNG K S sp p zp ds.


Hypothesis HKM : forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
  AHEAPa L RNG st LB m'.

Hypothesis CRCNF : crc32_null_run6aF.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HROMI : forall m, ROM m -> Mem.mem_inv s6a_segs m.


Hypothesis HKW : DEFL_FR6a + 112 + 4096 <= K.
Let HH : DKH ROM mem S p zp ds flush ra sp K DEFL_FR6a := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
Local Abbreviation STMT := (dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).
Local Abbreviation DREG := (dregA S p flush sp).

Let FRf : rng RNG (sp - K) K := ltac:(eapply FRfD; eassumption).

Let FRi : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) := ltac:(eapply FRiD; eassumption).
Let FRs : rng RNG S 5968 := ltac:(eapply FRsD; eassumption).
Let FRp : rng RNG (p_pending_buf p) (ds_lit_bufsize ds * 4) := ltac:(eapply FRpD; eassumption).
Let FRz : rng RNG strm 112 := ltac:(eapply FRzD; eassumption).
Let FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) :=
  ltac:(eapply FRsdD; eassumption).
Let FRpd : rng RNG (p_pending_buf p / 2 ^ 3 + 2147450880)
             ((p_pending_buf p + ds_lit_bufsize ds * 4 - 1) / 2 ^ 3 - p_pending_buf p / 2 ^ 3 + 1) :=
  ltac:(eapply FRpdD; eassumption).
Let FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1) :=
  ltac:(eapply FRzdD; eassumption).
Let FRis : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) := ltac:(eapply FRisD; eassumption).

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
             lazymatch T with @id _ _ => fail | _ => idtac end;
             tryif is_arithZ T then change (id T) in H else clear H
         end;
  repeat match goal with H : @id _ ?T |- _ => change T in H end.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].

Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.



Local Ltac apart_close :=
  lazymatch goal with |- _ \/ _ => idtac end;
  let A01 := fresh "A" in let A05 := fresh "A" in let A06 := fresh "A" in
  let A15 := fresh "A" in let A16 := fresh "A" in let A56 := fresh "A" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56; lia.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc
            | spill_rd
            | apart_close ].

Local Ltac side_fast :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => first [ apply (sh_top_leS x); lia | side_closer ]
  | |- 0 <= ?x / 2 ^ 3 + 2147450880 => first [ apply (sh_bot_leS x); lia | side_closer ]
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCA in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_fast
  end.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.


Local Ltac reg1 HR Hfr :=
  first [ lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].


Local Ltac dreg_at HREG r v H := pose proof (HREG r v ltac:(cbn [dreg_of app In]; tauto)) as H.


Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | first [reflexivity | lia] | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | first [reflexivity | lia] | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end ]);
  try assumption.



Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].

Local Ltac clear_band := repeat match goal with H : _ \/ _ |- _ =>
  match type of H with context [17594333495296] => clear H end end.
Local Ltac gzsc :=
  first [ reflexivity | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; lia_nd0) | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; clear_band; lia) | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status;
          lia
        | vm_compute; reflexivity ].


Local Ltac in_zrf :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold ZRF, ds6_SIZE, zsl_SIZE; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; first [ (clear - Hx; lia) | lia_nd0 | (clear_band; lia) | lia ].


Local Ltac kit_side :=
  lazymatch goal with
  | |- DKHA _ _ _ _ _ _ _ _ _ _ _ => exact HA
  | |- DKF _ _ _ _ _ _ _ => exact HF
  | |- DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ => idtac
  | |- AF6a _ _ _ _ _ _ _ _ => idtac
  | |- FRMSD _ _ _ /\ _ => idtac
  | |- forall x, _ <= x < _ -> in_franges _ x => in_zrf
  | |- _ <= _ \/ _ <= _ => rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; first [ lia_nd0 | (clear_band; lia) | lia ]
  | |- _ => first [ (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia_nd0) | gzsc | (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia) ]
  end.


Local Ltac af_chain := repeat (eapply AF_wbytes_ZD; kit_side).
Local Ltac fr_chain := repeat (eapply frame_keep3D; kit_side).


Local Ltac aparts :=
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.


Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variables (G E N C : Z) (gzh : gz_header).
Hypothesis HGX : gzx_cellsA mem G E N C gzh.
Hypothesis HGA : gzx_apartA S p zp ds sp K L G E N C gzh.
Hypothesis HGS : DeflPremA.gzx_shA mem RNG G E N C gzh.

Let FRg : rng RNG G 80 := ltac:(pose proof HGS as ((_ & _ & H & _) & _); exact H).
Let FRgd : rng RNG (G / 2 ^ 3 + 2147450880) ((G + 80 - 1) / 2 ^ 3 - G / 2 ^ 3 + 1) :=
  ltac:(pose proof HGS as ((_ & _ & _ & H) & _); pose proof HGX as (G0 & _);
        exact (wsr_divK RNG G 80 ltac:(lia) ltac:(lia) H)).

Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [G] => eapply (rng_acc_litZ _ _ _ _ _ _ FRgd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [G] => acc_by FRg
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.


Local Ltac apart_closeB :=
  lazymatch goal with |- _ \/ _ => idtac end;

  first [ pose proof (DGS_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA); lia
        | match goal with H : 12 <= ds_lit_bufsize ds * 4 |- _ =>
            pose proof (DGP_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA ltac:(lia)); lia end
        | pose proof (DGZ_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA); lia
        | pose proof (DGF_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA
                        ltac:(pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA); unfold DEFL_FR6a in *; lia)); lia
        | let A := fresh "A" in apartF 1%nat 5%nat A; lia
        | let A := fresh "A" in apartF 0%nat 1%nat A; lia
        | let A := fresh "A" in apartF 0%nat 5%nat A; lia
        | let A := fresh "A" in apartF 0%nat 6%nat A; lia
        | let A := fresh "A" in apartF 1%nat 6%nat A; lia
        | let A := fresh "A" in apartF 5%nat 6%nat A; lia
        | aparts; lia ].

Local Ltac side_closerB :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc
            | spill_rd
            | div_lia0
            | apart_closeB ].


Hypothesis HGd : ds_gzhead ds = G.




Definition dgCC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1804)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x19f4));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32_z; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending] [].

Local Ltac run_genC pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCC in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closerB
  end.
Local Ltac has_dn P :=
  lazymatch P with
  | _ \/ _ => idtac
  | ~ _ => idtac
  | ?A /\ ?B => first [ has_dn A | has_dn B ]
  end.
Local Ltac dhide := repeat match goal with H : ?P |- _ => has_dn P; change (id P) in H end.
Local Ltac dshow := repeat match goal with H : id ?P |- _ => change P in H end.
Local Ltac dstg tac :=
  first [ solve [ tac ]
        | match goal with H : id ?P |- _ => change P in H; solve [ tac ] end
        | solve [ dshow; tac ] ].
Local Ltac sfo_sc_o := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_pins_o := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_vb_o := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_fb_o := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_o := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_acc_o := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac dU1 tac :=
  lazymatch goal with
  | |- exists (_ : bvmap 5 word), _ => idtac
  | |- acc_in _ _ => dstg ltac:(first [ solve [ symexF_acc ] | solve [ tac ] ])
  | |- _ => dstg ltac:(first [ solve [ symex_auto ]
                            | solve [ try (split; [lia|]); try (split; [lia|]); symex_auto ]
                            | solve [ intros; symex_cbn; solve [ auto | split; auto | lia ] ]
                            | solve [ tac ] ])
  end.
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
Local Ltac run_genC_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCC in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac dG1_old :=
  first [ solve [ symex_auto ]
        | solve [ try (split; [lia|]); try (split; [lia|]); symex_auto ]
        | solve [ intros; symex_cbn; solve [ auto | split; auto | lia ] ]
        | side_closerB ].
Local Ltac dG1 :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- acc_in _ _ => first [ solve [ symexF_acc ] | side_closerB ]
  | |- @ex _ _ => first [ solve [ spill_rd ] | dG1_old ]
  | |- _ \/ _ => first [ solve [ lazymatch goal with |- context [_ / 2 ^ 3] => div_lia0 | |- _ => apart_closeB end ] | dG1_old ]
  | |- _ => dG1_old
  end.


Local Ltac open_rec HDI m1 m Y :=
  let DA := fresh "DA" in
  assert (DA : forall o (w : nat), In (o, Z.of_nat w) gzx_rcellsA ->
                 disj_franges (ZRF K S sp p zp ds) (G + o) (Z.of_nat w))
    by (intros o w Hin; eapply disj_zrf_of_gzxD; pose proof HGA as (AG & _); exact (AG o (Z.of_nat w) Hin));
  let SG := fresh "SG" in let WG := fresh "WG" in
  pose proof HGS as ((SG & WG & _ & _) & _);
  let WG1 := fresh "WG1" in
  assert (WG1 : G + 80 <= 2 ^ 47) by (destruct WG as (WG' & _); unfold amem_rng, SHB, HIGHMEM_LO in WG'; lia);
  apply (shz_mD ROM mem S p zp ds flush ra sp K HA m1 m Y) in SG; [| exact HDI | lia | lia | exact WG1];
  apply shz_shz0D in SG; [| rewrite Zplus_mod; match goal with H : G mod 8 = 0 |- _ => rewrite H end; reflexivity
                         | lia | lia];
  clear WG.

Lemma frame_spillD : forall m (regs0 : bvmap 5 word) (a : Z) bs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  SP <= a ->
  a + Z.of_nat (length bs) <= SP + 56 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
Proof using G HH HKW.
  intros m regs0 a bs (HFRM & HSPL & H176) Ha0 Ha1.
  assert (HB : 256 <= sp < 2 ^ 63).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
    pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DEFL_FR6a in *. lia. }

  assert (KEEP : forall (k v : Z) m', cell s6a_segs m' (sp - DEFL_FR6a + k) 8 v ->
                   56 <= k <= 248 ->
                   cell s6a_segs (wbytes m' (zw a) bs) (sp - DEFL_FR6a + k) 8 v).
  { clear - HB Ha0 Ha1. intros k v m' Hc Hk. unfold DEFL_FR6a in *.
    apply cell_write_other; [exact Hc | lia | cbn; lia | lia | lia | cbn; lia]. }
  unfold FRMSD, SPLD, SPLD176 in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end;
    (apply KEEP; [eassumption | lia]).
Qed.




Lemma DI_st_pendingD : forall m1 m X v a, DI m1 m X -> a = S + 40 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_pending X v).
Proof using HH. intros m1 m X v a HDI Ea. exact (DI_st_pending _ _ _ _ _ _ _ _ _ _ _ HH m1 m X v a HDI Ea). Qed.

Lemma dsl_upd_gzindexE : forall m' S' p' ds' v,
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m' S' p' ds' ->
  0 <= S' -> S' + dsl_SIZE <= 2 ^ 64 ->
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc
    (wbytes m' (zw (S' + 64)) (Z_to_le_bytes 8 v)) S' p' (set_gzindex ds' v).
Proof using .
  intros m' S' p' ds' v H HS0 HS1.
  exact (fields_write_field s6a_segs m' S' _ _ dsl_SIZE 8 64 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) dsl_layout_within HS0 HS1).
Qed.

Local Abbreviation BRmE := (BR s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc
                               (DeflKit6a.Fd S p zp ds sp K) mem S p (ds_lit_bufsize ds * 4)).
Local Ltac other9E A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headE UPD :=
  intros m s v HB; pose proof HB as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact B1|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B2|];
  split; [exact B3|];
  split; [dsred; other9E B4|];
  split; [dsred; exact B5|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact B6 | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact B7|]; split; [apply mapped_wbytes; exact B8|];
  intros x Hx; apply wbytes_grows; exact (B9 x Hx).

Lemma BR_st_gzindexE : forall m s v, BRmE m s -> BRmE (wbytes m (zw (S + 64)) (Z_to_le_bytes 8 v)) (set_gzindex s v).
Proof using G HH. scalar_headE dsl_upd_gzindexE. Qed.

Lemma DI_st_gzindexE : forall m1 m X v a, DI m1 m X -> a = S + 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_gzindex X v).
Proof using G HH.
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BR_st_gzindexE; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].
Qed.




Local Ltac di_peel HDI :=
  lazymatch goal with
  | |- DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ (wbytes _ (zw ?a) _) _ =>
      lazymatch a with
      | context [sp] =>
          eapply DI_st_topD; [exact HA | di_peel HDI | unfold DEFL_FR6a; lia
                             | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia ]
      | S + 8 => eapply DI_st_statusD; [exact HA | di_peel HDI | reflexivity]
      | S + 40 => eapply DI_st_pendingD; [di_peel HDI | reflexivity]
      | S + 64 => eapply DI_st_gzindexE; [di_peel HDI | reflexivity]
      | S + 76 => eapply DI_st_last_flushD; [exact HA | di_peel HDI | reflexivity]
      | p_strm p + 96 => eapply DI_st_adlerD; [exact HA | di_peel HDI | reflexivity | first [assumption | lia]]
      end
  | |- _ => exact HDI
  end.


Local Ltac ag_peel :=
  repeat (apply agree_out_wbytes;
          [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia
           | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
             unfold DEFL_FR6a; lia]);
  apply agree_out_refl.


Local Ltac af_peel HAF :=
  repeat first [ (eapply AF_wbytes_ZD; kit_side)
               | (eapply AF_wbytes_topD; [exact HA | | unfold DEFL_FR6a; lia
                                          | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HAF.


Local Ltac fr_peel HFR :=
  repeat first [ (eapply frame_keep3D; kit_side)
               | (apply frame_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HFR.

Local Ltac splits_and := repeat match goal with |- _ /\ _ => split end.


Lemma spill_keepD : forall m (k v b : Z) bs,
  cell s6a_segs m (sp - 256 + k) 8 v -> 0 <= k -> k + 8 <= 160 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (b + Z.of_nat (length bs) <= sp - K \/ sp <= b \/ b + Z.of_nat (length bs) <= sp - 256 + k \/ sp - 256 + k + 8 <= b) ->
  cell s6a_segs (wbytes m (zw b) bs) (sp - 256 + k) 8 v.
Proof using HH.
  intros m k v b bs Hc Hk0 Hk1 Hb0 Hb1 Hd.
  assert (HB : 256 < K /\ K <= sp /\ sp <= 2 ^ 47).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
    clear - Hsp HFK HHI. unfold DEFL_FR6a, HIGHMEM_LO in *. lia. }
  clear - Hc Hk0 Hk1 Hb0 Hb1 Hd HB.
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | lia | cbn; lia].
Qed.




Local Ltac sp_peel SAP :=
  repeat (lazymatch goal with
          | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
              first [ apply cell_write_same_at; [reflexivity | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply cell_write_same_eqD;
                      [reflexivity | first [reflexivity | clear - SAP; lia] | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply cell_write_same_eqD;
                      [clear - SAP; lia | first [reflexivity | clear - SAP; lia] | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply spill_keepD;
                      [ | clear - SAP; lia | clear - SAP; lia | clear - SAP; lia
                      | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat length]; clear - SAP; lia
                      | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat length]; clear - SAP; lia ] ]
          end);
  try lazymatch goal with |- cell _ ?m ?a _ ?v => match goal with H : cell _ m a _ v |- _ => exact H end end.


Local Ltac mk_sap SAP Hsp HS Hstrm HHI HFK :=
  let A01 := fresh "A01" in let A06 := fresh "A06" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06;
  assert (SAP : 256 < K /\ K <= sp /\ sp <= 2 ^ 47 /\ 0 <= S /\ S + 5968 <= 2 ^ 63
                /\ 0 <= p_strm p /\ p_strm p + 112 <= 2 ^ 63
                /\ (S + 5968 <= sp - K \/ sp - K + K <= S) /\ (p_strm p + 112 <= sp - K \/ sp - K + K <= p_strm p))
    by (clear - Hsp HS Hstrm HHI HFK A01 A06; unfold DEFL_FR6a, HIGHMEM_LO in *; lia);
  clear A01 A06.

Local Abbreviation EXSP0 := (DGzA_9.EXSP0 S p sp).


Local Ltac open_mE HDI HAF :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let HRC := fresh "HRC" in let HRD := fresh "HRD" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  let HGR := fresh "HGR" in let HC := fresh "HC" in
  pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _);
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SPB := fresh "SPB" in let SST := fresh "SST" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let A0 := fresh "A0" in let A1 := fresh "A1" in let A5 := fresh "A5" in let A6 := fresh "A6" in
  pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A5, A6;
  let T6 := fresh "T6" in let MZm := fresh "MZm" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T6; unfold ZRF, zsl_SIZE in T6;
  cbn [nth fst snd] in T6; pose proof (fun x Hx => HGR x (T6 x Hx)) as MZm; cbv beta in MZm; clear T6;
  unfold mapped, ds6_SIZE, dsl_SIZE in MF, MS, MP.

Local Abbreviation EXSPL := (DGzA_J.EXSPL S sp).

Lemma l2_skip0 : forall regs m1 m Y (regs0 : bvmap 5 word) c,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  EXSP0 m -> EXSPL m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 24) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 64) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 64) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead Y = G -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzindex Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_hcrc gzh = 0 ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x18bc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a)] m1 m1'
    /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzindex (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_pending Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzindex Y + c))
    /\ AF M /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M)
    /\ EXSP0 M /\ EXSPL M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x198c)) : word) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRg FRgd FRs FRsd HGA HH HKW.
  ltac2:(KReplay.run1z (kr_t_DGzA_M ()) [] "#?qJp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2p'3p'4p'5p'6g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nQ1>g005TS1Cg0062S1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg007JS1Ef4f3f2O<g008hS1F!sY>Q1Ef4O8g00:CS1Gg00:^S1H!sF$f5f3O3Q!s<$<8S1I!sn,5flush!sL&O5g00=QS1J!sG%!s;%3O2O2g00>mS1K!tP-spf6O4g00@ES1L!sX,7O3g00A]S1M!vQ%B7S1Nf:g00C>S1OQ!w[$CaS1P!wI/Qg00D?S1Rg00D[S1SQ15Q1QO2dO3!tN$E>S1Tg00FHS1U!t9$Q!sh&2Q!ws%VO1S1WO1S1XO2S1YO1S1ZO3Q!tW$Q1Nf;Q!tM$!s^$1!s^$!y;$[O1S1\O1S1]Q1RQ!tI&]!tI&Q1T!t7-!s%J1!s%O!ux&^O1S1_O1S1`O1S1aO1!s$5S1b!s=7!sE,c!s,%dO1S1e!ur/<!ur-!{P$f!ub-f!ub,g00FeS1gp,1S!un-!vB$hO1S1iO1S1jO2S1kO1S1l!t3/=!t3-2!w&'!uX,mO1S1nO1S1oO1S1p!tP-p!w4/!tK3!s^$qO1S1rO1S1sO2S1tO1S1u!tK/>!tK's!s~-s!s~0g00GBS1v!t152Q1^!vb'wO1S1xO2S1yg00G_S1zQ1Q!yL'!uB&{O2S1|O2S1}Q1dO2S1~O1S20!t`/?!v,44O1S21O1S22O1S23!tx,23!tx0Q!ts1;O1S24O2S25Q!tD$26!tD%27O1S28!tD/@!{L1qO1S29O1S2:!t<-:!t<-25O1S2;!sj/A!sj1n!uj$2<!sg-<!sg,f<O1!sc&Cg00H<S2=f?O1p,1G!#3~&I\S2>g00J8S2?g00JVS2@f@O1!~:$L@S2AQ!s7%Q!w4,`O1S2BO2S2CO2O2Q1GQ2>Q!sf$L\S2DfAO1O2Q2AQ!s2%Q!sN2f@!sD$f@!s?+!tq&N=S2Ep,3gzhO1Q2?O3p,3HGXg00OX!#7E'Gp,1Ep,1Np,1C!sT&6!t'$AQ2?!uT$2S2F!t=&!wt$G!xZ'iO1S2GO1S2HO2S2I!uL&!x2%JO2S2KQ1G!t_+Q9S2L!sf%fO2S2M!tc$S2N!v\%QYS2Og00RaS2P!tn,g00T<S2QQ!s%'g00T[S2R!wu%SO1S2TO1S2UQ2Lg00U:S2V!um+!w-,:O1S2WO2S2XO2S2YO5S2Z!tm$GQ!w|$VUQ2CO1S2[Q!sg,O2S2\!v&$!sz,2CO2S2]O2S2^!sd$OQ!u#'!v?+fO2Q!u&-Q2UO1S2_O1S2!x_$aO1S2bg00W2S2c!t<+5S2d!tb+Q2?Q!sB-2S2e!tX$!s9+Q!w'%!vk$g!tX;PQ1hO1S2hO2Q!vB'XMS2i!sl,!v/$jO5S2k!sl;sO2Q2bp,1EO5S2l!tr/!s;$2S2mQ2Ap,1E!td&nO2S2o!sv:2W!t\$g00YfS2p!uv/q!uv1p!uv/r!uv$p!u02sO2S2t!u0;j!u0'NO5S2u!u02NO2S2v!u0%N!u0&wO2S2x!sv;x!sv'CO5S2y!sv2!y1$z!sv%C!sv&{O2S2|!wf>!#<='8O1S2}!{?%~O1S30O2S31!w~%Q!~+/XO2S32O5S33!tP-[!sJ-O2S34!vN$E!zx135O2S36!}'%[Fg00\e!sH'p,1Eg00^AS37!w//1PQ1b!sz%8!u6%O4S39!sj%^_S3:g00`>S3;!sp-N!sP&3S3<Q!sH$aYS3=!sH-C!sH,>O2S3?O2S3@O2S3AO2S3BO2S3!u%$DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3Qg00c7S3RQ1>Q1>Q3RQ1BQ1B!s/,!uA$cQS3S!wj%RNGg00d_S3Tp,2fxfLQ1OQ1<!wx1!#AO:!#AX-!s/%7O1S3UO1S3VO1S3W!#<w%3X!s,%YO1S3ZO!#@|43[Q1RO3S3\fJg00efS3]O5Q!td'2!td4!#?z-!tR2!u#/1Q!t\%^O1S3_O1S3`O1S3!#Bp7!tY'b!tY&cf1Q3]O5S3dO4!vX%g@S3eg00hMS3fg00hmS3gQ1CQ!{y$3hg00iMS3i!s9%Q1YQ1EO4g00imS3jQ3hO1S3kO3S3lfKf0O!{=%!#JkJQ1Ef0f1g00jMS3mg00koS3nfIQ2@fIO1O2Q1gQ2DfIO1fGO2O2O<!t/$!#K5B1O8S3o!|q&!#K1&1fH!tn&!#K+91O5Q!#K#-1O3O2S3p!#=M$!#K$21O4S3!#5M$L!sZ0S3r!s<$!#@?&2!#@?,3O1!wS&sO2!zX:!xf-!yq9t!si&uO3S3v!t:<[!t:+w!#Ge&mQS3xp,1p!so%yO3S3zQ16Q15O1S3{Q1Mg00n]S3|g00o=S3}f0Q3fQ3{Q3s!s/'w!s/&!t9+21!t9&!s?31q!s?+jQ3{O1O3!s$%S3~O2g010JS40O3S41!u:,4f1O2S42Q1NfNf1O2O3!#Qw$i201rpB1120!xz$!s$0i213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2f0Q2FQ3QQ1GQ2KQ3PQ!#3e?Q!#3`,!}u+PQ3\fN!|[$Q!|[&Q3eQ3lfO!{k[Q3mQ3nfMQ2@fM!{a-MO1fK!{a,!{<6LO3Q!zc'!zO%!z?%!y1%3zQ3{Q!v~+!vu%R!vu/!vp;!vi'!vd'!v_/!vV$1GQ2NQ3O!v_VTQ3\fR!v_7S!v_bQQ2@fQ!v_-QO1fO!v_@P!v_UV!v_c!vV$1GQ2ZQ3N!v_VXQ3\fV!v_7W!v_bUQ2@fU!v_-UO1fS!v_@T!v_UZ!v_c!vV$1GQ2^Q3M!v_V\Q3\fZ!v_7[!v_bYQ2@fY!v_-YO1fW!v_@X!v_U^!v_c!vV$1GQ2dQ3L!v_V`Q3\f^!v_7_!v_b]Q2@f]!v_-]O1f[!v_@\!v_Ub!v_c!vV$1GQ2gQ3K!v_VdQ3\fb!v_7c!v_baQ2@fa!v_-aO1f_!v_@`!v_Uf!v_c!vV$1GQ2kQ3J!v_VhQ3\ff!v_7g!v_beQ2@fe!v_-eO1fc!v_@d!v_Uj!v_c!vV$1GQ2lQ3I!v_VlQ3\fj!v_7k!v_biQ2@fi!v_-iO1fg!v_@h!v_Un!v_c!vV$1GQ2oQ3H!v_VpQ3\fn!v_7o!v_bmQ2@fm!v_-mO1fk!v_@l!v_Ur!v_c!vV$1GQ2qQ3G!v_VtQ3\fr!v_7s!v_bqQ2@fq!v_-qO1fo!v_@p!v_Uv!v_c!vV$1GQ2tQ3F!v_VxQ3\fv!v_7w!v_buQ2@fu!v_-uO1fs!v_@t!v_Uz!v_c!vV$1GQ2uQ3E!v_V|Q3\fz!v_7{!v_byQ2@fy!v_-yO1fw!v_@x!v_U~!v_c!vV$1GQ2xQ3D!v_Up+01AQ3\f~!vb6p+01@!veb}Q2@f}!ve-}O1f{!ve@|!veTp+01C!vhc!v_$1GQ2yQ3C!vhYEQ3\!tZ$!vk:D!vkap+01BQ2@!s-$!vq,!s5&!wt$!vw?!xZ$!vzXG!vzc!vq$1GQ2|Q3B!vzYI!vz&G!vz:H!vzeF!vz&F!vz1F!vz%D!vzCE!vzXK!vzc!vq$1GQ33Q3A!vzYM!vz&K!vz:L!vzeJ!vz&J!vz1J!vz%H!vzCI!vzXO!vzb!vq%1GQ36Q3@!vzYQ!vz&O!vz:P!vzeN!vz&N!vz1N!vz%L!vzCM!vzXS!vzc!vq$1GQ39Q3?!vzYU!vz&S!vz:T!vzeR!vz&R!vz1R!vz%P!vzCQ!vzXW!vzc!vq$1GQ3<Q3>!vzYY!vz&W!vz:X!vzeV!vz&V!vz1V!vz%T!vzCU!vzX[!vzc<Q3>g010j!umC!#tK'ra!uz/p,2HH!uN%1GQ2>p,1K!sF$O2S43!s7$2sp!$/k,aO1S44O2S45O2S46O2S47!se+!$%9$SO2S48!$2L'!$971!#tK321O1S49!#tM54:O2S4;Q!t:%<O2S4=!t:'AQ2?g012LS4>p!#t5$2S4?!tD%Q!s:'g013ZS4@Q1Qg0147S4A!v/$!sT%BO2S4C!t,&DO2S4E!uA/g015WS4F!t,,!$4q%Q!s:'Q!si%H!si&IO2S4J!si26cS4K!si,L!si'!s:&Q!tk'7oS4M!tk-NO2S4O!t$&PO2S4Q!t$29RS4R!t$,S!t$'R!t$+g01:eS4T!s}&!wO$7O1S4UO2S4VO2S4W!t0&XO2S4Y!t0/Q!#x-'2S4Z!t'&!s:'!xB'w!wo%[O2S4\!sq&]O2S4^!t{2<JS4_!zP$!sw%`!t|'!s;'Q1gg01=VS4ag01>6S4bQ1Cg01>Vg01@7S4c!v<'!sg$dO1S4eg01AUQ!sA2fO2S4g!t\&hO2S4i!tY/C8S4j!tY-kQ2A!tY$!s;'g01DCS4l!tN%E[!t-3mO2S4n!t-&oO2S4!|>$qO2S4rO2S4sO2S4tO2S4uO2S4vO2S4w!~{%47Q4w!#5\X^!#5\%\!#5\9]!#5\d[!#5\%[!#5\0[!#5\$Y!#5\BZ!#5\W`!#5\a!vq%1GQ4=Q4v!vzYb!vz&`!vz:a!vze_!vz&_!vz1_!vz%]!vzC^!vzXd!vzc!vq$1GQ4EQ4u!vzYf!vz&d!vz:e!vzec!vz&c!vz1c!vz%a!vzCb!vzXh!vzc!vq$1GQ4JQ4t!vzYj!vz&h!vz:i!vzeg!vz&g!vz1g!vz%e!vzCf!vzXl!vzc!vq$1GQ4QQ4s!vzYn!vz&l!vz:m!vzek!vz&k!vz1k!vz%i!vzCj!vzW20!vzc!vq$1GQ4YQ4r!vzX22!vz%20!vz921!vzeo!vz&o!vz1o!vz%m!vzCn!vzX4!vzc!vq$1GQ4^Q4q!vzY6!vz&4!vz:5!vzd23!vz%23!vz023!vz$21!vzB22!vzX8!vzc!vq$1GQ4iQ4p!vzY:!vz&8!vz:9!vze7!vz&7!vz17!vz%5!vzC6!vzX<!vzciQ4pg01G:p!#Q@c!#KD$1EO2S4xQ2>!sD$1KO2S4yO2g01HU!t3^AO<Q2A!sz+g01J2!u&j!sO'O2S4zQ2>!s6'Q1P!$c[$4{O2S4|!tD$KQ!u;b!tD$g01LnQ!$lY%!vD'}O2S4~!#Tl51Q49O1S50O1S51O2S52O2S53!t_$NH!tF$g01O]!v/a!z;%2>!$K-'!#Q8'O2S54Q2A!s8,!tl-!ti$5O2S56O2S57O2!#N?$Q9S58g01QXS59Q3hQ!$Ok&f1Q4af0O1O4g01QoS5:O3S5;g01SQ!}%>p,1L!$Y5%f!uw$<Q4af1O1p,3HGAg01U4!seB!$d#9!#Y@$CQ1CQ!ty3f0O4Q5:O3g01VUS5=g01We!t5BO7S5>Q5<f1!}R'i241w!}W$4i251o!s1$5S5?Q1Gg01YHS5@!~;$C!$_1$?O3O1S5AQ5=Q5>!s:$38!ss'!sZ&aS5BQ1CO!~t%?Q!s4&O1S5CQ!$Z0+g01ZAS5D!sF'f0O2S5EO3S5F!t,+NQ1gQ4ag01Zcf1O1!#V%%3!xj%G!u=,61l!u2$6Q1GQ!tN-5CQ!$[%+Q!t,%H!t,+CQ!sj,!se&5Ag01\AS5IQ!#\a&E!tB,Q4}O2!{q'!$bH$O2!sf%!#5'$S5J!t+%!y$'4O2Q4af3O1O3f0Q5?Q5Jf1f7Q4af6O1f5O3i272_HpB0127i282AG!s2$8!xT$2n20110!s#$12!s/&i291HpB2129O:i2:3Hin!sZ$:!s+$4!s+$5!yN$8Q5;Q!y5$\[!xv&S!u4'!y>-O6S5KQ!zy+!v304!y+%!{5$Sg01]m!~%'3RNG!zz:7!x|%_JS5L!sU3Q2HO4S5M!wr$A!#_d$Q38O2Q!sR4!yv$4!t[+!y|%!xO+5F!sX5NQ5G!sX-!y%25H!sX5C!sX5!xt$`jS5N!tX-2?!v5'!xZ'O!#>5X!#|;%2!#|;92!#|;d2!#|;%2!#|;02!#|;$2!#|;B2!#|;W2!#|;b!y$$g01b2S5Pg01cE!uo+!yJ'Q!sH%dU!s@13S5R!xU$N!y|13S5Sg01f2!s=4TO2S5UO2S5VQ!x6[!#}O%2!#}O92!#}Od2!#}O%2!#}O02!#}O$2!#}OB2!#}OW2!#}O_!s\%f0Q5QQ5V!w[$RQ5U!w'\!#}X%2!#}X92!#}Xd2!#}X%2!#}X02!#}X$2!#}XB2!#}XW2O!w'i!vz$1GQ5SQ5T!w'\!#}a%2!#}a92!#}ad2!#}a%2!#}a02!#}a$2!#}aB2!#}aW2S!w'i!vz'1Gg01gTS5W!$v'$gQ2H!$~|$5XO2S5YQ!#I3%H!#E_&jO2O2!wH$CQ1C!s/,1!%#n%Q2Lf1Q24O2Q2?!w%&!s>'0!s>12>f!%'e$!#G6&2If0O2g01hl!xC%memf1Q1Uf0f1O2S5ZO4!uZ'i2;3RHI!uQ$;O2i2<3RLO!s5$<O2O2S5[!sy%Q!#I;$\f6Q5YQ5[g01jAQ4dO1S5]!#Mc%4eO2S5^g01jfS5_Q!$}S1!sL&!s<,!s9,!vD$`!s4'j!w&'!s+%g01kWS5a!#ru,|O2S5bQ!#s7$2?!s7&c!s4'v!sQ1!su1S5dQ5_!%%`/!tk-!%&1,Q!t`,Y!t`4lHS5eQ1QQ44O2S5f!#@<%1QO2S5g!v/'4!%/9%?Q45!tT3h!t|'!sY$ig01m0S5jg01mLS5k!t&%!#Ha$!#Cb$=2Ha!w`$=S5lQ5iQ5j!t6'!t'/!sF$mQ!tl%1{O2S5nQ!ta+!s7%o!t}'!vV$p!tg1q!t&&!tR%1{!tR,!tL'r!sH'c!tD1s!tD&!#O\$t!tD,51!v#+5!wU4u!t>051!t>5v!ud0!sh0!sF$w!tF&2WO2S5x!tF,!%'G$!tF$!yz%y!tI1z!tI02W!tI5{!sH'`!tA1|Q5ap,1S!va&}Q48Q!z?-!sA-~!uf260Q5aQ!%8K&61!ty'5O2S62!sk,26!s_33Q5a!#|g+!se%4Q4S!tG/!sF1!sh35Q5aQ1UQ4W!#MF,66!sr&7!sl&66O2!sz0!sH&!st38!st'\!st/9!st&:!st'9!st39!st8;!st';!st/<!st&=!st'<!st3!sH'>!sw3?!~E$E!~E8E!~E73!tb2!{4'!w`$@!{4-!s7$!#Kg&5!wn4B!{715!yl46C!{716!{726D!{7'BO2S6E!{7-B!{7,C!tF3F!{41B!tF5G!tF0!sh0!sF$H!tF'4O2S6I!tF-!#4x+2J!tF3J!tF14!tF5K!tF1J!tF3LQ5_p!%;y'6M!sO%!#:t$S6N!x\'!sC$O!sl'MO2S6P!tY1Q!}M%G!y&&RQ6N!}M2!sA'S!u<3T!z>&2I!z>/U!sU&V!z>'U!z>3!sH'W!sw3X!sw$y!sE&Y!sY'yO2S6Z!sj-}!s_3[p-0p-0Q1CQ3jg01n0S6\O1Q5BQ6\O1g01n\S6]Q!$O$$S6^g01o:S6_Q1C!sE$oXS6`g020<S6a!s;&20gS6bg021FS6cQ6cg021fS6dg022FS6eQ!sQ&Q6bQ!sG$Q!sB%jS6f!sB:3NS6g!sB7f3O6S6hg0242S6i!se:4VS6jQ1Cg025AS6k!s1&dS6lQ1CQ13O2S6mQ!s?'6GS6nQ1CQ2HO2S6oQ!s4%!y+%pO3O3S6qg026jS6r!sC'dO2S6sO4g027QS6tO7O7Q!uG9Q!uB:4O6S6uQ!u=9Q!u8$Q6qQ6rg0281S6v!s7$!tM%QO2S6wQ10Q50O1O3S6xO4Q!tU%O7g028TS6yQ6cO1!t/Bk!s+$mQ6oO3S6zQ6rQ!sr+S6{O8g0296!sh,!uo$|g029Xf0f2g02:JS6}Q3|g02:dS6~O2S70Q1M!s9%;Df0f2O2Q6~O3dg02<!z?$2?f1O3O4S71i2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!~b$Ai2B4__p!s4%Bi2C4__p!#Gy$C!{U,5IQ1Gf1Q2>Q1gf0Q5XO2S72!x5$O2Q1Gf2Q2>Q72Q5!#F?%!sQ&1!y'%73!#>\2A!s+$B!s+$Cf0Q!#gV%2!s%O1!s%R!se2W!$>i'74O1S75!$?%2!s$SS76!#Ig%6Np,1GfOO4i2D7__arith!wE$Di2E7__sat28!s7$Ei2F!s7&9!s7$Fi2G!s7%30!s7$Gi2H!s7&1!s7$Hi2I!s7&2!s7$Ii2J!s7&3!s7$Ji2K!s7&4!s7$Ki2L!s7&5!s7$Li2M!s7&6!s7$Mi2N!s7&7!s7$Ni2O!s7&!tx%Oi2P!s7&!tx%Pi2Q!s7%4!tx%Qi2R!s7&!tx%Ri2S!s7&!tx%Si2T!s7&!tx%Ti2U!s7&!tx%Ui2V!s7&!tx%Vi2W!s7&!tx%Wi2X!s7&!tx%Xi2Y!s7&!tx%Yi2Z!s7&!tx%Zi2[!s7%5!tx%[i2\!s7&!tx%\i2]!s7&!tx%]i2^!s7&!tx%^i2_!s7&!tx%_i2`!s7&!tx%`i2a4cstr!s4$!#J2$7i2b3WG!%7v$b!#gI<Q5\g02<Op!#q2Up,2HAp+02Qp+02Pp+02O!#^y%p+02LQ5]Q5^Q5bQ5dQ5fQ5hQ5lQ5mQ5nQ5qQ5rQ5sQ5tQ5uQ5vQ5wQ5xQ5zQ5{Q5|Q5}Q60Q61Q63Q64Q65Q67Q68Q6:Q6;Q6=Q6?Q6@Q6BQ6CQ6DQ6EQ6FQ6GQ6HQ6IQ6JQ6KQ6LQ6MQ6QQ6RQ6TQ6VQ6XQ6YQ6[!#<;$Q!#<6-Q6^Q!#;z%Q6`!#6z8!#79?!#:'$?O2S77g02=hS78Q6m!#7;&79Q!#8%G77Q6r!s^/:O8Q6|Q7!yH%>!s+$?!s+$@!#6K$S7;!tI$AQ2?f0O2S7<!#?3$f1O2S7=!#5V-S7>f0p,1Gp+02RO!z3%D!s+$E!s+$F!s+$G!s+$!#mS$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$a!y]~!y]e!yZ2g02>OS7?!xJ&!yd'!x]B78Q6o!x]&!xX;!#H<&HO2f!#3R$DS7@!s/$!w~~!w~_S7Af0f;OEQ5PQ!~}%P!#ki'g02>m!s<&Q!s<&g02@IS7B!{2$LQ1gQ2MQ2L!#^{'7CO2!%\R$1C!#^=$f0Q2?O3i2c1z!{q$cS7DQ!sh&?!sM+!st%f0Q!sh,!#q[$012cQ6}!}n,EQ2Mp+020O6!tH$I!sT$g02@!%Z`%!tY$3O6!zS~!zSe7;Q!~D/S!~D~!~Dm7Af0O8g02AFS7F!y12!yG$BZ!#g{I!uk$p+02R!sj$Q!%\:$32p+02NfDQ30Q2Ug02D4S7!#gf'!sV+PO3S7HQ1!%RG;!#68$!%RJ/!s9%3O2Q5IQ1M!$&c-Q2?Q4UO4!s7,30Q4a!%dJ$7IO4S7JO3S7K!sa61fQ1fO4Q!sH%L!t'7h!t'%!sH%M!sj7s!sj/N!sj7W!sj/O!sj7j!sj/P!sH7x!sH/Q!sH630!t4/Rg02DQS7SO2S7TO2S7UO2S7VO2S7WO2S7XO2S7YO2S7ZO2S7[Q!wYDS!wY5S!wY$7!$7D&!#mp$SO1O2S7!%iV$!s8'Q2CO2Q7[Q!s>/T!s>+!sh+Dp+02U!sh%]!sP$!s8'!sh,!s>-V!sh3!sS%2S7^Q2A!s3$!s^,!s9'V!sY,\Q2]Q7[!s/'GQ2eQ2f!s8$!s/%GQ2mQ2n!s8$!s/%GQ2rQ2s!s8$!s/%GQ2vQ2w!s8$!s/%GQ2zQ2{!s8$!s/%GQ34Q35Q7[!s/'GQ43Q46Q7[!s/'GQ48Q4<!s8$!s/%GQ4?Q4D!s8$!s/%GQ4GQ4I!s8$!s/%GQ4LQ4P!s8$!s/%GQ4SQ4X!s8$!s/%GQ4ZQ4!u`$!s/&GQ4`Q4h!s8$!s/%GQ4kQ4o!s8$!s/%GQ4xQ4y!s8$!s/%GQ4zQ4|!s8$!s/%GQ4~Q53!s8$!s/%GQ54Q57Q7[!s/'!yl?3BO5S7_!yo23BO!sy$!s?5CO3g02DnS7`Q7KQ7ZQ7`Q7LQ7Y!s/$MQ7X!s/$NQ7W!s/$OQ7V!s/$PQ7U!s/$QQ7Tg02EHQ7RQ7SQ6}Q3hQ7JO2!%[D&!s$'i2d3H49pB012di2e3H48!s3$ef^O5i2f3H47!s7$fi2g3H46!s3$gfsO5i2h3H45!s7$hi2i3H4!$2-$ifrO5i2j3H4!#;h$ji2k3H4!#TK$kfqO5i2l3H4!#Tj$li2m3H4!#`i$m!sD%n3H3!td%ni2o3H3!td%ofpO5i2p3H3!td%pi2q3H3!td%qfoO5i2r3H3!td%ri2s3H3!td%s!t$%t3H3!td%ti2u3H3!td%u!uH%v3H3!td%vi2w3H3!td%wfuO5i2x3H2!td%xi2y3H2!td%yfwO5i2z3H2!td%zi2{3H2!td%{fyO5i2|3H2!td%|i2}3H!$5R%}f{O5i2~3H2!td%~i303H2!td$30f}O5i313H2!td$31i323H2!td$32p+01IO5i333H1!tg$33i343H1!tg$34p+01OO5i353H1!tj$35i363H1!tj$36p+01UO5i373H1!tm$37i383H1!tm$38p+01[O5i393H1!tp$39i3:3H1!tp%:p+01aO5i3;3H1!ts%;i3<3H1!ts%<!$U/$5i3=2H!tr%=i3>2H!tq%>p+021O5i3?2H!tp%?i3@2H!to%@p+02DO5i3A2H!tn%Ai3B2H!tm%Bp+02CO5i3C2H!tl%Ci3D2H!tk%!$3P%5i3E2H!tj%EpB0129p+02LO5!$@<%7JQ5:O3eO3!#Q#~!#Q#~!#Q#<!#PBQ!#aK'n!#<`$O2S7aO3S7b!#P['c!#P[B!su$!#PN%!#_1$!sn%dO2S7e!#PY-!#E8+T!#PV~!#PV~!#PVp!xt/!y@;!#W5~!#W50!#g:$!#hL$wQ1<O3S7f!xv+gQ!#h6M7b!yi&4UO2S7hO3S7iQ6rQ!sw+!ylG!#fD&!#eq$j!%~f$7k!s>%Q7d!t+$!#rl2!y|-P!y|~!y|m!$yi%1Q7I!uD&efxOC!&%<%+02R!#KV'O5g02EbS7l!v=$!#z9+1!sU-T!sU&!$1`$XO2O!#:#$cf0!#D~%>O6!sU,S!sU+Q!$$t&7mO5Q!t2%7m!t&0U!sS%f0!sz0g02F>Q2XO1!t#/!tV+?O5p+02Q!$7KOp+02V!tA$!#36$<Q1Gg02F\S7nQ2P!#kK91!#k9;2!%&Y1S7o!#j76p!#lL<1Q7oO1S7q!s\5r!t]<!sT7sg02Gc!uu>O6S7t!vC1Q4V!v0,O;!v'%I;S7u!vqQW!sl$g02JSS7v!st%1g02L3S7w!s5,MQS7x!s5&Q4c!s0&O?!$8V+4A!sE+!%,C'!$8u,4M!sE+M!sE-!sB%T!sB+!$Y$'3!#qD%!$>dW\!$>d%Z!$>d9[!$>ddY!#OH%Y!$>d0Y!$>d$!%n'?p+02X!$>dW!%n1b!|8%7pQ7rQ7sQ!yj:X!u8%;Q1GQ!yeSZ!v:%!y`%XO1Q!y[%!s0$x!s0'!yV%X!yV7X!yVAX!yV>X!yV8!u:V[!u?$!u:&Y!u:+Y!u:+Y!u:+Y!u:7Y!u:AY!u:>Y!u:5!{hY`!{h&^!{h:_!{he]!{h&]!{h1]!{h%[!{hC\!{hX!%s:b!xzS]!ty$!xz&[!xz+[!xz+[!xz+[!xz7\!xzA\!xz>\!xz5f1!u7T_p!xt$!u7%]!u7+]!u7+]!u7+]!u7&g02NoS7y!#=M%_!%>U'!$iO'2QQ2RO1Q4!#>Q$!t&$^O1O2g02P8S7z!s=2O7!}>$!sx-!%>H&1QQ2S!sn'w!sW+Q!si&w!si>K!si7x!si4x!si1g02QPS7{!sn+!$Hg&!va&1S!v+&^O1O!&C3$2RaS7|!sW'!sN$!sJ-4!sJ%T0S7}!sG83!sG%USS7~!x&Q`!u`&!sq+<g02VoS80!sU$!w$,!vG,!uf,!s]-5!|'/!#3VXe!#3V%c!#3V9d!#3Vdb!#3V%b!#3V0b!#3V$`!#3VBa!#3VWg!#3Vb!zO'a!|4I`!zY/!s8,!{D2b!|/?a!|/4a!si9!|/=a!|/4!si/!|&'b!|&<a!|&&Q!{}+b!{\/a!{}&Q!{x%!sB4!y?$!{sSc!uL&!sl+<Q!{n1a!{n+a!{n+a!{n+a!{n4!vL/c!w7?b!w74b!w76c!w7?b!w74b!w76c!w7<b!w74c!vs/b!w71!sB4!w7Xd!uL&!sl+!w73b!w7+b!w7+b!w7+b!w71!#3}Xi!#3}%g!#3}9h!#3}df!#3}%f!#3}0f!#3}$dO!#3}Ae!#3}Wk!#3}je!zw?d!zw4d!zw6f!zw?e!zw4e!zw6f!zw<e!zw4f!z[/e!zw1!sB4!zwXg!uL&!sl+!zw3e!zw+e!zw+e!zw+e!zw2!vJ/g!vJ?f!vJ4f!vJ6g!vJ<f!vJ4g!v-/f!vJ1!sB4!vJXh!uL&!sl+!vJ3f!vJ+f!vJ+f!vJ+f!vJ/!~AYm!~A&k!~A:l!~Aej!~A&j!~A1j!~A%h!~ACi!~AXo!~Aki!z2?h!z24h!z26j!z2<i!z24j!yn/i!z21!sB4!z2Xk!ta%!sl,!z23i!z2+i!z2+i!z2+i!z20!u]/k!u]<j!u]4k!uA/j!u]1!sB4!u]X!z|$k!sl-!u]3j!u]+j!u]+j!u]+j!u],!|gX31!|g&o!|g930!|gen!|g&n!|g1n!|g%l!|gCm!|gW33!|gc!yE'm!yE<l!yE4n!y%/m!yE1!sB4!yEXo!vo%!sl,!yE3m!yE+m!yE+m!yE+m!yE-!u//o!tk/n!u/1!sB4!u/W30!sq$!sl-!u/3n!u/+n!u/+n!u/+n!u/'!{LY5!{L%33!{L:4!{Ld32!{L%32!{L032!{L$30!{LB31!{LX7!{Lc!xo&31!xS-30!xo032!sB/1!xo[3!vC%!sl,!xo231!xo'!s0%x!s0'!sX,5!zv+!tf$3!tf/2!tf[4!sq$!sl-!tf32!tf+2!tf+2!tf+2!tf%!zUY9!zU&7!zU:8!zUe6!zU&6!zU16!zU%4!zUC5!zUX;!zUc!xN$5!xN/4!xN[7!u|%!sl%5!xN65!xN+5!xN+5!xN+5!xN&!tHV8!tM$!sn&6!tH66!tH+6!tH+6!tH+6O1O5!ynY=!yn&;!yn:<!yne:!yn&:!yn1:!yn%8!ynC9!ynX?!ync!x0R:!ty$!wV&8!x0$1Gg02XHS81!ue&Q1G!s{&!s6+Q3eg02YfS82!t2A!t$&9O1O!yC$;!sj%3!t4%[?S83!w2%4}p,1KO3Q1=Q!%Q9%A!u;%f0O1Q6yQ1@O1S84O3O1S85!sK,!x\$1O1Q!sB%!vY%i3F1xpB113F!vR%!zW2:!zW+:!zW+:!zW+:!zW]A!zW&?!zW:@!zWe>!zW&>!zW1>!zW%<!zWC=!zWXC!%<Gg!yj%<!yj2=!yj'Q!yeJ<!ye'>!uG'1GQ!y`%=!y`0!y>2?!y>4!y90!tb/>!tbS=!tb'?!se%!tb->!tb?@!tb>!zs2>!zs+>!zs+>!zs+>!zs]!%QV%3!%QV93!%QVd3!%QV%3!%QV03!%QV$3!%QVB3!%QVW3G!zsg!y&,@!y&S@!y&'B!u:'!y&+A!y&?C!y&?!tPPA!tP'C!w4%!tP-B!tP?D!tP<!zR2B!zR+B!zR+B!zR+B!zR]!%Sr%3!%Sr93!%Srd3!%Sr%3!%Sr03!%Sr$3!%SrB3!%SrW3!%Srh!xpMC!xp'E!uK%!xp-E!xp?G!xp=!sg+F!sg?H!sg:!yW2F!yW+F!yW+F!yW+F!yW]!%VF%3!%VF93!%VFd3!%VF%3!%VF03!%VF$3!%VFB3!%VFW3!%VFh!x/%H!x/?K!x/II!x/+I!x/+I!x/+IO1O5g02\I!$;yE3K!v]$fb!#E]&]TS86!s_/!sK%!wi'!w2$8!sQ%^eS87!#UB%!sH%!sD$4!sD%`5S88!wb&!s8%aRS89!sV-p!sV,Q3e!to,+03K!|C/!t&$g02baS8:!s?0!&Fy,V!vo8M!#?e?!s$'!sx$!uk4L!uk/K!uk$Q!uf+L!uf'K!u6%!ua%K!#:M$!u\+L!se,!u\7L!uC/!sx$Q!uW1L!uWDN!uWF!~'YR!~'&P!~':Q!~'eO!~'&O!~'1O!~'%M!u4$!~'>N!~'XT!#OVa!y?5N!y?/M!y?2O!y?'N!y?/N!y?2O!se'N!y?8O!y'/O!y?6O!y?DQ!y?G!u//P!u/'O!u//O!u/2P!u/'O!u/8P!ts/P!u/6P!u/DR!u/D!{FYV!{F&T!{F:U!{FeS!{F&S!{F1S!{F%QO!{FBR!{FXX!{Fc!xo'R!xo'Q!xo/R!xo2!{_+R!xo8S!x[/S!xo6S!xoDU!xoE!tl+S!tl2T!tl'S!tl8T!tX/T!tl6T!tlDV!tlB!z[YZ!z[&X!z[:Y!z[eW!z[&W!z[1W!z[%U!z[CV!z[X\!z[c!xT$U!xT2W!xT'V!xT8W!x@/W!xT6W!xTDY!xTC!t]/X!t]'W!t]8X!tI/X!t]6X!t]DZ!#YL@!z1X!&\[%3!&\[93!&\[d3!&\[%3!&\[03!&\[$3!&\[B3!&\[W3!&\[b!xE+Z!xE'Y!xE8[!x1/[!xE6[!xED]!#^kB!tB3\!t-/\!tB6\!tBD^!#XG>!y_X!&_@%3!&_@93!&_@d3!&_@%3!&_@03!&_@$3!&_@B3!&_@W3!&_@b!x&2^!wn/_!x&6_!x&Da!#]KA!sn%`!t&6`!t&Db!#W3<!y+X!&aJ%3!&aJ93!&aJd3!&aJ%3!&aJ03!&aJ$3!&aJB3!&aJW3!&aJb!wV%b!wj6c!wjDe!#[wEd!slDf!#Vs:!xVX!&b~%3!&b~93!&b~d3!&b~%3!&b~03!&b~$3!&b~B3!&b~W3l!xVhf!wTDi!wT:!y$%!'t+B!w@$!#Z>&coS8;!sz$!#Af$!%J8&3ip!#YG$eMS8<!wf%!sB,!$[T+4B!sB5F!sB>!&{#'N!sB5!ul-!sB3!$:i&g02fWS8=!sG%!%H,%>!&x~+f1O2S8>!%&%%2!s5%?Q4gO2S8!%U:%f2O2S8A!%S<'3nf4f3!&Dh&S8B!vq+000i3G4len'!w#$Gi3H2P!s2%H!v^%geS8C!tu+!+AT'EO2S8D!s6$!w:$O2S8E!u'$g02i<S8F!w:-!u=,j!u=0GQ2>Q8?Q4nO2S8HQ!th1!t`%!tZ/j_S8I!wf5!#35$I!w'5!s?1!&|a'4fO3!&/l&mO2S8J!sK&j!to,Q4m!{N'!{H5!s$'!~{Yo!~{&m!~{:n!~{el!~{&l!~{1l!~{%j!u4$!~{>k!~{W41!~{c!}]$k!}]2l!#8c$!}X3l!}X>l!}X>l!}X>l!}X>l!&7h+!}S18>Q8@Q!||-41!||1K!{:>Q!|i+lQ8DQ!|P&Q!|K%l!|K/8GQ8HQ!ssBI!v853!s?0!|&9l!|&3!{w+m!{wS!vQ/m!x$9m!x$>m!x$>m!x$>m!x$>m!x$M2!x$1L!x$Hm!x$5m!x$6L!x$Em!x$;m!x$;m!x$<n!x$P!#4wW43!#4w$41!#4w842!#4wc40!#4w$40!#4w/40!#4w$n!u4$!#4w=o!#4wW5!$:kb!z9'o!{h840!{h=40!{h=40!{h=40!{h=40!{hM5!{h1M!{hG40!{h440!{h6M!{hD!v823!s?0!{h840!{h;41!{hQ!vO/1!wg>1!wg>1!wg>1!wg>1!wgM6!wg1N!wgH1!wg51!wg6N!wgE1!wg;1!wg;1!wg<2!wgN!#4OX7!#4O%5!#4O96!#4Od4!#4O%4!#4O04O1!uY$!u4$!#4O<43!#4OW9!#4Oi43!{O>4!{O>4!{O>4!{O>4!{OM9!{O1O!{OH4!{O54!{O6O!{OE4!{O;4!{O;4!{O<5!{OO!vM/5!wI>5!wI>5!wI>5!wIM:!wI1P!wIH5!wI55!wI6P!wIE5!wI;5!wI;5!wI<6!wIL!#3pX;!#3p%9!#3p9:!#3pd8!#3p%8!#3p08!#3p$6!u4$!#3p=7!#3pW=!#3pj7!{1>8!{1>8!{1>8!{1M=!{11Q!{1H8!{158!{16Q!{1E8!{1;8!{1;8!{1<9!{1M!vK/9!w'>9!w'>9!w'M>!w'1R!w'H9!w'59!w'6R!w'E9!w';9!w';9!w'<:!w'J!#34X?!#34%=!#349>!#34d<!#34%<!#340<!#34$:!u4$!#34=;!#34WA!#34j;!zk><!zk><!zkMA!zk1S!zkH<!zk5<!zk6S!zkE<!zk;<!zk;<!zk<=!zkK!vI/=!ve>=!veMB!ve1T!veH=!ve5=!ve6T!veE=!ve;=!ve;=!ve<>!veH!~PYC!~P&A!~P:B!~Pe@!~P&@!~P1@!~P%>!u4$!~P>?!~PXE!~Pk?!zM>@!zMME!zM1U!zMH@!zM5@!zM6U!zME@!zM;@!zM;@!zM<A!zMI!vG/A!vGMF!vG1V!vGHA!vG5A!vG6V!vGEA!vG;A!vG;A!vG<B!vGF!}lYG!}l&E!}l:F!}leD!}l&D!}l1D!}l%B!u4$!}l>C!}lXI!}lkC!z/MI!z/1W!z/HD!z/5D!z/6W!z/ED!z/;D!z/;D!z/<E!z/Fg02l!'U'^!'Qa%5W!$^$&2S8X!s8%!#g{&2S8Y!sJ'!uR-2S8Z!s='!'|_/8[!s='!#B:,2S8\!s='!u~-2S8]!s=&!xP/2S8^!sQ$!v8/2S8_O2S8`O2S8aO2S8bO2S8cO2S8dO2S8e!z^%8XQ8e!}?YL!}?&J!}?:K!}?eI!}?&I!}?1I!}?%G!}?CH!}?XN!#{yb!vq$1GQ8YQ8d!vzYP!vz&N!vz:O!vzeM!vz&M!vz1M!vz%K!vzCL!vzX!+uyb!vq%1GQ8ZQ8c!vzYT!vz&R!vz:S!vzeQ!vz&Q!vz1Q!vz%O!vzCP!vzX!+v<b!vq%1GQ8[Q8b!vzYX!vz&V!vz:W!vzeU!vz&U!vz1U!vz%S!vzCT!vzX!+vWb!vq%1GQ8\Q8a!vzY!&/g%4!&/g94!&/gd4!&/g%4!&/g04!&/g$4!&/gB4!&/gW4!&/gb!vq%1GQ8]Q8`!vzY!&&y%4!&&y94!&&yd4!&&y%4!&&y04!&&y$4!&&yB4!&&yW4!&&yb!vq%1GQ8^Q8_!vzYd!vz&b!vz:c!vzea!vz&a!vz1a!vz%_!vzC`!vzX!+wPb!vq$g02m!'na_Q2`g02o;S8fg02ofS8gQ2`Q2b!'<9$1P!,X\$8h!&p<$8ig030>S8jQ58Q1CQ8gQ4aQ2Ag030cS8kQ2`Q8h!&oe%8hO2S8lQ2bQ1f!s:&!sm%mO<!&w$~!&w$rQ!&v{O!&LD$!us%nQ78Q6p!&w-B8i!&v~&!s+$!&KM~!&KM]O4O>Q83!z$%g031ES8o!#Nu$g031bS8pQ3hQ2`Q5K!&ni/2?O4S8qO4S8rO3g032>S8s!#OW&rO3O3Q1=Q!'Uq$!$Le+32[S8tQ1<f0O2S8u!zR%8uQ4\O2O2S8vp+01Lf1f2!',c$O2i3I2HxpB013I!s+$FQ1=Q8v!$PY-4!$Uu1!sQ$113Fg033Ep+04d!|U++04cp+01FO5!&K|'4dQ1yQ2bQ2=!sF$O1!&Ly'!s8%dO!&N+/4f!sV%!&M$-!&Q5%4T!&L|,4e!sN%p,1GO5g034d!sd$!t[/ep+01H!t[/fQ25!t[$D!sF$!%-b$36D!sE&gp,1Sg037RS8wg038b!$}9-!t'$pp,1SO6S8xQ2TQ1sQ!&1-&4!%{x$1I!}r$?Q!,Jd$58O2S8y!wg$:0S8zQ8yQ8wQ2TO3O2!sQ&!|%$8z!xN$x!sA&O<!u+,gQ1t!t60O5p+04b!#6[,p+04h!sD%!#8-$!&jn;4h!&q\34h!&Aa%!sv1i!tJ$!svDi!sv5i!uS$!#:`W!$OC%4!$OC94!$OCd4!$OC%4!$OC04!$OC$4!$OCB4!$OCW5!$OCb!w^-k!w%&!w^Bl!w^5l!,g;$!s]@m!s]5mO3!x;X5!$F_%5!$F_95!$F_d5!$F_%5!$F_05!$F_$4!$F_B4!$F_W5!$F_b!wE>o!wE450O3f1Q1!,_m&!vn$1gQ8DQ1xO2S8{Q2bQ!,nT&!#]E+2WO2S8|!'Qd$8!,oo%8~O5!sq824O2S90Q2bQ8|!sJ:!&Z2'3VO1O1S9!s'$2O2S93!tR/p,!+_d$3`O1O2S94!tR%95!tR%96!tR;HO2S97Q2bQ94!tRC22!tR%8!t2%9!tO%!tI%fO2S9:!shC1rO1S9;!sm%<O2S9=!u<,9:!u'&>!u'&?!suD!&^>&2S9@!wY9!tg%A!t$&B!t$&C!t$:4[O2S9D!v,$A!tLD2Q1_!uA%E!tT'FQ2b!+8k'!sf?2~!s`%GO2S9H!u2-k!ty&I!ty&J!#<;,!sj29!&_s$9KO2S9LQ!&A4,!&>v0!s$'!t]02Q!{+%!z]42Q!zR:2Q!z2%!yc42Q!yX:2Q!y;%!y/42Q!xg%!xQ42Q!x7%!wh42Q!w]:2Q!w;?2Q!v{%!ve12Q!vME!#6}X8!#6}%6!#6}97!#6}d5!#6}%5!#6}05O1p+05!&\3$!#6}<54!#6}W:!#6}a!wA+4!z5;5!z5;5!z5;5!z5;5!z5;5!z5;5!z5;5!z5;5!z5@5!z585!z5G!sm/6!v2;6!v2;6!v2;6!v2;6!v2;6!v2;6!v2;6!v2@6!v286!v2D!}?Y<!}?&:!}?:;!}?e9!}?&9!}?19!}?%7!u4$!}?>8!}?X>!}?k8!yr;9!yr;9!yr;9!yr;9!yr;9!yr;9!yr;9!yr@9!yr89!yrE!sk/:!uo;:!uo;:!uo;:!uo;:!uo;:!uo;:!uo@:!uo8:!uoB!|aY@!|a&>!|a:?!|ae=!|a&=!|a1=!|a%;!u4$!|a><!|aXB!|ak<!yW;=!yW;=!yW;=!yW;=!yW;=!yW;=!yW@=!yW8=!yWC!si/>!uT;>!uT;>!uT;>!uT;>!uT;>!uT@>!uT8>!uT@!|'YD!|'&B!|':C!|'e!'Mx%5A!|'1A!|'%?!u4$!|'>@!|'XF!|'k@!y<;A!y<;A!y<;A!y<;A!y<;A!y<@A!y<8A!y<A!sg/B!u9;B!u9;B!u9;B!u9;B!u9@B!u98B!u9>!{MYH!{M&F!{M:G!{MeE!{M&E!{M1E!{M%CO!{MBD!{MXJ!{MkD!xy;E!xy;E!xy;E!xy;E!xy@E!xy8E!xy?!se/F!tv;F!tv;F!tv;F!tv@F!tv8F!tv<!zoY!$<u%5!$<u95!$<ud5!$<u%5!$<u05!$<u$5!$<uB5!$<uW5N!zokH!x^;I!x^;I!x^;I!x^@I!x^8I!x^=!sc/J!t[;J!t[;J!t[@J!t[8J!t[:!z9Y!$@4%5!$@495!$@4d5!$@4%5!$@405!$@4$5!$@4B5!$@4W5R!z9kL!xC;M!xC;M!xC@M!xC8M!xC;!sa/N!t@;N!t@@N!t@8N!t@8!y[Y!$Bm%5!$Bm95!$Bmd5!$Bm%5!$Bm05!$Bm$5!$BmB5!$BmW5V!y[kP!x$;Q!x$@Q!x$8Q!x$9!s_/R!s}@R!s}8R!s}6!x}Y!$Dp%5!$Dp95!$Dpd5!$Dp%5!$Dp05!$Dp$5!$DpB5!$DpW5Z!x}kT!we@U!we8U!we7!s]/V!s]8V!s]4!xBY!$F8%5!$F895!$F8d5!$F8%5!$F805!$F8$5!$F8B5!$F8W5^!xBkX!wE8Y!wE4p+05S!-RR2!vx$!vp%!sa+[Q1gQ1YQ1jO2S9MQ!#v|+t!#v|%N!#v|%O!yW2!s`+PQ9;O1S9PO2S9QQ!#{P+55O2S9R!tx/!s['!sA%S!t=&!u-'Q!#{O$T!~s]a!yW&_!yW:`!yWe^!yW&^!yW1^!yW%\!yWC]!yWXc!yWk]Q!xS%!x=4^Q!x&%!wv1^Q!wk%!wZ&!sW/_!sW8_!sW-!x1Y!'EC%5!'EC95!'ECd5!$:'%5!'EC05!'EC$5!'ECB5!'ECW5g!x1ka!w?8b!w?-p!|x%!-]n+!vn$!vT%!sW+d!}v'fO2S9U!}A$vQ9R!~U&V!t'/!sR+sO2S9W!}m&9V!~y&X!xZ[!%p8%5!%p895!%p8d5!%p8%5!%p805!%p8$5!%p8B5!%p8W5l!xZkfQ!w`%!wU1gQ!wJ%9X!xZ%a!#886h!#881i!~X;i!yf8i!~X1!xMX!$AE%5!$AE95!$AEd5!$AE%5!$AE05!$AE$5!$AEB5!$AEW61!xMkk!wZ;l!wZ8l!#74<m!sW8m!#74b6!$A;%6!$A;96!$A;d6!$A;%6!$A;06!$A;$5!$A;B5!$A;W65!x1ko!w?760!#741i!#74161!#74062!~G762!~G-!x-Y!$6D%6!$6D96!$6Dd6!$6D%6!$6D06!$6D$6!$6DB6!$6DW6!$6Dj64!w?85!w?/!+Oy&!+qe+9YQ7!#Oq$Q37p,1Gg03:NQ1{O1O2g03:l!sR%{!$\M`!+0e%!+l&${O2!$\JB5o!$\J&O3O6!vQ$C!to&Q1PQ1^O1S9Z!+Q5%g03;OS9[g03<0S9\g03=>S9]!ux&7g03>JS9^p+069g03?TS9_!sw$f!,M?$S!s0%Q1Y!s9'!#Pw$!s=&!#IK'!sC%!w1$!s@%!yE%6!sA+,1G!s@'D!s@+j!v3$!+?Y2g03@1S9`!s0$A>S9ag03BGS9bO4S9cO3S9dg03CQS9eg03D_S9f!/210!s%bbO1S9gO1S9hO1S9iO1S9jO1S9kO1S9lO1S9mO1S9nO1S9oO1S9pO1S9qO1S9rO1S9sO1S9tO1S9uO1S9vO1S9wO1S9xO1S9yO1S9zO1S9{O1S9|O1S9}O1S9~O1S:0O1S:1Q1jQ2bg03EmS:2g03G;S:3Q:2Q9fQ!sO%4g03HIS:5Q1!,V?$:6!,09$:7Q:5Q1dO1S:8O2S:9O4S::Q3fQ9\Q9eQ:7Q1d!u`$RO1Q:5Q2?O1O4S:;!sJ%g03IWS:<Q6~g03JeS:=!sL'!sT/>!sx-1Q9GQ2bQ:2Q!tu%:4!tS$j!th%!,1{%:@Q!t`%AO4S:B!sf-@!t`:C!sJ&!t;04!$]l%!xe2!vY%DO1S:EO1S:FO1S:GO1S:HO4S:I!uS+KWS:Jg03LeS:K!t~1x!t~%L!t~&MQ1d!|d$1Q!/FZ%:NO3S:OQ:K!tV&92O3S:PO2S:Q!tr-M!uG:R!uG3:J!sr$!x`$1PQ3aO1S:SO3S:TQ!s}%U!w-01PQ1VO1S:V!w6$LO4S:W!v;1x!v;,!uv%XO1S:YO4S:Z!tD'!xK&N1S:[Q:Y!tq/\!sJ/Q:=g03NcQ1{Q:YO2S:]!sR/^!u<1!vi%!st$3!#>%%!vf$_Q1dQ!vY%`!uL&a!u&-_!vK:b!tX,40Q:[!zD7c!tP1YQ30!wZ&d!t8&e!t8-!sE$2U!sg/f!v}09K!v[&!yZ%gO4S:h!wz:!yO-24!yO%i!ug&j!ug,k!tU&l!t6-j!ug:m!t83!x@%24!x@-!x;$nO1S:oO4S:pQ3jQ9\O1O3S:qO3S:rO3S:sO3S:tO3S:uO3S:vO3S:wO3S:xO3S:yO3S:zO3S:{O3S:|O3S:}O3S:~O3S;0O3S;1O3S;2O3S;3O3S;4O3S;5O3S;6O3S;7O3S;8O3S;9O3S;:g03P1S;;!#9O&!#Fr'Q9OfI!#<L%9OQ1!+d]&9Of0O!+dM09OO2Q2L!sM$zQ1QQ4@Q1fQ4a!#78$;<O2S;=O2S;>O2g03QES;?Q9OQ;>g03QhS;@Q1t!+eR$!$m6%CQ1fQ2?O3S;AO1S;B!s<'tQ1g!t-&!#^F%fO2S;C!tP%!s6+D!#?f+g03RIS;E!t1+!,?u%!sN$!/HT&2?Q;D!sB%;D!sB$O2!se+S0S;G!se/!tj%2S;H!se$!s7$!se%>Q;D!sB$!se/WS;I!se+;A!uA&;CQ!,Zl+g03T=S;J!sM6DQ1t!sM'Q;C!s:'CQ;@p!,4u';KQ!vB'!s;%!vC,!sK-LO2Q2M!v9,S;MQ;E!sG-NQ!v0%6P!vD$M!v$0S;OQ;G!sT-PQ!uw/2M!uw%!/KK$!s\-QQ;I!s\-R!uR-L!uy-S;SQ;J!sO-T!sO,2Mp,1!,dU'S;UQ;L!s>%Q1CQ8f!x4,1gf8!#XG$;VO2S;W!xA$VQ;>O2S;XO2S;YQ1GQ!s?+!zp/!tF%ZO2S;[O2S;\O2S;]g03TcS;^Q;WQ;X!s+$\g03ULS;_!s4$WQ6}p-0Q;WO2O3Q8jQ!$vp%AQ1Cf!+S3$F!s4%!$wI$V2S;`Q2A!$v+%1i3J1y!sM$J!sS%S;a!u'$V!|p&;VO2Q;>Q;[g03VPS;b!t1&!s%0z!t=/!s1:z!sS&!s~$g03W6S;c!tg+WYS;dQ1z!tg&4O2i3K1m!sc$Ki3L1n!s1$LS;!,Ih$Q!%#4&QO2S;fQ;=Q;ZQ!tl84@!tlE!sJ$!tl+Q!tg'Q;dQ4@!tb,!t]%!tX'g!x$%Q8mQ;<Q1fg03X=S;h!%%P%!tL&aQ4a!tD:58!t>&!,q1%2!wJ'iQ!%%h$8mO<S;jOBOBS;kO<O6S;l!%%n&!%%h-!%%\9!%%8F!,AB$!z:%m!,AB+;Z!#4_';[O!,=R0;n!,AB/;Z!,AB3;o!,AB/!sh0!sF$p!,5b%!s%/3fQ6\g03XbS;qg03YNS;r!y5%Z7S;sQ1CQ2`O2S;tQ!s?$Q!s:&_O2S;u!s:1UO2S;vg03Z`S;w!sl%[IS;x!t;$!|}$y!sR'RO2S;zO3S;{!#Jn'\2S;|O2S;}!tf%Q;q!t/1aO2S;~Q!tp'\^S<0!s1%]G!s-&h!,B?&<1Q;uO3S<2!sj1TO2S<3Q!tE'Q!t@$<4!t@&!s/+;}!#P?&!#L_&S<5!+}s+3^FS<6Q1CQ!s+%!#P[%f2Q!s</!,B%$4O2S<7f5!sK'O4!s2/O4S<8f1!s^0!sd/3O2S<9!sd2!sM55O2S<:!t3;S<;!tD5<!+VTC!+VkU!,$S%!%0K+!+VZ&f!srX6rQ!,C:$3WO2S<=!+W\&<>!saA<=!tU0O7O8S<?!t\,!ugOg03^dS<@!+YpUpg03_HS<AQ77!tY'6S<B!+YiN!uv&VO2S<!,D,'sO2S<DO3S<EQ<A!,FH&3_oS<F!tH%Q6mO3Q<=O3S<G!+Z:,!uxB!,H|7!x+^<C!wy+H!udG!uY+4:O2S<IO3S<J!xu$s!x:+!t]X!s|%76O2S<K!th0!y`BJ!,G8/!tN%!vcB!tmV!tb$g03`RS<L!xe,2}O2S<M!s4&12!#54'NO3!u5+!,J|8!z$$O!t|F!zAFk!v`,1XO2S<P!wl'[O2S<QO3!sD'PQ74O1S<RO2O3S<S!w0$N!xr+T!~og!+iS'sO3S<U!t'+V!w%BUQ78!+c/,7O8O8O8S<WO8!+c<Bi3M4__x!#>l$Mi3N4__x!+nh$Ni3O4__x!+o1$Oi3P4__x!+oK$P!sd$B!#<g5!#KS,!#7b$XQ2Af5!#HR0<YQ;AQ7!%ze%S<Z!#M/&gf!/te$!#Iq'f2O2f!{B$[!#J]'5IQ1GQ<X!&bB%5!|a&\!,Lc+Q2>Q76f5!#IB$<\!,Lk+!sB'Q1Uf5f4O2O2f8!sM%1g!s%$X!xj$Q<RO2S<]f!#ol&!#Hf&!%'&%<^O2S<_Q2AQ<^Q2J!uS,!#@l/<`!s;2!,Mv%3M!s+$N!s+$O!s+$P!sD$Bf0Q53fG!#l8+,1KfHfLfMp+029p+04Jp,3HKWO;S<a!#eb$i3Q8__sat177pB213Qi3R!s8'8!s8$Ri3S!s8'9!s8$Si3T!s8&80!s8$Ti3U!s8'!yH$3Ui3V!s8'2!s8$Vi3W!s8'3!s8$Wi3X!s8'4!s8$Xi3Y!s8'5!s8$Yi3Z!s8'6!s8$Zi3[!s8'!u&%[i3\!s8'!u&%\i3]!s8'!u&%]i3^!s8&9!u&%^p!%D<%i3_2r!s:%_i3`2q!s2%`!s+$=!s+$!{f$3!{f$3@!s+$A!sd$0i3a1q!s7$!vo$3B!s+$C!s+$D!s+$!%G'$9O3O6O8Q3RQ5B!'dg$<bQ<!%>g$MQ1?Q<bO1S<cg03a5S<d!#W7%8!/|p&3b;S<eQ!#ii$:Q!#ida5Q!#id-7!#id;7!#id<Q9`O3Q9aQ9bO4S<fQ:1O2S<g!,vo$1Q2bO4Q5DQ<bf0O2S<hO!/{2'3cES<if0O1Q<eQ<fQ:9O2O3O2i3b2bspB013bO2eQ!#l_+Q9cQ::O4eQ9[Q9\Q9dQ:;Q;9g03dBS<j!sN'!v'$4:Q1tp+028!#Kl&a!%0?'<k!}H'kO2S<l!,aS+9I!#K#1<m!%O=&!%O1-!#L_E!%O=$5a!$-/'<n!t2'R!,cY-9V!t@3o!%Os55a!$:N'<p!u3't!sn0N!sn3q!%PQj!,dJ'!+v~S!#:k87:Q6hO7S<r!#;='!,NBD!#9%$S<s!#9+&!#8u&!yo$tf!z7$uQ!,NK0!#5k$S<vf0Q4<p,1Sp!%G[$!t$$!}R%Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^i3c!#3i&!#5[$ci3d!s8'!#5[$di3e!s8'!#5[$ei3f!s8'!#5[$fi3g!s8'!#5[$gi3h!s8'!#5[$hi3i!s8'!#5[$ii3j!s8'!#5[$ji3k!s8'!#5[$ki3l!s8%20!#5;$li3m!s8'!u&%mi3n!s8'!u&%ni3o!s8'!u&%oi3p!s8'!u&%!,bv$aS<w!}%&<kQ!|Nb<nQ!{v8<pQ!{Fm!#{Jc78Q<I!#{BB!&w8%:O2!%Xn-!z=s!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!xE+x!xE7!#^C$PQ9EO1S<yO2S<z!#ZZ+<y!#h;+zQ1Q!s7$S<{!#4Z2|!#Ze/<y!#Ze3<}!#Ze/!sh0!sF$~!yx`5aQ!%G-&=0!#6P&4!#6^/!-,#2=1!zV~5aQ!%J:&=!,|3&8|!t^/8!,tu2=3!u<$!%F=%=4!u-'A!u<0B!s\35!s\$!%Gu%=6!sN':!s\0!,~&2=7!#8h'!#8k\!#SZPh!#NPGmQ<IO3S=8!#RzJ!,snA!so&!#RE8!s_F!,2|'0!|/$O3S=9!#Vt,!#;7D!s+$!,qh=4:O2S=:!,qh2=:!,qh4!sQ%;!|J3!,qh576p,1SO2Q48!#;z%2?O!,j;$!#4c~!#4coi3q!#:<&!#<-$qi3r!s8'!#<-$ri3s!s8'!#<-$si3t!s8'!#<-$ti3u!s8'!#<-$ui3v!s8&1!#<-$vp!#5w$=<!#;>~!#;>u!}nB!#\=Vm!#W1/<DO3S=!#b}'=!#b}A==Q78Q=8!}m-!,;:B1GQ2>f0!{s%1sO2S=?O2S=@Q2AQ=?Q=:!#Sb%!,;0&SO!sv%!#<l~!#<luO:Q3RQ!#P=-<cQ!#P02!#M`&7O!,}Y%!+q\'O4Q!#N;+Q!#N60!$'H%2O3S=A!#rX%!#N86;!#N80>Q;8Q7E!sy'e!sJ$!sr'S=BQ=BO3eS=C!sn3>O4eS=D!sq-BQ;7Q!$&^,!$T:$9GO2S=EQ2bQ9JQ9JfN!$&i&J!xh$!$&i$J!$&i4J!$&i%JQ;>O2Q;?!s1%Q;@Q1k!$#A%!$&''k!$&'0!sF%S=F!$&'%!s6'G!#~p+Q;E!sn,!$%s,=G!#@z$=G!#]E/Q;G!sU,!#~j,!sU%>Q=G!#~j/Q;I!sU,!#~:&=F!#~c,Q;J!sH6GQ1k!sH+=F!s:'CQ;KQ;MQ;NQ;OQ;PQ;QQ;RQ;SQ;TQ!$#&4;YQ;]Q!#x$s;mQ;nQ;oQ!#vl7!#sH+Q!#q4D!#nmZQ!#muP!#mj+jO2S=HO3S=IQ<AQ!#mL6!#dYF!#dQ$!#dI$!#dA$!#d9A<YQ!#c`1jO2Q!#cO,!#aTTQ!#a$&pB!#5Rx2a!#>e$3_!s+$!#^|G!s2$!#^wK!#5XCgQ9G!#\j+!#5K;A!#\[$!#5C;B!#5C0CQ;6Q!#\P5k!#\P$<wQ<xQ!#>>~!#>>~!#>>|!|F%J!#>>'K!#>>AJ!#>>a!}b$LO2S=MQ2AQ=L!#>>~!#>>~!#>>`@!#>>;!#=w?C!#=w35Q!#=>/IQ;4!#=>/!&%-+66O1!s0,p+01@!$VU&!sE+!#=K'!#h@'!#=R3!sS+!#<m$!sb,!#=`&!s8/!#:yP1!,tT/6=!#@5$NQ!,t<&6=!t5&S=O!#ql$!sC4[O2S=PO2Q;^Q=NQ=O!s+$PQ;_!s/$N!$:b%=N!$:bA;a!s|-!s0,!uy/!%W|$;>Q;[Q!$6-$!#=%|Q!#f[r!#3$A78!#Rw/1`O1!#}M'S=Q!$/ED!t2I!#zq,S=R!-7JC=S!#3V%<tQ2Af0!0],$=T!xz%7=Q2Af!0cb$O2S=U!#<d-S=Vf!$fc&!%<>$6<O!,_2,!#<Y~!#</s!#3I$4O2S=WQ1s!#<:EH!#<:AI!#3^0QQ;3Q;@!-Sq'=X!$Kx,|!$Kx$=YO1S=!#A5'y!#Hs&|Q1}!#Hh%!sd'[!$HZ,=\Q;E!sA,]Q5p!#Hn,[!#Hn%[!sE$!#H?&S=^Q;G!s[,_!}f$!tV$2S=`!#I#&|!sf&>Q=[!$Hk0=aQ;I!sf,bQ=Y!u-'}!$Hj-=cQ;J!sN,d!sN,=[Q1y!sN,eQ1}!s='!#I6N!#3#%!#?WQ!#33E!#\m$!$@v:!$?6,!$?'%Q!$>\+w!s+$xQ1CQ9ZO2Q;vO3S=f!s?'!$@G'!#:E%2S=gO3S=h!$?,,!t44!$Aj'!$A_&=f!$?_0!$?J-S=i!#J|+!$=v$!$>V2!$?L&5Q<;O4f3!$=f/=j!$=f}!#5\-!0z~&O3S=k!#5d'l!#5bB!$=IH!sx+O7O8S=m!#MZZ!$=DU=kQ!$=?1=n!#NHON!#NH&xO2S=oO3!$=1'Q!$=+$=kQ6mO3S=p!$=/$=q!#Na4!#hSg<O!u#J!#hS$r!#hS/S=s!$<RY!$<G%!$8='=t!$:;:8O6S=u!$<;~rQ!$<6$<!$<9&!zv'2S=v!#=\,w!tq;9O6S=x!$<-a!$;G$=v!t=+y!su,e!suU!,}n1:!#CF$!#L7'<N!#cO%z!t>&!zuP92O2S={O3S=|!v^$U!}A0}O8O8S=~!#V@cB012Ci3w4__p!$<1$w!#7^;!#;]$!$;c'!#;T->0Q=Y!$;c+>1!#W%+3!0y]$!#<y&!$;c'>2!$;c0f7!#n2%3!#n2$>3!$;b33!$;?$!$;Y16f5O2O2f:!$<$%]!t,%4Q!/Bd&f5!wc$Q1gf6!#@&$!#oE&6!w-$Q<^!$;Q9>5!#X{R!#ow$!s8$wf0Q53Q2>Q4;!/&7$>6Q48fG!$;j'p,1S!$;n9=S>!-\}$!#D9}!s2$!#Yjq!w;+!#fZ&MO2S>8!wG'!s<'4O2S>9!#kA$>:!$@Z'>9!{_%>;!s4$!$b-$O2!#DL5Q!#DL0RQ;2!#Y`6y!#Y`~!#Y`~!#Y`~!#Y`,oO3S><!#5g&>=!sdA><!#Y`axO2S>>O2S>?Q2AQ>>!#Y`~!#Y`~!#Y``M!#Y`XR!#Y`31!#Y`0UQ;0g03e^S>@!%3}B!$C,$!&iJ2X!&iJ%R!$vi'8fQ8g!s7-!$0h+!-|,'>AQ!&iE3Q8k!s[$?Q7E!sr+!,fC&!$i1%!sg,BO<!$7c~!$7c~!$7c\!$TS'!u|'!$XR+!$7s9>A!$7k~!$7k|O4!y]'!xw&9gO!&p+'3!y/%3UO1S>DO2S>E!ye:!y\2>BQ9gQ>D!ye&!sb%F!y`~!y`~!y`[>C!y`,!uw%G!y[DE!y[~!y[~O4O@S>Hg03g<S>IQ!&p9%Rg03hIp!/]3?>JQ8qO4S>K!s\'!ya&!s?+LO2S>M!yPr=0Q!$=E~Q=2Q=3Q=4Q=5Q=6Q!$;e0!s%8Q!#IH1!#Z-8sQ1CQ9iO2S>N!$qf0SO2S>OQ;z!$qd+>P!sf&!s/9!$qm0!#YJ2!s+4!#YK&7!$pX%6O2S>QO4f7!$pZ,2!s2-1!skF7O2S>RO4f4!s_-3!sS4!si&:!t:/S>SO4O4O4!$?>Z!#OYE!$h0$mQ=vO3S>T!s-&U!#Tl/!#X{ArQ6rQ>T!#Bv,!#Wgn=xQ!#W+>!#VW<:O6S>V!t_u!t=:;O6S>W!#6/AUQ!$n~e!#Wz$!w7+S>X!tb;<O6S>Y!#YRz>CQ!$w;'1rO2S>Z!yG+!t^9=O6S>[!t\\!u_=>O6S>\!u]y!$yr-29!%No'S>]!t\;?O6!tY~!tY&4!tY/^!tY;@!tY~!#3%0!tN9A!tNH!#F,E!y|%4O2S>_!um+`!t$C!#_Kg!#5z'<PO3S>a!#_Y&SO2O3S>bQ6rQ!#_NI!#_5$!s}%>a!$,B$>c!#_C,!s$5!#_GXi3x4__x!-db$xi3y4__x!-d|$y!#_c-!#_[$i3z4__p!$tf$zi3{4__p!$tf${i3|4__p!sp%|i3}4__p!sp%}i3~4__p!-f7$~i404__p9pB0140!#>GS!#ZZ'1U!/Cm$S>df2O2f1!#tr%;Q>!#_y$!#`@$!0Xg%f2!#`@%e!#`@32O2f9!sX-;!t/,2f!ya$ff4O2!s^3Q>fO2f<!s:-!#Ik%f8O2f>!#a714f6O2O2f@!s>+2?f;O2S>gfB!s:/!ts$hfD!s:/8O2S>ifF!#R6&f;!#a}';!u,%!u$+:!$|^$>j!z7$Q1gf;!#b,0;!#b,$1gQ>j!/f<%!#b56!s+P!#bPA3!,W?$y!#b\4!s+$z!s+${!s+$|!s+$}!s+$~pB1140f0Q4<Q4XQ4]Q53Q5!#eY%!'^]+>kQ5!uV&2?!0$N$>6Q!++S-!0/d+!'^%&p!/}j$!#H^+fRp+02>p+02Bp+04Np+04Op+04Xp+04\p+04lp+06A!#d'%!'<N$!#Kf~!#Kfs3!$w1$r!s+$s!s+$!/LP$ai411ApB2141!#dK31O2S>l!ye%!#d5&!#d&%l!yW+!#[N3U!#[N0WQ:~!$L64:VO2S>mQ2bQ1yQ1yfv!$5p%1y!s+$!$%Y%!$5b31yO2S>n!$%c%!$5W&!s1$!$5PS6ZQ2A!sm'S>o!}-%!s<,[O2S>p!$50$6ZQ>o!s+$pQ;_Q6Z!s%$}p-0Q6Z!$50D!uZ$Q>n!$4k~!$4k~!$4k>!$`d41aO1O3S>!#zQ&S>rO7S>s!#<Y+!#?6[!#g4'!#g1F!%16/!#g3G<tQ!$a_$45O2S>tO2S>u!#74'!$ai$!#gM$v!#78$>v!%-$2!#gP'p+04`!$5H~!$5H~<g!}Y$!$5=CL!$5=AW!~k1ZQ:}!~k0!'FN&!s&$+01B!~e%!%T\$!~f&p,1G!~g3p!/e,$>w!%qX&!~i&!s2&!~jUN!1rg$!so%S>x!~k&!s=,!~l$y!~l&NQ>x!s+$y!~l$N!s%$!~l%!$@vD!uf'Q>w!~n~!~ne!-wU-!sH:!-~h+=R!#EbD!}}$k!#@W%1O2S>z!#@x+2O2S>{Q2Af2!%7c8!-w=-61p+065!%$B~p!|l~=WQ1x!|lFYO2S>|!|o@Z!|o1\Q:|!#y=~!#y=~!#y=8!z8D!%MDWm!$6~1!/,wI!wk$f!20q$!$+~'!z`9<O2S>}pB!#iA~!#iAx!$EP+!#D6%!zE$~Q=BO3O1!z@4\!z@1^Q:{p+05V!sj1]O2!$is$!se3^!se1aQ:zQ;@Q3!/~[%?0Q!$Fq'31!$0v'Q1v!sI,!$Rw%!s6+2!$F|,?3Q;E!sA,4!$F|/?2!#=\$?2!$2N0?5Q;G!s[,6Q!$Fq-!s[%>Q?2!$Fq0?7Q;I!s[,8!$FI+?1!$Fq-?9Q;J!sN,:!sN-2Q3!0J}'S?;Q?1!s=&!$Fq~!$Fqe1!#kr/g03ibS?<!$Fv&!sU$<1Q>NO3!#l30gO2S?=!#l30bO2S?>!s\,;vO3S??!#kh%!s|+!sh&jO2S?@!$Fz,v!#lj$!#mD&=g!sB'z!s/&?=Q>O!$G>,O2!$Gt'!t'+!#mo19hO2S?A!uF3?>O3!t?&!tA/;{!sO4@!uo,!$IY&!sc%!s:%!$J@-!sF'!tr'!tx0!#no-!#nk7!#mE&!%aR0>Qf8!#mr,8!sC0!#nC$8O2S?B!sM2!$Ii,!#o23!t8'4!t81R!si=!#o:'<:!t&3!$JlY!$n|J>_!$GD26p!%^&&_!$@e$!#f;$1O2S?C!$C8'!$GQD!$JS[!$IeP>_Q7a!$IZ$!$I>{>V!#pUB>W!#m?G!uEH6o!$D{%!%2d&!#hQY=wQ>Y!tcb?C!#>K/!srC!#g{,!$F#$!#ecd!s+$!'nT$yi424__x8pB01!/Qv%!#ea/!#7'D!$ux&f4!#;u&ff8O2f5!$}E,!#;L$>iQ2Af8!#;C1DQ!$F_-6Q30O!$F_,3!#db%!$F\0!#dh%f4Q4:!#d_4f4!#d^'!sM%7Q2HO!0%7$Q!#dZ-:f7O2O2f?O!2LK%f:!#BJ$!#JR$!$G&+:!#d',f9!$G#':!#cx0:!#cx&f9!%[j$?E!#cz_!#ctM4!$>4$!$GX5!$GM$A!$GO%f@!#bo-fHfF!$GW/6!$G\$+064p+06<!#ba%DpB!$Gc~!$Gc~!$Gc,_O2S?F!x'%!#b>0?F!$GB<a!#D_0bQ:y!$GB0GQ2HQ31p+03V!#Lz~!#Lzu7;Q7>Q!#JU~!#JU~!w1~!w1v!z~%!v}~!v}~!v}%<zQ<|Q<}Q!%Nga!#U8~!#U8[6{!#AXIzQ6rQ!%IxKQ1CQ2>Q7j!$WZ$?!#9s$3!%I73!+&a+8!#fB~!s+$!#rO~!}Q~!}Q|!$Uoz!/b0+?!%~_A7bQ78Q6!$':&O!$UaR30O2S?IO2S?JQ2AQ?IQ7jO!$Ua0G!$Ua~!$Ua~!$UaM_O!$UaWb!#=y0cQ:xQ!%Fr4c!sL1eQ:wg03jNp!&be<!1,#<!1,g$O=Q!1$k,GQ92O2!%Te%2>Q4;!#n5$O2!$Gq~!$Gq~!$Gq0!#JN%!|z3!#Un-2O2S?Kf1!$Db,?L!$D\|6mQ={O3S?M!$DNS!0>z'!#O$-!tWV!tI%!$6mO!#3^'!%\oH3!#Mq$!$4?+f0!z#$!$46+!+?R$!sF,1!$g^$?N!$4=$!#LR/2!sB&OQ7dO!#z#1!#Ks$!#z,%,1GfR!#p@~!s+$!$-;~!$-;3!s+$!#Jv,>~!#OW$!$-'1~Q!-vq%!#3p4e!#3J0fQ:v!#z>-!/gd&!/i'$3S!0<U6?!#z:,7E!/i:%!&N|-7IO2S?PO2S?Q!%<_%?Q?Q!%<XZ?O2S?R!#Rp$Q?QO2S?S!#SM$!s<+!&X</UO2S?TO2S?!s0$V!#za$?RQ?S!s+$VQ;_!s/$R!#za%?R!%<YE?!$d'%?QQ?UQ!&O^^!&Nq';fQ?PQ?T!&Nf_!&N5-7IQ4UQ!&N0M;iQ2UQ4U!&N6&UO2O<OBOB!#}5Q!%qw$?TO2!%ql+!s4$?!+{-/!%qV/?T!%qV2!%qS/?U!~90=!#8XG!$_cC!$0V[!#^l,!sSB!%1I2:!%@#,!#B6<!{5&5y!%x$~!%x$$!#}{z>|!#3}$1Q2U!#A+Gf!#4:0hQ:u!%`O5KO2S?WQ!'BW,!s/+fM!#4N%!s@+!#4T'!sI+!$;W2!'CD'2S?XQ2L!sb,!$;c&!s7-!#4aS4ZQ2A!sy1S?Y!#4\$!sB3[O2S?Z!#4L$4ZQ?Y!s+$ZQ;_Q4ZQ4!$;u&4!$;uE!v84Q?X!%In~!%In~!%In?!#Ak&!&FU$rQ!$;y+?!$XT-!%HxD!vk$!$:^&!%u[$[O2!$:e$?\O2Q!%Hk0f!,f^+p+04L!$:E~!$:E~<g!|_$!$0WCg!$:EAh!$zZ2:t!$zZ0lQ:sQ;@!1%%'?]!$$e+25!$$e+26!$$Z$!sN+^!$$Z-_Q;E!sA,`!$$Z0^!$$Z%^!#l=1aQ;G!s[,b!$$Z0^!$$Z%^!$$Z1cQ;I!s[,!%G},26!$$Z/eQ;J!sN,f!$$Z,^Q25!sN,gQ26!s=&!$$Z~!$$Ze!%FY,!%E}D!#xN~!#xN,!%;>'24O2S?h!#xY<!%;:j!s8$!#sr<>0!#s&/3!1%R$!%:R,!%8i`Q!%8+~!%8+~!%8+1jO2S?i!#oG7i!#oG<l!#3S0mQ:r!%7c525!%7c~!%7c~!%7c~!%7c+?hO3S?j!#;V'k!#UMAj!%7c`!}P%lO2S?mQ2AQ?l!%7c~!%7c~!%7c`j!#a$Xm!#</3q!#</0!',l'!#G9-!+nX,!%jJ$!s0'p+01A!#T[&!sE+!#G4'!&SJ'!%jJ4!sS'!#<u%!sb+!%jJ'!s8-!#TpZ!si$!%jJ$?nQ!0^v&!%jJ+?!$\9%!sC4[O2S?!$\@%?nQ?o!s+$pQ;_!s/$n!#To&n!#ToE!s|+!s0,!uy/!%jJ~!%jJ3=SQ!%fl$!tI$!%fl%;!#E'~!#E'~=W!~l$!#E'Co!#E'ApO4eg03khS?q!{m%O2O6!s$Ug03lIS?r!t'/!'7|%:Q;:O3O4S?seQ?sg03mV!t9$!tX'8Q<fO3!sU'pQ!'9n2!'8n'l!sA4!':C'!':n&!';>'!';i+!'<>'!'<k&!'=V+!'>3'!'>`'!'?;&!'?f'!t:,!'@S'!'A$&!'B;&!sJ-!'C@'B!sA4!'E=%Q::!#3l&!$As-!s$KS?tf0O4Q!w0+8Q<fQ?tO4S?ueQ?ug03njS?v!x|$=!'Pb%!3e['QQ1RO3O2S?wQ!3e~$G!sO9]!sO+xQ1eO3S?y!sR<f!sR+zQ1lO3S?{!sR<p!sR+|Q1uO3S?}!sR<s!sR+~Q20O3S@0!sR;23!sR'@1Q28O3S@2!sR<:!sR+3Q2;O3S@4!sR<<!sR+5Q1Tp!#7^%3S@6Q5jO2S@7O2S@8O2S@9O2S@:O2S@;O2S@<O2p+060Q?vQ?yQ@<!'YJ$?vQ?{Q@;p+05n!s4$}Q@:!']i$?vQ@0Q@9!'^P$?vQ@2Q@8!'_5$?vQ@4Q@7p+05j!s4$6Q5j!'Yx%R!$Ey$!s$,!uF,?wQ1TQ!&gc';!&gcb6Q!&gc-8!&gc;8!&gcJ@=Q:1O!/^L'!u+&x!u+&@=Q:8!sD4z!sD-?!sD4|!sD-6!sD4~!sD-2Q:M!'N[$@>!sO3@1!sO1j!sO&!t>4@3!sO-i!sD45!sD,9fQ:FO1S@@!sL&!'fE%!s$-S@AeQ@Aeg03oEQ@=!wz%3f!,-6$g040SS@BO2S@C!,3d%@BQ1QQ:1O4Q3fQ!s=0]Q:8!s=6fQ:?!s=6pQ:6!s=6sQ@>!s=523Q@!sk62:Q:i!s=6<Q@@O4Q3jQ@!y#6S@DO3S@EeQ@EQ?vQ1GQ48!$iK$!2[54!s%~!s%Q!1DNHS@F!sKE!s$AS@GO1S@HO2S@I!#C<$!$rL+YO2S@JQ2AQ1YQ!sJ%KO2S@L!sM&4!3a4$!~4&8hO2S@MO2S@N!sG'!#dQ0!si%OO2S@P!t8/p+067O2S@Q!0|;$67Q1PQ@!{5$RO2S@SO2S@T!tk0!#3&$9O1O2S@UQ!&0b'9O1Q!s[%VO2S@W!s[&!$o/+1!2`q4!3[{-!s%~!s%=b!woE!s$cS@XO2S@!xA$Z!vh1D!vh-[!#I$+!vh,\O2S@]!#:3%^O2S@_O2S@`O2S@aO2S@bO2S@cO2Q?vQ48Q@I!#T{~!#T{u<sQ!&r,1j!$#O~!$#Oz!$;/~!$;/vp!&xRq6hQ>rO7S@d!#b{Im!%YU+!#4J$e!#Ye&@fO!&dyH!&y/&f1Q>tO2S@g!&7z$!sv%h!#av22Bf0!&d0+!y}~!y}~2aO4Q?vQ@LQ@c!s/$JQ@K!z9~!z9y!$\7>!&2|:=gQ;zO3S@i!&2t3!%XK89!%WuC<7f6Q>QO4f6!sP-6!$h516!$gb+6!$gb0O4S@j!|?[!|+?!&'`-6mQ<NO3S@!&2Q&Q=uO7S@l!$c=Y>]Q=xO7S@m!sg[^Q>VO7S@n!sgZ!$+RE<M!uc'>WO7S@o!$e<_!%M}/7O2S@!'L`&S@q!t$C!'Bk-!u/E>a!#pg'!$epl!#ph1B013z!%K:B!$c`&5Z!&+D%@r!#?^'!s6%sf8O2S@tQ1GQ@sf:O2S@u!s3&<O2S@vQ!$d%$6O2Q>!&yv&1Uf6Q1XO!$cRL!$c@G!%H06!%Gj1!%G?+!%G5+S!$cH+!+,~$4Mp+04Vp+04Zp+04jp+06?!$cA%!1Tm$!#?>~!#?>~!#?>~!#?>~!#?>b!#qpE!$-:+@w!$HR-!s`?>aQ78Q!#?]'!#?ZT2>f0Q4!+[l$2AQ1Uf1!%Q}$@xQ@H!$G44!#?f$3!zh+n!#?g~!#?g~Q?vQ@NQ@bQ?vQ4zQ@M!#K:~!#K:~|!&'4'+04N!#K>~!#K>~!#K>~!#K>~!#K>i!#}pF!'Y|${O2S@y!$TZ5!#KpD8n!#3-a{!#3-%f1Q8h!~{;z!zN~!zN~!zN0!~~&PQ@a!~~$ZQ@O!~~~!~~~Q4]!$?Q/V!#3#~!#3#~!#3#~!#3#~!#3#i!$Ef/!#V\V?\O2Q!#VO:Z!y:~!y:~!y:1!}k&TQ@`!s/$QQ@S!}k~!}k~!#i=%!1fe$!s0$p+06D!}q~!}q~!}q~!}q~!}qn!&sD0!#b/KR!%~}'!~KIS@z!~N/=T!#=A&@R!#=A6S@{!'G?$!#pN$U!z#~!z#~!z#/!~^&WQ@_!s/$UQ@V!~^~!~^~!#t=+WO!1rj%!s5+p+06F!~h~!~h~!~h~!~hvQ@zQ!|2,!wG,!wS~!wS~!wS4!|<&ZQ@^Q?vQ6NQ@Y!wg~!wgw!2-106?O!%3/~!%3/y!%2{~!%2{~!%2{:!#;c9{!#;GUX!#;GKQ1CQ?G!#;4%XO!%9?99!y6~!y6~!}_&]Q!$;b%[Q@\!#:u~!#:u~!$+J&!#:u+D!#6H,E!#:u~!#:u~!#:u~!#:u~!$14'!#:u%!wS~!wS~!wS0O4!$Da:!#s>%g041aS@|!$Dc%<!$Dcb7Q!$Dc-9!$Dc;9!$DcK}Q9~O2S@~!#kZ$@~Q@HO2!$;c1@|Q@}Q:0O2SA0!sO%A0!sO>DO2SA!&j}%A!#`M$!sO9EO2SA!#l}%A2!sx>FO2SA3!sO&3!#Kv$!sO8GO2SA!2l&%A4!sO>XO2SA5!sO&5!#8O$!sO8nO2SA6!sO&6!sx'!$EH5A7eQA7eg042kQ@}Q!$EC$58Q1CO2SA8Q3i!%-[%9!w+$4SA9Q3fQ!s@/:0!s@&:!s@4DQ8hO4SA;!s@4E!sZ&<!s@4FQ@RO4SA=!s@4G!s@&>!s@4XQ@XO4SA?!s@4n!sZ&@Q3jQA8O1SAA!$EY3ABO2SACeQACQ1RQ5jeQ5jeg044:!{l&=!{lc8!{l0:!{l<:!{lJQAAO2SADeQADQ?vg045ISAE!$Uo%<!u,&>!u,c9!u,0;!u,<;!}sKAFQ3ig046WSAGQ3|Q:TQ40O4SA!x}$IQ1GQ!u=-!sU$Q!sP&K!+wn%:NO3SAJ!s^&KO4SAL!s^B@!s^,M!s^&NO4SAO!s^?P!sP&PO4SAQ!sP?O!sP&!z%$S!sP?`!sP&TO4SAU!sP?d!sP&VO4SAW!sP?k!sP&!{i$Y!v$B4Q1jQ9PO3SAZQ6~O4SA[O4SA\!s^D24!+sm$A]!s^&^O4SA_!$EM$A`O2SAaO2SAbO2SAcO2SAdO2SAeO2SAfO2SAg!%K^s!#>IG!#>1-!#>U:!$9{D!$9~H~Q!$9p>!$8VD!$7WD!$78D!$6qD!$6$E!$7|9YQ!$&Z0!t-:!$6-O!$8N[!&[~'!$+2AbQ!25k/7!%uhp!$6v7B013{!yUE@rQ@tQ@uQ@vQ1Gf>Q2>f4!$,E,2?f7O!%sY&7O2!#>#+!&Xa$7!$,b$Ah!3?S&!$~\$Ah!&R2$!+P2:!$7-v!s+${f0Q43!$77U!&W5550p!&W:,Bp!#Lg~!#Lgz!wu/<eQAF!&Vr$Ai!wv2i!wv/eg047cSAj!sV$TO2eQ3|p-0Q8s!#76%AHO3g048nSAk!#7W-8o!sG-SAlO4Q!sl%AlO2n01!2sd$20101eQAIeQ?vQALQAgQ?v!tw&!,#y$!td$9N!%,/$2J!#7^~!#7^<!$J[e!#7R0!%\57!s+5!&2X,9!&zT1!&2k0?Kf4Q<7!sJ1O4!%\{-!&2WY!$F{FE!#5S'!$Fs`6r!'V#+!sr+7:O8SAm!&1:E!#7d[!$H8%o!&q{+An!&pS:6O6SAoO!&q~}!&w`'SApQ!+fiG!t99<HQ=u!sd-<V!#9^^!%;4F!#3g&f1!'H^$AqO2SArQ5cQ>{!#7~$SAs!s/%!#4?'f4O2SAt!+bI&At!#9T&Atf9!~`%!s{%4!%8U%!#9%V!&,33!#8f'!#8c7Q9Nf=!#8V1O;p!#8F~!#8Fyg04:8SAuQ1t!#Fo~!#FowQ!#i6W!$``J==Q!2QWNp!$0t-@gQ2>QAq!2QC3pB!$`F3lO3SA!+BA$!#`-~!#`-v2!,c$%!#>v17O2SAw!&9o&!#>v%w!#=8+O2e!#>'&J!#>q6KO3Q!#>l:KO3SAx!#>l+x!#>l5L!#>l$OQAf!#>l,J!#>l+I!#>l~!#>l~!#6O+!#>`>!#>T&2!#>A2!$av,SAy!s5/!#>I~!#>I-=I!#=U2!#=P]<HQ6!#:_4!#:[J!+:3-!#:7-jO2SAzO2SA{Q!#:'->{f3!#9e-2!#9e8!#9Y/!~I%<!#9%$IfL!~N%!3;|$!#J?~!#J?vAuQ1k!#8r~!#8r~!#8rzJ!#8rcz!#8r9Q!#8b~!#8b~!#8b8@O2SA|!#8b1|!#8b7M!#8b6N!#8b=NO3SA}!#8b+}!#8b5O!#8b$QQAe!{&~!{&v!{#Y!&}wg!+X#'!sSA!&'l$!2m1+A~!$'lH!&}d$ArQ2>Q?!5lt%B0!$'x5!#A]%2SB!%UJ~!%UJ{!{u74O2SB!&,T0QB!&,U$!v#&3!{x,:P!{x7P!{x>PO3SB4!{x+B4!{x6Q!{x%SQAd!#A\+1~!t]+1}!#YJ~!#YJ~!#YJ8!#YMU5!#Y%$!$|e-!,Gk0<9f5Q<:!,GK2!&7J/B5!#B,|!%iI%CQ=o!,=o,!#B8dAn!#VW^Ap!#VW0!#W=Tx!#l#O!#W_+SB6O!%kx~!%kx$!#D1-x!}w$!#DV-<Xf6!#WG$<Xf8!s0+:O!#jE&5O2Q<_!#WL:SB7!#WUD!'~B9!#W[@!%?Y$}f1!#i746AO=p!#Ek~!#Ek~y!#Ek~!#Ek~!#Eky><!#Ekb!';P%!#Ek~!#Ek~!#EkKMO2SB8!#Ek0B8!#Ek6:O!#<q6R!#<q=RO3SB9!#<q+9!#<q5S!#<q$UQAc!#<q,gQ?1!&jA$B!+--+?1!#<|~!#<|s5a!'&4&!uL&31!,&O-?1!#S>0!#=TW!#<G~!#<G$@pQ7a!#<GA!#9h~!#9h'7e!#9Y+!#8n~GQ?1f3p+04Yp+04]p+04mp+06B!#8n~!#8nz!&Ks$!#8t$31!#O]~!#O]~!#O]N!3<DJ7bQ!3<'R!3;n$7d!#8h3!$Yk+=!$S[~!$S[}!#8l9_O2SB;!#8l1;!#8l7`!#8l6T!#8l=TO3SB<!#8l+<!#8l5U!#8l$WQAb!zz~!zz~!zz]!sH:9!#W{B7cQ!#V|$!{8J!'K{,!#IF$!&WC$Q2>Q?O!$3Z8!{X1!#Gb$!$WQ~!$WQ|!{Y6YO2SB=!u|-1gQB=!#W=+!{Y-d!{Y7V!{Y>VO3SB>!{Y,>!{Y6W!{Y%YQAa!#AG+27!tZ+26!#A<u!{t%!|$&!#W:~!#=n-!#qvF3!#qv23!$1]$3!#qn~!#qn8!#Vg'?h!#Vgr!$/n95O6SB?!#VD^!$0T/!#Uz&!#C1P2!,E63!#UX1!4Wz$SB@O2SBAQ!$-;43O2SBB!'t$$GQBBf6O!#sJ,3!$-1>!#Cd52!,E]+4<!%75/,1SQ26fA!#U2'lO!422$!#U$~!#U$y25!#U$~!#U$~!#U$y?j!#U$bB@!#U$~!#U$~!#U$PjO2SBC!#C:1C!#C:7k!#:_6X!#:_=XO3SBD!#:_+D!#:_5Y!#:_$\QA`Q!%}x$<l!tU%!#~B$P!tV+!u4&!$WH$2SBEQ!4F8%4;USBF!tQ+1l!&:Y$6~O3SBG!$VV~!$VVvQ!#tm~!#tmA!,6V'B!-+rG!+j>'!wW%I!&`U$!'t#Q!#u'%{!xc%f1!xa/!}4/Q!#tz~!#tz}?vQBEQBG!$u?~!$u?u!zA3!#Ai%!zF,!$'l?HQ6rQB!,i8CB!+Qf~!+Qf}g04<USBJ!#3z+kQ2b!$:x~!$:x{!#3qT!,vc,BH!#<HHSBK!t=&<uQA{!#<C4SBLf!&'H-lO3SB!0HG$!~N~!~Nx!#Bg~!#Bg~!#Bgx!#8w$=JQ6pO3SBN!$-w0BO!yVKP!#B{/1gQAz!,Y>$BQ!$+,%R!yl7S!#C4~!#C4}Q8fg04=jSBT!+]g'!0V5$!5F++!uu%U!+e#+BTQ4aQ2>g04>D!+e%6!-S?+!#:'~!#:'~!#:'V!+SO%!0U}CBU!#:'~!#:'|SBVO4SBWQ!0U;'1kQ!0T~,1gQ1kQ;<O2SB!%|d$+02Lf1g04>fSBY!s[-tQ1<f1O2SBZO2SB[Q2AQBZQBXO2SB\!#T@%!s<'!s~%!zD%]O2O2SB^Q;^QB[QB\!sM4!'3y,fO1SB_O2SB`O2Q;`QB[O1!&a#@BZQBZ!&`q%!tj%aQBXQB`!'6{9g!'6{E!6w\%!-]m51g!-]m9Bb!uB$k!+B-&kO2SBcQ;<QB_Q;jOBSBdO<O6f0O4QB^!|t~!|tw!#_N8!'FpE!#K7U!$I>$!'FbI<NQ78QB!sS'!#]y-!tIV!%r/$!,;C+Be!tLG!&pk,SB!%g$G!'Fh'!|n%=L!'Fa$Af1Q1gQ=L!|I&g!#R:+f1f!$x&$f2Q=;!|a%!%gZ33Mf0!}`&P!'N^$fNO3SBip!#4j~!#4jyi433Hx0pB214!&gt&!0b9%O8!%>{2Q!$C9$1jO2SBjO!$CL-!#U|0!#Uq&Q!#Ul-TQBjO1g04?MSBkQ1UQ9P!-DD%!#V'%!#X;%!#Ws/AZO4!#XC4[!#XC=[O3SB!$v\+B!$v\6\!#XC$_!%Jt%1GQ62!#XC-2!#XC2!%0,$2SBm!uP52;!#X>-n!#X>~!#X>~!#X>~!#X>9!&|O+BoQ!$M[PBAQ!$MP2!#WG~!#WG~?vQBmQBn!#DB~!#DB~!#DBV?hQ6rQ={!#DBCm!#DB~!#DB|Q!#WB,!'#N$!#WB~!#WB~!#WB\o!#PjJp!#WB+BA!#PT6qQ!#W2~!#W2~!#W2~!#W2~!#W2}?j!#W2%r!#W21s!yFKt!#W22B@!#CR%u!#W2%v!y\7w!#W2~!#W2~!#Pi-25!#Pi125!#Pi%x!#Pi,Q!#Pd'25!#Nn%y!#PZ&xO2SBz!#C/%y!#P3+2!-jr$SB{!#Fw$|Q;^QByQBz!sM3!#PJ$}!#PJ%y!#PJHBaQBxQB}!#P?_BbQ25Q25!'33&5O2SB~!#Of-C0!#Of+|!#Of~!#Of~!#Of~!#Of%!#}7$!#OfPr!#Of4!#NHW?l!#NH/?l!z7%C1O2O2Q!#N06Q!#Mt~!#Mt|p!#MmN24O2SC!ux$!0~3%!#K361TQC2O1Q!#MX%!s]%!#MX@]!#MX6^!#MX=^O3SC3!#MX'C3!#MX5_e!%h85O4O4g04?m!s~/!%bT$!t%$O2SC4QAHQ3fQC4QAK!s/'N!s/'P!s/'R!s/'T!s/'V!s/'X!s/'[!s/'^Q3jQC4O!'677SC5O4SC6eQC6Q9[Q3gQ3gQ@BQ1CO2SC7!11i$C8QC8Q3gQ!s7$p-0f0!sM+p-0f1g04A<SC9!/bN&iQ1=Q5!'EV,!%_{$D!%_{b?Q!%_{-A!%_{;A!%_{If1O2!/AF$f!/?a$441si451kn200113J!5?C$144145i461a!s?%46!s?&3J13LpB0146SC:Q3i!vB%Q3i!v=%!/T\$O4Q2bO4SC;!w\$8!sN77Q1dO4!'Hi+SC<!sS=1Q9G!s{+=!sN=@!s{4>!sS=4Q1s!s{+?!sN@!uH,@!sN=M!tK4A!uH?:V!s{+B!tK@x!sN+C!sN=_!tK4D!sS=YQ30O4Q2UO4SCE!w=@K!tK+F!sN=j!tK4G!uH?24!s{+!~]%8QCH!}m$8O1SCIO3SCJO3SCKO3SCLO3SCMO3SCNO3SCOO3SCPO3SCQO3SCRO3SCSO3SCTO3SCUO3SCVO3SCWg04BGSCX!}[&!,09$!/T'%;<p,3FR!1H9&;<O2SCYQBV!#>d~!#>d~!#>dQ!%_|a@kQ!%_|L!+Xx%cQ6p!,vu-@k!&tw$C!%NN&O!+-1P!%^i$1O2SC[!#<,%1U!#f3$SC\Q1gQ@x!#b}$C]!#b}'C]!-Rw$1gQC\!sQ%^O!+-%<!%]M%!%]/$3SC_p!#?_~!#?_yO:Q!#:HC?!#:Hb:Q!#:H-<!#:H;<!%sEJC`!%_$$Ca!/+\-O2SCbeQ!s&'9[QC8QC:QC<QCVQ!~J+1gQ5~!$m[$CcQ1gQ1UQ6>Q5~O2!,fF,CdQ9O!#}1'4a!#4n'1SCep,4FRsd!#3#%CeO2SCf!#}@~!#}@~!#}@\!,ibD!$%;-!vy'!#}R~!#}R}Cg!/a$$!5x:%Ch!'up'!s;%!'uq&!y^$2L!sP-i!'ur,Cj!/a$$!sB'k!'us/Ci!#T_$Ci!'us0Cl!/a0$!s\'m!'ut/!s\%>QCi!'ut0Cn!/a0$!s\'o!'uM+5~!'uu-Cp!/a0$!sO'q!sO,Cip,1S!sP,r!|J$C!tp$CQ!/g_%|O2!'xu+!/gI+|Q9NO!/g>'!t$$sO!-d90!sc&!uz0s!uz&s!uz0Q!/g%%!t:$!us/s!us&s!-d94!sU'!uC'9N!-d92!sH3Cs!/fl-9N!s:'!ua$!5yu&Ct!ud,6<!ud,6>!ud%!sN+u!xg/vQ;E!sA,w!uj1!#ZG%Cu!xf2xQ;G!s[,y!up1u!up&u!xe2zQ;I!s[,{!uT,6>!xd0|Q;J!sN,}!u|-uQ6<!sN,~Q6>!s=&!'{[~!'{[RQ!#[c5!%|y4v!+yk&!+y}&>O!+zV2=gO3SD0!-D6'!-Dj:~!'8u2!-Ds'!sq+<3O3SD1!sq5!#6k$O!sE$2!$c`7!$cl6!,iE&>Q!,iE-O4!,i^+7!s?2!,jtL!t$&R!t$4!sg,!,j|:>S!s[1O4O4SD3!$e9Y!-E~D=x!#DsA!-?4'!82D$D4Q!-F6-SD5O7O8SD6!$d_C!tp:!+%<I!'<3%k!tb-hO2SD7Q<IO3Q>C!-EV7=vO3QD4O3SD!$-8'8SD9!t{[l!#|^e!u4&iO2SD:!#I?GD:Q!-JJ3D;!w7~!w1,D7Q<D!vy8<NO3QD:O3SD!,M#&!$kUE!vv~!vv&1Q3^!zh%!/$n'D>Q>V!tm_!vQJD7!vF,=pQD=O3SD?!v;6!uZV<U!#O$+<N!/[S$D@!#OnMD@!|3%!sl,U!s/'!|i$=v!/dr$>CO3!+H+,SDAO8O8SDB!&1Dj!,f[1!#9f=5p!,dr%Af7!#=S0DC!+3C,UQ<!6;@,!#>r'f4!-FK%!#<[&DDQ!,$#17!/\E/|f5O2SDEf9O2SDFO!,$w0!$pf$!sA$Gf=!#AB'!su'f9!sm,6O2SDHf:!#Bo,!#S-%gf!8Ps%DI!tN&!s3$!%lR+DJ!u@1!sN$Q1Uf8!%Hl$!sB'!s$%!t'%!uU'!35|2!$r3A!,dSBf0Q2Af!66U%DL!uw&GO2SDMfGfNfUp!,#U$OfVfLfMfSfTfZf[O?SD!1x6$Di47!5|`$!'|N$47i48!s7&!yW$48i49!s7&2!s7$9i4:!s7&3!s7$:i4;!s7&4!s7$;i4<!s7&5!s7$<i4=!s7&6!s7$=i4>!s7&7!s7$!ze%!1zPFai4?2r!tY%?i4@2q!s2%!+7n$!t`$!6'$$!6&u$!6&j$37i4A2r!uH%Ai4B2q!s2%!+#/$!/9g$!/9[$:!s+$;!s+$<!s+$!-}$r!#Vr?C`!/3K8O2SDOeQ!s&'!#U4+=QCUQ!#`X2!/1r$!#`X'!#`M~!#`M~!#`M~!#`M?!#_~%!,wJ&9GO2O3SDP!#7sNP!#`c'!#`UZ!#`K'!#`B'9!~:$Q!#4:+Q!#`B$!#`8:Q!#_}~!#_}~!#_};Ca!/,|-O2SDReQ!s&'!{|,>QCT!{|,CcQCdQ9J!#]g'!#]Z+CfQCgQChQCjQCkQClQCmQCnQCoQCpQCqQ!#UJ5k!#UJ2k!#UJ,IO!/:]'|O2SDSO!/:]3!#UJ2DS!#R^$DS!#UJ4k!#UJ4!sU%>QDSQ!/:]6!#UJ0IQ!/:]4!sH0DS!/:]-9I!s:'CQCtQCvQCwQCxQCyQCzQC{QC|QC}Q!#Rs~!#Rst!#Q%,!#NeD!#M=D!#KbD!#Ip~!#Ip0=H!#Ip$!#IW6!#D>~!#D>:DCQ!#CJ7jO2Q!#C6,!#A?rQ!#@]&pB21!6?j$!6?_$!6?T$4:!s+$;!s+$<!s+$=p!#?]Q!sV$!vV$!#?QB!sJ$!,{t$!#?E~!#?E[@!#?E9TeQ!s&'!#6G+?QCS!#6G'p,!/r=&!#?E,s!#?E~!#?E~!$B_>!#Z$9>!}MG==!#>8'!+PxR=!#mJ$gQ=!0OI$!+Pl~!+Pl~!+Pl6!zTB!zA$U!//]-O2SDVeQ!s&'!zR,@QCR!zR5k!zR~!zR~!zRd!/C`A!$z%$!zGTMQ2>QBg!z?~!z?~!z?QDU!#|51DWeQ!s&'!z4,AQCQ!#E%21~!#E%e=XQ=\Q=]Q=^Q=_Q=aQ=bQ=cQ=dQ!/4?1!#Bp~!#Bp~!#Bp~!#Bp~!#BpWo!#Bp~!#Bplx!#Bp~!#Bp~!#Bp~!#Bp~!#Bp=M!#Bp9XeQ!s&'!#46+BQCP!#[73!-@s$!#[7~!#[7~!#[7~!#[7W:V!#[7$Y!#[7NY!#[7u:VO2SDZ!#[7+Z!#[7~!#[7~!#[7]!->b,O2SD[eQ!s&'!{|,CQCO!#DB4y!#DB~!#DB~!#DB`!/-BB!{T&<!#Kn[>!80g&>>!#Kn~!#Kn~!#KnSDU!-<=-O2SD\eQ!s&'!zG,DQCN!$Ad/6SQ1d!#s1$1UQ6WQ6S!#s,-QB:!#Dr2g!#Dr&!0uz&!#bL-!s8%!$63'SO2Q9Y!#bB/!sZ,!#bC-9Y!#bC$9Y!#bC2!t2-!#bD,!sV%>Q9Y!#bD2!sV-!$5q'S!#bE0!sI69Yp!0u[,!v4$C!t[$CQ?0Q?3Q?4Q?5Q?6Q?7Q?8Q?9Q?:Q!-4M2@!7+t&!$9:,U!v,-W!$9:%!#uj&]!#eT0!sc'!#eT/]!#eT%]!#eT3!t:+!#eT-!$L`%D]!#eT3!sU+!v5+W!#eT1!sH4D]Q6U!v3,W!s:&!#I8~!#I8h!#=D%!-5$0!-4:+=!-3~+!0pb'vQD0!$7|&!-4u3!-5O'!$9i'D1!$9i+!/W<&O!-4T-!tJ1!-80+!$9V&??Q=g!t?<!tz,A!tz+!sj+?>!sL3>OO3!tU9!$::+!$:7K9!$95+9!$95/9!&Nq$2!s\@!,_Z$9O2!sc2!'%v2!tNE?B!tN4!$:]<9!sq0>Q!sS09!$:o2!$:lY!/~iK!$2h$mO2SD^!-6v;12Q1\O1O!-6{+1qO2SD_!-6{M!#O~:!$4~C>WQ!$<$$!#Q0~1!$;}0D^!-5J$!$;r&!$;Y,!#S$~!#S$N^!-9['!$9K~!$9K&D>Q>Y!$8f~!$8f&!zC$!$8X7!t>:!st@_!-8z8!$7O$!s$/!#VFh42i4C4__x!-v3$C!#VZJ!s%%!-8X69!-8X6f;Q2Af!7KZ0!$83/1gf6!-7Z$!$5x0E!$6g/!-9L%hQ2Af:!ss;gf8!-9I'DHf;!sf5gf@!$814:!#?2'f7!-9D%!$8-'!sG$;!-8x$!#>|$;VQ?E!#NZ'?E!u,1;V!#Cz$f:!&Yc$!$8#<!s+J!#Y}M!-8g$4Cp!$8<0DLQDMfA!$8&$!-8c$!$8+%F!$8--p+06HOCpB!#Z_~!#Z_~!#Z_~!#Z_6_!#Z_9`eQ!s&'!#J@+EQCM!#Qa-!-9@%Q2UQ7Ip,3FRg!$dI%7I!&iW~!&iWv!$dFf7h!#5N'!$dFD4U!$dA~!$dA~!#W/~!#W/~!#W/N!-/hCiQ6r!-/hS?J!#6p&I!6dG$!-/\~!-/\~!-/\5!#3oAYO2!,mF-O2SDaeQ!s&'!#3j+FQCL!#gK3!,m#$!$C\~!$C\~!$C\~!$C\XK!#gK$b!#gKNb!$C\vKO2SDc!#gK+c!$C\~!$C\~!$C\^K!#`&/deQ!s&'!{|,GQCK!#}Y227!#}Ye?]Q?_Q?`Q?aQ?bQ?cQ?dQ?eQ?fQ!,iK1!#}Y~!#}Y~!#}Y~!#}Y~!#}YV!,jY&!#}Y~!#}Ye24!#}Y~!#}Y~!#}Y~!#}Y~!#}Y=j!#Ix9eeQ!s&'!#46+HQCJ!#t[3!%b]$!#t[~!#t[~!#t[\!,k:B!%\n$!#tPR?mQ2>QC1!#tH~!#tH~!#tHQ!,b%,O2SDfeQ!s&&SDg!z71IQDgQ?q!s8%!,aaBg04CXSDh!#;x&`!%DA&;QCWO3SDiO3SDjeQDjQ6}Q5B!%DU$DkQDiO2Q1MQDkg04DdSDlQ2Pg04F1QAAQ3j!%Ns%@B!u-$3fQ@B!1{_&RO1!%:$$@BO1!,b5$1C!,Jp,!,ID$!s2+!s8-!:%2$!s$7!sk:!sq13Y!saH!7&\:!s5$98!sj7!sp@!,M/1!uL21Q!:17$!s$?!%>9&b!%=V4Q3jg04G:O1O5SDmQ2QQ:nO1SDnQ6~Q3fQ3|!s/Q40!sA7jQ3|!,Um5Do!ti$?!x9$Q5DQ@BQ:9!#qs$!s<2!0t-'Dp!sD6A!sZ1!sJ8H!sJFL!tJ8Y!s`?!sn8g!t:Fo!#r|$!s<&O!,gT=SDqg04HESDrQ3[Q@DQABQ4bQ!%C|^;!s@&!0];+3!%C|7=!%C|<O2QC5O5O7Q!~F%sdQDsg04IWp,2fxQ2PQDmQDnQDoQDq!u,&C5p+06A!u/]<!u/0>!u/<>!u/=SDtQ9`!%F-$Q3[!2>f%?Q3]g04JhQ:5Q3bO1SDuQ!#4$+R!#46':5Q3t!s4,!#4M-T!#4[/U!s40_!s40`!s40a!su,?!s=,9g!s=,g!s/'2Q:oQ@@O2SDv!s:'H!sZ-k!t#/9l!s40m!s40n!s40o!s40p!s40q!s40r!td,8!s/&@!u+/u!sF+@>!sO'i!s/'6!sA'@!sX-z!t-0{!s40|!s40}O!#8I,!s$aSDwQ3fg04L7SDxg04MCSDy!2,o+Dv!,cn$DxQ!s=%1jQ2bQ:H!,cn$Dx!%9$&zQDnQ!+Ej$!+G_'!+GN'!+G='!+G+'!+Fs'!+Fb'!+FQ'A@Q!+FZ12R!#8^%@GO1O1SD{!tc%!sJ0!#QV%!sB8S!s=9T!s=9U!s=9_!s=9`!s=9a!s=9b!s=89g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=%!+Nj4!s$c!t8$GQ:T!s/&AJ!s/'M!sA'P!s/'O!s/'`!s/'d!s/'k!s\'Z!s/']Q3jQAG!~W'|!tG7!%p3$AGO2SD}Q!+H,$!st%:P!u{%!s=0d!s=9`!s=9T!s=9O!s=&jQD}!#Cd/D|!ta&C8Q@BO2SD~Q3i!s4%QCHQ:o!st&!s=/G!2<j+!sB4FQ:g!s=6E!sY>D!sB>CQ:Y!s=6BQ:L!s=6A!sp>?!#7?%!s=2>!sY>=Q:A!s=6<!sY>;Q:9!w/&~!#9x?9SE0Q?t!#M/%6}Q3gg04NOSE1Q5B!-+L$2SE2Q3iQ!s9,Q!s[$O4SE3!#M5$E2g04O^!#B%+6~!#B+%!#D94Dt!#Bo%SE!tp$!t2$8QE3O3dQ70g04PeSE5Q16f0O1Q16f!54z&MQ16f2O1f!95]%MQ1CQ8tf3f2O2!s/%!1>D$E6!$${-Q8t!5SO$!s/%0O2!sc&6f3O1!sA$!#\j%SE7QE!2TD$6f4O1!t$$!sB&g04QC!4-Z%3f0n20!%zB&12!s-%0i4D2b2pB014Di4E2b1!s2$EpB013LSE8Q!uM4E7pB114D!s+$EpB1!sO$9f0Q1<Q3\Q1TQ3[O1SE:!-\q&[!w8%!uM$!sK%!uO$Q1<QE:O2O3d!-7O%9f6f5!:rd$Q7BQDkQDi!s+$!#Re&!%en$B!%enb=Q!#Fg-?!sA+!#Fg2!s@$!#Fg8!%en0E;!-?P'6f1QDl!ym6E4O7f0O6O!:By,1Gg04QgSE<QE;g04S2QE0O1SE=!2_$&3{Q!&$p$3}f0g04T<g04UJQ@Dg04VXO2QE=O2O2Q40O3SE>!w/$!:Nu$f!{n$?!-0e%D!2]r4!tM%WaSE@!&#u%@QE;QE0O4!2a0:B!#IH%@!2a0%!s@%f0Q!-'/$!u;$Xk!u;&AO2O1g04Z3SEBQE;!s_$g04[@!sG&CO!6k&$O!8eB%!v_$!4/N/1GQE!+_t&C!xec>!xe0@!xe<@!xeLDQ!wp0!wE+!w<+E!w<8Q!w7+AQED!w7@!4rD%6A!w7:DQ!w,%QEBQE!&%,$Q!vv:Q!2fjWF!tO&D!sx$SEE!2fm/f!8%g0YQ1XO4Q3kO3SEF!uw%!2g1TX!2g10!ww'C!$7E&!wl%C!+sN$A!uY$<!t1$!5e[@Xf1O8SEG!sQ$!2gV1B!2gVWH!|q%H!xO1O!+m<1!wF&!2gY8!{J2E!{Jc@!{J0B!{J<B!{JLI!{JCG!{JBCQEI!{J@!6Y&%6C!{J:I!{J/I!sy&!{J3!ve0F!vecA!ve0C!ve<C!veLJQE=f1!ve51N!#>B$Q!y]3!vb0DQEJ!vb5EE!vK+!-;x&EJ!vK/J!sb&!vK1!~gYJ!wl&H!~g&K!~g/!~K%I!~KeG!w9&G!~K1G!+~s&!~K+!}~9F!}~XL!}~%L!}~^!z9+H!z9cC!z90E!z9<E!z9JQE=!;4~%!z636!z6$!uy%K!}{B!#BZ&I!uUcD!uU0F!uU<F!|hLM!#3c?!6^;%6G!#3c04!|>'M!|>/M!sP%!|>3!vY57!}i%L!vP>H!vP&J!vPcE!vP0G!vP<G!vPLN!#3Q5K!v9+!-G\&EN!v9/!#;7$!v91!#3OXN!wX&L!#3O%O!#3O4M!#3OdK!vN&K!#3O0K!#3O$I!#3OBJ!#3OWPf!3##`!y|29!}W-N!}WBK!z,&M!z,cH!z,0J!z,<J!z,LP!}W@!6b;%6K!}W18!zD'P!zD/!ua&!zD1!u}/L!u}&N!u}cI!u}0K!u}<K!u}LQ!}+6O!uf+9!uf'Q!uf/Q!uJ%!uf-!}&Y!6[;%6!6[;$SER!}&5Q!}&e!6[>%6!6[>06!6[>$6MO2SES!},A!6[AW6!6[Ab!yT+N!yT&P!yTcK!yT0M!yT<M!#=[K!|P>!9?$%6O!|P1<Q!-\l-Q!uIcL!uI0N!uI<N!{wLT!{P/T!u8%!{P0!|8/R!uN+=Q1T!#y<$EUg04\ISEVQEV!w~%1lg04]QSEWQ!1^e'O!$m_%2;Q!s=%!zD$!t5'SEX!&d/'!t@?!vh+R!vhcM!vh0O!vh<O!vhLYQDu!vh+Y!v$%Dz!vh9!yO-S!yO&Q!yO1>QEUQ!vr+QQ1lQ!vm/P!vm3!~G+P!~G%N!}#$!tK'!}L%ef0O1QEXQE8Q!#ac'cQE!/Gr&3b!#a[2c!#a[+U!#a[/!#;f&O!sM$b!;H3&<!sj$dO3QEUO3Q7BQ1=QEUQ1=!uu;!:C/%6!:C/$SEZ!ux+@f0!uw,S!uw3R!#h0$[O3SE\!u}6!:Be$6PO2SE]O2SE^O3SE!3[D$O4i4F1bpB014Ff1Q3cf0O6!tp;!3mt%6R!wg1?!vY$!tn'R!tn3Q!wg<!3mJ$6O!wg0g04^NSE`!#9MU!3ie%6!3ie4!#9J$W!#9Jd!3ie%6!3ie06!3ie$6SO2SEa!#9J@!3ihW6!3ih]f@QE`!vcMW!vc&U!xS1BQ!;;c'!vt2V!vteT!vt&T!vt1T!vt%RO2SEb!vtAS!vt:!#F;'BQ3sO2Q3u!-kY-!s>%wO2Q3yO3!w@01NfD!#Fn,Y!wFUQE_!w?,!w6=!6m7%6T!w61A!|c0T!|c3!8dP$Ec!|f8!6lh$6QO2SEdO2SEeO3SEf!x'7U!x'YQEf!x+,S!tb/QEd!#d/JQEf!6tt$!x;,QEf!x`%!tb%!4jd8QEfO!4jb/QEfO!4u6+!3[,0QEf!&q4%L!sV1!xt0A!y4$SEg!y75A!y7$SEh!y:8C!y:-!6oyM!xB%?v!#=y0!#8@,!xl$_!wx7T!s'$O3SEi!w~S!tD%E_!x%,R!#9:0jQE]O2O<SEk!x/I_O8SEl!x23_!z<%!x2A_!x23_!x2%SEm!x58_O4SEn!x84_O3SEo!wx0@!x;&p!x;$SEq!sD3!x>$r!x>$SEs!xA3B!xA-!:Vc5SEtO2SEuO2SEvO2SE!st$xO2SEyO2SEzO2SE{O2f0Q?vQEiQE{g04^h!x,'!-k>$EkQEzg04`:!w[&\Q!wD$Q25g04ad!xX+S!wm2!2,G$6OQBcO7QB~O7!su$lQEyg04cNSE|p!1JLUp,2HAQE\Q25QE^Q!sk^!u'$Q1kQE[p+06N!$Vy~!$VyuBKQ!'iQ05CO3SE!04R~!04R|<leQ7BQ58Q2b!s+$>Q!'Z|$!36b&SE~!+%l%013LSF0!wt~!wt<!w\/!x$;!wt;PQBS!,2J-!wt$F!$Z7~!$Z7{Q2>QBX!':/$F2eQ4bQ1@QE[O2g04dmSF3!#Ij1O6Q1!'01&1kf!,iN$f0!xQ+!sh'cO2!sU$2O2Q7lQ58!s?'!#?6,T!sH%Q58!sw,2O2SF4!'X+$E~!#:[&3Lf0Q2bQ!t]/T!t]'!sa'1!tZ%1Q!'cG$!'9U%!ss'BXO2SF!,?T%!s;+!'bq$F6Q;^QF4QF5!sA,!'bU%F4!'91Af2f!561$!/~I$F7!'bR%!'`s,F!/DH%!$jF/!$bK2!%E1$Ayf2Q6^O4SF8!%DuC!$x[U!$m>$@p!14f$F9Q!1o7-!saA=vQ78!sg&F9Q6p!/nc/!$nc&!0#69u!33Sn@p!u,Z@pQ<I!u,/B?O7O7SF:!$oyL!$o[8!zC$Az!{w,BQ!{B%If3!0O#$Q2>!$:/%!zc$>eO2O2!3&k$SF;!#>+,!$oR,!%:\,!sj'!5g|'!3'o$Af5Q4!;tY$!sH,F!sH4H!sH2K!sH4O!sH2R!sH4W!sH1!#Zs&!sH-\!sj2!6iU'!sI,!'cO$7!4<R$!s$&!sU'}!sN,>kO2!'c>%5f2O5SF<p!#6]'!':R&pB213Ig04fCSF=Q!$0X1!141%4!s>2p!$np$!s>4!6GZ1!sC3F!sC?!6/</!sC3!5|//!sC2!#^W'4[!s`6!5l=-!$2p$!s$1f1O2SF>eQF=Q5K!s4%?e!zh$Ii4G2x0pB014GOB!#AF~!#AFvpQBqQ!#A6~!#A6}62!#A6625!#A6+F@!#A6/A!#A6~!#A6vtQBwQ!#@~~!#@~~>QBx!#@~%B!#@~'^O2!#?B%E]!#@r025!#@r/!x5$!s\'e!#@r?EbO!#@k/25!#>^$C!#?F$F@O!#@k7!s]$6!sZ,!#@d+!,$b$!#@d%!sl&BxO2SF!1Ef%!s;+!'R{$FEQ;^QFCQFD!sA,!'Ro%FC!#@dFF7!'Rm%!'Qg,FE!#@ZE!#@J~@p!/i/$FF!#@JZF!#@J9!#>DiB@!#>D,u!w{$!#=vBQ!#:}<QF>eQ!#7}'!#7w'?vQEmQExQ>HQ>MQ!1wUe_!1wP,_!u6$Q2?!-nK$FG!1wFB_Q4{!07y&!sX$H!1w7~!1w7~!1w7^!-qk'!%N{;FG!%Nn~!%Nn|!1w#+_!1vz'4{!1s8$FI!y4:!y'$FH!1vc%!1vX~!1vX~!1vXZ@yQ78Q!1vMDFI!y%~!y%~O4SFJO@Q>IQ!1um+_!1uh'FKO2!#4Ef`!#4E,`!#4E'8hO2SFL!#4EB`Q8hQ8l!#4:~!#4:~!#4:^!-~H'!z7=L!#4:~!#4:~!#4:&`!#4:'8h!#4:%M!y%:!xx&!#4:~!#4:~!#4:a!5ts$!#4:EM!#4:~!#4:~SFNO@SFO!#4=0`!#4=+PO2SFQ!#4@c!%$\%!#Ad+!s7+!zG%!%eq'{O2SFR!23OK!#;s&!23D~!23D~!23D^!#AmER!#4Y~!#4Y~Q!#;j'LQ!#;Yg!z-'`!z?3`!z?1!#;h$S!z?M!#;r~!#;r~!#;r_!z?%!#;rES!z?~!z?~O4QFN!z?,P!z?f_!z:-_!z5+4{!z0&T!#J'A!y~~!y~~!y~c!#J'$!y~FT!y~~!y~~!y~-FK!y~$g04gQSFU!$+G]Vp+06Y!$9<2X!#dr$VO3Q25!$9<2X!$9<$VO2SFWO2SFXp+06W!#iv~!#ivz!$+>/IO3SF!xL$!#j-~!#j-~!#j-$!#ic~!#ic|!$'s/!wQ$!vg$!wQ~!wQy!#ih+FXO2SF[!#hB%!|9%\O6!#nw/!0Sq$F@Q4}O2SF]!;5Z'25O2SF^!#i4&!x@r!1'0~!1'0D!$&w;?Kf1Q<9O4SF_!#iSC!29^a<N!2HR$F`!'Z@$6!:BV-Fa!#iaA8Q6rQF`!sV+bO7SFc!$'$C!%hUD!sz-!'T<BNQ!+XH-!%}{J!s+$N!wP,!z@%C^f0O2SFeQ!1~7$C\O2SFfO2SFg!sI&Bu!27w$3O2SFhO2SFiQ2>f2QB!#pt%!#kC63N!'|:/1SfWO4SF!|_$!~9~!~9v!1'E<!v>'x!}{&kQF^O2eQF[Q!~N$!#=6]!#=3%kQFV!#<R~!#<R{KQBLQ!#<B~!#<B}!$AZ/!$A7~!$A7|Q!#<2~!#<2~!$@t'FVO2SFl!$?;/!#Es%m!#<97E~!}<&n!;Jm+kO2SFo!#<9~!#<9~!#<9R!#<%D!#:GbN!#:G1p!#:GF!,E%'!#:GZ!#:#+QQ!#9v$q!#9v$Az!#9v>Q!#9c~!#9c~!#9c@X!{M&rQFoO2eQFlQFmO6p+06SOCOCi4H3A5!'bk$Hi4I3A1!s3%Ii4J3A1!'c>$Ji4K3A!3tb$4Ki4L3A!3u%$4Li4M3A!41&$4MQ?vQEnQEwQ?v!5'o$QE_!56>6!s=$!51J'SFs!s=-!51K'SFtO2!$&3%FOQFQ!}';!&3z5!#Dg8!s+&7!'{f29O4!#Dv~!#Dv%6mO3SFu!s-&vQ6rQ!024+Fw!$0?I<QO3SFx!|j$u!sd+yO!,`UD!u8V!tt%!3;++Fz!ttG=v!3?e$F{!tt2|O!-:O[o!#3CF!:u5+F}!t9F!sw@PQ7!:eq-F~!u0Z!t4@!'x]$!xt,G0!wVB!xf$!0,R+G1!vp\!tfF!xf,G2!tfB{!tf23!tf\Be!-@g1!sM9F~!sg>!sZ;}!s@;G2!s@<3!s@<0!s@<!&N[<!}:9F|QFzO7!sE<yQFwO7!s$4!&j`c!&C;=!2^&-!;^P$G4f0O2!-_H&!3B:$[O2QG!%DD$!sW/!%_S$G5f1!sW,>3QG!5hn&f6Q2>f!:|h$!#p9%Xf3!$PL'!/-#$SG6!t7&7!1<M+!sJ%!s@/:!s@02>f6f7O2f;!s6&!t%$!/-k'f7!-Cv&2>f8!1|@'D!+dK&1gf9!2cF$G7!s|$Q!&kh$!sD+:!4^W$G8!sD+!un%G7!'{@$!u-$!-uJ%1gQG9!s8%:!2d#+2>QG8Q!sJ'G:f!7[1$!$rE3!#@5%!s+G!&G:;!,o3-!vQ$76!2`F$!$Qc&p!$oo&p,1Kf5f6p!//e&Q!,oM+p+050!-3d&i4!:|z%!43v$4Ni4!:|z%!43u$4Oi4!:|z%!43t$4Pi4!:|z%!43s$!<=F$!w_$p!2b7$G;Q1GQ43!vm$!s+$48!s+$<!s+$Z!s+$]!w3,4;!;d+&Q>kp,1S!vz-4\!sB-!u^+O2O2SG!99x$2SG=O2SG>!w2'SG?eSG@QG?g04i0SG!#if&V!#if2!:`d$GBO3SGCQ1jQ9O!#io+EaO2SGDQGA!sb&!sE$1kQGBfZ!$2ec6rQ=H!#6]%!#nq;!+lM%j!&gq+SGE!tIa!#=h%H!+YP+!39`'2Q2!&+Z$GFO2SGG!tlF1g!:gO%2QGF!tt/H!#Cb@!#4O+!&Hf>!#;FPh!s@<u!#9Q;?!s@;7:QAo!#7?&SGI!#:]'!,^0J!#7/%B!0ME=Gf1!4AT$1Gf!|4$<tf!;S]'SGJ!,^g7!~_%!~q$!0Kj+G>Q53Q43QG;!$_~$O6SGK!~?'R6!}u%!}c$Ri4S!s6%!#IZ$Si4T!s6%!+,E$Ti4U!s6%!+/'$USGL!#X^0!#S/9!#R,,!u`/!xU~!xUfAo!s@;>rQ<O!#=2+SGM!xq,O!xq\B!/C@:!xz3f4Q1GQ>tf!6;/,SGNQ!,]|6!y%5!s+${f0QG=Q48!y21!uC$!7-E$D!y$%!xv%!xl%!xb%i4V!xr%!+4f$Vi4W!s6%!#P3$W!#ZH,GBO2SGP!#ZH/!#6U%QO6SGR!#ZK2Fn!s+$o!#ZW+9M!#<N'9!5::$SGS!#Z]$GT!#<,&!#Za$!#3ZD!s%5Q!#Y%]!ygn<O!s@;=!zw<=x!z]<V!s@<W!|/<!#Ed9bQFaO7!'3V$!s$0SGU!#[xBFp!s@;>[!s@<\!#:AF!#Ss1<PO3SGV!'~W$6pO3SGW!#\N27!#\RP!}\BB013|!s+$}!s+$~pB0140i4X5__p!:jL$4X!z:K!~6/f5!#GZ$1Gf7!+DU$1Gf9!#AF%FfQFe!3c8$!s$1SGX!sF$qQ5If<Q5If=!#<q&!#Hs$!/Nm$G!6#?$!|V&Z!#^e%O!#^i=!#3L@!s+$!3#E5!s+$X!/o0$B]!}{%FoQG<Q4]Q4ZQ4<!#4%1!#rk,5O>!#4/@!u_$r!#3//BX!t2%!~q'eQGPQGQO6O;QGEQ!#?X~!#>=-o!#>=jGJ!,EC7!wM5Q!#=`&!vK;SG[!$+40!#=8~!#=8,!#;Y-s!#;YsGNQ!,A}6!ze;Q!#:rB!s+$Vp!#:^%!$'4'GDO2SG\!$lP&aO2SG]O6SG^!#:W3]!s+$^Q!$'C'!#:W&GS!$'>$G_!#:L~!#:LD!#7UEd!#7Ut!#7-$!$#w-!#7-~!#7-'p!#6}O!#6:%i!#6:0GZ!$$T%!#5u~>QB{!#5u%^!#5unk!zM0Bx!#5u%_!#5u'\QG]O6O;i4Y3SAP!sa$Y!s+$K!s+$MQ?vQFsQFt!#k[/G@QG?QGAQGCQ9PQ9RQ25Q!#Rf,!s:%!#Rf$V!#Rff!-2ED!'`x%P!#Pp-`!#RffBI!#Rf'!#RNJ9P!#RN6aQGLQ!#FkG!+Kk+9!+Kk$SGb!#Fk%c!#3E~!#3Eg!#Ct~1CQGVQ!->C$pO3SGd!#Cf~!#Cf;!#3^W!#Br7GY!,nV$!xS%e!#Bh~!#Bh/Q!#Bh~!#Bh%QO2Q!zn'!#Bh/`QGaQG[Q!#<-G!{r&Gb!#<-%f!#<-~!#<-~!#<-_d!#<-~!#<-~QGe!#<-~!#<-/Q!#<-~!#<-%!{;$f!#<-3p!#<#4!#;v:55Q9T!#;v1!s:%!#;v$U!#;vf!#f0$5!|@$g!#:SB6!3xe'SGh!#;yfGg!#;yS55!#;y6i!#;yKS!#;y+!7N&%Gj!#;y%k!#;y~!#;y~!#;ymGg!#;y'l!#;y~!#;y~!#;y+55!#;y'm!#;y~!#;y/S!#;y~!#;y%SO2Q!zn'!#;y/hQGi!#;yK!{r&Gj!#;y%n!#;y~!#;y~!#;y_l!#;y~!#;y~QGm!#;y~!#;y/S!#;y~!#;y%!{;$n!#;yEO4O4QEneQ?vQEoQEv!$>Q0!6CV1!s:$WQ!6CT&!#<]:1fQ9V!#<]1!s:%!#<]$Q!#<]g!-IoC6O!#:t+o!#<Rf6p!#<RS!6$v%!#<R1p!#<RKU!#<R+U!#6}%q!#<R%r!#<R~!#<R~!#<Rm!wU%pO3SGs!#<R~!#<R~!#<R+!y@$!xS%t!#<R~!#<R/U!#<R~!#<R%UO2Q!zn'!#<R/oQGp!#<RK!{r&Gq!#<R%u!#<R~!#<R~!#<R_s!#<R~!#<R~QGt!#<R~!#<R/U!#<R~!#<R%!{;$uO!#QM]1sQ9X!#;n2!s:$!#;n$P!#;nf<D!$:,Is!#:@-v!#;vf<D!#;vTs!#;v6w!#;vKW!#;v+W!#6I%x!#;v%y!#;v~!#;v~!#;vm<D!#;v'z!#;v~!#;v~!#;v,s!#;v'{!#;v~!#;v/W!#;v~!#;v%WO2Q!zn'!#;v/vQGw!#;vK!{r&Gx!#;v%|!#;v~!#;v~!#;v_z!#;v~!#;v~QG{!#;v~!#;v/W!#;v~!#;v%!{;$|!#;vEO4QEo!#QH$qQEug04jWSG}Q1=QEp!&]k/U!&]kbP!&]k/R!&]k;R!&]kJG~g04k5SH0QDwQ3!>84$1Q1TQ3tO1SH1f<Q3sO!2QM$=QH!&5g%M!uS&H1!&[K'H1Q1=!s@%f0Q3u!'<X$4F!&\z-H1Q3u!&\z&tO!&\z0H1!&\z'3u!&\z0Egf0O!$m=$1!w-$sQEtQ!w%&r!w%&G~Q!u<&!>6i$1Q3yf<Q3w!u4+3yO2SH2O6QEs!u+&3y!u+0y!u++H2QEh!tD-3{Q41f:f1g04l?f1Q3~Q3~Q70f0O5O2i4Z2Hr!sb$Z!}2$0O4!s$9i4[3Hms!s}$[!uV%i4\4__rc!s:$\!sk$[i4]4Hinv!s4$]!<Re&1!<Re$10!<Re'!t;$9i4^3Hf!tN%^!sSE_2HR!sR$_!sRC!s+$3!<T41!sL$13F000i4`1e!u-$`i4a5Hacc!uQ%ai4b4Hac!uK%bi4c4Hsok!s4$ci4d3Hfb!s3$di4e3Hv!s3%ei4f5Hpin!sk%fi4g4Hsc1!s4$gi4h4Hsc!$PP$hi4i3GA!$[u$i!&qgX!9HL%6!9HL96!9HLd6!9HL%6!9HL06!9HL$6!9HLB6!9HLW6!9HL_ei4j4FL!<3/$4ji4k3FL!3cP$k!yE?!{0%l3F!<2C$4li4m3F!<7~$4m!zSEn3F!#9~%n!t5Eo4X!tp'oi4p3X!tp&p!saEq3X!tp&qi4r3X!tp&r!tpEs3X!tp&s!t5Et4Q1!<:7$4ti4u4Q1!<8}$4u!sb+0!t7;v3_!<4C$4v!}17!sS1w3_!<4d$4w!sSEx3_!<4~$4x!ufEy3_!<5G$4y!sSEz3_!<5a$4z!tUE{3_!<6&$4{!sSE|3_!<6D$4|!tUE}3_H!wj%}!t$C!s+$7!x8E~4H17!w$%~i505HSPL!u`$50!t1+0!t1G!sL7!t1$513C!,es$51i523C6!s3%2i533C!%%~$!<e'$53i543MZm!s3$4i552T!sE%!xD%{i562A!t{$56!tlCi572A!s^$57!u@G!wF,!sL@!w?R!xg<582A!xf$58!sRE92A!s2$59!sR?2!tr'{i5:3SST!sY$:!t,E;3SPB!sS$;!uTG!vH-1!vH~!vH+<3SSS!tm$<!sSE=3RTC!sS$=!vJHzi5>2MP!sX$>!t,E?2M!tY%?!uzH{!vn~!vn\@3Hsc!u;$!6m0%!~~>5A2H!vm%Ai5B3HGR!s3$Bi5C2MF!s2$C!t@ED3H!=W}$5D!sSEE3HRD!sS$E!sSEF3HR!tn%F!sSC!sF+!~=?y!sLHz!sLH{!sLH!xk~!xk1!x>%G3HS!#8-$Gi5H3HRZ!s3$H!tzCi5I2H!#3'$I!yL+!#8A;J3ChcpB215J!s+/i5K2SG!s2$K!s+%i5L3WG1!s3$!-\n$|!uf%!uF2!td<M2W!yp%M!w4G5K!sLC!v`EN2DA!t~$Ni5O4Wlbs!s4$Oi5P3HHI!s3$Pi5Q3Hfl!s3$Qi5R3HF!uh%Ri5S3HKF!s3$Si5T3HIN!ti$Ti5U4HOU!#7]$U!uqEV5Hstrm!sU$V!|9EW3H!#84%W!sSEX3HH!};%X!sSEY3HPV!sS$Y!sSEZ2HW!sR$Z!sRE[2H!#6l$[!sRE\3Hsp!sS$\!x2E]2S!#5X$]i5^2Sn!s2$^!w9E_2Bx!sR$_!sRE`3Rh!t3%`!zYHJ!uZEa2R!sx%a!sREb2C!sR%b!sREc2R!uy%c!sREd2C!sR%d!sREe3Rxl!sS$e!sSEf3C!sS&f!sSEg2Re!sR$g!sREh2C!sR%h!sREi3Cos!sS$i!sSEj3Rt!}5%j!sSEk3C!sS&k!sSEl2Rt!sR$l!sREm2C!sR%m!sREn2G8!sR$n!sREo2G!#Ew$o!sREp2G!s2$5p!sR?!}2%q2!#L2$5qi5r2H!zc%ri5s3Hgz!s3$si5t3Hpb!s3$ti5u2E!#82$ui5v3P!<aG$5vi5w3P!<a6$5wi5x3P!<`p$5xi5y3P!#SH$5yi5z3P!<an$5zi5{2P!uy%{i5|3P!<a:$5|i5}2P!se%}i5~3HXL!s3$~i603HX!u$$60i614HFR3!s4$1i623HAF!s3$2i633HDI!s3$3i641!uO$64i655regs!sh%5i661Y!s1$!4yE$Ki672m!tS$67i684reg!z?$68o").
Qed.

Lemma l3_blk : forall regs m1 m Y (regs0 : bvmap 5 word) c v,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  EXSP0 m -> EXSPL m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 96) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 96) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 64) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 64) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v ->
  0 <= v < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzindex Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x195c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a)] m1 m1'
    /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzindex (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzindex Y + c))
    /\ AF M /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M)
    /\ EXSP0 M /\ EXSPL M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x198c)) : word) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRs FRsd FRz FRzd G HH HKW.
  intros regs m1 m Y regs0 c v HDI HAF HFR3 HX0 HXL P2 P23 P20 P22 P25 P27 P10 Hv Hgz Hc.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  open_mE HDI HAF.
  pose proof (ds6a_gzindexD _ _ _ _ Hsc) as C64.

  pose proof HFR3 as (_ & HSPL3 & _). unfold SPLD in HSPL3.
  pose proof HSPL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q144).
  pose proof HX0 as (X40 & X48 & X16). pose proof HXL as (XL8 & XL24).
  unfold cell in C64, Q144, X40, X48, X16, XL8, XL24.

  pose proof HX0 as (F40 & F48 & F16). pose proof HXL as (FL8 & FL24).
  unfold HIGHMEM_LO, DEFL_FR6a, ds6a_SIZE in *.

  run_genC_open ([(2, EVar 33%nat); (23, EAdd (EVar 35%nat) (ELit 96));
             (20, EAdd (EShr (EAdd (EVar 35%nat) (ELit 96)) 3) (ELit 2147450880));
             (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 64)) 3) (ELit 2147450880));
             (25, EAdd (EVar 32%nat) (ELit 64)); (27, EVar 36%nat); (10, EVar 37%nat)])
    30%nat [true; true]
    [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 38%nat)]
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31)]
    [c; v; ds_gzindex Y].
  6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
  43: dG1.
  42: dG1.
  41: dG1.
  40: dG1.
  39: dG1.
  38: dG1.
  37: dG1.
  36: dG1.
  35: dG1.
  34: dG1.
  33: dG1.
  32: dG1.
  31: dG1.
  30: dG1.
  29: dG1.
  28: dG1.
  27: dG1.
  26: dG1.
  25: dG1.
  24: dG1.
  23: dG1.
  22: dG1.
  21: dG1.
  20: dG1.
  19: dG1.
  18: dG1.
  17: dG1.
  16: dG1.
  15: dG1.
  14: dG1.
  13: dG1.
  12: dG1.
  11: dG1.
  10: dG1.
  9: dG1.
  8: dG1.
  7: dG1.
  6: dG1.
  5: dG1.
  4: dG1.
  3: dG1.
  2: dG1.
  1: dG1.
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-L3" g; fail end.
  exists R. eexists. eexists. split; [exact Hms|].
  split; [shelve|].
  split; [di_peel HDI|].
  split; [af_peel HAF|].
  split; [aparts; fr_peel HFR3|].
  split; [unfold DGzA_9.EXSP0; splits_and; mk_sap SAP Hsp HS Hstrm HHI HFK; sp_peel SAP|].
  split; [unfold DGzA_J.EXSPL; splits_and; mk_sap SAP Hsp HS Hstrm HHI HFK; sp_peel SAP|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|].
  fr_weak Hfr.
  Unshelve. ag_peel.
Qed.

End Walk.
End FXG.
