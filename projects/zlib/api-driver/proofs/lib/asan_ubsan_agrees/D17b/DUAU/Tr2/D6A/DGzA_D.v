(* DGzA_D: the AU deflate() walk lemmas frame_spillD, DI_st_pendingD, dsl_upd_gzindexE, BR_st_gzindexE, DI_st_gzindexE, spill_keepD, t1a_skip0, szwrap32_nzF, t1a_skipN. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DGzA_9.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DGzA_DX.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DGzA_D () := KReplay.lz_vm "#%`vC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF6a!w}25Logic3and!vJp!uJ+5FRMSD!t$w4SPL!t#x7SPLD176!t&n6DGzA_95EXSP0!s~z1!xH82eq00C8!}?[PropExec4getrK!~sD!#40=1Z!#4%-!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!sC=add!sC=div!sC=powC!#5dw9ds_gzhea!th=2le!w]@1!thy:ds_pending!t/yC!t/,_buf_size!u{>t!u]}gzindex!t/l8GzHeader8gzh_hcrc!#8_rApiF6a:gzx_cellsA!vW<6modulo!}2_6MemRel4cell!#5SnSegs6a8s6a_segsK!#?w:3nat!#4'3!sE21!x'ztext!~u=opp!tF{ime!t%u6gzh_os!t#u=gzh_extra_len!{Ty8gzx_bufA!u5u9!u5+!xZ<4land!uO~strA!ybzna!ybw;gzh_comment!#@I9x00I!#3~Z4LibA5ExecF7mstepsF!#A?gmkst!#4st7s6a_rom!#6ee9!s7$_out!#5H;4list02!#O$;4prod00K!sFA1!t-B!#?>y;set!#<`s!t05!#@I&!#H{x2!xW_8DSLayout6p_strm!x6=bool00!t:_9!#G^$Tac6reg_inK!t;A2!#Sww<region_facts!vYh8p_windo!#J%=mul!#I&|w!#F,$!xtjprev!srkhead!uny<ds_hash!uqm=p!#Ix-!u+y>ds_lit_buf!u-dZ!w,'zp_ou!#DG<6of_natC!#_I;length!#L@ycs_out_rev!t/y7ds_strm!y|zcs_avail!w$$!wtg5zp_in!t|l6ZIface7arr_len!u|y8cs_input!#76w5dsh_K!#c+x6dka_fr!u-x9dsh_flush!u2~hiC;!t'h7!z=%A:HIGHMEM_LO!{6\3D6S@DeflSlow6_1_free6wf_lbs!w1x6dsh_wfI!#S|?0C4!#5X%5Lists4List2I!#Ogy;gzx_r!#X>%!#C^nKitDA@disj_zrf_of_gzxD!#ZR}apartA!#JKe<!u'$franges!u#y<!w<$egionsAC!#n<7notI!#Jj@!#KR<!#st&1!{+sPremA8nul_lenA!#QX8or!#H+]!}I+BlkApi6!}I$3ZRF!u@x7gzx_shA!t'x:aslice_ok!zS]!#T_,3rng!#6BjShadowA3shz!#<X[!sy,6DAUImg5pseg!|>o8Callee6a8!sS$wi!#5Yn9!t'%F6a<win_shad_!w$n!#:D%8amem!s~n9!x$%WrA3sh!#Ne34Znat5Nat2Z9is_nonneg!#9D'9micromega9SatDivModCZ_mod!sP&!sWJdiv!sW2!#I$:>pow_po!tX'!#357!#u@$0!sj<:pow!sf+!tg4:ZM!s1';!s_%!vz$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#83<uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!#=%C2!x}<8B!v7&!sH6!{N-CZ!sT$Checker_sound!$#&72eq!#bm>bool01!t:A=!t:0!sR6!|D&4fi!#l6o!#Dl%6shz_mD!x+I5!~Q@1!tlu9shz_shz0D!#CG78eq_ind_!vU,!#7L'div9Zplus_mod!#=jq4shz0!ucu7cell_m!ua97and_!#4y4!sC%5False!#F'3!#D[+2!s@<1!t<86!vw%!vu88Zmod_0_l!#I}^7BitsLib2BR!#Olw2Fd!s~yRZ!#er}!#g?$!#^:{p!#_@~!#f>$!#P$d5cells!#^3wge!#_~h;zsl_scalars!swh9zsl!#^ts<!#OI,a:zsl_outA!$C&o!#Yl,RZmisc!t&x3CST!v6{5rod!v1z3GD!$4+f6mapped!#6kf6BR!#hjc!#oh&;d!{jj!sw':dsl_array!~[m9TreeM!s0$tree_len!t{i9dsl_pendA!suh8dsl_SIZE!#U0nRtCellsA9rt!$;r&!#[x^3DS68ds6!tv%!#5Lf8z!ul'!#B}h6StackA8stk_!#C$m5AUB218Ck6aStmt<ck_tabs_!#D3q!$RN-r!#Y~p!t%-!$$_%s_amem!#5Mw8!#4^$_i!#L95;ZifyClasses;rew_iff_rev!#EZ2Peano2lt!siB5mkrel!#Z@=6inj_l!#zm<3fs!sC-!#ly$7ListDef3nth!s_=snd!$O_@;bv_unsigne!#Ntu<ds6a!$MV%D!t,u=!t,&indexD!#:ce:fields_nth!#8{ll!s1$!#7#lvals!#rv69nth_errorK!#Tx?!#^\/2!#SXC5Psatz!#\#7!sO82!tLN1!#TW?!#[8E4!$D><ones!sD<9land_one!$LD,!|f16Forall02I!ym_!$8+$8sidecond!$8z`!st+c_deno!yi`!$9n+3mkE!#3G<app!t5i6NoVals!ssi2F!$<ci3F0'K!xOo5!st_!$_',4e!#cW$!sto3!stp:!stp1!wLp1K!$rw?5Instr;branch_!sX&!tNo3!stf6!#A9$!uBV!yLq;!|xi=symex_read_l!$a~<9mod_small!sI<7div_mo!$eg<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_!$\Y-!sL5!#bL$!sL%!#D>@9and_morph!sOB6eq_iff!#gz8!#Ej$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#FhDapp!#>hJ5!sOK7!sOK4!#>p=3Pol!$pOA!#u'F7!#nAH!#s#E5!$X|d3rdnC!~Ki2ed!%&+:?!s<26BvBase=bytes_le_to_Z!#Ncn!#n~$Sym6sh0_r!#jAx8apart_ij!v_`FillWinMem5!sv$!#Wb_!$4\3:zr!$8%&!uzn7DGzA_R06DGS_lG!#G$B1!#F2e9scs!#F3n=!tj%_of_rev!#s<73and!u2a!t=,7pins_okI!#<Gn0!}pkvv!u\i8vb_go!#Hsk8f!sup7rg!su$I!#B9l!#NLf7flat_ok!sqf6sok_ok!#XvoGzA_D:sh_top_leS!#82J>Riscv!sE+8store!u]b!x:,>!#D;$!s{'I!#_>8!$7r5!#^s3e!#?xA7!#`M%!$[Q<to_na!#4Ei8!zb&!{Y]!$C+,6acc_in!sqg<rng_acc_litZ!#Z>M3!v5_7!v5%F7accs!yQb!sr'8run_accs!#Mwe3cfg01!#3Ue5aview!$lvj;entry!%At$!vQg<!|z$F!$8+%!ude9sym!%Cb%!v[g6s!uf$00K!srm!tfg!u]-!#8uf3run!%G0=N00!#kn@5bv_eq!#:Nfregs!#:Nj_reg!#=ujchang!$##`!st-sr_pi!#|4`!~<'sr_id!vMginv!w?i4s_pc!snf9mem!#Hdd!vF+_log!#R2[7CatExec6wbytes!#QBRZ_to_le_!sc$!$FB9x!#L9a!#s&$>!s7$!$qx%flC>!sxZ!#C4;3FXG4Walk>DI_s!%&j'E!t8~!t8&!$x:%!#wPu<AF_!xG%_ZD!y:dD!$wE$_!xc0!xIf:in!$f&u!uy'frame_keep3D!x:~;spill!t6$!$Jl<tra!#5sg6s!$?Uc!#7[+:!%/$$_sub!sw_!#Ry,6szwrap".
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
(* the heap at any memory that agrees with deflate()'s entry memory outside its regions and keeps its cells (from
   the heap at entry by FrameHeapA.aheap_frame_a: every ZRF range is a client range) *)
Hypothesis HKM : forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
  AHEAPa L RNG st LB m'.

Hypothesis CRCNF : crc32_null_run6aF.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HROMI : forall m, ROM m -> Mem.mem_inv s6a_segs m.
(* the window under deflate()'s frame holds flush_pending's 112 bytes (the both image: `add sp,sp,-112`) and
   __asan_memcpy's 4096 (and crc32's 144) *)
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
             tryif is_arithZ T then fail else clear H
         end.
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

(* a disjointness between two of deflate()'s regions (the frame, the state, the pending buffer, the stream): the
   regions' pairwise apartness, brought in only here (each is a disjunction, and lia splits on all of them) *)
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

(* a register at the run's end: kept from the entry, or the run's value *)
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

(* the registers at an entry, one In fact each *)
Local Ltac dreg_at HREG r v H := pose proof (HREG r v ltac:(cbn [dreg_of app In]; tauto)) as H.

(* the frame cells across the run's frame stores *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | first [reflexivity | lia] | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | first [reflexivity | lia] | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end ]);
  try assumption.

(* a model fact about the pending count across the header's setters *)

Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].

Local Ltac clear_band := repeat match goal with H : _ \/ _ |- _ =>
  match type of H with context [17594333495296] => clear H end end.
Local Ltac gzsc :=
  first [ reflexivity | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; lia_nd0) | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; clear_band; lia) | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status;
          lia
        | vm_compute; reflexivity ].

(* a store's range inside ZRF (the state, the pending buffer, the stream) *)
Local Ltac in_zrf :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold ZRF, ds6_SIZE, zsl_SIZE; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; first [ (clear - Hx; lia) | lia_nd0 | (clear_band; lia) | lia ].

(* the side goals of a kit lemma, by shape: the Section's hypotheses, the walk's own fact, the arithmetic *)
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

(* DI, AF and the frame cells across a chain of stores outside the frame *)
Local Ltac af_chain := repeat (eapply AF_wbytes_ZD; kit_side).
Local Ltac fr_chain := repeat (eapply frame_keep3D; kit_side).

(* the frame, the state, the pending buffer and the stream pairwise apart *)
Local Ltac aparts :=
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.

(** * The record (deflate()'s call premises over its entry memory) *)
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

(* the last-resort apartness closer, with the record's hull apart from the regions (from a 12 <= PBL in context) *)
Local Ltac apart_closeB :=
  lazymatch goal with |- _ \/ _ => idtac end;
  (* one apartness fact at a time: lia splits each disjunction it is given *)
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

(* the record is the stream's: gzhead = G at deflate()'s entry *)
Hypothesis HGd : ds_gzhead ds = G.

(* the stops of this text's EXTRA walks: the three callees of the both EXTRA code (__asan_memcpy, crc32_z,
   flush_pending: a call on both); its two runs end at flush_pending. The inner stops of the EXTRA code (NAME's body,
   the final copy's head, the loop's points, the shared Z_OK return, the epilogue) are listed by the texts that
   walk to them *)
Definition dgCC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32_z; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending] [].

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

(* the record's cells and its 80-byte shadow at a stage memory m, opened *)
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
  (* one 8-byte frame cell at SP + k, k a saved-register or spill slot, across a store into the spill area *)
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

(* BOTH image: no SPLD144 cell (strm is SPLD's SP + 144), so the template's frame144_spillD has no twin here *)

(** * DI across a store of s->pending / s->gzindex (DGzA_7's gzindex store, restated for the EXTRA files) *)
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

(* DI across a run's stores, outermost first, chosen by the store's address (no backtracking: a mismatch fails at
   once): the state fields by their setters, deflate()'s frame by DI_st_topD (which moves the base memory with it;
   the goal's base memory is an evar) *)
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

(* the base memory's moves stay inside deflate()'s frame *)
Local Ltac ag_peel :=
  repeat (apply agree_out_wbytes;
          [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia
           | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
             unfold DEFL_FR6a; lia]);
  apply agree_out_refl.

(* AF across the stores: the state / strm / buffers (AF_wbytes_ZD) and deflate()'s frame (AF_wbytes_topD) *)
Local Ltac af_peel HAF :=
  repeat first [ (eapply AF_wbytes_ZD; kit_side)
               | (eapply AF_wbytes_topD; [exact HA | | unfold DEFL_FR6a; lia
                                          | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HAF.

(* the frame cells across the stores: outside the frame (frame_keep3D), or a spill (frame_spillD) *)
Local Ltac fr_peel HFR :=
  repeat first [ (eapply frame_keep3D; kit_side)
               | (apply frame_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HFR.

Local Ltac splits_and := repeat match goal with |- _ /\ _ => split end.

(* a spill cell (SP + k in the spill area) across a store outside the stack window or into another slot *)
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

(* a spill cell across a run's stores, outermost first: the store at its address, or one apart from it; every
   arithmetic side goal on the one fact SAP alone (in a stage's full context lia crawls: 40 such goals took over
   400 s); at the bottom, the folded cell of the same address and value *)
Local Ltac sp_peel SAP :=
  repeat (lazymatch goal with
          | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
              first [ apply cell_write_same_at; [reflexivity | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply cell_write_same_eqD;
                      [reflexivity | first [reflexivity | clear - SAP; lia] | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply spill_keepD;
                      [ | clear - SAP; lia | clear - SAP; lia | clear - SAP; lia
                      | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat length]; clear - SAP; lia
                      | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat length]; clear - SAP; lia ] ]
          end);
  try lazymatch goal with |- cell _ ?m ?a _ ?v => match goal with H : cell _ m a _ v |- _ => exact H end end.

(* SAP: the frame against the state and the stream *)
Local Ltac mk_sap SAP Hsp HS Hstrm HHI HFK :=
  let A01 := fresh "A01" in let A06 := fresh "A06" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06;
  assert (SAP : 256 < K /\ K <= sp /\ sp <= 2 ^ 47 /\ 0 <= S /\ S + 5968 <= 2 ^ 63
                /\ 0 <= p_strm p /\ p_strm p + 112 <= 2 ^ 63
                /\ (S + 5968 <= sp - K \/ sp - K + K <= S) /\ (p_strm p + 112 <= sp - K \/ sp - K + K <= p_strm p))
    by (clear - Hsp HS Hstrm HHI HFK A01 A06; unfold DEFL_FR6a, HIGHMEM_LO in *; lia);
  clear A01 A06.
(* DGzA_9's spill cells and cell helpers at this Section (both: EXSP0 names the stream too: its third cell is
   &strm->adler) *)
Local Abbreviation EXSP0 := (DGzA_9.EXSP0 S p sp).
Local Abbreviation EXSP1 := (DGzA_9.EXSP1 S sp).
Local Abbreviation EXSP2 := (DGzA_9.EXSP2 p sp).

(* DI, AF and the kit's region facts of a stage memory, opened (DGzA_7's open_r4m) *)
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

Lemma t1a_skip0 : forall regs m1 m Y (regs0 : bvmap 5 word) lft c,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  EXSP0 m -> EXSP1 m lft c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 24) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 64) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 64) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead Y = G -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzindex Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_hcrc gzh = 0 ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1638)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a)] m1 m1'
    /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzindex (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_pending Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzindex Y + c))
    /\ AF M /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M)
    /\ EXSP0 M /\ EXSP1 M lft c /\ EXSP2 M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1748)) : word) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRg FRgd FRs FRsd HGA HH HKW.
  ltac2:(KReplay.run1z (kr_t_DGzA_D ()) [] "#AaTp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip'2p'3p'4p'5p'6g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nQ1>g005TS1CQ1Cg0062S1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg007JS1Ef5f4f3O<g008hS1F!sY>Q1Ef5O8g00:CS1Gg00:^S1H!sF$f6f4O3Q!s<$<8S1I!sn,5flush!sL&O5g00=QS1J!sG%!s;%3O2O2g00>mS1K!tP-spf7O4g00@ES1L!sX,8f5f4!sq$A]S1M!vX%B7S1Nf;g00C>S1OQ!wb$CaS1P!wP/Qg00D?S1Rg00D[S1SQ15Q1QO2dO3!tR$E>S1Tg00FHS1U!t=$Q!sh&2Q!wz%VO1S1WO1S1XO2S1YO1S1ZO3Q!tW$Q1Nf<Q!tM$!s^$1!s^$!yB$[O1S1\O1S1]Q1RQ!tI&]!tI&Q1T!t7-!s%J1!s%O!ux&^O1S1_O1S1`O1S1aO1!s$5S1b!s=7!sE,c!s,%dO1S1e!ur/=!ur-!{W$f!ub-f!ub,g00FeS1gp,1S!un-!vB$hO1S1iO1S1jO2S1kO1S1l!t3/>!t3-2!w&'!uX,mO1S1nO1S1oO1S1p!tP-p!w4/!tK3!s^$qO1S1rO1S1sO2S1tO1S1u!tK/?!tK's!s~-s!s~0g00GBS1v!t152Q1^!vb'wO1S1xO2S1yg00G_S1zQ1Q!yL'!uB&{O2S1|O2S1}Q1dO2S1~O1S20!t`/@!v,44O1S21O1S22O1S23!tx,23!tx0Q!ts1;O1S24O2S25Q!tD$26!tD%27O1S28!tD/A!{L1qO1S29O1S2:!t<-:!t<-25O1S2;!sj/B!sj1nO1S2<O1S2=!sj-=!sj,f<O1!sf&Cg00H<S2>f@O1p,1G!#4,&I\S2?g00J8S2@g00JVS2AfAO1O2Q2?Q!s2%g00L7S2B!s>%!~W$MaS2CQ2BfBO1Q!wQ,`O1S2DO2S2EO2Q1G!sj$@g00N=S2FfC!s~%CQ!s2%Q2EO2!sN-fA!sD$fA!s?+!u1&O^S2Gp,3gzhO1Q2@O3p,3HGXg00Q9!#7d'Gp,1Ep,1Np,1C!sT&6!t'$CQ2@!ul$2S2H!t=&!x7$G!xu'iO1S2IO1S2JO2S2K!uJ&!xM%LO2S2MQ1G!t_+RZS2N!sf%fO2S2O!tc$S2P!vt%S:S2Qg00TBS2R!tn,g00U]S2SQ!s%'g00V<S2T!z|$2UO1S2VO1S2WQ2Ng00V[S2X!um+!w+,:O1S2YO2S2ZO2S2[O5S2\!tm$GQ!x<$X6Q2EO1S2]Q!sg,O2S2^!v&$!sz,2EO2S2_O2S2`!sd$QQ!u#'!v?+fO2Q!u&-Q2WO1S2aO1S2bO1S2cO1S2dg00XSS2e!t<+5S2f!tb+Q2@Q!sB-2S2g!tX$!s9+Q!w'%hO2S2i!tX;PQ1hO1S2jO2Q!vB'YnS2k!sl,!v/$lO5S2m!sl;sO2Q2dp,1EO5S2n!tr/!s;$2S2oQ2Cp,1E!td&pO2S2q!sv:2Y!t\$g00[GS2r!uv/s!uv1r!uv/t!uv$r!u02uO2S2v!u0;j!u0'NO5S2w!u02NO2S2x!u0%N!u0&yO2S2z!sv;x!sv'CO5S2{!sv2CO2S2|!sv%C!sv&}O2S2~!wf>!#<X'8O1S30!{?$3!s'$2O2S33!w~%Q!~+/ZO2S34O5S35!tP-]!sJ-O2S36!vN$G!zx137O2S38!}'%\gg00^F!sH'p,1Eg00_bS39!w//1PQ1b!sz%:!u6%O4S3;!sj%`@S3<g00a_S3=!sp-N!sP&3S3>Q!sH$c:S3?!sH-C!sH,@O2S3AO2S3BO2S3CO2S3DO2S3!u%$FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3Sg00dXS3TQ1>Q1>Q3TQ1BQ1B!s/,!uA$e2S3U!wj%RNGg00f@S3Vp,2fxfNQ1OQ1<!#<Y0!#Aa4!s881Q17O1S3WO1S3X!#@u,3YO!#A683ZQ1RO3S3[fLg00gGS3\O5Q!t['2!t[71!s+11!td71Q!tS%]O1S3^O1S3_O1S3`!tU9!tY%a!tY&bf1Q3\O5S3cO4!vO%haS3dg00inS3eg00jNS3fQ1CQ!{p$3gg00jnS3h!s9%Q1YQ1EO4g00kNS3iQ3gO1S3jO3S3kfMf0O3!{4$!#K%JQ1Ef0f1g00knS3lg00mPS3mfKQ2BfKO1O2Q1gQ2FfKO1fHO2O2O<!t/$!#KKB1O8S3!#5<&!#KG&1fJ!tn&!#KB91O5Q!#K=-1O3O2S3o!#=D$!#K>21O4S3p!s@$!#K?,1fIfHO5!v|%o2S3q!sX/3S3r!sX$!#@m&2!#@m,3O1!wo&sO2!zk:1!yB3!z?=t!ss&uO3S3v!tD<[!tD+w!#HE%10JS3xp,1p!so%yO3S3z!sg9Q!sb&{O2Q1ZO3S3|Q16Q15O1S3}Q1Mg011VS3~g0126S40f0Q3eQ3}Q3s!s/'w!s/&!tb+21!tb&!s?31q!s?+iQ3}O1O3!s$%S41O2g013CS42O3S4!#Dp,4f1O2S44Q1NfPf1O2O3!#S/$i201rpB1120!yq$!s$4i213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2f0Q2HQ3SQ1GQ2MQ3RQ!#4W?Q!#4R,!~p+RQ3[fP!}V$Q!}V&Q3dQ3kfQ!|f[Q3lQ3mfOQ2BfO!|\-OO1fL!|\,!|76NO3Q!{^'!{J7MfL!{J$Q!{5%!yu%!y:%3|Q3}Q!wG+!w>%T!w>/!w9?!w2'!w,'!w$/!vw$1GQ2PQ3Q!w$VVQ3[fT!w$7U!w$bSQ2BfS!w$-SO1fP!w$@R!w$BQfP!w$PX!w$g!vw$1GQ2\Q3P!w$VZQ3[fX!w$7Y!w$bWQ2BfW!w$-WO1fT!w$@V!w$BUfT!w$P\!w$g!vw$1GQ2`Q3O!w$V^Q3[f\!w$7]!w$b[Q2Bf[!w$-[O1fX!w$@Z!w$BYfX!w$P`!w$g!vw$1GQ2fQ3N!w$VbQ3[f`!w$7a!w$b_Q2Bf_!w$-_O1f\!w$@^!w$B]f\!w$Pd!w$g!vw$1GQ2iQ3M!w$VfQ3[fd!w$7e!w$bcQ2Bfc!w$-cO1f`!w$@b!w$Baf`!w$Ph!w$g!vw$1GQ2mQ3L!w$VjQ3[fh!w$7i!w$bgQ2Bfg!w$-gO1fd!w$@f!w$Befd!w$Pl!w$g!vw$1GQ2nQ3K!w$VnQ3[fl!w$7m!w$bkQ2Bfk!w$-kO1fh!w$@j!w$Bifh!w$Pp!w$g!vw$1GQ2qQ3J!w$VrQ3[fp!w$7q!w$boQ2Bfo!w$-oO1fl!w$@n!w$Bmfl!w$Pt!w$g!vw$1GQ2sQ3I!w$VvQ3[ft!w$7u!w$bsQ2Bfs!w$-sO1fp!w$@r!w$Bqfp!w$Px!w$g!vw$1GQ2vQ3H!w$VzQ3[fx!w$7y!w$bwQ2Bfw!w$-wO1ft!w$@v!w$Buft!w$P|!w$g!vw$1GQ2wQ3G!w$V~Q3[f|!w$7}!w$b{Q2Bf{!w$-{O1fx!w$@z!w$Byfx!w$Op+01A!w'g!vz$1GQ2zQ3F!w'Up+01CQ3[!t^$!w16p+01B!w4ap+01@Q2B!s-$!w:,!s5&f|!w=@~!w=B}f|!w=SE!w=g!w4$1GQ2{Q3E!w=YG!w=&E!w=:F!w=eD!w=&D!w=1DO1!x^$!w@?!y/$!wCA!y2$!so%!wIRI!wIg!w@$1GQ2~Q3D!wIYK!wI&I!wI:J!wIeH!wI&H!wI1H!wI%E!wICG!wIE!sv$E!wISM!wIg!w@$1GQ35Q3C!wIYO!wI&M!wI:N!wIeL!wI&L!wI1L!wI%I!wICK!wIEJ!so%!wIRQ!wIf!w@%1GQ38Q3B!wIYS!wI&Q!wI:R!wIeP!wI&P!wI1P!wI%M!wICO!wIE!{;%!wISU!wIg!w@$1GQ3;Q3A!wIYW!wI&U!wI:V!wIeT!wI&T!wI1T!wI%Q!wICS!wIER!so%!wIRY!wIg!w@$1GQ3>Q3@!wIY[!wI&Y!wI:Z!wIeX!wI&X!wI1X!wI%U!wICW!wIEV!so%!wIR]!wIg>Q3@g013c!v<C!#}+'ra!vI/p,2HH!uu%1GQ2?p,1K!sF$O2S45!s7$2sp!$8C,aO1S46O2S47O2S48O2S49!se+!$1i$SO2S4:!$:|'S!#|b9!s+'21O1S4;!#|`54<O2S4=Q!t:%>O2S4?!t:'CQ2@g015ES4@p!#|H$2S4A!tD%Q!s:'g016SS4BQ1Qg0170S4C!v/$!sT%DO2S4E!t,&FO2S4G!uA/g018PS4H!t,,I!t,'!s:&Q!si%J!si&KO2S4L!si29\S4M!si,N!si'!s:&Q!tk':hS4O!tk-PO2S4Q!t$&RO2S4S!t$2<KS4T!t$,U!t$'T!t$+g01=^S4V!s}&!wO$7O1S4WO2S4XO2S4Y!t0&ZO2S4[!t0/Q!$$A'2S4\!t'&!s:'!xB'w!wo%]O2S4^!sq&_O2S4`!t{2?CS4a!zP$!sw%b!t|'!s;'Q1gg01@OS4cg01@oS4dQ1Cg01AOg01C0S4e!v<'!sg$fO1S4gg01DNQ!sA2hO2S4i!t\&jO2S4k!tY/F1S4l!tY-mQ2C!tY$!s;'g01G<S4n!tN%HT!t-3oO2S4p!t-&qO2S4rO2S4sO2S4tO2S4uO2S4vO2S4wO2S4xO2S4y!#3J$49Q4y!#6'X`!#6'%^!#6'9_!#6'd]!#6'%]!#6'0]!#6'$Z!#6'B\!#6'D!u8$Z!#6'Rb!#6'e!w@%1GQ4?Q4x!wIYd!wI&b!wI:c!wIea!wI&a!wI1a!wI%^!wIC`!wIE_!so%!wIRf!wIg!w@$1GQ4GQ4w!wIYh!wI&f!wI:g!wIee!wI&e!wI1e!wI%b!wICd!wIEc!so%!wIRj!wIg!w@$1GQ4LQ4v!wIYl!wI&j!wI:k!wIei!wI&i!wI1i!wI%f!wICh!wIEg!so%!wIRn!wIg!w@$1GQ4SQ4u!wIX20!wI&n!wI:o!wIem!wI&m!wI1m!wI%j!wICl!wIE!tx$j!wIR22!wIg!w@$1GQ4[Q4t!wIY4!wI%22!wI923!wId21!wI%21!wI021!wI%n!wIB20!wIEo!so%!wIR6!wIg!w@$1GQ4`Q4s!wIY8!wI&6!wI:7!wIe5!wI&5!wI15!wI$22!wIC4!wID23!so%!wIR:!wIg!w@$1GQ4kQ4r!wIY<!wI&:!wI:;!wIe9!wI&9!wI19!wI%6!wIC8!wIE7!so%!wIR>!wIgkQ4rg01J3p!#Tpc!#Nt$1EO2S4zQ2?!sD$1KO2S4{O2g01KN!t3^AO<Q2C!sz+g01Lk!u&j!sO'O2S4|Q2?!s6'Q1P!$o~$4}O2S4~!tD$NJ!u;b!tD$g01OgQ!$x|%!vD&50O2S51!#XD51Q4;O1S52O1S53O2S54O2S55!t_$QA!tF$g01RV!v/a!zb%2?!$V{'!#Th'O2S56Q2C!s8,!tl-9O1S57O2S58O2S59O2!#Qo$T2S5:g01TQS5;Q3gQ!$[|&f1Q4cf0O1O4g01ThS5<O3S5=g01VJ!}P>p,1L!$e=%f2O2S5>Q4cf1O1p,3HGAg01Wm!seB!$p/9!#\p$CQ1CQ!ty3f0O4Q5<O3g01YNS5?g01Z^!t5BO7S5@Q5>f1!}V'i241w!}[$4i251o!s1$5S5AQ1Gg01\AS5B!~?$!$k9%@O3O1S5CQ5?Q5@!s:$3:!ss'!sZ&ZS5DQ1CO1!s_$?Q!s4&O1S5EQ!$f8+g01]:S5F!sF'f!y~$GO3S5H!t,+NQ1gQ4cg01]\f1O1!#YY%3!xj%I!u=,61l!u2$6Q1GQ!tN-5EQ!$g1+Q!t,%J!t,+CQ!sj,!se&5Cg01_:S5KQ!#`9&E!tB,Q50O2!{q'!$nP$O2!sf%!#5'$S5L!t+%!y$'4O2Q4cf3O1O3f0Q5AQ5Lf1f7Q4cf6O1f5O3i272_HpB0127i282AG!s2$8!xT$2n20110!s#$12!s/&i291HpB2129O:i2:3Hin!sZ$:!s+$4!s+$5!yN$:Q5=Q!y5$_T!xv&S!u4'!y>-O6S5MQ!zy+!v304!y+%!{5$Sg01`f!~%'3RNG!zz:7!x|%bCS5N!sU3Q2JO4S5O!wr$C!#c<$Q3:O2Q!sR4!yv$4!t[+!y|%!xO+5H!sX5NQ5I!sX-!y%25J!sX5C!sX5!xt$ccS5P!tX-2@!v5'!xZ'Q!#>\X!$&M%2!$&M92!$&Md2!$&M%2!$&M02!$&M$2!$&MB2!$&MD!t,%!$&MR2!$&Mf!yO$g01dkS5Rg01f>!v>+!yq'S!sH%gN!s@13S5T!x|$P!zK13S5Ug01hk!s=4VO2S5WO2S5XQ!x][!$'a%2!$'a92!$'ad2!$'a%2!$'a02!$'a$2!$'aB2!$'aD!sv%!$'aR2!$'ac!s`%f0Q5SQ5X!x&$TQ5W!wR\!$'j%2!$'j92!$'jd2!$'j%2!$'j02!$'j$2!$'jB2!$'jD2J!so%!wRRQ!wRm!wI$1GQ5UQ5V!wR\!$'s%2!$'s92!$'sd2!$'s%2!$'s02!$'s$2!$'sB2!$'sD2!{M%!wRSU!wRm!wI'1Gg01jMS5Y!%'w$gQ2J!%4p$5ZO2S5[Q!#Jw%J!#GK&jO2O2!wo$CQ1C!s/,1!%5b%Q2Nf1Q24O2Q2@!wP&!s>'0!s>12?f!%9q$!#Hz&2Kf0O2g01ke!xj%memf1Q1Uf0f1O2S5\O4!uZ'i2;3RHI!uQ$;O2i2<3RLO!s5$<O2O2S5]!sy%Q!#K#$^f6Q5[Q5]g01m:Q4fO1S5_!#OO%4gO2S5`g01m_S5aQ!%3G1!sL&!s<,!s9,!vD$b!s4'l!w&'!s+%g01nPS5c!#x9,|O2S5dQ!#xS$2@!s7&e!s4'v!sQ1!su1S5fQ5a!%7T/!tk-!%7},Q!t`,[!t`4oAS5gQ1QQ46O2S5h!#B$%1QO2S5i!v/'6!%=,%@Q47!tT3j!t|'!sY$kg01oiS5lg020ES5m!t&%!#JM$!#EN$=2Ha!w`$=S5nQ5kQ5l!t6'!t'/!sF$oQ!tl%1{O2S5pQ!ta+!s7%q!t}'!vV$r!tg1s!t&&!tR%1{!tR,!tL't!sH'e!tD1u!tD&!#QH$v!tD,53!v#+54!v#3w!t>053!t>5x!ud0!sh0!sF$y!tF&2YO2S5z!tF,!%9;$!tF$!yz%{!tI1|!tI02Y!tI5}!sH'b!tA1~Q5cp,1S!va%60Q4:Q!z?-!sA-1!uf262Q5cQ!%FZ&63!ty'5O2S64!sk,26!s_35Q5c!$&'+!se%6Q4U!tG/!sF1!sh37Q5cQ1UQ4Y!#O2,68!sr&9!sl&68O2S6!uF0Q!sK&!sw3;!sw'^!sw/<!sw&=!sw'<O2S6>!sw1<!sw8?!sw'=!sw/!zh&6A!sw'@O2S6B!sw1!sK'C!sz3D!~N$G!~N8G!~N73!zb2!{='7O2S6E!{=-!s7$F!{@'8!tG3G!{@17!yu46H!{@18!{@26I!{@'DO2S6J!{@-D!{@,E!tF3K!{=1D!tF5L!tF0!sh0!sF$M!tF'4O2S6N!tF-4!tF,L!tF3O!tF14!tF5P!tF1L!tF3QQ5ap!%Iv'6R!sO%!#:}$S6S!x\'!sC$T!sl'OO2S6U!tY1V!}V%G!y&&WQ6S!}V2!sA'X!u<3Y!zA&2K!zA/Z!sU&[!zA'ZO2S6\!zA1!sK']!sz3^!sz$y!sE&!#;w&1yO2S6`!sj-}!s_3ap-0p-0Q1CQ3ig020iS6bO1Q5DQ6bO1g021US6cQ1Cf!tu$dg0223S6eQ1C!sE$2QS6fg0235S6g!s;'3`S6hg024?S6iQ6ig024_S6jg025?S6kQ!sQ&Q6hQ!sG$Q!sB%cS6l!sB:6GS6m!sB7f3O6S6ng026kS6o!se:7OS6pQ1Cg028:S6q!s1&]S6rQ1CQ13O2S6sQ!s?'9@S6tQ1CQ2JO2S6uQ!s4%!y/%vO3O3S6wg029cS6x!sC'dO2S6yO4g02:JS6zO7O7Q!uG9Q!uB:4O6S6{Q!u=9Q!u8$Q6wQ6xg02:jS6|!s7$!tM%QO2S6}Q10Q52O1O3S6~O4Q!tU%O7g02;MS70Q6iO1!t/Bq!s+$sQ6uO3S71Q6xQ!sr+S72O8g02;!sh-jO2S73g02<Qf0f2g02=CS74Q3~g02=]S75O2S76Q1M!s9%>=f0f2O2Q75O3dg02>i!w2$@f1O3O4S77i2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!~e$Ai2B4__p!s4%Bi2C4__p!#H,$C!{U,5KQ1Gf1Q2?Q1gf0Q5ZO2S78!x5$O2Q1Gf2Q2?Q78Q5!#FM%!sQ&1!y'%79!#>h2A!s+$B!s+$Cf0Q!#iN%2!s%O1!s%R!se2W!$D9'7:O1S7!$DS5!s$QS7<!#Is%6Sp,1GfOO4i2D7__arith!wE$Di2E7__sat28!s7$Ei2F!s7&9!s7$Fi2G!s7%30!s7$Gi2H!s7&1!s7$Hi2I!s7&2!s7$Ii2J!s7&3!s7$Ji2K!s7&4!s7$Ki2L!s7&5!s7$Li2M!s7&6!s7$Mi2N!s7&7!s7$Ni2O!s7&!tx%Oi2P!s7&!tx%Pi2Q!s7%4!tx%Qi2R!s7&!tx%Ri2S!s7&!tx%Si2T!s7&!tx%Ti2U!s7&!tx%Ui2V!s7&!tx%Vi2W!s7&!tx%Wi2X!s7&!tx%Xi2Y!s7&!tx%Yi2Z!s7&!tx%Zi2[!s7%5!tx%[i2\!s7&!tx%\i2]!s7&!tx%]i2^!s7&!tx%^i2_!s7&!tx%_i2`!s7&!tx%`i2a4cstr!s4$!#J>$7i2b3WG!%E+$b!#iA<Q5^g02?Hp!#s&Up,2HAp+02Sp+02Rp+02Q!#`J%p+02MQ5_Q5`Q5dQ5fQ5hQ5jQ5nQ5oQ5pQ5sQ5tQ5uQ5vQ5wQ5xQ5yQ5zQ5|Q5}Q5~Q60Q62Q63Q65Q66Q67Q69Q6;Q6=Q6?Q6AQ6DQ6EQ6GQ6HQ6IQ6JQ6KQ6LQ6MQ6NQ6OQ6PQ6QQ6RQ6VQ6WQ6YQ6[Q6^Q6_Q6a!#<;$Q!#<6-Q6dQ!#;z%Q6f!#6z8!#79?!#:'$@O2S7=g02@aS7>Q6s!#7;'?Q!#8%G7=Q6x!s^/@O8Q73Q7!z4%>!s+$?!s+$@!#6K$S7A!tI$CQ2@f0O2S7B!#?3$f1O2S7C!#5V-S7Df0p,1G!wz$O!z3%D!s+$E!s+$F!s+$G!s+$!#oK$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$a!y]~!y]e!yZ2g02AHS7E!xJ&!yd'!x]B7>Q6u!x]&!xX;!#H?&JO2f!#3R$DS7!wr%!w~~!w~_S7Gf0f;OEQ5RQ!~}%R!#m:'g02Af!s<&S!s<&g02CBS7H!{2$NQ1gQ2OQ2N!#_/'7IO2!%jR$1C!#^I$f0Q2@O3i2c1z!{q$cS7JQ!sh&@!sM+!st%f0Q!sh,!#sS$012cQ74!}n,KQ2Op+020O6!tH$K!sT$g02C`!ts&Q1fO3O6!zS~!zSe7AQ!~D/S!~D~!~Dm7Gf0O8g02D?S7L!y12!yG$ES!#hVIp+02Up+02T!sj$Q!%j:$34p+02OfDQ3!%ml$2FmS7M!#hA&!sV+RO3S7NQ1!%`P;!sP$O!%`S/!s9%3O2Q5KQ1M!$+[-Q2@Q4WO4!s7,32Q4c!%rJ$7OO4S7PO3S7Q!sa61fQ1fO4Q!sH%R!t'7j!t'%!sH%S!sj7s!sj/T!sj7Y!sj/U!sj7j!sj/V!sH7x!sH/W!sH632!t4/Xg02GJS7YO2S7ZO2S7[O2S7\O2S7]O2S7^O2S7_O2S7`O2S7aQ!wYDU!wY5U!wY$7M!#U|&A!s;%1O2S7!#[/$!s8'!#ng%!sB$Q7aQ!sE/V!sE+V!sE%!sv+Fp+02W!sv%cQ2C!s8,Q2E!so&!s>-X!s>+!sh&!sz%2S7dQ2C!s3$!s^,!s9'W!sY,^Q2_Q7a!s/'MQ2gQ2h!s8$!s/%MQ2oQ2p!s8$!s/%MQ2tQ2u!s8$!s/%MQ2xQ2y!s8$!s/%MQ2|Q2}!s8$!s/%MQ36Q37Q7a!s/'MQ45Q48Q7a!s/'MQ4:Q4>!s8$!s/%MQ4AQ4F!s8$!s/%MQ4IQ4K!s8$!s/%MQ4NQ4R!s8$!s/%MQ4UQ4Z!s8$!s/%MQ4\Q4!u`$!s/&MQ4bQ4j!s8$!s/%MQ4mQ4q!s8$!s/%MQ4zQ4{!s8$!s/%MQ4|Q4~!s8$!s/%MQ51Q55Q7a!s/'MQ56Q59!s8$!s/%M!yz>3DO5S7e!y}23DO3Q7aQ!s?5EO3g02GgS7fQ7QQ7`Q7fQ7RQ7_!s/$SQ7^!s/$TQ7]!s/$UQ7\!s/$VQ7[!s/$WQ7Zg02HAQ7XQ7YQ74Q3gQ7PO2!%hd&!s$'i2d3H49pB012di2e3H48!s3$ef^O5i2f3H47!s7$fi2g3H46!s3$gfsO5i2h3H45!s7$hi2i3H4!$44$ifrO5i2j3H4!#;v$ji2k3H4!#TY$kfqO5i2l3H4!#Tx$li2m3H4!#`z$m!sD%n3H3!td%ni2o3H3!td%ofpO5i2p3H3!td%pi2q3H3!td%qfoO5i2r3H3!td%ri2s3H3!td%s!t$%t3H3!td%ti2u3H3!td%u!uH%v3H3!td%vi2w3H3!td%wfuO5i2x3H2!td%xi2y3H2!td%yfwO5i2z3H2!td%zi2{3H2!td%{fyO5i2|3H2!td%|i2}3H!$7X%}f{O5i2~3H2!td%~i303H2!td$30f}O5i313H2!td$31i323H2!td$32p!%'~$i333H1!tg$33i343H1!tg$34p+01OO5i353H1!tj$35i363H1!tj$36p!$wW$i373H1!tm$37i383H1!tm$38p+01[O5i393H1!tp$39i3:3H1!tp%:p+01aO5i3;3H1!ts%;i3<3H1!ts%<p+01kO5i3=2H!tr%=i3>2H!tq%>p+021O5i3?2H!tp%?i3@2H!to%@p+02DO5i3A2H!tn%Ai3B2H!tm%Bp+02CO5i3C2H!tl%Ci3D2H!tk%D!sE+E2H!tj%EpB0129p!#~@%!$BB$7PQ5<O3eO3!#Q5~!#Q5~!#Q5<!#PPQ!#aY't!#<n$O2S7gO3S7h!#bR&!#PfCi!su$!#P\%!#_?$!sn%jO2S7k!#Pg0l!#EI+T!#Pg~!#Pg~!#Pgp!xw/!yC;!#WF~!#WF/!#gK%!#h]$}Q1<O3S7m!#Vd'nQ!#hGM7h!yl&4WO2S7oO3S7pQ6xQ!sw+!yrCQ1C!#fU'!#f&$q!&4w$7r!s>%Q7j!t+$!#s$2A!y|,P!y|~!y|m!%#J%3Q7O!uD&efxOC!&7M%+02T!#Kg'O5g02H[S7s!v=$!#zM+1!sU-V!sU&!$1}$ZO2O!#:&$cf0!#E%%>O6!sU,U!sU+Q!$%9&7tO5Q!t2%7t!t&0W!sS%f0!sz0g02I7Q2ZO1!t#/!tV+@O5p+02R!$87Op+02X!tA$!sr$O<Q1Gg02IUS7uQ2R!#k\91!#kJ;29!#j32v!#jH6w!#l]<1Q7vO1S7x!s\5y!t]<!sT7zg02J\!uu>O6S7{!vC1Q4X!v0,O!&;9$2L4S7|!vqQY!sl$g02MLS7}!st%1g02NlS7~!s5,PJS80!s5&Q4e!s0&O?!$8s+4C!sE+!%2|'!$9:,4O!sE+O!sE-!sB%V!sB+!$[1'3!#qU%!$?PW^!$?P%\!$?P9]!$?Pd[!#OH%[!$?P0[!$?P$!%z??p+02Z!$?PD!w`%!$?PR!%zKf!|_%7wQ7yQ7zQ!z9:Z!ts$!z9$Q!z4S\!va%!z/%ZO1Q!z&%ZO1Q!y}%Z!y}+Z!y}7Z!y}AZ!y}>Z!y}8!u:V]!u?$!u:&[!u:+[!u:+[!u:+[!u:7[!u:A[!u:>[!u:5!|7Yb!|7&`!|7:a!|7e_!|7&_!|71_!|7%\!|7C^!|7E!wO%!|7S!&#Zf!yIS_!uH$!yI&]!yI+]!yI+]!yI+]!yI7^!yIA^!yI>^!yI5f1!u7Tap!yC$!u7%_!u7+_!u7+_!u7+_!u7&g02QhS81!#>C%a!%E+'!$lN'2SQ2TO1Q4nQ1C!t&&`O1O2g02S1S82!s=2O7Q1GQ!sx/!%Dw&1QQ2U!sn'~!sW+Q!si&~!si>M!si6!uI%!si/!s8-!$cx%2TIS83!sn+!$Iz&!va&1S!v+&`O1O6!sW%UZS84!sW'!sN$!sJ-4!sJ%ViS85!sG83!sG%XLS86!x&Qb!u`&!sq+<g02YhS87!sU$!w$,!vG,!uf,!s]-5!|'/!#3}Xg!#3}%e!#3}9f!#3}dd!#3}%d!#3}0d!#3}$aO!#3}Ac!#3}D!vn%!#3}Ri!#3}e!zv+c!|[Ib!{k/!s8,!{k2d!|V?c!|V4c!si9!|V=c!|V4!si/!|Q'd!|Q<c!|Q&Q!|L+d!|'/c!|L&Q!|G%!sB4!yf$!|BSe!uL&!sl+<Q!|=1c!|=+c!|=+c!|=+c!|=4!vL/e!w7?d!w74d!w76e!w7?d!w74d!w76e!w7<d!w74e!vs/d!w71!sB4!w7Xf!uL&!sl+!w73d!w7+d!w7+d!w7+d!w71!#4LXk!#4L%i!#4L9j!#4Ldh!#4L%h!#4L0h!#4L$e!u4$!#4L=g!#4LD!vg%!#4LRm!#4Lng!{F?f!{F4f!{F6h!{F?g!{F4g!{F6h!{F<g!{F4h!{&/g!{F1!sB4!{FXi!uL&!sl+!{F3g!{F+g!{F+g!{F+g!{F2!vJ/i!vJ?h!vJ4h!vJ6i!vJ<h!vJ4i!v-/h!vJ1!sB4!vJXj!uL&!sl+!vJ3h!vJ+h!vJ+h!vJ+h!vJ/!~hYo!~h&m!~h:n!~hel!~h&l!~h1l!~h%iO!~hBk!~hE!ve%!~hR31!~hok!zY?j!zY4j!zY6l!zY<k!zY4l!z=/k!zY1!sB4!zYX!x%&!sl,!zY3k!zY+k!zY+k!zY+k!zY0!u]/m!u]<l!u]4m!uA/l!u]1!sB4!u]Xn!ta%!sl,!u]3l!u]+l!u]+l!u]+l!u],!}6X33!}6%31!}6932!}6d30!}6%30!}6030!}6%m!}6Co!}6E!vc%!}6S5!}6g!yl'o!yl<n!yl330!yP/o!yl0!sB5!ylW31!w>%!sl,!yl3o!yl+o!yl+o!yl+o!yl-!u//1!tk-!x=$!u/-!sB4!u/X2!zJ%!sl,!u/230!u/'!s0$!u/$!s0$!sX,5!{s]7!{s&5!{s:6!{se4!{s&4!{s14!{s$31!{sB33!{sD!va&!{sS9!{sg!y>'3!xz/2!y>14!sB/3!y>[!sq%!sl-!y>33!y>+3!y>+3!y>+3!y>+!tf+5!tf/4!tf[6!sq$!sl-!tf34!tf+4!tf+4!tf+4!tf%!z|Y;!z|&9!z|::!z|e8!z|&8!z|18!z|%5!z|C7!z|E!v_%!z|S=!z|g!xu$7!xu/6!xu[9!vK%!sl%7!xu67!xu+7!xu+7!xu+7!xu&!tHV:!tM$!sn&8!tH68!tH+8!tH+8!tH+8O1O5!z=Y?!z=&=!z=:>!z=e<!z=&<!z=1<!z=%9!z=C;!z=E!v]%!z=S!&Srf!xWS<!uH$!w}&:!xW$1Gg02[AS88!v4&Q1G!s{&!s6+Q3dg02\_S89!t2A!t$&;O1O!su$=!sj%3!t4%^8S8!vJ$<Q50p,1KO3Q1=Q!%WA%A!u;%f0O1Q70Q1@O1S8;O3O1S8<!sK,!y'$1O1Q!sB%!v]%i3F1xpB113F!vR%!z~2<!z~+<!z~+<!z~+<!z~]!&WO%3!&WO93!&WOd3!&WO%3!&WO03@!z~%=!z~C?!z~E>!so%!z~RE!%A2k!z9%>!z92?!z9'Q!z4J>!z4'@!un'1GQ!z/%?!z/0!ye2A!ye4!y`0!tb/@!tbS?!tb'!t8$@!tb/@!tb?B!tb>!{B2@!{B+@!{B+@!{B+@!{B]!%X,%3!%X,93!%X,d3!%X,%3!%X,03!%X,$3!%X,B3!%X,D3!t,$!%X,R3I!{Bk!yQ,B!yQSB!yQ'D!ua'!yQ+C!yQ?E!yQ?!tPPC!tP'E!w[%!tP-D!tP?F!tP<!zy2D!zy+D!zy+D!zy+D!zy]!%ZI%3!%ZI93!%ZId3!%ZI%3!%ZI03!%ZI$3!%ZIB3!%ZID3!sv$!%ZIR3!%ZIl!y?ME!y?'G!u-$!y?/G!y??I!y?=!sg+H!sg?J!sg:!y~2H!y~+H!y~+H!y~+H!y~]!%\u%3!%\u93!%\ud3!%\u%3!%\u03!%\u$3!%\uB3!%\uD3J!so%!y~R!%\ul!xV%J!xV?M!xVIK!xV+K!xV+K!xV+KO1O5g02_B!$A=E3M!w+$fb!#GI&`MS8=!s_/!sK%!x8'!wY$!']|$2a^S8>!#W|%!sH%!sD$4!sD%bnS8?!s8%1!s8%dKS8@!sV-p!sV,Q3d!to,+03M!|j/!t&$g02eZS8A!s?0!&RE,X!vo8O!#A&?!s$'!sx$!uk4N!uk/M!uk$Q!uf+N!uf'M!#Z^%!ua$M!#;C$!u\+N!se,!u\7N!uC/!sx$Q!uW1N!uWDP!uWF!~RYT!~R&R!~R:S!~ReQ!~R&Q!~R1Q!~R%N!u4$!~R>P!~REO!so%!~RRV!#Qif!yf4P!yf/O!yf2Q!yf'P!yf/P!yf2Q!se'P!yf8Q!yR/Q!yf6Q!yfDS!yfG!u//R!u/'Q!u//Q!u/2R!u/'Q!u/8R!ts/R!u/6R!u/DT!u/D!{mYX!{m&V!{m:W!{meU!{m&U!{m1U!{m%R!u4$!{m>T!{mE!wg$R!{mSZ!{mg!y>'T!y>'S!y>/T!y>2U!y>'T!y>8U!y&/U!y>6U!y>DW!y>E!tl+U!tl2V!tl'U!tl8V!tX/V!tl6V!tlDX!tlB!{&Y\!{&&Z!{&:[!{&eY!{&&Y!{&1Y!{&%VO!{&BX!{&EW!so%!{&R^!{&g!x{$W!x{2Y!x{'X!x{8Y!xg/Y!x{6Y!x{D[!x{C!t]/Z!t]'Y!t]8Z!tI/Z!t]6Z!t]D\!#\-@!zXX!&iD%3!&iD93!&iDd3!&iD%3!&iD03!&iD$3!&iDB3!&iDD!|j&!zXS!&iDf!xl+\!xl'[!xl8]!xX/]!xl6]!xlD_!#atB!tB3^!t-/^!tB6^!tBD`!#[%>!z-X!&l%%3!&l%93!&l%d3!&l%%3!&l%03!&l%$3!&l%B3!&l%D3_!so%!z-R!&l%f!xQ2`!x=/a!xQ6a!xQDc!#`TA!sn%b!t&6b!t&Dd!#Ym<!ySX!&n3%3!&n393!&n3d3!&n3%3!&n303!&n3$3!&n3B3!&n3D3c!so%!ySR!&n3f!w}%d!x96e!x9Dg!#_$Ef!slDh!#YU:!x}X!&og%3!&og93!&ogd3!&og%3!&og03!&og$3!&ogB3!&ogD3g!so%!x}Rn!x}lh!w{Dk!w{:p+03d!+3:C!wg$!#]G&fhS8!vn$k!#CR$!%S=&3kp!#\P$hFS8C!x5%!sB,!$c'+4D!sB5H!sB>!'1T'P!sB5!ul-!sB3!$@{&g02iPS8!t#&!%Q2%?!'/S+f1O2S8E!%2u%2!s5%FQ4iO2S8!'54%f2O2S8H!%\A'40f4f3!&Oe&S8I!vq+000i3G4len'!w#$Gi3H2P!s2%H!v^%j^S8J!tu+!+Xt'EO2S8K!s6$!w:$O2S8!#a='l5S8M!w:-!u=,l!u=0NQ2?Q8FQ4pO2S8OQ!th1!t`%!tZ/mXS8P!wf5!#3\$P!w'5!s?1!'36'4hO3!&8}&oO2S8Q!sK&l!to,Q4o!{R'!{L9O!#?vZ41!#3J%o!#3J840!#3Jdn!#3J%n!#3J0n!#3J$k!u4$!#3J=m!#3JDl!so%!#3JP43!#3Jf!uP$m!~+2n!#9Y$!~#3n!~#>n!~#>n!~#>n!~#>n!&AH+!}z18EQ8GQ!}K/3!}K1R!{a>Q!}8+nQ8KQ!|w&Q!|r%n!|r/8NQ8OQ!ssBP!v853!s?0!|Q9n!|Q3!|F+o!|FS!vQ/o!x$9o!x$>o!x$>o!x$>o!x$>o!x$M4!x$1S!x$Ho!x$5o!x$6S!x$Eo!x$;o!x$;o!x$;40!x$P!#5FX5!#5F$43!#5F94!#5Fc42!#5F$42!#5F/42!#5F$o!u4$!#5F<41!#5FC40!so%!#5FQ7!#5Fe!z`'41!|7842!|7=42!|7=42!|7=42!|7=42!|7M7!|71T!|7G42!|7442!|76T!|7D!v823!s?0!|7842!|7<3!|7Q!vO/3!wg>3!wg>3!wg>3!wg>3!wgM8!wg1U!wgH3!wg53!wg6U!wgE3!wg;3!wg;3!wg<4!wgN!#4vX9!#4v%7!#4v98!#4vd6!#4v%6!#4v06O1!w+%2!#4v@5!#4vD4!so%!#4vQ;!#4vn5!{v>6!{v>6!{v>6!{v>6!{vM;!{v1V!{vH6!{v56!{v6V!{vE6!{v;6!{v;6!{v<7!{vO!vM/7!wI>7!wI>7!wI>7!wIM<!wI1W!wIH7!wI57!wI6W!wIE7!wI;7!wI;7!wI<8!wIL!#4?X=!#4?%;!#4?9<!#4?d:!#4?%:!#4?0:!#4?$7!u4$!#4?=9!#4?D8!so%!#4?Q?!#4?n9!{X>:!{X>:!{X>:!{XM?!{X1X!{XH:!{X5:!{X6X!{XE:!{X;:!{X;:!{X<;!{XM!vK/;!w'>;!w'>;!w'M@!w'1Y!w'H;!w'5;!w'6Y!w'E;!w';;!w';;!w'<<!w'J!#3[XA!#3[%?!#3[9@!#3[d>!#3[%>!#3[0>!#3[$;!u4$!#3[==!#3[D<!so%!#3[QC!#3[n=!{:>>!{:>>!{:MC!{:1Z!{:H>!{:5>!{:6Z!{:E>!{:;>!{:;>!{:<?!{:K!vI/?!ve>?!veMD!ve1[!veH?!ve5?!ve6[!veE?!ve;?!ve;?!ve<@!veH!~wYE!~w&C!~w:D!~weB!~w&B!~w1B!~w%?!u4$!~w>A!~wE@!so%!~wRG!~woA!zt>B!ztMG!zt1\!ztHB!zt5B!zt6\!ztEB!zt;B!zt;B!zt<C!ztI!vG/C!vGMH!vG1]!vGHC!vG5C!vG6]!vGEC!vG;C!vG;C!vG<D!vGF!~;YI!~;&G!~;:H!~;eF!~;&F!~;1F!~;%C!u4$!~;>E!~;ED!so%!~;RK!~;oE!zVMK!zV1^!zVHF!zV5F!zV6^!zVEF!zV;F!zV;F!zV<G!zVFg02o!'c1^!'_g%5Y!$d:&2S8_!s8%!#j6&2S8`!sJ&!uR/2S8a!s='!+6=/8b!s='!#C0,2S8c!s='!u~-2S8d!s=&!xP/2S8e!sQ$!v8/2S8fO2S8gO2S8!s5$iO2S8jO2S8kO2S8l!{,%8_Q8l!}fYN!}f&L!}f:M!}feK!}f&K!}f1K!}f%!,<q,!}f9J!}fEI!so%!}fRP!$#&f!w@$1GQ8`Q8k!wIYR!wI&P!wI:Q!wIeO!wI&O!wI1O!wI%L!wICN!wIEM!so%!wIR!,7jf!w@%1GQ8aQ8j!wIYV!wI&T!wI:U!wIeS!wI&S!wI1S!wI%P!wICR!wIEQ!so%!wIR!,83f!w@%1GQ8bQ8i!wIYZ!wI&X!wI:Y!wIeW!wI&W!wI1W!wI%T!wICV!wIEU!so%!wIR!,8Tf!w@%1GQ8cQ8h!wIY!&=P%4!&=P94!&=Pd4!&=P%4!&=P04!&=P$4!&=PB4!&=PD4Y!so%!wIR!&=Pf!w@%1GQ8dQ8g!wIY!&8b%4!&8b94!&8bd4!&8b%4!&8b04!&8b$4!&8bB4!&8bD4]!so%!wIR!&8bf!w@%1GQ8eQ8f!wIYf!wI&d!wI:e!wIec!wI&c!wI1c!wI%`!wICb!wIEa!so%!wIR!,9_f!w@$g030!+#p_Q2bg0324S8mg032_S8nQ2bQ2d!'KS$1P!,v6$8o!'#S$8pg0337S8qQ5:Q1CQ8nQ4cQ2Cg033\S8rQ2bQ8o!&~|%8oO2S8sQ2dQ1f!s:&!sm%tO<!'-?~!'-?rQ!'-:O!&[J$!us%uQ7>Q6v!'-EB8p!'-=&!s+$!&ZS~!&ZS]O4O>Q8!,hS%g034>S8v!#Q~$g034[S8wQ3gQ2bQ5M!&~$/2@O4S8xO4S8yO3g0357S8z!#R`&yO3O3Q1=Q!'e<$!$Rw+35TS8{Q1<f0O2S8|!zR%8|Q4^O2O2S8}p+01Lf1f2!'<z$O2i3I2HxpB013I!s+$FQ1=Q8}!$Vk-4!$\V1!sQ$113Fg036>p+04f!|U++04ep+01FO5!&[&'4fQ1yQ2dQ2!sS$eO1!&\#'!s8%fO!&]2/4h!sV%!&\--!&`;%4U!&\&,4g!sN%p,1GO5g037]!sd$!t[/gp+01H!t[/hQ25!t[$F!sF$!%7}$39=!sE&ip,1Sg03:KS8~g03;[!%-,-!t'$pp,1SO6S90Q2VQ1!}f$!#66$!&1a$1I!}r$?Q!,h+$5:O2S91!wg$<iS92Q91Q8~Q2V!'#>$!sQ$!|%$92Q1CQ!s}$O3O2O<!u+,iQ1t!t60O5p+04c!#7&,p+04j!sD%!#8U$!&yw;4jO!'$s24j!&P@%!sv1k!tJ$!svDk!sv5k!uS$!#;/V5!$UU%4!$UU95!$UUd4!$UU%4!$UU04!$UU$4!$UUB4!$UUD4l!v6+!#;/M5!$UUf!x,-m!wP&!x,Bn!x,5n!-,9$!s]@o!s]5oO3!xbY!$Lq%5!$Lq95!$Lqd5!$Lq%5!$Lq05!$Lq$4!$LqB5!$LqD50!v4+!xbO!$Lqf!wl=51!wl452O3f1Q1!,}z&!w=$1gQ8KQ1xO2S93Q2dQ!-4|&!#aD+2YO2S94!'aq$95!']]$9!+IR%!sq424O2S97Q2dQ94!sJ:!&j-'!,y^$S98O1S99O2S9:!tR/p,!+uA$3_O1O2S9;!tR&<!tR&=!tR;JO2S9>!tR$;!tRC22!tR%?!t2%@!tO%!tI%fO2S9A!shC1rO1S9B!sm%CO2S9D!u<,9A!u'&E!u'&F!suDo!&l|%2S9G!wY9!tg%H!t$&I!t$&J!t$:4]O2S9K!v,$H!tLD2Q1_!uA%L!tT'MQ2d!+Jp'!sf?3!&o'$9NO2S9O!u2-k!ty&P!ty&Q!#=1,!sj29!-H~$9RO2S9SQ!&Ok,!&MU0!s$'!t]04Q!{+%!z]44Q!zR:4Q!z2%!yc44Q!yX:4Q!y;%!y/44Q!xg%!xQ44Q!x7%!wh44Q!w]:4Q!w;?4Q!v{%!ve14Q!vME!#7LX:!#7L%8!#7L99!#7Ld7!#7L%7!#7L07O1!uQ$!u4$!#7L=6!#7LD5!so%!vh$!#7LL<!#7Le!wh+6!z\;7!z\;7!z\;7!z\;7!z\;7!z\;7!z\;7!z\;7!z\@7!z\87!z\G!sm/8!v2;8!v2;8!v2;8!v2;8!v2;8!v2;8!v2;8!v2@8!v288!v2D!}fY>!}f&<!}f:=!}fe;!}f&;!}f1;!}f%8!u4$!}f>:!}fE9!so%!vf$!}fM@!}fo:!zA;;!zA;;!zA;;!zA;;!zA;;!zA;;!zA;;!zA@;!zA8;!zAE!sk/<!uo;<!uo;<!uo;<!uo;<!uo;<!uo;<!uo@<!uo8<!uoB!}0YB!}0&@!}0:A!}0e?!}0&?!}01?!}0%<!u4$!}0>>!}0E=!so%!}0RD!}0o>!y~;?!y~;?!y~;?!y~;?!y~;?!y~;?!y~@?!y~8?!y~C!si/@!uT;@!uT;@!uT;@!uT;@!uT;@!uT@@!uT8@!uT@!|RYF!|R&D!|R:E!|ReC!|R&C!|R1C!|R%@!u4$!|R>B!|REA!so%!|RRH!|RoB!yc;C!yc;C!yc;C!yc;C!yc;C!yc@C!yc8C!ycA!sg/D!u9;D!u9;D!u9;D!u9;D!u9@D!u98D!u9>!{tYJ!{t&H!{t:I!{teG!{t&G!{t1G!{t%D!u4$!{t>F!{tEE!so%!{tRL!{toF!yH;G!yH;G!yH;G!yH;G!yH@G!yH8G!yH?!se/H!tv;H!tv;H!tv;H!tv@H!tv8H!tv<!{>Y!$C/%5!$C/95!$C/d5!$C/%5!$C/05!$C/$5!$C/B5!$C/D5I!so%!{>RP!{>oJ!y,;K!y,;K!y,;K!y,@K!y,8K!y,=!sc/L!t[;L!t[;L!t[@L!t[8L!t[:!z`Y!$FF%5!$FF95!$FFd5!$FF%5!$FF05!$FF$5!$FFB5!$FFD5M!so%!z`RT!z`oN!xj;O!xj;O!xj@O!xj8O!xj;!sa/P!t@;P!t@@P!t@8P!t@8!z&Y!$I#%5!$I#95!$I#d5!$I#%5!$I#05!$I#$5!$I#B5!$I#D5Q!so%!z&RX!z&oR!xO;S!xO@S!xO8S!xO9!s_/T!s}@T!s}8T!s}6!yLY!$K&%5!$K&95!$K&d5!$K&%5!$K&05!$K&$5!$K&B5!$K&D5U!so%!yLR\!yLoV!x4@W!x48W!x47!s]/X!s]8X!s]4!xiY!$LJ%5!$LJ95!$LJd5!$LJ%5!$LJ05!$LJ$5!$LJB5!$LJD5Y!so%!xiR`!xioZ!wl8[!wl4p!}o$!-u61!wG$!w?%!sa+]Q1gQ1YQ1jO2S9TQ!#{J+t!#{J%U!#{J%V!y~2!s`+PQ9BO1S9WO2S9XQ!$#v+57O2S9Y!tx/!s['!sA%Z!t=&!u-'Q!$#u$[!#3i\c!y~&a!y~:b!y~e`!y~&`!y~1`!y~%]!y~C_!y~E^!so%!y~Re!y~o_Q!xz%!xd4`Q!xQ%!xE1`Q!x:%!x%&!sW/a!sW8a!sW-!xXY!'Y>%5!'Y>95!'Y>d5!$?n%5!'Y>05!'Y>$5!'Y>B5!'Y>D5b!so%!xXRi!xXoc!wf8d!wf-p+05\!u2/!w=$!u53!sa+f!~v'fO2S9\!~A$vQ9Y!#3U%]!t5/!sR+sO2S9^!~m&9]!#3y%_!y3[!%}5%5!%}595!%}5d5!%}5%5!%}505!%}5$5!%}5B5!%}5D5g!so%!y3Rn!y3ohQ!x/%!w|1iQ!wq%9_!y3%b!#9_6j!#9_1k!#3X:k!z?8k!#3X0!xtW6!$H0%5!$H096!$H0d5!$H0%5!$H005!$H0$5!$H0B5!$H0D5l!so%!xtQ63!xtom!x%;n!x%8n!#8[<o!sW8o!#8[b6!$G~%6!$G~96!$G~d6!$G~%6!$G~06!$G~$5!$G~B6!$G~D60!so%!xXR7!xXn61!wf762!#8[1j!#8[163!u53!sa+4!#3G664!#3G,!x_Y!$=9%6!$=996!$=9d6!$=9%6!$=906!$=9$6!$=9B6!$=9D65!so%!x_R!$=9n66!wf87!wf/!$eg%c!$FT+`!+Ey&kO2S9a!,/u+9PO!,/u09b!$fH&!$f<-!$fT-!$fH?5c!#>v+c!t2'YO2!t@-!,1p29d!$f~55c!#L=+!,1q'tO2S9f!sq-U!sq3g!$g_j!,&C$!,&I+!s%23eQ6bg03=GS9hg03>3S9i!$dl$>\S9jQ1CQ2bO2S9kQ!s?$Q!s:&!'uF$O2S9l!s9'TO2S9mO3S9nO3g03?ES9oO2!$i1&O3!+pL+3@1S9p!su$!s+4!$iP%f6Q!,4Z$5O2S9qO4f3!sA'O4f2!sY0!sO%4O2S9r!s^+6O2S9sO4f6!s^,O4f!$jY'O4!+H5Cl!+xlZ7<O2S9tQ6xg03@OS9uQ!+Nb%!,4Q$!/lN%2S9vO3S9w!$kT&!,3Q98O6S9xO7!+I1+!u#m!+PS%!tf%oO2S9y!+JJ&9z!t_;9O6S9{!t_~!t_'rO2!t\+|!t\;:O6S9}!t\~!t\&3XO2S9!,6<':0!t_;;O6S:1!t_F!+y#E!u~%7O2S:!v%+:3!t$`!+V0%q!zn,1XO2S:4!+OS&]O2S:5O3!sD'PQ7:O1S:6O2O3S:7Q6xQ9!$sI&S:8!+WUN!{q+:4O3S:9!sl+:O8!s$,!+Pc@i3J4__x2pB013Ji3K4__x!+\:$Ki3L4__x!+\[$Li3M4__x!+\u$Mi3N4__x!+]>$N!sr$B!s+$Ci3O4__p!sj%Oi3P4__p!sj%P!#6AA1GQ2?Q7<Q5\O2f6!#EM%?Q2@f6O2S:;f8!s:%:;f:!s0+<!,GB&!sX$!+PJ$1gQ1X!wD$Q:!sa$<!sC'2@Q1Uf6!wn$!#8y0!s+>!,:d%3J!s+$K!s+$L!s+$M!s+$N!sJ$!,;&%!s8$O!s+$Pf0Q4>Q4ZQ4_Q55!#^a+!%Ec&!#@Y%Gp!-Y#&p!%B$&Rp+04Vp+04fp+06;p,3HKWO@!x'$Di3Q8__sat1!xI%3Qi3R!s8'8!s8$Ri3S!s8'9!s8$Si3T!s8&80!s8$Ti3U!s8'1!s8$Ui3V!s8'2!s8$Vi3W!s8'3!s8$Wi3X!s8'4!s8$Xi3Y!s8'5!s8$Yi3Z!s8'6!s8$Zi3[!s8'!u&%[i3\!s8'!u&%\i3]!s8'!u&%]i3^!s8&9!u&%^i3_!s8'!u&%_i3`!s8'!u&%`i3a!s8'!u&%ai3b!s8'!u&%bi3c!s8'!u&%ci3d!s8'!u&%di3e!s8'!u&%ei3f!s8'!u&%fi3g!s8'!u&%gi3h!s8%20!u&%hi3i!s8'!u&%ii3j!s8'!u&%ji3k!s8'!u&%ki3l!s8'!u&%lpB!+Xo&2@Q1YO2S:=!#Cb%9`Q!#C/a9cQ!#BW79eQ!#A|2!+`5\!,Mm'!+`8S!#9i9n!#7HAs!+`R00Q1aO1O3S:>!+_^&7S:?!+`YN:9Q:4O3!+`KO!#5x%!#5M%!,H0$f0Q!%|c$S:@!#4f&Uf1!#99%A!s-$!+`Z3!#3p$f0Q45!#37'kO!,@G$D!y;$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$!{,-!#ap%!u`'!,3P&N!,V%+:BQ7Jp+05WQ39p,1Gg03A2Q1{O1O2g03AP!sR%{!%1O`!#@+%!#=<${!#Ab'!%1L;5q!%1L&O3O6Q1M!{<$!to$Q1PQ1^O1S:C!,5N%g03B3S:Dg03BTS:Eg03CbS:F!#Nh%;g03DnS:Gp+06=g03F8S:!v#$3e!-3P$S!s0%Q1Y!s9'!#y+$!s=&!#9N'!s5%!#RQ$:!s6'!tb$!s@&F!s@1+067Q3i!v3$!+{d2g03FUS:I!s0$GbS:Jg03HkS:KO4S:LO3S:Mg03J5S:Ng03KCS:O!/|J0!s%bdO1S:PO1S:QO1S:RO1S:SO1S:TO1S:UO1S:VO1S:WO1S:XO1S:YO1S:ZO1S:[O1S:\O1S:]O1S:!wT$_O1S:`O1S:aO1S:bO1S:cO1S:!t7$eO1S:fO1S:gO1S:hO1S:iQ1jQ2dg03LQS:jg03M_S:kQ:jQ:OQ!sO%lg03NmS:mQ1!-<P$:n!,l^$:oQ:mQ1!t'$pO2S:qO4S:rQ3eQ:EQ:NQ:oQ1d!u`$TO1Q:mQ2@O1O4S:s!sJ%g03P;S:tQ75g03QIS:u!sL'!sT/v!sx-iQ9NQ2d!to$!tu%l!tS$j!th%w!th&xQ!t`%yO4S:z!sf-x!t`:{!sJ'!t;/l!%2n%!xe/!vV%|O1S:}O1S:~O1S;0O4S;1!uK+R;S;2g03SIS;3!tv1x!tv$;4!tv%;5Q1d!|\$1Q!09-%;6O3S;7Q;3!tN&99O3S;8O2S;9!tj,!s`%!u?5;:!u?3;2!sr$!xX$1PQ3`O1S;;O3S;<Q!s}%=!v~01PQ1VO1S;>Q2dQ;4O4S;?!v31x!v3,!uv%@O1S;AO4S;B!sP'!xC&TUQ;A!tn/C!sG/Q:ug03UGQ1{Q;AO2S;D!sR/E!u91!vf$!st%3!#cf%!vc$FQ1dQ!vV%G!uI&H!vH-F!vH:I!vH9;AQ32!w<&J!su&K!su-!sE$2W!sp/L!v_09R!v=&!y7$;MO4S;N!w\:!y1-24!y1%O!uL&P!uL,Q!tU&R!tU-P!uL:S!t83!wz%24!wz,!wu%TO1S;UO4S;VQ3iQ:EO1O3S;WO3S;XO3S;YO3S;ZO3S;[O3S;\O3S;]O3S;^O3S;_O3S;`O3S;aO3S;bO3S;cO3S;dO3S;eO3S;fO3S;gO3S;hO3S;iO3S;jO3S;kO3S;lO3S;mO3S;nO3S;og03VUS;p!#9%&!#l<'Q9VfK!#;~%9VQ1!,HP&9Vf0O!,H@09VO2Q2N!sM$zQ1QQ4BQ1fQ4c!#6j$;qO2S;rO2S;sO2g03WiS;tQ9VQ;sg03XLS;uQ1t!#xb$;v!%Am&CQ1fQ2@O3S;wO1S;x!s<'tQ1g!t1&!$,a%!s_$y!tS%!s6+z!#d7+S;{g03XmS;|!sF,}!,{}&!s4$~!#Oz'Q;z!#O`$;z!sB$!#A^&S<0g03YTS<1!sk+<!%Kx$!tv$2S<3!sk$!s7$!sk%?Q;z!sB$!sk,4g03Z;S<5!sk,6Q;w!uS&;yQ!-@l+S<7g03ZaS<8!sS,9!sS-zQ1t!sS,:Q;y!s='CQ;up!,q1'<;Q!v]'!s;%!v^,!sK-<O2Q2O!vT-<=Q;|!sG->Q!vE%6U!vY$O!v=2?Q<1!sT-@Q!v-/2O!#S-%O!v-2AQ<5!s\-B!uU,<<!v&0CQ<8!sO-D!sO,2Op,1G!sP,EQ<<!s>%Q1CQ8m!xI,1gf!,hB$S<FO2S<!tl$<FQ;sO2S<HO2S<IQ1GQ!s?+!{6/!tF%JO2S<KO2S<LO2S<Mg03[GS<NQ<GQ<H!s+$Lg03\0S<O!s4$GQ74p-0Q<GO2O3Q8q!{'$C!v6$Cf!,76$F!s4%!#fU$\VS<PQ2!-Pk$2O1i3m1y!sM$m!sS%S<QQ<FQ<F!}6&<FO2Q;sQ<Kg03]4S<RQ!#XS5z!t=/!s1:!%M6&!s~$g03]ZS<S!tg+^=S<TQ1z!tg&4O2i3n1!tc%ni3o1n!s1$oS<UQ1QQ1Q!%T-&QO2S<VQ;rQ<JQ!tl84B!tlE!sJ$!tl+Q!tg'Q<TQ4B!tb,!t]%!tX'W!x$%Q8tQ;qQ1fg03^aS<X!%VJ%!tL&cQ4c!tD:5:!t>&!-W:%2!wJ'YQ!%Vb$8tO<S<ZOBOBS<[O<O6S<\!#p#&!#S'F!#RSE!,}V$!z:%]!,}V+<J!#]:&Q<K!#n_1<^!,}V/<J!,}V3<_!,}V/!sh0!sF$`!#_553eQ6bQ9h!#n&&!#n31aO2S<a!s:1WO2S<bg03_FS<c!ya%_oS<d!sy$!|c$eQ9mO3S<f!#JA$Q9oO2S<g!t<4!sw%cO2S<!s:&g03`XS<!s1&aA!s-&b!#l,&<jQ<aO3!sg1VO2S<kQ<fO3S<l!t@-m!t@&!s/,g!#p'+!s$%S<n!#Op'!#o{6!#o^63O2S<of5!#p,,5!#pf0q!sC2!#ov,O4f1!t22!sc2r!sc?S<p!#XQC!#ir\!%\T+!#X6&!#l0b^O2S<q!#p}'!s^?<q!tR0O7O8S<r!#k?C!s=8g03b@S<s!#krUvg03bdS<tQ7=!tY'6S<u!#[BN!us&]O2S<v!#V,&sO2S<wO3S<xQ<t!-%e&3cKS<y!tH%Q6sO3Q<qO3S<z!#[y,!uxB!-+A7!x%^<!#n$'<{!udG!uY+4<O2S<|O3S<}!xr$!#u0&!-'R=!t,?9t!t]0!yUB!tA%!-'>-!#tNv!tb%!#pc$9~Q9vO3!tm+!#tK8!yU$~!t\E!#r5-!},]!,J{'yO3S=0!x8'=!zvB=0Q7>!#c/,7!#ru$S=2!#r|DpB013J!s+$K!s+$L!s+$!0@{$B!#9l5!#Hm,f5O2S=3Q2Cf5!#EW0=4Q;wQ7!&Xw%S=5!#JO&gf!0d>$!#Fv'f2O2S=6f6O2S=7!#Dg&!-,{$Q=3!#aw$f5!z]%=!-,|,!#sN$f5!#FJ$=!--+,!#sj'1Uf5f!s<$f8!sM%:!sW%!#E[-!%UO%=9O2S=:Q2CQ=9Q2L!#sA8S=;!s;2!#s>A2Bf0Q55fG!$6F+,1KfHfLfMp+02;p+04L!#rX%;S=<p!#fd~12aO4i3p2r!#ns$pi3q2q!s2%q!s+$=!s+$!y>$3!y>$3@!s+$A!sd$0i3r1!sO%r!s+$B!s+$C!s+$!u'%!%nz$9O3O6O8Q3TQ5D!+?e$==Q==Q1!,1D$?Q==O1S=>g03cnS=?!#RR%<!0jA&3e4S=@Q!#d^$>Q!#dYd;!#dY;;!#dY-8!#dY:Q:IO3Q:JQ:KO4S=AQ:iO2S=B!-V1$1Q2dO4Q5FQ==f0O2S=CO!$7w$Cg03f>S=Df0O1Q=@Q=AQ:qO2O3O2i3s2bs!|~$sO2eQ!#gT+Q:LQ:rO4eQ:DQ:EQ:MQ:sQ;ng03g;S=E!sN'!v'$4<Q1tp+02:!#s-~!#s-~!#s-h7@Q6nO7S=F!#72'!-'mD!#5>$S=G!#qo'!#52%!x4$Hf1O2S=IQ!-'v0!~8%S=Jf0Q4>!~9$!%mo$p!#qZ~!#qZyS=K!yN~!yNv!#rdc7>Q<|!#r\B!'If%<O2!%}2-!xE~!xEtL!xE7!-\l$PQ9LO1S=MO2S=!-PT,=M!#Q|'!#Ye$!sH%O!#R/1=P!#R//=M!#R/3=Q!#R//!sh0!sF$R!yx`5cQ!%jT&=!-Q3&9;!$D_/<!u&3T!zV~5cQ!%m`&=U!tP'4!t^05!t^3V!s\$!%ic%=W!sN'H!s\0I!s\3X!s\$!%kC%=Y!sN'A!s\0!-Vw2=Z!$Ev-!#6sY!#KpPn!#N%GsQ<|O3S=[!#K8J!#LBA!so&!#Jf8!s_F!$+r,9LO1O3S=\!#O2,!$+,EB!-MC@!#FE$]!-MC2=]!-MC4!sQ%^!|J3!-MC57<p,1SO2Q4:!#:&%2AO!-En$!#4c~!#4coi3t!$4w&!$6i$ti3u!s8'!$6i$ui3v!s8'!$6i$vi3w!s8'!$6i$wi3x!s8'!$6i$xi3y!s8&1!#Fh$yp!#5w%_!#;>~!#;>u!}nB!$MWVs!#Q-/<wO3S=`!#Q-'a!|CB`Q7>Q=[!}m,!,n\C1G!$5+$!{s$1sO2S=bO2S=cQ2CQ=bQ=]!#N7%!,nR&SO!-NR$!#<l~!#<luO:Q3TQ!#Lb-=>Q!#LU2!#J,&oO2!~o%!,Ka'O4Q!#J`+Q!#J[0!#{0%2O3S=d!#iz%!#J]6s!#J]0vQ;mQ7K!sy'@!sJ$!sr'S=eQ=eO3!sk4vO4eS=f!sn-zQ;lQ!#zC,!$7E$9NO2S=gQ2dQ9QQ9QfP!#zN&Q!xe$!#zN$Q!#zN4Q!#zN%QQ;sO2Q;t!s1%Q;uQ1k!#ha$=h!#v1'!s:$!#yh-!sI'i!#yh%!s6'j!#v:,=kQ;|!sA,l!#Wi-Q=j!#A$$=j!#Wh1mQ<1!s[,n!#v@/!s[%?Q=j!#v@0=oQ<5!s[,p!#un+=i!#v?-=qQ<8!sN,r!sN-jQ1k!sN,sQ=i!s='CQ<;Q<=Q<>Q<?Q<@Q<AQ<BQ<CQ<DQ!#vg4<IQ<MQ!#oes<]Q<^Q<_Q!#nQ7!#kW,!#ibD!#gFZQ!#fNP!#fC+jO2S=tO3S=uQ<tQ!#e}6!#^qw=4Q!#^@1jO2Q!#^+,!#\DTQ!#[p~!#[p&!s4$p!s+$!#[dG!s2$!#[_K!#5sCBQ9N!#YR+!#5f;y!#YC$!#5^;z!#5^0{Q;kQ!#Y85k!#Y8$=KQ=LQ!#>Y~!#>Y~!#>Y|!|F%!#ms'=w!#>YAv!#>Ya!}b$xO2S=yQ2CQ=x!#>Y~!#>Y~!#>Y`x!#>Y;!#>:?{!#>:3jQ!#=\-;1Q;i!#=\/!&Me+6:!-Mq&6!'Nu$1B!$N2&!sE+!#=i'!#e3'!#=p,!|H~!|H~!|H:!|1B<t!-g;+!-=NA=z!vU+f0!vM%1!s>${f!,H/%6XO1!{:~!{:~Q2N!y4-!#CP&!s8/!$7b/!s?+O2S=|Q2C!sc2S=}!#q\$!sC3<KO2S=~O2Q<NQ=|Q=}!s+$~Q<O!s/$|!$7G%=|!$7GA<Q!{S7!-bU&!tm,!$72$Q!$2k$!{@~!{@k!#B},!$z7M!$2k5!$0l$UO2S>0Q9n!$0e%!$0P+S>1!$0J7!$0V67Q9qO4S>2f2!$/C,7!$/`27!$0q%7O2S>3!$yz0!$0H,!t0:sO4S>4f7!t00!sf-S>5!$yy|1!/3V'>6!$/g+29O2S>7!#;z&>8Q9{O7S>9!$$jY9zQ9}O7S>:!sg[|Q:1O7S>;!sgZ!$w+<<O6S><O7S>=!$%bC!$vOasQ7>!$f,0`O1!$'P'S>>!$+iv!${o/mO2S>?!$+i'!s^?>?!s^$!#8r&O7S>@!$+YB7@!uxG!$'v,S>A!$wv-!#L/^3Ni3z4__x!-V&$!-qx$!#c]&B013O!s+$!$wNC!#vH&!|$&f5O2!~7%B!#va+!s6$Cf!|4$DQ!$wQ$;O2S>E!s3&=O2S>!/Be%f5O2S>G!$,C$!1d]/f8O2S>HQ2?f8f6!$+1&>CQ2Cf7!$'Q;!s+>!$wrG3zpB!$wxE9!$wx,Vp,!/vP$!$x&-!-iF$6Z!1h6$!#9r%ZO1p!'6l&Wp+04[p!&hM%6@p+06Gp+06HOBp!#>j~!#>jw3t!s+$up!#G2$4!#OvM!#G8$lO2S>IQ1s!#P%D;0!#P%@;1!#GM/;9Q;hQ;uQ1y!#Z7$>J!#\g,y!#\g0!sI'K!#\g%!s6'L!#\g,>MQ;|!sA,N!#\g/>L!#\g$>L!#\g0>OQ<1!s[,P!#\g/!s[%?Q>L!#\g0>QQ<5!s[,R!#\?+>K!#\g->SQ<8!sN,T!sN-LQ1y!sN,UQ>K!s='CQ;uQ9!%TW%>V!v2,9Y!v20!sI+W!#`b%!s6'X!v2/YQ;|!sA,Z!v21X!v2&X!v22[Q<1!s[,\!v21X!v2&X!v22]Q<5!s[,^!ub-W!v20_Q<8!sN,`!sN-XQ9Y!sN,aQ>W!s=&1CQ;vQ;{Q;}Q<0Q<2Q<4Q<6Q<7Q<9Q!$Z]1=hQ=kQ=lQ=mQ=nQ=oQ=pQ=qQ=rQ!#`o1;uQ94!tV&b!w--4!w-1!sI'c!w-&!s6'd!w-/e!w-$!sA'f!w-1!'&~%>d!w-2g!w-$!s['h!w-1d!w-&d!w-2i!w-$!s['j!v^-c!w-0k!w-$!sN'l!sN-dQ94!sN,mQ>c!s=&!v2&;!sZ&n!v2-;!v21!sI'o!v2&!s6'p!v2/q!v2$!sA'r!v21p!v2&p!v22s!v2$!s['t!v21p!v2&p!v22u!v2$!s['v!ub-o!v20w!v2$!sN'x!sN-pQ9;!sN,yQ>o!s=&!v2&A!sZ&z!v2-A!v21!sI'{!v2&!s6'|!v2/}!v2$!sA'~!v21!'%j%>|!v21?0!v2$!s[&?1!v21|!v2&|!v21?2!v2$!s['3!ub-{!v2/?4!v2$!sN'5!sN-|Q9A!sN,6Q>{!s=&!v2&H!sZ&7!v2-H!v21!sI'8!v2&!s6'9!v2-?:!v2$!sA';!v20?9!v2%?9!v22<!v2$!s['=!v20!s[%?Q?9!v22>!v2$!s['?!ub,?8!v20@!v2$!sN'A!sN-9Q9H!sN,BQ?8!s=&!v2%2!$H$$S?C!v2,25!v20!sI+D!v2%!s6+E!v2/FQ;|!sA,G!v21E!v2&E!v22HQ<1!s[,I!v21E!v2&E!v22JQ<5!s[,K!ub-D!v20LQ<8!sN,M!sN-EQ25!sN,NQ?D!s=&1C!#ou6!/n@-!sr$OQ4\Q!/\v'!/n5/f!#D|2S?P!#UD;!/gq&!s{$QQ4:!s{/!sA+!sv3R!/g50!sc$SQ4U!t`0!sF0!sh3TQ5cQ68!sb&UQ6!tG0!s@'!s\3V!s\$<!s\&WQ6>!s\1<!s\8X!s\$!$q2%?YQ6B!s\1@!s\8Z!#X$M!/a#&!t/$[Q6S!t/,<!$7L2?\!t]$Z!sT&]Q6!x71!s@&!s\3^!#L=-!#LFB!#X~<:SO2S?_!s:&<!s+%j!sC'QO2S?`O3S?!$e+&<c!s+$d!sE$CO2!sP'PO2S?bO3S?c!sJ'eQ9lO3S?d!$e,,!tS:RO2S?e!s:&?`!s/'cQ!$ej/!$d;-S?f!$d7M!s<'9Q>3O4f9!sC0!#Za$9O2f9!#Yt+S?g!s5/!#ZmC9Q9sO4f4!#Zj,3!sU1qf9!t9&8O2S?h!tV$!$d[0?i!#yw~!#ywM9!#yw'xO2S?jO3!#yt:!$<%g:!tcK<|O3S?k!$<%/S?l!$`>_!%Pw+?mQ><O7O7S?n!#Z/v!#_O$!%XN'!#]-:=O6S?o!$aE~!$aE$<v!#[c&!2AU%2S?p!$aUC>O6S?q!%X[~!%X[$2<!%Z9+?r!t\;?O6S?s!t\~Q!#d;+?t!tT;@O6S?u!tT~!zc,!tQ;AO6O7S?v!#c-_!%[Y/4O2S?!%ap&S?x!t$`!%Zr$?p!su+y!su,k!suU!/3Z1;6O2!%KA$!#30+wO3S?z!#cwG!#5J199O2S?{O3S?|Q6xQ!$hd'!$h4&!s$'S?}O8S?~!#cEb!#c=$i3{4__x!/:b${i3|4__x!/:|$|!#cY:i3}4__p!%\m$}i3~4__p!%\m$~i404__p7pB0140!#>lS!$ik-9O2S@0Q2Cf!#J`1@1!$2E/3!2>o$1gQ=6f:O2S@!#H\'!$J5%;Q!$Ib$3!$Ib$@3!$iT33O2f!07V$@!&&D$!#eg+9O2f>!$id18f6O2S@5O2f@!#e7-!t+$6fB!s:/;O2S@7fD!#eD%HfFO2S@8!#f'%!sD$9Q!$jQ$!s3$:Q!0Tm&f:!yz$Q1gf;!$CJ$@;O!$K~&;!yH%@<!sO%!uG%!#C50!s+GS@=!s;2!#fSM3{!s+$|!#f_:!s+$}!s+$~pB1140!%_k15!up$4=!0;c$@>Q4:p+01@!#g2@!$lK$!%`7%1Sp+01Ap+01Ep!1NE%33p+05Cp+05Dp!&Wk&Qp+05ap+076!$lu%JS@!|>%!#g?~!#g?I2ai412r!~&$41i422q!s2%!/83$i!s+$j!s+$k!s+$!$#7$mi432r6!sP$3i442q!s2%!$QK$n!s+$o!s+$!/z6$q!s+$ri452r5!sP$5i462q!s2%!/rI$s!s+$!/zW$!#hM$v!s+$wi472r!t$$47i482q!s2%!/r]$x!s+$!$OY$z!s+${!s+$|i492r3!sP$9i4:2q!s2%:!sD$}!s+$~pB21!/vw$!/vl$32i4;2r!ur$4;i4<2q!s2%<!sD$!%_z$!$;}$!$Q{$!$Qo$7i4=2r!sh$4=i4>2q!s2%!$<7$!$Qo$!$Qc$!tL$3;!s+$!sz%!$<mq!}{+!$Ix%;5O2S@@!~/'!$J6&lO2S@A!~;&B!~;'Q@A!~<&C!s4$@!~=+!#k`39!#k`0:Q;g!$<c6y!$<c~!$<c~!$<c~!$<c+?jO3S@D!#>f&@E!sdA@D!$<caxO2S@FO2S@GQ2CQ@F!$<c~!$<c~!$<c_;5!$<cW;:!$<c3f!$<c0=Q;eg03hWS@!/}rWQ1X!'q+%T!%Qo'8mQ8n!s7-O!$l-'!$-Q'@IQ!'q#3Q8r!s[$@Q7K!sr+!-{f&!%Cq%!sg,J!'p~'!$s%~!$s%~!$s%U>6!#GV&!$s%:@I!$ry~!$ry|O4!yM'!%XL&PO!'wV'3!xw%3WO1S@KO2S@L!yU:!yL2@JQ:PQ@K!yU&!sb%M!yP~!yP~!yP[>6Q7>!#MP%!uw%N!y[DL!y[~!y[~O4O@S@Og03j5S@PQ!'wc%Tg03kBp!0ul?@QQ8xO4S@R!s\'!ya&!s?+SO2S@T!yPr=SQ!$xS~Q=UQ=VQ=WQ=XQ=YQ!$vs0!#Q%M!#g<1!#g1'>0Q9m!%LP+@U!sP&!s/9!%LY0!$C2=>2!$Ak/!#gR87!#gR$7!$Bp=>!#fo2!sQ-!$ySZ!#WOE!&4P&?pO3S@V!s-&W!#[n1!so?!#dq$@V!#Am,!#fNn9{Q!#ek>?mQ9}!tDu!#glB!v@%!%Hsh!vY+S@X!#g[%!#a3Y>8Q!#fk]@XQ!#ec]9zQ!#dk]9|Q!#c{F!#brD!#b:D!#aeg:9!#ae&;O2O3S@YQ6xQ!#aZI!#aA$!so+=tO3S@Z!#aO9!$Ehd!s+$!$E`<B013}!#`u$!#`m$i4?4__p8!s4$?i4@4__p9!s4$@!#74S!#S7'1U!0SC$S@[f2O2f1!#Ru$=^Q@[O2!03+%Gf8!#^G%2!#`c%\!#`c32O2f9!sX-;!t/,2f4O2S@]f4!#KI&!#`o,@]!#aD&!#aA18!#aA54!$G0$!#a>&@7!#a40:O2S@^fDO2Q@8Q@9Q!#`n,Q1Uf:!&3%$@_!y6$Q!#`o&@<Q1gQ@_!0u?%!#`fT!#`c\!#`WH!s+$?!s+$@!#`c71g!+aF+@`Q54!uO%2@!19=$@>Q!,0Y-!$I%7G!#@l/fRp+0!/lQ$Dp+04Pp!+TR&Zp+04^p+04np+06C!#`m&pB!$I'~!$I'~!s+$v!s+$wpB!#aT$A1ApB214A!#\I2:iO2S@a!yW&!#\3%!#\$%a!yW+!#SL3=!#\$0?Q;d!%#U4;>O2S@bQ2dQ1yQ1yfx!$hq%1y!s+$!#kJ$y!$hc~!$hc~!$hc^@DQ<tQ!#[{'!#[IE!vK$@FQ@FO3p!#[0~!#[0~!#[0'!$NL%!$hR&!s1$!$hK%6`Q2C!sC'S@c!#5g$!s<+<!~r$d!$h'$6`Q@c!s+$dQ<OQ6`Q6`!$h'%6`!$h'D!zT$!#Y?&y!$gn~!$gn~!$gn3Q!%Svr!{0?!%B2$!&Gk'S@eO7S@f!#A3+!$##[!|+,!#d~E!%dF/!#e$G=HQ!%Br$47O2S@gO2S@h!#<j'!%B|$!#eB$i!#Yn$@i!$]=2!};+!&HK$!0&1,!$[/~!$[/~!$[/MBQ;>!$Z|E4!$Z|A?!#9@0BQ;c!#9@/!+L[&!s&$+01D!#9:$!$?S$!#5n%p,1G!#9<~!#9<~Q=zQ={!+OS$!#7r~!#7r~!&Nd$!#7s%!s2&!#7t&S!3Ab$!sE%S@j!#7u%!s=+!#7v$k!#7v%SQ@j!s+$kQ<OQ6SQ6S!#7v&S!#7vC!y='!#7x$!vo$!#7y~!#7y~!#7yh7!$=jC!0@f,!$n\$!#69D7r!$,T%1!#Kq-2O2S@lQ2Cf2!$l;8!095-6<p+06@O!%dx~!%dxy!#6/\>IQ1x!#6/EAO2S@m!#62?B!#620CQ;b!#Ga~!#Ga~!#Ga8!zkD!&+fWsQ!&+a0!{TH!&FZ%f!3YX$!%{4'!{>9>O2S@!$/_$!#7k~!#7kv!&I;'!$,I%!zE$oQ=eO3O1!z@4C!z@1EQ;ap+05X!sj1DO2!%Q#7;E!se1HQ;`Q;uQ33Q1fO2!$^B+33Q!$^B-!sF&S@p!$^B$!s6+q!$^B+Q;|!sn,!$^<,@q!#CL%q!$=f/Q<1!sU+!$^6-!sU%?Q@q!$^6/Q<5!t+,!$]`&@p!$^0,Q<8!sH6qQ33!sH+@!#F6$qQ1CQ>VQ>YQ>ZQ>[Q>\Q>]Q>^Q>_Q>`Q!$o1~!$o1%>bQ>eQ>fQ>gQ>hQ>iQ>jQ>kQ>lQ!$lO1>nQ>qQ>rQ>sQ>tQ>uQ>vQ>wQ>xQ!$im1>zQ>}Q>~Q?0Q?1Q?2Q?3Q?4Q?5Q!$g31?7Q?:Q?;Q?<Q?=Q?>Q??Q?@Q?AQ!$dQ1?CQ?FQ?GQ?HQ?IQ?JQ?KQ?LQ?MQ!$ao1>JQ>MQ>NQ>OQ>PQ>QQ>RQ>SQ>TQ!$v,1!$bA4?OQ!$a]=?QQ?RQ?SQ?TQ?UQ?VQ?WQ?XQ?YQ!$^gO?[Q?\Q?]Q!$]fkTO2!$]c2?e!&Ay'!$]1'?`O3S@r!#t_&bQ!$]=&!$]?9!$^a'!#u2'@rQ!&B\$!$]45!#7n'!$Zp~!$ZpO?wQ7g!$ZeS!$XVE!tIH6u!$N]%!%ne&!s}+?}!#k5p3{!s+$!$MH;p!#kA3!z6T!$Lc15Q32O2Q!$LY,@4!#b4$f6!+b^$@s!#f3$!#iy0:O2f?!#iy19f7O2O2fA!#D|-=O2fC!#j2%6f!%2e%@0fG!$5O&!''s$?Q:<!s0$!$K{';!$K{'<!%,S$!$Kx&<Q99O!$L<&d!#j5g!#j;S!$Kxf!$Km'G!$KmSHp+01Lp+01Mp!/SJ%57p+05Jp+05Kp+05Tp+05Xp+05hp+07=!#j'%!,#,$!$Ko~!$KoMB2r8pB214Bi4C2q!s2%C!sD$!sP$2!sP%f!s+$g!s+$h!sJ$!$H]$!$LAA!sJ$!$JC$!$L5A!sJ$!$L%G!sJ$!$Mg$!$KuA!sJ$9!s+$!$KiA!sJ$;!s+$!$K]A!sJ$=!s+$!$KQ~!$KQJFO2S@t!}]%!#n-1t!$K0<H!#D_0IQ;_!$K00GQ2JQ33p+03X!#Lz~!#Lzu7AQ7DQ!#JU~!#JU~!w1~!w1vF!u3$!v}~!v}~!v}%=NQ=PQ=QQ!&5sa!#U8~!#U8\2!#CgH!0p_$!&1+KQ1CQ2?Q7q!$`y%u!s4$9!&0C3!,61+:!#l;~!#l;~!#l;+!$Y]~!$Y]~!$Y]q!0|a'S@v!ykBhQ7>Q71!$>`,!$YOO32O2S@wO2S@xQ2CQ@wQ7qO!$YO0G!$YO~!$YO~!$YOMFO!$YOWI!$YO3^!$YO0KQ;]g03l[p!'f6<!2IJ<!2J2$O=Q!2E6,G!$co%yp!&;`$2?Q4=!#mN$O2!$K^~!$K^~!$K^0!#O#%!|i3!%1}-!zu$z!'_l-S@{!$IB|6sQ?{O3S@|!$I4S!%_G,!$AS_!tI%!$A=O!110+!&CjG3J!w?&!#QP'0!z&$!$?6+!,Ji$!sF,1!zJ&}!$?=$!#Qs/2!#Qs$7j!$#d2pB113J!$#j%,1GfR!#pb~!#pb~!#pb&!$9o0!s+$!#Jb,@o!v$%!#JW1oQ32!#JW9K!#JW0LQ;\!$#E-!1%~&!1'E$3U!1W$6@!$#A~!$#A~!$dNc!#p=-!$]q;!vD'Q2@O3!$]|~!$]||!10p%!'2Z-7OO2S@~O2SA0!%{-%@QA0!%{#0@O2SA1!$kQ%A0O2SA!$I-%!s<+!';f/WO2SA3O2SA4O2SA5!$%'$A1QA2!s+$5Q<O!s/$1!$%'%A1!%{$E@!$lO%A0QA4Q!'2j^!'1}'<VQ@~QA3!'1r_!'1A-7OQ4WQ!'1<M<YQ2WQ4W!'1B&WO2O<OBOB!$'N~!$'N=!&^Q$A3O2!&^F+!s4$A5!#aG-!&^0/A!2:k3!&^,/A!2:h1!~I~!$<5^!~`,!sSC!%wW2:!%wW,!#3G>!|=$5{!&dr~!&dr|!$+?\@m!#:U$1Q2W!#GHGL!#:j0NQ;[!&Mz5RO2SA6Q!+O#,!s/+fO!#:~%!%X8+!#;+&!sI+!$;M~!$;M~!$;M%!+Ql+!$LF~!$LF~!wc,!$LL&!s7-!#9v%4\Q2C!sO1SA7!#9q$!sB2<KO2SA8!#9a$4\QA7!s+$8Q<OQ4\Q4\!#9a%4\!#9aD!yg4!#7D%!w:+!$Lp~!$Lp~!$Lp~!$LpC!#M,'!'}v$!$L{-A9!#LX,>A!$K`O!&gp$]O2!$Kg$A!'{/%7CQ2Cf!4aQ$O2SA;!#^?0!x:+p+04W!$KY~!$KY~!$KY[9R!$<PEM!$KYAN!#Wp3Z!#Wp0RQ;Y!$-RN!$2B~!$2B~!$2B~!$2B3!$1p~!$1p~!$1pH!%f:,!%cy~!%cyX24O2SA<!$0:<!%UGj!s+$!$-m~!$-m73!2RV$!$-m-!%Q-~!%Q-3Q!%OP~!%OPRp!$&%~!$&%~!$&%~!$&%~!$&%<PO2SA=!$&%6A=!$&%<R!#Jd0SQ;X!%N3525!%N3~!%N3~!%N3~!%N3+A<O3SA!#C/+?!sdAA>!%N3`!#6`$@O2SAAQ2CQA@!%N3~!%N3~!%N3`P!#sbXS!#Bp3W!#Bp0!'wB'!#SW-!-4b,!&[H$!s0'p+01C!#gQ&!sE+1!#gX'!'Ih&!#SS~!#SS~!#SS'!u@%!&bO~!&bO~!&bO$!wf+!&bO'!s8-!#fN0!s?'O2SABQ2C!sc2SA!$E&%!sC3!#Sj$D!#fM%BQAC!s+$DQ<O!s/$B!#fM&B!#fME!z,5!&bO&!tm,!#Sm~!#Sm~!#Sm~7@Q>>!#S5ZCf0!5-{$AEO2Q!#Rs3!wA%!&Sv$6F!#Rt~!#Rt~!#RtX>IQ24!#RtEU!#RtAVO4eg03n5SAF!#6u$O2O6!s$Ug03nVSAG!t'/!+0Q%rQ;oO3O4SAHeQAHg03oc!s?$!tX'<Q=AO3!sU&;VQ!+2L2!+1L&!+1y+!sA+!+2y&!+3L'!+3t+!sJ+!+4Y&!+5-'!+5q+!+6N&!+6x'!+7S'!+7~+!sn+!+8k&!+9@'!+:S&!+35,!+;P'z!sA4!+=M%Q:r!#:t&O3!s$USAIf0O4Q!w0+<Q=AQAIO4SAJeQAJg0417SA!'8;$=!+mf%?Q3{O2SALQ!5P_$G!sD2!5&I%]Q1RO3O2SAMQ1eO3SAN!sR<f!sR+OQ1lO3SAP!sR<p!sR+QQ1uO3SAR!sR<s!sR+SQ20O3SAT!sR;23!sR+UQ28O3SAV!sR<:!sR+WQ2;O3SAX!sR<=!sR+YQ1Tp+069O1O3SAZQ5lO2SA[O2SA\O2SA]O2SA^O2SA_O2SA`O2p+063QAKQANQA`p+062!s4$PQA_p+061!s4$RQA^p+060!s4$TQA]p+05o!s4$VQA\p+05n!s4$XQA[p+05m!s4$ZQ!+~l$lQ1R!&;s$!s$,!uF,ALQ1TQ!'ds'?!'dse<!'ds;<!'ds-9Q!'dsGAaQ:iO2O1!zL/AM!u+&AaQ:p!sD4O!sD-w!sD4Q!sD-n!sD4S!sD-jQ;5!+F`$Ab!sO4U!sO1P!sO&c!sO4W!sO,;O!sD4Y!sm-!+>u$TO1SAdO1SAe!sT&5!4hK$!s$-SAfeQAfeg041RQAa!x&%3e!-SE$g042`SAgO2SAh!-Xs%AgQ1QQ:iO4Q3eQ!s=0]Q:p!s=6fQ:w!s=6pQ:n!s=6sQAb!s=523QAc!s=6:Q;O!s=6=QAeO4Q3iQAh!y/5SAiO3SAjeQAjQAKQ1GQ4:!%+v$!4='4!s%~!s%Q!2xtHSAk!sKE!s$ASAlO1SAmO2SAn!#Fg$1GQ:=Q2!}v$!s?%oO2SA!,#g$GQ4!5KO$!~1&8!sB$qO2SAr!sG'!#t:0!si%sO2SAt!sH&!#HH%!~W$=!#HH$uQ!''T'=!%mP$AkO1SAvO2SAwO2SAx!sc&!%1|+1!4B14!5Et-!s%~!s%=b!w9E!s$cSAyO2SAzO2SA!5P8/!#6/%!vp&|!#Ku+=O1Q!vh%}O2SA~!s[/p+06:O2SB0!2\o$6:!sQ%B1O2SB2!#:0$B3O2SB4O2SB5O2SB6O2SB7O2SB8O2QAKQ4:QAn!#RN~!#RNvGQ!'pu1lO!+cQ~!+cQ|!w>~!w>up!'wBq6nQ@eO7SB9!#o,Is!%w/+AmO2SB:!#`_&B;O!'eaH!'ww&f1Q@gO2SB<!#|N$!sv%=!#m82!+jQ$:!y}~!y}~!y}+O4QAKQApQB8QAKQ:=QAof5!z;~!z;~!z;T!+q[J:9Q7>Q!yi+!yfP:@Q2CQ:A!y]$!yZ9!+q,'50!y[~!y[~!y[&rQB7QAKQ4|QAq!#9-~!#9-~~!&6J'+04P!#92~!#92~!#92~!#92~!#92i!#r^F!+E\$}O2SB>!$\;5!#9dD8u!~nW!+}@,}!$Zw$Cf1Q8o!~{;|!zN~!zN~!zN0!~~&tQB6!~~$\QAs!~~~!~~~Q4_!$;^/X!#3#~!#3#~!#3#~!#3#~!#3#i!$B,/!#DPVA:O2Q!#DC:\!y:~!y:~!y:1!}k&xQB5!s/$uQAw!yN~!yNy!$83A!'W;,!'UED!'T6D!'SoD!'SPD!'Rnf!'PA,7@!&0d~!&0d,!w2EBQ>DQ>EQ>FQ>GQ!'N1%?f7f!-2n$:!'u'2!s+;!&+sa!'N,W[!'N,/!/QN%N!~<$p+04\p!/3z%6!sT$IO!$7s$!~P~!~Pwp!,pm%AKQA{QB!s/$6SQAz!#=B~!#=Bu!3Fy06A!#}|~!#}|z!%1+~!%1+~!%1+:!#4W8!%7LJ!#Z}/y!'$j'!$+EF@u!#Zd%y!%7H:;!y6~!y6~!}_&~QB!#y0$|QA}!#G{~!#G{}!#iJ'[O!3GC%!s5+p+06G!#H3~!#H3~!#H3~!#H3~!#H3i!$7'/!~>Mv!~>L!#?s$SB?!#Hh/E!#S[&Av!#S[6SB@!+L5$!#pj'!-Bx$!z1~!z1~!z11!~r%B2Q5l!s/$0QB1!~r~!~r~!#tf%X!4,j$+06Xp+06F!~h~!~h~!~h~!~hvQB?Q!|2,!wB$!wI~!wI~!wI/O4!$4k:!#{y%g043nSBA!$4m%@!$4me=!$4m;=!$4m-:!$4mHBBQ:gO2SBC!%i1$B!#u@$!$'e'!#5$$BAQBBQ:hO2SB!48%%BD!sO>|O2SB!'Z,%BEQ8o!sO;}O2SBF!sO&F!sx>~O2SB!%j}%BG!#7u$!sO7;@O2SBH!sO&H!#C^$!sO8TO2SBI!sO&I!sx=AdO2SB!,:w%BJ!sO'!$5J5BKeQBKeg0458QBB!$5E%5:Q1CO2SBLQ3h!%3f%:gQAmO4SBMQ3eQ!s@0h!s@&N!s@4|Q8oO4SBO!s@4}!sZ&P!s@4~QAvO4SBQ!s@3;@QAyO4SBR!s@4T!sZ&S!s@3Ad!s@&TQ3iQBLO1SBU!$5[3BVO2SBWeQBWQ1RQ5leQ5leg046G!{l&A!{lf>!{l<>!{l/;!{lHQBUO2SBXeQBXQAKg047VSBY!$En%!$?b&B!u,f?!u,<?!u,/<!}sJZQ3hg048dSB[Q3~Q;<Q42O4SB\O4SB]Q1GQ!u=-!sU$Q!sP&3!,_}%;6O3SB^!s^&_O4SB`!s^Bx!s^,a!s^&bO4SBc!s^?8!sP&dO4SBe!sP?7!sP&fO4SBg!sP?G!sP&hO4SBi!sP?J!sP&jO4SBk!sP?Q!sP&lO4SBm!v$BlQ1jQ9WO3SBnQ75O4SB!}Y$p!s^D24!,\J$Bq!s^&rO4SBs!$5Z%tO2SBuO2SBvO2SBwO2SBxO2SByO2SBzO2SB{!$5d$!#4X$9T!%NJ&Q1Y!&^&$2L!%Uys!#UC~!#UC[::!#J'H!&Sz%Z!#U;M!vz%1Uf0!-%|%!s8'gQ:A!+OC$B|!#UV42spfU!#[d~!#[d~!#[d~!#[dr!$0p~!yJ$!&t=$!,{BX!,{1':A!}G,!$0xB2!#G,~!#G,~!#Ak+!$pZ$BZ!&k@$B}!4gt&!v'%B}!v',O2eg04:0SB~QBZQ;<O2eQ3~p-0Q8z!#6'%B\O3g04;;SC0!#6L-8v!sG-SC1O4Q!sl%C1O2n01!4?%$20101eQB]eQAKQB`QB{!#62,V!td+9U!${'$!#62~!#62x!#p+8!%d|8!'/l&!'oZ>4Q<o!'oZ14!sO0@zf4Q9r!sJ1!'0'G!s=:!#7ZD<x!%[%'!#tO@!srF!%Of/!7+q&O3SC2!t237@O8SC3O!'o~D!#]@8!'iW<6O6SC4!''j[?tQ!,NJF!sd:<{Q!-IM/=1!#wl^!#wZ1!zK8!~u'f1!'T8$C5O2SC6Q5eQ@l!#5g$SC7!s/%!#3M'f4O2SC8!,Kn&C8f7!s0+9!#<w,f4!%,_%!#x$V!#wn0!#wh-!#we+!#w[-9Uf=p!&|A0O;p!#7V~!#7Vyg04<ESC9Q1t!#>0~!#>0~!#>0Q!$NpJ=`!#>0\B<Q2?QC5!#>$=!$NV'nO3SC!%8F$!#>&~!#>&v2!#>+8oO2SC!&ER&!#<F%C;!#<F+O2e!#=9%B^!#>#6_O3Q!#=z:_O3SC<!#=z+<!#=z5`!#=z$cQBz!#=z,Q!#=z+P!#=z~!#=z~!#6O+!#=nH!s6'2!#=O2!+c>,SC=!s5/!#=W~xQ=u!#<K2!#<F]<{Q6{!#:_3!#:[J!,$h-!#:7-jO2SC>O2SC?Q!#:'-@lf3!#9e-2!#9e8!#9Y/!~I%>!#9%$PfL!~N%!4^O$!#Ov~!#OvvC9Q1k!#8r~!#8r~!#8rzv!#8rc>!#8r9Q!#8b~!#8b~!#8b8xO2SC@!#8b1@!#8b7a!#8b6b!#8b=bO3SCA!#8b+A!#8b5c!#8b$eQByQAKQ9fQ!&5p&S!&'-$2LO2SCB!{G~!{G~!{GT!,aI,!#7\F`!{GW=IQC6!#A38>!#A3/!&Wx$!#^^~!#^^~!#^^~!#^^~!#^^H!#5`J!&9^$!4=@+CD!#5cU@}!}=&E!#5f~!#5f~!#5f4!#5d7lO2SCF!&;@/QCF!#47-G!#5g+;8!#5g6d!#5g=dO3SCH!#5g+H!#5g5e!#5g$gQBx!#GK+1~!t]+1}!#^G~!#^G~!#^G8!#GZ;!#G:'!-3o-!#^W>5!#^3$!-5H<<of5Q9q!-4^5CI!#H%|!%[6$<vQ?j!+Hu+!#H4e?r!#\S^?tQ!-~z]<{Q!-~#F!$Vo,!#][+SCJ!$VN^!#]fF!#JX-2!'4a$2!#JR/=3!-w9&=3!-w/&=3f:O2Q>GQ=:!#]A:SCK!#]JD!,Li&p!#]PN!%41$}f1p!'Zo5O=pB!#K`~!#K`}y!#<~~!#<~~!#<~zD!#K`b!'O&%!#K`~!#K`~!#K`J;5O2SCL!#K`1L!#K`6;7!#<w6f!#<w=fO3SCM!#<w+M!#<w5g!#<w$iQBw!#<w,g!'7k&|O2SCN!tm$SCO!tp,N!#=5~!#=5s5c!uC'!uW&33O2SCP!,wJ+CN!#YA0!#=hW!#<N~!#<N$:2Q7g!#<NA!#9o~!#9o'7k!#9`+!#8|~GQCNf3p!,6q&_p+04op+06D!#8|~!#8|z!%b:$!#9&$33!$cH~!$cH~!$cHO!4daI7hQ!4dHR!4d3$7j!#8v3!$iQ+?O2SC!y2$!#8}~!#8}~!#8}2FO2SCR!#8}1R!#8}7G!#8}6h!#8}=hO3SCS!#8}+S!#8}5i!#8}$kQBvQAKQCPQ2?Q@y!#Nf~!#NfyQ7iQ!4qE,!5cU$!$Y2~!$Y2~!$Y2~!$Y2o!#3Kb!#ZwD!~y&!#Zc0Q!~d~!~d~!~b9AO2SCT!&kP%!~b'T!#Z]+!~b-J!~b7j!~b>jO3SCU!~b,U!~b6k!~b%mQBu!#Da+27!tZ+26!#DKu!zW%!zc&!#ZZ~!#@z-!#{,P3!#Zq23!$9z$3!#z}~!#z}-!#Yz'A<!#Yzr!$8P95O6SCV!#YW^!$96/!#Y5&!#F=P2!-==3!#Xk1!6'h$SCWO2SCXQ!$7J43O2SCY!+84$GQCY!/PI-gf3!$7@>!#Fp52!-=d+4>!%@`/,1SQ26fA!#XL'nO!&B;$!#XB~!#XBy25!#XB~!#XB~!#XByA>!#||cW!#XB~!#XB~!#XBPPO2SCZ!#FC1Z!#FC7Q!#:_6l!#:_=lO3SC[!#:_+[!#:_5m!#:_$pQBtQ!%u4$9!/Ka%!#}#$!5/x&!~m%2?!$^Z%2SC\Q!5qr%4=bSC]!tQ+1l!&1j$75O3SC^!$]G~!$]G~!$]GP!+2Zg!--B+C_!sVA!,/~1!wW%`!/TD2!%4cHhQ1GQC?!xc%f1!xa/!#PX3!#~h%2SC!|#$!#7R~!#7RwAKQC\QC^!zQ~!zQw!zN3!&|V3!$50?tQ6xQC!$+g&!y$;QC\!'/n~!'/n|g04>bSCb!#4/+kQ2d!$2\~!$2\~!$2\\C_!#<UHSCcp!$25+?!#<P4SCdQ!$2$~!$2$~!$2$~!$2$~!$2$w!#8t$=vQ6vO3SCe!$261f!yFKg!#Bx/1gQC>!+$Q$Ch!$/J%i!y\7j!#C1~!#C1}Q8mg04@7SCk!+r]'!1rU$!6s[+!uu%l!+yu+CkQ4cQ2?g04@Q!+yw6!/Be+!#9s~!#9s~!#9sV!-3:%!1rECCl!#9s~!#9s|SCmO4SCnQ!1q['1kQ!1qF,1gQ1kQ;qO2SCoO2O2p+02Nf1g04A3SCp!s[-{Q1<f1O2SC!sT$rQ2CQCqQCoO2SCs!#T=%!s<'!s~%!zD%tO2O2SCuQ<NQCrQCs!sM4!'@;,fO1SCvO2SCwO2Q<PQCrO1!&[c@CqQCq!&[U%!tj%xQCoQCw!'C=9g!'C=Eg!sS&!/M;41g!/M;9Cy!uB$k!+Wa&kO2SCzQ;qQCvQ<ZOBSC{O<O6f0O4QCu!#K<~!#K<x!#8Z5!'WyE!#K4U!$RJ$!'WkI9vQ7>QCe!#Js'!#LW_!%{W$!,_q+C|!tLG!&o%,SC}!#^RH!zL'!|n$=x!'Wj$Cf1Q1gQ=x!|I&~!#R7+f1f2!sI%2Q=!1|4$D!#]q5f0!}`&PO2p,1SfNO3SD!&hw~!&hw{i4D3Hx0pB214D!|{&!1~Y%O8!%F22Q!$FV$1jO2SD!$Fi0!#Uy0!#Un&Q!#Ui-TQD2O1g04AZSD3Q1UQ9W!/8m%!#V$%!#X8$!#Wp0BnO4!#X@4o!#X@=oO3SD4!#X@'D4!#X@5p!#X@$s!%Qo%1GQ64QC!+t1,4!']k$D5!u?52;!#X&,D6!#X&~!#X&~!#X&~!#X&9!&zT+D7QCD!#WBOXQC!6[40AQ!#V~~!#V~~KQD5QD6!#D1~!#D1~!#D1VA<Q6xQ?{!#D1BD5!#D1~!#D1|Q!#Vy,!&}S$!#Vy~!#Vy~!#Vy[D!%dmJD8!#Vy,X!#PC5D9!#Vy~!#Vy~!#Vy~!#Vy~!#Vy~A>!#Vy$D:!#Vy0D!&4tISD<!#Vy3W!#CA$D=!#Vy$D>!y\7?!#Vy~!#Vy~!#PX-25!#PX125!#PX$D@!#PX,Q!#PS'25!#N]$DA!#Od%D@O2SD!#@h%!s<+!so%!vc%C!#Ff$DQ<NQDAQDB!sM3CvO2SDE!#P9$DA!#P9HCxQD@QDE!#P-_CyQ25Q25!',^&5O2SDF!#OU-DG!#OU'DD!#OU~!#OU~!#OU~!#OU%!#|{$!#OUOD:!#OU4!#N7WA@!#N7/A!-<;%DHO2O2Q!#Mw6Q!#Mc~!#Mc|p!#M\N24O2SDIO2QC!74r%!#K361TQDIO1Q!#MG%9!'/8%!#MG>q!#MG6r!#MG=rO3SDJ!#MG+J!#MG5se!%o65O4O4g04B:!s~/!%iR$!t%$O2SDKQB\Q3eQDKQB_!s/'b!s/'d!s/'f!s/'h!s/'j!s/'l!s/'o!s/'rQ3iQDK!',48SDLO4SDMeQDMQ:DQ3fQ3fQA!{S$2SDN!2Mx$DOQDOQ3fQ!s7$p-0f0!sM+p-0f1g04CISD!7I+%Q3hQ1=Q5:!'C[+!%fy$H!%fyeE!%fy;E!%fy-BQ!%fyFf1O2!00[$f!0-v$4E1si4F1kn200113m!6ji$14E14Fi4G1a!s?%4G!s?&3m13opB014GSDQQ3h!vB%Q3h!v=%!0Cq$O4Q2dO4SDR!w\$O!sN7oQ1dO4!'Fn+SDS!sS=iQ9N!s{+T!sN=x!s{4U!sS=lQ1s!s{+V!sN@!uH,W!sN<;5!tK4X!uH?;>!s{+Y!tK@x!sN+Z!tK=F!tK4[!sS=AQ32O4Q2WO4SD\!w=@R!tK+]!sv=P!tK4^!uH?24!s{+!~T%OQD_!}m$OO1SD`O3SDaO3SDbO3SDcO3SDdO3SDeO3SDfO3SDgO3SDhO3SDiO3SDjO3SDkO3SDlO3SDmO3SDng04DTSDo!}[&!,Lh$!0C^%;qp,3FR!2dH&!#Ak$pQCm!#>d~!#>d~!#>dQ!/|aa9wQ!%j4-!#I`F@ZQ6v!-<I/wQ9vO3SDq!$3TK!#>}/!+i]$1O2SDr!#<,%1U!#ez$SDsQB|!#ba'B!-`P$Q1gQDs!sF%tO!+>q<!0m@%!+fb$3SD!'E3$!$>L~!$>Lv:Q!#:=CC!#:=e@!#:=;@!#:=-=!#:=GSDv!%f~$Dw!/xi-O2SDxeQ!s&':DQDOQDQQDSQDmQ!~?+1gQ61!$pK$DyQ1gQ1UQ6CQ61O2!,}f,DzQ9V!#|m'4c!#4c'1SD{p,4FRsd!~t&D{O2SD|!#||~!#||~!#||\!,~<D!$$w-!vy'!#}6~!#}6}D}!0P2$!7Ka%D~!0T#,|Q2@O3SE0O1SE!7sF$!'<E%!,0M$|!yt%2N!sf,E2!-g_,E3!0PH$!sB'4Q5r!#Ia+E!#sU$QE2!sE$!#4?&SE5!0PP$!s\'6Q2!tZ'2SE7!sg$!s7$!sg%?QE2!-gl0E8!0P[$!sg'9QE0!uI&61!-gm-E:!0P[$!sO';!sO,E2p,1S!sP,<!|k$!t{%CQ!0WP%|O2Q!v6'!0W7,|Q9UO!0W+'!t$$=!,3Q0!sc'!v,0=!v,&=!v,0Q!0Vf%!t:$!us/=!us&=!,3Q3!sU+!uC'9U!,3Q1!sH4E=!0VB,Q9U!s:'!ua$!7M\&E>!ud,6@!xs-C!ud%!sN+?!xr/@Q;|!sA,A!uj1?!uj&?!xq2BQ<1!s[,C!up1?!up&?!xe2DQ<5!s[,E!xd-C!xd0FQ<8!sN,G!u|-?Q6!sN-HQ6C!s=&1!/_$N!#6/$!#5{S!#5KD!&ei>!,0u1<b!s/'k!-#%,!s8%!s+%j!-g|$EI!-gB'!,1h9<!0OL3!0OA'!sq+<kO3SEJ!sq5!#74$O3O3SEK!$cb1!%>v<!/Cf'q!-#]1!-$<F!s6%>3!sa=!/D@D!s<%s!si4!s?&r!s?2!$eL/SEL!$eMy7>Q!%vq'SEM!#FBB9!0HTB!1@2'\O1O2SEN!t02OO7O8SEP!$eHC!s=9!,GuVC2!,Gu1SEQ!#jpH!-+<%q!uP-\O2SERQ<|O3Q>6!+-G$!$i-%y!t;&?pO3QENO3SES!tB'8SET!uiZ!w[E!#~IE!-gs+!9qG$EU!#K/GEU!x,0!u?%V!u?[Q!#o-NERQ<w!v~89vO3QEUO3SEW!v~+!v{~!v{KiO2SEX!{P+Y!-0W$8!vL~!vF'!vA46sO3QEXO3SEZ!vA6!$9vV0!#Pv,v!0O9$E[!#QdME[!|>%!sl+=0!su'!|t$?p!u+%>6O3!+T{,SE\O8O8SE]!&zCy!#;F=5r!-&`%Cf7!#?31^QE0!0Ow+E_!#C7&UQ=8!#I6+!#@^'f4!0Ns$!#>G+`!#@C%>HQ2Cf!7il0SEaQ!sy,gf7!0Pr/|f5O2SEbf9O2SEc!#B@'!sv%@0f=!#C?'!sk'f9!sc,6O2SEdf:!#Dl,!#UA%gf!:4o%Ee!tD&!s3$f!#UL'Ef!uQ1!sN$Q@!9rR'O!&SF%!s}%!uB'g!s5/!s+2!#U}'pB!&}BJf0Q2CfU!#BH%h!#C|$fGO2SEifGfNfUp,1SfHfOfVfLfMfSfTfZf[O?SEj!y@$Di4!7Vs%!+5e$4Hi4!7Vs%2!+9f$Ii4!7Vs%2!+7[$Ji4!7Vs%2!+9^$Ki4!7Vs%2!-`m$Li4!7Vs%2!+9V$Mi4!7Vs%2!-bK$Ni4!7Vs%2!z|$4!3@&$!3@lF!#oP$!+90~!+90i!#Xr@Dv!0,38O2SEkeQ!s&'!#W4+TQDlQ!#bM2!0']$!#bM'!#bB~!#bB~!#bB~!#bB?!%Gp%!-<_&9NO2O3SEl!#7rNl!#bX'!#bJZ!#b@'DsQ!&H&$9NO2SEm!#3t+m!#bB$!#b8:Q!#a}~!#a}~!#a};Dw!0#I-O2SEneQ!s&'!{|,UQDk!{|,DyQDzQ9!$]V+!#_Z+D|QD}QD~QE3QE4QE5QE6QE8QE9QE:QE;Q!#W%5!1jK$!#W%,k!#W%,PO!04E'|O2SEo!#W%1!sc&!#T=/o!#T=%o!#;%/!04<&!#W%3o!#T7%o!#W%4k!#V_19P!#W%2!sH3Eo!04,,Q9P!s:'CQE>QE@QEAQEBQECQEDQEEQEFQEGQ!#TR~!#TRt!#R`,!#P2D!#N5D!#KlD!#Iu~!#Iu0=t!#Iu$!#I\6!#D=~!#D=:E^QE`Q!#Bz4jO2Q!#Bf,!#A#rQ!#@E&pB214H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$Np!#?E~!#?E~!#?Ecx!#?E9peQ!s&'!#6G+VQDj!#6G'p,!0hJ&!#?E,s!#?E~!#?E~!$DT>!#>x8!0M4B!#Ns%`!#>8'!+PrR=c!#=o%=b!#=o$!+Pf~!+Pf~!+Pf5!zTBlO2SEq!/m;-O2SEreQ!s&'!zR,WQDi!zR5k!zR~!zR~!zRd!0=,A!${e$!zGTyQ2?QC~!z?~!z?~!z?QEq!#~51EseQ!s&'!z4,XQDh!#E%21~!#E%iy!#E%2!/tj'|Q1}O!/t_'|O2SEt!#E%1y!#E%5t!#E%%t!#E%4y!#E%5t!#E%%t!#E%4y!#D_11}!#E%2!sH3Et!/tG,Q1}!s:'!#E%~!#E%~!#E%~!#E%~!#E%X!/X<&!#E%~!#E%fx!#E%~!#E%~!#E%~!#E%~!#E%<!/6=7O2SEueQ!s&'!#6G+YQDg!#]H3!-aP$!#]H~!#]H~!#]H~!#]HW;>!#]H$v!#]HNv!#]Hu;>O2SEw!#]H+w!#]H~!#]H~!#]H]!-Xj,O2SExeQ!s&'!{|,ZQDf!#FS4y!#FS~!#FS~!#FS`!/FuB!zo%@D!#N#[@!#r,%Q@F!#N#~!#N#~!#N#SEq!-Q&-O2SEyeQ!s&'!zG,[QDe!$Eu0XQ1d!#t|$1UQ6]Q6X!$Er-QCO!#G'2g!#G'&!1i=&!#FZ-!s8%!$9{'XO2Q:B!#FP/!sZ,!#FQ-:B!#FQ$:B!#FQ2!t2-!#FR,!sV%?Q:B!#FR2!sV-!$9a'X!#FS0!sI6:Bp!1hv,!v4$!t[%C!-Kt&!#I8/!-Kt+|QCNO!-Ki'|O2SEz!-Ki4!#I83!1o-%Ez!#I83!t:+!#I8-!1np%EzQ!-Ki6!u@0CNQ!-Ki4!#I80z!-Ki-CN!s:&!$?>%Z!ua26Z!x>-]!ua%!8^~&E{!ua1!sc'!ua0{!ua&{!ua4!t:+!ua/{!ua&{!ua4!sU+!xF+]!ua2!sH4E{Q6Z!xD,]!s:&!#KI~!#KIh!#?U%!2Uw$4EeSE|!-Io3b!-Io+!$>:'bQEI!$>&&!$>j'f!-IT&`!$?o2EJ!$?o+!-JB+!$>g%!$?\'!tJ+?b!$?\3!$?S'!t\$l!tJ=a!sj4!0]%$d!-LA4>0O3!t]9!$@H+!$@EK!0%E's!0#x0!s4/!0&/;!s6%?h!sa24!$@EK!si'>3!tL4!2YM%!s\9?g!0%x4!$@OY!,DXJ>?!$5^26!/|2-\O!,iX$!s8&nO2SE}!$3n+!$96|:1Q!$A'$!#S&~1!$@:0>?!-O<$!$@/&!$?n,!#Tz~!#TzM>?!-RQ'!$=[~!$=[&EY!/D7$!wK~!wK$!zC%!$<b7!t>:!$=q?}!,uo1!#X8&\O8!s$1!#X@h!,L_7!#84C!,L/&f!0O}+f9O2f5!#<K,!$<8$;!/zD%!#<6-!$<%-@s!$9V1b!$:E/!$;#%^Q2Cf:!sl;gf8!-UJ$1gQEdf;!sf57f@!s^4f:!#>d'f7!/@e%!#aZ'!sG$;Q2!94w'Q<FQ1gf9!$;g%!&k|+E~!u71!sN$Q1Uf:!&b]$!$;m<!s+J!#[rM!,Od6f0QEhQEifA!$;p$f@p,1G!$;r%F!$;t-p+06JO!%=l,!#\T~!#\T~!#\T~!#\T-F!#\T8F0eQ!s&'!#L5+\QDd!#SV-!-Oz%Q2WQ7Op,3FRg!$jO%7O!%Qf~!%Qfw!$jLe7o!#5I'!$jLD4W!$jG~!$jG~!#X|~!#X|~!#X|O!-FJB!8=i$!-FJQ@x!#Xq&w!8=W$!-F>~!-F>~!-F>5!#3oAAO2!,}d-O2SF1eQ!s&'!#3j+]QDc!#i@3!,}E$!$Gb~!$Gb~!$Gb~!$GbXRO2O3SF2!#i@MF2!$GbvRO2SF3!#?o'F3!$Gb~!$Gb~!$Gb^R!#aw-F4eQ!s&'!{|,^QDb!$%_227!$%_h!9GR%!#\j+!0c_+|Q26O!0cT'|O2SF5!#\j0!sc'!#\j-F5!#\j$F5!#\j3!t:+!#\j,!sU%?QF5!#\j3!sU+!#\H&26!#\j1!sH4F5!0c<,Q26!s:&!$%_~!$%_~!$%_~!$%_~!$%_Y!,uz&!$%_~!$%_e24O!$%_~!$%_~!$%_~!$%_~!$%_<P!#L196eQ!s&'!#6G+_QDa!#xa3!%ji$!#xa~!#xa~!#xa\!,qKB!%dz$!#xVRAAQ2?QDH!#xN~!#xN~!#xNQ!,a2,O2SF7eQ!s&&SF8!z71`QF8QAF!s8%!,`jBg04FQSF9!#>1&v!%LM&RQDnO3SF:O3SF;eQF;Q74Q5D!%La$F<QF:O2Q1MQF<g04G]SF=Q2Rg04HjQBUQ3i!%W#%Ag!u-$3eQAg!2rx&TO1O1Q3iQA!8+e$!%CL%P!,JW02!,JW3!s5$9?!,HV<!sp:!,KI12!s83!;qA$!s$?!%E$&a!%DE0Q3ig04J3O1O5SF>!uS$!s%^AdO1SF?!t[C!s$'SF@Q75Q3eQ3~!s/giQ3~!,T\5FA!ut$?!wt$Q5F!x7$q!#sF$!s<2!1sh'FB!sD6y!sZ1!sJ7;0!sJF4!tJ7!#O`$!s`;!sn8M!t:FU!#tG$!s<&O!,f@=SFCg04K>SFDQ3ZQAiQBVQ4dQ!%KvaA!%Kv;A!%Kv->Q!%Kv9O2QDLO5O7Q!~%%EdQFEg04LPp,2fxQ2RQF>QF@QFAQFC!u,&DLp+06E!u/`B!u/<B!u//?!u/;SFFQ:I!%N$$Q3!4+T%6CQ3\g04MaQ:mQ3aO1SF!t'$!#3c%T!#3q+mQ3t!s4,i!sK-V!#4>/W!s40a!s40b!s40c!s4,w!s=,:P!s=+;M!s='jQ;UQAeO2SFH!sC'0!sZ-!tv-OQ:U!s40!tm0:!tm0:X!s40Y!s40Z!s40[!s4,p!s/&Ac!sF-^!sF+Ab!tp'O!sF'n!sA'e!sX-c!t-0d!s40e!s40fO!#8+,!s$aSFIQ3eg04O0SFJg04P<SFK!2}9+FH!,b]$FJQ!s=%1jQ2dQ;0!,b]$FJ!%@Y%FLQF?Q!+TW$!+VL'!+V;'!+V&'!+Uq'!+U`'!+UO'!+U>'BTQ!+UG12!<Af&Al!#7>$M!tc%!sJ0!#SJ%!sB8U!s=9V!s=9W!s=9a!s=9b!s=9c!s=9d!s=8:P!s=9Q!s=9R!s=9S!s=9T!s=9!v29:!v29:!v29:X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9!xQ9:!xQ9:!xQ9:!xQ:e!s=9f!s=%!+]W4!s$c!t8$[Q;<!s/&B^!s/'a!sA'8!s/'7!s/'G!s/'J!s/'Q!s\'n!s/'qQ3iQB[!~W'N!tG7!%wz$B[O2SFOQ!+Vr$!st%;8!u{%!s=0J!s=9G!s=9<!s=97!s=&iQFO!#5o-QFN!ta&DOQAgO2SFPQ3h!s4%QD_Q;U!st&!s=/^!344+!sB4]Q;M!s=6\!sY>[!sB>ZQ;A!s=6YQ;4!s=6X!sp>V!#7?%!s=2U!sY>TQ:y!s=6S!sY>RQ:q!w/&P!#9x?9SFQQAI!#Lj%74Q3fg04QHSFRQ5D!-'8$2SFSQ3hQ!s9,Q!s[$O4SFT!#Lp%Sg04RW!#B%+75!#B+%!#D94FF!#Bo%SFUQ!-+D&8QFTO3dQ76g04S^SFVQ16f0O1Q16f1O!5}X$MQ16f2O1f1!3tt$MQ1CQ8{f3f2O2!s/%!2=~$F!6Q?%!sI,!/-,$!s/$0O2!sc&6f3O1!sA$!#\M%SFXQFW!sB&4O1!t$$!sB&g04T<!5RX%3f0n20!&&1&12!s-%0i4P2b2pB014Pi4Q2b1!s2$QpB013oSFYQ!uM4FXpB114P!s+$QpB1!sO$Zf0Q1<Q3[Q1TQ3ZO1SF[!-ho&Z!w8%!uM$!sK%!uO$Q1<QF[O2O3d!2L9%9f6!<\>$f2Q7HQF<QF:!s+$!#RH&!%mh$F!%mheC!s6'!#Fg3!s@,+06@Q!%mhGF\!-ED'6f1QF=!ym7UO7f0O6O!;zV,1Gg04T`SF]QF\g04UkQFQO1SF^!3{;&3}Q!&0_$40f0g04W5g04XCQAig04YQO2QF^O2O2Q4!y\$!#bh$!<7+$f!{n$`!-/\%!4qW5!tM%ZZSFa!&/d%DQF\QFQO4!3}C:!4u8%6!4u8&!s@%f0Q!-%~$!u;$[d!u;&bO!&X{$\lSFcQF\!s_$g04^9!sG&dO!4'l$O!2Rw%!v_$!5SL/1GQF]!xe&G!xefD!xe<D!xe/A!xeJeQ!wp0!wE+!w<+I!w<8Q!w7+EQFe!w7@!8#<%6E!w7:eQ!w,%QFcQFe!sy&!vv9Q!4&}W!4q|%6!4q|$SFf!4'$/e!9\|0YQ1XO4Q3jO3SFg!uw%!4'DTX!4'D0!,Iy&!4rC06!4rC$6!4rC,!77kAXf1O8SFh!sQ$!4'i1!4rhD6E!t<%!4'iQL!}<%i!xr1O2!s$7!wm$!4'l8!{q2I!{qfF!{q<F!{q/C!{qJj!{qCK!{qBGQFj!{q@!6?w%6G!{q:j!{q/j!sy&!{q3!ve0J!vefG!ve<G!ve/D!veJkQF^f1!ve51N!#>i$Q!ya3!vb0HQFk!vb5Ff!vK+1!vK'k!vK/k!sb&!vK1!#36X!4ut%6!4ut$SFl!#36-!~r%M!~re!4uw%6!4uw06!4uw$6!4uw,!~M9!4uwD6I!so%!~MRP!~M%m!~Mb!z`+L!z`fI!z`<I!z`/F!z`HQF^f3!z]86!0>R$!u}$O!~JBK!uU&M!uUfJ!uU<J!uU/G!}7Jn!#42?M!{D&K!#4204!|e'n!|e/n!sP%!|e3!vY57!~8%m!vP>L!vP&N!vPfK!vP<K!vP/H!vPJo!#3x5l!v9+5!v9'o!v9/o!uJ%!v90!#3vX!4{2%6!4{2$SFp!#3v4Q!#3vd!4{5%6!4{506!4{5$6L!#3vB!4{5D6M!so%!#3vQ!4{5f!zK29!}~-R!}~BO!zT&Q!zTfN!zT<N!zT/K!zTJq!}~@Q!yL&O!}~18!zk'q!zk/q!sP%!zk1!u}/P!u}&R!u}fO!u}<O!u}/L!u}Jr!}S6p!uf+9!uf'r!uf/r!uJ%!uf-!}QY!4~Y%6!4~Y$SFs!}Q5U!}Qe!4~\%6!4~\06!4~\$6PO2SFt!}TA!4~_D6Q!sr%!}TR!4~_f!y{+R!y{&T!y{fQ!y{<Q!y{/N!#>QI!|w>U!xr&S!|w1<Q!-]O-U!uIfR!uI<R!uI/O!|FJu!{w/u!u8%!{w0!|_/s!uN+=Q1T!#{$%vg04_BSFwQFw!w~%1lg04`JSFxQ!2_p'S!$q:%2;Q!s=%!zk$!t5'SFy!&mb'!t@?!vh+V!vhfS!vh<S!vh/P!vhJzQFG!vh+z!v$%FL!vh9!yO-!;{W%6U!yO1>QFvQ!vr+UQ1lQ!vm/T!vm3!~n+!;{,$6!;{,$!tK'!}P%ef0O1QFyQFYQ!#cO'bQFv!#cG&a!#cG2b!#cG+v!#cG/!#<5&O!sM$a!=3L&<!sj$dO3QFvO3Q7HQ1=QFvQ1=!uu;Y!uu&W!#6:%{!ux+@f0!uw,W!uw3V!#it$|O3SF}!u}6V!u}%SO2SF~O2SG0O3SG!9,0$O4i4R1bpB014Rf1Q3bf0O6!tp;!8:0%6V!wg1?!vY$!tn'V!tn3U!wg<!89^$6R!wg0g04aGSG2!#9tU!83t%6!83t4!#9q$[!#9qd!83t%6!83t06!83t$6VO2SG3!#9q@X!#9qDW!sr%!#9qQ!83waf@QG2!w2M!<%q%6Y!xz1BQ!=#<'!wC2Z!wCe!<&&%6!<&&06!<&&$6UO2SG4!wCA!<&,D6V!sr%!wC-!#GN'BQ3sO2Q3u!-m$-!s>%wO2Q3y!s>5!<{N&!wy01NfD!#HA,!<&iYQG1!wx,!wo=!$6P&X!wo1A!}k0X!}k3!:Aa$G5!}n8!5;W$6TO2SG6O2SG7O3SG8!xd7Y!xdYQG8!xe,W!tb/QG6!#f{JQG8!8LZ$!xt,QG8!xR$!tb&!68`8QG8O!68^/QG8O!6D$+!4{40QG8!&{o%L!sV/!y[$!vC%!y`%q!sX0!y>1A!yn$SG9!yq5A!yq$SG:!yt5A!yt=C!yt-!5>{Q!x|%AK!#?c0!#:&,Q3bQG!~@8X!s'$O3SG;!x`S!tD%G!~J-V!#:|/G<QF~O2O<SG=!xiI1O8SG>!xl3!#3/%!xlA!6>L1QG1!xl%SG?!xo81O4SG@!xr4!|2%p+06SO5SGA!xu41O3SGB!xB0@!xx&C!xx$SGD!sD3!x{$E!x{$SGF!sD3{O2SGG!=0G$GH!y+3B!y+-[!y+5SGIO2SGJO2SGKO2SGLO2SGMO2SGNO2SGOO2SGPO2SGQO2SGRO2f0QAKQG;QGRg04aa!xv'!,_q$G=QGQg04c3!xL%F}Q!x5$Q25g04d]!yI+W!x^2!31,$6RQCzO7QDFO7!su$>QGPg04fGSG!:V]C!x>+!:i{2QF}Q25QG0Q!sk^!u'$Q1kQF|p+06Q!$Z{~!$Z{uCcQCd!,$P-5EO3SGTp!$YC~!$YCyQ9aeQ7HQ5:Q2d!s+$?Q!'fy$!42,&SGU!+5f%013oSGV!wt~!wtxgQCj!,GS-!wt%!wD$!wt~!wty2?QCo!'F=$GXeQ4dQ1@QF|O2g04gfSGY!#LE1O6Q1!'<?&1kf0O2!/D&$!xQ'!sh&G5O2!sU$2O2Q7sQ5:!t%'!#@a,X!sH%Q5:!sw,2O2SGZ!'d%$GU!#;L&3of0Q2dQ!t]/X!t]'!sa'1!tZ%1Q!'oD$!'Ec%!ss'CoO2SG[!#>q$!s;+!'nn$G\Q<NQGZQG[!sA,!'nR%GZ!'E?Af2f!6^N$!0CO$G]!'nO%!'lp,G!3IU%!$nH/!$fM2!%K2$C=f2Q6dO4SG^!%JxC!$~nU!$~h%2!1\<$G_Q!2@q-!saA?pQ7>!sg&G_Q6v!0,r/!$re&!0D<9{!4/jn:2!u,Z:2Q<|!u,/CVO7O7SG`!$s{L!$s]8!zC$C>!{w,Ch!{B%Kf3!1\o$Q2?!$>N%!zc$@\O2O2!4%-$SGa!#>6,!$sT,!%@o,!sj'!7;J'!4&2$Cf5Q4!=b5$!sH,H!sH4J!sH2M!sH4Q!sH2T!sH4Y!sH1!#]N&!sH-^!sj2!7<+&!sI-i!~p%!sr$!s$'!sU&50!sN,@`O2!'o;%5f2O5SGbp!#6]'!'F`&pB213Ig04i<SGcQ!$4w1!1\n%4!s>2p!$rr$!s>4!7tl1!sC3H!sC?!7[X/!sC3!7?T,!sC4!#a2'4]!s`6!7?c-!$77$!s$1f1O2SGdeQGcQ5M!s4%ee!zh$Ii4S2x0pB014SO!,Dn~!,DnuQD8QD9Q!#A6~!#A6}64!#A6625!#A6,f!#A6/g!wd~!wdx<QD?Q!#@~~!#@~~?QD!;Lh$SGh!#@~&G0O2!#?B%F~!#@r025!#@r/!x5$!s\'7!#@r?G!$,@$!#@k'25!#>^$i!#@k%!1:b%!#@k2!s]$6!sZ,!#9#'!'_P$!#@d&!sl&D@O2SG!1NR%!s;+!'_1$GkQ<NQGiQGj!sA,!'^}%Gi!#@dFG]!'^{%!']u,Gk!#@ZE!#@J~:2!/sB$Gl!#@JZl!#@J9!#>DjW!yI,D=!w{$!#=vBQ!#:}<QGdeQ!#7}'!#7w'AKQG?QGOQ@OQ@TQ!2@8ea!2@3,a!%=7$2@!/'p$Gm!2@%BaQ4}!0P8&!sX$n!2?r~!2?r~!2?r^!//8'!%U6;Gm!%U%~!%U%|!2?r+a!2?m'4}!2<'$Go!y4:!y'$Gn!2?V%!2?K~!2?K~!2?KZB>Q7>Q!2?@DGo!y%~!y%~O4SGpO@Q@PQ!2>`+a!2>['GqO2!#4Efb!#4E,b!#4E'8oO2SGr!#4EBbQ8oQ8s!#4:~!#4:~!#4:^8!;FTCGr!#4:~!#4:~!#4:&b!#4:'8o!#4:%s!y%:!xx&!#4:~!#4:~!#4:a!7E8$!#4:Es!#4:~!#4:~SGtO@SGu!#4=0b!#4=+vO2SGw!#4@c!%+{%!#Ad+!s7+!zG%!%l+'}O2SGx!2TBK!#;s&!2T7~!2T7~!2T7^!#AmEx!#4Y~!#4Y~Q!#;j'SQ!#;Yg!z-'b!z?3b!z?1!#;h$y!z?M!#;r~!#;r~!#;r_!z?%!#;rEy!z?~!z?~O4QGt!z?,v!z?fa!z:-a!z5+4}!z0&z!#J'A!y~~!y~~!y~c!#J'$!y~Fz!y~~!y~~!y~-Gq!y~$g04jJSG{!$+G]wp+06]!$:g2!'Y7$G|O3Q25!$:g2\!$:g$YO2SG}O2SG~p+06[!#iv~!#ivz!$+>/KO3SH!&+;~!&+;|!#j-/!#ic~!#ic|!$'s/!wQ$!0NL~!0NL|!#ih,~O2SH!#ik&!|9$H3O6!#nw/!0^+$GfQ50O2SH4!<o-'25O2SH5!#i4&!x@r!1H6~!1H6D!$&w;@zf1Q<oO4SH6!#iSC!2jFa9v!2j>$H7!'dc$!1G`-SH8!soA!2H^$H!3I9'H9O7SH:!$'$C!%lWD!sz-;!sVA9vQ!+dV-!&+6J!s+$K!wP,!z@%Dtf!z?$<Q!2H}$DsO2SH=O2SH>!sI'=!2_}$3O2SH?O2SH@Q2?f2QCW!#pt$!#kC63K!+0S/1SfWO4SH!/VB~!/VBy!1HN<!v>'!2^v$SHBQH5O2eQH2Q!~N$!#=6]!#=3%kQG|!#<R~!#<RzCcQCdQ!#<B~!#<B}!$AZ/!$A7~!$A7|Q!#<2~!#<2~!$@t'G|O2SHC!$?;/!#Es$HD!#<98U!}<&E!=+A+kO2SHF!#<9~!#<9~!#<9R!#<%D!#:Ga!'A0$!#:G,G!#:GF=v!#:Ga!#:#'ChQ!#9v$H!#9v%>!#9v>Q!#9c~!#9c~!#9c?Co!{M&IQHFO2eQHCQHDO6!$Iz$COCi4T3A5!'ll$Ti4U3A1!s3%Ui4V3A1!'m?$Vi4W3A!4xc$4Wi4X3A!4y&$4Xi4Y3A!6/f$4YQAKQG@QGNQAK!6Kz$QG1!6WI6!s=$!6R-'SHJ!s=-!6R/'SHKO2!$&3%GuQGw!}';!&7|5!#Dg8!s+&r!4M+/!#Dy$!#Dv~!#Dv%6sO3SHL!s-&MQ6xQ!6@B+HN!$0?I:5O3SHO!|j$L!sd+PO!,lOD!u8V!tt%!3df+HQ!ttG?p!3p8$HR!tt2SO!,nEZC4!#3CF!<Ti+HT!t9F!sw?:4Q!<EM/HU!u0Z!t4@!+&{$!xt-V!wVB!xf$!1FR+HW!vp\!tfF!xf-X!tfBR!tf2Y!xX]|!-Ot1!sM9HU!sg>!sZ;T!s@<X!s@<Y!s@<V!s@<W!w;<!}:9HSQHQO7!sE<PQHNO7!s$4!&pnc!&G==!3-Y-!=?|$HZf0O2!-tQ&!3jc$]O2QHZ!$AS$!sW-!%cr$H[f1!sW,@3QH!31l$1Gf6Q2?f3!56@%Q2CQ1Xf!81f%>!;ug&7!1N/+!s@5<!s@02?f6f7O2f;!s6&!sw$7!sC+7!-Ry&2?f8!2G3'@!+,,,9!33B$H\!s|$!sD$^!sD,:!6OZ$H]!sD+!ud%H\!3lr$7O2SH^!v7'QH^!s8%_!33{+2?QH]Q!sJ'H_f:O!$s+7!#@'%!s+G!&K2;!,z{-8Q!6N;%0O!9U++p!$pV&p,1Kf5f6p!30O&S!,{=+!/Ci$!-B`%i4!<Z0%!57m$4Zi4!<Z0%!57l$4[i4!<Z0%!57k$4\i4!<Z0%!57j$4]!w_+p!32j$H`Q1GQ45!vm$!s+$4:!s+$>!s+$\!s+$_!w3,4=!=EN&Q@`p,1S!vz-4^!sB-!u^+O2O2SH!6~L$2SHbO2SHc!w2'SHdeSHeQHdg04kiSHf!#i\%Z!#i\2Y!#Jg$gO3SHhQ1jQ9V!#ie+G3O2SHiQHf!sb&!sE$1kQHgf\!$2[c6xQ=t!#6S%!#ng;!+xQ%j!&mz+SHj!tIa!#=^$=t!+eT+!4eK'2Q2IO1O1SHkO2SHl!tlF1g!<Fy%2QHk!tt/m!#CX@!#4E+!&L^>!#;<Pn!s@<{!#9G;!#87;7@QC4!#75&SH!-:b,!,ikI!#6}%B!08T=Gf1!5EK$1Gf3Q1GQ=H!$bH$!{'%o!,jJ7!~_%!~q$!07Z+HcQ55Q45QH!|M$f5O6SHp!~?'^6!}u%!}c$^i4_!s6%!#IP$_i4`!s6%!+8{$`i4a!s6%!+8z$aSHq!#XT0!#R}9!#R;,!u`/!xU~!xUfC4!s@;@eQ<~!#=$+SH!1V'+!,i>J!xq6B013}!v=6!xz4f4Q1GQ@gf!7`9,SHsQ!,io6!y%5!s+$}f0QHbQ4:!y21!uC$!-R%$D!y$%!xv%!xl%!xb%i4b!xr%!+>]$bi4c!s6%!#P%$c!#Z>,HgO2SHu!#Z>/!#6U%vO6SHw!#ZA2HE!s+$F!#ZM+!/am,9T!,1e$Hx!#ZS%y!#<,&!#ZW$!#3ZD!s%5Q!#Xw]!ygn<~!s@;9x!s@<!{9<9}!s@;:!&si<!#EZ99QH8O7!3Vk%!s$/SHz!#[nBHG!s@;?o!s@<q!#:AF!#Si1:4O3SH{!+0f$6vO3SH|!#\D27!#\HP!}\BB!1^Y,B014?!s+$@i4d5__p!<Ih$4d!z:K!~6/f5!#GP$1Gf7!+Nc$1Gf9!#AF%H=QH<O2!#Du4SH}!sF$HQ5Kf<Q5Kf=!#<q&!#Hi$!3Pu$H~!+23$!|V$I0!#^[%O!#^_=!#3L@!s+$!3Ox5!s+$d!0&$$Ct!}{%HFQHaQ4_Q4\Q4>!#4%1!#ra,5O>!#4/@!u_$I!#3//Co!t2&!~q&eQHuQHvO6O;QHjQ!#?X~!#>=,!,Q/Jp!#>=CHo!,QG7!wM5Q!#=`&!vK;SI1!$+&0!#=8~!#=8,!#;Y,!,MvJp!#;YLHsQ!,N%6!ze;Q!#:rB!s+$bp!#:^%!$'&'HiO2SI!$'&'3O2SI3O6SI4!#:W34!s+$5!#:W&f!#:W'Hx!$'4$I5!#:L~!#:LD!#7UE;!#7Ut!#7-$!$#m-!#7-~!#7-'p!#6}O!#6:%@!#6:0I0!$$J%!#5u~?QDC!#4i%5!#5unB!zM0D!/|m%!zB'eQI2QI3O6O;i4e3SAP!sa$e!s+$W!s+$YQAKQHJQHK!#kQ/HeQHdQHfQHhQ9WQ9YQ25Q!#Rf,!s:%!#Rf$X!#Rff!->$D!#Rf$9!'Ab,SI6!#RffC!+>P+!#RNJ9W!#RN5I7QHqQ!#FkGX!#Fk+!4}0$SI8!#Fk$I9!#3E~!#3Eg!#Ct~1CQH{Q!-J3$vO3SI:!#Cf~!#Cf;!#3^W!#Br7H~!,zI$!xS%;!#Bh~!#Bh/X!#Bh~!#Bh%XO2Q!zn'!#Bh-I6QI7QI1Q!#<-G!{r&I8!#<-%<!#<-~!#<-~!#<-^!{N%!#<-~!#<-|;!#<-~!#<-/X!#<-~!#<-%!{;$<!#<-3p!#<#4!#;v:57Q9[!#;v1!s:%!#;v$W!#;vf!#f0$57O2SI!2[~C6F!#:C+>!#;yfI=!#;yS57!#;y6?!#;yKZ!#;y+!4z'%I!7R#%IA!#;y~!#;y~!#;ymI=!#;y'B!#;y~!#;y~!#;y+57!#;y'C!#;y~!#;y/Z!#;y~!#;y%ZO2Q!zn'!#;y/>QI?!#;yK!{r&I!=o3%ID!#;y~!#;y~!#;y_B!#;y~!#;y~QIC!#;y~!#;y/Z!#;y~!#;y%!{;$D!#;yESIEO4O4QG@eQAKQGAQGM!$>J0!7cZ1!s:$!7cX+!#<`:1fQ9]!#<`1!s:%!#<`$S!#<`g!-UeC6T!#:w+F!#<Uf6v!#<US!6|:%!#<U1G!#<UK\!#<U+\!#7$%H!#<U%I!#<U~!#<U~!#<Um!wU%vO3SIJ!#<U~!#<U~!#<U+!y@$!xS%K!#<U~!#<U/\!#<U~!#<U%\O2Q!zn'!#<U/FQIG!#<UK!{r&IH!#<U%L!#<U~!#<U~!#<U_J!#<U~!#<U~QIK!#<U~!#<U/\!#<U~!#<U%!{;$LO!#QP]1sQ9_!#;n2!s:$!#;n$R!#;nf<w!$:0Is!#:@-M!#;vf<w!#;vTs!#;v6N!#;vK!$C]+9^!#6I%O!#;v%P!#;v~!#;v~!#;vm<w!#;v'Q!#;v~!#;v~!#;v,s!#;v'R!#;v~!#;v/^!#;v~!#;v%^O2Q!zn'!#;v/MQIN!#;vK!{r&IO!#;v%S!#;v~!#;v~!#;v_Q!#;v~!#;v~QIR!#;v~!#;v/^!#;v~!#;v%!{;$S!#;vEO4QGA!#QH$BQGLQIEQGB!s6%DQGKg04mPSITQ1=QGC!&`O/Y!&`OeV!&`O;V!&`O-SQ!&`OGIUg04mnSIVQFIQ3s!uu$1Q1TQ3tO1SIWf<Q3sO!2X7$=QIW!%t2$M!uS&IW!&^/'IWQ1=!s@%f0Q3u!'A$$4R!&_^-IWQ3u!&_^&tO!&_^0IW!&_^'3u!&_^0G9f0O!$mF$A!w-$FQGJQ!w%&E!w%&IUQ!u<&w!u<&3yf<Q3w!u4+3yO2SIXO6QGF!u+&3y!u+0y!u++IXQG:!tD2HQGI!s^&!&H%$Y!&NV%!sh,1Z!sh'p+06MQGGf8Q3{Q74!'C,$Q3{Q4!%xi%O6!&I,$f:f1g04o8f1Q4!s%$76f0O5O2i4f2Hr!sv$f!~@$0O4!s$=i4g3Hms!u#$g!vX%i4h4__rc!s:$h!so$gi4i4Hinv!s4$i!>3L&1!>3L$10!>3L'!t?$9i4j3Hf!tR%j!sSEk2HR!sR$k!sRC!s+$3!>4s1!sL$13F000i4l1!},%li4m5Hacc!uQ%mi4n4Hac!uK%ni4o4Hsok!s4$oi4p3Hf!$6q$pi4q3Hv!s3%qi4r5Hpin!sk%ri4s4Hsc!$QG$si4t4Hsc!$Qe$ti4u3GA7!s3$ui4v3HB!sN%vi4w3HB!sM%!?J4X6!:w'%6!:w'96!:w'd6!:w'%6!:w'0!2j=%6!:w'B6!:w'D68!so%!&c=Q!:w'cei4x3F!=lH$4xi4y2F!4s'$y!z+?!{o%z3F!=k[$4zi4{3F!=q>$4{!{:E|3F!#<'%|!t5E}3X!tn&}i4~2X!t4%~!s_D503X!tn%50i513X!tn%51!tnD523X!tn%52!t5E34Q1!=sM$53i544Q1!=r;$54!sb+0!t7;53_!=mY$55!}n7!sS163_!=mz$56!sSE73_!=n<$57!ufE83_!=n]$58!sSE93_!=nw$59!tUE:3_!=o@$5:!sSE;3_!=oZ$5;!tUE<3_H!wj%<!t$C!s+$7!x8E=4H17!w$%=i5>5HSPL!u`%>!t1+0!t1G!sL7!t1%?3C!,qd$5?i5@3C6!s3%@i5A3C!%'n$5A!s+%i5B3MZm!s3$Bi5C2T!sE%C!vm%i5D2A!t{%D!tlCi5E2A!x|%E!u@G!wF,!sL@!w?R!xg=F2A!xf%F!sREG2A!xe%G!sR?2!tr':i5H3SST!s3$H!t,EI3SPB!sS$I!uTG!vH-1!vH~!vH+J3SSS!sy$J!sSEK3RT!yD%K!vJH9i5L2MP!s2$L!t,EM2M!tY%M!uzH:!vn~!vn\N3Hsc!sy$N!sS'!~~=O2H!vm%Oi5P3HGR!s3$Pi5Q2MF!s2$Q!t@ER3H!?;A$5R!sSES3HRD!sS$S!sSET3HR!tn%T!sSC!sF+!~=?8!sLH!srI:!sLH!xk~!xk1!x>%U3HS!#8-$Ui5V3HRZ!s3$V!tzCi5W2H!#3'$W!yL+!#8A;X3ChcpB215X!s+/i5Y2SG!s2$Y!s+%i5Z3WG1!s3$!tX%;!uf%!uF2!td<[2W!yp%[!w4HY!sLC!v`E\2D!#:L$\i5]4Wlbs!s4$]i5^3HHI!s3$^i5_3Hfl!s3$_i5`3HFK!s3$`i5a3HKF!s3$ai5b3HIN!ti$bi5c4HOU!#7]$c!uqEd5Hstrm!sU$d!|9Ee3H!#84%e!sSEf3HH!};%f!sSEg3HPV!sS$g!sSEh2HW!sR$h!sREi2H!#6l$i!sREj3Hsp!sS$j!x2Ek2S!#5X$ki5l2Sn!s2$l!w9Em2Bx!sR$m!sREn3Rh!t3%n!zYHX!uZEo2R!sx%o!sREp2C!sR%p!sREq2R!uy%q!sREr2C!sR%r!sREs3Rxl!sS$s!sSEt3C!sS&t!sSEu2Re!sR$u!sREv2C!sR%v!sREw3Cos!sS$w!sSEx3Rt!}5%x!sSEy3C!sS&y!sSEz2Rt!sR$z!sRE{2C!sR%{!sRE|2G!#Ow$|!sRE}2G!#Ew$}!sRE~2G!s2$5~!sR?!}2$602!#L2$60i612H!zc$61i623Hgz!s3$2i633Hpb!s3$3i642H!~8$64i652EG!s2$5i663P!>Bi$66i673P!>BX$67i683P!>B:$68i693P!#SS$69i6:3P!>C8$6:i6;2P!v,$6;i6<3P!>B\$6<i6=2P!se%=i6>3HX!s?%>i6?3HX!u4%?i6@4HFR3!s4$@i6A3HAF!s3$Ai6B3HDI!s3$Bi6C1!u[%Ci6D3lf!wt$6Di6E5regs!su%Ei6F1Y!s1$!sk$3ni6G2m!tG%Gi6H4reg!zX$6Ho").
Qed.

(* a nonzero loaded int stays nonzero once sign-extended (the beqz on lw) *)
Lemma szwrap32_nzF : forall x, 0 <= x < 2 ^ 32 -> x <> 0 -> szwrap 32 x mod 2 ^ 64 <> 0.
Proof using G S ds p. ltac2:(KReplay.run1z (kr_t_DGzA_D ()) [] "##^ap%1p%2p'2g005TS10g00:CS11g00I\S12g00J8S13f0O2g00MaS14f0g00G_S15g00CaS16g001_S17g002DS18O1O1S19Q16Q17!s%1!sB&:O1S1;!s2%<O1S1=O2S1>O2O2g01\AS1?g00A]S1@Q10f1Q13O3O1g03XLS1Ag00FHS1Bg00RZS1Cg00FeS1Df2Q15Q!tH$g001:S1EQ!s%,!tJ&F!s,%GO1S1HO2S1IO2S1JQ1>O2Q1IO!sj,!u$$!tm$KO1S1LO2S1MO2Q1?Q!tf$Q1M!tg$S1NO1!s9'BQ1CQ1Df3!sr&!s|'S1OQ1Dg016SS1PQ1Mg00GBS1QQ1OQ1MO2O2!s`$!s3'O3pB1000g03XmS1R!s@'Q14Q13!s1$S1SQ11Q12!s7$C!tJ,4!tJ4T!sW&U!sg&U!t4&!t2+YTS1VQ!sN&!sI$!uR$2!t/$!s4%!t/-5!t/4W!t/&XO2!t_$X!sd$!t/-Z;S1YQ!sN&Q1N!vN'Q!s|,6!s|4Z!sT&3!v+-ZaS1[Q!sA+!so+!tm-7!so4\!sT&\!so'!tG$!s<'!sd18!sd2!sK,AQ1Df9!sE/!xx+>!xx&]!xx,Df:!tL&^Q1DQ1P!sL$QQ1^!sc$O!x^%!s3'!tg,R!s;'!xY'>O2S1_!xY1Df;!t'&`!sG&a!sW&a!sw&!su'VQ!sI&!sD$>!xD0>!sr&<!sr&b!sr&cO!x4%c!x40Q1YQ!sI&Q1]!x/-Df=!sg&d!sD&!ww+Q1[Q!s<+]!wr-Df>!sZ&e!sD&e!wb0!s<'!sT'?!w=/0g01nPS1fg010JS1gp,1pO1!}p-!~N,hO2S1i!uG&3Q!sR'!s7,iO2S1j!s4'Q!sH+!s@$!ur'!z='1oAS1k!t4$h!wh,9O2S1l!si'!s?-i!sf1!sH'!sV$mg01oiS1ng020ES1o!s|%f1O3pB0000i202HapB0120Q1mQ1nQ1j!su+!s;$!tX%=O2Q!tM,!s4$_!tE1!sc%!t0%=!t0,!t&12!z+'!t21fp,1SQ!va,p,1SO2Q!vQ-!sG+!ud3fg01<KS1p!vp-!s\'p!wN,!wC/p!wC<Q1f!}[$D!sK-Pg01=^p,2dsO1!xg$:O1!|j%6!xp%2S1q!tF0q!t@3q!t:A!x|+!#:l1FO1!s$+!t=0r!t=0r!t=3r!t=?!vh%!t82E!s+1E!s2'!{G&s!tW-1!tc;t!tc0t!tc3t!tc8!yt%H!yt0!s4$!{C%I!sV3!y|/H!y|AI!y|3!t:%L!t:0!s4$S!t2=L!t2AM!{07G!{01GO!{03G!wfBG!wf4s!w;;u!w;0u!w;3u!t88!s%0g00i!~~$iS1vg04EeS1wg03>3S1x!sF$3`XS1y!s1%aA!s-&b!tQ+zg03>\S1{!ss%U]S1|Q!s%-g00V<S1}!u7'S1~O1S20O2S21O3Q!t4$Q!t/$Q1zQ!sn$Q1~O2S22!sE,!s<%|Q!sn$2S23!sX4}O2S24O3!s$%Q1w!sa320!v\%!s<$21!s/'2Q2!sZ&g03=G!s='3Q24!s9$?EO2O2O2g00kNQ1vO1O3g01\Z!s2$g03@1S25!sZ$!s+,g021US26Q10f4O2f5g02AHS27Q10O1O4f5Q!sC%2O2O4f1!sb/!s@&5O2f5Q!sX53O2O4O4g0223!sB$g022QS28g0235S29!s;'3`S2:g024?S2;Q2;g024_S2<Q28Q!sL&Q2:Q!sB$Q2<g03b@S2=!sB926kS2>!sB:7OS2?!ul%:jS2@!s1%9@S2A!wB$9O2S2Bg000\S2CQ1<O1O3S2Dg03bdS2EQ!sN&3O2S2F!uR$:JS2GO7O6g02;MS2HQ2;O1Q!tQ9Q!tL'8:S2I!s1&]S2J!s|$7!#=B+O2S2KQ!to$Q2BQ2CQ1G!tZ%LO3Q2EQ!sd&3cKS2M!sL$DQ!sm&E!#8H&3!s8'FO2S2NO3O4Q!tz$8Q!tu+!w$8!s=<!w:8!ub@!u:1K!u:%O!u8$F!t]'6Q!vTI3@O!sr$NQ!u|0Q!uw&O!ue';!ur/8O2S2P!urO!u[WK!uH<!{%:25c!t5VFg029cQ2K!t7&!tdCg02@aQ2D!tf'7!tf,!u\WP!u\2O8!s$%g02;o!s_,<O2g02<Qf0f2g02=Cg011VS2Qg02=]S2RO2Q1@Q!s6$>=f0f2O2Q2RO3dg02>i!w}$3f1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8!tO$!s%/]g02GJS2!#<n%!#I1&J!#L:'f5O2f3!#L$-NQ!sT3B!#QB'!s[%M!s[$!#L]/@Q10f3Q13O3!se-!#LZ%f4O2Q14f4!#MI'!sU$4!sU1!s+>124!s+$5!s+$6!s+$7!s+$8f0fBfIfAfQfHfGfNfOfPO9i297__arith!v}$9i2:6__sat9!s6$:i2;7!s6$10!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&5!s7$@i2A!s7&6!s7$Ai2B!s7&7!s7$Bi2C!s7&8!s7$Ci2D!s7&!tx%Di2E!s7%2!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J2r!sv%Ji2K2q!s2%Ki2L2H!tX%Li2M2H!tu%Mi2N2H!u:%Ni2O2H!uW%Oi2P2H!sz%Pi2Q1r!s1$Qi2R1q!s1$Ri2S2H!tU%Si2T2H!tr%Ti2U2H!u7%Ui2V2H!tP%Vi2W1H!s1$W!#TG,Cg050IQ1=!}#$!#VM'O1ei2X2Hn!{d$Xi2Y2Hx!s2$Yi2Z1!s1%Zo").
Qed.

(** * The same with a header crc but nothing to cover (pending = pending_buf_size already: HCRC_UPDATE's beg <
    pending fails) *)
(* BOTH image (deflate+0x1638 .. deflate+0x16b0, then deflate+0x172c .. the call at deflate+0x1744): the hcrc test not taken, beg read from
   THE FRAME CELL SP + 32 (a premise here, as in DGzA_C's t1a_crcB), `deflate+0x16b0: bgeu a1,a2,deflate+0x172c` taken *)
Lemma t1a_skipN : forall regs m1 m Y (regs0 : bvmap 5 word) lft c,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  EXSP0 m -> EXSP1 m lft c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 32) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 24) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 64) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 64) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead Y = G -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzindex Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_hcrc gzh <> 0 ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1638)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a)] m1 m1'
    /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzindex (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_pending Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzindex Y + c))
    /\ AF M /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M)
    /\ EXSP0 M /\ EXSP1 M lft c /\ EXSP2 M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1748)) : word) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRg FRgd FRs FRsd HGA HH HKW.
  intros; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DGzA_DX.t1a_skipNX; eassumption.
Qed.

End Walk.
End FXG.
