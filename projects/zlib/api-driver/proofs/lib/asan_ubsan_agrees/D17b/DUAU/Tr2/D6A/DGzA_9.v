(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 b1a65d1ebb31dd347b78e7d8f929a019 *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;          ): EXTRA's body from D_EXB (+0x10f4), the entry
   pieces: no extra field (exA_none: status := NAME_STATE, on to NAME's body +0x161c). On DGzA_1's kit and the EXTRA
   head (the record head with the EXTRA walks' stops,                      ). NEW. *)
(* BOTH image (ASan + UBSan; subagent C of           ,           ): a re-walk of D6A/DGzA_9.v on the both code
   (both-patched.dis, deflate at deflate+0x0, frame 256): exA_none runs from D_EXB (+0x1488) to NAME's body (+0x1bb4);
   the both EXTRA code spills only below SP + 56 and keeps the other values in callee-saved registers *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FlushPendF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DGzA_9 () := KReplay.lz_vm "#%LPC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF6a!w_25Logic3and!vJp!uJ+5FRMSD!t$w4SPL!t#x7SPLD176!vH82eq00C8!zy[PropExec4getrK!|UD!}j>1Z!}c/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3subI!u:?0C!~ex9ds_gzhead!#47;4list!tNn8GzHeader9gzh_extraK!#5[B2!~GsApiF6a:gzx_cellsA!w`<2lt!ys@1!s`>e!x^=add!sC=po!y@=6modulo!zR_6MemRel4cell!vwn6Segs6a8s6a_segs!xD<3nat!}K4!sE21!z-u8gzh_text!w?=opp!tF{ime!t%u6gzh_os!t#u=!}R+_len!v2zhcrc!~7y8gzx_buf!~5=4land!tK~strA!vUzna!yaw;gzh_comment!#=h9x00I!#3}Z4LibA5ExecF7mstepsF!#>^gmkst!#4rt7s6a_rom!#6de9!s7$_outK!#<P@2!#<p<prod00K!sFA1!t-B1!#?$x:set_status!t/zNAME_STATE!v@=bool00!wu_9!#C/$Tac6reg_inK!t;A2C!|376eq_i!#3_o!#Md+<region_facts!ua_8DSLayout8p_wind!#?T=3mul!#EP|w_size!uAh6p_prev!srkhead!uny<ds_hash!uqm=p_pending_buf!u+y>ds_lit_buf!wyostr!#6b_8Z!sr'zp_ou!#C`<6of_natC!#K/;length!#4pycs_out_rev!t/y7ds!vi%!zpycs_avail!w$$!wtg5zp_i!#E+l6ZIface7arr!#F+o!u|08cs_input!#8&w5dsh_K!#]ex6dka_fr!u-x9dsh_flush!u2~hiC;!t'h7!z=%A:HIGHMEM_LOI!#Q<?0C4!#3W%5Lists4List2In!#JWx;gzx_r!#W6%!#FRmDKitDA@disj_zrf_of_gzxD!#YJ}apartA!#Gde<!u'$franges!u#y<!w<$egionsA!#C[73not!#]9C1!|nsPremA8nul_lenA!#NQ8or!#Fs]3D6S@DeflBlkApi6_free3ZRF!u@x7gzx_shA!t'x:aslice_ok!z3]!#QX,3rng!#3yjShadowA3shz!#:7[!sy,6DAUImg5pseg!{vo8Callee6a8!sS$wi!#59n9!t'%F6a<win_shad_!w$n!#7{%8amem!s~n9!x$%WrA3sh!#M834Znat5Nat2Z9is_nonneg!#8|'9micromega9SatDivModCZ_mod!sP&!sWJdiv!sW2!#Ng;div!sC<>pow_po!tu'!#3R7!#ou$0!sj<:pow!sf+!u+4:ZM!s1';!s_%!w?$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKin!#og=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!x[<8B!um&!sH6!{+-CZ!sT$Checker_sound!#y=72eq!#_a>bool01!t:A=!t:0!sR6!{z&4f!#\Ip!#DG%6shz_mD!wbI5!~/@1!tlu9shz_shz0D!#Bz78!#_W$_!vU,!#7G'div9Zplus_mod!#=eq4shz0!ucu7cell_m!ua97and_!#4W4!sC%5False!#gK3!#DV+2!s@<1!#Hv^7BitsLib2BR!#Pow2F!#d{x2RZ!#c^}!#e'$!#[2{p!#\8~!#d&$!#Nyd5cells!#['wge!#\vh;zsl_scalars!swh9zsl!#[ls<!#Nb,a:zsl_outA!$:[o!{~,6RZmisc!t&x3CST!v6{5rod!v1z3GD!$0=f6mapped!#6kf6BR!#ebc!#kL&;d!{jj!sw':dsl_array!~[m9TreeM!s0$tree_len!t{i9dsl_pendA!suh8dsl_SIZE!#>Yt<ds6a!$<Z%!$BmoRtCellsA9rt!$:j&!#\@^3DS68ds6!u}%!#6Sf8z!vs'!#CJh6StackA8stk_!#CMm5AUB218Ck6aStmt<ck_tabs_!#DXq!$K--r!#ZFp!t%-!$#R%s_amem!$5[<ones!sD<9land_one!$=`,!#je$7ListDef6Forall02I!#6]^!$'?$8sidecond!$+5`!st+c_deno!#6b_!$,%+3mkE!#yr;3app!t5i6NoVals!ssi2F!$/vi3F0'K!xOo5!st_!$Mg,4e!#W^$!sto3!stp1!stp:!wLp1K!$_=?5Instr;branch_!sXZ!wbq;!{6i=symex_read_le!#Y,H!$OL<9mod_small!#[?5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#Yu8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!$DKd3rdnC!z?i2ed!$hT:?!s<26BvBase=bytes_le_to_Z!#LGn!#]Y$Sym6sh0_rd!#gsE7!z}<7div_mo!$W3<=mod_pos_boun!sMBneg!sM25!xo%PreOmega1Z;div_0_r_!$T6-!sL5mod!sL'K!#eR?!#nl/2!~'D5Psatz!#l77!sO8!sxL5!sOK7!uFN1!s{K4!#jp=3Pol!$dOA3!#g;?!#mRE5!sIE4!#DsB1!#C}e9scs!#C~n=!tj%_of_rev!#eX73and!u2a!t=,7pins_okI!#;|n0!#5Yjvv!u\i8vb_go!#Ffk8f!sup7rg!su$!#LAe6!#NC$00K!srm!|4g7flat_ok!#L@<snd!t6f6sok!t5@f!$ZZpDGzA_9:sh_top_leS!#=IJ>Riscv!sE+8store_ok!yhi>!#EF$!s{'!#r]2Peano2l!$'B5!$,z,6inj_le!$t[@;bv_unsigned!#BAA7!#Ec%!$MG<to_na!#6Ei8!|b&!}Y]!$7C,6acc_in!sqg<rng_acc_litZ!#=-M3!v5_7!v5%F7accs!y{b!sr'8run_accs!#3pe3cfg01!#5Ue5aview!$_|j;entry!%-,$!vQg<!}L$F!$+H%!ude9sym!%/s%!v[g6s!uf$!#92h!sr&!tfg!u]-!#`6f3run!%%-=N00!#5I@5bv_eq!#;Zfreg!}Dc!w5+_reg!#?ujchang!#s}`!st-sr_pi!#q2`!~<'sr_i!#>dginv!w?i4s_pc!snf9mem!#Jdd!vF+_log!#Ws[7CatExec6wbytes!#W'RZ_to_le_!sc$!$:^9x!#E'a!#{e$>!s7$!$cn%fl!#v?t=DI_s!$sq&D!#wGuAF_!w'%_ZD!wvdD!$gw$_!wG0!w,f:in!$X]u!$%c+8apart_ijC!#E}8t!#E{C!|C`:FillWinMem5!tX$C!#V493nth!t7\!$XH7:zr!$[M&!ysvframe_keep3D!#7rh:!$zE$_sub".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (as          's DGzA editions; proof only) *)
Local Ltac symex_read_hook ::= sh_rd.
(* speed (proof only;          's port of          's DRlA6a_4b edition         ): a shadow byte's address bound, for the
   runs' side goals, and E1.SymEx2Tac.symex_auto word for word with these two shapes tried first *)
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
(* the callees: crc32(0, Z_NULL, 0) (       's, asked       ), flush_pending's (FlushPendF6a); the instance's ROM keeps
   the memory invariant *)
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
(* RETARGET (         , AU): the image range and its shadow by name (DeflKitF6a.DKF's form); the 11-15 literals were the
   11-15 image's *)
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

(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations.
   The 11-15 tactics stay as the fallback of each first [..]. *)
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
(* r2: FRis's bounds are shadow_of terms over AddrAU numerals; computed before lia (11-15 had literals;          's step) *)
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

(* a spill read whose value is a shadow address: its bound goes through the division (       's DflA6a_1) *)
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

(* speed (proof only,          's side_fast as           ported it): the shadow-address bound goals first, by the
   lemmas above; side_closer for the rest and as the fallback *)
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
(*     (2) (         's edit, proof only): disjunction-free lia first, every 11-15 branch kept after it *)
Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].
(* the region band facts (HIGHMEM_LO literal) are not used by the frame disjointness goals (         ) *)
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

(* the stops of this text's EXTRA walk: NAME's body, and the three callees of the both EXTRA code (__asan_memcpy,
   crc32_z, flush_pending: a call on both). The inner stops of the EXTRA loop (the final copy, the trip's pending
   test, the loop's points, the shared Z_OK return, the epilogue) are listed by the texts that walk to them *)
Definition dgCC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1bb4));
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

(** * Spills into deflate()'s own frame. BOTH image (both-patched.dis, deflate+0x1488 .. deflate+0x24d0): the EXTRA code keeps
    its temporaries at SP + 8 .. 48 (stores at deflate+0x1508 .. deflate+0x1580 and deflate+0x19ec), NAME .. HCRC at SP + 40 / SP + 48
    (deflate+0x1c38, deflate+0x1c4c): all below SPLD's first cell (SP + 56), so the window is [SP, SP + 56): the saved registers
    (SP + 152 .. 248) and the spill cells (SP + 56 .. 144) stay *)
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
(** * The extra field's spills (the both image's cells; the ASan image's cells and their numbers are in the template
    D6A/DGzA_9.v) *)
(* BOTH image (both-patched.dis deflate+0x1488 .. deflate+0x1580): sh(&s->gzhead), &s->gzindex, its shadow and
   &s->pending_buf_size are NOT spilled: they stay in the callee-saved registers s8, s9, s6 and s10 (register facts
   of the walks). The cells stored before the first-trip test (deflate+0x1574): the shadow of &s->pending_buf_size at
   SP + 40 (deflate+0x1538), &s->pending_buf at SP + 48 (deflate+0x156c), &strm->adler at SP + 16 (deflate+0x1564) *)
Definition EXSP0 (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 40) 8 ((S + 24) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 48) 8 (S + 16)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 16) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 96).

(* BOTH image: the first trip adds (&s->pending_buf) >> 3 at SP + 8 (deflate+0x1578) and the shadow of &s->pending_buf at
   SP + 24 (deflate+0x1580); left and the copy are not spilled (they stay in s2 and s11), so lft and c are unused here;
   they are kept for the callers' shape *)
Definition EXSP1 (m : word -> option byte) (lft c : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 8) 8 ((S + 16) / 2 ^ 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 24) 8 ((S + 16) / 2 ^ 3 + 2147450880).

(* BOTH image: &strm->adler is at SP + 16 from the EXTRA body's entry part on (it is one of EXSP0's cells); the code
   stores nothing more where the first trip's hcrc paths join (&s->pending_buf_size is s10) *)
Definition EXSP2a (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 16) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 96).

Definition EXSP2 (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 16) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 96).



Lemma land65535A : forall x, Z.land x 65535 = x mod 2 ^ 16.
Proof using.
  intros x. change 65535 with (Z.ones 16). apply Z.land_ones. exact (proj1 (Z.leb_le 0 16) eq_refl).
Qed.

(* (no lia in these two closed facts: in this Section it would draw on the Lets and drag section variables in) *)
Lemma cell_low2of4A : forall m a v, cell s6a_segs m a 4 v -> cell s6a_segs m a 2 (Z.land v 65535).
Proof using.
  intros m a v H. unfold cell in *.
  pose proof (rdn_firstn s6a_segs m 4 (zw a) _ 2 H (proj1 (Nat.leb_le 2 4) eq_refl)) as H2.
  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.cell_mod s6a_segs); [exact H2|]. rewrite land65535A. change (8 * Z.of_nat 2) with 16.
  apply Z.mod_mod. cbv. discriminate.
Qed.

(** * EXTRA's body (+0x1488, D_EXB) with no extra field: status := NAME_STATE, on to NAME's body (+0x1bb4).
    BOTH image (deflate+0x1488 .. deflate+0x14e0, deflate+0x1ba0 .. deflate+0x1bb4): &s->gzhead comes from SP + 128 (SPLD176) and its shadow
    address goes to s8 (no spill); strm, S + 8 and its shadow come from SP + 144 / SP + 88 / SP + 96 (SPLD); the
    gzhead pointer's null and alignment checks (UBSan) close on the record's 0 < G and G mod 8 = 0; no frame store *)
Lemma exA_none : forall regs m1 m X (regs0 : bvmap 5 word),
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead X = G -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra gzh = None ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1488)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1bb4)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a)] m1 m1'
    /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_status X OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.NAME_STATE) /\ AF M /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 13; 14; 24]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRg FRgd FRs FRsd HGA HH HKW.
  ltac2:(KReplay.run1z (kr_t_DGzA_9 ()) [] "#7e^p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1000S1AQ1Ag003nQ1=g005TS1Bp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006lS1Cf3f2f1O<g008JS1D!sY>Q1Cf3O8g009eS1Eg00:@S1F!sF$f4f2O3Q!s<$;ZS1G!sn,5flush!sL&O5g00=3S1H!sG%!s;%3O2O2g00>OS1I!us%>iS1Jf7g00@0S1KQ!vz$@SS1L!vh/Mg00A1S1Ng00AMS1OQ15Q1MO2dO3!sx$B0S1Pg00C:S1Q!t=$Q!sh&2Q!w=%RO1S1SO1S1TO2S1UO1S1VO3Q!tW$Q1Jf8Q!tM$!s^$1!s^$!xZ$WO1S1XO1S1YQ1NQ!tI&Y!tI&Q1P!t7-!s%J1!s%O!ux&ZO1S1[O1S1\O1S1]O1!s$5S1^!s=7!sE,_!s,%`O1S1a!ur$g00CWS1bg00D5S1cf6O1p,1G!v7&>g00EUS1dQ1b!sb%eg00F5S1fp,3gzhO1g00GQS1gQ!sK-hO3p,3HGXg00H3!zb+Gp,1Ep,1Np,1C!sf&6!yb%ITS1ig00J0S1j!tO$2S1k!sB%JNS1lg00JjS1!sm$!w81!wg$nO1S1o!tL%pO2S1qg00KGS1rQ1M!sV$!xs$sO2S1tO2S1uQ1E!uY$bg00KdS1v!t$+8O1S1wO2S1xQ1jO3S1y!tW%LDS1zg00MLS1{!uL,g00NgS1|Q!s%'g00OFS1}!t]%~O1S20O1S21Q1vg00OeS22!v]'Q!tp,9O1S23O2S24O2S25O5S26!tu$EQ!uw$Q@!sT-\O1S27O2S28O1S29Q!sz,O2S2:Q1i!s9-Q28O2S2;O2S2<!sw$zQ!u:'Q!vt'wO2Q!u=-Q21O1S2=O1S2>O1S2?O1S2@g00Q]S2A!t<+5S2B!tu+Q1jQ!sB-2S2C!tX$!s9+Q!wF$2DO2S2E!tX;LQ!x@$2FO2Q!vU'S8S2G!uF,!vB$HO5S2I!sl>!}&/!|X%2JO1S2KO1S2LO1S2MO2S2NQ2@p,1EO5S2O!uB/!s;$2S2PQ1ip,1E!u4&QO2S2R!tF:!x2%SQ21g00TQS2T!vI/U!vI1T!vI/V!vI$T!u[2WO2S2X!u[>oO1S2YO2!u;%NO5S2Z!u;2NO2S2[!u;%N!u;&\O2S2]!v[GZO1S2^!v]%_O1S2`!t;'CO5S2a!t;2CO2S2b!t;%C!t;&cO2S2d!t;D1!}5%2eO1S2fO1S2gO1S2h!xv-V1S2i!vA2jO5S2k!tU,29Q!sJ,O2S2l!vx$i!{u2mO2S2n!~;%WLS2oQ!#5-+p,!s=$XkS2p!wZ/1LQ1^!s{%q!u<%O4S2r!sk%YIS2sg00ZhS2t!sp-N!sP&3S2uQ!sH$\CS2v!sH-C!sH,wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;g00]aS3<Q1=Q1=Q3<Q1AQ1A!s/,!uA$^;S3=!wp%RNGg00_IS3>p,2fxf@Q1KQ1;!#;@31!#:}<!sD/7O1S3?O1S3@O1S3AO!#:S=O1S3BQ1NO3S3Cf>g00`PS3DO5Q!t['2!t[4!tL;1!sG,!tCEE!tC&Ff1Q3DO5S3GO4!v9%ajS3Hg00c7S3Ig00cWS3JQ1bQ1bO2S3Kg00d7S3L!s9%Q1UQ1CO4g00dWS3MQ3KO1S3!t'$Of?f0O3!zt$!#CXJQ1Cf0f1g00e7S3Pf=g00fXS3QO2O!#8%$!#CcB1O8S3R!|<'!#C_%1f<!tW&!#CZ91O5Q!#CU-1O!z0$SO2Q16Q15O1S3T!#?9$h9S3Ug00hYS3Vf0Q3IQ3T!#B=,WO1!v|$!s?41!#BS$3!sG;2!vY$X!sc;2JO1S3Y!sc;^!s?72M!s:&MQ3TO1O3!s$,S3ZO2g00ifS3[O3S3\!#D\+4f!}0$]Q1JfB!s2%^O3!#I#$i201rpB1120O2!s$'i213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2f0Q1kQ3;!wR$uQ3:Q!}a@Q!}\-!{z+DQ3CfB!zv$Q!zv&Q3HQ3OfC!z-[Q3PfAQ!y|,!yW6@O3Q!x~$3TQ!vJ+!vA%Ff1O2!v>'!v93!v2'!v,'!v$/!uw$1EQ1yQ39!v$VHQ3CfF!v$7G!v$_E!v$AD!v$=J!v$[!uw$1EQ26Q38!v$VLQ3CfJ!v$7K!v$_I!v$AH!v$=N!v$Z!uw%1EQ2<Q37!v$VPQ3CfN!v$7O!v$_M!v$AL!v$=R!v$[!uw$1EQ2BQ36!v$VTQ3CfR!v$7S!v$_Q!v$AP!v$=V!v$[!uw$1EQ2EQ35!v$VXQ3CfV!v$7W!v$_U!v$AT!v$=Z!v$[!uw$1EQ2IQ34!v$V\Q3CfZ!v$7[!v$_Y!v$AX!v$=^!v$[!uw$1EQ2OQ33!v$V`Q3Cf^!v$7_!v$_]!v$A\!v$=b!v$[!uw$1EQ2RQ32!v$VdQ3Cfb!v$7c!v$_a!v$A`!v$=f!v$[!uw$1EQ2UQ31!v$VhQ3Cff!v$7g!v$_e!v$Ad!v$=j!v$[!uw$1EQ2XQ30!v$VlQ3Cfj!v$7k!v$_i!v$Ah!v$=n!v$[!uw$1EQ2ZQ2~!v$VpQ3Cfn!v$7o!v$_m!v$Al!v$=r!v$[!uw$1EQ2]Q2}!v$VtQ3Cfr!v$7s!v$_q!v$Ap!v$=v!v$[!uw$1EQ2aQ2|!v$VxQ3Cfv!v$7w!v$_u!v$At!v$=z!v$[!uw$1EQ2dQ2{!v$V|Q3Cfz!v$7{!v$_y!v$Ax!v$=~!v$[!uw$1EQ2kQ2z!v$Up+01AQ3Cf~!v'6p+01@!v-_}!v-A|!v-<p+01C!v1[!v$$1EQ2nQ2y!v1YEQ3C!tR$!v4:D!v4^p+01B!v7@!w[$!v:@G!v:[!v1$1EQ2rQ2x!v:YI!v:&G!v::H!v:bF!v:DE!v:@K!v:[!v1$1EQ2uQ2w!v:YM!v:&K!v::L!v:bJ!v:DI!v:@O!v:[uQ2wg00jFS3_Q1e!#nR,Q1eQ2of0p,1EQ!#n=+i241o!sh$4f5Q1h!{\$O6Q2oQ1h!sR2g00jb!v-C!#fu'ra!v;/p,2HH!v/%1EQ1lp,1K!sF$O2S3`!s7$2sp!#zB,]O1S3aO2S3bO2S3cO2S3d!se+!#s3$SO2S3e!s5$!tZ$!#mk<!#l#$WO1S3f!#kx6gO2S3hQ!t:%iO2S3j!t:'iQ1jg00lDS3kp,1pO1O2S3l!tD%Q!s:'g00mRS3mQ1Mg00moS3n!v/$!sT%oO2S3p!t,&qO2S3r!uA/g00oOS3s!t,,t!t,'!s:&Q!si%u!si&vO2S3w!si110[S3x!si,y!si'!s:&Q!tk&11gS3z!tk-{O2S3|!t$&}O2S3~!t$23JS40!t$+41!t$&!s:'Q3mg014]S42!s}&!wO$7O1S43O2S44O2S45!t0%46O2S47!t026BS48!t0,9!t0'!s:&!xG&2!$,[$4:O2S4;!sv&<O2S4=!sv27NS4>!zU$!sw%?!sw'!s;'Q1mg018ZS4@g019:S4AQ1bg019Zg01;;S4B!vA'!sg$CO1S4Dg01<YQ!sA2EO2S4F!t\&GO2S4H!tY/><S4I!tY-J!yi$mQ!s;+g01?GS4K!tN%@_!t-3LO2S4M!t-&NO2S4OO2S4PO2S4QO2S4RO2S4SO2S4TO2S4UO2S4VO2Q1EQ3dQ4V!#5zXS!#5z%Q!#5z9R!#5zaP!#5zCO!#5z?U!#5zY!v1%1EQ3jQ4U!v:YW!v:&U!v::V!v:bT!v:DS!v:@Y!v:[!v1$1EQ3rQ4T!v:Y[!v:&Y!v::Z!v:bX!v:DW!v:@]!v:[!v1$1EQ3wQ4S!v:Y_!v:&]!v::^!v:b\!v:D[!v:@a!v:[!v1$1EQ3~Q4R!v:Yc!v:&a!v::b!v:b`!v:D_!v:@e!v:[!v1$1EQ47Q4Q!v:Yg!v:&e!v::f!v:bd!v:Dc!v:@i!v:Z!v1%1EQ4=Q4P!v:Yk!v:&i!v::j!v:bh!v:Dg!v:@m!v:[!v1$1EQ4HQ4O!v:Yo!v:&m!v::n!v:bl!v:Dk!v:?21!v:[HQ4Og01B>p!#KUdlQ1jQ1CO2S4W!s4$Cp,1KO2S4XO2g01CY!t3^AO<Q1i!sz+g01E6!u&j!sO'O2S4YQ1l!s6'Q1L!$4y$4ZO2S4[!tD$FU!u;cEQ1lg01H2Q!$RD%!vD'\O2S4]!#O%51Q3fO1S4^O1S4_O2S4`O2S4aO2!#Fi$ILS4!s-$kS4cQ3KQ!$:U&f1Q4@f0O1O4g01JBS4dO3S4eg01Kd!z[>p,1L!$C^%f2O2S4fQ4@f1O1p,3HGAg01MG!seB!$P99!uv%bQ1bQ!ty3f0O4Q4dO3g01NhS4gg01P8!t5BO7S4hQ4ff1!{d'i251w!{i$5!s+$4S4iQ1Eg01Q[S4j!|H$b!$I}$jO3O1S4kQ4gQ4!#TS&!sn'!tw$!$Rm$!sZ$eQ!$D<+g01R4S4l!sG'f0O2S4mO3S4n!ss+NQ1mQ4@g01RVf1O1!#N<%3!#KS$o!t~,61l!tx$6!tA6!$E5'Q!t,%p!t,+CQ!sj,!se&4kg01T4S4q!#Ty'E!tB,Q4\O2!yt'!$M&$O2!sf%!#3-$S4r!t+%!xi'4O2Q4@f3O1O3f0Q4iQ4rf1f7Q4@f6O1f5O3i272_HpB0127i282AG!s2$8!x=$2n20110!s#$12!s/&i291HpB2129O:i2:3Hin!sZ$:!s+$5!s+$4!y7$bQ4eQ!xv$TN!x_&S!u4'!y#-O6S4sQ!zb+!v30!xr&!zv$Sg01U`!}o'3RNG!zc:7!yF%W=S4t!sU3Q1pO4S4uQ1EQ4k!#W|$Q2qO2Q!sR4!yd$4!t[+!yj24n!sX5NQ4o!sX-!y%24p!sX5C!sX5!xt$X]S4v!tX-1j!v5'!xZ'!#a$X29!#;P$27!#;P828!#;P`26!#;PB25!#;P?;!#;PZu!xc%YeS4xg01[8!u/+!xb'!$\0$1\H!s@13S4z!x|$v!y<13S4{g01]e!s=4|O2S4}O2S4~Q!wN[=!wN&;!wN:<!wNb:!wND9!wN@?!wNW!sT%f0Q4yQ4~!vs$zQ4}!vC\A!vC&?!vC:@!vCb>!vCD=!vC@C!vCa!v:$1EQ4{Q4|!vC\!#rZ%2!#rZ92!#rZa2!#rZC2!#rZ?2G!vCa!v:'!}r$_GS50!}@%mQ1pQ1wO2S51O2S52!te$l!s<$rQ1MQ2YO2O!$6g$bQ1b!s/,1!$hC%Q1vf1Q1sO2Q1j!vA&!s>'0!s>2lf!$kY$!t4+qf0O2g01`_!w[%memf1Q1Qf0f!t]$3O4!uZ'i2;3RHI!uQ$;O2i2<3RLO!s5$<O2O2S54!sy%Q4`O2S55f6Q52Q54g01b4Q4CO1S56!#Hn%4DO2S57g01bYS58Q!$ee1!sL&!s<,!s9,4O2S59!s4'H!w&'!s+%g01cJS5:!#h8,!#F=,!$f5%5;O2S5<O2S5=Q!#hj%jQ!s7%>!#ff'd;S5?!sn,5!uZ$!t:/S5@Q58!$j7/!u0-!$j`,Q!t},5!t}4dXS5AQ1MQ3aO2S5B!#=a%1MO2S5C!s^&3aO2!s?&3b!tT3D!#La&!sY$Eg01e@S5Fg01e\S5G!t&%!#Eo$!#A/$=2Ha!w}$=S5HQ5EQ5F!t6'!t'/!sF$IQ!tl%!vR%JQ!ta+!s7%K!td&!v[%L!tg1M!t&&!tR%5;!tR,!tL'N!sH'>!tD1O!tD&4_O2S5P!tD,4_!v#+4`!v#3Q!t>04_!t>5R!ud0!sh0!sF$S!tF&23O2S5T!tF,23!tF+24!tF3U!tF023!tF5V!sH'9!t>1WQ5:p,1S!v^&XQ3eQ!zA'Q5?!sA-Y!tC3ZQ5:!#qh+!sK%[Q41!sf/!sF1!sh3\Q5:Q1QQ45!#J/,5]!sr&^!sl']O2!sz0!sH&!st3_!st';!st/`!st&a!sf'`!st3`!st8b!st&3h!st/c!st&d!sf'c!st3!sH'e!sw3f!}a$i!}a8i!}a8j!si1!y0'7O2S5g!y0-7!y0,8!tD3h!y017!y05i!zP0!sh0!sF$j!tF&1sO2S5k!tF,!#7~$!#32$t!tF3l!tF01s!tF5m!tF0!sh0!sF$nQ58p!$wp&S5o!sO%!#92$S5p!s^'w!vd+1xO2S5q!tV1r!{F%G!w\&sQ5p!{F2!sA'!u94u!xp&1q!xp/v!sU&w!sj'v!xp3!sH'x!sw3yp-0p-0Q1bQ3Mg01f@S5zO1Q1dQ5zO1g01flS5{Q1b!#;@$|g01gJS5}Q1b!sE$ghS5~g01hLS60!s;'i7S6!s-$VS62Q62g01j6S63g01jVS64Q!sQ&Q61Q!sG$Q!sB$k:S65!sB;^S66!sB7f3O6S67g01lBS68!se:lfS69!#Z/$mQS6:!s1%n4S6;Q1bQ13O2S6<Q!s?+WS6=!s?$pO2S6>Q!s4&wO2S6?O3O3S6@g01o:S6A!sC'`O2S6BO4g01oaS6CO7O7Q!uG9Q!uB:4O6S6DQ!u=9Q!u8$Q6@Q6Ag020AS6E!s7$!tM%MO2S6FQ10Q4^O1O3S6GO4Q!tU%O7Q1gQ62O1!t&B:!s+$<Q6>O3S6HQ6AQ!sm+S6IO8g020d!sh,!vV$Jg021Ff0f2g0228S6KQ3Ug022RS6LO2S6MQ1I!s9%32f0f2O2Q6LO3dg023^!u3$jf1O3O4S6Ni2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!}y$Ai2B4__p!s4%Bi2C4__p!#EN$C!{P,4qQ1Ef!$'g%f0Q51O2S6O!x0$O2Q1Ef!}v$6OQ4!s8$!~,&mf1!x~&P!#;l2A!s+$B!s+$Cf0!sU$!%3{~11!se4S!$1^'6QO1S6R!$1v2!s$SS6S!#G<%5pp,1GfKO4i2D7__arith!wE$Di2E7__sat22!s7$Ei2F!s7&3!s7$Fi2G!s7&4!s7$Gi2H!s7&5!s7$Hi2I!s7&6!s7$Ii2J!s7&7!s7$Ji2K!s7&8!s7$Ki2L!s7&9!s7$Li2M!s7%30!s7$Mi2N!s7&1!s7$Ni2O!s7&!tx%Oi2P!s7&!tx%Pi2Q!s7&!tx%Qi2R!s7&!tx%Ri2S!s7&!tx%Si2T!s7&!tx%Ti2U!s7&!tx%Ui2V!s7&!tx%Vi2W!s7%4!tx%Wi2X!s7&!tx%Xi2Y!s7&!tx%Yi2Z!s7&!tx%Zi2[!s7&!tx%[i2\!s7&!tx%\i2]4cstr!s4$]!{g$7i2^3WG!$uw$^!#a:<Q55g024=p!#jiUp,2HAp+02Ep+02Dp+02C!#YR%!#UI$56Q57Q5=Q5@Q5BQ5DQ5HQ5IQ5JQ5MQ5NQ5OQ5PQ5QQ5RQ5SQ5TQ5UQ5VQ5WQ5XQ5ZQ5[Q5\Q5^Q5_Q5aQ5bQ5dQ5fQ5gQ5hQ5iQ5jQ5kQ5lQ5mQ5nQ5oQ5rQ5sQ5uQ5wQ5y!#;2$Q!#;,-Q5|Q!#:q%Q5~!#5v8!#65?!#7$$jO2S6Tg025VS6UQ6<!#67'V!#6}ITQ6A!s^/WO8Q6JQ6N!x6$>!s+$?!s+$@!#5G$S6X!tI$iQ1jf0O2S6Y!#>5$f1O2S6Z!#4R-S6[f0p,1Gp+02NO!ys%D!s+$E!s+$F!s+$G!s+$!#g+$I!s+$J!s+$K!s+$L!s+$M!s+$!td%O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$]!y,~!y,M!y&2g026=S6\!y+&!y4&!x,DUQ6>!x,&!x$;!#Ew&pO2f!~b%DS6]!s/$!wN~!wNGS6^f0f;OEQ4xQ1{!}z%!#e:&g026[!s<&E!s<&g0287S6_!zB$vQ1mQ1x!s/$!#Z\%6`O2!#G6%b!#Yv$f0Q1jO3i2_1z!{%$_S6aQ!sh&j!sM+!st%f0Q!sh-jO3!sX%Q6K!|~,bQ1xp+020O6!s[$q!sT$g028U!ts&Q1wO3O6!y{~!y{M6XQ!}</O!}<~!}<U6^f0O8g0294S6c!xY2!xo$:H!#bDIp+02!uX$F!sj$Q!%CG'p+02CfDQ2MQ2@g02;bS6d!#bP&!sW+DO3S6eQ1!%5C;!sP$!%5F0!s9%3O2Q4qQ1I!#z^-Q1jQ43O4!s7,2MQ4@Q2@O1S6fO4S6gO3S6h!sa7wQ1wO4Q!sH%i!sH62F!t'%!sH%j!sH7M!sj/k!sH73!sj,!sE7Y!sg,!sE7`!sEAh!t',g02<?S6l!#cF&S6mO2S6nO2S6oO2S6pO2S6qQ!wDDG!wD5G!wD$6dQ2:Q2;Q6q!s/'dQ2CQ2D!s8$!s/%dQ2PQ2Q!s8$!s/%dQ2VQ2W!s8$!s/%dQ2[Q2\!s8$!s/%dQ2bQ2c!s8$!s/%dQ2lQ2m!s8$!s/%dQ3`Q3!sJ$!s/&dQ3eQ3i!s8$!s/%dQ3lQ3q!s8$!s/%dQ3tQ3v!s8$!s/%dQ3yQ3}!s8$!s/%dQ41Q46Q6q!s/'dQ49Q4<!s8$!s/%dQ4?Q4G!s8$!s/%dQ4JQ4N!s8$!s/%dQ4WQ4X!s8$!s/%dQ4YQ4[!s8$!s/%dQ4]Q4a!s8$!s/%d!wS?nO5S6r!wV3nO3Q6qQ!s?5o!xv%\S6sQ6hQ6pQ6sQ6iQ6o!s/$jQ6ng02=6Q6kQ6mQ6KQ3KQ6gO2!%<g&i2`3H4!#Y-$`i2a3H39!s3$afVO5i2b3H38!s7$bi2c3H37!s3$cfkO5i2d3H36!s7$di2e3H3!$#>$efjO5i2f3H34!s7$fi2g3H3!#8D$g!sD%h3H3!#O7$hi2i3H3!#OR$ifiO5i2j3H3!td%ji2k3H2!td%kfhO5i2l3H2!td%li2m3H2!td%m!t$%n3H2!td%ni2o3H!$$|%oflO5i2p3H2!td%pi2q3H2!td%qfnO5i2r3H2!td%ri2s3H2!td%sfpO5i2t3H2!td%ti2u3H1!td%ufrO5i2v3H1!td%vi2w3H1!td%wftO5i2x3H1!td%xi2y3H1!td%yfvO5i2z3H1!td%zi2{3H1!td%{p+01CO5i2|3H1!tg%|i2}3H1!tg%}p+01IO5i2~3H1!tj%~i302H!ti$30p+01OO5i312H!tk$31i322H!tj$32p+01UO5i332H!tl$33i342H!tk$34p+01[O5i352H!tm$35i362H!tl$36p+01eO5i372H!tk$37i382H!tj$38!$;X$5i392H!ti$!yr&9p+02AO5!$3c%6gQ4dO3eO3!#Jt~!#Jt~3Q!#J7Q!#Z<'=!#9L$O2S6tO3S6u!#[0&!#JMCv!si$!#JC%!#Wz$!sn%wO2S6x!#JN0y!#@8+P!#JN~!#JN~!#JNR!xS/!xk/!#PU~!#PU&!#_V$!#`c$FQ1;O3S6z!#Os'{!#`ROuQ6?O3S6|!sz$z!y7JQ1b!#^U'!#^&$}!%[f$6~!s>%Q6w!#H]%!#j<0A!yA,L!yA~!yAU!u+%2NQ6f!u+&ep+01YOC!%^#%+02F!#Ev+O5p+02D!$&-Op+02Hp!#Fp'O<Q1Eg02=PS70Q1{!#aA91!#a/>2K!#_u37!#`2672!#bG<1Q7!sI$3!s\54!tb<!sT75g02>W!uz>O6S76!vH1Q44!v5,O;!v0%?oS77!vvQI!sl$g02AGS78!st%1g02BgS79!s5,DES7:!s5&Q4B!s0&O?!$'~+3n!sE'!$n3+!$+E,3z!sE+z!sE-!sB$42!t$+!$l&&!%v$$O2!$1LXN!$1L%L!$1L9M!$1LaK!$1LCJ!$1L?P!$<VY!{U%72Q74Q75Q!y&:!t1$I!y&$Q!x}SL!uU%!xx%JO1Q!xs%!s0$:!s0'!xn%J!xn7J!xnAJ!xn>J!xn8!u:VM!u?$!u:&K!u:+K!u:+K!u:+K!u:7K!u:AK!u:>K!u:5!{$YR!{$&P!{$:Q!{$bO!{$DN!{$@T!{$[!x:R!uc$N!x:&M!x:+M!x:+M!x:+M!x:7N!x:AN!x:>N!x:5f1!u7TQ!x4%!u7%O!u7+O!u7+O!u7+O!u7&g02EcS7;!#<'%Q!$}u'!$#z&Q1|Q1}O1Q4KQ1b!t&&PO1O2g02FlS7<!s=2O7!|V$!sx-!$}h&1MQ1~!sn'9!sW+Q!si&9!si>x!si7:!si4:!si1g02HDS7=!sn+!$:J&!va&1S!v+&PO1!&%R%2IUS7>!sW'!sN$!sJ-4!sJ%JdS7?!sG83!sG%LGS7@!x&QR!tp&!sq+<g02McS7A!sU$!w$,!vG,!uf,!s]-5!|%,!~n[!$x:%2!$x:92!$x:a2!$x:C2!$x:?2!$x:Z!yg+S!{LIR!yq/!s8,!z\2T!{G?S!{G4S!si9!{G=S!{G4!si/!{B'T!{B<S!{B&Q!{=+T!zt/S!{=&Q!{8%!sB4!xW$!{3SU!ta&!sl+<Q!{-1S!{-+S!{-+S!{-+S!{-4!vL/U!w7?T!w74T!w76U!w7?T!w74T!w76U!w7<T!w74U!vs/T!w71!sB4!w7XV!ta&!sl+!w73T!w7+T!w7+T!w7+T!w71!#3=X!%%=%2!%%=92!%%=a2!%%=C2!%%=?2]!#3=bW!z7?V!z74V!z76X!z7?W!z74W!z76X!z7<W!z74X!ys/W!z71!sB4!z7XY!ta&!sl+!z73W!z7+W!z7+W!z7+W!z72!vJ/Y!vJ?X!vJ4X!vJ6Y!vJ<X!vJ4Y!v-/X!vJ1!sB4!vJXZ!ta&!sl+!vJ3X!vJ+X!vJ+X!vJ+X!vJ/!}YY!%0\%2!%0\92!%0\a2!%0\C2!%0\?2a!}Yc[!yJ?Z!yJ4Z!yJ6\!yJ<[!yJ4\!y-/[!yJ1!sB4!yJX]!ta&!sl+!yJ3[!yJ+[!yJ+[!yJ+[!yJ0!u]/]!u]<\!u]4]!uA/\!u]1!sB4!u]X^!ta&!sl+!u]3\!u]+\!u]+\!u]+\!u],!|#Y!%6I%2!%6I92!%6Ia2!%6IC2!%6I?2!%6IZ!x]+_!x]<^!x]4`!xA/_!x]1!sB4!x]Xa!v2%!sl,!x]3_!x]+_!x]+_!x]+_!x]-!u//a!tk/`!u/1!sB4!u/Xb!sq$!sl-!u/3`!u/+`!u/+`!u/+`!u/'!zdY!%:s%2!%:s92!%:sa2!%:sC2!%:s?2!%:sZ!x/+c!wk/b!x/1d!sB/c!x/[e!u^%!sl,!x/3c!x/+c!x/+c!x/+c!x/+!tf+e!tf/d!tf[f!sq$!sl-!tf3d!tf+d!tf+d!tf+d!tf%!ymY!%>N%2!%>N92!%>Na2!%>NC2!%>N?2!%>NZ!wf%g!wf/f!wf[i!u?%!sl%g!wf6g!wf+g!wf+g!wf+g!wf&!tHVj!wa%!sn%h!tH6h!tH+h!tH+h!tH+hO1O5!y-Y!%AB%2!%AB92!%ABa2!%ABC2!%AB?3!%ABZ!wHSl!tY$!vn&j!wH$1Eg02O<S7!s:$lO1Q1E!s{&!s6+Q3Hg02PZS7C!t2A!t$&kO1O!x?$m!sj%3!t4%R3S7D!vM%4\p,1KO3Q1<Q!%;#%@!u;%f0O1Q1gQ1?O1S7EO3O1S7F!sK,!wt$1O1Q!sB%!vQ%i3:1xpB113:!#<;%!yo1l!yo+l!yo+l!yo+l!yo\33!yo%31!yo932!yoa30!yoDo!yo@5!%$W_!y&%n!y&2o!y&'Q!x}Jn!x}&30!u#'1EQ!xx%o!xx0!xV1!{|$!xV1!xQ0!tb-30!tbSo!tb'1!se%!tb,30!tb?2!tb>!z31!tb$!z3$!s0%:!s0'!tO$30!z3]7!z3&5!z3:6!z3b4!z3C33!z3@9!z3_!xB,2!xBR32!xB'4!tr'!xB+3!xB?5!xB?!tPP3!tP'5!tU$!tP/4!tP?6!tP<!yj24!yj+4!yj+4!yj+4!yj];!yj&9!yj::!yjb8!yjD7!yj@=!#4w_!x0M5!x0'7!w^$!x0/7!x0?9!x0=!sg+8!sg?:!sg:!xo28!xo+8!xo+8!xo+8!xo]?!xo&=!xo:>!xob<!xoD;!xo@A!#:h`!wG$:!wG?=!wGI;!wG+;!wG+;!wG+;O1O5g02S=!$39E3=!v7$fb!#Be&THS7G!s_/!sK%!w%'+03<O8!sQ%UYS7H!#Pz$!sH&!sD$4!sD%ViS7I!s8%1!s8%XFS7J!sV-p!sV,!|+$!to'+03=!{[/!t&$g02YUS7K!s?0!%37+44!vo8?!#=U?!s$'!sx$!uk4>!uk/=!uk$Q!uf+>!uf'=!#S\%!ua$=!#8}$!u\+>!se,!u\7>!uC/!sx$Q!uW1>!uWD@!uWF!}CYD!}C&B!}C:C!}CbA!}CD@!}C@!&juZ!xW5@!xW/?!xW2A!xW'@!xW/@!xW2A!se'@!xW8A!xC/A!xW6A!xWDC!xWG!u//B!u/'A!u//A!u/2B!u/'A!u/8B!ts/B!u/6B!u/DD!u/D!z^YH!z^&F!z^:G!z^bE!z^DD!z^@!&oSZ!x/+D!x/'C!x//D!x/2E!x/'D!x/8E!ws/E!x/6E!x/DG!x/E!tl+E!tl2F!tl'E!tl8F!tX/F!tl6F!tlDH!tlB!ysYL!ys&J!ys:K!ysbI!ysDH!ys@!&sFZ!wl%G!wl2I!wl'H!wl8I!wX/I!wl6I!wlDK!wlC!t]/J!t]'I!t]8J!tI/J!t]6J!t]DL!#U+@!yIXP!yI&N!yI:O!yIbM!yIDL!yI@!&vgZ!w]+L!w]'K!w]8M!wI/M!w]6M!w]DO!#YcB!tB3N!t-/N!tB6N!tBDP!#T#>!xwXT!xw&R!xw:S!xwbQ!xwDP!xw@!&y^Z!wB2P!w-/Q!wB6Q!wBDS!#XCA!sn%R!t&6R!t&DT!#Rk<!xDXX!xD&V!xD:W!xDbU!xDDT!xD@!&{zZ!vn%T!w&6U!w&DW!#VoEV!slDX!#RS:!wnX\!wn&Z!wn:[!wnbY!wnDX!wn@^!wn`X!vlD[!vl:g02Zc!v7$p!#L\,YfIO5!$kt'3Z!&W/&2`O2S7LQ2@Q1!s\$Y!#Zt$!%8[$!sn%O1!s3$!sb'\Q!sV$f0O!$|6$_!$nu'3SO6!sN,[!sN%p,1GO5!uJ%!'BTB!t,$!#Vt&\BS7Mp+03]!#@T$!%5e&3]p!#U}$]`S7N!xd%!sB,!$Pr+3o!sB5s!sB>!&V}'{!sB4!wR/!sB4!$2?%g02^jS7O!sG%!%4g%l!&Tw+f1O2S7P!$ry%2!s5%QQ4FO2S7R!%Dm%2O2S7S!%>9'3bf4f3!&$N&S7T!xW+000i3;4len'!xe$;i3<2P!s2%!#[#%`8S7U!tu+!'a$'CO2S7V!s6$!w:$O2S7W!u'$g02aOS7X!w:-!u=,I!u=0YQ1lQ7QQ4MO2S7ZQ!th1!t`%!tZ/c2S7[!wf5!#43$[!w'5!s?1!va'Q4EO3!%k+&LO2S7\!sK&^!to,Q4L!}+'!|~,!s$3!#3yX!$:M%3!$:M93!$:Ma3!$:MC3!$:M?3!$:M[!|u$_!|u2`!#8y$!|p3`!|p>`!|p>`!|p>`!|p>`!%uA+!|k17PQ7RQ!|</e!|<1]!zR>Q!|%+`Q7VQ!{h&Q!{c%`!{c/7YQ7ZQ!ssB[!v85!{%-`!{B;`!{B3!{7+a!{7S!vQ/a!x$9a!x$>a!x$>a!x$>a!x$>a!x$Mf!x$1^!x$Ha!x$5a!x$6^!x$Ea!x$;a!x$;a!x$<b!x$P!#47X!$?x%3!$?x93!$?xa3!$?xC3!$?x?3!$?xZ!yQ+c!{$9d!{$>d!{$>d!{$>d!{$>d!{$Mi!{$1_!{$Hd!{$5d!{$6_!{$Ed!{$;d!{$;d!{$<e!{$Q!vO/e!wg>e!wg>e!wg>e!wg>e!wgMj!wg1`!wgHe!wg5e!wg6`!wgEe!wg;e!wg;e!wg<f!wgN!#3gX!$Er%3!$Er93!$Era3!$ErC3!$Er?3m!#3gbg!zg>h!zg>h!zg>h!zg>h!zgMm!zg1a!zgHh!zg5h!zg6a!zgEh!zg;h!zg;h!zg<i!zgO!vM/i!wI>i!wI>i!wI>i!wIMn!wI1b!wIHi!wI5i!wI6b!wIEi!wI;i!wI;i!wI<j!wIL!#30X!$Kt%3!$Kt93!$Kta3!$KtC3!$Kt?41!#30bk!zI>l!zI>l!zI>l!zIL41!zI1c!zIHl!zI5l!zI6c!zIEl!zI;l!zI;l!zI<m!zIM!vK/m!w'>m!w'>m!w'M2!w'1d!w'Hm!w'5m!w'6d!w'Em!w';m!w';m!w'<n!w'J!~LX4!$PQ%4!$PQ94!$PQa4!$PQC3!$PQ?45!~Lco!z'=40!z'=40!z'M5!z'1e!z'G40!z'440!z'6e!z'D40!z':!uU2!s?1!z'941!z'K!vI/1!ve>1!veM6!ve1f!veH1!ve51!ve6f!veE1!ve;1!ve;1!ve<2!veH!}hY!$T-%4!$T-94!$T-a4!$T-C4!$T-?49!}hb43!ye>4!yeM9!ye1g!yeH4!ye54!ye6g!yeE4!ye;4!ye;4!ye<5!yeI!vG/5!vGM:!vG1h!vGH5!vG55!vG6h!vGE5!vG;5!vG;5!vG<6!vGF!}+Y!$WH%4!$WH94!$WHa4!$WHC4!$WH?4=!}+c7!yGM=!yG1i!yGH8!yG58!yG6i!yGE8!yG;8!yG;8!yG<9!yGFg02dM!xCC!'-BD5!$fX'2S7j!s8%!#dC&2S7k!sJ&!uR/2S7l!s='!'SU/7m!s='!#@j,2S7n!t7'!u~-2S7o!s='!xP-2S7p!s:$!v8/2S7qO2S7rO2S7sO2S7tO2S7uO2S7vO2S7w!$+O%jQ7!&pKX4@!|W&>!|W:?!|Wb=!|WD<!|W@B!#vqZ!v1$1EQ7kQ7v!v:Y!$T#%4!$T#94!$T#a4!$T#C4!$T#?4!$T#[!v1$1EQ7lQ7u!v:Y!$O[%4!$O[94!$O[a4!$O[C4!$O[?4!$O[[!v1$1EQ7mQ7t!v:Y!$Kz%4!$Kz94!$Kza4!$KzC4!$Kz?4!$Kz[!v1$1EQ7nQ7s!v:Y!$Hk%4!$Hk94!$Hka4!$HkC4!$Hk?4!$Hk[!v1$1EQ7oQ7r!v:Y!$F-%4!$F-94!$F-a4!$F-C4!$F-?4!$F-Z!v1%1EQ7pQ7q!v:Y!$C|%4!$C|94!$C|a4!$C|C4!$C|?4!$C|[pQ7q!wc%!t?,!u_$!tB'1!&E9>4V!&E934V!%uK%!sv1W!u\$!svDW!sv5WO3!#HuZ]!w|&[!w|5!&J`1UQ1TO4Q3NO3S7!sb$\!x@VT!x@-Z!x@-!$@fATf1O8S7y!xe7Y!xe@_!xeZ!w_-Y!w&&!w_BZ!w_5Z!+wc$!s]@[!s]5[O3!x<Ya!x<&_!x<4!wx%`!wxb^!wx-!wS9]!wS@c!wS[!v]=]!v]5^O3f!#M?$!$Go%4_Q1mQ7V!$Hz%zQ2@Q1mQ5?!'t#/23O2S7{!&y[$7|!&ua$7}O5!sq81sO2S7~Q2@Q7{!sJ;!&4M&3@O1S80O1S81O1O2S82!tR/p,!'zo/1Q3?O1S83O1S84O1S85!s[%6!tj%87!tj%88!tF;pO2S89Q2@Q86!tjC12!'{t$8:O1O1S8;O1S8!t5$=!tr%!tl%wO2S8>!ssC2L!&6m%8?O2S8@!u\,8>!u3&A!u3&B!tgGY!&7h'2S8C!w~9!ti%D!t,&E!t,&F!t,:4:O2S8G!v:$D!tQF1[!uF%H!tT'IQ2@!'Z-'!sf?2g!sY'J!x[42YO2S8K!u&&L!u&&M!$Po,!ss28!vu&NO2S8OQ2@!uv+!%sw0!s$'!tf0`Q!{Z%!{34`Q!{$:`Q!z`%!yy4`Q!yn:`Q!yF%!y:4`Q!xu%!x_4`Q!x@%!wq4`Q!wf:`Q!wD?`Q!w/%!ve1`Q!vME!#6kXf!#6k%d!#6k9e!#6kac!#6kCb!#6k?h!#6kZ!vY'b!yM;c!yM;c!yM;c!yM;c!yM;c!yM;c!yM;c!yM;c!yM@c!yM8c!yMG!sm/d!v2;d!v2;d!v2;d!v2;d!v2;d!v2;d!v2;d!v2@d!v28d!v2D!|WYj!|W&h!|W:i!|Wbg!|WDf!|W@l!|Wcf!y2;g!y2;g!y2;g!y2;g!y2;g!y2;g!y2;g!y2@g!y28g!y2E!sk/h!uo;h!uo;h!uo;h!uo;h!uo;h!uo;h!uo@h!uo8h!uoB!{yYn!{y&l!{y:m!{ybk!{yDj!{y?50!{ycj!xo;k!xo;k!xo;k!xo;k!xo;k!xo;k!xo@k!xo8k!xoC!si/l!uT;l!uT;l!uT;l!uT;l!uT;l!uT@l!uT8l!uT@!{CX52!{C%50!{C951!{Cbo!{CDn!{C@4!{Ccn!xT;o!xT;o!xT;o!xT;o!xT;o!xT@o!xT8o!xTA!sg-50!u9:50!u9:50!u9:50!u9:50!u9?50!u9750!u9>!zeY6!ze&4!ze:5!zea53!zeC52!ze@8!zeb52!x9;3!x9;3!x9;3!x9;3!x9@3!x983!x9?!se/4!tv;4!tv;4!tv;4!tv@4!tv84!tv<!z/Y:!z/&8!z/:9!z/b7!z/D6!z/@<!z/c6!wv;7!wv;7!wv;7!wv@7!wv87!wv=!sc/8!t[;8!t[;8!t[@8!t[88!t[:!yQY>!yQ&<!yQ:=!yQb;!yQD:!yQ@@!yQc:!w[;;!w[;;!w[@;!w[8;!w[;!sa/<!t@;<!t@@<!t@8<!t@8!xsYB!xs&@!xs:A!xsb?!xsD>!xs@D!xsc>!w@;?!w@@?!w@8?!w@9!s_/@!s}@@!s}8@!s}6!x=YF!x=&D!x=:E!x=bC!x=DB!x=@H!x=cB!v}@C!v}8C!v}7!s]/D!s]8D!s]4!wZYJ!wZ&H!wZ:I!wZbG!wZDF!wZ@L!wZcF!v]8G!v]5!'RM&!'q_+8PQ6ap+053Q2pp,1Gg02f0Q5;O!&pB$fN!sR%;!'383!'V^S!'n+&5;O2!'VfB5K!'V^&O3O6!vO$b!to&Q1LQ1!&R{$1jO3g02g1S8Qg02gRS8Rg02h`S8S!u{&Ig02ilS8Tp+05Kg02k6Q1bQ3I!+H<$S!s0%Q1U!s9'!{=%!s=&!vY'!sV+G!s0+EQ3M!ud$!,Zt/8Ug02kSS8VO3S8Wg02l`S8Xg02miS8YO4S8ZO3S8[g02o3S8\g030AS8]!,p'/!s%b2@O1S8^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8uO1S8vO1S8w!wl$RO1S8xQ2@g031OS8yQ8]Q!sL%zg032]S8{Q2`!#vn$|O4S8}Q3IQ8RQ!v7$3kS8~Q8|!+,r$90Q1`!uX$}O1Q8{Q1jO1O4S9!wd$8Rg0359S92Q6Lg036GS93!sL'!sT/4!t0+Q8zQ2`!|F$!wE-!u6$95O1S96O1S97O1S98O4S99!s`&!t1'79Q98!t%/:!sG/Q93g037kQ5;Q98O2S9;!sR/<!tU-~Q8y!sq&2M!{?$!ug%=!ug:>!t6'!uB-98!'W>$!uB&!u,%?O1S9@O4S9A!t=-wQ8N!sP&!uY%BO4S9C!sH1<!sH$yQ8z!tH$w!wj$9DO4S9E!sP1?!sP'~Q9D!u0&F!s[$`O1S9GO2S9HO4S9I!v=2Q9@!uL/J!uC-F!up:K!up-MQ8RO1O3S9LO3S9MO3S9NO3S9OO3S9PO3S9QO3S9RO3S9SO3S9TO3S9UO3S9VO3S9WO3S9XO3S9Yg0399S9Z!#3;&Q1mQ1UQ8xO2S9[Q2@Q7LQ7LfZ!#6@%7!$5w$I!s2%f0O!'`m&!'Cd/!'CX-!'Cp-!'IE~5yQ5:!$'>'9\!'GT%8>O2S9]!+&9+8AO!+&-09^Q!'DE@!'|lI!'IV$`O2S9_O3S9`g03:MS9aQ9`!#8DA!vb$A!vx,1mf0!sq&bQ9bO3pB!'C5'SO!'sy$Di3=8__sat177pB213=i3>!s8'8!s8$>i3?!s8'9!s8$?i3@!s8&80!s8$@i3A!s8'!t$$3Ai3B!s8'2!s8$Bi3C!s8'3!s8$Ci3D!s8'4!s8$Di3E!s8'5!s8$Ei3F!s8'6!s8$Fi3G!s8'!u&%Gi3H!s8'!u&%Hi3I!s8'!u&%Ii3J!s8&9!u&%Ji3K!s8'!u&%Ki3L!s8'!u&%Li3M!s8'!u&%Mi3N!s8'!u&%Ni3O!s8'!u&%Oi3P!s8'!u&%Pi3Q!s8'!u&%Qi3R!s8'!u&%!'F`$]Q1v!|/$rQ1MQ3mQ1wQ6fO2S9cO2S9dO2g03;4S9eQ7LQ9dg03;WS9fQ1!+f&&7LO2S9gQ1i!sH%O2S9h!#D`$!s<+!t+/1wO2S9iO2S9jO2S9k!t1$<BS9lQ9gQ9h!s+$kg03<kS9m!s4$gQ6Kp-0Q9gO2O3g03=QS9nQ!$A,%iQ1bf!'To$:!s4%Q1bg03>6S9oQ1i!'yy$O1i3S1y!sM$S!sS%S9p!#31$!'lW%7LO2Q9dQ9jg03>TS9q!t1'!s%/r!t=0!s19r!sS&!s~$g03?:S9r!tg+?]S9sQ1r!tg&4O2i3T1m!sc$Ti3U1n!s1$UQ1MQ1M!'nD&MO2Q9cQ9iQ!tf83m!tfE!sJ$!tf+Q!ta'Q9sQ3m!t\,!tW%!tR'w!y&$!tR%!x&$tQ6fQ1wg03@AS9uQ4!tT-4@Q4@!tL:4!tF'!+gu%2!wL'vQ2@Q1wQ9tO<OBOBS9wO<!'pW2!#7F~!#7F8AQ1MQ!zh%x!+=Q+9iO!+=Q&9!+?L1S9y!+=Q/9i!+=Q39z!+=Q/!sh0!sF${!#8f%9\Q!#83C!'UR:!+7q9W!#8dO3gO2S9|O3S9}!'V,00Q1]!#=b$~!'V2&:0O7S:1!'V7+5!'W<UTQ6A!#9n-!sS?9`Q6U!'Vm,!'VoH!#4b%f0O2S:!+6'&0!ua%:3!,7;$:4O2S:5!#57+!']R$`O2S:6!xi%:6Q1t!#OU$!x%+!#;/%p+04@O2S:!+0v$DpB213=!s+$!tc$3!tc$3@!s+$A!s+$B!s+$C!s+$!sV%E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$!uq$3O!s+$P!s+$Q!s+$Ri3V!#8I&!#:;$Vi3W!s8%20!#:;$!'Ww$]O4O3O6O!,yK$d!&[8$:8Q:8!v+$IQ1>Q:8O1S:9g03@fS::!#Bb%JQ1PQ1mg03AlS:;Q!#O$$LQ8WQ8XQ8YO4S:<Q8wO2S:=Q8xO2O1Q2@O4Q4lQ:8!wW%>O!'EO%g03C6S:?f0O1Q:;Q:<Q8|O2O3O2i3X2bspB013XO2eQ!#PI+Q8ZQ8}O4eQ8QQ8RQ8[Q91Q9Xg03D3S:@!sN'!#PV$gQ7Lp+01V!#D3~!#D3K!~K$!+F]'!~Nn7O7S:A!}M,!+1^C!s+$BS:B!t\&1EQ:!%l5$:CQ!+1]0!s+$BS:Df0Q3i!{c'>O!+8J$!{`~!{`Mp!{<$S:E!xT~!xTR!#Z8dUQ9|!+1pH3gO!+1p'!v/$!wU~!wUOF!wU':Q!$Mw&:G!#LY&K!+Oz-8L!#<P1:H!x3'!+S_$LQ8HO1S:IO2S:!+]w,:I!#=<'!#ES$!sH%K!su3L!#=G/:I!#=G3:M!#=G/!sh0!sF$N!yf[:Q!$V+&:O!ue'6!us07!t|3P!#Q#h!$Y8&:Q!#I:&{!tF/7|!tF3R!t|$!$Tn%:S!tn'D!t|0E!s\3T!#5-'!#51\4!#5HO!#>sB!#@W$B!#>s'!so<D!soHGO!+QnR!#B%48HO1O3S:U!'pGI!#7G$!s+$!+P88:3!+P-2:3!+P-4!#A%$V!{63!+P-56Sp,1SO2Q3e!#82%1WO!+IE$!#3[~!#3[O3V!s+$Wi3Y!#@f&!#Si$Yi3Z!s8'!#Si$Zi3[!s8'!#Si$[i3\!s8'!#Si$\p!#4W%W!#9-~!#9-Q!#[6A!#H?V<!#H?/S:X!#HBF9}!|M-!#H@Gf0Q9bO2S:YQ1iQ9bQ:3!#Gc%!#[f3!wE$!#:D~!#:DKO:Q3<Q!#F{-:9Q!#Fn2!#Es%90O2!}'%!'ZK'O4Q!#FN+Q!#FI0!#dP%2O3S:Z!#Rd%!#FK591!#FK04Q9WQ6!#_U&:;Q8Z!sr,S:[Q:[O3!sk44O4eS:\!sn-9Q9VQ!#dl,!&4/'!&4O%1^!#df$!#qu$!t>&p,1G!#dh~!#dhU!{}H!{fB9a!+Q|+!+-PA:]!v'+f0!v%%1!s>$^!&8%$!{%~!{%Z!#y1&9dO2Q9e!s2&Q!#`K$5p!-_=$!sE%S:_!#`A$!s=-jO2S:`O2Q9lQ5pQ:_!s+$`Q9mQ5pQ5p!#_z%5pO2O3Q!#_u<9p!ys'!#[E$!vK$!#_N%Q!#[0~!#[0K9xQ9yQ9zQ!#Ytg!+/e+!+6KE!#ZIY<!#XL/S:aO7S:bO8!#XTF6~!&<6%1!$'^%l!&<C&:cQ1if2!#X'2!#X10Gp+05Rp+05V!#OQ~!#OQV!#>E&pB!#Ws2!#7nH8zO2Q2`!#WC+!#7i:98O2S:dO3!#7d=9!#7d0:Q9U!#65~!#65o!zwDg03EOS:e!#?[W9aQ6T!#?'&6!zqHY!#6w%1!,4{$6l!z[?TO2S:!+qN$!#74~!#74R!&K^%!#=Q&98O2Q:[O3O1!yR4:!yR1<Q9Tp+054!sg1;!sg&!se4<!se1>Q9SQ!#^?/GQ1pQ2Np+034!zS~!zSS6XQ6[Q!x%~!x%[!vA~!vAS]!tg$!v5~!v5Z:JQ:LQ:MQ!#X_\!#51~!#51CI!+F3IHQ6AQ!#T\KQ1bQ1lQ6}!,AL$:g!s4$P!#S}3!&Ut+!+L-/!#<C~!#<CX!#Ro~!#Ro~!#RoM!+Q['S:h!sVBuQ6UQ6H!#RoU!$/T$MO2S:iO2S:jQ1iQ:iQ6}!#Ry1G!#Ry~!#Ry~!#Ry%=!#Ry;!#RZ?>!#RZ3RQ!#Q|/AQ9Q!#Q|-!+l#+!+l'$33!#Q|'!%d}$!$CP&!#Q|~!#Q|[:]Q!#PV%E!#PV~!#PV^E!#PV,E!#PV+!/4?+!#PV$k!#Js$!s=-jO2S:l!#PV$2PQ:k!s+$lQ9mQ2PQ2P!#PV%2P!#PVF!xM$!#PV'E!#PV~!#PV~!#PVE:b!#:0':b!$$lI:2Q1if0!+XX$:m!wQ%6ZQ1if!/;5$O2S:n!#9o3Ep+052!#9o~!#9od!#O4OdQ2M!#O+E@!$#:$!#43;A!#430CQ9PQ!$De4NO2S:o!$T&-!s/+f1!$Dq%!s@+!#48&!sI,!#4=~!#4=a!$VK+!#4B~!#4BZ!vs,!#4G%!s7/!#4L%49Q1i!sO1S:p!{~%!sB3jO2S:q!#4V$49Q:p!s+$qQ9mQ49Q49!#4V%49!#4VC!xw5!$:W&!vn'!#^=~!#^=~!#^=E!$93g4:O2S:rO3Q6AQ!$8u,s!#vg,!#5lO!$7P%4:O2!$7M%tO2Q!#5b2!wg+p+03l!#5g~!#5g~!#5g5=Q8N!#5gEB!#5gAC!#5g0EQ9O!#5g5<O2S:uQ2@Q8>Q8>fF!#5[%8>!#5U+8>!#md~!#md~!#md;!{$+?O3S:vQ9aQ:v!#mrG!v5,!+o6$wO2S:wQ:w!$Rc8!xt$!#7+~!#7+O8>!#6~'!s1$!#6x%9]Q1i!sC'S:x!$O8%!s<+jO2S:y!#6l$9]Q:x!s+$yQ9mQ9]Q9]!$Np&]!#6lD!y|$!#6`%8>O2S:z!#DD~!#DD~!#DDD!$GJf!zU+S:{!sVA:v!$GMU!$F{3!{7%|O2S:}Q1iQ:|!$F~5Q!$Fq~!$FqR!s+$!#6m_<!#6mED!#6mAE!#6m0IQ9N!#6m5?O2S:~Q2@Q8BQ8BfB!#6m&B!#6m,B!#6m,!|8&BO2!}v$B!}v,B!$Z@$F3S;0Q8>!+|/$!#i-'1wQ1jO3S;1O1S;2!#7p'Q1m!$Z:%!%g'$!x]$;3!t,&!s6'4!$uL+g03FTS;5!t1+!$<W%!sN$6!yS,;4!sB%;4!sB$!yF'g03G;S;7!se0!tj$2S;!w^%!s7$!se%l!se$j!se1bS;9!se+;!-:G$bQ;3Q!-3i+g03HHS;:!sM64Q8>!sM'!s[$!s:$1bQ;0!#j{$!u?$;Q!vB'!s;%!vC,!sK-<O2Q1x!v9,S;=Q;5!sG->Q!v0%5q!uL$x!v$0S;?Q;7!sT-@Q!uw/1x!$7X%x!uw0S;AQ;9!s\-B!uR-<!uy-S;CQ;:!sO-D!sO,1xp,1G!sP,E!sa$b!t:$bQ!$`o-1mf8!%it$;FO2S;G!xA$F!#8g$;H!#8g$!s<,!x4$I!#8g$;GQ;H!s+$IQ9m!s/$G!#8g%;G!#8gD;FQ;F!{U&;F!#HC9!#8RF!#849!#8$,!$L]&!$_7-IQ5zg03HnS;Jg03IZS;!$`]%JCS;LQ1bQ2>O2S;MQ!s?$Q!s:&=O2S;N!s:11O2S;Og03JlS;P!sl%KU!t8$!w`$Q!sO&1}O2S;RO3S;S!$zD$g03L>S;TO2S;U!tc%Q;J!t+1?O2S;VQ!tm'LjS;W!s1%MS!s-%N4!,q<&;XQ;NO3!sg10O2S;YQ!tB'Q!t=%Z!t='!s/+U!#;9&!$|2&!#;A&g03NRS;[!sz$!s+$!$LF%f2Q!s</!s+%!,q_$5O2S;\f5!sQ'O4!s22!sM%3O2S;]O4O4f1!t&25!s64!sY%4O2S;^O4O4O4!#=$B!,5WW!,Y7$?!#DL&!#=id!,r=$2fO2S;_!#EK'!s^?;_!tR0O7O8!$-7B!#?z:!#~EV?!#~E1S;`!,8EO!,t}$[O2S;a!#HA$;b!sy$!,u0$3O0S;c!t8&6<O3Q;_O3!#ql+!$0qB!$JVP!wfE;a!#BQ&;d!uVG;aQ9|O3S;e!$K9J!sz@=!s+$SO2S;f!t]0!y:Be!$Kn<!#UVQ!t5@fQ6Ag03OSS;g!xL,2^O2S;h!xZ'2!#40'i!x8+!,yV:!yg$j!t|F!z$F:!v`,1TO2S;kQ!#W@$!s9%LQ6QO1S;lO2!#WU$;i!xY+m!~8g!#Pf'BO3S;n!t'+o!vsBn!#I13!s$'!#I9@i3]4__x!#Em$]i3^4__x!,L@$^i3_4__x!,LZ$_i3`4__x!,L{$`!sd$B!#;O5!#CY,!#7Z$pQ1if5!#@X/Q;1!$1L'S;q!#Rm+!sM%!#At'f2O2f6!#Af+!$Qp$Q;!-,j$mf5!$QP$;r!$Q{+!$Q;$f5!#D;%r!$R',!sB&Q1Qf5f4O2O2f8!#Ai%m!s%$T!#[x$;lO2S;sf!%?p&!#@f&5!#@f%tO2S;uQ1iQ;t!$;D8!s+5!$S3%3]!s+$^!s+$_!s+$`!sD$Bf0Q4afEp!&4f',1KfFfJfKp+01Up+03ep,3HKWO;p!#MPs2]O4i3a2r!$lO$ai3b2q!s2%b!s+$!$S#$!$Rs$!$Rg$!$R[$!,w?$0i3c1q!s7$c!s+$!%#?$!%#3$!%##$!,xv$9!#MmP?!#MmEH!#MmAI!#Mm0JQ9M!&xc$!ss&!$5t$@!$5t:J!se1KQ9LQ!$m548>!$m5$:EQ:FQ!$U`~!$U`~!$U`O!#VU+;v!#VUF!$U`W:wO2S;wQ1iQ:w!$U`~!$U`~!$U`<FO!$%eWK!$%e2!%;7%Q:\g03P6S;x!sB%O2O6!s$?g03PWS;y!t+/!%<X%}Q9YO3O4S;zeQ;zg03Qd!s?$!tY'JQ:<O3!%?U2!%<u+!%=J&!%=r+!%>[&!%?6'!%?a'!se,!%@N'!%A;&!%Ap+9!sS41!t{,!%>1'!s$?S;{f0O4Q!ug+JQ:<Q;{O4S;|eQ;|g03S8S;}!~z$<!%NA%M!/}a&!/}H$O2S;~Q!0Bb$E!sO9Y!sO'<0Q1aO3S<1Q5FO2p+05EQ;}Q!s6$p+05DQ1NO!&wI%!sq%;~Q1PQ!${['M!${[-<2Q8wO2O!,B1,<Q<0!sW&<2Q9G!sD&5FO2O2S<3eQ<3eg03SSQ<!tN$MQ3IQ3J!#G]$TaS<4O2S<5!&O>%<4Q1MQ8wO!w&$!s=0YQ9GO!z%$<5!w/%S<6O3S<7eQ<7Q;}Q1EQ3e!$+7$SQ!-87S!s%~!s%0!-8Qd!s$GS<8O1S<9O2S<!'r2%!#?1+UO2S<;Q1iQ1UQ!sJ%<O2S<!/?p&4Y!vd$!%P}%1L!0,7$<>O2S<?O2S<@!sO'!#zs0!sq%AO2S<!0@h&!$Z@+1!/F^4!05N=!s%~!s%-^!vgE!s$cS<CO2S<DO2S<!wJ%!$3u-!v3%<!0Qt$<FO2S<GO2S<H!|P$S<IO2S<JO2S<KO2S<LO2Q;}Q3eQ<:!$'G~!$'GRBQ!%&61A!$Yc~!$YcV!$D:~!$D:R!%/as7Q:0O7S<M!#WzI!$_v$=Q1b!}i&N!#B%&<O!$wxI!%0>&f1Q:4O2S<P!$7]$!sv%Q!#K>22Bf0!$w9+!y5~!y5\O4Q;}Q<=Q<L!s/$;Q<<!yI~!yIU!s%+Q!#RO1!#f{&!#e>,!#fa0!#Ca&2S<RQ;RO!#da&!#dL+S<S!zE+!#d-4!#c6&3!s<'\f6!#d$+O4!#dc'!sO'6!#dg/6O2S<Tf4!sY/O4f!%2j'O4S<U!{a[!#[/CQ!#[&%<Q;iO3S<V!#ZjA8O6S<WO7S<X!#\kv!#dn-8:!%h;,!t\99O6S<YO7S<Z!t\~!t\$1n!t\D:O6S<[O7S<\!t\};h!tTB;O6S<]O7S<^!#_W`!#j5$!us%7O2S<!#iA&S<`!t$C!#_S-!uJF!zB+kO3S<!#d=&!#^b+!#6tF3]!#^T$!#^L$!#^D$i3d4__x!-+[$d!#7B%B012Ci3e4__p!#_0$ei3f4__p!#_0$f!#3TA!#]?'53!#^=$S<!%Jl,!s6$cf8O2S<dQ1EQ<cf:O2S<e!s3&<O2S<f!#|T$!sT%gQ1lQ;s!s3%h!#E\&Qf6!#ci$<i!#]WE!#]]G3d!#9c$!s+$C!s8$e!s+$ff0Q3iQ46Q4<Q4!'zd,!'5~&!%vO%Gp!/fZ&p+03dp+03mp+041p+04Ap+05W!#^C%@p!#@n~!#@n~!#@n~!#@nz!#[VE!$BV'O7S<j!}TI<aQ6UQ!#A5'!#A2T1lf0Q3b!#RK$!/:9$Qf1!{=&lQ<9O2!#AA8`!y{'4E!#AB~!#AB_@Q<KQ;}Q4YQ<?!#K5~!#K5Y4[!#QZ&p+03e!#K9~!#K9~!#K9~!#K9}!}IF!$M4%ZO2S<m!#eT+!#KkT>O2S<n!}\a4Z!#q<$if1!sw$!}N84Y!yi~!yig!}Q&BQ<J!}Q$9Q<A!}Q~!}Q\<!$QS/m!#Ue~!#Ue~!#Ue~!#Ue~!$Vx-!#U&WtO2Q!#Tu949!xJ~!xJh!|3&EQ<IQ;}Q5pQ<D!|3~!|3S!-bL05W!$ZX~!$ZXV!${~~!${~q!|$;I!#9[UC!#R^'!$PEGg!#9A%CO!%%R9Q!xF~!xFZ!|#&HQ5FQ;}Q2PQ<G!#94~!#94Y2Q!$rE&3!#9/~!#9/~!#9/~!#9/~a!#B~WF!|IL!#9a5m!#Bt'F!#Bt92P!x~~!x~cO4!#|2%!s$'!#vj-g03UoS<o!#|<%N!#|</pQ8uO2S<q!$Uk$<qQ<9!$88'!#wS&<oQ<pQ8vO2S<r!sO&r!sO=95O2S<!/Af%<sQ<>!sO;6O2S<t!sO&t!sx>7O2S<u!sO&u!#5~$!sO8?O2S<v!sO&v!y+%2!#~I%!s$'S<weQ<weg03W9Q<p!#~L%4bQ1bO2S<xQ3L!&01%8uQ<9O4S<yQ3IQ!s@0v!s@&z!s@395Q<>O4S<{!s@46!sZ&|!s@47Q<CO4S<}!s@4?Q<FO4S<~Q3MQ<xO1S=0!$'W/=1O2S=2eQ=2Q1NQ5FeQ5Feg03XH!xa&O!xa-Q=0O2S=3eQ=3Q;}g03YWS=4!$+;%N!sX&P!y;/=5Q3Lg03ZeS=6Q3Ug03\1S=7!&FG%!'B&%5O1S=8O1S=9O3S=:Q3[O4S=;O4S=<Q1EQ!t3-!sx$Q!ss$Q=7Q!&KA%!/V2$!0?J$==O3S=>!sk&?O4S=@!skA8zQ1wQ1sO3S=A!s^&BO4S=C!tKB=Q1`Q!t>%D!s^&EO4S=F!s^B!&J0$!wH$G!s^&HO4S=I!s^BF!t>,J!s^&KO4S=L!uVG3XO3S=MQ6LO4S=NO4S=O!#}>$=PO2S=QO2S=RO2S=SO2S=T!#}C$!|1%:!|O$!$C0$UQ=9O!%Vv$!#sh~!#sho!#s#,!#qcD!#pID!#o5D!#myD!#lmD!#l5r!$LK$<a!#;=%8<O2O3S=U!#l=kp!#l53!s8$ep!#k}F<bQ<dQ<eQ<fQ<gQ!#k/+mQ<i!t{%!#k,~!#k,\fp+03op+043p+04Cp+05Y!#k,~!#k,~!#k,^!}\/!}t/!#D,q!#j<J!{U2=9!$V2&!-nvK!#Ct/<k!#5W%<l!#5W+!#j<BG!#Cw~!#Cw\!$S\+Q:;Q=5!&=C$=V!|u&!u_&=V!u_,O2eg03]=S=WQ=5Q=:O2eQ3Up-0g03^HS=X!#9e&;O3g03^eS=Y!#:-,g03_oS=Z!sL-S=[O4Q!sv&[O2n01!/Ib$20101eQ=<eQ;}Q=@Q=T!#:$+!'ZU$7L!&-]$=\!$Uk$=]!u+,\Q==!#:>~!#:>R5:!t}'Q9g!&0Q+=\!#4~0!#:f1!#5u2!|63!$kh42O2S=^!$k\/1!$//7!$kO&;!sS0O4!$kh5!$/X'3!$-}0O4S=_!$kszA!$em,!$gn+!$%cc!&LD1!/sj&O3S=`!t236WO8S=a!$i2E!$-5a3f!$-5+!$drG!$/MbX!t>,<W!t>\;dQ<Y!sdE!#@P,;o!#?B&S=b!#?G^!#?A1!#?8;!$am&!%s'%2Q5>Q:!+[f%S=!s/&Q1EQ;pf6!#Ox$;p!$bp$!s0$:!#Op$!$du$Q;u!#?V:S=d!#?_J!#?Y0!#?S/!#?P:Q=\f2p+040p+044p+04Dp+05ZO=p!#9O~!#9OS!%17$2]g03`LS=eQ7L!#?R~!#?R~!#?R-!$E&I9`!#??]PQ1l!&Ve&!#?78!$Dh'CO3S=!%q%~!%q%WO2!#?;790O2S=g!$m3'!#=5$g!#=5+O2e!#>>&>!#?6'Q!#?1+?O3Q!#?+/Q!#?#+?O3S=h!#?#+h!#?#5@!#?#$CQ=SQ;}Q9!/1-%!$Xo$s!#Qz~!#QzZ!zdY!&UK,:{!z:IS=i!t=&:CQ:}!z55S=j!$R1/C!#FH~!#FHXS=k!#3i~!#3i~!#3iU!%S{11s!#L=a!,HF&1!{q,!xt5Q!#3s~!#3sY!#L-7zO2S=l!%6^$=mO2S=n!#3w&l!uW,!#3w,A!#3w6B!#3w=BO3S=o!#3w+o!#3w5C!#3w$FQ=R!#Kx22N!#Kx%p!#Kx%q!#5i+p!#Kx~!#KxP:!tw'!u3&2NO2S=r!#K},p!#K}1!#_k6Q!#L'A!#JZ~!#JZ$<_Q6t!#JZ4!#II/!#E^~!#E^'6xQ!#EC'!#DX~GQ=pf3!#DX~!#DXrQ=e!z'$!#7h~!#7hNQ!#z'X!/LoJu!#7RO!sY$~Q1lQ6w!#7B3!$0K+UO2S=spB!#D>~!#D>l=O2S=t!#D>1t!#D>7D!#7E6E!#7E=EO3S=u!#7E+u!#7E5F!#7E$IQ=Q!s/$rQ1lQ2S!#D5~!#D5UQ6vQ!/X3,!0D>$!#gl~!#gl~!#gl~!}k~!}k'!#BR023!#BRS!}~,!'#@$3!#BI5Q!}x~!}x[!}v88O2S=v!%}E$!}v+v!uK,!}v-G!}v7H!}v>HO3S=w!}v,w!}v6I!}v%LQ=P!#B=+!%^Y$!tZ$8A!#fy~!#fyU!#AL~!#ALP;b!#AA~!#AAH1!#_y+!%D|$!#AP~!#AP-8Af1!#wK6!#AP~!#APV!#AJ$8>!#R4~!#R4~!#R4U:v!#^wc|!#Qr~!#Qrq!#AO9FO2S=x!#AO1x!#AO7J!#6W6K!#6W=KO3S=y!#6W+y!#6W5L!#6W$O!$G?%!%xJ%!#^j'3X!tV+!u4'w!s;$S=zQ!0Ls%3aiS={!tQ+1PQ8>O1S=|Q21O4Q6LO3S=}!#7>~!#>y~!#>y+!%wzD!%wMB!'Aq2!vf$~!#?>2!%wcM:}!#?F'!wp-!#JO3!#`U%!#D{~!#D{X;}Q=zQ=}!#HQ~!#HQQ!y-3!'6vP?Q6AQ=!$qG&!x5;Q=z!'6n~!'6nXg03bi!$Bp+>Q21Q!#e=~!#e=~!#e=]:v!$l+&3O2S>0O3S>1!#:HUS>2!#eF1Q:|!s{&3!#:V9S>4!#:Y~!#:YYQ9fg03d>S>5!'f='21!#:L%!/\j%!uN%6Q9n!$J`%>5Q4@Q1lg03dX!s]+!sU'!'U}%!0fq'>7Q21Q43!&Av&!st$8O<!~v~!~v~!~v6=!uf29Q6AQ>0!#3-B>6!'Bv~!'BvY>:O4Q1!+x:$lQ8>g03e:S>;Q1;f0O2S><O2Q1iQ><Q1mQ8>Q4@!2fX$>=O2S>>O2O2p+01lf1g03edS>?!sr+Q!sm%!vB$@O2S>A!sp$@Q>>O2S>B!#?m$!s<+!t-&!yE$CO2O2S>DQ9lQ>AQ>B!sM3!'\Q-3O1S>EO2S>FO2Q9oQ>AO1!&$4@>@Q>@!z_&>@O2Q>>Q>F!'_K81!'_KE1!'_K<1!'_K:!&;I$:zQ>=Q>EQ!'_;M9v!|p&>8O<OBS>GO<O6f0O4Q>!$m9~!$m9R!u@%!$:Q8=^!%A2/>H!$`}Z!#K]D!%r{'!sSA;iQ6UQ>1!#CA'!#DPB!#3+@<!tIT!%er,!#TuH!yD'!|~$:w!'+K$if1Q1mQ:w!|Y&I!#If+f1f!$~{%2Q:V!#E42!#T]$f0!}m&JO2p,1SfH!#~p~!#~pXi3g3Hx!%p#$gO2i3h2Hx!v1$h!|0%O8!$cI,!#y9-!#Lq1!#Lf&Q!#La0=mO1g03fKQ1QQ3X!#X5$!#Lm&!#O,%!#Ne0MO4!#O54N!#O5=NO3S>J!#O5'>J!#O55Oe!$ej1O4g03fk!$Z~/IQ3J!s{%O2S>KQ=;Q3IQ>KQ=?!s/'B!s/'E!s/'H!s/'K!s/'NQ3MQ>K!%f:2S>LO4S>MeQ>MQ8QQ3JQ3JQ<4Q1bO2S>NQ4!s-$OQ>OQ3JQ!s7$p-0f0!sM+p-0f1g03h:S>P!+7`&LQ1<Q4b!%kM+!$aj$V!$aj,f1O2!'qy$f!'p<%i1si3j1kn200113S!0m-$13i13ji3k1a!s?&k!s?'S13U!x~$kS>QQ3L!tm%Q3L!th%Q8wQ8xO4Q2@O4S>R!v%$O!sN690Q1`O4!%m3+S>S!sS<8zQ2`!s{+T!s{==!s{4U!sS=8Q2M!s{+V!tK=wQ8N!sN+W!sN@<!sN+X!sN@?!sN+Y!tn=F!uC4Z!v@?1wO4Q2!sN$[!z7$OO1S>\O3S>]O3S>^O3S>_O3S>`O3S>aO3S>bO3S>cO3S>dO3S>eg03iES>f!yj&!,VR$Q!++:$6fp,3FRf!#<}%6fO2S>g!#EW~!#EW~!#EW2!#EG$!&:$+!#EG:!#II,1w!'aL~!'aL[>h!#@<~!#@<g!#@#D!&38a<VQ!$ek5xO2O3S>!#>}H!sc%>iQ6?!#\n%!st%V!%[4$>j!#?>YlQ;s!#I5$k!#ag&Q!#?&$S>lQ!$^B$8xO2S>m!#cv'>m!&2['>l!sQ%n!#?P:!$dn+!$dU$3S>op!zb~!zbWO:Q!#:VCQ!$uB->p!$_,$>q!'uJ-O2S>reQ!s&'8QQ>OQ>QQ>SQ>dQ!#4t'1mQ5Y!$8h$>sQ1mQ1QQ5eQ5YO2!#Q$-tQ=]!#T6'4@!#6v'1S>up,4FRsd!#LK&uO2S>v!#5Q~!#5Q~!#5Q8>9!#5QN!vU'!#5V~!#5VZw!&V}$!1Ij%>x!&ZW+5!&U'$S>yO1S>z!&W;'SQ!&<E$5<!y+&v!sf-{!&W;,>|!&W;$!sB'}Q5L!#ns+>{!#U-%!'m,$!}V'S>~!&WC$!s\&?0Q1i!tZ&2S?!,HM$!s7$!sg%lQ>{!&WN0?2!&WN$!sg'3Q>y!uI'Y!&WN-?4!&WN$!sO'5!sO,>{p,1S!sP,6!sa$b!t:$bQ;0!$dw'!v6'Q7L!v5,=\!v5$!$gC'?7!&?a,;5!sc+!v,/?!1IJ%?7!v,0Q;7!sU+!us/!sU%lQ?7!us0Q;9!ti,!uC'=\!ul-Q;:!sH5?7Q7!,q&'!sV$!s:$!ua%!1LO&?8!ud,5c!xs-e!ud%!sN+9!xr-?:Q;5!sA,;!uj19!uj&9!xq1?<Q;7!s[,=!up19!up&9!xe2>Q;9!s[,?!xd-e!xd0@Q;:!sN,A!u|-9Q5c!sN,B!s_$!s=$1bQ;;Q;=Q;>Q;?Q;@Q;AQ;BQ;CQ;DQ!&]\1!#5?%!#59R!#4s8!$zD;1!%st4O!s/'Y!%s}0~O2S?C!s:'W!s+$XQ<RO3S?D!&Yt'!%t;'!s|2V!%t{3N!sq3;YO3S?E!sq5!#6g$O3S?F!&ZS+!%u0=7!sB1\f7!$mZ,7!%uB?7!$nG57O2S?G!sk=!$nW3!$nM'!sY1!sC/<T!tc>!$n[/S?H!$0UzUQ!$m@'S?I!#D'B<Y!sxB!%u\$4O2S?J!t'2KO7O8S?L!t2+!u@Q!&['V=`!&['2?!#q%I!%r=%:!uK,2eO2S?NQ9|O3Q>9O3!&[3'Q!&[-$=`!$nN&!$q=%2S?OO3Q?JO3S?P!#qZ'S?Q!uyZ!wfE!x]D!$qZ'AO2S?R!#H`G?R!x80!u:%S!u:[!#uJO?NQ9_!w18;iO3Q?RO3S?!xM+8!vv~!vvJ80O2S?!%3E&S?VQ<[!th_!vLJ?N!zL7<O3Q?UO3S?W!vA5!u`W;n!#NO+;i!&[W$?X!#O=M?X!|I%!sl,n!s/'!}#$?O!u+%>9O3!&d\+7S?YO8O8S?Z!%73fi3l4__x!1&@$lp!$>'-!#;i=5LQ1Ef8Q1if!#B60S?[Q>y!&\'+?!+p@$bQ1QQ;r!#I%+!#@u'f4!&[,$!#>^+]!#@Z-!$wV$if8!t42^Q!t$,mf7Q2`!sz/5O2S?_f9O2S?`!#B^'!s}/9O2f=!#Cd'!sr'f9!sj,6O2S?af:!#E9,!sd&mf6!#O/$?!tK&!s3%c!#S0'?c!u_1!sN$Q1Qf8!$z#$!sB'!s$%!t'%!uO'!-SB2!s+/!$ApA!%:U$3!27`$!+1l,if!#HX&!2d~$jfEO2S?ffEfLfSp,1SfFfMfTfJfKfQfRfXfYO?S?g!y\$Di3m!1TT$1!+JN$mi3n!s7%2!#ko$ni3o!s7&!&\u$!#UA$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$]i3p2r!&]_$pi3q2q!s2%q!sD$v!s+$w!s+$x!s+$y!s+$zi3r2r!tL%ri3s2q!s2%!$N6${!s+$|!s+$}!s+$~!sD$!&_3%!s+$!&_,G!s2$!&_$B!#VU?>p!+,68O2S?heQ!s&'!#VD+TQ>c!#VD'p!+Kt'!#d:,sQ>gQ!#_V~!#_VV!$1v=!$<D:X!#62F9`!#^I'!&]GR:!13E$mQ9!&}=$!&]E~!&]En!ydA8zO2S?i!'{/-O2S?jeQ!s&'!yb,UQ>b!#]$0!$`:$!#\}&xQ5t!#4N-Q=q!#\z'!#\m%gdQ>vQ!#X+&!,#o$Q!#Wk,G!#Qv,tO2Q8P!#TQ/!sZ,!#Qf-8P!#Qf$8P!#TR2!sV,!#Qa-!sV%lQ8P!#TS2!tb-!#Q\'t!#TT0!sI68Pp!'/d,!sX$b!t'$bQ;0!$p>'!#TS'2N!#W9,p!#TS$!$r\&?k!#W90!sc'!#TM/k!#TM%k!ue3!sU+!#TG/k!#TG%k!#W93!ti+!#W9'p!#W91!sH4?kQ2N!#W9+p!s:&!ua%!1vp%!#W6,v!x>-x!ua%!1w=&?l!ua1!sc'!ua0l!ua&l!ua4!sU'!ua0l!ua&l!ua4!ti+!xF+x!ua2!sH4?lQ5v!xD,x!s:&1!#Vs~!#Vs[1!#Vy+g03jVS?m!#Ue3LQ1bQ8^O2!'1g+!#V2'OQ?D!#Uz&!#Vb'S!#WW/8_O2!#Wz2?E!s/'CQ;!{X%QQ<R!#~h-Q;TO2!#Wg5!'32$@!sz,!#Wx4!u0+OO3!#Wl<!#Wi?;\f9!#V#29!#V#,9!#Wd?4!#Wd58O2!sh=!%G:;!tS1?G!tS>3!sa@!tS%9!tSA!'4W[!'1-K!#Tu$JO2S?n!#ME26?!#Tk+8!#F$$3!s8'8O2S?o!'13M!#Pu[<]Q!#Xu$!#P=~1!#X+0?nQ6>!#Wy,!#WP,!tTC!#U[~!#U[-nQ6t!tk&!#UB~!#UB%?V!&Pu:<O6!#Tz~!#Tz&!z[$!#Ta6!t#:!stAo!#^A/!sr+!#SX$!%cfn3li3t4__x!1W,$ti3u4__x!1WN$u!#SmJ!s%%!'0O&f4Q!'0G'9O2f5!#<n,!#T?$;Q1if!#lc0!#S-,Q!#Qq%p!#Cj/1mQ?_!#RE/!#S--!%LS$f:!sz;mf8Q2M!sm&af;!sm:;O2f@!#Su4:!#Su+7O2f<!#Sr-!sG$;Q!2Ku+Q;FQ1mf9!#Su%!u<$!#Su$p!uE1!sN$Q1Qf:!#V<$!#Su<!s+J!#S~M3t!s+$u!#T21?eQ?ff?!#Sx$f>p,1G!#Sz%D!#S|-p+05dOCp!#KK+m!s+$n!s+$!#S]_!sh$p!s+$!#SQA!sJ$r!s+$!#SE~!#SE[!+,Z6O2S?qeQ!s&'!#La+VQ>a!#SE-!+@z%!#SE,g!#SE~!#SE~!#SE1!+4LB!1YH$!+4LQ:j!|r&:i!#S:$!+4@~!+4@m!yYB8O2!+#:-O2S?reQ!s&'!yT,WQ>`Q!$?/2!'~\$!$?/'!yT~!yT[!$:K~!$:KPNO2O3S?s!#j4Ns!#[$'!$:=Z!$:3'!$:&+NO2S?t!#9%+t!{5%!$9x:Q!$9e~!$9es>q!'x_-O2S?ueQ!s&'!{4,XQ>_!{45u!{4~!{4~!{4~!{4+!&%0'!zvG=U!zvw<O2S?v!zv,v!zv~!zv~!zv=<!zv0weQ!s&'!zv,YQ>^!zv5~!#7+~!#7+~!#7+~!#7+8?!#7+$x!#7+Nx!{4w?O2S?y!{4,y!{4~!{4~!{4=?!{40zeQ!s&'!{4,ZQ>]!{4,>sQ>tQ8B!#k-2s!#k-&>xQ>|Q>}Q>~Q?0Q?2Q?3Q?4Q?5Q!$A44!,[B%!#f>+!'wu'5<Q8AO!'wj&!#f>${!#f>0!sc'!#f>/!$D;%?{!#f>3!sU'!#f>/!$D%%?{!#f>3!ti+!#k;'A!#f>1!sH4?{!'w@-8A!s:&1bQ?8Q?:Q?;Q?<Q?=Q?>Q??Q?@Q?AQ!$>]~!$>]n!#f]+!$>]3?C!#fJ6RQ<R!#ec+!$=O/!$:oD!$8wD!$6FD!$4T~!$4T06?!#]w<!$-th!s+$!$-lK?[Q?]Q!$,J31wO2Q!$,6,!$'BrQ!$&`&pB!#U`~!#U`~!#U`~!'YU8O2S?|eQ!s&'!#6v+[Q>\!$&#3!%4n$>=!$&#%!$Xh%=O2Q>:!#Uh~!#Uh~!#Uh&!'`EB!%4^$!$%|R;wQ1lQ>I!$%t~!$%t~!$%t&?!#Ww$!%4S$!yL$}eQ!s&';x!yL%!'_F8g03kBS?~!#=Y&p!$o7%>RQ>eO3S@0O3S@1eQ@!%4q$d!$o+$@2Q@0O2Q1IQ@2g03lNQ1{g03m[Q=0Q3M!$uo%<4!td$3IQ<4!,z<&!$`P$@3Q3MQ<4O1!'_~$1bQ3E!s/&1L!'UQ02!'UQ3!s5$8;!'SN:!-$w&!sp4!'VC12!s832e!sy=!t#@!sp2!s/'=8!sp?!-&V0Q3Mg03ndO1O5S@!$sl$!s%$9?O1S@5O!vU$6Q6LQ3IQ3U!s/UMQ3U!-'n1@7!uG$>!wP$Q4l!wn$|!#{g$!s<2!,<>'@8!sD598!sZ1!sJ8@!s~79B!s<8D!s<8H!t45M!s4'!'e#6S@9g03ooQ3BQ<6Q=1Q4!~Z$8UO2Q>LO5S@:O7S@;Q!{N%<dQ@<g041Ap,2fxQ1{Q@4Q@6Q@7Q@9!si&>Lp+05SQ8UQ8V!$j/$Q3!-@M&QQ3Dg042RQ8{Q3EO1S@=Q!{f,}!{t+@3!s='w!sF,20!|</21!s40=!s40>!s40?!s40@!s4/8^!s4,!2:g$1Q80!yd%>O1S@?!sD&9B!s/'8!s/'D!s/'H!sv-d!t+0e!s40f!s40g!s40h!s40i!s4+9G!s=-k!sK0l!s4,yQ90Q9G!xo%!sE&n!sS0o!s40p!s40q!s40r!s40s!s40tO1!#4H+!s$aQ3Ig043aS@@g044m!&b9%21Q@?!'hl$@@O1O3S@AQ@5!tR$xQ!&ix'!&ig'!&iV'!&iE'!&i4'<~!s/&!&i='1}Q<F!'j0%!s=/!#NP%!sB8~!s=820!s=9!sk92=!s=9>!s=9?!s=9@!s=88^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=%!&q@0!s$cQ3IQ=6Q=:!s/'>!s/'A!s/'D!s/'G!s/'J!s/'MQ3MQ=6!}o%B!s~1M!%9]%=6O2O1Q@BQ!%9p$>OQ<4O2S@CQ3L!s4%Q>!,QZ+!un$!sB0YQ9H!s=6XQ9D!s=6WQ9B!s=6VQ9@!s=6U!tF>TQ98!s=6S!sY>RQ8|O!#4|$C!#6279S@DQ;!-KV&6KQ3Jg0469S@EQ1d!'{Q$2S@FQ3LQ!s9,Q!s[$O4S@G!#E>%Fg047H!#=&+6L!#=,%@:Q!'|A&8Q@GO3dQ6Mg048OS@HQ16!1Sm$!1EN$1!'z%$6f2O1f!-qb%IQ1bQ>;f3f2O2!s/%!,W&$@I!#Rl%!sI+2f1!sI%!%<d$!sc%6f3O1!sA$!#SD%S@JQ@I!sB&4O1!t$$!sB&g048mf2!tJ%f0n20!%@_&12!s-%0i3v2b!%Lt$vi3w2b!2_<$w!s+$US@KQ!uM4@JpB113v!s+$w!s+$US@Lf0Q1;Q3CQ1PQ3BO1S@!-/Z&3BO!+X5&>;!sK%!uO$Q1;Q@MO2O3d!,cQ%9f6f5f4f3f2Q6_Q@2Q@0Q@2Q!#JR'!%+L$T!%+L-@N!+Z3'6f1Q@;f0O6ON!-Qm+1Eg049QS@OQ@Ng04:\Q@DO1S@P!-Q:&3TQ!%EK$3Vf0g04;fg04=4Q<6g04>BO2Q@P!$Bi$[O3S@Q!uC$<Q1J!0dJ%@R!+$x%!/Um5!tM%?KS@!++O&RQ@NQ@!|j$!-SB8!/XK%5!/XK&!s@%f!+$^&!u;$@U!u;&TO2O1g04A]S@UQ@N!s_$g04Bj!sG&VO3!sn$!3VC&!vH$!/Q}/1EQ@O!vy&U!vy0WQ!vC0!up+!ug+W!ug8Q!ub+SQ@W!ub@U!ub&S!ub:WQ!uX%Q@UQ@W!sy&!uI9!-WOX!/YD%5!/YD$S@X!-WR4W!-WRaU!-WRC!/YG?5Z!y{%Y!w-1O!-WUG!xL1W!xL0Z!xLCY!xLBUQ@Z!xL@!2Cn%5U!xL:Z!xL/Z!sy&!xL3!u80X!u80[Q@Pf1!u851J!#6V$Q!vS3!u50VQ@[!u55@X!tv+1!tv'[!tv/[!sb&!tv1!z<Y!0xh%5!0xh$S@\!z<5[!z<bY!z<D!0xk?5^!z<%]!z<V!w|+Z!'3s-@Pf3!wy86!%X}$!tD$]!z9BY!t$&[!x~0^!zL@!2>}%5Y!zL14!xT'^!xT/^!sP%!xT3!u+57!z#%]!t{>Z!t{&\!t{0_!z:6\!td+5!td'_!td/_!su%!td0!z8Y`!v'&!4{V$S@`!z85_!z8b]!z8D\!z8@!4{eZ!wg29!ym-`!ymB]!wp&_!wp0a!ym@!2;9%5]!ym18!x/'a!x//a!sP%!x/1!tP/^!tP&`!tP0b!yB6`!t9+9!t9'b!t9/b!su%!t9-!y@Yd!uV&!4~n$S@c!y@5c!y@ba!y@D`!y@@!4~}Z!w<+`!w<&b!#4W/!xc>!0|N%5a!xc1<Q!+E;-c!x20d!wc/d!sc%!wc0!xK/c!sy+=Q1P!#`l%eg04D3S@f!ty%=|g04E;Q21Q@>O2S@g!ss+S@h!%nZ'!s~?!ty+d!ty0iQ@=!ty+i!t<%@A!ty9!v3-e!v3&c!v31>Q@eQ!u'%cQ=|Q!tv-!wx%ef0O1Q@hQ@KQ!#Jg'FQ@e!#J_&E!#J_2F!#J_+e!#J_/!~U'K!sM$E!5ey&;!sj$dO3Q@eO!,QJ$<Q@e!y[$!uB9!0tf%5!0tf$S@j!uE+@f0!uD&e!uD'S@k!uG&i3x1b!w?$xf1Q3Ff0O6!t1;!/]n%5d!vM1?!ur$!t/$d!vM2g04F8S@l!}|V!/UR%5!/UR95!/URa5!/URC5!/UR?5!/URUf@Q@l!uxMi!ux&g!w51BQ!5U&'!v12h!v1bf!v1De!v171JfD!#:Q,k!v7MQ@k!v0,!v#=h!v#&f!v#1A!z6,f!{?,m!v87g!v8YQ@m!v9&!556-!/z0BQ@mO8!v\1Q@mp+05d!tS&!/tc8Q@mO!/ta/Q@m!2ts&!w51C!w5-!56>E!v@%;}!#6X0!#3#,!vg$k!vW7!v|%O3S@n!v]S!tD%@k!v`&!1%-&S@o!vcIkO8S@p!vf3kp+05c!vfBk!vf3k!vf%S@q!~'1^!vc&!1&35S@rO2S@sO2S@tO2S@uO2f0Q;}Q@nQ@ug04FR!vC'!'QW$@oQ@tg04Gd!vCC!t{+!3aR5!w9%e!vQ'!+gx$5bQ:zOB!t4$pQ@sg04ID!t4`eQ8>Q@gp+05a!$/#~!$/#Q=iQ!&~m1ZO!'i0~!'i0X9]eQ6_Q4bQ21Q4!38a%!&4I$!-h1$S@v!&=&%!#bt$w!&A-~!&A-PQ>2Q>4!'2&/!w%~!w%\1lQ>>!vb$S@xeQ4AQ1?Q@gO2S@yg04Jc!#Dt+zO6Q1!&-B&8>f0O2!,cV%!&8}&@y!$lE&Q3!w}$@y!w}$!sX'!~y${!&-T$@v!#67&3Uf0!t4$!t/$!sR'!&/H'!&9p$Q!&9d$!sd'>!t`$|!#M:%!s;'!&9B$@}Q9lQ@{Q@|!sA,!&8~%@{!&8~Af2f2!#E4$!#kO$>Q>FQ!&6t,@!&Lc%!$@,/!&5N8!s+%=^f2!%#>,2Q5|!%#3D!%NgW!$Ps$_!,0}$@~Q6AQ?O!$PqG?OQ6U!sg&@~Q>0!%Kd,!$DY+!,1'9D!,1En<_!u,Z<_Q9|!u,/!${l95O6!$S?L!s2$!$Ef7!zd$:|!{j,>!#?#$4qf!3^9$EQ1l!#q`%!&7N%f2Q3g!|+%!,%C$!#;L,!$Ea,!$tS,!sn'!0Xp'!,%X$if5Q3p!t=&!sH's!sH4u!sH2x!sH4|!sH1!&e\&!sH,45!sH28!sH4;!sH2>p,2z!sI1!'pe$!3`z+O!#^n%1lQ4\!sN,1m!0[t'!v<$,1Sf5f2O!$Ex$D!#4^$pB213g!s+$hg04L9SA!5s=$!0@w,!sl&4!s>2p!$E9$!s>4!15\1!sC3s!sC?!0vf/!tU3!vm&!0lA$!sC3!&iq':!sC6!vc'Q4EO!0C7$!s$1f1O2eQA0Q4s!s1$!zl$hi3y2x!#4{$y!#@R%qQ@rg04MGSA1!#@UVQ1Tp,2HHQ1}!$15'9fg04NeSA2!s<-!x3$Q1j!%{A,A3!&Pe+A2Q4@Q1ig04O=SA4!s`$jQ6!$23+!%xR&>7!&PM~!&PM~!&PM5TQ6U!%{IEA3!%{7~!%{7XO4Q9fQA2!wg+8^!xR&!%}C+3?O1SA5O2SA6!xZ5QA4!xL6Q8^QA5!#Z^%!sb%!x`~!x`~!x`8>9!+,;+!uS%8!xkD!&V&~!&V&YO4O@g04O_SA9g04PlSA:Q3KQ1}g04QHp!4jF?A;!#4x+1jQ1jO4SA<O4SA=Q!sm&!y+&A;Q!s?%>O2Q!#4Od2=!zq'}Q2=!#4@'4ZO2SA?!z_:!#46&2=Q4Z!&]^&!sX$@!#47~!#47~!#47:!+QI'!zJ=?!#47~!#47a2=!#42'4Z!|l&A!xD9!x;%A@!#3s%!#3h~!#3h~!#3h6<mQ6UQ!#3]EA!x9~!x9\SABO@QA9Q!~j+2=!~e,C!~ei>!~e->!~e+<>O2SAD!~eC>Q<!,t[&!sX%E!~e~!~e~!~e>n!yRDD!~e~!~ed>!~e+<>!~e&F!~e:!x;$AE!~e~!~e~!~eAn!~eJF!~e~!~e^G!~e3>!~e,H!~ef!#?H%!#>Q+!s7+!#FD0!#>%$I!#F<K!#9P&!#F1~!#F1~!#F1:!#>ZEI!~s~!~s]!#9G'>Q!#96g!y>'>!yO3>!yO1!#8k$J!yOM!#4:%!yO~!yO~!yO>!#9DDJ!yO~!yO^G!yO,!#3xe2=!yJ,!s2$!#F$'!y@%K!#F$A!y6~!y6~!y6?!#F$$!y6FK!y6~!y6fC!y6$g04Ra!#xX_k!#xX+i!#xX~!#xXc`!#xX~!#xXf!#x5~!#x5e!v^~!v^\@xeQ@y!#va$!#|@-4qQ1lQ@v!5HG/!-BE$AL!#wE&!w4&:GQ!/Mv+!w:X:OQ!/Kkg:QQ:RQ:SQ!/Jc&Q!#\]%!',Y?;]!#vwE4!#tbT!&C%-;iQ?OO3SAM!s-$Q6!4d6,!slA!/Ir$AM!#vwL!%2jD!st+!sSA;iQ!,m6-!#utN3!wA-!yb%>n!#uk$lQ:3Q>l!#r}'lQ>3Q1Qf2f!15Q%lf2Q:|!#u_<3^!&mM/1SfQ!/Jw~!/Jw^!s+$Y!s+$Zp!}#%!ui&>!|g%ALO2!}7+!$49$Ci3z3A5!%;t$zi3{3A1!s3%{i3|3A1!/wd$|i3}3A0!s@%}i3~3A0!s@%~i403A!/L8$40!$6-$f:f1g04T@f1Q3ZQ3ZQ6Mf0O5O2i412HrpB014!4MR$0O!',E/O4i423Hms!su$!'PA$9i434__rc!s:$3!sc$2i444Hinv!s4$4!4q6&1!4q6$10!4q6'!t3$9i453Hf!tF%5!sSE62HR!sR$6!sRC!s+$3!4r]1!sL$13:000i471e!u-$7i485Hacc!uQ%8i494Hac!uK%9i4:4Hsok!s4$:i4;3Hfb!s3$;i4<3Hv!s3%<i4=5Hpin!sk%=i4>4Hsc!wC%>i4?4Hsc0!s4$?i4@3GA7!s3$@i4A4Q144!uL$Ai4B3_!4Py$4B!uY+0!v,;C3_!4QB$4C!u`7!sS1D3_!4Q\$4D!sSEE3_!4Q}$4E!w\EF3Q9!u&%F!sSEG3Q88!sS$G!tUEH3_!4SA$4H!sSEI3_!4Sb$4I!tUEJ3_!4S|$4J!t$C!s+$7!sy?!{r%K4H17!u~%Ki4L5HSPL!vb%L!t1+0!t1G!sL72129!$Y=W4!$b\%4!3z[94!3z[a4!3z[C4!3z[?4!3z[We!y'%i4M2A!w9%M!w&Ci4N2A!|<%N!wVG!y\,!sL@!yUR!z}=O2A!z|%O!sREP2A!z{%P!sR?2!tr'Hi4Q3SST!s3$Q!t,ER3SPB!sS$R!uTG!vH-1!vH~!vH+S3SSS!sy$S!sSET3RTC!sS$T!vJCi4U3C!#<`$4U!s+'014Ei4V2MP!s2$V!t@EW2M!tl%W!v5HH!w%~!w%\X3Hsc!sy$X!sS'!#5O<Y2H!w$%Yi4Z3HG!#=9$Zi4[2MF!s2$[!t@E\3H!5k?$4\!sSE]3HRD!sS$]!sSE^3HR!tn%^!sSC!sF+!~P?D!sLHE!sLHH!sLH!xk~!xk1!x>%_3HS!#:W$_i4`3HRZ!s3$`!tzCi4a2H!#3>$a!yL+!#:j9i4b2C!#B_$bi4c2SG!s2$!#BT$ci4d3WG!#At$d!uy%!uY%!u92!tW<e2W!yc%e!w#Hc!sLC!vSEf2DA!t~$fi4g3HHI!s3$gi4h3Hfl!s3$hi4i3HFK!s3$ii4j3HKF!s3$ji4k3HIN!t[$ki4l4HOU!#7U$l!ucEm5Hstrm!sU$m!{vEn3H!#8+%n!sSEo3HH!|x%o!sSEp3HPV!sS$p!sSEq2HW!sR$q!sREr2H!#6Q$r!sREs3Hsp!sS$s!w|Et2Bx!wH$ti4u2S!#5I$ui4v2Sn!s2$v!yVHt!wkEw3Rh!t,%w!sSEx3C!sS&x!ugEy2R!sR%y!sREz2C!sR%z!sRE{2R!uz%{!sRE|2C!sR%|!sRE}3Rxl!sS$}!sSE~3C!sS&~!sSD502RepB0150!sRC!sx$b!sxE13Cos!sy$1!sSE23Rt!}<$52!sSE33C!sS&3!sSE42Rt!sR$4!sRE52C!sR%5!sRE62G8!sR$6!sRE72G1!sR$!#>}D582G!s2$58!sR?!}9$593HX!yR$59i5:2EG!s2$:i5;3P!5#G$5;i5<2P2!s2$<i5=4HFR3!s4$=i5>3HAF!s3$>i5?3HDI!s3$?i5@5regs!tW%@i5A1X!s1$!#]5$Ti5B2m!t-%Bi5C4reg!xX%Co").
Qed.

End Walk.
End FXG.
