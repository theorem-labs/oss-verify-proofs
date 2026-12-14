(* DGzA_DX: the AU deflate() walk lemmas sh_top_leSX, sh_bot_leSX, frame_spillDX, DI_st_pendingDX, dsl_upd_gzindexEX, BR_st_gzindexEX, DI_st_gzindexEX, spill_keepDX, szwrap32_nzFX, t1a_skipNX. *)
(* DGzA_DX: the run-split helper of DGzA_D: its lemma t1a_skipNX. *)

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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DGzA_DX () := KReplay.lz_vm "#%ceI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul8not!v,82eq!v+>7div_mod!uO=sub!sC<6modulo!sc=add!uIG!w:=3mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+4!sL&9micr!sP$9SatDivModCZ_div_nonneg!s,&C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees2E18DSLayout6p_strm!uf<>pow!v5$!tB%!yI84True!yK>:pow!u&o=p_pending_bufC:!syZ8ZlibSpec6zmodel<DeflateState>ds_lit_bufsiz!~a-!un$9Datatypes4list02I!x'5:ZM!s1';!v/%!tk$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#4E?!t_L2!vP<3nat!sEC1!vBN2!sRN1!x6B1I!sFA!x&76VarMap1t!v;8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!waC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x+8!t|37!sJF4K!uHL1!{=>5PExpr!t@8!sI2!{b?N!x/8!t]13Op2!yz?!v\$!sF=6option!t78!tx23!sIE!slF5!sIE4!wnF5!v7I3!sMI5!z[<8B!t@&!sH6!~P-CZ!sT$Checker_soundK!#@y:!~P>bool00K!sFA1!tZA=!tZ0!sR6!~B&4f!},5!ts%5False00!#<$^:SymEx2Expr6szwrapC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI45stdpp9bitvector;definitions2bv!#H#3!{950I!#=<w=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF!t%p!u/+5FRMSD!t$w4SPL!t#x7SPLD176!t&n6DGzA_95EXSP0!s~z1!~S_6MemRel4cell!tnoSegs6a8s6a_segs!#HMx:ds!#IZ&C8!t/[PropExec4getrK!#4tC1K!#LK<1C!se@4BvWf!#7Hi2zw!vry9ds_gzhead!t-yC!wz,_buf_size!y4}gzindex!t/l8GzHeader8gzh_hcrc!#7=rApiF6a:gzx_cellsA!u2zt!#Vq-!#XR3opp!tF{ime!t%u6gzh_os!t#u=gzh_extra_len!x[y8gzx_buf!xYv9!u5+!xZ<4land!uO~str!{&{na!ybw;gzh_commen!#d':x00I!#7nZ4LibA5ExecF7mstepsF00!#:]emkst!#=Xt7s6a_rom!#?Je9!s7$_out!#Md<prod!#Md>!sF$1!#8~x;set!#9#s!t05!#@?&!#D;x2!wo_9!#?F$Tac6reg_in!#R5A2!#M`w<region_facts!#g1g8p_windo!#Ai}w!#@W$!#k3iprev!srk!#CQ|<ds_hash!uqeZ!t}'zp_ou!#?~<6of_natC!#VG;length!#D~ycs_out_rev!t/y7ds!#pu$!wtycs_avail!w$$!wtg5zp_in!t|l6ZIface7arr_len!u|y8cs_input!#4iw5dsh_K!#ZHx6dka_fr!u-x9dsh_flush!u2~hiC;!t'h7!z=%A:HIGHMEM_LO!{6\3D6S@DeflSlow6_1_free6wf_lbs!w1x6dsh_wf!#A9;3nat!#q1,5Lists4List2I!#KFy;gzx_r!#P|%!#?}nKitDA@disj_zrf_of_gzxD!#S8}apartA!#F&e<!u'$franges!u#y<!w<$egionsA!#rLC1!zKsPremA8nul_lenA!#LV8or!#mh]!|h+BlkApi6!|h$3ZRF!u@x7gzx_shA!t'x:aslice_ok!yr]!#O],3rng!#5ajShadowA3shz!#;w[!sy,6DAUImg5pseg!{]o8Callee6a8!sS$wi!#4xn9!t'%F6a<win_shad_!w$n!#9c%8amem!s~n9!x$%WrA3shw!#Fp24Znat5Nat2Z9i!$5m&!$7bBmod!$7b0!#}+E6!sJF3!#8ct6shz_mD!t#u9shz_shz0D!$?w78eq_ind_!#|S+!w7+div9Zplus_mod!}Ur4shz0!ucu7cell_m!ua97and_i!$$c:or!$5t3!s@,!#oJ82ex01!t986!vt%!$+VD6C>!uzl7DGzA_DX3FXG4Walk=!$$C$32_nzFX!#>C^7BitsLib2BR!#D2w2Fd!s~yRZ!#X0}!#Y8}7ds!#XB$!t+|head!#DFe5cells!#RQwge!#TDh;zsl_scalars!swh9zsl!#S:s<!#DH,a:zsl_outA!$,ao!#N2,RZmisc!t&x3CST!v6{5rod!v1z3GDo!{vf6mapped!#6kf6BR!#]0c!#c}&;d!{jj!sw':dsl_array!~[m9TreeM!s0$tree_len!t{i9dsl_pendA!suh8dsl_SIZE!#J/nRtCellsA9rt!$$v&!#Pw^3DS68ds6!tv%!#5Lf8z!ul'!#D9h6StackA8stk_!#D<m5AUB218Ck6aStmt<ck_tabs_!#EGq!$>0-r!#N}p!t%-!#rX%s_amem!#5Mw8!#4^$_i!#Mb5;ZifyClasses;rew_iff_rev!#Fq2Peano2lt!siB5mkrel!#O?=6inj_l!#o3<3fs!sC-!#a?$7ListDef3nth!s_=snd!$9@@;bv_unsigned!#K]t<ds6a!$8S%!#OIu=!t,&indexD!#:ce:fields_nth!#8{ll!s1$!#7#lvals!#g<69nth_error!$1X<ones!sD<9land_onesK!z':6Forall02I!w2_!$#B$8sidecond!$Pz`!st+c_deno!w-`!$%++3mkE!|d=app!t5i6NoVals!ssi2F0!usjF0'K!xOo5!st_!$F%,4e!$\W$!sto3!stp:!stp1!wLp1K!$Y{?5Instr;branch_!sX&!tNo3!stf6!#>V$!uBV!yLq;!stp<!uDT6!~Hi=symex_read_le!#8g<mod_small!#@xA9and_morph!sOB6eq_iff!#ep8!#BL$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#CJDapp!$gxC!$t<%5!sOK7!$C5d3rdnC!zLi2ed!$f#:?!s<26BvBase=bytes_le_to_Z!#Hwn!#jN$Sym6sh0_r!#dUx8apart_ij!v_`FillWinMem5!sv$!#Qv_!#{o3:zr!#~[&!uzn!#jR$R06DGS_lG!#CwB1!#C%e9scs!#C&n=!tj%_of_rev!#ng73and!u2a!t=,7pins_okI!#8Hn!$puj2vv!u\i8vb_go!#Ejk8f!sup7rg!su$I!#?0l!#KCf7flat_ok!sqf6sok_ok!~HtDX;sh_top_leSX!#84J>Riscv!sE+8store!u_b!x<,>!#?d$!s{'I!#YT8!%7P5!#Y13e!#=TA7!#Zc%!$J,<to_na!#4Gi8!zd&!{[]!$2A,6acc_in!sqg<rng_acc_litZ!ua_7!ua%F7accs!x}b!sr'8run_accs!#JDe3cfg01!#3'e5aview0!#S^i;entry!$~z$!vQg<!|N$F!%,H%!ude9sym!%$h%!v[g6s!uf$00K!srm!tfg!u]-!#8Kf3run!%O,=N00!#eX@5bv_eq!#9|fregs!#9|j_reg!#=Kjchang!#xi`!st-sr_pi!#uv`!~<'sr_id!vMginv!w?i4s_pc!snf9mem!#H:d!vF+_lo!%%N\7CatExec6wbytes!#PpRZ_to_le_!sc%!uD_!#lR$>!s7$!$_f%fl!$9>~?DI_s!$lx'EX!t:~!t:'!$m&%DX!#r'uAF_!x1%_ZD!x|dD!$e7$_!xMs:in!$Stu!uy'frame_keep3D!x<~k<spill!t7$DX!$EV;tra!#5_g6s!$9'c!#7G+:!$rO$_sub".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   
Local Ltac symex_read_hook ::= sh_rd.

Lemma sh_top_leSX : forall x, x <= 2 ^ 64 -> x / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof. intros x Hx. assert (x / 2 ^ 3 <= 2 ^ 61) by (apply Z.div_le_upper_bound; lia). lia. Qed.
Lemma sh_bot_leSX : forall x, 0 <= x -> 0 <= x / 2 ^ 3 + 2147450880.
Proof. intros x Hx. assert (0 <= x / 2 ^ 3) by (apply Z.div_pos; lia). lia. Qed.
#[local] Ltac symex_auto ::=
  try solve [ lazymatch goal with
              | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (sh_top_leSX x); lia
              | |- 0 <= ?x / 2 ^ 3 + 2147450880 => apply (sh_bot_leSX x); lia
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
  | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => first [ apply (sh_top_leSX x); lia | side_closer ]
  | |- 0 <= ?x / 2 ^ 3 + 2147450880 => first [ apply (sh_bot_leSX x); lia | side_closer ]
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
Definition dgCCX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32_z; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending] [].

Local Ltac run_genC pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCCX in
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

Lemma frame_spillDX : forall m (regs0 : bvmap 5 word) (a : Z) bs,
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
Lemma DI_st_pendingDX : forall m1 m X v a, DI m1 m X -> a = S + 40 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_pending X v).
Proof using HH. intros m1 m X v a HDI Ea. exact (DI_st_pending _ _ _ _ _ _ _ _ _ _ _ HH m1 m X v a HDI Ea). Qed.

Lemma dsl_upd_gzindexEX : forall m' S' p' ds' v,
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

Lemma BR_st_gzindexEX : forall m s v, BRmE m s -> BRmE (wbytes m (zw (S + 64)) (Z_to_le_bytes 8 v)) (set_gzindex s v).
Proof using G HH. scalar_headE dsl_upd_gzindexEX. Qed.

Lemma DI_st_gzindexEX : forall m1 m X v a, DI m1 m X -> a = S + 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_gzindex X v).
Proof using G HH.
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BR_st_gzindexEX; exact HB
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
      | S + 40 => eapply DI_st_pendingDX; [di_peel HDI | reflexivity]
      | S + 64 => eapply DI_st_gzindexEX; [di_peel HDI | reflexivity]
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

(* the frame cells across the stores: outside the frame (frame_keep3D), or a spill (frame_spillDX) *)
Local Ltac fr_peel HFR :=
  repeat first [ (eapply frame_keep3D; kit_side)
               | (apply frame_spillDX; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HFR.

Local Ltac splits_and := repeat match goal with |- _ /\ _ => split end.

(* a spill cell (SP + k in the spill area) across a store outside the stack window or into another slot *)
Lemma spill_keepDX : forall m (k v b : Z) bs,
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
                    | apply spill_keepDX;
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

(* a nonzero loaded int stays nonzero once sign-extended (the beqz on lw) *)
Lemma szwrap32_nzFX : forall x, 0 <= x < 2 ^ 32 -> x <> 0 -> szwrap 32 x mod 2 ^ 64 <> 0.
Proof using G S ds p. ltac2:(KReplay.run1z (kr_t_DGzA_DX ()) [] "##^ap%1p%2p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002\S16g003:S17g003_S18O1O1S19Q16Q17!s%1!sB&:O1S1;!s2%<O1S1=O2S1>O2!t5$4DS1?g004]S1@Q10f1Q13O3O1g0057S1Ag005XS1Bg0065S1Cg006US1Df2Q15Q!tH$g0072S1EQ!s%,!tJ&F!s,%GO1S1HO2S1IO2S1JQ1>O2Q1IO!sj,!u$$!tm$KO1S1LO2S1MO2Q1?Q!tf$Q1M!tg$S1NO1!s9'BQ1CQ1Df3!sr&!s|'S1OQ1Dg007WS1PQ1Mg0084S1QQ1OQ1MO2O2!s`$!s3'O3pB1000g008QS1R!s@'Q14Q13!s1$S1SQ11Q12!s7$C!tJ,4!tJ4T!sW&U!sg&U!t4&!t2+98S1VQ!sN&!sI$!uR$2!t/$!s4%!t/-5!t/4W!t/&XO2!t_$X!sd$!t//_S1YQ!sN&Q1N!vN'Q!s|,6!s|4Z!sT&3!v+-:ES1[Q!sA+!so+!tm-7!so4\!sT&\!so'!tG$!s<'!sd18!sd2!sK,AQ1Df9!sE/!xx+>!xx&]!xx,Df:!tL&^Q1DQ1P!sL$QQ1^!sc$O!x^%!s3'!tg,R!s;'!xY'>O2S1_!xY1Df;!t'&`!sG&a!sW&a!sw&!su'VQ!sI&!sD$>!xD0>!sr&<!sr&b!sr&cO!x4%c!x40Q1YQ!sI&Q1]!x/-Df=!sg&d!sD&!ww+Q1[Q!s<+]!wr-Df>!sZ&e!sD&e!wb0!s<'!sT'?!w=/!xv$kS1fg00;\S1gp,1pO1!}p-!~N,hO2S1i!uG&3Q!sR'!s7,iO2S1j!s4'Q!sH+!s@$!ur'!z=+<hS1k!t4$h!wh,9O2S1l!si'!s?-i!sf1!sH'!sV$mg00=PS1ng00=lS1o!s|%f1O3pB0000i202HapB0120Q1mQ1nQ1j!su+!s;$!tX%=O2Q!tM,!s4$_!tE1!sc%!t0%=!t0,!t&12!z+'!t21fp,1SQ!va,p,1SO2Q!vQ-!sG+!ud3fg00>PS1p!vp-!s\'p!wN,!wC/p!wC<Q1f!}[$D!sK-Pg00?cp,2dsO1!xg$:O1!|j%6!xp%2S1q!tF0q!t@3q!t:A!x|+!#:l1FO1!s$+!t=0r!t=0r!t=3r!t=?!vh%!t82E!s+1E!s2'!{G&s!tW-1!tc;t!tc0t!tc3t!tc8!yt%H!yt0!s4$!{C%I!sV3!y|/H!y|AI!y|3!t:%L!t:0!s4$S!t2=L!t2AM!{07G!{01GO!{03G!wfBG!wf4s!w;;u!w;0u!w;3u!t88!s%0g00AHg00AhS1vg00BTS1wg00C@S1x!sF%CiS1y!s1%DR!s-%E3!tQ+zg00EQS1{!s@%F:S1|Q!s%-g00FYS1}!u7'S1~O1S20O2S21O3Q!t4$Q!t/$Q1zQ!sn$Q1~O2S22!sE,!s<%|Q!sn$2S23!sX4}O2S24O3!s$%Q1w!sa320!v\%!s<$21!s/'2Q2!sZ&g00G8!s='3Q24!s9%dO2O!#De$HPQ1vO1!s=$I0!s2$g00IPS25!sZ$!s+,g00InS26Q10f4O2f5g00JLS27Q10O1O4f5Q!sC%2O2O4f1!sb/!s@&5O2f5Q!sX53O2O4O4g00Jj!sB$g00KHS28g00KlS29!s;'LWS2:g00M6S2;Q2;g00MVS2<Q28Q!sL&Q2:Q!sB$Q2<g00N6S2=!sB;ZS2>!sB:O>S2?!ul%OiS2@!s1%PLS2A!wB$9O2S2Bg00PoS2CQ1<O1O3S2Dg00QMS2EQ!sN&3O2S2F!uR$R4S2GO7O6g00RTS2HQ2;O1Q!tQ9Q!tL'S6S2I!s1&YS2J!s|$7!#=B+O2S2KQ!to$Q2BQ2CQ1G!tZ%LO3Q2EQ!sd'T<S2M!sL$DQ!sm&E!#8H&3!s8'FO2S2NO3O4Q!tz$8Q!tu+!w$8!s=<!w:8!ub@!u:1K!u:%O!u8$F!t]'6Q!vTJT_!sr$NQ!u|0Q!uw&O!ue';!ur/8O2S2P!urO!u[WK!uH<!{%;UB!t5VFg00UfQ2K!t7&!tdCg00VMQ2D!tf'7!tf,!u\WP!u\2O8!s$%g00W4!s_,<O2g00WVf0f2g00XHg00XbS2Qg00YBS2RO2Q1@Q!s6%bf0f2O2Q2RO3dg00ZN!w}$3f1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8!tO$!s%/]g00ZmS2!#<n%!#I1&J!#L:'f5O2f3!#L$-NQ!sT3B!#QB'!s[%M!s[$!#L]/@Q10f3Q13O3!se-!#LZ%f4O2Q14f4!#MI'!sU$4!sU1!s+>124!s+$5!s+$6!s+$7!s+$8f0fBfIfAfQfHfGfNfOfPO9i297__arith!v}$9i2:6__sat9!s6$:i2;7!s6$10!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&5!s7$@i2A!s7&6!s7$Ai2B!s7&7!s7$Bi2C!s7&8!s7$Ci2D!s7&!tx%Di2E!s7%2!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J2r!sv%Ji2K2q!s2%Ki2L2H!tX%Li2M2H!tu%Mi2N2H!u:%Ni2O2H!uW%Oi2P2H!sz%Pi2Q1r!s1$Qi2R1q!s1$Ri2S2H!tU%Si2T2H!tr%Ti2U2H!u7%Ui2V2H!tP%Vi2W1H!s1$W!#TG,Cg00[JQ1=!}#$!#VM'O1ei2X2Hn!{d$Xi2Y2Hx!s2$Yi2Z1!s1%Zo").
Qed.

(** * The same with a header crc but nothing to cover (pending = pending_buf_size already: HCRC_UPDATE's beg <
    pending fails) *)
(* BOTH image (deflate+0x1638 .. deflate+0x16b0, then deflate+0x172c .. the call at deflate+0x1744): the hcrc test not taken, beg read from
   THE FRAME CELL SP + 32 (a premise here, as in DGzA_C's t1a_crcB), `deflate+0x16b0: bgeu a1,a2,deflate+0x172c` taken *)
Lemma t1a_skipNX : forall regs m1 m Y (regs0 : bvmap 5 word) lft c,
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
  ltac2:(KReplay.run1z (kr_t_DGzA_DX ()) [] "#D@Qp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3p'4p'5p'6g00\Xg00PoS10g0072S11g003:S12g003_S13O1O1S14O1S15g00]DS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g00]gS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg00^IQ1>g0!s9$CQ1Cg00_oS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00aGS1Ef5f4f3O<g00beS1F!sY>Q1Ef5O8g000NS1Gg00d@S1H!sF$f6f4O3Q!s<$eZS1I!sn,5flush!sL&O5g00g3S1J!sG%!s;%3O2O2g00hOS1K!tP-spf7O4g00igS1L!sX,8f5f4!sq$k?S1Mg00lGS1Nf9g006US1Og005XS1P!sU$g002\S1Q!wZ'!w?$RO1S1SO1S1TO2S1UQ1QQ!w^%VO2S1Wg00F:S1XQ!s%7g00FYS1Y!we%ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`g00mbS1af8O1!u&$4]S1b!x\%oCS1cf<g010JS1dQ15Q!tv&!yO&eg010mS1fg011IS1g!sI$eO2dO3O2g011lS1hQ1UO1S1iO3Q!t$$Q1cf=Q!sv,1!sy$!zo$jO1S1kO1S1lQ1fQ!sw&l!sw&Q1hQ!vG,!s%J1!s%O!uN&mO1S1nO1S1oO1S1pO1!s$5S1q!s=7!sE,r!s,%sO1S1t!ur/>!ur-!}+$u!ub-u!ub/Op,1S!ui-!v=$vO1S1wO1S1xO2S1yO1S1z!t-/?Q!wr01!s+'!uS&{O1S1|O1S1}O1S1~!tK-~!tK?{O1S20O1S21O1S22O2S23O1S24!tK/@!tK&22!s~,22!s~0g0084S25!t152Q1m!v]&26O1S27O2S28g002?S29Q1e!yG'!uB%2:O2S2;O2S2<Q1sO2S2=O1S2>!t`/A!v,44O1S2?O1S2@O1S2A!tx-A!tx0Q!ts1;O1S2BO2S2CQ!tD%D!tD&EO1S2F!tD/B!{G0!vV%GO1S2H!t<-H!t<-2CO1S2I!sj/C!|31|O1S2JO1S2K!sj-K!sj,f=O1!sf&Cg0136S2LfAO1p,1GO3g000iS2Mg001ES2NQ1afBO1O2!sW%Q1afCO1g014VS2OfCO1!sZ$1cS2PQ2OfDO1Q!wJ,oO1S2QO2S2RO2Q1GQ2MQ2Ng016@S2SfE!t#$2PQ!s2%Q2RO2!sN-fC!sD$fC!s?&g004DS2T!u2+7aS2Up,3gzhO1Q2NO3O1p,3HGXg019<!#97'Gp,1Ep,1Np,1C!sV&6!t5$PQ2N!uo$2S2V!tG&!x:$G!xx'wO1S2WO1S2XO2S2Y!uT&!xP%ZO2S2[Q1G!ta'065S2\!sf%uO2S2]!te$S2^!sK$MQ1N!td,Q1\Q2\g01:]S2_!u>,!v]%VO2S2`O2S2aO5S2b!sg$GQ2Mg01<8Q2RO1S2cQ!s_,O2S2d!uI$!sr-RO2S2eO2S2f!tP2!u^+uO2Q1`g01<US2g!st+5S2h!tB+Q2NQ!sB-2S2i!t8$!s9+Q!v&%jO2S2k!t8;QQ1vO1S2lO2!ur+>0S2m!sl,!ug$nO5S2o!sl:2!y9$`p,1EO5S2p!tr/!s;$2S2qQ2Pp,1E!td&rO2S2s!td;V!t\$g01?IS2t!uv/u!uv1t!uv/v!uv$t!u02wO2S2x!t8;x!u0'NO5S2y!u02NO2S2z!u0%N!u0&{O2S2|!v$;7!sv'CO5S2}!sv2CO2S2~!sv%C!sv%30O2S31!wf>!#;U'8O1S32O1S33O1S34O1S35O2S36!x%%Q!}0/`O2S37O5S38!tS-c!sJ-O2S39!vQ$U!z[13:O2S3;Q1Gg01@ig01BH!sH'p,1Eg01CdS3<!w2/1QQ1q!sz%=!u9%O4S3>!sj%DBS3?g01EaS3@!sp-!uc&O3S3AQ!sH$G<S3B!sH-C!sH,CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3!u[$SO2S3TO2S3UO2S3Vg01HZS3WQ1>Q1>Q3WQ1BQ1B!s/,!uA$I4S3X!wm%RNGg01JBS3Yp,2fxfPQ1dQ1<!#@y<1!#=k&!s851Q17O1S3ZO1S3[!#?u,3\O!#@683]Q1fO3S3^fNg01KIS3_O5Q!t['2!t[71!s+11!td71Q!tS%`O1S3aO1S3bO1S3c!tU9!tY%d!tY&ef1Q3_O5S3fO4!vO%LcS3gg00AHS3hg01N0S3iQ1CQ!{s$3jg01NPS3k!s9%Q1UQ1EO4g00HPS3lQ3jO1S3!xo$nfOf0O3!{4$!#KVJQ1Ef0f1g01O0S3og01PRS3pfMQ2OfM!#<3$OQ2SfMO1fJO2O2O<!t/$!#KxB1O8S3q!|h&!#Kt&1fL!tn&!#Ko91O5Q!#Kj-1O3O2S3r!#<P$!#Kk21O4S3!#5z$!#Kl,1fKfJO5!v|%R4S3t!sX/3S3!#5y$!#?r&2!#?r,3O1!wo&vO2!zk:1!yB3!z?=w!ss&xO3S3y!tD<j!tD+zO2Q1hg00;\S3{p,!#Ho$S3|O3S3}!sg9e!sb&~O2Q1iO3S40Q16Q15O1S41Q1bg00XbS42g01SLS43f0Q3hQ41Q3v!s/'z!s/&!tb+2?!tb&!s?40!s?+lQ41O1O3!s$%S44O2g01TYS45O3S46!tz,4f1O2S47Q1cfRf1O2O3!#S\$i201rpB1120!yq$!s$4i213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2f0Q2VQ3!#AF$[Q3UQ!#4W?Q!#4R,!~p+TQ3^fR!}V$Q!}V&Q3gQ3nfS!|f[Q3oQ3pfQQ2OfQ!|\-QO1fN!|\,!|76PO3Q!{^'!{J7OfN!{J$Q!{5%!yu%!y:%40Q41Q!wG+!w>%V!w>/!w9?!w2'!w,'!w$/!vw$1GQ2^Q3T!w$VXQ3^fV!w$7W!w$bUQ2OfU!w$-UO1fR!w$@T!w$BSfR!w$PZ!w$g!vw$1GQ2bQ3S!w$V\Q3^fZ!w$7[!w$bYQ2OfY!w$-YO1fV!w$@X!w$BWfV!w$P^!w$g!vw$1GQ2fQ3R!w$V`Q3^f^!w$7_!w$b]Q2Of]!w$-]O1fZ!w$@\!w$B[fZ!w$Pb!w$g!vw$1GQ2hQ3Q!w$VdQ3^fb!w$7c!w$baQ2Ofa!w$-aO1f^!w$@`!w$B_f^!w$Pf!w$g!vw$1GQ2kQ3P!w$VhQ3^ff!w$7g!w$beQ2Ofe!w$-eO1fb!w$@d!w$Bcfb!w$Pj!w$g!vw$1GQ2oQ3O!w$VlQ3^fj!w$7k!w$biQ2Ofi!w$-iO1ff!w$@h!w$Bgff!w$Pn!w$g!vw$1GQ2pQ3N!w$VpQ3^fn!w$7o!w$bmQ2Ofm!w$-mO1fj!w$@l!w$Bkfj!w$Pr!w$g!vw$1GQ2sQ3M!w$VtQ3^fr!w$7s!w$bqQ2Ofq!w$-qO1fn!w$@p!w$Bofn!w$Pv!w$g!vw$1GQ2uQ3L!w$VxQ3^fv!w$7w!w$buQ2Ofu!w$-uO1fr!w$@t!w$Bsfr!w$Pz!w$g!vw$1GQ2xQ3K!w$V|Q3^fz!w$7{!w$byQ2Ofy!w$-yO1fv!w$@x!w$Bwfv!w$P~!w$g!vw$1GQ2yQ3J!w$Up+01AQ3^f~!w'6p+01@!w-b}Q2Of}!w--}O1fz!w-@|!w-B{fz!w-Op+01C!w1g!w$$1GQ2|Q3I!w1YEQ3^!t^$!w4:D!w4ap+01BQ2O!s-$!w:,!s5&f~!w=?!xx$!w@A!x~%~!wCSG!wCg!w:$1GQ2}Q3H!wCYI!wC&G!wC:H!wCeF!wC&F!wC1FO!vZ$C!wFCE!wFED!so%!wIRK!wIg!w@$1GQ31Q3G!wIYM!wI&K!wI:L!wIeJ!wI&J!wI1J!wI%G!wICI!wIEH!so%!wIRO!wIf!w@%1GQ38Q3F!wIYQ!wI&O!wI:P!wIeN!wI&N!wI1N!wI%K!wICM!wIEL!so%!wIRS!wIg!w@$1GQ3;Q3E!wIYU!wI&S!wI:T!wIeR!wI&R!wI1R!wI%O!wICQ!wIEP!so%!wIRW!wIg!w@$1GQ3>Q3D!wIYY!wI&W!wI:X!wIeV!wI&V!wI1V!wI%S!wICU!wIET!so%!wIR[!wIg!w@$1GQ3AQ3C!wIY]!wI&[!wI:\!wIeZ!wI&Z!wI1Z!wI%W!wICY!wIEX!so%!wIR_!wIgAQ3Cg01U9!v<C!#}8'ra!vI/p,2HH!uu%1GQ2Mp,1K!sF$O2S48!s7$2sp!$;a,pO1S49O2S4:O2S4;O2S4!se,!$1x$SO2S4=!$:2'S!#|n9!s+'2?O1S4>!#|l54?O2S4@Q!t:%AO2S4B!t:'P!$=$$V[S4Cp!#|T$2S4D!tD%Q!s:'g007WS4EQ1eg01WiS4F!v/$!sT%GO2S4H!t,&IO2S4J!uA/g01YIS4K!t,,L!t,'!s:&Q!si%M!si&NO2S4O!si2ZUS4P!si,Q!si'!s:&Q!tk'[aS4R!tk-!vd$T!t$&UO2S4V!t$10>PS4W!t$,X!t$'W!t$+g00?cS4Y!s}&!wO$7O1S4ZO2S4[O2S4\!t0&]O2S4^!t0/Q!$$M'2S4_!t'&!s:'!xB&26!wo%`O2S4a!sq&bO2S4c!u}2]DS4d!zP$!sw%e!t|'!s;'Q1Og01^PS4fg01_0S4g!$Ae$_Pg01a1S4h!v<'!sg$iO1S4jg01bOQ!sA2kO2S4l!t\&mO2S4n!tY/d2S4o!tY-pQ2P!tY$!s;'g01e=S4q!tN%fU!t-3rO2S4s!t-&tO2S4uO2S4vO2S4wO2S4xO2S4yO2S4zO2S4{O2S4|!#3J$4<Q4|!#6'Xb!#6'%`!#6'9a!#6'd_!#6'%_!#6'0_!#6'$\!#6'B^!#6'D]!so%!#6'Qd!#6'e!w@%1GQ4BQ4{!wIYf!wI&d!wI:e!wIec!wI&c!wI1c!wI%`!wICb!wIEa!so%!wIRh!wIg!w@$1GQ4JQ4z!wIYj!wI&h!wI:i!wIeg!wI&g!wI1g!wI%d!wICf!wIEe!so%!wIRl!wIg!w@$1GQ4OQ4y!wIYn!wI&l!wI:m!wIek!wI&k!wI1k!wI%h!wICj!wIEi!so%!wIQ20!wIg!w@$1GQ4VQ4x!wIX22!wI%20!wI921!wIeo!wI&o!wI1o!wI%l!wICn!wIEm!so%!wIR4!wIg!w@$1GQ4^Q4w!wIY6!wI&4!wI:5!wId23!wI%23!wI023!wI$!um&!wI=22!wID2!so&!wIR8!wIg!w@$1GQ4cQ4v!wIY:!wI&8!wI:9!wIe7!wI&7!wI17!wI%4!wIC6!wIE5!so%!wIR<!wIg!w@$1GQ4nQ4u!wIY>!wI&<!wI:=!wIe;!wI&;!wI1;!wI%8!wIC:!wIE9!so%!wIR@!wIgnQ4ug01h4p!#Tpc!#Nt$1EO2S4}Q2M!sD$1KO2S4~O2g01iO!t3^AO<Q2P!sz+g01jl!u&j!sO'O2S50Q2M!s6'Q1Q!$o7$51O2S52!tD$lK!u;b!tD$g01mhQ!$zE%!vD&53O2S54!#XD51Q4>O1S55O1S56O2S57O2S58!t_$oB!tF$g020W!v/a!zb%2M!$W/'!#Th'O2S59Q2P!s8,!tl-9O1S5:O2S5;O2S5!sm$Cg0223S5=g022RS5>Q3jQ!$\0&f1Q4ff0O1O4g022iS5?O3S5@g024K!}P>p,1L!$eL%f2O2S5AQ4ff1!$n|%Ag025n!seB!$o=9!#\1$CQ1CQ!ty3f0O4Q5?O3g027OS5Bg028_!t5BO7S5CQ5Af1!}V'i241w!}[$4i251o!s1$5S5D!w9$!$qS%!$kC$NO3O1S5EQ5BQ5!s:%3=!sn'!%&G$I0S5FQ1CO1!s_$?Q!s4&O1S5GQ!$f?+g02:BS5H!sF'f0O2S5IO3S5J!t,+NQ1OQ4fg02:df1O1!#YT%3!xe%K!u8,61l!u,$6Q1GQ!tN-5GQ!$g8+Q!t,%L!t,+CQ!sj,!se&5Eg02<BS5MQ!#`4&E!tB,Q53O2!{l'!$nZ$O2!sf%!#4~$S5N!t+%!x{'4O2Q4ff3O1O3f0Q5DQ5Nf1f7Q4ff6O1f5O3i272_HpB0127i282AG!s2$8!xO$2n20110!s#$12!s/&i291HpB2129O:i2:3Hin!sZ$:!s+$4!s+$5!yI$=Q5@Q!y0$<\!xq&S!u4'!y9-O6S5OQ!zt+!v304!y#%!{0$Sg02=n!}|'3RNG!zu:7!x|$2?KS5P!sU3Q2XO4S5Q!wr$E!#c7$Q3=O2Q!sR4!yv$4!t[+!y|%!xO+5J!sX5NQ5K!sX-!y%25L!sX5C!sX5!xt$@kS5R!tX-2N!v5'!xZ'S!#>WX!$&H%2!$&H92!$&Hd2!$&H%2!$&H02!$&H$2!$&HB2!$&HD2D!so%!#>WQ!$&Hf!yO$g02B3S5Tg02CF!v>+!yq'U!sH%DV!s@13S5V!x|$R!zK13S5Wg02F3!s=4XO2S5YO2S5ZQ!x][!$'\%2!$'\92!$'\d2!$'\%2!$'\02!$'\$2!$'\B2!$'\D2H!so%!x]R!$'\c!s`%f0Q5UQ5Z!x&$VQ5Y!wR\!$'e%2!$'e92!$'ed2!$'e%2!$'e02!$'e$2!$'eB2!$'eD2L!so%!wRRS!wRm!wI$1GQ5WQ5X!wR\!$'n%2!$'n92!$'nd2!$'n%2!$'n02!$'n$2!$'nB2!$'nD2P!so%!wRRW!wRm!wI'1Gg02GUS5[!%+%$OQ2X!%3y$5\O2S5]Q!#Jr%X!#GF&xO2O2!wo$CQ1C!s/,1!%4k%Q2\f1Q2BO2Q2N!wP&!s>'0!s>12Mf!%8}$!#Hu&2Yf0O2g02Hm!xj%memf1Q1Pf0f1O2S5^O4!uZ'i2;3RHI!uQ$;O2i2<3RLO!s5$<O2O2S5_!sy%Q!#Jz$`f6Q5]Q5_g02JBQ4iO1S5a!#OJ%4jO2S5bg02JgS5cQ!%3Q1!sL&!s<,!s9,`O2S5d!s4'n!w&'!s+%g00:kS5e!#x4+2;O2S5fQ!#xN$2N!s7&g!s4'5!sQ1!su1S5hQ5!%7Q-!tk0!%7g,Q!t`,a!t`4<hS5iQ1eQ49O2S5j!#B$%1eO2S5k!v/'9!%<@%NQ4:!tT3l!sK&!sY%mg00=PS5ng00=lS5o!t&%!#JH$!#EN$=2Ha!w`$=S5pQ5mQ5n!t6'!t'/!sF$qQ!tl%2:O2S5rQ!ta+!s7%s!td&!vV%t!tg1u!t&&!tR%2:!tR,!tL'v!sH'g!tD1w!tD&!#QC$x!tD,56!v#+57!v#3y!t>056!t>5z!ud0!sh0!sF${!tF&1VO2S5|!tF,1V!tF+!yz%}!tI1~!tI01V!tI460!sH'd!tA061Q5ep,1S!va%62Q4=Q!z?-!sA-3!uf264Q5eQ!%Ef&65!sZ'CO2S66!sk-D!s_37Q5e!$%~+!se%8Q4X!tG/!sF1!sh39Q5eQ1PQ4\!#O2,6:!sr&;!sl&6:O2S6<!s}0!sK&!sw3=!sw'a!sw/>!sw&?!sw'>O2S6@!sw1>!sw8A!sw'@!sw/B!sw&C!sw'BO2S6D!sw1!sK'E!sz3F!~N$!%;h16!#]0&!%;]-!~Q,37O2S6H!so1I!{F'!v?$J!{F-!s7$K!{I';!tP3L!{I1!|a56M!{I1;!{I26N!~/'QO2S6O!~/-Q!{I,R!tF3P!~%1Q!tF5Q!tF0!sh0!sF$R!tF'!w8$S!tF-B!tF,ZO2S6T!tI1U!tI1B!tI5V!tI1!sk$W!tL1XQ5cp!%I6'6Y!sR%!#;4$S6Z!sa&!sC%[!so']O2S6\!t\1]!}e%G!y9&^Q6Z!}e2!sA'_!vb3`!zP&2Y!zP/a!sU&b!zP'aO2S6c!zP1!sK'd!sz3e!~a$8!sE&f!sY'8O2S6g!sj-<!s_3hp-0p-0Q1CQ3lg00AhS6iO1Q5FQ6iO1g00InS6jQ!$[]$S6kg00JjS6lQ1C!sE$KHS6mg00KlS6n!s;'LWS6og00M6S6pQ6pg00MVS6qg02KXS6rQ!sQ&Q6oQ!sG$Q6qg00UBS6s!sB92L<S6t!sB7f3O6S6ug00NZS6v!t%:O>S6w!%O'$S6S6x!s1&YS6yQ1CQ13O2S6zQ!s?'PLS6{Q1CQ2XO2S6|Q!s4%!y/%}O3O3S6~g00UfS70!sC'sO2S71O4g00R4S72O7O7Q!uG9Q!uB:4O6S73Q!u=9Q!u8$Q6~Q70g00OiS74!s7$!tM%eO2S75Q10Q55O1O3S76O4Q!tU%O7g00RTS77Q6pO1!t/Bx!s+$zQ6|O3S78Q70Q!sr+S79O8g00W4!sh,qO2S7:g00WVf0f2g00XHS7;Q42g00YBS7<O2S7=Q1b!s9&bf0f2O2Q7<O3dg00ZN!w2$Nf1O3O4S7>i2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!~h$Ai2B4__p!s4%Bi2C4__p!#H<$C!{U,5MQ1Gf1Q2MQ1Of0Q5\O2S7?!x5$O2Q1Gf2Q2MQ7?Q57!#FZ$!sQ&1!y'%7@!#>w2A!s+$B!s+$Cf0Q!#iX%2!s%O1!s%R!se2S!$DC'7AO1S7B!$D[2!s$SS7C!#J&%6Zp,1GfOO4i2D7__arith!wE$Di2E7__sat33!s7$Ei2F!s7&4!s7$Fi2G!s7&5!s7$Gi2H!s7&6!s7$Hi2I!s7&7!s7$Ii2J!s7&8!s7$Ji2K!s7&9!s7$Ki2L!s7%40!s7$Li2M!s7&1!s7$Mi2N!s7&2!s7$Ni2O!s7&!tx%Oi2P!s7&!tx%Pi2Q!s7&!tx%Qi2R!s7&!tx%Ri2S!s7&!tx%Si2T!s7&!tx%Ti2U!s7&!tx%Ui2V!s7%5!tx%Vi2W!s7&!tx%Wi2X!s7&!tx%Xi2Y!s7&!tx%Yi2Z!s7&!tx%Zi2[!s7&!tx%[i2\!s7&!tx%\i2]!s7&!tx%]i2^!s7&!tx%^i2_!s7&!tx%_i2`!s7%6!tx%`i2a4cstr!s4$!#JM$7i2b3WG!%EB$b!#iP<Q5`g02L`p!#s4Up,2HAp+02Up+02Tp+02S!#`Y%p+02OQ5aQ5bQ5fQ5hQ5jQ5lQ5pQ5qQ5rQ5uQ5vQ5wQ5xQ5yQ5zQ5{Q5|Q5~Q60Q61Q62Q64Q65Q67Q68Q69Q6;Q6=Q6?Q6AQ6CQ6FQ6JQ6LQ6MQ6NQ6OQ6PQ6QQ6RQ6SQ6UQ6VQ6XQ6YQ6]Q6^Q6`Q6bQ6eQ6fQ6h!#<;$Q!#<6-Q6kQ!#;z%Q6m!#6z8!#79?!#:'$NO2S7Dg00VMS7EQ6z!#7;'FQ!#8%G7DQ70!s^/GO8Q7:Q7>!xN$!s+%?!s+$@!#6K$S7H!tI$PQ2Nf0O2S7I!#?3$f1O2S7J!#5V-S7Kf0p,1G!#Z6$!{0%Di2c!yi%2!z3%ci2d!s7&!z3%di2e!s7%3!z3%ei2f!s7&!|,%fi2g!s7&!s{%g!s+$E!s+$F!s+$G!s+$!#pW$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$a!z<~!z<e!z92g00JLS7L!y%&!zC'!y<CEQ6|!y<&!y7;!#H|&XO2f!x#%DS7!w&%c!s+$d!s+$e!s+$!#=a$!w~~!w~GS7Nf0f;OEQ5TQ1N!#3a$!#n$&g02N9!s<&U!s<&g02OUS7O!{i$\Q1OQ2]Q2\!#_u'7PO2!%k&%C!#_7$f0!%m&$7Qi2h1z!|S$hS7RQ!sk&N!sP+!sw%f0Q!sk,!#tD$012hQ7;!~P,SQ2]p+020O6!tK$Y!sT$g02P3!tv&Q1uO3O6!zV~!zVe7HQ!~~/S!~~'!s+$!yG~!yG_Q7Nf0O8g02PRS7T!y42!yJ$Qf!#iGIp+02Wp+02V!sj$Q!%k2$37p+02QfDQ35Q1\g02S@S7U!#i2&!sV+TO3S7!$]q$!%aH8!sP$O!%aK/!s9%3O2Q5MQ1b!$,G-Q2NQ4ZO4!s7,35Q4fQ1\O1S7WO4S7XO3S7Y!sa61uQ1uO4Q!sH%Z!t'7l!t'%!sH%[!sH72!sj/\!t47V!sj/]!sH7x!sj/^!t477!sH/_!sH635!t4/`g00ZmS7aO2S7bO2S7cO2S7dO2S7eO2S7fO2S7gO2S7hO2S7iQ!wYDW!wY5W!wY$7U!#TC&S!s;%1O2S7!#fv$!s8'Q2RO2Q7iQ!s>/X!s>+!sh&!xU%2S7kQ!#o%$V!s^,!s9'W!sY,dQ2eQ7i!s/'UQ2iQ2j!s8$!s/%UQ2qQ2r!s8$!s/%UQ2vQ2w!s8$!s/%UQ2zQ2{!s8$!s/%UQ2~Q30!s8$!s/%UQ39Q3:Q7i!s/'UQ48Q4;Q7i!s/'UQ4=Q4A!s8$!s/%UQ4DQ4I!s8$!s/%UQ4LQ4N!s8$!s/%UQ4QQ4U!s8$!s/%UQ4XQ4]!s8$!s/%UQ4_Q4b!s8$!s/%UQ4eQ4m!s8$!s/%UQ4pQ4t!s8$!s/%UQ4}Q4~!s8$!s/%UQ50Q5!vl$!s/&UQ54Q58!s8$!s/%UQ59Q5<!s8$!s/%U!y&>3DO5S7l!y,23DO3Q7iQ!s?5EO3g02S]S7mQ7YQ7hQ7mQ7ZQ7g!s/$[Q7f!s/$\Q7e!s/$]Q7d!s/$^Q7c!s/$_Q7bg02T7Q7`Q7aQ7;Q3jQ7XO2!%hd&!s$'i2i3H47pB012ii2j3H46!s3$jf\O5i2k3H45!s7$ki2l3H4!$3g$lfqO5i2m3H4!#:`$mi2n3H4!#S}$nfpO5i2o3H4!#TD$oi2p3H4!#`I$pfoO5i2q3H39!s7$qi2r3H38!s3$r!sD%s3H3!td%si2t3H3!td%tfnO5i2u3H3!td%ui2v3H3!td%vfmO5i2w3H3!td%wi2x3H3!td%x!t$%y3H3!td%yi2z3H3!td%z!uH%{3H2!td%{i2|3H2!td%|fsO5i2}3H2!td%}i2~3H2!td%~fuO5i303H2!td$30i313H!$73$31fwO5i323H2!td$32i333H2!td$33fyO5i343H2!td$34i353H2!td$35f{O5i363H1!td$36i373H1!td$37p!%0=$i383H1!tg$38i393H1!tg$39p+01MO5i3:3H1!tj%:i3;3H1!tj%;p!${n$i3<3H1!tm%<i3=3H1!tm%=p+01YO5i3>3H1!tp%>i3?3H1!tp%?p+01_O5i3@2H!tr%@i3A2H!tq%Ap+01iO5i3B2H!tp%Bi3C2H!to%C!$Y2$5i3D2H!tn%Di3E2H!tm%Ep+02BO5i3F2H!tl%Fi3G2H!tk%Gp+02AO5i3H2H!tj%!$<:$9p!#}p%!$Am$7XQ5?O3eO3!#PV~!#PV~!#PV<!#OqQ!#`z'{!#;U$O2S7nO3S7o!#as&!#P/Cp!su$!#O}%!#^`$!sn%qO2S7r!#P00s!#D0+T!#D0~!#D0k!y7~!y7%!xw/!yC;!#Vg~!#Vg/!#fl%4!s2$5Q1<O3S7t!#V,'uQ!#ghM7o!yl&4ZO2S7vO3S7w!t,$t!yrJQ1C!#ev'!#eK$x!#r6$7y!s>%Q7q!t+$!s<$!z#/!y|,P!y|~!y|m!$~u%6Q7W!uD&efxOC!&7/%+02V!#JN'O5g008QS7z!#yz0!zhI!z\-!zt/!#W;~!#W;5Q!#W6U!zS,0Q1:!#oH${!#WIB5}!#WA&!s+$!xm~!xm_!$67$6HQ2PQ37Q2`O2O2S7|g02TQS7}!#Ks%!#V_&37O3S7~i3I1vpB013IS80Q37!#V3%37O2O4!$7j%80!$7~'80!$=2X_!$=2%]!$=29^!$=2d\!$=2%\!$=20\!$=2$YO!$=2A[!$=2DZ!so%!$=2Qa!$Kie1CQ7~!#[E%37!x6$!~3'^!~3%f0O!#F;$hf6f1f0O6!sI,]!sI&1O5!sj1!$,E%f0O2S81Q2Pf0!$,_$82O2S83!sw+2f1!&L>%!sV$!sD$4Q2Pf2!z#&!yn&3!#]O$85p+02Gg02TkS86Q1Cf!}/%Qi3J4hc!#Gc$3J!zF$f3O!vR%!te$2NO3g0057S87!$/F388!$\-'Q2`!t:&9!$[`%C!sU/1OQ4E!sJ$5!sl5:O2!{G%!w[&S8;Q!#5`2O2S8<Q5}Q7|!sK'=g0098S8>!sP5?Q2P!t`&!$@@$!s4$37!#x?$!uM%!$2u'S8@g009_S8A!sp5BQ89!uE&8:!$Uy,S8Cg00:ES8D!s[5E!s[,3!vT/!sc,FQ8:!xg,!#?F/!#7+,!#3%%CQ3hQ6ig00BTS8Gg00C@S8H!$$e$CiS8I!s1%DR!s-%E3!$,Y&8Jg00EQS8K!so$\O2S8LO3S8MQ!sf$Q!sa$Q8JQ!sH&[O2S8!x5$O!s9'XQ1Y!ss%PO3O3Q8G!sb'!sF%]O2S8Q!s:'LQ!sM%g00G8S8R!s>'P!sU'YO2S8SO3S8Tg00GdS8UO2S8V!zt$!u^$!t0-!tu+OQ8S!tL2!tA/N!sB%!sk&!#:6$!s9$!$-r,PS8WQ1CQ!$-x$!|A$Xf1!s5&3O2S8YO4S8Z!#BJC!s=8g00N6S8[!#B}U{g00QMS8\Q7D!#A{&6!#BsIzQ8\!$-`'T<S8]!sy%Q!$/&%1!xx+^O3!s;'2!s;+_O3!#C=,!t@'!#E:U8_Q!u6/!srDs!t1Tg02UG!uS$!#>r-oO1O3S8`O2!#u[/!vTD7EQ8`!#G%&8a!u$/!w6E!u]+S8bO8O8!#FqBi3K4__x!#6c$Ki3L4__x!#RH$LQ!~B+89Q7a!~~%!#7d%!#65+f3O2f2!#5x+!sG&!#mt$S8c!#8Y&cf2O2!#8V%!&_A$85!$8'-!$-X23K!s+$Lf0f6f!#7@-f;f<p+01LO!$#^$Di3M6__sat4pB213Mi3N!s6%5!s6$Ni3O!s6%!sV$3Oi3P!s6%7!s6$!#A{$0i3Q1q!s7$Q!s+$F!s+$G!s+$Hi3R2H0!s2$!#BF$9i3S2E!s8%SO!#UR$SQ2TQ85O1S8deQ8dg02Ujf4f!%1l$!#:++\g00[JS8eQ1Vf4!#HN%!$oG%!#@+$!#@hNp+02bp+02ap+02`O<!$T=$WTS8fQ1N!$2291!$1x;2G!$0a18g!$0v58!&o>=1Q8gO1S8i!s\5j!t]<!sT7kg02X[!uu>O6S8l!vC1Q4[!v0,O!&Zi$2Z3S8m!vqQc!sl$g02[KS8n!st%1g02\kS8o!s5,^IS8p!s5&Q4h!s0&O?Q!$WX'4F!sE+!%Q\'!$Ww,4R!sE+R!sE-!sB%Y!sB+!$yi'3!#D/$!#H%Xh!#H%%f!#H%9g!#H%de!#H%%e!#H%0e!{A%!&9#?p+02d!#H%D!w`%!#H%R!&93f!|_%8hQ8jQ8kQ!z9:d!ts$!z9$Q!z4Sf!va%!z/%dO1Q!z&%!s0$p!s0'!y}%d!y}7d!y}Ad!y}>d!y}8!u:Vg!u?$!u:&e!u:+e!u:+e!u:+e!u:7e!u:Ae!u:>e!u:5!|7Yl!|7&j!|7:k!|7ei!|7&i!|71i!|7%f!|7Ch!|7E!wO%!|7S!&>Bf!yISi!uH$!yI&g!yI+g!yI+g!yI+g!yI7h!yIAh!yI>h!yI5f1!u7Tkp!yC$!u7%i!u7+i!u7+i!u7+i!u7&g02_gS8q!#T#%k!%cd'!%3-'!#LM%Q4qQ1C!t&&jO1O2g02a0S8r!s=2O7Q1GQ!sx/!%cW&1eQ1Z!sn'o!sW+Q!si&o!si>P!si7p!si4p!si1g02bHS8s!sn+!$h_&!va&1S!v+&jO!#V+$g02cYS8t!sW'!sN$!sJ-4!sJ%dhS8u!sG83!sG%fKS8v!x&Ql!u`&!sq+<g02ggS8w!sU$!w$,!vG,!uf,!s]-5!|'/!#3}W31!#3}%o!#3}830!#3}dn!#3}%n!#3}0n!#3}$kO!#3}Am!#3}D!vn%!#3}Q33!#3}f!zv'm!|[Il!{$/!s8,!{k2n!|V?m!|V4m!si9!|V=m!|V4!si/!|Q'n!|Q<m!|Q&Q!|L+n!|'/m!|L&Q!|G%!sB4!yf$!|BSo!uL&!sl+<Q!|=1m!|=+m!|=+m!|=+m!|=4!vL/o!w7?n!w74n!w76o!w7?n!w74n!w76o!w7<n!w74o!vs/n!w71!sB4!w7W30!uL&!sl+!w73n!w7+n!w7+n!w7+n!w71!#4LX5!#4L$33!#4L94!#4Lc32!#4L$32!#4L/32!#4L$o!u4$!#4L<31!#4LC!vg&!#4LR7!#4Lm31!{F>30!{F3!s8%!{F132!{F>31!{F3!s8%!{F132!{F;!sT$!{F032!{&-!sE$!{F,!sB5!{FX3!uL&!sl+!{F231!{F'!s0%!uM'!sX-!{F/!vJ/3!vJ?2!vJ42!vJ63!vJ<2!vJ43!v-/2!vJ1!sB4!vJX4!uL&!sl+!vJ32!vJ+2!vJ+2!vJ+2!vJ/!~hY9!~h&7!~h:8!~he6!~h&6!~h16!~h$3!#QU$!~h>5!~hE!ve%!~hS;!~ho5!zY?4!zY44!zY66!zY<5!zY46!z=/5!zY1!sB4!zYX7!ta%!sl,!zY35!zY+5!zY+5!zY+5!zY0!u]/7!u]<6!u]47!uA/6!u]1!sB4!u]X8!ta%!sl,!u]36!u]+6!u]+6!u]+6!u],!}6Y=!}6&;!}6:<!}6e:!}6&:!}61:!}6%7!}6C9!}6E!vc%!}6S?!}6g!yl'9!yl<8!yl4:!yP/9!yl1!sB4!ylX;!w>%!sl,!yl39!yl+9!yl+9!yl+9!yl-!u//;!tk/:!u/1!sB4!u/X<!sq$!sl-!u/3:!u/+:!u/+:!u/+:!u/'!{sYA!{s&?!{s:@!{se>!{s&>!{s1>!{s%;!{sC=!{sE!va%!{sS!&cCf!y>+=!xz/<!y>1>!sB/=!y>[?!vj%!sl,!y>3=!y>+=!y>+=!y>+=!y>+!tf+?!tf/>!tf[@!sq$!sl-!tf3>!tf+>!tf+>!tf+>!tf%!z|Y!&fv%3!&fv93!&fvd3!&fv%3!&fv03B!z|%?!z|C!&fyD!v_&!z|S!&f|f!xu%A!xu/@!xu[C!vK%!sl%A!xu6A!xu+A!xu+A!xu+A!xu&!tHVD!tM$!sn&B!tH6B!tH+B!tH+B!tH+BO1O5!z=Y!%fN%3!%fN93!%fNd3!%fN%3!%fN03!%fN$3!%fNB3!%fND!v]&!z=S!%fNf!xWSF!uH$!w}&D!xW$1Gg02i@S8x!v4&Q1G!s{&!s6+Q3gg02j^S8y!t2A!t$&EO1O8!xE$!sj%3!t4%l7S8z!wY%53p,1KO3Q1=!$,p&A!u;%f0O1Q77Q1@O1S8{O3O1S8|!sK,!y'$1O1Q!sB%!v]%i3T1xpB113T!vR%!z~2F!z~+F!z~+F!z~+F!z~]!%ho%3!%ho93!%hod3!%ho%3!%ho03!%ho$3!%hoB3!%hoD3H!so%!z~R!%hol!z9%H!z92I!z9'Q!z4JH!z4'J!un'1GQ!z/%I!z/0!ye2K!ye4!y`0!tb/J!tbSI!tb'K!se%!tb-J!tb?L!tb>!{B2J!{B+J!{B+J!{B+J!{B]!%l_%3!%l_93!%l_d3!%l_%3!%l_03!%l_$3!%l_B3!%l_D3L!so%!{BR!%l_k!yQ,L!yQSL!yQ'N!ua'!yQ+M!yQ?O!yQ?!tPPM!tP'!wj&!tP-N!tP?P!tP<!zy2N!zy+N!zy+N!zy+N!zy]!%p-%3!%p-93!%p-d3!%p-%3!%p-03!%p-$3!%p-B3!%p-D3P!so%!zyR!%p-l!y?MO!y?'Q!u-$!y?/Q!y??S!y?=!sg+R!sg?T!sg:!y~2R!y~+R!y~+R!y~+R!y~]!&wS%3!&wS93!&wSd3!&wS%3!&wS03!&wS$3!&wSB3!&wSD3T!so%!y~R[!#>=l!xV$T!xV?W!xVIU!xV+U!xV+U!xV+UO1O5g02mA!$A=E3W!w+$fb!#GI&nLS8}!s_/!sK%!x8'!wY$8!sQ%o]S8~!#W|%!sH%!sD$4!sD$30mS90!s8%1!s8%2JS91!sV-p!sV,!};$!to'+03W!|j/!t&$g033YS92!s?0!&p},[!vo8Y!#A&?!s$'!sx$!uk4X!uk/W!uk$Q!uf+X!uf'W!u6%!ua%W!#;C$!u\+X!se,!u\7X!uC/!sx$Q!uW1X!uWDZ!uWF!~RY^!~R&\!~R:]!~Re[!~R&[!~R1[!~R%X!u4$!~R>Z!~REY!so%!~RR`!#Qif!yf4Z!yf/Y!yf2[!yf'Z!yf/Z!yf2[!se'Z!yf8[!yR/[!yf6[!yfD]!yfG!u//\!u/'[!u//[!u/2\!u/'[!u/8\!ts/\!u/6\!u/D^!u/D!{mY!&xF%3!&xF93!&xFd3!&xF%3!&xF03!&xF$3!&xFB3!&xFD3]!so%!{mR!&xFf!y>+^!y>']!y>/^!y>2_!y>'^!y>8_!y&/_!y>6_!y>Da!y>E!tl+_!tl2`!tl'_!tl8`!tX/`!tl6`!tlDb!tlB!{&Y!&|#%3!&|#93!&|#d3!&|#%3!&|#03!&|#$3!&|#B3!&|#D3a!so%!{&R!&|#f!x{%a!x{2c!x{'b!x{8c!xg/c!x{6c!x{De!x{C!t]/d!t]'c!t]8d!tI/d!t]6d!t]Df!#\-@!zXX!'#6%3!'#693!'#6d3!'#6%3!'#603!'#6$3!'#6B3!'#6D3e!so%!zXR!'#6f!xl+f!xl'e!xl8g!xX/g!xl6g!xlDi!#atB!tB3h!t-/h!tB6h!tBDj!#[%>!z-X!'%s%3!'%s93!'%sd3!'%s%3!'%s03!'%s$3!'%sB3!'%sD3i!so%!z-Q4!'%sf!xQ2j!x=/k!xQ6k!xQDm!#`TA!sn%l!t&6l!t&Dn!#Ym<!ySW4!''}%4!''}94!''}d3!''}%3!''}03!''}$3!''}B3!''}D3!x#$!''}R4!''}f!w}%n!x96o!x9C41!#_$D40!slD2!#YU:!x}X!',Y%4!',Y94!',Yd4!',Y%4!',Y043!x}$40!x}B4!',YD4!so&!x}R8!x}k42!w{D5!w{:!yc$!+Q~C!wg$!#]G%34gS93!sz$!#CR$!%q1&45p!#\P$6ES94!x5%!sB,!$c'+4G!sB5K!sB>!'P4'S!sB5!ul-!sB3!$@{&g037OS95!sG%!%1Y$2M!'N3+f1O2S96!%R&%2!s5%7Q4lO2S98!&&;%2O2S99!%z8'4:f4f3!&nJ&S9:!vq+000i3U4len'!w#$Ui3V2P!s2%V!v^%8]S9;!tu+!&}V%!'%&$9<!s6$!w:$O2S9=!u'$g03:4S9>!w:-!u=,o!u=0?Q2MQ97Q4sO2S9@Q!th1!t`%!tZ/;WS9A!wf5!}#$!s?+!yq1!s?-!'Qn'4kO3!&Wb&rO2S9B!sK&6!to,Q4r!{R'!{L9O!#?vZ4;!#3J%9!#3J9:!#3Jd8!#3J%8!#3J08!#3J$!$E`$!#3J=7!#3JD6!so%!#3JQ=!#F~f!~+$7!~+28!#9Y$!~#38!~#>8!~#>8!~#>8!~#>8!&`,+!}z196Q98Q!}K/=!}K1C!{a>Q!}8+8Q9<Q!|w&Q!|r%8!|r/9?Q9@Q!ssBA!v853!s?0!|Q98!|Q3!|F+9!|FS!vQ/9!x$99!x$>9!x$>9!x$>9!x$>9!x$M>!x$1D!x$H9!x$59!x$6D!x$E9!x$;9!x$;9!x$<:!x$P!#5FX?!#5F%=!#5F9>!#5Fd<!#5F%<!#5F0<!#5F$9!u4$!#5F=;!#5FD:!so%!#5FQA!#5Fe!z`+;!|79<!|7><!|7><!|7><!|7><!|7MA!|71E!|7H<!|75<!|76E!|7E<!|7;<!|7;<!|7<=!|7Q!vO/=!wg>=!wg>=!wg>=!wg>=!wgMB!wg1F!wgH=!wg5=!wg6F!wgE=!wg;=!wg;=!wg<>!wgN!#4vXC!#4v%A!#4v9B!#4vd@!#4v%@!#4v0@!#4v$=!u4$!#4v=?!#4vD!wu&!#4vQE!#4vn?!{v>@!{v>@!{v>@!{v>@!{vME!{v1G!{vH@!{v5@!{v6G!{vE@!{v;@!{v;@!{v<A!{vO!vM/A!wI>A!wI>A!wI>A!wIMF!wI1H!wIHA!wI5A!wI6H!wIEA!wI;A!wI;A!wI<B!wIL!#4?XG!#4?%E!#4?9F!#4?dD!#4?%D!#4?0D!#4?$A!u4$!#4?=C!#4?DB!so%!#4?QI!#4?nC!{X>D!{X>D!{X>D!{XMI!{X1I!{XHD!{X5D!{X6I!{XED!{X;D!{X;D!{X<E!{XM!vK/E!w'>E!w'>E!w'MJ!w'1J!w'HE!w'5E!w'6J!w'EE!w';E!w';E!w'<F!w'J!#3[XK!#3[%I!#3[9J!#3[dH!#3[%H!#3[0H!#3[$E!u4$!#3[=G!#3[DF!so%!#3[QM!#3[nG!{:>H!{:>H!{:MM!{:1K!{:HH!{:5H!{:6K!{:EH!{:;H!{:;H!{:<I!{:K!vI/I!ve>I!veMN!ve1L!veHI!ve5I!ve6L!veEI!ve;I!ve;I!ve<J!veH!~wYO!~w&M!~w:N!~weL!~w&L!~w1L!~w%I!u4$!~w>K!~wEJ!so%!~wRQ!~woK!zt>L!ztMQ!zt1M!ztHL!zt5L!zt6M!ztEL!zt;L!zt;L!zt<M!ztI!vG/M!vGMR!vG1N!vGHM!vG5M!vG6N!vGEM!vG;M!vG;M!vG<N!vGF!~;YS!~;&Q!~;:R!~;eP!~;&P!~;1P!~;%M!u4$!~;>O!~;E!x$%!~;SU!~;oO!zVMU!zV1O!zVHP!zV5P!zV6O!zVEP!zV;P!zV;P!zV<Q!zVFg03=2!yRC!'~GD5[!$d:&2S9P!s8%!#j6&2S9!'qs$[!uR02S9R!s='K!s=0S!s='!#C0,2S9T!s='!u~-2S9U!s=&!xP/2S9V!sQ$!v8/2S9WO2S9XO2S9YO2S9ZO2S9!sk$\O2S9]!{,%9PQ9]!}fYX!}f&V!}f:W!}feU!}f&U!}f1U!}f%!,M}?p+04T!}fE!sv$R!}fS!,N1f!w@%1GQ9QQ9\!wIY\!wI&Z!wI:[!wIeY!wI&Y!wI1Y!wI%V!wICX!wIEW!so%!wIR!,NRf!w@%1GQ9RQ9[!wIY`!wI&^!wI:_!wIe]!wI&]!wI1]!wI%Z!wIC\!wIE[!so%!wIR!,Nsf!w@%1GQ9SQ9Z!wIYd!wI&b!wI:c!wIea!wI&a!wI1a!wI%^!wIC`!wIE_!so%!wIR!,O<f!w@%1GQ9TQ9Y!wIY!&=P%4!&=P94!&=Pd4!&=P%4!&=P04!&=P$4!&=PB4!&=PD4!{;%!wIS!&=Pf!w@%1GQ9UQ9X!wIY!&8b%4!&8b94!&8bd4!&8b%4!&8b04!&8b$4!&8bB4!&8bD4g!so%!wIR!&8bf!w@%1GQ9VQ9W!wIX50!wI&n!wI:o!wIem!wI&m!wI1m!wI%j!wICl!wIEk!so%!wIQ52!wIgVQ9Wg03>U!#Hr]HQ1^g03@3S9!s-$^S9_Q1^Q1`!'j/$1Q!-<#$9`!'EJ$9ag03A6S9bQ5=Q1CQ9_Q4fQ2Pg03A[S9cQ1^Q9`!&mc%9`O2S9dQ1`Q1u!s:&!sm%eO<!&sy~!&sy$GQ6I!&t#~!&t#@!&z]$!uy%fQ7EQ6}!&swB9a!&sw/!&sY~!&sY>Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$aO4O>Q8z!z4%g03B=S9g!#R2$g03BZS9hQ3jQ1^Q5O!'D$/2NO4S9iO4S9jO3g03C6S9!sF'9jO3O3Q1=Q!&\W$!$S',CSS9lQ1<f0O2S9m!z^%9mQ4aO2O2S9np+01Lf1f2!'[\$O2i3W2HxpB013W!s+$TQ1=Q9n!$Vw-5!$\b1!sQ$113Tg03D=p+050!|a++04op+01FO5!&pr'50Q28Q1`Q2L!sF$O1O5Q86!ub$L!sF$O1!uR$!sV'2!sV%!&qm,!'#T&4^!&qr,51!sN%p,1GO5g03E\!sd$!t[-51p+01H!t[/2Q2C!t[$S!sF$!%81$3G<!sE&3p!$XO$HJS9og03IZ!%-9-!t'$pp,1SO6S9pQ1[Q22!st$O!sD$O!t>$I!}~$?Q!--|$5=O2S9q!wg$JhS9rQ9qQ9oQ1[!'E>$!sQ$!|/$9r!xN$p!sA&O<!u+,3Q23!t60O5!#7c$!#76+p+054!sD%!#8a$!'@o;54O!'Fs254!&PL%!sv15!tJ$!svD5!sv55!uS$!#;;W!$Ua%5!$Ua95!$Uad5!$Ua%5!$Ua05!$Ua$5!$UaB5!$UaD56!v6+!#;;N!$Uaf!x,-7!wP&!x,B8!x,58!-K6$!s]@9!s]59O3!xbY!$L}%5!$L}95!$L}d5!$L}%5!$L}05!$L}$5!$L}B5!$L}D5:!v4+!xbO!$L}f!wl>;!wl5<O3f!#e5$!#3e&=Q1OQ9<Q27O2S9sQ1`!v?$5Q!,5B/VO2S9t!+$S$9u!'|?$9!,`w%!sq5BO2S9wQ1`Q9t!sJ:!&j:'3[O1S9xO1S9yO1S9zO2S9{!tU/p,!,<0$3bO1O2S9|!tU&}!tU&~!tU;XO2S:0!tU$|!tUC2@O1S:1O1S:2!t5$:3!tR%!tL%uO2S:4!skD!sf$5O!s,$6O2S:7!u?,:4!u-%:8!u-%:9!suC1}!&m6%2S::!w_:!tg$;!t$&!-Xu%:=!t$:4`O2S:>Q1`Q:;!tLD2Q1n!uA%?!tT'@Q1`!+ib'!sf?34!s`%AO2S:B!u2-y!ty&!+&s%:DO5!sj;9y!sj%EO2S:FQ1`!um+!&Mg0!s$'!t]0>Q!{2%!zc4>Q!zX:>Q!z5%!yf4>Q!y[:>Q!y;%!y/4>Q!xg%!xQ4>Q!x7%!wh4>Q!w]:>Q!w;?>Q!v{%!ve1>Q!vME!#7RXD!#7R%B!#7R9C!#7RdA!#7R%A!#7R0A!#7R$>!u4$!#7R=@!#7RD?!so%!vh$!#7RLF!#7Rf!wh'@!z\;A!z\;A!z\;A!z\;A!z\;A!z\;A!z\;A!z\;A!z\@A!z\8A!z\G!sm/B!v2;B!v2;B!v2;B!v2;B!v2;B!v2;B!v2;B!v2@B!v28B!v2D!}fYH!}f&F!}f:G!}feE!}f&E!}f1E!}f%B!u4$!}f>D!}fEC!so%!vf$!}fMJ!}foD!zA;E!zA;E!zA;E!zA;E!zA;E!zA;E!zA;E!zA@E!zA8E!zAE!sk/F!uo;F!uo;F!uo;F!uo;F!uo;F!uo;F!uo@F!uo8F!uoB!}0YL!}0&J!}0:K!}0eI!}0&I!}01I!}0%F!u4$!}0>H!}0EG!so%!}0RN!}0oH!y~;I!y~;I!y~;I!y~;I!y~;I!y~;I!y~@I!y~8I!y~C!si/J!uT;J!uT;J!uT;J!uT;J!uT;J!uT@J!uT8J!uT@!|RYP!|R&N!|R:O!|ReM!|R&M!|R1M!|R%!-fj,!|R9L!|REK!so%!|RRR!|RoL!yc;M!yc;M!yc;M!yc;M!yc;M!yc@M!yc8M!ycA!sg/N!u9;N!u9;N!u9;N!u9;N!u9@N!u98N!u9>!{tYT!{t&R!{t:S!{teQ!{t&Q!{t1Q!{t%!-f&?p+05P!{tE!t,$N!{tSV!{toP!yH;Q!yH;Q!yH;Q!yH;Q!yH@Q!yH8Q!yH?!se/R!tv;R!tv;R!tv;R!tv@R!tv8R!tv<!{>Y!$CA%5!$CA95!$CAd5!$CA%5!$CA05!$CA$5!$CAB5!$CAD5!sv$!$CAR5Z!{>oT!y,;U!y,;U!y,;U!y,@U!y,8U!y,=!sc/V!t[;V!t[;V!t[@V!t[8V!t[:!z`Y!$FX%5!$FX95!$FXd5!$FX%5!$FX05!$FX$5!$FXB5!$FXD5W!so%!z`R^!z`oX!xj;Y!xj;Y!xj@Y!xj8Y!xj;!sa/Z!t@;Z!t@@Z!t@8Z!t@8!z&Y!$I9%5!$I995!$I9d5!$I9%5!$I905!$I9$5!$I9B5!$I9D5[!so%!z&Rb!z&o\!xO;]!xO@]!xO8]!xO9!s_/^!s}@^!s}8^!s}6!yLY!$K<%5!$K<95!$K<d5!$K<%5!$K<05!$K<$5!$K<B5!$K<D5_!so%!yLRf!yLo`!x4@a!x48a!x47!s]/b!s]8b!s]4!xiY!$L\%5!$L\95!$L\d5!$L\%5!$L\05!$L\$5!$L\B5!$L\D5!~^%!xiSj!xiod!wl8e!wl4p!}o$!/<41!wG$!w?%!sa+gQ1OQ1UQ1xO2S:GQ!#{J'23!#{J%H!#{J%I!y~2!s`+QQ:5O1S:JO2S:KQ!$#v+5:O2S:L!tx/!s['!sA%M!t=&!u-'Q!$#u$N!#3i\m!y~&k!y~:l!y~ej!y~&j!y~1j!y~%g!y~Ci!y~Eh!so%!y~Ro!y~oiQ!xz%!xd4jQ!xQ%!xE1jQ!x:%!x%&!sW/k!sW8k!sW-!xXX6!'YP%5!'YP96!'YPd5!'YP%5!'YP05!'YP$5!'YPB5!'YPD5l!so%!xXQ63!xXom!wf8n!wf-p+05f!u2/!w=$!u53!sa'60!~v'uO2S:OQ1`Q25Q:L!#3U%P!t5-!sR+22O2S:Q!~m&:P!#3y%R!y3[!%}G%6!%}G96!%}Gd6!%}G%6!%}G06!%}G$60!y3B6!%}GD6!so&!y3R8!y3n62Q!x/%!w|13Q!wq%:R!y3%j!sA,4Q1W!x4$a!v:'!sH$m!#:%565!#:%066!#3z966!za766!#3z0!y>X<!y>&:!y>:;!y>e9!y>&9!y>19!y>%6!y>C8!y>E7!so%!y>R>!y>o8!x%;9!x%89!#8};6:!sW8:!#8}c@!xX&>!xX:?!xXe=!xX&=!xX1=!xX%:!xXC<!xXE;!so%!xXRB!xXo<!wf8=!#8}065!#8}16>!u53!sa+?!#3i7?!#3i,!x_Y!'<u%6!'<u96!'<ud6!'<u%6!'<u06!'<u$6!'<uB6!'<uD6@!so%!x_RG!x_oA!wf8B!wf/!$fC%e!$Fv+S!+eb&yO2S:T!,O#+:CO!,O#0:U!$f|&!$fp-!$g0-!$f|?5e!#?@+V!t2'LO2!t@-P!t@3W!$gZ55e!#L_+X!s`&23O2S:Y!sq-H!sq3Z!$h;p!,IS$!,IY+!s%2!+K7%R!+LA0^O2S:[Q8TO3Q8UO!+Jq,!$i&'!+Jj$!s+5!$iB%f6!+Jw%5O2S:\O4S:]f3!sD'O4f2!s\0!sR%4O2S:^!sa+6O2S:_O4S:`f6!sa,O4f!$jQ'O4!+KtC!+H8T!$k%%7CO2S:a!,Pg$T_S:bQ!+G$%_O3S:c!+H9'!,Qm88O6S:d!+J%w!+oN&!+L<$}O2S:e!+H`&:f!t_;9O6S:g!t_~!t_&21O2!t\+h!t\;:O6S:i!t\~!t\&3[O2S:j!t_+k!t_;;O6S:l!t_F!,>dE!w_%7O2S:m!tH+n!t$`!+u'%x!z^,1TO2S:!+nN'`O2S:pO3!sD'QQ7AO1S:qO2O3S:rQ70Q8_!t\+s!+vPN!{a+:oO3S:!+pJ':u!+Oe$!+OkFpB013K!s+$Li3X4__x!+{F$Xi3Y4__x!+{`$Yi3Z4__x!+|%$Z!sb$B!s+$Ci3[4__p!+PG$[i3\4__p!sj%\!#5=A!$rT$7CQ5^O2f6!#;g$!+ar$6O2S:vf8O2S:wQ1GQ:vf:O2S:x!s3&<!,eZ&!sQ%!+q\&1OQ1T!w=$Q:qO2S:z!s~$!#:C%Pf6!wg$!#8+0!s+>!+QG1!s+$X!s+$Y!s+$Z!sJ$!,Y?%!s8$[!s+$\f0Q4AQ4]Q4bQ5!&>4,!%EJ&!#?d%Gp!-wF&p!%Ag&\p+04`p+050p+06Ep,3HKWO@!w|$Di3]8__sat17!+Qy$]i3^!s8'8!s8$^i3_!s8'9!s8$_i3`!s8&8!+Qn$`i3a!s8'1!s8$ai3b!s8'2!s8$bi3c!s8'3!s8$ci3d!s8'!+Sw$di3e!s8'!+Sy$ei3f!s8'!+S{$fi3g!s8'!u&%gi3h!s8'!u&%hi3i!s8'!u&%ii3j!s8&9!u&%ji3k!s8'!u&%ki3l!s8'!u&%li3m!s8'!u&%mi3n!s8'!u&%ni3o!s8'!u&%oi3p!s8'!u&%pi3q!s8'!u&%qi3r!s8'!u&%ri3s!s8'!u&%si3t!s8%20!u&%ti3u!s8'!u&%ui3v!s8'!u&%vi3w!s8'!u&%wi3x!s8'!u&%xi3y!s8'!u&%ypB!+wu&2NQ1UO2S:{!#C#%:SQ!#BLa:VQ!#At7:XQ!#AA8!,#A\!,lB'!,#DS!#9z9u!+_MD0!+`=0pO1O3S:!,PT&O7S:}!,#eN:tQ:oO3!,#WO!#6A%!#5n%!,f]$f0Q4:O2O2S:~!#4~&Pf1!#9J$;0!s-$!,#f3!#40$f0Q48!#`B'5O!,_q$D!yA$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$!+_9$r!s+$s!s+$t!s+$u!s+$v!s+$w!s+$x!s+$!{9-!#b7%!uf'!,QI&\!,t\+;1Q7Rp!$$0$<p,1Gg03KFQ2:O1O2g03Kd!sR%:!+~Od!,pE&2:!#Ay'!+~D<s!%1K&O!+t_,!to$Q1QQ1mO1S;2!+a&%g03LGS;!s-$hS;4g03N6S;5!#N9%Fg03OBS;6p+06Hg03PLS;7!sw$h!-R:$S!s0%Q1U!s9'!#xw$!s=&!#9l'!s5%!#Qz$E!s6'!tb$!s@&S!s@1+06B!s1+3[!t4'a!sL+!vY%!,Bp2!+pp$3PiS;8!s0$R6S;9g03S?S;:O4S;;O3S;<g03TIS;=g03UWS;>Q!0U29!s%X`O1S;?O1S;@O1S;AO1S;BO1S;CO1S;DO1S;EO1S;FO1S;GO1S;HO1S;IO1S;JO1S;KO1S;LO1S;MO1S;NO1S;OO1S;PO1S;QO1S;RO1S;SO1S;TO1S;UO1S;VO1S;WO1S;XQ1xQ1`g03VeS;Yg03X3S;ZQ;YQ;>Q!sO%[g03YAS;\Q2!$wF$;]!-3g$;^Q;\Q1sO1S;_O2S;`O4S;aQ3hQ;4Q;=Q;^Q1s!u`$YO1Q;\Q2NO1O4S;b!sJ%g03ZOS;cQ7<g03[]S;d!sL'!sT/e!sx-XQ:AQ1`!to$!tu%[!tS$x!th%f!th&gQ!t`%hO4S;i!sf-g!t`:j!sJ'!t;/!%3-&!xe/!vV%kO1S;lO1S;!|4$nO4S;o!uK+\OS;pg03]]S;q!tv0!-l9$S;r!tv&s!t]$!0PU$!0W>$;tO3S;uQ;q!tN&9zO3S;vO2S;w!tj-s!u?:x!u?4p!sr$XQ1VQ1QQ3cO1S;yO3S;zQ!s}%{!v~01QQ1!yK$|!uq$rO4S;}!v317!v3,!uv%~O1S<0O4S<1!sP'!xC&^iQ<0!tn-<2!sG/Q;dg03_[S<3Q2:Q<0O2S<4!sU/5!u<1!vi$!sw%35O1O2!vf%<6Q1sQ!vY$<7!uL%<8!u&,!sE%!vK5<9!vK9<0Q35!w?%<:!su&;!su-!sE$1\!y-1!uz$<O1S<=O1S<>O1S<?O4S<@!v}0:E!v[&!yU$<AO4S<B!v2,45Q;dQ<3Q2Bg03`iQ1VQ<?O2O2S<C!u1/D!w{1V!wY,!tI%EO1S<FO4S<G!wY2b7Q<FQ!zr$<H!v}6!zh&B!zh$<I!w$&J!w$,K!v1&L!v1-J!w$:M!w$4!yY%B!t~&!vP%NO4S<OQ3lQ;4O1O3S<PO3S<QO3S<RO3S<SO3S<TO3S<UO3S<VO3S<WO3S<XO3S<YO3S<ZO3S<[O3S<\O3S<]O3S<^O3S<_O3S<`O3S<aO3S<bO3S<cO3S<dO3S<eO3S<fO3S<gO3S<hO3S<iO3S<jg03biS<k!#;%&!#me'Q:IfL!#=~%:IQ1!,hI&:If0O!,h90:IO2Q2\Q:I!-J2%4EQ1uQ4f!#8K$<lO2S<mO2S<nO2g03d=S<oQ:IQ<nQ87Q23!#zP$<p!%Ca&CQ1u!+zR$<qO1S<r!s<&23Q!+{1$1u!$/O%!s_%s!tN%!s6+t!#e[+S<uQ7z!sA,!0Se$!-6g%<w!#R?'Q<t!#Qw$<t!sB$!#CZ&S<xQ8>!sf,yQ2P!tl&2S<z!sf$!s7$!sf%MQ<tQ!,2T/<{Q8A!sf,|Q<q!uD&<sQ!,2G,<}Q8D!sN,~!sN-tQ23!sN+=0Q<s!s=&1CQ87Q8eQ1Vp+03b!#B|%S=1!vh,2Z!vh%=2O1S=!+eG&!sZ+cO2S=4!vu&2ZQ25Q=4!sl$!vr%!s3+!tO,5Q7z!s>'S=6Q6T!vd,2\!t%,dO2S=7!sM&8!v|%=8!su&!ss'9Q8>Q!sL+:!wd$!u$$2S=;!v|&2Z!s~0eO2S=<!sX&=!w<%==!w<1=>Q8AQ!sL+?Q=!0bG&25!sp,fO2S=@!+~2+!sc'AQ8DQ!s?&S=B!sc-!tU-gO2S=!0XN$Q=C!sc,D!vb$!0Xg%=E!s]3h!wk+F!wO$8Q8;Q8<Q8=Q8?Q8@Q8BQ8CQ8EQ!,7d187p!->}'=GQ!{{'!s;%!{|,!sK-HO2Q2]!x%/IQ7z!sG-JQ!{h%6\!w,$]!{`1=KQ8>!sT-LQ!{V/2]!#Ze%]!w@2MQ8A!s\-N!{/,=H!w+0OQ8D!sO-P!sO,2]p,1G!sP,QQ=!-#1$]Q1CQ9^!z-,1OfF!$-1$=RO2S=S!y{$RQ<nO2S=TO2S=UQ1GQ!s?+!#4O-!tF%VO2S=WO2S=XO2S=Yg03d`S=ZQ=SQ=T!s+$Xg03eIS=[!s4$SQ7;p-0Q=SO2O3Q9!#4_$C!v6$Cf!,]a$T!s4%!%SU$eoS=\Q2P!%R8%1i3z1y!sM$z!sS%S=]Q=RQ=R!#6O%=RO2Q<nQ=Wg03fMS=^Q!#`;429!t=/!s19!sJ$Q1C!s~%g03g3S=_!tg+gVS=`Q29!tg&4O2i3{1m!sc${i3|1n!s1$|S=aQ1eQ1e!%[L&!}9$bQ<mQ=VQ!tl84E!tlE!sJ$!tl+Q!tg'Q=`Q4E!tb,!t]%!tX'c!x$%Q9eQ<lQ1ug03h:S=d!%]h%!tL&fQ4f!tD:5=!t>&!-}8%2!wJ'eQ!%^$$9eO<S=fOBOBS=gO<O6S=h!#vi&!#ZPF!#YrE!-KP$!z:%i!-KP+=!-U;+=W!#uI1=j!-KM/=!-U84=k!-KM/!sh0!sF$l!#f{?!#u=9;@O2S=m!,CP9`O2S=nO3!sE&:[g03h_S=o!yx%iHS=p!sO$!|z$qQ8SO3S=r!#QR$Q8UO2S=s!tG:?O2S=t!s:&=n!#v{0_O2S=uQ!sq2v!sq&!s/,s!,C/-O3O3S=w!#wE=!#w?&7!s<0:_f7!#w<,7!#ve/2!sm6:\!#wm/!sc=!tRG!#x6$7O2S=x!se2!t#1!tP0^!tD=O4S=y!,EWX!#r7F!,a++=z!#`E+!#tPa9xO2S=!,ZT&S=|Q:gO7O8S=}!#s8C!#tQ\!%fs+!u=j11Q1vO1O2S=~!#{a'!sc?=~!tW0!ui$>0!uiZ!,JWV6}!,Ec/O6S>1!#ecN!#yW%`O2S>2!#`H&2O2S>3O3S>4!,Jy'Q!,Jt$6}Q6zO3Q=~O3S>5!#f=,!uiB!-U27!ww^>!#}6'>6!u_G!uT+4?O2S>7O3S>!,j2$1!x'+!t]X:a!t]0!sSA>!-S;0!tC$!vXB!y+W={!y+49!t6w!yT&3O2S>:!tA4;!$%N|>:!xl+<Q!$&az!xH%!#~v$:jQ!,S/,Q!$&CF!$$,-!#4F\!,wn&71O3S>=!um+>!z#B=!#8:/O7!$$s-S>?!$$|R!s+$X!s+$Y!s+$Zi3}4__x!,~%$}p!$$r,!s8$[!#@\A6TQ:w!#As%>@Q!#UC,f8O2S>AQ2Pf8!#Lb0>BQ<q!,S#'S>!#XD&1Of6!1+P%!#N%%f!zQ$Df9O2S>E!#Kr&!-Zz$Q:v!#pC$f6!~k&F!-Z{+Q2MQ7C!$%<&>F!-['+!t9$f9Q2NO3!tR-GQ>G!u1,:O2S>Hf>!sr-Q1Pf9f8O2O2f@!s}%:zf9!$'E,Q1Of9!#M>$>I!#E9$>I!#T8/!s+AS>J!sA8!$&mG3}!$&s4f0Q58!-8o$4G!-zT%Pf!-jY%>KfUfN!sA$!$Ea+,1KfVfSfZf[p+02Jp!&t:&Cp+04Dp+04c!$&y%CS>!%|A$!#vm{2aO4i3~2r!#~p$~i402q!s2$!-[W$!-\I$!-\>$!-\3$!-\$$3:i412r1!sP$1i422q!s2%!sn%;!s+$<!s+$=!s+$!|B$3?i432r!t$$43i442q!s2%!$#r$@!s+$A!s+$B!s+$C!s+$!&#m$!t^%!,XV$E!s+$!,X\/!sJ$9O3O6O8Q3WQ5F!+P|$>MQ>!{1$1bQ1?Q>MO1S>Ng03j1S>O!#ad%G!1AI&3k7S>PQ!#up$IQ!#ukdF!#uk;F!#uk-!t3'!+-A$!#uk,F!#uk@Q;8O3Q;9Q;:O4S>QQ;XO2S>R!/-L$1Q1`O4Q5HQ>Mf0O2S>SO!1@#'3lAS>Tf0O1Q>PQ>QQ;`O2O3O2i452bspB0145O2eQ!#y,+Q;;Q;aO4eQ;3Q;4Q;<Q;bQ<ig03m>S>U!sN'!vJ$4?Q23p+02;!$+k~!$+k~!$+kn7GQ6uO7S>V!#;0'!-\#D!#8x$S>W!$'T'Q8!'W$$>XQ!-[~0!#4H$S>Yf0Q4Ap,1Sp!&#=$p!$'5~!$'5~aS>Z!yP~!yP|!-'nf>7!#Nm'!-[~?4?O2!&6j-!xQ~!xQz[!xQ7!/2W$QQ:?O1S>\O2S>]!#\J+>\!#\J'!#d3$!sH%^!#\U1>_!#\U/>\!#\U3>`!#\U/!sh0!sF$a!z+=!-:L?!z+%5eQ!%|1&>!/#y&9|!$Uo-9}!u&3c!zb~5c!#l''4:O2S>d!#mG%!ut%dO2Q6WQ!#oe34<!#lW&>e!t}1!{\&5eQ!&$@&>!/%m&9t!u^0u!u^3gQ5eQ!%|=&>h!sN&:;!$Y,/!/&H2>i!s\$!%}u%>j!sN'4!s\08!s\3k!$X$1!#G|%!}]3!#]I0!$WX<8Xf2!#\r+S>l!s51m!s5/!s2/!$VzE!#UOO!/$rC!#L}&!#To$n!#ToJ!$RM85O6S>o!#M_An!#T`~!#T`'!#\n+9O1O2S>p!#SU3q!#SU}p!#Pf'r!vK;6O6S>sO7S>t!#\OH!vX&!$D%,:?O1O3S>u!#[}'!#Q;N!#Pm@!/'=$!/&j&0!#O@%v!/'=,3Q2MQ>v!#O8+8c!,|[,!#O$&3O2S>wf6O2S>x!st&3!st&yQ!#772!#6Y,!#N&,!#Md3!#Ma$A!/I7'7Cp,1SO2Q4=!s?$!#@i%2Dp+0!s9%>O!-uk$!#;H~!#;Hui46!$MO&6pB2146i47!s8'7!s8$7i48!s8'!uZ$48i49!s8'9!s8$9i4:!s8&1!#Mc$:i4;!s8'!#NS$;i4<!s8'!#OC$<p!#<n%z!#BA~!#BA{!#HhA!$fBVz!#\1/!#fQ$!#kk'>|!}vB{Q7EQ>n!#6\+!-NRC!|T$f0!-NW%2O2S>}O2S>~Q2PQ>}Q>v!#Wz%!-NH&SO!-}_$!#Co~!#Co{O:Q3WQ!#T:->NQ!#T,2!#Q>&^O2!#4:$!,dP'O4Q!#Qq+Q!#Ql0!$9t%2O3S?0!#{K$!#Qn7b!#Qn0eQ<hQ7S!sy'P!sJ$!sr'S?1Q?1O3!sk4eO4eS?2!sn-iQ<gQ!$9,,!$P/$:AO2S?!%d,$DQ:DfQ!$98&D!xk$!#dW$D!$984D!$3t$:DQ<nO2Q<o!s1%Q87Q1y!#ys$?4!$/Z'!s:$!$8W,!sI+5!sm%!s6+6!$/c,?7Q7z!sA,8!#b/-Q?!/U+%?6!#b-0?9Q8>!s[,:!$/i/!s[%MQ?6!$/i0?;Q8A!s[,<!$/?+?5!$/h-?=Q8D!sN,>!sN-6Q1y!sN,?Q?5!s='CQ=1Q=5Q=6Q=9Q=:Q=>Q=?Q=AQ=BQ=DQ!$3x$!$3cR=GQ=IQ=JQ=KQ=LQ=MQ=NQ=OQ=PQ!$144=UQ=YQ!$&2s=iQ=jQ=kQ!$$vC!#~@,!#{ND!#yVD!#w5[!#vGP!#sf'1xO2S?@O3S?AQ8\Q!#u{6!#kFfp!#k>X>@Q>BQ!#jY01xO2Q!#jE,!#gvrQ!#fp~!#fp&!s4$~p!#fdE!sJ$!#fXG!sJ$3p!#fLy!#90CRQ:A!#cx+!#8{;h!#ci$!#8s;i!#8s0jQ<fQ!#c^41y!#c^$>ZQ>[Q!#Az~!#Az~!#Az~Q6zQ!~7%B!#Az&?C!sdA?B!#Az`!#3S$DO2S?EQ2PQ?D!#Az~!#Az~!#Azfg!#Az;!#A[?j!#A[3eQ!#@}/oQ<d!#@}-!&ii,6EO1!s0,p+01C!$j=&!sE+1!/<g'!#p+&!#A9,!|T~!|T~!|T@!|=B8\!-SJ,!-xq@?F!v[+f0!vS%1!s>$Gf0!vl&dO1!{F~!{F~!{F%Q!-i9&!y@$!#F}&!s8/!$L`/!s?+O2S?HQ2P!sc2S?I!#~w$!sC3=WO2S?JO2Q=ZQ?HQ?I!s+$JQ=[!s/$H!$LE%?H!$LEA=]!{_7!/De&!tm,!$L0$Q!$Gi$!{L~!{Lq!#E\,!%=wM!$Gc:1ZO2S?K!%=z6S?L!%=}K7Q:\O4S?M!#e</!$Cw5=xO4S?N!$ES-!$E;C:_O4S?O!$D]<S?P!%>>|1!/nG'?Q!$A]+2GO2S?R!#<3'SQ:gO7S?T!#chY:fQ:iO7S?U!sg[hQ:lO7S?V!sg[!%;Y;<O6S?WO7S?X!$8?C!%:|C8a!tnD!#h3E{O2S?Y!#7N/S?Z!t$`!#gm$?Y!su+[!$:ZB7G!#BVD!$9w/S?\!$9z-!#MU{B!%;QF!%;T&!{F&f5O2f7O2S?!05X'N!s6%^f9O2S?_Q!%;N$;O2S?`!s3&=O2S?a!#xD$f5O2S?bQ2Pf5!/Gy$!#;\$8f6O3!sw&!sp$cQ1GQ!$:|&!$82L!#O1j!s+$!%;v0!+Dq,!0Xm+!%<$-!$1l%f!2Id$!#9;%fO1p!'RQ&ap+04ep!''~%6Jp+06Qp+06Rp+06SOCp!#>>~!#>>}!/lI$!/l>%aO4!#ObM!#Fp$[O2S?dQ22!#OmEn!#OmAo!#G,0wQ<cQ87Q2!$A[$S?e!#_h+28!$qA0!sI'f!#_h$!s6+g!#_h-hQ7z!sA,i!#_h0g!#_h%g!#_h1jQ8>!s[,k!#_h0g!#_h%g!#_h1lQ8A!s[,m!#_@,f!#_h/nQ8D!sN,o!sN-gQ28!sN,pQ?f!s=&1CQ87Q:L!sZ&q!v2,:L!v20!sI+r!#cc%!s6's!v2/tQ7z!sA,u!v21s!v2&s!v22vQ8>!s[,w!v21s!v2&s!v22xQ8A!s[,y!ub-r!v20zQ8D!sN,{!sN-sQ:L!sN,|Q?r!s=&1CQ<pQ<uQ<vQ<xQ<yQ<{Q<|Q<}Q<~Q!$ta1?4Q?7Q?8Q?9Q?:Q?;Q?<Q?=Q?>Q!#cp187Q9!$w5$S?}!w-,9t!w-0!sI+~!w-%!s6'@0!w--@1Q7z!sA,2!w-0@0!w-%@0!w-1@3Q8>!s[,4!w-0!s[%MQ@0!w-1@5Q8A!s[,6!v^-~!w-/@7Q8D!sN,8!sN,@0Q9t!sN,9Q?~!s=&!v2&|!sZ&:!v2-|!v21!sI';!v2&!s6'<!v2/=!v2$!sA'>!v21!%NO%@<!v22?!v2$!s['@!v21<!v2&<!v22A!v2$!s['B!ub-;!v20C!v2$!sN'D!sN-<Q9|!sN,EQ@;!s=&!}F&4!sZ&F!}F-4!}F1!sI'G!}F&!s6'H!v2/I!}F$!sA'J!v21H!v2&H!v22K!}F$!s['!$v#0!s[%MQ@H!v22M!}F$!s['!$u~,@G!v20O!}F$!sN'!$u},@HQ:4!sN,QQ@G!s=&!v2&;!sZ&R!v2-;!v21!sI'S!v2&!s6'T!v2/U!v2$!sA'V!v21T!v2&T!v22W!v2$!s['X!v21T!v2&T!v22Y!v2$!s['Z!ub-S!v20[!v2$!sN'\!sN-TQ:;!sN,]Q@S!s=&!v2%2!$nI%@^!#:j,C!#:j0!sI'_!v2%!s6+`!v2/aQ7z!sA,b!v21!'SF%@`!v22cQ8>!s[,d!v21!$+$%@`!v22eQ8A!s[,f!ub-_!v20gQ8D!sN,h!sN-`Q2!%$/+@iQ@_!s=&1!%+o/4ZO2S@j!$:T$@kQ!%+\34[O2S@l!%+\/@l!#E:%Q2\!s3,!t<,mQ7z!s>'S@n!%+\:4\O2S@o!sM&pO2S@q!va$p!#FA/S@rQ8>Q!sO+sQ!%+T94]O2S@t!sM&u!vy&u!vy2vQ8AQ!sL+w!%+T74^O2S@!/Od$!w60yQ8DQ!s?&S@z!%+T74_O2S@{!sc%@{!sc,|!vZ$!s?%S@}!s]3!xz$!sA$~Q1C!#vg6!0UZ,!x_$A0Q4_Q!0D%+5!sF1!uj'!tN&A1!$Bj;!0O3%!s{%2Q4=!s{/!sA+!sv33!0NO/!sc%4Q4X!t`0!sF0!sh35Q5eQ6:!sb&6Q6<!sb0!s@&!s\37!#[,%5eQ6>!sb&8Q6@!sb1>!sb89!s\$B!s\&:Q6D!s\1B!s\8;!#\AM!0H8%!t/%<Q6Z!t/,=!%tA2A=!t]$a!sT&>Q6c!t]1a!t]8?!#Q?-!s%2Q!#QN8!s%1!$|j8EO2SA@!s:1DO2SAA!$|~&o!s+$p!s@$2O2!sK'CO2SABO3SAC!$}31AD!t:&!s/+!tC3FO2SAE!%#P2AAO3SAF!s=&A!tI+qQ8PO3SAG!t30H!t3'H!$~73AI!$~7E<!s<0!$|i$;O2SAJf<!#^_,<!#_G/!$~A6!sa%:O2SAK!sa2!sA%8O2SAL!sr4!tkG!sg%<O2!$~M14!t5-3!sh0:_f5!s]&9O2SAM!tF3O4SAN!$~RY!$}}D=|!#^<:>O6SAOO7SAPO8SAQ!$'3~!$'3M8_!$zI&7O2SARO3!$'0:!tT;!$z,P!v;9?O6SAS!t~J>7O3SAT!$Kw/SAU!$yk_!%ty+AV!ts;@O6SAWO7O7SA!#cHC!$xtD!$w{[><!tp;AO6SAYO7SAZ!t&Z!#}Y@QQ70Q!%~['!tT;BO6SA[!$y?~!$y?$>2Q8^!$y?+!t\:CO6SA\!&$6~!&$6%J!&$6+A]!t\;DO6SA^!t\~Q!#mc+A_!tT;EO6SA`!tT~!|^/a!tT;FO6!&%Vn4O2SAb!tE+c!t$C!$VZ\2?O2!$VR2Ad!u@`!&&/%^!u5+e!su,r!tvV!/yj0;tO2!%rE$!#6C+3O3SAf!|K+!#8xM9zO2SAgO3SAhQ70Q!%&%'!%%Q0O8O8SAi!s1,j!#niji4=4__x8pB014=i4>4__x9!s4$>i4?5__x!0%`$4?i4@!s5$1!s5$@i4A!s5$!#gA$!%tz&!#oZ3i4B4__p5!sL$Bi4C4__p6!s4$Ci4D4__p7!s4$Di4E4__p!tY%Ei4F4__p!tY%F!#F/b!#PP,!#Bx$kf=!#O9'Al!%'o/=O2SAmQ2Pf=!#Gd/SAn!$@0/4!3-3%OQ>Df>O2SAo!#Nj&!$[>%@Q!$ZH$4Q4?!$3'&!%'U,4O2fAO2O2SAp!s}%f>Q!%'O0AqQAq!ti,?O2SArfEO2SAs!s=&!#s3&>O2fG!%'h1=f:O2O2fI!&/}-AO2SAtfK!s:/@O2fM!s7/<O2SAufOO!&00&?!#sC'A!tr1Q!%+i$@!0BV$!ug%?!|5$Q1Of@!#m|$!$^@&@!{X$!sI%!v,%!#Kb0!s+_SAv!sA8!#tDM4=!s+$>!s+$?!s+$@!s+$A!#tb:!sD$!s>$4!s>$4D!s+$E!s+$F!&1x15<!$_Z$59!$_Z'4!0e-$SAwQ4=Q2PfH!#Tr$Axp+01HfH!sU%!#ub?2sp!/]v,p!&2p'1Sp+01IfMp+01!s'$Np!-h:%!'{a$5p!'wA&Tp+05Up+05!&vr$p+062p+07Gp+07K!%/K%TSA!$3G$!#v3~!#v3O2ai4G2r!$`@$Gi4H2q!s2%Hi4I3H!0bp$4Ii4J3H!0c6$4!+/+$!tB$2!$Hu$ki4K2r!$a>$Ki4L2q!s2%!$J=$!tZ$2!tZ$2!tZ$2!tZ$2pi4M2r!#w1$Mi4N2q!s2%!+/t$!tr$2!tr%s!s+$!0l'$ui4O2r5!sP$Oi4P2q!s2%!+0F$v!s+$w!s+$x!s+$!w6%zi4Q2r4!sP$Qi4R2q!s2%!+0p${!s+$|!s+$}!s+$~pB2130i4S2r!$JG$Si4T2q!s2%T!sD$!&3Q$!$K1$!&39$!$Jk$!&2y$!$Ky~!$Kyi!#3u'!$\A&sO2SAz!#4%&!s<'[O2SA{!$a-$A|!#48&QA{!#<k%}!s4$z!#4='!#{$3w!#{$0xQ<b!$Ko528!$Ko~!$Ko~!$Ko~!$Ko2ARO3SA!%Q<&SB0!sdAA~!$fka7O2SB1O2SB2Q2PQB1!$Ko~!$Ko~!$Kofs!$KoXx!$Ko3a!$Ko0{Q<`g03nZSB3!&^\B!%<u$!+DH2T!+DH%Y!%{0'9^Q9_!s7-!#?n&!$=R,B4Q!+DC3Q9cQ1YQ2NQ7S!sr+!/O&&!%go%!sg,5!+DB'!%4e~!%4e~!%4e[?Q!#Ku&!%4e:B4!%4]~!%4]~!$5+$!yY'!&%q&?!yY%!x{'1Q!3H=$B6O2SB7!ya:!yX2B5Q;?QB6!ya&!sb%8!y\~!y\~!y\a?QQ7E!#Q{%!u}%9!ygD7!yg~!yg~!yg'O@SB:g0408SB;Q!+K3%Yg04!1uT$!%PE-!#5I,O6SB<Q9iO4SB=!s\'!ym&!s?+>O2SB?!y\O!%:sE>bQ!%:C~!%:C/9O2SB!&$K%BA!#PR$QB@!%:F:;O2SBB!sU&!&lS2BD!ze&>fQ>gQ>hQ>iQ>jQ!%8l3!#UeV!#sK1!#t]'?K!%s,$BE!#rt&BF!sS&!s/~!s/J!#tB0!s$;!$U0K:Q:_O4f:!#rW,2!sO:AL!sO1!#sr9!s+%AM!sz0:Q=x!#sf?!s\&K!s\05!sh0!#ss/!%='Z!#_vD!&lo+^O3SBG!s-&H!#eU/!#F%ATQ70QBG!#F%,!#rKn?WQ!#qM>!#px<=O6SBI!t_uAO!v-A!v[%!%nEh!vt+SBJQAS!%@<~CQ11Q32O1SBK!#hh3!#t5C!%@[Z>rQAW!#mZ[?SQAY!sd\BJQ!#sh]:fQ!#rp]:hQ!#qx]AaQ!#q0F!#n}D!#n/D!#mZg:t!#mZ&yO2O3SBLQ70Q!#mOI!#m6$!so21V!so%M!#mL;!s$/!$]/h4=!s+$>!s+$?p!$]A:B014!s>$4!s>$4D!s+$E!s+$Fi4U5__p!#mp%U!#=h_!#[L'1P!1M>$SBNf2O2f1!#hD'1!%Fh$BOQBNO2!1+O%Gf;!sE&2!sE&P!#kh32O2f<!sX->!t9,2f4O2SBQf4!#lH4QBQO2f?O!%po+<!#lF1BRQBRQ1GQAmfC!s`+!#l9&<O2fE!#l917f9O2!#lQ+Ar!#lC0>O2SBS!#lC&AkfM!#l$'>!tT+@!#l$7?!#l$,Q1Pf>!&gR$BT!zf$!#kr$!#l3/?!#l3&QBT!zA%!#l4m!s+2!#l'_!#kwT!s+$U!#k}94@!0Wk$BU!vK&!,>d'BVQ5!0Y8%2N!25@$!#l?%!#Fs,@!$B>%p!,s60!#l@4!#l;:,2spfTp+02Cp+02Gp+04;p+04<p!%Mw&[p!&xL&ep+04ip+059p+06N!$c?$!#l6$!#g]$!$c@~!$c@~!$c@%!#l=%!#lP$:pB!#l{$V1A!s7$V!#gD3XO2SBW!{:%!#g-&!#f{$BW!{++!#^;3{!#^;0}Q<_!%Dq4;|O2SBXQ1`Q28Q28fy!%&l&8Q1!%&e'8!%&^~!%&^~!%&^dA~Q8\Q!#fv'!#fDE!vQ$B1QB!0aP$!#f'~!#f'~!#f'/!$hs%!%&M'8!%&F+6gQ2P!sC'SBY!#7m$!s<+=WO2SBZ!%%~$6gQBY!s+$ZQ=[Q6gQ6g!%%~%6g!%%~E8Q28!%%p&8!%%i~!%%i~!%%i9Q!%xWr!{<?!%aA$!&~1'SB[O7SB\!#DX+!$7Y[A!&BFH!#p,$!&4}/!#p/G81Q!%ak$4:O2SB]O2SB!&WG01!#pI%_!#?+$B_!$X`/!}G/!&~i$!1#[,!$ub~!$ub~!$ubSRQ;|!$uWEr!$uWA}!#9X/<1Q<^!%=L/!,&r&!s&$+01E!#9R$!$U;$!#6$%p,1G!#9T~!#9T~!#9T%?FQ?G!,,p$!#82~!#82~!#82%!w`$!#83%!s2&!#84&Z!4?$$!sE%SB`!#85%!s=+!#86$a!#86%ZQB`!s+$aQ=[Q6!s8$!#86%Z!#86C!yI'!#88$!vu$!#89~!#89~!#89n!17:-!sH:!1>P+!%1R$!#6QD7y!#N%%1!x?%!1#W'!%//6!16m-6Fp+06JO!&1q~!&1q~!#6=]?dQ27!#6=D<0O2SBb!#6@><1!#6@02Q<]!#H/~!#H/~!#H/>!zmD!#cz98b!wZ$!{+EI!#U}%1!#U}0!zx9HO2SB!zF$!#7O~!#7O~!&yd&!#P-$!z#%dQ?1O3O1!yz42!yz15Q<\p+05a!sj14O2!%nK7<5!se18Q<[Q87Q3!%l%$!$xe+36Q!$xe-!sF&SBeO2Q2\!s6,f!$uE+Q7z!sn,!$x_,Bf!#CB%f!$KL/Q8>!sU,!$xY,!sU%MQBf!$t^/Q8A!sU,!$x'&Be!$tC,Q8D!sH6fQ36!sH+Be!s:&1CQ?qQ?tQ?uQ?vQ?wQ?xQ?yQ?zQ?{Q!%1T~!%1T%?}Q@1Q@2Q@3Q@4Q@5Q@6Q@7Q@8Q!%-r1@:Q@=Q@>Q@?Q@@Q@AQ@BQ@CQ@DQ!%+81@FQ@IQ@JQ@KQ@LQ@MQ@NQ@OQ@PQ!%%V1@RQ@UQ@VQ@WQ@XQ@YQ@ZQ@[Q@\Q!$~t1@^Q@aQ@bQ@cQ@dQ@eQ@fQ@gQ@hQ!$|:1?eQ?hQ?iQ?jQ?kQ?lQ?mQ?nQ?oQ!%8P4!#\z'a!#\z%!$|^5bO2SBgQ!$|^-Bg!#:i%Q2\!s3,!z?/!s;&!$|X;cO2SBh!#~/%i!zW&i!#;g/Q8>Q!sI&!$|O;dO2SB!$~k%Bk!zo&k!zo4!sI&!$|I8eO2SB!$~Z$!{+2!s<'!$|C7fO2SBm!sG%Bm!s]+25Q!s<'!sW2g!w%'!$|:7A0Q!${V=A2QA3QA4QA5QA6Q!$yh'A8QA9QA:Q!$x`OA<QA=QA>Q!$w_s!$v7'!$%~'!$u~'AAO3SB!&uW'L!$w?'!$&>'o!$$p&o!s}3!$wA%GO2!$w>3@!&w]'!t&+=mQ!$w6&!t&+p!t&'p!$%t2!#<I'!$t$D!$rw~!$rwOAbQ7n!$rlS!$p#~!$p#+A!%Si`!uW+6|!'Wc%!&?:&!s}+!$c>+!#tw~!s+$!sh$!$bj<p!#u'?!|jcAlQ!$aX16Q35O2Q!$aN,ApQ!$`a$As!#qC%:Q2XO2!#n=$!#sL0?O2fH!#sL1>f;O2O2fJ!#sB-BO2fL!#s?%tf!1IN%AmfP!#sI'@!#sI'B!#sI7A!$`K-@!$`K'A!#s>0A!$`K'@!$`Ks!s+>!$`N~!$`NY!#sO$!#s&%!$`9$O!$`9$@!$`9^P!$`9$Tp+01Up!0?9%5;p+05<p+05=p+05!t5$[p+05\p+05ep+05ip+069p+07Np+07!#s-&!,eE$!$`;~!$`;SW2r!#rP$Wi4X2q!s2%Xi4Y3H!2C0$4Yi4Z3H!2CN$4Zi4[3H!2Cl$4[i4\3H!2D2$4\i4]3H!2DP$4!uS$4G!s+$H!s+$I!s+$!$`z5!s>$K!s+$!$`nA!sJ$M!s+$!$`bA!sJ$O!s+$!$`VA!sJ$Q!s+$!$`JA!sJ$S!s+$!$`>~!$`>~!$`>A<6O2SBq!#3t$!#wx1q!$_u;<8!#NI09Q<Z!$_u0GQ2XQ36p+03a!#VF~!#VF{7HQ7KQ!#TK~!#TK~2!1sM+!w=~!w=w!~J$!w1~!w1~!w10>]Q>_Q>`Q!&dD>!#^t~!#^t~!#^t%9!#HNH!1x/$!&Z9,!#_,D2MQ7x!$w;$Br!s4$@!&h>2!#_,+4D!#v9~!#v9~!#v92!$nn~!$nn~!$nnw!2+='SBs!ywBoQ7EQ78!$O],!$n`O35O2SBtO2SBuQ2PQBtQ7xO!$n`0G!$n`~!$n`~!$n`R<6O!$n`V<9!$n`3Y!$n`/<;Q<Xg042^p!+N/<!3PW<!3Q?$O=Q!3LH,G!$y4$Bvp!&cy$2MQ4@!#wL$O2!$`W~!$`WuBAQ!$_ZE!#RG+!}%3!$Zl%X!&q@>Y!'Pj/!s2F!$[5~6zQAgO3SBw!$[#S!&,r'!$Q-D!$Ud^>o!t-/!u_V!uQ%!$PjO!2:b+7!#ZEV!+3O+!s%$!#VM'0!|8$!$NL&BO!-5@$Q85!&ne54O2SBxf5O2SBy!si,3!#Vw'4!#W804!s?+3Q35!#W8=!#VB52Bf0QBUp+0!}o$Sp,1GfT!$Gu+O!#;_$!$GL~!$GL~!$GL=!s+$!#NM,Bd!ve%!#NB1d!vq+!#6o3;!#NB0@Q<W!$4b-36Q1\p+03[!s'+Y!$4d%+03[!y8$b!';J&!$4f~!$4f~!$4f1+04:!$4g~!$4g~!$4g&!0F9$!'n+,7WO2SBzO2SB{!$4~$!sI$B{!&IU-!s:$O2SB|!#^\$!sG$O2SB}!#bh$!s>-!'|Y/ZO2SB~O2SC0O2SC1!$5L$B|QB}QB|QC1Q=[!s5$|!$5L%B|!$5LD!z3+!$5N%!tj%QB{QC0Q!'nR^!'me'=bQBzQB~!'mZ_!'m%-7WQ4ZQ!'l|M=eQ1\Q4Z!'m&&ZO2O<OBOB!$7}~!$7}C!'7q$B~O2!'7f+!s4$!%1-$C0!#7A0!'7X/B~!'7X2!'7U/!sb012=!#P~~!#P~8!$J@Y!&Cu%!&z;'C!s'$3!#=p'C3!#QHF83Q1GQ7JQ2Pf!25^$!#QD3!#:T&9O!$HX~!$HX~!$HX]Bb!#:H$1Q1\!$9A>?!$HX@<@!#:t0BQ<V!&x}5EO2SC4Q!,:_,!s/+fP!2?[&!%{M'!#rl&!sI+!#;4~!#;4~!#;4/!,=R+!$Z,~!$Z,~!$Z,%!wo+!$Z3&!s7-!#;&%4_Q2P!sO1SC!,#/%!sB2=WO2SC6!#:g$4_QC5!s+$6Q=[Q4_Q4_!#:g%4_!$ZED!ys4!#8<%!w@+!$ZW~!$ZW~!$ZW~!$ZWI!#Ol':p!$$C$!$Zb+C!#O?-?\!$YGO!'<P$`O2!$YN$C8!y;%!#7_'ZO2O2SC9!#7b0!x@+!$7>%pB!$Y@~!$Y@~!$Y@]:E!$J%EA!#7fAB!#7f0DQ<Up!0q8$!$Cq1C!$C,%!$Cn5D!sj1GQ<T!#8R/!,8~,EO1!s0,fA!#8I%!sB-!$+8'!'`m&!#8K~!#8K~!#8K1!uF%!&o%~!&o%~!&o%,!wr,!#8M&!s8/!+<c0!s?'O2SC:Q2P!sc2SC;!~L%!sC3!#8b$<!#8b$C:QC;!s+$<Q=[!s/$:!#8b%C:!#8bD!z66!%QK&!tm,!&o%~!&o%~!&o%@Q!#N%4!$>s2NQ!%B['!$>3+!%@c=:]!&nX/6!s='`!&nH3!s4+!#:-Y:fQ!,'v]:hQ!,&{]:k!'~HG!,#ja?YQ!2O^/C=!$>T`zQ8\!&k?,C>!suC7G!#=L/!$>ln!'9?M!#cN&5O2SC?f6O2SC@!~t$?f8O2SCA!s3&:O2SCB!$<L%4O2Q2Pf6!&j@-5f7O3Q:vQ1GQ?^Q2Pf7!$b,8!$;Be!'TG3!$:R'!$:&+!&io-!&ia+,1G!&i},!&ijE!,#$%pB!#@l~!#@l~!#@lW1V!#@lEF!#@lAG!#@$0HQ<S!#?+~!#?+z!$G=D!#7~2!+HL'PO3SCCQ8S!#84N?M!&~c/!%Q_&?N!+Ek??O!+FJ:!#8SD!&~/D!&}hD!&}ID!&|gD!%F6D!#7&?!2bV$!'4b,!sr'!$%uD!&9$+CD!$Nvt!&zxX?]Q?_Q?`Q?aQ:y!#6d%6f5O3Q2Mf6f7O2SCE!#6Un!&y_j!#6d,d!'4+'d!#6n$Up!/DI&cp+053p+06Hp+06POAp!#Hj~!#Hj~aQ2M!%<d&nO2!#Nt&F!#t97H!#5m0LQ<R!$dlN!$h\~!$h\~!$h\~!$h\3!$h2L@kQ@mQ@nQ@rQ@sQ@vQ@wQ@yQ@zQ@|Q!&aj$!&aU:!$dA~!$dA}!&Z@,!$b1~!$b1q!&V&+BO2SCF!$b<<!&Crlp!$_[~!$_[k4!4/B$!$_[-!&=n~!&=nWQ!&;N~!&;NXpB!$Y8~!$Y8~!$Y8~!$Y8~!$Y8eJO2SCG!$Y86CG!$Y8<L!#<a0MQ<Q!&:/6C!&:/~!&:/~!&:/~!&:/2CFO3SCH!#GV'I!sdACH!&:/aBO2SC!xe$KQ2PQCJ!&:/~!&:/~!&:/e<J!$JMXM!$JM3P!$JM0!,4_'!%HW/!/Kn+!'VD$!s0'p+01D!%[7&!sE+1!%[>'!+Oi&!#mT~!#mT~!#mT1!uF%!']W~!']W~!']W-!wr+!%Z0'!s8-!']W0!s?'O2SCLQ2P!sc2SC!&XK%!sC3!#mT$N!#mT%LQCM!s+$NQ=[!s/$L!#mT&L!%ZWE!z95!%Ze&!tm,!$#;~!$#;~!$#;~!$#;'!3:+/!#~[OPf0!6e9$COO2Q!#~A3!wG%!#dr$6P!#~B~!#~B~!#~B^?dQ2B!#dTEN!#dTAOO4eg0448SCP!#75$O2O6!s$Yg044YSCQ!t//!,F&%aQ<jO3O4SCReQCRg045f!s?$!t\'GQ>QO3!sU&<OQ!,Fk1!,F}'!,GR'!,H@'!,He'!,I@'!,I}'!,JP'!,K;+!sw+!,Kx&!,LM'!,M8'!,Mp'!,NB+!,Nu'{!sn3!,P5+!,Pb'o!sJ4!,Rr'i!sA4!,To%Q;a!#;J&O3!s$YSCSf0O4Q!wF+GQ>QQCSO4SCTeQCTg047:SCU!y>$=!-+|%JQ3~O2SCVQ!7-=$G!sD2!6a#%lQ1fO3O2SCWQ1tO3SCX!sR<u!sR+YQ1zO3SCZ!sR<~!sR+[Q24O3SC\!sR;22!sR+]Q2>O3SC^!sR<A!sR+_Q2FO3SC`!sR<H!sR+aQ2IO3SCb!sR<K!sR+cQ1hp+06DO1O3SCdQ5nO2SCeO2SCfO2SCgO2SChO2SCiO2SCjO2p+06=QCUQCXQCjp+06<!s4$ZQCip+06;!s4$\QC!t#$:!s4$^QCgp+069!s4$`QCfp+068!s4$bQCep+067!s4$dQ5np+066Q1f!&<n$!s$,!uF,CVQ1hQ!+kN'J!+kNeG!+kN;G!+kN-D!s1+3]Q!+kN-G!+kNNCkQ;XO!2jj'!uK&W!uK&CkQ;_!sD4Y!sD-f!sD4[!sD-]!sD4]!sD-YQ;s!,^M$Cl!sO4_!sO0<J!sO&m!sO4a!sO,<I!sD4c!sm->Q<=O1SCn!sL&5!6G@$!s$-SCoeQCoeg047UQCk!xA%3h!/kB$g048cSCpO2SCq!/pp%CpQ1eQ;XO4Q3hQ!s=0lQ;_!s=6uQ;f!s=6~Q;]!s=522QCl!s=6AQCm!s=6HQ<I!s=6KQCnO4Q3lQCq!y'5SCrO3SCseQCsQCUQ1G!&qA$p,!5sl5!s%~!s%Q!4WSHSCtO1SCu!sPE!s$?SCvO1SCwO2SCx!#GO$1GQ:{Q2PQ1UQ!s?%yO2SCz!sB&50!v_$!~K&9`O2SC{O2SC!7'F$!$HH3!si%}O2SC~!sH&!#I0%!~q$HO1O2SD0Q!+#D'H!&Z4$!uU$D!sC$2O2SD!{a%!%kY-1!5xu4!6|l-!s%~!s%=q!w9E!s$cSD4O2SD5O2SD6!vp1S!vp-7!#L]+HO1Q!vh%8O2SD9!s[/p+06EO2SD:!$aA$6E!sQ&;O2SD<!sQ23^O2SD=!$al%^!wn$uO1SD>O2SD?O2SD@!ta0!#7^$!ta&A!$<n+!ta,BO2SDC!#;Z$DDO2SD!t]$FO2SDGO2SDHO2SDIO2SDJO2SDKO2QCUQ4=QCx!#T\~!#T\{>WQ!+xo16O!,|~~!,|~~!%,t~!%,t}!#o%%!#Qwk6uQB[O7SDL!$'RL!&e9&CwO2SD!&I]&SDN!#rnF!-+I0B]O2SDO!$R&$!sv%P!#pZ2!-+2$=!z1~!z1~!z12O4QCUQCzQDKQCUQ:{QCyf5!zG~!zG~!zGZ!-3HJ:tQ7EQ!yu+!yrP:~Q2PQ;0!yi$!yf9!-2r+:!yg~!yg~!yg0|QDJQCUQ50QC{!#9R~!#9R~>Yf0Q52!&|~'+04Z!#9V~!#9V~!#9V~!#9V~!#9Vu!#uPF{Q1CQ51O2SDQ!%4z5!#:0D9f!#3-V!-?E+51O2!$MH$1Q9`!#3;950!zZ~!zZ~!zZ6!#3>%~QDIQCUQ4_QC}!#Ej~!#Ej~!#Ej$b!$ij/b!#3?~!#3?~!#3?~!#3?~!#3?u!$pE/!#E4VC8O2Q!#E#:_!yF~!yF~!yF7!~'%D3QDH!s/$0QD2!$Tu~!$Tu~!$Tu@!+UA,!+SRD!$S:~!$S:N!$d5D!+OyD!+OL,7GO8!$R_~!$R_Z?bQ1bQ1Cf7f5O3Q>AQ?^!$RYI!$R_~!$R_9!#Zl%g!+M@/!2E~$4X!~p$p+04fp!'VK%6Kp+06Sp+06TOBp!#31~!#31~!uj$3!#36%6QDGQCUQ6ZQD!#Q:~!#Q:{!5#v16K!$%[~!$%[~2!%cr~!%cr~!%crA!#4z8!%jFJ!#\Z-D4!'v<'!$00FBr!#IA$D4O!%jB9E!yB~!yB~!yB%!}w&9QDF!s/$7QD8!#I4~!#I4~>Yf0!#l_+g!5%P&!s5+p+06Q!#ID~!#ID~!#ID~!#ID~!#IDu!4N4O!~V,!/&|,DR!#IyHSDS!#I|/O!#U/&D1!#U/6SDT!5TX$!#t6'!2]T$!z@~!z@~!z@7!#35%<QDE!s/$:QD;!#35~!#35~!#35%p+06d!5h&$+06dp+06P!#3'~!#3'~!#3'~!#3'~QDSQ!|J,!wN$!wU~!wU~!wU5!|@&@QDD!s/$=QD?!|@~!|@~!|@/4=Q2`!'7R$=p+04:!#^c~!#^c~!#^c~!#^c~!#^cv2!#<EW>!#GuK!#_=48!#jH'D>!#jH9!~p'4=!z,~!z,~!z,5!~p&CQ5n!s/$AQDBp+065!#_O~!#_O~!#_O~!#_O~!#_O_!%D1D!%C\,DR!#_O~!#_O_!%BY$!%Bx+6f8O3!s<%!#Fc/!#_]~!#_]X!#_O+!%3H+!#_]B!%C-%!#_]~!#_]~!#3D$!$Q#4!$Q''!$>q%g04:1SDU!$Q,%K!$Q,eH!$Q,;H!$Q,-E!s1+3^Q!$Q,-H!$Q,NDVQ;VO2SDW!%v_$DWQCwO2!$H&'!#My$DUQDVQ;WO2SDX!sO&X!sO>kO2SDY!sO&YQ9`!sO;lO2SDZ!sO&Z!sx>mO2SD[!sO&[!#Pq$!sO8~O2SD!-1d%D\!#\r$!sO7<<O2SD]!sO&]!sx=<=O2SD^!sO&^!sO>>O2SD!'@7%D_!#=F$!sO8EO2SD!+u}%D`!sx'!$Rd4O2O2SDaeQDaeg04;;QDVQ!$Rc$5=Q1CO2SDbQ3k!%~/%;VQCwO4SDcQ3hQ!s@0W!s@&d!s@4kQ9`O4SDe!s@4l!sZ&f!s@4mQD1O4SDg!s@4~QD4O4SDh!s@3<<!sZ&i!s@4=!s@&j!s@4>QD>O4SDk!s@4E!sZ&lQ3lQDbO1SDm!{S7SDnO2SDoeQDoQ1fQ5neQ5neg04<J!}i&L!}ifI!}i<I!}i/F!s1+3_Q!}i/I!}iNQD!{r$peQDpQCUg04=YSD!4B$%6K!uL&M!uLfJ!uL<J!uL/G!uL,`!uL0J!#47OrQ3kg04>gSDsQ42Q;zQ45O4SDtO4SDuQ1GQ!u\-!sU$Q!sP&q!/>F%;tO3SDv!s^&!z{$x!s^Bg!s^,y!s^&zO4SD{!s^?!t0'|O4SD}!sP?u!sP&~O4SE0!sP><7!sP%E1O4SE2!sP?:!sP&3O4SE4!sP?K!sP&!s'$6!v$B[Q1xQ:JO3SE7Q7<O4SE8O4SE9!s^D2B!/:h$E:!s^&;O4SE<!$S'$E=O2SE>O2SE?O2SE@O2SEAO2SEBO2SECO2SED!$S'$!$T2%WO!+FY&1U!'^d$2ZO2!#py~!#py~!#pyT:!5T\I!'TP$BM!#pqM!w$&Pf!/SE$O!'gO&1OQ;0!1CO$EE!#q442spfV!#wN~!#wN~!#wN~!#wN~!$N'~!yV$!'xD$!/ZBX!/Z1';0!}Y,!#VT7!$N3,<!#VJ~!#VJ~!#VJ%!$a]+OQ>PQDr!'l:$EF!'k|%!v1&EF!v1,O2eg04@3SEG!sV$zO2eQ42p-0Q9!#6C&DtO3g04A>SEH!#6d-9g!sG-SEIO4Q!sl%EIO2n01!6<\$20101eQDueQCUQDxQED!#6J+!/DK$!td$:H!%B|$!#6J~!#6J~!#Sr8!&[H8!%e:%!,+|?4Q8Y!+7{14!sU1Xf4Q:^!sJ1O!&[UF!s=:!#7rD>4!%dR3!sr\!/fR/!9%m&O3SEJ!t237GO8SEKO!,'\D!#cW8A]Q>s!%yM[!+z/<7O6SEL!t#\>6!%{r0>>!#[Z^!%wbF!~{'f1!+`3$EMO2SENQ5gQ8!2@I&E!2?T%QByQ1GQBxf!'6-%Bxf9!#<~,f4!%MM%!#[KV!%w-R:Hf>p+04dp+04hp+058O;p!#7Q~!#7Q~ag04BHSEPQ23!#>7~!#>7~!#>7W!$l>J>{!#>7\DOQ2MQEM!#>/=!$k|'8O3SE!1v@$!#>1~!#>1|2!#>38^O2SER!+6&&!#>3%R!#<M+O2e!#=@%Dv!#>-6wO3Q!#>%:wO3SES!#>%+S!#>%5x!#>%${QEC!#>%,D!#>%+C!#>%~!#>%~!#>%'Q!#=uN!s6'2Q>m!#=7~0Q?A!#<'2!#;~]>6Q73!#:?3!#:;J!&oL-!#9o,1xO2SETO2SEUQ!#9c'1GQ84f3!#9V-2!#9V8!#9J/!~-%A!#8r$CfM!~3%!6\e$!#On~!#On|EPQ1y!#8c~!#8c~!#8c~Q?B!#8ccT!#8c9Q!#8S~!#8S~!#8S>gO2SEV!#8S1V!#8S7y!#8S6z!#8S=zO3SEW!#8S+W!#8S5{!#8S$}QEBQCUQ:YQ!'+@&S!&vC$2ZO2SEX!{S~!{S~!{SZ!/-h,!#N,F{!{SW>XQEN!#A08A!#A0/!27r$!#^n~!#^n~!#^n~!#^n~!#^nT!#5xJB!6:c0SEZ!#5{U1Of1!}V/[!#6,~!#6,~!#6,:!#6'7[O2SE\!'/Y/QE\!u~/]!#6-+;!#G[7|!#6-=|O3SE^!#6-+^!#6-5}eQCUQE0QEA!#G[+2=!t]+2<!#^^~!#^^~!#^^>!#Gj;!#]z'!+ne-!#^n>5!#^J$!sU/5!sU1Yf5Q:\!sJ1O4O4SE_!#H`|!%{F$>2QAR!,ZT+!#HkeA]Q!#\j]A_!&Y^^>6!&Y^G!$;@,!#]r+SE`!$:S^!&VaI!#Jd,27!~2$!#K1'C@QCAQCBQ?b!sM,5!#]cASEa!#]lD!$:9$!#]rQ!$rG$<f1!#]v1p+06MO=pB!#L9~!#L9~QEPQ28!#=?~!#=?~!#=?~QA~!#L9b!+P5%!#L9~!#L9~!#L9QsO2SEb!#L91b!#L96;u!#=16~!#=1=~O3SEc!#=1+c!#=14E0!#=1$2QE@!$+5,O!+9-%2;O2SEd!tm$SEe!tp,d!#=G~!#=Gy5e!uI'!u]&36O2SEf!/D:+E!7Hs1!#=zW!#<`~!#<`$:mQ7n!#<`A!#:%~!#:%'7r!#9r+!#9<~GQEdf3p!+nO5!#9<~!#9<~!&&D&!#9B$36!$5x~!$5x~!$5xT!6cVJ7o!#9?O!sY$yQ2MQ7q!#963!%-0+IO2SE!xZ$!#9=~!#9=~!#9=7<6O2SEh!#9=1h!#9=6<7!#9=5E1!#9=<E1O3SEi!#9=+i!#9=52!#9=$4QE?!s/$fQ2MQBv!#O8~!#O8~hQ7pQ!6pF,6MO!%4X~!%4X~!%4X~!%4X~!%4XX!#3c+!#[hD!#39%!#[M0Q!~|~!~|~!~|&!~z80O2SEj!'_n%!~z'j!#[G+!~z-:!~z73!~z>3O3SEk!~z,k!~z64!~z%6QE>!#[D,E!#[D+D!#D{u!zc%!zo&!#[D~!#[D&Q!#[;A!#|#:!,KT1Xf3!$:{$3!$:W~!$:W-!#Zd'CF!#Zdr!'n?0!#Y~R!$:7/!#Y\&!#FRP!#FF'!wi2!#}K,2BO2SElO2SEm!#}K/>wf4O2Q!/]@$!sT%3!#YA>!#Ft5!#Fh&!#Fb%!%^0,,1SQ2DfB!#Xh&58!/]'~!/]'|pB!#X^'C!#X^~!#X^~!#X^~QCH!#}qcl!#X^~!#X^~!#X^U<JO2SEn!#FG1n!#FG7K!#:K65!#:K=5O3SEo!#:K+o!#:K56!#:K$9QE=Q!&<u$:TQ!#}t+:J!tV+!u4&!$__$2SEpQ!7p:%4CgSE!$_Z+1z!&R+$7<O3SEr!$^L~!$^L~!$^LV!,45g!/J0+E!+5]A!-@s1!w]%t!14=2!%QFH^Q1GQE!,H2%f1!xg/!#Ph3!$#]%2SE!{[$!#7j~!#7j}CUQEpQEr!z]~!z]}!zZ3!#Ar%!z_,!$6=?@Q70QE!y8'!y4;QEp!,sB~!,sB~!$Mp%DgSEv!#4G+yQ1`!$3i~!$3i~!$3ibEs!#<yHSEwp!$3B+U!#<t4SExQ!$35~!$35~!$35~!$35~!$35~!#9@,?BQ6}O3SEy!$3C1z!yRK{!#CP/1OQE!-~k$SE|!$0J%}!yh7~!#Ca~!#Ca~!yh%9^g04F<SF0!--:+!-JH%!--w'uO2SF1!--o+F0Q4fQ2Mg04FV!--q6!0si+!#:?~!#:?~!#:?]!/OG$!3RgCF1!#:?~!#:?~212aSF2O4SF!3Q},1yQ!3Qh,1OQ1yQ<lO2SF4O2O2p!8c$$g04G8SF5!s[-lQ1<f1O2SF6O2SF7Q2PQF6QF4O2SF!'vP%!s<+!s~%!zP%9O2O2SF:Q=ZQF7QF8!sM4!+5c,uO1SF;O2SF<O2Q=\QF7O1!&|m@F6QF!-6w&!tj%=QF4QF<!+7o81O!+7oD!sJ$Q1!0~K61O!0~K9F!/}1$y!'lg&yO2SF?Q<lQF;Q=fOBSF@O<O6f0O4QF:!#Kx~!#Kx~!$<0<X!'kW-SFA!#_EC!#L,U!$TD$!+O?I8_Q7EQEy!#Kl'!#MPBCD!swG!'83,SFB!#^}H!z:'!|\$?D!+MK$P!7:L$?D!|7&C!#Ra+f1!7:4+BO!|O%D!#^U4f0!}N&QO2p,1SfOO3SF!3`;$!#4^~!#4^{i4^3Hx!'Ch$^!|o&!3^o%O8!%JJ2Q!$G\$1xO2SFF!#X%+\!#VQ2!#VF&Q!#VA-hQFFO1g04G_SFGQ1PQ:J!0_Y%!#VX%!#Xh%!#XH/E7O4!#Xp48!#Xp=8O3SFH!#Xp'FH!#Xp59!#Xp$<!%YO%1GQ66QEX!#X_'!%8`$2SFI!u?52I!#XZ,FJ!#XZ~!#XZ~!#XZ~!#XZ?!'Cj+FKQEZ!#WrOmQE[!#Wc0Q!#WV~!#WV~!#WV&FIQFJ!#D=~!#D=~!#D=\CFQ70QAg!#D=CI!#D=~!#D=~!#mk$!#WQ+!'Fu$!#WQ~!#WQ~!#WQaFK!#P}IFL!#WQ,m!#Pg5FM!#WQ~!#WQ~!#WQ~!#WQ~!#WQ~!#WQ-CH!#WQ$FN!#WQ0FO!yRKP!#WQ3l!#Cq%Q!#WQ$FR!yh7S!#WQ~!#WQ~!#WQ$!#P|-2C!#P|12C!#P|%T!#P|,Q!#Pw'2!#O%&U!#Pm&TO2SFV!#Pm%U!#PF+!/VZ&FW!#GD$XQ=ZQFUQFV!sM3!#P]$Y!#P]%U!#P]HF=QFTQFY!#PR_F>Q2CQ2!#PU&2CO2SFZ!#Oy/[!#Oy+X!#Oy~!#Oy~!#Oy5!#OdxCH!#OdSFN!#Od4!#NsWCJ!#Ns/CJ!z=&\O2O2Q!#N[6Q!#NG~!#NG~2!'mL&!#N@J2BO2SF]O2QE!4V\%!#Ko61hQF]O1Q!#N'$9z!'Pf%!#N'>:!#N'6;!#N'=;O3SF!$o`+F!$o`5E<e!%t69g04H?!s~/!%m1$!t%$O2SF_QDtQ3hQF_QDw!s/'z!s/'|!s/'~!s/&E1!s/'3!s/'5!s/'8!s/';Q3lQF_!%fP8SF`O4SFaeQFaQ;3Q3iQ3iQCpQ1CO2SFb!4-r$FcQFcQ3iQ!s7$p-0f0!sM+p-0f1g04INSFd!2WD&kQ1=Q5=!'eI+!%iY$S!%iYeP!%iY;P!%iY-M!s1+3fQ!%iY-P!%iYMf1O2!1bb$f!1`}$4_1si4`1kn200113z!8jd$14_14`i4a1a!s?%4a!s?&3z13|pB014aSFeQ3k!va%Q3k!v\%Q;XQ1xO4Q1!wN$!ty$Fc!sN7^Q1sO4!'h{+SFg!sS=XQ:A!s{+h!sN=g!s{4i!sS=[Q22!s{+j!sN?!uH-k!sN=s!tK4l!uH?;|!s{+m!ts@7!sN+n!sN<<6!tK4o!sS=0Q35O4Q1\O4SFp!w=@E!tK+q!sN?1V!sN+r!tF=J!ts4s!up@B!s{+!#3L$cQFt!~\$cO1SFuO3SFvO3SFwO3SFxO3SFyO3SFzO3SF{O3SF|O3SF}O3SF~O3SG0O3SG1O3SG2O3SG3O3SG4O3SG5g04JYSG6!~O&!-QD$!1{S%<lp,3FRf!#?z%<lO2SG7QF2!#?d~!#?d~!#?dW!1P{a:c!$fx,t!0Xt$G8!#?}G!s[%G8Q6}!/OT-:c!2[j$G9!$5jK!#@3/!,f,$1O2SG:!#=5%1P!#gl$SG;Q!%nO%xO2SG<!#dX'G!0&,$!s1$;!sQ%=!$6L2!#h7&!2Or+!,ay$3SG!tb%!$@y~!$@y|:Q!#;VCN!#;VeK!#;V;K!#;V-H!s1+3aQ!#;V-K!%~1NG?!%j_$G@!1Iq-O2SGAeQ!s&';3QFcQFeQFgQG4Q!#3''1OQ6!$Mb$SGBQ1OQ1PQ6EQ63O2!/50,G!2/f$!$#1%4f!#5T'1SGDp,4FRsd!#3`%GDO2SGE!$#@~!$#@~!$#@b!/5^D!$'A-!w#'!$#R~!$#R~212aSGF!2'^$!9M8%G!9u@+Q2!05p$SGHO1SG!-9F%!sQ$!-,e%;!z$%2\!sf-J!-,a+SGK!2't$!sB'LQ5t!#KM+GJ!#Vb$GJ!sE$!#4p&SGM!2'|$!s\'NQ2P!tZ&2SG!;2+$!s7$!sg%M!sg$!0&s-GP!2+/$!sg'QQGH!uI&63!0&_-GR!2+/$!sO'S!sO,GJp,1S!sP,T!|w$CQGJQ1!01}$!2rQ$Q!v6'!28%+2;Q:HO!27v&!t$%U!-0o0!sc'!v,0U!v,&U!v,0!27b%!t:%!us/U!us&U!-0?3!sU+!uC':H!-0&1!sH4GU!27H,Q:H!s:&!ua%!9O3&GV!ud,6B!xs-E!ud%!sN+W!xr/XQ7z!sA,Y!uj1!&Ag%GW!xq2ZQ8>!s[,[!up1!&/B%GW!xe2\Q8A!s[,]!xd-!9tb-SG^Q8D!sN,_!u|-WQ6B!sN,`Q6E!s=&1!-6o06!#zH%SGa!-6r57O2SGbQ!-6r-Gb!#zx&2\!s3,!t9,cQ7z!s>'SGd!-6x;8O2SGe!sM&!->Q%Gf!$Mf/SGgQ8>Q!sL+h!-6~2!/7@&Gi!vf&i!vf2jQ8A!sL,k!-6w/!1KB'!vn-lQ8D!s?'SGm!sV,BCQB!vn-nQ25Q!/87&GoQ1CQ>e!vX$!1+Tu!#:`$!#:TS!#9vD!%'K'p!%'N4!s%/!+dg1=u!s/&:[!+dy&!8Hg'M!-6M2!sc4!2-{&!2,c5!+eg&:[O3SGp!sq5!#;]$O3O3SGq!$1v2!%Fc59!s<0:\f9!%Fm,!sC'AL!s=/O!0-A-!sn:_!sn2!sc11!tY@:^!tG,M!sb43!sb@=x!sW1!se3SGr!$m&Y!2,2m3aO2SGs!#nl&GtQ:lO7O8SG!-X0C!$noZEQ!&%<'SGv!u@C?W!#M8A!/6+&2@!#EJ$w!t02x!uE%y!uEZ!/7hVEJ!/yB2Gz!#sRH!/>@%x!uP-kO2SG{Q>7O3Q?Q!+Z?$!+Z[%]!t;'^O3QGwO3SG!2lg'8SG!22<Z!w[E!yuL:!wY$!-nEHG~!x$0!u:$H!+^EZ!w7K!#Sg%{Q>3!vy9_O3QG~O3SH!/?&'8!vv~!vvJ11Q!:\,$SH!''3'H3QBI!tm_!vQJG{!vF66zO3QH2O3SH4!vFL!|jWGs!|j3H5!t6C!-EwDAP!wa`>=Q!0&h-71O3SH6!#[$MH6!~:%!$}d+=!#[1&!#Ci$^!w$%?QO3!8[X+7SH!/<X,SH!&jXs!+e}-!&jdX!s%%6TQ:x!#Bl%H9!#HX$f<Q2Pf!9sW0SH:QGH!/:>+H;!#CW%1PQ>F!#RW+!#Iy'f5O2f;!#FO,H<!#I^%AkQ2Pf;!t,2=Q!sy,Of8!2-V-2;f6O2SH>f<O2SH?!#K['!sv&ufA!#LZ'!sk'f:!sc,7O2SH@f=!#N/,!/<M-!/<7+1Of:!#Y1$HAQ1Of;!s3&B!#_P'HB!ua1!sN$Q1Pf<f:!#YW-!s$%!t;%!s+;SHC!sGA!#`G-pB!+i9N!&nZ9!'%/$[!/:C$HDQ2Pfc!#La$HE!#Jx$fUO2SHFQ>KfUf\fc!2-p$[p,1SfVf]fd!2-k$fafbfhfip+04Vp!0uf&XOGSH!5+D$D!s+$!5+\v!#zp$!+gF~!+gF~!+gFa!#cu@G?!1Yf8O2SHHeQ!s&'!#ap+hQG3Q!#mu2!1X8$!#mu'!#mj~!#mj~!#mj~!#mjN!${v%AO2O3SHI!#9pNI!#mr'!#mdZ!#mZ'!#mQ':AO2SHJ!#5#+!$-~$Q!#mG:Q!#m4~!#m4~!#m4AG@!1Ps-O2SHKeQ!s&'!|0,iQG2!|0,GBQG!1a,$!#jW%!#jJ+GEQGFQGGQGKQGLQGMQGNQGPQGQQGRQGSQ!#ae4!3WE%!#_#+!1a7'2;Q:CO!1a+&!#7G$L!#ae0!sc'!#^y-HL!#[D$HL!#<J/!1`{%2!#ae2!sU%M!sU$!#ae1!sU+!#ae'C!#ae1!sH4HL!1`l,Q:C!s:'CQGVQGXQGYQGZQG[QG\QG]QG^QG_Q!#_61GaQGcQGdQGgQGhQGjQGkQGlQGmQGnQ!#[e~!#[e~!#[eK!#Z%,!#W#D!#U\D!#S_D!#Q>D!#OL~!#OL0?@!#OL$!#O36!#Ge~!#Ge`H9QH:QH<Q!#F>31xO2Q!#F&,!#Cs~!#Cs4Q!#Bf~!#Bf~!#Bf~!#Bf~!#Bf2g!#Bf9MeQ!s&'!#9\+jQG1!#9\'p,!2GW&!#Bf,s!#Bf~!#Bf~!#Bf$!$TQ>!%Pr9|!#3>F>{!#AY'!,&QR>!&px&>}!#A8$!,&E~!,&E~!,&E;!z`B[O2SHN!1BB-O2SHOeQ!s&'!z^,kQG0!z^4!%:A$!z^~!z^~!z^e!1ixB!%4F$!zSS?EQ2MQFC!zK~!zK~!zKWHN!$4R1HPeQ!s&'!z@,lQF~!#HV22=!#HVh!:Hv%!$'=,8!#HV+2<!$'=%!:IC%HQ!$'=18!#HV5!:Nq%HQ!#HV3!t:+!#HV-Q!#HV%Q!$'=48!#H412<!$'=2!sH3HQ!1IZ,Q2<!s:&!#HV~!#HV~!#HV~!#HV~!#HV~!#HV~Q!1#<&!#HV~!#HV~!#HV227!#HV~!#HV~!#HV~!#HV~!#HV~!#HVSs!#HV9ReQ!s&'!#9\+mQF}!#d>3!/w]$!#d>~!#d>~!#d>~!#d>];|!#d>$S!#d>NS!#d>u;|O2SHT!#d>+T!#d>~!#d>~!#d>c!/nk,O2SHUeQ!s&'!|0,nQF|!#Q`48!#J$~!#J$~!#J$f!0h1B!z{%A~!#Q`[B!zZ'B1!#Q`~!#Q`~!#Q`YHN!/g%-O2SHVeQ!s&'!zS,oQF{!$Wg0_Q1s!#}7$1PQ6dQ6_!#}3-QEe!#JX2g!#JX&!3VO%!#J//!'j|$!$Ka'_O2Q;1!#I}/!sZ,!#I~-;!0g{%;1!#I~2!t2-!#J#,!sV%M!sV$!#J#0!sV-!$KG'_!#J$0!sI6;1p!3V0,!v4$CQ;1Q!#Le$!&MF&!#Le'!/b9'2;QEdO!/b-&!#Le$WO!/b-2!#Le4!$N8%HW!#Le3!t:+!#Le-!$N2%HWQ!/b-5!u@1EdQ!/b-3!#Le1W!/b--Ed!s:&!ua%!:q_%!$Py,a!x>-!ua&!:r+&HX!ua1!sc'!ua0!'k3%HX!ua4!t:+!ua/X!ua&X!ua4!sU+!xF+!ua3!sH4HXQ6a!xD,!ua%XQ!#Nv~!#Nv~!#Nvl!#@o%!$LV$G!/[`3B!/[`'!$LX'=uQCC!$LH&!$M0'r!s/&!1Um+!$N#&Gp!s/&?K!/\A,!$M,%O!9pR3AB!$Mz2!t\+=uO3!9qe%!tJ9!1Uq&!/^%%B!/^%+!s7%A!/^:4?KO3!te9!$Nn+!$NkE;!$M{2;!$M{,;!$MJ+;!$NkA!'Nu0=x!sn2!$Nk>!te9AJ!s_1!t[+!sI'!&pG&AK!t-43!ua@AL!sW1!se3!$O4Y!,}HJ!23\%!$BV,6}!$Lm,1O1O2!9sI+|O2SHY!9sDN!s=9!$PzDGt!$ENa!$G=CAOQ!$O,$!#X,~!$N<1?Y!/b&$!$N1&!$Mp,!#Y}~!#Y}M?Y!/fM'!$Kb~!$Kb&H3!0cz$!wK~!wK$!{M%!$JdM!$Ivf!uj:=|!0d?H!uF?HYQ!9|g7H!0^c;!#^st!-01-!#_#^!s%%!-/M&f!2#K+f;O2f5!#AI,!$gn$>A!1Kf+!$Il%?Q2Pf<!#AG0!$I]-1Of7!/hZ$!$G%0>!$H$/!$Hb%!1LM%!ss:Of9!/ip$1OQH@f>!sf4BSfD!s^4f!1~e&2;f8!0^~%!s]'!1L6'Ar!/j2$!sW$?Q2!;M\'Q1Of!60z%HZQ1Of=!s3&[!#V;+[!uQ2Z!#KI$f>f<!$ITR!s+P!#c8Y!-3p-!$Ii9HDQHEQ!$IH$A!$IJ/f@p,1G!$IL%F!$IN?p+06aO!#c`$!#d8~!#d8~!#d8~!#d8~!#d8&!/Li7O2SH\eQ!s&'!#SY+pQFz!#[--!/cy%Q1\Q7Wp,3FRg!%'e%7W!%m@~!%m@}!%'be7v!#8I'!%'bD4Z!%']~!%']~!%']$!#``~!#``~!#``U!/Z1B!'EG$!/Z1QBu!#`U&t!:Xr$!/Y}~!/Y}~!/Y};!#4/A0O2!/6E-O2SH]eQ!s&'!#4&+qQFy!#q<3!/5g$!$VT~!$VT~!$VT~!$VT^E!#q<$^!#q<N^!$VTvEO2SH_!#B#+_!$VT~!$VT~!$VTdE!#ig/`eQ!s&'!|0,rQFx!|04!/,P$!|0~!|0~!|0~!|0R!+<e'!{rGBM!{rpE!&v6+EE!{g~!{g~!{gf!-ub,O2SHaeQ!s&'!{g,sQFw!$=e3E!$=eiC!#mC1!2Lx'2;Q2!3B2%!;ke&Hb!$=e1C!#mC5b!#mC%b!#mC3!t:+!#mC-b!#mC%b!$=e4C!#ly12D!$=e2!sH3Hb!2LU,Q2D!s:&!$=e~!$=e~!$=e~!$=e~!$=e~!$=e~Q!-fw&!$=e~!$=e~!$=e3B!$=e~!$=e~!$=e~!$=e~!$=e~!$=eR!-Zo7O2SHceQ!s&'!#9\+tQFv!$4[4C!$4[~!$4[~!$4[f!-b]B!&4R$!$4PRCKQ2MQF\!$4H~!$4H~!$4HXB!#@v/deQ!s&&SH!zC2uQHeQCP!s8%!-QdDg04KjSHf!#AT&?!%s+&fQG5O3SHgO3SHheQHhQ7;Q5F!%s@$HiQHg!#ip$Hig04M6SHjQ1Ng04NCQDmQ3l!%~M%Cp!u0$3hQCp!4tx&YO1!%h1$CpO1!-R6$1C!-:z0!:e%7!s5$:2!-8v<!sp:!-;i1!=5u-1QBK!sv=!sz-3d!%j20Q3lg04OLO1O5SHk!uN$!s%X<EO1SHl!tSA!s$%SHmQ7<Q3hQ42!s/Z45!sA7lQ42!%l[6SHn!uu$?!wp$Q5H!x3$`!$-;$!s<2!3cI'Ho!sD6h!sZ1!sJ8n!sJFr!tJ7!#[t$!s`A<?!s`8A!s<8F!svFN!$/R$!s<&O!-W@?SHpg04PWSHqQ3]QCrQDnQ4g!yn$h!%rG\L!%rG;L!%rG-I!s1+3b!t4'a!sL+!{;/!s$22QF`O5O7Q!~d%rdQHrg04Qip,2fxQ1NQHkQHmQHnQHp!uL&F`p+06P!uN`M!uN<M!uN/J!uN,c!uN0M!uNASHsQ;8!%tp$Q3!=GF%6NQ3_g04S:Q;\Q3dO1SHtQ!#4e+Y!#4s+\Q3w!s4,X!sK-[!#5@/\!s40]!s40^!s40_!s4,f!s=,;?!s=+<A!s='YQ<NQCnO2SHu!s:'n!sZ-C!t#/;D!s40E!s40F!s40G!s40H!s40I!s40J!s4,_!s/&Cm!sF-M!sF+Cl!u5'I!sF']!sA'!u&/R!t-0S!s40T!s40UO!#9-,!s$aSHvQ3hg04TISHwg04UUSHx!5+d+Hu!-T&$HwQ!s=%1xQ1`Q;!-T&%Hw!%br%HyQH!u^$DbQ!,&S'!,&B'!,&1'!,%x'!,%g'!,%V'!,%E'!,%4'!,${'D!t$'!,%+'1!<8H$2QCv!#8a$z!tu%!sJ0!#X%%!sB8Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=8;?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=%!,1<8!s$c!t<$sQ;z!s/&Dv!s/'y!sA'!s8';u!s/&<7!s/':!s/'K!s/&E!sA'E:Q3lQDs!~m'{!tG7!&H`$DsO2SH|Q!,%q$!st%;v!v#%!s=0:!s=97!s=8!5AW$!s=5u!s=&lQH|!#6,-QH{!ta&FcQCpO2SH}Q3k!s4%QFtQ<N!st&!s=/s!5;u+!sB4rQ<F!s=6qQ<A!s=6pQ<?!s=6o!t/>nQ<0!s=6mQ;r!s=6l!sp>j!#7g%!s=2i!sY>hQ;h!s=6g!sY>fQ;`!wA&}!#:HA9SH~QCS!#N>%7;Q3ig04VaSI0Q5F!-uJ$2SI1Q3kQ!s9,Q!s[$O4SI2!#ND$I1g04X0!#Br+7<!#Bu%!#EI4Hs!#C`%SI3Q!-vV&8QI2O3dQ7=g04Y7SI4Q16f0O1Q16f1O!7II$bQ16f2O1!;6D%!#^i$9lf3f2O2!s/%!4/7$I!;9D%!sI,!0MJ$!s/$0O2!sc&6f3O1!sA$!#_I%SI6QI5!sB&4O1!t$$!sB&g04YU!7\L%3f0n20!&S'&12!s-%0i4b2b!-}e$bi4c2b!2et$cpB013|SI7Q!uM4I6pB114b!s+$cpB1!sO$8f0Q1<Q3^Q1hQ3]O1SI9!0-q&]!$=H&!'$U$Q3^!uO$Q1<QI9O2O3d!3{/$29f6!?,W$f2Q7OQHiQHg!s+$!#St&!&=I$Q!&=IeN!s6'!#GX3!s@,+06K!s1+3dQ!#GX-!sL$!#GX<!&=I0I:!/8K'6f1QHj!z46I3O7f0O6O!>?[,1Gg04Z9SI;QI:g04[DQH~O1SI!:Sh'41Q!&Yx$43f0g04\Ng04]\QCrg04^jO2QI!1z_$45O3SI=!wN$!>`7$f!|5$>!-z1%!:%i5!tM%`3SI!&X}&OQI:QH~O4!6/-:!:,J%6!:,J&!s@%f0Q!-t4$!u;$a=!u;&@O2O1g04bESIAQI:!s_$g04cR!sG&BO!:lZ$O!<ig%!v_$!7]_/1GQI;!y+&R!y+fO!y+<O!y+/L!y+,e!y+0O!y+PCQ!x70!wd+!w[+T!w[8Q!wV+PQIC!wV@R!wV&P!wV:CQ!wL%QIAQIC!sy&!w=9Q!65/W!:'P%6!:'P$SID!652/h!<,x0UQ1TO4Q3mO3SIE!uw%!65NTT!65N0!:'o%6!:'o06!:'o$6!:'o,!9BQATf1O8SIF!sQ$!65s1!:+<D6P!t<%!65sQW!}[%G!xr1O2!s$7!wm$!65v9!|81T!|8fQ!|8<Q!|8/N!|8,g!|80Q!|8PH!|8CV!|8BRQIH!|8@!7+9%6R!|8:H!|8/H!sy&!|83!w+0U!w+fR!w+<R!w+/O!w+,h!w+0R!w+PIQI<f1!w+51c!#@5$Q!zG3!w%0SQII!w%5ID!vj+1!vj'I!vj/I!sb&!vj1!#3tX!:1F%6!:1F$SIJ!#3t-!#3X$X!#3Xd!:1I%6!:1I06!:1I$6!:1I,!#338!:1ID6T!so%!#33Q[!#33$K!#33a!{#+W!{#fT!{#<T!{#/Q!{#,j!{#0T!{#NQI<f3!z|86!1k`$!vD$Z!#30AV!ut&X!utfU!ut<U!ut/R!ut,k!ut0U!}uPL!#57?!722%6V!#5704!}K'L!}K/L!sP%!}K3!vx57!~v%K!vo>W!vo&Y!vofV!vo<V!vo/S!vo,l!vo0V!voPM!#4}5J!vX+5!vX'M!vX/M!ui%!vX0!#4{X!#k,&!>3M$SIN!#4{4\!#4{d!>3P%6!>3P06!>3P$6W!#4{B!>3PD6X!so%!#4{Q!>3Pf!zj29!~d-]!~dBZ!zs&\!zsfY!zs<Y!zs/V!zs,o!zs0Y!zsPO!~d@!766%6Z!~d18!{2'O!{2/!y/%!{22!vD/[!vD&]!vDfZ!vD<Z!vD/W!s1+40!vD0Z!vDPP!~96N!v,+9!v,'P!v,/P!ui%!v,-!~7Ya!wJ&_!~7&Q!~75`!~7e^!vv&^!~71^!~7%[O2SIR!~:A]!~:E\!sr%!~:Rc!~:f!zB+]!zB&_!zBf\!zB<\!zB/Y!zB,2!zB0\!zBN!}]@!79i%6^!}]1<Q!/S3-`!uhf]!uh<]!uh/Z!uh,3!uh0]!}+PS!|]/!zM%!|]1!}E/Q!um+=Q1h!$#G$ITg04d[SIUQIU!xd%1zg04ecSIVQ!4QU'^!%0a%2IQ!s=%!{Q$!t5'SIW!'B]'!t@?!w/+a!w/f^!w/<^!w//[!w/,4!w/0^!w/PXQHt!w/+X!vG%Hy!w/9!z5-!:C[%6`!z51>QITQ!w9+`Q1zQ!w4/_!w43!#3s'!:C1$6!:C1$!tK'!~U%ef0O1QIWQI7Q!#gc'eQIT!#g[&d!#g[2e!#g[+T!#g[/!#=x&d!sM$d!?_Q&<!sj$dO3QITO3Q7OQ1=QITQ1=!uu;!7=I%6!7=I$SIY!ux+@f0!uw,b!uw3a!#n0$ZO3SI[!u}6!7=#$6^O2SI\O2SI]O3SI!~:%O4i4d1bpB014df1Q3ef0O6!tp;c!tp&a!wg1?!vY$!tn'a!tn3`!wg<`!th%]!wg0Q7}!#:tUg!ti&e!ti&!#:q2f!#:qdd!uF&d!#:q0!0G2$6aO2SI_!#:q@c!#:qDb!sr%!#:qQi!#:q`f@!w;$!w2K!:F7%6d!xu1BQ!?T7'!wC2e!wCe!:FH%6!:FH06!:FH$6`O2SI`!wCA!:FKD6a!sr%!wC-!#I4'BQ3vO2Q3x!/b~-!s>%zO2Q3|!s>5!?PI&!wy01cfD!#J#,!:G/YQI^!wx,!wo=e!wo&c!wo1A!}f0c!}f3!8AK$Ia!}i8b!w7%_O2SIbO2SIcO3SId!xd7d!xdYQId!xe,b!tb/QIb!#jLJQIdO8!xt1QId!xR$!tb&!8Fc8QIdO!8Fa/QIdO!8R'+!70g0QId!ui%!y_-!t4&`!vC%!y`%t!sX0!y>1A!yn$SIe!yq5A!yq$SIf!yt5A!yt=C!yt-g!ytQ!x|%CU!#?}0!#9},!yN$^!xZ7!#H#$O3SIg!x`S!tD%I^!xc,a!#:w0hQI\O2O<SIi!xiI^O8SIj!xl3!#?A$!xlB^!xl3^!xl%SIk!xo8^O4SIl!xr4!#Mw$p+06^O5SIm!xu4^O3SIn!xB0@!xx&o!xx$SIp!sD3!x{$q!x{$SIr!sD3~O2SIs!?]B$It!y+3B!y+-!7R~5SIuO2SI!tN$wO2SIxO2SIyO2SI!tD${O2SI|O2SI}O2SI~O2f0QCUQIgQI~g04f`!xv'!-7;$IiQI}g04h2!xL&[Q!x5$Q2Cg04i^!yI+b!x^2!4{8$6]QF?O7QFZO7!su$jQI|g04kJSJ0p!3MzUp,2HAQI[Q2CQI]Q!sk^!u'$Q1yQIZp+06\!$`l~!$`l{EwQEx!,Wb/OO3SJ!0;X~!0;X~12aQ:TeQ7OQ5=Q1`Q5!>jH%Q1y!69&'SJ!'4q$p!$2y$J!,xt~!,xt{QE{QE~!,vn/!x$$!#KQ$!x$~!x$~2MQF!6Ka%J5eQ4gQ1@QIZO2g04liSJ6!#LX1O6Q1!'if&1yf!4VG$f0!x]+!sh'aO2!sU$2O2Q86Q5=!s?'!#@y,c!sH%!yM$!sw'2O2SJ7!+:4$J!#;d'3|f0Q1`Q!t]/c!t]'!sa'1!tZ%1Q!+E=$!'s8%!ss'F4O2SJ!+Ds%!s;+!+Dg$J9Q=ZQJ7QJ8!sA,!+DK%J!+DKBf2f!8li$!<Wd$J:!+DH%!+Bi,J9!{U%!$ut/!$lP2!%c5$>lf2Q6kO4SJ;!%byC!%/qU!%8u%m!'W7$J<Q!4$=-!saA8^Q7E!sg&J<Q6}!&zr,!$zY+!1h>873!63vn:m!u,Z:mQ>7!u,/>oO7O7SJ=!${mL!+z;8!zC$ET!{w,E|!{B%Mf3!37g$Q2M!$Bu%!zc$BPO2O2f!zi$SJ>!#>N,!$zq,!+z$,!sj'!9Iq'f5!sq%5Q4H!t9&!sH'K!sH4M!sH2P!sH4T!sH2W!sH4\!sH1!#^$&!sH-a!sj2!:NS'!sI,l!sI$7!sP$!s$'!sU&53!sN,BVO2!+EF%5f2O5SJ!wT%!$yh$!$|8$!#6c$Wg04n?SJ@Q!$8`1!35w%4!s>2p!$x{$!s>4!:';1!sC3K!sC?!9j#/!sC3!9M{,!sC4!#ad'4`!s`6!9N2-!$:x$!s$1f1O2SJAeQJ@Q5O!s4%Be!zh$Wi4e2x0pB014eOB!#<\~!#<\{FLQFMQ!#AN~!#AN~212aQ66!#AN62!6SR+SJC!#AN/D!wp~!wp~PQFSQ!#A>~!#A>~!#A>'!-&'$SJE!#A>']O2!#?Z%I\!#A202C!#A2/!xA$!s\'c!#A2?I!-ph$!#A''2!#>v%F!#A'%CO!#A'7!s]$!<yS'C!#@|,!#7`$!#@|%!sl&FTO2SJ!3H~%!s;+!+4v$JHQ=ZQJFQJ!sA-!+4j%JF!#@|FJ:!+4h%!+3b,JH!#@rE!#@b~:m!0jo$JI!#@bZI!#@b9!#>\jl!yI,FQ!w{$!#>6BQ!#;=<QJAeQ!#8='!#87'CUQIkQI{QB:QB?Q!3{[e]!3{V,!-vz%2N!/xS$JJ!3{LB]Q5!0bG&!sX%K!3{=~!3{=~!3{=dD!'l]CJJ!%gl~!%gl~2!,KM$!y@&]!3{8'51!3wH$JL!y@:!y7$JK!3zy%!3zn~!3zn~!3zn`DQQ7EQ!3zcDJL!y5~!y5~!y5'SJMO@QB;Q!3z'+]!3y~'JNO2!#4]f^!#4],^!#4]'9`O2SJO!#4]B^Q9`Q9d!#4R~!#4R~!#4Rd!00n'!zC=O!#4R~!#4R~!#4R0^!#4R'9`!#4R%P!y5:!y+&!#4R~!#4R~!#4Rg!9TC$!#4REP!#4R~!#4R~!#4R&QO@SJR!#4U0^!#4U+SO2SJT!#4Xc!%2R%!#B<+!s7+!zS%!&#A&!#Al$U!481K!#<?&!47~~!47~~!47~d!#BEEU!#4q~!#4q~!#4q%!#<6'>Q!#;}g!y]'^!zK3^!zK1!#<4$V!zKM!#<>~!#<>~!#<>e!zK%!#<>EV!zK~!zK~!zK,Q!zK,S!zKf]!zF-]!zA+5!z<'W!#JgA!z2~!z2~!z2iD!z2KW!z2~!z2~!z24JN!z2$g04oMSJX!$,s]Up+06h!$<;2g!#ez$YO3Q2C!$<;2!/yi%dO2SJZO2SJ[p+06f!#k2~!#k2~FM!$,j/UO3SJ!9o0$!#kB~!#kB~!#kB,!#jw~!#jw~PQFS!$,G/!w]$!wQ$!w]~!w]~Q!#j|+J[O2SJ^!#iV%!|Q%_O6!#p?/!1Vs$JCQ53O2SJ`!?Ea+CO2SJa!#jH&!xLr!4Q5~!4Q5%!5PF&J!-Sz&@j!4Q$$@q!#g:'000SJc!y$&!2p+F!$,,;!2p/?:^!/;Z1!s29!-$%/SJd!#l9C!4LAa8_!4L9$Je!+4Z$7!>R,-Jf!soA!3{f$J!897'JgO7SJh!&akC!2pFC!6_R-!uWV!%vD$!tf-i!#n_A_Q!,>?-O7!&&r\!2p31!2p6'G=f0O2SJjQ!3}/$G;O2SJkO2SJl!$_+$f4Q!3HH/SJmQC@!1aH+1Of3!+wH$Jn!+`}%Pf4f5O2SJoO2Q2Mf4QJn!#u/$!{B,!#ob8!&&e-!/zC$Pp!:@t$!0%J%ap!+a^+1SfYp+04]p+04^O8SJpp!#5r~!#5r}!2pHB!w5&FT!#5b%qQJaO2eQJ^QJ_O6Q!#A5]!#A2%yQJY!#@Q~!#@Q~!$G=%Q!#@A~!#@A~!$G,4!$Fb~!$Fb~{QE~Q!#@1~!#@1~!#@1$!$FG'JYO2SJr!$Df/!#J2%s!#@88!?V&$SJt!#@8'1yO2SJu!#@8~!#@8}JbQ!#?hb!#>hD!#=-~!#=-I!'e'$!#=-,v!#=-F!-,{'!#=-pJlQ!#<P61xO2SJw!#<P$!#<G,w!#<GVQ!#;p~!#;p~!#;pL4!}B&xQJuO2eQJrQJsO!$}+$OCOCi4f3A!>v@$4fi4g3A1!s3%gi4h3A1!5:<$hi4i3A!6v;%ii4j3A!8Dq$4ji4k3A!8En$4kQCUQIlQIzQCU!8a5$QI^!8l\6!s=$!8gA'SJy!s=-!8gB'SJzO2!$1;%JRQJT!~x1!~l,!&Fp5!#Iy9!#Ib&!2Vw-1Q8Y!4n[~!4n[$8_Q6zO3SJ{!s-&|Q70Q!8VC+J}!$7GI:pO3SJ~!}a$!2zw'K0!''3E!u8V!tt%!5SR+K!&M/G8^!5b7$K2!tt23O!-LC[s!#4:F!?1-+K4!'-<a:oQ!>yj/K5!u0Z!t4@!+WA$!xt,K!7a+A!xf%!2p=+K7!vp\!tfF!xf-8!sVA!xX%!tf-9!tf\CD!/-A1!sM9K5!sg>!sZ;4!s@<8!s@<9!s@<6!s@<!4v'<!}:9K3QK1O7!sE<0QJ}O7!s$4!'5Sc!-U;:!4k]11f0O2SK:f0O2!/SU&!73G$`O2QK:!$H[$!sW-!%oB$K;f1!sW,>yQK;!$WQ%f6Q2Mf3!74c%Q2PQ1Tf!:GI%?^!t,&7!2wr+!s@5?!s@0CEf;!$XR%!sq$!3w3'f7f8!s2+8!3wL'?!>2u&1Of9!4mT$K<!sv$Q1GQ>H!sD,:!8eU$K=!sD+!u^%K<Q1Pf8f7O2SK>!v1'QK>!s8%?!4l\$!sS'=Q!sJ'K?!5Z1$!s$3!#@I7!s+;!#@a=p!$^&&4;Q!8dF%3O!=ZJ-1!7]r,5f6p+04Zp!4hC&cp!:LU&;!-xm&i4l!?,b$!75?%li4m!s7&!#?]$mi4n!s7&!#?h$ni4o!s7%!75<%o!w_+p!4k5$K@Q1GQ48!vm$!s+$4=!s+$A!s+$_!s+$b!w3,4@!?yt&QBVp,!@ci$!sB'a!sB-!u^+O2O2SK!;V:$2SKBO2SKC!w2'SKDeSKEQKDg050lSKF!#ob%e!#ob2dO!{-$GO3SKHQ1xQ:I!#ok+I_O2SKIQKF!sb&!sE$1yQKGf\!$9?d0Q?@!#6M%!#ts;!,U4%x!'/a+SKJ!tIa!'GI%@!,A/+!4zH$QQ12Q2WO1O1SK!x3$L!tlF1O!>zV%2QKK!tt/M!#CR@!#4?+!&Y{>!#;6Pu!s@;73!#?\;o!sZ<GQ>s!#7/&SKN!#:M'!-GDJ!#6w%B!&f<=Gf1!7D+$1Gf3Q!7\@$!?ga'SKO!-G{7!~_%pB!'?M/KCQ58Q48QK@!$g6$O6SKP!~?'p!>?u$!}c%pi4q!s6%!#IJ$qi4r!s6%2!s6$ri4s!s6%!&b|$sSKQ!#ZO0!xF9!#S|-!u`/!xU~!xUf>s!s@;B[QEL!#<z+SKR!xq,z!xq\B014B!v=6!xz4f4Q1GQB]f!9uh,SKSQ!-G<6!y%5pB114Bf0QKBQ4=!y21!uC$!:ku$D!y$%!xv%!xl%!xb%pB213!3vm$N!#[q,KGO2SKU!#[q/!#6A%VO6SKW!#[t2Jt!s+$u!#\$+:G!#<:':!6:c%KX!#\-$KY!#;q&!#\2$!#3FD!s%5Q!#P/<Z!z/Z!ySWEL!s@;:d!s@<g!s@<i!s@<l!|5<!#E@8JgQJfO7Q?W!#EC2SKZ!#\KBJv!s@;BI!s@;!5?,B!#:,$!#SO1:oO3SK[!+W;$6}O3SK\!#\y27!',@JpB!-uI3B!2^<KB!54mO!}q-f5!#G,$1Gf7Q1Gf8Q1Gf9!#A%%JkQJjO2!#DX4SK]!|9&E|!#H6$3O2SK^O2SK_Q5Mf<Q5Mf!%2Z'!#HZ$!52,$K`!+XB$!|a%aQE!<f,'!#E,>!#3C<!s+$!s>$!50P92MQF9!~-%JuQKAQ4bQ4_Q4A!#3x1!#tu,5O>!#3~@!v;$x!#3:/F4!t2%!~|'eQKUQKVO6O;QKJQ!#?O~!#>4,!--#Jp!#>4CKO!--?7!wM5Q!#=W&!vK;SKb!$1s0!#=/~!#=/,!#;P,!-&bJp!#;PLKSQ!-&m6!ze;Q!#:iP!$0g'KIO2SKc!$s?&_O2SKdO6SKe!#:b3`!s+$!#eH&JC!#:b'KX!$0q$Kf!#:W~!#:WD!#7`Ei!#7`t!#79$!$'<-!#79~!#79Y!#6N'FQQ!#6E$g!#6E0KaQEl!#6$~!#6$%W!#6$%a!#6$nq!zX0FT!#6$%f!#6$'cQKdO6O;i4t3SAP!sa$t!s+$i!s+$kQCUQJyQJz!#kM/KEQKDQKFQKHQ:JQ:LQ2CQ!#Rh,!s:%!#Rh$X!#Rhf!-sgD!#Rh$:J!#Pr-h!#RhfEt!#Rh'!#RPJ:J!#RP6iQKQQ!#G%GK!#G%+K!#=F%j!#G%%k!#3P~!#3Pg!#D2~1CQK[QEt!#C|'l!#C|~!#C|i!#3i$!#B}8K`!-Wj$!xS%m!#Bs~!#Bs/K!#Bs~!#Bs%KO2Q!zn'!#Bs/hQKiQKbQ!#<9G!{r&Kj!#<9%n!#<9~!#<9~!#<9_l!#<9~!#<9o!#<-3m!#<-~!#<-/K!#<-~!#<-%!{;$n!#<-3p!#<#4!#;v:5:Q:N!#;v1!s:%!#;v$W!#;vf!2+S%:O2SKo!#:SB6K!#:C+p!#;yfKo!#;yS5:!#;y6q!#;yKM!#;y+M!#6L%r!#;y%s!#;y~!#;y~!#;ymKo!#;y't!#;y~!#;y~!#;y+5:!#;y'u!#;y~!#;y/M!#;y~!#;y%MO2Q!zn'!#;y/pQKq!#;yK!{r&Kr!#;y%v!#;y~!#;y~!#;y_t!#;y~!#;y~QKu!#;y~!#;y/M!#;y~!#;y%!{;$v!#;yESKwO4O4QIleQCUQImQIy!$>F0!9xi1!s:$!9xg+!#<`:1uQ:P!#<`1!s:%!#<`$S!#<`g!/3$C6[!#:w+x!#<Uf6}!#<US!92_%!#<U1y!#<UKO!#<U+O!#7$%z!#<U%{!#<U~!#<U~!#<Um!wU$!#<U$|!#<U~!#<U~!#<U+!$bc$!xS$}!#<U~!#<U/O!#<U~!#<U%OO2Q!zn'!#<U/xQKy!#<UK!{r&Kz!#<U%~!#<U~!#<U~!#<U_|!#<U~!#<U~QK}!#<U~!#<U/O!#<U~!#<U%!{;$~O!#QP]22Q:R!#;n1!s:%!#;n$R!#;nf>3!#fHH22!#:@,L0!#;vf>3!#;vS!@66$!#;v1L1!#;vKQ!#;v+Q!#6I$L2!#;v$L3!#;v~!#;v~!#;vm>3!#;v&L4!#;v~!#;v~!#;v+!,zq$!xS$5!#;v~!#;v/Q!#;v~!#;v%QO2Q!zn'!#;v-L0QL1!#;vK!{r&L2!#;v$L6!#;v~!#;v~!#;v^!{N%!#;v~!#;v{L5!#;v~!#;v/Q!#;v~!#;v%!{;$6!#;vEO4QIm!#QH$nQIxQKwQIn!s6%pQIwg052USL7Q1=QIo!&hE/d!&hEea!&hE;a!&hE-^!s1+47Q!&hE-a!&hENL8g0533SL9QHvQ3!#Tc$1Q1hQ3wO1SL:f<Q3vO!%sT$=QL:!%{U$b!ur&L:!&e}'L:Q1!&}P%f0Q3x!'Lk$4d!&gT-L:Q3x!&gT&wO!&gT0L:!&gT'3x!&gT0Ief0!?dj$4V!wM$rQIvQ!wH&q!wH&L8Q!u<&!BTA$1Q3|f<Q3z!u4+3|O2SL;O6QIr!u+&3|!u+0|!u++L;QIf!tD2tQIu!s^&!&O|$d!&VQ%!sh,1i!sh'p!','$sf8Q3~Q7;!'Np$Q3~Q4!$NP&6!&Q$$f:f1g054=f1Q44Q44Q7=f0O5O2i4u2Hr!sv$u!~_$0O4!s$=i4v3Hms!u#$v!vX%i4w4__rc!s:$w!so$vi4x4Hinv!s4$x!@h+&1!@h+$10!@h+'!t?$9i4y3Hf!tR%y!sSEz2HR!sR$z!sRC!s+$3!@iS1!sL$13T000i4{1e!u-${i4|5Hacc!uQ%|i4}4Hac!uK%}i4~4Hsok!s4$~i503HfbpB2150i513Hv!s3%1i525Hpin!sk$52i534Hsc1!s4$3i544Hsc0!s4$4i553GA7!s3$5i563HB!sN%6i573HB!sM%7!'#1X!;g3%6!;g396!;g3d6!;g3%6!;g30!3i/%6!;g3B6!;g3D6C!so%!&k8Q!;g3cei583F!@I\$58i592F8!s2$9!z+?!{o$5:3F!@Hr$5:i5;3F4!s`%;!{:D5<3F!@M_$5<!t5E=3X!+=G$5=i5>3X!t{&>i5?2X!tA%?!slE@3X!t{&@i5A3X!t{&A!t{EB3X!t{&B!t5EC4Q1!@Pn$5Ci5D4Q1!@O\$5D!sb+0!t7;E3_!@J}$5E!}{7!sS1F3_!@KF$5F!sSEG3_!@K`$5G!ufEH3_!@L%$5H!sSEI3_!@LC$5I!tUEJ3_!@Ld$5J!sSEK3_!@L~$5K!tUEL3_H!wj%L!t$C!s+$7!x8EM4H17!w$%Mi5N5HSPL!u`%N!t1+0!t1G!sL7!t1%O3C24!{@$Oi5P3C6!s3%Pi5Q3C!%+>$5Q!s+%i5R3MZm!s3$Ri5S2T!sE%S!vm%i5T2A!t{%T!tlCi5U2A!x|%U!u@G!wF,!sL@!w?R!xg=V2A!xf%V!sREW2A!xe%W!sR?2!tr'Ji5X3SST!s3$X!t,EY3SPB!sS$Y!uTG!vH-1!vH~!vH+Z3SS!xo%Z!sSE[3RTC!sS$[!vJHIi5\2MP!s2$\!t,E]2M!tY%]!uzHJ!vn~!vn\^3Hsc!sy$^!sS'!~~=_2H!vm%_i5`3HGR!s3$`i5a2MF!s2$a!t@Eb3H!Ap=$5b!sSEc3HRD!sS$c!sSEd3HR!tn%d!sSC!sF+!~=?H!sLHI!sLHJ!sLH!xk~!xk1!x>%e3HS!#8-$ei5f3HRZ!s3$f!tzCi5g2H!#3'$g!yL+!#8A;h3HszpB215hi5i3Hhc!s3$ii5j5R!@F$$215ji5k3C!sB&ki5l5E!@FD&5lpB013!va8!#I]$pB214{!sn%!sg'm2SG!s2$!#98$mi5n3WG!#HQ$n!w4%!vl%!vL2!uj<o2W!zv%o!x:Hm!sLC!wfEp2DA!t~$pi5q4Wlb!#K=$qi5r3HHI!s3$ri5s3Hfl!s3$si5t3HFK!s3$ti5u3HKF!s3$ui5v3HIN!ti$vi5w4HOU!#8c$w!uqEx5Hstrm!sU$x!z<Ci5y3H!#9:%y!sSEz3HH!~A%z!sSE{3HPV!sS${!sSE|2HW!sR$|!sRE}2H!#7r$}!sRE~3Hsp!sS$~!x2D602ScpB0160i612S!z8$61!w9D622Bx!sR$2!sRE33Rh!t3%3!zYHk!uZD642R!sx%4!sRE52C!sR%5!sRE62R!uy%6!sRE72C!sR%!#:fD683Rxl!sS$8!sSE93C!sS&9!sSE:2Re!sR$:!sRE;2C!sR%;!sRE<3Cos!sS$<!sSE=3Rt!}5$6=!sSE>3C!sS&>!sSE?2Rt!sR$?!sRE@2C!sR%@!sREA2G8!sR$A!sREB2G1!sR$B!sREC2G!s2$6C!sR?!#CY&3Ri6D2H!z]%Di6E3Hgz!s3$Ei6F3Hpb!s3$Fi6G3Hp!x&%Gi6H3Hp!t4%Hi6I2EG!s2$Ii6J3P!@y@$6Ji6K3P!@y/$6Ki6L3P!@xi$6Li6M3P!#Ta$6Mi6N3P!@yg$6Ni6O2P!v5%Oi6P3P!@y3$6Pi6Q2P!se%Qi6R4HB!#;A$6Ri6S3HX!sM%Si6T3HX!th%Ti6U4HFR3!s4$Ui6V3HAF!s3$Vi6W3HDI!s3$Wi6X1!uw%Xi6Y3lf!x2%Yi6Z5regs!su%Zi6[1Y!s1$!#m1${i6\2m!tG%\i6]4reg!zn%]o").
Qed.

End Walk.
End FXG.
