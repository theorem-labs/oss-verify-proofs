(* DGzA_I: the AU deflate() walk lemmas frame_spillD, DI_st_pendingD, dsl_upd_gzindexE, BR_st_gzindexE, DI_st_gzindexE, spill_keepD, szwrap32_nzI, fin_bS0, fin_bSN. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DGzA_IX.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DGzA_I () := KReplay.lz_vm "#%YQI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul8not!v,82eq!v+>7div_mod!uO=sub!sC<6modulo!sc=add!uIG!w:=3mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+4!sL&9micr!sP$9SatDivModCZ_div_nonneg!s,&C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees2E18DSLayout6p_strm!uf<>pow!v5$!tB%!yI84True!yK>:pow!u&o=p_pending_bufC:!syZ8ZlibSpec6zmodel<DeflateState>ds_lit_bufsiz!~a-!un$9Datatypes4list02I!x'5:ZM!s1';!v/%!tk$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#4E?!t_L2!vP<3nat!sEC1!vBN2!sRN1!x6B1I!sFA!x&76VarMap1t!v;8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!waC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x+8!t|37!sJF4K!uHL1!{=>5PExpr!t@8!sI2!{b?N!x/8!t]13Op2!yz?!v\$!sF=6option!t78!tx23!sIE!slF5!sIE4!wnF5!v7I3!sMI5!z[<8B!t@&!sH6!~P-CZ!sT$Checker_soundK!#@y:!~P>bool00K!sFA1!tZA=!tZ0!sR6!~B&4f!},5!ts%5False00!#<$^:SymEx2Expr6szwrapC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI45stdpp9bitvector;definitions2bv!#H#3!{950I!#=<w=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF!t%p!u/+5FRMSD!t$w4SPL!t#x7SPLD176C8!zD[PropExec4getrK!{xD1K!#GO<1C!se@4BvWf!~Lj2zw!#GEx9ds_gzhead!t-y:ds!#IZ&!t/l8GzHeader8gzh_hcrc!}/sApiF6a:gzx_cellsA!x5_6MemRel4cell!twn6Segs6a8s6a_segs!v}zt!#RV-!#T73opp!tF{ime!t%u6gzh_o!vJv=gzh_extra_len!zNy8gzx_bufA!u5u9!u5+!xZ<4land!uO~strA!ybzna!ybw;gzh_commen!#_h:x00I!#3@Z4LibA5ExecF7mstepsF00!#;>emkst!#45t7s6a_rom!#6#e9!s7$_out!#II<prod!#II>!sF$1!#:qyset_status!t/y;set_gzindex!t0~!#=,r!vC1NAME_STATE!y%_9!#A9$Tac6reg_in!#O+A2!#JWw<region_facts!#d$g8p_windo!#C\}w_size!#h&jprev!srk!#ED|<ds_hash!uqeZ!t}'zp_ou!#A8<6of_natC!#S>;length!|szcs_out_rev!t/y7ds!#ml$!wtycs_avail!w$$!wtg5zp_in!t|l6ZIface7arr_len!u|y8cs_input!#4iw5dsh_K!#W?x6dka_fr!u-x9dsh_flush!u2~hiC;!t'h7!z=%A:HIGHMEM_LO!{6\3D6S@DeflSlow6_1_free6wf_lbs!w1x6dsh_wf!#BK;3nat!#n$,5Lists4List2I!#LXy;gzx_r!#T%%!#F&mDKitDA@disj_zrf_of_gzxD!#V=}apart!#V=f<!u'$franges!u#y<!w<$egionsA!#oCC1!zKsPremA8nul_lenA!#Mh8or!#j_]!|h+BlkApi6!|h$3ZRF!u@x7gzx_shA!t'x:aslice_ok!yr]!#Po,3rng!#5ajShadowA3shz!#;w[!sy,6DAUImg5pseg!{]o8Callee6a8!sS$wi!#4xn9!t'%F6a<win_shad_!w$n!#9c%8amem!s~n9!x$%WrA3shw!#Fp24Znat5Nat2Z9i!$2d&!$4YBmod!$4Y0!#y{E6!sJF3!#8ct6shz_mD!t#u9shz_shz0D!$<n78eq_ind_!#yJ+!w7+div9Zplus_mod!}Ur4shz0!ucu7cell_m!ua97and_i!#}Z:or!$2k3!s@,1!sw86!vZ%!vX88Z!$<A$l!#<j^7BitsLib2BR!#BYw2Fd!s~yRZ!#VW}!#W_}7ds!#Vi$!t+|head!#Bme5cells!#Pxwge!#Rkh;zsl_scalars!swh9zsl!#Qas<!#Bo,a:zsl_outA!$%#o!#LY,RZmisc!t&x3CST!v6{5rod!v1z3GDo!{vf6mapped!#6kf6BR!#[Wc!#bL&;d!{jj!sw':dsl_array!~[m9TreeM!s0$tree_len!t{i9dsl_pendA!suh8dsl_SIZE!#HVnRtCellsA9rt!$&Jb3D6S3DS68ds6!tv%!#5Lf8z!ul'!#B`h6StackA8stk_!#Bcm5AUB218Ck6aStmt<ck_tabs_!#Cnq!$9N-r!#MLp!t%-!#q#%s_amem!#5Mw8!#4^$_i!#L15;ZifyClasses;rew_iff_rev!#EZ2Peano2lt!siB5mkrel!#Mf=6inj_l!#mZ<3fs!sC-!#_f$7ListDef3nth!s_=snd!$9Z@;bv_unsigne!#E`n4DS6a<ds6a!#y\'!#K1s!t,%!$9r$D!$-4<ones!sD<9land_onesK!v~:6Forall02I!#;j^!#zd$8sidecond!$I;`!st+c_deno!#;o_!#|N+3mkE!y_=app!t5i6NoVals!ssi2F0!usjF0'K!xOo5!st_!$C>,4e!$Tp$!sto3!stp:!stp1!wLp1K!$R<?5Instr;branch_!sX&!tNo3!stf6!#;Q$!uBV!yLq;!|xi=symex_read_le!#7?<mod_small!#<KA9and_morph!sOB6eq_iff!#_j8!#=w$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#>uDapp!$^iC!$k,%5!sOK7!$>Ad3rdnC!yri2ed!$\p:?!s<26BvBase=bytes_le_to_Z!#DJn!#dH$Sym6sh0_r!#`$x8apart_ij!v_`FillWinMem5!sv$!#MI_!#ui3:zr!#xU&!uzn7DGzA_R06DGS_lG!#BOB1!#AYe9scs!#AZn=!tj%_of_rev!#h{73and!u2a!t=,7pins_okI!#7nn!$gfj2vv!u\i8vb_go!#DBk8f!sup7rg!su$I!#=`l!#Isf7flat_ok!sqf6sok_ok!#N_oGzA_I:sh_top_leS!#82J>Riscv!sE+8store!u]b!x:,>!#?b$!s{'I!#T}8!%-?5!#TZ3e!#=RA7!#V4%!$C}<to_na!#4Ei8!zb&!{Y]!$+9,6acc_in!sqg<rng_acc_litZ!ua_7!ua%F7accs!x}b!sr'8run_accs!#Hre3cfg01!#3%e5aview0!#R4i;entry!$ui$!vQg<!|N$F!$|7%!ude9sym!$wW%!v[g6s!uf$00K!srm!tfg!u]-!#8If3run!%Et=N00!#a%@5bv_eq!#9zfregs!#9zj_reg!#=Ijchang!#t:`!st-sr_pi!#qG`!~<'sr_id!vMginv!w?i4s_pc!snf9mem!#H8d!vF+_log!#Q^[7CatExec6wbytes!#PnRZ_to_le_!sc$!%2M9x!#Kea!#{z$>!s7$!$Yx%fl!#jAt=DI_s!$h:&DC>!t-nGzA_I3FXG4Walk>!t7%!$hB%E!t8~!t8&!#ml%!$<]u<AF_!yO%_ZD!zBdD!$`M$_!yk0!yQf:in!$O2u!uy'frame_keep3D!#6Dh:!$kD$_sub".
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

(* BOTH image: the stops of this text's walks: NAME's body (deflate+0x1bb4 = f + 0x1bb4) and the three callees of the both
   EXTRA code (__asan_memcpy, crc32_z, flush_pending: a call on both): the list of Both/D6A/DGzA_9's dgCC. Both walks
   of this text end at NAME's body *)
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
(* DGzA_9's spill cells at this Section *)
Local Abbreviation EXSP0 := (DGzA_9.EXSP0 S p sp).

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
Lemma szwrap32_nzI : forall x, 0 <= x < 2 ^ 32 -> x <> 0 -> szwrap 32 x mod 2 ^ 64 <> 0.
Proof using G S ds p. ltac2:(KReplay.run1z (kr_t_DGzA_I ()) [] "##^ap%1p%2p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002\S16g003:S17g003_S18O1O1S19Q16Q17!s%1!sB&:O1S1;!s2%<O1S1=O2S1>O2!t5$4DS1?g004]S1@Q10f1Q13O3O1g0057S1Ag005XS1Bg0065S1Cg006US1Df2Q15Q!tH$g0072S1EQ!s%,!tJ&F!s,%GO1S1HO2S1IO2S1JQ1>O2Q1IO!sj,!u$$!tm$KO1S1LO2S1MO2Q1?Q!tf$Q1M!tg$S1NO1!s9'BQ1CQ1Df3!sr&!s|'S1OQ1Dg007WS1PQ1Mg0084S1QQ1OQ1MO2O2!s`$!s3'O3pB1000g008QS1R!s@'Q14Q13!s1$S1SQ11Q12!s7$C!tJ,4!tJ4T!sW&U!sg&U!t4&!t2+98S1VQ!sN&!sI$!uR$2!t/$!s4%!t/-5!t/4W!t/&XO2!t_$X!sd$!t//_S1YQ!sN&Q1N!vN'Q!s|,6!s|4Z!sT&3!v+-:ES1[Q!sA+!so+!tm-7!so4\!sT&\!so'!tG$!s<'!sd18!sd2!sK,AQ1Df9!sE/!xx+>!xx&]!xx,Df:!tL&^Q1DQ1P!sL$QQ1^!sc$O!x^%!s3'!tg,R!s;'!xY'>O2S1_!xY1Df;!t'&`!sG&a!sW&a!sw&!su'VQ!sI&!sD$>!xD0>!sr&<!sr&b!sr&cO!x4%c!x40Q1YQ!sI&Q1]!x/-Df=!sg&d!sD&!ww+Q1[Q!s<+]!wr-Df>!sZ&e!sD&e!wb0!s<'!sT'?!w=/!xv$kS1fg00;\S1gp,1pO1!}p-!~N,hO2S1i!uG&3Q!sR'!s7,iO2S1j!s4'Q!sH+!s@$!ur'!z=+<hS1k!t4$h!wh,9O2S1l!si'!s?-i!sf1!sH'!sV$mg00=PS1ng00=lS1o!s|%f1O3pB0000i202HapB0120Q1mQ1nQ1j!su+!s;$!tX%=O2Q!tM,!s4$_!tE1!sc%!t0%=!t0,!t&12!z+'!t21fp,1SQ!va,p,1SO2Q!vQ-!sG+!ud3fg00>PS1p!vp-!s\'p!wN,!wC/p!wC<Q1f!}[$D!sK-Pg00?cp,2dsO1!xg$:O1!|j%6!xp%2S1q!tF0q!t@3q!t:A!x|+!#:l1FO1!s$+!t=0r!t=0r!t=3r!t=?!vh%!t82E!s+1E!s2'!{G&s!tW-1!tc;t!tc0t!tc3t!tc8!yt%H!yt0!s4$!{C%I!sV3!y|/H!y|AI!y|3!t:%L!t:0!s4$S!t2=L!t2AM!{07G!{01GO!{03G!wfBG!wf4s!w;;u!w;0u!w;3u!t88!s%0g00AHg00AhS1vg00BTS1wg00C@S1x!sF%CiS1y!s1%DR!s-%E3!tQ+zg00EQS1{!s@%F:S1|Q!s%-g00FYS1}!u7'S1~O1S20O2S21O3Q!t4$Q!t/$Q1zQ!sn$Q1~O2S22!sE,!s<%|Q!sn$2S23!sX4}O2S24O3!s$%Q1w!sa320!v\%!s<$21!s/'2Q2!sZ&g00G8!s='3Q24!s9%dO2O!#De$HPQ1vO1!s=$I0!s2$g00IPS25!sZ$!s+,g00InS26Q10f4O2f5g00JLS27Q10O1O4f5Q!sC%2O2O4f1!sb/!s@&5O2f5Q!sX53O2O4O4g00Jj!sB$g00KHS28g00KlS29!s;'LWS2:g00M6S2;Q2;g00MVS2<Q28Q!sL&Q2:Q!sB$Q2<g00N6S2=!sB;ZS2>!sB:O>S2?!ul%OiS2@!s1%PLS2A!wB$9O2S2Bg00PoS2CQ1<O1O3S2Dg00QMS2EQ!sN&3O2S2F!uR$R4S2GO7O6g00RTS2HQ2;O1Q!tQ9Q!tL'S6S2I!s1&YS2J!s|$7!#=B+O2S2KQ!to$Q2BQ2CQ1G!tZ%LO3Q2EQ!sd'T<S2M!sL$DQ!sm&E!#8H&3!s8'FO2S2NO3O4Q!tz$8Q!tu+!w$8!s=<!w:8!ub@!u:1K!u:%O!u8$F!t]'6Q!vTJT_!sr$NQ!u|0Q!uw&O!ue';!ur/8O2S2P!urO!u[WK!uH<!{%;UB!t5VFg00UfQ2K!t7&!tdCg00VMQ2D!tf'7!tf,!u\WP!u\2O8!s$%g00W4!s_,<O2g00WVf0f2g00XHg00XbS2Qg00YBS2RO2Q1@Q!s6%bf0f2O2Q2RO3dg00ZN!w}$3f1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8!tO$!s%/]g00ZmS2!#<n%!#I1&J!#L:'f5O2f3!#L$-NQ!sT3B!#QB'!s[%M!s[$!#L]/@Q10f3Q13O3!se-!#LZ%f4O2Q14f4!#MI'!sU$4!sU1!s+>124!s+$5!s+$6!s+$7!s+$8f0fBfIfAfQfHfGfNfOfPO9i297__arith!v}$9i2:6__sat9!s6$:i2;7!s6$10!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&5!s7$@i2A!s7&6!s7$Ai2B!s7&7!s7$Bi2C!s7&8!s7$Ci2D!s7&!tx%Di2E!s7%2!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J2r!sv%Ji2K2q!s2%Ki2L2H!tX%Li2M2H!tu%Mi2N2H!u:%Ni2O2H!uW%Oi2P2H!sz%Pi2Q1r!s1$Qi2R1q!s1$Ri2S2H!tU%Si2T2H!tr%Ti2U2H!u7%Ui2V2H!tP%Vi2W1H!s1$W!#TG,Cg00[JQ1=!}#$!#VM'O1ei2X2Hn!{d$Xi2Y2Hx!s2$Yi2Z1!s1%Zo").
Qed.

Lemma fin_bS0 : forall regs m1 m Y (regs0 : bvmap 5 word) lft,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 64) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 64) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead Y = G -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y < 2 ^ 31 -> 0 <= lft < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y + lft < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_hcrc gzh = 0 ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1aa8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1bb4)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a)] m1 m1'
    /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_status (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzindex (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_pending Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y + lft)) 0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.NAME_STATE)
    /\ AF M /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 13; 14; 18]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRg FRgd FRs FRsd HGA HH HKW.
  ltac2:(KReplay.run1z (kr_t_DGzA_I ()) [] "#>V?p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4p'5g00\Xg00PoS10g0072S11g003:S12g003_S13O1O1S14O1S15g00]DS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g00]gS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg00^IQ1>g0!s9$Cg00_oS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00aGS1Ef4f3f2O<g00beS1F!sY>Q1Ef4O8g000NS1Gg00d@S1H!sF$f5f3O3Q!s<$eZS1I!sn,5flush!sL&O5g00g3S1J!sG%!s;%3O2O2g004]S1K!u{%hOS1Lf8g00iVS1MQ!w,$2\S1N!vs/Og00j9S1Pg00jUS1QQ15Q1OO2dO3!sx$k8S1Rg005XS!t=&Q!sh&2Q!wE%TO1S1UO1S1VO2S1WO1S1XO3Q!tW$Q1Lf9Q!tM$!s^$1!s^$!xe$Y!tP%ZQ1PQ!tF&Z!tF&Q1R!t4-!s%J1!s%O!uu&[O1S1\O1S1]O1S1^O1!s$5S1_!s=7!sE,`!s,%aO1S1b!uo/:!uo-!zw$c!ub-c!ub,g006US1dp,1S!un-YO1S1eO1S1fO1S1gO2S1hO1S1i!t3/;!t3-!u|%!|7$jO1S1kO1S1l!tC-l!tC,f6O1!sn/<!sn1!vr+!vH&mO1S1nO1S1oO1S1p!s{-p!w|/dg0084S1qQ!uF42Q!w6%r!sx%sO1S1tO2S1ug002?S1vQ1O!y<'!tE&wO2S1xO2S1yQ1aO2S1zO1S1{!u0/=!ux4!yv$|O1S1}O1S1~!t{-~!t{0Q!tv1;O1S20O2S21Q!tD$22!tD%23O1S24!tD/>!{<1nO1S25O1S26!t<,26!t<-21O1S27!sj&Cg00lBS28f<O1p,1G!~['0iS29g001ES2:g00mbS2;f=O1!}E$1cS2<Q!s7%Q!vO,]O1S2=O2S2>O2O2Q1GQ29Q2:f<O2S2?Q2<f<Q!sB&2<Q1dQ2;f?O1f=O2!s>$!tb+oCS2@p,3gzhO1Q2:O3p,3HGXg010^!#5k'Gp,1Ep,1Np,1C!sT&6!tD$<Q2:!uE$2S2A!tV&!w$$G!wf'f!xH$2BO2S2C!u:&!w;%DO2S2EQ1G!t\+65S2F!sc%cO2S2G!t`$S2H!vJ$12?S2Ig013GS2J!tk,g00F:S2KQ!s%'g00FYS2L!tH%MO1S2NO1S2OQ2Fg014bS2P!uj+!vt,:O1S2QO2S2RO2S2SO5S2T!tm$GQ29g016=Q2>O1S2UQ!sg,O2S2V!v#$!sz,2>O2S2WO2S2X!sd$IQ!u#'!v<+cO2Q!u&-Q2OO1S2YO1S2ZO1S2[O1S2\g016ZS2]!t<+5S2^!tb+Q2:Q!sB-2S2_!tX$!s9+Q!w'%`O2S2a!tX;NQ1eO1S2bO2Q!vB'85S2c!sl,!v/$dO5S2e!sl;pO2Q2\p,1EO5S2f!tr/!s;$2S2gQ2<p,1E!td&hO2S2i!sv:2Q!t\$g019NS2j!uv/k!uv1j!uv/l!uv$j!u02mO2S2n!u0;g!u0'NO5S2o!u02NO2S2p!u0%N!u0&qO2S2r!sv;t!sv'CO5S2s!sv2CO2S2t!sv%C!sv&uO2S2v!wf>!#7E'8O1S2w!{?%xO1S2yO2S2z!w~%Q!~%/!uo${O5S2|!tP-U!sJ-O2S2}!vN$@!zx2~O2S30!}'%:ng01<M!sH'p,1Eg01=iS31!w//1NQ1_!sz$32!u6%O4S3!#5;$1>GS34g01?fS35!sp-N!sP&3S36Q!sH$AAS37!sH-C!sH,8O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3Kg01B_S3LQ1>Q1>Q3LQ1BQ1B!s/,!uA$C9S3M!wj%RNGg01DGS3Np,2fxfIQ1MQ1<!#@Z3!#?s12!s+'!sA+k!#?F,3OO!#?_83PQ1PO3S3QfGg01ENS3RO5Q!tK'2!tK41!tH9!t/=S!t/&Tf1Q3RO5S3UO4!um%FhS3Vg00AHS3Wg01H5S3XQ1CQ!{6$3Yg01HUS3Z!s9%Q1WQ1EO4g00HPS3[Q3YO1S3\O3S3]fHf0O3!zR$!#HKJQ1Ef0f1g01I5S3^g01JVS3_g01L8S3`fF!#;%%FO1fD!#;<$:O2g01MZS3aO2O<!t=$!#H{B1O8S3b!|<&!#Hw&1fE!t|&!#Hr91O5Q!#Hm-1O3O2S3cO2Q16Q15O1S3dQ1Kg00XbS3eg01O;S3ff0Q3WQ3d!#??,YO1!wI$!s?4|!s?;1Q1mO1S3g!sG;r!s?8l!xX&hQ3[Q3dO1O3!s$'S3i!vY$PHS3jO3S3k!#A;+4f!~?$lQ1LfKf1O2O3!#My$i201rpB1120O2!s$'i213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2f0Q2AQ3KQ1GQ2EQ3JQ!}<@Q!}7-!{e+MQ3QfK!zu$Q!zu&Q3VQ3]fL!z,[Q3^Q3_Q3`fJ!yv&JO1fH!yv+Q!yq,!yL6IO3Q!xs$3dQ!vb+!vY%O!vY/!vT3!vM'!vH'!vC/!v:$1GQ2HQ3I!vCVQQ3QfO!vC7P!vCeN!vC&NO1fL!vCJM!vC=S!vC[!v:$1GQ2TQ3H!vCVUQ3QfS!vC7T!vCeR!vC&RO1fP!vCJQ!vC=W!vC[!v:$1GQ2XQ3G!vCVYQ3QfW!vC7X!vCeV!vC&VO1fT!vCJU!vC=[!vC[!v:$1GQ2^Q3F!vCV]Q3Qf[!vC7\!vCeZ!vC&ZO1fX!vCJY!vC=_!vC[!v:$1GQ2aQ3E!vCVaQ3Qf_!vC7`!vCe^!vC&^O1f\!vCJ]!vC=c!vC[!v:$1GQ2eQ3D!vCVeQ3Qfc!vC7d!vCeb!vC&bO1f`!vCJa!vC=g!vC[!v:$1GQ2fQ3C!vCViQ3Qfg!vC7h!vCef!vC&fO1fd!vCJe!vC=k!vC[!v:$1GQ2iQ3B!vCVmQ3Qfk!vC7l!vCej!vC&jO1fh!vCJi!vC=o!vC[!v:$1GQ2kQ3A!vCVqQ3Qfo!vC7p!vCen!vC&nO1fl!vCJm!vC=s!vC[!v:$1GQ2nQ3@!vCVuQ3Qfs!vC7t!vCer!vC&rO1fp!vCJq!vC=w!vC[!v:$1GQ2oQ3?!vCVyQ3Qfw!vC7x!vCev!vC&vO1ft!vCJu!vC={!vC[!v:$1GQ2rQ3>!vCV}Q3Qf{!vC7|!vCez!vC&zO1fx!vCJy!vC<p+01@!vF[!v=$1GQ2sQ3=!vFUp+01BQ3Q!tR$!vL6p+01A!vOe~!vO&~O1f|!vOJ}!vO@D!vO[!vF$1GQ2vQ3<!vOYF!vO&D!vO:E!vOdp+01C!vR%!s1$O1!wO$!vXI!xB$!v[@H!v[[!vR$1GQ2|Q3;!v[YJ!v[&H!v[:I!v[hG!v[,G!v[%E!v[MF!v[@L!v[[!vR$1GQ30Q3:!v[YN!v[&L!v[:M!v[hK!v[,K!v[%I!v[MJ!v[@P!v[Z!vR%1GQ33Q39!v[YR!v[&P!v[:Q!v[hO!v[,O!v[%M!v[MN!v[@T!v[[!vR$1GQ36Q38!v[YV!v[&T!v[:U!v[hS!v[,S!v[%Q!v[MR!v[@X!v[[6Q38g01Ph!uNC!#l/'ra!u[/p,2HH!u-%1GQ29p,1K!sF$O2S3m!s7$2sp!#~r,^O1S3nO2S3oO2S3!sN$q!se+!#x@$SO2S3r!$%P'S!#r~6!s+/|O1S3s!#qW6tO2S3uQ!t:%vO2S3w!t:'<Q2:g01RJS3xp,1p!#w1$y!tD%Q!s:'g007WS3zQ1Og01SXS3{!v/$!sT%|O2S3}!t,&~O2S40!uA/g01U8S41!t,+42!t,&!s:'Q!si$43!si%44O2S45!si2VDS46!si,7!si'!s:&Q!tk'WPS48!tk,49O2S4:!t$&;O2S4<!t$10>PS4=!t$,>!t$'=!t$+g00?cS4?!s}&!wO$7O1S4@O2S4AO2S4B!t0&CO2S4D!t02;\S4E!t0,F!t0'!s:&!xG'!x&$S4GO2S4H!sv&IO2S4J!v&2Y3S4K!zU$!sw%L!sw'!s;'Q1dg01Z?S4Mg01Z_S4NQ1Cg01[?g01\`S4O!vA'!sg$PO1S4Qg01^>Q!sA2RO2S4S!t\&TO2S4U!tY/_aS4V!tY-W!$2W%!s;+g01`lS4X!tN%bD!t-3YO2S4Z!t-&[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4c!$4'$3qQ4c!#5BX[!#5B%Y!#5B9Z!#5BgX!#5B+X!#5B$V!#5BLW!#5B?]!#5BZ!vR$1GQ3wQ4b!v[Y_!v[&]!v[:^!v[h\!v[,\!v[%Z!v[M[!v[@a!v[[!vR$1GQ40Q4a!v[Yc!v[&a!v[:b!v[h`!v[,`!v[%^!v[M_!v[@e!v[Z!vR%1GQ45Q4`!v[Yg!v[&e!v[:f!v[hd!v[,d!v[%b!v[Mc!v[@i!v[[!vR$1GQ4<Q4_!v[Yk!v[&i!v[:j!v[hh!v[,h!v[%f!v[Mg!v[@m!v[[!vR$1GQ4DQ4^!v[Yo!v[&m!v[:n!v[hl!v[,l!v[%j!v[Mk!v[?21!v[[!vR$1GQ4JQ4]!v[X23!v[%21!v[922!v[g20!v[+20!v[%n!v[Mo!v[@5!v[[!vR$1GQ4UQ4\!v[Y7!v[&5!v[:6!v[h4!v[,4!v[$22!v[L23!v[@9!v[[UQ4\g01ccp!#NUc!$I'$1EO2S4dQ29!sD$1KO2S4eO2g01e>!t3^AO<Q2<!sz+g01f[!u&j!sO'O2S4fQ29!s6'Q1N!$W$$4gO2S4h!tD$h:!u;b!tD$g01iWQ1S!sG+O2S4iO2S4j!#R%51Q3sO1S4kO1S4lO2S4mO2S4n!t_$k1!tF$g01lF!v/a!$Vm'1NQ13O1Q!#NM'O2S4oQ2<!s8,!tl-9O1S4pO2S4qO2S4rO2!#KO$mbS4sg01nAS4tQ3YQ!$Dr&f1Q4Mf0O1O4g01nXS4uO3S4vg020:!|b>p,1L!$MQ%f2O2S4wQ4Mf1O1p,3HGAg021]!seB!$X@9!#Qf$CQ1CQ!ty3f0O4Q4uO3g023>S4xg024N!t5BO7S4yQ4wf1!}J'i241w!}O$4i251o!s1$5S4z!$[r$4DS4{!~3$C!$SM$:O3O1S4|Q4xQ4y!s:$3!~?+!sZ%I0S4}Q1CO1!s_$?Q!s4&O1S4~Q!$NL+g0261S50!sF'f0O2S51O3S52!t,+NQ1dQ4Mg026Sf1O1!#S9%3!xj$53!u=,61l!u2$6Q1GQ!tN-4~Q!$OE+Q!t,%4!t,+CQ!sj,!se&4|g0281S55Q!#Yv&E!tB,Q4iO2!{q'!$Vd$O2!sf%!#5'$S56!t+%!y$'4O2Q4Mf3O1O3f0Q4zQ56f1f7Q4Mf6O1f5O3i272_HpB0127i282AG!s2$8!xT$2n20110!s#$12!s/&i291HpB2129O:i2:3Hin!sZ$:!s+$4!s+$5!yN$sQ4vQ!y5$8K!xv&!~=+!y>-O6S57Q!zy+!v304!y+%!{5$Sg029]!~%'3RNG!zz:7!x|$2;:S58!sU3Q2BO4S59!wr$|!#\y$Q32O2Q!sR4!yv$4!t[+!y|%!xO+5!sX6NQ53!sX-!y%254!sX5C!sX5!xt$<ZS5:!tX-2:!v5'!xZ'!#p4X2!#w:%2!#w:92A!#=ng?!#=n+?!#=n$=!#=nL>!#=n?!#wFZ!xa$g02=bS5<g02?5!uP+!y''=!sH%@E!s@13S5>Q1GQ!wW-!s>'?g02Ab!s=4@O2S5AO2S5BQ!wo[!#xZ%2!#xZ92!#xZg2!#xZ+2!#xZ$2!#xZL2!#xZ?2!#xZW!sT%f0Q5=Q5!v=$5>Q5A!vd\!#xc%2!#xc92!#xcg2!#xc+2!#xc$2!#xcL2!#xc?2L!vda!v[$1GQ5?Q5@!vd\!#xl%2!#xl92!#xlg2!#xl+2!#xl$2!#xlL2!#xl?2P!vda!v['!~}$CDS5C!$h{$dQ2B!$qt$5DO2S5!$Fu$9!s<$!#D;$g!u8$3L!#B%%!s/+1!$rf%Q2Ff1Q20!u]%3!s>00!s>129f!$vK$!$uY'Cf0O2g02D\!w|%memf1Q1Sf0f1O2S5FO4!uZ'i2;3RHI!uQ$;O2i2<3RLO!s5$<O2O2S5!sy&Q4mO2S5Hf6Q5EQ5Gg02F1Q4PO1S5I!#L?%4QO2S5Jg02FVS5KQ!$pK1!sL&!s<,!s9,RO2S5L!s4'd!w&'!s+%g00:kS5M!#na,xO2S5NQ!#n{$2:!s7&O!s4'q!sQ1!su1S5PQ5K!$tX/!tk-!$u%,Q!t`,S!t`4<hS5QQ1OQ3nO2S5R!#>p%1OO2S5S!s^&3nO2!#?1&o!tT3T!t|'!sY$Ug00=PS5Vg00=lS5W!t&%!#G=$!#B>$=2Ha!w`$=S5XQ5UQ5V!t6'!t'/!sF$YQ!tl%1wO2S5ZQ!ta+!s7%[!t}'!vV$\!tg1]!t&&!tR%1w!tR,!tL'^!sH'O!tD1_!tD&4lO2S5`!tD,4l!v#+4m!v#3a!t>04l!t>5b!ud0!sh0!sF$c!tF&2!z?$d!tF,!$v?$!tF$!yz%e!tI1f!tI02Q!tI5g!sH'L!tA1hQ5Mp,1S!va&iQ3rQ!z?-!sA-j!uf3kQ5MQ!%&L&5l!ty'!}Q$m!sk,2!zv4nQ5M!#xX+!se%oQ4>!tG/!sF1!sh3pQ5MQ1SQ4B!#Kz-q!sr&r!sl&5qO2S5s!s}0!sK&!sw3t!sw'H!sw/u!sw&v!sw'uO2S5w!sw1u!sw8x!sw&3u!sw/y!sw&z!sw'yO2S5{!sw1!sK'|!sz3}!~N$@!~N8@!~N8{!si1!{='pO2S5~!{=-p!{=,q!tD260!{=1p!yr461!{=1q!{=262!{='=O2S63!{=-=!{=,>!tF34!{:1=!tF55!tF0!sh0!sF$6!tF'0O2S67!tF-0!tF,D!tF38!tF10!tF59!tF1D!tF3:Q5Kp!%-w'6;!sO%!#:z$S6<!xY'!sC$=!sl'!sB$>!tY1?!}S%G!y#%6@Q6<!}S2!sA'A!u<3B!z>&2C!z>-6C!sU&D!sj&6CO2S6E!z>0!sK+F!sz3G!sz$!{{&6H!sY'uO2S6I!sj-y!s_3Jp-0p-0Q1CQ3[g00AhS6KO1Q4}Q6KO1g00InS6LQ1Cf!tu$Mg00JjS6NQ1C!sE$KHS6Og00KlS6P!s;'LWS6Qg00M6S6RQ6Rg00MVS6Sg02GGS6TQ!sQ&Q6QQ!sG$Q6Sg00UBS6U!sB92GkS6V!sB7f3O6S6Wg00NZS6X!t%:O>S6Y!%4l$S6S6Z!s1&YS6[Q1CQ13O2S6\Q!s?'PLS6]Q1CQ2BO2S6^Q!s4%!y/%_O3O3S6`g00UfS6a!sC'aO2S6bO4g00R4S6cO7O7Q!uG9Q!uB:4O6S6dQ!u=9Q!u8$Q6`Q6ag00OiS6e!s7$!tM%OO2S6fQ10Q4kO1O3S6gO4Q!tU%O7g00RTS6hQ6RO1!t/BZ!s+$\Q6^O3S6iQ6aQ!sr+S6jO8g00W4!sh,SO2S6kg00WVf0f2g00XHS6lQ3eg00YBS6mO2S6nQ1K!s9&bf0f2O2Q6mO3dg00ZN!w2$:f1O3O4S6oi2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!~e$Ai2B4__p!s4%Bi2C4__p!#H&$C!{U,55Q1Gf1Q29Q1df0Q5DO2S6p!x5$O2Q1Gf2Q29Q6pQ4m!#FH$!sQ&1!y'&q!#>e2A!s+$B!s+$Cf0Q!#f;%2!s%O1!s%R!se2U!$:c'6rO1S6!$:}5!s$QS6t!#Ip%6<p,1GfOO4i2D7__arith!wE$Di2E7__sat26!s7$Ei2F!s7&7!s7$Fi2G!s7&8!s7$Gi2H!s7&9!s7$Hi2I!s7%30!s7$Ii2J!s7&1!s7$Ji2K!s7&2!s7$Ki2L!s7&3!s7$Li2M!s7&4!s7$Mi2N!s7&5!s7$Ni2O!s7&!tx%Oi2P!s7&!tx%Pi2Q!s7&!tx%Qi2R!s7&!tx%Ri2S!s7%4!tx%Si2T!s7&!tx%Ti2U!s7&!tx%Ui2V!s7&!tx%Vi2W!s7&!tx%Wi2X!s7&!tx%Xi2Y!s7&!tx%Yi2Z!s7&!tx%Zi2[!s7&!tx%[i2\!s7&!tx%\i2]!s7%5!tx%]i2^!s7&!tx%^i2_!s7&!tx%_i2`!s7&!tx%`i2a4cstr!s4$!#J;$7i2b3WG!%,H$b!#f-<Q5Hg02HOp!#ooUp,2HAp+02Np+02Mp+02L!#]}%p+02IQ5IQ5JQ5NQ5PQ5RQ5TQ5XQ5YQ5ZQ5]Q5^Q5_Q5`Q5aQ5bQ5cQ5dQ5fQ5gQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5rQ5tQ5vQ5xQ5zQ5}Q5~Q60Q61Q62Q63Q64Q65Q66Q67Q68Q69Q6:Q6;Q6?Q6@Q6BQ6DQ6GQ6HQ6J!#<;$Q!#<6-Q6MQ!#;z%Q6O!#6z8!#79?!#:'$:O2S6ug00VMS6vQ6\!#7;'wQ!#8%HuQ6a!s^/xO8Q6kQ6o!xN$>!s+$?!s+$@!#6K$S6y!tI$<Q2:f0O2S6!#GH%!#>N${!#5V-S6|f0p,1Gp+02RO!yi%D!s+$E!s+$F!s+$G!s+$!#l8$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$a!y]~!y]e!yZ2g00JLS6!#lA%!yd+!x]CvQ6^!x]&!xX;!#H?&BO2f!#30$DS6~!s/$!w~~!w~_S70f0f;OEQ5<Q2J!#3&$!#jm&g02Ih!s<&N!s<&g02KDS71!{2$!%?n$GQ2F!#_+'72O2!%OS$1C!#^F$f0Q2:O3i2c1z!{q$cS73Q!sh&:!sM+!st%f0Q!sh,!#p@$012cQ6l!}n+74Q2!|#$0O6!tH$!#D}$g02Kb!ts&Q1cO3O6!zS~!zSe6yQ!~D/S!~D~!~Dm70f0O8g02LAS75!y12!yG$MU!#geIp+02Pp+02O!sj$Q!%O;%{p+02KfDQ2yQ2Og02NoS76!#gO&!sV+MO3S77Q1!%E};!sP$!%F$0!s9%3O2Q55Q1K!$%H-Q2:Q4@O4!s7-yQ4M!%WK$78O4S79O3S7:!sa61cQ1cO4Q!sH%;!t'7b!t'%!sH%<!sj7p!sj/=!sj7Q!sj/>!sj7g!sj/?!sH7t!sH/@!t47y!t4/Ag00ZmS7BO2S7CO2S7DO2S7EO2S7FO2S7GO2S7HO2S7IO2S7JQ!wYDP!wY5P!wY$76!#U|&;!s;%1O2S7KQ2<!s8,!%`Y$7JQ!s>/Q!s>+!sh&!sS%2S7LQ2<!s3$!s^,!s9'Q!sY,VQ2WQ7J!s/'6Q2_Q2`!s8$!s/%6Q2gQ2h!s8$!s/%6Q2lQ2m!s8$!s/%6Q2pQ2q!s8$!s/%6Q2tQ2u!s8$!s/%6Q2}Q2~!s8$!s/%6Q3mQ3pQ7J!s/'6Q3rQ3v!s8$!s/%6Q3yQ3!s\$!s/&6Q42Q44Q7J!s/'6Q47Q4;!s8$!s/%6Q4>Q4C!s8$!s/%6Q4FQ4I!s8$!s/%6Q4LQ4T!s8$!s/%6Q4WQ4[!s8$!s/%6Q4dQ4e!s8$!s/%6Q4fQ4!v+$!s/&6Q4jQ4n!s8$!s/%6Q4oQ4r!s8$!s/%6!y&>3=O5S7M!y,23=O3Q7JQ!s?5>O3g02OLS7NQ7:Q7IQ7NQ7;Q7H!s/$<Q7G!s/$=Q7F!s/$>Q7E!s/$?Q7D!s/$@Q7Cg02OfQ7AQ7BQ6lQ3YQ79O2!%O~+!s$%i2d3H47pB012di2e3H46!s3$ef\O5i2f3H45!s7$fi2g3H4!$/c$gfqO5i2h3H4!#:`$hi2i3H4!#SC$ifpO5i2j3H4!#Sb$ji2k3H4!#_d$kfoO5i2l3H39!s7$li2m3H38!s3$m!sD%n3H3!td%ni2o3H3!td%ofnO5i2p3H3!td%pi2q3H3!td%qfmO5i2r3H3!td%ri2s3H3!td%s!t$%t3H3!td%ti2u3H3!td%u!uH%v3H2!td%vi2w3H2!td%wfsO5i2x3H2!td%xi2y3H2!td%yfuO5i2z3H2!td%zi2{3H!$3/%{fwO5i2|3H2!td%|i2}3H2!td%}fyO5i2~3H2!td%~i303H2!td$30f{O5i313H1!td$31i323H1!td$32p+01GO5i333H1!tg$33i343H1!tg$34p+01MO5i353H1!tj$35i363H1!tj$36p+01SO5i373H1!tm$37i383H1!tm$38p+01YO5i393H1!tp$39i3:3H1!tp%:p+01_O5i3;2H!tr%;i3<2H!tq%<p+01iO5i3=2H!tp%=i3>2H!to%>!$J@$5i3?2H!tn%?i3@2H!tm%@p+02CO5i3A2H!tl%Ai3B2H!tk%Bp+02BO5i3C2H!tj%CpB0129p+02IO5!$=n%79Q4uO3eO3!#Ot~!#Ot~!#Ot=!#O7P!#`@'!#P6$yO2S7OO3S7P!#a9&!#OMB7Q!si$!#oe&!#]~$!sn$RO2S7S!#ON/7T!#D0+T!#ON~!#ON~!#ONo!xw/!yC<!#V,~!#V,0!#f2$!#gD$fQ1<O3S7U!#UK&7VQ!#g-M7P!yl&4@O2S7WO3S7XQ6aQ!sw+!yrC!zQ$!#e<%2BO2S7Y!%p_$7Z!s>%Q7R!t+$!#qg2A!y|,P!y|~!y|m!uD%2zQ78!uD&efxOC!%s5%+02O!#JN'O5g02P@S7[!v=$!#y1+1!sU-Q!sU'Ff0Q2RO2O!#:#$cf0!#D`%>O6!sU,P!sU+Q!$#u&7\O5Q!t2%7\!t&0R!sS%f0!sz0g02P\Q2RO1!t#/!tV+:O5p+02N!$6,Op+02S!tA$!sr$O<!$4<$Q:S7]Q2J!#jC91!#j1;25!#hr17!&2@5S7_!#kD<1Q7^O1S7`!s\5a!t]<!sT7bg02RA!uu>O6S7c!vC1Q4A!v0,O!$7A%SYS7d!vqQT!sl$g02U1S7e!st%1g02VQS7f!s5,WoS7g!s5&Q4O!s0&O?!$7W+3{!sE'!%$5+!$7v,48!sd+8!sE-!sB%?!sB+!$V]'3!#p<%!$=FWY!$=F%W!$=F9X!$=FgV!$=F+V!$=F$!%cFIp+02U!$=F?!%cLZ!{q%7_Q7aQ7bQ!yK:U!tz%;Q1GQ!yFSW!up%!yA%UO1Q!y<%!s0$g!s0'!y7%U!y77U!y7AU!y7>U!y78!u:VX!u?$!u:&V!u:+V!u:+V!u:+V!u:7V!u:AV!u:>V!u:5!{IY]!{I&[!{I:\!{IhZ!{I,Z!{I%X!{IMY!{I@!%hRZ!x[SZ!tY$!x[&X!x[+X!x[+X!x[+X!x[7Y!x[AY!x[>Y!x[5f1!u7T\p!xU$!u7%Z!u7+Z!u7+Z!u7+Z!u7&g02YMS7!#i5&\!%8a'!$fF'2KQ2LO1Q4XQ1C!t&&[O1O2g02ZVS7i!s=2O7!|w$!sx,!%8T'1OQ2M!sn'f!sW+Q!si&f!si>6!si7g!si4g!si1g02[nS7j!sn,!$G&%!va&1S!v+&[O1O6!sW%]?S7k!sW'!sN$!sJ-4!sJ%^NS7l!sG83!sG%`1S7m!x&Q!}A%!sq-<g02aMS7n!sU$!w$,!vG,!uf,!s]-5!|%,!#37Zb!#37%`!#379a!#37g_!#37+_!#37$]!#37L^!#37?d!#37Z!z0'^!{mI]!z:/!s8,!z}2_!{h?^!{h4^!si9!{h=^!{h4!si/j!si,!{c:^!{c&Q!{^+_!{=/^!{^&Q!{Y%!sB4!xx$!{TS!xp&!sl,<Q!{O1^!{O+^!{O+^!{O+^!{O4!vL/`!w7?_!w74_!w76`!w7?_!w74_!w76`!w7<_!w74`!vs/_!w71!sB4!w7Xa!ta&!sl+!w73_!w7+_!w7+_!w7+_!w71!#3^Xf!#3^%d!#3^9e!#3^gc!#3^+c!#3^$a!#3^Lb!#3^?h!#3^bb!zX?a!zX4a!zX6c!zX?b!zX4b!zX6c!zX<b!zX4c!z</b!zX1!sB4!zXXd!ta&!sl+!zX3b!zX+b!zX+b!zX+b!zX2!vJ/d!vJ?c!vJ4c!vJ6d!vJ<c!vJ4d!v-/c!vJ1!sB4!vJXe!ta&!sl+!vJ3c!vJ+c!vJ+c!vJ+c!vJ/!}zYj!}z&h!}z:i!}zhg!}z,g!}z%e!}zMf!}z@l!}zcf!yk?e!yk4e!yk6g!yk<f!yk4g!yO/f!yk1!sB4!ykXh!ta&!sl+!yk3f!yk+f!yk+f!yk+f!yk0!u]/h!u]<g!u]4h!uA/g!u]1!sB4!u]Xi!ta&!sl+!u]3g!u]+g!u]+g!u]+g!u],!|HYn!|H&l!|H:m!|Hhk!|H,k!|H%i!|HMj!|H?30!|H[!x~'j!x~<i!x~4k!xb/j!x~1!sB4!x~X!sq%!sl-!x~3j!x~+j!x~+j!x~+j!x~-!u//l!tk/k!u/1!sB4!u/Xm!sq$!sl-!u/3k!u/+k!u/+k!u/+k!u/'!{,X32!{,%30!{,931!{,ho!{,,o!{,%m!{,Mn!{,@4!{,[!xP'n!x4/m!xP1o!sB/n!xPZ30!uy%!sl,!xP3n!xP+n!xP+n!xP+n!xP+!tf'30!tf/o!tf[1!xg%!sl,!tf3o!tf+o!tf+o!tf+o!tf%!z6Y6!z6&4!z6:5!z6g33!z6+33!z6$31!z6L32!z6@8!z6[!x/$2!x/-31!x/[4!uZ%!sl%2!x/532!x/'!s0%g!s0'!sX,5!ym&!tHR5!tM$!sn&3!tH63!tH+3!tH+3!tH+3O1O5!yOY:!yO&8!yO:9!yOh7!yO,7!yO%5!yOM6!yO@<!yO[!wiR7!tY$!w7&5!wi$1Gg02bfS7o!uO&Q1G!s{&!s6+Q3Vg02dDS7p!t2A!t$&6O1O8!wW$!sj%3!t4%e]S7q!vh%4ip,1KO3Q1=Q!%K_%A!u;%f0O1Q6hQ1@O1S7rO3O1S7s!sK,!x=$1O1Q!sB%!vQ%i3D1xpB113D!vR%!z827!z8+7!z8+7!z8+7!z8]>!z8&<!z8:=!z8h;!z8,;!z8%9!z8M:!z8@@!%7r_!yK%9!yK2:!yK'Q!yFJ9!yF';!u#'1GQ!yA%:!yA0!xw2<!xw4!xr0!tb/;!tbS:!tb'<!se%!tb-;!tb?=!tb>!zT2;!zT+;!zT+;!zT+;!zT]!%K]%3!%K]93!%K]g3!%K]+3!%K]$3!%K]L3!%K]?3D!zT_!xc,=!xcS=!xc'?!tr'!xc+>!xc?@!xc?!tPP>!tP'@!vv%!tP-?!tP?A!tP<!z32?!z3+?!z3+?!z3+?!z3]!%My%3!%My93!%Myg3!%My+3!%My$3!%MyL3!%My?3!%My`!xQM@!xQ'B!u5%!xQ-B!xQ?D!xQ=!sg+C!sg?E!sg:!y82C!y8+C!y8+C!y8+C!y8]!%PM%3!%PM93!%PMg3!%PM+3!%PM$3!%PML3!%PM?3!%PM`!wh%E!wh?H!whIF!wh+F!wh+F!wh+FO1O5g02fg!$7eE3H!vG$fb!#D9&h2S7t!s_/!sK%!wJ'!vt$8!sQ%iCS7u!#S8$!sH&!sD$4!sD%jSS7v!wL&!s8%l0S7w!sV-p!sV,!|M$!to'+03H!{|/!t&$g02m?S7x!s?0!%C>+4A!vo8J!#>`?!s$'!sx$!uk4I!uk/H!uk$Q!uf+I!uf'H!#Ur%!ua$H!#9g$!u\+I!se,!u\7I!uC/!sx$Q!uW1I!uWDK!uWF!}dYO!}d&M!}d:N!}dhL!}d,L!}d%J!}dMK!}d@Q!#MkZ!xx4K!xx/J!xx2L!xx'K!xx/K!xx2L!se'K!xx8L!xd/L!xx6L!xxDN!xxG!u//M!u/'L!u//L!u/2M!u/'L!u/8M!ts/M!u/6M!u/DO!u/D!{#YS!{#&Q!{#:R!{#hP!{#,P!{#%N!{#MO!{#@U!{#[!xP'O!xP'N!xP/O!xP2P!xP'O!xP8P!x</P!xP6P!xPDR!xPE!tl+P!tl2Q!tl'P!tl8Q!tX/Q!tl6Q!tlDS!tlB!z<YW!z<&U!z<:V!z<hT!z<,T!z<%R!z<MS!z<@Y!z<[!x5$R!x52T!x5'S!x58T!wy/T!x56T!x5DV!x5C!t]/U!t]'T!t]8U!tI/U!t]6U!t]DW!#WB@!yjX!&Qh%3!&Qh93!&Qhg3!&Qh+3!&Qh$3!&QhL3!&Qh?3!&QhZ!w~+W!w~'V!w~8X!wj/X!w~6X!w~DZ!#\BB!tB3Y!t-/Y!tB6Y!tBD[!#V=>!y@X!&TM%3!&TM93!&TMg3!&TM+3!&TM$3!&TML3!&TM?3!&TM[!wc1[!wO/\!wc6\!wcD^!#ZzA!sn%]!t&6]!t&D_!#U%<!xeX!&VW%3!&VW93!&VWg3!&VW+3!&VW$3!&VWL3!&VW?3!&VWZ!w7%_!wK6`!wKDb!#YNEa!slDc!#Ti:!x7X!&X3%3!&X393!&X3g3!&X3+3!&X3$3!&X3L3!&X3?3i!x7`c!w5Df!w5:!xa%!'_VB!vy$!#Wm&nMS7y!sz$!#@B%!%B+%3fp!#Vv$okS7z!#Gh%!sB+!$UU+3|!sB4!&o<-!sB4!$>Y&49!sB5!ul-!sB4!$5o%g0315S7{!sG%!%>k%9!&lg+f1O2S7|!$z}%2!s5%}Q4SO2S7~!%RT%2O2S80!%K0'3kf4f!&;A'S8!vq,000i3E4len'!w#$Ei3F2P!s2%F!v^$32CS82!tu+1!+'B&EO2S83!s6$!w:$O2S84!u'$g033ZS85!w:-!u=,V!u=/86Q29Q7}Q4ZO2S87Q!th1!t`%!tZ/5=S88!wf5!|9$!s?'!yq2!s?-!&pJ'4RO3!%tQ&YO2S89!sK&g!to,Q4Y!{F'!{@,!s$3!~\Yl!~\&j!~\:k!~\hi!~\,i!~\%!&0-$!~\Hh!~\@n!~\[!}>$h!}>2i!#7}$!}93i!}9>i!}9>i!}9>i!}9>i!&/F+!}417|Q7~Q!|]/n!|]1:!zs>Q!|J+iQ83Q!|1&Q!|+%i!|+/86Q87Q!ssB8!v85!{J-i!{c;i!{c3!{X+j!{XS!vQ/j!x$9j!x$>j!x$>j!x$>j!x$>j!x$Mo!x$1;!x$Hj!x$5j!x$6;!x$Ej!x$;j!x$;j!x$<k!x$P!#4XW40!#4X%n!#4X9o!#4Xgm!#4X+m!#4X$kO!#4XKl!#4X>42!#4XZ!yr'l!{I9m!{I>m!{I>m!{I>m!{I>m!{IL42!{I1<!{IHm!{I5m!{I6<!{IEm!{I;m!{I;m!{I<n!{IQ!vO/n!wg>n!wg>n!wg>n!wg>n!wgM3!wg1=!wgHn!wg5n!wg6=!wgEn!wg;n!wg;n!wg<o!wgN!#40X4!#40$42!#40843!#40f41!#40'41!#40$oO!#40J40!#40?6!#40a40!{0=41!{0=41!{0=41!{0=41!{0M6!{01>!{0G41!{0441!{06>!{0D41!{0:!uU2!s?1!{0942!{0O!vM/2!wI>2!wI>2!wI>2!wIM7!wI1?!wIH2!wI52!wI6?!wIE2!wI;2!wI;2!wI<3!wIL!#3QX8!#3Q%6!#3Q97!#3Qg5!#3Q+5O!~~$!%<g$!#3QG4!#3Q?:!#3Qb4!zj>5!zj>5!zj>5!zjM:!zj1@!zjH5!zj55!zj6@!zjE5!zj;5!zj;5!zj<6!zjM!vK/6!w'>6!w'>6!w'M;!w'1A!w'H6!w'56!w'6A!w'E6!w';6!w';6!w'<7!w'J!~mY<!~m&:!~m:;!~mh9!~m,9!~m%7O!~mL8!~m@>!~mc8!zL>9!zL>9!zLM>!zL1B!zLH9!zL59!zL6B!zLE9!zL;9!zL;9!zL<:!zLK!vI/:!ve>:!veM?!ve1C!veH:!ve5:!ve6C!veE:!ve;:!ve;:!ve<;!veH!~1Y@!~1&>!~1:?!~1h=!~1,=!~1%;O!~1L<!~1@B!~1c<!z->=!z-MB!z-1D!z-H=!z-5=!z-6D!z-E=!z-;=!z-;=!z-<>!z-I!vG/>!vGMC!vG1E!vGH>!vG5>!vG6E!vGE>!vG;>!vG;>!vG<?!vGF!}MYD!}M&B!}M:C!}MhA!}M,A!}M%?O!}ML@!}M@F!}Mc@!yhMF!yh1F!yhHA!yh5A!yh6F!yhEA!yh;A!yh;A!yh<B!yhFg036X!xdC!'EiD5!$]p'2S8!xM$5C!#f8&2S8H!sJ&!uR/2S8I!sa'!'m|/8J!s='!#AT,2S8K!s='!u~-2S8L!s='!xP-2S8M!s:$!v8/2S8NO2S8OO2S8PO2S8QO2S8!s?$SO2S8T!#46$8GQ8T!|xYI!|x&G!|x:H!|xhF!|x,F!|x%D!|xME!|x@K!|xZ!vR%1GQ8HQ8S!v[YM!v[&K!v[:L!v[hJ!v[,J!v[%H!v[MI!v[@!+`LZ!vR%1GQ8IQ8R!v[YQ!v[&O!v[:P!v[hN!v[,N!v[%L!v[MM!v[@!+`dZ!vR%1GQ8JQ8Q!v[YU!v[&S!v[:T!v[hR!v[,R!v[%P!v[MQ!v[@!+`|Z!vR%1GQ8KQ8P!v[Y!%|n%4!%|n94!%|ng4!%|n+4!%|n$4!%|nL4!%|n?4!%|nZ!vR%1GQ8LQ8O!v[Y!%x$%4!%x$94!%x$g4!%x$+4!%x$$4!%x$L4!%x$?4!%x$Z!vR%1GQ8MQ8N!v[Ya!v[&_!v[:`!v[h^!v[,^!v[%\!v[M]!v[@!+alZ!vR$g038;!#C@]HQ2Zg039YS8Ug03:DS8VQ2ZQ2\O!,8&$N!+y8$8W!&c6$8Xg03:\S8YQ4sQ1CQ8VQ4MQ2<g03;AS8ZQ2ZQ8W!&b_%8WO2S8[Q2\Q1!&bs&!sm%\O<!&iz~!&izrQ!&iuP]!us,]Q6vQ6_!&j$B8X!&ix&!s+$!&?O~!&?O]O4O>Q7q!z$%g03;cS8^!#LL$g03<@S8_Q3YQ2ZQ57!&ac/2:O4S8`O4S8aO3g03<\S8b!#M-&aO3O3Q1!+O2$9!$Gk-=9S8cQ1<f0O2S8d!zR%8dQ!#C5$S8ep!+I<$f2!&x]$O2i3G2HxpB013G!s+$DQ1=Q8e!$K_-4!$P\1!sQ$113Dg03=cp+04a!|U++04`p+01FO5!&?~'4aQ1hQ2\!~o&`!$}b$3?@!t&$!sa/a!&SY%!sa,bQ1u!sa$8!sF$O1!&A^'!s8%bO!&Bi/4d!sV%!&Ae-!&Er%4U!&Aa,4c!sN%p,1GO5p!#4`$!#45'!so$!t+%!#5a$!&\L;4d!&bP34d!&3|%!sv1e!tD$!svDe!sv5eO3O!#WkY!+%Q%4!+%Q94!+%Qg4!+%Q+4!+%Q$4!+%QL4!+%Q?4!+%QZ!w?-g!vb&!w?Bh!w?5h!,J[$!s]@i!s]5iO3!wtY!+&j%4!+&j94!+&jg4!+&j+4!+&j$4!+&jL4!+&j?5!+&jZ!v~>k!v~5lO3f1Q1G!~',mQ1dQ83Q1tO2S8fQ2\Q!,Pl&!#X0+2QO2S8g!'Ar$8h!'=^$8!x-$!sq620O2S8jQ2\Q8g!sJ:!&KH+kO1S8!s'$lO1S8mO2S8n!tU/p,!+Ko/1Q1jO1S8oO1S8pO1S8qO1O2S8r!tm&s!tm&t!tm;BO2S8u!tm$r!tmD}O1O1S8vO1S8wO2S8x!tj%!td%cO2S8y!skD!tz$z!sp%{O2S8|!uW,8!'MH%8}!u-&~!suD2Q3g!&Na'2S90!w|9!tl$9!'QZ%9!,Ug%93!t,:4GO2S94Q2\Q91!tQF1\!uF$95!tT'6Q2\!+$%'!sf?2x!s`%7O2S98!u2-h!ty&9!ty&:!#:l-!sj18l!sj%;O2S9<Q!&<W,!&1\0!s$'!t]0nQ!{O%!{$4nQ!zu:nQ!zR%!yk4nQ!y`:nQ!y@%!y44nQ!xl%!xV4nQ!x7%!wh4nQ!w]:nQ!w;?nQ!v{%!ve1nQ!vME!#7%W5!$BX%5!$BX95!$BXg5!$BX+5!$BX$4!$BXL5!$BX?5!$BXZ!vz'50!yn:51!yn:51!yn:51!yn:51!yn:51!yn:51!yn:51!yn:51!yn?51!yn751!ynG!sm/2!v2;2!v2;2!v2;2!v2;2!v2;2!v2;2!v2;2!v2@2!v282!v2D!|xY!$@#%5!$@#95!$@#g5!$@#+5!$@#$5!$@#L5!$@#?5:!|xc4!yS;5!yS;5!yS;5!yS;5!yS;5!yS;5!yS;5!yS@5!yS85!ySE!sk/6!uo;6!uo;6!uo;6!uo;6!uo;6!uo;6!uo@6!uo86!uoB!|BY!$=T%5!$=T95!$=Tg5!$=T+5!$=T$5!$=TL5!$=T?5>!|Bc8!y8;9!y8;9!y8;9!y8;9!y8;9!y8;9!y8@9!y889!y8C!si/:!uT;:!uT;:!uT;:!uT;:!uT;:!uT@:!uT8:!uT@!{dY!$;/%5!$;/95!$;/g5!$;/+5!$;/$5!$;/L5!$;/?5B!{dc<!xu;=!xu;=!xu;=!xu;=!xu;=!xu@=!xu8=!xuA!sg/>!u9;>!u9;>!u9;>!u9;>!u9@>!u98>!u9>!{-Y!$8h%5!$8h95!$8hg5!$8h+5!$8h$5!$8hL5!$8h?5F!{-c@!xZ;A!xZ;A!xZ;A!xZ;A!xZ@A!xZ8A!xZ?!se/B!tv;B!tv;B!tv;B!tv@B!tv8B!tv<!zPYH!zP&F!zP:G!zPhE!zP,E!zP%C!zPMD!zP@J!zPcD!x?;E!x?;E!x?;E!x?@E!x?8E!x?=!sc/F!t[;F!t[;F!t[@F!t[8F!t[:!yrYL!yr&J!yr:K!yrhI!yr,I!yr%G!yrMH!yr@N!yrcH!w|;I!w|;I!w|@I!w|8I!w|;!sa/J!t@;J!t@@J!t@8J!t@8!y<YP!y<&N!y<:O!y<hM!y<,M!y<%K!y<ML!y<@R!y<cL!wa;M!wa@M!wa8M!wa9!s_/N!s}@N!s}8N!s}6!x^YT!x^&R!x^:S!x^hQ!x^,Q!x^%O!x^MP!x^@V!x^cP!wF@Q!wF8Q!wF7!s]/R!s]8R!s]4!w{YX!w{&V!w{:W!w{hU!w{,U!w{%S!w{MT!w{@Z!w{cT!v~8U!v~5!'t0&!+=w+9=Q73p!#d#$1p,1Gg03@_Q1wO1O2g03A=!sR%w!$5ba!'V#$!+89$wO2!$5_B5[!$5_&O3O6!vO$C!to&Q1N!-OZ$9>!wE%3g03A`S9?g03BAS9@g03COS9A!u~&Wg03D[S9Bp+05Yg03EeS9C!sw$W!+p3$S!s0%Q1W!s9'!{d%!s=&!v_'!s5&!xs%V!s6'!wG%!sq'GQ3[!u{$O3S9D!'dC-g03FBS9E!s0$GOS9Fg03HXS9GO4S9HO3S9Ig03IbS9Jg03K0S9K!-I20!s%b\O1S9LO1S9MO1S9NO1S9OO1S9PO1S9QO1S9RO1S9SO1S9TO1S9UO1S9VO1S9WO1S9XO1S9YO1S9ZO1S9!wJ$!s{$]O1S9^O1S9_O1S9`O1S9aO1S9bO1S9cO1S9dO1S9eQ97Q2\g03L>S9fg03MLS9gQ9fQ9KQ!sO%hg03NZS9iQ1g!#{C$j!+TB$9kQ9iQ1!s~$lO2S9mO4S9nQ3WQ9@Q9JQ9kQ1a!u`$LO1Q9iQ2:O1O4S9o!sJ%g03OhS9pQ6mg03Q6S9q!sL'!sT/r!sx-hQ1g!|g$!vf-!uA%sO1S9tO1S9uO1S9vO4S9w!t6+QhS9xg03S6S9yQ!uX&h!u6$t!uK%z!uK&{Q1!'OZ$1Q!-[:%9|O3S9}Q9y!tN$cQ8mO3S9~O2S:0!tj-{!ud9:1!sJ'x!si$eQ8wQ9;O3S:2Q!sl%3!sl-e!tK$TO1S:!#=~$zO4S:5!sH'!v'2t!v'0!uq$:6O1S:7O1S:8O4S:9!sX'!w-&TBQ:8!tn/:!sG/Q9qg03U4Q1wQ:8O2S:;!sR/<!uB1!vf$!st&yO1O2!vc%:=Q1aQ!vV$:>!uZ&?!u/,!sE%!vH6@!u\4!t5$:8Q2y!w<%:A!su&B!su-!sE$2O!sp/C!vp08w!vE$!xa+c!xa$:DO4S:E!tB9!y9/20!sV%F!uT&G!uT,H!t]&I!t]-G!uT:J!x27eQ8{!tk'gQ:D!t1&KQ!|a$:LO4S:M!v+1K!tM,N!tM&O!tM-K!tM:P!tM-[Q9@O1O3S:QO3S:RO3S:SO3S:TO3S:UO3S:VO3S:WO3S:XO3S:YO3S:ZO3S:[O3S:\O3S:]O3S:^O3S:_O3S:`O3S:aO3S:bO3S:cO3S:dO3S:eO3S:fO3S:gO3S:hO3S:ig03VBS:!&tk%5WQ1dQ1WQ97O2S:k!#<'$Q9:f2!#;j%9!+02,9:f0O!+/z09:O2Q2F!sM$vQ1OQ3zQ1cQ4M!#6e$:!vl$mO2S:nO2g03WVS:oQ9:Q:ng0057S:pQ1h!$2e$:q!$El&CQ1cQ2:O3S:rO1S:s!s<'hQ1d!t1&!$1C%!s_$t!tS%!s6+u!#?,+S:vg008QS:w!sF,x!+c\&!s4$yQ1!,6$&:u!$Gz$:u!sB$O!&FH%S:zg0098S:{!sk,|Q2<!tv&2S:}!sk$!s7$!sk%9Q:u!sB$!sk,~g009_S;0!sk+;1Q:r!uS&:tQ!+};+S;2g00:ES;3!sS,4!sS-uQ1h!sS,5Q:t!s='CQ:pp!+Xk';6Q!v]'!s;%!v^,!sK-7O2Q2G!vT-;8Q:w!sG-9Q!vE%6>!vY$G!v=1;:Q:{!sT-;Q!v-/2G!v-%!-b?$!s\-<Q;0!s\-=!uU,;7!v&0>Q;3!sO-?!sO,2Gp,1G!sP,@Q;7!s>%Q1CQ8!,ZS+Q1df8!$7Z$;AO2S;BQ2<Q;AQ:nO2S;CO2S;DQ1GQ!s?+!{6/!tF%EO2S;FO2S;GO2S;Hg03X9S;IQ;BQ;C!s+$Gg03XbS;J!s4$BQ6lp-0Q;BO2O3Q8YQ!$Oi%<Q1Cf!'x1$D!s4%!$PB$YHS;KQ2<!$N}%1i3H1y!sM$H!sS%S;LQ;AQ;A!}6&;AO2Q:nQ;Fg03YfS;M!t1&!s%0v!t=/!s1:v!sS&!s~$g03ZLS;N!tg+ZoS;OQ1v!tg&4O2i3I1m!sc$Ii3J1n!s1$JS;PQ1OQ1O!$X,&OO2S;QQ:mQ;EQ!tl83z!tlE!sJ$!tl+Q!tg'Q;OQ3z!tb,!t]%!tX'R!x$%Q8\Q:lQ1cg03[SS;S!$ZI%!s%%4MQ4M!tD:4s!t>&!,;a%2!wJ'TQ!$Za$8\O<S;UOBOBS;VO<O6S;W!$Zg&!$Za-!$ZU:!$Z1E!+e8$!z:%X!+e8+;EO!+e8&;!+a~2;Y!+e8/;E!+e83;Z!+e8/!sh0!sF$[!+YU%!wo0WQ6Kg00G8S;\g00C@S;]!+_O$EQS;^Q1CQ2ZO2S;_Q!s?$Q!s:&YO2S;`!s:1!y-$ag03\8S;b!y{%\aS;c!t;$!|}$d!sR'LO2S;eO3S;f!#Ja&0GdS;gO2S;h!tf%Q;\!t/1[O2S;iQ!tp'CiS;j!s1%DR!u'&3!+f5&;kQ;`O3!sg1NO2S;lQ;fO3S;mO3O3Q!t@%n!t@'!s/+h!#O{&!#LR&S;o!+eR-PS;p!t$$!s+4!+ej$3O2S;qf5!#PZ&O4f5!sM65O2S;r!sM2!s2+O4f2!s@-1!t<<4O2S;s!sa/S;t!s|=S;u!'{LC!'{cVu!$aA1!'{R&U!srYaQ!+g&$8kO2S;v!s}+!s^?;v!tR0O7O8S;!+'y,!udOg00N6S;x!u4V_g00QMS;yQ6u!tY'6S;z!'~^N!us%2wO2S;{!#V_&!zm$|O3S;}Q;y!+j5'T<S;~!tH%Q6\O3Q;vO3S<0!+#/,!uxB!+li7!x%^;{!+%L&<!udH!uY+3tO2S<2O3S<3!xr$b!x:+!t]Y!s|$6!s|$4!th0!s^A!tL&!+kq-!vcD!tmV!tb$g00T_S<5!xe,19O2S<6!s4'!/3H%2S<7O3!u5+!+ni87O6S<8!t|F!zAFZ!v`,1VO2S<9!+-2&GO2S<:O3!sD'NQ6rO1S<;O!x%$<Q6aQ<7!xr+=!~lg!+6K'bO3S<>!t'+?!w%B>Q6v!+/|,7O8O8O8S<@O8!+01Bi3K4__x!#>f$Ki3L4__x!+;`$Li3M4__x!+<%$Mi3N4__x!+<C$N!sd$B!#<a5!#Kb,f5O2S<AQ2<f5!#HL0<BQ:rQ7!%PI%S<!#Nm&1df5!-|^$!#Ik&f2O2S<Df6O2S<E!#G\&!+pR$Q<A!&6>%5!|d&F!+pS+Q29Q6tf5!#I?$<F!+p[+!sB'Q1Sf5f4O2O2f8O!-$y&1dQ1V!xm$Q<;O2S<Gf!#j2&!#Hc&5!#Hc$<HO2S<IQ2<Q<HQ2D!uV,!#@i/<J!s;2!+qf%3K!s+$L!s+$M!s+$N!sD$Bf0Q4nfG!$bA+,1KfHfLfMp+01\p+03mp,3HKWO;S<!$sL$Di3O8__sat177pB213Oi3P!s8'8!s8$Pi3Q!s8'9!s8$Qi3R!s8&80!s8$Ri3S!s8'1!s8$Si3T!s8'2!s8$Ti3U!s8'3!s8$Ui3V!s8'4!s8$Vi3W!s8'5!s8$Wi3X!s8'6!s8$Xi3Y!s8'!u&%Yi3Z!s8'!u&%Zi3[!s8'!u&%[i3\!s8&9!u&%!$u8$aO4i3]2r!s:%]i3^2q!s2%^!s+$;!s+$<!s+$=!s+$!{u$3!{u%0i3_1q!s7$_!s+$@!s+$A!s+$B!s+$C!sO$9O3O6O8Q3LQ4}!'4n$<LQ<LQ1!'xs$?Q<LO1S<Mg03]JS<N!#W]%X!/:m&3^PS<OQ!#iJ$ZQ!#iEdW!#iE-UQ!#i10Q9EO3Q9FQ9GO4S<PQ9eO2S<QQ97O2O1Q2\O4Q50Q<Lf0O2S<RO!/9F'3_ZS<Sf0O1Q<OQ<PQ9mO2O3O2i3`2bs!~f$`O2eQ!#ku+Q9HQ9nO4eQ9?Q9@Q9IQ9oQ:hg03`WS<T!sN'!u`%tQ1hp+01[!#KF&M!$c3'<U!|}'hO2S<V!,+x+99!#JY1<W!%#h&!%#\-!#L9F!%#h{5M!$hN'<X!u-&8yO2S<Y!u?,8}!u?3Z!%$I$!,/<'!+BxS!#9p9xQ6WO7S<[!#:B+!+q4C!#8-$S<\!#81&!#7z&!y<$]f1O2S<^Q!+q=0!#4m$S<_f0Q3vp,1Sp!%Ad$!t$$D!|T$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\i3a!~k'!#4]$ai3b!s8'!#4]$bi3c!s8'!#4]$ci3d!s8'!#4]$di3e!s8'!#4]$ei3f!s8'!#4]$fi3g!s8'!#4]$gi3h!s8'!#4]$hi3i!s8'!#4]$ii3j!s8%20!#4=$ji3k!s8'!u&%ki3l!s8'!u&%li3m!s8'!u&%mpB212aS<`!|<&<UQ!{a~!{a[<XQ!{-'!#ymdvQ<!#yeC!,Ja%tO2!%0N-!y}s!s+$a!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$!x9+a!x97!,Kb$NQ95O1S<bO2S<c!#Y;+<b!#Y;'!#`|$!sH%!,O}1S<e!#YF/<b!#YF3<f!#YF/!sh0!sF$g!yl[MQ!$y'&<h!#5B&rO2!#5P,s!t|3i!#7,{!$|L%<j!tJ'g!tX0h!tX3!u6$!$x+&<!,KG&91!s\/9!#Co1S<m!{^/!,@#-!#7iS!#Q]PW!#LSG\Q!#P}$n!#P}J!,=^A!so&!#PH8!s_F!+Ut'0!{K$O3S<o!#Tw,!#:5D!s+$!,;X=!#J'$!,;X3<!,;X5!sQ%q!{f3!,;X56tp,1SO2Q3r!#:x%1`O!,5[$!#3y~!#3yii3n!#9F&!#;8$ni3o!s8'!#;8$oi3p!s8'!#;8$pi3q!s8'!#;8$qi3r!s8'!#;8$!,6^%S<r!#:6~!#:6o!}PB!#TnV\!#Tn/;|O3S<s!#Tn't!{}BsQ6vQ<n!}O-!+]lB1GQ29f0!{U%1gO2S<uO2S<vQ2<Q<uQ<p!#QD%!+]b&SO!,<#$!#;d~!#;doO:Q3LQ!#Mq-<MQ!#Md2!#K_&kO!%0V$!+=5+O4Q!#L:+Q!#L50!$$x%2O3S<w!#p1%!#L76o!#L70rQ:gQ74!sy'O!sJ$!sr'S<xQ<xO3!sk4rO4eS<y!sn-wQ:fQ!$$]-!%Dx+5VO1!s0,fe!$=L&!sB+1!,1s'!#Oa&!$$n,!}6~!}6~!}64!|wB;y!,>E+!+mqA<z!vO+f0!vG%1!s>${f0!v`%63O1!|$~!|$xQ2F!y$-:nO2Q:o!s80!$#+/!s?+O2S<!-'D$!sc0S<}!#]v$!sC3;FO2S<~O2Q;IQ<|Q<}!s+$~Q;J!s/$|!#~i%<|!#~iA;L!{D7!,9Y&!tm,!#~T$Q!#z5$!{4~!{4_;XQ;YQ;ZQ;[!{@U!#TeS!#9jBv!#B'/1]O1!#j\'S=0!#tQE!t2H!#h$,S=1!+q'F1GQ<]Q2<f0!/a#$=!#eN%6{Q2<f1!#d[212A!}G+!%/;%gO!+q,,!}L~!}Lj3n!s+$!v3%aO4!#a[+!#:`IhO2S=3!,{C$!#_|%!#:^;v!#_m$!#:V;w!#:V/:0Q:eQ:pQ1!$80$S=4!$5v'!s:$!$9U-!sI'5!$9U%!s6'6!$6#,=7Q:w!sA,8!#la-Q=6!#QV$=6!#l`0=9Q:{!s[,:!$6,/!s[%9Q=6!$6,0=;Q;0!s[,<!$5[+=5!$6+-==Q;3!sN,>!sN-6Q1u!sN,?Q=5!s='CQ:qQ:vQ:xQ:zQ:|Q:~Q;1Q;2Q;4Q!$9U3Q8y!t+&@!v\,8y!v\0!sI+A!v\%!s6+B!v\/CQ:w!sA,D!v\1B!v\&B!v\2EQ:{!s[,F!v\1B!v\&B!v\2GQ;0!s[,H!v4-A!v\0IQ;3!sN,J!sN-BQ8y!sN,KQ=A!s=&!v2&g!sZ&L!v2-g!v21!sI'M!v2&!s6'N!v2/O!v2$!sA'P!v21N!v2&N!v22Q!v2$!s['R!v21N!v2&N!v22S!v2$!s['T!ub-M!v20U!v2$!sN'V!sN-NQ8g!sN,WQ=M!s=&!v2&r!sZ&X!v2-r!v21!sI'Y!v2&!s6'Z!v2/[!v2$!sA'\!v21Z!v2&Z!v22]!v2$!s['^!v21Z!v2&Z!v22_!v2$!s['`!ub-Y!v20a!v2$!sN'b!sN-ZQ8r!sN,cQ=Y!s=&!v2%9!%RT%=d!v2,91!v20!sI+e!v2%!s6+f!v2/gQ:w!sA,h!v21f!v2&f!v22iQ:{!s[,j!v21f!v2&f!v22kQ;0!s[,l!ub-e!v20mQ;3!sN,n!sN-fQ9!-G~'S=oQ=e!s=&!v2%2!sZ'p!v2,2!v21!sI+q!v2%!s6+r!v2/sQ:w!sA,t!v21r!v2&r!v22uQ:{!s[,v!v21r!v2&r!v22wQ;0!s[,x!ub-q!v20yQ;3!sN,z!sN-rQ2!v2-{Q=q!s=&1C!$?&6!-4E-!sr$|Q4FQ!,z~'!-4:/cO!#_|2=}!#DH<!-,v%!s{$~Q3r!s{/!sA+!sv2>0!-,:0cO2S>1Q4>!t`1=!t`=>2Q5MQ5q!sb&3Q5s!sb0!s@&!s\34!s\$!#:|%>5Q5w!s\1u!s\86!s\$!#7|%>7Q5{!s\1y!s\88!#G8M!-#/&!t/$9Q6<!t/,;7!t#3:Q5MQ6!$@w%>;Q6E!t]0!s@&!s\3<!#`s$!s%2Q!$,J11!$C92!$AQ29OO2S>=!s:'j!s+$k!sC'MO2S>>O3S>?!sH'b!s+$c!sE$>O2!sP'LO2S>@O3S>A!sJ'!$C9'!#Vv%2S>BO3S>C!#|n%;gO2!tc:NO2S>D!s:&>>!s/'AQ!$C{&!sc&!$BG+S>E!#Jw'!$B>;!-YV%9!$A2%7O2S>FO4f9!$AO59O2f9!$AL,>G!s5/!$B>E;r!t7+8O2S>HO4f4!sZ-3!td4!tM/6O2S>I!tP1JO4O4O4S>K!#MOB!$@FZQ!$?NP<7!$7j&tO2S>LO3Q;yQ!$>z|!$:T8;O6S>M!t~J<2O3S>N!#l^/S>O!$>`Y!$>U$!$:K+>P!ts;<O6S>QO7O7S>R!$>Lv!$<;'!$>,%>S!$G,+1oO2S>T!$><A=O6S>U!$@:}Q!$@5$;{!te'1!t{+V!$@&C>O6S>W!tly!$JQ-25!$w/'S>X!t\;?O6S>Y!t\~!t\&3sO2S>Z!t_+[!t_;@O6S>\!t_~!{L,!tQ;AO6O7S>]!$Dl`!$Op$!y6%4O2S>!,u@&S>_!t$`!$E/$>V!su+`!su,T!twV!,TN09!#`y$!#oR'<7Q6_O3S>a!vT+!#6NM8mO2S>bO3S>c!wB$!$F0&!$EX&!s$'S>dO8S>e!$EeDpB013K!s+$L!s+$M!s+$Ni3s4__x!,['$si3t4__x!,[E$ti3u4__x!,[f$ui3v4__x!,\$$vp!#yf,i3w4__p!$F[$wi3x4__p!$F[$xi3y4__p!$F[$yi3z4__p!t<%zi3{4__p!t<%{!#@_S!$G7-9O2S>fQ2<f9!#Ae/S>gQ!$G'-!%~w$Q1dQ<Df:O2S>!$jX'!#{s%;Q!#{H$3Q3t!#pK&!$Fu,3O2f!-WK$>!0G#$!-w5'f9O2f>!$G,18!#=`$jO2f@!sA&?fB!$Fu,f;O2S>kfD!s:/8O2S>lfFO2S>mQ!'WY$!sN$nQ29Q<G!s3%oQ!-qR&f:!z?$Q1df;!#Dv%pO!#}a&;!ye&q!sO%!uG%!#D}0!s+GS>r!s;2!$H=A3s!s+$t!s+$u!s+$v!#~{-!s8$w!s+$!+Q2$y!s+$z!s+${f0Q3vQ4CQ4IQ4nQ4rQ29Q3u!-[X$>sQ3rf!#LS,!-{>+!#K+&!$IV&Gp!-rJ%frfvfwp+02Fp+04Vp+04Wp!&9z%4dp+054p+06I!$Iw%JS>!-?1$!#e?~!#e?I2ai3|2r!$#t$|i3}2q!s2%}!sD$q!s+$!$#V$s!s+$!u0%ui3~2r!$$d$~i402q!s2$!-:C%v!s+$w!s+$x!s+$y!s+$zi412r3!sP$1i422q!s2%!#hE${!s+$|!s+$!tL%~!t-$0i432r!sJ$43i442q!s2%!tL%!$<|$!$<p$!$<d$!s>%5i452r!sD$45i462q!s2%!$&D$!s+%!$&>$!$&2$!$>8$:!s+$]!s+$!$KIG!s2$!$KDA!|[+!#z_&{O2S>u!|g'!s<'hO2S>v!|s&w!|s'Q>v!|t&x!s4$u!|u+!#hR2:0!#hR01Q:dQ!$I65u!$I6$<`Q<aQ!$+q~!$+q~!$+qv>LO3S>y!#=]'z!sdA>y!$+qatO2S>!xz$|Q2<Q>{!$+q~!$+q~!$+qZ{!$+q;!$+R>:1!{N13Q:cg03b3S>}p!&S[WV!&S[%L!%0$'8UQ8V!s7-O!$CG'!#Lu+~Q!&SV3Q8Z!s[$:Q74!sr+!,E[&!$zI%!sg+?0!&SU'!$J6~!$J6~!$J6O>S!#F/'!$J69>~!$J-~!$J-vO4!yA'!%6Q&LO!&Yy'3!xk&jO1S?!x`$2!yI:!y@2?0Q9LQ?!yI'!sb%3!yD~!yD~!yDU>SQ6v!#Ku%!uq%4!yOC?!$PW~!$PWwO4O@S?5g03cQS?6Q!&Yz%Lg03d^p!/8S??7Q8`O4S?8!s\'!yU&!s?+9O2S?:!yDl<hQ!$OTy<jQ<kQ<lQ!$NL6!#NtM!#fj1!#f_'!#gM%MO2S?;Q;e!%&=+?<!s[&!s/9!%&F0!#f~K7Q>FO4f7!#ec,2!sI4!#fC'!sM-S?=O4!#fm-s!#fD3!s_'>I!s_1>!#f:$!$Q\Z!#V:E!$xQ$\Q>VO3S??!s-&@!#ZY1!~1@NQ6aQ??!#Aa,!#f=~!#f=%9O6S?AQ!#eZ>!#e,<:O6S?B!tzu!#gvB!vv%!%#Gb!#dD$!w7+S?CQ!#gJ$!#`Tv!#g7$!#b&'Q!#fi]?CQ!#ea~aQ!#hz'S?DQ!#e>~!#e>&1}!#ft+?EQ!#dxF!#coD!#c7D!#bbg!~X+<9O3S?F!#bp&!%&-$?G!vo$!#beH!#bL$!s}%!so+8w!so%H!#bb9!s$%!#b\X!s+$!$uG$t!#b0-!#b$$!#ax$!#ap$!#ah$!#a`$i474__p8pB0147i484__p9!s4$8!#:4S!#UM'1S!-t1$S?If2O2f1!#U3$<qQ?!/=Q$!#aV$8!#_=%2!$]x$?J!#aY32O2f9!sX-;!t/,2f4O2S?Kf4!#b94Q?K!#b:&!#b718!#b754f6O2!#b4+>k!#b40:O2S?LfDO2Q>mQ>nQ!#ad,Q1Sf:!%0d$?M!y>$Q!#ae&>qQ1dQ?M!xc%!#a\U!#aY\!#aMHpB1147!s+$8!#aY71d!'@w+?NQ4m!uO%2:!/Vp$>sQ3r!#an@!#ai+!%n'$Pp+01_p+01cp+03op+040p+049p+04=p+04Mp+05b!#ao&pB!$H,~!$H,|3!-|8$ai491ApB214!#^S4eO2S?O!yK&!#^=%!#^2$?O!yK+!#Ub33!#Ub05Q:bQ!%[}3:!|%$PQ2\Q1uQ1ufZ!$ZC%1u!s+$!#l1$u!$Z5~!$Z5~!$Z5X>yQ;yQ!#^,'!#]SE!vE$>{Q>{O3p!#]:~!#]:~!$Z'%1u!$Y|'!s1$!$Yu%6IQ2<!sC'S?Q!#5O$!s<+;FO2S?R!$YU$6IQ?Q!s+$RQ;JQ6!s8$!$YU$6I!$YUD!zH$!#[[&u!$Y@~!$Y@~!$Y@~!$Y@>!$tE41^O1O3S?!#\T&S?TO7S?U!#A>+!#Dc\y!#@rHy!%Br3!$YmK9Q<p!0;n$?VO2S?W!#<_'!$uJ$1tO2S?X!#\K$?X!$Z+7!%13&KO2S?!'23$!$Z%~!$Z%~!$Z%LQQ:4!$YvEz!$Yv@:5!$mN3aQ!$lp-:9Q:`!#9P/!'1/&p,1Gfc!#9G$!$B:$!#6%%!s?$!#9I~!#9Ix<zQ<{!'3v$!#8#~!#8#y!wH$!#8$%!s2&!#8%&<!1GF$!sE%S?Z!#8&%!s=+!#8'$[!#8'%<Q?Z!s+$[Q;JQ6<!s%$!#8'$<!#8'C!y-'!#8,$!vi$!#8-~!#8-~!#8-b!-[F-!#8P9!$DA+=1!#OWDQ1CQ7Z!$-9%1!#K`-2O2S?\Q2<f2!%NY8!-['-5\p+05`O!%@6}!s+$!#5~~!#5~M=!$3e$!#5~B:8O2S?]!#6%?9!#HA0:Q:_!#GV~!#GV~!#GV2!z_D!%dgW!${F$!%db+!{HG6z!we%f!1_#$!%Y-'!{29^O2S?^p!#7S~!#7St!&%|'!#Og$!z9%_Q<xO3O1!z44:!z41<Q:^p!&s,$!sj/;O2!%'Y7:<!se1?Q:]Q:pQ2zQ1cO2!$`],zQ!$`]/!sF%S?`!$`]%!s6'a!$`]+Q:w!sn,!$`W,?a!#C4%a!$>6/Q:{!sU,!$`Q,!sU%9Q?a!$`Q/Q;0!sU,!$_{&?`!$`K,Q;3!sH6aQ2z!sH+?`!s:&!$pPO=@Q=CQ=DQ=EQ=FQ=GQ=HQ=IQ=JQ!$mn1=LQ=OQ=PQ=QQ=RQ=SQ=TQ=UQ=VQ!$k41=XQ=[Q=\Q=]Q=^Q=_Q=`Q=aQ=bQ!$hR1=dQ=gQ=hQ=iQ=jQ=kQ=lQ=mQ=nQ!$ep1=pQ=sQ=tQ=uQ=vQ=wQ=xQ=yQ=zQ!$c61=4Q=7Q=8Q=9Q=:Q=;Q=<Q==Q=>Q!$sn1!$c`4=|Q!$b|==~Q>0Q>1Q>2Q>3Q>4Q>5Q>6Q>7Q!$`-O>9Q>:Q>;Q!$_,kPO2!$_&2>D!%y<+!$^P&>>O3S?b!#v@&@Q!$^L&!$^N9!$`$'!#vk'?bQ!%yw$!$^C5!#6l'!$[h~!$[hO>^Q7O!$[]S!$XpE!tIH6^O!%qA0!s}+>d!#inp3u!s+$!$M+/!s8$!#iz;!z6T!$L715Q2yO2Q!$L,,>i!#`y$f6!'Ii$?c!#dl$!#hZ0:O2f?!#hZ19f7O2O2fA!#Cn-=O2fC!s7&?fE!#hu%ffG!$6d&f<!#k#%G!s0$!$KR';!$KR'<!#79%!s?&<Q8!t^$df;!$KL[!s+8!$KO~!$KO5!$KD$x!$KDPyf}f~p!/W_%4Jp+04]p+04^p!'Vv&kp+05;p+06P!#hX%!%n?%pB!$KF~!$KFI4:2r6pB214:i4;2q!s2%;!sD$l!s+$!#?X$n!s+$!|_%p!sh$|!s+$!$KpA!sJ$~p!$KdE!sJ$!$JD$!$KXA!sJ$!$L&$!$KLA!sJ$!s+%!$K@~!$K@I:=O2S?d!|U%!#kk1d!$Jw<?!#B[0@Q:\!$Jw0GQ2BQ2zp+039!#Jj~!#Jjo6yQ6|Q!#HE~!#HEw!v}~!v}q!|:%!vq~!vq~<cQ<eQ<fQ!%e%\!#Rh~!#Rh[j!#BAIiQ6aQ!%`pKQ1CQ29Q7Y!$_&$?eQ29Q6!%`/4!#RO'3ZO!%DY~!%DY~!}9~!}9t!$Y$z!/Co'S?f!sVA7PQ6vQ6i!$:l,!$XrO2yO2S?gO2S?hQ2<Q?gQ7YO!$Xr0G!$Xr~!$Xr~!$XrF:=O!$XrW@!#ov3[!#ov0BQ:Zg03f7p!&vW<!0c~<!0df$O=Q!0_j,G!$c-$?i!%k:%29Q3u!#jZ$O2!$KS~!$KS~!|T%!|W6!%/y-2O2S?jf1!$He-k!$H_|6\Q>bO3S?l!$HQS!%_l'!$?l-!tWV!tI%!$>:O!/P++!%s8G3!#QE$!$<4+f0!yv$!$<'+!++i$!sF,1!z>&m!$<2$!#`v$n!#P2'2!#P2$7R!#|g2pB113K!#|m%,1GfP!#mk~!#mk~!$6g+!s+$!#Iu,?_!ut%!#Ij1_Q2y!#Ij9B!#Ij0CQ:Y!#|,-!/Hq&!/J8$36!/tZ6:!#|+~!#|+y!$cnb!#m@-!$]E;!v>'Q2:O3!$]P~!$]Pv!/OW%!&hF-78O2S?oO2S?p!%iP%:Q?p!%iI0:O2S?q!$je%?pO2S?r!#[A$!s<+!&qR/@O2S?sO2S?tO2S?u!#}n$?qQ?r!s+$uQ;J!s/$q!#}n%?q!%iJE:!$kc%?pQ?tQ!&hV^!&gi';QQ?oQ?s!&g^_!&g,-78Q4@Q!&g$M;TQ2OQ4@!&g-&!vY$vO<S?wOBOB!$$?~!$$?2QQ1OQ?sO2!&4m+!s4$?u!#_@-!&4W/?s!&4W2!&4T/?t!#7U/=!~C~!~C+!$UJ\u!#;XG!%9B%!$:\-:!%lv,!#3A>!|=$5e!&;A~!&;Av!$%0\?]!#:C$1Q2O!#FyGC!#:X0EQ:X!$J148wO2S?!'[F%Q8yfF!#:`%8yQ!#:`'8y!%}@~!%}@~!%}@Y!%>x'_O3S?yQ;yQ?!$J?R!%$j$cO2S?zQ?z!$JI~!$JI~!$JI+8y!$JI'!s1$!#:u%<YQ2<!sC'S?{!#:j$!s<+!$9D$|!%|x%YQ?{!s+$|Q;JQ<YQ<Y!%|x&Y!#:TD!z`$!+Sd&yO2S?}!$9D~!$9D~!$9Da!$IEg!{9+S?~!#LUA!$IHV!$I24cO2S@0O2S@1Q2<Q@0!$I55Q!$I$~!$I$~!$I$U8w!$:$ED!$I$AE!#X03W!#X00IQ:V!$,2M!$/~~!$/~~!$/~=!$/T~!$/T~!$/TG!%e,,!%bU~!%bUX2!~L$2!$,v<!%Rw^!s+$!$+Q~!$+QC!+Ph$!$+Q/!%NA~!%NA3Q!%Lo~!%LoR!s2$!$#q~!$#q~!$#q~!$#q@GO2S@3!$#q6@3!$#q<I!#IS0JQ:U!%Kj521!%Kj~!%Kj~!%Kj~Q6\Q@2O3S@!%;W&S@5!sdA@4!%Kj`!#5^$6O2S@7Q2<Q@6!%Kj~!%Kj~!%KjY:G!#qvXJ!#@l3T!#@l0MQ:S!#R55{O2S@8Q2\Q8~Q8~fB!#R5&~!wb$!#R5$~!'R?38~!$LN$8~!#LZ+~Q:n!#@zM;6Q;8Q;9Q;:Q;;Q;<Q;=Q;>Q;?Q!'Kv4;DQ;HQ!'Dts!#K8,!#:o5!'@<+Q!'>'D!#>p~!#>p,;{!#Ss$@9!#>h:!'1HFp!#>h=!'1$7<B!$C911cO2Q!'0;,!'-@TQ<!$>S~!}/%!#:h$!#:8q!#L%P{!#L%EL!#L%AM!#:c0OQ:R!|wN!#KoM!$TE~!$TE~!$TE~!$TE~!$TE7!#Ko~!#KoT>a!#KY~!#KY~!#KYB1c!#KY~!#KY~!#KY~!#KY~!#KY~!#KY~!#KY:KO2S@:!#KY7:!#KY<O!#7t0PQ:Q!#KY58y!#KY~!#KY~!#KYy!#e\+@;!#e\F!#KKW?zO2S@<Q2<Q?z!#KA~!#KA~!#KAZK!#KAXP!#KA2!'ww%Q<yg03gQS@=!sB%O2O6!s$Ug03h2S@>!tB/!'y2%nQ:iO3O4S@?eQ@?g03i!tU%!to'XQ<!3>u%9!'{0,!'ys'!'zH'!'zs+!sJ+!'{f&!'|;+!sA+!'};&!'}n'!'~>+!sJ+!'~{&!+#P'!+$;'!+$p'!+%B+!s\+!+&7&!+&b'!+'5'!+'b+w!s\3!+-?&Q9n!wA'O3!s$US@@f0O4Q!w0+XQ<PQ@@O4S@AeQ@Ag03jSS@BQ1KQ1=!+9S%[!3Bl&OQ1PO3O2S@CQ!3dz$G!sO9Z!sO+DQ1bO3S@E!sR<c!sR+FQ1iO3S@G!sR53hO2S@HQ1Rp!&s+%3S@I!sz<p!sz+JQ1{O3S@K!sR<~!sR+LQ24O3S@M!sR;26!sR+NQ27O3S@OQ5VO2S@PO2S@QO2S@RO2S@SO2S@TO2p+05RQ@BQ@EQ@Tp+05Q!s4$GQ@Sp+05P!s4$IQ@!uN$O!s4$KQ@!+JP%@BQ@MQ@Pp+05M!s4$OQ5Vp+05LQ1P!%ez$!s$'!u&,@CQ1RQ!'P%'[!'P%eX!'P%-V!'P%?@UQ9eO2O!0Kv,=Q@D!ta&@UQ9l!sD4F!sD-j!sD4H!sD-KQ:6O1S@V!sL4J!sL-fQ9{!+-M$@W!sO4L!sO0:G!sO&X!sO4N!sO,:F!sD&5VO2!s$/S@YeQ@Yeg03jnQ@U!zl&WQ3!2Wf$3l<S@ZO2S@[!,L5%@ZQ1OQ9eO4Q3WQ!s=0ZQ9l!s=6cQ9j!s=6lQ@V!s=6pQ@W!s=6~Q@X!s=526Q:FO4Q3[Q@[!#3Y2S@\O3S@]eQ@]Q@!+Ge$r!%:w$!2b94!s%~!s%Q!1OXHS@^!sKE!s$AS@_O1S@`O2S@a!$'o$!#}y+WO2S@bQ2<Q1WQ!sJ%cO2S@d!sM&4f!vg$!}0&8!sU$eO2S@!3bn&4FQ2<!}C,!si%gO2S@h!t80!}V%YO1O2S@iQ!''?'Y!%~9$@^O1S@jO2S@kO2S@l!sc/p+05!tH$m!10l$5WQ!sQ%nO2S@!3b>&!%@[+1!2gu41!s/-!s%~!s%=_!woE!s$cS@pO2S@qO2S@r!#8=%sO2S@tO2S@uO2S@vO2S@wO2Q@BQ3rQ@!$`]~!$`]p<\Q!'Y]1L!$Q`~!$Q`t!$di~!$dipp!'_vrWQ?TO7S@x!#h'I\!&/&+!#3V$!#N++zO!'MGH!'`S&f1Q?!{o$!'1?%!sv%|!#YM22Bf0!'LV+!yq~!yqzO4Q@BQ@dQ@w!s/$bQ@c!z,~!z,s!#^r>!%8#2!+4#&>B!&-R-!%6n+S@}!$c-1!s+6sf6Q>IO4f3!&-+=6!&-++6!sM,!&-%%!$ct+@~!{~[!{k?!&eq-6\Q<7O3SA!#d#&!&'>:8O6SA1O7SA2!#e`C!&#j9DQ?AO7SA3!sg[EQ?BO7SA4!sgZ!$@RE<6!u~'>MO7SA5!t9D!$QFE!&$?$7O2SA!t,'SA!&$=C!+%>-!$B[EF!#i0'!%}yl!#hq7!#hVA!%9\&5FO2f6O2SA8!#BL'!s6%9f8O2SA:Q1GQA9f:O2SA;!s3&<O2SA<!%9e%!sT$=Q!%9h$!s3$>!#E3&Sf6!%{V$A?!%9IK!#i^G!#iL6!%8_2!%8T'!%yx+S!%8I+2!1Ia$op+048p+04<p+04Lp+05a!%85%@p!#?D~!#?D~!#?D~!#?D~!#?DZ!#f/F!%p$&O7SA@!}jI?FQ6vQ!#?c'!#?`T29f0Q!-w9$SAAQ2<Q1Sf1!{y&BQ@`!$qB4!#?o$m!z_'4P!#?p~!#?p}fQ@vQ@BQ4fQ@e!#K'~!#K'w4h!&X<'!-{o$p!~i~!~i~!~i~!~i~!~i~Q6!+w@&4gO2SAC!#qM,!#KaL8]!~qa4!/Eh%<f1Q8W!~c:4f!zB~!zB~!zB&!~f&hQ@u!~f$FQ@g!~f~!~fzI!#?-'p!-o>$p!~g~!~g~!~g~!~g~!~g}!$J0&!+Kw$!#>]/!~g+!#VjV!%0{&4GO2!#>8%Q!#Vl94F!yr~!yr~!yr'!~?&lQ@t!s/$iQ@k!~?~!~?y!#hU&66O!1rC%!s5+p+05h!~O~!~O~!~O~!~O~!~Ob!'lm0!#b>Kj!&V`'!~LISAD!~O/=!#=_'@j!#=_6SAE!+/t$!#oi&66!&ug$!y}~!y}~!y}&!~Z&oQ@s!s/$mQ@n!~Z~!~Z{p+064!2WZ$+064p+05g!~P~!~P~!~P~!~PjQADQ!{r,!w6$!w=~!w=~!w=%!{h&rQ5VQ@BQ6<Q@q!wQ~!wQq!28$05aO!%\>~!%\>s!%\2~!%\2~!%\24!#;%9j!#:eUp!#:eKQ1CQ?e!#:R%pO!%bB9[!y&~!y&xO4!$8x8!#iK%g03mJSAF!$8z%\!$8zeY!$8z-W!$8z?AGQ9cO2SAH!%}<$AHQ@!4C_$!$/I-AFQAGQ9dO2SAI!sO&I!sO>sO2SAJ!sO&JQ8W!sO;tO2SAK!sO&K!sx>uO2SA!'0S%AL!#AS$!sO7:6O2SAM!sO&M!sO>7O2SA!'zo%AN!zf%2!$9T4AOeQAOeg03nTQAG!$9O%4sQ1CO2SAPQ3Z!%IG%9cQ@`O4SAQQ3WQ!s@0d!s@&R!s@4sQ8WO4SAS!s@4t!sZ&T!s@4uQ@jO4SAU!s@3:6!s@&V!s@47Q@pO4SAWQ3[QAPO1SAX!$9b1AYO2SAZeQAZQ1PQ5VeQ5Veg03oc!zZ&]!zZfZ!zZ/X!zZ?QAXO2SA[eQA[Q@Bg0412SA\!$G]%\!tb&^!tbf[!tb/Y!|>A]Q3Zg042@SA^Q3eQ:2Q3!w:$_O4SA`Q1GQ!tr-!sU$Q!sP%9y!,R;%9|O3SAa!s^&bO4SAc!s^?~!sP&dO4SAe!sP?}!sP&fO4SAg!sP>:>!sP&hO4SAi!sP?A!sP&!s'$k!sP?H!sP&lO4SAm!sP?N!sP&nO4SAo!vRBhQ1gQ1NQ8zO1SApO3SAqQ6mO4SArO4SAs!sfD20!,Oo$At!s^&uO4SAv!tFEcQ1N!5'G$AwO3SAx!sf&yO4SAz!$:#$A{O2SA|O2SA}O2SA~O2SB0O2SB1O2SB2O2SB3O2SB4!$:;$!%R]%x!%cH&Q1W!&p+$2D!%jnm!$/@~!$/@D!$-g,!$,ZD!$+@D!$'yD!$'ZD!$&iD!$&1sH!$&1~!$&1LA8QA:QA;QA<QA=Q!$%;+dQA?!&w%%!$%9~!$%9Z41p+04:p+04>p+04Np+05c!$%9~!$%9~!$%9~!$%9'!}v/!~B<!#^<w!$$HKGQ!2=MN!#i>/A!,2B%QAB!#60+!$$5BR!#Tn~!#Tny!%Pv,Q<OQA]!'%}$B5!}d&!u}&B5!u},O2eg043LSB6QA]Q:2O2eQ3ep-0Q8b!#:s%A_O3g044WSB7!#;<-8^!sG-SB8O4Q!sl%B8O2n01!2vH$20101eQA`eQ@BQAcQB4!#:m+!,_0$!td$99!$q`$!#:m~!#:mu!#6'%!%~N9!$An%!$BV6?j!+0h-SB9!+0w/!s2-O!'H[D!$=zYaQ;}!$Av'!$>na!&|l1!5GV&O3SB:!t24xO8SB;O!+0ED!#j:8<1Q6d!sv-<?!#;iN!%5X-!|='f1!+ja$B<O2SB=Q5OQ?!3I-%SB!0$O%Q1GQ?\f3O2!s],!';b&!#;6>!#3`$vp,1SQ99fKp+04NO!3%a$!#3d~!#3dog045aSB?Q1h!#:2~!#:2~!#:2K!$TDJ<s!#:2\@{Q29QB<!#:&=!$T&'NO3SB!#@G~!#@GuO2!#:-8kO2SBA!'E$&!#:-%A!#8H+O2e!#9;%Aa!#:%6bO3Q!#9|:bO3SBB!#9|+B!#9|5c!#9|$eQB3Q@BQ<YQ!&9f&S!&/9$2DO2SBC!#ym~!#ym~!#ymK!,=a,?~!#xwIB!#xw&<^Q@1!#xi5BE!$bn/!zw$!/?g$!zw~!zwqSBG!#57~!#57~!#57s!&=,$!2_c+BH!#5:U?m!|b&I!yG5Q!#5,~!#5,w!#5'7hO2SBJ!%r7$BKO2SB!4Sl&BJ!#3\-M!#54+9~!#546d!#54=dO3SBN!#54+N!#545e!#54$gQB!#[y,1z!#[y+y!#H2~!#H2m!$$f%XQ<Z!#WI;!#HA8!#H''!,lI-!$c~7qf5Q;r!,lg0!,n@'!#I0&5Q;t!#q2$SBO!#HV|!%UT'>L!+J?,!}Z&!#GP]>XQ!,cnG!sd:[QA1!sd\<1Q?A!sdEA!#I>2O8O8SBPO!%X3`!#^+-!yX;!#I=-!5$k$!#Ib-<Af6!&'L%Af8!s0+:O!&s]&5O2Q<I!#^5:SBQ!#^>J!#^80!#^2/!#^/:Q1yf2!#]~6O=p!#6P~!#6PsQB?Q1u!#<a~!#<a~!#<as>y!#Jrb!'O4%!#<[~!#<[~!#<[-!#Jb9{O2SBR!#Jb1R!#Jb69}!#<T6f!#<T=fO3SBS!#<T+S!#<T5g!#<T$iQB1!#<T,d!'8/&xO2SBT!tm$SBU!tp,T!#<j~!#<jg5M!u7'!uK&2zO2SB!,di,BT!#X:0!#r@=Q!#=EA!#<=~!#<=$A6Q7O!#<=A!#9^~!#9^'7S!#9O+!#8d~GQBTf4p+04;p+04?p+04Op+05d!#8d~!#8dt!&8\$!#8j$2z!#8j~!#8jn!#8gX!3-OJ7PQ!3-6R!3,y$7R!#8^3!$@w+_O2SB!xN$!#8e~!#8e~!#8e':=O2SBX!#8e1X!#8e6:>!#8e6h!#8e=hO3SBY!#8e+Y!#8e5i!#8e$kQB0Q@BQBVQ29Q?i!#o7~!#o7sQ7QQ!3;#,5c!$G/~!$G/~!$G/~!#33~!#33K!#Z&D!~a&!#Yn0Q!~L~!~Ly!~J88O2SBZ!&n,%!~J'Z!#Yb+!~J-A!~J7j!~J>jO3SB[!~J,[!~J6k!~J%mQA~!#D1+23!tZ+22!#zk~!#zk{!#@J/!#zqW3Q;q!%>C13!#zi~!#zi+!#Y9'@2!#Y9r!%>Z95O6SB\!#Xn^!t#:6O6!#z|3!#E}R2!,oI3!#XB1!4L-$SB]O2SB^!#XH/!sJ$f3O2SB_!+7g$GQB_f6O!#{@,3!#{@8!#FX;2!,op+3v!$y=/,1SQ22f@!#Wt'NO!3}k$!#Wj~!#Wjs21!#Wj~!#Wj~!#Wjs@4!#{^c]!#Wj~!#Wj~!#WjI:GO2SB`!#F'1`!#F'7H!#:_6l!#:_=lO3SBa!#:_+a!#:_5m!#:_$oQA}!#:_+!&C=$!tZ$8}!#:_~!#:_~!#Vy~!#VyE@9!#Vn~!#VnH!x<%?n!#iG-!#Vv~GQ8}!#h\~!#h\~!#h\48y!#~?~!#~?~!#~?t!#h\c!&n[%!#7p~!#7p~!#7pEKO2SBb!#7p1b!#7p7N!#7p6n!#7p=nO3SBc!#7p+c!#7p5o!#7p$sQA|Q!%wQ$<VQ!$4C+Ap!tV+!u4&1g!s;$SBdQ!4Js%47>SBe!tQ+1i!&KW$6mO3SBf!#8O~!#8O/!#S[~!#S[=!&xSg!-0y+Bg!sVB!%;p&!$tV$!wQ%h!%;{$!&xiWB=!x]%f1!x[/!#`~3!$6P%2SB!{O$!#7:~!#7:q@BQBdQBf!#_'~!#_'o!zB4!'C<N;|Q6aQBh!#?,'!xt9QBd!'C1~!'C1vg048>SBj!#3o+hQ2\!$A`~!$A`~!$A`VBg!$A`Jk!t=&<^QB=!#<+4SBlQ!$AP~!$APv!#B4~!#B4~!#B4s!&}s%s!&f%$Bm!#BBUSBn!#BE/1dQB!+#k$SBo!#BP9SBp!#BS~!#BSwQ8Ug049SSBq!,,-'!0g=$!5Hk+!ul%r!,4:+BqQ4MQ29g049mSBs!,4?6!/3Q+!#9L~!#9L~!#9LP!,cl%!0g&CBr!#9L~!#9LvSBtO4SBuQ!0f:'1hQ!0e},1dQ1hQ:lO2SBvO2O2p+01of1g04:OSBw!s[-cQ1<f1O2SBxO2SByQ2<QBxQBvO2SBz!#d6%!s<'!s~%!z;%{O2O2SB|Q;IQByQBz!sM4!'S/,cO1SB}O2SB~O2Q;KQByO1!'BP@BxQBx!&vZ%!tj$C0QBvQB~!'V19d!'V1Ed!sS&!/=s41d!/=s9C1!uB$h!+gM&hO2SC2Q:lQB}Q;UOBSC3O<O6f0O4QB|!|h~!|hq!#[l8!'jRE!&,\VsQ!'jDL<7Q6vQBm!#J4'!#Kp`\!tIT!&^d,SC4!#]QH!zC'!|e$<u!'j@$<f1Q1dQ<!-#i%C!/q2+9f1f2!sI%2Q<q!|X$C6!#]C4f0!}W&OO2p,1SfMO3SC!4l>$!#4[~!#4[oi4<3Hx!&iI$<!|l&!0s%%O8!%B@2Q!$UW$1gO2SC!/+M+BJ!#U'2!#Tx&Q!#Ts-RQC8O1g04;6SC9Q1SQAp!-Cc%!#U2%!#WB%!#Vz/AqO4!#WJ4r!#WJ=rO3SC:!#WJ'C:!#WJ5s!#WJ$vQA{!#WJ%5mQB!+Ak&9!%5?%2SC;!u?527!#W4,C<!#W4~!#W4~!#W4~!#W43!'6P+C=QBH!#VLO^QBI!#Dm0Q!#V0~!#V0zC;QC!#Cb~!#Cb~!#CbQ@2Q6aQ>b!#CbBC;!#Cb~!#CbvQ!#V',21!#V'~!#V'~!#V'YC=!#OrIC>!#V',^!#O_5C?!#V'~!#V'~!#V'~!#V'~!#V'r@4!#V'$C@!#V'VCA!#V'3]!#Bf%B!#V':CC!#V'~!#V'x!#Ok-21!#Ok121!#Ok$CD!#Ok,Q!#Of'21!#Mp%E!#Nw%CDO2SCF!#@2$!s<+!so%!vZ%G!#F&$HQ;IQCEQCF!sM3B}O2SCI!#OL$CE!#OLHC0QCDQCI!#OA_C1Q2!s%$!-iX%1O2SCJ!#Nh/K!#Nh'CH!#Nh~!#Nh~!#Nh~!$45%!#MEOC@!#Nh4!#MMW@6!#MM/@!-cQ$SC!1WK$!#M56Q!#Ly~!#Lyvp!#LrN20O2SCMO2QBM!}H&;!#Lb8MO1Q!#L]$8m!s]$!#L]@t!#L]6u!#L]=uO3SC!$|5+C!$|56v!#L]$z!%ty%!'w-%!#}%+w!#}%3c!s;$SCO!uK88yO1SCP!+#X$!#Lv$Q!#Lv~!#Lv~!#Lvl!'v+B!#|W2!w#$R!#|W]@1!#|W+w!#|W7!#M@~!#M@|OQCQ!#M@~!#M@~!#M@P6_Q6aQCR!#M@CO!#M@~!#M@~05\Q8yQ2OQ!%9>~!%9>~!%9>u!,e~%yQ7WO3SCS!#GjWT!#Gj2@0!+@%$CU!#Gj;V!#vo~!#vozQ!#vj-O!#vj0!ug%W!#vj4Q!#ve9OQ4@Q?v!#ve~!#ve~!#veX7W!#3gCW!#ve~!#vewCXO4!#Mu+8y!#Mu18y!+MN$CY!#Mu78y!#Mu%Z!#Mu&YO2SC[!#CS%Z!#MN+8y!y|&\!#Mu$]Q;IQCZQC[!sM3!#La,4@O1SC^O2SC_!#N,%Z!#N,LYQC_!#N,b!+:s$?}Q78QC^Q?wOBSC`!#Mz+]!#Mz~!#Mz~!#Mz~!$J?%!#MzPS!#Mzi?z!#Mz/?z!z6&a!#Mz~!#Mz~!#MzU!%JG-!#K]1!#KR9BK!#Mw'Aw!,3}$!#Mw?x!#Mw6y!#Mw=yO3SCb!#Mw+b!#Mw5ze!&9Q3!s$'g04;V!t$/!&4g$!t'$O2SCcQA_Q3WQCcQAb!s/'d!s/'f!s/'h!s/'j!s/'l!s/'n!s/'r!s/'u!s/'yQ3[QCc!'S$:SCdO4SCeeQCeQ9?Q3XQ3XQ@ZQ1CO2SCfQ4sO2SCgQCgQ3XQ!s7$p-0f0!sM+p-0f1g04<eSCh!0gs&ZQ1=Q4s!'Yd+!&3$$d!&3$ea!&3$-_!&3$>f1O2!0F}$f!0E@$4=1si4>1kn200113H!5hm$14=14>i4?1a!s?%4?!s?&3H13JpB014?SCiQ3Z!uw%Q3Z!ur%Q9eQ97O4Q2\O4SC!w_%g!sN7kQ1aO!-K8'O4SCk!sS=hQ1g!s{+!xS%gQ!s/+!sW6{!t+4m!sS=eQ:4!t++n!tT@t!sN+o!sN<:=!tK4p!sS=8Q2yO4Q2OO4SCq!ts?8w!tK+r!sv=G!tK4s!uH?20!s{+t!tK@{!sN+u!tK=K!tK4v!vm@c!up+w!}L$gO1SCxO3SCyO3SCzO3SC{O3SC|O3SC}O3SC~O3SD0O3SD1O3SD2O3SD3O3SD4O3SD5O3SD6O3SD7g04>0SD8!}8&!-%~$Q!0Z$$:lp,3FRf!#eQ%:lO2SD9QBt!#>?~!#>?~!#>?K!08PaA0Q!-5j497O!wM$:!#>`G!sc%D:Q6_!-s&-A0!'<\$D;!#[<K!#>n/!'5`$1O2SD<!#`@&S!$3}$SD=Q!&'`%7O2SD>!$0u'D>!'xQ$1dQD=!sQ%?O!+wR<!&2]%!&2D$3SD!$cd~!$cdv:Q!#:/C_!#:/e\!#:/-Z!&F1?DA!&,U$DB!02H-O2SDCeQ!s&'9?QCgQCiQCkQD6Q!~1+1dQ5j!%MZ$D!$@{$SQ5|Q5jO2!-]J,DEQ9:!#RV'4M!#4L'1SDFp,4FRsd!~f&DFO2SDG!#Re~!#Re~!#ReV!-]xD!$ND-!vs'!#Rw~!#RwwDH!0f:$!6IH%DI!0j/,xQ2:O3SDJO1SDK!s<%!sQ%!,el$x!yh%2F!sf-L!/GA,DM!0fP$!sB'NQ5\!#p&+D!&Uo%DL!sE$!#3b&SDO!0fX$!s\'PQ2<!tZ&2SDQ!sg$!s7$!sg%9QDL!/GN0DR!0fc$!sg'SQDJ!uI&5j!/GO-DT!0fc$!sO'U!sO,DLp,1S!sP,V!|_$C!t{$CQ!0mX%xO2Q!v6'Q!0m?+xQ99O!0m4'!t$$W!,hp0!sc'!v,0W!v,&W!v,0Q!0ln%!t:$!us/W!us&W!,hp3!sU+!uC'99!,hp1!sH4DW!0lJ,Q99!s:'!ua$!6KC&DX!ud,5y!xs-|!ud%!sN+Y!xr/ZQ:w!sA,[!uj1Y!uj&Y!xq2\Q:{!s[,]!up1Y!up&Y!xe2^Q;0!s[,_!xd-|!xd0`Q;3!sN,a!u|-YQ5!/Ye+DbQ5|!s=&1!+GyN!#5{$!#5oS!#5KD!&JK;1!'W=4a!s/'l!,g8&;!,hH3BO3SDc!/Fl'!/GS:i!'X92!0e/+!/I?'lO3SDd!sq5!#7-$O3SDeO3SDf!#78'!%sY5!%AX/!-^`'F!-^`-!-_vI?=!s[1!%ts,!sQ'3!tJ1s!s~0!sn+>!sn3O4SDg!#\:C!%/fYvQ!&=D'SDh!#y8CA!sxB!'V@$fO2SDi!t'2jO7O8SDk!t2,!u@P!,|hVB:!,|h1SDl!#ogH!'\c%Z!uK,8oO2SDmQ<2O3Q>S!+fX$!%FA%~!t;&>VO3QDiO3SD!$Tu'8SDo!uiZ!wVE!xMD!-\4'1Q8o!#B`$p!#J7GDp!x,0!u?%q!u?[l!#s}NDmQ;|!v~8<7O3QDpO3SDr!#t;,!v{~!v{H8pO2SD!%#v'DtQ?B!th_!vLJDm!vA66\O3QDsO3SDu!vA6!$^~V>!#O~+<7!0bF$Dv!#PlNv!|>%!sl,>!s/'!|t$>V!u+%>SO3!,4q,SDwO8O8SDxO!-`Wx!#:x=5\!-_6%<f7!#>e1yQDJ!0bd+D!-0u%Q1SQ<F!#Hb+!#@8'f4!0a`$!#=y+{!#?u%>lQ2<f8!t,2|Q!sy,df7!0c_/xf5O2SD}f9O2SD~!#Ar'!sv&ff=!#Bq'!sk'f9!sc,6O2SE0f:!#DF,!#TI%df6!#Nx$E1!tD&!s3$!%5u+E2!uQ1!sN$Q>j!s<,O!,v23SE3!s5/!s+2!#Tz'pB!-_eJf0Q2<fU!#Az$E4!#CV$fGO2SE5fGfNfUp,1SfHfOfVfLfMfSfTfZf[O?SE!6Pe$Di4@!6OW$!+J?$4@i4A!s7&!+LH$Ai4B!s7&!/={$Bi4C!s7&!+L@$Ci4D!s7&!/?Y$Di4!6Ug&!+L8$!2Y}$!2Z'R!#n9$!+ML~!+MLi!#W_@DA!0<H8O2SE7eQ!s&'!#VD+lQD5!#VD'!#X2$t!%,~%!#aO%sQ!#aD~!#aDw!$0h>!%\J9!0CvA!%$C$!+LrR<vQ29QC5!+Lh~!+Lh~!+Lh0!z5BhO2SE8!0/u-O2SE9eQ!s&&SE:!z614Q!s80mQD3!#]f+DDQDEQ1z!#]C'!#]6+DGQDHQDIQDMQDNQDOQDPQDRQDSQDTQDUQ!#Ti5!6nl$!#Ti,!00S'xQ1yO!00H'xO2SE;!#Ti1!sc&!#Q}-E;!#Q}$E;!#97/!00?&!#Ti2!sU%9QE;!#Ti4u!#TG11y!#Ti2!sH3E;!000,Q1y!s:'CQDXQDZQD[QD\QD]QD^QD_QD`QDaQ!#R:~!#R:t!#PE,!#N;D!#LCD!#IzD!#H'~!#H'0!/o4&!#Gj6!#BK~!#BK:DyQD{Q!#A04tO2Q!#@t,!#?5rQ!#>S&pB214@!s+$!-sb$B!s+$C!s+$!sD%!#=i~!#=i~!#=ik{!#=i9<eQ!s&'!#6G+nQD2Q!#x:2!-v=$!#x:'!#x/~!#x/~!#x/~!#x/H:4O2O3SE=!#NAME=!#x/'!#wyZ!#wo'!#wf':!xp$!#wf+E!#wf%!#w\:Q!#wI~!#wI~!#wI5DB!-mM-O2SE?eQ!s&'!{p,oQD1!#F[4u!#F[~!#F[~!#F[Z!/]`B!zc%>y!zc+!#FfR>!4FS%Q>{!,-H%!#Fn~!#Fn~!#FnFE8!-eb-O2SE@eQ!s&'!z;,pQD0!#}6/6!&q=$Q!#}3$6FQ6A!#}3-QBU!#Fk2g!#Fk&!1^j&!#FB-!s8%!#FC&!sr$9=!#F8/!sZ,!#F9-9!7;t%9=!#F92!t2-!#F:,!sV%9Q9=!#F:2!sV-!#Eq&6A!#F;0!sI69=p!1^K,!v4$C!t[$C!-``&!#Hx/!-``+xQBTO!-`U'xO2SEA!-`U4!#Hx3A!#Hx%A!#Hx3!t:+!#Hx-A!#Hx%A!-`U7!u@0BT!-`U5!#Hx0A!-`U-BT!s:&!ua%!7;h%!ua,6C!x>-F!ua%!7<5&EB!ua1!sc'!ua0!0QA%EB!ua4!t:+!ua/!0Q;%EB!ua4!sU+!xF+F!ua2!sH4EBQ6C!xD,F!s:&!#K1~!#K1h!#?C%!1[}%BTSEC!#v53@!-_W+!#u_'aQDc!#uO&!#v7'f!+OA&>!#w<2Dd!#w<+!-`&+!#v4%!#w%'!tJ+>@!#w%3!#vx'aO3Q>B!tJ=?!sj4!/XV$\!-b%4?;O3!t]9!#wm&!/XMM!0>g&>H!0?x19!#wg=4!s['J!s[1!1[c:!t:+>G!t$2!#x-'r!0An1>F!sN0!t52O!&;jZ!,DXK!#ra$mO2SED!#mJ26_!09j,!5sv$3!s8'|O2SEE!#kZ+!#pz|>MQ!#xo$!#Rc~!#w~1ED!-du$!#ws&!#wZ,!#T[~!#T[MED!-h2'!#uG~!#uG&Dt!/ZC$!wK~!wK$!zC%!#tN7!t>:!st@E!-5K1!#Wq&wO8!s$1!#Wyh!,@%7!#8,C!,?Q&f4!#<Q&cf9O2f5!#<D,!#s|$;!07Q%!#</-!#sm-?c!#qB0D}!#r1/!#<~$?LQ2<f:!sl;df8!-k'$1dQE0f;!sf4>kf@!#sS4:!#>]'f7!/U#%!#a;'!sG$;Q2!7i|'Q;AQ1df!31x%EF!#P6+!#u~1!sN$Q1Sf:!&vs$!#sY<!s+J!#[SM!,C-6f0QE4QE5fA!#s\$f@p,1G!#s^%F!#s`-p+05kO!#Y;$!#\5~!#\5~!#\5~!#\52!-P[7O2SEGeQ!s&'!#L-+qQC~!#SC-!-fc%Q2OQ78p,3FRg!$Ia%78O2SEHQCX!#SN~!#SN~!#SNH!-X<CXQ6a!-X<S?h!}O&?g!6nW$!-X0~!-X0~!-X0/!zHB8O2!-7}-O2SEIeQ!s&'!zC,rQC}!#cR4x!#cR~!#cR~!#cR~!#cRF!'hy'!#A5F?H!#c<u8wO2SEJ!#:++J!#c<~!#c<~!#c<W!-/a,O2SEKeQ!s&'!{Z,sQC|!#{O223!#{Oh!7vf%!#YU,!0tn'xQ22O!0tc'xO2SEL!#YU11!#Vr5!$TA%EL!#YU41!#Vr5!$T/%EL!#YU41!#VP122!#YU2!sH3EL!0tK,Q22!s:&!#{O~!#{O~!#{O~!#{O~!#{OY!-0-&!#{O~!#{Oe20O!#{O~!#{O~!#{O~!#{O~!#{O;!,|}7O2SEMeQ!s&'!#6G+tQC{!#r]3!%j5$!#r]~!#r]~!#r]V!-+SB!%dR$!#rRR@7Q29QCL!#rJ~!#rJ~!#rJK!%Xb$!#=I'NeQ!s&'!z$,uQCz!#E}3!-'N$!$&Q~!$&Q~!$&Q~!$&QQ8{!$&Q$O!$&QNO!#F;v{O2SEP!#F;+P!#F;~!#F;~!#F;X{!{p0QeQ!s&'!{p,vQCy!#F;28~!#F;h!2&?%!#F;+!1H[+xQ8}O!1HP'xO2SER!#F;0!sc'!#F;/R!#F;%R!#F;3!t:+!#F;-!8;/%ER!#F;3!sU+!#Eq&8}!#F;1!sH4ER!1H8,Q8}!s:&!#F;~!#F;~!#F;6!#u&1!$mx7!#vC5eQ>B!#t8+De!#t1,!#G&~!#G&~!#G&:6_!$CS~!$CSlc!#G&~!#G&~!#G&~!#G&~!#G&=K!#G&9SeQ!s&'!#76+wQCx!#G&3!%cw$!#fD%sQ!#f9~!#f9~!#f9M!-$2B!%cj$!#G&S<Q29QCa!$:N~!$:N~!$:NLc!#f%/TeQ!s&'@=!z$%!-#3Bg04?ASEU!#>W&A!%Eb%CjQD7O3SEVO3SEWeQEWQ6lQ4}!%EW$EXQEVO2Q1KQEXg04@MSEYQ2Jg04AZQAXQ3[!%OR%@Z!tq$3WQ@Z!3$C&!%9P$EZQ3[Q@ZO1!-#b$1CQ3!%<9'N!,jC02!,jC3!s5$8v!,hB<!sp:!,k512!s83!:MH$!s$?!tq=1!t372Q8q!suA[!{d$!$1`'3[g04BcO1O5SE[!vO$!s%4:7O1SE\!sn/SE]Q6mQ3WQ3e!s/g[Q3e!%UW4SE^!uv$?!x#$Q50!xE$m!$5?$!s<2!1}#'E_!sD6v!sZ1!sJ8z!s~7:8!s`?!sn7:D!t:E:L!sJ5[!s4'!%XW:O3SE`g04CnSEaQ3PQ@\QAYQ4NQ!%DMa]!%DM-[!%DM1O2QCdO5O7Q!}T%bdQEbg04E@p,2fxQ2JQE[QE]QE^QE`!tb&Cdp+05a!td`^!td/\!td2SEcQ9E!%F4$Q3!3N2&_Q3Rg04FQQ9iQ3SO1SEdQ!~k,L!~y+EZ!s='e!sF-N!#3A/O!s40Y!s40Z!s40[!s4,j!s=,9!t=,9i!}w$1Q8k!|K%eO1SEf!sD,2:!sw/9!tI,:D!s/'L!sF-R!sT0S!s40T!s4,fQ9vQ@VO2SEg!sH-V!sV0W!s4,l!s/&@X!sF-!ua,@W!tZ'F!sF-]!st0^!s40_!s40`!s40a!s40bO1!#7F+!s$aQ3Wg04G`SEhg04HlSEi!+eu%2OQEf!-&3$EhQ!s=%2!3Ww$!343&!sB0!3=_$Eg!-&O$Eh!tj'SEjQE\Q!+pD$!+qw'!+qf'!+qU'!+qD'!+q3'!+pz'AWQ!+q'12L!#83%@_!y:%k!t\%!sJ0!{'&!sB8M!s=9N!s=9O!s=9Y!s=9Z!s=9[!s=9\!s=89L!s=9!u-99!u-99!u-99P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9!wM99!wM99!wM99!wM:]!s=9^!s=9_!s=9`!s=9a!s=9b!s=%!+y;2!s$c!t6$^Q:2!s/&Aa!s/&9~!s/'}!sJ'>!s/'A!s/'H!s/'N!se'q!s/'t!s/'xQ3[QA^!~W,l!tR7!%p8$A^O2SEmQ!+ru$!t#%9~!v+%!s=0H!s=9A!s=9>!s=92!s=89}!s=&[QEm!#6I0QEl!tz&CgQ@ZO2SEnQ3Z!s4%QCv!#5Z1!sB/uQ:L!s=6s!sY>rQ:D!s=6q!sY>p!sB>oQ:8!s=6nQ9z!s=6m!sp>lQ9v!s=6k!sY>jQ9m!vr&n!#:==9SEoQ@@!#LJ%6lQ3Xg04J8SEpQ4}!-I9$2SEqQ3ZQ!s9,Q!s[$O4SEr!#LP%qg04KG!#B6+6m!#B9%!#C{4Ec!#B|%SEsQ!-JE&8QErO3dQ6ng04LNSEtQ16f0O1Q16f!5_Q&KQ16f2O1f!76l%!#c5$cf3f2O2!s/%!2Fg$E!/N2%!sI,!/^|$!s/$0O2!sc&6f3O1!sA$!#[[%SEvQEu!sB&4O1!t$$!sB&g04Ll!4eO%3f0n20!%zI&12!s-%0i4F2b2pB014Fi4G2b1!s2$!%||$JSEwQ!uM4EvpB114F!s+$!4em$JSExf0Q1<Q3QQ1RQ3PO1SE!/A<&3P!w8%!uM$!sK%!uO$Q1<QEyO2O3d!2TV%9f6f5!;5w$Q71QEXQEV!s+$!#R$&!%f%$b!%f%e!#Ai%!#Ft$]!%f%?Ez!-wi'6f1QEY!yJ7sO7f0O6O!4uz,1Gg04MPSE{QEzg04N[QEoO1SE!:@c'3!&u1&3ff0g04Oeg04Q3Q@\g04RAO2QE!:<o$3jO3SE}!vd$=Q1L!63W%E~!-M_%!7dv5!tM%SJSF0!&#W%`QEzQEoO4!3f+:!7gu%5!7gu&!s@%f0Q!-H~$!u;$TT!u;%F1O2O1g04U\SF2QEz!s_$g04Vi!sG&3O3!sn$O!96o%!v_$!4g~/1GQE{!xB&c!xBf`!xB/^!xB@F4Q!wM0!vz+!vq+e!vq8Q!vl+aQF4!vl@!6D4%5a!vl9F4Q!vb%QF2QF4!sy&!vS9Q!3kCW!7`T%5!7`T$SF!3kF0W!8Rh0WQ1VO4Q3\O3SF6!uw%!3kbTV!3kb3!7`s+5!7`s$5!'Ua%!3kb0!6>iAVf1O8SF!8SS$!3l/1!7a@?5h!|7$F8!x81O!,>I'!w#$!4gJ9!z`1e!z`fb!z`/`!z`A9!z`Cg!z`BcQF9!z`@e!y7&c!z`:9!z`/9!sy&!z`3!vB0f!vBfc!vB/a!vBA:QE|f1!vB51L!#<G$Q!xg3!v?0dQF:!v?5F!v$,1!v$':!v$/:!sb&!v$1!}ZY!7`4%5!7`4$SF;!}Z/!}>%i!}>h!7`7+5!7`7$5!7`77!|q9!7`7?5l!|q%<!|qV!yO+h!yOfe!yO/c!,E[?E|!;MT%!yL3!&hh$!uN%k!|nBg!u2&i!u2ff!u2/d!{[A=!~3@i!yh&g!~314!{1'=!{1/=!sP%!{13!v657!|\%<!v,>h!v,&j!v,fg!v,/e!v,A>!}y6;!un+5!un'>!un/>!u#%!un0!}wY!7ac%5!7ac$SF?!}w5m!}wh!7af+5!7af$5i!}wM!7af?6!7afZ!y:29!|J-n!|JBk!yC&m!yCfj!yC/h!yCA@!|J@m!x;&k!|J18!yZ'@!yZ/@!sP%!yZ1!uZ/l!uZ&n!uZfk!uZ/i!uZAA!{w6?!uC+9!uC'A!uC/A!u#%!uC-!{uX6!7bS%6!7bS$SFB!{u461!{uh!7bV+5!7bV$5mO2SFC!{xK!7bY?6!7bYZ!xj+n!xj%60!xjfm!xj/k!#:v@!{C=61!{C&o!{C1<Q!-u',61!t~fn!t~/l!zjAD!zC/D!tm%!zC0!{'/B!u'+=Q1R!#t#$FEg04X2SFFQ!s%$!w;%1ig04Y:SFGQ2\QFCO2O3Q27Q!s6%2:O2SFHO3QCP!s9$OQEeO2SFI!tG+SFJ!&^A'!tR?!vW+2!vWfo!vW/m!vWAKQEd!vW+K!ul%Ej!vW9!xs-!:7f%61!xs1>QFEQ!va/1Q1i!vL&!|v'6!:71$5n!{l$!vm%!vb'!vW,!|A%ef0O1QFJQEwQ!#[a'TQFE!#[Y&S!#[Y2T!#[Y'FE!#[Y/!#9V&M!sM$S!;^k&<!sj$dO3QFEO!9/d$=QFE!}|$!uq95!uq&!tx%SFL!ut+@f0!us03!us62!us$60O2SFMO2SFNO3SFO!u|'SFP!v#'SF!74Y$O4i4H1bpB014Hf1Q3Tf0O6!tl;!5+5%62!w_1?!vU$!tj-2!tj6!5'X$5o!w_@g04Z7SFR!#7{U!4|#%6!4|#4!#7x$7!#7xf6!4|#+!2sj%63!#@oK6!4|#?6!4|#Uf@QFR!vAM!:=q%65!x,1BQ!;Rj'!vR26!vRh!:>&+6!:>&$62O2SFS!vUK3!vU71LfD!#CQ+6!:>3MQFQ!vT,!vK=!7s$%64!vK1A!{R34!{R63!u]%1O2SFTO2SFU!{X5SFV!w975!w9YQFV!w:03QFT!#]WTQFV!7EH$!wI,QFV!wx%!tc%!5E$8QFVO!5D~/QFV!&h[$!wz3C!wz-!7tqE!w#%@B!#:}0!#5k,!wT$Q!vg74!z-%3SFW!vmS!tD%FQ!vp02Q!#6Q$X!#=0%Y!vv&SFZ!vyIQO8SF[!v|3!#;/$!v|BQ!v|3Q!v|%SF\!w#3B!w#-7!w#5SF]O2SF^O2SF_O2SF`O2f0Q@BQFWQF`g04ZQ!v_'!,mK$FZQF_g04[cp!249U!9Q?&64QFPQ!vS$Q8yg04]C!s<&OQ!vq$Q21g04^m!x%+3!w;'!3`-$5oQC2O7QCJO7Q?}OB!tj$[QF^g04`WSFa!tm\QFPQ8yQFIQ!sk`OQ21QFH!sk_!}p%1hQFN!#Hn$!$MX~!$MXnBkQBl!,I//eO3SFbp!$Kx~!$KxsQ<VeQ71Q4sQ2\!s+$9Q!'xK$!447&SFc!'30%013JSFd!wh~!wh/!wP/!wt<!whAnQBp!,Uj/!wh$!vH$!wh~!whs29QBv!wI$SFfeQ4NQ1@QFNO2g04b6SFgQ2\QFMO2O6Q1!'#M&1hf!9un$f0!x>+!sa'UO2!%E1&Q7[Q4s!s?'!#NS$!4_J$4s!sp,2O2SFh!'uB$F!1A|%013Jf0!sW$g!s]+6!sZ,!'$s'!+$M$!'0b%!sl'BvO2SFi!#Z7%!s;'!+#w$FjQ;IQFhQFi!sA,!+#[%Fh!'0-Af2f2!#L:$!u+%k!+#X%!'}y,Fj!{$%!$`P/!$X[2!%WZ$!,h,$MO4SFl!',_v!$cH$A6!3Qo$FmQ!2ba-!saA>VQ6v!sg&F!$d1$!$Ym,!$dm&!0g|9d!40enA6!u,ZA6Q<2!u,/B\O7O7SFn!$f'L!$ee8!zC$B<!{i,B!-_%$55f3!1}L$Q29!$1?%!zc$?JO2O2!4#z$SFo!#>},!$e\,!%M2,!sj'!6;X'!4$~$<f5Q3}!t9&!sH&!6;c&!sH,!6cX%!sH,6!sH4:!sH2=!sH4B!sH2E!sH4H!sH2!6<:&!sI-!~I%7!sr$!s$'!sU'i!sN,?NO2!+$M%5f2O5SF!0iX$D!#4P$pB214!$f,$Gg04cLSFqQ!$$V1!1}K%4!s>2p!$dz$!s>4!6qj1!ss31!sC?!6Z2/!sC3!6?b,!sC5!#[B&4G!sC6!6?q-!$&n$!s$1f1O2SFreQFqQ57!s4%se!zh$Gi4I2x0pB014IOB!#@q~!#@qoC>QC?Q!#@a~!#@aw5m!#@a621!#@a,t!#@a/!,M_~!,M_oQCAQCCQ!#@Q~!#@QzCD!#@Q%v!#@Q'HO2SFw!#>~%!#Pp$x!#@R-21!#@R/!x/$QFw!#@J1Fw!#@:+2!'%T$Fy!#@:%tO!#@:2x!#@2'!:wU$!#8M$!'pl$!#@2&!sd&C!t}$!+A7%!s;+!'pM$F{Q;IQFyQFz!sA,!'pA%Fy!#@2FFk!'p?%!'o9,F{!#@$E!#?p~A6!0@&$F|!#?pZ|!#?p9!#=jj]!y%,C!#;I$!#=DBQ!#:K<QFreQ!#7K'!#7E~!#7EwBDQBE!#7E~!#7Ex<Y!#7E'O!#7E+8y!#7E,}!#7E/~!#7E~!#7EpTQCV!#7E~!#7E|!9Sg%G0!#7E'IO2SG1QFg!#w-'G!#Pq/8y!#7E/!x/$QG1!#7E1G1!#7E+8yf2O2SG3!#7E%}!#7E0OQG!#PQ+8y!#7E,Y!#7E,!sd'CYO2SG!$'b%!s;+!'Yu$G5Q;IQG3QG4!sA,!'YY%G3!#7EJYQC_Q!'X\,G5!#7E~!#7EH6_O3SG!#N0ZG6Q7W!#7E}@0!#7E,U!#7Ey@BQF\QF]Q?5Q?:Q!2s6eY!2s1,!'-X%2:!/=0$G7!2s#BYQ4!%q9&!sX%8!2rp~!2rp~!2rpX!/@J'!yV;QG7!';d~!';dv!2rp+Y!2rk'4g!2o/$G9!y$:!xw$G8!2rT%!2rI~!2rI~!2rITACQ6vQ!2r>DG9!xu~!xuzSG:O@Q?6Q!2q^+Y!2qY'G;O2!#4,fZ!#4,,Z!#4,'8WO2SG<!#4,BZQ8WQ8[!#3z~!#3z~!#3zX!/Lg'!z'=<!#3z~!#3z~Q2Z!#3z'8W!#3z%=!xu:!xl&!#3z~!#3z~!#3z[!6Z;$!#3zE=!#3z~!#3zz>!#3z2Z!#3z+?!#3ze!%/+%!#A-+!s7+!z5%!'R<&!#@^$@Q!3-nJ!#;I&!3-c~!3-c~!3-cX!#A7E@!#4;~!#4;y!#;@'9Q!#;/g!yz'Z!z33Z!z31!#;>$A!z3M!#;H~!#;H~!#;HY!z3%!#;HEA!z3~!z3|>!z3,!#5@fY!z--Y!z%+4g!y|&B!#IAA!yr~!yr~!yr]!#IA$!yrFB!yr~!yr~!yr$G;!yr$g04dZSGC!$:]]!$FN&9!$FN58!$FN$6O2SGDO2SGEO3SGF!$FQ'8yQFIp+067!#h>~!#h>t!$:P/kO3SG!%fw$!#hN~!#hN}!#h'~!#h'v!$:,/!wE$!%k8$!wE~!wErG0eQG1!#fi$!#lu-!0lv$F}!;ZY/!1S0$GI!#gM&!wsl!1yx~!1yx>!$8y;?jf1Q;qO4SGJ!#ghC!37sa<7!3CE$GK!'^l$6!1yJ,!slA!2wX$GK!#gh'SGL!$8|C!sw?!%la$!sw+!tLB7Q!0nr-!&+xJ!s+$!;Jk'!1z'&D?!#hz$9Q<pQD=!#mN$M!sC&CU!36M$3O2SG!4Ei$f2Q@0!#no$!#iF63L!+%G/1SfUO4SG!}H$!}T~!}Tp!1y{6!v/'Y!}N%GIO2!}v,!#<+^GF!$Oc$!#;J~!#;Jt!$5%$!#;:~!#;:w!$5%/!$4^~!$4^w!#;&~!#;&wFveQFw!$34$!$9@-!#;&%t!#;&021O2SGP!#;&~!#;&~!#;&F!#:rD!#9>b@!#9>S!,>,'!#9>Z!#8|+BQ!#8s+B]!#8s>Q!#8`~!#8`~!#8`4D!#8`%PO2!{T,!#8`]!#M`%hQGE!#M-~!#M-ukQBl!#8b~!#8bx!$`H/!$_}~!$_}v!#8b~!#8by!$_b'GEO2SGQ!$F7%!#Ut$R!#8x8c!#8x01hO2SGS!#8x~!#8x~!#8x~!#8xK!'l3$!#8xO!-$5'!#8xcBo!#8x-<!#8x~!#8x~!#8xPBv!#8x%SO2eQGQQGRO6p+063OCOCOCi4J3A56pB214Ji4K3A1!s3%Ki4L3A1!&CL$Li4M3A!5:?$4Mi4N3A!5:^$4Ni4O3A!5Mi$4O!$x+$f:f1g04f9f1Q3iQ3iQ6nf0O5O2i4P2HrpB014P!wz$0O!+d{1i4Q3Hms!su$!w2$29i4R4__r!vD$4R!sc$Qi4S4Hinv!s4$S!;Js&1!;Js$10!;Js'!t3$9i4T3Hf!tF%T!sSEU2H!t5%U!sRC!s+$3!;LB1!sL$13D000i4V1!x@$4Vi4W5Hacc!uQ%Wi4X4Hac!uK%Xi4Y4Hso!xG$4Yi4Z3Hf!y2$4Zi4[3Hv!s3%[i4\5Hpin!sk%\i4]4Hsc!wC%]i4^4Hsc!'}o$^i4_3GA7!s3$!<R0X5!95j%5!95j95!95jg5!95j+5!95j$5!95jL5!95j?5!95jWei4`3_!;$i$4`i4a4Q1!;-7$4a!x~+0!yR;b3_!;%9$4b!y,7!sS1c3_!;%Z$4c!sSEd3_!;%t$4d!{%Ee3Q9!u&%e!sSEf3Q8!3k7$f!tUEg3_!;'?$4g!sSEh3_!;'Y$4h!tUEi3_H!$e>$i!t$C!s+$7!sy?!#3?$j4H17!u~%ji4k5HSPL!vb%k!t1+0!t1G!sL7!t1%l3C!#6=%l!s+%i4m3C!1Ub$4mi4n3MZm!s3$ni4o2T!sR%o!v`%i4p2A!tn%p!t_Ci4q2A!yq%q!u3G!w9,!sL@!w2R!xZ=r2A!xY%r!sREs2A!xX%s!sR?2!tr'gi4t3SST!s3$t!t,Eu3SPB!sS$u!uTG!vH-1!vH~!vH+v3SSS!sy$v!sSEw3RTC!sS$w!vJHdi4x2MP!s2$x!t,Ey2M!tY%y!uzHg!vn~!vn\z3Hsc!sy$!6=:%!~q?{2H!vm%{i4|3HG!#>$$|i4}2MF!s2$}!t@E~3H!<J_$4~!sSD503HRDpB0150!sSE13HR!tn$51!sSC!sF+!~=?c!sLHd!sLHg!sLH!xk~!xk1!x>$523HS3!vO$2i533HRZ!s3$3!tzCi542HB!sR$4!yL+!#84:553ChcpB2155!s+/i562SG!s2$6!s+%i573WG1!s3$7!v-%!uf%!uF2!td<82W!yp$58!w4G56!sLC!v`E92DA!t~$9i5:4Wlbs!s4$:i5;3HHI!s3$;i5<3Hfl!s3$<i5=3HFK!s3$=i5>3HKF!s3$>i5?3HIN!ti$?i5@4HOUT!s4$@!uqEA5Hstrm!sU$A!|9EB3H!#84$5B!sSEC3HH!};%C!sSED3HPV!sS$D!sSEE2HW!sR$E!sREF2HS!sR$F!sREG3Hsp!sS$G!x2EH2Sc!sR$Hi5I2Sn!s2$I!w9EJ2Bx!sR$J!sREK3Rh!t3%K!zYH5!uZEL2R!sx%L!sREM2C!sR%M!sREN2R!uy%N!sREO2C!sR%O!sREP3Rxl!sS$P!sSEQ3C!sS&Q!sSER2Re!sR$R!sRES2C!sR%S!sRET3Cos!sS$T!sSEU3Rt!}5%U!sSEV3C!sS&V!sSEW2Rt!sR$W!sREX2C!sR%X!sREY2G8!sR$Y!sREZ2G1!sR$Z!sRE[2G!s2$5[!sR?!}2%\2!#K}$5\i5]3Hp!xb%]i5^2H!s2%^i5_2H!~'%_i5`2E!#81$`i5a3P!;V,$5ai5b3P!;Ug$5bi5c3P!;V:$5ci5d3P!;UE$5di5e2P!s2%ei5f3P!;V1$5fi5g2P!se%gi5h4HFR!#;_$hi5i3HAF!s3$ii5j3HDI!s3$ji5k3lf!w5%ki5l5regs!uD%li5m1Y!s1$!6Yv&5n2m!t;%ni5o4reg!yq%oo").
Qed.

Lemma fin_bSN : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 32) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 64) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 64) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead Y = G -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_hcrc gzh <> 0 ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1aa8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1bb4)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a)] m1 m1'
    /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_status (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzindex (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_pending Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y)) 0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.NAME_STATE)
    /\ AF M /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 13; 14; 18]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRg FRgd FRs FRsd HGA HH HKW.
  intros; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DGzA_IX.fin_bSNX; eassumption.
Qed.

End Walk.
End FXG.
