(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 54ae2ce428a6f13bbf95f91108e8d708 *)
(* unit-d            (ASan deflate() G2, the GZIP_STATE stage;           /       ): the gzip RECORD path, blocks R4 and
   R5: [gzr4a_blk] the hcrc test (+0xef4) to +0xf70 (hcrc = 0) or to the call crc32(adler, pending_buf, pending)
   (ra := +0xf5c); [call_crcPD] that call, on CkStmtF6a.crc32_run6aF (DStA6a_Q.call_crcW's form over the pending
   buffer); [gzr4b_blk] its return (+0xf5c -> +0xf70: strm->adler := the crc); [gzr5_blk] gzindex := 0 and status :=
   EXTRA_STATE, then `j +0x10f4` (D_EXB). On DGzA_1's kit and the record head (                     ). NEW. *)
(* BOTH image (ASan + UBSan; subagent C of           ,           ): a re-walk of D6A/DGzA_7.v on the both code
   (both-patched.dis, deflate at deflate+0x0, frame 256): gzr4a_blk runs from the join after the extra test (+0x1224)
   to the join after the hcrc test (+0x12bc) or to crc32_z with ra = +0x12ac; gzr4b_blk from +0x12ac to +0x12bc;
   gzr5_blk from +0x12bc to D_EXB (+0x1488) *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkStmtF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_3.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DGzA_7 () := KReplay.lz_vm "#%KXI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul8not!v,82eq!v+>7div_mod!uO=sub!sC<6modulo!sc=add!uIG!w:=3mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+4!sL&9micr!sP$9SatDivModCZ_div_nonneg!s,&C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees2E18DSLayout6p_strm!uf<>pow!v5$!tB%!yI84True!yK>:pow!u&o=p_pending_bufC:!syZ8ZlibSpec6zmodel<DeflateState>ds_lit_bufsiz!~a-!un$9Datatypes4list02I!x'5:ZM!s1';!v/%!tk$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#4E?!t_L2!vP<3nat!sEC1!vBN2!sRN1!x6B1I!sFA!x&76VarMap1t!v;8!sD,!y:7!sD,!t$75Tauto8GFormula08I!wCC7!sQ'0C!su;5eKind!u^=uni!t\?4kind!wf8!t|37!sJF4K!uHL1!zw>5PExpr!t@8!sI2!{D?N!ya8!t]13Op2!y\?!v\$!sF=6option!t78!tx23!sIE!slF5!sIE4!wnF5!v7I3!sMI5!z[<8B!t@&!sH6!~2-CZ!sT$Checker_soundK!#@[:!~2>bool00K!sFA1!tZA=!tZ0!sR6!~B&4f!},5!ts%5False00!#;b^:SymEx2Expr6szwrapC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI45stdpp9bitvector;definitions2bv!#Ga3!{950I!#<vw=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF!t%p!u/+5FRMSD!t$w4SPL!t#x7SPLD176C>!t&l6DGzA_73FXG4Walk6R4REGS!#EFx9ds_gzhead!t-y:ds!#G[&!t/y8cs_adler!t,y7ds!#Ko$8!t+[PropExec4getrK!#5HC1K!#LY<1!#7Qi2zw!#T29x00I!t2[4LibA5ExecF7mstepsF!#66o6Segs6a8s6a_segs!wYfmkst!tpu7s6a_rom!~r~7gzr4_pc!{[l8GzHeader8gzh_hcrc!z&_9!z&%Tac6reg_in!#@zA2!#:GrApiF6a:gzx_cellsA!uD_6MemRel4cell!w7zt!#ZM-!#\-3opp!tF{ime!t%u6gzh_os!t#u=gzh_extra_len!yKy8gzx_bufA!u5u9!u5+!xZ<4land!uO~strA!ybzna!ybw;gzh_comment!#HSw<region_facts!#a^g8p_window!#C9|w_size!#e`jprev!srk!#Dy|<ds_hash!uqeZ!t}'zp_ou!#6w<6of_natC!#Q:;length!#G`ycs_out_rev!vnzcs_avail!uz$!vng5zp_in!t|l6ZIface7arr_len!#J^|inpu!#3cx5dsh_K!#T5x6dka_fr!u-x9dsh_flush!u2~hiC;!t'h7!z=%A:HIGHMEM_LOI!#lV?!#hu+5Lists4List2In!#`A<prod!#`A>!sF$1!#=Ox;gzx_r!#FF%!#KtmDKitDA@disj_zrf_of_gzxD!#HZ}apart!#HZf<!u'$franges!u#y<!w<$egionsA!#jxC1!}=sPremA8nul_lenA!#T]8or!#f<]3D6S@DeflBlkApi6_free3ZRF!u@x7gzx_shA!t'x:aslice_ok!yr]!#Wd,3rng!#4HjShadowA3shz!#:^[!sy,6DAUImg5pseg!{]o8Callee6a8!sS$wi!#Mrn9!t'%F6a<win_shad_!w$n!#8J%8amem!s~n9!x$%WrA3shw!#DQ24Znat5Nat2Z9i!$,{&!$/pBmod!$/p0!#uXE6!sJF3!#8ct6shz_mDK!#s];1t!#5Io!tE&9shz_shz0D!$8K78eq_ind_!#uE+!wU+div9Zplus_mod!}sr4shz0!ucu7cell_m!ua97and_i!#yU:or!$-H3!s@,!#gh82ex!#gf`7BitsLib2BR!#EIw2Fd!s~yRZ!#T6}!#U>}7ds!#TH$!t+|head!#Bke5cells!#O]wge!#QPh;zsl_scalars!swh9zsl!#PFs<!#Bm,a:zsl_outA!#|Zo!{~,6RZmisc!t&x3CST!v6{5rod6a!zuf9!s7$_o!#UQy3GDo!ttf6mapped!#7`f6BR!#[1c!#`x&;d!|_j!sw':dsl_array!#3Pl9TreeM!s0$tree_len!t{i9dsl_pendA!suh8dsl_SIZE!#IInRtCellsA9rt!#uZb3D6S3DS68ds6!tv%!#6Af8z!ul'!#C5h6StackA8stk_!#C8m5AUB218Ck6aStmt<ck_tabs_!#DCq!$5v-r!#N?p!t%-!#oS%s_amem!#5Mw8!#4^$_i!#L|5;ZifyClasses;rew_iff_rev!#G$2Peano2lt!siB5mkrel!#NY=6inj_l!#l-<3fs!sC-!#aA$7ListDef3nth!s_=sndC!$1A?;bv_unsigne!#FUn4DS6a<ds6a!$5l'!t'r@!t'/_buf!#Lgt!u6%!$9+$!#Ll86!#OO$!#C0l!$80$!t975proj1!sA=2!#}A<ones!sD<9land_!sI@8eqb_spec!#hE;7reflect!$];=3eqb!$4xd3rdn!$HH:?!s<26BvBase=Z_to_le_bytesK!|U:6Forall02I!#AA^!$2m$8sidecond!$K:`!st+c_deno!#AF_!$4W+3mkE!#36<app!t5i6NoVals!ssi2F0!usjF0'K!xOo5!st_!$@8,4expr0:!stp3!stp2!stp1!wLp1K!$T;?5Instr;branch_!sXZ!uvq;!#@bn!#a5$Sym6sh0_r!#:,_!$Gd-ed!#6iRbytes_le_to_Z!}ii=symex_read_le!#:e<mod_small!#BkA9and_morph!sOB6eq_iff!#f_8!#D?$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#E=Dapp!#;#B1!#:1e9scs!#:2n=!tj%_of_rev!#g=73and!u2a!t=,7pins_okI!~0o!$b=j2vv!u\i8vb_go!#<rk8f!sup7rg!su$!#BMe6!#P:$00K!srm!#s:pGzA_7:sh_top_leS!}9f7flat_ok!sqf6sok!spb!y=-!xF&!y=]!$$o,6acc_in!sqg<rng_acc_litZ!$pUC!$|S%5!sOK7!v[_7!v[%F7accs!wOb!sr'8run_accs!{zf3cfg01!}_f5aview0!#IBi;entry!$nv$!vQg<symexF!$uD%!ude9sym!$pd%!v[g6s!uf$!$c>]!ti8!#QXf3run!%=o=N00!#\r@5bv_eq!#5kfregs!#5kj_reg!#;3jchang!#p'`!st-sr_pi!#m8`!}H'sr_id!vMginv!w?i4s_pc!snf9mem!#Ezd!vF+_log!{+A4BvW!#JL89False_ind!$2L;tra!x?h6s!$#rc!z#,:!$iJ$_sub!%-eD!$xh~<!%&Q$32_nzD!#T6o<".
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
(* the window under deflate()'s frame holds flush_pending's 96 bytes and __asan_memcpy's 4096 (and crc32's 144) *)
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

(* the stops of this text's record walks: the join after the hcrc test, D_EXB, the epilogue, and the callee the
   hcrc path reaches (crc32_z). The other record blocks' ends are listed by the texts that walk to them (as ruled
   for DGzA_9 and DGzA_4) *)
Definition dgCB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x12bc)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1488)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c08));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32_z] [].

Local Ltac run_genB pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCB in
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
(** * The crc32 call over the pending buffer (the header CRC). zlib 1.4: HCRC_UPDATE calls crc32_z; its contract is
    mmap-port's CkZF6a.crc32_z_run6aF (            's              ) *)
Hypothesis CRCF : CkStmtF6a.crc32_run6aF.
Hypothesis CRCZF : CkZF6a.crc32_z_run6aF.

Lemma ck_tabs_rngD : CkStmtF6a.ck_tabs_rngF RNG.
Proof using HF.
  pose proof (dkf_imgsh _ _ _ _ _ _ _ HF) as H. unfold CkStmtF6a.ck_tabs_rngF, win_shad_rng.
  split; [|split; [|split]]; (eapply rng_sub; [exact H | ..]); vm_compute; intro Hc; discriminate Hc.
Qed.

(* the checksum call's premises from deflate()'s frame, over [PB, PB + n) (DStA6a_Q.ck_facts_win's form) *)
Lemma ck_facts_pbD : forall m1 m X n,
  DI m1 m X -> AF m -> 0 < n -> n <= ds_lit_bufsize ds * 4 ->
  1 <= p_pending_buf p
  /\ HIGHMEM_LO + CRC_FR6A <= SP /\ SP <= 2 ^ 47 /\ mapped m (SP - CRC_FR6A) CRC_FR6A
  /\ amem_rng (p_pending_buf p) n /\ (p_pending_buf p + n <= SP - CRC_FR6A \/ SP <= p_pending_buf p)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs m /\ shbase_ok s6a_segs m
  /\ stk_shz0 s6a_segs m SP CRC_FR6A
  /\ shz s6a_segs m (p_pending_buf p) n /\ ck_tabs_shz0 m
  /\ rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (SP - CRC_FR6A) CRC_FR6A
  /\ rng RNG (p_pending_buf p) n /\ win_shad_rng RNG (p_pending_buf p) n.
Proof using G HF HKW HL HROMI.
  intros m1 m X n HDI HAF Hn HnP.
  pose proof HDI as (_ & HR & _). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & HC).
  pose proof HM as (_ & HRD & _ & MF & _).
  pose proof HAF as (RTC & _ & _ & _ & _ & H5 & _ & _ & H8 & TB & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _ & _ & _ & _ & HPB & _).
  pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & _ & _ & _ & _ & A5 & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (FI & FK & _ & _ & _ & _ & FP & _ & _ & _ & _ & _ & _ & FPw & _).
  apartF 0%nat 5%nat A05.
  unfold amem_rng, SHB, HIGHMEM_LO, CRC_FR6A, DEFL_FR6a in *. unfold mapped in MF.
  split; [lia|]. split; [lia|]. split; [lia|].
  split; [intros x Hx; apply MF; lia|].
  split; [lia|]. split; [lia|]. split; [exact (HROMI m HRD)|]. split; [exact (proj1 RTC)|].
  split; [unfold stk_shz0 in *; eapply shz0_sub; [exact H8 | lia | lia | lia | lia]|].
  split; [apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H5 | lia | lia | lia | lia]]|].
  split; [exact TB|]. split; [exact FI|].
  split; [eapply rng_sub; [exact FK | lia | lia]|].
  split; [eapply rng_sub; [exact FP | lia | lia]|].
  eapply wsr_subK; [exact FPw | lia | lia | lia].
Qed.

(** crc32(strm->adler, pending_buf, pending) from deflate()'s frame (U: Defl6x_1.call_crc_pb; DStA6a_Q.call_crcW) *)
Lemma call_crcPD : forall regs m1 m X (ra' : word),
  DI m1 m X -> AF m -> ret_ok ra' ->
  getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw (cs_adler (ds_strm X)) ->
  getr regs 11 = zw (p_pending_buf p) -> getr regs 12 = zw (ds_pending X) ->
  0 < ds_pending X <= ds_lit_bufsize ds * 4 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  (forall i, 0 <= i < ds_pending X -> 0 <= arr_get (ds_pending_buf X) i < 256) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f_crc32_z) : word) m s6a_rom) (mkst R ra' M s6a_rom)
    /\ DI m1 M X /\ AF M /\ agree_out [(SP - CRC_FR6A, CRC_FR6A)] m M
    /\ getr R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) 0 (ds_pending X)))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r ck_clob6a = false -> getr R r = getr regs r).
Proof using CRCZF G HF HKW HL HROMI.
  intros regs m1 m X ra' HDI HAF Hret P1 P2 P10 P11 P12 Hp Had Hb.
  assert (Esl : arr_slice (ds_pending_buf X) 0 (ds_pending X)
                = map (fun b : byte => bv_unsigned b) (fbytes (arr_get (ds_pending_buf X)) 0 (Z.to_nat (ds_pending X)))).
  { unfold arr_slice. symmetry. apply bZ_fbytes_slice. intros i Hi. apply Hb. lia. }
  pose proof HDI as (HB & HR & HS3).
  pose proof (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & Hpb).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  set (bs := fbytes (arr_get (ds_pending_buf X)) 0 (Z.to_nat (ds_pending X))).
  assert (Lbs : Z.of_nat (length bs) = ds_pending X) by (unfold bs; rewrite fbytes_length; lia).
  assert (Hrd : rdn s6a_segs m (zw (p_pending_buf p)) (length bs) = Some bs).
  { unfold bs. rewrite fbytes_length. replace (p_pending_buf p) with (p_pending_buf p + 0) at 1 by lia.
    apply (cells_rdn s6a_segs m (p_pending_buf p) (ds_lit_bufsize ds * 4)); [exact Hpb | lia | lia | lia | lia]. }
  destruct (ck_facts_pbD m1 m X (ds_pending X) HDI HAF ltac:(lia) ltac:(lia))
    as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15).
  destruct (CRCZF RNG m regs (cs_adler (ds_strm X)) (p_pending_buf p) bs SP ra' Hrd Had B1
              B2 B3 B4 ltac:(rewrite Lbs; exact B5) ltac:(rewrite Lbs; exact B6) B7 B8 B11 B9
              (fun _ => ltac:(rewrite Lbs; exact B10)) Hret P1 P2 P10 P11 ltac:(rewrite Lbs; exact P12) B12 B13
              ltac:(rewrite Lbs; exact B14) (fun _ => ltac:(rewrite Lbs; exact B15)) ck_tabs_rngD)
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HGR' & HMI' & HSK').
  replace (zw A6A_CRC32Z) with ((waddr! AddrAU.f_crc32_z) : word) in Hms by (apply bv_eq; reflexivity).
  assert (Hag' : agree_out [(SP - CRC_FR6A, CRC_FR6A)] m m').
  { apply (stk_out_tighten _ _ SP CRC_FR6A Hag B9 HSK'); unfold CRC_FR6A, HIGHMEM_LO, DEFL_FR6a in *; lia. }
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF & _) & _). unfold mapped in MF.
  exists R, m'. split; [exact Hms|].
  split.
  { apply (DI_agree6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1 m m' X _ HDI Hag').
    - intros x [Hx|[]]. cbn in Hx. unfold CRC_FR6A, DEFL_FR6a, HIGHMEM_LO in *. lia.
    - intros x [Hx|[]]. cbn in Hx. apply MF. unfold CRC_FR6A, DEFL_FR6a, HIGHMEM_LO in *. lia.
    - exact HGR'. }
  split.
  { apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ m m' HAF Hag').
    - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO, CRC_FR6A, DEFL_FR6a in *. lia.
    - intros x [Hx|[]]. cbn in Hx. unfold IMG6A_LO, IMG6A_HI, CRC_FR6A, DEFL_FR6a, HIGHMEM_LO in *. lia. }
  split; [exact Hag'|].
  split; [change (reg_get R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) 0 (ds_pending X))));
          rewrite R10, Esl; reflexivity|].
  split; [exact R2 | exact Hfr].
Qed.

(* the stage registers R4 / R5 read, at their entries. BOTH image: the shadow base is s5 (x21), S is s3 (x19),
   S + 40 is s0 (x8), S + 16 and its shadow address are a0 / a5, the shadow address of S + 56 is a6, the shadow
   address of strm + 96 and strm + 96 itself are s2 (x18) / s9 (x25) (gzb_blk's exit); S + 56, S + 8 and the
   shadow addresses of S + 40 / S + 8 come from the frame *)
Definition R4REGS (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 16)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 16) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((strm + 96) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 96).

Local Ltac open_r4 HR4 := let P2 := fresh "P2" in let P21 := fresh "P21" in let P19 := fresh "P19" in
  let P8 := fresh "P8" in let P10 := fresh "P10" in let P15 := fresh "P15" in let P16 := fresh "P16" in
  let P18 := fresh "P18" in let P25 := fresh "P25" in
  destruct HR4 as (P2 & P21 & P19 & P8 & P10 & P15 & P16 & P18 & P25).

Local Ltac r4_pins :=
  constr:([(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (8, EAdd (EVar 32%nat) (ELit 40));
           (10, EAdd (EVar 32%nat) (ELit 16));
           (15, EAdd (EShr (EAdd (EVar 32%nat) (ELit 16)) 3) (ELit 2147450880));
           (16, EAdd (EShr (EAdd (EVar 32%nat) (ELit 56)) 3) (ELit 2147450880));
           (18, EAdd (EShr (EAdd (EVar 35%nat) (ELit 96)) 3) (ELit 2147450880));
           (25, EAdd (EVar 35%nat) (ELit 96))]).

Local Ltac open_r4m HDI HAF :=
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

(* both: the frame cells R4 / R5 read: SP + 128 (S + 56), SP + 88 (S + 8), SP + 96 (the shadow address of S + 8),
   SP + 136 (the shadow address of S + 40) *)
Local Ltac open_fr4 HFR3 :=
  let HSPL3 := fresh "HSPL3" in let H176 := fresh "H176" in let Q88 := fresh "Q88" in let Q96 := fresh "Q96" in
  let Q136 := fresh "Q136" in
  pose proof HFR3 as (_ & HSPL3 & H176); unfold SPLD in HSPL3; unfold SPLD176 in H176;
  pose proof HSPL3 as (_ & _ & _ & _ & Q88 & Q96 & _ & _ & _ & Q136 & _);
  unfold cell, DEFL_FR6a in Q88, Q96, Q136, H176.

(* a nonzero loaded int stays nonzero once sign-extended (the beqz on lw) *)
Lemma szwrap32_nzD : forall x, 0 <= x < 2 ^ 32 -> x <> 0 -> szwrap 32 x mod 2 ^ 64 <> 0.
Proof using G S ds p. ltac2:(KReplay.run1z (kr_t_DGzA_7 ()) [] "##^0p%1p%2p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002\S16g003:S17g003_S18O1O1S19Q16Q17!s%1!sB&:O1!s/%;O1S1<O2S1=O2!t2$4DS1>g004]S1?Q10f1Q13O3O1g0057S1@g005XS1Ag0065S1Bg006US1Cf2Q15Q!tE$g0072S1DQ!s%,!tG&E!s,%FO1S1GO2S1HO2S1IQ1=O2Q1HO!sj,!t}$!tm$JO1S1KO2S1LO2Q1>Q!tf$Q1L!tg$S1MO1!s9'AQ1BQ1Cf3!sr&!s|'S1NQ1Cg007WS1OQ1Lg0084S1PQ1NQ1LO2O2!s`$!s3'O3pB1000g008QS1Q!s@'Q14Q13!s1$S1RQ11Q12!s7$B!tJ,4!tJ4S!sW&T!sg&T!t4&!t2+98S1UQ!sN&!sI$!uR$2!t/$!s4%!t/-5!t/4V!t/&WO2!t_$W!sd$!t//_S1XQ!sN&Q1M!vN'P!s|,6!s|4Y!sT&3!v+-:ES1ZQ!sA+!so+!tm-7!so4[!sT&[!so'!tG$!s<'!sd18!sd2!sK,@Q1Cf9!sE/!xx+=!xx&\!xx,Cf:!tL&]Q1CQ1O!sL$PQ1]!sc$O!x^%!s3'!tg,Q!s;'!xY'=O2S1^!xY1Cf;!t'&_!sG&`!sW&`!sw&!su'UQ!sI&!sD$=!xD0=!sr&<!sr&a!sr&bO!x4%b!x40Q1XQ!sI&Q1\!x/-Cf=!sg&c!sD&!ww+Q1ZQ!s<+\!wr-Cf>!sZ&d!sD&d!wb0!s<'!sT'?!w=/!xv$kS1eg00;\S1fp,1pO1!}p-!~N,gO2S1h!uG&3Q!sR'!s7,hO2S1i!s4'P!sH+!s@$!ur'!z=+<hS1j!t4$g!wh,9O2S1k!si'!s?-h!sf1!sH'!sV$lg00=PS1mg00=lS1n!s|%f1O3pB0000i202HapB0120Q1lQ1mQ1i!su+!s;$!tX%<O2Q!tM,!s4$^!tE1!sc%!t0%<!t0,!t&12!z+'!t21ep,1SQ!va,p,1SO2Q!vQ-!sG+!ud3eg00>PS1o!vp-!s\'o!wN,!wC/o!wC<Q1e!}[$C!sK-Og00?cp,2dsO1!xg$:O1!|j%6!xp%2S1p!tF0p!t@3p!t:A!x|+!#:i1E!#:_$!s$$!t=0q!t=0q!t=3q!t=?!vh%!t82D!s+1D!s2'!{G&r!tW-1!tc;s!tc0s!tc3s!tc8!yt%G!yt0!s4$!{C%H!sV3!y|/G!y|AH!y|3!t:%K!t:0!s4$R!t2=K!t2AL!{07G!{01GO!{03G!wfBG!wf4r!w;;t!w;0t!w;3t!t88!s%0g00AHg00AhS1ug00BTS1vg00C@S1w!sF%CiS1x!s1%DR!s-%E3!tQ+yg00EQS1z!s@%F:S1{Q!s%-g00FYS1|!u7'S1}O1S1~O2S20O3Q!t4$Q!t/$Q1yQ!sn$Q1}O2S21!sE,!s<%{Q!sn$2S22!sX4|O2S23O!s$&Q1v!sa4~!v\%!s<$20!s/'1Q22!sZ%g00G8!s='2Q2!s9&dO2O!#De$HPQ1uO1!s=$I0!s2$g00IPS24!sZ$4!uy%InS25Q10f2O2f5Q!s2%4O2O4f1!sK%!s:&3!sF-5O2O4O4g00JLQ10!t$$JjS26g00KNS27!s;'L9S28g00LXS29Q29g00M8S2:Q26Q!sL&Q28Q!sB$Q2:g00MXS2;!sB:N<S2<!sB;`S2=!uI%OKS2>!s1&nS2!#<R$9O2S2@g00PQS2AQ1;O1O3S2Bg00PoS2CQ!sN&3O2S2D!uR$QVS2EO7O6g00R6S2FQ29O1Q!tQ9Q!tL'RXS2G!s1%S;S2H!s|$:O2S2IQ!te$Q2@Q2AQ1F!tP%JO3Q2CQ!sZ+^S2K!sL$BQ!sc&EO2O3!s3'rO2S2LO3O4Q!tk$8Q!tf+!vq8!s=<!w'8!uS@!u51J!u5%M!u3$D!t]'6Q!vEJTA!sr$LQ!uw0Q!ur&M!ue'7!#@J+!u|/8O2S2N!u|O!ueWI!uR<!z|;Td!t5VDg00UHQ2I!t7&!tdCg00UoQ2B!tf'7!tf,!u\WN!u\2O8!s$%g00VV!s_,:O2g00W8f0f!s/$jg00XDS2Og00XdS2PO2Q1?Q!s6$YDf0f2O2Q2PO3dg00Z!#7g$3f1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8!tO$!s%/\g00ZOS2Q!#9a&!~_%I!#Kd'f5O2f3!#KR-MQ!sT3A!#Pl'!s[%L!s[$!#L//?Q10f3Q13O3!se-!#L+%f4O2Q14f4!#Ls'!sU$4!sU1!s+>124!s+$5!s+$6!s+$7!s+$8f0fBfIfAfQfHfGfNfOfPO9i297__arith!v}$9i2:6__sat9!s6$:i2;7!s6$10!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&5!s7$@i2A!s7&6!s7$Ai2B!s7&7!s7$Bi2C!s7&8!s7$Ci2D!s7&!tx%Di2E!s7%2!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J2r!sv%Ji2K2q!s2%Ki2L2H!tX%Li2M2H!tu%Mi2N2H!u:%Ni2O2H!uW%Oi2P2H!sz%Pi2Q1r!s1$Qi2R1q!s1$Ri2S2H!tU%Si2T2H!tr%Ti2U2H!u7%Ui2V2H!tP%Vi2W1H!s1$W!#Sq,Bg00ZlQ1<!}#$!#Uw'O1ei2X2Hn!{d$Xi2Y2Hx!s2$Yi2Z1!s1%Zo").
Qed.

Definition gzr4_pc (h : gz_header) : word :=
  if gzh_hcrc h =? 0 then ((waddr! (AddrAU.f_deflate + 0x12bc)) : word) else ((waddr! AddrAU.f_crc32_z) : word).

(** *      the hcrc test (+0xef4) to +0xf70, or to crc32(adler, pending_buf, pending) with ra = +0xf5c *)
(* both: from the join after the extra test (+0x1224) to the join after the hcrc test (+0x12bc), or to
   crc32_z(adler, pending_buf, pending) with ra = +0x12ac. The both code loads s4 (x20) := S + 8 from the frame
   (SP + 88) before the hcrc test, and R5 stores the status through it: the exit says so in both cases *)
Lemma gzr4a_blk : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m -> R4REGS regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead Y = G -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) < 2 ^ 64 -> 12 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize ds * 4 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1224)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (gzr4_pc gzh) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_hcrc gzh <> 0 ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x12ac)) : word) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y))
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y))
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_hcrc gzh = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12; 13; 20]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRg FRgd FRs FRsd FRz FRzd HGA HH HKW.
  ltac2:(KReplay.run1z (kr_t_DGzA_7 ()) [] "#A,`p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3p'4p'5g00\:g00PQS10g0072S11g003:S12g003_S13O1O1S14O1S1!sW$fS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g00]IS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg00]kQ1>g00_QS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00`iS1Df3f2f1O<g00bGS1E!sY>Q1Df3O8g000NS1Fg00cbS1G!sF$f4f2O3Q!s<$e<S1H!sn,5flush!sL&O5g00fUS1I!sG%!s;%3O2O2g00h1f7O1g004]S1Jg0!u[$Kg00iSS1Lf5O1p,1G!t6'0iS1Mg001ES1Ng00k3S1Of6O1!sr$1cS1PQ!s7%g002?S1Qg002\S1R!wV/SQ1RQ11!s%-!s?&TO1S1UO1S1VO1S1WO2S1XO2O2Q1FQ1MQ!tB$lTS1Yg00n3S1Zf7!s`%[O2Q1PQ1[Q1QQ!t/&!xQ$\O2S1]!sj%MQ!tV&2!tC/^O1S1_O1S1`g007WS1ag00?cS1b!wS$O1!s]$!y[$cO2S1d!t^&J!yJ%oQS1ef<g010XS1fQ15Q1Sg011;S1gO3S1hO2g011WS1ig005XS1j!wL$!t\-!ty$kO1S1lO1S1mO2S1nO1S1o!w@$!t:%Q1ef<Q!t0&!v_%2Q!{o%pO1S1qO1S1rQ!tC%sO2Q1i!t1-!s%J1!s%C!w`$tO1!s$5S1u!s=7!sE,v!s,%wO1S1x!uOA1!w7&yO1S1zO1S1{!uO&|!uO$p,1SO1!sj>!~M$}!sZ&~!sZ$g006US20p,!y7&!uh%pO1S21O1S22O1S23O2S24O1S25!t,>!s[$6!t,%27!w2%!t$-9O1S28O2S2!s0$:!sp>UO1S2;!sp&<!sp'g0084S2=Q29!{8-!zs+2>O2S2?O2S2@Q1wO2S2AO1S2B!t7:28!t/&C!t/'Q2=Q!v%42Q1T!ws&2DO1S2EO2S2FQ!t8%G!t8&HO1S2I!uI>2Q!w~$2JO1S2K!tH&L!tH1g00;\S2Mp,1p!|p&!tR+_O1S2N!tW'OO2S2P!tR&Q!tR&RO1S2SO3!yW<!sj$TO1S2U!tO&V!tO&PO1S2W!#5W$!s$,g012aS2XQ1>!s%$Fg013;S2Yg014IS2Zp,3RNGg015dS2[p,2fxf>!tB$<!#3]01!s/4!|e/!s2$!v8%\!|$+2]!s,%^O!|D52_!u6&`f<g016kS2aO5Q!tQ'0g018ES2bp,3gzhO1f<Q2aO5O4!#7X$4DS2c!vD$Kg019hS2d!sP'Q1NO3S2eO1S2f!x;01!vj-3O1!tO&gO2!uf7!#3;0!u:9h!si&iO3S2j!t:227O2S2kQ1iQ1YQ1Zf<!s_&3!tc<1!#5N$2l!tk+m!~A'>PS2n!yl%O1S2oO3S2p!sl6`!s_&qO2S2r!tK$O!tH&!y1&!#>1$Q1FQ2e!tU<^O1S2s!tU+tO2S2uQ1ef?Q2tO2O3!sl,!si+0!si,!#4#$v!sd&w!#3O0}O2S2xO1S2yO3S2zQ16Q15O1S2{Q1Jg00XDS2|g01;CS2}f0g00AHS2~Q2{Q2gQ!s/&7!s/'m!s/'q!s/'t!s/'wg00HPS30Q2{O1O3S31O3!s$'S3!|-%<PS3!s5$4!uA,2f1O2S35Q1ef@f1!ug,i201rpB1120!|q'i211RpB0121O2f!sk->Q1hO2Q!#;33?Q!#:e$x!s>5!#8T=?Q1~O2Q!#7e3?!z#$Q!#733?Q2<O2Q!#6:3?Q2CO2Q!#5@3?Q2LO2Q!#4+0?Q2VO2Q!#3^4!sa0@!uG:@!uG@@!uG:@!uG:@!uG:@!uG:@!uG7@!uG9Q!#5x,Q2YQ!#5n&!#4>'BQ2`f@Q!#4R0Q!#4M,@!#4M+Q!#3}$!~o/!~e/@!~e/!}z+!}b+@!}bB!}=%C!}=42zQ2{Q!{'+!zz%D!zz/!zu1!zp+0!v<,B!x7:C!x7@C!x7:C!x7:C!x7:C!x7:C!x77C!x7:!s_/D!u,@D!u,:D!u,:D!u,:D!u,:D!u,7D!u,7!z<DFQ2`fD!z<>D!z<LD!z<AD!z<HG!z<IH!z<QF!wu@G!wu:G!wu:G!wu:G!wu:G!wu7G!wu8!s]/H!te:H!te:H!te:H!te:H!te7H!te5!yZDJQ2`fH!yZ>H!yZLH!yZAH!yZHK!yZIL!yZQJ!wU:K!wU:K!wU:K!wU:K!wU7K!wU6!s[/L!tK:L!tK:L!tK:L!tK7L!tK3!xxDNQ2`fL!xx>L!xxLL!xxAL!xxHO!xxIP!xxQN!w;:O!w;:O!w;:O!w;7O!w;4!sY/P!t1:P!t1:P!t17P!t11!xDDRQ2`fP!xD>P!xDLP!xDAP!xDHS!xDIT!xDQR!vy:S!vy:S!vy7S!vy2!sW/T!so:T!so7T!so/!whDVQ2`fT!wh>T!whLT!whAT!whHW!whIX!whQV!v_:W!v_7W!v_0!sU/X!sU7X!sU,!w4DZQ2`fX!w4>X!w4LX!w4AX!w4H[!w4I\!w4QZ!vE7[!vE,p,3HGXg01=0!#l7'Gp,1Ep,1Np,1C!v,&6!up$PQ!s;$GO2S3!s8%M!#Td$G!#Xj%22O1O1S37O2S38Q1]O2S39!vT'Kg0065S3:!sX%}O2S3;!#Z,$3<!#\j$>QS3=!ws%!t[&g00F:S3>Q!s%'g00FYS3?!t8%@O1S3AO1S3BQ3:g01?YS3C!#[2+!#a{':O1S3DO2S3EO2S3FO5S3G!th$FQ1Mg01A4Q1XO1S3HQ!sg,O2S3IQ1P!s9-Q1XO2S3JO2S3KQ1FQ!u#-!v++}O2Q!u&-Q3BO1S3LO1S3MO1S3NO1S3Og01AQS3P!t<+5S3Q!tb+Q1NQ!sB-2S3R!tX$!s9+!v~&SO2S3T!tX:2vO2Q!v:'BlS3U!sd+!v#%VO5S3W!u>;RQ2!ty$XO2Q3Op,1EO5S3Y!tr/!s;$2S3ZQ1Pp,1E!td&[O2S3\!s~:3D!td$g01DES3]!uv/^!uv1]!uv/_!uv$]!u82`O2S3a!uv;3!u0'NO5S3b!u02NO2S3c!u0%N!u0&dO2S3e!sv;E!sv'CO5S3f!sv2CO2S3g!sv%C!sv&hO2S3i!w$=!#b2+8O1S3j!{?%kO1S3lO2S3m!x-%Q!#cI,!uo%nO5S3o!tP,3H!sJ-O2S3pQ1P!s]/!zx%qO2S3r!|~%Eeg01GD!sH'p,1Eg01H`S3s!w//1RQ1u!sz%t!u6%O4S3u!sj%I>S3vg01J]S3w!sp-N!sP&3S3xQ!sH$L8S3y!sH-C!sH,zO2S3{O2S3|O2S3!~z$~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>!#8^C_Q2`f]!#8^=]!#8^K]!#8^@]!#8^G`!#8^Ha!#8^G36Q4!up$39Q4=!v&DcQ2`fa!v&>a!v&La!v&Aa!v&Hd!v&Ie!v&I!uy$1FQ3<Q4<!v&DgQ2`fe!v&>e!v&Le!v&Ae!v&Hh!v&Ii!v&I!uy$1FQ3GQ4;!v&DkQ2`fi!v&>i!v&Li!v&Ai!v&Hl!v&Im!v&I!uy$1FQ3KQ4:!v&DoQ2`fm!v&>m!v&Lm!v&Am!v&Hp!v&Iq!v&I!uy$1FQ3QQ49!v&DsQ2`fq!v&>q!v&Lq!v&Aq!v&Ht!v&Iu!v&I!uy$1FQ3TQ48!v&DwQ2`fu!v&>u!v&Lu!v&Au!v&Hx!v&Iy!v&I!uy$1FQ3WQ47!v&D{Q2`fy!v&>y!v&Ly!v&Ay!v&H|!v&I}!v&I!uy$1FQ3YQ46!v&Cp+01@Q2`f}!v,>}!v,L}!v,A}!v,Gp+01A!v0Hp+01B!v3I!v&$1FQ3\Q45!v3GDQ2`!t-$!v6=!sE,!v9F!sS$!v<@!sH,!v?FE!v?LF!v?I!v6$1FQ3^Q44!v?GH!v?&F!v?AF!v?OF!v?DF!v?KI!v?LJ!v?I!v6$1FQ3aQ43!v?GL!v?&J!v?AJ!v?OJ!v?DJ!v?KM!v?LN!v?I!v6$1FQ3bQ42!v?GP!v?&N!v?AN!v?ON!v?DN!v?KQ!v?LR!v?I!v6$1FQ3eQ41!v?GT!v?&R!v?AR!v?OR!v?DR!v?KU!v?LV!v?I!v6$1FQ3fQ40!v?GX!v?&V!v?AV!v?OV!v?DV!v?KY!v?LZ!v?I!v6$1FQ3iQ3~!v?G\!v?&Z!v?AZ!v?OZ!v?DZ!v?K]!v?L^!v?I!v6$1FQ3oQ3}!v?G`!v?&^!v?A^!v?O^!v?D^!v?Ka!v?Lb!v?I!v6$1FQ3rQ3|!v?Gd!v?&b!v?Ab!v?Ob!v?Db!v?Ke!v?Lf!v?I!v6$1FQ3uQ3{!v?Gh!v?&f!v?Af!v?Of!v?Df!v?Ki!v?Lj!v?I!v6$1FQ3xQ3z!v?Gl!v?&j!v?Aj!v?Oj!v?Dj!v?Km!v?Ln!v?IxQ3zg01MVp!$b#A!$`f'ra!$aY-p,2HHO<!ur$FQ1Mp,1K!sF$O2S4?!s7$2sp!#sI,tO1S4@O2S4AO2S4BO2S4C!se+!#lo$SO2S4D!#uo'!$U}12!$R=22lO1S4EO1S4!#Hb&!s$+S4GO2S4HQ!t=%IO2S4J!t='PQ1Ng01O8S4K!$Nu%2S4L!tG%Q!s:'Q1a!$_<$PFS4M!$_~%O2S4NO2!s}&OO2S4P!u</g01QfS4Q!s},R!s}'!s:&Q!sf-!ug$T!sf2S2S4U!sf,V!sf'U!te2T>S4W!te-X!s}+YO2S4Z!s}/Q!$QV'2S4[!sx&!s:'Q1dO2S4\!sd&]O2S4!#sP0!$Y&&O2S4_!sd'!$Y>02D!w=%`O2S4a!sq&bO2S4c!uV2UaS4d!yy$!sw%e!uW'!s;'Q20g01VmS4fg01WMS4g!$VI$WmQ1Z!uh'!sb$hO1S4ig01YN!sA3jO2S4k!tW&lO2S4m!tT/[1S4n!tT-oQ1P!tT$!s;'g01\<S4p!tI%]T!t-3qO2S4r!t-&sO2S4tO2S4uO2S4vO2S4wO2S4xO2S4yO2S4zO2S4{!$&h$4CQ4!#7^F21!#4E%o!#4E@o!#4ENo!#4ECo!#4EI22!#4EJ23!#4EG!v6%1FQ4JQ4!#7^F25!v?%23!v?@!sE&!v?I23!v?C!sH&!v?F6!v?L7!v?I!v6$1FQ4PQ4y!v?G9!v?&7!v?A7!v?O7!v?D7!v?K:!v?L;!v?I!v6$1FQ4TQ4x!v?G=!v?&;!v?A;!v?O;!v?D;!v?K>!v?L?!v?I!v6$1FQ4ZQ4w!v?GA!v?&?!v?A?!v?O?!v?D?!v?KB!v?LC!v?I!v6$1FQ4^Q4v!v?GE!v?&C!v?AC!v?OC!v?DC!v?KF!v?LG!v?I!v6$1FQ4cQ4u!v?GI!v?&G!v?AG!v?OG!v?DG!v?KJ!v?LK!v?I!v6$1FQ4mQ4t!v?GM!v?&K!v?AK!v?OK!v?DK!v?KN!v?LO!v?ImQ4tg01_3!#KDeMQ1NQ1DO2S4|!s4$Dp,1KO2S4}O2g01`N!t3^AO<Q1P!sz+g01ak!u&j!sO'O2S4~Q1M!s6'Q1R!$sp$50O2S51!tD$cJ!u;cF!$BG$dgQ!%+9%!vD&52O2S53!#Np51Q4EO1S5!tZ$5O2S56O2S57O2!#G9$fAS58g01f`S59g01g7S5:Q1KQ!s~%;g01gWS5<!s9%f1Q4ff0O1O4g01h7S5=O3S5>g01iYp!%3U<p,1L!$=F%f!ty$?Q4ff1O1p,3HGAg01k<!seB!$G}9!v3%KQ1KQ59Q5;Q!ty,f0O4Q5=O3g01l]S5@g01mm!t5BO7S5AQ5?f1!{g'i221w!{l$2i231o!s1$3S5B!|Q$!${i%!$C=$NO3O1S5CQ5@Q5A!s:$3t!}$-g00I0S5DQ1KO1!s_$?Q!s4&O1S5EQ!$><+g01oPS5F!sF'f!y^$GO3S5H!t,+NQ20Q4fg0202f1O1!#O-%3O1O2S5I!u8,41l!u,$4Q1!sx+Q1JQ5EQ!$?5+Q!t,%J!t,+CQ!sj,!se&5Cg021PS5K!#U7'E!tB,Q5!%5E$!vp'E!#4B+!#3E$S5L!t+%!x{'4O2Q4ff3O1O3f0Q5BQ5Lf1f7Q4ff6O1f5O3i252_HpB0125i262AG!s2$6!xO$2n20110!s#$12!s/&i271HpB2127O:i283Hin!sZ$8!s+$!#4s$3!yI$8Q5>Q5@g021j!xq&S!u4'!y9-O6S5MQ!zt+!v302!y#%!{0$Sg023<!~>'3RNG!zu:7!x|$24YS5N!sU3Q37O4S5O!wr$C!#X7$Q3tO2Q!sR4!yv$4!t[+!#7~%!xO'5H!sX5NQ5I!sX-!y%25J!sX5C!sX5!xt$69S5P!tX-1N!v5'!xZ'Q!#;|FW!#;|%U!#;|@U!#;|NU!#;|CU!#;|JX!#;|KY!#;|G!xE$g027AS5Rg028T!#8\'!xg'S!sH%9d!s@13S5T!wr$P!yA13S5Ug02;A!s=4VO2S5WO2S5XQ!wSI[!wS&Y!wSAY!wSOY!wSDY!wSK\!wSL]!wSE!sB%f0Q5SQ5X!vx$TQ5W!vHJ_!vH&]!vHA]!vHO]!vHD]!vHK`!vHLa!vHO!v?$1FQ5UQ5V!vHJc!vH&a!vHAa!vHOa!vHDa!vHKd!vHLe!vHO!v?'!~%$<cS5Y!$XK$0Q37!$`G$5ZO2S5[!uZ$M!s<$QQ1SQ2!u&$!vw$KQ1K!s/,!v&&KQ3:f1Q1\O2Q1N!ux%!s>+0!s>2Mf!%M\$!%L6&38f0O2g02>;!wr%memf1Q1jf0f1O2S5\O4!uJ'i293RHI!uQ$9O2i2:3RLO!s5$:O2O2S5]!sy%Q!#E%$^f6Q5[Q5]g02?PQ4hO1S5_!#IQ%4iO2S5`g02@5S5aQ!$_'25b!sO&!s?,O2!s9'!sG$c!s4'V!w,'!s+%S5dg00:kS5e!#iD+2?O2S5fQ4!tN'!s7%g!s4'=!sQ3h!s{3iQ5a!$c9-!tS%j!tS'!$ce,Q!ti,F!sl3kg00<hS5lQ1SQ4@O2S5m!#=g%1SO2S5n!v>'@O!%PV$NQ4A!sl3o!#M6&!sY$pg00=PS5qg00=lS5r!t&%!#F/$!#A5$;2Ha!wo$;S5sQ5pQ5q!t6'!t'/!sF$tQ!tl%2>O2S5uQ!ta+!s7%v!td&!vE%w!tg1x!t&&!tR%2>!tR,!tL'y!sH'g!tD1z!tD&!#KY${!tD,55!v#+56!v#3|!t>055!t>5}!ud0!sh0!sF$~!tF&3DO2S60!tF,3D!tF+!xY$61!tI062!tI03D!tI463!sH'c!tA064Q5eQ!%Jf&65!v|'PO2S66Q!zR,Q!ud267Q5ep,1S!s`&8Q4D!sU-=!sA-9!sa3:!tB$9!sE&;!sZ'9O2S6<!sk-@!s_3=!s_$n!|&/6>Q4[!tG/!sF1!sh3?Q5eQ1jQ4\!#KR,6@!sr&A!sl&6@O2!sz0!sH&!st3B!st'a!st/C!st&D!st'C!st3!sH'E!sw3F!sw'H!sw/G!sU&H!sw'G!sw3!sH'I!sw3JQ5a!$h#36K!sa'd!#3/7nO2S6L!so1M!zY&1WO2S6N!zY,1W!zY+1X!tM3O!zV01W!zV5P!{y0!sh0!sF$Q!tF'\O2S6R!tF-\!tF,]O2S6S!tI1T!tI1\!tI5U!tI1!sk$V!tL1WQ5ap!$t{'6X!sR%!#:S$S6Y!sa'}!#8\+;O2S6Z!tY1[!|9%!wk'\Q6Y!|92!sA']!v_3^!y#&38!y#/_!sU&`!y#'_!y#3!sH'a!sw3b!|Q$!%Wb%6!xa'2FO2S6d!sj-G!s_3ep-0p-0Q1KQ30g00AhS6fO1Q5DQ6fO1g00InS6gQ1Kf!tr$hg00JLS6iQ1K!sE$JjS6jg00KNS6k!s;'L9S6lg00LXS6mQ6mg00M8S6ng02@fS6oQ!sQ&Q6lQ!sG$Q6ng00TdS6p!sB92AJS6q!sB7f3O6S6rg00N<S6s!t%:N`S6t!$zj$RXS6u!s1%S;S6vQ1KQ13O2S6wQ!s?'OnS6x!v3$7O2S6yQ!s4%!yF%zO3O3S6{g00UHS6|!sC'wO2S6}O4g00QVS6~O7O7Q!uG9Q!uB:4O6S70Q!u=9Q!u8$Q6{Q6|g00OKS71!s7$!tM%SO2S72Q10Q54O1O3S73O4Q!tU%O7g00R6S74Q6mO1!t/Bu!s+$wQ6yO3S75Q6|Q!sr+S76O8g00VV!sh,nO2S77g00W8f0f2g00WjS78Q2|g00XdS79O2S7:Q1J!s9%YDf0f2O2Q79O3dg00Z!z?$1Nf1O3O4S7;i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1!~b$?i2@4__p!s4%@i2A4__p!#GU$A!{U,5KQ1Ff1Q1MQ20f0Q5ZO2S7<!x5$O2Q1Ff!~\$7<Q56!#Es$!sQ&1!y'%7=!#>%2?!s+$@!s+$Af0!}&$!%h`s!s%2!se2l!#Kj%1S7>O1S7!#v+&!s$\S7@!#IC%6Yp,1GfNO4i2B7__arith!wE$Bi2C7__sat32!s7$Ci2D!s7&3!s7$Di2E!s7&4!s7$Ei2F!s7&5!s7$Fi2G!s7&6!s7$Gi2H!s7&7!s7$Hi2I!s7&8!s7$Ii2J!s7&9!s7$Ji2K!s7%40!s7$Ki2L!s7&1!s7$Li2M!s7&!tx%Mi2N!s7&!tx%Ni2O!s7&!tx%Oi2P!s7&!tx%Pi2Q!s7&!tx%Qi2R!s7&!tx%Ri2S!s7&!tx%Si2T!s7&!tx%Ti2U!s7%5!tx%Ui2V!s7&!tx%Vi2W!s7&!tx%Wi2X!s7&!tx%Xi2Y!s7&!tx%Yi2Z!s7&!tx%Zi2[!s7&!tx%[i2\!s7&!tx%\i2]!s7&!tx%]i2^4cstr!s4$^!|B$5i2_3WG'!s3$_!#d0<Q5^g02An!#n-Vp,2HAp+02!#R}$p+02c!#\C%!#TV$5_Q5`Q5bQ5dQ5fQ5iQ5jQ5kQ5mQ5oQ5sQ5tQ5uQ5xQ5yQ5zQ5{Q5|Q5}Q5~Q60Q62Q63Q64Q65Q67Q68Q6:Q6;Q6=Q6>Q6?Q6AQ6BQ6DQ6FQ6HQ6JQ6KQ6MQ6NQ6OQ6PQ6QQ6RQ6TQ6UQ6WQ6XQ6[Q6\Q6^Q6`Q6bQ6cQ6e!#<6$Q!#<1-Q6hQ!#;u%Q6j!#6u8!#74?!#8+$NO2S7Ag00UoS7BQ6w!#76'CQ!#7|G7AQ6|!s^/DO8Q77Q7;!xZ$<!s+$=!s+$>!#6F$S7E!tI$PQ1Nf0O2S7!#t/%f1O2S7G!#5Q-S7Hf0p,1Gp+02SO!zr%B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#jR$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!wz3g02CGS7I!vj&!x+'!v}B7BQ6y!v}&!vx;!#OU&7O2f!~Y%BS7Jf0f;OEQ5RQ2Z!{g%!#ep&g02Ce!s<&!#ED$37g02EAS7K!z'$:Q20Q3;Q3:!#[''7LO2!#F<%K!#ZE$f0!%<^$7Mi2`1z!xM$`S7NQ!sk%1N!sP+!sw%f0Q!sk-NO3!sX%Q78!zJ,OQ3;!$=I$6!tK$8!sT$g02E_!tv&Q1}O3O6!}r~!}rq7EQ!{+/T!{+~!{+y7Jf0O8g02F>S7P!yL2!yb$GRp!&15Hp+02gp+02f!sj$Q!%:,%np+02cfDQ3lQ3Bg02HlS7QQ!&0s%!sV+dO3S7RQ1FQ!&0w9!sP$O5Q!&0u,!s9%3O2Q5!zJ$!#|E,!z_$cO4!s7,3lQ4f!%B=$7SO4S7TO3S7U!sa7}Q1}O4Q!sH%V!sH62v!t'%!sH%W!sH63X!sj/X!sH7D!sj/Y!t473!sj/Z!sH7E!sH/[!t47l!t4/\g00ZOS7]O2S7^O2S7_O2S7`O2S7aO2S7bO2S7cO2S7dO2S7eQ!wYDg!wY5g!wY$7Q!#Rs&O!s;%1O2S7fQ1P!s8,Q1XO2Q7eQ!s>/!%?f&!sh-!#jn&i!#E6$gO2S7hQ1PQ7gQ1]!si&!s7$!sQ+jO1!%Fv%Q7QQ3IQ3JQ7e!s/'QQ3RQ3S!s8$!s/%QQ3ZQ3[!s8$!s/%QQ3_Q3`!s8$!s/%QQ3cQ3d!s8$!s/%QQ3gQ3h!s8$!s/%QQ3pQ3q!s8$!s/%QQ4?Q4BQ7e!s/'QQ4DQ4I!s8$!s/%QQ4LQ4O!s8$!s/%QQ4RQ4!tp$!s/&QQ4VQ4Y!s8$!s/%QQ4[Q4]!s8$!s/%QQ4_Q4b!s8$!s/%QQ4eQ4l!s8$!s/%QQ4oQ4s!s8$!s/%QQ4|Q4}!s8$!s/%QQ4~Q51!s8$!s/%QQ53Q57Q7e!s/'Q!y,>3RO5S7i!y023RO3Q7eQ!s?5SO3g02IIS7jQ7UQ7dQ7jQ7VQ7c!s/$WQ7b!s/$XQ7a!s/$YQ7`!s/$ZQ7_!s/$[Q7^g02IcQ7\Q7]Q78Q5;Q7TO2!%}@+!s$%i2a3H44pB012ai2b3H4!#:L$bfZO5i2c3H4!#Ob$ci2d3H4!#O}$dfoO5i2e3H4!#\$$ei2f3H39!s3$ffnO5i2g3H3!$'E$gi2h3H37!s3$h!sD%i3H36!s7$ii2j3H35!s3$jfmO5i2k3H3!td%ki2l3H3!td%lflO5i2m3H3!td%mi2n3H3!td%n!t$%o3H3!td%oi2p3H2!td%pfpO5i2q3H!$,'%qi2r3H2!td%rfrO5i2s3H2!td%si2t3H2!td%tftO5i2u3H2!td%ui2v3H2!td%vfvO5i2w3H!$-#%wi2x3H2!td%xfxO5i2y3H2!td%yi2z3H1!td%zfzO5i2{3H1!td%{i2|3H1!td%|p+01FO5i2}3H1!tg%}i2~3H1!tg%~p+01LO5i303H1!tj$30i313H1!tj$31p+01RO5i323H1!tm$32i333H1!tm$33p+01XO5i343H1!tp$34i352H!to$35p+01^O5i362H!tq$36i372H!tp$37p+01hO5i382H!to$38i392H!tn$39p+01nO5i3:2H!tm%:i3;2H!tl%;p+02aO5i3<2H!tk%<i3=2H!tj%=p+02`O5i3>2H!ti%!#H'$!#LE$O5!$8O%7TQ5=O3eO3!#LX~!#LX~!#LXH!#KsQ!#\w'!#_r$lO2S7kO3S7l!#]p&!#L1Cm!su$!$b,'0f1!sn&nO2S7o!#L20p!#D++U!#D+~!#D+w!yO~!yOA!yC/!y[/!#S%~!#S%/!#c%%1!s2$2Q1<O3S7q!#RG'rQ!#c}M7l!#Sx&cO2S7sO3S7t!t,$q!z2J!sc$!#b3%!#a`$u!#nE$7v!s>%Q7n!t+$!s<$!z?/!z<,Q!z<~!z<y!uP%3mQ7S!uP&efwOC!%^;%+02f!#Jb'O5g008QS7w!#tr0!zD0!y93!#T;U!y#,0Q1:!#j1$x!#TNB61!#TF&i3?6__sat!s6$3?i3@!s6%1!s6$@!$-m$6LQ1PQ3nQ3EO2O2S7yg02J=S7z!#I'%!#T/&3nO3S7{i3A1vpB013AS7|Q3n!#S[%3nO2S7}O!%>[$KQ7|!$0_'7!%#pF2m!$4a%k!$4a@k!$4aNk!#g,%!$4a<!sH%!$4aEn!$4aKo!$?zG1KQ7{!#Wf%3n!s+$!z$'n!z$%f0O!#?I$`f!$HF$6!sI,m!sI&1O5!sj0!$S%&!#^,$~Q1Pf0!#|L$80O2S81!sw+2f1!%p,%!sV$2O2S82Q1Pf2!xx&p+02lQ!&^-KQ1Dp+030!ux$!u<$O!%p'$2JWS83Q2Z!#mc91!#mQ;2T!#l:184O!#lO485!#nd<1Q84O1S86!s\57!t]<!sT78g02K^!uu>O6S89!vC1Q1d!v0,O;!v'%M6S8:!vqQ1!sl$g02NNS8;!st%1g02OnS8<!s5,QLS8=!s5&!{e&oO1O?!$:J+4M!sE'!$}'+!$:i,4W!sE+W!sE-!sB$1b!t$+!&^f&!|C'!~:F34!~:%32!~:@!sE&!~:I32!wd&!~:<!sH&!~:E35!~:K36!~:H!{U%85Q87Q88Q!y/:2!xK$!y/$Q!y&S4p+033Q!x}$32O1Q!xx$!s0%=!s0'!vF,!xs3!sE$!xs=!sE%!xs9!t$%!xs4!u:V5!u?$!u:&3!u:+3!u:+3!u:+3!u:73!u:A3!u:>3!u:5!{,G8!{,&6!{,A6!{,O6!{,D6!{,K9!{,L:!{,I!x?R7!us%!x?%5!x?+5!x?+5!x?+5!x?76!x?A6!x?>6!x?5f1!u7T9p!xS$!u7%7!u7+7!u7+7!u7+7!u7&g02RjS8>!#=-$39!%4r,!&_5%3>Q3?O1Q4pQ1K!t&&8O1O2g02T3S8?!s=2O7!|[$!sx-!%4m&1SQ3@!sn'<!sW+Q!si&<!si>U!si7=!si4=!si1g02UKS8@!sn+!$I7&!va&1S!v+&8O!#?3$g02V\S8A!sW'!sN$!sJ-4!sJ%WkS8B!sG83!sG%YNS8!#?_Q:!tp%!sq,<g02ZjS8D!sU$!w$,!vG,!uf,!s]-5!{o'!~sK!%%<%3!%%<@3!%%<N3!%%<C3!%%<J3!%%<K3!%%<H!yl+;!{QI:!yv/!s8,!za2<!{L?;!{L4;!si9!{L=;!{L4!si/!{G'<!{G<;!{G&Q!{B+<!zy/;!{B&Q!{=%!sB4!x6$!{8S!tu$<!sl-<Q!{31;!{3+;!{3+;!{3+;!{34!vL/=!w7?<!w74<!w76=!w7?<!w74<!w76=!w7<<!w74=!vs/<!w71!sB4!w7X>!ta%!sl,!w73<!w7+<!w7+<!w7+<!w71!#3BF!%2?%3!%2?@3!%2?N3!%2?C3!%2?J3!%2?K3C!#3BP?!z<?>!z<4>!z<6@!z<??!z<4?!z<6@!z<<?!z<4@!yx/?!z<1!sB4!z<XA!ta%!sl,!z<3?!z<+?!z<+?!z<+?!z<2!vJ/A!vJ?@!vJ4@!vJ6A!vJ<@!vJ4A!v-/@!vJ1!sB4!vJX!sq%!sl-!vJ3@!vJ+@!vJ+@!vJ+@!vJ/!}^G!%9^%3!%9^@3!%9^N3!%9^C3!%9^J3!%9^K3G!}^QC!yO?B!yO4B!yO6D!yO<C!yO4D!y3/C!yO1!sB4!yOXE!ta%!sl,!yO3C!yO+C!yO+C!yO+C!yO0!u]/E!u]<D!u]4E!uA/D!u]1!sB4!u]XF!ta%!sl,!u]3D!u]+D!u]+D!u]+D!u],!|+G!%?K%3!%?K@3!%?KN3!%?KC3!%?KJ3!%?KK3!%?KH!xb+G!xb<F!xb4H!xF/G!xb1!sB4!xbXI!sq$!sl-!xb3G!xb+G!xb+G!xb+G!xb-!u//I!tk/H!u/1!sB4!u/XJ!sq$!sl-!u/3H!u/+H!u/+H!u/+H!u/'!ziG!%Cu%3!%Cu@3!%CuN3!%CuC3!%CuJ3!%CuK3!%CuH!x4+K!wp/J!x41L!sB/K!x4[M!sq$!sl-!x43K!x4+K!x4+K!x4+K!x4+!tf+M!tf/L!tf[N!sq$!sl-!tf3L!tf+L!tf+L!tf+L!tf%!yrGQ!yr&O!yrAO!yrOO!yrDO!yrKR!yrLS!yrI!wk$O!wk/N!wk[Qp+03P!uj-!wk3O!wk+O!wk+O!wk+O!wk&!tHVR!tM$!sn&P!tH6P!tH+P!tH+P!tH+PO1O!&>-F3U!y3&S!y3AS!y3OS!y3DS!y3KV!y3LW!y3I!wMRT!us%!uN%R!wM$1Fg02\CS8E!sG$O1Q1F!s{&!s6+g02]aS8Fg02^nS8G!t7A!vU-8!wZ$!so%3!so%`GS8H!s8$Q52p,1KO3!vA$!%JK$A!u@%f0O1Q74Q1@O1S8IO3O1S8J!sK,+03Vf1O1Q!sB%!vD%i3B1xpB113B!vG%!yy2T!yy+T!yy+T!yy+T!yyKY!yy&W!yyAW!yyOW!yyDW!yyKZ!yyL[!%7ZM!y4%V!y42W!s6$Q8FQ!y&JV!y&'X!se%!#4t$!x}$W!x}0!x[2Y!x[4!xV0!tb/X!tbSW!tb'Y!se%!tb-X!tb?Z!tb>!z82X!z8+X!z8+X!z8+X!z8K]!z8&[!z8A[!z8O[!z8D[!z8K^!z8L_!z8M!xG,Z!xGSZ!xG'\!u=%!xG-[!xG?]!xG?!tPP[!tP']!tU$!tP/\!tP?^!tP<!yo2\!yo+\!yo+\!yo+\!yoKa!yo&_!yoA_!yoO_!yoD_!yoKb!yoLc!#5%N!x5L]!x5'_!wc$!x5/_!x5?a!x5=!sg+`!sg?b!sg:!xt2`!xt+`!xt+`!xt+`!xtKe!xt&c!xtAc!xtOc!xtDc!xtKf!xtLg!xtO!wL$b!wL?e!wLIc!wL+c!wL+c!wL+cO1O5g02aQ!$3zF!u=$dfb!#B~&b\S8K!s_/!sK%!z{'+03dO8!sQ%cmS8L!#QE%!sH%!sD$4!sD%e=S8M!s8%!#C_%fZS8N!sV-p!sV,!|1$!to'+03e!{`/!t&$g02giS8O!s?0!&65/!vo7g!#=d?!s$'!sx$!uk4f!uk/e!uk$Q!uf+f!uf'e!u6&!ua$e!#9/%N!sL-p!sL/!u\1f!uC/!sx$Q!uW1f!uWDh!uWF!}HGj!}H&h!}HAh!}HOh!}HDh!}HKk!}HLl!#L<H!x\4h!x\/g!x\2i!x\'h!x\/h!x\2i!se'h!x\8i!xH/i!x\6i!x\Dk!x\G!u//j!u/'i!u//i!u/2j!u/'i!u/8j!ts/j!u/6j!u/Dl!u/D!zcGn!zc&l!zcAl!zcOl!zcDl!zcKo!zcK40!zcI!x4'l!x4'k!x4/l!x42m!x4'l!x48m!wx/m!x46m!x4Do!x4E!tl+m!tl2n!tl'm!tl8n!tX/n!tl6n!tlC!vs$!tl?!yxF42!yx%40!yx@!sE&!yxI40!yxC!sH&!yxE43!yxL4!yxI!wq$o!wq141!wq&40!wq741!w]-!sR$!wq241!wqD3!wqC!t]/2!t]'1!t]82!tI/2!t]62!t]D4!#UJ@!yNF6!yN&4!yNA4!yNO4!yND4!yNK7!yNL8!yNI!wb'4!wb'3!wb85!wN/5!wb65!wbD7!#Z-B!tB36!t-/6!tB66!tBD8!#TE>!x|F:!x|&8!x|A8!x|O8!x|D8!x|K;!x|L<!x|I!wG18!w3/9!wG69!wGD;!#XfB!sn$:!t&6:!t&D<!#S1<!xIF>!xI&<!xIA<!xIO<!xID<!xIK?!xIL@!xII!vs$<!w/6=!w/D?!#W:D4>!slD@!#Rq:!wsFB!ws&@!wsA@!wsO@!wsD@!wsKC!wsLD!wsN@!vqDC!vq:!wW%!+JoB!vw$!#UY&i7S8P!sz$!#?&$!%BB&4Cp!#Tb$jUS8Q!vy%!sB,!$P6+4N!sB5Q!sB>!$9r&4X!sB4!ul/!sB4!$1L%g02k_S8R!sG%1!$t|$M!&ct+f1O2S8S!${3%!+4K$8TQ4kO2S8U!%O^%2O2S8V!%Ka'4Hf4f3!&6Y&S8W!vq+000i3C4len'!w#$Ci3D2P!s2%D!v^%lmS8X!tu+!+IO'DO2S8Y!s6$!w:$O2S8Z!u'$g02nDS8[!w:-!u=,n!u=0\Q1MQ8TQ4rO2S8]Q!th1!t`%!tZ/ogS8^!wf5!~R%^!w'5!s?0!&gW+4jO3!%|2&qO2S8_!sK&D!to,Q4q!{4'!{-'!s$5!~@GG!~@&E!~@AE!~@OE!~@DE!~@KH!~@LI!~@IP!tM&!{F0F!#7E$!|u3F!|u>F!|u>F!|u>F!|u>F!&'T+!|p18SQ8UQ!|A/K!|A1`!zW>Q!|-+FQ8YQ!{m&Q!{h%F!{h/8\Q8]Q!ssB^!v85!{--F!{G;F!{G3!{<+G!{<S!vQ/G!x$9G!x$>G!x$>G!x$>G!x$>G!x$ML!x$1a!x$HG!x$5G!x$6a!x$EG!x$;G!x$;G!x$<H!x$P!#4<FK!#4<%I!#4<@I!#4<NI!#4<CI!#4<JL!#4<KM!#4<G!yV+I!{,9J!{,>J!{,>J!{,>J!{,>J!{,MO!{,1b!{,HJ!{,5J!{,6b!{,EJ!{,;J!{,;J!{,<K!{,Q!vO/K!wg>K!wg>K!wg>K!wg>K!wgMP!wg1c!wgHK!wg5K!wg6c!wgEK!wg;K!wg;K!wg<L!wgN!#3lFO!#3l%M!#3l@M!#3lNM!#3lCM!#3lJP!#3lKQ!#3lPM!zl>N!zl>N!zl>N!zl>N!zlMS!zl1d!zlHN!zl5N!zl6d!zlEN!zl;N!zl;N!zl<O!zlO!vM/O!wI>O!wI>O!wI>O!wIMT!wI1e!wIHO!wI5O!wI6e!wIEO!wI;O!wI;O!wI<P!wIL!#35FS!#35%Q!#35@Q!#35NQ!#35CQ!#35JT!#35KU!#35PQ!zN>R!zN>R!zN>R!zNMW!zN1f!zNHR!zN5R!zN6f!zNER!zN;R!zN;R!zN<S!zNM!vK/S!w'>S!w'>S!w'MX!w'1g!w'HS!w'5S!w'6g!w'ES!w';S!w';S!w'<T!w'J!~QG!&kS%4!&kS@4!&kSN4!&kSC4!&kSJ4!&kSK4Y!~QQU!z0>V!z0>V!z0M[!z01h!z0HV!z05V!z06h!z0EV!z0;V!z0;V!z0<W!z0K!vI/W!ve>W!veM\!ve1i!veHW!ve5W!ve6i!veEW!ve;W!ve;W!ve<X!veH!}mG!&qm%4!&qm@4!&qmN4!&qmC4!&qmJ4!&qmK4]!}mQY!yj>Z!yjM_!yj1j!yjHZ!yj5Z!yj6j!yjEZ!yj;Z!yj;Z!yj<[!yjI!vG/[!vGM`!vG1k!vGH[!vG5[!vG6k!vGE[!vG;[!vG;[!vG<\!vGF!}1G!&xV%4!&xV@4!&xVN4!&xVC4!&xVJ4!&xVK4a!}1Q]!yLMc!yL1l!yLH^!yL5^!yL6l!yLE^!yL;^!yL;^!yL<_!yLFg031Bp!$nqA!'=?D5Y!$T^&2S8m!s8%!#d\&2S8n!sJ&!uR/2S8o!s='!'bF-S8p!s='!#@t,2S8q!s=&!u~/2S8r!s='!xP-2S8s!sh$!v8/2S8tO2S8uO2S8vO2S8wO2S8xO2S8yO2S8z!$'9%mQ8!'ZgF4!'qy%4!'qy@4!'qyN4!'qyC4!'qyJ4!'qyK4!'qyH!v6%1FQ8nQ8!'ZgF4!'qy%4!'qy@4!'qyN4!'qyC4!'qyJ4!'qyK4!'qyH!v6%1FQ8oQ8!'ZgF4!'qy%4!'qy@4!'qyN4!'qyC4!'qyJ4!'qyK4!'qyH!v6%1FQ8pQ8!'ZgF50!v?&n!v?An!v?On!v?Dn!v?J51!v?K52!v?I!v6$1FQ8qQ8!'ZgF5!%s#%5!%s#@5!%s#N5!%s#C5!%s#J5!%s#K5!%s#I!v6$1FQ8rQ8!'ZgF5!%n9%5!%n9@5!%n9N5!%n9C5!%n9J5!%n9K5!%n9I!v6$1FQ8sQ8!'ZgF5<!v?&:!v?A:!v?O:!v?D:!v?K=!v?L>!v?IsQ8tg032e!#A+]HQ3Mg034CS8{g034nS8|Q3MQ3OO!'#k$R!,Ky$8}!&_?$8~g035FS90Q58Q1KQ8|Q4fQ1Pg035kQ3MQ8}!&2,%8}O2Q3OQ1!s7'!sg$91O<!&50`!&::$8!ss$2Q7BQ6z!&5$B8~!&5$&O4O>Q8H!vJ%g036MS93!#FZ$g036jQ5;Q3MQ5M!&Yp0NO4O4S94O3g037FS95!sC&94O3O3Q1=!yX$M!$?_,37cS96Q1<f0O2S97!vn%97Q4aO2O2S98p+01Lf1f2!&mg$O2i3E2HxpB013E!s+$BQ1=Q98!$CS-5!$H41!sQ$113Bg038M!yT$!xq++05=!&KC%!&2V'5>Q24!w]$!z|$=!$sB$39j!t&$!sa/>p+01G!sa/?Q29Q3!#p/+!s`$;Kp+05@!s`/?p+01H!s`/@Q2F!tC$L!sF$!sa&<jS99!vg$!s=$@O1Q!&4s,5B!s[%!&4s,!&>[&5:!&4x,5A!sN%p,1G!s}$=F!sg,!wU&!{t&!%N\&5A!wh$>U!%O0'!sRAO6S9:Q1!%M&+5B!sL$!sH-!#MG$B!sB8!#LR$!%;VP5C!td%!sl,!%?}15AO!$xc%!s0%=!s0'!sX,!%O3%S9;g03?0S9<!%Zv'5B!%Zv=!sc$!%Zv/!s8%O7S9!{O$9:Q9;O2S9>Q!sz2!%fR;!sz1<!sz0?!sz$=Q9>O2S9@!sz3!#N%&!%sj=!t+1!s8,!%\x$9?Q9@!&:,$<!&Y,'7!z#0P!z\$Y!v[-1O5p!|=$1F!&f[,!w]%A!xA%!&[v<5C!&a}35C!#8s$!sv2!xZ$B!svDD!sv5DO3!#XzG5!+Y>%5!+Y>@5!+Y>N5!+Y>C5!+Y>J5!+Y>K5!+Y>H!v{-F!vF&!v{BG!v{5GO!,66&!s]=H!s]5HO!+ZWF5!+ZW%5!+ZW@5!+ZWN5!+ZWC5!+ZWJ5!+ZWK5!+ZWH!vb>J!vb5KO3f1Q1F!}V,LQ20Q8YQ2EO2S9AQ3O!,m,'!#X{+3DO2S9B!'=V$9C!'9B$9!|F$!sq61\O2S9EQ3OQ9B!sJ;!&Cd&2JO1S9FO1S9GO1S9HO2S9I!tU/!#8}$!&D<'zO1S9!w5%2S9K!tb&L!tb&M!t>:37O2S9N!tb$K!tbC12!+Ay$9!%Uv%S9PO2S9Q!td$x!sd:2OO2S9R!u0-x!tj&S!tj&T!tFGsO1S9!#yV%S9VO2S9W!w[9!#Cy$X!t3&Y!t3&Z!t3:4`O2S9[!uw$X!tWF1UO1S9\O1S9]!w3'^Q3O!'x+'!si?3k!u5%_O2S9`!u5-4!t|&a!t|&b!#@W-!sj19G!sj%cO2S9d!sj$!up&!&&V0!s$'!t]0MQ!{1%!zb4MQ!zW:MQ!z4%!yX4MQ!yM:MQ!y$:MQ!xu%!x_4MQ!x:%!wk4MQ!w`:MQ!w;?MQ!v{%!ve1MQ!vME!#6GF!%_W%5!%_W@5!%_WN5!%_WC5!%_WJ5!%_WK5!%_WH!v^+O!yR;P!yR;P!yR;P!yR;P!yR;P!yR;P!yR;P!yR;P!yR@P!yR8P!yRG!sm/Q!v2;Q!v2;Q!v2;Q!v2;Q!v2;Q!v2;Q!v2;Q!v2@Q!v28Q!v2D!|\G!%c$%5!%c$@5!%c$N5!%c$C5!%c$J5!%c$K5W!|\QS!y7;T!y7;T!y7;T!y7;T!y7;T!y7;T!y7;T!y7@T!y78T!y7E!sk/U!uo;U!uo;U!uo;U!uo;U!uo;U!uo;U!uo@U!uo8U!uoB!{~G!%e,%5!%e,@5!%e,N5!%e,C5!%e,J5!%e,K5[!{~QW!xt;X!xt;X!xt;X!xt;X!xt;X!xt;X!xt@X!xt8X!xtC!si/Y!uT;Y!uT;Y!uT;Y!uT;Y!uT;Y!uT@Y!uT8Y!uT@!{HG!%f=%5!%f=@5!%f=N5!%f=C5!%f=J5!%f=K5_!{HQ[!xY;\!xY;\!xY;\!xY;\!xY;\!xY@\!xY8\!xYA!sg/]!u9;]!u9;]!u9;]!u9;]!u9@]!u98]!u9>!zjG!%g8%5!%g8@5!%g8N5!%g8C5!%g8J5!%g8K5c!zjQ_!x>;`!x>;`!x>;`!x>;`!x>@`!x>8`!x>?!se/a!tv;a!tv;a!tv;a!tv@a!tv8a!tv<!z4G!%hP%5!%hP@5!%hPN5!%hPC5!%hPJ5!%hPK5g!z4Qc!w{;d!w{;d!w{;d!w{@d!w{8d!w{=!sc/e!t[;e!t[;e!t[@e!t[8e!t[:!yVGi!yV&g!yVAg!yVOg!yVDg!yVKj!yVLk!yVQg!w`;h!w`;h!w`@h!w`8h!w`;!sa/i!t@;i!t@@i!t@8i!t@8!xxG!'3l%5!'3l@5!'3lN5!'3lC5!'3lJ5!'3lK5o!xxQk!wE;l!wE@l!wE8l!wE9!s_/m!s}@m!s}8m!s}6!xBF6!+~%%5!+~%@5!+~%N5!+~%C5!+~%J6!+~%K63!xBQo!w&?60!w&760!w&7!s]/1!s]81!s]4!w_G!,#I%6!,#I@6!,#IN6!,#IC6!,#IJ6!,#IK67!w_P63!vb84!vb5!'oj&!+6&+9eQ7Np+05?Q3sp,1Gg03?KQ2>O1O2g03?i!sR%>!'E7c!+1n'2>O2!$7&B5v!$7&'3O6!v=$K!to&Q1R!-go$!'px$g03@L!,}T/N!u/$@nS9fQ2eg03AQ!sF3S9gO2Q9gQ2|Q!sL$!ytG!&}O%6!&}O4|Q1=f!-cE:!'>-32]O1S9!%{E&!s$0S9i!-`;$9j!st42!+-A,1!s21!s8-3j!s~7!t21k!t2&ln01!+#q$20000!uR,!|%J;!su%m!|+@!'#_J6!'#_K6!'#_F1Q2e!'F$/7Mi3F4hc!'a}$3FS9n!'wt7!'F>%!'wl/O!yV-f0O6p+03?p+03>!zZ'!s8$!'y&$9o!'GH0!+lo'@O1S9pO1S9qg03AnS9r!}`&<Q1iQ3mO1S9sQ3BO4Q5FQ9pg03C4S9t!'Hj$2O!%o2%7GQ1Pf1!'MW&9u!tQ%f!u&%S9!$MWF6!%^;%6!%^;39j!s=,!xvJ@!xv%w!xv@!%^6J6!%^6K6!%^6E!s<$7i3G5R!xi%113Gi3H3Chc!s3$H!x|%Q1JQ9qQ!wX+;Q!wP0Q!wK$Q3n!wL&7y!yF'n!w;&xg03D1S9yg03DRS9zg03E`S9{!sw&>g03FlS9|!v&$g03H6S9}Q1KQ2~!+sa$S!s0%Q1n!s9'!#<U$!s=&!#7l&!sV+GQ30Q1K!vs$!-jj&9~g03HSS:0O3S:1g03I`S:2g03JiS:3O4S:4O3S:5g03L3S:6g03MAS:7g03NOS:8g03O]S:9!-<D0!s%_OO1S::O1S:;O1S:<O1S:=O1S:>O1S:?O1S:@O1S:AO1S:BO1S:CO1S:DO1S:EO1S:FO1S:GO1S:HO1S:IO1S:JO1S:KO1S:LO1S:MO1S:NO1S:!t<$PO1S:QO1S:Rg03PkS:SQ2EO1O2S:T!+XA$:UQ1w!tn$?O1Q:SQ1NO1O4S:VQ2~Q!x+$R9S:WQ79g03SGS:X!sL'!sT/Y!sT%Q:6Q!vR%!tE%ZO1S:[Q1RQ1kO1S:\Q3OQ:TO4S:]!sX-RQ2E!s@$!w5-!sb%^O1S:_O1S:`O1S:aO4S:b!s`'!tc&T9Q:a!t[/c!sG/Q:Xg03TkS:dQ2>Q:aO2S:e!sU/f!tX-7Q:8!st&3lO1O2!vD&g!vD:h!sb'!uw/a!+$s$!sN/i!sE-[Q9P!ud$8Q:R!sK$}!wY%jO4S:k!sx,30Q9zO1O3S:lO3S:mO3S:nO3S:oO3S:pO3S:qO3S:rO3S:sO3S:tO3S:ug03V9S:v!}%'!|c$4GQ2Fp+01e!'fo&e!$1l':w!'i]&4!+O`-9!+OU2:x!'gG&!'g5-!'gM,!'_o-!'gM/!'gA,5eQ!$8'&:y!t8'K!tF0L!tF3z!'nHq5eQ!$;;&:{!tD'B!tR0C!tR3|!s\$!$7<%:}!sN'X!s\0Y!s\3~!w-$!$9#%;0!w-'xO2S;1!s_-S!s_2;2!'il$!+S&'!'ioS!+Of87DQ6rO7S;3!'iS'!+=#D!s+$@S;4!t\&1FQ7~f1O2S;5Q!+<~0!s+$@S;6f0Q!%X@$p+04[O3!'dJ&I8!'d:$77pB213Ii3J!s8'8!s8$Ji3K!s8'9!s8$Ki3L!s8&8!'e&$Li3M!s8'!'e+$Mi3N!s8'2!s8$Ni3O!s8'!tL$3Oi3P!s8'4!s8$Pi3Q!s8'5!s8$Qi3R!s8'6!s8$Ri3S!s8'!u&%Si3T!s8'!u&%Ti3U!s8'!u&%Ui3V!s8&9!u&%Vi3W!s8'!u&%Wi3X!s8'!u&%Xi3Y!s8'!u&%Yi3Z!s8'!u&%Zi3[!s8'!u&%[i3\!s8'!u&%\i3]!s8'!u&%]i3^!s8'!u&%^i3_!s8'!u&%_i3`!s8%20!u&%`i3a!s8'!u&%ai3b!s8'!u&%bi3c!s8'!u&%ci3d!s8'!u&%di3e!s8'!u&%ei3f!s8'!u&%!+Sz$^!'l/f!#Mv$4GO2S;7!+AOH4GO!+AO+;8!#5z%:wQ!#5J+!+ao$RQ9]O1S;9O2S;:!+aw+;9O!+aw'QQ1S!s7$S;;!~63<!+b#/;9!+b#3;=!+b#/!sh0!sF$>!#6}_:yQ!#6Ms:{Q:|Q:}Q:~Q;0Q!#4j,!#4m\o!#5+N6r!+\HI;7O3S;?Q6|Q6}!+]<'!#6';!+^PA!so%!+^,/!'y%H!s_&!'sn,9]O1O3S;@!'x{I!#79$!s+$AS;!+\M=!{l%B!+\M2;B!+\M44GO2!z-3!+\J/S;C!+\M$7@p!,i2$;DQ4D!#84%1jO!+Ug$B!~-$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$fi3g!#4>&!#60$gi3h!s8'!#60$!+\d$^!~z7!}G~!}Gn!}ACp!+%yT6w!+0?52EO2S;EO3S;F!+&+&;G!{yBFQ7BQ;?!}K,!+%cDFQ1Mf0!{N%!tB%HO2S;IQ1PQ;HQ;B!#Sj%!+%Y&SO!+]{$!z_BS;!s;%!zb~!zbYp!z>$O:Q2XQ9pQ9p!#W1%!#T`-?Q!/Ka%3WUS;KQ!#Sp$AQ:1Q:2Q:3O4S;LQ:UO2!~q%!$g@'!#U:&f0O2S;MO!'fg%g03X_S;Nf0O1Q;KQ;L!#LG'2O3S;OO2i3i2bspB013iO2eQ!#UC+Q:4Q:VO4eQ9yQ9zQ:5Q:YQ:tQ7O!#V7%;K!sJ$!sx'S;PQ;PO3!sk4YO4eS;Q!sn-]Q:sg03Y\S;R!sQ+20Q1nQ:\O2S;SQ3OQ2FQ2Ffb!#\y%2!%<@$!tH$2Ff0!#]q&S;T!~4~!~4~!~4G!}+Ag00PoS;UQ!}a+!}/F!x%%HQ;HO3!|nW!|8%!|n~!|n_Q3:!y?$!,Um$aQ1}Q4f!#Z_$;WO2S;XO2S;YO2S;Zg03[0S;[Q2FQ;YQ8{Q1FQ6dQ1P!s8%O2S;!zK$]!s?0!t&/1}O2S;^O2S;_O2S;`O2S;ag03[SS;bQ6dQ;\!s+$`g03\<S;cQ6dQ6dQ78p-0Q6dO2O3Q9!#NW$!+dd$Kf!+Cy$B!s4%!}|%\bQ1P!${{%1i3j1y!sJ$j!sP%S;d!|:%!%#]%2FO2Q;YQ;_g03]@S;e!t-'!s%/Q!t:0!s19Q!sS&!s~$g03]fS;f!td+^IS;gQ1Q!tg&4O2i3k1m!sc$ki3l1n!s1$lS;h!vQ$S!%%M&SO2S;iQ;XQ;^Q!tl9a!tlFa!tl/Q!tg'Q;gQ1a!tb,!t]%!tX'j!w}%Q91Q;WQ1}g03^mS;k!%'c%!s%%4fQ4f!tD:58!t>&!,[f%2!wJ'lQ!%+%$91O<OBOBS;mO<O6S;n!#4M~!#4Mc!#M1$!{&%o!#M%,^!#M%';_!#Lv2p!#Lv0^!#Lv4q!#Lv0_!#Lv2r!#5m`!#Y,S!#IGP1t!#IG$s!#A7'tO7S;u!#J?+!#BLU!#y5$!#B3,v!#B3F!+Dp+!+K~D;w!z~$FQ7~!#JE%4AO2S;xO2S;y!#BQ$Q!+L?&!#BR$zO2S;{Q1PQ;zQ!/l4$!#J_-S;|!#8k$p+04]O2S;}p!#JD~!#JD~f!s+$g!s+$!#J+%O4O3O6O8!#BrE!#Au&[O2S;~Q:\!#B]$OO4Q!#BN+Q!#BI0!+\h$!#3#$!#B;6]!#B;0bQ:rQ!#AF-!%1Z&p,1Gfl!#A=$!#~|$!#=]%!s?$!#A?+<0!#A?~!#A?~!#A?`6wQ;U!+zD+!|4B<1!v^+f0!v\%!{Q$<2!%6+$!#A>I<!#^n$!#A>~!#A>`!y@$;YO2S<4Q;[!s5&!#@u&Y!/,O$!sH'5O2S<6!s@2_O2S<7O2S<8Q;bQ6YQ<5!s+$7Q;cQ6YQ6Y!#@W&Y!#@WA;d!{/'!#<+$!w/$!#@3%Q!#;o%<9!z}~!z}e;oQ;pQ;qQ!#:[x!+Vp-!+^FD!#;0X6w!#9I/S<:O7S<;O8!#9QC<<Q1KQ7!,S'%f1!$:_$!+L'&!#9/1!#95+<=!%?h+np+062!#mc&!zk$!#97~!#97~!#97^RO2Q2E!#94EaO2S<>!#97?b!#970cQ:q!#8P~!#8P~!#8PD!{{Cg00MXS<?!#^FW;UQ7A!{}+@!xB$!{xBA!{x$!$2m$Kf!/x:$Q7]!{l7B!{l+60O2S<!+`&$!{j~!{j~!#9U$!%Mv%!#[J'aO2Q;PO3O1!zc4c!zc1fQ:!%>7$!sg1e!sg&!se4f!se1hQ:oQ!$%U/GQ37Q3mp+03I!{d~!{d~!{d$7EQ7HQ!y1~!y1~!y107J!wL6;:Q;<Q;=Q!#uX~!#uXp!#4>Y6!+t[I5Q6|Q!#s9KS<DQ1KQ1MQ7u!,nE$<E!s4$=!#rS3S<F!#3u'3mO2S<!+la$!#<a~!#<a~!#<a1!#qx~!#qx~!#qx}!+zx'S<H!z4BlQ7BQ75!#q_Z3lO2S<IO2S<JQ1PQ<IQ7u!#q_1!#MWK!s5%!#q_~!#q_~!#CZ-g!#qG6;MO3Q;O!#CE=h!#pk3nQ!#p5/iQ:m!#Uh-!+uc&Q1Nf2!$Mx3K!+nB$!#Ud'L!#pG&!$UN+<L!|M~!|M~!$,h+!s%/Q1K!s%92~Q6fg00G8S<Mg00C@S<N!,e;$CiS<O!s1%DR!s-%E3!,j+&<Pg00EQS<QQ1KQ::O2S<RO3S<SQ!s9%3?O2S<TO3g00GdS<UO2S<V!t>%Q<V!~='O3O3!~A'g00IPS<WQ1KQ!s+5!,i\$6O2S<Xf8!$5F&O4f3!s2-2!sS&!s8&f8!sc07O2S<Y!sc/O4O4f1!s[:!s6'4!sk08O2S<Zf5!sk/S<[!s,%\!#;;B<@!#QrB!$21Q!#dvD!,ja$9OO2S<]!#5U'^!,iZ::O6S<_!,j9=!#6d?x!tF$@O2S<`Q6|Q!t@+!t=;;O6S<aO7O7S<b!v:D!taV!tV$g00TAS<c!tr$!,mi$!zO$d!s4'2!{?+eO3!u%B<O6S<fO7S<g!u#w!w|/4E!$d''S<h!t_;=O6S<iO7S<j!t_Z!x}=>O6S<kO7S<l!uc~!uc$19O2S<m!uf+!,q=;?O6S<oO7S<p!tbD!tKB7B!tK'!~{$!#[6+r!t$`!,4R%`O2!z;%S^S<s!z;-TO2Q7sO3S<t!t@+u!t@au!s+-!tL%mO2S<v!$Cm&`O2S<wO3!sD'RQ7>O1S<xO2O3!}a$e!tY+y!#HhIA!#gt/O8!s$3!#Aj@i3m4__x!#>4$mi3n4__x!,C>$ni3o4__x!,CX$oi3p4__x!,Cy$pi3q4__x!,D;$qi3r4__x!,D\$ri3s4__x!,Dv$sp!$>=,i3t4__p!t-%ti3u4__p!t-%ui3v4__p!t-%vi3w4__p!t-%w!#<;M7M!$?>$!#sC$!#9e$zf!{<${!s=&7@f7O2f!-;4$<|!s<+Q1jf6f3O2O2f<O2S<}!sn,:O2S<~f>O2S=0Q1FQ<~f@O2S=1!s3&BO2S=!#yz%f8O2S=3!sa$`Q1af:Q1c!t<$=4!$@Q$Q20Q1m!y#$Q<xO2S=5!tr$=6!#AR+9!$dV,!s+S!$AD%3m!s+$n!s+$o!s+$p!s+$q!s+$r!s+$sp!$An,!s8$t!s+$u!s+$v!s+$wf0Q4IQ4]Q4bQ57Q1MQ4\!#O@$=!s4'1wO2S=8!$c},!&#,%!%ll'!+v~+!#j}%!#Ct-fTp+01Xp+04>p+04Gp+04Kp+04[p+060p+06Tp,3HKWO!#P1~!#P1~!#P1%2^Q3nQ;[!,=r1!#Fj~!#Fj~!#Fj5!#FmCQ<MQ<NQ1KQ<O!s+$P!#F2%:;O2S=9O3S=:Q<TO3Q<UO2S=;!s^&=;!#F56Q!#C|f!#A2D!#?SD!#><D!#=ZD!#<@E!-/XO@O6S=<!#pzG!$,+-VO1O3S==!#:0&=>!$PB-!u1:!#=IC!#<QD!#;@-!#s?_!,FG&S=?O7S=@!#;b4!$QqF3!$80$!$8'$o!#;D$!#;<$!#;4$!#;+4!#:|$!#:t$!#:l$!#:d$i3x4__p!#;l$x!|CQ7MQ<|Q<}Q=0Q=1Q=2Q1FfDQ1Pf6Q!0u%&P!#9+$2S=A!#9q+;!#9q'BQ1MQ=5f:!#ud$<~Q1Pf:!,Bi&!#9`Z!#9fy!s+$xf0Q3p!#9o/=7Q!#9Yz4l!#9^3!,P@$!#9^~!#9^~12^O3!,yq%n!$CO/7SO2S=CO2S=DO2Q;[Q3nQ=D!$&L&!,Nn&=DO2S=E!yF%!s<+!$D@/cO2S=FO2S=GO2S=HO2Q;bQ6LQ=E!s+$HQ;cQ6LQ6L!$&Z&L!$&ZCQ3nQ3nQ7}Q=DQ=GQ!$CW^!$Bj';iQ=CQ=F!$B__!$B--7SQ1cQ!$B%M;lQ3BQ1c!$DE&cO2!$Aq%=IO<!,~C'!#>>~!#>>8!$AJ$!x4%J!$AJ+=F!$AJ'=!-FS2=K!$AJ/=F!$AJ3=L!$AJ/!sh0!sF$!#oZ~!#oZ?=!#>G+=@!#o0C=NQ1KQ81Q9u!#5D-S=Of0Q3nf!-1?/!$+Q~!$+Q~!$+QX<>Q3l!#gm$B!#ghGi!#gh0kQ:lQ!$X`39PO2S=PQ3OQ2xQ2xf!-0Q&2!#S:$!$X`$x!#ga,=Q!$>G~!$>G~!$>Ga!$cQ'zO3S=RQ;UQ=R!#^w&!$XiI20f0!$U/$=SQ=S!$XsW=!zs%!$Xs~!$Xsbx!$>8$=UQ;[!s4%!#;3%;1Q1P!sF,VO2S=W!s?1_O2S=XO2S=YQ;bQ;1Q=V!s+$XQ;cQ;1Q;1!#:{%;1!#:{D!{;$!$Wa&x!$>T2=Z!$>T~!$>T~!$>Tf!$Q&g!{i,!sS@=R!$Q#R=[Q1KQ!$Pi3!|K%!-_;%=\!$Pf6=]Q!$PY~!$PY~!$PYe~Q9P!$>@Ej!$PNAk!#yv2!%9+%Q;Qg03_RS=^!sB%O2O6!s$7g03`3S=_!s|/!%9y%VQ:uO3O4S=`eQ=`g03a@S=aQ9z!tT,?Q;LO3!%;M3!%:e'i!sA4!%;z'!%<g'!%=G'!%=q']!s\4V!uO'!-1<0O3S=b!s/'cf0O4Q!uA+?Q;LQ=cO4S=deQ=dg03bTS=!%H7&!%Gb$BQ1hO2S=f!1/?3!sD&sO2S=gQ1xO3S=h!sG6|O2S=i!0xv,S=j!sM6~O2S=kQ25O3S=l!sG527O2S=mQ2:O3S=n!sG6<O2S=oQ2BO3S=p!sG6CO2S=qQ2IO3S=r!sG6LO2S=sQ2SO3S=t!sG6VO2S=uQ2WO3S=vQ5qO2S=wO2S=xO2S=yO2S=zO2S={O2S=!up$}O2p+063Q=eQ=hQ=}!%^`$=eQ=jQ=|!%d2$=eQ=lQ={p+05g!s4$nQ=zp+05c!s4$pQ=yp+05_!s4$rQ=xp+05[!s4$tQ=wp+05W!s4$vQ5qp+05VQ1g!#{l$!s$/!uI,=fQ1iQ!$v>'B!$v>-=~Q:[O2!%Ne&!sW&g!sW&=~Q:SQ1wO1S>0!sL4i!sL-R!sD4k!sD-!%Ce&2!#we$>1!sT4m!sT78!sT%2!sT4o!sT17Q>!%Et%>3Q>0O2S>4!sZ4q!sZ1U!sO&5!sO4s!t'3:8Q:9Q:_O1S>6!tg$O!tg%7!tC&8!sr&9!sr4u!sr,>7!sD&5q!%-&$!s$/S>:eQ>:eg03boS>;Q=~!zE&~Q5:!$mu$d=S><O2S>=!&mq%><Q1SQ:[O4Q2~Q!s=0rQ>0!s=6{Q:R!s=6}Q>1!s=526Q>2!s=6;Q>4!s=68Q>5!s=6KQ>9!s=6UQ>7O4Q30Q>=!#4w4O3S>>O3S>?eQ>?Q=eQ1FQ4D!$Z$$!/rw4!s%~!s%Q!-fjHS>@O1S>A!sPE!s$?S>BO1S>CO2S>DO2S>E!z6$!#?`&1nO2S>!/uE$nQ!sM%GO2S>H!sM&4~!vm$!%VO%8}O2S>IO2S>!/v#&4_Q1P!#_0+!si%KO2S>L!sH&!$^Z+1!/wQ4!1H73!s%~!s%8u!vbE!s$cS>MO2S>NO2S>O!#8q$>PO2S>QO2S>RO2Q=eQ4DQ>D!#Q7~!#Q7~6eQ;4Q!%L11^!$]L~!$]L~!$]L&!$G]~!$G]~c!%Rdu6rQ;tO7S>S!$+~H!#pJ$!$,v$!~r%T!#pU&>U!%SDI>V!%SD'f1Q;xO2S>W!%i8$!sy%X!#mO22@S>Yf0!%B@+!zC~!zC~!zC1O4Q=eQ>HQ>R!s/$FQ>G!#}{~!#}{~!#}{0Q!#j`5!#}o4!$Dr$NO2S>Z!s:1!$JT%2S>[Q<TO3S>\!#~#&>]!#}v+S>^!#}w+!$E%?5O2S>_f7!$CW+S>`!$E+?7!sl'X!s\1a!$D}77!$D}9<Y!sd1b!#Hk$S>c!}e[!$A=CQ!$A8%wQ<eO3S>d!}U+e!#~?:9O6S>fO7S>!$@{Z<hQ<_O7S>h!sg[^Q<aO7S>i!sg[nQ<!u9$j!$#j~!$#j6!#\`D!wX,vO3S>k!$<:/S>l!$#Sp!$#M7!$#&D!$:C&5\O2f7O2S>mQ!$:q$<zf;O2S>n!s3&=O2S>o!$#6%6O2S>p!$#6+8!$#6&>q!$#6%!sr$r!#En&jf7!$@D$>s!$#<Q!$#&M!#~|6!$9X1!#~a7!#~\4!'#<&4Ap+04Jp+04Np+04^p+063p+06W!#~J%Bp!#AJ~!#AJ~!#AJ~!#AJ~!#AJ~!#A:B6|Q!%:n'O7S>t!~nI>kQ7BQ!#Ai'!#AfJu!#Af-1Mf0Q4A!|s%!%#i$jf1!|c&wQ>CO!%]L5S>xf0Q4?!{6+b!#Av~!#Av~!#Av3JQ>QQ=eQ4~Q>I!#N#~!#N#~!#N#,51!#TE&p+04B!#N'~!#N'~!#N'~!#N'~!#N'~!#3_H!#Ms$50!$[]'!%jjJ!#NZ$92!#3dQy!#3d3!tJ$2!#NP$8}!#3V8zf0Q4~!zi~!zi~!zi<!#3Y%LQ>PQ=eQ4_Q>K!#ZZ~!#ZZ~!#ZZ-b!#@~'p+04J!#3Z~!#3Z~!#3Z~!#3Z~!#3Z~!#3ZC!$1|&<wO3S>{!#@I3|!#3c'!#Z_L}!#390!%v^%`O2S>~!#@&&?0Q!#Zg7?1f0Q4_!zP~!zP~!zP=!#3A%OQ5qQ=eQ6YQ>N!%6?~!%6?~!%6?&!%<W+3!$?m~!$?m~!$?m&!%/Q~!%/Q~!%/QF!#368!%6:J!#fP/MO!#>|JS?2Q1KQ<E!#f7%M!$4B1?3!%66+n!yT~!yT~!yT/O4!$&E/!#vk-g03eKS?4!$&?%C!$&?-?5Q:QO2S?6!$7f$?6Q>C!#B;$!#wT,?4Q?5Q:ZO2S?!'ko%?7!sO>^O2S?8!sO&8Q8}!sO;_O2S?!&6M%?9!sx>`O2S?:!sO&:!xv%2!$$:/S?;eQ?;eg03fUS?<Q?5!$$,%58Q1KO2S?=Q5<!$Qe%:QQ>CO4S?>Q2~Q!s@0Z!s@&?!s@4^Q8}O4S?@!s@4_!sZ&A!s@4`Q>MO4S?BQ30Q?=O1S?C!$#-,?DO2S?EeQ?EQ1gQ5qeQ5qeS?Fg03gdS?G!w{&D!w{-Q?CO2S?HeQ?HQ=eg03i3S?I!$5b%C!sX&E!xU0JQ5<g03jAS?KQ2|g03kMS?LQ!&O|$1!2Ar$!2Ov$?MO3S?NQ3!s_$OO4S?PQ1FQ!t0-!su$Q!sp$Q?L!&LW%9_O3S?Q!s^&RO4S?S!s^BRQ2EQ1\O3S?T!s^&UO4S?V!s^BgQ1wQ!tv%W!s^&XO4S?Y!s^BaQ3lQ9HO3S?Z!s^&[O4S?\!#{c$?]O2S?!z{$_!#{c$!$@u%HO2S?`!#?/$Q2GQ?MO!%XU$S?a!#7]~!#7]u!#HG%0Q;2!#eH;!#7r2!#nz:!#md&5Q>_O4f2!#nm,!%3a,f1!#o];3O2S?b!sS0!s21!t63!sc/4O2S?c!%4s0O4O4S?d!#F%C!s=:!#jID!#F+%v!vE$jO2S?eQ;E!%0}+!#m3B!t0E!$nB/!2V_&O3S?f!t237DO8S?gO8S?!#o=Z!uhG!ub$2NO2S?i!#qb&?j!#qb:7O6O7S?k!#q_\!t#:8O6S?l!w%F!u`\?!%,S'?mQ>f!$rLP!yQLwQ6}O3S?n!t;+oO8S?p!#p|%?q!#pv^!#pj1!#pa;!$N|&!%b{%2Q5gQ8!#AV%S?r!s/%!#<s'f5O2S?sf6O2S?tQ1FQ?sf8O2S?u!s3&:O2S?!%gU&5O2!t0,5!&Ee%S?w!#pJ:S?x!#pSJ!#pG0!#pA-!$oy91GQ2Gf2p+04Lp+04Pp+04`p+065O!vt%!#Cz~!#Cz~12^g03lYS?yQ2F!#9|~!#9|@!#9p-!#:0-!#Vn~!|j$!$20J;FQ!/H&N!#VA%?z!tg&>WQ1M!&%f&!#V,6{!$1n/`O3S?|p!#Jl~!#Jl~!#Jl&2!#Ja%!}}&Q;KQ?JQ:UO2S?}!&Pp'MQ20Q?}!#AF+O2eg03n6S?~Q?JQ?NO2eQ2|p-0Q95!#Bg&OO3S@0g03oAS@1!#C3-93!sJ02O4Q!so%@2O2!&}Q,101eQ?PeQ=eQ?SQ?_!#C2+=PO2S@3!tj&1nQ9_O2S@4!/fY$!$4+~!$4+~!$4+E!$32,!$14D!$/oD!$/PD!$/1D!$-j~!$-jZ!#<t$>k!#VO%9PO2O3S@5!$-r0@6!$-r~!$-rJ!$-`$>nQ>oQ>pQ>qQ!$,~'20Q>s!u4%!$,|~!$,|rC!#<w6p+06Y!$,|~!$,|~!$,|~!$,|P!#<w~!#<w@!$,3I!}13_!}1%7!#=5U!#=2&!/^,&>w!#86%8!#==9!$,30d!#l=~!#l=~!#l=/!#=65[O2S@9!~v&!v:&@9!v:$!#=6&!#<@%?Q!#=16RO3Q!#=%:RO3S@:!#=%+:!#=%5S!#=%$VQ?^Q=eQ6d!tR%!~t%\!#Y'&@;!#uu~!#uu~!#uu]!&|u,;v!{LP;5Q;{!{99I!#EM,p!#68~!#68~!#68~!#68~!#68eS!#68N!&k;'1\!%^-&!#LDR@<!#LD/!$}V$!}N'!#LK5@=Q!#L;~!#L;~!#L;,!#6%7RO2S@>!#XN&!#6%%>!v+,!#6%,T!#6%6U!#6%=UO3S@?!#6%+?!#6%5V!#6%$YQ?]!#h8,0Q2=Q3m!'2c$@!38Z%@AO2S@B!ts'@!#hN,@C!#6I~!#6Ic5e!uC,!0hd&3mO2S@E!'5$+@!0k52@F!#L{IQ!#GW1!}83!#g0~!#g0$<qQ7k!#f}4?gO8S@G!s6,!#`d~!#`d&7oQ!#`I&S@HQ!#_<~GQ@@f6p+04Mp+04Qp+04ap+066!#_<~!#_<~!#_<&!%1^$2^Q?yQ3m!#:2~!#:2~!&Pef!{i@l!#9tOS@I!s\$vQ1MQ7n!#9d3S@J!$1A+1O2S@!yD$!#_$~!#_$~!#_$>gO2S@L!#_$0@L!#_$/!#9m&W!#9m6XO3S@M!#9p;!sE$N!#9p+N!#9p5Y!#9p$\!$7p%@E!#Hs'GQ9H!#9P'O!$8+~!$8+~6eQ7mQ!06$,65!$8+~!$8+~!$8+~!$8+J!#48~!#48d!#GA19H!#GASS@P!#4K+20f1!{k,!#4R0QQ!#4E~!#4E~!#4E,!#4C7aO2S@R!%W4$!#4C'R!u~,!#4C,Z!#4C6[O3S@S!#4C;!sE$T!#4C+T!#4C5\e!$9v/g040KS@U!sw/!$74$!sz$O2S@VQ?OQ2~Q@VQ?R!s/'U!s/'X!s/'[Q30Q@VO1S@W!$67,@XO4S@YeQ@YQ9yQ5:Q5:Q><Q1KO2S@ZQ58O2S@[Q@[Q5:Q!s7$p-0f0!sM+p-0f1g041ZS@\!'gT%5<Q1=Q58!&Cv+!$6J$K!$6J,f1O2!'&x$f!'%;%y1si3z1kn200113j!0np$13y13zi3{1a!s?&{!s?'j13lpB013{S@]Q5<!tm%Q5<!th%!$7;$O4!&E4+S@^!v,$[!sS7[Q:\O4Q3OO4S@_!sN=RQ2E!sN+`!sN=g!tK4a!sS=aQ3lO4Q3BO4S@b!ts?9P!tK+c!xA$[O1S@dO3S@eO3S@fO3S@gO3S@hO3S@ig042eS@j!'l7&0Q69!#Me%kQ20Q1jQ6IQ69O2Q1!1-_'@lQ2H!'`M'4f!u<+1S@mp,4FRsd!%Vz%@mO2S@n!#513!$3T%!#56+!#4l?!&46&!tN'oQ6|Q@o!#Jn'!#4g8!}w$!3Zj&!sc'f!'QJ&@pg0057S@qp,!1:j&@r!&_k+2!'q,%@sO1S@t!s<%!sQ%0Q1aQ2?!v5%3:!sf-u!'mN+S@vQ7w!sB-wQ5w!#3]+@uO2Q1PQ@u!sE$!#6D&S@xg0098S@y!sa-zQ1P!t_&2S@!&3$$!s7$!sl%MQ@u!sB$!sl,|g009_S@}!sl-~Q@s!uS&69Q!1Y$+SA0g00:ESA1!sT,A2!sT,@up,1S!sU,3!sf$K!tD$KQ@q!13w'A4Q!vH'!s:$!vG'2G!vG$!sN,5!vF-A6Q7w!sA,7!vE0A!1Bp%A5!vE1A8Q@y!s[,9Q!v4/!s[%MQA5!v41A:Q@}!s[,;!uX,2G!v-0<QA1!sN,=!sN,A5Q2F!sN,>!s_$!s=$!v#%!1=@&A?!v#,6G!yH-I!v#%!sN+@!v#/AQ7w!sA,B!v#1!1Hr%A!1@90SACQ@y!s[,D!v#1@!v#&@!v#2EQ@}!s[,F!y/-I!v#0GQA1!sN,H!v#-@Q6G!sN,I!s_$!s=$!y$&!1?z1A!-Tz'KQ3!1`=$SAKO1!wF'!sU,!vJ%3EQ2=!sl5LO2!'v'$!tH+MQ!0KD2O2SANQ61Q7y!sK'O!yC$!sK3PQ1P!t[&!$L|$!s4$3n!vR%!'w$$!vR-Q!yS$!sk3RQA!%i[&AL!vZ0S!y[$!sV3T!sV,3n!1C$-!s^+U!so$!&W'&@q!%GB$}O2SAV!vc,1}!vc&WO1SAX!#4M'!z''1}!1?a&!sa%YO2Q3;!vX/Z!#4M$!sG'[!$9N$!s4&\Q1FQ6Z!v2$;!s:$!v#,]Q@y!s_-^!s_$!t]$2SA_!vh&1}!t=$!vh$;!vh2`Q@}!sg-aQAW!va'Y!va0bQA1!sO-c!sO,3;p,1!z?-d!sa$K!t:$!$kr&!#IpS!#Mg8!$#b>!%:'8BO2SAe!s:1AO2SAf!s:1@O2SAg!&9X2>[O3SAhg0446SAiQ1Kg044_!t@$!u}$j!%:l$Ak!#C,&Q<UO2!tZ3!%;T2MO2SAl!s:1LO2SAm!tO3AfO3SAnQ!t/3!%;x'!&:p-!$K{A7Q>bO4!%:]-!%;j;>`!sM/!%;g73!t20?c!%;]/Ao!sq,a!sq1SApO4O4!#cmy7BQ!$JU'SAq!#NP+!$GJ8>f!#@|A!$J%$2O2SAr!t'2s!#Ng$!$1a@!$1x:!&}\U?f!&}\/O6SA!$$UI!%:L%!$O/,1zO2SAuQ;7O3Q@oO3SAvQ;U!#gI&s!t>&!sS&!$NR%2SAwO3SAxQArO3SAy!#Qe,!u|X!wfE!$NlK11Q1z!tr%!,Nz&SA{!sfAAz!x@0O7O8SA|!uB[!$,%OAuQ;EO3SA}!w<6<eO3SA~QAzO3SB0!w+~!w+S9JO2SB1!w#'B2Q<_!th_!vRJAu!zZ7wO3SB3QB1O3SB4!vD6!ucV?n!#p7,e!$Qn$B!$;p&!xGGB5!|]$!sl,?n!su'!};$Aw!u/$!sK$!#q;'O7SB!$<m'!$<qu!#;{=5wQ1Ff8Q1Pf7!#FK/Q@s!'1c'SB7!#@x&j!$R@$4G!#Q;-!#Gz'f4O2f8!#@g+!#G\-f8O2SB!t8$8!t81!t++20f7!3IL$!sw+5O2SB9f9!sz:9O2SB:f=!sr4f9!sj,6O2SB;f:O!+>o/!#^y$6!#Sg$B<!tK%!s3%=!#\A'B=!u\1!sN$Q1jf8f6!ux/!s$%!t'%!s+D!$?wUf0Q1PfZ!#Ir$B!#ST$NfLO2SB?fLfSfZp,1SfMfTf[fQfRfXfYf_f`O?p!#a5'!0oRk^i3|2r!'IU$|i3}2q!s2%!&$~$!1UT$u!s+$v!s+$w!s+$xi3~2r!+&5$~i402q!s2$!1O|%y!s+$z!s+${!s+$!$'K$}i412r1!sP$1i422q!s2%!#j<$~!st$!+'U$!+'I$!t-%3i432r!s>$43i442q!s2%!+'7$!s+%!+'1$!+&}$!'uk$!1N+$0i451q!sU$!sI%!++n$:!s+$!}J$3!}J$3=O:Q!#_-CF!$nR-B@!'nZ8O2SBAeQ!s&'9yQ@[Q@]Q@_Q@hQ!#[W'!-#+$Q!'lj$;Wp,3FRf!'`k&WO2SBB!#Zz`!#Zj$!,d'D!#Zj-}!#Ze,BC!$}h~!$}h~!$}h$1!$lw:!$kE$2O2SBDf1!#Ff,BE!#FFB!&WBD!wY@>d!$O%5:\O2O3SBF!#:7NFQ6z!#:7->d!#?O$BG!#A6,!#9oF!#93&MQ=5f1O2SBH!#77&jf1!vD%IQ!$Ey$:\O2SBJ!#6N+J!yH$!s1$I!sQ%KO!&5R1!#5r$f0!$M]+!$M?$3SB!#4@$!#o3ASB!#o6~!#o6d!#3<?B@!$FQ$BN!'_%-O2SBOeQ!s&'!#3#+`Q@g!#3#'p!+FI'!#3#,sQBBQ!}O~!}O~!}O,!#w3>!|c9!+&pB!{j%;!{{,!+&{R;I!{9&;H!{9%!+&o[B!z[%!zm~!zm~@!'T_3O2SBQeQ!s&'!zj,aQ@fQ!#oD/]!#BN%R!#B3$Q6aQ6]!#oD/BSQ@A!#oD'!#o7%gdQ@nQ@p!#_v&!#AK$TQ!#m/,!#fe-]O2Q9e!#_T,BU!#_T&!s`%V!#f[/9e!#f[$9e!#f[0BW!#_Q&!s\%X!#f\/!s\%MQ9e!#_F0BY!#_F&!s\%Z!#f],]!#_F-B[!#_F&!sO%\!sO,9e!#_F/B]!sa$K!t:$KQ@q!$?W'B^!#i`+3m!uy,@@!#i`$!sN+_!v+/`Q7w!sA,a!v'0B_!v'%B_!v'2bQ@y!s[,c!v&0!s[%MQB_!v&2dQ@}!s[,e!#o;,@!v%0fQA1!sN,g!sN,B_Q3m!sN,h!s_$!s=$!#la%!1|z%Bi!#la,_!xz-a!#la%!sN'j!v#/kQ7w!sA,l!v#1j!v#&j!v#2mQ@y!s[,n!v#1j!v#&j!v#2oQ@}!s[,p!y&-a!v#0qQA1!sN,r!v#-jQ6_!sN,s!s_$!s=$1KQAJQAMQANQAOQAPQAQQARQASQATQ!#iG1AVQAZQA[QA]QA^QA`QAaQAbQAcQ!#fD~!#fD>1!#fJ+g00BTSBt!#dB&S!s/&!#dT'AeQAh!#dD&!#eB&Ak!s/&=9!sM,!s/&n!s/'gQAi!s/$j!#fa$BuO3SBv!#e:/!#fE'!tP,R!sf'l!#e~3eO3SBw!st$!t^;:!sm3!#fx%OO2SBx!sx4gO3Q!tf%y!tf3!#f|V9!s<'Zf9!#F@-zO4!s7/!#g9'!sd1!%3O09O2SB{!sn1|O4!%{k+!s+%X!t#0!sT0}!#gz?!u&4!s+%Y!sj1~!s5/!%CK%!#g|X!'dCWz!#ee2C0!#a9I!#c8$^O2SC1!#]p26z!'@',qO1O2SC2O3!s;'pO2SC!#\$,!#aK|<aQ!#iY_!#hkVC1Q6y!#h`&C4Q;UQ!#h4M!#f:~!#f:,C1Q7kO3SC5Q;UQ!#ev~!#ev&B2Q<f!wQ~!wQ'!zL%!#dz7!t>:!st@3!|/0!sr+B6O8SC!#cv/!#cxj3si464__x9pB0146!#d4J!s%%AW!#cx+C!#a~&4!#>|%1}f9O2f5!#bg2f;Q1Pf9!#>T/Q!#d^16Q37!#d^2B9!#bo/!#?R$!'&@&2?O2SC8!#dP78Q3l!si&;f;!#dF9;O2SC9f@!#dF4:!#AD'f7O2SC:f<!#dF-!sJ$!47o$!#dS+8!#Hv$C;Q20f!$9I%C<!#U''C<!uQ1!sN$Q1jf:f8!#dS[!#d_Y!'+Z$46!#dk1B>QB?f!#dY%f>p,1G!#d[%D!#d]-p+06?O!'my,!#dblpB213|!s+$!#dVA!sJ$~p!#dJE!sJ$!#d>G!sJ$!s+%!#d2Gp!#d,cB@!'a,8O2SC=eQ!s&'!#P,+bQ@e!#Wq-!'te%Q3BQ7Sp,3FRg!#cr%7SO2SC>!#crf7s!#crNc!#cr,C?!#YI~!#YI~!#YIZ!'jZC!1_x$!'jZQ<J!#3L%<I!1_f$!'jN[C@!s/$!#Y>~!#Y>~:aO2!'%T-O2SCAeQ!s&'!|7,cQ@d!#m'3!'%5$!#m''!#a&~!#a&~!#a&,!zb6!#k4~!#k4,@!#~/N@5!#ay'!#jhZ!#j^'!#jU'9PO2SCB!#<P+B!#bB$!#jK:Q!#j8ICC!s/$!|1~!|1zBN!&x`-O2SCDeQ!s&'=^!|%%!&wl0g045HSCE!sw&B@!$Sq%@^Q@iO3SCFO3SCGeQCGQ78Q5D!$Sf$CHQCFO2Q1JQCHg046TSCIQ2Zg047aQ?CQ3!$X_&><!t_$2~Q><!,6]&!$S?$CJQ30Q>!1=J$!,<H$9i!s/&!&dG5!&dD,!,I$8!saC!,H{41Q!50j+!s$9!tf'kQ!,=x1Q30g048jO1O5SCKQ:OQ79Q2~Q2|!s/K30Q2|!sx'SCL!s,%M!tA$?!v6$Q5F!vT$!+iQ'CN!sD6TO2SCO!s?6aO2SCP!s?/!sf1!st8jO2SCQ!ue$!s?%O1SCR!um'!tr%Sg04:5SCTQ2_Q>>Q?DQ4g!vF$~O2Q@XO5SCUO7SCVQ!yV%WdQCWg04;GSCXp,2fxQ2ZQ!vU%CMQCS!sl&@Xp+06HQ9~Q:0!#~O$Q!2~9&6FQ2ag04<XSCYQ:SQ9iO1SCZ!yq-?!z#+CJ!s='[!sF-AO1SC!s7/BO1SC\!s7-LO1SC]!s7-MO1SC^!s7-NO1SC_!s7&>!{?-::O1SC`!s@'2!s@'!,@9%!s489Q:>!s40!u8,>4!s/'5!sF-B!sF,9!s='R!s/'j!sA'0!sX-G!t-0H!s40I!st,7!s=-K!sK0L!s40M!s40!uA1O!s40PO1!~>,!s$ESCa!sEAb!}%%=gSCc!#GQ$:`O1SCdQ!%uq$!%vp'!%v_'!%vN'!%v='?BQ!%vF13?!#37%>B!{Q%e!&vt$!sJ0!#pg%!sB8@!s=9A!s=9B!s=9L!s=9M!s=9N!s=9O!s=8::!s=9;!s=9<!s=9=!s=9>!s=9?!s=9!vI9:!vI9:!vI9:C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9!xh9:!xh9:!xh9:!xh:P!s=%!%~V-!s$YSCf!s3,!t5$KQ?N!s/'Q!s/'T!s/'W!s/'ZQ30Q?!#;},O3!#>X%?KQ?KO2O1SCg!sK'Q!$r#$@[Q><O2SChQ5<!s4%Q@cQ:jO4SCiQ2~Q!s@0b!,LT+!sB4a!sB>`Q:a!s=6_Q:T!s=6^!sp-30QCh!uJ,SCj!s/$9SCkQ=c!#B$%78Q5:g04?3SClQ5D!'90$2SCmQ5<Q!s9,Q!s[$O4SCn!#B-%mg04@BSCo!#;j+79!#;m%CUQ!'9{&8QCnO3dQ7:g04AISCpQ16f0O1Q16f1!/=R%JQ16f2O1f1f0!'=u'96f3f2O2!s/%!,&c$Cq!#]r-Q9!1~d$!sI$!$tD$!sc%6f3O1!sA$!#vT&CrQCq!sB&4O1!t$$!sB&g04Ag!-u|%3f0n20!$x'&12!s-%0i472b2pB0147i482b1!s2$!'zA$lSCsQ!uM4CrpB1147!s+$8pB1!sO$tf0Q1<Q2`Q1iQ2_O1SCu!'IC&_!vw%!uM$!sK%!uO$Q1<QCuO2O3dO4SCvpB213=f6f5f4f3!+:x$CHQCF!s+$!#GH&!$?W$I!$?W-Cw!'RS'4f1QCVf0O6ON!,a2-g04BKSCxQCwg04CVSCyQCkO1SCz!w_%FQ2{Q1JQ2|Q!5Hp$4D`SC{g04EnQ>>g04G!{z$|QCz!#u3$!z8$}!uO$!,_o,!1FF%SC~!#Ln,0!tP%HESD0!$|#%GQCwQCkO4!,bt:!1IP%6!1I1$SD1!,bw,!'6[$!uA$IOSD2!uA%D3O2O1g04JWSD4QCw!se$g04KdSD5!sJ&6O!,rQ&!#cn&!,aT$!,dW/Cx!w,&J!w,/D7Q!vL0!us5!551%SD8!us2Q!un+HQD7!un@J!un&!57c$SD9!un4D7Q!ua%QD4QD7!s|&!uO9!,f~F!0,c%6!0,D$SD:!,g%3!0,^N6!0,^C6!0,^J6!0,^K6Mf1O2SD;!sR'!w@%!#iC+!,v#'!xO2L!xO0<!xOC!-nu5!xL0JQD<!xL@!-qw%6!-qw3!xI&<!xI/<!sy&!xI3!u80M!u80=QCzf1!u851e!#6h$SD>!uA&O!s5%?!uD>KQD=!uD@!1LA%6!1Kz$SD@!uG+1!uG'=!uG/=!s|&!uG1!zbG!0$Y%6!0$:$SDA!zb4!0$TN6!0$TC6!0$TJ6!0$TK6Q!w8%B!zbD!xJ+O!&@k-Czf3!xG86!s~%C!t5&R!zbBN!t'&P!yO0D!xW@!4R-%6!4R-14!xT'D!xT/D!sP%!xT3!u/57!u/%E!u/&S!s5%F!u2>O!u2&Q!u20G!u2@!-lY%6!-l:$SDH!u5+5!u5'G!u5/G!sS%!u50!zaG!/|,%6!/{f$SDI!za4!/|$N6!/|$C6!/|$J6!/|$K6U!wI%J!zaD!x829!s^%KQ!sa3!x+0R!x+&T!x+0L!x+@!4V#%6!4V#18!x%'L!x%/L!sP%!x%1!tP/S!tP&U!tP0M!tP@!-iS%6!-i4$SDN!tS+9!tS'M!tS/M!sS%!tS-!yTG!/w0%6!/vi$SDO!yT4!/w'N6!/w'C6!/w'J6!/w'K6!/w'H!wS+U!wS&W!#5</!wP>!4Xb%6!4XC$SDP!vB+<!wP&!sw%X!xL0Q!wc/Q!sf%!wc0!t;9!-f:%6!-es$SDR!t;+=Q1i!#a3$DS!sH,O4SDT!'lA'!s{/!sa3!tv+Y!tv0UQCZ!tv+U!t#%30QCc!#hn$!t{@Z!t{&!5A8$SDV!t@+>Q!ts%!5AR&!wc%ef0O1QDTQCsQ!#L%&9jQD!,E1&9i!#Ky19j!#Ky'DS!#Ky%!#Kv$!~c'f!sM$iQ1gg04LmSDW!s7%O2dO3QDSO3Q7KQ1=QDS!yu$!u?9!4Zt%6!4ZU$SDX!u?+@f0!s?,O4i491bpB0149f1Q9jf0O6!s{;!/v,%6!/uf$SDY!s{+?!|j&!/v$'7z!}`D!-cy%6!-cy3!sq%!-cqN6!-cqC6!-cqJ6!-cqK6!-cqCf@Q=e!{%1!wN-!u^&!4_?4!#8\'AQ2gO2SDZQ2iO3SD[!sD37O2SD\!v$0!4_a%SD]!'_/-!sU%mO2SD^Q2oO3SD_!sA0qO2SD`!vM,!sm$SDa!vP'SD!0M;%SDc!vV0!se%tO2SDd!v6&!4`A0SDe!tV0@Q2wO2SDfQ2yO3SDg!v{01efB!#;J$h!wV'!w+5SDiO2SDjO2SDkO2f0Q=eQDcQDkQ2fg04MPSDlQDbf0fQO1O2i4:2Hc!{K$:!sQ$eQDjQ2ef9Q2tQ78Q2|Q33!w~+5!sJ$gQDig04MoSDm!|}$!'g+0\!#3z,g04NMSDnQCb!uS$!#v#$yf<Q2wO1SDo!~l$=Q2yO2SDpO6QDg!}{&2y!ul$JQ1=f0!v0$!}B%QDp!vy&wO2f0O6SDqi4;1ApB214;!vR%f:f1g04OWSDrf1Q!5xD4!5w{$Q32Q7:f0O5O2i4<2Hr!t2$<!uc$0!%SY+i4=3Hms!t0$=!#4C$i4>4__rc!s:$>!s]$=i4?4Hinv!s4$?!3AB&1!3AB$10!3AB'pB0!sh$@3Hf!t@%@!sSEA2HR!sR$A!sRC!|q&!3Bi0!sL$13B000i4B1e!u-$Bi4C5Hacc!uQ%Ci4D4Hac!uK%Di4E4Hsok!s4$Ei4F3Hfb!s3$Fi4G3Hv!s3%Gi4H5Hpin!sk%Hi4I4Hsc!$9E$Ii4J4Hsc!$8W$J!ti$!+Dt$G!s+$Hp+03@!-@1+p+03=f0O!3G0$!sP%>f0O1Q2fQ9of1Q99!-@P%@Q9nf0!33|$3?O6Q9x!$WXM!$-g-!$,}-1!$V8/!$Ta+Bw!$UR+!$TJ$!sB,!$VF-!sB&<MQ>\!'Pe$DsO!$UY5!sv/<T!sv=Af!sB$!sk&!$T^<BDf1Q?b!$Qp~!$Qp37x!$Qp1!$LlIw!$Qb27xQAwO3Q!+j\,!$JRa<e!$JR8!sr;!$2BTg04PhQ1KQ==O2Q6!3Gc,Q!+P}/<@!$K_RQ!$Jg+K!$Jg'!#Ab$f!%Ly+f3O2f2!#<~,9vQ!$2\$3Hf2O2!,Cw%!+Mw%!sc$3Q1NO3SDt!#9%'!s+/!$GC1f0f6f5!+KI-;f<p+04VO!3P>$Bi4K!2pA$4!~;$Ki4L!s6%5!s6$Li4M!s6%!sV$4Mi4N!s6%7!s6$!$FT$!$DP-!$DD/!s+$>!~e%i4O2E!sP%OO!#j^$OQ2cQ9oO1SDueQDug04QK!#3S'=f0O3!%Pk,:g00ZlSDvQ3D!sK$O!%et$!v/$O1!+'b%!+&N'<!#:i%>Q!-Ftb!s0%!2>a$!$06$m!sS'n!sS/!-Q6+!$0U2!s$,Q:0O3!#ID+wO3SDxQ!-D3&!+'M,!+'_'!+'q'!++''!++='!-AK@9QCdO1SDyO4SDz!sH'!+,F'WQ33Q:XQ:dQ1\g04S3Q3DQDy!#AF${!-B3,D|!t,,>8!-C#8D}!tZ6>3!sS:~!u/7[Q9_!-C5&7Q>1!'|,$E0!'|,$E1O4SE2!sV,E0!t'9E3!tX76Q2O!-Fx+!v7$E4O1SE5O4SE6!tU-RQ28!sP,!sK%7O1SE8O4SE9!sP13!sP-!sK$:O1SE;O4SE<!#uY'3SE=O3SE>O3SE?O3SE@O3SEAO3SEBO3SECO3SEDO3SEEO3SEFO3SEGO3SEHO3SEIO3SEJO3SEKO3SELO3SEMO3SENO3SEOO3SEP!,C'+<p!-EZ/c!$C~M!$Cr/!#<I-!%v7{5aQ!~,+[O2SEQ!%|k$ER!$px%EQO2Q6V!s4&3:!sU,!sM$S!sU&T!$VH0SEU!$E%A!'td4ZO!,S2~!,S2~!,S2/2^SEVQ!-<E7!,DDF!xq~!xq=!x5+W!xd'S!xd;_O2SEX!sU&!-Iy2EZ!xdCAQ;Cf0Q!-6J/i!-6J~!-6J~!xg13hi4!-HB%209pB214!tp$2^SE[!~c~!~ceERQEUQ!-2h~!-2hb!|i'!,@5@=Q!%C51?!#?`lB!sa'!#XW&!$F0$E\Q!#?o=<!#?oLE]!-4W9!+GU7E]Q!-4H-E^O!+G]6<QDw!-4B/DxQ:YQEO!-4B/Dw!$Io,E_QE_!,W=/!sk%YO4eSE`!sn-]QEN!+Z[+<Q!-42-`!-42+!-3tO!{a~!{aA!{'%!&CV~!&CVd;ZQ!-13-;]Q;aQ!-&LO!v}~!v}A!+V3K;wQ!,|q-\O2SE!vB$!#8k~!#8k~!#8k+p!#8_,!+SDF!#4{,E]!%Dt$Eb!,|wDE]!,|w>!~'%]!~p1bQEM!~$/!,|w0j!,|w,!,|`O!z+~!z+@!,zH~!,zHb!~'+!,zB2<6Q<8Q!,xaO!~+~!~+j<<Q!,uh-mp+061O!,uh~!,uh~!,uh5!~-^RO2SEc!,uqDE]!$_F$Ed!~1@b!~11cQEL!ya~!yak!yUBAQ!,sQ,5oO2SE!wO$!&Z;~!&Z;~!&Z;,!,sW-Dw!$st$E_!,sW1!xI%c!xI1fQEKp+05F!sg1e!sg&!se4f!se1hQEJ!#WR0!,sW,G!yJ~!yJ~!yJ-!,s]$!y=~!y=~!y=6!,sc[!wd~!wd;WQ!#UUC<DQ!,qd-lO!,%q~!,%q~!,%q5!#8Z&!#AX~!#AXj!v}%!#U@~!#U@~!#U@0E]!,nO>!#Rx?h!#Rx3IQ!#RB-DzQEH!#G@-3mQ!3+F%!s'+?!#GE%!3+[$!-E?&+03B!,,w+!#<x~!#<x~!#<x+1Q<2f0p+03b!%1uH!s+$!#6Z~!#6Zd!3H]$AQ!,@P%!s3'!,+E%1MQ1N!s:$O2SEfQ1P!sT,SE!z/$FQ!s>/GO2SEh!,@M$EfQEg!s+$hQ;c!s/$f!,+P%EfO!-D%C!yw+!-D'%!tT%!,@[%!,>&S!yiq=JQ=KQ=LQ=!#8el=NQ=O!yu%!us$a!#8f~!#8f~!#8f>!#JBNEd!,;_4!#J75Dy!#U?@Dz!#570kQEG!#4}-!,;k-!,|+'xQ!,;UO!#4_~!#4_>!,9%~!,9%b!#3i'!,8|1=WQ=YQ!,7HO!#U;~!#U;h=[Q=]Q!#`4~!#`4~!#`4jEb!,4RDE]!,4R>!#?y$k!}h0D|QEFf0!#P<2D{!#P<;D|!sg1}QEE!#OU,!#oI+4`Q2Pp+01O!#@+~!#@+~!#@+'!+A;9F!$#6~!$#6~!$#62Q!%Rx_!&Rd$<!-`|B!&\Q%4`!%Rs+!#Q1~!#Q1~!#Q16!%ae+!&}`T!/<Np!+C#$!/<@e!so%!/<@U!+DQ%!/<,V!ve,!/<&,>~!'2+'!/;x%>~!/;x5`!/;xA!/;u&!/n;+2!+Dt11U!$+X~!$+X~!$+X2p!#V/~!#V/t!%\mu!$KbB6!/;p4OO2SEiO3SEj!zy&SEk!soAEjQ7BQ>{!%][P!/;p,!tB$lO2SEmQ1PQElQ>~O!%]g,!zk,1SEnp!#9f~!#9f~!#9f/!#YqN>8!#YqWD}!#Yq3D!#Yq0~QEC!$AJ69!$AJ$!$;i$!$5n~!$5nk!|K~!|KN8O2SEoO3SEp!|K+q!|KBpQ!/E=`!tB$rO2SEs!|K$r!&AL[!s+$!|C~!|C~!|C73!|CY~!|C4B!|C0E2QEA!#U7-@4Q3OQ9bQ9bf8!#U7%9bQ!#c,&Q9b!#c',!$rp%b!&;Z$9bQ;Y!,x%$!s1$Q@qQ24!%c>$!&zr&Q2!%|=+!0u0%1}O2SEt!',&%!s6'!'0J,Q7w!sn,\!#_P'QE!'0C%Eu!&zq/Q@y!sU,!&z_,!sU%M!sU$!&<:,Q@}!sU,!&z/&EtQ!&<4+QA1!sH6uQ24!sH+E!{d%!%g6$q!$F9+!'>K&!&~$,!&C:$SEvO1SEw!s<&!sW+IO2SEx!vA']Q2=QEx!'?6%Q3:!s3,!v;/!s;&Q6S!v;,!$Gg-JO2SEy!$Gg%z!vS&!/3S0Q@yQ!sI&!vM$!tt$2SE!&?r&1]!sx0KO2SE|!sx&!5AG%E}!vv4!sI&QEv!xl'=!sj,LO2SE~!$Zl+!w3,!s<'!s]+!tI/MO2SF0!sG%F0!s]+2=Q!s<'!sW2N!wJ'1!&@gx!#f{,Q20fF!&%T$F1O2SF!vk$F1!,lW$F!115%!s<,_O2SF4!#g#$F2QF3!s+$4Q;c!s/$2!#g#%F2!#g#CQF1QF1!}G&F1!,lQ1!#;9%!#:y-!#:m-!#;,/!#:C9!#Z|,!+&`A!'$H1!&A{'!&?~'BxO3!$jF,!'#~%!$k:$F5!sf3!&@z'!&@o'Am!s[36!s[&!s/,5!$k8-O!&@tF?b!'$f/!'$rGb!'$r;Ap!,=V3!s65>_!&?\a!#TtE!/,a+F7!%up_!+K`/\O2SF8!#Uv&>!&9Q^!u:F!&gv,!&;,C!su@B1!su0!u+^!&C0K!&wi$e!#B2&3O2SF9O3SF:!&C>6wO!&z,$!$pZK!$r\VF8!&EN2F;!t6w!&EG%VO2SF<!tA4=!w@D!#Y:O?m!wOJ;7O3SF>!#YHI!sz@!,GB$!+Qy'!w<B>!#Yr=!$u3k!}]&F<!~T+?!,Gl$F@!t<w!,J<-<m!$xU-Q<a!+T{E!&'3C?o!tOA?n!,|@3!s$3!'%AqB!+U<@!s%$!#Bg,f6O2SFAf!&Bi+!#FA$!'$V&!#F8/C!&C+,6!7Kt$!&Dj'3O2!'$S/!sO$f8Q1!/5'-SFBQFB!-\<%B8!#_0%8!/tU$FC!#_[+!#^v$!&B<$MQFC!#_c+!-[q$!-\K'9f8O2O2f@O2Q=!4dH+QC<O2SFDQ1PQC<!#Dy/!s+V!'$^U!s8$tf0Q57!$&/%k!0G8%PfL!#Eo$FEfSfL!sA$p!1H[',1KfTfQfXfYfZf[p+020p+03hp!2nC$3HKWO!/2Au2^!%@d%!&Bv-!&Bp9!&Bd$!&Bv-!&Bp:!&Bd$!&Bv/!&Bp9!5Rk%!$}L-!&Bp5!sJ$7!#trP_!#trDE1!#tr@E2!#Q]/E3QE@!#Zh64!#Zh~!#Zh~!#Zh~!#Zh>!#?Q$!/]g'F!&u&AF!/xtb3O2SFHO2SFIQ1PQFH!#Z]~!#Z]~!#Z]qE0!#Z]WE3!#Z]3?!#Z]06QE>!$_//PQ3OQ9mQ9mfi!#Z]&!&>e$!#W]$\!$>b~!$>b~!$>b<!$p/+!&:P%pB!$>l~!$>l~!$>l1Q9m!#_9+m!-D/+!&y^%mO2SFJQ1P!sN'SFK!#Va%!s<+_O2SFL!#Va%JQFK!s+$LQ;c!s/$J!#Va&J!#VaD!yl$!#a&&m!#Va8!$3g~!$3g~!$3g0!#~2W<!#M[+<;!#EMB!#69%!5#r&!#@>$M!x'%!0^x&!#B3$SFN!#A^-!{U/^!{S$+06VO!$@L~!$@L~!$@Li!#jC%6O2Q2O!#?vE5!#?vA6!#?v09QE=!#6d/!1y%/!s/+!/lp&!2@S,!-Qi'!sI'!#6|~!#6|~!#6|<!1|$'!#6v~!#6v~!#6v5!x/+!#6|&!s7-!#7&%4[Q1P!sO1SFO!}x%!sB3_O2SFP!#7'$4[QFO!s+$PQ;cQ4[Q4[!#7'%4[!#7'D!z34!&2$&!wL'!#7=~!#7=~!#7=D!#S{'!#T+A!#hR'>]!s/Z>^!#g[$SFQ!#gfE!#fO&!'%-0<Z!/D\/!s2-SFR!s7$!sd1!s66Y!#g{1!s+/>_!t,;!sp4!'jF'Xf4!#h}0O4SFS!#:vC!#a1[9FO2!#a-3T!#bI|9\O2SFU!tA4V!tAw<d!t64W!#cYp<_!#cYF6wQ<tO3SFX!#cYI<a!#OkAX!#c/3SFY!#c2}U!#ai'fO7SFZ!wtD!/EDZ7DQ<k!#eM[?mQ<oO!/+}p!/x$$!#c8x!/'gH!#6SM!#bP$7!#bP2[QF[!sB&5!sB3\!$C;%;!#bh%3Q1af5!-'U&F]!$CL,<Q1MQF]!#bg'SF^!/+g%1FQFAf!3^q%C9fDO2Q=AQ=BQ!'%#,!#b`a!#bfS!/?%T!#c+$d!#c+%!$EM$!#=K'SF_Q4[!$$F/d!$$F%!s\%!$Ej',1S!12F/!+~6-!#E=+SfTfUp+01Yp+03ap+04H!+~F'\p+061p+06UO!'#m$!$Y;~!$Y;~!$Y;dcQ28!#JOE8!#JOA9!#JO0!%Zf'!#JT/!2E:+6;O1!s0,fm!#JV%!sB-!/ag'!%Hd&!#ZV~!#ZV~!#ZV>O!#ZS'p!#JY~!#JY~!#JY3!x2,!#JZ&!s8/!#Z_/!s?+O2SF`Q1P!sc2SFa!#Zm%!sC3_O2SFb!#Zt%`QFa!s+$bQ;c!s/$`!#Zt&`!#JoD!zN6!/1d&!tm,!#[1~!#[1~!#[1y!#?F<!%r`0!#[MSXO2SFcO2Q!#[;4!wS$^!#[6$W!#[6~!#[6~!#[6jEc!6ms$!#7]B;!#7]A<O4eQ!-w&$Dx!-w&:!s$7!-tv+!so$!%lN%VQEPO3O4SFdeQFdQ!-w41=QE]!-w4'E<!s/'!%m5&!%mh+!%nC&!%nU'!%o&+!sA'!%ou4!%p\'!%q1+!%qn&DzQ!-w-&!s$7SFe!-wB0=QE]QFeO4SFfeQFfQ!-w=1@!-w=$Fg!-w=7!8}8$SFh!-w=$Fi!sG6|O2SFj!-w=-Fk!sM6~O2SFl!-w=$Fm!sG527O2SFn!-w=$Fo!sG6<O2SFp!-w=$Fq!sG6CO2SFr!-w=$Fs!sG6LO2SFt!-w=$Fu!sG6VO2SFv!-w=$Fw!,he$FxO2SFyO2SFzO2SF{O2SF!uk$}O2SF~!-w=$1Q=eQFiQF~p+05m!s4$kQF}p+05i!s4$mQF|p+05e!s4$oQF{p+05a!s4$qQFzp+05]!s4$sQFyp+05Y!s4$uQFxp+05U!s4$w!-w=%T!-w=AFg!&77/@!%bjlCQ!%bj1=O!'+q+!%bg7=!%bgLG0!-y$5Fh!uB&G!%x[$!sD2j!sD,!-xx4Fl!sb-!-xh3Fn!sD-2!sD4p!sD-!-xB3Fr!sD-!-x73Ft!sD-!-wa3Fv!sD-!-wa?G1eQG1eQ>;QG0!x8%>>O3SG2eQG2Q=eQ!-qQ$!-q0$!-pm$!-pQ$>O!t>$!%3S,DO2SG3!#L+%DQ1RQ>AO1SG4O2SG5O2SG6!sY/!xP,>O1O1SG7O2SG8Q1PQG7QCeO2SG9O2SG:!s\&!#dZ1>CO2SG;O2SG<!s~1O!s{'2SG=!#AF+>!+_v$>@O1SG>O2SG?O2SG@!}>%GAO2SGBO2SG!t#$!uD$EO2SGFO2SGG!-ovX!#@e~!#@e8!%{;-^O2SGH!#s:$GI!v=&GH!%uU:`O2SGJ!#S#5SGK!${,J!%{8']!${$~!${$~!${$3!x\~!x\dGIQ!wbD>VQ!-n=1!wb~!wb~!wb6!-nC'GGQ!-nCU!wv~!wv]!#_KK!s%$FQ!$VnC<Xf:!#lc,!+Ws0!'p3$:O2SGL!sM0!s2-!$W?5:!sk'Yf:QB{!#n=1!sL-!03=$GM!#M?B!#l\D!#kcD!#juD!#gYD!#No9>eQ<iO7SGN!sgZ<hQ<kO7SGO!sg[^Q<oO7SGP!sg[nQ=<O7SGQ!sg+!-l'+!#gwv46i4Q5__x!6G:$4Qp!#h4@!{^P1JQ1Kf9!#gm1GRQGR!sB&6!sB3SQ!#g<$=O2SG!8#a$!$KB&4f5O2O2f?O2SGU!#?1'f<O2SGVfAO2SGWQ1FQGVfCO2SGX!s3&EO2SGYQ!,{a$!|T$Z!sa$`Q1af<!#i5&G[Q!+?%$;O2SG\!#@6&jf;!-d#$G]!#h_c!#heY!'hL$4Qp!#hq?!,g>1!#Ch$e!+mp$G^!#?&/e!#hZ%SG_!sK%!,gk8!#hf:!+A?'fTfUfVp+03bp+04@p+04I!,Ei']p+062p+06V!$M_%Jp!#?S~!#?S~!#?S~!#?S~!#?S9uQ!-ks2a!#?T~!#?T~!#?T9JQGFQ!-kyU!ww~!ww^!-l#8A!#I4~!#I4~!#I4~!#I4~!#I4<yQ!-h|5A!|b~!|b~!|b<LQGEQ!-i&U!|b~!|bf!%Ns1I!|c~!|c~!|c~!|c~!|cA}Q!-fG6I!|d~!|d~!|d<OQGDQ!-fMU!w{~!w{^!-fS12!#u1~!#u1~!#u10!|\~!|\~!|\0?2Q?3Q!0sa~!0sa~!0sa0!|J'G6QGC!s/$3QG5!#:0~!#:0~!#:03G^p!5Dt&b!#:+~!#:+~!#:+~!#:+~!#:+:!%`J\!$G09rQ=?!%^nJ!-pN-G4O!/0LP!#ZE&Ff1Q80!${Y$1!sm$!#W822@!%^@$!#s0$e!$?R$!zE~!zE~!zE;!#3>%:QGB!s/$8QG9!#3>~!#3>~!#3>31!74{+6_!#wU$`!%F&$G!'DO$!#3S~!#3S~!#3S~!#3S~!#3S~!#3S1<:!#3SVCe!#3S]!$n_$Pf1!sm$!#3S<QG`!zA~!zA~!zA?!#3O%<QGAQ=eQ4[QG;!#Rq~!#Rq~!#Rq4]!#g/++04M!#3>~!#3>~!#3>~!#3>~!#3>=!#q4G!%RR1AlQ!/hl+Ga!sE&!s/\!%Ri1!$7''!#4u&!$gjD!#y>~!#y>,Y!#y`d!$b;[?m!$b;G!$aUO>U!$aS~!$aS?!z7J!$a4$F\Q!$`<'=2Q=3Q=4!+bs$>C!%C]~!%C]+!$_uB!#v&%bQG^Q!$_Q$!#u`2!$_?I!#uW&1Z!#u\'I!#uR1O!+`5$!#;8~!#;8~!#;82@!-3z%G=QG?!#Ga~!#Ga~!#Ga7O!#G^%!7VI$!s5+p+06X!#T5~!#T5~!#T5~!#T5~!#T5~!#T52>!#T5W>!#G`^c!#T5'>!#G`?!zC+!zO~!zO~!zOF!/F31!$Q;/!$Ib&!/F6'A!$Q8lD!sJ&G7Q!$Q+=>!$Q+Mb!/Gm$G!xJ%QGc!/FJ9Gb!/Gm$Gd!sO&d!sO>^O2SG!,=W%Ge!/Gm9Gb!/Gm$Gf!sO&f!sx>`O2SGg!sO&g!/Gm&!sO5CdO2SGh!sO&h!#\f$!sO7E4O2SGi!sO&i!#Pb$!sO87O2SG!,9n%Gj!tr=E:O2SGk!sO&k!|z%2!$R:9leQGleQ?<QGbQ!+Hf$!+QVXCdQG4O4SGm!s@3E4QCeO4SGn!s@47!/Il$Go!s@4:QG>O4SGp!+J47SGqO2SGreQGrQ?FQ!/I\'B!{ImE!sa'!#[Z&?!$Y[B?!{UL!/KG$GseQGsQ=e!/H@+A!u>&C!u>mF!sJ&9w!u2?@!}aNtQ?OO4SG!/:Z$!u1,GtQ!/LC5cO3SGv!/JK$GwO4SGx!s^BRQ28!/LC$Gy!s^&zO4SG{!s^5?XO4SG|!s?6[O4SG}!t8A!'XY$?MO3SG~!t8%H0O4SH1!s^B3!s^+H2!s^&!s'$4!s^A!'X?$!s^%5!s^&6O4SH7!t>B6Q2OQ9VO3SH8!s^&9O4SH:!$Z6$H;O2SH<O2SH=O2SH>O2SH?O2SH@O2SHA!$Z6$?`Q!/N'O!#@P~!#@P85aQ!$YR%SHB!#^<&J!$Z%:bO!$A}%H!2t-2HD!#A=5!#F0%0!/Nv-!#NK>!#A[2!$PI:!%>a,X!/O&1!%>F-!sg7?c!%>i1!%?r?>_f3Q<YO4SHE!#=}%!#C<A!/LDD!%ybD!%xiD!#VIE!%uEZ?j!%thG!$P^=f!%9X_i!sd-!/K#&!#V;~!#V;1!$OQG!{~$20f3!-r$&!/KD'!%t,$F\Q!1P/$<!%sV$!#VT%AQFD!#VJ~!#VJD!%754g!$ME$HF!~F0g!~F+G!sK%!$MEB!#;F$Gf2fVfWfXp!&s]%!1<W$Op+04_p+064O!,7n$!#QL~!#QL~!#QL+!/L/R!#8$~!#8$8HBQ!#7;7!$01/zQ!/J%1_O3SH!%;Z~!%;Z~!%;Z/!-j,8Gt!/J/$HI!%BY'MQ20QHI!-j,3Gt!/J&/@0!-\Z+AQGtQ!/Ia&!s1%!-\L3GueQ=eQGxQHAQ=eQ!/IV/!7oM&!yX~!yX~!yX,!#e=J!s%%!$g<,!$eQ~!$eQp!$e2D!$dkD!$dLD!$d,,@6!#;<~!,NQ$!$c|p!$cf$GSQGTQGUQGWQGXQGYQGZQG[Q!$b8'20QG]!/IvV!#;Zk!$b6WHFQ!#;MJ!$al:!#;[0B!#;`6p+06X!$al~!$al~!$al~!$aly!#53HQ!#f9W!/J{ZcO!/;iX!tw&!/Jx/!8&#6pB!/Ju4c!#en~!#en~!#en6!#>&4[O2SHJ!/J{0HJ!v=,!#>&+GvO!-sl4Gw!/;x-AQGt!-si+GwO3SHK!#>C'HK!#>C5x!#>C${QH@Q=eQ6<Q@;!{~~!{~~!{~f!/Jm,!%dFE!&jT'!{kP;!9&t'0f1!&j-$HLO2SHM!{p9I!#Fx,p!#6u~!#6u~!#6u~!#6u~!#6u7Q@<Q@=Q!#KL~!#KL~!#KL3!#4F7RO2SHN!%_b$!#4F'N!/I@3GtQGy!#4F6z!#4F=zO3SHO!#4F+O!#4F5{!#4F$|QH?Q=eQ@BQ!/HdO!yO~!yO:@DQ@F!%>E/aO2SHP!#WN%!8XU&HP!#cB:!#8@+!#Dt-SHR!#LPL!#F|8!#c<R7!#c<47!#c<;Ao!&e+1!sr3!#bwJ!/IO,!#Ly:!#bUe!#`g9F?!0,rG!#bq=_!#bq_a!#bq_f!#bq=!&XkwB!#biH@H!%t$+4!%2u1HSQ1FQB:!1xH&B:f<!s0+>!s0+@O2Q!23{%NQC;!#NVW!#NDM!#brHhQ3E!$Z%$h!#bWH@@f7fXfYp!$Z\%!0/]4!2bR~!2bR~!2bR%!#9B$!2[f'!/OMR!#=}~!#=}]IQ@J!2g5~!2g5~!2g5'!#bKBgO2SHT!#bK1T!#bK7!/MR,!/MD-!#bK$N!#bK+!/M65G|!#=f$}QH>Q!/M6$@O!y8~!y8~!y8-!/M$14!$vY~!$vY~!$vY~!$vYs!}qHPQ@Q!}q~!}q~!}q7!}o8aO2SHU!/J~0HU!/J~3Gt!/J~/!/Jp-!}o%T!}o,!/Jb5G}!}o$H1QH=Q!/jq+R!tA+2Q!#32+!yNN!y6%!yT<!#mD~!#mDEQ!#Gf^4Q?bO4!&Bi-!s20!sg7BD!sU<4!t+4!t<4c!$C&&SHV!',?y!-yc+iQEi!/kb8!#I6d!#Hl<!0Q696O6SHW!#GcD!0RY[?mQ!0R>/?o!#H#&SHX!#H+X!&y_G!#[h&!&X=%!$'H,HSQ?tQ?uQ?vQ!0N}=HY!#F~D2!/na6bQHF!#mc0!#FP$QfIfW!$%n0_O!uk%!$%d~!$%d~!$%d0P!#l}~!#l}~!#l}d|!#c}HEj!#lj\?0Q!'`D&2OO2SHZ!#ll=!%>]0KO3SH!x`$!#HT~!#HT~!#HTC>8O2SH\!#HT1\!#HT6G~!#_U5H0!#_U<H0O3SH]!#_U+]!#=|4H1!#=|$4QH<!#=|,A!#=|+@!#=|W!|6G!|0%!|<&!#=|~!#=|P!#<9~!#<9%eQEo!#<9A!#9[~HM!#9L,!#8}r@fC!#8}~!#8}~!#8}H9!#8}~!#8}~!#8}d!0;gIEp!#~i]WQ1MQHL!#8s9Q!$=Y~!$=Y~!$=YI>3O2SH^!#8^1^!#8^6H2!#8^63!#8^=3O3SH_!#8^+_!#8^54!#8^$7QH;!#8^+9b!tZ+9a!#8^{!#O\~!#O\=Q!#OVA!#N-&!#N}9!1lE-!s21!se1!s65?b!$k%'!#9g{F:!#No~!#NoM5O6!#oQ^!#OR/!#NJ+!#;hP2!-f,:!$&u,!}6$`!#N6-Dt!,BP,!}g&f4O2SHa!0v[$FQHaf7!|0%!sn%4!}v&!#nZP2!+$J+4I!#<L&p,1SQ9afO!#<C,_!,Lz%!#<>~!#<>~!#<>04!#<>~!#<>~!#<>~!#<>/FF!#<>c`!#<>~!#<>~!#<>aE0O2SHb!#<>1b!#<>75!#<>66!#<>=6O3SHc!#<>+c!#<>57!#<>$:!1Ng&6!#Mn&!#y5&9V!#<<~!#<<~!#<<4Q!$<'~!$<'&j!$<'_HZ!#Vz:b!#Vz2pB!$Kr~!$Kr~!$Kr~!$Kr~!$Krp!#]sI!+-[19V!$Kr`!#^-,!~9+!#6v6!#]n~!#]n~!#]n2!#L476O2SHd!#i9&!#6t%d!v/,!#6t,8!#6t69!#6t=9O3SHe!#6t+e!#6t5:e!%498!0@Q'!sz$!0?z%!0@F&Gw!s/'zQ!0@F4!s/%H0!s/'3!s/'6!s/'9Q!0@b-!s$'SHfO4SHgeQHgQ!-px%!0@T?!/`GDI!%'WlL!sa'!%,o&F!%,oBF!%'cKf!0B:1!0B06!0B'=HhQ!0A_'!0A@'!0@y'!0@U'!0@6'@cQ!0@?:>8Q!0A<1Hi!sS=3!sS4j!sS<:[Q9_!0AA&Hk!sN<E0!s{4l!tP=6Q2O!s{+m!tK=RQ28!sN+n!sN@3!sN+oQ@dO3SHpO3SHqO3SHrO3SHsO3SHtO3SHuO3SHvO3SHwO3SHxO3SHyO3SHzO3SH{!-xn+@kQ!0C%0!0Bt+!/Rc%rQ@vQ@wQ@xQ@zQ@|Q@~QA0QA2Q!0=s1A4QA6QA7QA8QA9QA:QA;QA<QA=Q!0;D1A?QAAQABQACQADQAEQAFQAGQAHQ!08m4!$GJ'!0{4'H|Q!+5r'E!0BB&!+5e%!,V7$O2QET!'p]+SH}Q7w!,VT'H~!+5c2!&`?&I!%qG$QI!'Tc$!#8D&SI1Q@y!sL,2Q!+5Q-EY!#5v$EY!+59/SI3Q@}Q!,WB&I4!+5?/!%-V%!+52,SI5QA1!%-o'I6!+58/!$Jj%QHP!sV,7Q2=!s?'SI8Q1KQHCQ1!/N`~!/N`S!#?#8!$DmD!s%%!%^x1!04V'!/M7'!,vR'BwQ!05;A!+3q+!+3:3!/M'+lO3SI9!04}>SI:!$+{K9QB~!/K`1I;!/Lp99QB|!sR1!$,E9!s+%>_!/Lk1!/N#2SI<!05Z4!sY2}!$,P%I=!#]TY!+3<DA{Q<aO7O8SI>!#\%C!s=9!/JjE!05}AC2!05r0I?!t`%@!t`[!0,/J!04c,AxQC2O3SI!'Jr'8SIB!v1|!#twF!04H&21O1O2SIC!#bF&!sc@IC!04E4ID!vh~!vh$!047,A~QICO3SIE!#IR,!ve~!veBAr!ym+FQ<i!v-%G!v-~!v-$!03y,B3!0;7$IH!v-L!'RqVA!/W73II!t6w!0;w+9!zU%J!tF4K!v|D!x<\IJ!x<+L!%mI0!05Y&SIM!s,%NO!%%:}!%=V\!+3g&FAf:!#?r+O!/P]%<Q!/O^+SIP!/PY4!0694B9f;O2SIQ!#?`+R!/Ot%C9Q1Pf;!/i&0IS!/P_1!061&B;f<O2SIT!so'Q5wQG!7}J%!/PQ1C:f=!+4~3<!$\61IUQI!&g`,=O2SIVf!3OE%!#Tp$:!+N/$IWQ20f;!s3&X!#R/'IX!ub1!sN$Q1jf<!$]2$!/PjNSIY!sGApB!%+CZ!$]191Pp+04?!%@t$IZQ1Pfa!/U3$I[!v2&SO2SI\QFEfSfZfafL!sX$p,1SfTf[fb!+5C%_f`fffgfnfop+04<OGSI]p!#X+'!07Bm4R2r!+4F$Ri4S2q!s2%S!sD$!:f#$q!s+$!:\<$s!s+$tpB!/R<1!/R69!/R&$!+6D~!+6Dk!07CED!#Uzl!s1&!#Uz+A!#UzBA!%Z_LI^!09-;I_eQ!s&'!#Y/$HhQ@_QHz!09-B!/K%R!#d#~!#d#9QQHRQB!#`o~!#`oj!z'@I^!%,`$I`!0221IaeQ!s&'!x',`QHy!022r!x'~!x'A!wq%!x'~!x'~!x'+RO2SIb!0/K1IceQ!s&'!x',aQHx!}0,BRQ!0/$@BTQBUQBVQBWQBXQBYQBZQB[QB\Q!0+U1B^QB`QBaQBbQBcQBdQBeQBfQBgQ!0%~1BiQBkQBlQBmQBnQBoQBpQBqQBrQ!0#O1H|QH}QH~QI1QI2QI3QI4QI5QI6QI7Q!#X?~!#X?~!#X??!s%%!#W`$!/~V+!3yG1>O2SId!+dU'!#Wm'>Z!0$>>!sc&?O2SIe!#YG2I9Q!0$,CId!#Y72!0hV+ZO3!0$&>!sO+Ie!u,+!t^&=O2!s71<O2Q!0#yh;!s<'Zf;!#YM/!s4-!0#vAGL!sa24!t2:!'7:$;O2!sV1!#ZdA<X!tZ0!ss'B{!u#>3!u\;!s+%Y!sx2!t[2!#[/Y!+cXJ!0#W=4FO2O3Q!0#Df!#\eHi!#Up~Q<kQ!#\5$!#U@~1KQ!0$5$!#[|,!t>C!#Z&~!t`%5!t`$!#Yt~!#Yt%IFQ<o!w&~!w&+!zt$!#Y6M!#XHD!#WJ[ILQ=<!#Vu,!0$X2!#Vq|4Qi4T5__x!:^b$4T!#W-b!s%%!0$y6;!0$y1!#WX$B8!0dX,!#WU$?Q1Pf<!0%4?7!0%46;!#V</!#WS$IVQ1Pf=!ss:20f9!0%1'C:f>!sf4!#SW$>O2fD!se4f!0#z$aQ2?f8!'?{$!#Wb1>!#Wb2fQIf!s},?O2fHO!-_y&!18^$!#Wl+!;8p$SIgQ20f=!s3&h!#Wl+h!#Wl1g!#Wl%>!%5n$!0%Xc!#Wuq!%]:$4T!#X%=IZQI[Q!#W`$?!#Wb/!0&=%!#Wd$D!#Wf9p+06DO!#W2$!#WhqpB214Rp!#W\~!#W\~!#W\}I^!0&r;IieQ!s&'!#KT+bQHw!0&rBC>QC?!#PY~!#PYi!/~]~!/~]b!#PYL!/~c4IjeQ!s&'!x$,cQHv!/~cr!x$~!x$A!/zT~!/zTa!x$FI`!/zZ1IkeQ!s&'!wx+HiQHu!0]u/5h!}_$!#8x$Q6EQ5h!#<50R!#Um2z!0]o+!#bK,?O2!1HX,!s=+!0Wz&!s|$3:!sW1SIlO!,B`0!su0!0X$-Il!$0a%l!#=O0@y!tR3!0X$,!s[%MQIl!,>t3!s[2!0WX&5h!,>e1!sN:Il!s@+!#>]+h!s@&!1Ef%P!v33P!v,,2Q!v,&!;dV%Im!v#2P!uy6m!uy&m!uy5P!us6m!us&m!us5P!uE22Q!um3!sH3ImQ2!$3:'!sV$!s:$!0]g%C!ua26C!ua,6E!0]d%!;c&%In!ua1!sc'!ua0n!ua&n!ua4!t:+!ua/!1Gg%In!ua4!sU+!0]R'E!ua2!sH4InQ6C!#Ej+E!s:&!#\x~!#\x~!#\x`!$4U9!$4-=!#Wb'!+VF/!$4@9!$3d,!sh,!$3W&!#WKB!$2iD!$1Q~t!us$!1?Z39UO2SIoQ<!15V&!#Tf~!#TfV!t{%IoQEi!tk&!#TqL!$-O~!$2t$o!#T1:!$&M$!$&J~!$&J^IOQ!$%|7`!#<:/!$%r+Q!$%T4OO2Q!$%J,!$#+~!$#+7!#N%-!#N#-!#;/'!#~hA!wE$!#M{~!#M{~!#M{~!#M{z!,iZ7O2SIpeQ!s&'!#D#+jQHt!$Nn3A!$Nne@q!;|h&!#@y,!1?~+Q2!0w}%!;}5&Iq!#@y19!#>>5q!#>>%q!#@y49!#>>5q!#>>%q!#@y49!#@y2@!#@y2!sH3IqQ2!4sj'!sV$!s:$1!$Q#N!#>h~!#>h~!#>hh!$J#D!#=Qf!$FuD!#<:~!#<:,AuQEo!#<:<!$=x~!$=x`!#:T$IR!#:+58!#:+~!#:+BQ!$9'xp!#9D~!#9D~!#9D~!#9D'3!#9D9reQ!s&'!#9D+kQHs!#[?3!,r5$!#[?~!#[?w!%g,@!|8%!$sz2!0[&~!0[&-!6Qq'!#45E@7!0[&o@8!#mo'@8!0Zwg!s+$!#_F~!#_F~I`!,Q<-O2SIseQ!s&'!|#,lQHr!#BE29b!#BEi4!#BE24!#BE+9a!,z{'!#BE$t!#BE14!#BE5t!#BE%t!#BE44!#BE5t!#BE%t!#BE44!#A{19a!#BE2!sH3It!,z{-9a!s:&!#BE~!#BE~!#BE~!#BE~!#BE~!#BEsF9!#BE~!#BE~!#BE93!#BE~!#BE~!#BE~!#BE~!#BE~!#BEF!,ZC7O2SIueQ!s&'!#9D+mQHq!#qd,!#nJ&4`!,Yz%!#BJ%z!#BJ~!#BJ~!#BJ4!%7C>!#A}8!-GRB!#3C$Ej!#AS'!-G]REm!#A=%El!#A=$!-GQ-Q!-GD~!-GD~!-GD5!#J?A!,RW1O2SIveQ!s&'!zs,nQHp!$U049!$U0~!$U0{!znwq!znHp!1`B[Es!zn'r!1`B`!s+$!#H~~!#H~~Ib!,6s-O2SIweQ!s&'!zk,o!1,}-!zk+4!zk~!zk~!zkuF!1h/GF!1h/\F!1h/&FH!zk~!zk~!zkl3!zk0xeQ!s&'!1+g$Hh!,,Q>!0dN+I!%@w'^QH{O3SIyO3SIzeQIzQ78QCHQIyO!1+h%QCI!0i[%3!7?a?E:O1SI{!,o`$!s$/SI|!1&VP33Q!1&H$!s$%SI}Q2!1%V;!1&3/!1&$>!1%r$Dy!$\\$!sJ+Q!t&>!sf6E1!sf2!sJ75!sJ1!s<&8!s<8;O2Q!1'B0!s$1SI~Q!1'K'Gq!1'K%2!$q^dH!sa'!$q^&B!$q^BB!$q^>O2QHfO5O7Q!yc$J0dQJ0Q!1+x0I|QI}QI~!uA&Hfp!1+a$!uCeI!uC3C!uCCC!uC?SJ1!1-[5DQ2aQ!1-V%kO1SJ!1+n'!1-V/:SQ2h!s4,!1-J&!1-S'!1-K'!1-C'!1-;'!1-34!1-''E!1,9&E8!s/';!sA,!1&wAJ3Q!0M=%QI{Q!'X:U!'X%'!'Wp'!'W_'GpQ!0yq-!s$'!sD$!0yy,Gv!s/'y!sA'!0yy,!sA&~!s/&H2!s/'5!s/'8Q!0zE3!t9+!0z=0!0xb-HoQE;!0xy4HnQE8!s=6mQE5!s=6l!0zA<HkQE!s=7j!sY>i!sB4!0{y7DyO4Q!0zV%!s$19SJ4QFe!#7t%78Q!0zO3!sF$O4SJ5!#7m%mQ!0zJ'!#75$!}?%!#3`4J1!~$&SJ6Q!0zf+J5!0zf$!0Rl$Q!0w0$27!0w03Iy!0w05G!%#DlJQ!~G2D!~GCD!%#DLJ7!0xs0I!vP6J6O7!0y24QCxQJ7QCyQJ4O1SJ8!0y$7QC{QC|QJ!&t[$3!}P$9Q1JQ!0Q1-I!0hjAEQJ7QJ4!0X7<!:0U%6!:0U3!,7[$J7QD2!tu&:O2!0YC$J7!sX%D5!s@&;!0xROH!xOmK!xO3E!xOCE!xON<Q!wa0!wD5J!wDBFQJ<!wD@!8l?%6F!wD:<Q!w<-<!sy&;!0z7P!0~#/9lp!0~A'!0YII!8^X$J=O!0YL>!;HOJ6!;HO=!1$p0O2!yb1f!0ya3J!y^m!1H2$KQJ=!yR?G!yRN>!yR4!1$R?J>!y>5!1$85J>!y#/>!sb&;!0zm>K!vDmN!sa'!y1'H!||CH!vPN?QJ8!0|X,!||+D>Q!1#m2!v[0IQJ?!v[6!1&S+!0|%&J?!v[/?!sb&;!0|%H!0|y,!|T'!;J7N6K!|T%@!|T@K!|TK!;J:F!1#p2!|_6!1%&,!y;lP!y;3J!y;CJ!y;LQJ8!0}I,!y8,!0}@&P!#76AL!ue&N!uem!#Ox$KQJ@!uY?K!{nNA!#9$?N!#9$%!??C1!0~w&JA!{J/A!sP%!{J3!v]3EQ!1%z2!vT0M!vT&O!vTmR!sa'!y;'L!y;CL!v`NB!~m6!1-^+!1$3&JB!vI/B!u`%!vI0!~k=H!~k4!8nWN6O!~k%C!~k@!8nZJ6!8nZF!1+32!~k6!y%0KQ!1+e?P!y%&R!y%mU!sJ&JC!xu?O!xuND!|W@R!|W&!?CV1!1%>&JD!y4/D!sP%!y41!v//Q!v/&S!v/mV!sa'!yL'P!|2CP!v;NE!|26!10/+!1&g&JE!u|/E!u`%!u|-!|0=N!|04!8n'N6S!|0%F!|0@!8n-J6!8n-K6W!1&PP!1-}+!xelX!xe3R!xeCR!#<-M!{w>V!{w&!?Ge1!1+80V!u_mY!sJ&JF!uS?S!{:NG!zk/G!uB%!zk0!z_/!12-+!1,U$kO1SJHp!126,SJI!1,U8!sa2!v;+W!v;mZ!sa'!xt'T!xtCT!vGNJQJ2!vG+J!uj%!1/@?!128,>Q!vD%!>co&!|9%!1-~$JI!1-~/lQJH!-Y0&kO!1-~1l!1-~'JHO!1-~+2!$4=$!1-~'kQ1gQ!1-y%k!1-y$JH!1-y'JH!~F$!tx/!10x+!1-_%!10w+!1-Z&l!1-Z3!12p,?!#4]%!8rb'!1-@:!1-t,!#59&!9}vN6!9}v%SJK!#59=!sK$SJL!#5<F!9}|K6]!1-/U!vv-!ud&!?OD4!1,o-!1,e1X!u?%MO1SJNO3SJO!sW$!1,S&!1,I-!sQ&PO3SJQO2SJRO2SJ!8#s'SJT!uv0!1,E'!?Oe&SJU!sP'V!t3$!1,00!1,#'!?On5SJWO2SJXO2SJY!1,#&JTQJYQ2fQ=eQD[QJSQ!1+7%Z!~\0[!~\m^!sJ&JM!~P?X!~PNZQDnQJ3Q2g!xU$1Q1iQ2hO1SJ[f=Q2g!-/e%=QJ[O2!8A/%!uX$J[!|{,[Q!1,y-iO!1,y&!~R-J[Q2i!-TK&h!~R2J[!~R+2i!~R2efB!tk$f0!0vn$4;!wA$OQJR!w5'\!#?{&!uC+7!uC&JNf=Q27!u;,N!u;$JO!u0'K!u0/D]!u0+!sU&KO2!tP&7!tP3D_QJQ!tP'^!tP4m!tP&2of=Q2m!tP+2oO2SJ\O6QD_!11X&o!v]0o!tS+J\!tK&m!tK0!tB&`!tB4q!ul'Pf=Q2q!ul,P!ul%Q!ul'L!ul0a!ul3L!ul+q!tG/!${1$!~f$5!wJ$VQJXQ2eQDlQJUfOf!7[d'!15[%gQJWQ!1527Z!{ym]!sa'!#3W&W!#;WBW!#AML!vw&w!x;'yQDoQ!16^&D!3#{$!16%,QDrf1Q32!15f-!v-$!15`3!s`$!$Bh%!s2$>!sN$=!s+$!15IA!12,$!15BB!sL&A!sLG!15<>!tl$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$Ji4U3Hsz!s3$Ui4V3Hhc!s3$VpB!149&n10214912001021114B1113l!sN$!$FH%Q!1NOE!>XQ%6!>XQ@6!>XQN6!>XQC6!>XQJ6!>XQK6!>XQEei4W3GA!yJ%Wi4X3_!=0]$4Xi4Y4Q1!=6'$4Y!xe+0!xe9i4Z3_!=14$4Z!xl7!sS1[3_!=1N$4[!sSE\3_!=1o$4\!z<Ci4]3Q9!u&%]!sSE^3Q88!sS$^!tUE_3_!=33$4_!sSE`3_!=3T$4`!tUEa3_!=3n$4a!t$C!s+$5!sy?!11O$b4H17!u~%bi4c5HSPL!vb%c!t1+0!t1G!sL72127!|XF5F!|X%5D!|X@5D!|XN5D!|XC5D!|XJ5G!|XK5H!|XHd3Z!8?%$4di4e3C!=`O$4e!s+%i4f3C1!s9%fi4g3C!$U#$4gi4h3MZm!s3$hi4i2T!sL%i!z'%i4j2A!x9%j!x&Ci4k2A!}<%k!xVG!z\,!sL@!zUR!{}=l2A!{|%l!sREm2A!{{%m!sR?!1Ee&4_i4n3SST!s3$n!t,Eo3SPB!sS$o!uTG!vH-1!vH~!vH+p3SSS!sy$p!sSEq3RTC!sS$q!vJH\i4r2MP!s2$r!t,Es2M!tY%s!uzH_!vn~!vn\t3Hs!1SX$t!sS'!#6<<u2H!vm%ui4v3HG!1OH$vi4w2MF!s2$w!t@Ex3H!>PP$4x!sSEy3HRD!sS$y!sSEz3HR!tn%z!sSC!sF+!~=?[!sLH\!sLH_!sLH!xk~!xk1!x>%{3HS!#;D${i4|3HRZ!s3$|!tzCi4}2H!#3'$}!yL+!#;W9pB213G!s+$Hi4~5E!8m=&4~pB013F!t;7!#G:2!sg+502S!s2$!=sr$50i513WG1!s3$!#??%!vB%!uz2!u@;522W!zL$52!whG50!sLC!w<D532DA!t~$3i543HHI!s3$4i553Hfl!s3$5i563HFK!s3$6i573HKF!s3$7i583HIN!t[$8i594HOUT!s4$9!ucE:5Hstrm!sU$:!y\Ci5;3H!#8Z$5;!sSE<3HH!}a$5<!sSE=3HPV!sS$=!sSE>2HW!sR$>!sRE?2HS!sR$?!sRE@3Hsp!sS$@!w|EA2Sc!sR$Ai5B2Sn!s2$B!w9EC2Bx!sR$C!sRED3Rh!t3%D!zKG3H!uZEE2R!sx%E!sREF2C!sR%F!sREG2R!uy%G!sREH2C!sR%!t~FI3Rxl!sS$I!sSEJ3C!sS&J!sSEK2Re!sR$K!sREL2C!sR%L!sREM3Cos!sS$M!sSEN3Rt!}5%N!sSEO3C!sS&O!sSEP2Rt!sR$P!sREQ2C!sR%Q!sRER2G8!sR$R!sRES2G1!sR$S!sRET2G!s2$5T!sR?!}2%U3P!=a1$5Ui5V3P!=`'$5V!s`'!#PQ;5W3P!=`7$5W!sSEX3P!=`W$5X!sSEY3P!-?r$5Y!ucEZ2P!u%%!#UZD5[3P!=bl$5!#UZD5\3P!=c_$5!#UZD5]2P2!sR$]!t#=i5^5HPB!=bz$5^i5_3Had!s3$_i5`4Hp!=f]$5`i5a2E!#<%$ai5b3HR4!s3$bi5c4HFR3!s4$ci5d3HAF!s3$di5e3HDI!s3$ei5f5regs!vd%fi5g1Y!s1$gpB013ki5h2m!t;%hi5i4reg!|v%io").
Qed.

(** *      crc32's return (+0xf5c -> +0xf70): strm->adler := the crc *)
(* both: crc32_z's return (+0x12ac -> +0x12bc): the shadow byte of strm + 96 through s2 (x18), then the store
   through s9 (x25). The both code does not reload strm here: no exit fact on a3, and a1 is the one register
   written *)
Lemma gzr4b_blk : forall regs m1 m Y (regs0 : bvmap 5 word) c,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((strm + 96) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 96) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw c -> 0 <= c < 2 ^ 64 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x12ac)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x12bc)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) c)) /\ AF M
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRz FRzd G HH HKW.
  intros regs m1 m Y regs0 c HDI HAF HFR3 P2 P18 P25 P10 Hc.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  open_r4m HDI HAF.
  unfold HIGHMEM_LO, DEFL_FR6a, ds6a_SIZE in *.
  (* both (deflate+0x12ac .. deflate+0x12bc): one branch, taken (the shadow check of strm + 96); one read (its shadow byte) *)
  run_genB ([(2, EVar 33%nat);
             (18, EAdd (EShr (EAdd (EVar 35%nat) (ELit 96)) 3) (ELit 2147450880)); (25, EAdd (EVar 35%nat) (ELit 96));
             (10, EVar 36%nat)]) 10%nat [true]
    [RVal (ELit 0)] [(36%nat, 2 ^ 64)] [c].
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-GZR4B" g; fail end.
  exists R. eexists. split; [exact Hms|].
  split; [eapply DI_st_adlerD; first [exact HA | exact HDI | reflexivity | lia]|].
  split; [af_chain; exact HAF|].
  split; [aparts; fr_chain; exact HFR3|].
  fr_weak Hfr.
Qed.

(** * R5: gzindex := 0, status := EXTRA_STATE, then D_EXB (+0xf70 -> +0x10f4) *)
(* both: +0x12bc -> +0x1488 (D_EXB); S + 8 is in s4 (x20) from    ; strm + 32 is not reloaded on both: no exit
   fact on s10 *)
Lemma dsl_upd_gzindexD : forall m' S' p' ds' v,
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m' S' p' ds' ->
  0 <= S' -> S' + dsl_SIZE <= 2 ^ 64 ->
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc
    (wbytes m' (zw (S' + 64)) (Z_to_le_bytes 8 v)) S' p' (set_gzindex ds' v).
Proof using .
  intros m' S' p' ds' v H HS0 HS1.
  exact (fields_write_field s6a_segs m' S' _ _ dsl_SIZE 8 64 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) dsl_layout_within HS0 HS1).
Qed.

Local Abbreviation BRm := (BR s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc
                              (DeflKit6a.Fd S p zp ds sp K) mem S p (ds_lit_bufsize ds * 4)).
Local Ltac other9G A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headG UPD :=
  intros m s v HB; pose proof HB as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact B1|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B2|];
  split; [exact B3|];
  split; [dsred; other9G B4|];
  split; [dsred; exact B5|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact B6 | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact B7|]; split; [apply mapped_wbytes; exact B8|];
  intros x Hx; apply wbytes_grows; exact (B9 x Hx).

Lemma BR_st_gzindexD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 64)) (Z_to_le_bytes 8 v)) (set_gzindex s v).
Proof using G HH. scalar_headG dsl_upd_gzindexD. Qed.

Lemma DI_st_gzindexD : forall m1 m X v a, DI m1 m X -> a = S + 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_gzindex X v).
Proof using G HH.
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BR_st_gzindexD; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].
Qed.

Lemma gzr5_blk : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x12bc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1488)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_status (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzindex Y 0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.EXTRA_STATE) /\ AF M
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRs FRsd G HH HKW.
  intros regs m1 m Y regs0 HDI HAF HFR3 P2 P21 P19 P20.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  open_r4m HDI HAF.
  unfold HIGHMEM_LO, DEFL_FR6a, ds6a_SIZE in *.
  open_fr4 HFR3.
  (* both (deflate+0x12bc .. the jump at deflate+0x12f0): two branches, both taken (the shadow checks of S + 64 and S + 8); the
     three reads in order: the shadow byte of S + 64, the shadow address of S + 8 (SP + 96), its byte. The status
     is stored through s4 (x20) *)
  run_genB ([(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (20, EAdd (EVar 32%nat) (ELit 8))])
    20%nat [true; true]
    [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0)]
    ([] : bounds) ([] : list Z).
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-GZR5" g; fail end.
  exists R. eexists. split; [exact Hms|].
  split; [eapply DI_st_statusD; first [exact HA | reflexivity | idtac];
          eapply DI_st_gzindexD; first [exact HA | exact HDI | reflexivity]|].
  split; [af_chain; exact HAF|].
  split; [aparts; fr_chain; exact HFR3|].
  fr_weak Hfr.
Qed.

End Walk.

End FXG.
