(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,             ):                (         ) with the AddrA qualifier wrote no change:
   the text holds no image value. Relabel only: the statements are the 11-15 ones. *)
(* reloc14 8f3a1d1dcf71027e83a20a5e15d8d075 *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): the first trip of the copy loop after
   its __asan_memcpy (+0x1248): pending := pending_buf_size and HCRC_UPDATE(beg)'s test, to the crc32 call or, with
   gzindex += copy, to the inline flush_pending (+0x1318) [t1a_blk]. On DGzA_1's kit, the EXTRA head
   (                     ) and DGzA_9's spill cells. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_R0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_9.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DGzA_C () := KReplay.lz_vm "#%]uI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul8not!v,82eq!v+>7div_mod!uO=sub!sC<6modulo!sc=add!uIG!w:=3mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+4!sL&9micr!sP$9SatDivModCZ_div_nonneg!s,&C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees2E18DSLayout6p_strm!slb=p_pending_buf!vU<>pow!v|$!u1%!z884True!z:>:pow!uq':!u'T8ZlibSpec6zmodel<DeflateState>ds_lit_bufsiz!~O-!tm$9Datatypes4list02I!wq5:ZM!s1';!u-%!te$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#43?!t_L2!vP<3nat!sEC1!vBN2!sRN1!x6B1I!sFA!x&76VarMap1t!v;8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!waC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x+8!t|37!sJF4K!uHL1!{=>5PExpr!t@8!sI2!{b?N!x/8!t]13Op2!yz?!v\$!sF=6option!t78!tx23!sIE!slF5!sIE4!wnF5!v7I3!sMI5!z[<8B!t@&!sH6!~P-CZ!sT$Checker_soundK!#@g:!~P>bool00K!sFA1!tZA=!tZ0!sR6!~B&4f!},5!ts%5False00!#=+X:SymEx2Expr6szwrapC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI45stdpp9bitvector;definitions2bv!#Gg3!{350I!#=0q=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!s}g:!tv&A6a4AF!szi!ty+5FRMSD!syp4SPL!sxq7SPLD176!s{v44!s{g6DGzA_95EXSP0!sws1C8!|[UPropExec4getrK!~1D1K!#HY<1C!se@4BvWf!#4Wc2zw!#IDr:ds!#K[&!t%s9ds_gzhead!t$sC!u',_buf_size!v7wgzindex!t%s8cs_adler!t#s7ds!#Q^$!s~e8GzHeader8gzh_hcrc!#7LkApiF6a:gzx_cellsA!{~Y6MemRel4cell!#3TgSegs6a8s6a_segs!vctt!#X,-!#Yf3opp!t@uime!s{o6gzh_o!v8p=gzh_extra_len!yzr8gzx_bufA!u$o9!u$+!x;<4land!uBwstrA!y<tna!y<q;gzh_commen!#de:x00I!~SU4LibA5ExecF7mstepsF00!#>6_mkst!#3Bm7s6a_rom!#5#_9!s7$_out!#N?<prod!#N?>!sF$1!#9Ur;set!#>k'!#CFl6EXSP2a!vSY9!#AT$Tac6reg_in!#QLA2!#M'p<region_facts!#gEa8p_window!#Bgvw!#A[$!#i}cprev!sle!#DCv<ds_hash!u__Z!tq'zp_ou!#=D<6of_natC!#U9;length!#Ejscs_out_rev!v\tcs_avail!un$!v\a5zp_in!tpf6ZIface7arr_len!#HVvinput!~rq5dsh_K!#W{q6dka_fr!txq9dsh_flush!t|whiC;!s|a7!yf%A:HIGHMEM_LO!zYV3D6S@DeflSlow6_1_free6wf_lbs!vnq6dsh_wf!#=N;3nat!#my,5Lists4List2I!#Fzr;gzx_r!#Mw%!#=CgKitDA@disj_zrf_of_gzxD!#O}vapart!#O}`<!tv$franges!trr<!vy$egionsA!#nrC1!yzlPremA8nul_lenA!#H%8or!#j/W!|2+BlkApi6!|2$3ZRF!u3q7gzx_shA!s|q:aslice_ok!yJW!#Jt,3rng!#4bcShadowA3shz!#:OU!sr+5DAImg5pseg!z~h8Callee6a8!sL$wi!#3wg9!s|%F6a<win_shad_!vcg!#8G%8amem!swg9!w\%WrA3shw!#C^24Znat5Nat2Z9i!$0F&!$3&Bmod!$3&0!#x^E6!sJF3!#7Tm6shz_mD!sxn9shz_shz0D!$;178eq_ind_!#ww+!w%+div9Zplus_mod!|tk4shz0!uUn7cell_m!uS97and_i!#{y:or!$123!s@,!#mQ82ex01!t986!vf%!$#lD6C>!usgGzA_C3FXG4Walk<!#{W$32_nzE!#<uX7BitsLib2BR!#BBp2Fd!swrRZ!#Sww!#Tyw7ds!#T1$!s~vhead!#BR_5cells!#O^qge!#QEb;zsl_scalars!sqb9zsl!#PAl<!#BO,a:zsl_outA!$$Jh!#K[,RZmisc!s{q3CST!uyt5rod!uts3GDo!{;`6mapped!#5\`6BR!#YN]!#^w&;d!{/d!sq':dsl_array!}fg9TreeM!s0$tree_len!toc9dsl_pendA!sob8dsl_SIZE!#GkgRtCellsA9rt!#z[\3D6S3DS68ds6!ti%!#4D`8z!uY'!#B4a6StackA8stk_!#B7f5AUB218Ck6aStmt<ck_tabs_!#C;j!$7[-r!#L@i!sz-!#lK%s_amem!#4Ep8!#3\$_i!#K+5;ZifyClasses;rew_iff_rev!#DW2Peano2lt!siB5mkrel!#La=6inj_l!#iC<3fs!sC-!#]K$7ListDef3nth!s_=snd!$5,@;bv_unsigne!#C\g4DS6a@ds6a!$Xx/!#J>l<!t&$!$4D$D!#9N_:fields_nth!#7rfl!s1$!#6&fvals!#c%69nth_error!#A{f!$4n$!#Li65proj1!sA=!#M{,!zJ16Forall02I!w^Y!#y@$8sidecond!$J7Z!sn+c_deno!wZZ!#zv+3mkE!|q=app!t/c6NoVals!smc2F0!uadF0'K!x'i5!snY!$Ac,4e!$UB$!sni3!snj:!snj1!w-j1K!$RT?5Instr;branch_!sX&!tHi3!sn`6!#=r$!t\[!vn4;!snj<!vnT6!}+c=symex_read_le!$%&;9mod_small!#?WA9and_morph!sOB6eq_iff!#b#8!#A'$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#B%Dapp!$_SC!$ko%5!sOK7!$9z^3rdnC!z:c2ed!$]T:?!s<26BvBase=bytes_le_to_Z!#GCg!#fQ$Sym6sh0_r!#D?g7DGzA_R06DGS_lG!#I;qapart_ij!wFZFillWinMem5!sp$!#PYY!#w^3:zr!#z=&!#AbB1!#@r_9scs!#@sh=!t^%_of_rev!#jK73and!t~[!t7,7pins_okI!#7Uh!$gcd2vv!uJc8vb_go!#CIe8f!soj7rg!so$I!#=9f!#HV`7flat_ok!sk`6sok_ok!#PWhGzA_C:sh_top_leS!#6xJ>Riscv!sE+8store!uP\!ws,>!#>>$!su'I!#Ve8!%+\5!#VB3e!#<-A7!#Wt%!$AN<to_na!#3Tc8!z=&!{-W!$+=,6acc_in!ska<rng_acc_litZ!uOY7!uO%F7accs!x_\!sl'8run_accs!#Gf_3cfg01!~>`5aview0!#PDc;entry!$tc$!v9a<!{p$F!$zw%!uR_9sym!$vE%!#K$j4!#6K`s!vD$00K!slg!xga!v;-!#8&`3run!%Dt=N00!#b]@5bv_eq!#9U`regs!#9Ud_reg!#<ddchang!#tZZ!sn-sr_pi!#qyZ!~<'sr_id!v5ainv!vyc4s_pc!sh`9mem!#Fc^!v-+_log!#OPU7CatExec6wbytes!#NfRZ_to_le_!sc%!u8Y!#i$$@!s7$_out_w!ste>!st,refl!v7^D!$X{$_!u`nsub!$Ir&_here!#mXm:DI_st_topD!$6yv>!t,%!#od%!$=Pn<AF!xf&_Z!#oaain!$Mp'!$9tvframe_spill!uwp!s~%keep3!x&x?!t/$144!u2u>!t%+kee!z8y;!u'$!t-&!y5X<BuildTreeLibBcell_write_same_!$d]3!$D`+tra!#:La6s!$8x]!#<$+:!$mZ$_sub".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (         , proof only) *)
Local Ltac symex_read_hook ::= sh_rd.
(*           speed (proof only):          's DRlA6a_4b speed edition         , ported: a shadow byte's address bound, for the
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 336).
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
Hypothesis HKW : DEFL_FR6a + 96 + 4096 <= K.
Let HH : DKH ROM mem S p zp ds flush ra sp K DEFL_FR6a := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
Local Abbreviation STMT := (dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).
Local Abbreviation DREG := (dregA S p flush sp).

Let FRf : rng RNG (sp - K) K := ltac:(eapply FRfD; eassumption).
Let FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) := ltac:(eapply FRiD; eassumption).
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
Let FRis : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) := ltac:(eapply FRisD; eassumption).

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
(* r2: FRis's bounds are shadow_of terms over AddrA numerals; computed before lia (11-15 had literals) *)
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

(*           speed (proof only,          's side_fast): the shadow-address bound goals first, by the lemmas above;
   side_closer for the rest and as the fallback *)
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
                | lazymatch goal with HB0 : 0 <= sp - 336, HB1 : sp - 336 + 336 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end ]);
  try assumption.

(* a model fact about the pending count across the header's setters *)
(*     (2) (         , proof only): disjunction-free lia first, every 11-15 branch kept after it *)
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
  | |- SPLD144 _ _ _ => idtac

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
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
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

(* the EXTRA walks' stops: NAME's body, the final copy, the trip's pending test, the loop's re-entry, its head and
   exit, the shared Z_OK return, the epilogue, and the three callees *)
Definition dgCC : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate + 0x1620)); (addr! (AddrA.f_deflate + 0x14d4)); (addr! (AddrA.f_deflate + 0x1468));
       (addr! (AddrA.f_deflate + 0x1324)); (addr! (AddrA.f_deflate + 0x2478));
       (addr! (AddrA.f_deflate + 0x22d8)); (addr! (AddrA.f_deflate + 0x236c)); (addr! (AddrA.f_deflate + 0x2b78));
       (addr! (AddrA.f_deflate + 0x29c4)); (addr! (AddrA.f_deflate + 0x29d0));
       AddrA.f___asan_memcpy; AddrA.f_crc32; AddrA.f_crc32_z; AddrA.f__tr_flush_bits] [].

(*           speed (proof only,          's side_fast): the shadow-address bound goals first, by the lemmas above;
   side_closerB for the rest and as the fallback *)
Local Ltac side_fastB :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => first [ apply (sh_top_leS x); lia | side_closerB ]
  | |- 0 <= ?x / 2 ^ 3 + 2147450880 => first [ apply (sh_bot_leS x); lia | side_closerB ]
  | |- _ => side_closerB
  end.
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
  | |- _ => side_fastB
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

(** * Spills into deflate()'s own frame. zlib 1.4 (                  , a14.dis +0x10fc .. +0x2108): the EXTRA, NAME
    and COMMENT code keeps its temporaries at SP + 24 .. 88 and SP + 128 .. 144 (COMMENT also reuses SP + 144);
    SP + 32 (S + 76) and SP + 152 (S + 56) of SPLD176 are kept, so the window is [SP, SP + 32) U [SP + 40, SP + 96)
    U [SP + 128, SP + 152): the saved registers and the spill cells stay *)
Lemma frame_spillD : forall m (regs0 : bvmap 5 word) (a : Z) bs,
  FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  SP <= a ->
  (a + Z.of_nat (length bs) <= SP + 32 \/ (SP + 40 <= a /\ a + Z.of_nat (length bs) <= SP + 96)
   \/ (SP + 128 <= a /\ a + Z.of_nat (length bs) <= SP + 152)) ->
  FRMSD sp (wbytes m (zw a) bs) regs0 /\ SPLD S p flush sp (wbytes m (zw a) bs) /\ SPLD176 S sp (wbytes m (zw a) bs).
Proof.
  intros m regs0 a bs (HFRM & HSPL & H176) Ha0 Ha1.
  assert (HB : 336 <= sp < 2 ^ 63).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
    pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DEFL_FR6a in *. lia. }
  (* one 8-byte frame cell at SP + k, k a saved-register or spill slot, across a store into the spill area *)
  assert (KEEP : forall (k v : Z) m', cell s6a_segs m' (sp - DEFL_FR6a + k) 8 v ->
                   (k = 32 \/ 96 <= k <= 120 \/ 152 <= k <= 328) ->
                   cell s6a_segs (wbytes m' (zw a) bs) (sp - DEFL_FR6a + k) 8 v).
  { clear - HB Ha0 Ha1. intros k v m' Hc Hk. unfold DEFL_FR6a in *.
    apply cell_write_other; [exact Hc | lia | cbn; lia | lia | lia | cbn; lia]. }
  unfold FRMSD, SPLD, SPLD176 in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end;
    (apply KEEP; [eassumption | lia]).
Qed.

(* zlib 1.4: strm + 24 at SP + 144 (SPLD144) across the spills that miss it (EXTRA's and NAME's; COMMENT's reuse of
   SP + 144 at +0x1b40 is outside this window) *)
Lemma frame144_spillD : forall m (a : Z) bs,
  SPLD144 p sp m -> SP <= a ->
  (a + Z.of_nat (length bs) <= SP + 32 \/ (SP + 40 <= a /\ a + Z.of_nat (length bs) <= SP + 96)
   \/ (SP + 128 <= a /\ a + Z.of_nat (length bs) <= SP + 144)) ->
  SPLD144 p sp (wbytes m (zw a) bs).
Proof.
  intros m a bs H144 Ha0 Ha1.
  assert (HB : 336 <= sp < 2 ^ 63).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
    pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DEFL_FR6a in *. lia. }
  unfold SPLD144, DEFL_FR6a in *.
  apply cell_write_other; [exact H144 | lia | cbn; lia | lia | lia | cbn; lia].
Qed.

(** * DI across a store of s->pending / s->gzindex (DGzA_7's gzindex store, restated for the EXTRA files) *)
Lemma DI_st_pendingD : forall m1 m X v a, DI m1 m X -> a = S + 40 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_pending X v).
Proof. intros m1 m X v a HDI Ea. exact (DI_st_pending _ _ _ _ _ _ _ _ _ _ _ HH m1 m X v a HDI Ea). Qed.

Lemma dsl_upd_gzindexE : forall m' S' p' ds' v,
  dsl_scalars s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc m' S' p' ds' ->
  0 <= S' -> S' + dsl_SIZE <= 2 ^ 64 ->
  dsl_scalars s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
    (wbytes m' (zw (S' + 64)) (Z_to_le_bytes 8 v)) S' p' (set_gzindex ds' v).
Proof.
  intros m' S' p' ds' v H HS0 HS1.
  exact (fields_write_field s6a_segs m' S' _ _ dsl_SIZE 8 64 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) dsl_layout_within HS0 HS1).
Qed.

Local Abbreviation BRmE := (BR s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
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
Proof. scalar_headE dsl_upd_gzindexE. Qed.

Lemma DI_st_gzindexE : forall m1 m X v a, DI m1 m X -> a = S + 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_gzindex X v).
Proof.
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
(*           kitfix7 (      p14): a store into deflate()'s own frame (outermost store at SP + k) tries the spill lemma
   FIRST; the old order (frame_keep3D with kit_side, then frame_spillD) stays as the fallback *)
Local Ltac fr_peel HFR :=
  repeat first [ (lazymatch goal with |- FRMSD _ (wbytes _ (zw (sp - 336 + _)) _) _ /\ _ => idtac end;
                  apply frame_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia])
               | (eapply frame_keep3D; kit_side)
               | (apply frame_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HFR.

(* the same for SPLD144 (strm + 24 at SP + 144): frame144_spillD first for a store at SP + k, then the old inline order *)
Local Ltac f144_peel H144 :=
  repeat first [ (lazymatch goal with |- SPLD144 _ _ (wbytes _ (zw (sp - 336 + _)) _) => idtac end;
                  apply frame144_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia])
               | (eapply frame144_keepD; kit_side)
               | (apply frame144_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact H144.

Local Ltac splits_and := repeat match goal with |- _ /\ _ => split end.

(* a spill cell (SP + k in the spill area) across a store outside the stack window or into another slot *)
Lemma spill_keepD : forall m (k v b : Z) bs,
  cell s6a_segs m (sp - 336 + k) 8 v -> 0 <= k -> k + 8 <= 160 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (b + Z.of_nat (length bs) <= sp - K \/ sp <= b \/ b + Z.of_nat (length bs) <= sp - 336 + k \/ sp - 336 + k + 8 <= b) ->
  cell s6a_segs (wbytes m (zw b) bs) (sp - 336 + k) 8 v.
Proof.
  intros m k v b bs Hc Hk0 Hk1 Hb0 Hb1 Hd.
  assert (HB : 336 < K /\ K <= sp /\ sp <= 2 ^ 47).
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
  assert (SAP : 336 < K /\ K <= sp /\ sp <= 2 ^ 47 /\ 0 <= S /\ S + 5968 <= 2 ^ 63
                /\ 0 <= p_strm p /\ p_strm p + 112 <= 2 ^ 63
                /\ (S + 5968 <= sp - K \/ sp - K + K <= S) /\ (p_strm p + 112 <= sp - K \/ sp - K + K <= p_strm p))
    by (clear - Hsp HS Hstrm HHI HFK A01 A06; unfold DEFL_FR6a, HIGHMEM_LO in *; lia);
  clear A01 A06.
(* DGzA_9's spill cells at this Section *)
Local Abbreviation EXSP0 := (DGzA_9.EXSP0 S sp).
Local Abbreviation EXSP1 := (DGzA_9.EXSP1 S sp).
Local Abbreviation EXSP2a := (DGzA_9.EXSP2a p sp).
Local Abbreviation EXSP2 := (DGzA_9.EXSP2 S p sp).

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
Lemma szwrap32_nzE : forall x, 0 <= x < 2 ^ 32 -> x <> 0 -> szwrap 32 x mod 2 ^ 64 <> 0.
Proof. ltac2:(KReplay.run1z (kr_t_DGzA_C ()) [] "##^ap%1p%2p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002\S16g003:S17g003_S18O1O1S19Q16Q17!s%1!sB&:O1S1;!s2%<O1S1=O2S1>O2!t5$4DS1?g004]S1@Q10f1Q13O3O1g0057S1Ag005XS1Bg0065S1Cg006US1Df2Q15Q!tH$g0072S1EQ!s%,!tJ&F!s,%GO1S1HO2S1IO2S1JQ1>O2Q1IO!sj,!u$$!tm$KO1S1LO2S1MO2Q1?Q!tf$Q1M!tg$S1NO1!s9'BQ1CQ1Df3!sr&!s|'S1OQ1Dg007WS1PQ1Mg0084S1QQ1OQ1MO2O2!s`$!s3'O3pB1000g008QS1R!s@'Q14Q13!s1$S1SQ11Q12!s7$C!tJ,4!tJ4T!sW&U!sg&U!t4&!t2+98S1VQ!sN&!sI$!uR$2!t/$!s4%!t/-5!t/4W!t/&XO2!t_$X!sd$!t//_S1YQ!sN&Q1N!vN'Q!s|,6!s|4Z!sT&3!v+-:ES1[Q!sA+!so+!tm-7!so4\!sT&\!so'!tG$!s<'!sd18!sd2!sK,AQ1Df9!sE/!xx+>!xx&]!xx,Df:!tL&^Q1DQ1P!sL$QQ1^!sc$O!x^%!s3'!tg,R!s;'!xY'>O2S1_!xY1Df;!t'&`!sG&a!sW&a!sw&!su'VQ!sI&!sD$>!xD0>!sr&<!sr&b!sr&cO!x4%c!x40Q1YQ!sI&Q1]!x/-Df=!sg&d!sD&!ww+Q1[Q!s<+]!wr-Df>!sZ&e!sD&e!wb0!s<'!sT'?!w=/!xv$kS1fg00;\S1gp,1pO1!}p-!~N,hO2S1i!uG&3Q!sR'!s7,iO2S1j!s4'Q!sH+!s@$!ur'!th'fg00<bS1k!sJ-!sa'k!t$,!su/k!su<g00=oS1l!u'$h!x_,9O2S1m!si'!s?-i!t]32!sV,ng00>WS1og00?3S1p!s|%f1O3pB0000i202HapB0120Q1nQ1oQ1j!su+!s;$!tX%=O2Q!tM,!s4$_!tE1!sc%!t0%=!t0,!t&12!z{'!t21f!|x$D!w,-!#8u1FO1!s$+2!sD$8O1O2S1q!w40q!w-3q!ww9p,1S!s_-p,1S!s`1!sG+!sa4!tx'!x0+Pg00?Wp,2ds!u/&:O1!~%%!tu,r!tu0r!tu3r!t:?!tZ%!v/2E!s+1E!s2'!{G&s!vN-1!vZ;t!tc0t!tc3t!tc8!x}%H!x}0H!zL,I!sV3!y,/H!y,AI!y,3!t:%L!t:0!s4$S!t2=L!t2AM!z94p,1G!xz1G!xz4G!wfBG!wf4s!w;;u!w;0u!w;3u!t88!s%0g00A6g00AVS1vg00BBS1wg00BnS1x!sF%CWS1y!s1%D@!s-&a!tQ+zg00E?S1{!s@%EhS1|Q!s%-g00FGS1}!u7'S1~O1S20O2S21O3Q!t4$Q!t/$Q1zQ!sn$Q1~O2S22!sE,!s<%|Q!sn$2S23!sX4}O2S24O3!s$%Q1w!sa320!v\%!s<$21!s/'2Q2!sZ&g00Ff!s='3Q24!s9$GRO2O!#De$H>Q1vO1!s=$H^!s2$g00I>S25!sZ$!s+,g00I\S26Q10f4O2f5g00J:S27Q10O1O4f5Q!sC%2O2O4f1!sb/!s@&5O2f5Q!sX53O2O4O4g00JX!sB$g00K6S28g00KZS29!s;'LES2:g00LdS2;Q2;g00MDS2<Q28Q!sL&Q2:Q!sB$Q2<g00MdS2=!sB:NHS2>!sB;lS2?!ul%OWS2!y:&P:S2A!wB$9O2S2Bg00P]S2CQ1<O1O3S2Dg00Q;S2EQ!sN&3O2S2F!uR$QbS2GO7O6g00RBS2HQ2;O1Q!tQ9Q!tL'RdS2I!s1%SGS2J!s|$7!#=B+O2S2KQ!to$Q2BQ2CQ1G!tZ%LO3Q2EQ!sd+jS2M!sL$DQ!sm&E!#71&3!s8'FO2S2NO3O4Q!tz$8Q!tu+!w$8!s=<!w:8!ub@!u:1K!u:%O!u8$F!t]'6Q!vTJT!u`%NQ!u|0Q!uw&O!ue';!ur/8O2S2P!urO!u[WK!uH<!{%;U0!t5VFg00UTQ2K!t7&!tdCg00V;Q2D!tf'7!tf,!u\WP!u\2O8!s$%g00Vb!s_,<O2g00WDf0f2g00X6g00XPS2Qg00Y0S2RO2Q1@Q!s6%Pf0f2O2Q2RO3dg00Z<!w}$3f1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8!tO$!s%/]g00Z[S2!#<n%!#I1&J!#L:'f5O2f3!#L$-NQ!sT3B!#QB'!s[%M!s[$!#L]/@Q10f3Q13O3!se-!#LZ%f4O2Q14f4!#MI'!sU$4!sU1!s+>124!s+$5!s+$6!s+$7!s+$8f0fBfIfAfQfHfGfNfOfPO9i297__arith!v}$9i2:6__sat9!s6$:i2;7!s6$10!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&5!s7$@i2A!s7&6!s7$Ai2B!s7&7!s7$Bi2C!s7&8!s7$Ci2D!s7&!tx%Di2E!s7%2!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J2r!sv%Ji2K2q!s2%Ki2L2H!tX%Li2M2H!tu%Mi2N2H!u:%Ni2O2H!uW%Oi2P2H!sz%Pi2Q1r!s1$Qi2R1q!s1$Ri2S2H!tU%Si2T2H!tr%Ti2U2H!u7%Ui2V2H!tP%Vi2W1H!s1$W!#TG,Cg00[8Q1=!}#$!#VM'O1ei2X2Hn!{d$Xi2Y2Hx!s2$Yi2Z1!s1%Zo").
Qed.

(** * The first trip after its __asan_memcpy (+0x1244), with a header crc and bytes to cover: pending :=
    pending_buf_size, then crc32_z(adler, pending_buf + beg, pending - beg) (ra := +0x12e0). zlib 1.4 (       
              ): the call is crc32_z; s3 := S + 24 (S + 56 is reloaded later from SP + 152), s1 / s6 := the shadow of
    strm + 96 / strm + 96; the copy is at SP + 24, not in a register *)
Lemma t1a_crcB : forall regs m1 m Y (regs0 : bvmap 5 word) lft c,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  EXSP0 m -> EXSP1 m lft c ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 19 = zw (S + 56) -> getr regs 9 = zw (S + 24) ->
  getr regs 25 = zw (S + 40) -> getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  getr regs 20 = zw (ds_pending Y) ->
  ds_gzhead Y = G -> 0 <= ds_pending Y < ds_pending_buf_size Y -> ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= ds_gzindex Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 -> gzh_hcrc gzh <> 0 ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x1244)) : word) m s6a_rom)
      (mkst R ((waddr! AddrA.f_crc32_z) : word) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1' /\ DI m1' M (set_pending Y (ds_pending_buf_size Y))
    /\ AF M /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M) /\ SPLD144 p sp M
    /\ EXSP0 M /\ EXSP1 M lft c /\ EXSP2a M
    /\ getr R 1 = ((waddr! (AddrA.f_deflate + 0x12e0)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
    /\ getr R 11 = zw (p_pending_buf p + ds_pending Y) /\ getr R 12 = zw (ds_pending_buf_size Y - ds_pending Y)
    /\ getr R 9 = zw ((p_strm p + 96) / 2 ^ 3 + 2147450880) /\ getr R 22 = zw (p_strm p + 96)
    /\ getr R 19 = zw (S + 24)
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 13; 14; 15; 19; 22]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_C ()) [] "#I]Np%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np'2p'3p'4p'5p'6g00\@g00P]S10g0072S11g003:S12g003_S13O1O1S14O1S15g00\lS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g00]OS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg00^1Q1>g0!s9$CQ1Cg00_QS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00`bS1Ef5f4f3O<g00b9S1F!sY>Q1Ef5O8g000NS1Gg00cMS1H!sF$f6f4O3Q!s<$d`S1I!sn,5flush!sL&O5g00f2S1J!sG%!s;%3O2O2g00gGS1K!tL&spf7O3g00h\S1L!sT,8!s;$imS1M!s;,9f6f5!t&$4]S1N!vi%k>S1Of<g00l?S1PQ!ws$2\S1Q!wa/Rg00lbS1Sg00m>S1TQ15Q1RO2dO3!tc$maS1Ug005XS1V!t=$Q!sh&!s%+1!s+$!y#$WO1S1XO1!t'%Y!s,%ZO2S1[O1S1\O3Q!tn$Q1Of=Q!td$!su'1Q!y>%]O1S1^O1S1_Q1SQ!t`&_!t`&Q1U!tN4!s%D1!s%O!v7&`O1S1aO1S1bO1S1c!uJ%!s$1S1d!s=7!sE,e!s,%fO1S1g!ur/>!ur-1Q!uj%hO1S1i!uj-i!uj,g006US1jp,1S!uv1!tv$kO1S1lO1S1mO1S1nO2S1oO1S1p!tC/?!tC-!t@$q!t;-q!w#/!t66!v8,rO1S1sO1S1tO1S1uO2S1vO1S1w!t;/@!uX1!sV$xO1S1y!tC-y!tC?!yb$zO1S1{O1S1|O2S1}O1S1~!t6/A!y\44O1S20O1S21O1S22!t>,22!t>0g0084S23Q1}g002?S24Q1R!u$'!ud%25O2S26O2S27Q1fO2S28O1S29!tR/B!tR-zO1S2:!tB-:!x40neS2;f?!y7$!sh%Cg010@S2<f@O1p,1G!#3O&0iS2=g001ES2>Q2;fAO1!}I$1cS2?!s7&g011ZS2@!sC%O2Q2?Q2@fBO1Q!uD,bO1S2AO2S2BO2Q1GQ2=Q2>g013>S2CfCO1!s_&!s2$Q2B!sp$!sN'f!s`$DQ2?fA!sB3g014YS2Eg0162S2FfE!vT%G!sw&G!tT-;O1S2HO2S2I!#5G%4DS2J!u{+7JS2Kp,3gzhO1Q2>O3O1p,3HGXg018_!#7z'Gp,1Ep,1Np,1C!sV&6!t`$?Q2>!v`$2S2L!tr&!ym$G!y5'{O1S2MO1S2NO2S2OQ2IO2S2PQ1G!tV'065S2Q!s[+!x\$RO2S2S!tb$S2T!we$1:9S2Ug01;;S2V!tk,g00EhS2WQ!s%'g00FGS2X!v7%YO1S2ZO1S2[Q2Qg01<OS2\!ul,!vL+:O1S2]O2S2^O2S2_O5S2`!tu$GQ2=g01=dQ2BO1S2aQ!sg,O2S2b!v#$!sz-BO2S2cO2S2d!sd$UQ!u#'!v<'2RO2Q!u&-Q2[O1S2eO1S2fO1S2gO1S2hg01>AS2i!t<+5S2j!tb+Q2>Q!sB-2S2k!tX$!s9+!w3&lO2S2m!tX;:O2Q!v:'?VS2n!sd,!v#$oO5S2p!sd:1uO2Q2hp,1EO5S2q!tj/!s;$2S2rQ2?p,1E!t\&sO2S2t!t\;]!t\$g01@iS2u!un/v!un1u!un/w!un$u!u02xO2S2y!u0;|!u0'NO5S2z!u02!zl${!u0%N!u0&|O2S2}!sv;n!sv'CO5S2~!sv2CO2S30!sv%C!sv%31O2S32!sv;Q!#8W,8O1S33O1S34O1S35O1S36O2S37!x%%Q!}~/^O2S38O5S39!tS-a!sJ-O2S3:!vQ$K!zs13;O2S3<!|~%BCg01C[!sH'p,1Eg01E1!w//1QQ1d!sw%=!u6%O4S3>!sg%EOS3?g01FgS3@!sm-N!sP&3S3AQ!sH$H<S3B!sH-C!sH,!vW$DO2S3EO2S3FO2S3GO2S3HO2S3!vf$JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3Vg01ITS3WQ1>Q1>Q3WQ1BQ1B!s/,!uA$InS3X!wj%RNGg01K6S3Yp,2fxfOQ1PQ1<!#=T3!#AA-!#A\7hO1O1S3ZO1S3[O1S3\O1S3]O1S3^!#@m73_Q1SO3S3`fMg01L7S3aO5Q!tW'2!tW4!#BE-!tc5!s5+^O1S3bO1S3!#BT7!tN,d!tN&ef1Q3aO5S3fO4!v@%MJS3gg00A6S3hg01NQS3iQ1CQ!{a%jg0!sh$k!s9%Q1[Q1EO4g00H>S3lQ3jO1S3!x`$nfNf0O3!zz$!#J}JQ1Ef0f1g01OQS3ofLQ2@fLO1O2O<!so$!#K/B1O8S3p!|>&!#K'&1fK!tV&!#J~91O5Q!#Jy-1O3O2S3q!#=G$!#Jz-1O3S3r!s<$L!sV0S3s!s<$!#J|,1fJfIO5!vv%PmS3t!sn2u!sX$!#AC&2!#AC,3O1!wi&vO!x}8!zS21Q3!xk$w!x\7x!sq&yO3S3z!tB<W!tB+{O2S3|Q1UQ2EQ2F!wG$1!#BV$!sb920!sb+}O2S3~!#DV'<bS40p,1pO1Q2;!x9&!sp>1s!sp'41O2S4!#EH$V!xu&!siFq!sd&!#F''Q23!tY%;\S44!tY&!vj,tO1S45O1S46O1S47O2S48Q26O2S49!#F7$4:O1S4;O3S4<!tC822!tC&=!tC%48O1S4>O3S4?!tt9i!sW&@O2Q1wO3S4AQ16Q1!tW$BQ1Ng00XPS4Cg01R?S4Df0Q3hQ4BQ3v!s/&43!s8'{!s/'}!sA'1!s/&!#Jh/rO1S4E!v}+F!sJ4k!sB&!s?4a!s?14@!s/'=Q3lQ4BO1O3O3S4GO3!s$1S4HO2g01SFS4IO3S4J!v&,4f!xO$KQ1OfQf1O2O3!#WQ$i201rpB1120O2!s$Ai213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2f0Q2LQ3VQ1GQ2PQ3UQ!#8x?Q!#8s,!#7='SQ3`fQQ!#7Q$!#6-$Q3gQ3nfR!#5>ZQ3ofPQ2@fP!#59+!#4l5OO3Q!#4;&!#4'$!#3s6NfMO5!sC$u!s+$!~H-!~'/P!~'5!}f'Q!}a/P!|v5!}D/P!sL6!|,%!{Z%4A!y8$!x_'!xV%U!xV/!xQI!xJ'!xE'!x@/!x7$1GQ2TQ3T!x@VWQ3`fU!x@7V!x@_TQ2@fT!x@@S!x@HRfQ!x@GT!x@JT!x@AT!sL6!x@DY!x@q!x7$1GQ2`Q3S!x@V[Q3`fY!x@7Z!x@_XQ2@fX!x@@W!x@HVfU!x@GX!x@JX!x@AX!sL6!x@D]!x@q!x7$1GQ2dQ3R!x@V_Q3`f]!x@7^!x@_\Q2@f\!x@@[!x@HZfY!x@G\!x@J\!x@A\!sL6!x@Da!x@q!x7$1GQ2jQ3Q!x@VcQ3`fa!x@7b!x@_`Q2@f`!x@@_!x@H^f]!x@G`!x@J`!x@A`!sL6!x@De!x@q!x7$1GQ2mQ3P!x@VgQ3`fe!x@7f!x@_dQ2@fd!x@@c!x@Hbfa!x@Gd!x@Jd!x@Ad!sL6!x@Di!x@q!x7$1GQ2pQ3O!x@VkQ3`fi!x@7j!x@_hQ2@fh!x@@g!x@Hffe!x@Gh!x@Jh!x@Ah!sL6!x@Dm!x@q!x7$1GQ2qQ3N!x@VoQ3`fm!x@7n!x@_lQ2@fl!x@@k!x@Hjfi!x@Gl!x@Jl!x@Al!sL6!x@Dq!x@q!x7$1GQ2tQ3M!x@VsQ3`fq!x@7r!x@_pQ2@fp!x@@o!x@Hnfm!x@Gp!x@Jp!x@A!sL7!x@Du!x@q!x7$1GQ2vQ3L!x@VwQ3`fu!x@7v!x@_tQ2@ft!x@@s!x@Hrfq!x@Gt!x@Jt!x@At!sL6!x@Dy!x@q!x7$1GQ2yQ3K!x@V{Q3`fy!x@7z!x@_xQ2@fx!x@@w!x@Hvfu!x@Gx!x@Jx!x@Ax!sL6!x@D}!x@q!x7$1GQ2zQ3J!x@Up+01@Q3`f}!xC7~!xC_|Q2@f|!xC@{!xCHzfy!xCG|!xCJ|!xCA|!sL6!xCCp+01B!xFq!x=$1GQ2}Q3I!xFYDQ3`!th$!xI6p+01C!xL^p+01AQ2@!s-$!xR?!yw$!xUH~f}!xUF!t?'!xXF!tj,!x[;!sH&!sR7!xaGF!xaq!xX$1GQ2~Q3H!xaYH!xa&F!xa:G!xabE!vS&E!xaCD!xaG!zC$p+01B!xgJE!xgME!xgDE!sR9!xgGJ!xgq!x^$1GQ32Q3G!xgYL!xg&J!xg:K!xgbI!vS&I!xgCH!xgKGp+01F!xgJI!xgMI!xgDI!sR9!xgGN!xgp!x^%1GQ39Q3F!xgYP!xg&N!xg:O!xgbM!vS&M!xgCL!xgKKp+01J!xgJM!xgMM!xgDM!sR9!xgGR!xgq!x^$1GQ3<Q3E!xgYT!xg&R!xg:S!xgbQ!vS&Q!xgCP!xgK!|P%!xgJQ!xgMQ!xgDQ!sR9!xgGV!xgq!x^$1GQ3>Q3D!xgYX!xg&V!xg:W!xgbU!vS&U!xgCT!xgKSp+01R!xgJU!xgMU!xgDU!sR9!xgGZ!xgq!x^$1GQ3AQ3C!xgY\!xg&Z!xg:[!xgbY!vS&Y!xgCX!xgKWp+01V!xgJY!xgMY!xgDY!sR9!xgG^!xgqAQ3Cg01Sf!wZC!$B_'ra!wg/p,2HH!wT%1GQ2=p,1K!sF$O2S4L!s7$2sp!$UG,cO1S4MO2S4NO2S4OO2S4P!se+!$Nu$SO2S4Q!$W}'!$`112!$H#01Q20O1S4RO1S4S!wl&!s$+S4TO2S4UQ!t=%VO2S4W!t='?!$Zy$UAS4X!x0%O2S4Y!tG%Q!s:'g007WS4ZQ1Rg01VIS4[!v2$!sT%\O2S4]!t,&^O2S4_!uD/g01WcS4`!t,,a!t,'!s:&Q!si%b!si&cO2S4d!si2XiS4e!si,f!si'!s:&Q!tk'YoS4g!tk-hO2S4i!t$&jO2S4k!t$/!zw+O2S4l!s{'!{3'4Zg00?WS4m!sx&!wM$7O1S4nO2S4oO2S4p!t'&qO2S4r!t'14!t',s!t''!$CY1mO1S4tO1S4uO2S4v!st&wO2S4x!u{2[LS4y!zQ$!sz%z!sz'!s;'Q1jg01\RS4{g01]2S4|!$_Y$]RQ2F!v5'!sb$}O1S4~g01^m!sA250O2S51!tW%52O2S53!tT/`JS54!tT,55Q2?Q1jQ!s;+g01aOS56!tI%ba!t-37O2S58!t-&9O2S5:O2S5;O2S5<O2S5=O2S5>O2S5?O2S5@O2S5A!#4}$4PQ5A!#7EXa!#7E%_!#7E9`!#7Ea^!#51%^!#7EB]!#7EJ\p+01[!#7EI^!#7EL^!#7EC^!sR9!#7EFc!#7Eo!x^%1GQ4WQ5@!xgYe!xg&c!xg:d!xgbb!vS&b!xgCa!xgK!zf%!xgJb!xgMb!xgDb!sR9!xgGg!xgq!x^$1GQ4_Q5?!xgYi!xg&g!xg:h!xgbf!vS&f!xgCe!xgKdp+01c!xgJf!xgMf!xgDf!sR9!xgGk!xgq!x^$1GQ4dQ5>!xgYm!xg&k!xg:l!xgbj!vS&j!xgCi!xgKhp+01g!xgJj!xgMj!xgDj!sR9!xgGo!xgq!x^$1GQ4kQ5=!xgX21!xg&o!xg920!xgbn!vS&n!xgCm!xgKlp+01k!xgJn!xgMn!xgDn!sR9!xgF23!xgq!x^$1GQ4rQ5<!xgY5!xg%23!xg:4!xga22!vS%22!xgB21!xgJ20!zf$!xgI!tE$!xgI!tp&!xg>22!sR9!xgG7!xgq!x^$1GQ4xQ5;!xgY9!xg&7!xg:8!xgb6!vS&6!xgC5!xgK4p+023!xgJ6!xgM6!xgD6!sR9!xgG;!xgq!x^$1GQ53Q5:!xgY=!xg&;!xg:<!xgb:!vS&:!xgC9!xgK8p+027!xgJ:!xgM:!xgD:!sR9!xgG?!xgp!x^$g01d:p!#_Tc!#YZ$1EO2S5BQ2=!sD$1KO2S5CO2g01eN!t3^AO<Q2?!sz+g01fd!u&j!sO'O2S5DQ2=!s6'Q1Q!%?{$5!uJ$F!tD$h<!u;b!tD$g01iRQ!%Hf%!vD'GO2S5H!#c$51Q4RO1S5IO1S5JO2S5!sV$L!t_$je!tF$g01l4!v/a!|A%2=!%#$'!#_N'O2S5MQ2?!s8,!tl-9O1S5NO2S5OO2S5PO2!#\W$mIS5Qg01mhS5RQ3jQ!%'{&f1Q4{f0O1O4g01n?S5SO3S5Tg01oZ!~n>p,1L!%5,%f2O2S5UQ4{f1!%?S%Ag0216!seB!%?l9!w\$!%,g$!ty3f0O4Q5SO3g022PS5Vg023!ttCO7S5WQ5Uf1!}`'i241w!}e$4i251o!s1$5S5X!w9$!~D%C!%:|$>O3O1S5YQ5VQ5W!s:$3=!sn'!%E8$H^S5ZQ1CO1!s_$?Q!s4&O1S5[Q!%5{+g0256S5\!sF'f0O2S5]O3S5^!t,+NQ1jQ4{g025Xf1O1!#d:%3!xe%_!u8,61l!u,$6Q1GQ!tN-5[Q!%6t+Q!t,%`!t,+CQ!sj,!se&5Yg026oS5!#hH%!uZ$!tB+Q5GO2!{l'!%>;$O2!sf%!#4~$S5b!t+%!x{'4O2Q4{f3O1O3f0Q5XQ5bf1f7Q4{f6O1f5O3i272_HpB0127i282AG!s2$8!xO$2n20110!s#$12!s/&i291HpB2129O:i2:3Hin!sZ$:!s+$4!s+$5!yI$QQ5TQ!y0$7I!xq&S!u4'!y9-O6S5cQ!zt+!v304!y#%!{0$Sg028U!}|'3RNG!zu:7!x|$29kS5d!sU3Q2NO4S5e!wr$Y!#mp$Q3=O2Q!sR4!yv$4!t[+!y|%!xO+5^!sX5NQ5_!sX-!y%25`!sX5C!sX5!xt$;DS5f!tX-2>!v5'!xZ'g!#?uX!$=0%2!$=092!$=0a2!$=0%2!$=0B2!$=0J2Cp+02!$=0I2!$=0L2!$=0C2E!sR9!#?uF!$=0p!zm$g02<FS5hg02=R!w\+!{7'i!sH%>Z!s@13S5jQ1GQ!yc-!s>'kg02@0!s=4lO2S5mO2S5nQ!y{[!$>D%2!$>D92!$>Da2!$>D%2!$>DB2!$>DJ2Gp+02!$>DI2!$>DL2!$>DC2I!sR9!y{G!$>Dm!sj%f0Q5iQ5nQ1GQ5jQ5m!xp\!$>M%2!$>M92!$>Ma2!$>M%2!$>MB2!$>MJ2Kp+02!$>MI2!$>ML2!$>MC2M!sR9!xpGR!xpw!xg$1GQ5kQ5l!xp\!$>V%2!$>V92!$>Va2!$>V%2!$>VB2!$>VJ2!|b%!xpJ!$>VL2!$>VC2Q!sR9!xpGV!xpw!xg'1Gg02AKS5o!%Y&$jQ2NQ2RO2S5pO2S5qQ!#P:%N!#Lf&|O2O2!y5$CQ1C!s/,!up&CQ2Qf1Q2HO2Q2>!v0,!s>$0!s>12=f!%ge$!#N=&2Of0O2g02B\!z0%memf1Q1Vf0f1O2S5rO4!uZ'i2;3RHI!uQ$;O2i2<3RLO!s5$<O2O2S5s!sy%Q!#PB$tf6Q5qQ5sg02CjQ4}O1S5u!$/F&~O2S5vg00:kS5wQ1}!%KO$5x!#U3&}O2S5y!s4&!sB%z!s4'7!vx'!s+%S5{Q5w!$0-+!sT%|Q4sQ!sZ,3!sF3}!sk3~g02DOS60!%dH/^O2!si'!%dq,!s9'^O2S61!s4'_!sy1!tc$0!tC/62Q4l!tc1!sF/!t`263g00=oS6!xw$4MO2S65!#H-%1RO2S66!vm'M!%jk%>Q4N!sl37!vq'!sY$8g00>WS69g00?3S6:!t&%!#PN$!#KT$=2Ha!xF$=S6;Q68Q69!t6'!t'/!sF$<Q!tl%25O2S6=Q!ta+25!ta+!uq%>!td1?!t#&!tO%25!tO,!tI'@!sH&5z!tA1A!tA&5JO2S6B!tA,5J!tA+5K!u|3C!t>05J!t>5D!ua0!sh0!sF$E!ua']O2S6F!ua-]!ua,!y#$G!tI1H!ua1]!tI5I!sH'1!tA1JQ5wQ1VQ4v!#S/,6K!vp&L!tN&6KO2S6M!yn0!sK+!x}4OQ5wp,1S!sF&PQ4Q!s`/!sA-Q!sa3RQ60!%f736S!sb'!%f+,Q!{{+38O2S6T!so1U!uN'p!uN/V!tF&W!uN'VO2S6X!uN1V!|88Y!sw'U!sw/Z!sw&[!sw'ZO2S6\!sw1!sK']!sz3^!y~'NO2S6_!y~-N!y~,O!s\3`!y~1N!x[5a!y~1O!y~3b!y~'AO2S6c!y~-A!y~,B!tF3d!y{1A!tF5e!tF0!sh0!sF$f!tF'HO2S6g!tF-!s7$h!tI'IO2S6i!tL1j!tL1H!tL5k!tL1!sk$l!tO1mQ60p!%sr&S6n!sR%!#:O$S6o!sa'!sC$p!s4'SO2S6q!t\1r!{I%G!xH&sQ6o!{I2!sA't!ve3u!y_&2O!y_/v!sU&w!y_'vO2S6x!y_1!sK'y!sz3z!|E$n!#9J7n!|B72o!si1p-0p-0Q1CQ3lg00AVS6{O1Q5ZQ6{O1g00I\S6|Q1Cf!t|$}g00JXS6~Q1C!sE$K6S70g00KZS71!s;'LES72g00LdS73Q73g00MDS74g02E@S75Q!sQ&Q72Q!sG$Q74g00U0S76!sB92EdS77!sB7f3O6S78g00NHS79!t%:NlS7:!%|O$RdS7;!s1%SGS7<Q1CQ13O2S7=Q!s?'P:S7>Q1CQ2NO2S7?Q!s4&RO2S7@O3S7AO3S7Bg00UTS7C!sF&1fO2S7DO4g00QbS7EO7O7Q!uJ9Q!uE:4O6S7FQ!u@9Q!u;$Q7BQ7Cg00OWS7G!s7$!tM%!tm$HQ10Q5IO1O3S7IO4Q!tU%O7g00RBS7JQ73O1!t/B;!s+$=Q7?O3S7KQ7CQ!sr+S7LO8g00Vb!sh,4O2S7Mg00WDf0f2g00X6S7NQ4Cg00Y0S7OO2S7PQ1!s9'Pf0f2O2Q7OO3dg00Z!wN$2>f1O3O4S7Qi2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!~r$Ai2B4__p!s4%Bi2C4__p!#Ga$C!{X,5aQ1Gf!|$$1jf0Q5pO2S7R!x5$O2Q1Gf!|Z$7RQ5K!#F#$!sQ&1!y-&S!#=a2A!s+$B!s+$Cf0Q!#nE%2!s%O1!s%R!sk8;O1S7!%]i&1O1S7UO1S7V!s8,!s$YS7W!#I\%6op,1GfNO4i2D7__arith!wR$Di2E8__sat145!s8$Ei2F!s8'6!s8$Fi2G!s8'7!s8$Gi2H!s8'8!s8$Hi2I!s8'9!s8$Ii2J!s8&50!s8$Ji2K!s8'1!s8$Ki2L!s8'2!s8$Li2M!s8'3!s8$Mi2N!s8'4!s8$Ni2O!s8'!u&%Oi2P!s8'!u&%Pi2Q!s8'!u&%Qi2R!s8'!u&%Ri2S!s8'!u&%Si2T!s8&6!u&%Ti2U!s8'!u&%Ui2V!s8'!u&%Vi2W!s8'!u&%Wi2X!s8'!u&%Xi2Y!s8'!u&%Yi2Z!s8'!u&%Zi2[!s8'!u&%[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8&7!u&%^i2_!s8'!u&%_i2`4cstr!s4$`!|j$7i2a3WG!%ma$a!#nT<Q5tg02FHp!#x8Up,2HAp+02Tp+02Sp+02R!#d?%p+02NQ5uQ5vQ5xQ5{Q5|Q5~Q62Q63Q65Q67Q6;Q6<Q6=Q6?Q6@Q6AQ6BQ6CQ6DQ6EQ6FQ6HQ6IQ6JQ6LQ6OQ6PQ6RQ6WQ6YQ6[Q6^Q6_Q6`Q6aQ6bQ6cQ6dQ6eQ6fQ6gQ6jQ6kQ6mQ6nQ6rQ6sQ6uQ6wQ6z!#<O$Q!#<J-Q6}Q!#<6%Q70!#738!#7J?!#:1$>O2S7Xg00V;S7YQ7=!#7L'ZQ!#8:HXQ7C!s^/[O8Q7MQ7Q!xH$>!s+$?!s+$@!#6\$S7\!tI$?Q2>f0O2S7]!#?D$f1O2S7^!#5g-S7_f0p,1G!#X~$!{D%Di2b7!yd$2!ze%bi2c!s7&!zd%ci2d!s7&!zc%di2e!s7&!zb%ei2f!s7%3!za%fi2g!s7&!z`%gi2h!s7&!tE%hi2i!s7&!|b%ii2j!s7&!|a%ji2k!s7&!|`%ki2l!s7&!tx%li2m!s7&!tx%mi2n!s7&!tx%ni2o!s7&!tx%oi2p!s7%4!tx%pi2q!s7&!tx%qi2r!s7&!tx%ri2s!s7&!tx%si2t!s7&!tx%ti2u!s7&!tx%ui2v!s7&!tx%vi2w!s7&!tx%wi2x!s7&!tx%xi2y!s7&!tx%y!s+$`!|Q~!|Q_!|N2g00J:S7`!{>%!|X+!{QCYQ7?!{Q&!{L;!#KT&NO2f!wx%DS7a!s/$b!s+$c!s+$d!s+$e!s+$!#@5$g!s+$!#;L$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#@_$q!s+$!#6L$s!s+$!#@h$u!s+$v!s+$w!s+$x!s+$!wr&S7bf0f;OEQ5hQ2V!#5j$!#so&g02GZ!s<&T!s<&g02HoS7c!}x$QQ1jQ2SQ2Q!#ab'7dO2!&B0$1C!#`|$f0!&Di$7ei2z1z!~b$zQ!sh&>!sM+!st%f0Q!sh,!#{N$!sU%N!#4\+fQ!#7^$0O6!tH$O!sT$g02IM!ts&Q2RO3O6!zG~!zG_7\Q!#5+-R!#5+&!s+$!y8~!y8YQ7bf0O8g02IlS7g!x}2!y;$K9!#lCIp+0!se%U!sj$Q!&Ai$38p+02PfDQ36Q2[g02LLS7h!#lG&!sV+SO3S7iQ1!&8Q;!sP$O!&8T/!s9%3O2Q5aQ1N!$4E-Q2>Q4nO4!s7,36Q4{!&It$7jO4S7kO3S7l!sa7RQ2RO4Q!sH%m!sH7:!t'%!sH%n!sH61u!sj/o!sj7]!sj/p!sj7|!sj/q!sH7n!sH/r!sH636!t4/sg00Z[S7tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|Q!wYDV!wY5V!wY$7h!#VT&;!s;%1O2S7}Q2?!s8,!#pC%!sB$Q7|Q!sE/W!sE+W!sE%!sv+Cp+02X!sv%~!sW$!s8'Q2B!so&!s>-Y!s>+!sh&!sz%2S80Q2?!s3$!s^+!s9+X!sY1!#s4+\O1O1S81O2S82Q2?Q8!&Oc$!sd$!#^e$!sQ']O1O!sC'hQ2bQ2cQ7|!s/'hQ2kQ2l!s8$!s/%hQ2rQ2s!s8$!s/%hQ2wQ2x!s8$!s/%hQ2{Q2|!s8$!s/%hQ30Q31Q7|!s/'hQ3:Q3;!s8$!s/%hQ4LQ4OQ7|!s/'hQ4QQ4V!s8$!s/%hQ4YQ4^!s8$!s/%hQ4aQ4!u&$!s/&hQ4fQ4j!s8$!s/%hQ4lQ4q!s8$!s/%hQ4sQ4w!s8$!s/%hQ4zQ5!v@$!s/&hQ55Q59Q7|!s/'hQ5BQ5C!s8$!s/%hQ5DQ5F!s8$!s/%hQ5HQ5L!s8$!s/%hQ5MQ5P!s8$!s/%h!zj>3GO5S83!zm23GO3Q7|Q!s?5HO3g02LiS84Q7lQ7{Q84Q7mQ7z!s/$nQ7y!s/$oQ7x!s/$pQ7w!s/$qQ7v!s/$rQ7ug02MCQ7sQ7tQ7!}T$7kO2!&<w2i2{3H5!#W;${i2|3H5!#cJ$|f`O5i2}3H49!s7$}i2~3H48!s3$~fuO5i303H47pB0130i313H46!s3$1ftO5i323H45!s7$2i333H44!s3$3fsO5i343H43!s7$4i353H42!s3$5!sD%63H4!td$36i373H4!td$37frO5i383H3!td$38i393H3!td$39fqO5i3:3H3!td%:i3;3H3!td%;!t$%<3H3!td%<i3=3H3!td%=!uH%>3H3!td%>i3?3H3!td%?fwO5i3@3H3!td%@i3A3H3!td%AfyO5i3B3H2!td%Bi3C3H2!td%Cf{O5i3D3H2!td%Di3E3H2!td%Ef}O5i3F3H2!td%Fi3G3H!$@U$3Gp+01@O5i3H3H2!tg%Hi3I3H2!tg%Ip+01KO5i3J3H2!tj%Ji3K3H2!tj%Kp+01QO5i3L3H1!tm%Li3M3H1!tm%Mp+01WO5i3N3H1!tp%Ni3O3H1!tp%Op+01]O5i3P3H1!ts%Pi3Q3H1!ts%Qp!$qB$i3R3H1!ts%Ri3S3H1!ts%S!$fg$5i3T3H1!ts%Ti3U3H1!ts%Up!$[0$i3V2H!tr%Vi3W2H!tq%Wp!$5r$i3X2H!tp%Xi3Y2H!to%Yp+02EO5i3Z2H!tn%Zi3[2H!tm%[p+02DO5i3\2H!tl%\i3]2H!tk%]!sE+^2H!tj%^pB0129p!$'T%!$K@$7kQ5SO3eO3!#T}~!#T}~!#T}7!#T@P!#eZ'>!#=|$O2S85O3S86!#fS&!#TVB87!si$!#TL%!#c@$!sn%8O2S89!#TW/8:!#FQ+S!#FQ~!#FQe!y'~!y'%!xk/!y7;!#[&~!#[&&!#k@$!#lR$HQ1<O3S8;!#ZH&8<Q!#l<M86!y`&4nO2S8=O3S8>Q7CQ!sw+!yfCQ1C!#jJ'2NO2S8?!#vl$8@!s>%Q88!t+$!s<$!ys/!yp,O!yp~!ypg!u>%37Q7j!u>&efxOC!&g{%+02U!#Lc'O5g008QS8A!$$G0!z\U!zP/!zh/!#Y5~Q!#Y0V!zG+0Q1:O1O3S8B!#YCB6G!#Y;&!s+$!xa~!xaY!$9v$6TQ2?Q38Q2^O2O2S8Cg02M]S8D!#M|%!#XY&38O3S8Ei3_1vpB013_S8FQ38!#X0%38O2O4!$;Q%8F!$;e'8!%_PX2^!$B7%\!$B79]!$B7a[!#N?%[!$B7BZ!$B7JYp+02X!$B7I[!#s_%!$B7E[!$B7C[!sR9!$B7F`!$Tpo1CQ8E!#^`%38Q1!#3E,]!#3E$f0O5!sW$zf6f1f0O6!sI,\!sI&1O5!sj0!$AN%!#k9$8GQ2?f0!$5>$8HO2S8I!sw+2f1!'#:%!sV$!{6$JQ2?f2!{E&!{4&3!#`g$8Kp+02Gg02N7S8LQ1Cf4!~G$ei3`4hc!#Hf%`!{d$f3O6!#a#%38!sf$g0057S8M!$6}38N!$fS'Q2^!t:&O!$f,%C!sU/1jQ4Z!sJ$3!sl5PO2!|e%!we&S8QQ!#6r2O2S8RQ6GQ8C!sK'Sg0098S8T!sP5UQ2?!t`&!$EE$!s4$38!#}w$!uM%!$7n'S8Vg009_S8W!sp5XQ8O!uE&8P!$`F,S8Yg00:ES8Z!s[5[!s[,38!$::-!sc+\Q8P!xg,!#8n/!#8>,!#4G%CQ3hQ6{g00BBS8]g00BnS8^!$-H$CWS8_!s1%D@!s-&a!$3C&8`g00E?S8a!wV$[O2S8bO3S8cQ!sf$Q!sa$Q8`Q!sH&ZO2S8dO3S8e!s9'WQ!#ZF%8fO3O3Q8]!sb'!sF%eO2S8g!s:'bQ!sM%g00FfS8h!s>'f!sU'XO2S8iO3S8jg00GRS8kO2S8l!zt$!u^$!t0-!tu+eQ8i!tL2!tA/d!sB%!sk&!#;N$!s9$!$4U,>S8mQ1CQ!$4[$!|A$nf1!s5&3O2S8oO4S8p!#CVC!s=8g00MdS8q!#D1T8Bg00Q;S8rQ7X!#C/&6!#D#I=Q8r!$4C'SjS8s!sy%Q!$4e%1!xx+tO3!s;'2!s;+uO3!#DI,!t@'!#FFU8uQ!u6/!srD6!t1Tg02NS!uj$!#@2-b!#@2$vO2!#{&/!vTD7YQ8v!#H5'w!u$/!w6F!wm+8O8!#GzBi3a4__x!#6`$ai3b4__x!#S?$bQ!~?+8OQ7t!~{%!#7a%!#62+f3O2f2!#5u+!sG&!#q4$S8x!#8V&af!';g$f2!':e&8K!$=`/!$4513a!s+$bf0f6f5!#4U,f;f<p+01LO!#y_$Di3c6!#y=$pB213ci3d!s6%5!s6$di3e!s6%!sV$3ei3f!s6%7!s6$!#D$$0i3g1q!s7$g!s+$\!s+$]!s+$^i3h2H0!s2$!#DK$9i3i2E!s8%iO!#VI$iQ2JQ8KO1S8yeQ8yg02O6f4f1f0O3!#:%,Qg00[8S8zQ2]f4!#I]%!$yi%!#AJ$!#B'Np+02ap+02`p+02_O<!$Y?$PWS8{Q2V!$7g6!%cn0!s/01Q1x!$6//8|!s,%}O!$6I28~!t&:1Q!sT690!tX=!s/$8|!sZ3!s^%1g02QX!uz>O6S92!vH1Q4o!v5,O;!v0%RiS93!vvQb!sl$g02T:S94!st%1g02UTS95!s5,VlS96!s5&!#E/%`O1O?!#DX&CQ4[!sE'!%fd+!$\~,4g!sE+g!sE-!sB%m!sB+!%+8'3!#D1$!#IIXg!#II%e!#II9f!#IIad!#G5%d!#IIBc!#IIJ!wM%!#III!&`OI!tp,!#II>d!sR9!#IIF!&`[p!~&%8~Q90Q91Q!{W:c!vL$!{W$Q!{RSe!x&%!{M%cO1Q!{H%!s0$6!s0'!w%%c!{C7c!{CAc!{C>c!{C8!u:Vf!u?$!u:&d!u:+d!u:+d!u:+d!u:7d!u:Ad!u:>d!u:5!}UYk!}U&i!}U:j!}Ubh!{A&h!}UCg!}UK!w<%!}UJh!}UMh!}UDh!sR9!}UG!&epp!zgSh!w#$!zg&f!zg+f!zg+f!zg+f!zg7g!zgAg!zg>g!zg5f1!u7Tjp!za$!u7%h!u7+h!u7+h!u7+h!u7&g02XDS97!#Ve%!%{P+!%@9'!#O3%Q56Q1C!t&&iO1O2g02YGS98!s=2O7Q1GQ!sx/!%{C&1RQ2Y!sn'5!sW+Q!si&5!si>e!si76!si46!si1g02ZYS99!sn,!$pa%!va&1S!v+&iO!#Xj$g02[dS9:!sW'!sN$!sJ-4!sJ%\mS9;!sG83!sG%^IS9<!x&Qk!tp%!sq,<g02_^S9=!sU$!w$,!vG,!uf,!s]-5!|'/!#5CW30!#5C%n!#5C9o!#5Cam!#3/%m!#5CBl!#5CJ!v[%!#5CIm!#5CLm!#5CCm!sR9!#5CE32!#5Cp!|<'l!}yIk!|F/!s8,!}12m!}t?l!}t4l!si9!}t=l!}t4!si/9!si,!}o:l!}o&Q!}j+m!}I/l!}j&Q!}e%!sB4!wr$!}`S!{j$m!sl-<Q!}[1l!}[+l!}[+l!}[+l!}[4!vL/n!w7?m!w74m!w76n!w7?m!w74m!w76n!w7<m!w74n!vs/m!w71!sB4!w7Xo!ta%!sl,!w73m!w7+m!w7+m!w7+m!w71!#5jX4!#5j$32!#5j833!#5j`3!$@B%31!#5jA30!#5jJ!vT%!#5jH31!#5jK!tp&!#5j=31!sR9!#5jF6!#5jw30!|d?o!|d4o!|d531!|d>30!|d3!s8%!|d131!|d;!sT$!|d031!|H-!sE$!|d,!sB5!|dW32!ta%!sl,!|d230!|d'!s0%!uM'!sX-!|d/!vJ/2!vJ?1!vJ41!vJ62!vJ<1!vJ42!v-/1!vJ1!sB4!vJX3!ta%!sl,!vJ31!vJ+1!vJ+1!vJ+1!vJ/!#4-X8!#4-%6!#4-97!#4-a5!}r&5!#4-B4!#4-I!vR&!#4-I5!#4-L5!#4-C5!sR9!#4-F:!#4-x4!{w?3!{w43!{w65!{w<4!{w45!{[/4!{w1!sB4!{wX!tu$5!sl-!{w34!{w+4!{w+4!{w+4!{w0!u]/6!u]<5!u]46!uA/5!u]1!sB4!u]X7!ta%!sl,!u]35!u]+5!u]+5!u]+5!u],!~TY<!~T&:!~T:;!~Tb9!|@&9!~TC8!~TK!vP%!~TJ9!~TM9!~TD9!sR9!~TG>!~Tq!{2'8!{2<7!{249!zn/8!{21!sB4!{2X:!sq$!sl-!{238!{2+8!{2+8!{2+8!{2-!u//:!tk/9!u/1!sB4!u/X!sq%!sl-!u/39!u/+9!u/+9!u/+9!u/'!}9Y@!}9&>!}9:?!}9b=!z}&=!}9C<!}9K!vN%!}9J=!}9M=!}9D=!sR9!}9G!'3:p!z\+<!z@/;!z\1=!sB/<!z\[>!x3&!sl+!z\3<!z\+<!z\+<!z\+<!z\+!tf+>!tf/=!tf[?!sq$!sl-!tf3=!tf+=!tf+=!tf+=!tf%!|BY!'6m%3!'6m93!'6ma3!'6m%3!'6mB3@!|BK!vL%!|BJ!'6sL3!'6sC3A!sR9!|BG!'6sp!z;%@!z;/?!z;[B!wl&!sl$@!z;6@!z;+@!z;+@!z;+@!z;&!tHVC!tM$!wo-!tH3A!tH+A!tH+A!tH+AO1O5!{[Y!%{]%3!%{]93!%{]a3!%{]%3!%{]B3!%{]J!vJ&!{[J!%{]L3!%{]C3E!sR9!{[G!%{]p!yuS!s'$D!v1&C!yu$1Gg02a0S9>!uP'1G!s{&!s6+Q3gg02bGS9?!t2A!t$&DO1O8p+03!wA&3!t4%cYS9!v^%Q5Gp,1KO3Q1=!$9{&A!u;%f0O1Q7JQ1@O1S9AO3O1S9B!sK,!zI$1O1Q!sB%!vg%i3j1xpB113j!vR%!|D2E!|D+E!|D+E!|D+E!|D]!%}~%3!%}~93!%}~a3!%}~%3!%}~B3!%}~J3G!w^$!|DJ!%}~L3!%}~C3I!sR9!|DG!%}~v!{W%G!{W2H!{W'Q!{RJG!{R'I!wM'1GQ!{M%H!{M0!{'2J!{'4!z~0!tb/I!tbSH!tb'J!se%!tb-I!tb?K!tb>!|`2I!|`+I!|`+I!|`+I!|`]!&%n%3!&%n93!&%na3!&%n%3!&%nB3!&%nJ3K!w0$!|`J!&%nL3!&%nC3M!sR9!|`G!&%nu!zo,K!zoSK!zo'M!w@'!zo+L!zo?N!zo?!tPPL!tP'N!vm%!tP-M!tP?O!tP<!|?2M!|?+M!|?+M!|?+M!|?]!&,=%3!&,=93!&,=a3!&,=%3!&,=B3!&,=J3!#7y$!|?J!&,=L3!&,=C3Q!sR9!|?G!&,=v!z]MN!z]'P!v_$!z]/P!z]?R!z]=!sg+Q!sg?S!sg:!{D2Q!{D+Q!{D+Q!{D+Q!{D]!'GJ%3!'GJ93!'GJa3!'GJ%3!'GJB3!'GJJ3S!w>$!{DJ!'GJL3!'GJC3U!sR9!{DGZ!#B?v!tc$S!yt?V!ytIT!yt+T!yt+T!yt+TO1O5g02d]!$QEE3V!v>$fb!#Li&ebS9C!s_/!sK%!yV'!vk$8!sQ%fmS9D!#`$%!sH%!sD$4!sD%h7S9E!wM'!s8$iNS9F!sV-p!sV,!~Y$!to'+03V!~0/!t&$g02jWS9G!s?0!y&,4o!vo8X!#E+?!s$'!sx$!uk4W!uk/V!uk$Q!uf+W!uf'V!#bb%!ua$V!#>#$!u\+W!se,!u\7W!uC/!sx$Q!uW1W!uWDY!uWF!#3pX]!#3p%[!#3p9\!#3paZ!}\&Z!#3pBY!#3pJX!vr%!#3pHZ!#3pLZ!#3pCZ!sR9!#3pF_!#XOp!{+4Y!{+/X!{+2Z!{+'Y!{+/Y!{+2Z!se'Y!{+8Z!zp/Z!{+6Z!{+D\!{+G!u//[!u/'Z!u//Z!u/2[!u/'Z!u/8[!ts/[!u/6[!u/D]!u/D!}3Y!'HA%3!'HA93!'HAa3!'HA%3!'HAB3!'HAJ3\!vp%!}3I!'HAL3!'HAC3^!sR9!}3G!'HAp!z\+]!z\'\!z\/]!z\2^!z\']!z\8^!zH/^!z\6^!z\D`!z\E!tl+^!tl2_!tl'^!tl8_!tX/_!tl6_!tlDa!tlB!|HY!'Kz%3!'Kz93!'Kza3!'Kz%3!'KzB3!'KzJ!~G&!|HJ!'KzL3!'KzC3b!sR9!|HG!'Kzp!zA%`!zA2b!zA'a!zA8b!z,/b!zA6b!zADd!zAC!t]/c!t]'b!t]8c!tI/c!t]6c!t]De!#d2@!{vX!'O1%3!'O193!'O1a3!'O1%3!'O1B3!'O1J3d!vl%!{vI!'O1L3!'O1C3f!sR9!{vG!'O1p!z2+e!z2'd!z28f!yv/f!z26f!z2Dh!#k>B!tB3g!t-/g!tB6g!tBDi!#c,>!{LX!'Qn%3!'Qn93!'Qna3!'Qn%3!'QnB3!'QnJ3h!vj%!{LI!'QnL3!'QnC3j!sR9!{LG!'Qnp!yo2i!y[/j!yo6j!yoDl!#ivA!sn%k!t&6k!t&Dm!#aq<!zqW4!'Sx%3!'Sx94!'Sxa3!'Sx%3!'SxB3!'SxJ3l!vG$!zqJ!'SxL3!'SxC3n!sR9!zqF4!'Sxp!yC%m!yW6n!yWC40!#hJEo!slD1!#aY:!zCX!'UT%4!'UT94!'UTa4!'UT%42!zCB41!zCJ40!vE$!zCI!tE$!zCI!tp&!zC>42!sR9!zCG7!zCu41!yAD4!yA:!{%$!,GHC!y,$!#fi&k_S9H!sz$!#Hr$!&7J&44p!#er$m6S9I!yS%!sB,!$yq+4\!sB5`!sB>!+$+'h!sB5!ul-!sB4!$Sg%g02n:S9J!sG%!&5?%=!'~,+f1O2S9K!%n$%2!s5%LQ5!s-$M!&JT%2O2S9N!&@B'49f4f3!';a&S9O!vq+000i3k4len'!w#$ki3l2P!s2%l!v^%oBS9P!tu+!,lU'EO2S9Q!s6$!w:$O2S9R!u'$g030RS9S!w:-!u=+!'~n'!u-%TQ2=Q9LQ58O2S9UQ!th1!t`%!tZ-31nS9!wf6!#4z$!w'6!s?1!+%h'50O3!&lu&7O2S9W!sK&5!to,Q57!{\'!{P=!#4hX:!#4h%8!#4h99!#4ha7!~T&7!#4hB6!#4hJ5!x:%!#4hH7!#4hL7!#4hC7!sR9!#4hF<!#4hpH!vP%!#3J07!#<=$!#3E27!#3E=7!#3E=7!#3E=7!#3E=7!'%Y+!#3@09KQ9MQ!~i/<!~i1X!}#>Q!~V+7Q9QQ!~=&Q!~8%7!~8/9TQ9UQ!ssB!v863!s?0!}o97!}o3!}d+8!}dS!vQ/8!x$98!x$>8!x$>8!x$>8!x$>8!x$M=!x$1Y!x$H8!x$58!x$6Y!x$E8!x$;8!x$;8!x$<9!x$P!#6dX>!#6d%<!#6d9=!#6da;!#4P%;!#6dB:!#6dJ9!wd%!#6dH;!#6dL;!#6dC;!sR9!#6dF@!#6do!{~+:!}U9;!}U>;!}U>;!}U>;!}U>;!}UM@!}U1Z!}UH;!}U5;!}U6Z!}UE;!}U;;!}U;;!}U<<!}UQ!vO/<!wg><!wg><!wg><!wg><!wgMA!wg1[!wgH<!wg5<!wg6[!wgE<!wg;<!wg;<!wg<=!wgN!#6<XB!#6<%@!#6<9A!#6<a?!#4$%?!#6<B>!#6<J=!wb%!#6<H?!#6<L?!#6<C?!sR9!#6<FD!#6<x>!}<>?!}<>?!}<>?!}<>?!}<MD!}<1\!}<H?!}<5?!}<6\!}<E?!}<;?!}<;?!}<<@!}<O!vM/@!wI>@!wI>@!wI>@!wIME!wI1]!wIH@!wI5@!wI6]!wIE@!wI;@!wI;@!wI<A!wIL!#5]XF!#5]%D!#5]9E!#5]aC!#3I%C!#5]BB!#5]JA!w`%!#5]HC!#5]LC!#5]CC!sR9!#5]FH!#5]xB!|v>C!|v>C!|v>C!|vMH!|v1^!|vHC!|v5C!|v6^!|vEC!|v;C!|v;C!|v<D!|vM!vK/D!w'>D!w'>D!w'MI!w'1_!w'HD!w'5D!w'6_!w'ED!w';D!w';D!w'<E!w'J!#4yXJ!#4y%H!#4y9I!#4yaG!~e&G!#4yBF!#4yJE!w^%!#4yHG!#4yLG!#4yCG!sR9!#4yFL!#4yxF!|X>G!|X>G!|XML!|X1`!|XHG!|X5G!|X6`!|XEG!|X;G!|X;G!|X<H!|XK!vI/H!ve>H!veMM!ve1a!veHH!ve5H!ve6a!veEH!ve;H!ve;H!ve<I!veH!#4=XN!#4=%L!#4=9M!#4=aK!~%&K!#4=BJ!#4=JI!w\%!#4=HK!#4=LK!#4=CK!sR9!#4=FP!#4=xJ!|:>K!|:MP!|:1b!|:HK!|:5K!|:6b!|:EK!|:;K!|:;K!|:<L!|:I!vG/L!vGMQ!vG1c!vGHL!vG5L!vG6c!vGEL!vG;L!vG;L!vG<M!vGF!#3YXR!#3Y%P!#3Y9Q!#3YaO!}E&O!#3YBN!#3YJM!wZ%!#3YHO!#3YLO!#3YCO!sR9!#3YFT!#3YxN!{tMT!{t1d!{tHO!{t5O!{t6d!{tEO!{t;O!{t;O!{t<P!{tFg033B!zpC!+U$D5o!$v~&2S9!+HB$o!#pt&2S9f!sJ&!uR/2S9g!s='!,67/9h!s='!#El,2S9i!s='!u~-2S9j!s='!xP-2S9k!s:$!v8/2S9lO2S9mO2S9nO2S9!sf$pO2S9qO2S9r!$>q%eQ9r!#3+XW!#3+%U!#3+9V!#3+aT!|p&T!#3+BS!#3+JRp+04Q!#3+IT!#3+LT!#3+CT!sR9!#3+F!-Fsp!x^%1GQ9fQ9q!xgY[!xg&Y!xg:Z!xgbX!vS&X!xgCW!xgKVp+04U!xgJX!xgMX!xgDX!sR9!xgG!-GBp!x^%1GQ9gQ9p!xgY_!xg&]!xg:^!xgb\!vS&\!xgC[!xgKZp+04Y!xgJ\!xgM\!xgD\!sR9!xgG!-Gip!x^%1GQ9hQ9o!xgYc!xg&a!xg:b!xgb`!vS&`!xgC_!xgK^p+04]!xgJ`!xgM`!xgD`!sR9!xgG!-H8p!x^%1GQ9iQ9n!xgY!&g&%4!&g&94!&g&a4!&g&%4!&g&B4!&g&J4bp+04a!xgJ!&g&L4!&g&C4d!sR9!xgG!&g&p!x^%1GQ9jQ9m!xgY!&b<%4!&b<94!&b<a4!&b<%4!&b<B4!&b<J4fp+04!&b<I4!&b<L4!&b<C4h!sR9!xgG!&b<q!x^$1GQ9kQ9l!xgYo!xg&m!xg:n!xgbl!vS&l!xgCk!xgKjp+04i!xgJl!xgMl!xgDl!sR9!xgF51!xgqkQ9lg034^!#R<]HQ2fg0365S9sg036`S9tQ2fQ2h!+Fr$1Q!-w}$9u!'v@$9vg0378S9wQ5QQ1CQ9tQ4{Q2?g037]S9xQ2fQ9u!'D_%9uO2S9yQ2hQ2R!'u}&!sm$zO<!'JixSQ6U!'Jo~!'JoG>!us,{Q7YQ7@!'JgB9v!'Jg/!'J=~B212yi3!+'p%!+8z$3mi3!+'p%!+8y$3ni3!+'p%!+8x$3oi3!+'p%!+8w$3pi3!+'p%!+8v$3qi3!+'p%!+8u$3ri3!+'p%!+8t$3si3!+'p%!+8s$3!tt%`O4O>Q9@!{$%g038?S9|!#\H$g038\S9}Q3jQ2fQ5c!'uy/2>O4S9~O4S:0O3g0398S:1!sF&:0O3O3Q1=Q!'3+$!$fc+39US:2Q1<f0O2S:3!{R%:3Q4vO2O2S:4p+01Lf1f2!+7O$O2i3u2HxpB013u!s+$jQ1=Q:4!$jW-5!$q`1!sQ$113jg03:?p+04o!}U++04np!-0~%!'GD&4o!,mS&5NO2S:5Q2h!#4O'O5g03;Y!t5$!sl/op+01G!sl-50Q1o!}%$<!sF$O1O5Q8L!vP$<!sF$O!v@$!sV+2!sV%!'I,,0!'Wx%4_!'I2,51!sN%p,1G!t[$=1!sg'p,1Sg03>9S:6g03?C!%J$-51!#4>$1SO6S:7Q2ZQ1uQ!&ya&51O1p+01I!~}$?Q!/7q$5QO2S:8!wr$@KS:9Q:8Q:6Q2Z!'wB$!sQ$!}4$:9!xY$7!sA&O<!uN0v!t60!u+$@i!sE&!+bx+!#6&%!&AM&52!tF$B2!&Ay'!sRAO6S::Q1!&?s+53!sL$!sH-!#de$;!sB83!sB$!&##P54!td%!sl,!&,v152O!%ZI%!s0%6!s0'!sX,!&A|%S:;g03BMS:<!&P7'53!&P7=!sc$!&P7/!s8%O7S:!|y$::Q:;O2S:>Q!sz2!&^;;!sz15!sz0?!sz$=Q:>O2S:@!sz3!#eG&!&m{=!t+1!s8,!&R9$:?Q:@O2p+02<!'t~'7!y],3Q48!y]$E!v[-1O5p+04mQ!#@P+p!w]'2!#>|%!'wo;54O!+#[254!'+E%!sv1!v$$3!svD5!sv55!|7$!#D<V5;!#D<$59!#D<85:!#D<`58!}H&8!#D<A57!#D<I56!u{+!#D<D!tE$!#D<H!tp&!#D<=58!sR9!#D<F=!#D<o!yK-7!xn&Q!yKA8!yK58!/]d$!s]@9!s]59O3!z$Y?!z$&=!z$:>!z$b<!wl&<!z$C;!z$K:!uy+!z$F<!z$M<!z$D<!sR9!z$GA!z$q!y2=;!y25<O3f1!sZ?=!vk%!#6m'>Q1jQ9QQ47O2S:AQ2hQ!/GI&!#uX+2RO2S:BQ26O2!+b8$:C!sn:!'J7-4EO1S:DO1O1S:!s2$FO2S:GQ2hQ:B!tW;uO2S:H!tW/p,!-1W$!%eL$!tT/I!tTF1aO1S:JO1S:!$4W$2S:L!#B7$S!se@!,0{$S:MO2S:N!sX$!,QN%!s\=Y!t-%O!vf9!/_<$!u5,P!u5F2!tR$QO1S:R!u5'S!v<4!wh%T!t'/U!t'C!-4y'2S:V!wZ$T!sY@46!sT'WQ2hQ28!wCG!'Q8+2S:X!u-$}!s^@:E!sT'Y!u\&!zE,]O2S:Z!tEG1!z;&[!tM/\!vU,:Z!vI/]!#IF-!uk2t!xs%^O2S:_Q2h!t]+!''U0!s$,!#7BX!&SC%5!&SC95!&SCa5!&SC%5!&SCB5!&SCJ5?!vK$!#7BI!&SCL5!&SCC5A!sR9!#7BF!-c8q!yJ'@Q!#69$!#5m3AQ!#5E9AQ!#5:$!#4q3AQ!#4L:AQ!#44>AQ!#3|$!#3[3AQ!#36$!~o4AQ!~U:AQ!~@:AQ!}y:AQ!}d%!}S4AQ!}+%!|q1AQ!|YJ!sq/B!vi;B!vi;B!vi<B!vi@B!vi;B!vi;B!vi;B!vi;B!vi;B!vi;B!vi8B!viH!#4BX!&X&%5!&X&95!&X&a5!&X&%5!&X&B5!&X&J5C!v1$!vW%!#4BC!&X&L5!&X&C5E!sR9!#4BFJ!#4BxD!|>;E!|>;E!|><E!|>@E!|>;E!|>;E!|>;E!|>;E!|>;E!|>;E!|>8E!|>I!so/F!vN;F!vN<F!vN@F!vN;F!vN;F!vN;F!vN;F!vN;F!vN;F!vN8F!vNF!#3dX!&[J%5!&[J95!&[Ja5!&[J%5!&[JB5!&[JJ5G!v/$!vU%!#3dC!&[JL5!&[JC5I!sR9!#3dFN!#3dxH!{{;I!{{<I!{{@I!{{;I!{{;I!{{;I!{{;I!{{;I!{{;I!{{8I!{{G!sm/J!v3<J!v3@J!v3;J!v3;J!v3;J!v3;J!v3;J!v3;J!v38J!v3D!#3-X!&]p%5!&]p95!&]pa5!&]p%5!&]pB5!&]pJ5K!v,$!vS%!#3-C!&]pL5!&]pC5M!sR9!#3-FR!#3-xL!{`<M!{`@M!{`;M!{`;M!{`;M!{`;M!{`;M!{`;M!{`8M!{`E!sk/N!uo@N!uo;N!uo;N!uo;N!uo;N!uo;N!uo;N!uo8N!uoB!~OY!&`$%5!&`$95!&`$a5!&`$%5!&`$B5!&`$J5!#<W$!~OJ!&`$L5!&`$C5Q!sR9!~OGV!~OyP!{D@Q!{D;Q!{D;Q!{D;Q!{D;Q!{D;Q!{D;Q!{D8Q!{DC!si/R!uO;R!uO;R!uO;R!uO;R!uO;R!uO;R!uO8R!uO@!}kY!&bO%5!&bO95!&bOa5!&bO%5!&bOB5!&bOJ5S!v%$!}kJ!&bOL5!&bOC5U!sR9!}kGZ!}kyT!z|;U!z|;U!z|;U!z|;U!z|;U!z|;U!z|8U!z|A!sg/V!u4;V!u4;V!u4;V!u4;V!u4;V!u48V!u4>!}0Y!//<%5!//<95!//<a5!//<%5!//<B5!//<J5W!v#$!}0J!//<L5!//<C5Y!sR9!}0G^!}0yX!za;Y!za;Y!za;Y!za;Y!za;Y!za8Y!za?!se/Z!tq;Z!tq;Z!tq;Z!tq;Z!tq8Z!tq<!|RY`!|R&^!|R:_!|Rb]!z>&]!|RC\!|RK[!u}$!|RJ]!|RM]!|RD]!sR9!|RGb!|Ry\!zF;]!zF;]!zF;]!zF;]!zF8]!zF=!sc/^!tV;^!tV;^!tV;^!tV8^!tV:!{tYd!{t&b!{t:c!{tba!y`&a!{tC`!{tK_!u{$!{tJa!{tMa!{tDa!sR9!{tGf!{ty`!z';a!z';a!z';a!z'8a!z';!sa/b!t;;b!t;;b!t;8b!t;8!{>Yh!{>&f!{>:g!{>be!y&&e!{>Cd!{>Kc!uy$!{>Je!{>Me!{>De!sR9!{>Gj!{>yd!yh;e!yh;e!yh8e!yh9!s_/f!sx;f!sx8f!sx6!z`Yl!z`&j!z`:k!z`bi!xL&i!z`Ch!z`Kg!uw$!z`Ji!z`Mi!z`Di!sR9!z`Gn!z`yh!yM;i!yM8i!yM7!s]/j!s]8j!s]4!z&X6!+N-%5!+N-95!+N-a5!+N-%5!+N-B5!+N-J5k!uu$!z&J!+N-L5!+N-C5m!sR9!z&F62!z&yl!y28m!y24p+05e!0sb-!xa$!u5%!s]+oQ1jQ1[!,A@$:`Q2!$J<'o!-6l$:a!$Fh%b!{@2!s`'!$Fk$!+6O$S:cO2S:d!sm%p,1S!-:z$:e!sc=7TO1S:!t1$g!tM,:e!tM&h!tM&i!uc/!se-:RO1S:jO2S:k!u4-!-8z%:l!se&m!#>|]6!&^B%6!&^B96!&^Ba6!&^B%62!|>B61!|>J60!vD$!|>I!tE$!|>I!tp&!|>>62!sR9!|>G7!|>x61Q!{>%!{$362Q!zh%!z\362Q!zI%!z3062Q!yx%!yb+!sY/3!sr;3!sr83!sr0!zTY!/6]%6!/6]96!/6]a6!/6]%6!/6]B6!/6]J64!uq$!zTJ!/6]L6!/6]C66!sR9!zTG;!zTy5!yG;6!yG86!yG1!sW/7!sW87!sW-!yvY!/7l%6!/7l96!/7la6!/7l%6!/7lB6!/7lJ68!uo$!yvJ!/7lL6!/7lC6:!sR9!yvG?!yvy9!y+8:!y+-p+061!vc/!x[$!vf3!sa+<!#>h&HO2S:n!sl$5!sJ:1nO2S:o!#<~+:5!#<~%p!#<~%q!td/!s]+uO2S:rQ2h!tT$!#5q\!&G}%6!&G}96!&G}a6!&G}%6!&G}B6!&G}J6=!u~$!zyJ!&G}L6!&G}C6?!sR9!zyGD!zyy>Q!yu:?Q!yj%!yT1?Q!yI+;!#5s3@!sY8@!sY,<!#5uZ!&@B%6!&@B96!&@Ba6!&@B%6!&@BB6!&@BJ6A!uq$!yzJ!&@BL6!&@BC6C!sR9!yzGH!yzyB!y-8C!y-,?!#5w$;!#MW16D!u1%!sY+E!#E4:E!#=w:E!#7@7E!#E42!zSXK!zS&I!zS:J!zSbH!x?&H!zSCG!zSK!z'$E!zSJH!zSMH!zSDH!sR9!zSGM!zSyG!yb;H!yb;H!yb8H!#Kp>I!sr;I!sr8I!#KpeO!zT&M!zT:N!zTbL!x@&L!zTCK!zTKJ!uq$!zTJL!zTML!zTDL!sR9!zTGQ!zTyK!yG;L!yG8L!#Kp<M!sW8M!#KpcS!yv&Q!yv:R!yvbP!wb&P!yvCO!yvKN!uo$!yvJP!yvMP!yvDP!sR9!yvGU!yvyO!y+8P!#Kp1G!#Kp2Q!vf3!sa+R!#Dn:R!#>37R!#>3+N!#5:\!$FD%6!$FD96!$FDa6!$FD%6!$FDB6!$FDJ6S!us$!zBJ!$FDL6!$FDC6U!sR9!zBG!$FDx6T!yI;U!yI8U!yI,Q!#5<3V!sY8V!sY,R!#5>Z!$C6%6!$C696!$C6a6!$C6%6!$C6B6!$C6J6W!uq$!yzJ!$C6L6!$C6C6Y!sR9!yzG!$C6x6X!y-8Y!y-,UO5!%dY<!%dM-!%de-!%dYK5w!#Y|+!/>G$>Q:5O2S:t!/&E+:pO!/&:0:u!s_$!#qD&v!sN'eO2!s\-h!s\3w!%ep%5w!#qA+!/>x'v!sb0l!sb3y!%fN_5w!#ti+!t2'1o!t@0a!t@3{!-{T$!-{Z+!s%2!,wX%h!,xb0fO2S:|Q8jO3Q8kO!,w:,!%gs'!,w3$!s+&of2!%h+&O4f!sC2!s+$!sD&f6!,wW%!wd$}O4f6!s_-6!sY0!sO%4O2S:~!s^+6O2S;0!s^1O4S;1O4!,xGC!,tcT!%i|%7WO2S;2!/&r$TMS;3Q!,sS%uO3S;4!,t7&;5!/'{:8O6S;6!,vWw!-D|&<Q1CQ:[O2S;7!t_+8!t_;9O6S;9!t_~!t_&1xO2!t\+:!t\;:O6S;;!t\~!t\'hO2S;<!t_+=!t_;;O6S;>!t_F!-<BE!tH%7O2S;!-nW&S;@!t$a;!s+-!-kh$ZO2S;A!-D0&!t<$BO3!sD'QQ7UO1S;CO2O3S;DQ7CQ8u!t\+E!-K~N!{d+;AO3S;F!sl+G!,|>$!,|DFpB013a!s+$bi3v4__x!-Pn$vi3w4__x!-Q0$wi3x4__x!-QQ$x!sb$B!s+$Ci3y4__p!,|x$yi3z4__p!sj%z!#5JA1GQ2=Q7WQ5rO2f6!#@r%=Q2>!#3e$Hf8O2S;IQ1GQ;Hf:O2S;J!s3&<!/A=&!s^$!-D{$1jQ1Z!w:$Q;CO2S;K!sn%!/GJ&1Vf6!wg$!#7C0!s+>!,}x1!s+$v!s+$w!s+$x!sJ$!/3M%!s8$y!s+$zf0Q4VQ4qQ4wQ5!&[d,!#?J&!#Af%Gp!0`}&p+04kp!%ft&8p+05Hp+06]p,3HKWO@!w|$Di3{!/+L$22!%um${i3|!s8'!%un$|i3}!s8'!%uo$}i3~!s8'8!s8$~i40!s8'9pB2140i41!s8&!-}}$41i42!s8'1!s8$2i43!s8'2!s8$3i44!s8'3!s8$4i45!s8'4!s8$5i46!s8'!u&$46i47!s8'!u&$47i48!s8'!u&$48i49!s8'!u&$49i4:!s8'!u&%:i4;!s8&!-~/$4;i4<!s8'!u&%<i4=!s8'!u&%=i4>!s8'!u&%>i4?!s8'!u&%?i4@!s8'!u&%@i4A!s8'!u&%Ai4B!s8'!u&%Bi4C!s8'!u&%Ci4D!s8'!u&%Di4!/6r%2!%{t$4Ei4!/6r%2!%{u$4Fi4!/6r%2!%{v$4Gi4!/6r%2!%{w$4!/xz$`!{@'[O2S;M!#Ca}:sQ:uQ:vQ!#BV':xQ!#A~+!-TuW:zQ:{!/FS'!-T~S!#9z98!-3{D!-4k1cO1O3S;N!-3T&7S;O!-UGN;F!#7%%P!-U<O!#6D%!#5q%!/@n$f0Q4NO2O2S;!0l-%Q1Vf1!#9M%R!s-$!-UK3!#43$f0Q4L!#3R&5MO!/-N$DpB213{!s+$|!s+$}!s+$~!y\$!~H&!s+$!~0&!s+$!}p&!s+$!}X&!s+$!}@&!s+$:!s+$;!s+$<!s+$=!s+$!u`$4!u`$4@!s+$A!s+$B!s+$C!s+$!td$4E!s+$F!s+$G!s+$!{<-!#}E%!un$S!ui$g03BhS;Tg03CIS;Ug03DQS;V!#LT%\g03EWS;Wp+06^g03F[S;X!yr$h!0-l$S!s0%Q1[!s9'!$~D$!s=&!#7K'!s5%!#O@$[!s6'!#Mu$!sA&@!sA1,1G!sK+42!sK'C!sK0!#Pm+!sE&!#QI&[O1O1S;YQ3l!y}$!-o32!s$'g03G8S;Z!s0$H?S;[g03IBS;\O4S;]O3S;^g03JFS;_g03KNS;`!2H;0!s%bhO1S;aO1S;bO1S;cO1S;dO1S;eO1S;fO1S;gO1S;!sN$iO1S;jO1S;kO1S;lO1S;mO1S;nO1S;oO1S;pO1S;qO1S;rO1S;sO1S;tO1S;uO1S;vO1S;wO1S;xO1S;yO1S;zQ:jQ2hg03LVS;{g03M^S;|Q;{Q;`Q!sO%}g03NfS;~Q1uO1O2S<0!/bw$<1Q;~Q1fO1S<2O2S<3O4S<4Q3hQ;UQ;_Q<1Q1f!u`$XO!sR$2>O1O4S<5!sJ%g03OnS<6Q7Og03Q6S<7!sL'!sT/8!sx,!ti&}!tG$|!t\%9!t\&:!t;:;!se-zQ:^Q2hQ!x7+!u}$<<O1S<=O1S<>O4S<?!sX&!tH0}!&/>%!xr/!sZ%@O1S<AO1S<BO1S<CO4S<D!s`1n!s`,!sK%EO1S<FO4S<G!v&+QhS<Hg03S0S<I!ua&<FQ;~Q36O1O2!u^&JQ1fQ1!26R$!2]>$<KO3S<LQ<IQ;}Q5NQ2HO3S<MO2S<N!wU-J!v@:O!uf3<HQ<IQ<FQ36Q1QQ3cO1S<PO3S<QQ!s}%R!s}-!sM$2[!uV'!uQ$SO1S<TO4S<U!sz'6Q4IQ<7g03T6Q2Hg03U>Q2]Q<TO!yT$V!ta/W!s\/g03VFQ;`Q!w1%XQ!w&%Y!t|0!vN&>Q;~Q!'o7$S<Z!vQ&[Q1fQ!vD%\!sR$zQ1QQ45O1S<]!%lx21k!#]i%!vy$^O3S<_O2S<`!t=-\!u}&a!u}-[!v|:b!v|7_!sg&c!z[0!y>&{!{N05N!uC%d!uC&eQ!||%fO4S<g!wx1e!u_,hQ!u,%i!sH-h!tD&j!u,-e!u,:k!u,3!tq%2HQ2hQ<dO4S<l!s@-!z6%!|,-!xq%mO1S<nO1S<oO4S<p!t}1>Q47Q:FO3S<q!t}&r!sH-q!t}&s!t}-!sY$!|[,!t%$tO1S<uO4S<vQ3lQ;UO1O3S<wO3S<xO3S<yO3S<zO3S<{O3S<|O3S<}O3S<~O3S=0O3S=1O3S=2O3S=3O3S=4O3S=5O3S=6O3S=7O3S=8O3S=9O3S=:O3S=;O3S=<O3S==O3S=>O3S=?O3S=@O3S=AO3S=BO3S=CO3S=Dg03W8S=E!#<J&!#p8'Q:mfQ!-^l%:mQ1!/?:&:mf0O!/?&0:mO2Q2QQ:m!/ze%4ZQ2RQ4{!#9A$=FO2S=GO2S=HO2g03XFS=IQ:mQ=HQ8MQ1v!%xF$=J!&@e&!/8\$!u0$KO1S=L!s<&1vQ1!-Nb$R!$S_&!s_$M!tN%!s6+N!#eI+S=OQ8A!sA,P!/Dy&!s4$Q!#Q?'Q=!/lV%=!/BT$!#BW&S=RQ8T!sf,S!sf$!tl$2S=!27;$!s7$!sf%=!sf$!-^&-=UQ8W!sf,VQ=K!uD&=M!-]u-=WQ8Z!sN,X!sN-NQ1v!sN,YQ=M!s='CQ8MQ8zQ2]p+049!#Da%S=Z!vh-I!vh&[O1S=\!s<&!sZ+:O2S=]!vu'IQ23Q=]!sl$!vr%!s3+!tO,^Q8A!s>'S=_Q6i!vd,2Q!t%,;O2S=`!sM&a!v|&a!su&!ss'bQ8TQ!sL+c!vk$I!v|&d!v|'I!s~0<O2S=e!sX&f!w<&f!w<2gQ8WQ!sL+hQ=[!v-'3!sp,=O2S=i!-Qc+!sc'jQ8ZQ!s?&S=k!sc-!tU-!tq$l!sc%=l!sc,m!vb$!s?%S=n!s]3?!wk+o!wO$NQ8QQ8RQ8SQ8UQ8VQ8XQ8YQ8[Q!-c:18Mp!/p='=pQ!{{'p!0,0%!{|'!sK-qO2Q2S!x%/rQ8A!sG-sQ!{h%6q!w,$S!{`2tQ8T!sT-uQ!{V/2S!w@%!2i=$!s\-vQ8W!s\-w!{/-q!w+0xQ8Z!sO-y!sO,!/MG$!sP,zQ=q!s>%Q1CQ9s!z-,1jfF!$I<$={O2S=|!y{${Q=HO2S=}O2S=~Q1GQ!s?+!#4O-!tF$>0O2S>1O2S>2O2S>3g03XiS>4Q=|Q=}Q=|Q>2g03YRS>5!s:$|Q7Np-0Q=|O2O3Q9wQ!#]|$2?Q1Cf!/21$j!s4%!&PY$Z8S>6Q2?!&O<%1i4I1ypB014I!sS%S>7!u'${!#6O%={O2Q=HQ>1g03ZVS>8Q!#_;424!t=/!s19!sJ$Q1C!s~%g03[<S>9!tg+[_S>:Q2!-Zn$2O4O2i4J1m!ti$Ji4K1n!s1$KS>;Q1RQ1!&YD&1!vW$<Q=GQ>0Q!tl84Z!tlE!sJ$!tl+Q!tg'Q>:Q4Z!tb,!t]%!tX'=!x$%Q9zQ=FQ2Rg03\CS>>!&[`%!tL&{Q4{!tD:5Q!t>&!0[3%2!wJ'?Q2h!t$%O<S>@OBOBS>AO<O6S>B!#Yh%!#YJG!#XrF!zE$!z:%C!/|k+>0!#ct&Q>1!#s`1>D!/|e/>0!/|e3>E!/|e/!sh0!sF$F!#e{?!#tJ9;bO2S>G!-n~9hO2S>HO3!sE&:|g03\hS>I!yx%]QS>J!sO$!yI$KQ8iO3S>L!#RH$Q8kO2S>M!tG:aO2S>N!s:&>H!#v00gO2S>OQ!sq2P!sq&!s/,M!-n]-O3O3S>Q!#vR8!#v5/7!s6&:~f7!#uO-!#vvK7!#vS/7O2S>R!sq27!s_0;0!sE/!sQ@!ti&}f3!sW9!sc1O4S>S!-psX!#p}F!/5T+>T!#_3+!#s>b1Q!1>Q$S>U!t,+VQ;9O7O8S>W!#r'C!#sD\!&dd&S>X!uEpz!uE%Y!t,+Z!sfA>Y!t]0!uo%[!uoZ!-u~V7@!-q206S>\!#d\N!uq&zO2S>]!#un&uO2S>^O3S>_!-vH'Q!-vC$7@Q7=O3Q>YO3S>`!#e3,!uiB!0-<7!wz^>]!wj+a!u_G!uT+4TO2S>bO3S>c!xk$D!so+d!0,M=!t0?;2!t`0!yIB!tD%!0+E'>e!0-m$!v^A!y2W>U!y24f!t6w!|M+!-25$S>g!tF4h!$$R|>g!vh+iQ!$%ez!xP%!#}z$;<Q!-~a,Q!$%GF!$#1-!#4T\!/LH'DO3S>j!um+k!xuBj!#8P/!-}7&!s$%S>l!$$$R!s+$!/=[$w!s+$xi4L4__x7pB014Lp!$#v,!sF$y!#@`A6iQ;I!#Aw&mQ!#UG,f8O2S>nQ2?f8!#Lf0>oQ=K!-~\'S>p!#V|&jf6!&Qr$!#N,&f3O2S>qf9O2S>r!#Kv&!044$Q;H!#oD$f6!~v&s!045+Q2=Q7W!$$`&>s!04=+!t9$f9Q2>O3!tR-tQ>t!u1,:O2S>uf>!sr-Q1Vf9f8O2O2f@!s}%;Kf9!$&I,Q1jf!2w`%>v!#E=$>v!#T</!s+AS>w!sA8!$%qG4L!$%w4f0Q5L!/fx$4^!0@v%?f!33T%>xfUfN!sA$!$N$+,1KfVfSfZf[p!-{S%4Yp!'As&[p+05:!$%}%CS>!/D|$!#un{2`O4i4M2r!s^%Mi4N2q!s2%N!t0$L!s+$M!s+$!s8%O!s+$Pi4O2r!tB%Oi4P2q!s2%P!sD$!|6$3R!s+$S!s+$T!s+$Ui4Q2r!t~%Qi4R2q!s2%!sP%V!s+$W!s+$X!s+$Y!s+$ZpB212!&|\$!/+3$[!s+$!/+9/!sJ$9O3O6O8Q3WQ5Z!,pN$>zQ>!$GH'?Q>zO1S>{g03^:S>|!#ah%]!$G;$g03_:S>}Q!#w=$_Q!#w8d\!#w8-YQ!#w8-\!#w883Q!#w8-\!#w8C!/mm$>~!#w8BQ;ZO3Q;[Q;\O4S?0Q;zO2S?1Q:jO2O1Q2hO4Q5\Q>zf0O2S?2O!3Gq'3`>S?3f0O1Q>}Q?0Q<3O2O3O2i4S2bspB014SO2eQ!#z}+Q;]Q<4O4eQ;TQ;UQ;^Q<5Q=Cg03a;S?4!sN'!vu$4TQ1vp+02R!$+B~!$+B~!$+Bo[Q78O7S?5!#;[+[!$&}HS?6!$'$'Q8Gf1O2S?7Q!05R0!#4s$S?8f0Q4!,Ts&5J!$&a~!$&a~212`S?9!yP~!yP|!/Y3f>b!#G|'!03=?4TO2!'5?-!xQ~!xQz:!xQ=!1;6&:KO1S?;O2S?<!#]#+?;!#]#'!#dh$!sH%=!#]21?>!#]2/?;!#]23??!#]2/!sh0!sF$@!z+=!/gQF!z+q0!#kv+OO2S?A!#?{$?B!u5'AO2Q6lQ!#o[4QO2S?C!#B55S?D!#5V7!#F</!{;3!#\G62!#[Q58n!#]--S?E!#]=/2!#\9/1!sO/F!#6gC!#ScPF!#UoG=Q>bO3S?G!#S'/O!0YOR5O6S?H!t@A!t2&!0Y+-!#Q^|34O2S?I!#QY2?J!#QY|?!#UC'?K!vF;6O6S?LO7S?M!#Z^H!vS&!$A1,:KO1O3S?!$A1'!#O?O!#Nq@!0ZS$!0Z$&0!#MD$?O!0ZS,3Q2=Q?O!#M<+8x!#M2+?P!#M/+3O2S?Qf6O2S?R!sw&3!sw&SQ!#4e2!#L18!#Kk3!#Kh$T!/[q$?T!#N-$p!2/c$?UQ4Q!sE$!#>K%2Wp+04P!~i%!0Hc$!#9&~!#9&ui4!0X+%2!'GH$4Ti4!0X+%2!'GI$4Ui4!0X+%2!'GJ$4Vp!#9`%V!#?3~!#?3{!#EZA!}TW=!#YN/>^O3S?W!}b+X!}7BWQ7YQ?G!#5p,!/xUB!{j$f0!|Q%1uO2S?YO2S?ZQ2?Q?YQ?O!#:0%!/xK&SO!0Qa$!#@a~!#@a{O:Q3WQ!#QW->{Q!#QJ2!#N0&1O!'$p$O!'BF'O4Q!#Nc+Q!#N^/!$8y&2O3S?[!#yt%!#N`65!#N`08Q=BQ7f!sy&>}Q;]!sr,S?\Q?\O3!sk48O4eS?]!sn-;Q=AQ!#OK5}!#OK$?9Q?:Q!|u~!|u~!|u~!|u&!#m{%|O2S?!}$$_!}$+`!}$B_!}$b!tB$aO2S?b!}$$a!}$~!}$~!}$i:!}$<!|a@;!|a1?Q=@Q!$?A,!$U@$:^O2S?cQ!%m6,!s/+f^!$?X%!s@+1!$?^&!sI+!$?d+!|Q~!|Q~!|Q@!|:B8r!/k9-!09`??d!vZ+f0!vS%1!s>$ef0!%qO+1S?!/gS$!$\,~!$\,}Q!y@,=HO2Q=I!s7/!$8y%4sQ2?!sO1S?g!#jy$!sB2>1O2S?hO2Q>4Q4sQ?g!s+$hQ>5Q4sQ4s!$8J%4s!$8JA>7!{D5!$3~&!wC'!$82%Q!$3k$!{5~!{5q>CQ>DQ>EQ>F!{AO!#a?S!#Q?G!#}O%uO2S?iO3S?jQ7CQ!$fa'S?k!#P?-!t;Z=!$/N0?lO7S?m!0=3F1GQ8G!#M0+!tu$n!2KY$?o!z@%7^Q2?f!0WY$O2S?p!#LE-!}b-p+058O!0=B,!}d~!}dv4T!s+$Up!#:+$4!#nm+!#:2B?1Q:^!#kn+!#D#:<>O2S?qO3!#:?=?!#Cz3?Q!#CD/DQ=>!#:Q/!'fJ+6[O1!s0,p+01Z!0k9&!sE+!#:L'!#oM'!#:M~!#:M~!#:M%?dQ?ef0!uF%7:O1!#A9~!#A9~!#8}&!wr,!#8~&!s8/!$Jz/!s?+O2S?rQ2?!sc2S?s!}x%!sC3!#9;$t!#9;$?rQ?s!s+$tQ>5!s/$r!#9;%?r!#9;D!z96!'zq&!tm,!#9>~!#9>~!#9>7!%+zB!%;I:YO2S?u!%;I6S?v!$Cx8n!$B61!$CB+;0O4S?w!$B?-!$CvC:}!$Bd3!$C5/~f7Q>R!$B|5?x!%;P|1!1En'?y!$?v+:DO2S?z!#:o'{Q;9O7S?|!#coY;8Q;;O7S?}!sg[:Q;>O7S?~!sg[!%8h;<O6S@0O7S@1!$6JC!%83C8w!#g1|!$;2%rO2S@!%<q&!s^A@2Q!13#-O7S@3!tn+?m!$73-!$7+`p!$6|:B!%7dF!%7g&!zJ&f5O2f7O2S@4!#fx+!s6$5f9O2S@6Q!%7a$;O2S@7!s3&=O2S@8!#tz$f5O2S@9Q2?f5Q!4Jb&!$7r%f6!$6b&@5Q2?f7!$59M!#gw8!$5&Np!%7{4P!#J#,!23m'!%8,-!$/U$7<!s4$!,&1%!s4$!+'4%!%83$<p+05Lp+06ap+06ip+06jOBp!#D=~!#D=~!#D=[!#`u%}O2S@:Q1u!#DHEC!$1%$!#DE;D!#DE0GQ==!#D3/!+,W&!+,w%1[!#D#$!$eQ$!#Cy%p,!3AL$!#Cs~!#Cs~!#Cs+p,1G!#Cm~!#Cm~!#Cm%!w`$!#Cg%!s2&!#Ca%6o!4K'$!sE%S@;!#32$!s=,>1O2S@<!#CC$6oQ@;!s+$<Q>5Q6oQ6o!#CC%6o!#CCC!yI'!#C7$!vu$!#UI~!#UI~!#UIn!0jC-!#<29Z!#:d1!#SoD8!$1c%f1!x?%!0YT'!#8K6!0iv-6]p+06a!$7i~!$7i~!#6H^@:Q1n!#6=EFO2S@=!#6@?G!#6@0NQ=<Q8MQ37Q2RO2!$t['Q37!$}X/!sF&S@>!$yd$!s6+?!$td+Q8A!sn,!$}G,@?!$4I$@?!$N}/Q8T!sU,!$t^,!sU%=!sU$!$t^,Q8W!sU,!$t-&@>!$tW,Q8Z!sH6?Q3!+wa'Q@>!s:&1CQ8MQ:5!u<&@!uo,:5!uo0!sI+A!uo%!s6+B!$wU,@CQ8A!sA,D!uu1B!uu&B!$Qt0@EQ8T!s[,F!u{1B!u{&B!$w[0@GQ8W!s[,H!u_-A!$wZ-@IQ8Z!sN,J!sN-BQ:5!sN,KQ@A!s=&1CQ=JQ=OQ=PQ=RQ=SQ=UQ=VQ=WQ=XQ!%$]4:e!t+&L!v\-e!v\1!sI'!%+#%!s6+!%+#-@O!v\$!sA'P!v\1!%'t%@!%'t1@Q!v\$!s['R!v\1!%'i%@!%'i1@S!v\$!s['T!v4-!%'i/@U!v\$!sN'!%+9,@NQ:e!sN,WQ@M!s=&!v2%1o!sZ&X!v2,1o!%/30!sI'Y!v2%!s6+Z!v2/[Q8A!sA,\!v21Z!v2&Z!v22]Q8T!s[,^!v21Z!v2&Z!v22_Q8W!s[,`!ub-Y!v20aQ8Z!sN,b!sN-ZQ1o!sN,cQ@Y!s='!v2%}!sZ&d!v2-}!v21!sI'e!v2&!s6'f!v2/g!v2$!sA'h!v21f!v2&f!v22i!v2$!s['j!v21!%,k%@!%,k1@k!v2$!s['l!ub-e!v20m!v2$!sN'n!sN-fQ1}!sN,oQ@e!s='!%2%0\O!%,<%@pQ!%1k4]O2S@q!%1k/@q!#;q%Q2Q!s3,!t9,rQ8A!s>'S@s!%1k;^O2S@t!sM&u!v[&u!#<u/S@vQ8TQ!sL+wQ!%1`:_O2S@x!sM&y!vs&y!vs2zQ8WQ!sL+{!%1`8`O2S@|!sJ$!w00}Q8ZQ!s?&S@~!%1`8aO2SA0!sc%A0!sc+A1Q23Q!s?&SA2!s]3b!wJ'A3Q1C!#Cr&!23A-RO2SA4Q4sQ!1zA+3!sF1!#@J0SA5!$GAG!22j/!t4$6Q4l!t410!t4>7!%wN+6K!sh&8Q6M!sh0!s@&!sb39!2+a'!s]$:Q4Q!s]/!sA+!s^3;!t<$V!s]&<Q6X!t<1V!s\8=!s\$!#4`$SA>Q6\!s\1Z!s\8?!#G$M!1~\&!t/$@Q6o!t/,=q!t#3A!t]$!%<s%ABQ6x!t]1v!t]8C!#Y8-!s%2Q!#YG8!s%1!%%v8hO2SAD!s:1gO2SAE!%&2&I!s+$K!sC'fO2SAFO3SA!%'u'b!%&@'!%&B&AH!t=&!s/+!tF3iO2SAI!%+_2AE!%+T'!t,+>G!tR-fO3SAJ!t;2K!t;'K!%'N2!%'KE<!s6&;0f5!%&g%9O2SAL!%'P%!sZ9>RO4f<!#fwK!t3'!t-%<O2!sb24!s\0!sL%;O2SAM!sO/!s[23!t?6!sa%:O2SAN!sa2!sA%8O2SAO!sr3O4SAP!%+,Y!%'XD>V!#eN:>O6SAQO7SARO8SAS!#O[B!%$j[!%#|W4O2SATQ85O3Q8rQ!%#U|!v;9?O6SAU!t~G8u!$S3$AV!%#80AW!%#8_!%yB+AX!ts;@O6SAYO7O7SAZ!x,D!$~>C!$}@[>i!tp;AO6SA[O7SA\!t&D!w1EATQ7?O3!$V//!#l]v!#q@$!&'{+A]!uV;BO6SA^!%#^~!%#^$>]Q8t!%#^+!t\:CO6SA_O!&'{~!&'{$lO2SA!}H'SAa!t_;DO6SAb!t_~Q!#uz+Ac!tT;EO6SAd!tT~!}c/e!tT;FO6SAfO!&/#fAT!t=+g!suC!%1K]sO2SAh!$^k2Ai!u8`!&/P%t!u8+j!su,5!tyV!$8v0<KO2O3SAk!$K<+8u!sB&5NO2SAlO3SAm!#wdG!sf22HO2SAnO3SAoQ7CQ!%0T'!%/|0O8O8SAp!s93!#x+di4W4__x8!s4$Wi4X4__x9!s4$Xi4Y5__x!1\^$4Yi4Z!s5$1!s5$Zi4[!s5$!#aU$[p!#xu9i4\4__p5!sL$\i4]4__p6!s4$]i4^4__p!%1]$^i4_4__p!tY%_i4`4__p!tY%`!#GQb!#Qo,!#Be$qf!$aM'SAr!%2A/=O2SAsQ2?f=!#I-/SAtQ!%25036!%25$>qf>O2SAu!#aR'!$cd$!1SU%f4Q4T!$M2&!%2#,4O2fAO2O2SAv!s}%f>!%1y1AwQAw!ti,?O2SAxfEO2SAy!t'&:Q2NO2Q5K!t%+!#|`&!sT$zfH!%2O1!ux$O2fJ!%2E,fBO2SA{fL!s:&DfN!s0%AsfPO!&5b&@O2SA|!ty&B!ty3}Q!%3E$AO2SA~Q!3%F&f@!|O$SB0Q1jfA!|@$O!$fv&A!2at$!sL$!v=%!#M<0!s+GSB1!sYS!#~'P4W!s+$X!s+$Y!s+$Z!s+$[p!#~I9!sD$\!s+$]!s+$^!s+$_!s+$`!&7d15P!$h;$5;!$h;$B!v;$4U!2ck$B3Q4QQ2?fH!#VU$B4frfH!sU%!$#I?2sp!18;,p!&8\'1SfsfMfwfxp!06J%!+tB$7!$#['Cp+05Vp!'nk&`p+05dp!'4l%7Ip+07M!%6/%!#n>$!#pN~!#pNO2`i4a2r!sz%ai4b2q!s2%bpB213!sb$3!sb$3!sb$3!sb$3Ai4c2r!t^%ci4d2q!s2%d!sD$B!s+$C!s+$!u`%E!s+$Fi4e2r!uB%ei4f2q!s2%f!sD$G!s+$H!s+$I!s+$J!s+$K!sJ$M!s+$!%8@A!sJ$!s2$!%84B!sJ$!sD$!%8$l!}w+!$c]%<JO2SB5!~'$!s<,;}O2SB6!#;N$B7!~7'QB6!#:y$B8!s4$5!~<+!#sK3N!#sK0OQ=;!$d80GQ2NQ37p!-e_$!$&@~!$&@y!23-06_O!$NM~!$NM~!1ky?!wG~!wGdap!w1~!w1~!w19?<Q?>Q??Q!%/e>!$c<~!$c<h!#I^9L!#ZvIKQ7CQ!%$%,!$+\D2=Q8?!#<D%9Q2=Q7!$~\1!$+P-4[O!$Y+~!$Y+~!$Y+1!$s;~!$s;~!$s;w!1|c'SB:!sVA86Q7YQ7K!#NN'!$rzQ36O2SB;O2SB<Q2?QB;Q8?!#F^%!z#+!$rz~!$rz~!$rzSJO!$rzWO!$_a3:!$_a0RQ=9g03bPp!&s%<!3RJ<!3S2$O=Q!3N;,GQ<PO2SB=!%1c$!#HZ$!$<u$O2!|ZU!%?m~!%?mCNO2SB!2ua%B?!#OQ$QB>!%?m:!un$@!sU&A!#t^1BB!%NH;!s%%!%?m[o!%t@/!s2:!%?j1BC!%?jZ!#[?NPO2O3SB!&dv0!siA!#kx%!2_,'B!#guE!%>%[?KQ?HO7SBF!#^-_!uW%!#]WI!#]>$!24'+7!#\yV!&W?+!s%$!#V&'0!w:$f1!#Uw'1!%<v$BGf0O2SBHO2Q8!%e=,BI!#Wi+4O2SBJf5O2SBK!sy,3!sy$!#Y}$!#Kl$L!t++4!#Kk%M!sO%36!#W$=!#V/52B!%>#'S!#Tj%N!s3$!#4;%GfPp+04O!|j%7p!#?5~!#?5~TpB212`!s+$!#O~4FO2SBO!w+%!#Oh&!#O]%O!vq+!#8$3R!#8$0UQ=8!$SD-37Q2[p+042!s'+0!$SF%+04!2]'+p+043!$SH~!$SH~!$SH1+04Q!$SI~!$SI~!$SI&!/QF$!&;5,7jO2SBPO2SBQ!$S`$!sI$BQ!$pD-!s:$O2SBR!|]&2QBQO2SBS!#bd$!s>-!&Ib/nO2SB!~~$UO2SBV!$T-$BRQBS!s+$VQ>5!s/$R!$T-%BR!$T-D!z3+!$T0%!tj%QBQQBUQ!&;[^!&:n'><QBPQBT!&:c_!&:2-7jQ4nQ!&:,M>?Q2[Q4n!%,3&nO2O<OBOB!$V_~!$V_D!xJ$BTO2!%\:+!s4$!%\:$BU!#7A0!%\+/BT!%\+2!%\%/!sb0!sC$!#R7~!#R77!#Kz9!%+uH!2<M&SBWO7SB!&3'+BX!$X7GIQ!%+c-^!#;+/!#KT$+04S!#:G$!%+\~!%+\~!%+\]@=!#:H$1Q2[!$W{>T!$g:AU!#:t0WQ=7!/[P$!&Rx'!#;{%VO2Q?\O3O1!sj4W!sj1YQ=6!#:u~!#:uz!%b~Cn!#IG0Y!|O[F!|OH!$&''BZ!#H_,BZ!%\~O!#F2+Gf2Q2?f0f1!#t|$?f1f!|b2!#D\+!#DV$!#N,$;!%/9&2!%/E+!s<,p+06hO!|S$!#>B~!#>B~?!{I'XO2!s1'C!#D17Y!{O1`Q=5Q8MQ4!&0$$SB[!$TQ+48!$TQ/!sI+\!$Q1$!s6+]!$Q4,B^Q8A!sA,_!$TQ/B!3Ro%B]!#}z0B`Q8T!s[,a!$TQ/!s[%=!s[$!$P\-BbQ8W!s[,c!$T%+B\!$PG-BdQ8Z!sN,e!sN-]Q48!sN,fQB\!s=&1CQ@@Q@CQ@DQ@EQ@FQ@GQ@HQ@IQ@JQ!$^q[@LQ@OQ@PQ@QQ@RQ@SQ@TQ@UQ@VQ!$\71@XQ@[Q@\Q@]Q@^Q@_Q@`Q@aQ@bQ!$YU1@dQ@gQ@hQ@iQ@jQ@kQ@lQ@mQ@nQ!$Vs1@pQ@rQ@sQ@vQ@wQ@zQ@{Q@}Q@~QA1Q!$Rs$!$R^-A4Q!$QzIA6Q!$Q>'A8QA9QA:QA;QA<QA=QA>Q!$O+OA@QAAQABQ!$N'?!$,dS!$Lo1!$Mp'!$Ld+FO3SBg!$M70eO2SBh!$NC2>O!$M7+J!$N5,!$Lz&Bi!t=&!s/+!$N72dO2SBj!s~'O!2Bx%!sd&k!sd'!s/>!t0/!$N+0!s$'SBl!#8L'!$JuD!$IlD!s=:!&MRD>ZQAUO7O8SBm!t3[!$JWOA`Q;BO3SBn!$JO1SBo!tOD!$JROAY!t^J?iO3SBpQ!$J7/Bq!$J7<A!#EyA!sr&!%sZ'Br!%v/F!uTR^!uTG!$En$8uQ8tO3SBs!s-&t!ub2u!$Ls_Bs!so+vQA_!ubG!$LU~iQ!$FK]A]Q!$E[]BvQ!$DkG!tJ:!$Hp;GO!'Rb\!$H@<H!s|^>!tz<I!s|G!$G8D!$F?D!$Eja!$ET-!|5+;AO3SBw!#ie&]O2SBxO3SBy!#g1'!ul9JO6!$E74!s$'SBz!$E7l!s+$W!s+$X!s+$Y!s+$Zp!$Dd?!sD$\!s+$]!s+$^!s+$_!s+$`i4g5__p!$Eo%gi4h!s5$!$Eo$hi4i!s5$!#OL$ii4j!s5$3!s5$j!#>Fn!$Dg'Asf?!#D|+{!$DU/;!'PA$!$DK+SB|!$DN%A!#i=%;!%[&$B}!&N#$B~O2Q1GfBQ2=QB}!$%$$C0!#tn$!s_$D!#f@%1Vf5f6O2SC1f6!$E84QC1O2fEO!&P1+?Q2>O3SC2!#kI+C3QC3!#kL+@O2SC4fI!$D,%zfK!$Dm1:!$Dm%M!sH&{fO!$Dc'Q!s0+SO2QA|QA}Q!$D9'B0!u%&A!'E>$<]!sn$XO!$CxS!s+;SC5!sG>!$Cx~!$CxA!s+$g!s+$h!s+$i!s+$j!#Pe$!%oH$<^O2SC6Q1jf!&UJ'!$DU1B!$<L&!-}5'C7!y4&8!#M-%5GO2SC!$/D$W!%g[,SC:!%i+$frQ2RO2Q!$DvK1S!$Du72sp!$Dv,2jp!1KJ%!$D{2!$DvHYp!#S8~!#S8S!#p:$4a!s+$!$DjA!sJ$c!s+$!$D^A!sJ$e!s+$!$DR~!$DR~!$DRB[O2SC;!$OW$C<!$DU,zO2SC=!#:A$C>!$DU'C=!{^&?!s4$;!#5W$C@!#Vn7`!#Vn0aQ=4QB[QB^QB_QB`QBaQBbQBcQBdQBeQ!#T4~!#T4~!#T4~!#T4~!#T4aQ!#<`F!#R`8jO2!#T03D!#S]+F!#Sz2BhO3SCAQ!$yn2CB!t/&!s/+!#U:+!$zx&!$|I'>O!s/&CAQ>LO3SCC!sr0D!sr'D!srEAEQ!sd2E!sd'E!ta3CB!#TT:!#TQo!$w?D!#R_saQ!#Q|>!#O@E!$mT'Q!#QyH!$u6~!$u6+!$tT,!$f@+SCF!#H2~!#H2d!#GBeAtQ!#Fi&QAqQ!#FU%!#@%$f;O2Q!#FR/!#G3&5!$d[85O2f!2oU$!#F/'C4fFO2Q!$a5~!$a5~!$a5+B2Q!$`u$!$`kp!#Bs$>!#Bs[!$`k~!$`kW!s2$!#Bs~!#Bs~!#Bs~!#Bs6C<!$74-!#B19a!#B10bQ=3!$_c,!zB-uQ48p+02>!$6`~!$6`|6Q!&kD$w!&/?/6O!%Z^~!%Z^~!$U,~!$U,~!&kFe?i!#]r'!&kF@u!&kF~!&kF~!&kF$!$a5`!$Q,~!$Q,7?BQ!&hzV!&gr~!&gr6!&=@$!#mb+CG!#EH<!&gLCjQ!&gLR!$OPD!&eDKj!$d-1O!&e1v?n!&e#3n!&e#+?PQ!&d_-uO2SCH!&d_Z?TQC:Q4sp+04T!#7M-2Cp!&dK~!&dK~!&dK%!s+$!$::,!&d#&!$ep~!$ep~!$epw!$Yr';BO3SC!#z+'CJ!sdACIQ7YQ?!%5N+!$e~Q47O2SCKO2SCLQ2?QCKQ?nO!$e~'Q!&Qa~!&Qa~!$eyS[!$eyXb!$ey32!$ey0cQ=1g03ccSCM!+Z3B!-p?'!/<m/Z!/<m%X!'wA'9sQ9t!s7-!$JB'!&9p+CNQ!/<h3Q9x!s[$>Q7!'x5+!sY&!'bD&!sg,O!/<g>!#BC~!#BC~!#BCIy!#BCBCN!#B;~!#B;~!$J:$!yY'!'~&&!'s1%!x{'1qO2SCP!yY:!yP2COQ;aQ1q!yY'!sb$Q!yT~!yT~!yTa?yQ7Y!&D3&!u}$R!y_DP!y_~!y_~!y_'O@SCSg03e:SCTQ!/B\%Xg03fAp!5@M?CUQ9~O4SCV!s\'!ym&!s?+WO2SCX!$sz~!$sziB?Q!$r}9!#a}\!$A[:?u!3[''kO2SCY!#j6&!s/~!s/I!#k\8!#kl;!%gC<:!s<0ANf:!$uj,5!$uj/!$vO6AL!sW0:!%hj$!s9-SCZ!%hmA:Q;0O4f4!$w2/!sO9AO!t'3[O4!+e=E!$wE[!+e,+tO3SC\!s-&]!$wKSC\!#Db,!#o0n@0Q!%e?>!%dj<=O6SC^!$AtuQ!#GjA]!#Rt/!#q;_!vt+SC_!$H;$!uCD!';B]bO2!%[R2C`!#T4d!#Uh:KQAYO7SCa!sg[{QA[O!$?lZC_Q!%fV];8Q!%e^];:!$E>_e!$E>G!$A^~!$A^I!#3j%F!$AJ&^O2SCbO3SCc!%%[S!sr+BxO3SCd!#[o+8!s$=!#x]z!#xQUB014g!#=[_!$2>'1V!4wO$SCef2!%'h+BGQCe!#xS,;!#\<%2!%'}$Cf!#xV32O2f<!sX->!t/,2f4O2SCgf4!$@Y6gO2f?O!$@Y+<!%\n1ChQCh!$Bk%CO2SC!%a%&!%^M&<!$AB$!$@[/7f9O2O2f!5?V%Ax!$A/&!$AC$>O2SCj!$A9&Aqf!5:c'!sA%k!tZ&@!tZ3lQ!%^J$?O2SCm!ve0>!+\d$Cn!zZ$Q1jf?!%^R0?!%^R&QCn!$A[%!$AYl!#`a>!#|5R!$A>Z!#|/5NQC8QC9!#|5%!%:2-SO!&5f%Co!s5$!#|F>!#|A9!$@;$Pp!4]K&Zp+04Np!%1P'p!&^q%4op!&^v9e!#|@%RpB!%1y~!%1y~!%1y$i4k1!sa%k!#y]&?!#y]/>!#y]7c!#[j0gQ=0!%1c-!,24&Q:qfI!+N|&qQ1!+N|'q!+N|4q!$lh$:q!&vQ'!s1$!$==NZQ=^Q=_Q=bQ=cQ=gQ=hQ=jQ=kQ=mQ!+G&$!+FmR=pQ=rQ=sQ=tQ=uQ=vQ=wQ=xQ=yQ!+D>4=~Q>3Q!+=<s!&Y,,!#7MA!+9J,!+6jD!+4mD!&0Z~!&0Z,>]QAlO3SCp!$e%2Cq!sn+!'~DfpB!'~<W>mQ>o!%rH15NO2Q!'}C,!'ztrQ!'yn~!'yn&!s4$!$/#~!$/#i!'1[O!&\zGf!%'}Ag!#560iQ<~!$JN~!$JN~!$JN=!&OQ-U!#<E'r!&OQ5VO2SCsQ!&OQ-Cs!&NM%Q2Q!s3,!$]j'CtQ8A!s>'SCu!&OQ;WO2SC!++p$SCw!#B,$Cw!su&!ss'xQ8TQ!sL+y!&OQ;XO2SCz!sM&{!#:d$C{!$}s0C|Q8WQ!sL+}!&OQ8YO2SC~!&Nl$!$~0,D0Q8ZQ!s?&SD1!&OQ8ZO2SD!4,U%D!v2,D3Q23Q!s?&SD4!s]3[!wJ'D!5|$$!${q~!${q~!${q>!$y/q!$xDD!#9:,!#:c:!$w=R!+A}>A[Q!+@~1!$j[~!$j[f!s+$g!s+$h!s+$i!s+$!$j7r!$i|18!%T&$D6Q!&/L3!$Io&8!#PB$D7!$-1,BQ2=QD7!$-1+!$f`~!$f`|!$fU$l!$fU9!&++$4!%V@$D8!#Ly%?U!&+#%k!$f/'k!$J:$4!$f/[lfMfpfqp!3Il&;!#Ld'0p+051p!/0^&Pp+05Yp+05]p+05mp+07Bp+07F!$f/~!$f/c!$e]~!$e]~!$e]reO2SD9!$e]$D:Q!$eG&!$e<$D!+Bn%D;!#OR7i!#AB0jQ<}!#AB~!#AB~!#AB=CrQCtQCuQCxQCyQC|QC}QD0QD1QD3Q!#=B$!#=,~!#=,pQ!#7;F!#w7:!$dN2J!sV$QQ1`O1O2!$d[$D<!+cz1D=!sv&!s/+!t#,!$c\&!%:_'D<!$eA'!sd&>!sd'>!&`/;!$cK~!$cK+!#R0aAm!&[N:!$`n&!$`l~!$`l~!$`lF!#=w'BL!#=m-AvQ!&EN$Ay!#eY1>!#eA+!#eY'=f:O2O2!#eO'D!#eE&C4!%#J&!#ec$<O2SD?fO!#eY'?!#g2'A!#eV0!#eS%@!#h3$!#e+&!&9o%f@!#eE0@!&Dq'?!&Dq[!s+P!$bY~!$bYSD8!$bY+!#?EH!$bY=!#?E1!#?@X!#c0$!#?@~!#?@~!#?@~!#?@~!#?@@D:!#gK-!#>w9j!#>w0kQ<|!+#y5:5!+#y~!+#y~!+#y~!+#y2AlO3SD!+rs'DA!sdAD@!+#n`!#NZ$BO2SDCQ2?QDB!+#n~!+#n~!+#nfeO!$LwWk!$Lw2<{!$Lw0lQ<z!#pE/!-&O%Q:5fM!#pE&5!wc$!#p2$5!+#]~!+#]~!+#]dD@Q8rQD!0aCB!{6-!vQ$DBQDBO3!zu~!zu~!zu5Q!'C'$!#ux'5!'Pa+:tQ2?!sC'SDD!#A`$!s<+>1O2SDE!%{W$:tQDD!s+$EQ>5Q:tQ:t!%{W%:t!'l|D!z`$!#w^&5!+##~!+##~!+##~!+##J!+LQ$!'~f+DFO7SDG!#K2+!#90VXQ7C!|8,SDH!#8zF!+v</!#8|G!+#8$?O!+#-$DIO2SDJ!#lR+1jf1!#9>%KO2SDLQ2?QDK!#lG/!}M/p+05LO!|z$!%ya~!%ya~!%yaX?!6L8$!#tbCd!#tbAl!#9e0pQ<y!#9S/!0j0/!#I6++01]!+:M&!sC'!#6='!s8'!'~~~!'~~~!'~~1!uE'!#8Q~!#8Q~!#8Q&!wo+!+8|'!s7,!+8|&lQ2?!sO1SD!#SE%!sB2!#8i$N!+8|%lQDM!s+$NQ>5Q4lQ4l!+8|&l!#8iD!yv4!&2o&!w@'!'~d~!'~d~!'~dAQ!#X^1!#^A1!#_0-4nO2SDOQ:|!%E$'8d!,E$$DPO!-;?H!$Sy/!$UI'o!$Ub15!sU85Q:~!$V50SDQ!$UU,!sN,!sd:}!$Vs2O4SDR!#;hY?{!$RZ:7O6SDSO7SDT!#`CC!$LO;;6O7SDU!sgZ!+=VK!,>9$?zQ8=O3!'7b$!#=k,VO!%h5];9O7SD!$6jC!'~s,!'|a-!#bL\!$59J!#`^/3O2f5O2SDX!#`5+!s6$Yf7O2SDZQ!'j3%!$IK&Zf5!&>k$2!#?,%[!#4Q$DYf:O2SD\Q@9!s6%!'|U%!'|4H!#_9A!%#R34V!'{k;!&N9&!#;x-!'{W8O=p!#@K~!#@K~!#@K[@:!#dk$!#@KBo!#@KAp!#@K0rQ<xQ!$xlef!$xg,!'_&%2>!12|$D]!$x]BfQ9uQ9y!$xC~!$xC~!$xCd9{!#StAQD]!$xC~!$xC~!$xC0f!$x>'9u!$tV$D^!y5:!y+&!$x/%!$w|~!$w|~!$w|`!1<H$!$wqDD^!y5~!y5~!y5'SD_O@SD`QCTQ!$w<+f!$w7'DaO2SDb!$w7~!$w7~!$w7}fO3SDc!#}u'd!#}u&!s/=!sn+!&:1+HQ?u!#~b,e!sY'!s/a!u#,!$$v'HQDc!t7-f!sY'!s/8!$w||!-]&-!$w|2!$wH/:~f3Q!$vU|!&56%!&n1'Dg!#]\AjQ!&4u-O!$v<t!%G|>!ti@;!5TO1!$vKy!&8P>Bv!$uLI!$tVf!$t7[A]!$t7^Bv!$t7^7[!$t7^Ac!$t7^>a!$t7~!$t7t!&yB':FO2O3SDh!}2$y!$t4G!si%BwQCb!#Q[$CI!$t1~!$t1~!$t1h1f2O2SDi!s,%jf0O2SDkQ!%QM$DiO!$t741Q4uO!%md41!$t4<3f4O2SDl!$t47Dl!$t4'!$sv$!$sl3=!$sl58f9O2SDm!$5T+>n!&5x'x!$se'xfMO2QCkQClQ!$s;,f>!yS$!tm&?!$sE$D!$ry&!u/&D!$sU+>Q47O!$s;~!$s;~!$s;V2=Q4v!'Wg$4sQ!$s-'!$M1O!#VH'!$s-$B!$s-~!$s-~!$s-i!s2$k!$Jv3>O2SDo!zM$SDp!$Jv2o!%SR$Dq!$2}7r!#V10sQ<w!#V1c!%Ag%!#V6+!s7+O!%ID/!#V@$r!%IDK!#VJ~!#VJ~!#VJf!%I9$!#VJEr!#VJ~!#VJ~!#VJ%!#P;$sQCTQCWQ!#P&$t!#P&~!#P&~!'<:A!';5[BE!#JjF!%BU'!#BxD!#G:D!':'a!#B@$!%7NO!#B53!#AwP!':'4BH!#?z$!&r|%BIQ!'9H0:FO2Q!'9>&!'94&!#=L?!#<b52Bf0Q!'9#,!#:a0!'9+~!'9+~!'9+7!#:%'Dp!$E_/!#9`8s!#9`0!-Wm'!$&=-!1c-$;YQ;Yp+01Y!$&1%;Y!x3$NQ1CQ>~!,%}~!,%}~!,%}2!,t$%!,&$$SDu!$&-~!$&-~!$&-&;Y!$&$'!s1$!,%w/;YO2SDvQ2?!sN'SDw!#tT%!s<'!$%y$x!$%y$DvQDw!s+$xQ>5!s/$v!$%y%Dv!$%yD!yZ$!$%m%;Y!$;d~!$;d~!$;do?!$wL+!,9gO?f!+LE%DyO2Q!,9J3!{-+<O!1u`$6f!$97~!$97~!$97_q!#8y$!#wjBu!#wjAvO4eg03gTSDz!#6&$O2O6!s$]g03h5SD{!t3/!-hM%4Q=DO3O4SD|eQD|g03i<!tA$!t`']Q?0O3!sU'v!s/'!-hz&!-i?+!-ij'!-jM&!-lw+!-k&'!-kW&!-kt+!-lG'c!s\4!-mg'!-n<&!-nY+Y!s/'!-pN'!-q5'R!sn4!-rU'!-s&&!-t:&Q!-tm'!sS,!-uj';!sA4!-wt%Q<4!#:U&!#i1B!s$?SD}f0O4Q!w\+]Q?0QD}O4SD~eQD~g03jJSE!68<$=!/N}%`!:+]&RQ1SO3O2SE1Q!:Vu$G!sO9_!sO+2Q1gO3SE!sR64@O2SE4Q1pO3SE5!sG6!sh$6!:/k$E7!t<<y!t<+8Q1~O3SE9!ss6=O2SE:Q29O3SE;!ss;2:!ss+<Q1U!-1|%!0f3$3SE=Q69O2SE>O2SE?O2SE!u;$AO2SEBO2p+06SQE0QE3QEBp+06R!s4$5QEAp+06Q!s4$7QE@p+06P!s4$9QE?p+06O!s4$;QE>p+06N!s4$=Q69p+06MQ1S!$6i$!s$'!u6,E1Q1UQ!-4c'`!-4ce]!-4c-ZQ!-4c-]!-4c84Q!-4c-]!-4cC!6{#$!-4`OECQ;zO!/WJ1E2!us&ECQ<2!sD44!sD,!/$i+nO1O2SED!sT46!sr-0!sD48!sD-9!sD4:!t80<:!-y>$EE!sO4<!sm-X!sD&69!#Ia$!s$'SEFeQEFeg03jeQE!vr$`Q3h!21Y$g03kmSEGO2SEH!27:%EGQ1RQ;zO!wO$!s=0_Q<2!s=6iQED!s=6qQ<0!s=6yQ<9!s=522QEE!s=6:Q<XO4Q3lQEH!xM3SEIO3SEJeQEJQE0Q1G!%-V$p,!8}P5!s%~!s%Q!7QYHSEKO1SEL!sPE!s$?SEMO1SENO2SE!&ub%1GQ;MQ2?Q1[Q!s?%PO2SEQ!sB&5D!v_$!~7&9uO2SERO2SES!sG&!,[g1!si%TO2SEU!sH&!'D},6!-]J$EVQ2?!s8,Q1QQ!uU%WO2SEXO2SEY!sc/p+06[O2SEZ!%40$6[Q!sQ%!s;$\!t61@!t6-]!t6$!s8'!s[&^O2SE!9%R&!,/?+!y73!6Fe4!s%~!s%:d!xAE!s$cSE`O2SEaO2SEb!w;245O2SEc!']h%5!wn$LO1SEdO2SEeO2SEf!wC1C!wC-g!wC$C!wC1hO2SEi!yR'!$P=0!yR%jO2SE!9+L0!#8&'^!u$%lO2SEmQ2?QEl!w~&E!1|t$EnO2SEoO2SEp!#<>%qO2SErO2SEsO2SEtO2SE!{,$vO2SEwO2SExO2SEyO2SEzO2QE0Q4QQEO!#T8~!#T8|!&V>&!-B\'M!&V9~!&V9~!&V9~!&V9~!#`1%!$fil8QDFO7SE{!#c4+!#}b?=!&50+!|a%|!$0~&E}!#bPF!/Mb0DIO2SE~!'_v$!sv$F!#ac3!/MK$Q!z1~!z1~!z12O4QE0QEQQEzQE0Q;MQEPf4!zG~!zG~!zGZ!/TdJ;FQ7YQ!yu+!yrP;QQ2?Q;R!yi$!yf9!/T3+Q!yg~!yg~!yg0SQEyQE0Q5DQER!#9R~!#9R~?8f0Q5F!#{t'+051!#9V~!#9V~!#9V~!#9V~!#9Vu!#9FC!,d]&5EO2SF1!#w&5!#:0D!#~#'!#9zT2=f0!tJ$O!'i7$Q9u!#3;95D!zZ~!zZ~!zZ6!#3>%UQExQE0Q4sQET!#Ej~!#Ej~!#Ej$!&u&09!#3?~!#3?~!#3?~!#3?~!#3?u?kO7SF2!~e+!#E7V?oO2SF3Q!#E,:s!yL~!yL~!yL7!~1&YQEw!s/$VQEX!~1~!~1~!~1&!#Ze&7=O!,|p%7=!&cj$!s<'p+06k!~H~!~H~!~H~!~H~!~H&!$K{>!,~-<6Q8oO4f1Q!096F!${D[;:Q!06i];=!/32G!03Xa!,y2$!7/z'!tz[>!#APF!,zm'!#B/P!#U9%W!09G+F4!$Scn2!,zjUGQDYf6O2SF5!s3&8O2SF6QD\Q!%^J$4!#CJ$6!,z7&f>Q2?f5f7!#Cd&6!uI$!$OHn2!,yz8!+-f-!#4d$!$Nv'!$}D+!$NP/!#57&p,1G!#59/59p+05=p+05Mp+06bp+06j!#5R$@p!#:N~!#:N~!#:N&\QEv!s/$ZQE[!#:N~!#:N~!#:N%p+07:!8Sw$+07:p+06h!#E_~!#E_~!#E_~!#E_~!#E_u!7@A/F4!#E\HSF7!#Pt/?f0!7>h&!#ct$W!#Pt6SF8!#3C&!$@9$!y`~!y`~!y`4!~K&_QEu!s/$]QE^!#A3~!#A3~!#A3=!#A60!->ZD!-=KD!-=+D!-<eD!-<'f!-:;,7[!$k+t!#>MVCQ@4Q@6Q@7Q@8!%;x%!-9-%f!0zM$;H!#>$n4!-9&p!#>%'!#>7'!$e&&!#>-6kO!}&$!~\~!~\~p+06K!~a&bQEtQE0Q6oQEa!#>-~!#>-{!,3O1b!$HL~!$HL~2!'Ar~!'Ar~!'ArA!#=u9L!#LmU`!#Lm'!$N~FB9!#=q%`!%`y5Gp!,xi$p!#=Z~!#=Z~!#=Z&fQEs!s/$cQEe!#I#~!#I#~?8f0Q?Tp+04!s'$Q!#Hu~!#Hu~!#Hu~!#Hu~!#HuuBW!#X1Wd!~BLp!#h,38H!#IE'd!#s;9!$:N'TO2!z,~!z,~!z,3!~f&iQEr!s/$gQEh!#h7~!#h7~!#h7'C!#h7'BO2!s5,p+06i!~z~!~z~!~z~!~z~!w_$F7Q!#Rf+!wS,!w_~!w_~!w_:!|T&kQEqQE0Q4lQEj!#|p~!#|p~!#|p$q!%ac-5=!#qN~!#qN~!#qN~!#qN~!#qN>!%Oj1!%qO$DOQ8gO3Q!%q6>!%oHD!%nfD!#r%\9Q!%m\a!#r%PE}!#W}f!#WqRDXQDZQ1Gf9Q!%lv,;O2Q!-jD&EN!%lkr!#W]/l!%ltP!#WI7O!vC%!#70~!#70~E0QEpQ69!s/$mQEo!#@^~!#@^~!#@^'!$xs&=O1O1SF9!&vU$F9p+06g!$53~!$53~!$53~!$53~!$53vl!#L[Wn!#L[]Dy!#L['n!#L[>QF9!z%~!z%~!z%3O4!$t-3!$t81!$a;%g03m5SF:!$t:%a!$t:e^!$t:-!s^&!$gT,!$t:55Q!$t:-^!$t::El!$t-PF;Q;xO2SF!16K%F<QE!&a/$!$d4-F:QF;Q;yO2SF=!sO&=!sO=<<O2SF>!sO&!%z:$!sO9=O2SF!-gT%F?!sx>@O2SF@!sO&@!$-8$!sO8AO2SF!9S#%FA!sO>BO2SF!-f$%FB!sO>EO2SFC!sO&!#al%!sO8SO2SFD!sO&D!#Vy$!sO8mO2SFE!sO&E!tI>nO2SFF!sO&F!v=>tO2SF!<Lx%FG!~g%2!$w$3!s$,SFHeQFHeg03n9QF;Q!$w,$5QQ1CO2SFIQ3k!%Ol%;xQENO4SFJQ3hQ!s@0y!s@&K!s@3<<Q9uO4SFL!s@4=!sZ&M!s@4!xD$4SFN!s@4A!s@&O!s@4B!s@&P!s@4EQE`O4SFQ!s@4SQEdO4SFR!s@4m!st&S!s@4n!u+&T!s@4tQEnO4SFUQ3lQFIO1SFV!}1;SFWO2SFXeQFXQ1SQ69eQ69eg03oB!#3c%b!#3ce_!#3c-\Q!#3c-_!#3c86Q!#3c-_!%$wC_O!%$wRQFVO2SFYeQFYQE0g040KSF!95F%6a!ut&c!utf`!ut/]!ut0`!ut97!ut0`!utD`!utTSF[Q3kg041SSF\Q4CQ<_Q4IO4SF]O4SF^Q1GQ!v+-!sU$Q!sP&I!1-T%<KO3SF!s^'!{C$a!s^B:!s^,b!s^&cO4SFd!s^?M!sP&eO4SFf!sP?L!sP&gO4SFh!sP?Q!sP&iO4SFj!sP?\!sP&kO4SFl!sP?h!sP&mO4SFn!sP?q!sP&oO4SFp!vRA;}Q1|Q<]O3SFqQ7OO4SFrO4SFs!s^BzQ<]Q1nO3SFt!s^&uO4SFv!$x[$FwO2SFxO2SFyO2SFzO2SF{O2SF|O2SF}O2SF~O2SG0!$xV$!#8,$!+td%]O2SG1O2SG!%b%$6!#If$!#x+~!#x+~!#x+S;G!#G3IXQ7CQ!'gj'SG3!#G-BSG!'D`$!w4%Vf0!%mP$G5O2SG6!wL,;R!wL&7O2SG8!#GE-SG9f0!'8I$U!#xO~!#xO~212`SG:!#N<~!#N<~!#N<W!$sqJ!'o:$!1IIX!1I8';R!%t%$2!1I-ESO3SG!xQ$!#Mo~!#Mo~!#Ev+!%o}$F[!+z;$G<!|T&=O2SG!%yF&G<!v:,O2eg042YSG?QF[Q<_O2eQ4Cp-0Q:1!#6l%F]O3g043^SG@!#75-9|!sG-SGAO4Q!sl%GAO2n01!9]f$20101eQF^eQE0QFaQG0!#6n+!14^$!td$:l!'/3$!#6h~!#6h~!#bp8!|53!&70<!-p''nf4Q:~O!-p?4!sP-o!+/-0!-#-1GB!#XXC!s=:!#8;D>_!$XuJ!srE!1Uh/!<w>&O3SGC!t24[O8SGDO8!#i4YAaQ?LO!&2<]DS!#jX_!,B,->k!#j2$SGE!#j7X!&XdF!~l'f!482$SGF!1v&$8J!#5d$SG!:/S%QBKQ1GQBJf7!#RI$BJf9!}K%!sg%4!&,F%!#jE4SGH!#jND!&X57!$Yo=:lf<p+05;p!420&OO!#7B~!#7B~12`g044bSGIQ1v!#>'~!#>'~!#>'W!%9xJ?W!#>'\E~Q2=QGF!#={=!%9^'OO3SGJp!#=z~!#=z~!$A0$!#=|4<1O2SGK!&7y&!#=v%K!#<8+O2e!#='%F!#=q7`O3Q!#=l:`O3SGL!#=l+L!#=l5a!#=l$dQF~!#=l+28!tZ+27!#=l~!#=l~!#=l'Q!#=`R2Q?E!14M3!s2+!#=1|!'z$'?^!-z_,!}<&!#<']>aQ7F!#:_3!#:XJ!&#o-!#:4-|O2SGMO2SGNQ!#:''1GQ8Jf3!#9v-2!#9v8!#9g/!~K%V!$T}$7fM!~P%!}c$!#w=~!#w=}GIQ1}!#9$~!#9$~!#9$~Q?_!#9$cM!#9$9Q!#8p~!#8p~!#8p>:O2SGO!#8p1O!#8p7b!#8p6c!#8p=cO3SGP!#8p+P!#8p5d!#8p$fQF}QE0Q:tQ2=Q:e!#8`~!#8`~!#8`&!&#gU!0vH+DH!zuP?7QDL!#@o8V!#@o/!su%!$,_~!$,_~!$,_~!$,_~!$,_T!%Z>K!'SA'n!&Xz$!#5M^!:B:$H!#^S;!#5T~!#5T~!#5T$!#^B7}O2SGR!'dI/QGR!u{,!#5R+<M!#5R6e!#5R=eO3SGS!#5R+S!#5R5f!#5R$hQF|!#mz/!/kv%6O2SGT!'tg$GU!tp,T!#GZ~!#GZy5w!uI'!u]&37O2SGV!2Mw+GT!#CK0!#^{D!#HDQ!s<&o!'8-%O4f5Q!'8d%!#HL~!#HL/;?Q85!#HLoAa!#\k^AcQ!2MRF!'7BO!#]W&O!'7B~!'7B&89!#J<+F5Q!%8m$@9!#J>+5!#]6;!#JP>!'6NI!#]?<p,1GQGTf3p!&^p&@p!'lx%6e!'6D~!'6D~!'6D&!#KG$37!#{8~!#{8~!#{8T!9mEJ86Q!9m+R!9lo$88!#<e3!$zS+`O2SGWpB!#KB~!#KB~!#KB:JO2SGX!#KB1X!#KB6<L!#<n6g!#<n=gO3SGY!#<n+Y!#<n5h!#<n$jQF{QE0QGVQ2=QB=!$'T~!$'T~{Q87Q!9z%,6d!%${~!%${~!%${~!%${~!%${X!#3cJ!-vR%!#3cT1jf1!-n&$!#3j2Q!#3]~!#3]~!#IK;<FO2SGZ!-pS%!#3[&Z!uu,!#3[,Q!#3[6i!#3[=iO3SG[!#3[+[!#3[5j!#3[$lQFz!#IK+4:!tZ+49!#I5?5wQ!=T,%!sa'8O2SG!:z|,49!#GO2!$%2~!$%2lQ!#I+U!,0O'nf3Q8oO4!/${1!#I1~!#I1'Bn!#H~p?H!#~k^!$$7/!#H:&!#H6P!#H&'!w^2!#js,!&k_$!#k@/?Qf4O2!,Wd%!sN%3!#H'>!#Gw5!#Gk&!'W5'!%kV',1SQ49fL!#GU'P!,W]~!,W]~!,W]&!#GK$!/MU~!/MU|!#]P[!%qw,!$<s@I!#]E\F3!#:r'47O2SG]!#}x=!%rQ0;O3SG!+7M$!#Go~!#Go~!#Go7[O2SG_!#Go1_!#Go7\!#;:6k!#;:=kO3SG`!#;:+`!#;:5l!#;:$nQFy!$<k,q!tZ+:p!$<k~!$<k~!$<kN!$;^~Cp!#9z?!$8:~DL!#8U+!$79wpf?!$79~!$79~!$795QGIQ:5!#nn~!#nn~!#nn~QD@!#ncb!+0'%!#8:4!#}2~!#}2~!#}2?eO2SGa!#7}1a!#7}7h!#7}6m!#7}=mO3SGb!#7}+b!#7}5n!#7}$pQFxQE0QG\!#L1&!}~':FO2!#}@~!#}@~!#}@g!#7`FI!{UW?!;TM&G]!#@i:w!#@i2pB!#}t~!#}t~!#}t~!#}t~!#}tW!#GJJ!'='$!#GJc!}Z+!#636!#G2~!#G2~!#[D;>O2SGc!#Qu&!#61%c!u{,!#61,q!#616o!#61=oO3SGd!#61+d!#615p!#61$sQFwQ!&rW$!;c4$!4?>%<]!tV+!u4&!$n\$2SGeQ!;H/%468SGf!tQ+1~!'-r$7OO3SGg!$m>~!$m>~!$m>V!+I\g!1\H+Gh!$/uIBx!$/u2!#eCG!+IQ$GN!}1+!x\-!#r73!$6T%!#kg~!#kg~12`QE0QGeQGg!zO~!zO}!zL3!'UFP^Q7CQBx!#NR'!y19QGe!'UF~!'UF~2!$\K$78SGi!#49+}Q2h!#Cq~!#Cq~!#CqbGh!#<pHSGj!#CJ+GN!#<d4SGkQ!$B%~!$B%~!$B%~!$B%~!$B%~!$B%,?_Q7@O3SGl!#95/SGm!yRKn!#RM/1jQGM!/F8$GoQ2IO2SGp!yh7q!#R^~!#R^~!yh%9sg048GSGr!'h]+h!#CF%!6;~&!u{$s!'h]+GrQ4{Q2=g048a!'h_7!2rB'!#:?~!#:?~!#:?]!1Oi$!6O>CGs!#:?~!#:?~212`SGtO4SGuQ!6MZ'1}Q!6ME,1jQ1}Q=FO2SGvO2!6A{$ff1g049CSGw!s[-2Q1<f1O2SGxO2SGyQ2?QGxQGvO2SGz!#H|$!s<+!s~%!zP%{O2O2SG|Q>4QGyQGz!sM3!'XK-RO1SG}O2SG~O2Q>6QGyO1!'Xy@GxQGx!'Xy%!tj$H0QGvQG~!/i?81j!/i?D!sJ$Q1!2||61j!2||9H1!uB$}!-<]&}O2SH2Q=FQG}Q>@OBSH3O<O6f0O4QG|!#Kj~!#Kj~!#8r5!/^c\!$bEE!-0IH8uQ7YQGl!#KT'!#M,`=!tI0SH4!tLG!,%_,!#n%H!zO'!|q$?a!,z\$?!:dk$?a!|L%H!4>#+=!+-#$Q2?f2QBG!#MJ2pB113af0!}`&QO2SH6p,1SfO!#^7~!#^7~212`i4l3Hx!tk%l!}%%!6Z^&O8!%\g2Q!$V]$1|O2SH!0Nu+GR!#VU2!#VJ&Q!#VE-UQH7O1g049jSH8Q1VQ<]!<>E$1!#V\%!#Xl%!#XL/FqO4!#Xt4r!#Xt=rO3SH9!#Xt'H9!#Xt5s!#Xt$v!%kK%1GQ!%FH$:o!#Xk0!%Gi$2SH:!uG8G1O1SH;!#Xn,H<!#hZ~!#hZ~!#hZY!%G1-!sH:O!#34BG3!#FZF!-1U'!wX%=O3SH>!#Xt3!#c+OG6!-c{&f!=IT$!xg+!{S%1Vf2!%HO$H?!+6y0H?!tU&@!#YV2!#jG5!%B%$fUp+05S!/lW~!/lW~!#Yh&H:QH!#FO~!#FO~!#FO]BxQ7CQH!25%BQH:!-t-~!-t-~!#~z$!#Yc+G1Q2hQ!%NC~!%NC~!%NC~!#4A'Cd!#Su$HA!#Su0HB!#SuIHC!tx&!%NW'G!1W>%HD!#Su$HE!#Su5HFQ!%NO~!%NO~!y|%!#MH,G1!#MH1G1!#MH$H!#Bb$+03@f1Q!#MC'G1!#KM%H!#LT%HGO2SH!+H$%!s<+!so%!vi%JO2O2SHKQ>4QHHQHI!sM3G}O2SHL!#M%$HH!#M%HH0QHGQHL!#Lv_H1!tN$!,&a&G1O2SHM!#LE/N!#LE'HK!$9r~!$9r~!$9r4!s%+!&8;2O!4>YL!$N$/!3G,'}!2%3%!-Xw,?w!3E{1!+`3/!s?-!#N$vCd!~{$t!#N$HtQ7YQHA!#@`'SHO!$Ng\!',1]Ac!39=^>a!38`G!+ZPD!39&a;4!wBT!#EC%4!4B_$HP!wP-QO!&m`~1!-9[C!#[t%jQG5!#}J$HR!#Qi+1jQH!3[o%HS!#5G$TQ1GQ@5f8!#5r$@5f:!s0+!49c+7O2Q;!?Ij'Vf6f7O2SHU!s]$2?f8!t%$Uf!+V^P!#S9'pB!&nbP!$tHHH6!,{#+Op+05>p+05Bp+05Rp+06g!49Z0p!#;l~!#;ly!s2$!#TB>!%c7-1n!#T//!#Qf:=O1Q!#T&$1!+\:%!#T&?t!#T&6u!#T&=!|A$V!#T&+V!#T&5ve!&4V;g04:J!t$/!&+5$!t'$O2SHWQF]Q3hQHWQF`!s/'c!s/'e!s/'g!s/'i!s/'k!s/'m!s/'o!s/'r!s/'uQ3lQHW!%|1:SHXO4SHYeQHYQ;TQ3iQ3iQEGQ1!ti$Z!70b$H[QH[Q3iQ!s7$p-0f0!sM+p-0f1g04;SSH\!4]=&kQ1=Q5Q!,\{+!&#`$i!&#`ef!&#`-cQ!&#`-f!&#`8=Q!&#`-f!&#`Cf!&#`Sf1O2!3h%$f!3fD%m1si4n1kn200114I!<Hz$14m14ni4o1a!s?&o!s?'I14KpB014oSH]Q3k!w1%Q3k!w+%Q;zQ:jO4Q2hO4SH^!xM$[!sN6<1Q1fO4!,`}+SH_!sS=:!sS4`!sS<;zQ:^!tP+a!sN=}Q1u!sN+b!sN@n!sN+c!sN@|!sN+d!uC=J!uC4e!sS=FQ36O4Q2[O4SHf!uk?<]!tK+g!sv=[!tK4h!s{?!up-i!s{=e!s{4j!s{?2H!s{+k!vm?5N!sN+l!sN&!uQ?>Q47!sW+mQ3lQH[O1SHnO3SHoO3SHpO3SHqO3SHrO3SHsO3SHtO3SHuO3SHvO3SHwO3SHxO3SHyO3SHzO3SH{O3SH|O3SH}O3SH~g04<XSI!=6R%!/x%%!4%G%=Fp,3FRf!#Jq%=FO2SI1QGt!#oz~!#oz~!#ozW!#Dgg!#bW1:jO2SI2O3SI3!#E$G!sf%I3!#U|$I!sz$!#E$,!#o-O!-$m$1O2SI!4pz$=QDiQ!%}a$!tg%!4V4+I6!->=$Dj!#o,:!#At'!#A^%3SI7p!#Aa~!#Aa~`O:Q!#<@Cd!#<@ea!#<@-^Q!#<@-a!#<@88Q!#<@-a!#<@Ca!&<zTI8!&$[$I9!3OK-O2SI:eQ!s&';TQH[QH]QH_QH}Q!#3@'1jQ6Q!%H0$I;Q1jQ1VQ6]Q6QO2Q!/@d+I<Q:m!$-a'4{!#6f'1SI=p,4FRsd!#3u%I=O2SI>!$-p~!$-p~!$-pb!/A:D!$2q,!w#+!$/&~!$/&~212`SI?!41g$!=&=%I@!478,6!08I$IAO1SIB!s<%!sQ$!-[l%6!z$%2Q!sf-C!-[h,ID!41}$!sB'EQ6>!#qX+I!&Q|%IC!sE$!#5@&SIF!42,$!s\'!-[L$!tZ$2SIH!sg$!s7$!sg%=!sg$!-[E-II!428$!sg'JQIA!uI&6Q!-[1-IK!428$!sO'L!sO,I!u_$!sP,M!|w$CQICQ1C!4>K&6O2Q!v6'!4>2,6Q:lO!4>#'!t$$!28~,!4=|&6O2!v,1!28x%IN!v,0!4=k&!t:$!us/!28r%I!28r0!4=Z&!sU$!uC':lQ!2?M0!sH4I!4=Q-Q:l!s:'!ua$!=,c&IO!ud,6Z!xs-]!ud%!sN+P!xr/QQ8A!sA,R!uj1!1[o%IP!xq2SQ8T!s[,T!up1P!up&P!xe2UQ8W!s[,V!xd-]!xd0WQ8Z!sN,X!u|-PQ6Z!sN,YQ6]!s=&1!-dy0M!#T]%SIZ!-dy+B>Q!-dl-!16C%!v9%!s3+!t+,[Q8A!s>'SI\!-dl2!3Oq&I!0c<%I]!#zI/SI^Q8T!sL,_!-d_/BA!vA%BA!vA2`Q8WQ!17V&Ia!-dG/!3P\%!vI0bQ8Z!s?'SIc!-d:8RO2SId!sc%Id!sc,eQ23Q!s?&SI!-NB$!-wC{!#:P$!#:>S!#9fD!#`d'!#`g<!#Fc$!#j$4!s/$:|!,mY&!0`k'c!2/R2!sc4!2-v'!43\4!04]&:|O3SIg!sq5!#k<&O3SIh!#kAE9!s6:AOf9!#j|-O4SIi!#k['!sT3:~!sT3f1!t=@!#l^'!s]-!tJ,L!st43!st@>R!sW1!t52;0!t52!uN2jO4SIk!%%vY!43Uqh!#C;$!$<]&SImQ;>O7O8SIn!#l?C0!tNYYQ!&?<'SIo!uEC@0!sxB!uB'21!uB%p!t02q!uE%r!uEZ!/DkVGC!/Dc2Is!#~kH!/KC%;!uP,2!uK$tQ>bO3Q?yO3!43$2GCQ8tO3QIpO3SI!,08'8SIv!uiZ!w[E!yzL:QO2SIw!#RaGIw!x$0!u:%x!u:[s!$&|NItQ>^!vy9uO3QIwO3SI!#H~&!%FNE!vv~!vv%11Q1X!{V%!2+;'I{!,Wv$8SI|!vT~!vN&!vI57=O3QIzO3SI}!vIL!|mWIl!|m4!'fiC!0A`DAR!wd`>j!#[M+8u!43:$J0!#[BMJ0!~=%!&95+j!#\D&!0d~$t!w$%?yO3!<5G+7SJ1!&L3%J2!s,%3!#ypr!,TX-!'h^X!s%%6iQ;!&Lc&J4!#Hk$f<Q2?f:!#Ha0J5QIA!/F,+J!<CP&1VQ>s!#Rj+!#J4'f5O2f;O2SJ!2cE'SJ8!#It%AqQ2?f;!t029Q!s|,jf8!44q/6f6O2SJ:f<O2SJ;!#Kq'!sv%D?f!1Vz'!sk+f:!sc,7O2SJ<f=!#NE,!/Is-!,Tl+1jf:!#YG$J!s3$!0V]%J!0V~+J>!ud1!sN$Q1Vf<!#}6$!sB'O!#|^ESJ?!sGA!#|yP!,T%-!+'q:?p+05!<IC$SJ@Q2?fc!#Lw$JA!#KC$fUO2SJBQ>xfUf\fcfN!sX$p,1SfVf]fd!45-$fafbfhfip+04mp!,S,'OGSJCp!#X]'!80yw!-`,~!-`,~!-`,g!#d[@I8!3bd8O2SJDeQ!s&'!#b-+`QH|!#b-+I;QI<Q28!#ac'!#aV+I>QI?QI@QIDQIEQIFQIGQIIQIJQIKQILQ!#Xq5!=iu$!#Xq,!2dd'6Q27O!2dY'!z=$E!#Xq1!sc&!#V,-J!',|%JE!#3@/!2dP&!#Xq2!sU%=!sU$!#Xq2}!#XO127!#Xq2!sH3JE!2dA,Q27!s:'CQIOQIQQIRQISQITQIUQIVQIWQIXQ!#VB1IZQI[QI\QI^QI_QI`QIaQIbQIcQIeQ!#S%~!#S%~!#S%K!#QE,!#N'D!#L[D!#J^D!#H=D!#FK~!#FK0?!#FK%!#F26!#>^~!#>^`J4QJ5QJ8Q!#=44|O2Q!#<x,!#:i~!#:i4Q!#9\~!#9\~!#9\~!#9\~!#9\2:!#9\9FeQ!s&'!#9\+aQH{Q!$$~2!3jy$!$$~'!$$s~!$$s~!$$s~!$$sU^O2O3SJG!#LTNGQ7@!#LT$!$$mZ!$$c5^O2SJH!#G]+H!$$c@Q!$$P~!$$P~!$$PAI9!3aK-O2SJIeQ!s&'!|0,bQHz!|0+p,!4MG&!|0-s!|0~!|0~!|0'!$_s>!{c9!4-:B!z{%?W!z{+!-{SR?Z!zZ&?Y!zZ%!-{G~!-{G~!-{G;!#7j@;}O2SJJ!3Ka-O2SJKeQ!s&'!z^,cQHy!z^5o!z^~!z^~!z^i!z[A!/'c0H=O3SJL!#7;NL!{>\!4+[,nO2SJM!#7'+M!{O~!{O~!{O\JJ!/fl-O2SJNeQ!s&'!{D,dQHx!{D5}!#6|~!#6|~!#6|g!446A!%DR$!#6qSbQ2=QH5!z@~!z@~!z@[|!z@0OeQ!s&'!z@,eQHw!$=-0tQ1f!#b@$1VQ6yQ6t!#b<-QGU!#ZC2g!#ZC&!5Aw&!#Yr-!,Mp$!$1$'tO!$6u%!>2Q%JP!#Yt/!sf,!#Yu/!$0|%JP!#Yu2!t>-!#Yv-!$0w%JP!#Yv2!sV-!$0r't!#Yw0!sI6JPp!5Ad,!v@$CQJ!$0k&!&_F&!#\\'!3O%+6QGTO!3Nv'!uf$QO!3Nv3!ue4Q!ue&Q!#\\3!t:+!ud/Q!ud&QQ!3Nv6!u@0GT!#\\1!sH4JQ!3Nv-GT!s:&!ua%6!$9226!$92,6y!ua%!>6x&JR!ua16!$925JR!ua&R!ua46!$925!sU%=!sU$!ua26!$8h26y!ua2!sH4JRQ6!$92+6y!s:&!#^m~!#^m~!#^ml!#Pf%!$29$]!$1v2Bh!-yS'!$2;'>O!5@F,f!$26+!$2v'L!-Xg3!$3m&I!$3d&?u!1@3,!$2s%O!=/g3!-Za+N!tg3!1mu$f!tJ<!/[&'!1mX'!1B2%c!1B24?uO3!t]9!$4T+!$4QE;!s6:ALf;!$3,1!$4N24!&jL&!t-7!s|3AMO4!sx/!t7+!$3L'!sC7AN!tT43!u=@AO!sW1!t52>R!t52!t&0!&JI[!/]wJ@2Q!5;75!$%Y'!@CV$!=2Q'kO2SJS!=2LN!tl:!$6CCIm!$&j%!#fpZ!$+YCAQQ!$4I$!#gz~!$3X1@2!38Z$!$3M&!$34,!#ir~!#irM@2!3@L'!$0~~!$0~&I{!1wV%!uS~!{M,!$/}M!$/7f!%&O:VQAY!%'5E!uF?JSQ!=;o7!$-J&!s$5!#nht!/hv-!#nt^!s%%!/h:&f4!#AT&Rf;!/-=$!#?U+iQ!-YR$!1,X'!$/&%?Q2?f<!#AE0!$-s-1jf7!3/,$!$+<0:!$,;/!$-m%!31Q&!ss9jf9!31N'J<f>!sf4CjfD!s^4f;!#Cz'f8!-\Q%!s]'!31:'AxfHO2QC!$-],<!$-P%TQ1jf=!s3&!'&=+JU!uG2T!#KI$f>f<!$-]R!s+P!#r{Y!/iZ-!$-r9J@QJAQ!$-Q$A!$-S/f@p,1G!$-U%F!$-W?p+078OKpB!#s{~!#s{~!#s{~!#s{~!#s{-J!#s{9VeQ!s&'!#SY+fQHv!#Zs-!3'[%Q2[Q7jp,3FRg!$i+%7j!&3]~!&3]}!$i%e8!%QJC!$i%,4n!1F_~!1F_~!1F_A!#`M~!#`M~!#`M;!2yaC>Q7C!2yaSB<!#8t%B;!=p|$!2yU~!2yU~!2yU;!#4/AFO2!2Td-O2SJWeQ!s&'!#4&+gQHu!$%#3!%Xa$!$%#~!$%#~!$%#~!$%#N!+/6'!sSA!%YK$!$$^fG!%nj%HD!$$K~!$$K~!$$K^!%Cm$!#i3'XeQ!s&&SJY!{W-hQHt!#i6/5}!#i6/NQ5}!#GR/4:!#i62z!#i6+!%&^+!#cn0!s=+!#ct'!s|$!4p+-!#cz$Z!#cz0!su1!#d$/!4+z%JZ!#d$3!tR2!#d--!4+z%JZ!#d-3!s[2!#cj&5}!#d41!sN:J!s@,!sT+5}!s@&1C!2WR&!v31!2WO'6Q!651$Q!sK'SJ[!v#28!uy6[!uy&[!uy58!us6[!us&[!us58!uE249!um3!sH3J[!2W+,Q49!s:&!ua%!?'5%!#i^,K!#i^,N!#i^%!?'Z%J\!#i^1K!ua6\!ua&\!ua4!t:+!ua/\!ua&\!#i^4K!u?26N!#i^2!sH3J\Q6K!#O@+!s:'!$IM~!$IM~!$IMw!#cM-!$s3=!s6,!+1A$O4f1QIj!#caD!$J3f!#`Km!$jo%JO2SJ]Q?i!#`V~!#`VcJ]Q;B!#`VS!$i-~!#]N$]!#_n:!$dk$O!$M0~!$M0d!#\A06!/92%!#;m'!$d++!$MX447!$MX~!$MXB!#YO1!#YM-!#:b'!$a#GpB!#YI~!#YI~!#YI~!#YI~!#YI-[!#YI9^eQ!s&'!#Cl+iQHs!#LE3:o!#LE~!#LE~!#LE~!#LERH>!$=sMH>!%Oz$J_!$N3p!$>-$`!#g3+`!$N3~!$N3~!$N3c!$>51aeQ!s&'!{u,jQHr!$is2:q!$ish!7>5%!#Fz+!4YO+6Q:p!#Fz$!7>Z&Jb!#Fz0!sc'!#Fz/b!#Fz%b!#Fz3!t:+!#Fz-b!#Fz%b!#Fz3!sU+!#FX&:p!#Fz1!sH4Jb!4Y+,Q:p!s:&!$is~!$is~!$is~!$is~!$is~!$is~QAl!$is~!$is~!$is3D6!$il~!$il~!$il~!$il~!$il~!$ilQe!#BL9ceQ!s&'!#9U+kQHq!#BL4n!$il~!$il~!$il~!$il[AnO3SJd!#BZMJ!&BT%Je!#BZp2HO2SJf!#BZ+f!#BZ~!#BZ~!#BZc!0Ks,O2SJgeQ!s&'!|',lQHp!$Yi3!0KH$!$Yi~!$Yi~!$Yib!0f1B!z~%D@!$aO[D!>jc%QDB!$a>~!$a>~!$a>\!09{,O2SJheQ!s&'!#xE/oQ!#o~/mQHn!#7j+!&9H+u!/Ou%!zj&z!zj~!zj~!zj]!2;iB!zj%CI!zj,!2;tQCL!zj&C!4l+$!2;h~!2;h~!2;h7!#?LA>O2!/H~-O2SJieQ!s&'Dz!z[%!/HIFg04=cSJj!#RA&8Q!&-E%^QH~O3SJkO3SJleQJlQ7NQ5Z!&-1$JmQJkO2Q1NQJmg04>iSJnQ2Vg04@0QFVQ3l!&:6%EG!tu$3hQEG!73B&X!%zd&EGO1O!6Kr&1Q!/1G,!s//!s5-3\O!//D9!sk4!/271!s5'3]O1SJo!siH!sf/!s2'!saJ!u321Q!BS@6!t?:!s%/!uu2ZO1SJ!5nm$Jq!sw5!s{A!tb1!sf%SJr!siF!tl4!s\H1Q!uG9!sA$!u<%O1SJs!sq5!vo?!s/-!sa,SJtO!tYB!tD%!sMI!t?3!s2$:RO1SJuO1!s$9!uu@!vb5!s2$!<_}'!szA3d!y@L!s%$!ts=!&+kDO3O3Q3lg04A3O1O5SJv!}j$!s%4<tO1SJ!{<0SJxQ7OQ3hQ4C!s/?4I!s/3!sJ0lQ4!to4SJy!uz$?QEGO1Q5\QEGQ<3!$bV$!s<1!6-&+Jz!sD/!s41!sh&>!sh7<C!s<8F!s<1!sv8T!sJFf!sJFd!tP8o!s<8u!$cu$!s<&!xIASJ{g04B8SJ|Q3_QEIQFWQ4|!y|$h!&4h\b!s6'p+06_!sA'@!sA1!&4h/9!sK'C!sK0!&4h;b!z{H2QHXO5O7Q!#:V$}dQJ}g04CDp,2fxQ2VQJvQJxQJyQJ{!ut&HXp+06f!uv`c!uv/`!uv0c!uv9:!uv0c!uvDc!uvGSJ~Q;Z!&7a$Q3!;+%%6dQ3ag04DOQ;~Q3dO1SK0Q!#=#+X!t;%!|H%3x!s4,z!sK-Z!s=,`Q2[!s40e!s40f!s40g!s40h!s4,{Q<[Q<!$mO%!{+$!s@-o!3f$$!s7$g04EXQ<C!s9-!~A'!t$,;!tD0;!tD0;h!s40i!s4+<!tJ+!v,'<X!sO-m!sO,Z!s=-o!st0p!sK,9!s=-r!sK0s!s40t!s40u!s40v!s40wO!#A\,!s$aSK1Q3hg04F`SK2g04GfSK3!,NE%2hQ<Z!/T1$K2QK3!,O<%2hQ<C!/T1$K2!%~/%K4QJwQ!,Zt$!,]y'!,]h'!,]W'!,]F'!,]5'!,\|'!,\k'!,\Z'!,\I'!,\8'!,\#'FUQ!,\012XQEn!tz%!s=0!#qI%!sB8Y!s=9Z!s=9[!s=9e!s=9f!s=9g!s=9h!s=8;a!s=9b!s=9c!s=9d!s=9!u-9;!u-9;!u-9;!u-:i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=%!,d3<!s$c!t@$\Q<_!s/&F!s/+b!sA'M!s/'L!s/'Q!s/'\!s/'h!s/'q!se'!s/+tQ3lQF\!#3#&5!tR9!&e>$F\O2SK6Q!,[Q$!sv%<M!v6%!s=3_!s=6h!sT9h!sT9_!sT9\!s=<!sk7Q!sT9L!s=&lQK6!#7E6QK5!um&H[QEGO2SK7Q3k!s4%QHmQ<u!s|&!s=/lQ<o!s=6kQ<d!s=6j!7`]+!sB4iQ<f!s=6h!sY>fQ<T!s=6e!sY>cQ<F!s=6b!#9/%!s=2aQ<>!s=6`!t/>_!sB>^Q<3!wI&7!#;hA9SK8QD}!#X4%7NQ3ig04HlSK9Q5Z!/ui$2SK:Q3kQ!s9,Q!s[$O4SK;!#X:$K:g04J5!#Dv+7O!#Dy%!#Gu4J~!#Ed%SK<Q!/vu&8QK;O3dQ7Pg04K6SK=Q16f0O1Q16f1O!;YH$NQ16f2O1!?+K%!$&a%2f3f2O2!s/%!6TD$K!@U3%!sI,!2FC$!s/$0O!/}[&6f3O1!sA$!#z3%SK?QK>!sB&4O1!t$$!sB&g04KT!:{~%3f0n20!&po&12!s-%0i4p2b!'R]$pi4q2b!3c'$q!s+$KSK@Q!uM4K?pB114p!s+$q!s+$KSKAf0Q1<Q3`Q1UQ3_O1SKB!$k8%3_!w8%!uM$!sK%!uO$Q1<QKBO2O3d!'@8%9f6!CUB$f2Q7cQJmQJk!s+$!#]j&!&Z>$g!&Z>ed!s6'p+06aQ!#I\-!sA,!#I\/;Q!#I\-!sK+!#I\;d!#I\F!&Z>0KC!08a'6f1QJn!z\6K<O7f0O6O!BZw,1Gg04L8SKDQKCg04M=QK8O1SK!8u9'4BQ!&x4$4Df0g04NAg04OIQEIg04PQO2QK!/Hw$4IO3SKF!wv$!C,]$f!|]$G!/{^%!;@y5!tM%QTSKH!&w7%eQKCQK8O4!8S-:!;En%6!;En&!s@%f0Q!/ub$!u;$RX!u;&IO2O1g04SZSKJQK!wE$eg04Ta!sG&KO!9=N$O!@e@%!v_$!:vr/1GQKD!yT&h!yTfe!yT/b!yT0e!yT9<!yT0e!yTDe!yTVLQ!x_0!x4+!x'+j!x'8Q!w~+fQKL!w~@!9Y\%6f!w~:LQ!wt%QKJQKL!sy&!we9Q!8YWW!;FV%6!;FV$SKM!8YZ/h!@#y0[Q1ZO4Q3mO3SKN!uw%!8YvTZ!8Yv,!6Ft&!;Fu,!<vBAZf1O8SKO!sQ$!8ZC1!;GBJ6f!y$%!8ZCHhO1O1SKPO!8ZFG!;GEC6h!sR9!8ZFFm!#3B$Q!z11O2!s$A!y6$!8ZI8!~%2j!~%fg!~%/d!~%0g!~%9>!~%0g!~%Dg!~%VR!~%Cl!~%BhQKR!~%@j!|X&h!~%:R!~%/R!sy&!~%3!wT0k!wTfh!wT/e!wT0h!wT9?!wT0h!wT;KP!wHRSQKEf1!wH51O!#C:$Q!{=3!wE0iQKS!wE5KM!w-+!06c&KS!w-/S!sb&!w-1!#6%X!;Op%6!;Op$SKT!#6%-!#5e$n!#5ea!;Os%6!;Os,!#5@8!;OsJ!/B\$!;OsI!tE$1SKU!#5@H!;OvC6l!sR9!#5@E7!=&f$KV!#5@k!|d+m!|dfj!|d/g!|d0j!|d9A!|d0j!#5:Cj!#5:SQKEf3!|m86!|m$!vv%0!#5=Al!vD&n!vDfk!vD/h!vD0k!vD9B!vD0k!vDDk!#8XUW!#7l?n!~C&l!#7l0!0@6&KW!#3d-!vH$l!#3d3!wH57!#57$V!w?>m!w?&o!w?fl!w?/i!w?0l!w?9C!w?0l!w?;KU!w3RX!#7Z5T!vt+5!vt'X!vt/X!v,%!vt0!#7XW73!x;%7!C^f%KY!#7X372!#7X`7!6c;&0!#7XBo!#7XJn!uu$!#7XH!tE$1SKZ!#7XG!ts&!#7X=70!sR9!#7XF5!#3`4!#7U]!|O29!#4q,3!#4q@70!|X%72!|Xfo!|X/l!|X0o!|X9F!|X0o!#4qCo!#4qU[!#4q>72!{\&0!#4q0!0M5&K[!|{/[!sP%!|{1!vl/1!vl&3!vle!yt$!vl+m!vl/!sA-!vl0G!vl/!sK,!#4F3Z!v`R\!#4F5Y!vI+9!vI'\!vI/\!v,%!vI-!#4DX7!wf&5!#4D%]!#4D46!#4Da4!vt&4!#4DA73!#4DI72!us$!#4DI4!#4D$^!#4DH4!#4DC4!sR9!#4DF9!#4Do!{|+3!{|&5!{|f2!{|/o!{|02!{|9I!{|02!#3jB72!#D{U!#3g=6!{#&4!#3g0!0Y/&!v8%6!v8f3!v8-70!v803!v89J!v803!v8D3!#6|U_!~s/_!v#%!~s0!#3[-]!v=+=Q1U!$3$%`g04UdSKaQKa!y\%1~g04VfSKbQ!6~H&!{R&3QH;Q!s=%48O2SKc!t8+SKd!'t>'!tC?!wZ+7!wZf4!wZ/1!wZ04!wZ9K!wZ04!wZ;K^!wNReQK0!wN+e!vf%K4!wN9!z|-!?<U%76!z|1>QK`Q!wX+6Q1~Q!wS/5!wS-!wH,!#3]$ef0O1QKdQK@Q!#qn'eQK`!#qf&d!#qf2e!#qf+`!#qf/!#A$&P!sM$d!D;W&<!sj$dO3QK`O3Q7cQ1=QK`Q1=!u\;!=T9%7!=T9$SKf!u_+@f0!u^,8!u^3!8a2$KgO3SKh!ud'SK!#gE$O4i4r1bpB014rf1Q3ef0O6!tQ;!9|\%77!w/1?!v:$!tO'7!tO36!w/8Q8D!#<XU!9w6%7!9w64!#<U$<!#<Ua!9w6%7:!#<UB!9w6J78!wJ%!#<U?Du!#<FH!9w&C!5#q0!#<FP!9w&kf@!xJ$!xAK!?;u%7:!yk1BQ!D/5'!xR2;!xRb!?<-%79!xRC!?<-J77p!{M$!xR-!#LU'BQ3vO2Q3y!w{/!s>%{O2!#BB/!?<G%SKj!sR5}!sR%!y%5!?;}%SKk!s[441O!y319!s\5l!s\53O2Q4;!s>5=O2Q4>!s>5!D%j&!yl01OfD!#OG,!?=BcQKi!yk,!yb=!;r'%79!yb1A!#4O/9!#4O28!#5x$m!#4R+SKn!z87:!z8YQKn!z9&8!t@/!#usHQKn!>J,$!z\,QKn!z4$!tZ&!;h<8QKnO!;hn/QKnO!;vt+!D5Z+!s>$!s:$L!sR1Q!{Q1!tD&6p+07!;t+&t!sl6!xn'A!{`$SKo!{c5A!{c$SKp!{f0!;tY%SKq!sU5}O2SKr!{i9!;t:%SKs!s^44!xG$t!{l08!s_5u!s_53O2SKv!{o5A!1$d$Kw!{r5A!1&=$Kx!{u8C!{u-!;uc[!{$+!zf+yQE0!#DY0!#>V,!{]$i!{079QKyO3SK!#:%$!{4NQKy!sy$!{5$7!#?I0{O<SK|Q!{;HiO8SK}Q!{>2i!yx$!{>Bi!{>3i!{>%SK!DIT$!{A/iO3SL0Q!{D3!s=$!$95$!{G/!tM$5p+074O5SL!#8G$t!su3!xd1@!{M%L4!{M$SL5!sD3{O2SL6!{P07!{N$L7O1SL8O3SL9!s[3}O2SL:!{V9!=mt%SL;O3SL<!sa2!{Y$L=!{Y07!sb5>O3SL?!sb33O2SL@!{\$SLA!sD3=O2SLB!{_$SLC!sD3@O2SLD!12X$LE!{e3B!{e-!=oT5SLFO2SLGO2SLHO2SLIO2SLJO2SLKO2SLLO2SLMO2SLNO2SLOO2SLPO2SLQO2SLRO2SLSO2SLTO2f0QE0QKzQLTg04Wc!{X'!{]%G1QKcg04Y1!s>'!&$:~!&$:}G4Q!-xi+lO2p!$wg~!$wg~`SLUQ7cQ5QQ2h!s+$!+5]$!BFT'2SLVQ2I!#5Z$4KSLW!ww~!ww}HCQHF!-w20jO!wG$!&+'~!&+'}2=QHG!'aD$LXeQ4|Q1@QKcO2SLYg04Z=SLZ!#X3'L[O6SL\g04[M!$9,$Q3m!xS%QLYO1SL]!%'t~!%'t~!%'t>!%<%?F!%|n1!%'MB2=QG5QHRO!%3%,2sp!%3&~!%3&~!~Z%^!~N$[!+S3$L_eQL_e!~m3LVQ;S!~^'!y=~!y=~!y=]!&&X$;P!y=OHSQ!+Jw$!9\;'!yE~!yE~!yE3!#3z%;SO2SL`eQ!s&$YQL[O6O7O9QE0QK|QLSg04\[p!1tGU!AaJ&79QKhQK{!#>n'^1!#?''8!#Fy1!8&B$73QH2O7Q!{7%9Q!{7$!{06!wJ%!{2~!{2~!{2j!7yAI!{2+f0!{%~!{%~!{%>!xt&!z|,C!zz$}QLRg04_TSLa!z}\QKh!zu%Q!sk^!{O$Q1}QKgp+07!#GJ~!#GJ}jQGk!-ao/f!#BP~!#BP~!&GU$ye!#GP51}!#GP,b!#GP/c!w}~!w}~nQGq!/$_/f!#GO~!#GO~!#GO&G!3i@%Ld!#GO'gO2Q!#GG$!#Y;,O6Q1!+aQ'}f!96U$f0!xU+!sc'mO2!sU$2O2Q8LQ5Q!s?'!#c],!#fc$2Q5Q!sw,2O2SLe!+bB$Lb!#\G&4Kf0Q2h!t]09!t]'!sa'1!tZ%1Q!,@K$!+qz%!ss'GvO2SLf!#b<$!s;+!,?u$LgQ>4QLeQLf!sA,!,?Y%Le!+qVAf2f!6&e%!u3%h!,?V%!,=w,L!,[:%!%gh/!#:A2!&4X$?Ef2Q6}!:+2y!%^D$?Q?^O3SLiQ!+h|XLiQ7@!'n=,!%`-+!2&&9F!4p0R!#K\??!u,Z;?Q>b!u,/?H!%`UL!s2$!-=^7!z=$GM!{q,Go!{<%af3!2CA$Q2=!$r$%!z]$CfO2O2f4!#Fw%!%`u1!s2$!-=N+!sg'!<dH'f!BIH$f5Q4!,2@$!sH,`!sH4b!sH2e!sH4i!sH20!sH4p!sH24!sH4v!sH2!>Xm'!sI+5!~G%7tO!#gX,!sU&5G!sN,C7!v3$,1Sf5f2!/+a-!+ho&pB213ug04`lSLjQ!$fm1!5PC%4!s>2p!%ae$!s>4!>1P1!sC3`!sC?!=mX/!sC3!#d>&4o!sC6!%[Z+!sC6!=O#-!$i,$!s$1f1O2SLkeQLjQ5c!s4%le!zb$ui4s2x!5[w$sOBQLUQG2eQL\!ze-1!#7X/G1QL!4<k%!#7K%LY!#74+G!2L9$Lm!#74%VO!#742[!#6}'G1!{F,!,&$$!#6}&!sd&HGO2SLn!#6}%!s;'!,%a$LoQ>4QLmQLn!sA,!,%U%Lm!#6}FLh!,%S%!,$M,L!0,~~!0,~{!%ya-!%ygA!+<r2N!,$YY4!4Ys$!&Gb&:}f8!'+[/!sb7AO!sK/!s20!',a&;0!sn1!#:qD!,#b[!#8Q?!8'e-20!0'i'!,#V^;5!,#VG!#=9WXQ7CQAh!tt'@0!t6~!'/z&!1,_+QC^!t>~Q!:>5+LpQAQO!'#h`7!:?<,33!u:,!szB!%yG-!#?}8HQ!'+A%!&J-|2!2]>B!~fM!,&W$!&q++f6O2!9:?,!2Z~$2f3O2SLq!+/K$!sA&2>f9O2SLrf=!s:%>n!3i$$!s0$!BX6'!sD$!+g7$8!#>#-Dmf:!#8C$:Q1jQDm!4Px$!2\L$!#@h'!s+M!&-wS2!2ZGA!#Av,p,1Sf!'EL$fRQ4U!#@A1!#B;&!sH,!#B;:!sH,!#B;:!sH,!#B;:!sH,!#B;:!sH,!#B;;!sI+!#B;7!4'I3p,1!%t>-!0v;7fRp!,-e0Lp!0E[%!5Me$Zp+05jp+07?!+l7%Fp!#RT~!#RT~!#D~/QLkeQ!#A~'p!#Ax&E0QK~QLQQCSQCX!32\fe!32\,e!|n'!1YS$Ls!32\BeQ5E!$Hn%!sX%t!32g~!32g~!32gd!1\y'!'#m;L!,qb~!,qb~!z\$!32g+e!32g'5E!32g$Lu!y@:!y7$Lt!32g~!32g~!32ggF1Q!32gGLu!y5~!y5~!y5'SLvO@SLw!32g0e!32g'LxO2SLyQD`QDb!2i<ke!2i<2!#4s%!#?a%!#4F%z!2i<L!zq&!2i<~!2i<~!2i<d!#4wEz!#4w~!#4w~!#4w%!zh%{!2i<%!zW%|QDsQDt!zWde!2ph,e!2pc'5E!29h$L}!#6$A!2pT~!2pT~!2pTf!#6$$!2pTDL}!z>~!z>~!z>+D_O@SL~QCTQLx!2pT$M0g04b4!$K5%>!$S72=O1O2SM1O3SM2p+07<!$&F'cU!#zQ_>Q1}QM1!sz%!#zQ~!#zQ~!#zQ0l!#zQ~!#zQ~!#zQ&SM3!#zT+!#z1~!#z1~!#z13!w]~!w]~!w]'!#y~+M!}A$4!#xJ/!}V&5O6SM6!$#X/!2q:$Lb!6=|$M7!Cj<'1}O2SM8!$4G~!$4Gr!7:D,oO2SM!0m~%!&ke$M9!7:A951O!-XT3000!#h97!#\6/!#z/8!#gR0!5Bj6:~!5A{/!s2:!#go$o!3J=[!3IhCGQ!6W_/M:!#a@D!5hyP!2~#U!+-3$!tc-;!#zMAuQ!-_%-O7!#bW\!/}?-!s%%5aQ!3?/%OQDiO2SM<O!4J|&4Q!4J|0F5Q!3?{+jf3!-5\$M!7l\$Q1Vf4!1Tt%2=f4QM=!z+3!#`bD2Bf0QD8p+054!#\d'p,1S!-,O$!4Gy$!/9K~!/9K~!/9K,!ve%Gv!#4?%>QM8O2eQM4Q!#4m$?!$0%$CQL^!#4w6V!wH$[!=Jz$M@O2SMA!#aD+!sB%1|O2!$J}$MB!s[047O2SMCO2O2SMD!sZ&:g!sR&E!sR01QQ3[O1SMFO2SMGO!$em,!$CM~!$CM~!$CM@!~,V!$Cd%!&g2&!+Qx$2]O2!$,+'SMH!$-jn!t9+?^!3M4%!'QCN!sd+;B!+x;-MI!tZa!+Tg%fO2SMJO3SMK!th0SML!vdVMF!vd-!s$%!$GcD!|2%!$Or'!wP$2SMM!|/0G5!|/%H!+2c%!sU+!34;&SMN!sT0!uP%O!sW$SMP!sZ0!tu$!|%+!$I$~!$I$~!$I$2!vf&GQ!#3g$Q!v^&!#3T$HGQ!#3I&R!s<$E!s<'!#3''!$QZ,i4t3A!9]R%ti4u3A1!s3%ui4v3A1!u[%vi4w3A0!s@%wi4x3A0!s@%xi4y3A0!vB%yQE0QL0QLP!#kH%LwQ!#]i'L{Q!#VD'L~QM0g04dmQM2!#Ni'fQ!#NifQM3QM6Q!#7O$6OB!#7O5!#79$!#6`$!#6U412Q!F4N$SMSO2SMT!#6Z~!#6Z~!#6Zb!#5r<!#4A<!#3SXS!#3SX!#3@$!~m%!~W3S!~W~!~W~!~WD!~L%!~93T!~95!~2&!s+$u!s+$v!s+$w!s+$x!s+$!}g%1QLOQE!;R3%QKi!;no6!s=$!;gX'SMU!s@1!;`z'SMV!s=-!;`{'SMWO2SMXO2!~x&!~r%!|50!|%,!$%w5!#L[>:~!:VK2oO4SMY!#L$Y!#<DF!6t\&7=O3SMZ!s-&[!$/Z0M\!srH?!7%5$M]Q7CQMZ!sd+!$1PF!u8V!tt%!8>W+M_!ttG8!,D|$SM`!tt2a!$3F[?L!#MsF!7'J+Mb!$3Fa;AQ!984-SMc!u0ZLp!w%B!x9$!4<m+M!8G;~!x9/e!tfB`!tf2!7%`\H4!0/>1!#8]9c!sg>!sZ;b!s@<e!s@<f!wr?!sZ:d!w;<!#;<9aQM_O7!sE<^QM\!#:^&!s$-!$9Jc!$Q>8!#Uz&!#Pe%V!-nX$SMgf0O2!0T3&CHQMgO!$3X%!sP+!&=6$Mhf1!sP,?SQMh!sP$1Gf6Q2=f3!5:A%Q2?Q1Zf!>,2%@5!sn%f7!'\y$!-]-+!s@/T!s@02=!-=M$!$:%'!sw$7!sC+7!->B&2=f8!8C='Lr!#I]'f9!5<7$M!E+H$Q1GQ>u!sD,:!6C/$Mj!sD+!ud%Mi!3oQ$7O2SMkO!'68&Mk!s8%l!$:^$!sS'jQ!sJ'Ml!4~?$!s$3!$:|h!$UD,4OQ!$=H$5GO!An&-1!:Nf,5f6p!4zM&3p!>-C&Np+05R!04X&i4z!>H#$0!#?v$zi4{!s7&!#@%${i4|!s7&!#@4$|i4}!s7%1!#@{$}!w_+p!6|v$MmQ1GQ4L!vm$!s+$4Q!s+$V!s+$!4U9$w!w3,4U!DHg&QC7p,1S!vz-4v!sB-!u^+O2O2SMn!s,%oO2SMpO2SMqO2SMr!w8%SMseSMtQMsg04gkSMu!#ra%;!#ra2:!#h1$vO3SMwQ2NQ:b!$n3%Mu!sW%!s:%1}QMvfc!$4BdC!CMDF!#fk$!CMD-Mx!tIb!#Gg$!#U&$MO2SM!,xbF5p!sS$!tT,z!#BZ@!#3q+!#JU>!#:hP8!s@<F!#>a;H!sZ<[Q?L!#JK+!#9|%!/9;JpB!'NqCGf1!-kD$1Gf3Q!:L9$!D0d'!/9o7pB!'iy5MqQ5LQ4LQMm!$]}$!B\H'4~!B[p$!}5%~i50!s6%1pB2150i51!s6%2!s6$1i52!s6%3!s6$2SM{!#u[/!x=:!#PD-!$K#5!xL~!xL_?L!s@;DFQDS!#<K+!xh,m!xh\!$ND$!$N;5!xq3f4Q1GQDIf!=:_-!/9#6p!$Kl9f0QMpQ4Q!y%17!3j/-4~!xm%!xc%!xY%pB213c!s+$d!#vg-vO2SM|!#vg/!#5\%}O6SM~!#XE37!s+$8Q!#vs':!'fI+:!'fI$SN0!#vy$N!$r+%!v=$K!#34F!s%5Q!#N}<p!y~Z!yJXS!s@;;6!s@<9!s@<;!s@<>!{j<!#D`9:QDg!$[;%!s$1SN2!#twBM;!s@;C^!s@;!663B!#OR$!s+%Bw!8rc%!'B?&_!#Z?/!#FIR!$XOCB!46ga!}Z-f5!#FC$1Gf7Q1Gf8Q1Gf9!#@9%M<QDkO2!#Ch4SN3!|$&GoQLqO2SN4Q5af<Q5af=!|5&!-|K$2NO!C`V%GMO!#DK2!#D#5!$W_B!s+$!43$82=QG{!}_%M8QMnQ4wQ4sQ4V!#3N1!#w7,5!1sG-!#3W6!u}$>!~k0Gv!t2%!~U'eQM|QM}O6O;QMxQ!#>nEQ!#ZM/!$hz08b!1{_?M!/8Rw!#UE$!/8R,!sjV!#W&%=!sjB!#4&<!#Qi<!#4D<LpQ;6!~l/!#;++3!#PPaB!-fF=!#NV&1!#NJ'!$sD$!#;?&8J!|i%?R!|B,Q!1N[0p!#L_?!{d%f0QMoQ4V!;wL-!#lZ%!$\y%5!$#,-!z~7SN5!#A2,W!#A2OQ!#A+~!#A+F!#7#@=!#^2/!%$A&!xp,!-}RJ!x^=!#@d,!36,%K!#U\$!x>$!-}g6!x+3r!#3{&2spf7!$}L-!#@LDXeSN6!#hr&SN7!$%z85GO2SN!#4J%!$7v$G1O2SN9!sJ,!#@J&N0!sB&!#7w%pB014K!xXF5!xA<5!x#[!#|C+N;!$$@g?O3SN!<1+&!#=RFN<!#=G'!6B{-!#p`C!yL&!vT%5af1!w/%f0!#|E$N!8Ov&!#}S+NO2SN!,s}+N!;Zi$!sU$!#;W'!yY+!#:g$HJ!xH$!#q>$2SN!tP%D!t%'G!xf&@Q5aQ!xY+HG!#:8%!xN&!#oH+;i533SAP!y~$!#qW$!#oC$yQE0QMUQMX!#n+/MtQMsQMuQMwQ:cQ:e!#Uw1!s:%!#Uw$_!#Uwg!#TT$cO2SNA!#V&H:c!#TT,NB!tTb!y%%A!y%+!#V&G1jQ:c!x;%!#V2/NCQM{Q!#JuGd!#Ju+d!#Ju%D!#Ju%E!}\/!#Ju~!#Ju8!#G~~!#G~KNA!#G~~!#G~p!#G;$!#G0;:c!#G0~!#G06d!#G0~!#G0%dO2Q!zh'!#G0-NBQNCQN5Q!#:W4!#:L$!#:?/!{l&ND!#:?%F!#:?~74Q!#9jhNAO3SN!,evNNG!#9jm!#9`4!#6>$!,f$+NH!#9`>Q!#9L-!#9A5!xI$F!#9A3p!#9:8VQMW!#9:<fQ:i!#9:2!s:$!#9:$[!#9:fMJ!#9/If!#7Q-I!#9/fMJ!#9/Tf!#9/6J!#9/Kg!#9/+g!#9/%K!#9/%L!#9/~!#9/~!#9/mMJ!#9/~!#9/~!#9/4f!#9/~!#9/6g!#9/~!#9/%gO2Q!zh'!#9//IQNJ!#9/K!{l&NK!#9/%M!#9/~!#9/bMK!#8yMMK!#8yyMO!#}u+O!#8n^!x0$M!#8nF!#8e;jQ:m!#8e2!s:$!#8e$Z!#8efI2!#8eIj!#7/-N!#8efI2!#8eTj!#8e6O!#8eK!$'B+:!6>9$SNP!#8e%Q!#8e~!#8e~!#8emI2!#8e~!#8e~!#8e4j!#8e~!#8e6k!#8e~!#8e%kO2Q!zh'!#8e/NQNO!#8eK!{l&NP!#8e%R!#8e~!#8eb!/3JII4!#JU{jO2SNS!#JU+S!#8e^!x0$R!#8eE!%Wa%L1eQE0QL2QLN!$M20!=#94!s=$!<xT'SNT!s=-!<xU%74O5SNU!$Lm1!#9l-2HQ:5!$4`2!s:$!#9l$V!#9lfAn!#8>B6h!#8-+V!#9dfAn!#9dS2H!#9d6W!#9dKn!#9d+n!#9d%X!#9d%Y!#9d~!#9d~!#9dm!1\|$!#9d~!#9d~!#9d/!1[Q$!#9d~!#9d2n!#9d~!#9d%nO2Q!zh'!#9d/VQNW!#9dK!{l&NX!#9d%Z!#9d~!#9db!+YXI!+YJ$!#9dv2HO2SN[!#9d+[!#9d^!x0$Z!#9dEQE0QNTQNU!#8f;1nQ:q!#8f1!s:%!#8f$R!#8ffH=!#KTH1!,TN,SN\!#8nfH=!#8nS!Da-$!#8n2]!#8nKo!#8n+!:GU%N^!#8n%_!#8n~!#8n~!#8nmH=!#8n~!#8n~!#8n,H@!#8f~!#8f4o!#8f~!#8f%oO2Q!z`'!#8f/\QN]!#8fK!{d&N^!#8f%`!#8f~!#8fb!,-tI!,-f$!#8fv1nO2SNa!#8f+a!#8f^!x0$`!#8fF!#8];up+077!#8_2!s<&!#8a$Q!#8af>^!#8aI!8,j,SNb!#8af>^!#8aTu!#8a6c!#8aKr!#8a+!8[S$SNd!#8a%e!#8a~!#8a~!#8am>^!#JQ~!#JQ~!#JQ3!?cz$!#8i~!#8i2r!#8i~!#8i%rO2Q!zh'!#8i/bQNc!#8iK!{l&Nd!#8i%f!#8i~!#8ib!z[%;F!;g9$Ng!#8wG!s[%Ng!$%#~!2Yi$Nh!#9&+h!#9&^!xI$f!#9&E!#]N$2!#]N$3QLM!#9;4g04iKQ2VQMwQ!0=/$2hQ48QHM!y:$6O9!s}5QL3!sy%5QLLg04jaSNiQ1=QL4!'HH/:!'HHe7!'HH-4Q!'HH-7!'HH8NQ!'HH-7!'HH:L7Q!'HHONjg04k?SNkQK1Q3v!wE$1Q1UQ3xO1SNlf<Q3vO!0@g$=QNl!&Pi$N!v6&NlO!'FA&NlQ1=!s@%f0Q3yO!8vs$r!'Gp-NlQ3y!'Gp&xO!'Gp0Nl!'Gp'3y!'Gp0Kof0!%1^%k!wi$9QLKQ!wd&!5+x&NjQ!u<&{!u<&L8f<Q3{!u4+L8!u4$L9!u%&Kq!u%/Kj!u%+!sU%KqO2QKp!tI2<QLJ!tI':!tI4}!tI';f<Q3}!tI,;!tI%<!tI's!tI0k!tI3sO2QKr!tI2?QLI!tI'=!tI341!tI'>f<Q41!tI,>!tI%?!tI'u!tI0l!tI3uO2QKt!tI2AQLH!tI'@!tI4!$Mk$1Q4;f<Q43!tI+4;O2SNmO6QLA!tL&4;!tL/4;!tL+NmQKv!tD2CQLG!tD'B!tD4=!tD'!ug$=!tD,>O2SNnO6QLC!tD'>!tD0>!tD,nQKw!tD2EQLF!tD'D!tD4@!|1'wf<Q4@!tD+1wO2SNoO6QL!Da-$=Q1w!tD/1w!tD,oQKx!tD-4BQ4Jf:f1g04lCf!~'$!HDQR4FQ!HC>0Q4HQ7Pf0O5O2i542HrpB015!FBN$0O4!s$Gi553HmspB2!EWz&9i564__rc!s:$6!sy$5i574Hinv!s4$7!ETc&1!ETc$10!ETc'!tI$9i583Hf!t\%8!sSE92HR!sR$9!sRC!s+$3!EV21!sL$13j000i5:1e!u-$:i5;5Hacc!uQ%;i5<4Hac!uK%<i5=4Hsok!s4$=i5>3Hfb!s3$>i5?3Hv!s3%?i5@5Hpin!sk%@i5A4Hsc!#@O$Ai5B4Hsc!#@c$Bi5C3HB!sA%Ci5D3HB!s@%!GB&X6!+i&&!@n,96!@n,a6!@n,%6!@n,B6!@n,J6Zp+06!@n,A>~!'RmG6!@myC6\!sR9!+<GF!@mymei5E3F!E2z$5Ei5F3F!|A&F!{2+0!{^;G3F6!s`%G!{_?!}J%H3F88!sS$Hi5I4F1!E4{$5I!|nEJ4F1!E6q$5J!sTEK3F8!s3$5K!tdEL3X!us&Li5M3X!us&M!usEN3X!us&N!t5EO3X!us&Oi5P4X!us'P!uEEQ4X!us'Q!sTER3X!us&R!tdES4Q2!ut&Si5T4_!E6<%5T!uuEU3_!E6V$5U!#4}6!sS1V3_!E6w$5V!sSEW3_!E79$5W!ufEX3_!E7Z$5X!t$EY3_!E7t$5Y!t$EZ3_!E8=$5Z!sSE[3_!E8W$5[!tUE\3_!E8x$5\!sSE]3_!E9:$5]!tUE^3_H!x0%^!t$C!s+$7!y:C!sr%i5_4HSPL!s4$_!t$+0!t$G!sL7!z<%`3Z96pB215`i5a3C24!s3$ai5b3C!%]^$5!#:e$bi5c3C!%]d$5ci5d3MZm!s3$di5e2T!s?%e!vq%i5f2A!y%%f!tyCi5g2A!y$%g!uMG!wJ,!sL@!wCR!xk=h2A!xj%h!sREi2A!xi%i!sR?!xC+\i5j3SST!s3$j!t,Ek3SPB!sS$k!uTG!vH-1!vH~!vH+l3SSS!sy$l!sSEm3RTC!sS$m!vJH[i5n2MP!s2$n!t,Eo2M!tY%o!uzH\!vn~!vn\p3Hsc!sy$p!sS'!#9><q2H!vm%qi5r3HG!#G3$ri5s2MF!s2$s!t@Et3H!Ff$$5t!sSEu3HRD!sS$u!sSEv3HR!tn%v!sSC!sF+!~=?Z!sLH[!sLH\!sLH!xk~!xk1!x>%w3HS!#:l$wi5x3HRZ!s3$x!tzCi5y2H!#3'$y!yL+!#8N;z3HszpB215zi5{3Hh!#LJ${i5|5R!E1F$215|i5}3C!sB&}i5~5E!E1b&5~pB013`!te7!#Me$!s[$:!sn%!sg&602SGpB2!F$6%60i613WG1!s3$!#<W%!vl%!vL2!uj;622W!zv$62!x:G60!sLC!wfD632DA!t~$3i644Wlbs!s4$4i653HHI!s3$5i663Hfl!s3$6i673HFK!s3$7i683HKF!s3$8i693HIN!ti$9i6:4HOUT!s4$:!uqE;5Hstrm!sU$;!z<Ci6<3H!#9:$6<!sSE=3HH!~A$6=!sSE>3HPV!sS$>!sSE?2HW!sR$?!sRE@2HS!sR$@!sREA3Hsp!sS$A!x2EB2Sc!sR$Bi6C2Sn!s2$C!w9ED2Bx!sR$D!sREE3Rh!t3%E!zYG5}!uZEF2R!sx%F!sREG2C!sR%G!sREH2R!uy%H!sREI2C!sR%I!sREJ3Rxl!sS$J!sSEK3C!sS&K!sSEL2Re!sR$L!sREM2C!sR%M!sREN3Cos!sS$N!sSEO3Rt!}5%O!sSEP3C!sS&P!sSEQ2Rt!sR$Q!sRER2C!sR%R!sRES2G8!sR$S!sRET2G1!sR$T!sREU2G!s2$6!#QE?!#CY&3hi6V3Had!sY$Vi6W2H!zj%Wi6X3Hgz!s3$Xi6Y3Hpb!s3$Yi6Z2H!~?%Zi6[2E!#8E$[i6\3P!EdK$6\i6]3P!Edy$6]i6^3P!Ee\$6^i6_2P!#8R$_i6`3P!Edj$6`i6a3P!Edj$6ai6b2P!se%bi6c3HX!uy%ci6d3HX!t4%di6e4H144!s4$ei6f4HFR3!s4$fi6g3HAF!s3$gi6h3HDI!s3$hi6i1!u\%ii6j3lf!w|%ji6k5regs!t'%ki6l1Y!s1$!{s$4Ji6m2m!tU%mi6n4reg!z`%no").
Qed.

End Walk.
End FXG.
