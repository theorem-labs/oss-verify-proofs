(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,             ):                (         ) with the AddrA qualifier wrote no change:
   the text holds no image value. Relabel only: the statements are the 11-15 ones. *)
(* reloc14 257b170bc5e5312cf9d56203989bd379 *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): the first trip's crc32 return
   (+0x12e4) [t1c_blk]: strm->adler := the crc, gzindex += copy, on to the inline flush_pending (+0x1324,        's
   DflA6a_U.ifp_extA). On DGzA_1's kit, the EXTRA head (                     ) and DGzA_9's spill cells. NEW. *)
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
Ltac2 kr_t_DGzA_E () := KReplay.lz_vm "#%4gC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!s}g:!tv&A6a4AF6a!wb25Logic3and!v5i!u<+5FRMSD!syp4SPL!sxq7SPLD176!s{v44!s{g6DGzA_95EXSP0!sws1!swn6EXSP2!yt92eq00C8!~PUPropExec4getrK!#3~C!#5;=1Z!#54-!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!sC=add!sC=div!tiY8DSLayout6p_strm!t1=po!u0=2le!w=@1!s`>tC!#8Uq:ds_gzindex!#82p<region_facts!w5b8p_wind!vr>3mul!v9s9ds_w_size!yDepre!z2fhead!u\s<ds_hash!u_g=p_pending_buf!txs>ds_lit_buf!tz^Z!vm'zp_out!yh<6of_natC!#Bw;length!}Ftcs_out_rev!t%s7ds!#4d$!yXscs_avail!vn$!w\a5zp_in!tpf6ZIface7arr_len!ujs8cs_input!#=U9x00I!v$U4LibA5ExecF7mstepsF!#E:h6Segs6a8s6a_segs!#?A_mkst!tcn7s6a_rom!yPY6MemRel9!s7$_outK!}g;4list02!#N$;4prod00K!sFA1!t-B1!z$s;set!#=8'!{+sset!~qx:cset_adler!#HQr!x/>bool00!y^Y9!#EL$Tac6reg_inK!t5A2!#Adp5dsh_K!#Qtq6dka_fr!txq9dsh_flush!t|whiC;!s|a7!#9?$A:HIGHMEM_LO!y$V3D6S@DeflSlow6_1_free6wf_lbs!vnq6dsh_w!#MBY7BitsLib2BR!tdq2Fd!swrRZ!#Hnw!#J5$!#A`up!#B`yhead!#;1_5cells!#4M;3nat!#Th3!sE21!#B?qge!#C~b;zsl_scalars!sqb9zsl!#Bz$!{$g!x-$BlkApi6a:zsl_outA!#bGh!~c-RZmisc!s{q3CST!uyt5rod!uts3GDo!{y`6mappedC!#f#7no!#DB<!#j|&2!#6}`6BR!#Lj]!#SD&;d!{jd!sq':dsl_arrays!~If9TreeM!s0$tree_len!toc9dsl_pendA!sob8dsl_SIZE!zQg8RtCellsA9rt_c!s0$!#?ucShadowA4shz0!#?oY3DS68ds6!u^%!#5t`8z!vN'!uOj3shz!src6StackA8stk_!vF$!x:b5AUB218Ck6aStmt<ck_tabs!t&h!#F414rwin!szr!#di%s_amem!#G6j8amem_rng!#7bp8!#6y$_iC4!#_/%9micromega;ZifyClasses;rew_iff_rev!#7N2Peano2lt!siB5mkrelI!#@h?0!#`^24Znat5Nat2Z6inj_lt!#o;72eq!#k>4!sb-9is_nonneg!ts69SatDivModCZ_div!sP&!sW'!#b@:>pow_po!t#'!#\87!#p{$0!sj<:pow!sf+!tg4:ZM!vg,!s_$!x^$!$#U=!#Wk$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#WvA1!sxA=!sx0C!xo<4find!#jR;3fs!#jo,5Lists7ListDef3nth!#TW^!#Ew%_free3ZRF!tS=snd!#z[@;bv_unsigne!#Rdg6DKitDA=ds6a!#`Y&D!#Fo_4cellK!~OM2!zWD5Psatz06!sOK2!tLN1!#3U?3!sD@2!#3UE8!sJF5!}QI3!~CE4!sIE!u'G!t8F!sIF7K!|]:6Forall02I!y~Y!#d=$8sidecond!#e,Z!sn+c_deno!#M9Y!#es+3mkE!~8=app!t/c6NoVals!smc2F!#hVc3F0'K!x'i5!snY!$0X,4expr0:!snj3!snj2!snj1!w-j1K!$E9?5Instr;branch_!sX&!tHi3!sn`6!#K7$0!$:=g9!#P#$Sym6sh0_rd!#5cE6!#|58or!$:d`3rdnC!y9c2ed!#\-C1!$Jz:?!s<26BvBase=bytes_le_to_Z!#NPqapart_ij!upZFillWinMem5!sp$!#Bsj:zr_!#R7%!#5qb=symex_read_le!#a,78eq_ind_r!#>6H!$;z<6modulo!sF<9mod_small!#QuA9and_morph!sOB6eq_iff!uM9!#SI$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#TGDapp!v@<7div_mo!$B/<=mod_pos_boun!sMBneg!sM25!u&%PreOmega1Z;div_0_r_ext!sL>mod!sL'!#FsJ5!sOK7!sOK!#D{>3Pol!$H0A3!#6ZE7!#DtD5!#6}75False!$/8-!#E981!#DI_9scs!#DJh=!t^%_of_rev!#[,73and!t~[!t7,7pins_okI!#?dh0!#:Advv!uJc8vb_go!#Fxe8f!soj7rg!so$I!#@hf!$TxmE:sh_top_leS!{``7flat_ok!sk`6sok_ok!#?fJ>Riscv!sE+8store!tR\!ws,>!#=$$!su'!#3V2!#f`%e!#evEe!#9cA7!#go%!#=G<to_na!#3Tc8!z=&!{-W!$Bf,6acc_in!ska<rng_acc_litZ!uOY7!uO%F7accs!x_\!sl'8run_accs!#K=_3cfg01!~>`5aview!$=Kd;entry!$iB$!v9a<!{p$F!#eK%!uR_9sym!$j|%!vCa6s!uT$00K!slg!tZa!uK-!#\A`3run!$n2=N00!#fc@5bv_eq!#7g`regs!#7gd_reg!#;tdchanged!sndsr_pi!#NaZ!}L'sr_id!v5ainv!vyc4s_pc!sh`9mem!#Es^!v-+_log!#WpU7CatExec6wbytes!#VdRZ_to_le_!sc$!#{>9x!#I6[!#nI$@!s7$_out_!ts&!st_>!st,refl!vQ^D!$_F$_!uz0!u`asub_franges_hereC>!stT!#E&:3FXG4Walk>DI_s!$T_'E!#t,m:!t$%topD!s|n<!s|%adler!s~pAF!yf&_ZD!#XY76!#[$$!xA`:in!x@'!u2oframe_keep3D!y;w!t/&spill!w;o>!s~$144!u2$!u1x?!t1+!u4&!t2v;!t%$!u:&!y5X<BuildTreeLibBcell_write_same_!$lD3!#bQ+tra!#<&a6s!$L~]!#=^+:!$\t$_sub".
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
       (addr! (AddrA.f_deflate + 0x1330)); (addr! (AddrA.f_deflate + 0x2484)); (addr! (AddrA.f_deflate + 0x259c));
       (addr! (AddrA.f_deflate + 0x22d8)); (addr! (AddrA.f_deflate + 0x236c)); (addr! (AddrA.f_deflate + 0x2b78));
       (addr! (AddrA.f_deflate + 0x2bb0)); (addr! (AddrA.f_deflate + 0x147c)); (addr! (AddrA.f_deflate + 0x29d0));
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

(** * The first trip's crc32 return (+0x12e4, a0 = the crc): strm->adler := a0, gzindex += copy, on to the inline
    flush_pending (+0x1324). zlib 1.4 (                  , a14.dis +0x12e0 .. +0x1330): the call is crc32_z; on its
    return s10 := strm + 32 (SP + 208), s1 := S + 24 (from s3), s8 := strm + 24 (SP + 144); &s->pending_buf_size goes
    to SP + 72 (EXSP2's first cell; EXSP2a's &strm->adler is at SP + 48) and the copy is read back from SP + 24 *)
Lemma t1c_blk : forall regs m1 m Y (regs0 : bvmap 5 word) lft c v,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  EXSP0 m -> EXSP1 m lft c -> EXSP2a m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 9 = zw ((p_strm p + 96) / 2 ^ 3 + 2147450880) ->
  getr regs 22 = zw (p_strm p + 96) -> getr regs 19 = zw (S + 24) -> getr regs 10 = zw v ->
  getr regs 8 = zw ((p_strm p + 56) / 2 ^ 3 + 2147450880) ->
  0 <= v < 2 ^ 64 -> 0 <= ds_gzindex Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x12e0)) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x1330)) : word) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) (ds_gzindex Y + c))
    /\ AF M /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M) /\ SPLD144 p sp M
    /\ EXSP0 M /\ EXSP1 M lft c /\ EXSP2 M
    /\ getr R 9 = zw (S + 24) /\ getr R 24 = zw (p_strm p + 24) /\ getr R 26 = zw (p_strm p + 32)
    /\ (forall r : reg, reg_in r [9; 10; 11; 12; 24; 26]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_E ()) [] "#@z$p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nQ1>g005NS1CQ!s%$g005lS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg007=S1Ef6f5f4O<g008TS1F!sY>Q1Ef6O8g009hS1Gg00:CS1H!sF$f7f5O3Q!s<$;VS1I!sn,5flush!sL&O5g00<hS1J!sG%!s;%3O2O2g00>=S1K!tL&spf8O3g00?RS1L!sT,9!s;$@cS1M!s;,:f7f6!t&$B4S1N!si,;!sT$CFS1O!w%%C`S1Pf>g00DaS1QQ!x3$EDS1R!wy/Sg00EbS1Tg00F>S1UQ15Q1SO2dO3!tx$FaS1Vg00GeS1W!t9$Q!sh&!s%+1!s+$!y?$XO1!s$%S1Y!s,%ZO2S1[O1S1\O3Q!tk$Q1Pf?Q!ta$!sr'1Q!yS%]O1S1^O1S1_Q1TQ!t]&_!t]&Q1V!tK4!s%D1!s%O!v4&`O1S1aO1S1bO1S1c!uL'!s$KS1d!s,%eO1S1f!uo/@!uo-!ud$g!u_-g!u_,g00HBS1hg00H_S1iQ!s1$I<S1jp,1pO1!v$7!u8,kO1S1lO1S1mO1S1nO1S1oO1S1pO2S1qg00JBS1rQ1S!sn$!s_,sO2S1tO2S1uQ1eO2S1vO1S1w!u:/A!x'4!xk$xO1S1yO1S1z!uJ-z!x'/qO1S1{!sr/B!sr-1!v1&|O1S1}!sj-}!sj/hp,!u+&!uQ$~O2S20O1S21!s~/C!s~-XO1S22!sv,22!sv,f<O!s^0D!s^-8O1S23!s^-3!tV0Q!w\$Q!wW9`O1S24!vr$25O1S26O2S27Q!vz$28!vz%29O1S2:!#3V&J_S2;g00K;S2<f>O2S2=g00KYS2>f>Q!wu,;O1S2?O2S2@O2O2Q1GQ2;Q2<g00L5S2AfCO1O2Q2>Q!s2%!sa-bO1S2BO2S2C!sa0fA!sW$fAQ!s?%g00MP!#6aB!#5H'ra!#6;-p,2HHO<Q1G!t,%p,1K!sF$O2S2D!s7$2sp!tc-cO1S2EO2S2FO2S2GO2S2H!se+Q2<p,1SO2S2IQ2;!xp/!{c2!s+/xO1S2JO1S2K!}U42LO2S2MQ!t=%NO2S2O!t='>!vf%NkS2P!xG%O2!tD%Q!s7'g00P3S2QQ1Sg00PPS2R!v/$O1O2S2!tw$T!t&$O2S2U!u>/g00QjS2V!t#3!s7&Q!sc%W!sc+X!sc2S0S2Y!sc3!s7&Q!t_'T6S2Z!t_-[O2S2\!sz+]!sz2USS2^!sz'S2_!s}'^!s}+g00V`S2`!sz&!w@$7!sT%aO2S2b!vg&cO2S2d!t,/!|'+O2S2e!t$&!|?2!|,%fO1S2gO2S2h!st&iO2S2j!t{2X?S2k!zA$!ux/!s8'!#5{$YES2lg00YeS2m!#>o$ZEg00[`S2n!v6'!t`$oO1S2pg00]8Q!sA2qO2S2r!vS+s!tS/^US2t!tS->!tS$!s8'g00_ZS2u!tH%`l!t$3vO2S2w!t$+xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30!}^&HQ30g00bES31Q1>Q1>Q31Q1BQ1B!s/,1Gg00b_S32g00cgS33p,3RNGg00e;S34p,2fxfMQ1QQ1<!|S-1!s/-1!s81!s%/|!|O$35O1S36O1S37O1S3!#CI$39O!#;Q43:Q1TO3S3;fKg00f<S3<O5Q!tW'2!tW:!tT-!s}9=!s}&>f1Q3<O5S3?O4!ut%gOS3@g00hVS3Ag00i6S3B!#Dk$O2S3Cg00iVS3D!s9%Q1[Q1EO4g00j6S3EQ3CO1S3FO3S3GfLf0O3!zC$!#EGJQ1Ef0f1g00jVS3Hg00l2S3IfJg00mKS3JQ2nfJO1f!xo$!yQ$A!s6$GO2O2!#65%!#EuB1O8S3K!|'&!#Eq&1fI!tz&!#El91O5Q!#Eg-1O3O2S3L!yv%!#Eh-1O3S3M!s<$L!sV0S3N!s<$!#Ej,1fHfGO5!wB%nfS3O!u3-!s\$4S3P!s\$!#<T&2!#<T&g!x4&QO2Q2!t,$R!sO9~!sO&S!#<l+!#3M'!|3$TO1S3UO3S3V!sh9!#@;'kO1S3WO1S3XO1!s}&Y!s}6RQ1:O1S3ZO2S3[O1S3\O3S3]Q16Q1!{g$^Q1Og0107S3_g010WS3`f0Q3AQ3^Q3Q!s/&!tN%22!t9&a!s=01RQ1x!tU&!s?4l!s?13S!s/'YQ3EQ3^O1O3!s$,S3bO2g011^S3cO3S3d!u|,4f1O2S3eQ1PfOf1O2O3!#N$$i201rpB1120!z=$!s$6i213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2f0!#4R$Q1GQ2OQ2~Q!#4V?Q32Q!#4L&!~n+QQ3;fO!~0$Q!~0&Q3@Q3GfP!}@[Q3HQ3IfNQ!}1%NO1fJ!}1-NO1fK!}1,!|d6MO3Q!|3'!{{%!{k7LfK!{k$Q!{R%!{/%!zK%3]!w|$!wV'!wM%S!wM/!wHA!wA'!w<'!w7/!w-$1GQ2UQ2}!w7VUQ3;fS!w77T!w7bR!w7&RO1fN!w7-RO1fO!w7@Q!w7HPfO!w7PW!w7i!w-$1GQ2XQ2|!w7VYQ3;fW!w77X!w7bV!w7&VO1fR!w7-VO1fS!w7@U!w7HTfS!w7P[!w7i!w-$1GQ2]Q2{!w7V]Q3;f[!w77\!w7bZ!w7&ZO1fV!w7-ZO1fW!w7@Y!w7HXfW!w7P_!w7i!w-$1GQ2dQ2z!w7VaQ3;f_!w77`!w7b^!w7&^O1fZ!w7-^O1f[!w7@]!w7H\f[!w7Pc!w7i!w-$1GQ2jQ2y!w7VeQ3;fc!w77d!w7bb!w7&bO1f^!w7-bO1f_!w7@a!w7H`f_!w7Pg!w7i!w-$1GQ2sQ2x!w7ViQ3;fg!w77h!w7bf!w7&fO1fb!w7-fO1fc!w7@e!w7Hdfc!w7Pk!w7isQ2xg012>p!#\Ac!#VW%E!#UU%Ep,1KO2O2g013R!t,^AO<Q2>!sw+g014h!t|j!sO'O2S3fQ2;!s6'Q1R!#dj$3gO2S3h!tD$6@!u;b!tD$g017VQ!#ky%!uH%S3i!vR$!s9$!#_d,1Q2JO1S3jO1S3kO2S3lO2S3m!t\$8i!tC$g01:8!v+aO!#bK&1RQ13O1Q!#\?'!#c1%!#\N+!ti+9O1S3nO2S3oO2S3pO2ff!|hQmflfk!v3$g01;MS3qQ33!#ar3!#au4!s//!s%%lO1S3r!#W'0s!s,%t!#WE4u!t2:1Q!sT7v!t`=!#XQ$s!sZ3!s^%wg01<N!uy>O6S3x!vG1Q2afmflO;!v2%=_S3y!voNnfmg01?0S3zflO1g01@JS3{!s2&AbS3|flO1Q2nflO1O?Q1!#T;$CQ2R!s?%!#d['3!sB-Z!sB%Z!sB-!s?%`!s?%!yB+3!#3s$!#7[UsQ3;fq!#7[6r!#7[ap!#7[%pO1fl!#7[,pO1fm!#7[?o!#7[Gnfm!#7[Ou!#7[g!|9%3uQ3vQ3wQ!y^7ofn!y^$Q!yYPqfpQ3zfoO1Q3{!s,%|!s,$2nfo!yJ4o!yJ>o!yJ;o!yJ8!twSrfqQ3zfp!tw%!s,$|!s,$!xZ%!tw2p!tw>p!tw;p!tw5!{AVwQ3;fu!{A7v!{Abt!{A&tO1fp!{A-tO1fq!{A@s!{AHrfq!{APy!{Ai!xtOtfsQ3zfr!xt%!s,$|!s,$2nfr!xt4s!xt>s!xt;s!xt5f1!ttQvfuQ3zft!tt%!s,$|!s,$!x'%!tt$g01C:S3}Q33fv!#t}'!#=#&g01D=S3~g01D\S40O1Q2uQ1CQ3zfuO1O2g01E;S41!s:/O7!wq$!sy'!#tw&1SQ3~Q3~Q40O1O1S42!sr'{!s^%Q!sm&{!sm8Y!sm,!s`,|!s`1|!s`-g01FMS43!se%!#fA&!vH&1SQ2n!sS$6!sQ%GXS44!sQ$!sH$!sD'!#mT$1HaS45!sA2!#}7$1J=S46!wZNwfv!sh'<g01KRS47!sL$!v]&!uu&!uB&!sQ'5!{'/!~kV|Q3;fz!~k7{!~kby!~k&yO1fuO!~k,yO1fvO!~k?x!~kHwfv!~kP~!~ki!z4$x!{v4!z}'!{l,w!z>/!s5&!zx/y!{g0!{Z/x!{Z1x!s`6!{Z:!s`0|!s`/!{U%y!{U9x!{U&Q!{P%y!{5+x!{P&Q45!s<2!y0$!{FPzfy!sc'<Q!{A-x!{A%!s,$!u%$!sL'!{A1!ut+z!vV<y!vV1y!vV3z!vV<!s`0|!s`/!vV%z!vV9y!vV1z!v@+y!vV-!s<1!vVU{fz!sc'!vV0y!vV%!s,$!u%$!sL'!vV-!~oUp+01AQ3;f~!~r6p+01@!~ub}!~u&}O1fyO!~u,}O1fz!u+$!~u;|!~uH{fz!~uOp+01C!~xn|!z\<{!z\1{!z\3}!z\<|!z\1|!z\3}!z\9|!z\1}!zF+|!z\-!s<1!z\U~f}!sc'!z\0|!z\%!s,$!u%$!sL'!z\/!ur+~!ur<}!ur1}!ur3~!ur9}!ur1~!u\+}!ur-!s<1!urT!{t%~!sf'!uu0}!uu%!s,$!u+$!sL'!uu+!}QYEQ3;!zq$!}T:D!}Tap+01B!}W%!s1$O1f}O!}Z+!s9'~O!}]>p+01A!}`G!v]&!}cSG!}cm!#5B$!z8:!tm$!z;0!s8+!z>-!vO%!zA7!u~%!zD/!sR$!z1'!sE'!zJ&!sB8!zPXC!ta%!sl,!zV/!s:&Q3{!s0+|!s0'!sX,!zb,!u]/C!u]<B!u]4C!uA/B!u]1!sB4!u]XD!ta%!sl,!u]3B!u]+B!u]+B!u]+B!u],!}?YI!}?&G!}?:H!}?eF!}?,FO!|=$BO!}B0!s<&CO!}EBE!}EK!vs%!}HSK!}Hh!y~+E!y~<D!y~4F!yb/E!y~1!sB4!y~X!x;$F!sl-!y~3E!y~+E!y~+E!y~+E!y~-!u//G!tk/F!u/1!sB4!u/XH!sq$!sl-!u/3F!u/+F!u/+F!u/+F!u/'!|,YM!|,&K!|,:L!|,eJ!|,,J!{o%F!|,1!s<&G!|,CI!|,K!vq%!|,SO!|,i!yP'I!y4/H!yP1J!sB/I!yP[K!v|%!sl,!yP3I!yP+I!yP+I!yP+I!yP+!tf+K!tf/J!tf[L!sq$!sl-!tf3J!tf+J!tf+J!tf+J!tf%!{6YQ!{6&O!{6:P!{6eN!{6,N!zx%J!{61!s<&K!{6CM!{6K!vo%!{6S!$?1h!y/%M!y//L!y/[O!v]%!sl%M!y/6M!y/+M!y/+M!y/+M!y/&!tHV!~?%!w|,!tH4N!tH+N!tH+N!tH+NO1O5!zOYU!zO&S!zO:T!zOeR!zO,R!z9%N!zO1!s<&O!zOCQ!zOK!vm%!zOS!$BIh!xiSR!uP$!v>&P!xi$1Gg01LdS48!v<&Q1G!s{&!s6+Q3@g01N;S49!t2A!t$&QO1O!su$S!sj%3!t4%OMS4:!s8$Q3ip,1KO3Q1=g01PQS4;!v@$A!u@%f0O1g01PjS4<Q1@O1S4=O3O1S4>Q!sP+!yG$1O1Q!sB%!vi%i241x!vn$4!v\%!{B2R!{B+R!{B+R!{B+R!{B]Y!{B&W!{B:X!{BeV!{B,V!{+%R!{B1!s<&S!{BCU!{BKT!su%!{BR!$FTe!sb%f0Q!zU%T!zU2U!zU'Q!zPJT!zP'V!uv'1GQ!zK%U!zK/Q!yw2W!yw4!yr0!tb/V!tbSU!tb'W!se%!tb-V!tb?X!tb>!{T2V!{T+V!{T+V!{T+V!{T]]!{T&[!{T:\!{TeZ!{T,Z!{>%V!{T1!s<&W!{TCY!{TKX!su%!{TR_!{Tm!yc,X!ycSX!yc'Z!ui'!yc+Y!yc?[!yc?!tPPY!tP'[!wc%!tP-Z!tP?\!tP<!{32Z!{3+Z!{3+Z!{3+Z!{3]a!{3&_!{3:`!{3e^!{3,^!zu%Z!{31!s<&[!{3C]!{3K\!su%!{3Rc!#7am!yQM[!yQ']!u0$!yQ/]!yQ?_!yQ=!sg+^!sg?`!sg:!z82^!z8+^!z8+^!z8+^!z8]e!z8&c!z8:d!z8eb!z8,b!yz%^!z81!s<&_!z8Ca!z8K`!su%!z8Rg!#>sn!xh$`!xh?c!xhIa!xh+a!xh+a!xh+aO1O5g01QL!$>FB!tA$!w4$fb!#HC&RQS4?!s_/!sK%!xJ'!wa$8!sQ%S\S4@!#YB%!sH%!sD$4!sD%TfS4!x9'!s8%V=S4B!sV-p!sV,!ys$!to'+01c!||/!t&$g01WFS4C!s?0!%$|,a!vo8e!#A`?!s$'!sx$!uk4d!uk/c!uk$Q!uf+d!uf'c!#[|%!x-%!#;g$!u\+d!se,!u\7d!uC/!sx$Q!uW1d!uWDf!uWF!~dYj!~d&h!~d:i!~deg!~d,g!~N%cO!~d0!s<&d!u>$!~d>f!~dKe!su%!~dRl!#Ruh!yx4f!yx/e!yx2g!yx'f!yx/f!yx2g!se'f!yx8g!yd/g!yx6g!yxDi!yxG!u//h!u/'g!u//g!u/2h!u/'g!u/8h!ts/h!u/6h!u/Dj!u/D!|#Yn!|#&l!|#:m!|#ek!|#,k!{i%gO!|#0!s<&h!u>$!|#>j!|#Ki!su%!|#Q20!|#i!yP'j!yP'i!yP/j!yP2k!yP'j!yP8k!y</k!yP6k!yPDm!yPE!tl+k!tl2l!tl'k!tl8l!tX/l!tl6l!tlDn!tlB!{<X22!{<%20!{<921!{<eo!{<,o!z~%kO!{<0!s<&lO!{<Bn!{<K!w9&!{<R4!{<i!ya%!y52o!y5'n!y58o!xy/o!y56o!y5C21!y5C!t]-20!t]'o!t]720!tI-!sR$!t]220!t]D2!#]B@!zjX6!zj&4!zj:5!zjd23!zj+23!zT%oO!zj/!s<&!y0&!zj=22!zjJ2!su&!zjR8!zji!x~'2!x~&21!x~83!xj/3!x~63!x~D5!#cBB!tB34!t-/4!tB64!tBD6!#\=>!z@X:!z@&8!z@:9!z@e7!z@,7!z&%3!z@1!s<&4!z@C6!z@K5!su%!z@R<!$>Dh!xc16!xO/7!xc67!xcD9!#azA!sn%8!t&68!t&D:!#[%<!yeX>!ye&<!ye:=!yee;!ye,;!yO%7!ye1!s<&8!yeC:!yeK9!su%!yeR@!#5#h!x7$:!xK6;!xKD=!#`ND2<!slD>!#Zi:!y7XB!y7&@!y7:A!y7e?!y7,?!xy%;!y71!s<&<!y7C>!y7K=!su%!y7RD!y7n>!x5DA!x5:p+029!%T^C!wy$!#^m&XNS4D!sz$!#^O&YeS4E!#<h%Ap!#]{$[2S4F!#Lm%!sB+!$cj+2S!sB5V!sB>!%a['[!sB5!uq-!sB3!$C~&g01\6S4G!sG%!%Y-$2;!%_`+f1O2S4H!%_w$f2!s5%IQ2rO2S4J!%e+$f2O2S4Kg01]>S4L!t2&Ff4f3O4!vr%S4M!v{+000i254len'!w1$5i262P!s2%!$lw%^JS4N!tz,!%tN&EO2S4O!s6$!wD$O2S4P!u0$g01_ZS4Q!wD,!uB-t!uB0RQ2;Q4IQ2wO2S4SQ!th1!t`%!tZ/a6S4T!wk5!#3x$T!w05!s?1!%cH'2qO3!vM%Q2vO2S4U!sK&B!to,Q2v!{^'!{X;!#9wZG!#3f%E!#3f9F!#3fdD!#3f+D!#3P$!%o'%!#3f&!s<&A!u>$!#3f=C!#3fJB!su%!#3fQI!#3fh!~H$C!#Od%!|g'D!#:/$!~>3D!~>>D!~>>D!~>>D!~>>D!%^++!~914HQ4JQ4KQ!}]+I!}]1V!{s>Q!}J+DQ4OQ!}1&Q!}+%D!}+/4RQ4SQ!ssBT!v853!s?0!|c9D!|c3!|X+E!|XS!vQ/E!x$9E!x$>E!x$>E!x$>E!x$>E!x$MJ!x$1W!x$HE!x$5E!x$6W!x$EE!x$;E!x$;E!x$<F!x$P!#5XXK!#5X%I!#5X9J!#5XdH!#5X+H!#5B$DO!#5X/!s<&E!u>$!#5X=G!#5XJF!su%!#5XQM!#5Xh!zr'G!|I9H!|I>H!|I>H!|I>H!|I>H!|IMM!|I1X!|IHH!|I5H!|I6X!|IEH!|I;H!|I;H!|I<I!|IQ!vO/I!wg>I!wg>I!wg>I!wg>I!wgMN!wg1Y!wgHI!wg5I!wg6Y!wgEI!wg;I!wg;I!wg<J!wgN!#50XO!#50%M!#509N!#50dL!#50+L!#4r$HO!#50/!s<&I!u>$!#50=K!#50JJ!su%!#50QQ!#50pK!|0>L!|0>L!|0>L!|0>L!|0MQ!|01Z!|0HL!|05L!|06Z!|0EL!|0;L!|0;L!|0<M!|0O!vM/M!wI>M!wI>M!wI>M!wIMR!wI1[!wIHM!wI5M!wI6[!wIEM!wI;M!wI;M!wI<N!wIL!#4QXS!#4Q%Q!#4Q9R!#4QdP!#4Q+P!#4;$LO!#4Q/!s<&M!u>$!#4Q=O!#4QJN!su%!#4QQU!#4QpO!{j>P!{j>P!{j>P!{jMU!{j1\!{jHP!{j5P!{j6\!{jEP!{j;P!{j;P!{j<Q!{jM!vK/Q!w'>Q!w'>Q!w'MV!w'1]!w'HQ!w'5Q!w'6]!w'EQ!w';Q!w';Q!w'<R!w'J!#3mXW!#3m%U!#3m9V!#3mdT!#3m+T!#3W$PO!#3m/!s<&Q!u>$!#3m=S!#3mJR!su%!#3mQY!#3mpS!{L>T!{L>T!{LMY!{L1^!{LHT!{L5T!{L6^!{LET!{L;T!{L;T!{L<U!{LK!vI/U!ve>U!veMZ!ve1_!veHU!ve5U!ve6_!veEU!ve;U!ve;U!ve<V!veH!#31X[!#31%Y!#319Z!#31dX!#31+X!~s%TO!#31/!s<&U!u>$!#31=W!#31JV!su%!#31Q]!#31pW!{->X!{-M]!{-1`!{-HX!{-5X!{-6`!{-EX!{-;X!{-;X!{-<Y!{-I!vG/Y!vGM^!vG1a!vGHY!vG5Y!vG6a!vGEY!vG;Y!vG;Y!vG<Z!vGF!~MY_!~M&]!~M:^!~Me\!~M,\!~7%XO!~M0!s<&Y!u>$!~M>[!~MKZ!su%!~MRa!~Mq[!zhMa!zh1b!zhH\!zh5\!zh6b!zhE\!zh;\!zh;\!zh<]!zhFg01bJ!ydC!&1jCg01cfS4c!$g=&2S4d!tp$c!#k=&2S4e!s8%!uW02S4f!s='!&gn/4g!s='!#CY,2S4h!s='!v'-2S4i!s=&!xU/2S4j!sQ$!v=/2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2S4q!#5;%dQ4q!}}Yd!}}&b!}}:c!}}ea!}},a!}g%]O!}}0!s<&^O!}}B`!}}K_!su%!}}Rf!}}i!wR$1GQ4eQ4p!w[Yh!w[&f!w[:g!w[ee!w[,e!wE%a!w[1!s<&b!w[Cd!w[Kc!su%!w[Rj!w[i!wR$1GQ4fQ4o!w[Yl!w[&j!w[:k!w[ei!w[,i!wE%e!w[1!s<&f!w[Ch!w[Kg!su%!w[Rn!w[i!wR$1GQ4gQ4n!w[X30!w[&n!w[:o!w[em!w[,m!wE%i!w[1!s<&j!w[Cl!w[Kk!su%!w[Q32!w[i!wR$1GQ4hQ4m!w[Y4!w[%32!w[933!w[d31!w[+31!wE%m!w[0!s<'n!w[B30!w[Ko!su%!w[R6!w[i!wR$1GQ4iQ4l!w[Y8!w[&6!w[:7!w[e5!w[,5!wE$31!w[1!s<&2!w[C4!w[J33!su%!w[R:!w[i!wR$1GQ4jQ4k!w[Y<!w[&:!w[:;!w[e9!w[,9!wE%5!w[1!s<&6!w[C8!w[K7!su%!w[R>!w[ijQ4kg01e7!#JE]H!&<@%!&<F%2O1S4rO1S4sO1S4tO1S4ug01fNS4vg01g9S4wQ4u!sV'uO1S4xO1S4y!'-2%R!&{Q$4zQ23O2S4{g01gQS4|g01h6S4}Q1CQ4wQ2lQ2>g01hUS4~Q4uQ4zg01i7S50!sH$zO2S51Q4yQ23Q!s:%!sw$52O<g01iQQ2oO1S53!&ZY%2pO2S54g01j6S55!#K7+1tO2S56Q!'2H$2<!s7&7!s4'i!sQ38O2!#Ou-S59Q55Q1q!sE&:!s_'qO2S5;Q!sp,u!s_3<Q55!#M#+!se%=Q2_!sZ-i!sF1!sh3>g01jgS5?Q1SQ2EO2S5@!$O/%1SO2S5A!uu'E!&X>%<Q2F!sl3B!t<'!sY$Cg01kOS5Dg01kkS5E!t&%f1O3pB0000i272Ha!z$$7S5FQ5CQ5D!t6'!t'/!sF$GQ!tl%1sO2S5HQ!ta+1s!ta+!uq%I!td1J!t#&!tO%1s!tO,!tI'K!sH'7!tA1L!tA&3kO2S5M!tA,3k!tA+3l!u|3N!t>03k!t>5O!ua0!sh0!sF$P!xw$WQ2h!&=d&O2S5Q!uU&R!s^&5QO2S5S!xS0!sK+T!td3UQ55p,1S!sF&VQ2I!s`/!sA-W!sa3X!t]'b!t]/Y!sU&Z!t]'YO2S5[!t]1Y!z+8\!sw'M!sw/]!sw&^!sw']O2S5!{'1!sK+`!sz3a!wr'nO2S5b!wr-n!wr,o!s\3c!wr1n!wr5d!wr1o!wr3e!tF&2BO2S5f!tF,2B!|8,C!tF3g!tF02B!tF5h!{u1C!tF3i!tF'?O2S5j!tF-!s7$k!tI'@!tI3l!tI1?!tI5m!tI1@!tI3n!ya%G!wQ&o!sO%p,1GO2S5p!ym2G!xq8qQ55Q!'J0&5r!t:'7O2!se,2!#5x3s!yO&1h!t#%!&bU-XO1O1S5tO1S5uO1S5vO2!yu/w!t:&x!yu'wO2S5y!yu1w!t{8zQ3Eg01lOS5{O1g01m;S5|Q!s3'[S5}Q1C!s3$n9S5~!s3+WS60g01o;S61!s;'ofS62g020ES63Q63g020eS64g021ES65Q1Cg0220S66!#:?'67g022SS68Q!s<%23O2S69O4g023:S6:O7g023ZQ!t6&Q64O2S6;g024<f0f2Q50Q3_g024nS6<O2S6=Q1O!s9%5Nf0f2O2Q6<O3dg026:!t2$<f1O3O4S6>i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q4{f0i2;7__arith!s<$;i2<7__sat23!s7$<i2=!s7&4!s7$=i2>!s7&5!s7$>i2?!s7&6!s7$?i2@!s7&7!s7$@i2A!s7&8!s7$Ai2B!s7&9!s7$Bi2C!s7%30!s7$Ci2D!s7&1!s7$Di2E!s7&2!s7$Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7&!tx%Li2M!s7%4!tx%Mi2N!s7&!tx%Ni2O!s7&!tx%Oi2P!s7&!tx%Pi2Q!s7&!tx%Qi2R4cstr!s4$RO4O>Q4:!#CI$g026YS6?!#hr$g0276S6@Q3CQ4ug027Rp,1K!#E_'!#Cs0O6S6AQ!'Dt'2<Q2<O4S6BO4S6CO3g028^S6!sF'6CO3O3Q1=Q!&pT%!#AA%g029;S6EQ1<f0O2S6F!#63$6FQ2hO2O2S6Gp+01Lf1f2f1f0O2O2i2S2HxpB012S!s+$4Q1=Q6G!$oY-3!$uV1!sQ$1124g029ep+03<!#F@'+03;p+01FO5g02;>S6H!#lE$3<!'Su&2?O2S6IQ4y!#IX%;O1O5p+035!#IK,!tF$!sD%!#K$$!'E`8!sM$O!'Ec/!s9%!%%Q%!sv0>!tV$!svD>!sv5>O3!#t7Y3D!#MZ%B!#MZ9C!#MZdA!#MZ+A!#MD$=O!#MZ/!s<&>O!#MZA@!#MZJ?!vF+!#MZNF!#MZg!x?-@!wb&!x?BA!x?5A!'_d$!s]@B!s]5BO3!xtYH!xt&F!xt:G!xteE!xt,E!x^%A!xt1!s<&B!xtCD!xtKC!vD+!xtOJ!xti!w~=D!w~5EO3f1!sZ?F!u<%!#4\'GQ1hQ4OQ1pO2S6JQ4yQ!'e~4!#>x$KQ1tO2!'e^$6L!sn;!#B=&3!#B:$6MO1S6NO2S6OQ4yQ6K!s_:2gO2S6P!tO/p,!'%K$35O1O2!tL/Q!tLC12Q1aO1S6RO1S6SO1O1O2S6TQ4yp,!%{H&!se:5u!u0%UO2S6V!sX$!'-K%!s\=Y!t-%W!u5,3T!u#/X!u#Gy!tF%Y!t|'Z!v'4!wO%[!t$/\!t$C!'fL'2S6]!wI$[!sYAo!sT'^!wS75tO1S6_O2S6`!tV/a!uXF!'+{,2S6b!t[$`!s^@6M!v2%cO2S6dQ4yQ3[!viG1Q3WO1S6e!t?'S6fO2S6g!wg-!ve0hO5!sy;2f!u$'i!sd$!{|&!&fY0!s$,!#66X!&EB%3!&EB93!&EBd3!&EB+3!&E+$3!&EB0!s<'!&EBB3!&EBJ3H!su%!#66Q!&EBh!x;+IQ!#5,$!#4a3JQ!#4A9JQ!#46$!#3m3JQ!#3H:JQ!#30>JQ!~x%!~e4JQ!~C%!}|4JQ!}b:JQ!}M%!|~4JQ!|_:JQ!|G:JQ!{u%!{b1JQ!{MJ!sq/K!vi;K!vi;K!vi<K!vi@K!vi;K!vi;K!vi;K!vi;K!vi;K!vi;K!vi8K!viH!#36X!&IB%3!&IB93!&IBd3!&IB+3!&I+$3!&IB0!s<'!&IBB3!&IBJ3L!su%!vz$!#36LS!#36pM!{2;N!{2;N!{2<N!{2@N!{2;N!{2;N!{2;N!{2;N!{2;N!{2;N!{28N!{2I!so/O!vN;O!vN<O!vN@O!vN;O!vN;O!vN;O!vN;O!vN;O!vN;O!vN8O!vNF!~XY!&MK%3!&MK93!&MKd3!&MK+3!&M5$3!&MK0!s<'!&MKB3!&MKJ3!#>7$!vx%!~XMW!~XqQ!zo;R!zo<R!zo@R!zo;R!zo;R!zo;R!zo;R!zo;R!zo;R!zo8R!zoG!sm/S!v3<S!v3@S!v3;S!v3;S!v3;S!v3;S!v3;S!v3;S!v38S!v3D!}zY!&P'%3!&P'93!&P'd3!&P'+3!&Om$3!&P'0!s<'!&P'B3!&P'J3T!su%!vv$!}zM[!}zqU!zT<V!zT@V!zT;V!zT;V!zT;V!zT;V!zT;V!zT;V!zT8V!zTE!sk/W!uo@W!uo;W!uo;W!uo;W!uo;W!uo;W!uo;W!uo8W!uoB!}CY!&Qr%3!&Qr93!&Qrd3!&Qr+3!&Q\$3!&Qr0!s<'!&QrB3!&QrJ3X!su%!}CR_!}CqY!z8@Z!z8;Z!z8;Z!z8;Z!z8;Z!z8;Z!z8;Z!z88Z!z8C!si/[!uO;[!uO;[!uO;[!uO;[!uO;[!uO;[!uO8[!uO@!|_Y!&SF%3!&SF93!&SFd3!&SF+3!&S0$3!&SF0!s<'!&SFB3!&SFJ3\!su%!|_Rc!|_q]!yp;^!yp;^!yp;^!yp;^!yp;^!yp;^!yp8^!ypA!sg/_!u4;_!u4;_!u4;_!u4;_!u4;_!u48_!u4>!{|Y!&U2%3!&U293!&U2d3!&U2+3!&Tt$3!&U20!s<'!&U2B3a!{|K`!su%!{|Rg!{|qa!yU;b!yU;b!yU;b!yU;b!yU;b!yU8b!yU?!se/c!tq;c!tq;c!tq;c!tq;c!tq8c!tq<!{FYi!{F&g!{F:h!{Fef!{F,f!{0%!+'w,!s<-!+'}?p+03e!{FKd!su%!{FRk!{Fqe!y:;f!y:;f!y:;f!y:;f!y:8f!y:=!sc/g!tV;g!tV;g!tV;g!tV8g!tV:!zhYm!zh&k!zh:l!zhej!zh,j!zR%fO!zh0!s<&gO!zhBi!zhKh!su%!zhRo!zhqi!xw;j!xw;j!xw;j!xw8j!xw;!sa/k!t;;k!t;;k!t;8k!t;8!z2X41!z2&o!z2940!z2en!z2,n!yt%j!z21!s<&k!z2Cm!z2Kl!su%!z2Q43!z2qm!x\;n!x\;n!x\8n!x\9!s_/o!sx;o!sx8o!sx6!yTY5!yT%43!yT:4!yTd42!yT+42!y>%n!yT0!s<'o!yTB41!yTJ40!su%!yTR7!yTp41!xA:42!xA742!xA6p+03i!+f4-!wp$!wV%!s_+4Q1hQ1[Q5vO2S6j!sj$!$7@/6O2S6k!$V-$6l!$3\%m!tc2!sl'!$4Z118O1S6n!$4Z+oO2S6p!u5$I!siA;O1S6qO1S6rO2S6s!tg,6I!t[&t!t[&u!v#/!sm-6YO1S6!uN$w!se,20!se&x!se&y!#6=^!&O\%4!&O\94!&O\d4!&O\+4!&OF$4!&O\0!s<'!&O\B4!&O\J45!su%!{gR<!{gq6Q!zL%!z&47Q!yX:7Q!y=%!y#17Q!xl%!xV+!sY/8!sr;8!sr88!sr0!yHY!&O?%4!&O?94!&O?d4!&O?+4!&O%$4!&O?0!s<'!&O?B4!&O?J49!su%!yHR@!yHq:!x;;;!x;8;!x;1!sW/<!sW8<!sW-!xjY!&Nr%4!&Nr94!&Nrd4!&Nr+4!&N\$4!&Nr0!s<'!&NrB4!&NrJ4=!su%!xjRD!xjq>!wx8?!wx-p+045!u4/!wO$!u73!sa+A!#9>%!$^'$z!#96$p,!$pc&6{!sV;6O2S6|!#9f+6{!#9f%}!#9f%~!tp/!s]'1~O2S70Q4y!t`$!#3e\!&I,%4!&I,94!&I,d4!&I,+4!&Ho$4!&I,0!s<'!&I,B4!&I,J4B!su%!yyRI!yyqCQ!xu%!xi4DQ!x^%!xH1DQ!x=+@!#3g3E!sY8E!sY,A!#3iZ!&@C%4!&@C94!&@Cd4!&@C+4!&@,$4!&@C0!s<'!&@CB4!&@CJ4F!su%!xnRM!xnqG!wz8H!wz,D!#3k$=Q!,Md,!wQ$O!~I'K!s>0J!s>+!#Hq0K!#Hq1L!#A@:L!#;7:L!#5d7L!#A@2!ywXR!yw&P!yw:Q!yweO!yw,O!ya%K!yw1!s<&L!ywCN!ywKM!su%!ywRT!ywqN!xV;O!xV;O!xV8O!#Fp>P!sr;P!sr8P!#FpeV!yH&T!yH:U!yHeS!yH,S!y2%O!yH1!s<&P!yHCR!yHKQ!su%!yHRX!yHqR!x;;S!x;8S!#Fp<T!sW8T!#FpcZ!xj&X!xj:Y!xjeW!xj,W!xT%S!xj1!s<&T!xjCV!xjKU!su%!xjR\!xjqV!wx8W!#Fp1M!#Fp2X!u73!sa+Y!#@n:Y!#;?7Y!#;?+U!~z]!%q\%4!%q\94!%q\d4!%q\+4!%qF$4!%q\0!s<'!%q\B4!%q\J4Z!su%!y6Ra!y6q[!x=;\!x=8\!x=,X!~|4]!sY8]!sY,Y!~~[c!xn&a!xn:b!xne`!xn,`!xX%\!xn1!s<&]!xnC_!xnK^!su%!xnRe!xnq_!wz8`!wz,\!#3$$U!#F,2aO3Q53Q54Q56Q59Q5:Q5<Q5=Q5>Q5HQ5JQ5KQ5LQ5@Q5BQ5FQ5GQ5MQ5NQ5OQ5PQ5RQ5UQ5VQ!%Fj$!#R^&71!%>Y%6{!%?~-6}O!%>_072!s\$!#fc%7!%P9&6IO2S74!s_-t!s_35Q5ZQ!%G6$!#fc&76!%A5&0!tC0x!sb37Q5^Q5aQ5bQ5cQ5dQ5eQ5fQ5gQ5hQ5iQ5jQ5lQ5mQ5nQ5oQ5qQ5rQ5sQ5xQ5z!u#$!#jA%78!t2'k!t@0!%LH279p-0!s%+!%8$%!s%+3AQ5{g02<@S7:g02<lS7;!%9N$=US7<Q1CQ4!t=$=Q!s?$Q!s:%!+k,&2S7>!s9&40O2S7?O3S7@O3g02>>S7AO2Q3EQ5{O1O3Q!%B]'2>jS7B!su$!s+3g02?HS7CQ1Cf5O2S7Df3Q!%C1%O4f5!s2-2!s^&!s8&f5Q!s]%4O2S7EO4O4f1!sU,Q!%Ci'2?fS7F!%BT+2Q63!s%$4g02@JS7G!sB7Q60!s=95Q1C!%Ch%1!,&14!s%A1!s%R!sh46q!$~P'1S7HO1S7I!s8,!s$YS7JO2S7Kg02@nS7Lg02AUS7M!wd%B8S7N!uc$3O2S7OQ!s4&!,wH%2S7PO3S7QO4Q6:O7S7Rg02B[S7S!v]7f7O6S7TO7Q4<Q63O1Q!w`9Q!w[]2<O2S7UQ7L!ty'9O2S7V!to+WQ!tj:8O6S7X!tjy!t_/24O2!t\+Y!t\;9O6S7Z!t\~!t\&18O2S7[!t_&!t\;:O6S7\!t\E!tE?g02C?S7]!tP$]!|U-ZO2S7^!s4'pO2S7_O3!|s,!{O%`O2O3S7a!u1$P!v_+b!ta+!uiGM!s2$OQ7^O3S7c!sl+dO8!s$'Q6;Q6>pB21!%Kv%!%Iq$:i2T4__x1pB012Ti2U4__x!#;j$Ui2V4__x3!s4$Vi2W4__x4!s4$Wi2X4__x5!s4$Xi2Y4__p!sl%Yi2Z4__p!sl%Zi2[4__p!sl%[i2\4__p!sl%\!#7}>!%H~$7JQ1Wf!'^#$2f!#BJ%2;Q2<!#6X$ef7!s:%7ef9!s0+;!,nc'1hQ1Z!wE$Q7`O2S7f!s^%g!%T&&Wf5!wr$!#9i0!s+812T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\f0Q2NQ2cQ2iQ3m!$#X'!%dB'!#Bz%K!#?7'Cp+04Lp+04Pp+04`p,3HKWO!x$%;i2]8!%Pr$0!x-%]i2^!s8&1!%Nz$^i2_!s8'!%N{$_i2`!s8'!%N|$`i2a!s8'!%N}$ai2b!s8'!%N~$bi2c!s8'!%Py$ci2d!s8'!%Pz$di2e!s8'!%P{$ei2f!s8'!y~%fi2g!s8'!u&%gi2h!s8&2!u&%hi2i!s8'!u&%ii2j!s8'!u&%ji2k!s8'!u&%ki2l!s8'!u&%li2m!s8'!u&%mi2n!s8'!u&%ni2o!s8'!u&%oi2p!s8'!u&%pi2q!s8'!u&%qi2r!s8&!%T|%ri2s!s8'!u&%si2t!s8'!u&%ti2u!s8'!u&%ui2v!s8'!u&%v!s+$!%e1&1[O2S7h!#E&k71Q72Q73Q!#Cw'76Q!#CG+!#C/-!#CS:!#CG378Q79!}g&!#AN%!#AL&!#@K%1O2S7i!#@;&!#82Q!#7R93O6S7j!#5eAOQ7Lg02CbS7k!#71,SO2S7lQ10Q1cO1O3S7m!#5z%O7S7n!#6jI!#81$c!#6d%oQ7LQ!t4%7lQ1<O3S7p!s|'!#6m;!#6e$!#5}$!#5J&Gf1Q2;f0!,z:&7q!#4j&Wf1!#9>%r!s-$!%dA2!#4=$Yf0Q2D!#3H'eO!z%%;!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!%_V$g!s+$!%_'$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!%`$$q!s+$!%[C$s!s+$!%`1$u!s+$!{[-!#wy%!u\$s!uW$g02DES7tg02DfS7ug02EnS7v!#NT%dg02G4S7wp+04fg02H8S7x!zK$AQ1Cp,1S!s0%Q1[!s9'!$hI$!s='!#7'&!sC%!#RT$!s1'_!sK&!#RL$cO1Q3E!y$$!,rQ-O3g02HUS7y!s0$I\S7zg02J_S7{O4S7|O3S7}g02KcS7~g02LkS80g02N3S81g02O;S82!%z7/!s%h4yO1S83O1S84O1S85O1S86O1S87O1S88O1S89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8CO1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8MO1S8Ng02PCS8OQ1pO1O2S8P!%vA$8QQ1eQ!,2D&8OQ2<O1O4S8RQ3AQ!x^$QKQ6<g02RS!sF'!sN/S!sN+SES8Tg02TMS8UQ82Q!tS%VQ1~Q6fO3S8WQ8UQ8NQ1pQ6NO3S8XO2S8Y!sh%Q7~Q8VQ6cQ4yQ81Q8NQ8OQ3Z!t}%ZO4S8[!sP0!#M2/^O1S8\O1S8]O1O1S8^!sm01~O1S8_O2S8`O4S8a!tB1r!sS'0!s+$2Q!vc%b!u_$?!tP%c!vO&d!sv$eO1S8eO2S8fO4S8g!sv&8T!uY$dQ1e!tn$1Q!-@U%8hO3S8iQ!ui%j!tM-d!wG:k!sy'S!tz1o!tz$cO4S8l!tD1bQ2?Q1RQ8]O1S8mO3S8nQ8WO2S8o!sP-n!tS&p!s~-!sa$4yQ!{o/!yP%qO1S8rO1S8sO1S8tO4S8u!wN1~!s`&!sR%vO4S8w!th10!wP,26!%UQ$!vj$xQ1eQ!v9%yQ8nO2S8z!s`-y!u4&{!s:1!u4$|!tR-x!va:}!va-EQ7uO1O3S8~O3S90O3S91O3S92O3S93O3S94O3S95O3S96O3S97O3S98O3S99O3S9:O3S9;O3S9<O3S9=O3S9>O3S9?O3S9@g02USS9A!#5o&!#E5,gQ1qp+029!#?0~!#?0~Q!#>~[!#MGFO!#M9&9BQ7jO7S9C!#>C'9B!#=UHS9D!#=X'!#KX%0O2S9Ef1O2S9F!s:&!s3$G!#=K4S9Hf0Q2!&0k+p!#|r$!t7$!#=R~!#=RiS9I!yr~!yrj!yl4!#_0%!yq+!yCC!%{>+gO2S9J!#VO&!y6:!&%2&gO2f!#JE$!x8~!x8mK!x8=!&4h$RQ6SO1S9LO2S9!&3U,9L!&4p+rQ1S!s7$S9N!#f>19O!&+%/9L!&+%39P!&+%/!sh0!sF$Q!#4_~!#4_S!#4bZg02VhS9R!#L~Oj!#K^GOQ9JO3S9SQ7L!#Lf&eO2S9T!#LY'!#N0Q4O6S9U!tKA!t=%!#Lu+0Q3jO1O3S9!#by&!tG$!#MwG!sr56S!sr%W!#MnPB012Z!wl+g02WLS9X!#N#&Q1hf0!~-&Y!vB$O2Q1Gf2Q2;Q9YQ3!+4n$!#\/%f1!sQ&Z!zS3T!#[:-f0!#]C&!$[Z&2S9[Q2e!#8,-2:O!#UJ$!~s~!~sei2w!#WH&!#Y:$wi2x!s8'!#Y:$x!s+$RS9\!#8Q~!#8Qi!}^B!#?'VO!zg$!}-'7_O3S9]!#?9'^!{MB]Q68Q9S!}M,!{:@!#?G'f0!zx%1pO2S9_O2S9`Q2>Q9_Q9Y!#cF%12Tf0!zB,1S9!yc%!#9|~!#9|iO:Q3!wh$1@O1S9bQ9bQ1!,fC$?Q9bO1S9cg02WfS9d!#Fo%e!-Ir$g02XfS9eQ!#Ui$gQ!#UdaaQ!#Uo2!#Ud%d!#Ud:Q7yO3Q7zQ7{O4S9fQ8QO!%rr$O!,]e'O4g02YjS9gQ9b!#DX$hO!,hZ%g02ZLS9if0O1Q9eQ9f!#Jq'2O3S9jO2i2y2bs!y%$yO2eQ!#X]+Q7|Q8RO4eQ7tQ7uQ7}Q8SQ9?!&Oz&<O2S9k!t7%Q9e!sU$!t''S9lQ9lO3!sv4SO4eS9m!sy-YQ9>g02[IS9n!$,4B!%~m'!&SU/Z!&SU$40Q4uQ4vQ4w!s2%!#?%'4zO2S9oQ4|Q!&Rd0Q4~Q40Q2<Q9k!&Rh$Q51O<!#EV~!#EV~!#EVQ7!#EKB9o!#EC~!#ECpO4!xi'uQ83!xi%4zQ1gO2S9p!xi:!x`&Q83Q1g!{>&!sX%q!xt~!xt~!xtO67!#KL+!uk%r!y#Dp!y#~!y#tS9sO@S9tg02\`S9uQ!&CQ%0g02]gp!&CQ?9vQ6BO4S9w!s\'uQ!s:+xO2S9y!#XP~!#XPk!s%;Q!#{[2!$4]%Q7:!$4:/84O2S9z!s:042O2S9{Q7?O3S9|O3Q!$49$!sf74yO2S9}!s:1uO2S9~Q9{!#;&$AO2S:0!sf&!s/+!tW33O2S:1!s:&9~Q9|!sd+!$5\+!#;}%!#Bn'!$5]8!#sT%6O2S:2f6!$5L,!s2-S:3f2!sA-!st2E!s^03!$6+16Q7DO4S:4O4!$5s+!#\^:!#Nu9!#N[F!$'#'!$,s$!-}N%2S:5O3S:6Q!s-%7!$+3/!t#HP!#O\$:8Q7LQ:6!#E&+!$-PA!#Q9QX!t[A!tM%!#Px'S:9!#P{<!uLAK!$/-0::Q7Z!uFv\!uFB7!uF0!uC`!w[+S:;!#Sp:;O6S:<!u^G!$=,`!z3&=!w'$!$8J':>!tf;<O6S:?O7S:@!tgZ!uj==O6S:A!$7p~!y]-B!tT;>O6S:CO7S:D!$9I~!wG$aO2S:E!tb+F!tb;?O6S:GO7S:H!tb~!tb%]O2S:I!tb+J!tb;@O6S:K!$;0`Q!$:D$:5!t=+L!#k;+!#6Z\c!{G&6fO2S:MO3S:N!#TN,P!#TN$:O!#6UP!sz&NO2S:PO3S:Q!sz-!tA'1~O2S:RO3S:!#T}+!$;z+!$<&B!#]K,U!s+$V!s+$W!s+$Xi2z4__x6!s4$z!#]q/B012[!s+$\i2{4__p!$<6${i2|4__p!sZ%|i2}4__p7!s4$}i2~4__p8!s4$~i304__p9pB0130!#?hP9X!$,w+0f2O2S:Tf2O2f!/'b%9ZQ:!'YB$!#_\$7!#_1%2!#_1$:U!#_\+!#^t$!sc$8!sX-:!t/,2f4O2S:Vf4!#SY&!s^,Q:VO2f;!s:-!#5<%f8O2f=!sP/1Wf4f6O2O2f?!$>C-6O2S:WfAO2S:X!s=,:O2S:YfC!sQ%:Yf!-W^%7f!sA%Z!u{09!$->$:[!zC$Q1hf:!#ZE$:\!#a~':!yc&]Q1hQ:!%#k$!$>tG!$?4Zz!#b~-!s+$!$?:%!s+${!s+$|!s+$}!s+$~pB1130!$?X13p!u]&!'LN':^Q3lO2S:_!vJ%Q3iO2S:`!s4$h!sB&aQ2e!-Uq,!$@=2!#dD+,2spfLp!+\^&Qp+04Ep!$y}&Op+04Sp+04c!$@W%H!|I$!#LF~!#LFii311ApB2131!yB,!#Yu%VO2S:b!#4`%c!s?-!y8$d!yR&e!$E[':d!yS&f!s4$b!#4#%gO2!#[Q5Y!#[Q0[Q9=g02_:S:h!#~g+hQ1[Q6cO2S:iQ4yQ3[Q3[fbg02`HS:jQ1CQ3[!~M$O!s2%f0O3i321zpB0132!#fv~!#fv~!#fv'!#8TFO!#85%3!~;$kO3S:lg02`fS:mQ:l!#T4Ap!#f=+!vb$1hf0!sq&nQ:nO3!}z%Q!#ey~!#eypg02aMS:o!y1$rQ1SQ2QQ23Q2l!$90$:!zu$qO2S:rO2g02amS:sQ3[Q:rQ4v!#6\'Q3[O2S:tQ2>!sC%O2S:u!#6i%!s<'!t/03O2S:vO2S:wO2S:x!t+$bPS:yQ:tQ:u!s+$xg02c9S:z!s4$tQ50p-0Q:tO2O3Q4|!#:[%2>Q1Cf!#yn$4!s4%!#eX$c_S:{Q2>!&qc%1i331y!{T$!$Q1$4S:|!|6%!#\p%3[O2Q:rQ:wg02d=S:}Q!#;r41r!t=/!s1:r!sS&5!#t^%dcS:~!tg+eFS;0Q1r!tg&4O2i341m!ti$4i351n!s1$5Q1SQ1S!#^]&SO2Q:qQ:vQ!tf82Q!tfE!sJ$!tf+Q!ta'Q;0Q2Q!t\,!tW%!tR&!wt$Q52Q:pQ23g02ej!#``%!tF&lQ2l!t>:4}!#i&&lf0O!$k9&4Q!':A%2O<S;1OBOBS;2O<O6!#43~!#43X?Q1SQ!zg$;3!$%\+:v!#iY':w!$%Q1;4!$%Q/:v!$%Q3;5!$%Q/!sh0!sF$6!#uKT!#JlO9B!#6+@!#}N%!$M%&S;7O7S;8!#JI+!#Kk[!#6b,!#T]?lQ68Q!$MT+!#~fC!zJ$GQ9EQ!#~1$2FO2S;9O2S;:!#4T+1hf1!#7W$;;!x/%;;Q!+c|$!#Bc-!#vo,p!%-t$S;<!t<$!#7y~!#7yhw!s+$!#}e%O4O3O6O8Q31Q!#v~-9cQ!#vq2!#tS&VO2S;=Q6cO2O1Q4yO4Q!#u++Q!#u#0ZO2O3!~2&!#tq6[!#@F0aQ9<Q!#@A38^O2S;>Q4yQ3TQ3TfIQ!#@<%!#<X,!&Q4$p!#@7~!#@7~!#@7V:RO3S;?Q:mQ;?!#@#V1~O2S;@Q;@!#@#~!#@#yQ:oQ3TQ:rO2Q:s!s1%!#?W0TO2S;AQ2>!sN'S;B!#?W$!s<,wO2S;CO2Q:yQ;AQ;B!s+$CQ:z!s/$A!#?7%;A!#?7A:|!zZ%!#>e&T!#>e&Q!#:U~!#:U];3Q;4Q;5Q!#9Al!#8Mg!{0-!sS?;?!#8MU!#873!{g%D!#87%D!#875Q!#7}~!#7}~!#7}L;=Q8^!#7rE`!#7rAa!#7r0gQ9;!#7r-!%;S&Q6ufU!#7g%6u!#4@+6u!#7g-!|T$6uO2Q:oQ6u!~E+!s1$g02fOS;EQ6I!#JE$;F!';T&CQ23Q2<O3S;GO1S;H!t+'IQ1h!#Jx%!%na$!s_%I!t0&!s6'J!%2@+S;Kg02g0S;L!sF,M!#CZ%!s4%N!yf,;J!y\&J!sB$!y\'S;Og02gWS;P!sk,Q!sk$!tv$2S;R!sk$!s7$!sk%;!sk$<!sk/Sg02h>S;T!sk,UQ;!-t]&;I!ui$!sS'Vg02hdS;W!sS,X!sS-JQ6I!sS,YQ;I!s=&1C!#6>/!|0%eO2S;ZO2S;[!uU$Z!#6H%\!#6H%!s<+wO2S;]!#6H%[Q;\!s+$]Q:z!s/$[!#6H&[!#6HD;ZQ;Z!xr&;Z!#6H9!#6&:!#5XE!#5R,!%29:!#{%+9~!#{2&!%2$04sO2S;^g02iJS;_!#Nu$j3S;`Q!'Ky&;a!#|v$;b!$8A&AO2S;c!#|}9xO2S;dQ!%3N&j\S;e!s1%kE!s-&f!#r-&;fQ7=O3!sg1!w_$gQ;bO3S;h!t@-i!t@&!s/,c!#}-NCQ1Cf!uG$j!%3N1!#|q=!sO/5!sC0!%3},D!%4H0!#}$F!#nCW!$5k$9!#Kt'k!#:He!#p\$6!|/$!#Kz&S;m!#:VAl!tX0O7O8S;n!#rQC!$P#:lDS;o!u7U69Q:mQ7U!tT'6S;p!$u#N:I!$X0&?O2S;qO3S;r!sy$]!zg%lhS;s!t8&7OO3Q;lO3S;t!t?'8!#}rp:J!u+QLO2S;uO3S;v!#~3mI!#@HH!tA%!$RI7!#x@n!$&4$!$,[$[Q7PO3!tm'!%9+Gb!|0g!$Vd'TO3S;w!|3+x!vABw!#Cc3!#vU`!s+$Y!#8:5!#=X$7eQ2>f5!#=O/Q;Gg02mKS;y!#;q&z!#MR+5!{`$!#?9'f2O2S;{f6!#>|+!#u'$!t%$;!sX&!z4$|!#u^35!#>2%|!$VD+!#tp-5f4O!#v%%Q7g!#=5/5!#=5%}!#?a%}!#F?2!#sMZYf0Q3mf>!$<2-Kf?fCfDp+02Ep+04>!#qS%!#G@$!#GFpR!$XB%0i361qpB2136i372H3!s2$7i382H2!s2$8i392H1!s2$9i3:2H0!s2$:i3;1H!s1$;!#G2O6r!#G2Ef!#G2Ag!#G20jQ9:Q;FQ;KQ;MQ;OQ;QQ;SQ;UQ;VQ;XQ!#Bd1;EQ6{!#?%%~Q!#FB+{!#FB0!sI&<0!#FB%!s6'!%Q\,S<2Q;L!sA,3Q!#F2-<!/NM%<1!#F20<4Q;P!s[,5Q!#Ez-!s[%;!s[$!#Ez-<6Q;T!s[,7!#EH+<0!#Eu-<8Q;W!sN,9!sN-1Q6{!sN,:Q<0!s=&!v2%20!sZ&;!v2,20!v20!sI+<!v2%!s6+=!v2/>Q;L!sA,?!v21=!v2&=!v22@Q;P!s[,A!v21=!v2&=!v22BQ;T!s[,C!ub-<!v20DQ;W!sN,E!sN-=Q20!sN,FQ<<!s=&!y>&k!sZ&G!y>-k!y>1!sI'H!y>&!s6'I!v2/J!y>$!sA'K!v21I!v2&I!v22L!y>$!s['M!v21I!v2&I!v22N!y>$!s['O!ub-H!v20P!y>$!sN'Q!sN-IQ6k!sN,RQ<H!s=&!y>&7!sZ&S!y>-7!y>1!sI'T!y>&!s6'U!v2/V!y>$!sA'W!v21U!v2&U!v22X!y>$!s['Y!v21U!v2&U!v22Z!y>$!s['[!ub-T!v20\!y>$!sN']!sN-UQ27!sN,^Q<T!s=&!v2%1q!sZ&_!v2,1q!v20!sI+`!v2%!s6+a!v2/bQ;L!sA,c!v21a!v2&a!v22dQ;P!s[,e!v21a!v2&a!v22fQ;T!s[,g!ub-`!v20hQ;W!sN,i!sN-aQ1q!sN,jQ<`!s='C!#PT&!+-Q,!sf%k!+-Q+!s7%l!#<^&i!sQ1!#<U0S<m!#QI<!+-,,!sz%nQ2_Q!t$/!sF0!t$3oQ55Q5Q!sb&pQ5S!sb0!s@&!s\3q!+%9&!s]%rQ2I!s]/!sA+!s^3s!t<$Y!s]&tQ5[!t<1Y!s\8u!s\$]!s\&vQ5!uV1!s@&!s\3w!#c7H!'|n$!t%%xQ5p!u>2G!t&8y!t`$w!s]&zQ5y!t`1w!s\8{!$:nJ!#V&7!$R,%7O2S<|!s:&;e!s+$f!sC'5O2S<}O3S<!#VW&;_!s+$aQ9zO3S=0!#Vw&}!s@,7>O3S=!#T[+7AO2S=!$TF&=!$TO986O2S=!#U{&<!$TX&=0Q!#Ut$!$U49!sX8!s/%:1Q!#Ws&!$TNZ:2f8!#Uq,!s2-S=!%by+7D!s@/!#V^4!#W?,7O2S=5f4!s{;6!$Tp'!#V}08!sf&8O2O4S=7!t?1O4S=8!#ihC!#ThYQ!#SuP!$HF%XO2S=9Q;qO3Q:mQ!#ST{7\Q!$T;>::Q:<O7S=:O7S=;!tJq!#PdE=!#Ze'=<!v\G=9Q;uO3S==!#UBl!tR+!sSA!tA&!#UB~!|a$=!#\~,nO2S=>!tm':?!#V]~!#V]$:IQ:5!#V]+:AO7S=?!tDC!$SC[7WQ:G!uL\=<Q!$QJF!$Puh!$>K&8hO2O3S=@Q7LQ!$PdI!$PK$!#Y''!$P20S=A!#X`ezi3<4__x7pB013<i3=4__x8!s4$=!#Y&%B!$PK2!s+${!s+$|!s+$}!#;yP!#D_,f8O2S=BQ2>f8!#<|/S=CQ!#Ye-6!#Ye';{f9O2S=D!#Y^0!$Oc&f3!$P=$=E!#Y]33!$O\&S=F!#Z;%!tS%7O2S=G!sf&7!#ZE$=H!sf47!#E}$=H!#ZE2!$PM&:O2f>!#Z[18!t+%IO2f@O2S=JQ1GQ=GfB!$P]-<O2S=KfD!s:%=KfFO!$PF&;O2S=L!$J&'f:!ya$S=MQ1hf;Q1!/km$!sB%;Q6N!$PW'eO2S=N!#@n2!s+V!$P@G3<!s+$=!#\'$!s+$!$PLA!$P@4:aQ2efg!$Og;!$~Q'!#HS%fhflfmp!+{z&np+04fp+04gp+050p+054p+05D!#]>%I!{}$!#}^~!#}^8Ri3>2r4pB213>i3?2q!s2%?i3@3H!}j%3@i3A3H!%gB$3Ai3B3H!%ga$3Bi3C3H!%h$$3Ci3D3H!%hG$3Di3E2r!#^P$Ei3F2q!s2%Fi3G3H!%h~$3Gi3H3H!%iE$3Hi3I3H!%id$3Ii3J3H!%j'$3Ji3K3H!%jJ$3Ki3L2r!sY%Li3M2q!s2%Mi3N3H!%k%$3Ni3O3H!%kH$3Oi3P3H!%kg$3Pi3Q3H!%l-$3Qi3R3H!%lM$3Ri3S2r!tM%Si3T2q!s2%Ti3U3H!%m+$3Ui3V3H!%mK$3Vi3W3H!%mj$3Wi3X3H!%n1$3Xi3Y2H!u#%Yi3Z2r!s>%Zi3[2q!s2%[i3\2H!t~%\i3]2H!t}%]i3^2H!t|%^i3_2H!t{%_i3`2H!tz%!y#%!sn%!sP%!sb%!st%!tF%:!s+$;!$TY3dO2S=O!}a$Q!$T@&!$T5$=O!#3^%!#aj5j!#aj0kQ99Q!%Sn+!#Nn$LQ6Ip+02M!$:A~!$:Ai9DQ!%P}$!0-3$+04bO!%gL~!%gLp!%2E~!%2E~!%2EO;u!#?q'!%Pj@L!%Pj~!%Pjr!x&<9MQ9OQ9PQ!%O@~!%O@~!%O@1Q!%O;y!#ME$P!#ME/S=Q!#MH<!%NpB!sr&!%N]T!s_&!%NJ_Q!%NE3LO2S=R!%NE2=R!%NE5!sQ$S!%NEGp,1SO2Q2!+?i$+02N!%N8~!%N8j!s+$!$>:/!%Mu~!%Mu~!%Mun;qO3S=!{b,!{FCTQ68Q=P!#VY+!%MuP2?O2S=VO2S=WQ2>Q=VQ=R!#I3%12Tf0!yr$!&'x$!%Mm~!%Mmo!$UeIdO!%K|4!#|g$9jO!#|P<k!%KC38Q!%JZ/lQ97!$Dn/!&_/%Q6IfY!$Dn&I!wQ$!#v4$I!$UW~!$UW~!$UWR=TQ:mQ!{D+!$UIJ=VQ=VO3!zQ~!zQ~!$Hs%!$I}'I!$UD+74Q2>!sC'S=X!#T5$!s<,wO2S=Y!$Eo$74Q=X!s+$YQ:zQ74Q74!$Eo%74!$EoD!z<$!$Kc&IO2S=Z!$U<~!$U<~!$U<[!#?%:B!#>HF!$gW+=[O7S=\!$9\e!#85,]!#85F!$gZZ=R!$gZ$=^O2S=_!#{}+!#?P$?O2S=`O2S=aQ2>Q=`!$g]7!#Ma&dO!&=D$!$VV~!$VV~!$VVH6o!$6JEc!$6JAl!#8x0oQ96Q!%\=d!&&e&!%\B'!&Z8'!#MJ%!%A2+=b!%\LA!sr'!sY&!$w4&!sg,c!%\f~!%\f~!%\fR:=!#QGB=b!%\f~!%\fy!&1&'!%\k%!xW'1gO2S=d!y59!y+3=c!%\z%!%\o~!%\o~!%\oN:=Q68Q!%\dD=d!x}~!x}tO@S=eQ9uQ!%\%'!xS'!%\-&=fO2S=g!%\-~!%\-~!%\-I!%[{'9{Q7>!$-P,h!$-P&!s/8!$,@E:3!&hl36Q!&hb'!s?13Q!%Yz~!%Yz,P!%Yb$=i!s-&jQ7!&7v-=k!#A1F=i!sV+lO7S=m!$'{qXQ!#[$>!ucAK!uG0!%Y5~!%Y5;!vs%!#]E,n!$'g`!w4,oQ!%Xu|!$'@$!%TO'!$'5^=oQ!%X%]7WQ:C!sd]Y!$&q^9B!$&q~!$&q:mO2S=pO3S=q!#[A,!}g'7^O3S=r!%%Z$=s!#9}'!t0E=rQ:MO3!#Jx/!%TOl!s+$!%TG;!s+$!$&z0B012~p!%Swa1f2O2S=t!s,%uf0O2S=v!#LC%=tO2S=wO2S=x!%T'-=S!$%z31!%Sy<3f4O2S=y!%Sy7=y!%Sy97!%Sy55f6O2S=z!%S|+:YfA!$&O-9O2S={!%So&=GfEO2Q!%Se,f9!y5$!th&:!%So$=|!%SE%!u&&=|!%T#'9Q2?O!%S_~!%S_m:_Q!%S=%M!%S=$=}Q!-_,-!$&]7!&lY%,1S!%S=$M!%S=~!%S=~!%S=8pB!%S87bO2S=~!#30$>0Q:g!#}`%c!xm$~!#Ta$>1!#}c7o!#Q'0pQ95!#Q'b!#Q$'u!#Jt1!&-L&!#JG&4zO2S>2!#JtK!&-[~!&-[~!&-[T!#Jt$!&-[D>2!#Ps~!#Pss9sO@S>3Q9uQ=fQ9xO2S>4!#i:~!#i:l!#ay6!$NZ,2O2S>5!'2l-S>6!#H~v!#b=%!%{NH!%yq$!#Fn'!#@I,!tIXqQ!$C\R!#??/!#?/F!#=j/=R!%jS+!,IZ$!#;@+1!#5E%7Q1hf2!$>_02!$>_$=`!#bu2!#:X$!%KZ-,1SfL!$1d~!$1dpp!#8O->0!$6s-!#8-9p!#8-0uQ94!#ss/!,L'+4cO1!s0,p+01X!#t+%!sE,!#pr'!&C:'!%Jk~!%Jk~!%JkSOQ:m!#PI,!{2@S>8!vI+f0!vA%1!s>$9f0!vZ%5?O1!#tD~!#tDt!xt,!#tK&!s8/!%;X/!s?+O2S>!$6Z$!sc0S>;!#FQ$!sC4wO2S><!#tr$>:Q>;!s+$<Q:z!s/$:!#tr%>:!#trD!{;6!%_$&!tm,!#u+~!#u+~!#u+~!#u+67OQ68!&\,/1bO1!$XZ'S>=!#Rv-!t2`!#td&S>>!#9+DS>!,]>$!#tj$>f0Q2CO2S>@!yv%9GQ2>f1!#tP5S>A!}A+!,VR$4m!#tY~!#tY~!#tYL!#t8%bO2!#Op$!#taBt!#taAu!#9T0wQ93!#9T-!'TP'`!s'$fK!#9G$!s3$!#5w'p+04a!#9=~!#9=s>8Q>9f0p+05<!#7j~!#7js!w?%!#7e%!s3'!#7`-!s:$O2S>BQ2>!sT,S>!#W%%!s>/wO2S>D!#7Q%BQ>C!s+$DQ:z!s/$B!#7Q&B!#7QC!y8,!#7G$!tT&!#7B~!#7B~!y9$?Q>A!y9%!vN$l!$%=~!$%=~!$%=O1~!#3ZEv!#3ZAw!#3Z0zQ92Q<SQ<VQ<WQ<XQ<YQ<ZQ<[Q<\Q<]Q!%+12~Q<2Q<3Q<4Q<5Q<6Q<7Q<8Q<9Q!%6#1<;Q<>Q<?Q<@Q<AQ<BQ<CQ<DQ<EQ!%3E2!%:/K<GQ<JQ<KQ<LQ<MQ<NQ<OQ<PQ<QQ!%151<_Q<bQ<cQ<dQ<eQ<fQ<gQ<hQ<iQ!%'G7<kQ!%&X=<nQ<oQ<pQ<qQ<rQ<sQ<tQ<uQ<vQ!%#bI<xQ<yQ<zQ!$~Xa!$~M'!$~4'!&Qf'!$~=+}O3S>EQ!$}~2>F!$}8D!#w8'>E!%Tn$>G!$}xO7=Q!sX7>F!#w\G=!%Tz8!$|i,=7f8Q7D!$|H%>H!$|H~!$|HM=>!%O9&6O2S>IO3S>J!$|K1S>K!#uap!tfA!$:2$!$wg&S>L!u>J9JO3S>M!#vD0>N!#vD`>!#W{G!tD&!&OC'>O!#y6~!#y68!#r^%PQ;u!#qs$!$~#-=:!#tME!&P}C!$zrD!u2:>L!#wCG!&N9[:!#w#~!#w#'!$z\$!w-,q!$~1+!w`I=p!w`%!$zr9!#vWj3<p!$z_~Q!$z:18Q26O2Q!$z0+S>P!$yV%=B!#_`%8!$z4$>Q!$w?$>R!#vS-8!#]B$>Q!#r-$>S!#v_,;!sg&4Q2L!#vV4f4O2f<!#vU59O2S>Tf>O2Q!$yi%K!$yi0;O2S>U!$yi'{fFO2Q!$y_'!$yU&!#ul$!tQ&;!#vR$!$yK~!$yKt=}Q2Ifg!#uu@!#q_%p,1S!$yK~!$yKopB213!|3$3?!s+$@!s+$!&Is$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!%X%$!u6$3J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!tL%S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!vJ$3!vJ$3!vJ$!$vn_xO2S>V!%%Q$>WQ>!#j<%>0Q1hQ>V!}'&X!#g/7z!#G}0{Q91!#G}~!#G}~!#G}~!#G}~!#G}5!#H1V!#G%'!%GX':1O3S>Y!sF'}!#H?2!%uX,=!%Eo-!#HG'Z!t23!%v]&Q7=!$@G/>[!#GW&!s/+Z!#G`;!#F|D!#FZ:!%s}C;mQ7\!%CXF!#FRr:<Q!#EB>:?Q!#DCv:AQ!$=~>=oQ:C!$=Q]:>!%>h_o!#BtG!#Db<!&j59AO6!uH]!&lo;B!s|_!&l1;C!s|G!#Eng!$=:+!tY:DO6!#EF~!#EFOB!$='+i3a5__p10!s5$ai3b!s5$1!s5$b!#5s\!%A]$=Bf9!#C4&Q!#En&f;Q!#EX%f<Q!#EE/>Q!$<~'4f5O2S>\!+$M$!$<~1>\!$<K$!#d+%T!$<M,!$<r$6f7O2O2!$<Q'KfE!sR&UfG!s0+I!#EK3Q1Wf;!'s=$!$<[$fL!#EC~!#EC^!s+$!$<U%!s+$a!s+$b!$~M$!&cs%fO2S>]Q1hfh!vc'!$<~7!'N5$2>fgQ23O2!#F0B!+&^,!#F0032!#F0BM!{C$!#F0~!#F0~!#F0~!#F0~!#F0$>W!$?'-!#Eg9{!#Eg0|Q90!#ff~!#ff~!#ff~!#ff~!#ff^!#E;&!#EM'!#ED%!#x#$RQ1`O1O2!#fj%^!#fj'!#e}7!#FP'!#gR'>^Q!&=c/!#E:-!#E6'!%bV~!%bVPPQ>I!%bKS!%aI,!%WL&!#[Y~!#[Yu3!#gu%_!#[\,Q=F!#;r%!$Qf27!&~a,!&~M$>U!#<#&>U!$QR6hO2Q!&}|&:]!s;%!%J5&!#;m~!#;mV!%TWr!#:{?!$Q$~!$Q$>!#:{~!#:{~!#:{r!$Am,!#:{8|!#:{0}Q8~Q!'~J927!'~J$9IQ9KQ!'f4~!'f4~!'f4p!#tO$`!#qKH`!'f1`!#4q$!&&p%>a!'f-/Q!'ey~!'eyv!$7gIxO!%?2W}!%?22!+/l%Q9mg02mhS>b!sB%O2O6!s$Gg02nIS>c!t4/!+0q%RQ9@O3O4S>deQ>dg02oP!t'$!ta'eQ9fO3Q!+5'1!+1Z+!sp+!+2L'!+2i'!+3T'!+4#&!+4j'!+5/+l!t$4!+6?'!+6l&!+7L+!+8M&!+9H'!+9{'!se,R!vL'!#_d+!s$?S>ef0O4Q!v;+!x$$>eO4S>feQ>fg030^S>gQ1OQ1=!+jY%h!34X&SQ1TO3O2S>hQ!1M6&!sO8_!sO+iQ1fO3S>j!sR53QO2S>kQ1wO3S>l!ss<z!ss+mQ1{O3S>n!sR<}!sR+o!39]$>p!tG6aO2S>qQ1Vp+04aO!sN$r!sz;23!sz+sQ2:O3S>tQ5DO2S>uO2S>vO2S>wO2S>xO2S>yO2p+04YQ>gQ>jQ>!+rR$!s4$lQ>xp+04W!s4$nQ>wp+04V!s4$pQ>vp+04U!s4$rQ>up+04T!s4$tQ5Dp+04!wE$4!s$/!u&,>hQ1VQ!'oy'h!'oybbQ!'p+2!$Kh%e!'oyH>zQ8VO2O!2YP,=Q>i!ts&>zQ8e!sD4k!sD-1Q8Q!sJ$S>{!sO4m!sO-P!sD4o!sm1bQ8_O2S>|!sO4q!sO-2Q8rO1S>}!sL4s!su1x!td&~!sO&5DO!+sC/S?0eQ?0eg0319Q>z!z1&AQ3BQ1Cg032AS?1O2S?2!/#z%?1Q1SQ8VO4Q3AQ!s=0_Q8e!s=6gQ>{!s=6!v+$!s=5}Q>|!s=522Q>}!s=63Q>~O4Q3EQ?2!xQ3S?!s'$4eQ?4Q>!&R,$IQ2>p,!3TU5!s%~!s%Q!+m1HS?5!sKE!s$AS?6O1S?7O2S?8!#KI$1GQ7hQ2>Q1[Q!s?%9O2S?:!sB&3f!v\$!}B&4zO2S?;O2S?<!sG&2e!sc$!}U'!si%=O2S?>!sH'!$GI&cO2S??!$G1%cQ1RQ?5O1S?@O2S?AO2S?B!sY3bO2S?C!sY&!/A$$2Q?6!uB%DO2S?EO2S?F!s^/!~e&fO!{&$G!$Xy+fO1Q!t;%HO2S?I!#5z$?JO2S?KO2S?LO2S?MO2S?NO2Q>gQ2IQ?8!#Ep~!#Epi!%pZ4e!%pZ~!%pZ~!%pZ~!%pZZ!%kG[!$:K:jQ=[O7S?O!#YeIO!'vm+!|o%!'a}'?Q!+`#T=^O2S?R!$[&$!sv%S!#U~3Yf0!%hz+!ye~!yetO4Q>gQ?:Q?NQ>gQ7hQ?9f4!y{~!y{~!y{I!+fkJcQ68Q!yQ+!yNP7qQ2>Q7r!yE$!yB9!+f++i!yC~!yCy<Q?MQ>gQ3fQ?;!#8>~!#8>q3h!%,''!,U~%B!#8B~!#8B~!#8B~!#8B~!#8BM!#[QE!'Z{%gO2S?!$Kg,!#8tN7!~>W!+qg+!-6x$!#8j$4z!~K:3f!z6~!z6~!~N'>Q?LQ>gQ2eQ?=!#Cf~!#Cfr!+_A0Q!~O~!~O~!~O~!~O~!~OV;7O7S?U!}u+!#C3V;9O2S?VQ!#C%:e!y$~!y$~!}A+BQ?K!s/$?Q?A!}A~!}At>p+05?!/g3$+05?p+04m!}G~!}G~!}G~!}G~!}GV!%&N/!#N1L@!,CM'!}vIS?W!}y/>@!#<?&?!,-j7S?X!$8d$2<!%4Q$!yg~!yg}!~-&FQ?J!s/$CQ?E!~-~!~-y>!,3U$!$yv&o!~-~!~-~!~-~!~-~!~-W>!~-XD!~-R!#GK/>f0!%5/%!~2&D!#Rp:!~/'>!yh~!yh~!~/&IQ5D!s/$GQ?H!~/~!~/u!%9^%BO1Q2CO2!s5,p+04n!~9~!~9~!~9~!~9^Q?WQ!#:c+!w/,!w;~!w;~!w;$O4!#zj8!#m{%g033IS?Y!#zl%i!#zlbc!#zw3!#ns,!#zlE?ZQ8JO2S?[!$1H$?!#r+$!#rB'!w_%?YQ?ZQ8KO2S?\!sO&\!sO>LO2S?]!sO&]Q4z!sO;MO2S?^!sO&^!sx>qO2S?_!sO&_!#B9$!sO8rO2S?`!sO&`!#7Z$!sO8sO2S?!$46%?a!sx'!#{;4beQ?beg034MQ?Z!#{6%4}Q1CO2S?cQ3D!%d=%8JQ?7O4S?dQ3AQ!s@0K!s@&e!s@4LQ4zO4S?f!s@4M!sZ&g!s@4qQ?@O4S?h!s@4rQ?DO4S?i!s@4s!sZ&jQ3EQ?cO1S?k!#{I2lO2S?meQ?mQ1TQ5DeQ5Deg035V!zl&j!zlcd!zw4!zl&g!zlHQ?kO2S?neQ?nQ>gg036_S?o!$1h%i!tt&k!ttce!u#4!tt&h!|bJpQ3Dg037gS?qQ3_Q8UQ!,Hw$8hO3S?rQ3cO4S?sO4S?tQ1GQ!u:-!sc$Q!s^&X!sP&uO4S?v!sP?W!sP&wO4S?x!sP?i!sP&yO4S?z!sP?n!sP&!uJ$|!sP?y!sP&}O4S?~!uHA6<O4S@0O4S@1!sP?UQ8VQ8mQ5vO3S@2!s^&3O4S@4!u+A!sP%5O4S@6!#}B$@7O2S@8O2S@9O2S@:O2S@;O2S@<O2S@=!#}L%!~}$1vO!%w2&1u!$M'$2@O2!#GN~!#GNo1!%iq:!&3f&!'9i6>5!%;p-S@>!%<#/!s2-!'i?{!$Ef'=>Q7_!%1z+!$U+A!s}G!%XU-!4fe&O3S@?!t239BO8S@@!$VJD!$pk<9U!sv-;x!$VdO!'`X,!zI&hf1!+Lo$@AO2S@B!,}n'f2O2S@C!#J^$S@D!s/%Q1GQ@Cf3!{#%!sg%!$k+&!$TE?Y!#gJ0Q1uf!-@,$O!,4e$!#BV~!#BVig038mS@EQ1q!#R1~!#R1~!#R1E!#g;,!{`@9]!{`$!,dsW?VQ2;Q@A!,dP=!#gc0SO3S@F!sv$!#Ho~!#Hoj2!#H`$!|0'Q9eQ?pQ8QO2S@G!$p]';Q1hQ@G!#8O+O2eg03:CS@HQ?pQ?rO2eQ3_p-0Q6!#9s&?sO3g03;HS@I!#:<-6?!sG-S@JO4Q!sl%@JO2n010!s#$20101eQ?teQ>gQ?vQ@=Q>gQ5!%<\%!}U,6N!tb&S@K!{S~!{S~!{SH!,VG,!#85E!,>t+@L!#eEI@M!tj&9FQ@B!#e75@N!#v;4S!#QB~!#QBpS@O!#5b~!#5b~!#5bm!$]}':P!%I_$!%nr+@P!#5pU1hf!}90Q!yO5Q!#5e~!#5eq!#5c7NO2S@R!#?b%S!#5f+R!uo,O2S@Te!#4v%8X!#5d6uO3Q!#5_:uO3S@U!#5_+U!#5_5v!#5_$xQ@<!#Hn+70!t]%>]!#Hf~!#Hfm!{DY7d!#5SN!+vr+8!$efD!x[&Wf0!&Dq$@VO2S@W!xs,7r!+D1$@XO!&lV32spfRO2S@Y!s}$!#oH~!#oH~!#oH~!#oH~!#oH1!$BaI!+~D%p!$BaZ;!y+&6fO!-%oHkO3S@Z!sz$!#5Z~!#5Z~8!{|$[!&Mt0@[!uz,O2!#5T'W!#5T6w!#5T=wO3S@\!#5T+\!#5T5x!#5T$zQ@;!#5T+6u!tZ+6t!#WDv!{D$!{P%!{Js!%$|5!#WPT7E!#WP0]!'j@/4!sh24Q;j!%lK%@^!#W`|;r!#VI2!#VD`!%DZ96O6S@_!%H4_T!%Gt_X!#X'3O8S@`!%/pY!%/X0!y68=aQ!#X'-!#XJ$4O2S@a!-EW&@a!-EM&@af9!#XI-4!#XI8000S@b!#XX9!%,w-!%,_/f!%,G,!%#6+!%,8,Q6tf?p!&Vk&Wp+04g!+8Tw!#;kx@EQ6I!#JL~!#JL~!#JLF!$^2I=T!#Y0]RQ2;!'/I&!#;i8!$]p'gO3S@!x]%!#Y'~!#Y'~p!'[Y$@d!#Y'1d!#Y'/!#;j&i!#;j6y!#;j=yO3S@e!#;j+e!#;j5z!#;j$|Q@:Q>gQ74!tR%!}F$8m!#Na'f!#Xt~!#Xt~!#XtP=]!#XGJg!#XG+=a!#XG6hf!$lD-g!#XB~!#XBri!#4t~!#4t~!#4tnq!#X71j!#4wU>7!|M&k!#X06!#4j~!#4jp!#4h7bO2S@l!&jK$@m!#4k+l!#3>+O2S@n!#4n'n!#4n6{!#4n={O3S@o!#4n+o!#4n5|!#4n$~Q@9!#IZ+29!t]+28!#yx~!#yxu!#IZE!#HW~>J!#HW?!#F%~!x&%>_O2!#F1+!#E=v28f3!#E=~!#E=~RQ@EQ27!#hc~!#hc~!#hcm>`!#wGb!'Mu$6!#Z/;Q!#w9~!#w9~!#w9+xO2S@p!#E41p!#E47y!#7D6}!#7D=}O3S@q!#7D+q!#7D5~eQ>gQ@1Q@8Q!%7;$5;Q@K!%Xw'!-Wo$2S@rQ!1A=%3<LS@s!t@+1{!&M4$6<O3S@t!#h|~!#h|~!#h|D!,-bD@LQ@P!#hnH!,,f$@BQ@Q!#hN2!#w01!&Sl~!&SlnR!y^$rQ@t!xo~!xok!xl3!'RNP_Q7LQ:!&zO+!x[9Q@r!'$Y~!'$Ypg03=LS@u!~5,qQ4yQ!#|K~!#|K~!#|Ku9]Q69O3S@v!#K=1w!#QGJx!#:z1Q@A!+WI$@y!#KK%z!#Q]6{!#;+~!#;+qQ4vg03>[S@|!'5:+y!#:w%!'4e%!ui%}!'5:+@|Q2lQ2;g03?5!'5<7!,U#'!#3a~!#3a~!#3aJ!'Js$!,+R'!#3a<}!#3a~!#3apS@~O4SA0Q!1R3+qQ!1Qv,1hQ1qQ:pO2SA1O2O2p!4$c$g03?WSA2!s[-EQ1!-ch$A3O2SA4Q2>QA3QA!s9$!#jJ%!s<+!s~%!z+$A6O2O2SA7Q:yQA4QA5!sM3!&l/-3O1SA8O2SA9O2Q:{QA4O1!&}0@A3QA!1o|&!tj%:QA1QA9!,_481hQ!,`tDh!sS&!,_441h!,_48SA!vE$1q!'hU&qO2SA<Q:pQA8Q;1OBSA=O<O6f0O4QA7!#C0~!#C0l!#8&5!'9?D!%l`V!$D?%!-5gIPQ68Q@v!#LK&7!#DKB!stAO!tI0SA>!tLG!%mx,!#UJH!z='!|_$9_!'9B$>f1Q1hQ9_!|:&!&8k'2;!'PL%A@Q2>f2Q9!/9n0!#UE'f0!}Q&NO2SA!3J,+!'9>~!'9>ri3c3Hx!%vt$c!%n/%!1^s%O8!$hp&@T!s+$!#Ly%Q!#Lt-VQ@SO1g03@>SABQ1WQ6N!'<r$1!#M3%!#O2%!#Nj/8XO4!#O:3@0!#O:<@0O3SAC!#O:'AC!#O:4@1!#O:$4Q@7!#O:%!#Q+'1[!'>d$ADO2SAEQ2;Q6j!#Pw%!sO&!$\>$2SAF!u]8ADO1SAG!#O[,AH!$[A~!$[Aq!$9\_!$3iD!~[X!,;8-cQ=pO3SA!-5{'A!,@/G!-3&'!x%%KO3SAL!#Yu07!$Y_I!#Yy&@W!+AV&f1!/8:%!ya1Wf2!$;c$AM!yk&N!#Wi'AM!tX&O!ys&!$$/1!#y#/!$5j$fRp+04k!+Ap~!+ApoRQ>gQAFQAH!#El~!#El~!#ElJ=pQ7LQAK!#ElBAF!+P8~!+P8q!#RJ,ADQ4y!$GK~!$GK~!$GKMAJ!~_CSAP!~Y&!$Fg-!~;%QO2SAR!}x/SASQ!$Fb~!$Fb~!$Fb~!$Fb~!$Fb_!#8z$AI!#Wp$A!$1}0SAU!#WpIAV!tx&!$Fv'A!,3i%AW!#Wp$AX!#Wp5AYQ!$Fn~!$FnpQ!#Qg-AD!#Qg1AD!#Qg%!#G8$+03;f1Q!#Qb'AD!#Ol%[!#QX&ZO2SA!,d#%!s<+!so%!vW%]!#QX$^Q:yQA[QA\!sM3!#QH$_!#QH%[!#QHHA:QAZQA_!#Q=_A!uG%D!#R>&DO2SA`!#Pd/a!#Pd+^!#}Z~!#}Z~!#Py%!&O-1~Q7@!&Np3!$HZ1>5!$HU7:2!$HF/!-aO0!+->H!#D}VAIQ!-RU-!#\_A5Q68QA!%cV+SAb!$F{Y>LQ!/l#]:FQ!/k/]:JQ!/j7F!,]1bQ!vxT!#Hl%QQ7PO3SAc!w--d!&i>l!$'BF1!#UQ,1hQ@V!#=m%ef!%GU%2!~J$e!#4>%f!#4>$gQ1GQ:W!$J]&:W!/i+&:Wf;!,\E-=z!,%]$>f7Q1hQ=z!&Ry$O!&R4D!$+d<!'|-;!$+pDAA!&e=+Lp+04Vp!013&j!/hr0!s+$!#:%~!#:%cp!#W:?!#NQ-@!#U4&h!$#2+!0l,$!#U9,!#U-:hO1Q!#W`$5v!sm$!#W`?@2!#W`63!#W`=3O3SAi!#W`+i!#W`54!#W`$6!%LF%!+Z'$@f!#Q0+?!uW&j!u:86IO1SAk!#WB-l!$#w~!$#w~!$#wD!+XQD=]Q@j!$#wH!+W<$=aQ@k!$iG4!$F`&!$#r~!$#rsAjQAl!#TI~!#TI~!#TIJ;qQ7LQ=p!#TICj!#TI~!#TI|!'w4$!$Kv~!$Kv~!$Kvo!%=Q%T!#N{%m!#N{1n!#N{Jop!$L/-1hQ=`!#>2%p!#N{%q!#N{6r!$L=~!$L=q!#N{/6I!#N{16I!#N{%s!#N{%2a!#N{-6I!#N{%t!#N{&sO2SA!-[w%!s<+!so%!vW%v!#Ac$wQ:yQAtQAu!sM3!#N{$x!#N{%t!#N{LsQAx!#N{b!+n9$=Z!#Np/y!#Np+w!#xV~!#xV~!#xVy!$ce%!#xVNA!/}7+!#=&B!#x%H!,#7,!#x%U=V!#x%/=V!zf&!%[j'!#wx&=S!#wx;AAp!+2%~!+2%z!#wb<n!uo$!#Dg8@m!#F{'8m!'xW%!#F{=8n!#F{65!#F{=5O3SA{!#F{+{!#F{56e!%c]3O4O4g03@^!s|/!%^]$!t#$O2SA|Q?sQ3AQA|Q?u!s/'w!s/'y!s/'{!s/'}!s/&@0!s/'3!s/'5Q3EQA|!&fO6SA}O4SA~eQA~Q7tQ3B!tS$!{,$2SB0Q4}O2SB1QB1Q3BQ!s7$p-0f0!sM+p-0f1g03AgSB2!0UD&DQ1=Q4}!&l:+7wp+051!%\Nbk!s1,jQ!%\N-n!%\NGf1O2!-k]$f!-ix%d1si3e1kn200113300012113d13ei3f1a!s?&f!s?'3135pB013fSB3Q3D!v1%Q3D!v+%!%]D$O4!&nl+SB4Q3A!v^$!sS5NQ1pO4Q4yO4SB5!sN=VQ6c!sN+6!sN?8^!sN+7!sv@r!sN+8!sN=d!uC49!tK@m!s{+:!tK@o!sN+;!sN=bQ2?!sN+<!sv?1~!sN+=!sN&!sW?x!uL4>Q3EQB1O1SB?O3SB@O3SBAO3SBBO3SBCO3SBDO3SBEO3SBFO3SBGO3SBHO3SBIO3SBJg03BlSBK!{i&1hQ5!7<W%BLQ1hQ1WQ5TQ58O!2pd-BMQ1v!$@j'2l!tb+1SBNp,4FRzd!#ev%BNO2SBO!$@y~!$@y~!$@yP!+y+D!$Dh,!vm+!$A3~!$A3qBPQ;!4HU,1tO2SBQ!-Vr+1t!-Vr$BRO1SBS!s<'!sV+hQ2QQ1t!yf%:o!sp3T!-'#,BUQ;L!sG3VQ5I!#\R+BT!#Go$B!2ZG$!#>y&SBWQ;P!sa3XQ2>!tn&2SBY!sl$!s7$!sl%;QBT!-'>0BZQ;T!sl3[QBR!uL&58!-'D-B\Q;W!sT3]!sT,B!sq,!sZ,^!|{$!sC%!--\&1tO2Q!vY,q!vS,1!-[L%!32J&B_!-BD,!--K$!sc$!vA0!%v@%B_!vA0!--E%!t:%!v&/_!v&&_!v&0!--?%!sU%!uH'1u!uv-!--9%!sH1B_!--6,Q1u!s:'!ua$!3-2&B`!ud,5Q!y9-!-4@%!sN+!-14-BbQ;L!sA,c!uj1!%x2%Ba!y,2dQ;P!s[,e!up1!-14%B!-141BfQ;T!s[,g!xn-!-4@/BhQ;W!sN,i!u|-aQ5Q!sN,jQ5T!s=&!-14+!#5[F!#51D!'>[>!'av2^!s/'g!#sb&{!'c<27>O3!-%\4!'bf9!-[d4!sn+;g!sn7!#tl&O3SBk!#tq1!%=i0!+|627!s64:2!%>1%Blf!sj9!sZ5!++2$SBm!-&417Ef7!#ur,!s_5=5O4SBn!t@'o!#O[CF!#r:UUQ68Q!%nn'SBp!#O/B7Z!sxB!-&Y$bO2SBq!t'0O7O8SBr!#t\C!s=9!-YlV@?!-Yl2Bs!#\dI!+um$]!uH-|O2SBtQ9JO3Q:=!'I[$!sG%!-Yo$@?Q:5O3QBqO3SB!,a^&O8SBv!uiZ!wSE!xJC7!-$s'RO2SBw!#U2GBw!w}6x!u:[s!#`uNBtQ7_!vy87PO3QBwO3SBy!vy+!vv~!vvJ11Q24!#F%$z!v{'!'nN$SB{!vQ~!vK&!vF6OO3QBzO3SB|!vF6!ueV;w!$H6,P!-\H$B}!#[lH!xC%}!|>%!sl+;w!su'!-/4$5!u+%:=O3!%}4'O7SB~O8O8SC0!'i-p!,cu4!s%55IQ1Gf8!#}n%!#=r-C1QBRQ!-]9'C2!#@3&WQ!-\b$g!#L/-!#?L'f4!+~G$SC3!#=8'C4!#?4%!-'W&!t715Q!t',hf7!0iT$!sv+5O2f9O2SC6!#A-'!ss&{f=!#B,'!sh'f9!s`,6O2f:!#CW,!$%R&f6!#NM$C7!t>&!s3$8!#|A'C8!uN1!sN$!-'9$6!uj/O!$%63SC9!s5/!s+2!$%?G!'T5$!,gg->fL!#A9$C:Q2=f>fEf!#I<+f?fFfMfCfDfJfKfQfRO?SC!#Lg$;i3g!39z$!,|S%gi3h!s7&!,zt$hi3i!s7&!'Op$ii3j!s7&!'O{$ji3k!s7&!zH$3ki3l!s7&!zS$3li3m!s7%!'Pb%mi3n!s7&!,}3$ni3o!s7&!,}Q$!#M<$!/%4$=!s+$!{R%!'RL~!'RLEO:Q!#]OB4l!#]ObfQ!&;&2!#]O%i!&:wHC<!01D8O2SC=eQ!s&'7tQB1QB3QB5QBIQ!#W4+!$/t'g!$wi%:pp,3FRz!$gn&pO2SC>Q@~!$&5~!$&5~!$&5+!#8R8!0:oB!$wg$!'SdR9`Q2;QA?!'SS~!'SS~!{cAC<Q8NO!+y'%!+WU$O2SC?eQ!s&'!z/,6QBH!z/,!/`6$Q!/Zu$!z&&fQ!yw~!yws!#tEX!$?/f!$`H16cO2O3SC@!#?xMC@Q69!#?x$!$?B,!#sxO!->l$1O2SCA!#t,&tQ!%o2%cO2SCB!#<$+BQ23O2Q=u!#s}:!,9$,3HKWO3SCC!tI$!|1~!|1~!|12VO2SCD!/KF-O2SCEeQ!s&'!|4,7QBG!|44!/Jh$!|4~!|4~!|4~!|4O8^!|4%F!|4OF!|4d!|&58^O2SCG!|&,G!|&AQ!{o~!{o~!{o2CD!/C8-O2SCHeQ!s&'!{d,8QBF!{d4!/Be$!#8r~!#8r~!#8r~!#8rLrO2SCIO3SCJ!{gOJ!$9'$CK!{jq!t]%L!{j,L!{j~!{j~!{jT!/'p,O2SCMeQ!s&'!{j,9QBEQ!#xu/WQ1e!#Q%$1WQ5`Q5W!#Si/6u!#xo'!#xb%sdQBOQBPQ;!5>O$1!#oP-!s8%!#lk'WO2Q:o!sM+SCN!#oR/!sf,!#lg-CN!#lg$CN!#Tb/Q;P!t>-!#lb,!sV%;QCN!#oT2!sV-!#l]'W!#oU0!sI6CNp,1S!#UO+W!s;%Q!#oW$!1U?%!#oT+!/Ma'1tQ6tO!/MV&!uf%O!#r:0!sc'!ue0O!ue&O!ue3!t:,!ud/O!ud&O!#r:3!sU+!u@'6t!#r:1!sH4CO!/Ll,Q6t!s:&!#r:%]!ua25]!xJ-!-|E%!3w;&CP!ua1!sc'!ua0P!ua&P!ua4!t:+!ua/P!ua&P!ua4!sU+!xF+`!ua2!sH4CPQ5]!xD,`!s:&!#qt~!#qt2!#p03!#oO,!#o$-Ef7Q!#nY&!#7xB!#la[!#ks]xO2SCQ!+oA$!#ks&!#kZ,!t_C!#ie~!#ie,CQ!-sb'!#iLM!#h#~5!te&:mQ!#gf6!#ei$!#ef~!#ef8C1!#d;,WQ;|!#8N,!#e$+Q!#db32?O2Q!#dQ,!#bgu!#b],p,1S!#bX6!v4$;pB213g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$!#aJ~!#aJ{C<!-E;8O2SCReQ!s&'!#>2+:QBD!#Fv3!%,5$!#Fv~!#Fv~!#Fv~!#Fv<A!/R0H!%$Q$!#FOfAQ!#;G$AW!#O$~!#O$~!#O$Mm!#F</SeQ!s&'!{0,;QBC!#O$4p!#O$~!#O$~!#O$~!#O$PoO2SCTO3SCU!#O$NU!#O$%V!#O$q!t]$W!#O$+W!#O$~!#O$~!#O$Ro!{j0XeQ!s&'!{j,<QBB!{j+!&#?$L!$h`%!{j&sQ!#pY~!#pY~!#pYG!-]SB!$hS$!-]SR=WQ2;QAz!-]?~!-]?~!-]?&!#>wA!,Ui1O2SCYeQ!s&&SCZ!z#-=QBA!#6k370!#6k~!#6k~!#6k~!#6k@!&ez'!#6RF:S!#6R%[!#6Rj@X!#6G'@X!#6G~!#6G~!#6GQ!,QX,O2SC\eQ!s&'!#6G/@Q!{X0>QB?!{X,BLQBMQ29!#^>2z!#^>&BQQBUQBVQBWQBXQBZQB[QB\QB]Q!$O94!4Kt%!#YB+!/Yx'1tQ2!$Rf%!4LA&C]!#YB0!sc'!#YB/!'GM%C]!#YB3!t:+!#YB-]!#YB%]!#YB3!sU+!#Xx&28!#YB1!sH4C]!/YU,Q28!s:&1CQB`QBbQBcQBdQBeQBfQBgQBhQBiQ!$Lb~!$Lb>!#Yl,!$HuD!#YED!$D_D!$Bm~!$Bm0!+iE&!#X-6!$=0~!$=0:C1QC4!#V#56!#V#~2ZQ!$93&pB!#U\~!#U\~!#U\Vx!#U\9^eQ!s&'>b!#53$!+[0<g03D7SC_!t8&C!$hH&B4QBJO3SC`O3SCaeQCaQ50Q5|!$h8$CbQC`O!xT$Cbg03E=SCcQ33g03FDQ?kQ3E!$ps%?1!tp%AQ?1!1h7%!$gK%CdQ3EQ?1O1!+[g$1!2:W-1!s/1!8=h-7!+JM:!sk4!8?w1!8?-'8O1SCe!tS%f!slD!si/!s2'CeO!tO=3=!tX:2!tg7!uK%5O1SCgO1SChO1SCi!t,7!uX9!t+:Ch!si9!uW<!vE22Q!tS%SCj!siF!so21Q!s\H1!s%7!u7+gO!tM$kO1SCl!st5!sv9!vx2!sp%k!sd7!vl?!s%$!y1I!s+22Q!tzS2!s/1!s2$6YO1SCm!so7O!vgC2!s;4!s2$8\!st;!szI1!s>3!1vq$!suX!s{/!s%$!ua=O!$E89!s$5Q3Eg03GGO1O5SCnQ!1t}%sO1SCoO1SCpQ6<Q3AQ3_!s/:EQ3_!t6'SCq!u9$?Q?1O1Q9gQ?!1sk+2SCr!sD6Z!$dH$!s<2`!s<8f!s<1!sv8c!s`8t!s<8v!sv5E!s4'!%%r7Csg03HLSCtQ3:Q?3Q?lQ2mQ!$JF^g!s1,!$JQ%!$JF%j!x4<2QA}O5O7Q!#9^$udQCug03IXp,2fxQ33QCnQCpQCqQCs!tt&A}p+04n!tv]h!u%4!tv&k!tv;SCvQ7y!$L?$Q3!3:c&lQ3<g03JcQ8OQ3=O1SCwQ!#;/'40!tB%?1QCd!s='V!sF-r!sF+82Q4s!s40t!s40u!s40x!s4+>~!s/'|!sF'!2'1%!s4&c!s/'v!sf,87!st/88!s409!s40:!s40;!s4,e!tF42Q8>!sT0?!s4,P!s=-A!s=,`!s=-C!s=,Z!s=-E!sy0F!s40G!s40H!s40IO1!#?B+!s$aSCxQ3Ag03KlSCyg03M2SCz!2%r,1Q8t!,{6$4Q3AQCyQCz!'bb%4y!+gP'!s=&NQ1p!s=$}!+g9$Cy!#3w+{QCo!u:$cQ!'lz'!'li'!'lX'!'lG'!'l6'!'k}'?j!s/&!'l-'40Q?D!+hb%!s=-!#R1&!sB742!s=9r!s=9s!s=9t!s=9u!s=9x!s=9y!s=883!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=%!'t12!s$c!t6$qQ?r!s/&8X!s/'W!s/'i!s/'n!s/'y!sS3@2!sJ-EQ?q!~8,|!t<3!%@z$?qO2SC!%7C$q!s{&8X!un%!s=3W!s=9n!s=6n!sk9n!sk9i!sT9W!s=&EQC}!$`l3C|!u;&B!#OF$SC~Q3D!s4%QB>!26K+!s}$!sB/=Q8v!s=6<Q8t!s=6;Q8c!s=69!t/>8Q8f!s=67Q8`!s=66Q8Z!s=64!t//EQC~!#9=79SD0Q>e!#S@%50Q3Bg03N8SD1Q5|!,+s$2SD2Q3DQ!s9,Q!s[$O4SD3!#SF$D2g03OA!#@z+6<!#@}%!#By4Cv!#Ah%SD!th$!t2$8QD3O3dQ6=g03PBSD5Q16f0O1Q1!6}M$!+|i%6f2O1f!73L%!$=w$Ef3!5'C$Ef!3`\%SD6!#ZD%!sI+!1E'$!s/$0O2!sc&6f3O1!sA$!#Zt%SD7QD6!sB&4O1!t$$!sB&g03P`!4|r%3f0n20!%JF&12!s-%0i3p2b!&Nx$pi3q2b!,[y$q!s+$5SD8Q!uM4D7pB113p!s+$q!s+$5SD9f0Q1<Q3;Q1VQ3:O1SD:!0sM&:O!#]-&6E!sK%!uO$Q1<QD:O2O3d!&<X$3;!9c:$f3f2Q:jQCbQC`!s+$!#Xv&!$jx$o!$jxbiQ!#Ek2!#E`%lO!$jxGD;!1>S$r1l!vG$rf1QCc!ya6D4O7f0O6ON!2zV+1Gg03QDSD<QD;g03RIQD0O1SD!3SY'3^Q!%Ph$3`f0g03SMg03TUQ?3g03U]O2QD!4|g$3cO3SD>!v{$!9D&$f!{b$?!,1q$51!2x:4!tM%V`SD!7?b%4mQD;QD0O4!2|':o!#HF%m!2|'%!s@%f0Q!,+~$!u;$Wd!u;&AO2O1g03XfSDBQD!s_%g03Ym!sG&CO!3e\$O!7/_%pB!2yK$!v?/QD<!%N|%0!xYcj!xd4!xY&m!xYJDQ!w_0!w4+!w'+2!w'8Q!v~+nQDD!v~?5!5_c%4n!v~:DQ!vt%QDBQDD!sy&!ve9!3%TW53!tO%5!9Pf%DE!3%W/AQ3CQ3!9PJ-ZO4Q3FO3SDF!uw%!3%sTZ!3%s/50!3%s'50!&st$!8tD,!s<-!8tJ,!6z`AZf1O8SD!3&=$!3&@1o!3&@Jn!tB%!3&@P55!};%H!y&1O2!s$9!x#$!3&C8!{r22!{rcl!s1,k!{r0o!{rJI!{rC4!{rA50QDI!{r@!7H[%50!{r:I!{r/!yQ&!{r4!vT03!vTcm!v_4!zR,!vTHJQD=f1!vT51P!#><$Q!yA3!vQ01QDJ!vQ5DE!v:+1!v:'J!v:/J!sb&!v:1!~~Y7!w[&5!~~&K!~~/!~b%6!~be4!~b,4!~L$50!~b1!s<&1!~b,!~=853!~=J52!su%!~=R9!~=%L!~=d!za+5!zaco!s1,n!za02!zaHQD=f3!z^86!z^$!un%8!~:B4!uD&6!uDb50!uO4!uD&3!}#JM!#3i?!7MZ%54!#3i04!|U'M!|U/M!sP%!|U3!vH57!~$%L!v?>5!v?&7!v?c!vJ5!|0,!v?HN!#3W5K!v$+5!v$'N!v$/N!u9%!v$0!#3UX;!wG&9!#3U%O!#3U4:!#3Ud8!#3U+8!#3?$4!#3U0!s<&5!#3UB7!#3UJ6!su%!#3UQ=f!3B-f!zL29!}n-;!}nB8!zU&:!zUc4!s1,3!zU07!zUJP!}n@!#lm%58!}n18!zl'P!zl/!#4`$!zl2!ul/9!ul&;!ulc5!uw4!yv,!ulHQ!}C6O!uU+9!uU'Q!uU/Q!u9%!uU-!}AY?!vr&=!}A&R!}A5>!}Ae<!}A,<!}'%8!}A1!s<&9O2SDS!}DA;!}DK:!sx%!}DRA!}Dh!y|+;!y|&=!y|c7!s1,6!y|0:!#=xI!|g>!4'q%5<!|g1<Q!,_/,5>!u8c8!uC4!u8&;!|6JT!{g/T!u#%!{g0!|O/R!u=+=Q1V!#xt$DUg03[0SDVQ!s%$!w_%1{g03\2SDW!-{U$!zZ$3QAGQ!s8$Q20O2SDXO3QAk!s9&!zb$!tF'SDY!&5;'!tQ?!vh+?!vhc9!vs4!|U,!vhHZQCw!vh+Z!u}%C{!vh9!y>-@!y>&>!y>1>QDUQ!vr/>Q1{Q!vm+9!vm+!vb0!~Z+=!~Z%:!|c$!tQ'!}6%ef0O1QDYQD8Q!#b?'!t=$!#b7%=!#b72>!#b7+U!#b7/!#;a&Q!sM$=!::A&<!sj$dO3QDUO3Q:jQ1=QDU!~q$!u{9!4/B%5!4/B$SD[!u~+@f0!u}0@!u}0;O2SD\O3SD]!v''SD^!v-6!4-w$5<O2SD_O2SD`O3SD!3\g$O4i3s1bpB013sf1Q3>f0O6!ty;A!ty&?!wv1?!vb$!tw-?!tw0:!wvB>!tn%;!wv0g03\oSDb!#9yU!9#4%5!9#44!#9v$D!#9vd!9#4+!+sh%5>!#9v0!s<&?O2SDc!#9v@!9#=J5@!sx%!#9vQ!9#@cf@QDb!wDM!5ft%5B!y:1BQ!:3,'!wU2C!wUe!5g,+!/7C%5!5g,0!s<'>O2SDd!wUA!5g0J5?!sx%!wU-!#GS'BQ!:0\'!s>3SO2Q3U!s>5YO2Q3\O3!x301PfD!#HF,!5gl[QDa!x2,!x%=C!x%&A!x%1A!~=3A!~=0<O2SDe!~@@@!w[+SDfO2SDgO3SDh!x|7B!x|YQDh!x},@!x},@!#5R'O2QDf!#fiJQDh!88Q$!y4,QDh!xd$!tl&!5e#8QDhO!5eY/QDh!&BD$!s[$!4/,+!s>$!s:$L!sR1!z%2!tD&>!v]%!z&%!:8&0QDh!&dZ%!yI'A!,~>$Di!z?5A!z?$SDj!zB5A!zB$SDk!zE8C!zE-E!zES!yM+!#:E'lQ>g!#@j0!#;<,!z,$a!y37AQDlO3SDm!y7SQDl!sy$!y8'!4Cs+!#;d&!0oi$DnQD_O2O<SDo!y>IaO8SDp!yA3a!w{$!yABa!yA3a!yA%SDq!yD4aO3SDr!yG4!s=$s!yJ4!tM$=!{_%5SDt!yM8aO4SDu!xr0@!yP&v!-'h$Dw!sD3!yS$x!yS$SDy!sD3!yV$z!yV$SD{!yY3B!yY-!4FC5SD|O2SD}O2SD~O2SE0O2SE1O2SE2O2SE3O2SE4O2SE5O2SE6O2SE7O2f0Q>gQDmQE7g03]I!y@'!z/&DQDXg03^W!s>'!&jP~!&jPkAPQAS!+S3&iO!&hh~!&hhoSE8Q:jQ4}Q4yQ4}!$n+%AD!23K'SE9!'t\%0135SE:!wS~!wSlVQA!+QT05BO!,<r~!,<rp2;QAZ!&d&$E;eQ2mQ1@QDXO2SE<g03_cSE=!#QL'E>O6SE?g03a3!#}/$Q3F!x/%QE<O1SE@!%#5~!%#5~!%#5'!$jp@c!%7G1!$~qB2;Q@VQAeO!$~i,2sp!$~j~!$~jpSEA!}^$[!'4j$EBeQEBe!}}3E9Q7s!}n'!xq~!xq~!xqK!'>8%o!xqOAfQ!',M$!3n<'!xy~!xy|!#32%7sO2SECeQ!s&$<QE>O6O7O9Q>gQDoQE6g03bAQDlQD^QDnQD_Q6Ig03cdp!/~FUp,2H!#=D%D]QDn!#=J'e:!suap!#S9'p+05;!3SK$5:QA<!$2+$CQ!{`%4O!{`$!{Y6!x,%!{[~!{[~!{[YO!{[Qf0!{R~!{R~!{R+!xP&!{M,CQ=ZO7!{P$pQE5g03fRSED!zH\QD^Q6IQD`Q!sk`]!{|%!sk_!{u$Q1qQD\p+05!3\;~!3\;iQ@MQ!,%w6j!#B\~!#B\q5;e!#G851q!#G8,E!#G8/F!w^~!w^lxQ@{!,7,4j!#G<~!#G<u!/rF$SEG!#G<'\O2QE=!#j~+O!2s`$!&Aq$qf0O2!,du$!x1'!s^'!-S7$2O2O2g03gjSEH!x[$!sD%!#^g&!#br$4}!sw,2O2SEI!&zL$EE!#Y#&35f0Q4y!tX,=!tX%!s\'!&{D'!'~P$!''c%!sn'A!yk$JO!s;1!'}z$EKQ:yQEIQEJ!sA,!'}^%EI!''?Af2!6Z_$!04,%EL!'}[%!'{|,E!,8\%!'H3'!s%/!t$&!#:@3!'P%3!&ZG+>5!24|12Q7i!'P#x!%hf/lO2SEM!2zK$ENQ!'LFXENQ69!&LX,!%6O'!/7s99U!/=|;!+r+85O6SEO!s[;@_!su<T!s@<X!s@<Z!/`[nEM!vr[MQ9J!vr/7\O7!s$0!%:CL!-{vd!}G$@A!~v,@!9}Q$9Xf3Q9Xf4Q9Xf5Q9Xf6Q9Xf7Q9Xf8!/XR%2;!$Xi%EP!~'%:UO2!&OT$!s$/!#^`,!%:l-!-zAJ!1T>+!8JD'5!t{%5Q2r!t{$;yO2SEQ!sN'!'P6%!sM-b!#3A$R!sH'Y!sH4\!sH%S!sH'V!sH4W!sH%T!sH'P!sH4T!sH%U!sH%p,1S!sC-MO!#j`%2;Q3i!s?,:^!s\%V!#9~'f5f2O:!x`$!#9}$!'/_%!s2$Sg03hFSEWQ!$VA1!2|>%4!s>2p!%Xd$!s>4!8$91!sC3V!sC?!7fY/!sC3!7J+,!sC4!$'<'2g!s`6!7J;-!$XY$!s$1!z%%XeQEWQ6A!s4%Ye!{J$Si3t2x!/BF$tOBQE8QAEeQE?!{J,AD!#;B/ADQE@!z^%Q!#;0$E<!#:v+AD!#8n$Z!#:v%!{8$!#:v/>!#:l'AD!#:l,!5kw$!#:l%!sd&AZO2SE[O!s;1!'g6$E\Q:yQEZQE[!sA,!'g&%EZ!#:lFEL!'g$%!'ez,E!-}$~!-}$i!#4A<!s%1!'f-2}!'f-E!#<x64Q=5O!1sK/!&o:,!0mX7!s6%:2!sO1!#=QD!'e7[!#99@=Q7LQC!4Tq&!'d{^7R!'d{H!&h@[EM!tt':<!t6\=<!1n`|!&j6-7O2SE!,RV'E^!0k1Hb!#AABAd!/WG$8!&$V}!#>5:!|iJA!'fZ&!&$q%f6!2D:%!s<%!/:a$2f3O2SE_!&eb$Q!&f6$!:e\%=B!1iL&=Bf@!%YK$7ff7!/Q'&!t&$Wf7f8O2SE`!,3`$>!&fa$E`!0gU$!/PX$!#>b'!s+G!%RtU!#?L:!#?F,p,1Sf!&96$fO!#=F&!#?c+!#>,&!sH,T!sH2V!sH4W!sH2Y!sH4\!sH2^!sH4b!sH1!#>c'!sH,h!sj2!#A]'!sI,!#A]+!s$/!/=T2!#=5+!/=U7fOp!'k90dp+04e!$lA&!$a/$B!&Un%D!#@N,!#SM~!#SMcp!#B:,QEXeQ!#?:'p!#?4&!#Wt~!#WtigQ!,-+05>!#Wo~!#Woq74!#\O66I!#\O,a!#\O/b!#|a~!#|ajoQAr!,:L-!wY~!wYu2;QA!4Qt$SEc!#\J'`!#\J&!$3$$!#\H,6I!#H+/!x&$!s\'g!#\H+Q!#\C3QDdO!#\A/6I!#HI$d!#HI%aO!#\A6!s]%6!sZ,!#HQ+sO!#HQ,!sl&AsO2SEeO!s;1!'`d$EfQ:yQEdQEe!sA,!'`X%Ed!#HQJsQAxQ!'_[,Ef!#\5-!sg&!#[~8@>!#[Z~!#Vr$]!1]M$Eg!#W[Zg!#[Ok!#YbV]!u,[]Q;u!u,/EO!#YXY!#Y'4=`!{Y,A!0jj$!#Y'%!y{$!#Xa%!3Ve$!5EC$2!2_U$!#X^@!#?x$EU!s+$T!s+$S!s+$R!#>C5!#V]+!#>C$EQ!#=t,EV!#W%$f2!-#h/!#;8F>gQDqQE4Q=eQ=g!1M%e4t!4&@,t!u+$Q2<!-p;$Eh!1LrA4tQ3!3|U&!sX%i!1Lc~!1Lc~!1LcR?!1_pBQEhf!1Lc~!1Lcx4t!1L^'3g!1LY$Ej!xt:!xk$Ei!1LO~!1LO~!1LOU?TQ!1LOGE!'~2~!'~2qO4SEkO@SEl!1LR/4t!1LM'EmO2SEnQ9tQ9y!1/wkt!1/w2!#4'%!#RQ%!#3V%o!1/wL!zM&!1/w~!1/w~!1/wR!#4/E!47T~!47Tt!zD%p!1/w%!z3%qQ>3Q>4!#;-ct!4>H,t!16z'3g!/Gb$Er!#58A!16k~!16k~!16kT!#58$!16kDEr!yr~!yru9sO@SEsQ9uQEm!16k$Etg03iNSEu!$5Q]!$bS&F!$bS/AO2SEvO3SEw!$\D'ExQ6I!$bY2!7I1$5BO2SEyO2SEzp+05D!#W~~!#W~{D!#W~~!#W~tSE{!#X%+!#W^~!#W^}!w9~!w9t!#WS+EzO2SE|!#V,%!{^%}O6SE~!#\Z/!/u7$Ea!3y+$F0!;QO'6IO2SF1!$Fy~!$Fyt!#Ve>>5f1Q;jO4SF2!#VhB!1ax,!0BUV!&V5%!1^f'F3!#LZA!1cL$!1@HR!s+$V!un,!1Vb$2;QApQE_O2SF4Q2;f!1?}<!s+$V!'?{/1SfQ!+yX~!+yXq!uf&s!z}&5QF1O2eQE|Q!{S$F6g03jfQEw!#8@$!$Gh%u!$Gh_FQ1qQEv!#9:~!#9:o!$Gh750!$Gh~!$GhtSF7!#9?,!$GH~!$GH~!w>~!w>w!$G=+EvO2SF8!$Ef+AO2SF9O6SF:!#9F6E!}G&;!;co+qO2SF<!#9F~!#9F~!#9F-!#96D!#9'9!1t|B!3w`$!#9-,=!#h8D!sw@!'Zi$!sw->!#:#F!-Wl'!#:#Z9XQ!1iy$9Y!1iy$F?!1SO'@y!#::%@!#::$@A!#::I!#~9-!#:?~!#:?w1!{v&AQF<O2eQF8Q!|L%B!#up$CQEA!|V79Q!,?:$3ZO2SFCO2SFD!#i~,!0SP$_O2!$l#$FE!s[01pO2SF!5Jc$F!+j#&6s!sR&H!sR1RQ36O1SFIO2SFJ!#jc&p!$c~~!$c~~!$c~0!#CKW!$d=$!&z|&:k!1KA+FK!#r<n!&|/2_O2O3Q!'+RR!sl+!-tg,O7SFL!tbXCJ!tO0SFM!tRP!u@%FIO2!tZ-O!&v>G!|?&!$p[&!719$SFN!{\0@V!{\&!0B4%!$q2+p!zv%SFO!sT1rO2SFP!sW$SFQ!sZ0!tu$!{V+!$i@~!$i@|!vT&ZQ!#3&$!#v&&!~o%AZQ!~d'S!s<$H!s<'!~F+!$rC-Ci3u3A5!&b1$ui3v3A!'ut%vi3w3A!'v:%wi3x3A0!s@%xi3y3A0!s@%yi3z3A0!'uS$zQ>gQDrQE3!#vK%ElQ!#i\'EpQ!#b['EsQEtg03lGSFT!#[s\!#[H$EzQE{QE~QF6g03maQEw!#Is%!t&^!#Is,QF7QF:Q!#7e$=OB!#7e5!#7O$!#6v$!#6k';>!#6X~!#6X~!#6XP!#5x<!#4?<!#3jH!'c_'!#3WM!#3D$!~q%!~[28^!~[~!~[~!~[2!~P%!~=2!z',!~=,6O!0Sy$!sh$3!sh$3w!s+$x!s+$yp!}k,sQE2Q>g!6/#$QDa!6GI6!s=$!6A>'SFU!s@1!6;l'SFV!s=-!6;m'SFWO2SFXO2!$&I&!~v$!{X:!$H[5!$2q9]!#[2'Y!#HzY!#=IF!25$'OO3SFZ!s-&[Q7LQ!$M$+F!1B<GE]!1E<$F]Q7LQFZ!sd+^!$McD!u8W!tt%!4f:+F_!ttG:5!2to$F`!tt2a!$Pw[@_!#KYG!1G#'Fb!t9E!swA^Q68!2DQ,Fc!u0ZE!+%~A!x9%!2_=+Fd!$T<~!x9-e!tfB`!tf2f!tf\A>!-`\1!#8$9c!sg?!sZ:b!s@<e!s@<f!wr>!sZ;d!s@;!#:_:aQF_O7!sE<^QF!$nO27!$Wng!'%j<!1=K'1W!,tg$SFgf0O2!/<4&=EQF!0$i$!sP/!$n:$Fhf1!sP,!0kh$LO2QF!$;X$1Gf6Q2;f3!2}W%Q2>Q1Zf!8CF%!3Bz-gO2!,cL,!s@%=H!,c_/!1%2$f!1w0%!sp%7!sC+7!$Y2+f8!t=$!so${!#I?'f9!2~s$Fi!s|$Q1GQ:Y!sD,:!1J$$Fj!sD+!ud%FiQ=!3ig%1hQ=If7O2SFk!$pu$!sJ'j!sJ+Fkf:!#>R+O!#>\-!$YYf!+@#,!u/$7JQ3iO2!#aZ+,1!3w~,5f6p!6+/&Np!6PL&ip+04mO!',7$;i3{!+>\$0!'+-${i3|!s7&!'+9$|i3}!s7&!'+D$}i3~!+?j%!'+m$~!wV+p!4m'$Fl!s8$DQ1GQ3m!s2$!'8>$!3J@$e!s+$i!w&,2M!u<%2;Q:^p,!;=t$SFm!sE'h!sE-!ua+!sJ%nO2SFoO2SFpO2SFqO2SFrO2SFs!w>%SFteSFuQFtg03oESFv!#~O+C!#~O/>O2SFwO3SFx!#~O'FyQ5vQ6m!#~U+DcO2SFzQFvQFx!sC&!#J9%v!sz%!s:%1qQFwfd!$?lc!,fXG!'<6$5v!+kA+SF{!tIb]Q1CQAK!+'a'!#V]%UO2SF|!t_F1hQ5v!'C'$6U!tg/}!#B~@!$dg2!#J\=!$k>Qj!#7Q;U!#8G;O!#?_=!t6;T!t6<BQ7X!#7}-!#;@'!/=FJ!#7j%B!$hHOGf1!,s1$1Gf3Q1Gf4Q1Gf5!}5$E!,On&!s$%!/>B7!#3y$!s+$!$fB8FpQ2NQ2IQ3mQ2DQFl!$M9-!uB%;i406!#3K$pB2140i41!s6%1!s6$1i42!s6%2!s6$2i43!s6%3!s6$3SF~!#qx0!#R4:!#Qb+!v,5!yi~!yi~!yi?7X!s@;;!2`|&!z,7w!z,hB!%-^@!z6=f6Q1GQ;9!1?r$!z=/z!z=S!s+$}f0QFoQ2e!zF<7O!uU%;!z<%!z2%!z$%!yv%i44!z-%4!s6$4i45!s6%5!s6$5!#t|,FwO2SG0!#t|+>O2SG1O6SG2!#Ze3;!s+$<Q!#u0'6j!#?3'6j!,8G$G3!#u6$G!&]N,35!#5}L!w@4!#s~Y!zp~!zpG7Z!s@<\!s@;:<!s@<?!#H2;=Q=kO!#H027SG5!#v+BF>!s@;:A!s@<C!#UcG!s+$=rQAKO3!'Y-$G6Q!#vL17!#vPP!}zNB!2bj,B013a!y{K!~99f7Q1Gf8Q1Gf9Q1Gf:!{k$?Q=v!~N1O2O2SG7!sD$@Q9Xf<Q9Xf=!|,&AO!|,&8!#x5%O!#x9=!#32L!s+$!1J=/f0Q2;QA6!}R%F<QFmQ2i!#3U4!#yC55!,c--!#3^6!uR$A!~c0A1!t7%!~M'eQG0QG1O6O;QF{Q!#AWEQ!#]Z/!+{O=?!&;0$!%0|8!#]sD!|i:!#XoF!,Hm'!sjX!2UJ$O!sjB!#4,<!#U;<!#4G<E^!#B|:!-&wD!},4!-q&K!#R$'1!#Qt'1f!=C2$!|c$Q@C!#C4'2;Q2<f3O2!#C;1!-'}0!{|4!-qZ8!#C;$!6U\,!#o3%!%#I%!#C?'!{?;SG9!#Bo,:!#BoOQ!#Bc~!#BcF!z<AO!#aj/!$nt&!x~-U!#AuU!xl0!#AQ,!0[B%l!#Y<$!x>%X!#A<@f0QFs!#4A&2!=a_$!wsA!s+$!#@h$5QE;eSG:!#lB&SG;!$+i83iO2SG!#4c%!#5M$ADO2SG=!sJ,!#@[&G3!sB&!#mJ%pB0135!xXE!$%>:j!#jvXO!$#]0G?!$'A]AL!#RC'!#S-EL!+Wi+I!#=G/!y>H!vF%9Xf!2^$%f0!$#Q$G@Q!$$_15vO2SGA!#Dq'G!-bB$!sU$!#;g'!yK+!#:w%]!x:$!#tF$2SGB!yB%!t%'Z!xX&CQ9XQ!xK+AZ!#:C%!x@&!#rb+!#:CJ!#N'~!#N'd9BQ@_!#883!/95J!~80B!6gb7!#Ll2Q9E!$yw$!~A$!/9i6!~A/!s+$\f0QFr!#?e-Sf5O6!~IASGD!$XB0!#S/SQ!#S%~!#S%z=[Q7T!#=R6n!#RIa!v:5!#R78Q=^f!8/x-!,km6!xP5!s+${f0QFq!#E@1Sf7O7p!#7|M!$Yr'FzO2SGE!%0y&cO2SGFO6SGG!#QT30!s+$!2j~&Ea!#7w-6IO2SGH!#7w-!#QI~!#QI~!#QI~!#QIM!#:'9=lQ=k!38q%!s$1SGI!#QIC3!#QIt!#Q0$!$[W-7!#Q0~!#Q0}Q9XQ=wQ=v!,3R%!s$0SGJ!{e$4!#Q00G8!$]H%O!#P}~QAv!#P}%1QFn!#P}@!#8G%!#PxF5!~/0As!#=[%!}|&eQGEQGFO6O;i463SAP!sa$!$<3%p!$12'FUQFX!$/y/FuQFtQFvQFyQ6o!,tb%!#om'!s8%!#om0!s:%!#om$`!#omfCT!#omH6o!#n+,GK!#omfCT!#Ce'!#obJ6o!#ob5GLQF~Q!#a\Gp!#a\+p!#XU%M!#a\%N!#79~!#79D!#^e~!#^eKCT!#^e'O!#^e~!#^ei!#]z;!-dz$6oO2!xS&P!#^&~!#^&/p!#^&~!#^&-pO2Q!zs'!#^&-GKQGLQG9Q!#Q84!#Q,$!#Px/!{w&GM!#Px%Q!{l/!#Pxu!#PK_!+PKI!+P=%!#P@c!#P646oO2SGR!#P6+R!#P6>Q!#Oz-!#Oo5!x0$!w7&!#Oo-!x0&DQ!#E1G!x0,!#E1$S!#4v~!#4vE!#B:~!#B:<O!#B:~!#B:i!#AO9P!#AO~!#AO/p!#AO~!#AO%!{;$SO!#AO2p!#AH8VQFW!#AH<rQ6u!#AH0!s8$!#AH1!s:$!#AH$\!#AHgI!#AHIr!#?j-T!#AHgI!#AHTr!#AH6U!#AHKs!#AH+s!#;s%V!#AH%WO!#AH~!#AH~!#AHmI!#AH'X!#AH~!#AH~!#AH,r!#AH'Y!#AH~!#AH/s!#AH~!#AH-sO2Q!zs'!#AH/TQGU!#AHK!{w&GV!#AH%ZO!#AH~!#AHb!,:oH!,:a%!#AHoFP!#3@'FP!#A=^!w}$!w+&!#A=/!w}%!#A=I!w},!#A=$[O!#A=~!#A=~!#A=^X!#A=~!#A=~QGY!#A=~!#A=/s!#A=~!#A=%!{;$[O!#A=E!#A4;vQ6y!#A40!s8$!#A41!s:$!#A4$[!#A4f!$Jo%vO2SG\!#A?I!$LP-G]!#A?fG\!#A?T!$LE6G^!#A?Kw!#A?+!543%G_!#A?%`O!#A?~!#A?~!#A?lG\!#A?'a!#A?~!#A?~!#A?,v!#A?'b!#A?~!#A?/w!#A?~!#A?-wO2Q!zs'!#A?/]QG^!#A?K!{w&G_!#A?%cO!#A?~!#A?a!zl&c!zf$SGd!#AMG!#3r%d!$,<m!#[z5vO2SG!6I^+Ge!#Ac^!xI$!wP&!#Ac/!xI%!#AcI!xI,!#Ac$fO!#Ac~!#Ac~!#Ac^a!#Ac~!#Ac~QGb!#Ac~!#Ac/w!#Ac~!#Ac%!{;$fO!#AcD!&P:%DseQ>gQDtQE1!%$Z0!86_4!s=$!81-'SG!sT-!3[]&5<O5SGh!%$=1!#Bj-2?Q6{!#Bj/!s8%!#Bj0!s:%!#Bj$W!#Bjf;q!#A1B5k!#@y+i!#BWf;q!#BWS2?!#BW6j!#BWKz!#BW+!:^,%Gk!#BW%lO!#BW~!#BW~!#BWl;q!#BW'm!#BW~!#BW~!#BW+2?!#BW'n!#BW~!#BW/z!#BW~!#BW-zO2Q!zs'!#BW/iQGj!#BWK!{w&Gk!#BW%oO!#BW~!#BWj;qO3SGp!#BWNp!#BW~!0MX$Gq!#BW+q!#BW^!xI$!wP&!#BW/!xI%!#BWI!xI,!#BW$rO!#BW~!#BW~!#BW^m!#BW~!#BW~QGn!#BW~!#BW/z!#BW~!#BW%!{;$rO!#BWDQ>gQGgQGh!#AY<6Q6~!#AY0!s8$!#AY1!s:$!#AY$S!#AYf>!#wSI26!#@'-s!#Aaf>!#wST26!#Aa6t!#AaK|!#Aa+|!#<4%u!#Aa%vO!#Aa~!#Aa~!#Aal>!#wS+w!#Aa~!#Aa~!#Aa,6!#Aa'x!#Aa~!#Aa/|!#Aa~!#Aa-|O2Q!zs'!#Aa/sQGt!#AaK!{w&Gu!#Aa%yO!#Aa~!#Aaj>IO3SGz!#AaNz!#Aa~!2zZ$G{!#Aa+{!#Aa^!xI$!wP&!#Aa/!xI%!#AaI!xI,!#Aa$|O!#Aa~!#Aa~!#Aa^w!#Aa~!#Aa~QGx!#Aa~!#Aa/|!#Aa~!#Aa%!{;$|O!#AaE!#AX:1~p+05?!#AZ/!s:'!#A\0!s<'!#A^$R!#A^f:R!#A^H1~!#@$-}!#A^f:R!#A^S1~!#A^6~!#A^J!1M`&1hQ7!6<R%H0!#A^$H1O!#A^~!#A^~!#A^c=s!#AS$H2!#AS~!#AS~!#AS+1~!#AS&H3!#AS~!#AS-!ym$!#AS~!#AS&!t7$!zh'!#AS/}QG~!#ASJ!{l'H0!#AS$H!%?n/!#AS~!#ASV!,nCI!,n5%!#A:u1~O2SH5!#3@'H5!#A:]!x0%!%8X'!#A:,!x0%!#A:H!x0-6IO2SH6O!#A:~!#A:~!#A:]!#4]$!#A:~!#A:{H3!#A:~!#A:-!#4J$!#A:~s!{;&6O!#A:D!#wL$!1rM$DuQE0!#wL/!-=1$20!9%=&QDaQ!&9#'1nO1SH7O2SH8Q4yQ1qO5!#B1;8mQ20!#B/$g040eQ33QFxQ!05O$!t2$QA`QG9QG:O9!#A}f!/rRD!#A}$8m!#@G+!#Azf=p!#AzS8m!#Az4!#4#JAD!#4#$A]!#4#%9!#4#~!#4#~!#4#^!#\L1=p!#\L%!#4=~!#4=~Q1hQAN!y+%!#4E~!#4E,!y_$!#4E~A!&EP$Q!z`'!#NYXH7Q1q!#NW/!s8%!#NU0!s:%!#NS$Q!#3Tf!$GR$!#5C$:!#3_HH7!#M$,H!#3bgH:!#3bSH7!#N^5H<!#N^JH!/7}+H!6>G$SH=!#N^%>O!#N^~!#N^~!#N^c!#3p'H:!#i>&H?!#Ni~!#Ni~!#Ni+H7!#Ni'@!#Ni~!#Ni-!yx$!#Ni~!#Ni&!t7$!zs'!#Ni-H;QH<!#NiJ!{w'H=!#Ni%AO!#Ni~!#Nia!#i>'H:O3SHB!#i>MHB!#i>~!#6I%C!#3d+C!#O&]!xI%!wP&!#O&-!xI&!#B%H!xI-!#B%$DO!#O&~!#O&~!#O&^?!#O&~!#O&~QH@!#Ac~!#Ac-!#4c$!#Ac~s!{;&DO!#O&FQDu!#O$$wQD~g042;SHEQ1=QDv!+}}/B!+}}b<!s1,;Q!+}}-?!+}}HHFg042YSHGQCxQ3!%/9$1Q21f<Q3QO!5/V$=Q21O2SHHO6QDwQ!+{G$21Q1=!+aA$f0Q2!7e,$13sQHHQDif0!%TE$31!u}$yQD}Q!ux&x!ux&HFQ!tD&!%$B$1Q3Uf<Q3S!tD+3UO2SHIO6QDy!tD&3U!tD/3U!tD,IQDj!tD2{QD|!tD'z!tD4Y!tD'\f<Q3Y!tD,\O2SHJO6QD{!tD'\!tD0\!tD,JQDk!tD-3^Q3df:f1g043]f1Q3bQ3bQ6=f0O5O2i472HrpB014!8+d$0O4!s$?i483Hms!yx$!~D$3;i494__rc!s:$9!sq$8i4:4Hinv!s4$:!%jM$n211100001012!s/$0!~2%;i4;3Hf!tT%;!sSE<2HR!sR$<!sRC!uH$3!sL'0!sL-124000i4=1e!u-$=i4>5Hacc!uQ%>i4?4Hac!uK%?i4@4Hsok!s4$@i4A3Hfb!s3$Ai4B3Hv!s3%Bi4C5Hpin!sk%Ci4D4Hsc!~$%Di4E4Hsc!~<%Ei4F3HB!sA%Fi4G3HB!s@%G!,:qW4g!,_4%e!,#v3!9`9$ff!9`9cd!9`9+d!+Bk$`O2O!+{G+!s<'a!{,$!9`9=c!+{DI4b!su%!9`9Qi!,#sbO2ei4H3F!{H%4Hi4I3F24!z2$Ii4J3F56!s3$J!z?+0!zk;K3F6!s`%K!zl?!|W%L3F88!sS$Li4M4F12!s4%M!{{EN4F13!td%N!sTEO3F8!s3$4O!tdEP4Q!%]Z&Pi4Q3X!v6&Qi4R3X!v6&Ri4S3X!v6&S!v6ET3X!v6&T!tPEU3X!v6&Ui4V4X!v6'V!u`EW4X!v6'W!sTEX3X!v6&X!tdEY3_H!#5F$Yi4Z4Q20!td%Z!#3w6!t61[3_H!sS%[!sSE\3_H7!sS$\!u8E]3_H!ue%]!t$E^3_H5!sS$^!t$E_3_H!wx%_!sSE`3_H3!sS$`!tUEa3_H!}1$4a!sSEb3_H1!sS$b!tUEc3_H!x>%c!t$Ed2_H!sR$d!xjC!sx%i4e4HSPL!s4$e!t-+!{Y:!t$1!sL7!yl%f3C6!|{%fi4g3MZm!s3$gi4h2T6!s2$h!vJ%i4i2A!xZ%i!tLCi4j2A!xY%j!txHb!sLH!vtD!ul2!wB<k2A!xC%k!sREl2A!xB%l!sR?!wn+ai4m3SST!s3$m!t,En3SPB!sS$n!uTHb!sLH!vHlo3SSS!sS$o!sSEp3RTC!sS$p!vJH`i4q2MP!s2$q!t,Er2M!tY%r!uTHa!vn~!vn\s3Hsc!sS$s!sS'!#8A<t2H!vm%ti4u3HG!#E^$ui4v2MF!s2$v!t@Ew3HAG!sS$w!sSEx3HRD!sS$x!sSEy3HR!tn%y!sSC!sF+!~=?_!sLH`!sLHa!sLH!xk~!xk1!x>%z3HS!#:E$zi4{3HRZ!s3${!tzCi4|2H!#3'$|!yL+!#7y;}4Wlb!#J2$}i4~3HHI!s3$~i503HflpB2150i513HFK!s3$1i523HKF!s3$2i533HINpB0153i544HOUT!s4$4!twD555Hstrm!sU$5!yYD563H!#5T$56!sSE73HH!z[$57!sSE83HPV!sS$8!sSE92HW!sR$9!sRE:2HS!sR$:!sRE;3Hsp!sS$;!y4D5<2H!~x$5<i5=3Hgz!s3$=i5>2Hv!s2$>i5?2P8!s2$?i5@3P!4mb$5@i5A3P19!s3$Ai5B3P22!s3$Bi5C2P!s?%Ci5D3P1!sf%Di5E2P!sK%Ei5F3HX!s3%Fi5G3HX1!s3$Gi5H3HX!t4%Hi5I4H144!s4$Ii5J4HFR!{7$5Ji5K3HAF!s3$Ki5L3HDI!s3$Li5M1!u6%Mi5N1!uZ%Ni5O3lft!s3$Oi5P5regs!t6%Pi5Q1Y!s1$QpB0134i5R2m!t`%Ri5S4regs!s4$So").
Qed.

End Walk.
End FXG.
