(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,             ):                (         ) with the AddrA qualifier wrote no change:
   the text holds no image value. Relabel only: the statements are the 11-15 ones. *)
(* reloc14 b1a65d1ebb31dd347b78e7d8f929a019 *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;          ): EXTRA's body from D_EXB (+0x10f4), the entry
   pieces: no extra field (exA_none: status := NAME_STATE, on to NAME's body +0x161c). On DGzA_1's kit and the EXTRA
   head (the record head with the EXTRA walks' stops,                      ). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FlushPendF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DGzA_9 () := KReplay.lz_vm "#%G4C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!s}g:!tv&A6a4AF6a!wD25Logic3and!v5i!u<+5FRMSD!syp4SPL!sxq7SPLD176!s{v44!w082eq00C8!{FUPropExec4getrK!|tD!~1>1Z!~&/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!sC=addI!uQ?0C!#3Cq9ds_gzhead!#4g;4list!tHh8GzHeader9gzh_extraK!#6,B2!#3,kApiF6a:gzx_cellsA!wM<2lt!yw@1!s`>e!xK=po!y,=6modulo!z9Y6MemRel4cell!vMg6Segs6a8s6a_segs!wk<3nat!|}4!sE21!yOo8gzh_text!w+=opp!t@uime!s{o6gzh_os!syo=!|a+_len!uxthcrc!}@r8gzx_buf!}>=4land!tDwstrA!vAtna!y;q;gzh_comment!#<\9x00I!#38T4LibA5ExecF7mstepsF!#=Lamkst!#4#m7s6a_rom!#5d_9!s7$_outK!#:x@2!#;@<prod00K!sFA1!t-B1!#=Jr:set_status!t%tNAME_STATE!v4=bool00!wcY9!#A\$Tac6reg_inK!t5A2C!{`76eq_i!~yi!#LX+<region_facts!uTY8DSLayout8p_wind!#>/=3mul!#CSvw_size!u5b6p_prev!slehead!u\s<ds_hash!u_g=p_pending_buf!txs>ds_lit_buf!w[istr!#5kY8Z!sl'zp_ou!#Av<6of_natC!#Hf;length!#4#scs_out_rev!t%s7ds!vW%!zFscs_avail!vn$!w\a5zp_i!#C<f6ZIface7arr!#D6i!uj08cs_input!#6yp5dsh_K!#[Wq6dka_fr!txq9dsh_flush!t|whiC;!s|a7!yf%A:HIGHMEM_LOI!#N]?0C4!~h&5Lists4List2In!#HEq;gzx_r!#S~%!#DXfDKitDA@disj_zrf_of_gzxD!#V+vapartA!#Ec_<!tv$franges!trr<!vy$egionsA!#Ae73not!#Y_C1!|7lPremA8nul_lenA!#L%8or!#DpW3D6S@DeflBlkApi6_free3ZRF!u3q7gzx_shA!s|q:aslice_ok!ycW!#Nt,3rng!#3/cShadowA3shz!#8tU!sr+5DAImg5pseg!{?h8Callee6a8!sL$wi!#48g9!s|%F6a<win_shad_!vcg!#6l%8amem!swg9!w\%WrA3sh!#J[34Znat5Nat2Z9is_nonneg!#7f'9micromega9SatDivModCZ_div!sP&!sW'!#KY;div!stCmod!stJ>pow_po!tu'!~e8!#kZ$0!sj<:pow!sf+!tg4:ZM!s1';!s_%!w8$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKin!#k;=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!x[<8B!um&!sH6!{+-CZ!sT$Checker_sound!#tz72eq!#\e>bool01!t:A=!t:0!sR6!{z&4f!#Y_i!#C8%6shz_mD!w[I5!~$@1!ten9shz_shz0D!#Ax78!#\_$_!vG,!#79'div9Zplus_mod!#=+j4shz0!uUn7cell_m!uS97and_!#4;4!sC%5False!#d33!#CM+2!s@<1!#GYX7BitsLib2BR!#Nzp2F!#ahq2RZ!#`Qw!#ap$!#XUup!#YUyhead!#M6_5cells!#XNqge!#Z5b;zsl_scalars!sqb9zsl!#Y1l<!#Lr,a:zsl_outA!$5jh!{F,6RZmisc!s{q3CST!uyt5rod!uts3GD!$&n`6mapped!#5\`6BR!#b>]!#gb&;d!{/d!sq':dsl_array!}fg9TreeM!s0$tree_len!toc9dsl_pendA!sob8dsl_SIZE!#<wm<ds6a!$60%!$=DhRtCellsA9rt!$4F&!#YNX3DS68ds6!ui%!#5D`8z!vY'!#AGa6StackA8stk_!#AJf5AUB218Ck6aStmt<ck_tabs_!#BNj!$E#-r!#Wci!sz-!#zB%s_amem!#BW+!#f9$7ListDef6Forall02I!#4lX!#}9$8sidecond!#~%Z!sn+c_deno!#4qY!#~o+3mkE!#tE;3app!t/c6NoVals!smc2F!$%Rc3F0'K!x'i3!sn`6!z-%01!slY!$FR,4expr0:!snj3!snj2!snj1!wtj5!snj1K!$Xq?5Instr;branch_!sX%!#_k;7div_mod!sG<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_!$C,-!sL5mod!sL'K!#X8?!#aR/2!#VwC5Psatz!#^u7!sO8!sxL4!#\0=3Pol!$QLA3!t6K5!sOK7!vVN1!#Z$?!#aRF7!#[9H!#_NE5!sIE4C!~6c2e!#V'h!#Zo$Sym6sh0_rd!$A^^3rdn!$d&:?!s<26BvBase=bytes_le_to_Z!#M7p8apart_ij!#at5;ZifyClasses;rew_iff_rev!#\o2Peano2lt!siB5mkrel!#ov=6inj_l!#?JY:FillWinMem5!uJ$C!#B893nth!#H+Y!#zT3:zr!#}L&!#>mb=symex_read_!$V?=9mod_small!w4B9and_morph!sOB6eq_iff!#da8!x`%f!t;C6mkapp2!sLB3in!y}78ZifyInst7Inj_Z_Z!y^Eapp!{mg7DGzA_R06DGF_lG!#HZB1!#Gj_9scs!#Gkh=!t^%_o!}D$!#f973and!t~[!t7,7pins_okI!#B?h0!#7wdvv!uJc8vb_go!#JAe8f!soj7rg!so$!#OP_!#I[&!#ON`7flat_ok!#Na<snd!t0`6sok!t/@f!$VDi!~9$9:sh_top_leS!#<cJ>Riscv!sE+8store_ok!xUc>!#8/$!su'I!#<38!$&$5!#;h3e!$n~@;bv_unsigned!#6IA7!#=l%!$J$<to_na!#4`c8!{I&!|:W!$5J,6acc_in!ska<rng_acc_litZ!#GdM3!u{Y7!u{%F7accs!y]\!sl'8run_accs!#Pr_3cfg01!#3v_5aview!$[Hd;entry!%$E$!v9a<!|n$F!$&P%!uR_9sym!%&#%!vCa6s!uT$00K!slg!tZa!uK-!#8r`3run!$z>=N00!#4M@5bv_eq!#:E`reg!|Z]!vu+_reg!#=Tdchang!#s$Z!sn-sr_pi!#JfZ!}L'sr_i!#=7ainv!vyc4s_pc!sh`9mem!#GS^!v-+_log!#T]U7CatExec6wbytes!#T_RZ_to_le_!sc$!$7d9x!#Jn[!#z8$@!s7$_out_!ts&!st_>!st,refl!vQ^D!$aS$_!uz0!u`asub!$S>&_here!#wrm=DI_s!$pX&D!t#n:!t#%top!s|o<AF!x\&_ZD!vs`:in!$W2n!tn'frame_keep3DC>!s~gGzA_93FXG4Walk!t/&spill!vwo>!s~$144!u2$!u1x?!t1+!u4&!#9$a:!$v;$_sub".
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
       AddrA.f___asan_memcpy; AddrA.f_crc32; AddrA.f__tr_flush_bits] [].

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
Local Ltac fr_peel HFR :=
  repeat first [ (eapply frame_keep3D; kit_side)
               | (apply frame_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HFR.

Local Ltac splits_and := repeat match goal with |- _ /\ _ => split end.
(** * The extra field's spills: sh(&s->gzhead) at SP + 88, &s->gzindex and its shadow at SP + 152 / 144, the shadow of
    &s->pending_buf_size at SP + 136; the first trip adds &s->pending_buf and its shadow (SP + 80 / 64), left (SP + 72)
    and the copy (SP + 56) *)
(* zlib 1.4 (                  , a14.dis +0x110c .. +0x123c): sh(&s->gzhead) at SP + 80, &s->gzindex and its shadow
   at SP + 136 / 128, the shadow of &s->pending_buf_size at SP + 88 *)
Definition EXSP0 (m : word -> option byte) : Prop :=
  cell s6a_segs m (SP + 80) 8 ((S + 56) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (SP + 136) 8 (S + 64)
  /\ cell s6a_segs m (SP + 128) 8 ((S + 64) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 88) 8 ((S + 24) / 2 ^ 3 + 2147450880).

(* zlib 1.4: the first trip adds &s->pending_buf and its shadow (SP + 64 / 56) and the copy (SP + 24, 64 bits);
   left is not spilled (it stays in s11), so lft is unused here; it is kept for the callers' shape *)
Definition EXSP1 (m : word -> option byte) (lft c : Z) : Prop :=
  cell s6a_segs m (SP + 64) 8 (S + 16) /\ cell s6a_segs m (SP + 56) 8 ((S + 16) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 24) 8 c.

(* zlib 1.4: the first trip stores &strm->adler at SP + 48 before its hcrc test (EXSP2a), and &s->pending_buf_size at
   SP + 72 where both of its paths join (+0x130c) *)
Definition EXSP2a (m : word -> option byte) : Prop :=
  cell s6a_segs m (SP + 48) 8 (p_strm p + 96).

Definition EXSP2 (m : word -> option byte) : Prop :=
  cell s6a_segs m (SP + 72) 8 (S + 24) /\ cell s6a_segs m (SP + 48) 8 (p_strm p + 96).



Lemma land65535A : forall x, Z.land x 65535 = x mod 2 ^ 16.
Proof using.
  intros x. change 65535 with (Z.ones 16). apply Z.land_ones. exact (proj1 (Z.leb_le 0 16) eq_refl).
Qed.

(* (no lia in these two closed facts: in this Section it would draw on the Lets and drag section variables in) *)
Lemma cell_low2of4A : forall m a v, cell s6a_segs m a 4 v -> cell s6a_segs m a 2 (Z.land v 65535).
Proof using.
  intros m a v H. unfold cell in *.
  pose proof (rdn_firstn s6a_segs m 4 (zw a) _ 2 H (proj1 (Nat.leb_le 2 4) eq_refl)) as H2.
  eapply (SymAux.cell_mod s6a_segs); [exact H2|]. rewrite land65535A. change (8 * Z.of_nat 2) with 16.
  apply Z.mod_mod. cbv. discriminate.
Qed.

(** * EXTRA's body (+0x1104, D_EXB) with no extra field: status := NAME_STATE, on to NAME's body (+0x1620).
    zlib 1.4: sh(S + 56) is spilled to SP + 80 first; S + 8 and its shadow come from SP + 184 / SP + 176 *)
Lemma exA_none : forall regs m1 m X (regs0 : bvmap 5 word),
  DI m1 m X -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 27 = zw S -> getr regs 19 = zw (S + 56) ->
  ds_gzhead X = G -> gzh_extra gzh = None ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x1104)) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x1620)) : word) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (set_status X NAME_STATE) /\ AF M /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M)
    /\ SPLD144 p sp M
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_9 ()) [] "#:TZp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nQ1>g005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006_S1Df3f2f1O<g0086S1E!sY>Q1Df3O8g009JS1Fg009eS1G!sF$f4f2O3Q!s<$;8S1H!sn,5flush!sL&O5g00<JS1I!sG%!s;%3O2O2g00=_S1J!tL&spf5O3g00?4S1K!v0%?NS1Lf8g00@OS1MQ!w:$A2S1N!w$/Og00APS1Pg00AlS1QQ15Q1OO2dO3!t5$BOS1Rg00CSS!tR&Q!sh&!s%+1!s+$!xF$TO1S1UO1!t'%V!s,%WO2S1XO1S1YO3Q!tn$Q1Lf9Q!td$!su'1Q!x]%ZO1S1[O1S1\Q1PQ!t`&\!t`&Q1R!tN4!s%D1!s%O!v7&]O1S1^O1S1_O1S1`!uJ%!s$1S1a!s=7!sE,b!s,%cO1S1d!ur/:!ur-!tE%2!tK/eO1S1fO1S1gO1S1h!v#-h!v#,p,1SO1!s}/;!s}1!vi$iO1S1j!sh-j!sh,g00D0S1kp,1S!vu1!uu$l!t\%mO1S1nO2S1oO1S1p!t@$g00DMS1qg00DkS1rf9O1p,1G!t]&?g00FES1sQ1q!sl%tg00FeS1up,3gzhO1g00H;S1vQ!sK-wO3p,3HGXg00H]!}O+Gp,!||$Np,!}k$gzhO6!|O%J7S1xg00JSS1y!tO$2S1z!sB%K1S1{Q!uU$G!uU1!zf$|O1S1}O1S1~O1S20O2S21g00KMS22Q1O!sY$;O1S23O2S24O2S25Q1F!uW$qg00KjS26!t'+8O1S27O2S28Q1yO3S29!tU%LJS2:g00MLS2;!uJ,g00N`S2<Q!s%'g00O?S2=!v%$2>O1S2?O1S2@Q26g00O^S2A!v['Q!tp,:O1S2BO2S2CO2S2DO5S2E!tu$FQ1{g00Q3!sT-_O1S2FO2S2GO1S2HQ!sz,O2S2IQ1x!s9-Q2GO2S2JO2S2KQ1FQ2:Q!u:'!vw'27O2Q!u=-Q2@O1S2LO1S2MO1S2NO1S2Og00QPS2P!t<+5S2Q!tu+Q1yQ!sB-2S2R!tX$!s9+Q!wF%SO2S2T!tX:1NQ!xC$2UO2Q!vU'ReS2V!sl,!vB$WO5S2X!sl>!y<%eO1S2YO1S2ZO1S2[O2S2\Q2Op,1EO5S2]!u5/!s;$2S2^Q1xp,1E!u#&_O2S2`!vY;!w}$aQ2@g00T8S2b!v</c!v<1b!v</d!v<$b!uN2eO2S2f!uN>}O1S2gO2!u;%NO5S2h!u;2NO2S2i!u;%N!u;&jO2S2k!s~;n!sv'CO5S2l!sv2!tg$m!sv%C!sv&nO2S2o!wFD1!|c&p!#6N%2q!xF-URS2r!uv2sO5S2t!tO,2HQ!sJ,O2S2u!vU$r!{E2vO2S2w!}c%VgS2xQ!#4T+p,1Eg00X?!w4/1NQ1a!sx%y!u3%O4S2!#3|%X]S2{g00Z5S2|!sm-N!sP&3S2}Q!sH$[JS2~!sH-C!sH+30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3Cg00\bS3DQ1>Q1>Q3DQ1BQ1B!s/,!uA$]<S3E!wg%RNGg00^DS3Fp,2fxfCQ1MQ1<!#6V01!s21!s%8[O1S3GO!#<#=O1S3HQ1PO3S3IfAg00_ES3JO5Q!tK'2!tK41!s/11!t`72Q1iO1S3KO1S3LO1S3MO1S3N!tT=O!tT&Pf1Q3JO5S3QO4!v:%`XS3Rg00a_S3Sg00b?S3TQ1qQ1qO2S3Ug00b_S3V!s9%Q1XQ1DO4g00c?S3WQ3UO1S3XO3S3YfBf0O3!zr$!#EiJQ1Df0f1g00c_S3Zf@g00e:S3[O2O<!sp$!#EtB1O8S3\!|:'!#Ep%1f?!tW&!#Ek91O5Q!#Ef-1O!zY$]O2!s\$!#Eg,1O3S3^Q16Q15O1S3_!#>s$fUS3`g00g5S3af0Q3SQ3_!#@E,TO1!w:$!s?41!#E9$3b!sG:2YO1S3c!sB&WQ3_O1O3O3O3S3dO2g00h<S3eO3S3f!#Ah+4f!|s$gQ1LfEf1O2O3!#JO$i201rpB1120O2!s$,i213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2f0Q1zQ3CQ1FQ25Q3!|i%!|{<Q!|v-!{L+GQ3IfE!z7$Q!z7&Q3RQ3YfF!yG[Q3ZfDQ!y=,!xp6CO3Q!x?'3^Q3_Q!vO+!vF%I!vF/!vA5!v:'!v5'!v0-!v#%1FQ29Q3A!v0VKQ3IfI!v07J!v0_H!v0AG!v0CM!v0]!v#$1FQ2EQ3@!v0VOQ3IfM!v07N!v0_L!v0AK!v0CQ!v0]!v#$1FQ2KQ3?!v0VSQ3IfQ!v07R!v0_P!v0AO!v0CU!v0]!v#$1FQ2QQ3>!v0VWQ3IfU!v07V!v0_T!v0AS!v0CY!v0]!v#$1FQ2TQ3=!v0V[Q3IfY!v07Z!v0_X!v0AW!v0C]!v0]!v#$1FQ2XQ3<!v0V_Q3If]!v07^!v0_\!v0A[!v0Ca!v0]!v#$1FQ2]Q3;!v0VcQ3Ifa!v07b!v0_`!v0A_!v0Ce!v0]!v#$1FQ2`Q3:!v0VgQ3Ife!v07f!v0_d!v0Ac!v0Ci!v0]!v#$1FQ2cQ39!v0VkQ3Ifi!v07j!v0_h!v0Ag!v0Cm!v0]!v#$1FQ2fQ38!v0VoQ3Ifm!v07n!v0_l!v0Ak!v0Cq!v0]!v#$1FQ2hQ37!v0VsQ3Ifq!v07r!v0_p!v0Ao!v0Cu!v0]!v#$1FQ2kQ36!v0VwQ3Ifu!v07v!v0_t!v0As!v0Cy!v0]!v#$1FQ2lQ35!v0V{Q3Ify!v07z!v0_x!v0Aw!v0C}!v0]!v#$1FQ2oQ34!v0Up+01@Q3If}!v37~!v3_|!v3A{!v3Bp+01B!v6]!v,$1FQ2tQ33!v6YDQ3I!tT$!v96p+01C!v<^p+01A!v?@!w`$!vBFF!vB]!v9$1FQ2wQ32!vBYH!vB&F!vB:G!vBbE!vBDD!vBFJ!vB]!v9$1FQ2zQ31!vBYL!vB&J!vB:K!vBbI!vBDH!vBFN!vB]!v9$1FQ2}Q30!vBYP!vB&N!vB:O!vBbM!vBDL!vBFR!vB]}Q30g00h\S3hQ1t!#o`,Q1tQ2xf0!#t{$!#oN'i241o!sh$4f5Q1wp+01BO6Q2xQ1w!sR2g00i8!v6C!#h,'ra!vC/p,2HH!v7%1FQ1{p,1K!sF$O2S3i!s7$2sp!#zx,`O1S3jO2S3kO2S3lO2S3m!se+!#t;$SO2S3nQ!#~T&!$%'1!#mT11Q3bO1S3oO1S3p!#m34qO2S3rQ!t=%sO2S3!#t%'xQ1yg00jSS3up,1pO1O2S3v!tG%Q!s:'g00k[S3wQ1Og00l8S3x!v2$!sT%yO2S3z!t,&{O2S3|!uD/g00mRS3}!t,,~!t,'!s:&Q!si$40!si%41O2S42!si2nXS43!si+44!si&!s:'Q!tk'o^S45!tk,46O2S47!t$&8O2S49!t$111;S4:!t$,;!t$':!t$+g012HS4<!s}&!wR$7O1S4=O2S4>O2S4?!t0&@O2S4A!t023gS4B!t0,C!t0'!s:&!xJ'mO1S4DO1S4EO2S4F!sy&GO2S4H!sy24mS4I!z[$!sz%J!sz'!s;'Q1kg0163S4Kg016SS4LQ1qg0173g018NS4M!vD'!sg$NO1S4Og019fQ!sA2PO2S4Q!t\&RO2S4S!tY/;CS4T!tY-U!yl$kQ!s;+g01<HS4V!tN%=Z!t-3WO2S4X!t-&YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4a!#3o%mQ4a!#60XV!#60%T!#609U!#60aS!#60CR!#60EX!#60[!v9%1FQ3tQ4`!vBYZ!vB&X!vB:Y!vBbW!vBDV!vBF\!vB]!v9$1FQ3|Q4_!vBY^!vB&\!vB:]!vBb[!vBDZ!vBF`!vB]!v9$1FQ42Q4^!vBYb!vB&`!vB:a!vBb_!vBD^!vBFd!vB\!v9%1FQ49Q4]!vBYf!vB&d!vB:e!vBbc!vBDb!vBFh!vB]!v9$1FQ4AQ4\!vBYj!vB&h!vB:i!vBbg!vBDf!vBFl!vB]!v9$1FQ4HQ4[!vBYn!vB&l!vB:m!vBbk!vBDj!vBE20!vB]!v9$1FQ4SQ4Z!vBX22!vB%20!vB921!vBbo!vBDn!vBF4!vB]SQ4Zg01?3p!#LCd{Q1yQ1DO2S4b!s4$Dp,1KO2S4cO2g01@GS4d!t6^AO<Q1x!s}+g01A]!u,j!sO'O2S4eQ1{!s6'Q1N!$6d$4fO2S4g!tD$C5!u;cFQ1{g01DKQ1S!sG+O2S4!tO$!#Or61Q3oO1S4jO1S4kO2S4lO2S4mO2!#GT$E^S4ng01F=S4oQ3UQ!$<V&f1Q4Kf0O1O4g01FTS4pO3S4qg01Go!zf>p,1L!$EW%f2O2S4rQ4Kf1O1p,3HGAg01IK!seB!$Q^9!uv%qQ1qQ!ty3f0O4Q4pO3g01JeS4sg01K!ttCO7S4tQ4rf1!{i'i251w!{n$5!s+$4S4uQ1Fg01MKS4v!|M$qp,1EQ1yO3O1S4wQ4sQ4t!#UD%!sn'!tw$!$T:$!sZ$tQ!$F>+g01MdS4x!sG'f0O2S4yO3S4z!ss+NQ1kQ4Kg01NFf1O1!#O&%3!#L>${!t~,61l!tx$6!tA6!$G7'Q!t,%|!t,+CQ!sj,!se&4wg01O]S4}!#Uj'E!tB,Q4hO2!yt'!$N^$O2!sf%!#31$S4~!t+%!xi'4O2Q4Kf3O1O3f0Q4uQ4~f1f7Q4Kf6O1f5O3i272_HpB0127i282AG!s2$8!x=$2n20110!s#$12!s/&i291HpB2129O:i2:3Hin!sZ$:!s+$5!s+$4!y7$nQ4qQ!xv$P7!x_&!|@+!y#-O6S50Q!zb+!v30!xr&!zv$Sg01QC!}o'3RNG!zc:7!yF%RYS51!sU3Q20O4S52Q1FQ4w!#Xj$Q2yO2Q!sR4!yd$4!t[+!yj24z!sX5NQ4{!sX-!y%24|!sX5C!sX5!xt$T2S53!tX-1!{>+!xZ&5!#o,X2<!#;[%:!#;[9;!#;[`29!#;[B28!#;[E>!#;[[!xH$g01U4S55g01V@!u7+!xj'!$_R$1WH!s@13S57Q1FQ!w>-!s>'8g01X^!s=49O2S5:O2S5;Q!wV[@!wV&>!wV:?!wVb=!wVD<!wVF!#siY!sV%f0Q56Q5;!v{$7Q5:!vK\!#sr%2!#sr92!#sra2!#srC2!#srE2F!vKc!vB$1FQ58Q59!vK\!#s{%2!#s{92!#s{a2!#s{C2!#s{E2J!vKc!vB'!~2$Z9S5<!$_^$kQ20Q27O2S5=O2S5>!tm${!s<$2Q1OQ2gO2O!#ww$qQ1q!s/,1!$j2%Q26f1Q23O2Q1y!vI&!s>'0!s>2{f!$mF$2!t4'1f0O2g01[J!wc%memf1Q1Sf0f1O2S5?O4!uZ'i2;3RHI!uQ$;O2i2<3RLO!s5$<O2O2S5@!sy%Q4lO2S5Af6Q5>Q5@g01\XQ4NO1S5B!#I9%4OO2S5Cg01]=S5D!#hN+!#Ee-!$qP%5EO2S5FO2S5GQ!#i$%yQ!s7%H!#fy']nS5I!sn,5FO!#?^'!s+%S5Jg01^KS5K!$k3/CO2!sy&!$k\-!s9'CO2S5L!s4'D!sy1Q5D!#kb+!t_%MQ4;Q!te'Q5I!sF1!t`3Ng01_<S5OQ1OQ3jO2S5P!#>'%1!v@$Q!so&3jO2!s?&3k!sl3R!#M-&!sY$Sg01_dS5Tg01`@S5U!t&%!#F9$!#AQ$=2Ha!x#$=S5VQ5SQ5T!t6'!t'/!sF$WQ!tl%!wL%XQ!ta+5E!ta+!uq%Y!td1Z!t#&!tO%5E!tO,!tI'[!sH'H!tA1\!tA&4kO2S5]!tA,4k!tA+4l!u|3^!t>04k!t>5_!ua0!sh0!sF$`!tF&2BO2S5a!tF,2B!tF+2C!tF3b!tF02B!tF5c!sH'L!t>1dQ5DQ1SQ4F!#I%,5e!vm&f!w-'eO2S5g!yk0!sK&!tY3hQ5Dp,1S!sh&iQ3n!s]/!sA-j!sa3kQ5KQ!$lJ1!ut'!$l<,Q!{r,s!{r51SQ4?!uB/l!t=&m!tR'!~x$!tc0Q!sK&!t_3o!sw&3r!sw/p!sw&q!sf'pO2S5r!sw1!sK'!tp2S5t!xO'!sE$u!xO-F!xO,G!s\3v!xO1F!xO5w!yo0!sh0!sF$x!tF'3O2S5y!tF-3!tF,4!tF3z!tF13!tF5{!tF14!tF3|Q5Kp!$x}&S5!#Nn$!$}G&5~!s^'7O2S60!s4'8O2S61!tY062!yo%G!vw%63Q5~!yo2!sA'!u<365!x6&2!#QN-66!sU&7!sj&66O2S68!x60!sK+9!sz3:!zk$V!zk8V!zk8W!si1p-0p-0Q1qQ3Wg01`dS6;O1Q1sQ6;O1g01aPS6<Q1qf!t|$=g01anS6>Q1q!sE$bLS6?g01c0S6@!s;'c[S6Ag01d:S6BQ6Bg01dZS6Cg01e:S6DQ!sQ&Q6AQ!sG$Q!sB%^S6E!sB:fBS6F!sB7f3O6S6Gg01ffS6H!se:gJS6I!#Z[$h5S6J!s1&XS6KQ1qQ13O2S6LQ!s?'i;S6MQ1qQ20O2S6NQ!s4&!y6$OO3O3S6Pg01i^S6Q!sC&1cO2S6RO4g01jES6SO7O7Q!uG9Q!uB:4O6S6TQ!u=9Q!u8$Q6PQ6Qg01jeS6U!s7$!tM%OO2S6VQ10Q4jO1O3S6WO4Q!tU%O7Q1vQ6BO1!t&BJ!s+$LQ6NO3S6XQ6QQ!sm+S6YO8g01k!sh-CO2S6Zg01kjf0f2g01l\S6[Q3`g01m6S6\O2S6]Q1K!s9&Vf0f2O2Q6\O3dg01nB!u3$yf1O3O4S6^i2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!~g$Ai2B4__p!s4%Bi2C4__p!#EZ$C!{P,4}Q1Ff1!{x$kf0Q5=O2S6_!x0$O2Q1Ff!|R$6_Q4l!#Cx$!sQ&1!x~&`!#;y2A!s+$B!s+$Cf!#3G$!%85~11!sk:;O1S6!%7},S6bO1S6c!$3E2!s$SS6d!#GU%5~p,1GfKO4i2D7__arith!wR$Di2E8__sat145!s8$Ei2F!s8'6!s8$Fi2G!s8'7!s8$Gi2H!s8'8!s8$Hi2I!s8'9!s8$Ii2J!s8&50!s8$Ji2K!s8'1!s8$Ki2L!s8'2!s8$Li2M!s8'3!s8$Mi2N!s8'4!s8$Ni2O!s8'!u&%Oi2P!s8'!u&%Pi2Q!s8'!u&%Qi2R!s8'!u&%Ri2S!s8'!u&%Si2T!s8&6!u&%Ti2U!s8'!u&%Ui2V!s8'!u&%Vi2W!s8'!u&%Wi2X!s8'!u&%Xi2Y!s8'!u&%Yi2Z!s8'!u&%Zi2[!s8'!u&%[i2\!s8'!u&%\i2]4cstr!s4$]!|4$7i2^3WG!$yX$^!#b3<Q5Ag01nap!#kbUp,2HAp+02Hp+02Gp+02F!#ZC%!#V2$5BQ5CQ5GQ5JQ5MQ5NQ5PQ5RQ5VQ5WQ5XQ5ZQ5[Q5\Q5]Q5^Q5_Q5`Q5aQ5bQ5cQ5dQ5fQ5hQ5iQ5kQ5mQ5oQ5qQ5tQ5uQ5vQ5wQ5xQ5yQ5zQ5{Q5|Q5}Q62Q63Q65Q67Q6:!#;W$Q!#;R-Q6=Q!#;>%Q6?!#6C8!#6Z?!#7M$yO2S6eg0203S6fQ6L!#6\'g!#7JIeQ6Q!s^/hO8Q6ZQ6^!x6$>!s+$?!s+$@!#5l$S6i!tI$xQ1yf0O2S6j!#>L$!#=j$k!#4w-S6lf0p,1!w]$NO!zT%Di2_7!yR$2!yQ%_i2`!s7&!{T%`i2a!s7%3!{S%ai2b!s7&!{R%bi2c!s7&!s{%ci2d!s7&!{P%di2e!s7&!{O%ei2f!s7&!{N%fi2g!s7&!{M%gi2h!s7&!{L%hi2i!s7&!tx%ii2j!s7&!tx%ji2k!s7%4!tx%ki2l!s7&!tx%li2m!s7&!tx%mi2n!s7&!tx%ni2o!s7&!tx%oi2p!s7&!tx%pi2q!s7&!tx%qi2r!s7&!tx%ri2s!s7&!tx%s!s+$]!{d~!{dM!{a2g020ZS6m!zQ&!{k'!zdCfQ6N!zd&!z_;!#Ii&0O2f!wU%DS6n!s/$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!#>j$g!s+$!#:%$i!s+$j!s+$k!s+$l!s+$m!s+$!t-%o!s+$!#?<$q!s+$!#5_$!wN&S6of0f;OEQ55Q2;!#4Y$!#hb&g0218!s<&H!s<&g022MS6pQ1qQ26Q1kQ28Q26!#]l'6qO2!%ED$1q!#]-$f0Q1yO3i2t1z!}`$tQ!se%1y!sJ+!sq%f0Q!se-yO3!sU'[!#3Z+rQ28p+020O6!tE$1!sT$g022!%C4%!tV$3O6!yx~!yxM6iQ!#3p-O!#3p&!s+$!xi~!xiGQ6of0O8g023JS6s!xV2!xl$4W!#eYIp+02Jp+02I!sj$Q!%HP'p+02FfDQ2[Q2Og025jS6t!#ee&!sW+GO3S6uQ1!%:q;!sP$!%:t0!s9%3O2Q4}Q1K!#~3-Q1yQ4=O4!s7,2[Q4KQ2OO1S6vO4S6wO3S6x!sa627Q27O4Q!sH%y!sH7U!t'%!sH%z!sH7[!sj/{!sH7B!sj,!sE7g!sg,!uU7n!sE@2q!t',g026GS6|!#fS&S6}O2S6~O2S70O2S71O2S72Q!wDDJ!wD5J!wD$6tQ2IQ2JQ72!s/&6tQ2RQ2S!s8$!s/$6tQ2^Q2_!s8$!s/$6tQ2dQ2e!s8$!s/$6tQ2iQ2j!s8$!s/$6tQ2mQ2n!s8$!s/$6tQ2uQ2v!s8$!s/$6tQ3iQ3lQ72!s/&6tQ3nQ3s!s8$!s/$6tQ3vQ3{!s8$!s/$6tQ3~Q41!s8$!s/$6tQ44Q48Q72!s/&6tQ4;Q4@!s8$!s/$6tQ4CQ4G!s8$!s/$6tQ4JQ4R!s8$!s/$6tQ4UQ4Y!s8$!s/$6tQ4bQ4c!s8$!s/$6tQ4eQ4g!s8$!s/$6tQ4iQ4m!s8$!s/$6t!wS>31O5S73!wV231O3Q72Q!s?52!xv%dS74Q6xQ71Q74Q6yQ70!s/$zQ6~g027>Q6{Q6}Q6[Q3UQ6wO2!%By$O3i2u3H4!#\u$ui2v3H39!s3$vfVO5i2w3H38!s7$wi2x3H37!s3$xfkO5i2y3H36!s7$yi2z3H3!$&k$zfjO5i2{3H34!s7${i2|3H3!#8D$|!sD%}3H3!#R8$}i2~3H3!#RS$~fiO5i303H3!td$30i313H2!td$31fhO5i323H2!td$32i333H2!td$33!t$$343H2!td$34i353H!$+Q$35flO5i363H2!td$36i373H2!td$37fnO5i383H2!td$38i393H2!td$39fpO5i3:3H2!td%:i3;3H1!td%;frO5i3<3H1!td%<i3=3H1!td%=ftO5i3>3H1!td%>i3?3H1!td%?fvO5i3@3H1!td%@i3A3H1!td%Ap+01CO5i3B3H1!tg%Bi3C3H1!tg%Cp+01IO5i3D3H1!tj%Di3E2H!ti%Ep+01OO5i3F2H!tk%Fi3G2H!tj%Gp+01UO5i3H2H!tl%Hi3I2H!tk%Ip+01[O5i3J2H!tm%Ji3K2H!tl%Kp+01eO5i3L2H!tk%Li3M2H!tj%Mp+01kO5i3N2H!ti%NpB0129p+02DO5!$78%6wQ4pO3eO3!#MP~!#MP~CQ!#LkQ!#]='!#_}$[O2S75O3S76!#^1&!#M%B77!si$!#Lw%!#Z{%!sn$8O2S79!#M&/7:!#@8+P!#@8~!#@8S!x_~!xS/!xk/!#S1~!#S1&!#bW$!#cd$VQ1<O3S7;!#RO&7<!#cSN76Q6OO3S7=Q6QQ!sl+!y7CQ1q!#aV'20O2S7>!%a4$7?!s>%Q78!%gb%!#n'0A!yA,L!yA~!yAU!u+%2\Q6v!u+&ep+01YOC!%cM%+02I!#Ev+O5p+02G!$,COp+02!#Fp,O<Q1Fg027XS7@Q2;!#dB6!$oX0!s/0!s%$2YO1S7A!#bj/7B!s,%C!#c+37D!t2:1Q!sT7E!t`=!s/$!t7%!s^5Fg028Y!v&>O6S7G!vP1Q4>!v=,O;!v8%9jS7H!v~QL!sl$g02;;S7I!st%1g02<US7J!s5,=mS7!t:&1Q4M!s0&O?!$/;+3x!sE'!$rV+!$/Z,45!sd+5!sE-!sB%<!sB+!$pM&!%}o$O!%%fX2Q!$4i%O!$4i9P!$4iaN!$4iCM!$4iES!$@3[!{e%7DQ7EQ7FQ!y2:!wl$L!y2$Q!y,SO!u]%!y$%MO1Q!x{%!s0$K!s0'!xv%M!xv7M!xvAM!xv>M!xv8!u:VP!u?$!u:&N!u:+N!u:+N!u:+N!u:7N!u:AN!u:>N!u:5!{0YU!{0&S!{0:T!{0bR!{0DQ!{0FW!{0]!xBRR!ta$!xB&P!xB+P!xB+P!xB+P!xB7Q!xBAQ!xB>Q!xB5f1!u7TT!x<%!u7%R!u7+R!u7+R!u7+R!u7&g02?ES7L!#<C%T!%&P'!$'~&Q2<Q2=O1Q4VQ1q!t&&SO1O2g02@HS7M!s=2O7!|^$!sx-!%&C&1OQ2>!sn'J!sW+Q!si&J!si=!%&C'!si0K!si4K!si1g02AZS7N!sn,!$>g%!va&1S!v+&SO1!&-d%2BeS7O!sW'!sN$!sJ-!$CP$2CnS7P!sG83!sG%EJS7Q!x&QU!tp&!sq+<g02F_S7R!sU$!w$,!vG,!uf,!s]-5!|'/!~vY!$|b%2!$|b92!$|ba2!$|bC2!$|bE2!$|b\!yo+V!{TIU!yy/!s8,!zd2W!{O?V!{O4V!si8!{O>V!{O4!si/N!si,!{J:V!{J&Q!{E+W!z|/V!{E&Q!{@%!sB4!x_$!{;SX!ta&!sl+<Q!{61V!{6+V!{6+V!{6+V!{64!vL/X!w7?W!w74W!w76X!w7?W!w74W!w76X!w7<W!w74X!vs/W!w71!sB4!w7XY!ta&!sl+!w73W!w7+W!w7+W!w7+W!w71!#3EX!%,e%2!%,e92!%,ea2!%,eC2!%,eE2`!#3EdZ!z??Y!z?4Y!z?6[!z??Z!z?4Z!z?6[!z?<Z!z?4[!y{/Z!z?1!sB4!z?X\!ta&!sl+!z?3Z!z?+Z!z?+Z!z?+Z!z?2!vJ/\!vJ?[!vJ4[!vJ6\!vJ<[!vJ4\!v-/[!vJ1!sB4!vJX]!ta&!sl+!vJ3[!vJ+[!vJ+[!vJ+[!vJ/!}aY!%5+%2!%5+92!%5+a2!%5+C2!%5+E2d!}ae^!yR?]!yR4]!yR6_!yR<^!yR4_!y6/^!yR1!sB4!yRX`!ta&!sl+!yR3^!yR+^!yR+^!yR+^!yR0!u]/`!u]<_!u]4`!uA/_!u]1!sB4!u]Xa!ta&!sl+!u]3_!u]+_!u]+_!u]+_!u],!|/Y!%:q%2!%:q92!%:qa2!%:qC2!%:qE2!%:q\!xe+b!xe<a!xe4c!xI/b!xe1!sB4!xeXd!v:%!sl,!xe3b!xe+b!xe+b!xe+b!xe-!u//d!tk/c!u/1!sB4!u/Xe!sq$!sl-!u/3c!u/+c!u/+c!u/+c!u/'!zlY!%?C%2!%?C92!%?Ca2!%?CC2!%?CE2!%?C\!x7+f!ws/e!x71g!sB/f!x7[h!uf%!sl,!x73f!x7+f!x7+f!x7+f!x7+!tf+h!tf/g!tf[i!sq$!sl-!tf3g!tf+g!tf+g!tf+g!tf%!yuY!%Bv%2!%Bv92!%Bva2!%BvC2!%BvE3!%Bv\!wn%j!wn/i!wn[l!uG%!sl%j!wn6j!wn+j!wn+j!wn+j!wn&!tHVm!wi%!sn%k!tH6k!tH+k!tH+k!tH+kO1O5!y6X3!%Ej%3!%Ej93!%Eja2!%EjC2!%EjE3!%Ej\!wPSo!ta$!vv&m!wP$1Fg02H1S7S!sG$O1Q1F!s{&!s6+Q3Rg02IHS7T!t2A!t$&nO1O8!w>$!sj%3!t4%JZS7U!vU%4hp,1KO3Q1=Q!%?L%A!u;%f0O1Q1vQ1@O1S7VO3O1S7W!sK,!w|$1O1Q!sB%!vS%i3O1xpB113O!vR%!yw2o!yw+o!yw+o!yw+o!yw]6!yw&4!yw:5!ywa33!ywC32!ywF8!%+da!y2$31!y2132!y2'Q!y,I31!y,'3!u/'1FQ!y$$32!y$0!x^24!x^4!xY0!tb/3!tbS2!tb'4!se%!tb-3!tb?5!tb>!z;1!tb$!z;$!s0%K!s0'4!u$'!z;[:!z;&8!z;:9!z;b7!z;D6!z;F<!z;a!xJ,5!xJS5!xJ'7!tz'!xJ+6!xJ?8!xJ?!tPP6!tP'!tU%!tP/7!tP?9!tP<!yr27!yr+7!yr+7!yr+7!yr]>!yr&<!yr:=!yrb;!yrD:!yrF@!#5/a!x8M8!x8':!wf$!x8/:!x8?<!x8=!sg+;!sg?=!sg:!xw2;!xw+;!xw+;!xw+;!xw]B!xw&@!xw:A!xwb?!xwD>!xwFD!#;$b!wO$=!wO?@!wOI>!wO+>!wO+>!wO+>O1O5g02K^!$4AE3@!v?$fb!#C,&LcS7X!s_/!sK%!w1'+03?O8!sQ%MnS7Y!#QR$!sH&!sD$4!sD%O8S7!wD%O1!s8%POS7[!sV-p!sV,!|4$!to'+03@!{c/!t&$g02QXS7\!s?0!%>p+4>!vo8B!#=m?!s$'!sx$!uk4A!uk/@!uk$Q!uf+A!uf'@!#T4%!ua$@!#95$!u\+A!se,!u\7A!uC/!sx$Q!uW1A!uWDC!uWF!}KYG!}K&E!}K:F!}KbD!}KDC!}KF!&rJ\!x_5C!x_/B!x_2D!x_'C!x_/C!x_2D!se'C!x_8D!xK/D!x_6D!x_DF!x_G!u//E!u/'D!u//D!u/2E!u/'D!u/8E!ts/E!u/6E!u/DG!u/D!zfYK!zf&I!zf:J!zfbH!zfDG!zfF!&w$\!x7+G!x7'F!x7/G!x72H!x7'G!x78H!w{/H!x76H!x7DJ!x7E!tl+H!tl2I!tl'H!tl8I!tX/I!tl6I!tlDK!tlB!y{YO!y{&M!y{:N!y{bL!y{DK!y{F!&zs\!wt%J!wt2L!wt'K!wt8L!w`/L!wt6L!wtDN!wtC!t]/M!t]'L!t]8M!tI/M!t]6M!t]DO!#U\@!yQXS!yQ&Q!yQ:R!yQbP!yQDO!yQF!&~<\!we+O!we'N!we8P!wQ/P!we6P!weDR!#ZCB!tB3Q!t-/Q!tB6Q!tBDS!#TW>!y#XW!y#&U!y#:V!y#bT!y#DS!y#F!'%3\!wJ2S!w6/T!wJ6T!wJDV!#X{A!sn%U!t&6U!t&DW!#SC<!xLX[!xL&Y!xL:Z!xLbX!xLDW!xLF!''O\!vv%W!w26X!w2DZ!#WOEY!slD[!#S':!wvX_!wv&]!wv:^!wvb\!wvD[!wvFa!wvb[!vtD^!vt:g02R`!v?$p!#M4,\fIO5!$ml'3]Q1oQ2OQ1r!sC$!#[P$hQ1q!s8&]O1Q1q!sV,_!sV%f0O!%%F$t!$pa'3SO6!sN,^!sN%p,1GO5!u>%!'InB!t,$!#WH&T8S7]p+03`!#@h$!%7Q&3`p!#VQ$UOS7^!x`%!sB,!$R>+3y!sB5}!sB=!$;t'46!sB5!wF-!sB4!$3K%g02VSS7_!sG%!%4_%{!&Z{+f1O2S7`!$te%2!s5%aQ4QO2S7b!%I5%2O2S7c!%?z'3ef4f3!&,g&S7d!xK+000i3P4len'!xY$Pi3Q2P!s2%Q!v^%W[S7e!tu+1!'j>&DO2S7f!s6$!w:$O2S7g!u'$g02XkS7h!w:-!u=,T!u=0iQ1{Q7aQ4XO2S7jQ!th1!t`%!tZ/ZGS7k!wf5!#4/$k!w'5!s?1!&^^'4PO3!%o~&WO2S7l!sK&a!to,Q4W!|z'!|t/!s$1!#3uX!$;a%3!$;a93!$;aa3!$;aC3!$;aE3!$;a]!|}$b!|}2c!#8}$!|x3c!|x>c!|x>c!|x>c!|x>c!%{:+!|s17`Q7bQ!|D/h!|D1m!zZ>Q!|1+cQ7fQ!{p&Q!{k%c!{k/7iQ7jQ!ssBk!v85!{1-c!{J;c!{J3!{?+d!{?S!vQ/d!x$9d!x$>d!x$>d!x$>d!x$>d!x$Mi!x$1n!x$Hd!x$5d!x$6n!x$Ed!x$;d!x$;d!x$<e!x$P!#4?X!$A4%3!$A493!$A4a3!$A4C3!$A4E3!$A4\!yY+f!{09g!{0>g!{0>g!{0>g!{0>g!{0Ml!{01o!{0Hg!{05g!{06o!{0Eg!{0;g!{0;g!{0<h!{0Q!vO/h!wg>h!wg>h!wg>h!wg>h!wgMm!wg1p!wgHh!wg5h!wg6p!wgEh!wg;h!wg;h!wg<i!wgN!#3oX!$G-%3!$G-93!$G-a3!$G-C3!$G-E40!#3odj!zo>k!zo>k!zo>k!zo>k!zoL40!zo1q!zoHk!zo5k!zo6q!zoEk!zo;k!zo;k!zo<l!zoO!vM/l!wI>l!wI>l!wI>l!wIM1!wI1r!wIHl!wI5l!wI6r!wIEl!wI;l!wI;l!wI<m!wIL!#38W4!$M0%4!$M094!$M0a3!$M0C3!$M0E44!#38dn!zQ>o!zQ>o!zQ>o!zQM4!zQ1s!zQHo!zQ5o!zQ6s!zQEo!zQ;o!zQ;o!zQ;40!zQM!vK-40!w'=40!w'=40!w'M5!w'1t!w'G40!w'440!w'6t!w'D40!w':!uU2!s?1!w':1!w'J!~TY!$Qe%4!$Qe94!$Qea4!$QeC4!$QeE48!~Td42!z3>3!z3>3!z3M8!z31u!z3H3!z353!z36u!z3E3!z3;3!z3;3!z3<4!z3K!vI/4!ve>4!veM9!ve1v!veH4!ve54!ve6v!veE4!ve;4!ve;4!ve<5!veH!}pY!$UB%4!$UB94!$UBa4!$UBC4!$UBE4<!}pe6!ym>7!ymM<!ym1w!ymH7!ym57!ym6w!ymE7!ym;7!ym;7!ym<8!ymI!vG/8!vGM=!vG1x!vGH8!vG58!vG6x!vGE8!vG;8!vG;8!vG<9!vGF!}4Y!$X\%4!$X\94!$X\a4!$X\C4!$X\E4@!}4e:!yOM@!yO1y!yOH;!yO5;!yO6y!yOE;!yO;;!yO;;!yO<<!yOFg02[[!xKC!'4;D5<!$Vb&2S7z!s8%!#dk&2S7{!sJ&!uR/2S7|!s='!'Z</7}!sx'!#@z,2S7~!s='!u~-2S80!s='!xP-2S81!s:$!v8/2S82O2S83O2S84O2S85O2S86O2S87O2S88!$,'%zQ88!|_YC!|_&A!|_:B!|_b@!|_D?!|_FE!#wQ\!v9$1FQ7{Q87!vBY!$U;%4!$U;94!$U;a4!$U;C4!$U;E4!$U;]!v9$1FQ7|Q86!vBY!$Po%4!$Po94!$Poa4!$PoC4!$PoE4!$Po]!v9$1FQ7}Q8!$f@X4!$M6%4!$M694!$M6a4!$M6C4!$M6E4!$M6]!v9$1FQ7~Q8!''DX4!$J#%4!$J#94!$J#a4!$J#C4!$J#E4!$J#]!v9$1FQ80Q8!'~yX4!$GB%4!$GB94!$GBa4!$GBC4!$GBE4!$GB\!v9%1FQ81Q8!#DWY!$E8%4!$E894!$E8a4!$E8C4!$E8E4!$E8\!v9$!ws%!tG,!ug$!tJ'1!&H=>4Y!&H=34Y!%x?%!sv1!ud%!svDZ!sv5ZO3!#I]Z`!x+&^!x+5S!&Kp0XQ1WO4Q3XO3S89p+04_!xHVW!xH-]!xH-!$A~AWf1O8S8:!xm7\!xmFb!xm\!wg-\!w2&!wgB]!wg5]!+~?$!s]@^!s]5^O!#4fYd!xD&b!xD4!x$%c!x$ba!x$-!w[9`!w[Ff!w[]!ve=`!ve5aO3f1Q1!+uT&!v6$1kQ7f!&6L+2ZO1O1S8;O1S8<O2S8=Q2OQ1kQ5I!'{k/27O2S8>!'$m$8?!&|3$8@O5!t-A12Q1f!&74%8AO1O2S8BQ2OQ8>!sa:4EO2S8C!tT/p,!+&`$3L!sg%D!tT&E!tT&F!tTG^!tR%!+ro$2S8H!$L?$S!sbA~!sU'I!sU$!']e%!sY=V!sT%J!vc:[O2S8K!u5&L!u5&M!u5G2!+,;$8N!u=%O!s,%PO2S8Q!vJ4!ws%R!t6&S!t6&T!t6C!+-;&S8UO2S8V!wn$R!s\@8;!sW%WO2S8X!tW5gO2S8Y!tW&Z!tW&[!ugF!&?0,2S8\!tY$Y!tYAA!sT']!tV&!w>,BO2S8^!w-Gg!tE/_!uG,8^!u;&`!u;&a!$T#,!sq24D!sg'bQ2O!tU+!%x\0!s$/!te0cQ!}:%!|k4cQ!|I:cQ!|>%!{o4cQ!{M;cQ!{8?cQ!{$%!zY4cQ!z+%!yb4cQ!yE:cQ!y,%!xc4cQ!xD:cQ!x/%!wv4cQ!wW%!wA1cQ!w+I!#9GXi!#9G%g!#9G9h!#9Gaf!#9GCe!#9GEk!#9G[!ve+e!z4;f!z4;f!z4;f!z4<f!z4@f!z4;f!z4;f!z4;f!z4;f!z4;f!z4;f!z48f!z4K!sq/g!vi;g!vi;g!vi<g!vi@g!vi;g!vi;g!vi;g!vi;g!vi;g!vi;g!vi8g!viH!}uYm!}u&k!}u:l!}ubj!}uDi!}uFo!}uei!yq;j!yq;j!yq<j!yq@j!yq;j!yq;j!yq;j!yq;j!yq;j!yq;j!yq8j!yqI!so/k!vN;k!vN<k!vN@k!vN;k!vN;k!vN;k!vN;k!vN;k!vN;k!vN8k!vNF!}?X51!}?&o!}?950!}?bn!}?Dm!}?E53!}?em!yV;n!yV<n!yV@n!yV;n!yV;n!yV;n!yV;n!yV;n!yV;n!yV8n!yVG!sm/o!v3<o!v3@o!v3;o!v3;o!v3;o!v3;o!v3;o!v3;o!v38o!v3D!|aY5!|a%53!|a:4!|aa52!|aC51!|aF7!|ad51!y;;52!y;?52!y;:52!y;:52!y;:52!y;:52!y;:52!y;:52!y;752!y;E!sk/3!uo@3!uo;3!uo;3!uo;3!uo;3!uo;3!uo;3!uo83!uoB!|&Y9!|&&7!|&:8!|&b6!|&D5!|&F;!|&e5!xw@6!xw;6!xw;6!xw;6!xw;6!xw;6!xw;6!xw86!xwC!si/7!uO;7!uO;7!uO;7!uO;7!uO;7!uO;7!uO87!uO@!{FY=!{F&;!{F:<!{Fb:!{FD9!{FF?!{Fe9!xW;:!xW;:!xW;:!xW;:!xW;:!xW;:!xW8:!xWA!sg/;!u4;;!u4;;!u4;;!u4;;!u4;;!u48;!u4>!zcYA!zc&?!zc:@!zcb>!zcD=!zcFC!zce=!x<;>!x<;>!x<;>!x<;>!x<;>!x<8>!x<?!se/?!tq;?!tq;?!tq;?!tq;?!tq8?!tq<!z,YE!z,&C!z,:D!z,bB!z,DA!z,FG!z,eA!wy;B!wy;B!wy;B!wy;B!wy8B!wy<g02]7S8cg02]XS8dg02^`S8!$IB%5Cg02_fS8f!wo$g02`jQ1qQ3S!+OX$S!s0%Q1X!s9'!#@]$!s=&!t='!sV+G!s0+EQ3WQ1qO!,dq%!,dw%8gg02aGS8hO3S8ig02bNS8jg02cQS8kO4S8lO3S8mg02dUS8ng02e]S8og02fcS8pg02gkS8qg02i3S8r!,y-0!s%_OO1S8sO1S8tO1S8uO1S8vO1S8wO1S8xO1S8yO1S8zO1S8{O1S8|O1S8}O1S8~O1S90O1S91O1S92O1S93O1S94O1S95O1S96O1S97O1S98O1S99O1S9:O1S9;O1S9<g02j;S9=Q1nO1O2S9>!+4S$9?Q1cQ1!+99$!-+<$9@O3S9AQ8oQ!uv%!si%BO1S9CQ20Q8WO3S9DO2S9EQ3SQ!xc$kCS9FQ!su%2!&sT%9=Q1yO1O4S9G!sO+lKS9HQ6\g02mSS9I!sL'!sT/J!sT%Q8nQ8oQ9<Q27Q23O3S9KQ!tG%L!sH&9FQ9<Q1n!zq$!wt-!t}%MO1S9NO1S9OO1S9PO4S9Q!t&08pQ8qQ9PQ9=Q!&d|%!v6%RQ1cQ!v%%S!tB&T!tB-R!u^:U!sJ'!u92PQ2[Q2BO3S9V!su&W!su-!sE%!u9'!t|%XO1S9YO4S9Z!sP'HQ6\Q9IQ9Y!tB/[!so-CQ8P!so$q!uQ'<!uQ$7!xd%\!uT&]!sf$cO1S9^O2S9_O4S9`!u%1]!ux,a!u%&b!t8-]!ux:c!ux3!te&UQ2OQ9\O4S9dQ3WQ8dO1O3S9eO3S9fO3S9gO3S9hO3S9iO3S9jO3S9kO3S9lO3S9mO3S9nO3S9oO3S9pO3S9qO3S9rO3S9sg02nES9tQ1o!'C;$!%Rz%qQ27!--l$9uO1S9!s<'1oQ1kQ3wQ27Q5I!s\'S9wO2Q26!s6,x!#7[+g02nfS9y!t1+!'iP%!sN$zQ1!+eI&9x!sB%9x!sB$O2!se+oMS9{!se/!tj%2S9!,0H$!s7$!se%{Q9x!sB$!se,304S9}!se+9u!uA&9w!+VJ,g030ZS9~!sM6xQ1o!sM'!s[$!s:%qQ9tQ8R!u>%:0Q!vA+8R!vA0!sI+1!vA%!s6+2!vA,S:3Q9y!sA,4Q!v7/:2!ul%:2!v70S:5Q9{!s[,6Q!v,/!s[%{Q:2!v,0S:7Q9}!s[,8!u_,:1!v--S:9Q9~!sN,:!sN-2Q8R!sN,;!s_$!s=$!v2&>!sZ&<!v2->!v21!sI'=!v2&!s6'>!v2/?!v2$!sA'@!v21>!v2&>!v22A!v2$!s['B!v21>!v2&>!v22C!v2$!s['D!ub-=!v20E!v2$!sN'F!sN->Q8>!sN,G!s_$!s=$!v2&D!sZ&H!v2-D!v21!sI'I!v2&!s6'J!v2/K!v2$!sA'L!v21J!v2&J!v22M!v2$!s['N!v21J!v2&J!v22O!v2$!s['P!ub-I!v20Q!v2$!sN'R!sN-JQ8D!sN,S!s_$!s=$!v2&K!sZ&T!v2-K!v21!sI'U!v2&!s6'V!v2/W!v2$!sA'X!v21V!v2&V!v22Y!v2$!s['Z!v21V!v2&V!v22[!v2$!s['\!ub-U!v20]!v2$!sN'^!sN-VQ8K!sN,_!s_$!s=$!v2&Y!sZ&`!v2-Y!v21!sI'a!v2&!s6'b!v2/c!v2$!sA'd!v21b!v2&b!v22e!v2$!s['f!v21b!v2&b!v22g!v2$!s['h!ub-a!v20i!v2$!sN'j!sN-bQ8Y!sN,k!s_$!s=$!v2&^!sZ&l!v2-^!v21!sI'm!v2&!s6'n!v2/o!v2$!sA'p!v21n!v2&n!v22q!v2$!s['r!v21n!v2&n!v22s!v2$!s['t!ub-m!v20u!v2$!sN'v!sN-nQ8^!sN,w!s_$!s=$1q!']q&!+Wx-!sf$xQ4CQ!+H3'!+WP-!uI/!sz'y!'^O0!'^C:!&6X,!t4%zQ4;!t41:!t4>{Q5DQ5e!sb&|Q5g!sb0!s@&!s\3}!+Ps&!s]%~Q3n!s]/!sA+!s^2;0!t<$l!s]%;1Q5!s]0!s@'!s\32!s\$p!s\&3Q5r!s\1p!s\84!'fxA!+L<%!s{%5Q5~!u82!sA'6!t#37Q5DQ66!sE&8Q68!t]0!s@&!s\39!+Bd$!s%;Q!$Sc%!s%43SQ6;g031@S;:g031lS;;Q1qg032US;<!||$tO2S;=Q!s?'3>S;>!s1&g!s-%4H!+N6&;?Q!s\&sO2O3S;@!s^%!s<&2OO2S;A!sr+4fS;B!s1%5OQ!+J%&;C!sU'MO2S;DO3!sk'B!s+$!sE+!#Go$O2S;EO3S;F!sG4=O2S;GO3S;HO3S;I!#RR&g0368S;JO2S;K!u|%Q;:!ty1NO2S;L!s:'DQ;EO3O3Q!s[%M!s['!s/+K!'fl&!#S^';N!+2G+36dS;!uX$!+O\$2O2S;Pf1Q!s;%!s+5!sM%8O2S;Qf8Q!+3'%O4!s204!sS06O2S;R!sG/O4f3!sI'!s:%f8!sY0!w4$Sf5!sY,S;TO4O4O4S;U!'h{C!'i:V!+4o$O!'i+&;V!'i++E!suYQQ!+P|%1Q19!x}%!+Mr';X!+Oz::O6S;YO7O8S;Z!tR,!u`Og037BS;[!u,VOg037fS;\Q6e!'kA&6S;]!+P^O!ul%^O2S;^!+A>&nO2S;_O3S;`Q;\!+T$&38MS;a!tH%Q6LO3Q;WO3S;b!'le+!uxC!+V\7!+T6Q;O6S;c!uRG!uG+3qO2S;dO3S;!xY%R!xI+f!+U^S<O6S;g!tNA!t5&!yX,h!+U>0!v=~=O6S;i!v=Fg0390S;j!xt-2!#7$'k!{u-!s9&lO3S;mQ!s-%n!ve2o!ve>!+HGD6dO2S;pQ6QQ;m!sz+q!uY;>O6S;r!vpH!ta9!t%=?O6S;s!t#\!#3mK3oO2!u_+t!t\;@O6!tY~!tY&1U!tY-u!tY;A!tY~6QQ;^!tQ+v!tQ;B!tQH!#9-E!um%4O2S;w!tE+x!t$aJ!s+-!#6C$WO2S;y!s4&8<O2S;zO3!sD'NQ6bO1S;{!#@p$|!u{$l!t\+}!t\,D!t\\!+'J&9@O2O3!+'c+!~R%;kQ;yO3S;~!+b0$<0!tL'<1!wI;CO6O7O8!s$1S<2O8!'~2Bi3R4__x2pB013Ri3S4__x!+0y$Si3T4__x!+1;$Ti3U4__x!+1\$Ui3V4__x!+1v$Vi3W4__x!+2?$Wi3X4__x!+2Y$X!t6$B!s+$Ci3Y4__p!t-%Yi3Z4__p!t-%Zi3[4__p!t-%[i3\4__p!t-%\i3]4__p!t-%]i3^4__p!t-%^i3_4__p!+4&$_i3`5__p!+4E%`!#GaY!#PN,f8O2S<3f!+m]'S<4Q9uQ6|!s5'5!#O@%1kf6!-dI$!#Qw&f2O2S<6f9O2S<7!#O[&!+dz%!,j}%f6!#;M$<8!+dz,<Q1{Q<8!+dz+!sY%>!sY%Q1Sf4f5O2S<9f5O2!s_,Q1{Q6dQ<!t?$:f?!s=11Sf5f6O2O2fA!s>+1yf;O2S<;fC!s:%<;fE!s0+G!#SB$!sK%!tL'kQ1W!|H$Q;{O2S<<!sC$!,Bo&f:!{?$!tv&;!}#$Q!#x%$fK!#LJ0!s+GS<=!s;2!+ga%3R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!sV$!+h3%!s8$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!+hc%kQ1XQ8WO2S<>Q1kfp!w6'3sQ4@Q4GQ4!+z@$k!%?K+<?!,-F$<@!#OE%4hO2S<A!wP%p!,u,$<BQ3nQ1xf!#hg$f!%cg,!#T$&!#}%%Gp!,vI&fpftfup+026p+02:p+04Fp+04Op+04Sp+04cp+069p,3HKWOL!~K$Di3a!+cO%85pB213ai3b!s8'6!s8$bi3c!s8'7!s8$ci3d!s8'8!s8$di3e!s8'9!s8$ei3f!s8&90!s8$fi3g!s8'1!s8$gi3h!s8'2!s8$hi3i!s8'3!s8$ii3j!s8'4!s8$ji3k!s8'!u&%ki3l!s8'!u&%li3m!s8'!u&%mi3n!s8'!u&%ni3o!s8'!u&%oi3p!s8%20!u&%pi3q!s8'!u&%qi3r!s8'!u&%ri3s!s8'!u&%!+3+%i3t2r!tp%ti3u2q!s2%u!sD$|!s+$}!s+$~!s>$!t@%1i3v2r!u`%vi3w2q!s2%w!s+$!t@%!t4%!s>%!sz%6i3x2r!s>%xi3y2q!s2%y!s+$!ux%!ul%!u`%:!s+$;i3z2r!sz%zi3{2q!s2%{!s+$<!s+$=!s+$>!s+$?!s+$@i3|2r!v+%|i3}2q!s2%!uB$3A!s+$B!s+$C!s+$D!s+$Ei3~2r!uZ%~i402q!s2$!+an$3F!s+$G!s+$H!s+$I!s+$JpB2120i411q!sU$!t9%K!s+$!{%$3M!s+$N!sO$9!#3s'g039SS<CQ8lQ9?O2S<D!#4+'!s<&CO2S<E!+:/$<F!#4t'<E!~2&G!s4$D!~3&O2eQ!$'2+!sg$EO4eQ8cQ8dQ8mQ9GQ9rg03:WS<H!sN'!$'?$qQ1op+01M!+?I6!+?=-!#`+F!+E&c5DQ!$zV&<I!#44%8RO2S<J!,%_+8S!#\\1<K!,$i'!+@,S!#E<9hQ6GO7S<L!#Ar+!+kEC!#>s$S<M!#=<&!#:J&!x4$Nf1O2S<OQ!+kN0!#8:$S<Pf0Q3sp,1Sp+045O!+hO$!z^%a!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$!z}$3r!s+$si42!#38&!}|$42i43!s8'!~0$43i44!s8'6!s8$!+j<$]S<Q!y]~!y]M<IQ<K!x|5!+iNT;d!#FF%!+iNA3qO!+iN'!ve$!wy~!wy5p!wm$!s+$!yM$!wU,R!#kd+!%&e&<S!|U'YO2!|c-Z!|c3T!x3'DQ!%-2&<U!sT'K!sb0L!sb3V!xi'OQ!,Er$8GO1S<WO2S<!,AG,<W!#C1&!,FD%!sH%Y!su3!,AO0<W!,7~3<[!,7~/!sh0!sF$\!zDaDQ!%3<&<]!uk'D!uy0E!u&3^!zzT5DQ!%5x&<_!s~'>!t40?!t43`!s\$!%,s%<a!sN'^!s\0`!s\3b!|6/!#Ju+!#6=U!#\TPG!#PyI;dO3S<c!#[^0<d!#[^=!,5bA!sr&!,5?T!s_&!+QX'0!{0$O3S<!#dT'!#8dG!#PY$!w1,!,3a2!#Me$f!,3a2<f!,3a4!sQ%g!{K3!,3a2<BQ3n!#9F%1OO!~q%!#4K~!#4KKi45!#94&7!s8$5i46!s8'8!s8$6i47!s8'9!s8$7i48!s8&1!#B|$8i49!s8'1!s8$9i4:!s8'!t@%:i4;!s8'!tL%;p!#5q%h!#:H~!#:HQ!}2B!#^HVL!+^~/;_O3S<i!|Y+j!{\BiQ6fQ<c!|=+!+Y:EFQ1{f0!{4%1nO2S<kO2S<lQ1xQ<kQ<f!#xs%!+Y0&SO!,&d$!#;v~!#;vQO!-n+$s!'[X$<mQ<!-Hg$KQ1?Q<mO1S<ng03;lS<o!#Gl%DQ1R!#I-&fp+05FQ8iQ8jQ8kO4S<pQ9?!#X:&!+;f'O4Q4xQ<m!#DF$qO!+FL%g03<lS<rf0O1Q<CQ<p!$B/'2O3S<sO2i4<2bspB014<!#Ik5G!#Ik0JQ9qQ6r!#[0%!#Jx%!sx'S<tQ<tO3!sk4JO4eS<u!sn-LQ9pg03=iS<v!$SAB!%Jt'!%o=/Wp,2HHQ2=!uy'g03?@S<wg03?kS<x!sA-!#>P'1!,Lj'<yg03@CS<zQ4n!uB$xQ4KQ1xg03@hS<{Q2=Q1yQ6r!$Ea'!+?y&!,%o%!sq,|O<!#Ey~!#Ey~!#Ey8!#g&'!uX'}!#F1B<y!#F%~!#F%XO4Q<wQ<x!x/+8s!xw&!x7&1N!/U?$<~O2S=0Q!xz4Q<{!xl4<|Q8sQ<~!xu&!sb%1!xp~!xp~!xp7<}!xp,!uS%2!xkC=0!xk~!xk\O@S=3g03AJS=4g03BQS=5Q3UQ2=g03Bmp!-#K?=6!,-w/1yO4S=7O4S=8Q!sm&!y/&=6Q!s?%9O2S=:!xv&<SQ!#L\'<UQ!#L++!y&^<]Q!#IyU<_Q<`Q<aQ!#Hq6!#lzG!$2Y2=!$2b0>O2S=;Q;EO3S=<!$2\&==!s^&!s/9!$2e0!zi+!$2B5!$1J%6!$1J/5O2S=>f6!$1J,=?O4S=@f2!s_:;R!sU/O4O4!$3`'!sz%4O2S=Af3!sK/!#KsZ!|p?!$$'%!,Gk'=B!#JNF!$#_'O7S=C!$'1~!$'1'8O6S=DQ!#M;?!u_@p!u_0!t5;9O6S=E!$,Wt;YQ!$'~>;qQ;c!$''`;g!$%5~!$%5$8N!$%5+=FQ;i!$&P~!$&P%|!tA-GQ;r!tA]hQ!$-+F!$$kD!$#Wp23O2O3S=HQ6QQ!$#>'!siG;~!$%g&WO2S=IO3S=J!#M,/6OO3S=K!#Ul+!$#t1!#U2F3R!s+$S!s+$T!s+$U!s+$V!#UP/B013Y!s+$Z!s+$[!s+$\!s+$]!s+$^!#84M!#ma&Q1Sf1f2O2S=L!s,%Mf0O2S=N!#V<%=LO!s=$O!#Vp%7!s>$g!#|l2f1O2f8!#}L,:!t-,3!#6k$Pf4O!#}L4=PO2f;!s:'<:f=O!#};,9O2S=Qf?!s:%=Q!#}Y06O2S=R!#}Y$xQ1yf:O2S=S!tp$<f:!#}5-9!,rV%!t_$:!$/6$=T!#}8%!ty&=T!xW$!sU&7!#Y+$!#^6-!s+P!#}GG!#};Nf0!#|j/<@Q!#|H$3rQ4lO2Q3n!#|87!#|4+p,1SfMp+01Np+01Rp+03^p+03gp+03!&?^$p+05Q!#|4%Gp!#Cm~!#CmS!,X?$!,X4$!,X%$!,Wv$!,f9%]i4=1A!s7$=!{E,!#Qk%<O2S=U!xr%!#ue&!#uZ$=U!xY+!#R$3L!#Rm0QQ9og03D@S=V!sN+!'??'!'?_%1U!,Sa$p,1G!|z$K!s3&f0O!,SS&!#[~~!#[~o!#[gA;\!#>--!,;L?=W!v'+f0!v%%1!s>$X!'C9$!#Zj~!#ZjXQ!/zQ%!#mn$!$_A$6vO2S=YO2S=ZO2g03ENS=[!sM$=ZQ<wQ1FQ5~!/qz$GQ=ZO2S=\!#4`$!s=,!sw/27O2S=]O2S=^O2S=_!s|$F1S=`Q5~Q=\!s+$_g03FZS=aQ5~Q5~Q6[p-0Q5~O2O3Q<z!#7|&x!v{$pB013O!s4%!#[[$G@S=bQ1x!,k'$O1i4>1ypB014>!sS%S=c!{$'!#RG$!wX$2Q=ZQ=^g03G^S=d!#9;522!t@0!s18!sJ$!yF$[!t\%HDS=e!tj+HgS=fQ22!tj&4O2i4?1m!tl$?i4@1n!s1$@Q1OQ1O!#Z+&OO2Q=YQ=]Q!tf83w!tfE!sJ$!tf+Q!ta'Q=fQ3w!t\,!tW%!tR&!ww$!sW&!x$%gQ6vQ27g03IKS=h!#VP%!s%%4KQ4K!tL:4n!sm&!-Y{%2!wO'iQ2OQ27Q=gO<S=jOBOBS=kO<!,_38!#3<~!#3<1!#w/$!zi%l!#w#+=]!#_U'=^!#s+1=m!#vt/=]!#vt3=n!#vt/!sh0!sF$o!#4\N!#D{8!,CK-!#FM9!,J1,!$'T<!#jKBf!,Cy+S=pO7S=q!#D-DQ1qQ7?!#@L%1!#@j-2O2S=rQ1xf!,Ay$!#?p3!,D/-5Ip+05M!$'z~!$'z@p!#=HC2]O4O3O6O8Q3DQ!#j9-<nQ!#j+6<pQ9<O2Q1n!#iq$OO4Q!#ib+Q!#i]0PO2S=sO3!}g&!#iR6Q!#=c0TQ9nQ9tQ2\!~%$!$pY+2\Q!$pY-!sF&S=t!$pY$!s6+u!$pY+Q9y!sn,!$pS,=u!|'%=u!$hq/Q9{!sU,!$pM,!sU%{Q=u!$pM/Q9}!sU,!$ow&=t!$pG,Q9~!sH6uQ2\!sH+=t!s:&1qQ9t!$k5+=v!up+!#@@$!uq';6O2Q28!$s6,=wQ9y!s`-x!ub&61!u6$8!uZ0S=yQ9{!sT-z!ua028!ua%!07i$!s\-{Q9}!s\-|!uF,;6!$s1-=}Q9~!sO-~!sO,28p,1G!sP+>0!sa$q!t:$!$s3'!#6+F!#5l8!#Ml;!$jR8LO2S>1!s:'>!s+$!$m$&2@O2S>2O3S>3!s\1?O2S>4!$lR2=;O3Q!$ky+Q;JO2!#_C+!#_=2!$jj>=>!$iX-!$id/>5f4!sA-!#^_P!#T~9!$iHC!$hc<7O6S>6!$efG!tK:!$ghO;wQ75O3Q;\Q!$g1N!t#H6N!$W^%!$+t&!#\z\=DO7S>7!#Y?d<1Q=E!#W^-!#WV\!#WP1!|5;!$U|-5O2S>8f6O2S>!,^G%Q!$Up-5Q2[!#Td$<6!sL%:!#5$'!#U-$5Q20O2!#R_$!#V>$9!#OD%<!sW%;!#UZ+5!$Si-6!#UZ$><!$Fb$>=O2f<!#UEE!#U,A!#U#0!$Rj$!$R_$!$GR&Q4mQ1xfCQ27O2fCp!$Q^/DfHfIp+03Gp+03Z!#T7%=!wI$Di4A6__sat!$-O$Ai4B!-'^$!$-N%Bi4C!s7&!$-M$Ci4D!s7&!#=2$Di4E!s7&!#==$Ei4F!s7&!#=H$Fi4G!s7&!#=S$Gi4H!s7&!#T$$Hi4I!s7&!#T3$Ii4J!s7&!#T>$!$K^$]pB213~!s8$!$L6G!sP$!$L1J!#U/&RO2S>>!xG%!#U/0>>!$Kc<T!#>J0UQ9mQ!$K^/!-$S$\p+02k!#T]~!#T]Q!-$Z05KO!,a,,!#S<~!#S<M!vK~!vKS!u9%!v5~!v5`<XQ<ZQ<[Q!$DIb!#[E|!#:49Y!#<?IXQ6QQ!$@5KQ1qQ1{Q7>!$a:$>?Q1{Q6`!$?L3!'x1+G!{e~!{eX!#L^0!$=u~!$=u~!$=uM!,u\'S>@!sVA76Q6fQ6XO!$=gY2[O2S>AO2S>BQ1xQ>AQ7>O!$=g0G!$=g~!$=g^!#RLIRO!$=?5<qO3Q<s!#R7=U!$<c3lQ!$<,/WQ9kg03J0!%h9=!/6W<!/7?$Q!/<QZW!/<Q-W!$lW$!|$~!|$r!#IeU!${D$!#j6+!#6&G=2!s[0!#6&I<<f0!#A%%~f1!#5}5K!#Do%!#>e~!#>eX!u&$!x|%!,z%$9O>!#Cc'!#W0$!&]l'[O1S>CO1S>DO1S>E!/9g+Q<?!#hy$!yj+!$6H~!$6HsQ!#M11!#VC5AQ!$5{'!#U@<!#U%$!$4{?!#U%,O4S>FO4f1!$4x%3O2S>GO!$4lw!$&i1>E!%'B&!$4O'Q=B!#RgD>!#S1Z=FQ=EO7S>H!sg[GQ;YO7S>I!sgZ!$0VLlO2S>J!v5';cO7S>K!#i2N!#UZZ!$/sOBO2S>LO3S>M!$/vM!$/]$!-5K+7!$/K~!$/K%!$/#Hf0!zT$Q=LO2Q=NO!%+$02!|+%NO2f7!#kd-7O2S>O!#Vj$FQ>O!%'o$!s0$=O!$,d&5O2S>P!#7O%8!$,d-7!/$,%kQ1Sf8!#W0%Q!$,d0>Q!$,d'7Q2[!$,dU!$,X[!$,@1!%&>:!$,+'GfM!$+zBApB!$+z~!$+zr!s+$!#Vl4PO2S>R!x'%!#Vl1R!wj+!#C#3W!#C#0ZQ9jQ!$+p,!-So+!-Ss%j!$+p'E!zk$!#kc%E!$+p~!$+p[=WQ!$'J%E!$'J~!$'J^EQ=ZO2Q=[!s2&!$'/%!0y8+=ZO2S>S!}y%!s=-^O2S>TO2Q=`Q2^Q>S!s+$TQ=aQ2^Q2^!$&g%2^!$&gA=c!xM'!$&='E!$&=&Q!#}t~!#}tK=lQ=mQ=nQ!#|`f=q!#9h'=q!#FIGFQ<NQ1xf0!-@H$>U!wQ%6kQ1xf1!#{F2!#F\&Ep+04i!#U[~!#U[d!#{;N=s!#3J$!#{3BYO2!#{0?Z!#3v0[Q9ip+03e!$e^0YO2!$eV8[!se1`Q9h!#4]-!%=0%PO2S>!&7m$TQ8Tf5!-g8%8T!#4b'Q8T!#4a,!$-n$8T!%mh%T!}K'!s1%Q:0Q:3Q:4Q:5Q:6Q:7Q:8Q:9Q::Q!%{Y1=vQ=wQ=xQ=yQ=zQ={Q=|Q=}Q=~Q!#x:1!~F%!#|z$1kf!%Cr$S>WO2S>XQ1xQ>W!~Z&Y!#=U%!s<+!~Y$!to$`Q>XQ>Y!s+$ZQ=a!s/$X!~Y&>X!~YDQ>WQ>W!uu&>W!~V:!#z-\!}r/!#z4ED!s/&!#z2'>2Q;H!#yG,S>[!s[4L!#z^2>1!%gh'>4!sf3\!sf&!s/,[!$ZaG!#K}&!#L525Q>G!$Yx/!s+%>5!#zb1!s\3=A!$ZX$!#zT~!#Ua@W!%ep/!#zc~!#zc0^!$Pg$>]!#zf1S>^!tOD!$Y+PvQ!%ak?!v<@!%]y$!%X:&Q!%aMI!t8]j!yL$JQ;kO3!tC'>!%Y<b!%WS%k!#d7'_!yLC!#OxF!#N3'RO3S>`!t'+a!sdA>`!$9>/!#}nk!#}\:>8Q1xf5!$4L0!#}W17O2Q!#}M,4}!s_'!#}&%3qO2S>b!$Ug35!#H,$>b!%,W,!%SZ/4O2!$V2$!#Mx%5!#N_,!t%%!#8=$!s'$dQ1xQ>c!$;Q8!#}|Uf0Q4mfE!$m%-KfFfJfKp+01Lp+03\!#Li%!%'w$!#@-o2]!%/u$!#|Mr!$<OSCO2S>eQ8P!#@EE_!#@EA`!#?^0bQ9g!#>TM:<Q:?Q:@Q:AQ:BQ:CQ:DQ:EQ:FQ!&8M1:HQ:KQ:LQ:MQ:NQ:OQ:PQ:QQ:RQ!&5k1:TQ:WQ:XQ:YQ:ZQ:[Q:\Q:]Q:^Q!&311:`Q:cQ:dQ:eQ:fQ:gQ:hQ:iQ:jQ!&0O1:lQ:oQ:pQ:qQ:rQ:sQ:tQ:uQ:vQ!&,m7:xQ!&,1I:zQ:{Q:|Q:}Q:~Q;0Q;1Q;2Q;3Q!&&;C;5Q;7Q;8Q!&%-[!%}1+Q!%{,D!%xmD!#:G,!%e#Fp!#[iC3W!s+$!%dG/pB!$dBEB013_!s+$!%c^Z<4!#5j/!&,F$Q!%by,!%_S~!%_SF!$3g$i!%_H6!$a\$!%^r'h!$3|$h!%^rFifmfnp+01op+023p+04?p+04Hp+04Lp!'YN%62!%^r0pB!#O,~!#O,:!$3t%v!s+$!%[TA!s+$x!s+$!%[HA!s+$z!s+$!%[<A!s+$|!s+$!%[0A!s+$!$5l~8lQ9]O2S>f!$5l7f!$5l<b!#7g0cQ9fQ!%ZL48R!%ZL$<QQ<RQ!%@T~!%@T~!%@TO!$r?'S>!&%aA=K!%@F`27O2S>hO2S>iQ1xQ>h!%@F~!%@Fq!#?ZI]O!$%]Wc!$%]3e!$%]0!&Zm'!#X<5UO2S>j!&i'$Q8Rf1!#X<&R!wI$!#X<$R!$ki~!$ki~!$ki:=KQ;\!z|,!zJF!t=$>hQ>h!$kh&!z1~!z1`!&[A%!#\s'R!#g?+<JQ1x!sC'S>k!#Jv$!s<,^O2S>l!#[b$<JQ>k!s+$lQ=aQ<JQ<J!#[b%<J!#[bD!yd$!#^Y&RO2S>m!#g=~!#g=~!#g=C!$dJY!%Wg41`O1O3S>n!#6T'oO7S>p!#T#e!#7P,q!#7PF!#Sq/!#i_K{Q<f!0gV$>rO2S>s!#Qn/!&O?%>tO2S>uQ1xQ>t!#iy:Sp+047!#iy~!#iy~!#iy4>eQ8U!#PZE\!#PZAdO4eg03KCS>v!#8-$O2O6!s$Ag03KdS>w!so/!&li%EQ9sO3O4S>xeQ>xg03Lk!s}$!tD'DQ<pO3!sU'dQ!&mR2!&md'!&n9'!&nd&!&o]+!&p,'W!se4!&qE'!&qr'!&r]&!&sH+!sS+G!u+,!&n^'!s$AS>yf0O4Q!ur+DQ<pQ>yO4S>zeQ>zg03N9S>{!wR$=!&~H&!1`b&!1eS$O2S>|Q!1~y$F!sO9\!sO+}Q1dO3S>~!sR<h!sR'?0!1|1,S?1!sX<j!sX+2Q1pO3S?3Q5TO2S?4O2S?5O2p+05>Q>{Q>~Q?5p+05=Q>{Q?1Q?4p+05<!s4$3Q5Tp+05;Q1P!#gg$!'&g$!tC%>|Q1R!%X|+G!%X|-?6Q9CO2!->t&!sW&}!sW&?6Q9^!sD3!uT$!sD'<!sD42!sD->!sD&5T!#HN$O2S?7eQ?7eg03NTQ?6!t_%3SQ3T!${d$O\S?8O2S?9!%J~%?8Q1OQ9CO4Q3SQ!s=0\Q9^!s=6hQ9<!s=6jQ9>O4Q3WQ?9!&Sg,?:O3S?;eQ?;Q>{Q1F!#PF$p,!0~A5!s%~!s%Q!/s;d!s$GS?<O1S?=O2S?>!#c1%!#8D'XO2S?!$wn$XQ!sJ%@O2S?!0|y&4e!vd$!',+%1N!1{:$?BO2S?CO2S?D!sO'CQ1x!#TL+!sq%EO2S?!t=%!%+w-!wW3!/:46!s%~!s%8a!vgE!s$cS?GO2S?HO2S?I!v3&!$'{+!v3%?<!sP%JO2S?KO2S?L!#3R%MO2S?NO2S?OO2S?PO2Q>{Q3nQ?>!#Ik~!#IkQ<MQ!&&o18!$}s~!$}sV!$X/~!$X/Rp!&0LrGQ>oO7S?Q!#w]IL!%^E+!}i%!%y''?S!%wFI!&1%&f1Q>rO2S?T!$/c$!sv%U!#b:22Bf0!%v^+!y5~!y5\O4Q>{Q?AQ?P!s/$?Q?@!yI~!yIU!#fx>!$&U:;EQ;GO3S?V!$NT3S?W!%]0E3Q=?O4f2Q!$NB&!$|g'?X!zl[!#|&J6LQ;kO3S?Y!#Uh&=DO7S?!#l<D!$MUC!$M6D!$L:E!#OFB!&WT'7O2S?[!|q+\!tJD_!}~Je!vK1yO3S?]!$&]'!$Kw~!$KwC1!#|'&5?O2f6O2S?^Q1FQ=Rf8O2S?_!s3&:O2S?`!s3&<O2S?a!$KV%!sZ$bQ>!&Rb$yQ><!$JoK!$Ji~!#n50p+03[p+03dp+03!+p}$p+05N!#m}%@p!#;L~!#;L~!#;L~!#;Lz!#j;E!#Ze+?cO7S?d!|yI?]Q6fQ!#;n'!#;kT1{f!1H@$O2S?e!{I$Sf1!$SR$?fQ?=!#Ye0!#;z+i!y~'4<!#;{~!#;{_DQ?OQ>{Q4eQ?C!#En~!#EnY4g!$l^'+03\!#Er~!#Er~!#Er~!#Er}!}LF!#Eb$4fO2S?g!#t<+!#FLTBO2S?h!}\a4f!$7e$xf1!sw$!}N84e!yi~!yig!}Q&FQ?N!}Q$CQ?E!}Q~!}Q\G!#<T'p+03d!}R~!}R~!}R~!}R~!}RD!$jk04!$ou'!#<3'!}Z-!#PHV!$iI&4EO2!#;c%Q!#PJ94C!y>~!y>h!}#&IQ?MQ>{Q5~Q?H!}#~!}#S!%<;1N!$|T~!$|TY!$$T~!$$To!|t:Y!#:OUG!&#u'!#wxF>?!#:5%GO!%8t9H!xF~!xFZ!|#&LQ5TQ>{Q2^Q?K!#:$~!#:$Y2_!$e{&j!#9{~!#9{~!#9{~!#9{}=p!#CrWJ!|IL!#9p4!$kz$!|Y$J!#Ch92^!x~~!x~cO4!#x},!#y%'!#r?%g03PdS?i!#y'%H!#y'/jQ9;O2S?!1$7%?kQ?=!$WU'!#s$&?iQ?jQ9BO2S?l!sO&l!sO>MO2S?m!sO&mQ?B!sO;NO2S?!'X{%?n!sx>OO2S?o!sO&o!#5~$!sO8XO2S?p!sO&p!y+%2!#zT,!#Sx$qeQ?qeg03QhQ?j!#zS%4nQ1qO2S?rQ3V!%t{%9;Q?=O4S?sQ3SQ!s@0B!s@&t!s@4MQ?BO4S?u!s@4N!sZ&v!s@4OQ?GO4S?w!s@4XQ?JO4S?xQ3WQ?rO1S?y!$%v/?zO2S?{eQ?{Q1PQ5TeQ5Teg03S1!xa&I!xa-Q?yO2S?|eQ?|Q>{g03T:S?}!$&Z%H!sX&J!y;0~Q3Vg03UBS@0Q3`Q9DQ3eO4S@1O4S@!wN$!sh-!sU$Q!sP&A!sP&3O4S@4!sP?K!sP&5O4S@6!sP?S!sP&7O4S@8!sP?V!sP&9O4S@:!sP?a!sP&;O4S@<!sP>8oQ!'|p$1NQ8OO1S@=O3S@>Q6\O4S@?O4S@@!sfB<Q27Q3cO3S@A!s^&BO4S@C!#x5$@DO2S@EO2S@FO2S@GO2S@HO2S@I!#x?$!$6l&Q1X!%`O$@JO2S@K!$Rm%24!%E<~!%E<R!#g@A!#n6,!#mZD!#l[~!#l[N!#k{r!#Mq$?]!'B]$@!&L^'@M!#k~~013ZS@N!wgC^Q?_Q?`Q?aQ!#kG/=!#kG~!#kG$S@O!#kJW]p+03fp+03jp+04:p+05P!#kJ~!#kJ^S@P!}d~!}X0!}p/!#CVq!#jYJ!{Q+=I!#V<$!0IbK!#C=/?e!#V,$Q?f!%>h$!0IV2p!#jQ5>O3S@Qp!#CC~!#CCY!$Gh+Q<CQ?~!$n[$@R!#8,%SO2S@!&2G$kQ@R!uh,O2eg03VHS@U!s\$DO2eQ3`p-0g03WMS@!#9m&@1O3g03WjS@W!#:6,g03XnS@X!sL-S@YO4Q!sv%@YO2n01!1#3$20101eQ@2eQ>{Q@4Q@I!#:'/!+18$5FO2S@!,2K%@[O!%CX&@Z!$_x$!#:;~!#:;O5D!t},\!u<'o!''@-@!'0c2@]!#:q1!#6&2!|E3!$&$/P!%'x/!%+l8!%+6&=A!sS/!%+O7!sO&>!&$30O4O4S@^!%+dY!$#FF!$}f&!$%Gc!$Rv1!1R]&O3S@_!t24hO8S@`!%,YE!%'q9t!%%cH!sd:uQ=D!sd]vQ=E!sdE!#?:,>a!#>1&S@a!%%4aB!&#|E!}y'f!&9#%!{j$=!-:g%S@b!s/%Q>9Q1FQ>8!%$E$!s0$:O2Q>PQ>d!#><:S@c!#>EJ!%~|3!#>6+!#>3:Q@Zf2!%N76!%~t&pB!$VS~!$VSR2]g03YKS@dQ1o!#>2~!#>2~!#>2-!$>`I<i!#>#]!#;=%f1!3CJ%!#=~;!$>M':O3S@!xK$!#=}~!#=}S2!#>#8?O2S@!'91+!#;s$f!#;s+O2e!#<|%9A!#=t'Q!#=o+3O3Q!#=j/Q!#=e+3O3S@g!#=e+g!#=e54!#=e$6Q@HQ>{Q<!2KT%p,1S!&[9$!#P]~!#P]W!zkY!'Os,>q!zAIS@h!t=&<OQ>u!z55S@i!$Kn/:!#aQ~!#aQXS@j!#3p~!#3p~!#3pU!&nf$!#3pc!{^+!xa5Q!#3`~!#3`Y!#3^7<O2S@k!$kU$@lO2S@!'gY&@k!uW,!#3d,K!#3d65!#3d=5O3S@n!#3d+n!#3d56!#3d$8Q@G!#JK22\!#HL%o!#JK%p!#5V+o!#JK~!#JKO5D!tw'!u3&2\O2S@q!#JE,o!#JE0!#^;7Q!#JHA!#I%~!#Sy%[Q75!%Ir+!|]'!#G{/!#ED~!#ED'79Q!#E%'!#DL~GQ@of3!#DL~!#DLrQ@d!z'$!#7U~!#7UN!#7RX!0~7J76Q!0~%R!0}l$78!#7B3!$-H+LO2S@!w4$!#D'~!#D'jRO2S@s!#D'1s!#D'7S!#7E67!#7E=7O3S@t!#7E+t!#7E58!#7E$:Q@F!s/$qQ1{Q2a!#Cz~!#CzUQ77Q!11S,5P!$3t~!$3t~!$3tX!}k~!}kT!&%/$!}kV!#B6$B!#B65Q!}e~!}e[!}c8PO2S@u!%{1%!}c'u!uK,!}c-V!}c79!}c>9O3S@v!}c,v!}c6:!}c%<Q@E!#B&+8T!tZ+8S!#e9~!#e9U!#A9~!#A9P>]!#A-~!#A-H1!#_L+!%ai$!#A=~!#A=-8Sf1!#ug6!#A=~!#A=V!#A7$8R!#Qf~!#Qf~!#QfVK!#Qfb!%;e%!#Q_~!#Q_l!#A<9]O2S@w!#A<1w!#A<7a!#6W6;!#6W=;O3S@x!#6W+x!#6W5<!#6W$@Q@DQ!%1o$!$/r$!$00$@=!tU+!u3&20!s;$S@yQ!2%$%3ZaS@z!tP+1RQ@JO1S@{!%=a$6\O3S@|!#7=~!{AV!$+#A!%{N4!$xF6@}!$16~!$16y!#q`:gQ?c!#q`O!tP;!%u^C@M!$%]I!$Et$!z,%~!$%h2!&D8~!&D8&B013[!yDE!$2E-!+In%f4!$Y|&!$w%$7O2SA!%eJ$<!&D@/!|w$Sf7!$n~$A1!&CR0A1!}9/!#si4!s+>!#<;A!'I}Bf0Q3i!$3Eh4>!$3J-Bp!#<g~!#<gV>{Q@yQ@|!#O[~!#O[Q!#<d3!$$t$!#3j+!|N@NQ6QQ@~!#C}&!|$:Q@!'p\~!'p\Yg03[aSA2!#9E'@JQ2OQ!$85~!$85~!$85]@!'['%A!$88VSA4!#A`&!$8;&!$8>$20O2SA!&&|$SA6!#Av9SA7Q!$8;~!$8;XQ<wg03]0SA8!'o}'2O!#6&%!1<w&!uN$9!'vc+A8Q4KQ1{g03]JSA:!'vh6!'Fx+!~a~!~a~!~a5<}Q6Q!&97+!~a<A9!+CB~!+CBYA;O4Q1=!#;i%@Jg03]lSA<Q1<f!z}$!&Xx%A=Q1kQ@J!'R|$A!&r4$+02=f1g03^VSA?!sj+Q!se%1O2SA@O2SAA!sh$@QA>O2SAB!#=$$!s<+!s~%!yc%CO2O2SADQ=`QAAQAB!sM3!'Q'-7O1SAEO2SAFO2Q=bQAAO1!%g1@A@QA@!%g1%!tj%GQA>QAF!'Pr81k!'PrD!sJ$Q1!'Pr61k!'Pr8SAHQ@J!vl$!sZ$@JO2Q6vQAEQ=jOBSAIO<O6f0O4QAD!#YX~!#YXi!s%%!#Hp,!$?0'!$>|8!,'F&;Rf7!%B:,AJ!,'?57Q!,&x&!$f$Z!}r?@LQ!+o+-!sSA;lQ6fQA!#u1&O7SA!#Ix[t!$<ZG!$=~<;Y!$=~^;!#KDE!'qxD!&A|a?Y!wBT!#Kt%Y!%GH$AL!wP-!$W$o!&46$!#_VJ!s%%F!#>:&Sf0!#K#%N!#>A%Of!#Kc$f2Q1kQAO!#5C%P!#5C$QQ!&hb$!$@<&Of:!s0+<O2QA0Q>;!t-'Sf6!#LN$R!sV%xf8!sz$Rf!'iV%SAS!#K{n!&4n$!#aDV!#8S$JO2SAT!&3v+Hp+03ip+03mp+04=p+05S!$X@~!$X@^i4K3Hx!&1T$KO2i4L2HxpB014L!#8K$O8!$o',!$RW-!#Zj1!#Z_&Q!#ZZ1SO1g03_=SAUQ1SQ@=!#QH$1!#Zi%!#]$%!#\`0>O4!#]04?!#]0=?O3SAV!#]0'AV!#]05@!#]0$C!${3%!%|x%!$<N'3c!#]137!s;$SAW!uP88RO1SAXQ2@!#]+&AY!#]+~!#]+RQ!#JsW!%{DD!%zoB!%3b1!va%Z!#Ye5!#uED!%zo$>u!wm%f1!wk/!~B/!%za+:!#zm~!#zmY>{QAWQAY!#Uf~!#Uf~!#Uf3OQ6QQAZ!#J'CW!#J'~!#J'XQ!#Ua,8RQ2@Q!$Br~!$Br~!$BrW!}R%=K!%>6&=O2SA[O3SA\!#UlW]!#pN/1kQ>t!s{&^!#Ua;_!#p\~!#p\YQ<wQ!#U\-@!#U\0!uI%`!#U\4Q!#UW9@Q4=!'uo&!sb$a!#Ub~!#Ub~!#Ub:A[!~]D`!#Ub~!#UbZb!#Ub-8RQ!#US08RQ4K!4z-$AcO2SAd!#U[%1cf1Q!#UV'8R!#S`%e!#UL&dO2SAf!#UL%e!#T}+8R!xo&g!#F7$hQ=`QAeQAf!sM3!'|C-=O1SAiO2SAj!#UL%e!#ULHAGQAdQAj!#UA_AH!&>M%>mQAcQAiQ!'~OM=i!{d&AaO<OBSAk!#U>+!&My~!&MyU!$m;<P!%ov/Al!#TEv!$$=$!&kv'!#P%AkQ6fQA\!#At'!#QL_!%Z8$!tIP!&Op,!#Q1HQ!#PA->h!'~R$xf1Q1kQ>h!{{&m!#H<+!+B[$!#PO$<g!#Cg2!#O'$f0QATp,1SfH!$Z{~!$Z{Xp!#MX%!#MR<!$UJ,!#K31!#K$9@lO1Q!#MM$3c!$4W$!#MM?A!#MM6B!#MM=BO3SA!$V4+A!$V46Ce!%?v1O4O4g03_]!sz/!%<e$!s}$O2SAoQ@1Q3SQAoQ@3!s/'5!s/'7!s/'9!s/';!s/'?!s/'BQ3WQAo!&>r4SApO4SAqeQAqQ8cQ3TQ3TQ?8Q1qO2SArQ4nO2SAsQAsQ3TQ!s7$p-0f0!sM+p-0f1g03`fSAt!-@M&VQ1=Q4n!+nC2P!%<',f1O2!+9/$f!+7G%M1si4N1kn200114>!2}F$14M14Ni4O1a!s?&O!s?'>14!|4$4OSAuQ3V!tm%Q3V!th%!%:,$O4Q2OO4SAv!v'$s!sN7?Q1cO4!&Vv+SAw!sS=<Q1n!s{+x!sN=R!s{4y!sS=PQ2[!s{+z!sN=CQ8P!sN+{!sN=]!tK4|!s{@U!s{+}!up?27O4Q2@O4SA~!yi$sO1SB0O3SB1O3SB2O3SB3O3SB4O3SB5O3SB6O3SB7O3SB8g03akSB9!y=&!,Hp$!#y;%6vp,3FRf!#Co%6vO2SB:QA;!#;,~!#;,g!#:pD!#c~g!%;C'!sSA!#z0$!#cp,!#9XP{Q<!#q?$B!#ax&=LQA!&}L%A6Q=M!#9D:!'Iq,3HKWO3SB<p!#9M~!#9MUO:Q!#4SCK!%IX-B=!%3w$B>!#_O%!|4$O2SB?eQ!s&'8cQAsQAuQAwQB7Q!{F+1kQ5j!$g%$B@!#fh$Q5sQ5jO2!+uo,BAQ@[!#Lf'4K!}k+1SBBp,4FRsd!{{&BBO2SBC!#Lj~!#Lj~!#Lj8!+xgD!#PJ,!vU+!#L|~!#L|YBD!+;J$!3S`%BE!-C++5FQ1yO3SBFO1SBG!s<%!sQ$!+;`$5F!y+%26!sf-H!+;l,BI!+;l$!sB'JQ5Y!#lP&yQBH!#N5$BH!sE$!}V'SBK!+;t$!s\'LQ1x!tZ&2SBM!sg$!s7$!sg%{QBH!+<#0BN!+<#$!sg'OQB!2L-&5j!+<#-BP!+<#$!sO'Q!sO,BHp,1S!sP,R!sa$q!t:$qQ!-FR$5FO2Q!v6'!-F<+5FQ@ZO!-F1&!t$%S!+AW0!sc'!v,0S!v,&S!v,0Q!-Et$!t:%!us/S!us&S!+AW3!sU+!uC'@Z!+AW1!sH4BS!-E_-@Z!s:'!ua$!3W7&BT!ud,5p!xs-s!ud%!sN+U!xr/VQ9y!sA,W!uj1!%`7$QBU!xq2XQ9{!s[,Y!up1U!up&U!xe2ZQ9}!s[,[!xd-s!xd0\Q9~!sN,]!u|-UQ5p!sN,^!s_$!s=$!'HyO!#5?%!#53R!#4s8!#w3>!$J11>2!'FE,!s/$=;!+BK3EO3SB_!'Fe'!$J`'!'GL:!'H23!'G^+4O3SB`!sq5!$KS'Ba!+{#G7!s6&AJ!$%^-O4f2!%B?;!%B5'!sW-!sn+!s+&S!sC2!#T|+Bb!$&`,!sw0>!sN1c!si;O4O4SBd!$^`zfQ!%Aj'SBe!#BeB=E!sxB!#rf$GO2SBf!t'2gO7O8SBh!$&CC!$%t9!--\U@_Q!--W1Bi!#i1H!&FK%J!uK,2pO2SBjQ;dO3Q<}!+F'$!'JW%a!t;'lO3QBfO3SB!#X=&O8SBl!uiZ!wVE!xMD!'p5&>CO2SBm!#GHGBm!x$0!u:%n!u:[i!#mBNBjQ;_!vy9kO3QBmO3SBo!#mM+!vv~!vvI11Q2p!#E}$p!{P+qQ!-76$!vQ~!vK'!vF46LO3QBpO3SBr!vF6!ueV>`Q!%+y';k!'Mr$Bs!y`H!xC&s!|>%!sl+>`!su'!-#'$l!u+%<}O3O!$7r,BtO8O8SBu!$3Ky!#;5=5YQ1Ff8Q1xf7!#>n1vQBF!,|?+Bw!#Br&SQ>b!#HM+!#@A'f4!+}8%!#>&'x!#?~%<3!$33$!t,1yQ!sy,kf7!,}:-5Ff5O2SBzf9O2SB!4>k'!sv&=Qf!%e/'!sk+f9!sc,6O2SB|f:!#DO,!$5z&f6!#NE%}!tD&!s3$~O!$Z$&B~!uQ1!sN$Q1Sf8f6!#Nk-O!'vm3SC!$5Hqf0Q1xf!#Gn%C!&7b$yfEO2SC2fEfLfSp,1SfFfMfTfJfKfQfRfXfYO?SC!#fE%i4P!+MP%!+O9$Pi4Q!s7%!'>7%Qi4R!s7&!+O9$Ri4S!s7&!#LH$Si4T!s7&!#LS$Ti4U!s7&4!s7$Ui4V!s7&!&~V$Vi4W!s7&!'v?$Wi4X!s7&!'vJ$X!tm$!3+v4!'BD$!'AH~!'AHi!#V=@B=!,Rt8O2SC4eQ!s&'!#V++xQB6!#V+'p!,te'!#^L,sQ!#^A~!#^AY!$&/>!#6~8!,Z6B!#6+$<iQ6O!#6F$!'@yR<l!~#&<!%C^$!'@m~!'@mn!ydB<O2SC5!+nj-O2SC6eQ!s&'!yb,yQB5!#\h/64!zG$!#\e%69Q64!#4x-Q@p!#\b'!#\U%gdQBCQ!#Wl&!3}]$Q!#WS,G!#Q^+!sr$!,$X%!#4W$7!#TE/!sf,!#QZ-C!-rv%C!#9j0!+l@&5!#TG2!sV%{QC7!#TG2!sV-!#Q$&64!#TH0!sI6C7p!+l1,!sX$q!t'$q!+qi%!uh0!+qi+5FQ@oO!+q^&!uf%8!+q^3!ue5!$GV$QC8!ue3!t:,!ud/!'c:%C8!+q^6!u@1@o!+q^4!ub28!+q^-@o!s:&!ua%!4&-%!ua,66!xJ-9!ua%!4&S&C9!ua1!sc'!ua09!ua&9!ua4!t:+!ua/!+d|%C9!ua4!sU+!xF+9!ua2!sH4C9Q66!xD,9!s:&!#Vg~!#Vg\1!#Vm+g03c6SC!#V#'@!#Uv2>2QB_!#Uf&!sM+H!s/'=!#WS2B`!#WS,F!#x3+Q;!&7S$!+D44!#WI;3!#W2<!#W/?=>f9!#V:29!#UO,9!#W<1!#We04!sa0!+Dv$9O2!sh=!%s5;!tS2Q!tS>!#Wd6;R!sW;!tN3!#W^Y!'w`K!#GP$eO2SC;!#L}26O!#W7&K!&V0$!sS%8O2SC<!#K0+!#PU|;cQ!#XE$!#Op~1!#WT0C;!+uH$!#WI&!#W0,!tTC!#U;~!#U;,C;!+x;'!#Tz~!#Tz&B!,UZ$!wK~!wK%!z>%!#S|7!t>:!st@<!#]Q/!sr+!#Rs$!$_At3Xi4Y4__x9pB014Y!#S0J!s%%!'ko&f4Q!-Ov'9O2f5!#;a,!#SZ$;Q1xf!#;L1!#SK-!'lX$0!#Bi/1kQBz!#Qn/!#<J,!$`&$xf:!sz;kf8!+zn'B|f;!sm4<;f@!#S?4:!#S?+7!+zC$!#S<+!sG$;Q1!4UC'Q>WQ1kf9!#S?$C=!#S?'C=!u>1!sN$Q1Sf:!$ad$!#S?<!s+J!#SHM!'oZ$4Y!#ST1C1QC2f?!#SB$f>p,1G!#SD%D!#SF-p+05[OCp!#JC'4P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$Wp!#R=~!#R=~!#R=QR!#R=9>eQ!s&'!#KY+zQB4!#R=-!+{D%!#R=,g!#R=~!#R=~!#R=0!+ndC=Q6Q!+ndS>!4]x$kQ>A!#R2$!+nX~!+nXm!yYBPO2!+Ef-O2SC?eQ!s&'!yT,{QB3Q!$892!+DI$!$89'!$8-~!$8-~!$8-w!$tY%!%AO&8PO2O3SC@!#i@MC@!#Yx'!$8OZ!$8E-!&Ds%PO2SCA!#9%+!{5&!$8X:Q!$8E~!$8EsB>!+4U-O2SCBeQ!s&'!{4,|QB2!{4,B@QBAQ8T!#Yx2s!#Yx&BEQBIQBJQBKQBLQBNQBOQBPQBQQ!$/f4!-Up%!#T|+!/Ka'5FQ8SO!/KV&!#T|$C!#T|0!sc'!#T|/!,i1%CC!#T|3!t:+!#T|-!4Y&%CC!#T|3!sU+!#TZ&8S!#T|1!sH4CC!/K>,!sV$!s:$1qQBTQBVQBWQBXQBYQBZQB[QB\QB]Q!$,7~!$,7nC!$,7?!#UC5GQ;E!#To+!$+4/!$%jD!$#rD!#}QD!#{_~!#{_06O!#MJ<!#uz~!#uz:BvQBxQ!#t_327O2Q!#tK,!#r^rQC!$YC,!#EZ~!#EZ~!#EZ~]!#EZ9DeQ!s&'!#6v+}QB1!#?+4j!#?+~!#?+~!#?+~!#?+8U!#?+$E!#?+NE!#?+vUO2SCF!#?++F!#?+~!#?+~!#?+:U!#?+/GeQ!s&'!{4,~QB0!#y#3!$|#$Ac!#y#%!%DY%cO2QAb!#Mp~!#Mp~!#Mp'!+:wA!${o$!#x|R>iQ1{QAm!#xt~!#xt~!#xt&C!+Xq%1Q2@!yL%HeQ!s&'>v!yL%!+$p6g03cbSCI!#Ee&=!$`B%AvQB8O3SCJO3SCKeQCK!yf$s!$`7$CLQCJO2Q1KQCLg03dhQ2;g03eoQ?yQ3W!$fR%?8!tb$3SQ?8!/s}&!$W6$CMQ3WQ?8O1!+%L$1qQ3O!s/&!'s}/!'rT$!4/?33NO1SC!s'$O!'qz6!sq41!sh1!s2$!saJ!40j9C!6gU9!tI:!s%/!40&03LO1SCPO!v6$Q!s{S!tl1!sf%SCR!siF!tl4!s\H1Q!uG9!sA$!u<%O1SCS!sq5!vy?!s/-!sa,SCTO!tYB!tD%!sMI!t?3!s2$8OO1SCUO1!s$9!uu@!vb5!s2$>CO1SCV!sy;O!y:O!s%$!tm=O1Q!0'e5!s$1Q3Wg03g2O1O5SCWQ99Q6\Q3SQ3`!s/CWQ3`!+'C,C!0,T$?!}n$Q4xQ?8!-^m,CY!sD6P!#yc$!s<'!sJ8Y!sJ1!s<&_!s`F\!#z+$!s<&!u{3SCZg03h7Q3HQ?:Q?zQ4LQ1qQ8gO2QApO5SC[O7SC\Q!#5<$]dQC]g03iCp,2fxQ2;Q!vM%CXQCZ!si&App+05MQ8gQ8h!$f[$Q3!5D^%5KQ3Jg03jNQ9=Q3!yp$^Q!#5T+=!#5b'CM!s/&9C!sF-?!#6&/@!s40L!s40M!s40N!s40O!s4/8s!s4+9=Q1NQCVO1SC_O1SC`!s?'\!sH-y!sd0w!s40x!s40!sP1z!s40{!tD,!uw'9>!sF-~!sT/90!s401!s40!#96/93!s404!s405!tB,<!s=-7!sK08!s409!s40:O1!#:3+!s$aQ3Sg03kWSCag03l]SCb!00m&@QC`!+5F$CaQCb!'4X%!0,a$9?!+7h$4Q3WQCa!tV%SCcQ2<Q9X!t{&rQ!';0'!':w'!':f'!':U'!':D'?x!s/&!':M'2=Q?J!+6q%!s=/!#\p%!sB8>!s=9?!s=9@!s=9L!s=9M!s=9N!s=9O!s=88s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=890!s=9!xQ992!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=%!'BP0!s$cQ3SQ@0Q9D!s/'A!s/'K!s/'S!s/'V!s/'a!s/&@>!s/'AQ3WQ@0!~#'d!t13!%0j$@0O2SCeQ!'?g$!sp%9D!ua%!s=0V!s=9S!s=9K!s=9A!s=&WQCe!#5@-QCd!ta&AsQ?8O2SCfQ3V!s4%QA}Q9\!st&!s=/|!0:2+!sB4{Q9_!s=6zQ9Y!s=6y!sp>xQ9P!s=6w!sY/WQCf!#7`39SCgQ>y!#LM%6[Q3Tg03mcSChQ1s!+L'$2SCiQ3VQ!s9,Q!s[$O4SCj!#LS%ig03nl!#>Q+6\!#>T%C[Q!+Ls&8QCjO3dQ6]g03omSCkQ16!3XQ$6f1O!+Jw'6f2O1f!27;%KQ1qQA<f3f2O2!s/%!-zl$Cl!#b5%!sI+2f1!sI%!%4\$!sc%6f3O1!sA$!#be%SCmQCl!sB&4O1!t$$!sB&g040Kf!-Eb$3f0n20!%8d&12!s-%0i4Z2b!%;3$Zi4[2b1!s2$[!s+$@SCnQ!uM4CmpB114Z!s+$[!s+$@SCof0Q1<Q3IQ1RQ3HO1SCp!#W9%3H!vt%!uM$!sK%!uO$Q1<QCpO2O3d!/0\%9f6f5f4f3f2Q6pQCLQCJ!s+$!#Qg&!%&G$N!%&G-Cq!+dU'6f1QC\f0O6ON!0RR+1Fg040oSCrQCqg0424QCgO1SCs!0Qw&3_Q!%=N$3af0g0438g044@Q?:g045HO2QCs!$A>$eO3SCt!uC$=Q1L!2h:%Cu!+PJ%P!0QC4!tM%6KSCv!%<W%LQCqQCgO4!0T#:N!#E5%L!0T#%!s@%f!+O@&!u;$7O!u;&wO2O1g048QSCxQCq!s_$g049X!sG&yO!0u#$!5_+&!vH$!1TU/1FQCr!vy&O!vy0zQ!vC0!up+!ug+Q!ug8Q!ub+MQCz!ub@!1dO%5M!ub:zQ!uX%QCxQCz!sy&!uI9!0X4XR!tO&P!sx$SC{!0X74Q!0X7aO!0X7CN!0X7ET!z%%|!w41O!'Y;,!u}$!1Q^9!xT1Q!xT0}!xTCS!xTBOQC}!xT@!4]<%5O!xT:}!xT/}!sy&!xT3!u80R!u80~QCsf1!u851L!#6^$Q!vU3!u50PQC~!u55C{!tv+1!tv'~!tv/~!sb&!tv1!zDY!6MS%5!6MS$SD0!zD5U!zDbS!zDD!6MVE5X!zD$D1!zDX!x++T!'^<-Csf3!x%86!%P|$!tF$W!zABS!t$&U!y-/D2!zT@!4\`%5S!zT14!x\&D2!x\-D2!sP%!x\3!u+57!u+$!v@3!t{0T!t{&V!t{03!t{5D0!td+5!td'3!td/3!su%!td0!z@Y!4Sm%5!4Sm$SD4!z@5Y!z@bW!z@D!4SpE5!6QT]!wo19!yu-Z!yuBW!wx&Y!wx05!yu@Y!vp&W!yu18!x7'5!x7/5!sP%!x71!tP/X!tP&Z!tP06!yJ64!t9+9!t9'6!t9/6!su%!t9-!yHY!4Mp%5!4Mp$SD7!yH5]!yHb[!yHD!4MsE5!4Ms\!wD+Z!wD&\!#4g/!xk>]!v;&[!xk1<Q!+l[-]!x:08!wk/8!sc%!wk0!xS/7!sy+=Q1R!#b[$D9g04:[SD:QD:!t|%@{g04;]SD;Q2OQ@[O2SD<O3QAXQD;Q2@QC_O2SD=!t4+SD>!%g&'!t??!u:+^!u:0?QC^!u:+?!tR%Cc!u:9!vL-!38{%5]!vL1>QD9Q!uD+]Q@{Q!u4+!u%,!xF%ef0O1QD>QCnQ!#KS'PQD9!#KK&O!#KK2P!#KK'D9!#KK/!#3%&M!sM$O!7oi&<!sj$dO3QD9O3Q6pQ1=QD9!z%$!uM9a!uM&_!|0&@!uP+@f0!uO,_!uO'SDA!uR'SD!610$O4i4\1bpB014\f1Q3Pf0O6!t?;!1vC%5^!vf1?!v$$!t='^!vf:g04<ZSDC!~iV!1rE%5!1rE95!1rEa5!1rEC5!1rEE5!1rEWf@QDC!v$Mc!v$&a!wH1BQ!7aA'!v92b!v9b`!v9D!7DH=1LfD!#;L,!7DQOQDB!v8,!v/=!4U'%5`!v/1A!zQ0`!{h,D!{h,E!vN7a!vNYQDE!vO&_!1~'MQDEO8!vr1QDEp+05^!tS&!1xN8QDEO!1xL/QDE!2&I,!7ct+!s>$!wY3C!wY-!4VlGQDDQ>{!#7V0!#3r,!w1$B!vk7`QDDO3SDF!voSQDD!sy$!vp$^!vp&SDG!vsIBO8SDH!vv3Bp+05]!vvBB!vv3B!vv%SDI!vy4BO3SDJ!v|3B!v|-c!v|5SDKO2SDLO2SDMO2SDNO2SDOO2f0Q>{QDFQDOg04=4!va'!z~&JQD<g04>B!s>'!'7T~!'7TS@NQ!'w^X44!&F:&4Ap+04Qp+05g!'w^~!'w^_DPQ6pQ4nQ2OQ4!7'v%Q@J!/#}'SDQ!&4?%014@!&C'~!&C'QA4QA7!'uq0UO!%{c~!%{cWQ1{QA!+-L$eQ4LQ1@QD<O2SDRg04?NSDS!#E=+TO6SDUg04@^!26r$Q3X!wQ%QDRO1SDV!$?J~!$?Jp!$F|?]!%p21!$?-C{QANQAOO!$>~,2sp!$?#~!$?#XSDW!|P$XQ@JO2SDXeQDXe!|o3DQQ!''[$1WO2SDY!|k~!|k+!xL~!xL2A3!$LJ/;y!'T]+!xWHPQ1kQAN!v;$!x_~!x_i!~=&DYO2SDZeQ!s&$RQDTO6O7O9Q>{QDGQDNg04Alp!-Y5Up,2HAQDDQDA!#>w&Q8Rg04CE!su\!#<s'_!sy%@JQD<p+05\Q!z~%7f!z~$!zw6!wM%!zn~!zn~!znA!#4<PPf0!zZ~!zZo!wx&!zU,CQ>mOB!zX$HQDMg04D[SD[!z[^AQ8RQD=Q!sk^!#K,$!zG+[QDPQ@KeQDU!w8$FQ1{Q@J!-^&$xf0!#@2%DV!#IJ$Q3hQ4nQDR!zf$!sS'2O2SD\!&;_$DQ!#Ir&4@f0Q2O!v&$!sR,!&<S'!&tk$!&F/%!sd'A>O2SD!#Ow%!s;+!&t=$D^Q=`QD\QD]!sA,F!&ES$D\!&ESAf2f2!#Yd$!t|%_!&sv%!&rB,D^!|u~!|uR!'6<A!&rE7!%>/54Q;RO4f2QBc!%>S,Bb!/30P!&pm[!$_=@!%e#,2Y!+YD'!&qG^!t>L1T!t>,!&qy]!t>F!,68'!&rKG!swDfQBj!%8k2!$dgE!-9^8AM!%;j%O!&qh~!,6pIqQAQ!'>Q+=SQ!/2l$AS!%7M+!s+D!$nWU!s8$!,6>+!-60$1{p,1SfK!#4Y$KQ3rO2!/d[&Q1{!2vD'!sH-z!sH2}!sH340!sH1!2vZ&!sH-7!sH2:!sH4?!sH2B!sH4F!sH2!3sM'!sI,Q!sI$!6$r+!#8$&!#T,%p,1!&sV9fKp!&sG/!#S|$Ep+04Up+05k!-\n~!-\n\!&Lf&!s+$Lg04F3SD`Q!2_a1!0c_%4!s>2p!$h^$!s>4!3UF1!sC3}!sC>!3>@0!sC3!19G&4>!sC6!w\+E!sC6!2|Y-!2ay$!s$1!$%T$aeQD`Q5!6n>$DbepB014Li4]2x0!s2$]OB!#[c~!#[cRhQ!+/[1Q!#Vy~!#VyY<J!#I8'@!#Zz+8R!#Zz,c!#Zz,SDd!#Z}~!#Z}R]QA_!+:p/Q!#Z|~!#Z|]d!vb$SDe!#[#'=O2SDfQDS!#x~+gO6!{x$FQ1{!-#N$!#FH+!&dj$Df!%HK&!#FM&f!#FM+8R!#DO$h!#FM%cO!#FM/@Q!t/%!sR'!#FM+dO!#FM,!sd&AdO2SDi!#FM%!s;'!&e>$DjQ=`QDhQDi!sA,!&dz%Dh!#FMFD_!&dx%!&cG,D!&s1%!#<W/!&ay9!s+%P!&4u/2Q6=O!'7Jw!#WN%[!'Hq$DkQ!'3<XDkQA[!%~o,!#@sB6T!00AR!#_7?[!u,Z?[Q;d!u,/!/SI95O6!%#>L!#BJ/!#B8/!z]$>t!{c,A^!#>W%f3!#>\'!$ND%!&cy%f2Q3q!{}%f!'$L3!#B5+!%PR,!#AF45!su%5!#AF<!sH+!#AF;!sH,!#AF:!sH,!#AF:!sH,!#AF;!sI,!#AF6!sU'h!sN,<!t;$p,1Sf5f2O!+0R$Dp!#?G3QDaeQ!#<G'!#<A'>{QDIQDLQ=3Q=:Q!0M3eL!0G'&=Q2L!tt$Q1y!,E]$Dl!0Fq9!0Lh'LQ4!&[[&!sX%m!0LY~!0LY~!0LY:!,HY'!&R`;Dl!&RN~!&RNX!0LI+L!0LD'4f!0H~$Dn!xD:!x;$Dm!0L,%!0Kz~!0Kz~!0Kz6?gQ6fQ!0KoDDn!x9~!x9\SDoO@SDpQ=4Q!0J|+L!0Jw'DqO2SDr!~kgM!~k-M!~k+?BO2SDs!~kCMQ?B!~k&!sX%t!~k~!~k~!~k>h!yXDs!~k~!~kdM!~k+?B!~k&u!xD:!x;$Dt!~k~!~k~!~kAh!~kJu!~k~!~k^vO@SDw!~k1M!~k,xO2SDy!~kd!'8-&L!0^b1!#>b'!'8?&fO2SDz!0^ZK!#9\&!0^O~!0^O~!0^O:!#>fEz!~y~!~y]!#9S${!yf$9Q!#9B$|!yUlM!yU3M!yU1!#8w$}!yUM!#4F%!yU~!yU~!yU>!#9PD}!yU~!yU^vO@SD~!yU'xO2SE0!yUdL!yP-L!yK+4f!yF%E1!#F@A!y<~!y<~!y<?!#F@$!y<EE1!y<~!y<bE2Q=4QDq!y<&3g04G;!$$U]:p+05e!$M-'E4!$$e$p+05c!#hJ~!#hJcW!#hJ~!#hJ\SE5!#hM+!#h&~!#h&e!va~!va\DeeQDfQDgO6SE6!#l8/!-qd$Dc!7v5/!-au$E7!$6]1!/cV~!/cVb@\Q!,8]&Q!#|`'!#g>9Pf1Q!/bCF!0nk-!/]DU!%]=$;!&muH;kQ!-ai-!#dPN!%Pn%!s%$!0ca%{QA^Q>N!x@$f2Q>t!#cv<3S!'6C/1SfS!1:}~!1:}R!s+$!/Xo?4:p!{L%!uo&d!{1%E7O2!{\-8g04HSp+05e!#7,$!$80'`QDW!$?E/!{y&!$GA&2BO2SE9O2SE:!#e?+!sB&gO2!$H/$E;!s[08<O2SE!7hf$E=!sZ01NQ6aO1SE>!sb+?!sb01NQ3MO1SE@O2SEAO!$[u,!$@x~!$@xr!|@W!$I#0>L!#mg'SEB!#oMn!%oV12gO!,|&%!'@}O!$Jx+z!&qX-E!tbhE>!tb4SED!teP!so&@O2!tm-!%jNH!|Z&!$Lp&2B!{0%E!{g0AN!{g%A!+;w%!sU+8!{_$O2SEF!sT0!{Y$AOO2SEG!sW0!tr$!{N+!$FJ~!$FJd!v9&>Q!~r%H!v1&!~_%A>Q!~T'I!s<$?!s<'!}~+!$NU-Ci4^3A!7RP$4^i4_3A!0@$%_i4`3A!0@F%`i4a3A!1[d%ai4b3A!1\'%bi4c3A!1i$$4cQ>{QDJQDK!#q;%DpQDrQDwQDyQD{QD|QD~QE0QE2QE3g04J4!#Fc\!#FS&QE5QE6QE8g04KN!#Fw%!#6Z&_!#6Z5!#6D$!#5k$!#5P412Q>DO1O1SEJO2SEK!#5U~!#5U~!#5U8!#4u<!#3<<!~TYJ!~TY!~A%!}n%!}[3J!}[~!}[u!}P%!}=3K!}=56!+V>$4!v9$4_!s+$`!s+$!uB$4!uB$4c!$nJ$f:f1g04M2f1Q3dQ3dQ6]f0O5O2i4d2Hr!ze$d!vq$0!'_V0O4O4i4e3Hm!u,%!v/$29i4f4__r!vI$4f!se$ei4g4Hinv!s4$g!7[V&1!7[V$10!7[V'!t5$9i4h3Hf!tH%h!sSEi2HR!sR$i!sRC!s+$3!7\}1!sL$13O000i4j1!u<$4ji4k5Hacc!uQ%ki4l4Hac!uK%li4m4Hso!xL$4mi4n3Hf!vs%ni4o3Hv!s3%oi4p5Hpin!sk%pi4q4Hsc!#52$qi4r4Hsc!&2m$ri4s3_!78>$4si4t4Q184!s4$t!t~7!ux1u4Q176!sT$u!vNEv3_!79<$4v!sSEw3_!79]$4w!tVEx3_!79w$4x!sSEy3_!7:@$4y!tUEz3_!7:Z$4z!t$C!s+$7!sy?2!sL&4zi4{5HSPL!uX%{!t%+0!t%G!sL72129!%9wW4!%9w%4!6`i94!6`ia4!6`iC4!%9tE4!%9tY!$0&$xi4|2A!zf%|!w2Ci4}2A!{v%}!w^G!y\,!sL@!yUR!z}=~2A!z|%~!sRD502A!s2$50!sR?!zU+xi513SST!sY$1!t,E23SPB!sS$2!uTG!vH-1!vH~!vH'533SSS!tm$3!sSE43RTC!sS$4!vJCi553C!#EA$!7q'$5!yE%wi562MP!sk$6!t@E72M!tl%7!v5Hx!w%~!w%\83Hsc!u;$!8T0'!#5O:i592H!w$%9i5:3HGR!s3$:i5;2MF!s2$;!t@E<3H!8UJ$5<!sSE=3HRD!sS$=!sSE>3HR!tn%>!sSC!sF+!~P?v!sLHw!sLHx!sLH!xk~!xk1!x>%?3HS3!vO$?i5@3HRZ!s3$@!tzCi5A2H!#3>$A!yL+!#:r9i5B2Ce!|s$Bi5C2SG!s2$C!s+%i5D3WG1!s3$!xV$4!140$z!u92!tW<E2W!yc%E!w#G5C!sLC!vSEF2DA!t~$Fi5G3HHI!s3$Gi5H3Hfl!s3$Hi5I3HFK!s3$Ii5J3HKF!s3$Ji5K3HIN!t[$Ki5L4HOU!#7U$L!ucEM5Hstrm!sU$M!{vEN3H!#8+%N!sSEO3HH!|x%O!sSEP3HPV!sS$P!sSEQ2HW!sR$Q!sRER2H!#6Q$R!sRES3Hsp!sS$S!w|ET2Bx!wH$Ti5U2S!#5I$Ui5V2Sn!s2$V!yVHT!wkEW3Rh!t,%W!sSEX3C!sS&X!ugEY2R!sR%Y!sREZ2C!sR%Z!sRE[2R!uz%[!sRE\2C!sR%\!sRE]3Rxl!sS$]!sSE^3C!sS&^!sSE_2Re!sR$_!sRC!sL$B!sxE`3Cos!sS$`!sSEa3Rt!}<%a!sSEb3C!sS&b!sSEc2Rt!sR$c!sREd2C!sR%d!sREe2G8!sR$e!sREf2G1!sR$f!sREg2G!s2$5g!sR?!}9%h3HX!yR%hi5i2E!#7^$ii5j3P!7e_$5ji5k3P!7g4$5ki5l3P!7eh$5li5m2P2!s2$mi5n4H144!s4$ni5o4HFR!#:g$oi5p3HA!#?t$pi5q3HDI!s3$qi5r5regs!u#%ri5s1X!s1$!1{?$?i5t2m!up%ti5u4reg!y$%uo").
Qed.

End Walk.
End FXG.
