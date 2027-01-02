(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,             ):                (         ) with the AddrA qualifier wrote no change:
   the text holds no image value. Relabel only: the statements are the 11-15 ones. *)
(* reloc14 af853f63dedb07beb11032a8ec825df0 *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): after the first trip's inline
   flush_pending (+0x1468): output still pending -> s->last_flush := -1, return Z_OK through the epilogue [exA_ret];
   none -> the copy loop's re-entry (+0x22d8) [exA_re0]. On DGzA_1's kit and the EXTRA head (                     ).
   NEW. *)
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
Ltac2 kr_t_DGzA_F () := KReplay.lz_vm "#$zAC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!s}g:!tv&A6a4AF6a!wD25Logic3and!v5i!u<+5FRMSD!syp4SPL!sxq7SPLD176!v382eq00C8!zIUPropExec4getrK!{wD!}4>1Z!},/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3subC!yg8notI!uM?0C!~Br:ds_pending!vn@1!uC<2le!sB>t!u{=pow!yW:x00I!wFU4LibA5ExecF7mstepsF!}Si6Segs6a8s6a_segs!{C`mkst!tcn7s6a_rom!w,=add!#91;4bool00!{SY9!{S%Tac6reg_inK!t5<list!}I4!sF31K!tuA2!#9vp<region_facts!uxY8DSLayout8p_windo!~Q>mul!}rs9ds_w_size!u5b6p_prev!slehead!u\s<ds_hash!u_g=p!#5C&_buf!txs>ds_lit_buf!w[istrm!slZZ!sl'zp_ou!#7+<6of_natC!#E3;length!#9mscs_out_rev!t%s7ds!vW%!zFscs_avail!vn$!w\a5zp_in!tpf6ZIface7arr_len!ujs8cs_input!#6yp5dsh_K!#Huq6dka_fr!txq9dsh_flush!t|whiC;!s|a7!yf%A:HIGHMEM_LO!zYY7BitsLib2BR!#OMqFd!swrRZ!#<7w!#=V$!#4;up!#5;yhead!x[Y6MemRel5cells!#BT;3na!#C;>!sE$1!#4rqge!#6Yb;zsl_scalars!sqb9zsl!#5Ul!x-$BlkApi6a:zsl_outA!#WTh!|+,6RZmisc!s{q3CST!uyt5rod6a!{#`9!s7$_o!#:>r3GDo!tg`6mappedK!#`AB2!#7S`6BR!#?s]!#E?&;d!|@d!sq':dsl_arrays!~wf9TreeM!s0$tree_len!toc9dsl_pendA!sob8dsl_SIZE!#_?gRtCellsA9rt_c!s0$!#>WcShadowA4shz!#U6V3D6S3DS68ds6!u^%!#6J`8z!vN'!uOj3shz!src6StackA8stk_!vF$!x:b5AUB218Ck6aStmt<ck_tabs!t&h!#Dn14rwin!szr!#X`%s_amem!#Epj8amem_rng!#7Ip8!#6`$_iC4!#R8%9micromega;ZifyClasses;rew_iff_rev!#eI2Peano2lt!siB5mkrelI!#A>?0!#Sg24Znat5Nat2Z6inj_lt!#h_72eq!#e14!sb-9is_nonneg!ts69SatDivModCZ_div!sP&!sW'!#\y;div!sC<>pow_po!tD'I!#jd<0!sj<:pow!sf+!u+4:ZM!w+,!s_$!x{$!#u7=!#aU$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKin!#eF=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#fpA1!sxA=!sx0C!xo<4find!#]x;3fs!#^=,5Lists7ListDef3nth!x;=prod0!#<KZ@!#G2,_free3ZRFK!t:A1!u;=snd!#u+@;bv_unsigne!#T?g4DS6a<ds6a!#e%&!#GX_4cellK!wM:6Forall02I!t1Y!#ng$8sidecond!#oWZ!sn+c_deno!#HFY!#pE+3mkE!x@=app!t/c6NoVals!smc2F!#s$c3F0'K!x'i5!snY!#}1,4expr02!snj3!snj:!snj1!w-j1K!$5c?5Instr;branch_!sX%!y<c=symex_read_le!$%X78eq_ind_r!#o8<modulo!sF<9mod_small!sI<7div_mod!sG<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#F1@9and_morph!sOB6eq_iff!w19!#G]$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#H[DappK!#>V?!#E,/2!#A5C5Psatz06!sOK!sxL4!#B{=3Pol!$41A3!t6K5!sOK7!vVN1!#H=?3!sD@2!#H=E8!sJF5!#F9H3!#G'D!t`G7!t<I!#HAE!t_F5!t_F6!smE7!sIE4!t8F3!#ON75False!#NW3!#Qp%or!$==`3rdnC!#;9b2!#e;E1!$IL:?!s<26BvBase=bytes_le_to_Z!#W]g!#]J$Sym6sh0_rd!#FgB1!#Ew_9scs!#Exh=!t^%_of_rev!#Wh73a!#>8f7pins_okI!#A:h0!yoevv!uJc8vb_go!#HNe8f!soj7rg!so$!#M]_6!#a\$00K!slg!{Pa7flat_ok!sk`6sok_ok!~Gg6DGzA_F:sh_top_leS!xjd!wy&!xjW!$FO,6acc_in!ska<rng_acc_litZ!uOY7!uO%F7accs!x#\!sl'8run_accs!zI`3cfg01!{z`5aview!$G/d;entry!$X~$!v9a<symexF!#_M%!uR_9sym!$Z`%!vCa6s!uT$!$NZW!t]8!#Ze`3run!$S2=N00!#_7@5bv_eq!#4m`regs!#4md_reg!#8jdchanged!sndsr_pi!#}?Z!|^'sr_id!v5ainv!vyc4s_pc!sh`9mem!#Bi^!v-+_log!#sH9x!#g>3!#Xy+tra!wQb6s!$6T]!y,,:!$U9$_sub!$%hgD!$b%&pc_epiA!$NJsset_last!$CD%!#JaI>Riscv!sE+8store!zE\!v],>!#^X$!su'!#NP2!#zh%e!#y~Ee!#YWA7!#{w%!#_F<to_natK!#8Yf1!#POU7CatExec6wbytes!#OCRZ_to_le_!sc%!#CzgKitDAADI_s!yI/D!t'n<AF_!ue%_ZD!vR^D!$T<$_!u{1!#3C66!#e>$!#3AY!#r2$:in_frang!w/i!$+',apart_ij!tmY:FillWinMem5!sp$!smV!#wi7:zr_!$/j%!xkoframe_keep3D".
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
Local Ltac fr_peel HFR :=
  repeat first [ (eapply frame_keep3D; kit_side)
               | (apply frame_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HFR.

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

(** * After the first trip's flush_pending (+0x1468), output still pending: on to the shared +0x1480 (the loop's
    flush goes there too). zlib 1.4 (                  , a14.dis +0x145c .. +0x147c): the test starts at +0x145c and
    reads sh(&s->pending) / &s->pending from SP + 192 / 200; before its branch it loads a2 := &s->last_flush (S + 76,
    SP + 32), which the shared +0x147c stores through (the loop's flush loads it too, +0x25b4) *)
Lemma exA_ret : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  getr regs 2 = zw SP ->
  ds_pending Y <> 0 -> 0 <= ds_pending Y < 2 ^ 63 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x145c)) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x147c)) : word) m s6a_rom)
    /\ getr R 12 = zw (S + 76)
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_F ()) [] "#0Ryp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1000S1AQ1Ag003nQ1=g005NS1Bp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006_S1Cf3f2f1O<g0086S1D!sY>Q1Cf3O8g009JS1Eg009eS1F!sF$f4f2O3Q!s<$;8S1G!sn,5flush!sL&O5g00<JS1H!sG%!s;%3O2O2g00=_S1I!us%>9S1Jf7g00?:S1KQ!vz$?]S1L!vh/Mg00@;S1Ng00@WS1OQ15Q1MO2dO3!sx$A:S1Pg00B>S1Q!t=$Q!sh&!s%+1!s+$!x-$RO1!s$%S1S!s,%TO2S1UO1S1VO3g00B[S1WQ1Ig00C4S1Xg00CRS1Yf5O1g00DmS1ZO3O1!v$%EKS1[Q1ZQ1Yf6O1!t`$EgS1\!s7&g00FCS1]Q1M!te$1!s%1!u[&^O1S1_!s2%`O1S1aO2S1bO2O2f3Q1EQ!wJ'8f6!wJ$Q!wE;8O5Q!w@/8!w@%!sj/9f7!sjA9!sj29!w0&F`S1cQ1=!s%$Eg00G:S1dg00HBS1ep,3RNGg00IVS1fp,2fxf=Q1KQ1;!wW42!uy-!wf+!sD5!|T$g!wv'hO1S1iO1S1jO1S1kO1S1l!x='O1S1m!s3/nQ1NO3S1of;g00JWS1pO5Q!tg'0!tg=!tR/!t,$S1q!t#,!t,'r!t,&sf;Q1pO5O4!vp$IQ1<Q1J!t-&5!t--!x[,tO1S1uO1!sh&vO2Q!{#$KjS1wp,1S!s\$!ud$xO2S1yO1S1zO3S1{Q16Q15O1S1|!z`%LGS1}g00LgS1~f0g00MnS20Q1|!tO-R!t:&Q!s?31!{{%21!sG2vg00NNS22Q1|O1O3O3O3S2!xs%NnS24O3S25!ud,2f1O2S26Q1Jf?f1O2O3!#4n$i201rpB1120O2O2i211RpB0121O2f0!zP+;f9!zPA<!zP2<O3!{:&!sW:=!sW2=O3Q!zz-Q1dQ!zp'!y&+AQ1of?Q!y>3s!s:&!xP&{Q1|Q!us+!uj%C!uj/!ue,!u`/!tv:?!tv2@O3g00ON!#81B!sj+ra!s_$!#7c%p,2HHO<!tw$EQ1[p,1K!sF$O2S27!s7$2spQ!#3`$S28!sO+Q1Zp,1SO2S29!s5$!zG,!{y2!s+-21O1S2:O1S2;!|042<O2S2=!t:$S2>O2S2?!t='\Q1Zg00PiS2@p,1pO1O2!tD%Q!s7'g00R1S2AQ1Mg00RNS2B!uq$O!z$$CO2!u;+D!u;/g00ShS2E!s|3!s7&Q!s`0F!s`2TnS2G!s`3!s7&Q!tY'V4S2H!tY-I!sw-J!sw2WQS2K!sw'S2L!sz'K!sz+g00X^S2M!sw&!w7$7!sT%NO2S2O!v^&PO2S2Q!t,2Z=S2R!t,,S!t,'!s:&!x+4^O1S2TO1S2UO1S2VO1S2WO1S2XO2S2Y!t9&ZO2S2[!t92[CS2\!z?$!v:/!s8'Q1wg00\IS2]g00\iS2^Q1Xg00]Ig00^dS2_!vP'!tx$`O1S2ag00`<Q!sA2!tQ$c!vp+d!tS/aYS2e!tS-\!tS$!s8'g00b^S2f!tH%d0!t$3gO2S2h!t$+iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2p!#3j$28Q2p!#3DCFQ1ofD!#3D5D!#3DBH!#3DC!tP&EQ2?Q2o!tYDJQ1ofH!tY6H!tYCL!tYE!tP%EQ2DQ2n!tYDNQ1ofL!tY6L!tYCP!tYE!tP%EQ2FQ2m!tYDRQ1ofP!tY6P!tYCT!tYE!tP%EQ2JQ2l!tYDVQ1ofT!tY6T!tYCX!tYE!tP%EQ2QQ2k!tYDZQ1ofX!tY6X!tYC\!tYE!tP%EQ2[Q2j!tYD^Q1of\!tY6\!tYC`!tYE!tP%EQ2dQ2i!tYDbQ1of`!tY6`!tYCd!tYEdQ2ig00eI!#={e!#KA$C!#79%Cp,1KO!#N#$f]!t,^AO<Q1\!sw+g00h3!t|j!sO'O2S2qQ1[!s6'Q1L!#Ed%rO2S2s!tD$iK!u;cEQ1[g00jaQ!#P'%!uH%S2t!vR$!#AF%!#N],!#@^$uO1S2vO2S2wO2S2xO2fcQ!#T$KQ1Cfgfffe!tP$g00l4S2yQ1e!#Lw9!s+/!s//!s%%!tZ$z!#B;0{!s,%|!#BU4}!#N';!sT7~!t`=!#Ci${!sZ3!s^$30g00m5!uy>O6S31!vG1Q2NfgffO;!v2%nFS32!voNhfgg00oWS33ffO1g0111S34!s2&2IS35ffO1Q2_ffO1O!#EC$IQ1XQ2B!s?%!#Dp'3!sB-H!sB%H!sB-!s?%M!s?%!#By&!#SN$O2!#3BCkQ1ofi!#3B5i!#3BBm!#3BD!y[$2}Q2~Q30Q!w$7ifh!w$$Q!v{PkfjQ33fiO1Q34!s,%5!s,$2_fi!vl4i!vl>i!vl;i!vl9!twRlfkQ33fj!tw%!s,$5!s,$2_fj!tw4j!tw>j!tw;j!tw5!xcDoQ1ofm!xc6m!xcCq!xcD!v>PnfmQ33fl!v>%!s,$5!s,$2_fl!v>4m!v>>m!v>;m!v>5f1!ttQpfoQ33fn!tt%!s,$5!s,$2_fn!tt&g013aS36Q1efp!#O~'Q1LQ13!~Q$4dS37g015CS38O1Q2fQ1XQ33fo!#_n$15bS39!s:/O7!z-$!sy'!#O{&1MQ37!s%$!#eY$3:!sr'4!s^%Q!sm&4!sm8G!sm-!s`+5!s`15!s`-g0174S3;!se&!#Nl%!vH&1SQ2_!sS$6!sQ%8?S3<!sQ$!sH$!sD'4!sD%9HS3=!sA2!#ez$1:dS3>!wZNqf!sh+<g01<9S3?!sL$!v]&!uu&!uB&!sQ'5!}~%!#5rItQ1ofr!|56r!|5Cv!|5E!wV$r!y@4!xG'!y6,q!w`/!s5&!xB/s!y11!x|-r!x|1r!s`6!x|:!s`05!s`0;!s`&!xw7r!xw&Q!xr%s!xW+r!xr&Q3=!s<2!}|$!xhPtfs!sc'<Q!xc-r!xc%!s,$!u%$!sL'!xc2!ut't!vV<s!vV1s!vV3t!vV<!s`05!s`0;!s`&!vV7s!vV1t!v@+s!vV-!s<1!vVUuft!sc'!vV0s!vV%!s,$!u%$!sL'5!|9NxQ1ofv!|96v!|9Cz!|9Jv!wu<u!wu1u!wu3w!wu<v!wu1v!wu3w!wu9v!wu1w!w_+v!wu-!s<1!wuUxfw!sc'!wu0v!wu%!s,$!u%$!sL'5!{K7x!ur<w!ur1w!ur3x!ur9w!ur1x!u\+w!ur-!s<1!urUyfx!sc'!ur0w!ur%!s,$!u%$!sL'5!zgL|Q1ofz!zg6z!zgC~!zgJz!w9<y!w91y!w93{!w99z!w91{!v{+z!w9-!s<1!w9U|f{!sc'!w90z!w9%!s,$5!s,$!sL&5!z'0!u6$|!u69{!u61|!tx+{!u6-!s<1!u6U}f|!sc'!u60{!u6%!s,$5!s,$!sL&5!yGIp+01AQ1of~!yJ6~!yJBp+01!#p|D!v[%~!v[9}!v[0p+01@!vH+~!v^,!s?5!vaT!u`$!sn$!si'!vg0~!vg%!s,$5!s,$!sL&5!xu-!tr'A!tY'!sv$!tu1!sB4!txXB!w_%!sl,!t{/!s:&Q34!s0+5!s0'!sX,5!xnKEQ1op+01C!xq5!s=,!xtAG!xtE!vZ'C!v>/B!vZ1D!sB/C!vZ[E!sq$!sl-!vZ3C!vZ+C!vZ+C!vZ+C!vZ,!tf'E!tf/D!tf[F!sq$!sl-!tf3D!tf+D!tf+D!tf+D!tf%!x@GI!x@&G!x@9G!x@FK!x@E!v9$G!v9/F!v9[Ip+01H!sl&G!v96G!v9+G!v9+G!v9+G!v9'!tHU!uc$I!sn&H!tH6H!tH+H!tH+H!tH+HO1O5!wYGM!wY&K!wY9K!wYFO!wYE!usRL!tI%!uA%J!us$1Eg01=KS3@!sG$O1Q1E!s{&!s6+g01>bS3Ag01?iS3B!t7A!t,&KO1O8!v$$!so%!#Rw%A;S3!tZ%Q2tp,1KO3Q1<Q1W!ut$@!u@%f0O1g01B?S3DQ1?O1S3EO3O1S3F!sP,+01Nf1O1Q!sB%!vE%i221x!vJ$!#=e&!xL1L!xL+L!xL+L!xL+L!xLKQ!xL&O!xL9O!xLFS!xLA!s>%f0Q!w_%N!w_2O!s6$Q3AQ!wUJN!wU'P!se%!}m%!wP$O!wP0!w%2Q!w%4!v|0!tb/P!tbSO!tb'Q!se%!tb-P!tb?R!tb>!x^2P!x^+P!x^+P!x^+P!x^KU!x^&S!x^9S!x^FW!x^I!vm,R!vmSR!vm'T!tb$!vm/S!vm?U!vm?!tPPS!tP'U!tU$!tP/T!tP?V!tP<!x=2T!x=+T!x=+T!x=+T!x=KY!x=&W!x=9W!x=F[!}uK!v[LU!v['W!v1$!v[/W!v[?Y!v[=!sg+X!sg?Z!sg:!wB2X!wB+X!wB+X!wB+X!wBK]!wB&[!wB9[!wBF_!wBK!ur$Z!ur?]!urI[!ur+[!ur+[!ur+[O1O5g01Ba!#s#B!tA$p+01\fb!#<k&CfS3G!s_/!sK%!yI'+01\O8!sQ%E1S3H!#G~%!sH%!sD$4!sD%F;S3I!s8%!#=L%GRS3J!sV-p!sV,!zW$!to'+01]!z-/!t&$g01H[S3K!s?0!$;E,N!vo8_!#8~?O!#Sk-!uk4^!uk/]!uk$Q!uf+^!uf']!u6&!ua$]!#5{%J!sL-p!sL/!u\1^!uC/!sx$Q!uW1^!uWD`!uWF!{nGb!{n&`!{n9`!{nF!$-mD!w&5`!w&/_!w&2a!w&'`!w&/`!w&2a!se'`!w&8a!vn/a!w&6a!w&Dc!w&H!u/-b!u/'a!u//a!u/2b!u/'a!u/8b!ts/b!u/6b!u/Dd!u/D!y1Gf!y1&d!y19d!y1Fh!y1E!vZ'd!vZ'c!vZ/d!vZ2e!vZ'd!vZ8e!vF/e!vZ6e!vZDg!vZF!tl'e!tl2f!tl'e!tl8f!tX/f!tl6f!tlDh!tlB!xFGj!xF&h!xF9h!xFFl!xFE!v?$g!v?2i!v?'h!v?8i!v'/i!v?6i!v?Dk!v?D!t]-j!t]'i!t]8j!tI/j!t]6j!t]Dl!#K~A!wtEn!wt&l!wt9l!wtE20!wtE!v0'l!v0'k!v08m!ut/m!v06m!v0Do!#O0B!tB3n!t-/n!tB6n!tBC!uw$!#Jy<!wJD22!wJ%20!wJ8!s=&!wJA4!wJE!um020!uY-21!um521!umD3!#MhB!sn$2!t&62!t&D4!#Ie=!voE6!vo&4!vo94!voF8!voE!uA$4!uU65!uUD7!#L<D26!slD8!#IM:!vAF:!vA&8!vA98!vAF<!vAJ8!u?D;!u?:!x:&!$rmA!uE$!#J[&IcS3L!sz$!#J=&K:S3M!#4-$2;p!#Ii$LGS3N!#41%!sB+!$1M+2C!sB5E!sB>!$_g'I!sB5!uq-!sB4!#sB%g01MKS3O!w5&X!s%$[!$]R+f1O2S3P!$]i$!$i@%3QQ2cO2S3R!$c2$f2O2S3Sg01NSS3T!t2&@f4f3O4!vr%S3U!v{+000i234len'!w1$3i242P!s2%4!vV%O_S3V!tz+!$tf'CO2S3W!s6$!wD$O2S3XO!sZ&PoS3Y!wD,!uB-e!uB0ZQ1[Q3QQ2hO2S3[Q!th1!t`%!tZ/RKS3\!wk5!}&%\!w05!s?1!$a:'2bO3!vM%Q2gO2S3]!sK&<!to,Q2g!{:'O2!s$;!|pG?!|p&=!|p9=!|pFA!|pE!{R$=!#A>%!yq'>!#4C$!z03>!{H>>!{H>>!{H>>!{H>>!$ff+!{C13PQ3RQ3SQ!zg+C!zg1^!x}>Q!zT+>Q3WQ!z;&Q!z6%>!z6/3ZQ3[Q!ssB\!v853!s?0!ym9>!ym3!yb+?!ybT!vQ-?!x$9?!x$>?!x$>?!x$>?!x$>?!x$MD!x$1_!x$H?!x$5?!x$6_!x$E?!x$;?!x$;?!x$<@!x$P!~bGC!~b&A!~b9A!~bFE!~bE!w|'A!yS9B!yS>B!yS>B!yS>B!yS>B!ySMG!yS1`!ySHB!yS5B!yS6`!ySEB!yS;B!yS;B!yS<C!ySR!vO-C!wg>C!wg>C!wg>C!wg>C!wgMH!wg1a!wgHC!wg5C!wg6a!wgEC!wg;C!wg;C!wg<D!wgN!~:GG!~:&E!~:9E!~:FI!~:ME!y:>F!y:>F!y:>F!y:>F!y:MK!y:1b!y:HF!y:5F!y:6b!y:EF!y:;F!y:;F!y:<G!y:P!vM-G!wI>G!wI>G!wI>G!wIML!wI1c!wIHG!wI5G!wI6c!wIEG!wI;G!wI;G!wI<H!wIL!}[GK!}[&I!}[9I!}[FM!}[MI!xt>J!xt>J!xt>J!xtMO!xt1d!xtHJ!xt5J!xt6d!xtEJ!xt;J!xt;J!xt<K!xtN!vK-K!w'>K!w'>K!w'MP!w'1e!w'HK!w'5K!w'6e!w'EK!w';K!w';K!w'<L!w'J!|wGO!|w&M!|w9M!|wFQ!|wMM!xV>N!xV>N!xVMS!xV1f!xVHN!xV5N!xV6f!xVEN!xV;N!xV;N!xV<O!xVL!vI-O!ve>O!veMT!ve1g!veHO!ve5O!ve6g!veEO!ve;O!ve;O!ve<P!veH!|;GS!|;&Q!|;9Q!|;FU!|;MQ!x8>R!x8MW!x81h!x8HR!x85R!x86h!x8ER!x8;R!x8;R!x8<S!x8J!vG-S!vGMX!vG1i!vGHS!vG5S!vG6i!vGES!vG;S!vG;S!vG<T!vGF!{WGW!{W&U!{W9U!{WFY!{WMU!wrM[!wr1j!wrHV!wr5V!wr6j!wrEV!wr;V!wr;V!wr<W!wrFg01S_p!$RlA!%9fCg01U;S3k!$>q&2S3l!tp$k!#\o&2S3m!s8%!uW02S3n!s='!%Qe-S3o!s='!#=m,2S3p!s='!v'-2S3q!s='!xU-2S3r!s:$!v=/2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3y!~E&lQ3y!{/G\!{/&Z!{/9Z!{/F^!{/E!t\%EQ3mQ3x!teG`!te&^!te9^!teFb!teE!t\%EQ3nQ3w!teGd!te&b!te9b!teFf!teE!t\%EQ3oQ3v!teGh!te&f!te9f!teFj!teE!t\%EQ3pQ3u!teGl!te&j!te9j!teFn!teE!t\%EQ3qQ3t!teF30!te&n!te9n!teE32!teE!t\%EQ3rQ3s!teG4!te%32!te8!s=&!teA6!teErQ3sg01VL!#63]H!%6y&!s%%:O1S3zO1S3{O1S3|O1S3}g01WcS3~g01XNS40Q3}!sV'}O1S41O1S42O!%[X$LQ1tO1S43!s1$8O1S44O2S45g01XfS46g01YKS47Q1XQ40Q2]Q1\g01YjQ3}Q43g01ZLS48!sE$3O2Q42Q44Q!s7&!sq$9O<g01ZfQ2`O1S4:!%NE%2aO2S4;g01[KS4<!#7#+!%r\/!%ls$4=O2S4>O2S4?Q!%`H%ZQ!s7%@!%^/&1\<S4A!sn,4>!wH%!#<#+S4BQ4<!#8P+!sg%CQ2LQ!sm'Q4A!sF1!sh3Dg01\YS4E!ts$!u:$F!#~F%1MO2S4G!%Pu&a!w%&ZQ1b!sl3H!sK'!sY$Ig01]AS4Jg01]]S4K!t&%f1O3pB0000i252Ha!yc$5S4LQ4IQ4J!si'!t'/!sF$MQ!tl%!vT%NQ!ta+4=!ta+!uq%O!td1P!t#&!tO%4=!tO,!tI'Q!sH'@!tA1R!tA&2vO2S4S!tA,2v!tA+2w!u|3T!t>02v!t>5U!ua0!sh0!sF$VQ4<Q1QQ2Y!%:^&O2S4W!uU&X!un'WO2!xP0!sH&!t^3YQ4<p,1S!se&ZQ29!s]/!sA-[!sa3\!tW'O!tW/]!sU&^!sj']!tW3]!tW8_!st'=!st/`!st&a!sf'`!st3!sH'!z-4c!uP%G!sF&d!sZ%p,1G!si1!sJ+!sg3e!t`&1w!sI$!%Re/R!}Z%fO1S4gO1O2!u'/h!tA&i!t2'h!u'3h!t?8jQ22g01^AS4kO1g01^mS4lQ!s3&_MS4mQ1X!s3%kS4n!s3'`IS4og01`mS4p!s;'aXS4qg01b7S4rQ4rg01bWS4sg01c7S4tQ1Xg01cbS4u!#4w&S4vg01dES4wQ!s<&4O2S4xO4g01dlS4yO7g01eLQ!t6&Q4sO2S4zg01enf0f2Q48Q1}g01f`S4{O2S4|Q1I!s9%g@f0f2O2Q4{O3dg01glQ1XQ1Zf1O3O4S4}i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q45f0i297__arith!s<$9i2:7__sat64!s7$:i2;!s7&5!s7$;i2<!s7&6!s7$<i2=!s7&7!s7$=i2>!s7&8!s7$>i2?!s7&9!s7$?i2@!s7%70!s7$@i2A!s7&1!s7$Ai2B!s7&2!s7$Bi2C!s7&3!s7$Ci2D!s7&!tx%Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H4cstr!s4$HO4O>Q3C!#<V$g01hKS4~!#Mm$g01hhg01iDS50!s9%O2Q3}g01idp,1K!#=,$!#<j$!#=2,O6g01k0S51!#N]%1ZQ1ZO4O4S52O3g01kPS53!sC&52O3O3Q1!%`\&!#:8&g01kmS54Q1;f0O2S55!#5z$55Q2YO2O2S56p+01Lf1f2f1f0O2O2i2I2HxpB012I!s+$2Q1<Q56!$@K-3!$CR1!sQ$11!|W$lWp+036!#?V'+0!$e'$FO5g01mmS57!#QI$36!%zm,!~3$58O2S59Q42Q1Y!s_$O1O5p+02g!%}@:!t[$O5Q1EQ!s~+8Q1wQ3W!#3B0uO1S5:O1S5;O1S5<O1S5=O2S5>!t=$wQ4A!%wK/!};$5?Q4>!#3m%2!s%O1!s%@`!%`K6!s$?S5@!s,%AO2S5B!ufG1!#BN$5C!sh'DO1O2S5EQ42Q5?!si:2XO2S5F!v1-y!ux%!tH%G!tHG!&5F$5H!tG$2S5IQ42p,1S!sb@4g!sU'J!sU$!%h[%!sY=S!sT%K!x+91LQ5:O1O2!u4/L!u4G2Q2!w;+M!tb'N!t4/!#=4$!y5$O!t,/P!t,C!&&l'2S5Q!wM$O!sY@5<!tU%RO2S5S!tQ,59!#;1$5T!tH&U!uOF!%hx+S5VO2S5W!tP$9!tPAD!sW%!y+$Y!tP&!w'/19O1S5ZO2S5[!zTI5CO1S5\!t['O2S5]!uQ-[!vp/^O5!sv;2W!sd'_Q42!tb+!%Ra0O!#`~N3<!#N[%:!#N[8:!#N[E>!#N[C!uE+:Q!#4$$!~+4;Q!}Z:;Q!}O%!}<4;Q!|r;;Q!|]?;Q!|M%!|#4;Q!{X%!{94;Q!zw:;Q!z_%!zI4;Q!z#:;Q!yg%!yN4;Q!y#%!xl1;Q!xWK!sq-<!vi;<!vi;<!vi<<!vi@<!vi;<!vi;<!vi;<!vi;<!vi;<!vi;<!vi8<!viH!|@G@!|@&>!|@9>!|@FB!|@M>!x<;?!x<;?!x<<?!x<@?!x<;?!x<;?!x<;?!x<;?!x<;?!x<;?!x<8?!x<J!so-@!vN;@!vN<@!vN@@!vN;@!vN;@!vN;@!vN;@!vN;@!vN;@!vN8@!vNF!{bGD!{b&B!{b9B!{bFF!{bMB!wy;C!wy<C!wy@C!wy;C!wy;C!wy;C!wy;C!wy;C!wy;C!wy8C!wyH!sm-D!v3<D!v3@D!v3;D!v3;D!v3;D!v3;D!v3;D!v3;D!v38D!v3D!{+GH!{+&F!{+9F!{+FJ!{+MF!w^<G!w^@G!w^;G!w^;G!w^;G!w^;G!w^;G!w^;G!w^8G!w^F!sk-H!uo@H!uo;H!uo;H!uo;H!uo;H!uo;H!uo;H!uo8H!uoB!zMGL!zM&J!zM9J!zMFN!zMMJ!wB@K!wB;K!wB;K!wB;K!wB;K!wB;K!wB;K!wB8K!wBD!si-L!uO;L!uO;L!uO;L!uO;L!uO;L!uO;L!uO8L!uO@!yiGP!yi&N!yi9N!yiFR!yiMN!vz;O!vz;O!vz;O!vz;O!vz;O!vz;O!vz8O!vzB!sg-P!u4;P!u4;P!u4;P!u4;P!u4;P!u48P!u4>!y-GT!y-&R!y-9R!y-FV!y-MR!v_;S!v_;S!v_;S!v_;S!v_;S!v_8S!v_@!se-T!tq;T!tq;T!tq;T!tq;T!tq8T!tq<!xPGX!xP&V!xP9V!xPFZ!xPMV!vD;W!vD;W!vD;W!vD;W!vD8W!vD>!sc-X!tV;X!tV;X!tV;X!tV8X!tV:!wrG!$9Y%3!$9Y83!$9YE3^!wrMZ!v%;[!v%;[!v%;[!v%8[!v%<!sa-\!t;;\!t;;\!t;8\!t;8!w<G!$<0%3!$<083!$<0E3b!w<M^!uf;_!uf;_!uf8_!uf8p+03O!&q&-!uW$!$Dt$!sa+a!#gj,i!#ge$`Q42!#t6,2V!s=%a!t@/!s]'!#i_$b!sX$yO!%]jF3e!w%&c!w%9c!w%Fg!w%McQ!uF%!u51dQ!u&,g01noS5cg01oPS5dg020XS5e!sQ&eg021^S5f!tG$g022bS5gQ1XQ20Q1X!vD$!s0$Q1U!s9'!&[-%!s=%!w['!sL'Y!tO$O1Q22Q1XO!&yk%O3O3g023?S5h!s0$4FS5ig025IS5jO4S5kO3S5lg026MS5mg027US5n!$9K0!s%a42O1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69Q5RQ42g028]S6:g029eQ6:Q5nQ!sL%;g02:mS6<Q58!zV$6=!$6'$6>Q6<Q5A!s;%?O4S6@Q20Q5dQ5mQ6>Q5A!u]$8O1Q6<Q1ZO1O4S6A!sJ%g02<5S6BQ4{g02==S6C!sL'!sT/D!sx-9Q5VQ42Q6=O4S6E!s@-;Q58!z2$!wd-!uU%FO1S6GO1S6HO1S6IO4S6J!sz1Z!sz$:Q6;!tG$x!uF%KO4S6L!sP&6BQ24Q6CQ6I!tk/MQ22Q5dO1O3S6NO3S6OO3S6PO3S6QO3S6RO3S6Sg02=oS6!$RY%3eQ1wQ1UQ5RO2S6U!u-$UQ5Uf:g02?=S6VQ1XQ5U!zz$I!s2%f0O3i2J1z!}$$J!$>q%5UO2g02?[S6W!sW$]Q1MQ2AQ44Q2]!yt%6XO2S6YO2S6Z!sT$@;S6[Q5UQ6Zg02@^S6\Q59Q44O2!$&=&XQ44Q1ZO3S6]O1!tS'9Q1w!t'&!#xO%4O2S6^O2Q6W!s6,_!#3/+g02A?S6`!t-,!$<=$!sN$aQ1!&h3&6_!sB%6_!sB$!$54&g02AfS6b!se/!tg%2!sb$!s4$!sb%[Q6_!s?$!sb-BMS6c!sb+6]!u>&6^!uQ$!sM+C3S6d!sM6_Q59!sM'!s[$!s:$1XQ3~!u0,1wf1!#xw$6eO2S6f!u=$eQ6ZO2S6g!tw%!s<+!wf/!u{%hO2S6iO2S6j!wc$CYS6kQ6fQ6g!s+$jg02DBS6l!s4$fQ48p-0Q6fO2O3Q46!$0J%1\Q1Xf0!$/P&\!s=%g02DhQ1\!$/{%1i2K1y!sJ$K!sP%S6m!tz$e!ye&6eO2Q6ZQ6ig02EFS6n!t-'!s%/]!t:0!s19]!sS&!s~$g02ElS6o!td+FOS6pQ1]!tg&4O2i2L1m!sc$Li2M1n!s1$MQ1!s%$!tk%1MO2Q6YQ6hQ!tf82A!tfE!sJ$!tf+Q!ta'Q6pQ2A!t\,!tW%!tR&!wq$Q49Q6XQ44g02G3Q!$IW$!tF&]Q2!v1;47!t8&2]f0O1!t$&!$Im'9O<OBOBS6qO<O6Q4:Q4;Q4FQ4HQ4LQ4MQ4SQ4TQ4UQ4V!$Da%!yG%r!$Da+6h!|e+6i!$>U16s!$Da/6h!$Da36t!$Da/!sh0!sF$up-0p-0!w670Q4kg02GXS6vg02HDS6w!xN%HmS6xQ1XQ5oO2S6yQ!s?'IVS6z!s1%J?!s-&`!$A3&6{Q!s\%4!s4$|O3!s^%!s<&3|O2S6}g02K>!sa%KgQ!$?O%!sI'8O2S6~O3S70!#=v'LPS71O2S72!u%%Q6v!s~042O2S7!t:+|!tC1}O2S74Q!sv'Q!sq%5!sq&!s/,2Q22Q4k!#?B+Q!$B]'2M<S7!}`$!s+%!$Bi%f2g02MZS77Q1Xf4O2S78O4f1Q!sR/!sX16Q!sS%6O2S79O4f3!sA'O4!sC+5O2S7:O4O4Q!$Cn'2N8S7;!$BY+qQ4r!s%$sQ!s=:4o!s=9t!t^$uQ1XQ1ZO2S7<Q4wQ4xO4Q4yO7Q3DQ4r!tA%\S7=!t&U7<g02O@S7>g02OgS7?Q1XQ2zO2S7@!t4'!shA@!ta0O7O8!te'Q!u{Pg02PJS7A!v?Vxg02PnS7BQ7<!tV'6!tT+!sb?g02QUS7C!u@$!ur$1^O2S7D!w<&58O2S7EO3S7FQ7BQ!sP$g02R8S7G!tJ%!s^'3O2S7HO3Q7@O3!tT'!v&Cg02R[S7I!vF9!x?XQ7>Q7D!tO&S7J!sVB!uq%!uf'2<O2S7KO3S7LQ7>!u|'AO2S7M!xQ+!thX!{,&!$AMp!s%5!sk8:!$92'1O1S7NO1S7O!s:/!s$WS7PO2S7Q!w70!w4BLQ!|x$S?S7R!v3-MO2S7SQ10Q2uO1O3S7T!|^,7!|^D!y>WQ!tX&bS7U!{d-tO2S7V!s4'!'T&%2S7W!{:+g02TES7X!t'7f8O6S7Y!u%z!{A%!th%4O2S7Z!{L+[Q!t_:9O6S7\!t_F!#3~U7ZQ!#3y0S7]!t6C!}CGC!y0-TO2S7^!}>'=!#E_$!|X'!{/%_!s;$7>Q7W!v-+`!tV,!w0]!t\%HQ7MO3S7a!t'+b!sdBaQ4wQ!{F%7SQ1;O3S7c!#8n,!s$/Q4zQ4}pB212!$S@$!$S5$8i2N4__x1pB012Ni2O4__x!#CW$Oi2P4__x3!s4$Pi2Q4__x4!s4$Qi2R4__x5!s4$Ri2S4__x6!s4$Si2T4__p!sz%Ti2U4__p!sz%U!#BW;!#MO,!#>H$dQ1\f6!#MP/Q6]g02TiS7!%:8%!#LC%1wf6Q58O2!#O1'f2O2f7!#Nq/UFS7fQ1EQ7!$^8$wf6!#7,%gQ5A!#ay&1[Q7Pf6!#N;$7gQ2w!#b=+!sB$Q1Qf6f!tc$f9!s>%7df;O2!tZ%f7Q1ZO3Q!tp,[Q1w!s%$T!yn$Q7_O2S7hf7!s{+!#N/$7!#8M%i!#Fx$7i!$i{,:O1S7jO2S7kO!$^d1!s+D12N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$Uf0Q1\!#\I$43O1Q1bO2Q2xf8!#a2'!sC,p,1Kf9f=f>p!&Y-%3>p+03lp+03mp,3HKWO?!y}$9i2V8__sat20!$[T$Vi2W!s8'!$[U$Wi2X!s8'!$[V$Xi2Y!s8'!$[W$Yi2Z!s8'!$[X$Zi2[!s8'!{?%[!$[@&!s-$0i2\1q!s1$\i2]2H!t%%]i2^2H!tG%^i2_2H!te%_i2`2H!$]X$`i2a1H!s1$aO3O6O8Q1cQ4l!&R:$7lQ7l!x/$IQ1>Q7lO1S7mg02U`S7n!#Xb%fQ1PQ1wg02V`S7oQ!#a3$hQ!#a-de!#a-6Q5hO3Q5iQ5jO4S7pQ69O2S7qQ5RO2O1Q42O4g02WdS7rQ7lf0O2S7sO!'-#%g02XFS7tf0O1Q7oQ7pQ6?O2O3O2i2b2bs!}x$bO2eQ!#c[+Q5kQ6@O4eQ5cQ5dQ5lQ6AQ6Rg02YC!sK'!uZ%<Q59p+01T!#Oy&<!$S5'7u!{n&5!u#$v!$gC+5T!#Od17wQ4?Q4BQ4CQ4DQ4NQ4PQ4QQ4R!#Pr<XQ4YQ4ZQ4\Q4^Q4_Q4aQ4cQ4dQ4eQ4iQ4j!#4B%!#L\%!#LT&!#KB%1O2S7x!#K>&!#<YuH!#8A'y!#<N:3O6S7zO7S7{!#9i+y!#7~<!#7v$!#7$$S7|!#6r&!#6`&!xh$}!uP%~!s:&1O2S8!#3>4TS81f0Q!%q{$p+03]O!|R%!$fw$V!s+$W!s+$X!s+$Y!s+$Z!s+$[i2c!}U'!th%ci2d!s8'!$gr$di2e!s8'!sz%ei2f!s8&1!}B%fi2g!s8'!}`%gi2h!s8'!}~%hi2i!s8'!tp%ii2j!s8'!~m%ji2k!s8'!#3G$k!s+$H!zR&7uQ!ywy!yq4!#RA%!yl+!y>C4wQ7K!#F{'!xc9!$vc&<O2f!vV%!wjH!s+$c!s+$d!s+$e!s+$!$n4$g!s+$!$ma$i!s+$j!s+$!vVD!${c$LQ5HO1S82O2!#Z|+!s4$!${]%]Q1M!s7$S83!~I1!#[+/82!#[+2!#[%/!sb0!sC$!~vl!#@@/!#3#3!#Wp/!#X4'7Q1Xf!uJ$4f2!#Wt+O4!#3KC!#QXO!#3294O6S85!#G%GHQ7KO3S86Q7>Q!#Q0E!t@:5O6!t=A!t/&!#N+e!#KI<6O6!s|F]!#WVG!u#'!#H''0!{-$!#Vo,!#G{>!#6{,O!#7%$!#F{$i2l4__p!#Gw$l!yr37fQ1Ef!'fh%f0!#Es$87!#Es+f3Q1[Q87!#Ek2!&0<%88f5!#E]'3!#E]6f3!s{$Q!|x3!#DZ9!#DB%!s+$l!#DH-7!#DH&1[Q7Pp,1SO2Q29!sD,!#8y%1Jp+040p+041O!#8;$!#4?}i2m!#8%&!wT%mi2n!s8'!w`%n!s+$!#8;~!#8;$!#306!#?#,!#>hVH!#P90EO3S89!#>v&8:!{4B9Q4wQ86!~>,!zx@Q!#>i&f0!zI%58O2S8;O2S8<Q1\Q8;Q87!#KP%12Nf0!xr$!#=/$!#9i~B212HO:Q1cQ!#HN-7mQ!#HA2!#F?&!$np&O!'Ek'O4Q!#Fr+Q!#Fm0!#{J%2O3!#o;%!#Fl6A!#Fl0DQ6Q!#r'&Z!}6'Q7o!sR$!sw'S8=Q8=O3!ss4D!ss1EQ6PQ!#|A4VO2S8!$nR$9Q59f6Q!#|<%9!tE$!#zg%f0O!#3a$J!{G~!{GG!zJC7BQ!zz+!zHF!uU$8;Q8;O3!z/~!z/<!#~F%6ZO2Q6[!s1%!#{u%7vQ1\!sC'S8?!#Ug%!s<+iO2S8@O2Q6kQ7vQ8?!s+$@Q6lQ7vQ7v!#{@%7v!#{@A6m!xh%!$%X&9!#zq&Q!#vd/!x_w6rQ6sQ6tQ6u!#54H!#=ePy!#<vR1`O1O3S8A!#5S'BO7S8C!#_pe!#6O,D!#6OF!#_T/!#6QG7}!#=Y%1bO2S8EO2S8F!$&V28O2S8GO2S8HQ1\Q8GQ!#[=1!{h+p+03_O2S8I!t:$!{p~!{p$m!s+$!#<3%O4!#Xc+!#73CqQ5V!#W%'!#6~<=!#6yAE!#6+0JQ6O!#6+-!%3f-dO1!s0,f^!#6/%!sB-!#3_&!#YF'!#6=~!#6=l7HQ7B!#V1+!#6=If0!uT%!yQ%!#C/%5O1!#6A~!#6A2!wB,!#6H&!s8/!$3F0!s?'O2S8J!#EO'!sc+S8K!#6h$!sC4iO2S8L!#6o$8JQ8K!s+$LQ6l!s/$J!#6o%8J!#6oD!y^6!#=~&!tm,!#7+~!#7+~!#7+P7HQ4wQ!#6q,M!#N$-!sz_!#6AX\f0!#6@%N!xv&0Q1\f1!#6#7!#K],+040O!#[t$!#6&~!#6&`!#5a$;O2Q58!#62EI!#62AJ!#620LQ6N!#E85!|c$O!$KQ$Q1yf0!#6/&y!#6$,y!#5y~!#5ym!#M<&!#wg%xO2O3S8PQ7BQ8P!#ENQ1wf0!si$S8QQ8Q!#EX~!#EX@1y!#66+y!#6/3yO2S8!&^z$!sN%S8S!|%&!s<+iO2S8T!#5r%RQ8S!s+$TQ6l!s/$R!#5r&R!#5rEyQ1y!#5d&y!#5]~!#5]w!#D\h!ya,!#DY?P!#5>U!#DC3!z@%U!#df$8U!#5?5Q!#D3~!#D3jZ!#5#EK!#5#AL!#5#0!$P|'p!$^V$W!#T00IO2Q8=O3O1!so4MO4eg02ZXS8V!st%O2O6!s$/g02[9S8W!s]/!$RY%@Q6SO3O4S8XeQ8Xg02\@!sk$!t2'fQ7p!+TN$5d!tt$!s/%!$SB'!$Su&!$T`'!$U''!$Ub&Q6@!$SP+!s$/S8Yf0O4Q!tg+fQ7pQ8YO4S8ZeQ8Zg02]NS8[!v%$<!$]C%i!+VE&MQ1NO3O2S8\Q1VO3Q4!sF$aQ1!&0]%!s\%8\Q1PQ!#zT'i!#zTef!#zTD8]Q69O2O1!tf$O2S8^eQ8^eg02]iQ8]!tY%20Q50!#zR$_1S8_O2S8`Q!%YI$8_Q1MQ69O4Q22Q8!#P=%aO3S8beQ8bQ8[Q1EQ29Q1\!$b:&12!s%~!s%\!$;Bd!s$GS8cO1S8dO2S8e!#g{%!#4&'UO2S8fQ1\Q1UQ!sJ%gO2S8h!sM&2q!vd$!xi&4!yl$iO2S8j!sG'SQ1\!x|,!si%kO2S8l!t81!y7$g!#Ii$m!#IL+g!s[+nO2S8o!y'&pO2S8qO2S8rO2Q8[Q29Q8e!#?|~iQ4jQ7|Q!#{T1`!#{TN!s+$!#vhs!$%9~!#Jr]zQ!#Z8$s!#q$H!#J-$!#C9$!x_%t!#K5'u!$$wH!$$t'f1Q!#YR$v!#J5$!sv%w!$$j4f0Q29!x9~!x99O4Q8[Q8hQ8r!s/$fQ8g!xM~!xM'!#sw21!$W[/!$UX,}!$UD0!#jV%2Q6~O!$UD&!y>'O3S8x!#{U1!$TS65Q78O4f2!s=23Q!$TC$f!$%G'O4S8y!$0:w!$Iw$!$Gk$HQ7WO3S8z!#CI&!#yJ97O6O7S8{!$GN~!wH$TO2!tY+YO7S8|!$Hi~!xf$u!tA-\O7S8}!tA~V!w/B:O6S8~O7S90!tTD`!#3WI<!x_1^O3S91!#HU&!$FXC!#3_,!#}[$P!s+$Q!s+$!+oy$!#}m%!s+$li2o4__p!$F^$o!|}?1!$D9,!'>k$2f5O2S9!#}g,!s6$3f7O2S94Q1EQ93f9O2S95!s3&;O2S96!so$h!sT%7!#<8&Qf5!$KW$98!$CrE!$CfB!#~D/!s+$of0Q2>Q2PQ2ZQ2!+02+!&-s'!$Cs$!+o-%p+03Cp+03Lp+03Pp+03`!$Cc%>!w0$!#<$~!#<$~!#<$~!#g%C>!#_t+O7S99!{yI91Q4wQ!#<G'!#<DT!#~Q$!+kV$9:Q1\Q1Qf1!z+&;Q8d!#QJ0!#<S+7!xz+d!#<T~!#<T5jQ8qQ8[Q2qQ8i!#DO~!#DO0!&<2++03D!#DS~!#DS~!#DS~!#DS%!{QF!$cz%r!#:O'!#hL,!#E&Fv!{Va!tG$2!#Dx$43!{H;q!x_~!x_=!{K&lQ8p!{K$SQ8k!{K~!{K2Z!#8J'p+03L!{L~!{L~!{L~!{LK!#i#02X!$a`&!#82,!{W+!#L{V!$>Q'XO!,%1&Q!#L}:S!xB~!xB>!{/&oQ4J!s/$mQ8n!{/~!{/1!$@$'8!$@$'!s5'!$?c$!#U:~!#U:~!#U:~!#U:%M!zZb8N!zK=!#[a,4!#Q9$!w^~!w^>O4Q1NO4!s$'!#]O-g02`9S9<!#dT%j!#dTeg!#dTD9=Q67O2S9>!#m$$9>Q8d!$II'!#_:&9<Q9=Q68O2S9?!sO&?!sO>FO2S9@!sO&@Q43!sO;GO2S9A!sO&A!sx>HO2S9B!sO&B!sO'4JO!%W6'S9CeQ9Ceg02a=Q9=!#fY%47Q1XO2S9DQ51!%2x%67Q8dO4S9EQ20Q!s@08!s@&F!s@4FQ43O4S9G!s@4G!sZ&H!s@4H!s@&IQ22Q9DO1S9J!#kD,9KO2S9LeQ9LQ1NQ4JeQ4Jeg02bF!xt&k!xtfh!xtDQ9JO2S9MeQ9MQ8[g02cOS9N!#m&%j!tZ&l!tZfi!zPFOQ51g02dWS9PQ1}g02e]S9Q!%D:%5XO3S9RQ24O4S9SO4S9TQ1EQ!t}-!sh$Q!sc$Q9Q!%Fh%1LQ11Q!&@r%9UO3S9V!sk&WO4S9X!skB;Q58Q1LQ5;O1S9YO3S9Z!sf&[O4S9\!#gv$9]!#gl$!z{%8OO!,;7&1UQ5XO2Q7kO2!#`1~!#`1B!#_K,!#^]D!#]FD!#\MD!#[TD!#ZHsCQ!#QY%!$|3$ZO2O3S9^!#ZP{!s+$!#ZH?92Q94Q95Q96Q!#YV+wQ98!tm%!#YT~!#YTLEp+03Np+03Rp+03b!#YT~!#YT~!#YT-EQ1MQ7jO2S9_!$fw+7jO!$fw&7k!wD1S9`!$fo/7j!%Bu39a!$fr/!sh0!sF$b!#Abg!#Z'J!{V3!#Il'!$+Z+!#B'N9!&iK$wQ9;!#4a+!#Z'Bh!#Ax~!#Ax,!$+c1!#>f+!$:O$9O!$ya$9c!|f&!uA'c!uA,O2eg02fcS9dQ9OQ9RO2eQ1}p-0Q53!#8@&SO3g02ghS9e!#8a-4~!sG-S9fO4Q!sl&fO2n010!s#$20101eQ9TeQ8[Q9XQ9]!#8b+5U!td+5TQ9U!#8b~!#8b0!#4:%!$mQH!%G,'Q84!$mGG!s=9!#7UFF!#lA&!#8TA!srG!$TN-!&q$&O3S9g!t24yO8!%EPE!#Ku9JQ85!ss/b!$kLQ!wS+8HQ4@Q88!#40-Q1EQ88f3!y>&ZQ1wf!$as%2!#8d?T!$#7'Q5Tf?p+03bO!$yT$!#7d~B212Hg02hlQ59!{-x9_Q9`Q9aQ!#6Xi!$#1J89!#6E\8vQ1[!$Y&&!#6=8!#~o'dO3S9!vy%!#6?~!#6?42!#6A8>O2S9i!$rO'!#6A$i!#4[+O2e!#5N&V!#6<6WO3Q!#67:WO3S9j!#67+j!#675X!#67$\!#Zb%7!vi$!%q7%9Y!#60~!#604!#X2U!#G\+8D!yJP7~Q8H!yB9!$2F'b!#\2~!#\2~!~$~!~$E!#dH19Y!#AZ`!~;%1wf1!zN,!w~5Q!~2~!~2=!~08;O2S9k!$Tw$!~0+k!u3,!~0-Z!~07[!~0>[O3S9l!~0,l!~06\e!#^7'g02jB!sp/!#ZG$!ss$O2S9mQ9SQ20Q9mQ9W!s/'[Q22Q9m!#V5&S9nO4S9oeQ9oQ5cQ5!si$8_Q!#[2$pQ47O2S9qQ9q!t&$pQ47p-0f!sM,p-0f1g02kKS9r!%}&%51Q1<Q47!$XO+5fp+042!#XHeo!#XHCf1O2!%lx$f!%k;%p1si2q1kn200112K00012112p12qi2r1a!s?&r!s?'K12M!zf$rS9sQ51!uo%Q51!uj%Q69Q5RO4Q42O4S9t!v{$q!sN7>Q5AO4!$zH+S9u!sS=9Q5V!s{+v!sN=;Q58!sN+w!sv@Z!sN+x!xg$qO1S9yO3S9zO3S9{O3S9|O3S9}g02lPS9~!x1&!'G`$Q!%w]$6Xp,3FRf!%mf&XO2S:0!#l{~i!%;hc!%^4+!%Y?$:1Q7>!%f@,!#4R9!~1$!,F3%44!%;}~!%;}0S:!#<v~!vn%!#K}>8!$=H0:3!#=3C!%X8`8z!#\P6RO2O3S:4!wk+!#:%D:4Q4x!#9y%C!t$'WO3S:5!#wQ'!#JqH!v>&!$7#$!yI$6!#8P&Qf1f2O2S:7!#T~&RO2S:8!#8Q':8!%}P%wQ:7!sQ%9O2!#:j5Of0!#[q+!#[]$3S::!t\$!#pD~!#pD$:Q!#7JB3m!#7Jej!#hlD:;!#V_$:<!%QB-O2S:=eQ!s&'5cQ9qQ9sQ9uQ9|Q!#4K'1wQ4[Q5A!w7%1QQ4bQ4[O!'8q,Q5U!&0b'2]!#6~'1S:>p,4FRsd!#4z%:>!#G#~!#G#$!#4w`!#4g$:1!#4gM!u}+!%Ik~!%Ik/6!$Yo$!'0O$!&0''>!&0'$:?O1S:@!s<%!$Z?$!%_|$>!w|%6W!sc+S:A!%`2+Q6`!s|,4O!#Bm+:!#u@%:A!'=|/Q6b!tT-\!tN&2S:B!sa$!s7$!sa%[Q:A!&/m/Q6c!sa,:?!u7'[!&/i,Q6d!sI6:Ap,1S!sJ+4[!s;%Q1XQ!&36%!sU$!us&Q!&2{+>Q5TO!&2p'!uq$C!uq0!sc+!up0C!up&C!up3!t:,!ud/!,tD%:C!ud3!sU,!u@'5T!uc1!sH5:C!&2I-5T!s:&!ua%!'DU%!ua,4`!xU-b!ua%!'Dz&:D!ua1!sc'!ua0D!ua&D!ua4!t:+!ua/D!ua&D!ua4!sU+!xF+b!ua2!sH4:DQ4`!xD,b!s:&1X!#32%!~xF!$JL<!s%'!$TT2!&+o%Q!&'+5z!s+${Q6}O3!&'+'!$Th'!sn174!$UM9{O2!sv4!s@%z!#O+$!s~3!$Uh&!&'m+!$Ug=8!s657Q1Xf7O2O4O!%RU/!&++2:!sc<8!sc&3!tA;9O4f4!%SW-!#e8{4wQ!#d+'S:E!#A4B8~!sxB!$Tb$1Q2T!#Ev$F!t00!&'U\!%vPW9g!%vP2:G!#UgI!$T=$C!uJ-gO2S:!%VG$Q:1O3!&'F'Q!&'A$9g!ut,!#Hl&IO3Q:F!&'FL!s=;!w_E!#itF!$Za$UO2S:J!#EbG:J!x+k!w>L!#F|$!%O`$!w$7WO3Q:J!vp~!vpU5\O2S:!%c;'!$\$9;O6!v^~!v^':H!vS7HO3Q:K!vSO!#o?;!uT:<!%]'G!&%KVDQ!&6F9!w}Xa!#Mh+7W!&#p$:L!#NVNL!~Z&!sl+a!s/'U!sF$I!w4&!#JA$!|F,O!&$5G!#rj3!$,14Si2s4__x7!s4$si2t4__x!s`%t!#bd%B!$,S,!#=FC4OQ1Ef9Q1\f8!#?z0:?!%_?'S:M!%3/&QQ7g!#KY,!#AD&f4!%~h$!#?E+!#A++f9O2S:NQ1\f9!t12!s}+wf8!&$j/>f5O2f:!sw::O2f>!sl4f:!sd,6O2f;!sd-1EQ:Nf@O2!sQ,!%ap0!t%%!tU$AO2S:OQ1wf9!s3&P!#Rr+P!us1!sN$Q1Qf:f8!#Nj-!s$%!t'%!s+P!$1AB!&$W$s!s+$t!#gp$!s+$!%cG5G!$JE'\fF!#D:$!v]%8O2f8f?fF!#K~$!sS'f9f@fGf=f>fDfEfKfLp+04@p+04AOC!za$!#N3$!#U0$;!s+$<!s+$=!s+$!$2&$!&%C$Hi2u2r!%90$ui2v2q!s2%vi2w3H!%ti%wi2x3H!%u0%xi2y3H!%uO%yi2z3H!%un%zi2{2H!tJ%{i2|2r!s>%|i2}2q!s2%}i2~2H!%eU$~i302H!|c$30i312H!|u$31i322H5!s2$2i332H4!s2$!t[%!sn%\!s+$]!s+$^!s+$_!s+$`!s+$a!#Vl@:;!%_r8O2S:QeQ!s&'!#UY+vQ9{Q!#b~2!%^B$!#b~':0Q!#_-~!#_-?!#^q~!#^q=V!#^q$R!#7ANR!#^q'!#^cZ!#^Y'!#^P+VO2S:S!~\,!'Y-$Q!#^F:Q!#^3~!#^3I:<!%W+-O2S:TeQ!s&'!z8,wQ9z!z8+!#^Q$!&-$$!z8+s!z8~!z82!#x%>!#KP9:!y'G89!y'+!%m,R8<!xb&8;!xb%!%ly~!%lyC!#3zA!%M]1O2S:UeQ!s&'!xc,xQ9y!#3u4O!#3u~!#3u~!#3uZ!$H|'!yZG9^!#3_vZO2S:V!#3_+V!#3_~!#3_lZ!yz0WeQ!s&'8V!yz%!%E2-g02m[S:X!su&:;!#w|%9tQ9}O3S:YO3S:ZeQ:ZQ48Q4l!#wq$:[Q:Y!#C/$:[g02naS:\Q1eg02ohQ9JQ22!#}?%8_!t]$2!s3$!&r]%!#j0%]Q22Q8_O1!-sC%!&UB-1!s/1!s5/j!%>}:!sk4!-Rs1q!sWD!sT%m!sHA!s|2!s/%k!t&3!sf:!uB/!tp2!s2%hO1S:^O1S:_O1S:`!s~M!t+::_!si9!uu<!-VR12Q!tS%S:a!siF!so21Q!s\H!&Z6=1Q:^O!tM$bO1S:c!st5!wlE!sp+b!sd7!sf,r!so=!vx-!tRS!w^51Q5MO1S:d!so7O!v?C!w+5!t,/gO!vK$e!t%;!t/I1!t26!sz`!t$/!s%$!us=O!#wj5!s$9Q22g030kO1O5S:fQ5zQ4{!tU$}!s/,24!su$}!su%S:g!s>$>Q8_O1Q7rQ8_Q6?!#iC$!s<2!&%i&!sA6=!s<8I!s<8K!#iH$!s<&!uL/S:hg0320S:iQ1nQ8aQ9KQ2^Q!#{Lak!v`82Q9nO5O7Q!#7y$jdQ:jg033<p,2fxQ1eQ!v`%:gQ:h!tZ&9np+03o!t\`l!t\7S:kQ5h!#}'$Q!,RI&3mQ1pg034G!wB$rO1S:lQ!#90+8!t$%8_Q:]!s/&69!sF-z!sF+5nQ3{!s40|!s40}!s4/41!s40!#:L/5o!s4+6I!s/'?!s/'K!sO-s!s]0t!s40u!s40v!s40w!s40x!s40y!s40!uU05!uU05!uU05!uU05~!s4/60!s40!uq06!uq063!s404!s405!s406O1!#=a+!s$aS:m!~4%5PS:n!#TN$6H!t<%9DQ!$qg'!$qV'!$qE'!$q4'9IQ!$q=138!#4D%8cO1O1S:oO4!sJ4!$';%!sB8:!s=9z!s=9{!s=9|!s=9}!s=84!tX942!s=85o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9!wM95!wM95!wM95!wM95~!s=860!s=9!w{96!w{963!s=94!s=95!s=96!s=%!$yM-!s$c!t2$PQ9R!s/'V!s/'ZQ22Q9P!~E'!#I\%9PQ9P!#I\$!sD%Q!$IG%qQ8_O2S:pQ51!s4%Q9xQ6K!u=%!s=0wQ6I!s=6vQ6=!s=6u!'=;+!sB4tQ6?O4Q22Q:p!#4>/9S:qQ8Y!#LX%48Q50g036VS:rQ4l!%iS$2S:sQ51Q!s9,Q!s[$O4S:t!#L^%sg037_!#;w+4{!#;z%!#=\4:k!#<e%S:uQ!%j_&8Q:tO3dQ4|g038`S:vQ16f0O1Q16f1!+ie%IQ16f2O1f1f0!%n\'54f3f2O2!s/%1!#_g$!%-n%!sI,2f1!sI%!$Jk$!sc%6f3O1f!&Vy%1000S:xQ:w!sB&4O1!t$$!sB&g039>!+BK%3f0n20!$O4&12!s-%0i342b2pB0134i352b1!s2$!&pT$MS:yQ!uM4:xpB1134!s+$5pB1!sO$zf0Q1;Q1oQ1PQ1nO1S:{!%wu&n!#ly&Q54!sK%!uO$Q1;Q:{O2O3d!&j:%af6f5f!v<$Q6VQ:[Q:Y!s+$!#R6&!$O,$0!$>aemO!$>aD|f0O3i361l!v3$6f1Q:\!yG7uO7f0O6ON!'OL-g039bS:}Q:|g03:gQ:qO1S:~!xw%EQ1!+MN%Q!/HC$3;kg03=3Q8ag03>;O2Q:~O2O2Q24O3S;!y0%!'OQ+4!+aj5!tD%?>S;1!$TF%nQ:|Q:qO4!'Q&94!+cC%3!+cC4PQ7o!u2%@B!u2%;2O2O1g03ADS;3Q:|!s_$g03BK!sG&4O3!'Q[%!#qK&!'Q-$!'R\/:}!x6&1!x6fn!x6E;5Q!w<0!vi53!vi8Q!vd+oQ;5!vd@1!vd&o!vd9;5Q!vZ%Q;3Q;5!sy&!vK9!'V#E4!,o6%4!,o684!,o6E4!,o6D!ws23!wse40!wsF6!wsC5!wsA41Q;6!ws@3!v\&1!ws:6!ws/6!sy&!ws3!v:04!v:f1!v:F7Q:~f1!v:51J!#9>$!v@&6!v@B2Q;7!v@@!+mQ%4!+mQ11!v@'7!v@/7!sy&!v@1!{,G!,sL%4!,sL84!,sLE4!,sLD!wk+6!wkf3!wkDQ:~f3!wh86!wh-9!whB5!u&&7!u&f4!yoF8!x}@7!wn&5!wn14!x}'8!x}/8!sP%!x}4!v-47!v--:!v-B6!v-&8!v-f5!v-F9!v-@8!v-&6!v-15!v-'9!v-/9!sP%!v-0!|'G!,y6%4!,y684!,y6E4<f1O2S;:!#85@!w\1!zX$Q!sZ3!wS09!wS&;!wSf8!wSF;!wS@;!vF&9!vF18!wS';!wS/;!sP%!wS2!uR-:!uR&<!uRf9!uRF<!uR@!+U|%4!+U|19!uR'<!uR/<!sP%!uR-!y}G>!t1&<!y}9<!y}F@!#7&C!v}+!%R3%4>!v}f;!#72E!vz>!,y4%4!,y41<!&9Y-4?!tvf<!xuF=!x7/=!te%!x70!u:9!+Rr%4!+R[$S;>!u=+=Q1P!#eQ$;?!sH,O4S;@!&G_+!s{-!sa3!ux+@!uxf=!uxFAQ:l!ux+A!u%%22Q:nO1!u}DA!u}&!/k>1>Q!ur%!/kA&!z_%ef0O1Q;@Q:yQ!#Ql'sQ;?!#Qd&r!#Qd2s!#Qd';?!#Qd/!#64&!/rd$rQ1NQ1O!s2%O2dO3Q;?O3Q6VQ1<Q;?!sQ$!u79!,tt%4!,t]$S;B!u:+@f0!s?,O4i371bpB0137f1Q1sf0O6!s{;B!s{&@!v41?!~8&!s=%O4g03CN!#3,C!+Q8%4!+Q884!+Q8E4!+Q8?f@Q8[!zP1!u{-!t4&!,wt/!#:O&@Q1vO2S;CQ1zO3S;D!tL01JfB!#?N,!,x:5S;EO2f0Q8[Q;DQ;Eg03Ch!wx$C!{o0C!{of@!{oDg03DFQ:m!uK$!{v$1zf<Q1vO!&`y$<Q1zO2S;FO6Q;D!yr&1z!s+$IQ1<f0!u}$!y9%Q;FQ1JfA!ss$f0O6i381ApB2138!vD%f:f1g03EJf1Q23Q23Q4|f0O5O2i392Hr!sn$9!wi$0!$]s$i3:3Hms!sk$!$/N$ai3;4__rc!s:$;!sY$:i3<4Hinv!s4$<!'ky$n211100001012!#\w%!t%$ai3=3Hf!t<%=!sSE>2HR!sR$>!sRC!ys&!sL&0!sL-122000i3?1e!u-$?i3@5Hacc!uQ%@i3A4Hac!uK%Ai3B4Hsok!s4$Bi3C3Hfb!s3$Ci3D3Hv!s3%Di3E5Hpin!sk%Ei3F4Hsc1!s4$Fi3G4Hsc0!s4$G!++?F!,A~%3!,A~83!,A~E3!,A~Aei3H3Q3!#a8$Hi3I2_H!s2$I!vS+0!vy5!xd%J3_H7!sS$Ji3K4Q2!w<%3K!w67!x01L4Q19!tC%L!x^EM3_H6!sS$M!t%EN3_H5!sS$N!t$EO3_H4!sS$O!sSEP3_H!|h%P!tUEQ3_H!uW%Q!sSER3_H!#eO$R!tUES3_H!w/%S!t$Cp!x80!sy7!x8%T3C4!zU%Ti3U3MZm!s3$Ui3V2T!$NN$V!uB%i3W2A!wR%W!y8?!ty%X2A!wQ%X!sRC!us1!sL@!ulR!w<=Y2A!w;%Y!sREZ2A!w:%Z!sR?2!tL'Qi3[3SST!s3$[!t,E\3SPB!sS$\!uTHR!sLH!vHl]3SSS!sS$]!sSE^3RTC!sS$^!vJHPi3_2MP!s2$_!t,E`2M!tY%`!uTHQ!vn~!vn\a3Hsc!sS$a!sS'!}S=b2H!vm%bi3c3HG!#;A$ci3d2MF!s2$d!t@Ee3HAG!sS$e!sSEf3HRD!sS$f!sSEg3HR!tn%g!sSC!sF+!~=?O!sLHP!sLHQ!sLH!xk~!xk1!x>%h3HS!#9=$hi3i3HRZ!s3$i!tzCi3j2H!#3'$j!yL+!#=3;k3HHIpB213ki3l3Hfl!s3$li3m3HFK!s3$mi3n3HKF!s3$ni3o3HIN!t/$oi3p4HOU!#4o$p!tiEq5Hstrm!sU$q!yKEr3H!#5F%r!sSEs3HH!zM%s!sSEt3HP!#:J$t!sSEu2HW!sR$u!sREv2H!#3~$v!sREw3Hsp!sS$w!x~Ex4H17!#<A$xi3y4HSPL!s4$y!w=Ez4HFRM!sT$z!sT?!t8%{4Hp6!z9%{i3|3Hp!so$3|i3}2P!#@<$}i3~4HFR!sM%~i403HAFpB0140i413HDI!s3$1i425regs!si$42i431Y!s1$!&|~$Li442m1!s8$4i454regs!s4$5o").
Qed.

(** * The shared +0x1480 (output still pending after a flush in EXTRA's copy loop): s->last_flush := -1,
    a0 := Z_OK, to the epilogue through +0x29e0. zlib 1.4 (                  , a14.dis +0x147c .. +0x1498): the
    shared code is +0x147c; it stores through a2 = S + 76 (loaded by both of its predecessors) and jumps straight to
    the epilogue (+0x29d0) *)
Lemma exA_retE : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  getr regs 2 = zw SP -> getr regs 12 = zw (S + 76) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x147c)) : word) m s6a_rom) (mkst R pc_epiA M s6a_rom)
    /\ DI m1 M (set_last_flush Y (-1)) /\ AF M /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M)
    /\ getr R 10 = zw 0 /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_F ()) [] "#17op%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1000S1AQ1Ag003nQ1=g005NS1Bp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006_S1Cf3f2f1O<g0086S1D!sY>Q1Cf3O8g009JS1Eg009eS1F!sF$f4f2O3Q!s<$;8S1G!sn,5flush!sL&O5g00<JS1H!sG%!s;%3O2O2g00=_S1I!us%>9S1Jf7g00?:S1KQ!vz$?]S1L!vh/Mg00@;S1Ng00@WS1OQ15Q1MO2dO3!sx$A:S1Pg00B>S1Q!t=$Q!sh&!s%+1!s+$!x-$RO1!s$%S1S!s,%TO2S1UO1S1VO3Q!tk$Q1Jf8Q!ta$!sr-1!tb+WO1S1XO1S1YQ1NQ!tb&Y!tb&Q!t]$KjS1Zp,1S!sh11Q!y2%[!tT'\O1S1]O2S1^O1S1_O3f2Q1EQ!w<'7f5!w<$Q!w7;7O5Q!w2/7!w2%!sj/8f6!sjA8!sj28!vz&F`S1`Q1=!s%$`Q!zL$!xp%G:S1ag00HBS1bp,3RNGg00IVS1cp,2fxf=!v^$;!wR4!w^21!s5-\!v0%dO1S1eO1S1f!s7%g!wz'!x&,hQ1NO3S1if;g00JWS1jO5Q!tJ'1g03FUS1kf0Q1jO5S1lO4!uv$!|JKQ1Cf<f0g03GjS1mf:g02J`S1n!xr%2O<!su$!|ZC0O8S1o!sQ$!wT,0f9!wTA0!wT20O3O2S1p!xC&!z`'1!z`-RO1!v0&q!z?'DmS1rO1O3S1s!s^9M!sY&tO2Q1VO3S1uQ16Q15O1S1vQ1Ig00LGS1wg00LgS1xf0g00MnS1yQ1vQ1qQ!s/&!tU+1!|t&z!t]+{!sJ1Y!s=&|g00NNS1}Q1vO1S1~O3O3O3S20!z6$NnS21O3S22!u,,3f1O2S23Q1Jf?f1O2O3!#5{$i201rpB1120O2!s$,i211MpB0121O2i221R!s3$2O2f0!wR+:f8!wRA;!wR2;!~@%!sW=<!sW2<O3Q!|R7Q1aQ!|H'!zw+AQ1if?!zr$Q!zrX@f0Q1mf>Q!zh3!zC5=O3Q!yj+!y8%uQ1vQ!w:+!w1%C!w=%4!w4'!w/5!w&'!v}/!v;:>!v;2?O3g00ON!uXC!sj+ra!ue/p,2HH!uW&Eg00EKS25p,1K!sK$O2S26Q25!s3$g00FCS27!{\$L!#4%&!s%+!#8#$28O1S29!s2%:O1S2;O2S2<O2O2S2=!va&25Q1rp,1SO2S2>!s5$!#872!#9m-!s++zO1S2?O1S2@!#5#32AO2S2BQ2<O2S2CO2S2D!uM,gS2EQ1rg00PiS2Fp,1pO1O2!tI%Q!s7'g00R1S2GQ1Mg00RNS2H!v]$O!x/$IO2S2JQ!uC'K!uC/g00ShS2L!t#3!s7&Q!sc%M!sc+N!sc2TnS2O!sc3!s7&Q!t_'V4S2P!t_-QO2S2R!sz+S!sz2WQS2T!sz'S2U!s}'T!s}+g00X^S2V!sz&!wE$7O1S2WO2S2XO2S2Y!vo&ZO2S2[!t02Z=S2\!t0,]!t0'!s:&!x=3!y3%^O1S2_!wz%`O1S2aO2S2b!t6&cO2S2d!t62[CS2e!{4$!v=/!s8'Q1Zg00\IS2fg00\iS2gg00C4S2hg00]Ig00^dS2i!vX'!tz$jO1S2kg00`<Q!sA2lO2S2m!vu+n!tX/aYS2o!tX-E!tX$!s8'g00b^S2pQ!tH$d0!t$3qO2S2r!t$+sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!#3d$2=Q2z!#5[LFQ1ifD!#5[]E!#5[$C!#5[EB!#5[HH!#9f-!#5XG!uj&EQ2DQ2y!usMJQ1ifH!us^I!us%G!usFF!usIL!usU!uj%EQ2KQ2x!usMNQ1ifL!us^M!us%K!usFJ!usIP!usU!uj%EQ2NQ2w!usMRQ1ifP!us^Q!us%O!usFN!usIT!usU!uj%EQ2SQ2v!usMVQ1ifT!us^U!us%S!usFR!usIX!usU!uj%EQ2[Q2u!usMZQ1ifX!us^Y!us%W!usFV!usI\!usU!uj%EQ2dQ2t!usM^Q1if\!us^]!us%[!usFZ!usI`!usU!uj%EQ2nQ2s!usMbQ1if`!us^a!us%_!usF^!usId!usUnQ2sg00eIp!#I=c25Q1rQ1C!#A^%Cp,1KO!#\$$f]!t,^AO<Q2E!sw+g00h3!t|j!sO'O2S2{Q25!s6'Q1L!#Rl$2|O2S2}!tD$iK!u;b!tD$g00jaQ!#^+%!uH%S2~!vR$!s9$Q!#LV-2?O1S30O1S31O2S32O2S33O2fb!z%Qffefd!tP$g00l4S34Q1b!#Z}6!#Le1!s//!s%%XO1S35!#Ln/36!s,%7O!#M0238!t2:1Q!sT79!t`=!s/$!t7%!s^5:g00m5!uy>O6S3;!vG1Q2XfffeO;!v2%nFS3<!voNgffg00oWS3=feO1g0111S3>!s2&2IS3?feO1Q2ifeO1O?!}i$IQ2hQ2H!s?%!#OF'3!sB-P!sB%P!sB-!s?%V!s?%!#MF&!#a]$O2!#4\LkQ1ifi!#4\]j!#4\$h!#4\Eg!#4\Hm!#4\S!zu%38Q39Q3:Q!xB7hfg!xB$Q!x=PjfiQ3=fhO1Q3>!s,%?!s,$2ifh!x-4h!x->h!x-;h!x-9!twRkfjQ3=fi!tw%!s,$?!s,$2ifi!tw4i!tw>i!tw;i!tw5!y}MoQ1ifm!y}^n!y}%l!y}Fk!y}Iq!y}U!wXOmflQ3=fk!wX%!s,$?!s,$2ifk!wX4l!wX>l!wX;l!wX5f1!ttQofnQ3=fm!tt%!s,$?!s,$2ifm!tt&g013aS3@Q1bfo!#]0'Q1L!wO$g014dS3Ag015CS3BO1Q2pQ2hQ3=fnO1O2g015bS3C!s:/O7!{H$!sy'!#]&&1MQ3A!s%$B!#7h$D!sr'>!s^%Q!sm&>!sm8O!sm-!s`+?!s`1?!s`-g0174S3E!se&!#[j%!vH&1SQ2i!sS$6!sQ%8?S3F!sQ$!sH$!sD'4!sD%9HS3G!sA2!#vW$1:dS3H!wZNpfo!sh'<g01<9S3I!sL$!v]&!uu&!uB&!sQ'5!z{/!}OMtQ1ifr!}O^s!}O%q!}OFp!}OIv!}OU!xp$q!zZ4!ya'!zP,p!xz/!s5&!y\/r!zK1!z>-q!z>1q!s`6!z>:!s`0?!s`0E!s`&!z97q!z9&Q!z4%r!yq+q!z4&Q3G!s<23!s<$!z&Osfr!sc'<Q!y}-q!y}%!s,$!u%$!sL'!y}2!ut's!vV<r!vV1r!vV3s!vV<!s`0?!s`0E!s`&!vV7r!vV1s!v@+r!vV-!s<1!vVUtfs!sc'!vV0r!vV%!s,$!u%$!sL'5!}SWxQ1ifv!}S^w!}S%u!}SFt!}SIz!}SZu!y7<t!y71t!y73v!y7<u!y71u!y73v!y79u!y71v!xy+u!y7-!s<1!y7Uwfv!sc'!y70u!y7%!s,$!u%$!sL'5!|e7w!ur<v!ur1v!ur3w!ur9v!ur1w!u\+v!ur-!s<1!urUxfw!sc'!ur0v!ur%!s,$!u%$!sL'5!|%U|Q1ifz!|%^{!|%%y!|%Fx!|%I~!|%Zy!xS<x!xS1x!xS3z!xS9y!xS1z!x=+y!xS-!s<1!xSU{fz!sc'!xS0y!xS%!s,$?!s,$!sL&5!{E0!u6${!u69z!u61{!tx+z!u6-!s<1!u6U|f{!sc'!u60z!u6%!s,$?!s,$!sL&5!zaRp+01AQ1if~!zd]p+01!$+,%}!zgF|!zgHp+01C!zjU!wx$}!wx9|!wx1~!wb+}!wx-!s<1!wxT!v&%~!sf'!w{0}!w{%!s,$?!s,$!sL&5!z1-FQ1b!sk$!tV+~!tl,!s?5!toXA!sn$!si'!tr0~!tr%!s,$?!s,$!sL&5!ymTEQ1i!x4$!ypaD!yp$p+01B!ysE!uT$!yvLG!yvU!we'B!wL'!t@%!wh0C!sB/B!wk[D!vZ%!sl,!wn/!s:&Q3>!s0+?!s0'!sX,5!yl+!tf$D!tf/C!tf[E!sq$!sl-!tf3C!tf+C!tf+C!tf+C!tf%!y`PI!y`&G!y`aH!y`+F!y`IE!y`LK!y`U!wY$F!wY/E!wY[H!v;%!sl%F!wY6F!wY+F!wY+F!wY+F!wY'!tHUI!tM$!sn&G!tH6G!tH+G!tH+G!tH+GO1O5!xyPM!xy&K!xyaL!xy+J!xyII!xyLO!xyU!w;RK!u-%!va%I!w;$1Eg01=KS3!zL%O1Q1E!s{&!s6+g01>bS3Kg01?iS3L!t7A!t,&JO1O8!vP$!so%!#[t%A;S3!t%%Q2~p,!s?%<g00B[S3N!v1$@!uE%f0O1g01B?S3OQ1?O1S3PO3O1S3QQ!sP++01Mf1O1Q!sB%!vZ%i231x!v_$!#h>&!yq1K!yq+K!yq+K!yq+K!yqTQ!yq&O!yqaP!yq+N!yqIM!yqLS!yqQ!sN%f0Q!y+%M!y+2N!s6$Q3KQ!xzJM!xz'O!se%!#4Z$!sr%!xu/Q!xI2P!xI4!xD0!tb/O!tbSN!tb'P!se%!tb-O!tb?Q!tb>!y~2O!y~+O!y~+O!y~+O!y~TU!y~&S!y~aT!y~+R!y~IQ!y~LW!y~Y!x5,Q!x5SQ!x5'S!uG$!x5/R!x5?T!x5?!tPPR!tP'T!tU$!tP/S!tP?U!tP<!y]2S!y]+S!y]+S!y]+S!y]TY!y]&W!y]aX!y]+V!y]IU!y]L[!#4]Z!w{LT!w{'V!th+!w{'V!w{?X!w{=!sg+W!sg?Y!sg:!xb2W!xb+W!xb+W!xb+W!xbT]!xb&[!xba\!xb+Z!xbIY!xbL_!xb[!w:$Y!w:?\!w:IZ!w:+Z!w:+Z!w:+ZO1O5g01Ba!$&kB!tA$!w3$fb!#B@&CfS3R!s_/!sK%!w7'+01[O8!sQ%E1S3S!#P;%!sH%!sD$4!sD%F;S3T!s8%!#By%GRS3U!sV-p!sV,!{w$!to'+01\!{N/!t&$g01H[S3V!s?0!$Vp,X!vo8^!#=-?!s$'!sx$!uk4]!uk/\!uk$Q!uf+]!uf'\!u6&!ua$\!#8c%U!sL-p!sL/!u\1]!uC/!sx$Q!uW1]!uWD_!uWF!}6Pb!}6&`!}6aa!}6+_!}6I^!}6L!$A;T!xJ5_!xJ/^!xJ2`!xJ'_!xJ/_!xJ2`!se'_!xJ8`!x6/`!xJ6`!xJDb!xJH!u/-a!u/'`!u//`!u/2a!u/'`!u/8a!ts/a!u/6a!u/Dc!u/D!zQPf!zQ&d!zQae!zQ+c!zQIb!zQLh!zQU!wz'c!wz'b!wz/c!wz2d!wz'c!wz8d!wf/d!wz6d!wzDf!wzF!tl'd!tl2e!tl'd!tl8e!tX/e!tl6e!tlDg!tlB!yfPj!yf&h!yfai!yf+g!yfIf!yfLl!yfU!w_$f!w_2h!w_'g!w_8h!wK/h!w_6h!w_Dj!w_D!t]-i!t]'h!t]8i!tI/i!t]6i!t]Dk!#T6A!y<Nn!y<&l!y<am!y<+k!y<Ij!y<K20!y<U!wP'k!wP'j!wP8l!w</l!wP6l!wPDn!#X`B!tB3m!t-/m!tB6m!tBDo!#S1?!xjM22!xj%20!xj`21!xj+o!xjIn!xjL4!xjU!w51o!vy-20!w5520!w5C22!#W@B!sn$1!t&61!t&D3!#Qu=!x7N6!x7&4!x7a5!x7'23!x7H22!x7L8!x7U!va$3!vu64!vuD6!#UlD25!slD7!#Q]:!waO:!wa&8!waa9!wa+7!waI6!waL<!waZ7!v_D:!v_:!wE%!%9pB!um$!#T3&IcS3W!sz$!#Sm&K:S3X!#86$2:p!#SA$LGS3Y!#89%!sB+!$H5+2I!sB5L!sB>!%+m'Q!sB5!uq-!sB4!$-1%g01MKS3Z!sG%2h!s%$5!%&U+f1O2S3[!%&l$f2!s5%\Q2mO2S3]Q2EQ1rf2O2S3^g01NSS3_!t2&?f4f3O4!vr%S3`!v{+000i244len'!w1$4i252P!s2%5!vV%O_S3a!tz+!%EE'CO2S3b!s6$!wD$O2S3!#HT$g01PoS3d!wD,!uB-o!uB0eQ25Q3\Q2rO2S3fQ!th1!t`%!tZ/RKS3g!wk5!~J%g!w05!s?1!%-='2lO3!vM%Q2qO2S3h!sK&;!to,Q2q!{J'!{D/!s$1!~8P?!~8&=!~8a>!~8+<!~8I;!~8LA!~8U!|r$<!#H-%!{9'=!#7'$!|h3=!|h>=!|h>=!|h>=!|h>=!%5-+!|c13[Q3]Q3^Q!|/+B!|/1i!zE>Q!{t+=Q3bQ!{[&Q!{V%=!{V/3eQ3fQ!ssBg!v853!s?0!{59=!{53!{&+>!{&T!vQ->!x$9>!x$>>!x$>>!x$>>!x$>>!x$MC!x$1j!x$H>!x$5>!x$6j!x$E>!x$;>!x$;>!x$<?!x$P!#4&OC!#4&%A!#4&`B!#4&'@!#4&H?!#4&KE!#4&T!yD'@!zs9A!zs>A!zs>A!zs>A!zs>A!zsMF!zs1k!zsHA!zs5A!zs6k!zsEA!zs;A!zs;A!zs<B!zsR!vO-B!wg>B!wg>B!wg>B!wg>B!wgMG!wg1l!wgHB!wg5B!wg6l!wgEB!wg;B!wg;B!wg<C!wgN!#3ZOG!#3Z%E!#3Z`F!#3Z'D!#3ZHC!#3ZKI!#3Z\D!zZ>E!zZ>E!zZ>E!zZ>E!zZMJ!zZ1m!zZHE!zZ5E!zZ6m!zZEE!zZ;E!zZ;E!zZ<F!zZP!vM-F!wI>F!wI>F!wI>F!wIMK!wI1n!wIHF!wI5F!wI6n!wIEF!wI;F!wI;F!wI<G!wIL!~{PK!~{&I!~{aJ!~{+H!~{IG!~{LM!~{]H!z<>I!z<>I!z<>I!z<MN!z<1o!z<HI!z<5I!z<6o!z<EI!z<;I!z<;I!z<<J!z<N!vK-J!w'>J!w'>J!w'MO!w'1p!w'HJ!w'5J!w'6p!w'EJ!w';J!w';J!w'<K!w'J!~?PO!~?&M!~?aN!~?+L!~?IK!~?LQ!~?]L!yv>M!yv>M!yvMR!yv1q!yvHM!yv5M!yv6q!yvEM!yv;M!yv;M!yv<N!yvL!vI-N!ve>N!veMS!ve1r!veHN!ve5N!ve6r!veEN!ve;N!ve;N!ve<O!veH!}[PS!}[&Q!}[aR!}[+P!}[IO!}[LU!}[]P!yX>Q!yXMV!yX1s!yXHQ!yX5Q!yX6s!yXEQ!yX;Q!yX;Q!yX<R!yXJ!vG-R!vGMW!vG1t!vGHR!vG5R!vG6t!vGER!vG;R!vG;R!vG<S!vGF!|wPW!|w&U!|waV!|w+T!|wIS!|wLY!|w]T!y:MZ!y:1u!y:HU!y:5U!y:6u!y:EU!y:;U!y:;U!y:<V!y:Fg01S_!xQC!%]tCg01U;S3v!$Qy&2S3w!tp$v!#c_&2S3x!s8%!uW02S3y!s='L!s=0z!s='!#@U,2S3{!s='!v'-2S3|!s='!xU-2S3}!s:$!v=/2S3~O2S40O2S41O2S42O2S43O2S44O2S4!$rk&wQ4!$WFO2\!|O&Z!|Oa[!|O+Y!|OIX!|OL^!|OU!u|%EQ3xQ44!v,P`!v,&^!v,a_!v,+]!v,I\!v,Lb!v,U!u|%EQ3yQ4!$/;Pd!v,&b!v,ac!v,+a!v,I`!v,Lf!v,U!u|%EQ3zQ4!#9dPh!v,&f!v,ag!v,+e!v,Id!v,Lj!v,U!u|%EQ3{Q41!v,Pl!v,&j!v,ak!v,+i!v,Ih!v,Ln!v,U!u|%EQ3|Q40!v,O30!v,&n!v,ao!v,+m!v,Il!v,K32!v,U!u|%EQ3}Q3~!v,P4!v,%32!v,`33!v,'31!v,H30!v,L6!v,U}Q3~g01VL!#?c]H!%b'&!s%%DO1S46O1S47O1S48O1S49g01WcS4:g01XNS4;Q49!sV&49O1S4<O1S4=!&;^%LQ1WO1S4>!s1$!sg$?O2S4@g01XfS4Ag01YKS4BQ2hQ4;Q2fQ2Eg01YjS4CQ49Q4>g01ZLS4D!sH$>O2S4EQ4=Q4?Q!s:&!sw$FO<g01ZfQ2jO1S4G!%|1%2kO2S4Hg01[KS4!#e#,!&FA/3O1O1S4JO2S4KO2S4LQ!&@V%rQ!s7%M!&>;&1\<S4!#W3,4K!wV%!#E]+S4OQ4!#c~,!sg%PQ2UQ!sm'Q4N!sF1!sh3Qg01\YS4RQ1MQ2;O2S4S!$9T%1MO2S4T!uV';!w/&!&?7$!sl1U!&#-&!sY$Vg01]AS4Wg01]]S4X!t&%f1O3pB0000i262Ha!yi$6S4YQ4VQ4W!t6'!t'/!sF$ZQ!tl%!vT%[Q!ta+4J!ta+!uq%\!td1]!t#&!tO%4J!tO,!tI'^!sH'M!tA1_!tA&31O2S4`!tA,3!&Be&rQ3!vj4a!t>031!t>5b!ua0!sh0!sF$cQ4IQ1QQ2b!%dT&O2S4d!uU&e!un'dO2!xP0!sH&!t^3fQ4Ip,1S!se&gQ2>!s]/!sA-h!sa3i!tW'Y!tW/j!sU&k!sj'j!tW3j!tW8l!st'B!st/m!st&n!sf'm!st3!sH'o!sw3p!uP%G!sF&q!sZ%p,1G!si1!sJ+!sg3r!t`&1Z!sI$!&$Q/R!}Z%sO1S4tO1S4uO2!u-/v!tD&w!t5'v!u-3v!tB8xQ1}g01^AS4yO1g01^mS4zQ!s3&_MS4{Q2h!s3%kS4|!s3'`IS4}g01`mS4~!s;'aXS50g01b7S51Q51g01bWS52g01c7S53Q2hg01cbS54!#4}'55g01dES56Q!s<&?O2S57O4g01dlS58O7g01eLQ!t6&Q52O2S59g01enf0f2Q4DQ1wg01f`S5:O2S5;Q1I!s9%g@f0f2O2Q5:O3dg01glQ2hQ1rf1O3O4S5<i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9Q4@f0i2:7__arith!s<$:i2;7__sat13!s7$;i2<!s7&4!s7$<i2=!s7&5!s7$=i2>!s7&6!s7$>i2?!s7&7!s7$?i2@!s7&8!s7$@i2A!s7&9!s7$Ai2B!s7%20!s7$Bi2C!s7&1!s7$Ci2D!s7&2!s7$Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I4cstr!s4$IO4O>Q3!#<_%g01hKS5=!#WN$g01hhS5>g01iDS5?!s<%O2S5@Q49g01idp,1K!#=<$!#<y$!#=A,O6S5Ag01k0S5B!#XG%1rQ1rO4S5CO4S5DO3g01kPS5!#Xg&5DO3O3Q1<Q1EQ25!#:G'g01kmS5FQ1;f0O2S5G!#61$5GQ2bO!yg$Hp+01Lf1f2f1f0O2O2i2J2HxpB012J!s+$!t#$5H!$Sh-3!$X71!sQ$!$Sh&f!&]Y:p+035O5!#X8$mmS5I!#[?$36Q1ZQ3!&5g1XO1S5J!~_$5KO1S5LO2S5MQ4=Q1ZQ4N!&Vn/!|M%N!~K$!&4t6!s%A1!s%?2:!&5L6!s$?S5O!s,%PO2S5Q!uh$Q!ucA1!#Ai$5RO1S5!&pk$5TO1O2S5UQ4=Q5N!sl:2aO2S5V!v4-^!#5j$5WQ!tN%X!tNF!&`F%5Y!s,%ZO2S5[Q4=p,1S!se@4t!ui$2S5\!sU$!&=e%!sY=S!sT%]!x591LQ!xa$2!x7%!u7%^!v_G2Q1z!wD'_!tb'`!t4/!#<R$!y>$a!t,/b!t,C!&bQ'2S5c!wS$a!sY@5K!sT'd!tN41LQ4!&`R$5e!tS/f!uZF!&>5,2S5g!tX$e!tXAT!sT'h!tX&!w0/19!sB%i!z_I!zZ%j!tR/k!uV,5i!uE/lO5!sv;2`!sd'mQ4!$S`+!%{w0!s$,!#OIO;!#OI%9!#OI`:!#OI'8!#OIH7!#OIK=!#OIS!ve+8Q!#5S$!#3W39Q!#3&99Q!~w%!~a49Q!~<;9Q!~#?9Q!}o%!}I49Q!|z%!|[49Q!|A:9Q!|+%!{`49Q!{A:9Q!{+%!zn49Q!zG%!z419Q!ywK!sq-:!vi;:!vi;:!vi<:!vi@:!vi;:!vi;:!vi;:!vi;:!vi;:!vi;:!vi8:!viH!}`P!$cJ%3!$cJ`3!$cJ'3!$cJH3!$cJK3A!}`]<!y\;=!y\;=!y\<=!y\@=!y\;=!y\;=!y\;=!y\;=!y\;=!y\;=!y\8=!y\J!so->!vN;>!vN<>!vN@>!vN;>!vN;>!vN;>!vN;>!vN;>!vN;>!vN8>!vNF!}&P!$`J%3!$`J`3!$`J'3!$`JH3!$`JK3E!}&]@!yA;A!yA<A!yA@A!yA;A!yA;A!yA;A!yA;A!yA;A!yA;A!yA8A!yAFg01noS5ng01oPS5og020XS5p!si&Bg021^S5qp+03Dg022bS5rQ2hQ1yQ2!%9s$!s0$Q1U!s9'!&`:&!s=$!#E0+}Q2hO1!'3[$O3S5sg023?S5tO3S5ug024FS5vg025IS5wO4S5xO3S5yg026MS5zg027US5{!#he0!s%a4=O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FQ2aQ4=g028]S6Gg029eQ6GQ5{Q!sL%Hg02:mS6IQ1]O1O2S6J!#e?$6KQ6IQ5P!s;%LO4S6MQ1yQ5oQ5zQ6KQ5P!u]$BO1Q6IQ1rO1O4S6N!sJ%g02<5Q5:g02==!sF'!sN/OQ1}Q5oO1O3S6PO3S6Qg02=o!y0'Q1ZQ1U!#Px$6R!|s%Q5Xf1g02?=S6SQ2hQ5X!y2$I!s2%f0O3i2K1z!}a$K!#k{%5XO2g02?[S6T!sW$7Q1MQ2GQ4?Q2f!wj%6UO2S6VO2S6W!sT$@;Q5XQ6Wg02@^S6XQ1^Q4?O2!#W5%2hQ4?Q1rO3S6YO1!s9&1^Q1Z!t$&!#Rr%?O2S6ZO2Q6T!s6,[!#3u+g02A?S6\!t-+!#iD%!sN$]Q1!&j~&6[!sB%6[!sB$!#b8&g02AfS6^!se/!tg%2!sb$!s4$!sb%5Q6[!s?$!sb-BMS6_!sb+6Y!u>&6Z!uQ$!sM+C3S6`!sM6[Q1^!sM'Q6Z!s:&2hQ4:!u0,1Zf1!#N^$6!x9$b!u=$aQ6WO2S6c!tw%!s<+!wc/!u{%dO2S6eO2S6f!w`$CYS6gQ6bQ6c!s+$fg02DB!s1$bQ4Dp-0Q6bO2O3Q4A!#]?%2EQ2hf!#kJ$3!s4%Q2hg02DhS6hQ2E!#\s%1i2L1y!sM$L!sS%S6i!tz$a!yb&6aO2Q6WQ6eg02EFS6j!t1'!s%/7!t=0!s197!sS&!s~$g02ElS6k!tg+FOS6lQ27!tg&4O2i2M1m!sc$Mi2N1n!s1$NQ1MQ1M!tk&1MO2Q6VQ6dQ!tf9G!tfFG!tf/Q!ta'Q6lQ2G!t\,!tW%!tR&!wq$Q4FQ6UQ4?g02G3S6mQ4B!tI-f!s%$!tA84B!t;&2ff0O!#<W&3S6nQ!#vz%FO<OBOBO<O6Q4GQ4HQ4SQ4UQ4YQ4ZQ4`Q4aQ4bQ4c!#qk%6dO2!#qh+!s4$!|e%6e!#kY0!#qe/6d!#qe2!#qb/!sb0126p-0!w#31yQ4yg02GXS6og02HDS6!'6Z$2HmS6q!vv$9O2S6rQ!s?$Q!s:&8O2S6s!s:17O2S6tg02K>!si%KgQ!#kx%!sI&3BO2S6uO3S6v!#;<$g02LPS6wO2S6x!t]%Q6o!s~1<O2S6yQ!tg'IVS6z!s1%J?!u;$!#B;&S6{Q6sO3!se16O2S6|Q!t@'Q!t;%}!t;'!s/+xQ1}Q4y!#=$+Q!#oP'2M<S6~!sz$!s+4!#oh%f5g02MZS70Q2hf5O2S71O4f5!sF'O4f2Q!sC%4O2S72O4f1!si&!s=%3O2S73!sX/O4Q!#pa'2N8S74!#oL+0Q51!s%$2Q!s=:4}!s=853Q2h!#p[%1rO2S75Q56Q57O4Q58O7Q3OQ51!tA%\S76!t&U75g02O@S77g02OgS78!t@$JO2S79!t4'!shA9!ta0O7O8!te'Q!u{Pg02PJS7:!v?V7g02PnS7;Q75!tV'6!tT+!sb?g02QUS7<!u@$!ur$1WO2S7=!w<']O2S7>O3S7?Q7;Q!sP$g02R8S7@!tJ%!s^'!y&$AO3Q79O3!tT'!v&Cg02R[S7B!vF9!x?XQ77Q7=!tO&S7C!sVB!uq%!uf'2AO2S7DO3S7EQ77!s<&5PO2S7F!xQ+!thX!vo&!#o-o!s%6!sk8!#oU/S7GO1S7H!s:/!s$WS7IO2S7J!w70!w4BEQ!|x$S?S7K!v3-MO2S7LQ10Q30O1O3S7M!|^,7!|^D!y>WJ!tX&bS7N!{d-4O2S7O!s4'!'de%2S7P!{:+g02TES7Q!t'7f7O6S7R!u%E!zRG<!v?-TO2S7S!zM'LO2O3!yg,!x>%T!s;$77Q7P!{c+U!tV,!|Z]!t\%AQ7FO3S7V!t'+W!sdBVQ56Q!xU%7LQ1;O3S7X!#5},!s$'Q59Q5<pB212!#~n$!#~c$9i2O4__x1pB012Oi2P4__x!#@N$Pi2Q4__x3!s4$Qi2R4__x4!s4$Ri2S4__x5!s4$Si2T4__p!sl%T!#?>5!#J#,!#;R$YQ2Ef5!#J$/Q6Yg02TiS7Z!s7&!#KZ%Zf5Q1]O2!#Ka'f2O2f6!#KI/UFS7[Q1EQ7Y!t5$Zf5!#3n%\Q5PO!#^_%25Q7If5!#Jk$7\Q3!#[U'!sB&Q1Qf5f4O2O2f8!'RV'1ZQ1T!y$$Q7!y;$]!u;%^!#JB/5!#4q%_!#C3$7_!$;=,:O1S7`O2S7aO!$/{1!s+812O!s+$P!s+$Q!s+$R!s+$S!s+$Tf0Q33f8!$%B-Kf9f=f>fcp+02\p,3HKWO;!xU$:i2U8!$+\%!xm%Ui2V!s8'!xy%Vi2W!s8'!$+_$Wi2X!s8&8!$+`$Xi2Y!s8'!$+a$Yi2Z!s8'!$+b$Z!$'n&!s-$0i2[1q!s1$[i2\2H!$+v$\i2]2H!sW%]i2^2H!su%^i2_2H!t;%_i2`1H!s1$`O3O6O8Q1`Q4z!&Dy$7bQ7bQ1!'gI$>Q7bO1S7cg02U`S7d!#T1%CQ1PQ1Zg02V`S7eQ!#ZD$EQ5uQ5vQ5wO4S7fQ6FO2Q2aO2O1Q4=O4g02WdS7gQ7bf0O2S7hO!'$c%g02XFS7if0O1Q7eQ7fQ6LO2O3O2i2a2bs!{g$aO2eQ!#[g+Q5xQ6MO4eQ5nQ5oQ5yQ6NQ6Pg02YC!sK'p,1SQ2AQ1^fq!#J@&LQ4OQ4PQ4QQ4[Q4]Q4^Q4_!#JX<eQ4fQ4gQ!$:X%!$$^%7j!za'^O2S7k!$7M+5W!$7E17lQ4kQ4lQ4nQ4pQ4qQ4rQ4wQ4x!~1&!#G7%!#G/&!#F#%1O2S7m!#Eq&!#97o!#5s$A!#5e'nQ!#8b93O6S7oO7S7p!#75+n!#5N<!#5F$!#4^$S7q!uV'!#4R&!xe$r!uP%s!s:&1!#MT/!}V%TS7tf0Q2C!}?$!#p6$!t/$:i2b!{~&!$7K%bi2c!s8'!|&%ci2d!s8'!$5S$di2e!s8'!$5T$ei2f!s8'!u7%fi2g!s8'!uC%gi2h!s8'!}p%hi2i!s8&!$7R%ii2j!s8'!|y%ji2k!s8'!}?%ki2l!s8'!u&%li2m!s8'!u&%mi2n!s8'!u&%ni2o!s8'!u&%oi2p!s8'!u&%!$:{$I!{?f7jQ!zd=!z^4!#MP%!zY+!z'C56Q7D!#BC&!yP:!$Iw&AO2f!vz%:!s+$b!s+$c!s+$d!s+$e!s+$!$>%$g!s+$!$=V$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!vV>R!#9Q%5YO1S7u!#V,-!s4$!tt&7Q1M!s7$S7v!#V8=7u!#V8?!sb0!sC$!w}op-0!#3f:!#3\D!#LDO7o!#DCGAQ!#Kd$wQ77Q!#KYE!#4B94O6S7x!t@B!t2%!#HX7!s_G!#D$'0!xx$!#O{-!#5PEi2q4__p!#Cv$q!wN,7[Q1Ef1!#B$%0!#B$%y!#B$+f!#Ax$y!#Ax+!sQ%1!sQ&z!yI3!#6,%!s+$qf0!#BL$p,1SO2Q!%]K$fg!#>q%!|]%U!s+$V!s+$W!s+$X!s+$Y!s+$Zi2r!#?]&!#4Y$ri2s!s8'!sn%si2t!s8'!#4Y$ti2u!s8'!#4Y$ui2v!s8'!vD%vi2w!s8'!vP%wi2x!s8'!#6]$xi2y!s8&9!~a%yi2z!s8'!#6]$zi2{!s8'!#6]${i2|!s8'!u&%|!s+$!#5m~!#5m$!|hB!#=/VA!#K|0>O3S7{!#=='|!sdB{Q56Q7w!|g,!zj@!#=0'f0!zM%!#Y#$}O2S7~Q2EQ7}Q7y!#G~%12Of0!yo$!wN%!#7C~B212IO:Q1`Q!#Ee-7cQ!#EX2!#D[&!$=@&O!'=Q'O4Q!#E6+Q!#E10!#sq%2O3!#gy%!#E06N!#E00!#tC'!#jq&rO2S8!#Mb&7e!sZ$!t#'S81Q81O3!s{4OO4eg02ZXS82!t$%O2O6O6O6g02[9S83!sU/!#vQ$6MQ6QO3S84O4eQ!sH/!#{b$Q!#{]_Q4z!s-$e!#{f'85Q5tO3S86!#IC&Q84O4g02\@!u&$!uI'CQ7fO3!tt'O!s/'N!u-,!#wn'!t#%7f0O4!u8,CQ7fQ87!uL0C!#Jj'!tM/7!tM$]NS88!$'%%!$&~$FQ1tO2S89Q!+<^$E!sD3|O2S8:Q1_O3S8;Q4WO2p+03>Q88Q!s6$p!$7Z$NO4!$,S%!sf$89Q1PQ!#LG'F!#LG-8<Q6FO2O1!t?/8:!sW&8<Q6J!sD&4WO2O2S8=eQ8=eg02]iS8>Q8<!tk&yQ5?!#Lk$_1S8?O2S8@Q!$S&$8?Q1MQ6FO4Q1yQ!s=0YQ6JO4Q1}Q8@!vy%S8AO3eQ8>!t}+!vZ,!s6&AO3Q88!~L$>Q2E!y=%!#`\R!s%~!s%0!#`ld!s$GS8BO1S8CO2S8D!$2'%!#Vt'UO2S8EQ2EQ1UQ!sJ%FO2S8G!sM'{!vd$!|h&4>O2S8HO2S8I!sG']Q!%]Q-!si%JO2S8K!y-$S8LO2S8MO2Q88Q2>Q8D!#:M~wQ4xQ7qQ!#Ml1>!#Ml&!s+$!#H8~!#H85!#FiqQ!#FfX!#FOY!#DT32:O1O3S8N!#=C&8OO7S8P!#ELIAQ!$dh'!yB%Q!sn+R!#EJH!#Sq'!#E6$7y!+3M$8SO2S8TQ2Ef!zE'U!#Dn4f0!#D\%!y+~!y+5O4Q88Q8GQ8M!s/$EQ8F!y@~!y@'!s%+Q!#}<6!#{],!#|f0!#??&2S8VQ6u!#{&'!#zm+S8W!z9+!#yh-2O2S8X!#y}'!#zn03Q!#z_%!sX&2!#z80O4S8Y!#[Jw!#ob$!#mV$AQ7PO3S8Z!#TS&7RO7S8[!#n|w!#\k$!#zK$RO2!tA+!#OT88O6S8\O7S8]!t\~!t\$1z!t\D9O6S8^O7S8_!t\~O!tTB:O6S8`O7S8a!tTDU!#40I5!x}1SO3S8b!#RT'!#oVB!#48,P!s+$Q!s+$!+M=$S!#4P%B012qi2}4__p!#od$}i2~4__p!#od$~!}S@!#ma,!&Q@$2f5O2S8cQ1EQ7Yf7O2S8d!s3&9O2S8e!s3&;O2S8fQ7^!#=u&Qf5!#tE$8g!#mKf!#T+$!s+$}!s+$~f0Q2CQ2ZQ2cQ33!%'7,!%%f%!$K\%K!$m]&2ap+02jp+02np+03>!#m}%>!v|$!#=5~!#=5~!#=5~!#=5@AQ77Q!#<z'O7S8h!{mI8bQ56Q!#<l'!#<iVf0!+FU&8iQ2EQ1Qf1!z+&jQ8C!#Z]6f0Q26!$sY'B!#<n~!#<n5IQ8LQ88Q2{Q8H!#E\~!#E\0}!$vJ'+02b!#E`~!#E`~!#E`~!#E`GA!$1a+2|O2S8k!#[E+!#ERN5!{Yb|!#c5$Ef1Q4>!{K;{!xb~!xb=!{N&KQ4W!{N$]Q8J!{N~!{N2c!#8M'p+02j!{O~!{O~!{O~!{OK!#dC&!{R&aO2S8l!$2T$!#88,!{Z+!#MNY!#k^$aO2!#7k%Q!#ME:]!xE~!xE>O4!#]D%!#]H'!+Z1'2`9S8m!#[K%G!#]J/nQ6DO2S8o!#tp$8oQ8C!$0o&!#XD'8mQ8nQ6EO2S8p!sO&p!sO=3AQ6EO1S8qO2S8r!sW&r!~\$!sW;8qO1S8sO2S8t!sW&t!t0'!#^m$!#<#$ueQ8ueg02a=S8vQ8n!#^l%4BQ2hO2S8wQ5B!$On%6DQ8CO4S8xQ1yQ!s@0E!s@&y!s@38qQ4>O4S8z!s@4s!sZ&{Q1}Q8wO1S8|!#dJ+}O2eQ8v!w'+!#c+-}O2Q1NQ4WeQ4Weg02bFS8~!sQ&H!wV-Q8|!sm$!sB,!sm/|O2Q88g02cOS90!#dF%G!sQ&I!xE/91Q5Bg02dWS92Q1wg02e]S93Q!$`&$5ZO3S94Q21O4S95O4S96Q1EQ!s{-!sh$Q!sc$Q93!$_a%1LQ11Q!%1j%97O3S98!sk&9O4S9:!skBHQ1]Q4uO3S9;!s^&<O4S9=!s^?;Q5:O4S9>O4S9?!#^b$9@O2S9A!#^b%!$S2$R!$8L+UQ5ZO2Q7aO2!#V4~!#V4B!#UK,!#TXD!#SYD!#RED!#Q1D!#O}s<!u_$bQ8lO3S9B!#O}u!#Ou$!#OmD8cQ8dQ8eQ!#O7/ZQ8g!$8y$!#O5~!#O5Lcp+02lp+030p+03@!#O5~!#O5~!#O5-RQ1MQ7`O2S9C!$/;,`!$/;'7a!$:V19D!$/30`!%Q+39E!$/60a!$/60S9F!#?Yg!#OdJ!{N+!$K2%Z!$Ju'X!#GDV8i!#4Y%8j!#4Y+!#OdBF!#?0~!#?0$i30!$8V&!u3$30i31!s8'9!s8$!#}{$!&Bb%!|s+7eQ91Q6FO2S9G!|~&!uY&9G!uY,O2eg02fcS9HQ91Q94O2eQ1wp-0Q5E!#8?&5O3g02ghS9I!#8`/=!sG-S9JO4Q!sl&JO2n010!s#$20101eQ96eQ88Q9:Q9A!#8r+5X!td+5WQ97!#8r~!#8r6!#4^/!zk3!$bw<4Q73O4f4!s=22Q72O4O4f!$;}'!$bM+!#8+;!s=9!#88F?!#bY&!#97A!srG!#p,,1!%b?&O3S9K!t24nO8!$aqE!#f]a2^!#f]C6O6!$Yiy!#h5-X!tV-R!t>\7CQ8\!sd/W!#<|_!#<v0!#<m8!~f&f1!$2I$9LO2S9M!$L$'f!#<m1!#3B'f4O2S9Nf!&%<%9Nf7!s0+9!}c&!t#$4!$:i%!#=UW!#=O/!#=I-!#=F7Q5Wf5!#==1!$TE&!s+$!#=7}g02hlQ1^!#4Aw9CQ9DQ9EQ!#<'j!#zbJ{!#;p]TQ25Q9L!#;h=!#z='BO3S9O!sq$!wo~pB2130p!#;R-2!#;T8KO2S9P!$Bb&!#;T%P!#9n+O2e!#:a&8!#;O69O3Q!#;J:9O3S9Q!#;J+Q!#;J5:!#;J$=Q9@Q88Q7!%ix$!%U5%u!tS&S9R!#[W~!#[W`p!#KRO!$@]'9S!$VFI9!y}'7sQ9M!yu5S9U!$/=/@!#Zk~!#Zk-S9V!~a~!~a~!~a;!#`204uO2S9W!#Gi1S9X!~zV1Zf1!{5/Y!x55Q!~t~!~t=!~r8HO2S9Z!#;l%[!~u,Z!u9,O2S9\!~x+;!~x7<!~x><O3S9]!~x,]!~x6=!~x%?!#in%1EQ7kQ9R!$jv'!#ZE$2S9^Q!%p8%3IIS9_!t@+1_Q47O4Q5:O3S9`!#Gjy!zl:Q!#h+onQ8O!#Ac-!sM99SQ9X!#:ZD!ti$EQ7rQ8S!#@W%MQ9Y!#:Y0!$L]$!#:P$!$Px$!zW~!zW5!xi$^Q9`!#oP~w!$`ld>Q77Q9W!#G7&!$`l:9^!$`d~!$`d-g03J!}',1^Q47Q!#7N~!#7N~!#7N@{!#pZ&WO2S9aO3S9b!#CJUS9c!#7Q1Q9L!s{&d!#CX9S9e!#7U~!#7U;Q4:g03KXS9f!%JA'47!#7G%!+l'%!u0%gQ4A!#m&%9!%>b$5g03L2!s]+!sU'!$T~%!&&c'9hQ47Q2W!%>z&!st$iO<!}>~!}>f!%0p+!u<&j!}N$a!}NDg!}N~!}N0S9kO4!%}j+1^Q!%}U,1ZQ1^Q2fQ47O1S9lO2S9mO2O2p+01Ff1g03LTS9n!sc-FQ1;f!ua$oO2S9pQ2EQ9oQ9mO2S9q!#7}%!s<'!t-&!x:$r!#=S$sQ6gQ9pQ9q!sM4!%D|,WO1S9tO2S9uO2Q6hQ9pO1!%Iw=6i!tS$o!yT&9oO2Q9mQ9u!%G`81Z!%G`D!sJ$Q!%G`71Z!%G`91!%Nw$!{A%^O2S9vQ9lQ9tQ!%GfM6n!{p&9iO<OBS9wO<O6f0O4Q9s!{u~!{u%2!#_f=8X!#_5-S9x!$GHw!#Ro$!%3X&!sSBPQ56Q9b!$$W4!$g-]!tIO!$fu,!#\0H!w#'!$B6$}f1!$1u&1ZQ7}!|:&y!#~J&25f1f!$2@%2Q7z!#[+/!#Zr'f0!}N&CO2p,1SfA!#NI~!#NI-i323Hx!#8z$!%e1&!&1e%O8!$&J&9\!s+$!#GU%Q!#GP-PQ9[O1g03M;Q1QQ4uQ1]O2O1!#Gd%!#U]%!#IC/9;O4!#Ik4>!#Ik=>O3S9z!#Ik+z!#Ik5?e!$+O,g02jBS9{!su/!$&$$!sx$O2S9|Q95Q1yQ9|Q99!s/'<!s/'>Q1}Q9|!%cE,9}O4eQ!sy-!$$#&!$$R,9}O4Q5nQ5?Q5?Q8?Q2hO2S9~Q4BO2S:0Q:0!tR$~Q4Bp-0f0!sM+p-0f1g02kKS:1!%ky%5BQ1<Q4B!$ky+!tA%O!$%B,f1O2!%Xx$f!%W;$331si341kn200112L000121133134i351a!s?%35!s?&2L12NpB0135S:2Q5B!tm%Q5B!th%!$&3$O4Q4=O4S:3Q1y!u=$!sN5KQ5PO4!$m_+S:4!sS=HQ1]O4Q47O4S:5Q1}Q:0O1S:6O3S:7O3S:8g02lPS:9!v,&!&iC$Q!%bX$6Up,3FRf!#8&&U!#oN~!#oN$!#?N`!#?>$!%Q<+!#?>:!#Bn,4?!%'Y~!%'YD!#:4~!#:4%!#9wE!%Ee`8ZQ77Q!$'@'!#J=F9BQ57!#ZZ%<!sj'!%IA+!#8uQ25Q7]f1!#Vz+Q!#8^$S::!#{h%2aO2S:;!#X{':;!%\A$1ZQ::!sQ%<!#9+:!$&[+!$&G$!$<;~!$<;-:Q!#4TCJ!$6p-:=!%?|3O2S:>eQ!s&'5nQ:0Q:2Q:4Q:7Q!~T+1ZQ4!%SS$Q1ZQ1QQ4oQ4hO!&N|,Q5X!#Kb'2!#LL'O1S:?p,4FRsd!#3'%:?!#3'~!#3'l9j!#3'M!u}+!#30~!#30/6Xp!&Vd&!%q2,K!%q2$:@O1S:A!s<%!$v,$!%LS$K!w|%6T!sc+S:B!%La+Q6\!s|,4\!#b:+:B!#LZ$:B!&T//Q6^!sV,2E!tN&2S:C!sa$!s7$!sa%5Q:B!%pt/Q6_!sa,:@!u7'h!%pp,Q6`!sI6:Bp,1S!sJ+4!~>$:!$Ah$X!%Ev&Q!us'Q!%t&+KQ5W!%sw+!uq$D!uq0!sc+!up0D!up&D!up3!t:,!ud/D!ud&D!ud3!sU,!u@'5W!uc1!sH5:D!%sP-5W!s:&!ua%!&Zc%!ua,4m!xU-o!ua%!&[0&:E!ua1!sc'!ua0E!ua&E!ua4!t:+!ua/E!ua&E!ua4!sU+!xF+o!ua2!sH4:EQ4m!xD,o!s:&2h!#32&!~~E!$<a8!#;9%!$p'1t!s/'|!$p40DO2!s7'z!s+${Q8VO3!%lF'!$pD'!sv2!%mO%Q!%o$+s!sn36|!sn7!#4W$O!%lw,!$0s572f7!$0g17!$qT%7O!$0n$2!$1L77!$qU$7!$qJ-!$r$'!$qz+!sa:!t/$6O2!sh3!$1y{56Q!$0m'S:F!#?ZB8^!sxB!$0G$_O2S:G!t'0!%lZ\Q!%lUV9KQ!%lP0S:H!#dZI!$o9$!%lT-8O2S:IQ7DO3Q9jO3!%lK'Q!%lF$9K!sP'!$4d%2S:JO3Q:G!%lKL!s=;!wZE!xQC!$3N'5jO2S:K!#DAG:K!x+k!w>L!vo$:IQ7>!w$9PO3Q:K!vp~!vpVSO2S:L!vp'8`!vF~!vF':I!v;7AO3Q:L!v;8!uZWV!#I|+7P!%iC$:M!#JjM:M!|7&!sl+V!s/'!|m$:J!u%%9jO3!#K$/!$P1bi364__x6pB0136i374__x7!s4$!s+$!$:U'!#:X=4\Q1Ef8Q2Ef7!#=-0:@Q!%iK&S:!#D1&1QQ7\!#He,!#>P&f4!%hK$!#<Q+!#>8+f8O2S:OQ2Ef8!t12!s}+Zf7!%jM/Kf5O2f9!sw:9O2f=!sl4f9!sd,6O2f:!sd-!sa&Zf6!%ig$:P!tB%!s3%Q!#NV+Q!uS1!sN$Q1Qf8f6!#KV-!s$%!t'%!s+D!$=+<SpB1136!s+$7!#sC$!s+$qf0Q2EfF!#@T%Of8f?fFp,1Sf9f@fGf=f>fDfEfKfLO?!yB$!#J2$!yZ%=!s+$!$SW$!sD%@!s+$A!#IT$i382r1pB2138i392q!s2%9i3:3H!%a0$3:i3;3H12!s3$;i3<3H1!sM%<i3=3H1!#b+$=i3>2H!$M,$>i3?2r!s>%?i3@2q!s2%@i3A2H!$Mc$Ai3B2H!{J$3Bi3C2H6!s2$Ci3D2H5!s2$Di3E2H4!s2$E!u$$!#Ld$[!s+$\!s+$]!s+$^!s+$_!s+$`!#Qf@:=!%L78O2S:ReQ!s&'!#QX+5Q:6!#QX'p!%i`'Q47Q9lp,3FRs!#o,&lO2Q9k!#YT~!#YT&!#{|>!$+J9!%R5A!#{[%!%R5Q7~Q25Q9y!%Qy~!%QyD!x]BHO2!#hv%Q47!xX%SeQ!s&'82!xX%!%P2,m[S:T!sy&:=!#c]%:3Q:8O3S:UO3eQ!sF+!#XN&!#g?,:UO3Q4DQ4z!#cm%VQ:UO2Q1IQ:Vg02naS:WQ1bg02ohQ8|Q1}!#gA%8?!tt$1yQ8?Q!&L:%!#X,%XQ1}Q8?!%M$$!%Q2$!%Jy'1!s/1!s5/d!%Hh:!sk4!-+j1g!sWD!sT/!s2+f!t:H!--%72Q1e!sd7!tz<2!s51!um/\O1S:YO1S:ZO1S:[!s~M!t+::Z!si9!v6<!wQ/!s+$!tS%S:\!siF!so21Q!s\H1!s%7!u7+!&wL$:]O1S:^!st5!wlE!sp+]!sd7!sf,h!so=!vx-!tR9S:_!sd@!wa21Q5_O1S:`!sr7O!vBC!w/5!t,/!wu&a!t%;!t/I1!t26!sz`!t$/!s%$!us=O!&YM3!s$;Q1}g030kO1O5S:bQ68Q5:Q1yQ1w!s/$}Q1wO1O3S:c!s<$>Q8?O1Q7gQ8?Q6L!#WO$!s<2!%`5&!sd$!sA%!%Y@%:dg0320S:eQ1hQ8AQ8}Q2gQ2hQ5sO2Q9}O5O7S:fQ:UO3d!#65$Q:WQ1bQ!tj+:cQ:dQ!sh585!sh&S:gO7!sh$g033<p,2fx!sh,!se%!s_%9}p+03LQ85Q5t!#7k$!{'$i!#8#$1jg034GQ6IQ:!z'$!{F$!#7F%B!#7T':X!s/&6F!sF,46!#7t-47!s408!s409!s40<!s40=!s4/5|!s4+!&Z5&!s4,!&Is%1S:i!s<'J!sa,61!so/6!#9a/63!s404!s405!s40!uK06!uK06!uK06!uK06:!s40;!s40!ug06!ug06>!s40?!s40@!s40A!s40B!s40CO1!#<1+!s$aS:jQ1yg035PS:kg03M[!$}g&7Q:i!%ao$:k!|@%lQ3AQ8s!tZ&wQ!%&`'!%&O'!%&>'8{!s/&!%&G'3!'Ag$2Q8!#>E%m!%c3%!sJ/!#ou%!sB8D!s=846!s=97!s=98!s=99!s=9<!s=9=!s=85|!s=9}!s=9~!s=860!s=9!v2962!s=93!s=94!s=95!s=9!vw96!vw96!vw96!vw96:!s=9;!s=9!wM96!wM96>!s=9?!s=9@!s=9A!s=9B!s=9C!s=%!%2W+!s$cQ1yQ92Q94!s/'8!s/';!s/-}Q92!}P%n!s]'}!$2J%92O2O1Q:!%5_&:0Q8?O2S:oQ5B!s4%Q:4!&i|+Q1yQ!sB03Q6LO!~\%!%qH&9S:pQ87!#JL%4DQ5?g036VS:qQ4z!%qp$2S:r!sl$!s9+Q!s[$O4S:s!#JW%rg037_!#;J6gQ!%r`&8Q:sO3dQ5;g038`S:tQ16f0O1Q1!'Aq$!%pY%6f2O1f1f0!%wa'5Ff3!'I2$F!-}M$O3S:!'uI%!sI,2f1!sI%!$3L$!/0J$6f3O1!sA$!#YZ%S:vQ:u!sB&4O1!t$$!&F''39>!'C|%3f0n20!$7@&12!s-%0i3F2b2pB013Fi3G2b1!s2$GpB012NS:wQ!uM4:vpB113F!s+$GpB1!sO$xf0Q1;Q1iQ1PQ1hO1S:y!$C3&h!vt%!uM$!sK%!uO$Q1;Q:yO2O3d!&'V%`f6f5f4f3f2Q6SQ:VQ:U!s+$!#Of0M!$6d-0O3i3H1l!u-$Hf1Q:ff0O6ON!&|g,Eg039bS:z!sg+!#PO+S:{g03:gQ:pO1S:|!wn%EQ1v!vs$wQ!/'^$3;kg03=3Q8Ag03>;O2Q:!%J>%!{E$}Q!%wN&!+p|%:~!%wZ%!,f%5!t`%?>S;!%91&KQ:{Q:pO4!&~X:!,ha%3!,ha&!s@%f0!%wK%!u;$@B!u;%;1O2O1g03ADS;2Q:{!s_$g03BK!sG&!}?$jO5O4!#_9&!&}E$!vR/Q!vM+N!$,F-;4Q!vC0!up+!ug+P!ug8Q!ub+LQ;4!ub@N!ub&L!ub9;4Q!uX%Q;2Q;4!sy&!uI9!'&\OP!tF&N!so$S;!'&_WT!xb%!'&_&M!'&_3!+z9@Tf0O8S;6!sQ$!''+1L!''+KR!zA$;7!wL1O!'#R,!v=$!''/0!xd2P!xd08!xd=!t53!x[0NQ;8!x[5;!xD68!xD/8!sb&!xD3!tp0Q!tp09Q:|f1!tp5!v3+S!zVBOQ;9!zV@!,l&%3O!zV11!u8'9!u8/9!sy&!u81!zNPT!t>&R!zN&:!zN\S!zN+Q!zN3!z%9P!z%LV!z%%;!z%P!x1+S!%Jb-:|f3!x-51Jf6f1O2Q!t23!x'0R!sw&T!y&0<!z96:!x#+4!x#'<!x#/<!su%!x#4!td47!$>z$!u|$W!yrBS!tm&U!tm0=!z,@!,l1%3S!z,15!u+'=!u+/=!sP%!u+0!z'PX!t<&V!z'&>!z'\W!z'+U!z'IT!z'LZ!w,5!#5'B!wz19!wz-Y!wzBV!wz&X!wz0?!yi6>!wc+8!wc'?!wc/?!su%!wc2!t9-W!t9&Y!t90@!y5@!,ka%3W!y51!&7N&;@!tP/@!sP%!tP-!y3P!+6q%3!+6q$S;A!y3\!+6t'3Y!y3I!+6tK3!+6tT!wF+Y!wF&[!#4=/!xV4A!w++<!&;T/\!w}0B!w?/B!vU%!w?0!w&9!,k=%3!,k=$S;C!t;+=Q1P!#^M$;Dg03NaS;E!sP&_g03OcQ4!,<h,S;F!t:+S;G!$eJ+!u@/!t'2!u@+]!u@0HQ:h!u@+H!tA%:l!u@D^!u@&\!zX1>Q;DQ!u0%\Q1_Q!tv-!wz%ef0O1Q;GQ:wQ!#Jo'KQ1;Q:_!/LG$;IQ;D!$JR&_!#Ju1;I!#Ju';D!#Ju/!~^'!sr,Q1O!s2%O2dO3Q;DO3Q6SQ1<Q;D!sQ$!uP9!+<Z%3!+<Z$S;J!uS+@f0!uR&^!uR'S;!#H{$O4i3I1bpB013If1Q;If0O6!t1;_!t1&]!v[1?Q;I!t/&]!v[2g03CNS;L!~,M!,h0%3!,h0\!~&$!,h0'3_!~&I!,h0K3!,h0Of@Q;L!ukDa!uk&_!vw1AQ!/Wn'!u|Y`!u|+^!u|I]!u|/!#:7&AQ1qO2S;MQ1P!#X?$3!sF3!/VF&!vP14!vP&c!vPGQ;KQ88!~i1!{&-Q1kQ!zs+!v&W_!se$m!zd&!v',S;!/LB$!#LjAQ;KO8S;O!vT1Q;Kp+03!,t?%!'t#9Q;KO!/R[/Q;K!$iZ$S;P!vh0@!w0&Q!w0,S;R!sI3tO2S;S!/ZV$;T!w901JfB!#?,,!+F\5S;UO2S;VO2S;WO2S;XO2S;YO2f0Q88Q;NQ;Yg03P`p!+79Up,2HA!w3$!z2$!w20Q1!s6$[Q9vOB!t9$OQ;Xg03R=!t9`^Q1^Q;Fp+03Z!$0@~wQ4xQ9TQ!%@L1!$^|~!$^|/Q7keQ6SQ4BQ47Q4B!$9V%1^!'Af'S;Z!%+n%012NS;[!%96~!%9639cQ9e!%JY/Y!v9~!v9-!%-1125Q9m!%@E$;\eQ2gQ1?Q;FO2S;]g03SU!#?x1^O6Q2!&uK'^f0!$vt$0!v{+Q;]!$=7&g03TeQ4BQ;]Q4B!sZ,!~%$_!$wS$;Z!#5&'Nf0Q47Q!t1$!sR+!$xG'!%&P$Q!%&D$!sd'9mO2S;`!#HR%!s;'!%%z$;aQ6gQ;_Q;`!sA,!%%^%;_O!%%^@f2!+1'$!&F_$!%%[%!%#I,;a!yD%!$Ca/!%_5>8Xf2!$Sk+f2Q7m!$SnE!$GuV!$P[-7O2S;b!&eA$;cQ77Q:J!$NQHJQ56!sr&;cQ9a!$G_,!$Id+!&pV9xQ!'>6m;b!u,[bQ7D!u,/!%_=95O6!$n/L!s+$!$IM6!zo%9L!{w,9d!zo$7[f3!&p&$Q25!#ly%!%$X%f2Q2A!|9%!'2]$!#9p,!$F0-!$Ej+!sn'!+aG'!'3^$Ef5Q2J!t=&!sH'L!sH4M!sH2O!sH4R!sH2T!sH4Y!sH2\!sH4b!sH2!,\w'!sI,!~%%7!~Y$!s$'!sU'~!sN,1Z!+dK'!v<$,1Sf5f2O!&qO$!#5~$IpB213!%FA$Jg03UAS;dQ1yQ5!&b6&2h!sl'4!s>2p!$E+$!s>4!,=\2!sC2L!sC?!,#$0!sC2!+th0!sC2!%a>'a!sC6!+ef-4Q1}Q5@!$&n4f1O2eQ;dQ5A!s1$!ze$Ji3J2x0pB013J!#?1%PQ;Wg03VIS;e!#?4VQ1T!+PZ%B!%@7+:Q4;!s7-!$h;$1rQ1!%=M';f!%@E+!+Op&Q4CQ3BQ1rQ80!%@L39h!%@$~!%@$f!$c\%!$sSC;f!$sA~!$sA-O4!wQ'!vk&5|!wQ&!$t{,[O1S;gO2S;h!wY:!wP4Q5|Q;g!#T`%!sb%!%Df~!%Dfg9j!&bX+!u%%!woEh!wo~!wo2O@g03W`S;kQ5>Q5@Q3Bg03Xgp!+D_?;lQ5CO4S;m!s\'!wr&!s?+nO2Q!~7e48!~2,48!~,+2|O2S;o!~$B48Q2|!%K'&!sX$p!~%~!~%n!&K$'!y8=o!~%~!~%948!}|+2|!{0&q!wH9!w?%;p!}e&!}Z~!}Zj8kQ56Q!}OFq!w=~!w=2S;rO@Q;kQ!|r+48!|m,s!|mi9!|m-9!|m+4>O2S;t!|mC9Q4>Q4E!|b~!|bn!&T,'!xK=t!|b~!|b:9!|b+4>!|b&u!|b:!w4&!|b~!|bq55!|bJu!|b~!|b4v!|b39!|b,w!|bf!#E_&8!#A71!#:['!%_%&|O2S;x!#A/K!#6Q&!#@|~!#@|l!#:_Ex!|{~!|{3!#6H'nQ!#67g!xB'9!xS39!xS1!#6F$y!xSM!#6P~!#6Pm!#FQ%!#6PDy!xS~!xS4v!xS,!~$f48!xN,!s2$!#A1'!xD%z!#A1A!x:~!x:p!#A1$!x:Fz!x:~!x:<s!x:$g03Z:!#n0_d!#n0+b!#n0~!#n09]!#n0~!#n0<!#me~!#meG_!#me~!#me;;\eQ;]!#l2$!#q4-7[Q25Q;ZQ!/|l/1^O2S;{!#ln&!$}X~!$}X&2!#kp=8Xf1Q73!#k^EB!#i>T!%3X-7PQ:JO3S;|!s-$Q7!'h>,!slBwQ77Q;|!#kSK!%#cE!st+!tIBPQ!&:@-!#jPOQ!wA,!xx%:<!#jG$5Q7yQ::!#gY&25Q9dQ1Qf2f!-Qp$25f2Q9L!#j;=Q!%YW/1SfF!'ZqN!s+$!+x4$s!s+$!+{J$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+$I!u#'m!{;%;{O2!{c+!}8%Ci3K3A5!%01$Ki3L3A!'k%$3Li3M3A!'kH$3Mi3N3A0!s@%Ni3O3A0!s@%Oi3P3A0!%1o$PQ88Q;RQ;Vg03ChQ1<Q!$%1$!$7Z'`!$7Z,g03DFQ:jQ1qO2!%$m$!$%[$f<Q1qO1Q4!$55$!$%p%2S;}O6Q;R!$5S%!s>&!s1$IQ1<!$N\$!$&C$pB013IQ;}Q;Mf0O6i3Q1A!tq$Q!tq$TQ;U!sm'J!tf%!$-q$!sr-V!sm'p+03XQ;Sf8Q1t!tc$wQ1xQ1tQ!0^;2{Q!0]T$S;~!#mK%6!$'T$f:f1g03EJf1Q;~Q20Q5;f0O5O2i3R2Hr!t7$!%<b$0!%n;&!s$'i3S3Hm!xj$3S!xF$`i3T4__rc!s:$T!sc$Si3U4Hinv!s4$U!%z6$n211100001012!s/$0!#y:$`i3V3Hf!tF%V!sSEW2H!tl$3W!sRC!s+$!+}S%n20!sL-123000i3X1e!u-$Xi3Y5Hacc!uQ%Yi3Z4Hac!uK%Zi3[4Hsok!s4$[i3\3Hfb!s3$\i3]3Hv!s3%]i3^5Hpin!sk%^i3_4Hsc!zM%_i3`4Hsc!#8O$`!$DtOF!$7$%!0Q3]p+03E!$6o'C!+]4HB!$9mK!0Q?Qei3a3_H!$db$ai3b4Q11!sD$3b!xoEc3_H!#qX$c!xJ7!sS1d2_H!sR$d!t#?!{/%e3MZm!wf$ei3f2T!#3i$fi3g3_H!tm%gi3h2A!%EZ$h!tL+0!tL;i2A5!sR$i!sRC!v%%!sLH!ulD!uf1!v:=j2A!wI%j!sREk2A!w:%k!sR?2!tL'gi3l3SS!~n%l!t,Em3SPB!sS$m!uTHa!sLH!vHln3SSS!sS$n!sSEo3RTC!sS$o!vJCi3p3_H!#8&$pi3q2MP!s2$q!t4Er2M!t`%r!u[Hg!vu~!vu\s3Hsc!sS$s!sS'!}T=t2H!vt%ti3u3HG!#8S$ui3v2MF!s2$v!t@Ew3HAG!sS$w!sSEx3HRD!sS$x!sSEy3HR!tn%y!sSC!sF+!#3>;z3_H4!ss$z!sSC!sL$p!sLHg!sLH!xr~!xr1!xE%{3HS!{g%{i3|3HRZ!s3$|!vCE}2H!#39$}!yS+0!t4;~3HH!$-{$~i403HflpB2140i413HFK!s3$1i423HKF!s3$2i433HINpB0143i444HOUT!s4$4!tiD455Hstrm!sU$5!yRD463H!#5T$46!sSE73HH!zT$47!sSE83HPV!sS$8!sSE92HW!sR$9!sRE:2HS!sR$:!sRE;3Hsp!sS$;!x~D4<4H176!sT$<i4=4HSPL!s4$=!w=E>4HFRM!sT$>!sT?!t8%?3P!#?[$4?i4@2P!s2%@i4A4HFR!zR$4Ai4B3HAF!s3$Bi4C3HDI!s3$Ci4D5regs!tL$4Di4E1Y!s1$E!t]$Mi4F2m1!s8$Fi4G4regs!s4$Go").
Qed.

(** * After the first trip's flush_pending, nothing pending: on to the copy loop's re-entry (+0x22d8), with a1 =
    sh(&s->pending). zlib 1.4 (                  ): from +0x145c as exA_ret; a2 := S + 76 on the way *)
Lemma exA_re0 : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  getr regs 2 = zw SP ->
  ds_pending Y = 0 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x145c)) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x22d8)) : word) m s6a_rom)
    /\ getr R 11 = zw ((S + 40) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_F ()) [] "#0#Np%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1000S1AQ1Ag003nQ1=g005NS1Bp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006_S1Cf3f2f1O<g0086S1D!sY>Q1Cf3O8g009JS1Eg009eS1F!sF$f4f2O3Q!s<$;8S1G!sn,5flush!sL&O5g00<JS1H!sG%!s;%3O2O2g00=_S1I!us%>9S1Jf7g00?:S1KQ!vz$?]S1L!vh/Mg00@;S1Ng00@WS1OQ15Q1MO2dO3!sx$A:S1Pg00B>S1Q!t=$Q!sh&!s%+1!s+$!x-$RO1!s$%S1S!s,%TO2S1UO1S1VO3Q1Ig00C4S1Wg00CRS1Xf5O1g00DmS1YO3f2Q1EQ!v1'7f5!v1$Q!v+;7O5Q!v#/7!v#%!sj/8f6!sjA8!sj28!uo&F`S1ZQ1=!s%$Eg00G:S1[g00HBS1\p,3RNGg00IVS1]p,2fxf<Q1KQ1;!v>4!vA%1!vG'1!sD:!{;$^!v]'_O1S1`O1S1aO1S1bO1S1c!v|'O1S1d!s3/eQ1NO3S1ff:g00JWS1gO5Q!tg'0!tg4!t^51!t^1!tM$hO1S1iO1S1j!t5%k!tB,!tJ,l!tJ&mf:Q1gO5O4!w5$IQ1<Q1J!tK&5!tK$1!y=&nO1!s[&oO2Q!yv$KjS1pg01\<S1qQ1pp,1S!u#-!yo$S1rO1S1sO2S1tg00FCS1uQ1M!t&'!{:&vO2S1wO2S1x!wR7!s%A1!s%O!t?&yO1S1z!s2%{!vA5!s$AS1|!s,%}O2S1~O1S20O3S21Q16Q15O1S22!|F%LGS23g00LgS24f0g00MnS25Q22!w%-R!vy&Q!s?&oQ!sH3!u^+!u4%26O1S27!s]&g00NNS28Q22O1O3O3O3S29!{w$NnS2:O3S2;!xK,2f1O2S2!s2$>f1O2O3!#6Y$i201rpB1120O2O2i211RpB0121O2f0!}T+:f8!}TA;!}T2;O3!~>&!sW:<!sW2<O3Q!}~-Q1[Q!}t'!|-+@Q1ff>Q!|B3m!s:&!{7%21Q22Q!us+!uj%B!uv%=!um'!uh,!uc/!ty:>!ty2?!wE$ON!#9wB!sj+ra!s_$!#9Q%p,2HHO<!u[$Eg00EKS2>p,1K!sK$O2S2?Q2>!#7i%!|E+{O1S2@O2S2AO2O2S2B!sg%Q2>Q1Yp,1SO2S2C!s5$!}K3!y`+!s+/nO1S2DO1S2E!{Q42FO2S2GQ2AO2S2HO2S2I!t~,gS2JQ1Yg00PiS2Kp,1pO1O2!tI%Q!s7'g00R1S2LQ1Mg00RNS2M!v6$O!wP$NO2Q!u@'O!u@/g00ShS2P!s|3!s7&Q!s`0Q!s`2TnS2R!s`3!s7&Q!tY'V4S2S!tY-T!sw-U!sw2WQS2V!sw'S2W!sz'V!sz+g00X^S2X!sw&!w<$7!sT%YO2S2Z!vc&[O2S2\!t,2Z=S2]!t,,^!t,'!s:&!x14yO1S2_O1S2`O1S2aO1S2bO1S2cO2S2d!t9&eO2S2f!t92[CS2g!z\$!v:/!s8'Q1pg00\IS2hg00\iS2iQ1Wg00]Ig00^dS2j!vP'!tx$kO1S2lg00`<Q!sA2mO2S2n!vp+o!tS/aYS2p!tS-J!tS$!s8'g00b^S2q!tH%d0!t$3rO2S2s!t$+tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{!#42$2BQ2{!#3dCEQ1ffC!#3d5C!#3dBG!#6P-!#3a7!tP&EQ2IQ2z!tYDIQ1ffG!tY6G!tYCK!tYE!tP%EQ2OQ2y!tYDMQ1ffK!tY6K!tYCO!tYE!tP%EQ2QQ2x!tYDQQ1ffO!tY6O!tYCS!tYE!tP%EQ2UQ2w!tYDUQ1ffS!tY6S!tYCW!tYE!tP%EQ2\Q2v!tYDYQ1ffW!tY6W!tYC[!tYE!tP%EQ2fQ2u!tYD]Q1ff[!tY6[!tYC_!tYE!tP%EQ2oQ2t!tYDaQ1ff_!tY6_!tYCc!tYEoQ2tg00eI!#>@d2>Q1YQ1C!#79%Cp,1KO!#P2$f]!t,^AO<Q2J!sw+g00h3!t|j!sO'O2S2|Q2>!s6'Q1L!#JU$2}O2S2~!tD$iK!u;b!tD$g00jaQ!#R6%!uH%S30!vR$!#A^21Q2DO1S31O1S32O2S33O2S34O2fbQ!#V3KQ1Cfffefd!tP$g00l4S35Q1\!#PC9!s+/!s//!s%$27O1S36!#B@/37!s,%8!#BZ339!#QO;!sT7:!t`=!s/$!t7%!s^5;g00m5!uy>O6S3<!vG1Q2YfffeO;!v2%nFS3=!voNgffg00oWS3>feO1g0111S3?!s2&2IS3@feO1Q2jfeO1O?!~:$IQ1WQ2M!s?%!#Dp'3!sB-S!sB%S!sB-!s?%X!s?%!#By&!#Vr$O2!#3BCjQ1ffh!#3B5h!#3BBl!#3BC!y[%39Q3:Q3;Q!w$7hfg!w$$Q!v{PjfiQ3>fhO1Q3?!s,%@!s,$2jfh!vl4h!vl>h!vl;h!vl9!twRkfjQ3>fi!tw%!s,$@!s,$2jfi!tw4i!tw>i!tw;i!tw5!xcDnQ1ffl!xc6l!xcCp!xcE!v>OmflQ3>fk!v>%!s,$@!s,$2jfk!v>4l!v>>l!v>;l!v>5f1!ttQofnQ3>fm!tt%!s,$@!s,$2jfm!tt&g013aS3AQ1\fo!#O~'Q1LQ13!~Q$4dS3Bg015CS3CO1Q2qQ1WQ3>fnO1O2g015bS3D!s:/O7!z-$!sy'!#O{&1MQ3B!s%$C!#54$E!sr'?!s^%Q!sm&?!sm8R!sm-!s`+@!s`1@!s`-g0174S3F!se&!#Nl%!vH&1SQ2j!sS$6!sQ%8?S3G!sQ$!sH$!sD'4!sD%9HS3H!sA2!#h,$1:dS3I!wZNpfo!sh'<g01<9S3J!sL$!v]&!uu&!uB&!sQ'5!}~%!#5rIsQ1ffq!|56q!|5Cu!|5E!wV$q!y@4!xG'!y6,p!w`/!s5&!xB/r!y11!x|-q!x|1q!s`6!x|:!s`0@!s`0F!s`&!xw7q!xw&Q!xr%r!xW+q!xr&Q3H!s<2!}|$!xhPsfr!sc'<Q!xc-q!xc%!s,$!u%$!sL'!xc2!ut's!vV<r!vV1r!vV3s!vV<!s`0@!s`0F!s`&!vV7r!vV1s!v@+r!vV-!s<1!vVUtfs!sc'!vV0r!vV%!s,$!u%$!sL'5!|9NwQ1ffu!|96u!|9Cy!|9Ju!wu<t!wu1t!wu3v!wu<u!wu1u!wu3v!wu9u!wu1v!w_+u!wu-!s<1!wuUwfv!sc'!wu0u!wu%!s,$!u%$!sL'5!{K7w!ur<v!ur1v!ur3w!ur9v!ur1w!u\+v!ur-!s<1!urUxfw!sc'!ur0v!ur%!s,$!u%$!sL'5!zgL{Q1ffy!zg6y!zgC}!zgJy!w9<x!w91x!w93z!w99y!w91z!v{+y!w9-!s<1!w9U{fz!sc'!w90y!w9%!s,$@!s,$!sL&5!z'0!u6${!u69z!u61{!tx+z!u6-!s<1!u6U|f{!sc'!u60z!u6%!s,$@!s,$!sL&5!yGIp+01@Q1ff}!yJ6}!yJBp+01B!yME!v[$}!v[9|!v[1~!vE+}!v[-!s<1!v[T!uZ$f~!sf'!v^0}!v^%!s,$@!s,$!sL&5!xl-GQ1\!sk$!tV+~!tl,!s?5!toXA!wP%!si&!tr0~!tr%!s,$@!s,$!sL&5!xPKDQ1f!ws$!xS5!s=,!xVAF!xVE!vE'B!v+'!uN$!vH1C!sB/B!vK[D!sq$!sl-!vN/!s:&Q3?!s0+@!s0'!sX,5!xL+!tf$D!tf/C!tf[E!sq$!sl-!tf3C!tf+C!tf+C!tf+C!tf%!x@GH!x@&F!x@9F!x@FJ!x@E!v9$F!v9/E!v9[!sq$G!sl&F!v96F!v9+F!v9+F!v9+F!v9'!tHUI!vN%!sn%G!tH6G!tH+G!tH+G!tH+GO1O5!wYGL!wY&J!wY9J!wYFN!wYE!usRK!tI%!uA%I!us$1Eg01=KS3!sB$KO1Q1E!s{&!s6+g01>bS3Lg01?iS3M!t7A!t,&JO1O8!v$$!so%!#RY%A;S3N!s8$Q30p,!s?%<g00B[S3O!uy$@!uE%f0O1g01B?S3PQ1?O1S3QO3O1S3RQ!sP++01Mf1O1Q!sB%!vJ%i221x!vO$!#=L&!xQ1K!xQ+K!xQ+K!xQ+K!xQKP!xQ&N!xQ9N!xQFR!xQA!s>%f0Q!wd%M!wd2N!s6$Q3LQ!wZJM!wZ'O!se%!}r%!wU$N!wU/Q!w%2P!w%4!v|0!tb/O!tbSN!tb'P!se%!tb-O!tb?Q!tb>!x^2O!x^+O!x^+O!x^+O!x^KT!x^&R!x^9R!x^FV!x^I!vm,Q!vmSQ!vm'S!tb$!vm/R!vm?T!vm?!tPPR!tP'T!tU$!tP/S!tP?U!tP<!x=2S!x=+S!x=+S!x=+S!x=KX!x=&V!x=9V!x=FZ!}uK!v[LT!v['V!v1$!v[/V!v[?X!v[=!sg+W!sg?Y!sg:!wB2W!wB+W!wB+W!wB+W!wBK\!wB&Z!wB9Z!wBF^!wBK!ur$Y!ur?\!urIZ!ur+Z!ur+Z!ur+ZO1O5g01Ba!#rfB!tA$p+01[fb!#<p&CfS3S!s_/!sK%!yI'+01[O8!sQ%E1S3T!#H'%!sH%!sD$4!sD%F;S3U!s8%!#=Q%GRS3V!sV-p!sV,!zW$!to'+01\!z-/!t&$g01H[S3W!s?0!$;+,Y!vo8^!#8~?O!#SR-!uk4]!uk/\!uk$Q!uf+]!uf'\!u6&!ua$\!#5{%V!sL-p!sL/!u\1]!uC/!sx$Q!uW1]!uWD_!uWF!{nGa!{n&_!{n9_!{nF!$-TD!w&5_!w&/^!w&2`!w&'_!w&/_!w&2`!se'_!w&8`!vn/`!w&6`!w&Db!w&H!u/-a!u/'`!u//`!u/2a!u/'`!u/8a!ts/a!u/6a!u/Dc!u/D!y1Ge!y1&c!y19c!y1Fg!y1E!vZ'c!vZ'b!vZ/c!vZ2d!vZ'c!vZ8d!vF/d!vZ6d!vZDf!vZF!tl'd!tl2e!tl'd!tl8e!tX/e!tl6e!tlDg!tlB!xFGi!xF&g!xF9g!xFFk!xFE!v?$f!v?2h!v?'g!v?8h!v'/h!v?6h!v?Dj!v?D!t]-i!t]'h!t]8i!tI/i!t]6i!t]Dk!#K~A!wtEm!wt&k!wt9k!wtFo!wtE!v0'k!v0'j!v08l!ut/l!v06l!v0Dn!#O0B!tB3m!t-/m!tB6m!tBDo!#Jy?!wJD21!wJ&o!wJ9o!wJE23!wJE!um1o!uY-20!um520!umC22!#MhB!sn$1!t&61!t&D3!#Ie=!voE5!vo%23!vo8!s=&!voA7!voE!uA$3!uU64!uUD6!#L<D25!slD7!#IM:!vAF9!vA&7!vA97!vAF;!vAJ7!u?D:!u?:!x:&!$t_A!uE$!#J[&IcS3X!sz$!#J=&K:S3Y!#4-$2:p!#Ii$LGS3Z!#41%!sB+!$14+2N!sB5P!sB>!$_N'T!sB5!uq-!sB4!#s%%g01MKS3!#Ky%1WQ1WQ2>!$]9+f1O2S3\!$]P$!$iG%3]Q2nO2S3^Q2JQ1Yf2O2S3_g01NSS3`!t2&?f4f3O4!vr%S3a!v{+000i234len'!w1$3i242P!s2%4!vV%O_S3b!tz+!$vX'CO2S3c!s6$!wD$O2S3!#?v$g01PoS3e!wD,!uB-p!uB0fQ2>Q3]Q2sO2S3gQ!th1!t`%!tZ/RKS3h!wk5!}&%h!w05!s?1!$`y'2mO3!vM%Q2rO2S3i!sK&;!to,Q2r!{:'O2!s$;!|pG>!|p&<!|p9<!|pF@!|pE!{R$<!#A>%!yq'=!#4C$!{H3=!{H>=!{H>=!{H>=!{H>=!$fM+!{C13\Q3^Q3_Q!zg+B!zg1j!x}>Q!zT+=Q3cQ!z;&Q!z6%=!z6/3fQ3gQ!ssBh!v853!s?0!ym9=!ym3!yb+>!ybT!vQ->!x$9>!x$>>!x$>>!x$>>!x$>>!x$MC!x$1k!x$H>!x$5>!x$6k!x$E>!x$;>!x$;>!x$<?!x$P!~bGB!~b&@!~b9@!~bFD!~bE!w|'@!yS9A!yS>A!yS>A!yS>A!yS>A!ySMF!yS1l!ySHA!yS5A!yS6l!ySEA!yS;A!yS;A!yS<B!ySR!vO-B!wg>B!wg>B!wg>B!wg>B!wgMG!wg1m!wgHB!wg5B!wg6m!wgEB!wg;B!wg;B!wg<C!wgN!~:GF!~:&D!~:9D!~:FH!~:MD!y:>E!y:>E!y:>E!y:>E!y:MJ!y:1n!y:HE!y:5E!y:6n!y:EE!y:;E!y:;E!y:<F!y:P!vM-F!wI>F!wI>F!wI>F!wIMK!wI1o!wIHF!wI5F!wI6o!wIEF!wI;F!wI;F!wI<G!wIL!}[GJ!}[&H!}[9H!}[FL!}[MH!xt>I!xt>I!xt>I!xtMN!xt1p!xtHI!xt5I!xt6p!xtEI!xt;I!xt;I!xt<J!xtN!vK-J!w'>J!w'>J!w'MO!w'1q!w'HJ!w'5J!w'6q!w'EJ!w';J!w';J!w'<K!w'J!|wGN!|w&L!|w9L!|wFP!|wML!xV>M!xV>M!xVMR!xV1r!xVHM!xV5M!xV6r!xVEM!xV;M!xV;M!xV<N!xVL!vI-N!ve>N!veMS!ve1s!veHN!ve5N!ve6s!veEN!ve;N!ve;N!ve<O!veH!|;GR!|;&P!|;9P!|;FT!|;MP!x8>Q!x8MV!x81t!x8HQ!x85Q!x86t!x8EQ!x8;Q!x8;Q!x8<R!x8J!vG-R!vGMW!vG1u!vGHR!vG5R!vG6u!vGER!vG;R!vG;R!vG<S!vGF!{WGV!{W&T!{W9T!{WFX!{WMT!wrMZ!wr1v!wrHU!wr5U!wr6v!wrEU!wr;U!wr;U!wr<V!wrFg01S_p!$RqA!%9MCg01U;S3w!$>q&2S3x!tp$w!#\o&2S3y!s8%!uW02S3z!s='!%QL-S3{!s='!#=m,2S3|!s='!v'-2S3}!s='!xU-2S3~!s:$!v=/2S40O2S41O2S42O2S43O2S44O2S45O2S46!~E&xQ46!{/G[!{/&Y!{/9Y!{/F]!{/E!t\%EQ3yQ4!$D]F2_!te&]!te9]!teFa!teE!t\%EQ3zQ44!teGc!te&a!te9a!teFe!teE!t\%EQ3{Q43!teGg!te&e!te9e!teFi!teE!t\%EQ3|Q4!#5{Gk!te&i!te9i!teFm!teE!t\%EQ3}Q41!teGo!te&m!te9m!teE31!teE!t\%EQ3~Q40!teF33!te%31!te8!s=&!teA5!teE~Q40g01VL!#63]H!%6`&!s%%EO1S47O1S48O1S49O1S4:g01WcS4;g01XNS4<Q4:!sV&4:O1S4=O1S4>!%[?%LQ26O1S4?Q1LQ1!sl$@O2S4Ag01XfS4Bg01YKS4CQ1WQ4<Q2hQ2Jg01YjQ4:Q4?g01ZLS4D!sE$?O2Q4>Q4@Q!s7&!sq$EO<g01ZfQ2kO1S4F!%N+%2lO2S4Gg01[KS4H!#7#+1wO2S4IQ!%_o%Y!s7&J!s4'q!sQ1O2!#;b-S4KQ4H!#83+!sb%LQ2WQ!sh0V!sh>Mg01\YS4NQ1MQ2!u:$O!#~%%1MO2S4P!u9'@!vd&YQ2A!sl3Q!t<'!sY$Rg01]AS4Sg01]]S4T!t&%f1O3pB0000i252Ha!yF$5S4UQ4RQ4S!t6'!t'/!sF$VQ!tl%1vO2S4WQ!ta+1v!ta+!uq%X!td1Y!t#&!tO%1v!tO,!tI'Z!sH'J!tA1[!tA&32O2S4\!tA,32!tA+33!u|3]!t>032!t>5^!ua0!sh0!sF$_Q4HQ1QQ2d!%:$&O2S4`!uU&a!s^&4`O2!xP0!sH&!t^3bQ4Hp,1S!se&cQ2C!s]/!sA-d!sa3e!tW'Z!tW/f!sU&g!tW'f!tW3f!tW8h!st'G!st/i!st&j!st'i!st3!sH'k!sw3l!uP%G!sF&m!sZ%p,1G!si1!sJ+!sg3n!t`&1p!sI%!%R/$rO1S4oO1O2!tv/p!t4&q!tv'p!tv3p!t28rQ28g01^AS4sO1g01^mS4tQ!s3&_MS4uQ1W!s3%kS4v!s3'`IS4wg01`mS4x!s;'aXS4yg01b7S4zQ4zg01bWS4{g01c7S4|Q1Wg01cbS4}!#4M&S4~g01dES50Q!s<&@O2S51O4g01dlS52O7g01eLQ!t6&Q4{O2S53g01enf0f2Q4DQ23g01f`S54O2S55Q1I!s9%g@f0f2O2Q54O3dg01glQ1WQ1Yf1O3O4S56i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q4Af0i297__arith!s<$9i2:6__sat4!s6$:i2;!s6%5!s6$;i2<!s6%6!s6$<i2=!s6%7!s6$=i2>!s6%8!s6$>i2?!s6%9!s6$?i2@7!s6$10!s7$@i2A!s7&1!s7$Ai2B!s7&2!s7$Bi2C!s7&3!s7$Ci2D!s7&!ts%Di2E!s7&!tt%Ei2F!s7&!tu%Fi2G!s7&!tv%Gi2H4cstr!s4$HO4O>Q3N!#;~$g01hKS57!#M=$g01hhg01iDS58!s9%O2Q4:g01idp,1K!#<U$!#<:$!#<Z,O6g01k0S59!#N,%1YQ1YO4O4S5:O3g01kPS5;!sC&5:O3O3Q1!%_k&!#9}&g01kmS5<Q1;f0O2S5=!#5g$5=Q2dO2O2S5>p+01Lf1f2f1f0O2O2i2I2HxpB012I!s+$2Q1<Q5>!$?s-3!$Bz1!sQ$1122g01lWp+03!%\%++034p+01FO5g01mmS5?!#Pq$35Q1tQ4>Q1X!sK$!$di$3Te!uL$!s:$5O1!uV$!sX'7!sX%f0O5i2J1z!tn$Jf0Q1Yp+02oO6!sR,6!t+'YO5p+02h!%}W:!t#$O5Q1E!sc,8Q1pQ3c!%^{/27O1S5@O1S5AO1S5BO1S5CO2S5D!t6$pQ1q!%wE/!}x%EQ1wO2Q1}O2S5F!t6F11!#A1$5G!%_s%5HO1O2S5IQ4>Q5E!si:2cO2S5J!tY/!#9'$L!&1}$5KO2S5L!t\/M!t\G!&/7$5N!t[$2S5OQ4>p,1S!sb@4o!sU'P!sU$!%g9%!sY=S!sT%Q!vh91LQ5@!#89$!u4,R!u4G2Q1n!ve'S!tb'T!vC4!wq%U!t,/V!t,C!&%O'2S5W!wa$U!sY@5B!tU%XO2S5Y!tQ$~!u9F!%g@+S5ZO2S5[!sa$t!t:AH!sW%\O2S5]!ue&!vm/19O1S5^O2S5_!zRI5GO1S5`!t['O2S5a!vf,5_!vZ/bO5!sv;2b!sd'cQ4!#4Y+!%Q%0O!#__N3<!#M<%:!#M<8:!#M<E>!#M<C!uE+:Q!~N%!~&4;Q!}X:;Q!}M%!|~4;Q!|\;;Q!|G?;Q!|7%!{i4;Q!{B%!z{4;Q!za:;Q!zI:;Q!z#:;Q!yg%!yN4;Q!y#%!xl1;Q!xWK!sq-<!vi;<!vi;<!vi<<!vi@<!vi;<!vi;<!vi;<!vi;<!vi;<!vi;<!vi8<!viH!|@G@!|@&>!|@9>!|@FB!|@M>!x<;?!x<;?!x<<?!x<@?!x<;?!x<;?!x<;?!x<;?!x<;?!x<;?!x<8?!x<J!so-@!vN;@!vN<@!vN@@!vN;@!vN;@!vN;@!vN;@!vN;@!vN;@!vN8@!vNF!{bG!%L#%3!%L#83!%L#E3F!{bMB!wy;C!wy<C!wy@C!wy;C!wy;C!wy;C!wy;C!wy;C!wy;C!wy8C!wyH!sm-D!v3<D!v3@D!v3;D!v3;D!v3;D!v3;D!v3;D!v3;D!v38D!v3D!{+G!%Nk%3!%Nk83!%NkE3J!{+MF!w^<G!w^@G!w^;G!w^;G!w^;G!w^;G!w^;G!w^;G!w^8G!w^F!sk-H!uo@H!uo;H!uo;H!uo;H!uo;H!uo;H!uo;H!uo8H!uoB!zMG!%Q_%3!%Q_83!%Q_E3N!zMMJ!wB@K!wB;K!wB;K!wB;K!wB;K!wB;K!wB;K!wB8K!wBD!si-L!uO;L!uO;L!uO;L!uO;L!uO;L!uO;L!uO8L!uO@!yiG!%Rw%3!%Rw83!%RwE3R!yiMN!vz;O!vz;O!vz;O!vz;O!vz;O!vz;O!vz8O!vzB!sg-P!u4;P!u4;P!u4;P!u4;P!u4;P!u48P!u4>!y-G!%SG%3!%SG83!%SGE3V!y-MR!v_;S!v_;S!v_;S!v_;S!v_;S!v_8S!v_@!se-T!tq;T!tq;T!tq;T!tq;T!tq8T!tq<!xPG!%SZ%3!%SZ83!%SZE3Z!xPMV!vD;W!vD;W!vD;W!vD;W!vD8W!vD>!sc-X!tV;X!tV;X!tV;X!tV8X!tV:!wrG!%T2%3!%T283!%T2E3^!wrMZ!v%;[!v%;[!v%;[!v%8[!v%<!sa-\!t;;\!t;;\!t;8\!t;8!w<G`!w<&^!w<9^!w<Fb!w<M^!uf;_!uf;_!uf8_!uf8p!#>&$!&og+!uW$!$CU$!sa+a!#gj,`!#ge$d!ta$!#oJ'2a!s=%e!t@/!s]'!#i_$f!ta$LO!$>lF3!%MP%3!%MP83!%MPE3g!w%McQ!uF%!u51dQ!u&,g01noS5gg01oPS5hg020XS5i!sQ&eg021^S5j!tG$g022bS5kQ1WQ25Q1W!vD$!s0$Q1U!s9'!&YN%!s=%!w['Q28Q1WO!&xC%O3S5lg023?S5mO3S5ng024FS5og025IS5pO4S5qO3S5rg026MS5sg027US5t!$7x0!s%a4>O1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6>O1S6?Q5XQ4>g028]S6@g029eQ6@Q5tQ!sL%Ag02:mS6BQ1!&rY$6C!$4u$6DQ6BQ1}!s;%EO4S6FQ25Q5hQ5sQ6DQ1}!u]$CO1!sO$YO1O4S6G!sJ%g02<5Q54g02==!sF'!sN/H!sr-?Q5ZQ4>Q6CO4S6I!s@-AQ1s!s@$!s_,J!s_1^!sE$@Q6AQ6BQ5K!t}%KO4S6L!sP&6HQ28Q5hO1O3S6MO3S6NO3S6OO3S6PO3S6QO3S6Rg02=oS6S!z['Q1pQ1UQ5XO2S6!#v|$~Q1~f:g02?=S6U!zW$~!s+$I!s2%f0O3!#}u$!$<b%1~O2g02?[S6V!sR$uQ1MQ2LQ4@Q2h!y8%6WO2S6!t4$Y!sT$@;S6ZQ1~Q6Yg02@^S6[Q1tQ4@O2!$$^&WQ4@Q1YO3S6\O1!tN'tQ1p!t'&1q!sY'S6]O2Q6V!s6,^!~?,g02A?S6_!t-+!$90$!sN%`Q1!&ec&6^!sB%6^!sB$!$3O&g02AfS6a!se/!tg%2!sb$!s4$!sb%>Q6^!s?$!sb-BMS6b!sb+6\!u>&6]!uQ$!sM+C3S6c!sM6^Q1t!sM'!s[$!s:%WQ4;!u0,1pf1!#x/$6dO2S6e!u=$dQ6YO2S6f!tw%!s<+!wf/!u{%gO2S6hO2S6i!wc$CYS6jQ6eQ6f!s+$ig02DBS6k!s4$eQ4Dp-0Q6eO2O3Q4B!w^$W!vu$Wf!$<T$!w'%!$07$2DhQ2J!$-D%1i2K1y!sJ$K!sP%S6l!tz$d!ye&6dO2Q6YQ6hg02EFS6m!t-&!s%0u!t:/!s1:u!sS&!s~$g02ElS6n!td+FOS6oQ1u!tg&4O2i2L1m!sc$Li2M1n!s1$MQ1!s%$!{R&MO2Q6XQ6gQ!tf82L!tfE!sJ$!tf+Q!ta'Q6oQ2L!t\,!tW%!tR&!wq$Q4EQ6WQ4@g02G3Q!$GH$!tF&hQ2h!t>:4C!t8&2hf0O1!t$&!$G^'EO<OBOBS6pO<O6Q4FQ4GQ4OQ4QQ4UQ4VQ4\Q4]Q4^Q4_!$Bo%!yG%q!$Bo+6g!|e+!y^%!$m:/S6s!$Br/6g!$Br36t!$Br/6hO!$Br06up-0!w345Q4sg02GXS6vg02HDS6w!xK%HmS6x!w&$:O2S6yQ!s?$Q!s:&9O2S6z!s:18O2S6{g02K>!si%KgQ!$=C%!sI&3CO2S6|O3S6}!#<q$g02LPS6~O2S70!t]%Q6v!s~1=O2S71Q!tg'IVS72!s1%J?!s-&`!$@s&73Q6zO3!sg17O2S74Q!tB'Q!t=%5!t=&!s/,0Q28Q4s!#>_+Q!$@u'2M<S76Q1WQ!s+%!$A%%f2g02MZS77Q1Wf3O2O4f1Q!sO/!sU15Q!sP%5O2S78O4f5!sA'!s2$!sC%4O2S79O4O4Q!$B''2N8S7:!$@n+yQ4z!s%${Q!s=:4w!s=9|!t^$}Q1WQ1YO2S7;Q50Q51O4Q52O7Q3PQ4z!tA%\S7<!t&U7;g02O@S7=g02OgS7>!xi$6O2S7?!t4'!shA?!ta0O7O8!te'Q!u{Pg02PJS7@!u;U51g02PnS7AQ7;!tV'6!tT+!sb?g02QUS7B!u@$!ur$1yO2S7C!w<'sO2S7DO3S7EQ7AQ!sP$g02R8S7F!tJ%!s^'3O2S7GO3Q7?O3!tT'!v&Cg02R[S7H!vF9!x?XQ7=Q7C!tO&S7I!sVB!uq%!uf'2FO2S7JO3S7KQ7=!u|'}O2S7L!xQ+!thX!sq&!&wl4!s%A1!s%R!sk8:!$8<'1O1S7MO1S7N!s:/!s$WS7OO2S7P!w70!w4BKQ!|x$S?S7Q!v3-MO2S7RQ10Q31O1O3S7S!|^,7!|^D!y>WP!tX&bS7T!{d,2!~X$U!{:'2!#7Q'V!{:+g02TES7W!t'7f7O6S7X!u%E!zRGB!v?-TO2S7Y!s4&5C!#Bh$!yg'!x>%Z!s;$7=Q7V!{c+[!tV,!|Z]!t\%GQ7LO3S7\!t'+]!sdB\Q50Q!xU%7RQ1;O3S7^!#5},!s$'Q53Q5!$N`$!s+%!$N[$8i2N4__x1pB012Ni2O4__x!#@\$Oi2P4__x!#K`$Pi2Q4__x4!s4$Qi2R4__x5!s4$Ri2S4__p!sl%S!#?=5!#J2,!#;1$_Q2Jf5!#J3/Q6\g02TiS7`!s7&!#Ke%pf5Q1sO2!#Kl'f2O2f6!#KT/UFS7aQ1EQ7_!t5$pf5!#3n%bQ1}!#]l&2>Q7Of5!#Jv$7bQ3!&|g,!sB$Q1Qf5f4O2O2f8!'By'1pQ1T!y$$Q7ZO2S7c!u;%d!#JM/5!#4q%e!#C>$7e!'/p,:O1S7fO2S7gO!$YE1!s+812N!s+$O!s+$P!s+$Q!s+$R!s+$Sf0Q34f8!$Rp-Kf9f=f!&Mh$p+03?p,3HKWO;!xX$9i2T8__sat20!$UU$Ti2U!s8'!$UV$Ui2V!s8'!$UW$Vi2W!s8'!$UX$Wi2X!s8'!$UY$Xi2Y!s8'!yr%Y!$UA&!s-$0i2Z1q!s1$Zi2[2H!t%%[i2\2H!tG%\i2]2H!te%]i2^2H!$WY$^i2_1H!s1$_O3O6O8Q1ZQ4t!&Kc$7hQ7hQ1!&}<$>Q7hO1S7ig02U`S7j!#T=%fQ1PQ1pg02V`S7kQ!#[{$hQ5nQ5oQ5pO4S7lQ6?O2S7mQ5XO2O1Q4>O4g02WdS7nQ7hf0O2S7oO!&~5%g02XFS7pf0O1Q7kQ7lQ6EO2O3O2i2`2bs!{m$`O2eQ!#]I+Q5qQ6FO4eQ5gQ5hQ5rQ6GQ6Qg02YC!sK'!#]P$FQ1tp+01U!#JW&HQ1t!$`9$7!$`9&1tO2S7r!$`<,x!ym1S7sQ4IQ4KQ4LQ4MQ4WQ4YQ4ZQ4[!#KP<aQ4bQ4cQ4eQ4gQ4hQ4jQ4lQ4mQ4nQ4qQ4r!~:&!#G=%!#G5&!#E~%1O2S7t!#Ez&!#9@o!#5|$G!#5n'uQ!#8k93O6S7vO7S7w!#7>+u!#5W<!#5O$!#4g$S7x!#4j&!#4[&!xh$y!uP%z!s:&1!#M_/!}_%SS7{f0Q2!#fX$+03^O!{M%!$_s$T!s+$U!s+$V!s+$W!s+$X!s+$Yi2a!|P'!te%ai2b!s8'!$`m$bi2c!s8'!sz%ci2d!s8&!$`p%di2e!s8'!|[%ei2f!s8'!|y%fi2g!s8'!tp%gi2h!s8'!}h%hi2i!s8'!~B%i!s+$H!zO&7qQ!yty!yn4!#Lz%!yi+!y;C50Q7J!#A\&!x`:!$rJ&FO2f!vV%!wjH!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!$g6$g!s+$!$fc$!vVD!$r^$LQ5NO1S7|O2!#UW+!s4$!$rc%uQ1M!s7$S7}!~F1!#U\/7|!#U\2!#UY/!sb0!sC$!~sl!~v;!~lE!#K]O7v!#C\GGQ!#J}$~Q7=Q!#JrE!#3R94O6S80!t@B!t2%!#Gq7!s_G!#CA'0!xr$!#O<-!#4`Ei2j4__p!#C7$j!wN,7aQ1Ef1!#AA%0!#AA$81!#AA+f2Q2>Q81!#A9+!sQ%1!sQ$!y@3!#5:%!s+$jf0!#Ab$p,1SO2Q2C!#5I%1K!#>/%!|]~i2k!#4G&!v2%ki2l!s8'!v>%l!s+$!#4Y~!#4Y$!{TB!#;'VG!#J%0DO3S82!#;9&83!sdA82Q50Q7~!{S,!yV@!#;+'f0!y9%1sO2S84O2S85Q2JQ84Q81!#F'%12Nf0!x^$!#9M$!#6/~B212HO:Q1ZQ!#Cg-7iQ!#CZ2!#BZ&DO!$dy$O!':<'O4Q!#C5+Q!#C00!#rq%2O3S86!#f7%!#C26G!#C20HQ6P!#i#&YO2S87!t+'k!sU$!s}'S88Q88O3!sv4HO4eS89!sy-IQ6OQ!#s>4ZO2S8:!$#j$Q1tf6Q!#s9%t!s+$!#qi%!#s9-!{P~!{PE!zSC7AQ!{'+!zQF!uU$84Q84O3!z8~!z8<!#uH%6YO2Q6Z!s1%!#rw%7rQ2J!sC'S8;!#PF$!s<,hO2S8<O2Q6jQ7rQ8;!s+$<Q6kQ7rQ7r!#rB%7r!#rBA6l!xh%!z,'t!#qs&Q!#mf/!x_w6qQ6sQ6tQ6u!#5=H!#IYO7u!#;YR1{O1O3S8=!#5\'>O7S8?!#Yie!#6X,@!#6XG!#YM-!#6ZG7y!#<R%2AO2S8!s'$B!#yX2sO2S8CO2S8DQ2JQ8CQ!#Uy1!{h+p+03`O2S8E!t:$!{p~!{p$k!s+$!#<<%O4!#T,+!#7<CmQ5Z!#SM'!#7/<C!#S9$!#7#;I!#7#0JQ6N!#6+/!%$?%Q1Yf^!#5y&Y!#3J+1Y!#5y~!#5y1!#K~b!#ml-!#K~;!uN'Q1YO3!#L%~!#L%/6VQ1Y!#5f+Y!#5f+!{,&YO2S8F!#zI&!s4$G!#5q$8FQ6r!#5f$8FQ8G!s7%Q6k!s5$F!#5f%8F!#5fEYQ1YQ87!#5^~!#5^@!xPC!#W|]!xg+!#R<F^!#CfC!w@&!wV%7gO2S8H!#RI~!#RI/!#3<\!~s%AO2Q1s!#3D1!#C-?J!#3,0LQ6M!#B35^O2S8!$vW$LQ5Lf0!#38%5L!#38+5L!#B3~!#B3l!#J@'!#nh%K!#FK$JQ7AQ8J!#BIQ1pf0!si$S8KQ8K!#BS~!#BS@5L!#3k'!s1$!#3k/5LO2S8LQ2J!sN'S8M!#3k%!s<+hO2S8N!#3v%LQ8M!s+$NQ6k!s/$L!#3v&L!#3vD!y;$!#B^%5L!#B^~!#B^w!#AWhJ!#4FG8J!#ATU!#A>3!z@%O!#^0$8O!#A;5Q!#A-~!#A-j^!#A-EK!#A-AL!#Q/2!$Dt%Q89g02ZXS8P!sB%O2O6!s$/g02[9S8Q!st/!$Ea%FQ6RO3S8RO4eQ!sH/!$Lq$Q!$Ll_Q4t!s-$e!$Lu'8SQ5mO3S8T!#ps&Q8RO4g02\@!u2$!uh'fQ7l!+G^$!$GW%!s/%!$Gi'!$HD&!$Hl'!sJ,G!uR,!$H5'!s$/S8Uf0O4!ud,fQ7lQ8U!ux0f!#rn'!ty/U!ty$]NS8V!x0$!$QZ&i!+IH&MQ1NO3O2S8WQ1VO3Q4Sp!$SH$!&6c%!s\%8WQ1PQ!#s{'i!#s{-8XQ6?O2O1!sd$O2S8YeQ8Yeg02]iS8ZQ8X!sZ%25Q58!#s|$_1S8[O2S8\Q!%Kr$8[Q1MQ6?O4Q28Q8\!#MC$]O3eQ8Z!tD+!uQ,!s6&]O3Q8V!}8$CQ2J!$Ul&12!s%~!s%\!$/jd!s$GS8^O1S8_O2S8`!#9O$!#4O+UO2S8aQ2JQ1UQ!sJ%bO2S8c!sM'|!vd$!|3&4?O2S8dO2S8e!sG'^Q!&7x-!si%fO2S8g!xk&hO2S8iO2Q8VQ2CQ8`!#?g~qQ4rQ7xQ!#ta1a!#taN!s+$!#ous!#zC~!#W^]vQ!#Vv$j!#lIIGQ!%\H'!xZ%k!#Vj'l!#lGH!#y~'f1Q!#V8$mQ2Jf!yR'n!#kc4f0!#kQ+!x9~!x92O4Q8VQ8cQ8i!s/$aQ8b!xM~!xM'!s%+!#CJ%1!$KF/!$Ig,!$Jp0!#gE&2S8oQ6|!$I2'!$Hu+S8p!yF,!$HD>9O4f2!s=23Q78O4O4f!#P,'O4S8q!$%Gw!$=h$!$;\$GQ7VO3S8r!#C7&7XO7S8s!$=&w!#Qj$!$<w$_O!#fX'!#vA98O6O7S8t!tY~!tY%7!tYD9O6S8uO7S8v!t\~U!tTB:O6S8wO7S8x!tTD[!#3uI;!xz1YO3S8y!#H^&!$=YC!#3},O!s+$P!s+$Q!s+$!+aw$S!s+$ji2m4__p!#S%$mi2n4__p!$=g$n!}K?!$;d-0f1O2O2f5O2S8zQ1EQ7_f7O2S8{!s3&9O2S8|!s3&;O2S8}Q7d!#<z&Qf5!$BH$8~!$;Nf!#zq$!s+$m!s+$nf0Q2HQ2[Q2eQ34!#Fk,!%x{%!$;y$!+`p%p+03Dp+03Mp+03Qp+03a!$;}%>!v|$!#<:~!#<:~!#<:~!#<&B7=Q!#l_'O7S90!{mI8yQ50Q!#<Y'!#<VT2>f0!+]$&91Q2JQ1Qf1!z+%92Q8_!$%J6f0Q2?!xz+e!#<f~!#<f5eQ8hQ8VQ2|Q8d!#Da~!#Da0~!%lB'+03E!#De~!#De~!#De~!#De%!{QF!$Wz%}!#:^'!$2_K!#E<$~!{Vb!$20$2Jf1Q4?!{H;|!x_~!x_=!{K&gQ4S!{K$^Q8f!{K~!{K2e!#8J'p+03M!{L~!{L~!{L~!{LK!#h|02c!$XQ&!#82,!{W+!#M5V!$:B'cO!+r[&Q!#M7:^!xB~!xB>O4Q1NO4!s$%!#VZ-g02`9S93!#ZJ%j!#[h-94Q6=O2S95!#dD$95Q8_!$Vl&!#WC'93Q94Q6>O2S96!sO&6!sO=3BQ6>O1S97O2S98!sW&8!~Y$!sW;97O1S99O2S9:!sW&:!t0'4S!$>=$O2S9;eQ9;eg02a=S9<Q94!#]R%4CQ1WO2S9=Q59!$uy%6=Q8_O4S9>Q25Q!s@0>!s@&?!s@397Q4?O4S9@!s@49!sZ&AQ28Q9=O1S9B!#a?'9CO2eQ9<!w'+!#`z,9CO2Q1NQ4SeQ4Seg02bFS9D!sQ&k!wV-Q9B!sm$!sB,!sm/BO2Q8Vg02cOS9E!#b<%j!sQ&l!xE0FQ59g02dWS9GQ23g02e]S9H!%,,%5\O3S9IQ2:O4S9JO4S9KQ1EQ!s{-!sh$Q!sc$Q9H!%/:%1!,0]$!,-V$9LO3S9M!sk&NO4S9O!skBAQ1sQ1LQ5AO1S9PO3S9Q!sf&RO4S9S!#]?$9T!#]:%!y9$8I!$]z+UQ5\O2Q7gO2!#UW~!#UWB!#Tn,!#T$D!#S%D!#QpD!#P\D!#OPsB!u_$y!#xN&^O2O3S9U!#OXu!#OP$!#OHD8zQ8{Q8|Q!#Nj/pQ8~!tm%!#Nh~!#NhLFp+03Op+03Sp+03c!#Nh~!#Nh~!#Nh-NQ1MQ7fO2S9V!$UR,fO2Q8H!w&/S9W!$UB0f!%'x39X!$UE0g!$UE0S9Y!#?/g!#O7J!{N3\!$pK'^!#FrV9!#>i%Q92!#4Y+!#O7Bi!#>a~!#>a,!#yl1!#<t+!$/A$9F!$h1$9Z!|^&!uA'Z!uA,O2eg02fcS9[Q9FQ9IO2eQ23p-0Q5;!#88&JO3g02ghS9\!#8Y/7!sG-S9]O4Q!sl&]O2n010!s#$20101eQ9KeQ8VQ9OQ9T!#8Z+1~!#8Z+xQ9L!#8Z~!#8Z0!#42%!zG4!#er/!s632!$hB%2O2S9^!%/B-!#7K;!s=9!#7WFE!#aK&!#8VA!srG!$F\-!,D?&O3S9_!t24uO8!%-fE!#IL9IQ80!ss/]!#9GO!$wj,8D!$m{'!w3%`!#4D-Q1EQ9`f3!yR&YQ1pf!$T<%2!#8p?S!#ti'Q1xf?p+03cO!$h;$!#7p~B212Hg02hlQ1t!{Bx9VQ9WQ9XQ!#6li!#tcJ82!#6Y\8mQ2>!$KB&!#6Q8!#tI'eO3S9!w?%!#6S~!#6S42!#6U8DO2S9!$}{'!#6U%b!#4o+O2e!#5b&M!#6P6NO3Q!#6K:NO3S9c!#6K+c!#6K5O!#6K$S!#X3%7r!tR%!{@$9P!#6D~!#6D4!#UkU!$u|+8@!yJP7zQ8D!yB9!$#x'c!#Yk~!#Yk~!~$~!~$E!#Yh19P!#An`!~;%1pf1!zN,!w~5Q!~2~!~2=!~08AO2S9d!$I}$!~0+d!u3,!~0-Q!~07R!~0>RO3S9e!~0,e!~06Se!#[4'g02jBS9f!ss/!#Xc$!sv$O2S9gQ9JQ25Q9gQ9N!s/'RQ28Q9g!$:2&S9hO4eQ!sn-!#VW&!#W&-hO4Q5gQ58Q58Q8[Q!#Yk$iQ4CO2S9jQ9j!tG$iQ4Cp-0f0!sM+p-0f1g02kKS9k!%et%59Q1<Q4C!$Mu+!tA$42!#Wr,f1O2!%UX$f!%Ss%o1si2p1kn200112K00012112o12pi2q1a!s?&q!s?'K12M!z+$qS9lQ59!tm%Q59!th%Q6?Q5XO4Q4>O4S9m!v>$j!sN7DQ1}O4!$l/+S9n!sS=?Q5Z!s{+o!sN=AQ1s!sN+p!sv@^!sN+q!x&$jO1S9rO3S9sO3S9tO3S9uO3S9vg02lPS9w!w/&!'-1$Q!%`8$6Wp,3FRf!%VF&!x0$x!#ij~q!$\mc!%Fr+!%A}$9yQ7=!%N~,!$Ve:2>!s['Q4@!%&&~!%&&0S9z!vn~!vn%!#KW>9^!$2=/9{!#<QC!%Cg`8r!#[z6X!#[z$|!wk'!#9GE9|Q51!#9?%B!t$'VO3S9}!#l7'!#JAH!v>'>Q7cf!yI$~!#7n&Qf1f2O2S:0!#TX&XO2S:!,]=+:!yD%!s1$0!sQ%2O2!#:05Of0!#[C+!#[/$3S:!#l_~!#l_-:Q!#6HB3m!#g<-:4!#U7$:5!%>B-O2S:6eQ!s&'5gQ9jQ9lQ9nQ9uQ!#3I'1pQ4dQ1}!v5%1QQ4kQ4dO!&vj,Q1~!%o\'2h!#5|'1S:7p,4FRs!%f$&:7!#EC~!#EC$!#3u`!#3e$9y!#3eM!u}+!$ik~!$ik0[p!&~B&!%oa+1w!%oa$:8O1S:9!s<%!sN%pQ2LQ1w!w|%6V!sc+S::!%K,+Q6_!s|,4X!#A1+:!#qM%::!&{u/Q6a!sV,2J!tN&2S:!$^W$!s7$!sa%>!sa$!%oK,Q6b!sa,:!$mQ&4d!%oG,Q6c!sI6::p,1S!sJ+4d!s;%Q1WQ!%rl$!sU%!us&Q!%rY'1wQ1x!%rN'!uq%<!uq0!sc+!up0<!up&<!up3!t:,!ud/<!ud&<!ud3!sU,!$p6'x!uc1!sH5:<!%r#-1x!s:'!ua$!'&A%!ua,4i!xU-k!ua%!'&f&:=!ua1!sc'!ua0!&x^%:=!ua4!t:+!ua/=!ua&=!ua4!sU+!xF+k!ua2!sH4:=Q4i!xD,k!s:&1W!#32%!~xF!$=q9!#8X$!$HD1{!s/&74!$HM0EO2!s@'2!s+$3Q8oO3!%jg'!$H]'!sv1!%kr&Q!%mK+z!sn374!sn7!$IM&!%k@+!$IL=7!s657Q1Wf6O2O4O4f2!%jy,!sn29!sc<7!sc&3!tA;8O4f7!t$,!#cP}50Q!#bD'S:>!#?|B8!%'4B!%_e$1Q2_O1O2S:?!t00!%k'\Q!%j~V9_!$|3/O6S:@!#SuI!$G_$B!uJ-^O2S:AQ7JO3Q9yO3!%jt'Q!%jo$9_!ut,!#G\%:BO3Q:!%jtM!s=;!w_E!#h4F!$M'$`O2S:!%ftH:C!x+k!w>L!vo$:AQ7D!w$9VO3Q:C!vp~!vpU5!vp$D!vp'8w!vF~!vF':A!v;7GO3Q:D!v;8!uZW\!#J5+7V!%gl$:E!#J{M:E!|7&!sl+\!s/'!|m$:B!u%%9yO3!u',!$$z,!$$|Zi2r4__x6!s4$ri2s4__x7!s4$!%_-$!$%@&!#:]=4XQ1Ef8Q2Jf7!#=30:8Q!%gt&S:F!#?@&QQ7b!#Hj-!#>U%f4!%ft$!#<V+!#>=+f8O2S:GQ2Jf8!t12!s}+pf7!%hv-1wf5O2f9!sw:9O2f=!sl4f9!sd,6O2f!#EU-!sa&pf6!%h8$:H!tB&!s3$!$2%+:I!uS1!sN$Q1Qf8f6!#K[-O2O!$+HF!#r\6!$+N4!-9o$s!#bk$!s+$jf0Q2JfF!#@Y%Gf8f?fFp,1Sf9f@fGf=f>fDfEfKfLO?!yB$!#J7$D!s+$!$x|$F!s+$Gi2t!'>S%!%^L$ti2u!s7&!sZ%u!#Io$i2v2r!%%'$vi2w2q!s2%wi2x3H!%^-%xi2y3H!%^M%yi2z3H!%^l%zi2{3H!%_3%{i2|2H!t+%|i2}2r!s>%}i2~2q!s2%~i302H!ta$30i312H!{Z$31i322H!{l$32i332H5!s2$3i342H4!s2$!%j;%!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!#R+@:4!%Lq8O2S:JeQ!s&'!#Qs+oQ9tQ!#^>2!%K8$!#^>'9xQ!#ZF~!#ZF?!#Z1~!#Z1=ZO2O3S:K!#64NK!#Z1'!#Y{Z!#Yq'!#Yh+ZO2S:L!~,,L!#Yh$!#Y^:Q!#YK~!#YKI:5!%Cz-O2S:MeQ!s&'!z8,pQ9s!z8+p!%oS'!z8-s!z8~!z82!#r_>!#Gx93!y'G82!#`6+!%Z+Q85!xb&84!xb%!%Yx~!%YxC!#3zA!%=A1O2S:NeQ!s&'!xc,qQ9r!#3u4I!#3u~!#3u~!#3uZ!$Cf'!yZG9U!#3_v^O2S:O!#3_+O!#3_~!#3_l^!yz0PeQ!s&'8P!yz%!%5_-g02m[S:Q!su&:4!#s<%9mQ9vO3S:RO3eQ!sF+!#g1&!#wn,:RO3Q4DQ4t!#sL$:SQ:RO2Q1IQ:Sg02naS:TQ1\g02ohQ9BQ2!#x?&8[!tx$25Q8[Q!&Zr%!#fe%UQ28Q8[O1!%5D$1!&9[-1!s/1!s5/a!%-n:!sk4!-4^1!s+%c!tK%V!sdD!sa%d!sHA!t12!s/%b!t&3!sf:!uO/!tB/j!sfM!sl;i!si9!sk,l!st:!&=%-k!se=L!sV7!&=b11Q1hO!w3$WO1S:XO1!svI2!sm1!s5$:W!sd7!v2?!s%$!xUI!s+22Q!tzS2!s/1!s2$5SO1S:Y!so7O!vgC2!s;4!t,/^O!vs$Z!t%;!t/I1!t26!sz`!t$/!s%$!us=O!&gL3!s$;Q28g030kO1O5S:[Q61Q54Q25Q23!s/18Q23!su%S:\!tv$>Q8[O1Q7nQ8[Q6E!#eY$!s<2!%n`':]!sD6C!sZ1!sJ8K!#ei$!s<&!uG/S:^g0320S:_Q1eQ8]Q9CQ2iQ1WQ5lO2Q9hO5O7S:`Q:RO3d!#6J$Q:TQ1\Q!u`+:\Q:^Q!sh58S!sh&S:aO7!sh$g033<p,2fx!sh,!se%!s_%9hp+03oQ8SQ5m!#8$$Q!,=6&3mQ1gg034G!v2$lO1S:bQ!#7[+C!#7i':U!s/&6?!sF,47O!#81,48!s409!s40:!s40=!s40>!s4/5u!s4+!&i&&!s4&E!s/'K!sT-y!sb0z!s40{!s40|!s40}!s40~!s4/60!s401!s40!#:s/63!s404!s405!s406!s40!vV06!vV06!vV06!vV06;!s40<O1!#<9+!s$aS:c!}%%5PS:d!#SA$9!tX&9=Q!$iQ'!$i@'!$i/'9AQ!$i813C!#30%8!#4`%eO4!sJ4!#~?%!sB8E!s=847!s=98!s=99!s=9:!s=9=!s=9>!s=85u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=860!s=9!w{962!s=93!s=94!s=95!s=96!s=9!y#96!y#96!y#96!y#96;!s=9<!s=%!$qH+!s$c!t0$GQ9I!s/'M!s/'QQ28Q9G!~:'!#H%%9GQ9G!#H%$!sD%Q!$Bb%jQ8[O2S:fQ59!s4%Q9qQ6K!u;%!s=0p!&ws+!sB4oQ6C!s=6n!sY>mQ6EO4Q28Q:f!#48/9S:gQ8U!#J}%4DQ58g036VS:hQ4t!%WN$2S:iQ59Q!s9,Q!s[$O4S:j!#K0%ig037_!#;f6aQ!%X>&8Q:jO3dQ55g038`S:kQ16f0O1Q1!'y&$!%W0%6f2O1f1f0!%]$'5<f3!+$1$<f!,BH%S:!+z>%!sI,2f1!sI%!$DT$!sc%6f3O1f!+19%!#jw$mQ:l!sB&4O1!t$$!&S`'39>!'{5%3f0n20!$H;&12!s-%0i352b2pB0135i362b1!s2$!#m#$MS:nQ!uM4:mpB1135!s+$6pB1!sO$of0Q1;Q1!%_v$eO1S:p!&%y&e!vt%!uM$!sK%!uO$Q1;Q:pO2O3d!&9r%_f6f5f4f3f2Q6UQ:SQ:R!s+$!#P?/40!$Gl-0O3i371l!u-$7f1Q:`f0O6ON!'/a-g039bS:q!sg+!#Q$+S:rg03:gQ:gO1S:s!wn%EQ2!u&$23Q!/#`$3;kg03=3Q8]g03>;O2Q:!$M9%:O3S:t!uX$!'/y+42!'/y4!tW%?>S:u!$KQ%nQ:rQ:gO4!'1R940!#Al%n!'1R3PQ7kQ!u2$@B!u2&vO2O1g03ADS:wQ:r!s_$g03BK!sG&xO!,F&&!#n<&!'1V$!'3+/!vD+1!$<Q/yQ!v:0!ug53!ug8Q!ub+oQ:y!ub@!,K~%3o!ub:yQ!uX%Q:wQ:y!sy&!uI9!'5ME42!t=%40!'5M7!s=&!'5M?44!'5MC!vq23!vq0z!vqC5!vqA41Q:z!vq@!+G<%41!vq:z!vq/z!sy&!vq3!u804!u80{Q:sf1!u851J!#5/$!u>&6!u>B2Q:{!u>@4!u>&2!u>11!u>'{!u>/{!sy&!u>1!y%G6!t5&4!y%94!y%F8!y%D!vi+6!%/F-:sf3!vf86!vf-9!vfB5!t$&7!wk0|!vy@7!uj&5!uj14!vy'|!vy/|!sP%!vy4!u+47!u+-:!u+B6!u+&8!u+0}!u+@8!u+&6!u+15!u+'}!u+/}!sP%!u+0!x}G:!t3&8!x}98!x}F<f1O2S:~!y$@!vZ2!xT$Q!sZ3!vQ09!vQ&;!vQ/;0!vQ@;!uD&9!uD18!vQ&;0!vQ-;0!sP%!vQ2!tP-:!tP&<!tP01!tP@!+-<%4!+-<19!tP'1!tP/1!sP%!tP-!wyG!,M<%4!,M<84!,M<E4!,M<D!u{+!%:s%4>!~$0!ux>?!tm&=!tm1<!%tX-4?!vq02!v3/2!sc%!v30!t89!+%-%4!+$o$S;3!t;+=Q1P!#Yo$;4!sH,O4S;5!'5C+!s{-!sa3!tv+@!tv06Q:b!tv+6!t#%28Q:dO1!t{DA!t{&?!v51>Q!tp%!s=%!+k]&ef0O1Q;5Q:nQ!#EM'mQ;4!#EE&l!#EE2m!#EE';4!#EE/!}&'!/Ib$lQ1NQ1O!s2%O2dO3Q;4O3Q6UQ1<Q;4!sQ$!u79C!u7&A!w4&7!u:+@f0!s?,O4i381bpB0138f1Q1mf0O6!s{;!,Id%4!,Id1?!{2&!,Id&g03CN!|#D!'~J%4!'~J84!'~JE4!'~J?f@Q8V!yN1!u{-!t4&A!t4-!#5E'@Q1oO2S;8Q20O3S;9!tL1=!tL&E!tL5S;:!}F$8VQ;9Q;:g03Ch!wr$8!zg0C!zg-g03DFQ:c!tC$!#R4$0f<Q1oO1!yV$<Q20O2S;;O6Q;9!xj&20!tz$IQ1<f0!tu$!x1%Q;;Q1JfA!ss$f0O6i391ApB213!u<&f:f1g03EJf1Q29Q29Q55f0O5O2i3:2Hr!sn$:!va$0!$KE$i3;3Hms!sk$!&xK$_i3<4__rc!s:$<!sY$;i3=4Hinv!s4$=!'@s$n211100001012!#OP%!t%$_i3>3Hf!t<%>!sSE?2HR!sR$?!sRC!xk&!sL&0!sL-122000i3@1e!u-$@i3A5Hacc!uQ%Ai3B4Hac!uK%Bi3C4Hsok!s4$Ci3D3Hfb!s3$Di3E3Hv!s3%Ei3F5Hpin!sk%Fi3G4Hsc1!s4$Gi3H4Hsc0!s4$H!'XIFh!{|%3f!{|8!s=&!{|@3j!#8}@ei3I3Q3!#Si$Ii3J2_H!s2$J!vS+0!vy5!xd%K3_H7!sS$Ki3L4Q2!w<%3L!w67!x01M4Q19!tC%M!x^EN3_H6!sS$N!t%EO3_H5!sS$O!t$EP3_H4!sS$P!sSEQ3_H!|h%Q!tUER3_H!uW%R!sSES3_H!#X$$S!tUET3_H!w/%T!t$Cp!x80!sy7!x8%U3C4!zU%U!s+%i3V3MZm!s3$Vi3W2T!$?V$W!uH%i3X2A!wX%X!y>?!u#%Y2A!wW%Y!sRC!uy1!sL@!urR!wB=Z2A!wA%Z!sRE[2A!w@%[!sR?2!tL'Ri3\3SST!s3$\!t,E]3SPB!sS$]!uTHS!sLH!vHl^3SSS!sS$^!sSE_3RTC!sS$_!vJHQi3`2MP!s2$`!t,Ea2M!tY%a!uTHR!vn~!vn\b3Hsc!sS$b!sS'!}Y=c2H!vm%ci3d3HG!#;G$di3e2MF!s2$e!t@Ef3HAG!sS$f!sSEg3HRD!sS$g!sSEh3HR!tn%h!sSC!sF+!~=?P!sLHQ!sLHR!sLH!xk~!xk1!x>%i3HS!#9C$ii3j3HRZ!s3$j!tzCi3k2H!#3'$k!yL+!#=9;l3HHIpB213li3m3Hfl!s3$mi3n3HFK!s3$ni3o3HKF!s3$oi3p3HIN!t/$pi3q4HOU!#4o$q!tiEr5Hstrm!sU$r!yKEs3H!#5F%s!sSEt3HH!zM%t!sSEu3HPV!sS$u!sSEv2H!#:v$v!sREw2H!#3~$w!sREx3Hsp!sS$x!x~Ey4H17!#<A$yi3z4HSPL!s4$z!w=E{4HFRM!sT${!sT?!t8%|3Hp!sa$3|i3}2P!#@4$}i3~4HFR!zR%~i403HAFpB0140i413HDI!s3$1i425regs!si$42i431Y!s1$!&1p$Li442m1!s8$4i454regs!s4$5o").
Qed.

End Walk.
End FXG.
