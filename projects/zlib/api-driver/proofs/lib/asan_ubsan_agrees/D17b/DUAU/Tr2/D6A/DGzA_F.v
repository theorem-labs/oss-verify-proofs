(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 af853f63dedb07beb11032a8ec825df0 *)
(* BOTH image (ASan + UBSan) twin of              (the ASan template, unit-d           ), by seat A2
   (             ; the text passed from seat C by           's word of                  ), a re-walk on the both
   code (both-patched.dis e786d02d, deflate at deflate+0x0, frame 256): deflate() EXTRA_STATE, after the first trip's
   flush_pending CALL returns (deflate+0x1748 = f + 0x1748; the ASan image had the flush inline): output still pending ->
   the shared `last_flush := -1; return Z_OK` block (deflate+0x2bf8 = f + 0x2bf8) [exA_ret], and that block to the
   epilogue [exA_retE]; none -> the copy loop's re-entry (deflate+0x17c0 = f + 0x17c0) [exA_re0]. The first-trip twins of
   Both/D6A/DGzA_N's l4_ret (the loop's flush). Kit: DGzA_1's with the both edits (frame 256, HKW 112, DGzA_9's
   one-window frame_spillD, no SPLD144 / frame144). *)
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
Ltac2 kr_t_DGzA_F () := KReplay.lz_vm "#$sKC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF6a!w_25Logic3and!vJp!uJ+5FRMSD!t$w4SPL!t#x7SPLD176!vH82eq00C8!zy[PropExec4getrK!|UD!}j>1Z!}c/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!sC=addC!zM8notI!up?0C!#3Cw:ds_pending!w?@1!uI<2le!sB>t!v%=pow!#4Yw<region_facts!x__8DSLayout8p_windo!xc>mul!wgy9ds_w_size!uAh6p_prev!srkhead!uny<ds_hash!uqm=p!{P'_buf!u+y>ds_lit_buf!wyostrm!sr`Z!sr'zp_ou!}K=6of_natC!#@Y;length!#4:ycs_out_rev!t/y7ds!vi%!zpycs_avail!w$$!wtg5zp_in!t|l6ZIface7arr_len!u|y8cs_input!#?29x00I!v:[4LibA5ExecF7mstepsF!#CIo6Segs6a8s6a_segs!#A'emkst!tpu7s6a_rom!#K9;4bool00!zD_9!#@}$Tac6reg_inK!t;<list!#By3!sF31K!t{A2!#>Kw5dsh_K!#J{x6dka_fr!u-x9dsh_flush!u2~hiC;!t'h7!#4^$A:HIGHMEM_LO!z9_7BitsLib2BR!#R'xFd!s~yRZ!#D3}!#EX$!#;_{p!#<e~!#DW$!y%^6MemRel5cells!#3P;3na!#47>!sE$1!#<>wge!#>1h;zsl_scalars!swh9zsl!#=#$!{Yn!xM$BlkApi6a:zsl_outA!#Zco!|d,6RZmisc!t&x3CST!v6{5rod6a!{[f9!s7$_o!x1p!uz-GDo!ttf6mappedK!#d4B2!#8hf6BR!#H4c!#Mv&;d!}%j!sw':dsl_arrays!#3rk9TreeM!s0$tree_len!t{i9dsl_pendA!suh8dsl_SIZE!#c,nRtCellsA9rt_c!s0$!#@FjShadowA4shz!#GS\3D6S3DS68ds6!ur%!#7_f8z!vh'!ubq3shz!syj6StackA8stk_!v`$!xbi5AUB218Ck6aStmt<ck_tabs!t1o!#G414rwin!t%y!#bl%s_amem!#H=q8amem_rng!#8fw8!#7w$_iC4!#[t%9micromega;ZifyClasses;rew_iff_rev!#iR2Peano2lt!siB5mkrelI!#C>?0!#]K24Znat5Nat2Z6inj_lt!#m372eq!#i44!sb-9is_nonneg!ts69SatDivModCZ_div!sP&!sW'!#g5;div!sC<>pow_po!tD'I!#o8<0!sj<:pow!sf+!u+4:ZM!w+,!s_$!y&$!#zA=!#TQ$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#YlA1!sxA=!sx0C!xo<4find!#g\;3fs!#gy,5Lists7ListDef3nth!x;=prod0!#=0`@!#Hb,_free3ZRFK!t@A1!uA=snd!#y^@;bv_unsigne!#Vdn4DS6a<ds6a!#o+&!#I&e4cellK!w`:6Forall02I!t7_!#a|$8sidecond!#br`!st+c_deno!#Iv_!#cf+3mkE!x_=app!t5i6NoVals!ssi2F!#f[i3F0'K!xOo5!st_!$&B,4expr02!stp3!stp:!stp1!wLp1K!$;p?5Instr;branch_!sXZ2!z@i=symex_read_le!$/D78eq_ind_r!#zW<modulo!sF<9mod_small!sI<7div_mod!sG<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#Gl@9and_morph!sOB6eq_iff!w19!#I@$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#J>DappK!#@9?!#Fh/2!#BpC5Psatz06!sOK!sxL4!#D^=3Pol!$:@A3!t6K5!sOK7!vVN1!#Ix?3!sD@2!#IxE8!sJF5!#GtH3!#HfD!t`G7!t<I!#I|E!t_F5!t_F6!smE7!sIE4!t8F3!#Q175False!#P:3!#SS%or!$CRf3rdnC!#<'h2!#hAE1!$PE:?!s<26BvBase=bytes_le_to_Z!#YSn!#_j$Sym6sh0_rd!#HJB1!#GTe9scs!#GUn=!tj%_of_rev!#Yj73and!u2a!t=,7pins_okI!#BKn0!z<kvv!u\i8vb_go!#J=k8f!sup7rg!su$!#Ope6!#d>$00K!srm!|4g7flat_ok!sqf6sok_ok!#3>m6DGzA_F:sh_top_leS!y=j!xF&!y=]!$<A,6acc_in!sqg<rng_acc_litZ!ua_7!ua%F7accs!xLb!sr'8run_accs!{$f3cfg01!|ef5aview!$=Hj;entry!$aG$!vQg<symexF!#bp%!ude9sym!$c5%!v[g6s!uf$!$E0]!ti8!#^%f3run!$Zv=N00!#bl@5bv_eq!#5vfregs!#5vj_reg!#:9jchanged!stjsr_pi!$&9`!}H'sr_id!vMginv!w?i4s_pc!snf9mem!#E$d!vF+_log!#wa9x!#Dtj:!$KJ$_sub".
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

(* BOTH image: the stops of this text's three walks: the copy loop's re-entry (deflate+0x17c0 = f + 0x17c0), the shared
   `last_flush := -1; return Z_OK` block (deflate+0x2bf8 = f + 0x2bf8), the epilogue (deflate+0x2c08 = f + 0x2c08 = pc_epiA), and
   the three callees of the both EXTRA code (none is reached by these walks) *)
Definition dgCC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x17c0)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2bf8)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c08));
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
    (SP + 152 .. 248) and the spill cells (SP + 56 .. 144) stay. THE FORM OF Both/D6A/DGzA_9 (ruled          ) *)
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
(* BOTH image: the three walks of this text read none of EXTRA's own spill cells (DGzA_9's EXSP0 / EXSP1): the
   template's three abbreviations of them have no use here *)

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

(** * After the first trip's flush_pending, output still pending: on to the shared `last_flush := -1; return Z_OK`
    block (the loop's flush goes there too: DGzA_N's l4_ret).
    BOTH image (both-patched.dis: flush_pending's return deflate+0x1748 = f + 0x1748 .. `deflate+0x1750: beqz a0,deflate+0x1758` TAKEN (the
    shadow byte of &s->pending), `deflate+0x175c: beqz a0,deflate+0x17c0` NOT taken (pending <> 0), deflate+0x1760 .. `deflate+0x1768: bnez a0,deflate+0x1770`
    NOT taken (the shadow byte of &s->last_flush), `deflate+0x176c: j deflate+0x2bf8`): the shadow address of &s->pending comes from
    SP + 136 and that of &s->last_flush from SP + 72 (SPLD); &s->pending is s0 (x8), a register on both where the
    template reads it from the frame. The walk ends AT the shared block deflate+0x2bf8 = f + 0x2bf8, which loads
    &s->last_flush itself: no register is handed on (the template hands a2 = &s->last_flush to its shared +0x147c).
    The same instructions from deflate+0x1758 on as DGzA_N's l4_ret (the loop's flush joins at deflate+0x1760) *)
Lemma exA_ret : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y <> 0 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y < 2 ^ 63 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1748)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2bf8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRs FRsd G HH HKW.
  ltac2:(KReplay.run1z (kr_t_DGzA_F ()) [] "#0N%p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1000S1AQ1Ag003nQ1=g005TS1Bp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006lS1Cf3f2f1O<g008JS1D!sY>Q1Cf3O8g009eS1Eg00:@S1F!sF$f4f2O3Q!s<$;ZS1G!sn,5flush!sL&O5g00=3S1H!sG%!s;%3O2O2g00>OS1I!us%>iS1Jf7g00@0S1KQ!vz$@SS1L!vh/Mg00A1S1Ng00AMS1OQ15Q1MO2dO3!sx$B0S1Pg00C:S1Q!t=$Q!sh&2Q1:!sk%RO1S1SO2S1TO1S1UO3Q!tT$Q1Jf8Q!tJ$!s[$8O1S1VQ1NQ!t6&V!t6&Q!t1%WS1Wp,1S!t0-2Q!y/%X!t8%YO1S1ZO2S1[O1S1\O3g00D4S1]Q1Ig00DMS1^g00DkS1_f6O1g00FLS1`O3O1!v{%FjS1aQ1`Q1_f7O1!u[$GFS1b!s7&g00GbS1cQ1M!tV$1!s%1!vV&dO1S1e!s2%fO1S1gO2S1h!wM&H?!y[C!xB+ra!y5/p,2HHO<Q1E!s%$ap,1K!sF$O2S1i!s7$!wH$!t7$S1j!sO+Q1`p,!wJ%k!s5$!vg62!u7$!s+/1!v|&lO1S1mO1!s$3S1nO2S1o!t?$S1!tT$q!tB'bQ1`g00IaS1rp,1pO1O2!tI%Q!s7'g00JoS1sQ!y~$KLS1t!uv$O1O2S1uO2!u@+v!u@/g00LlS1w!s|3!s7&Q!s`0x!s`2N8S1y!s`3!s7&Q!tY'ODS1z!tY-{!sw-|!sw2PgS1}!sw'S1~!sz'}!sz+g00R:S20!sw&!w<$!yq$S2!s'$!t&%S23O2S24!t,2S_S25!t,+26!t,&!s:'!x14dO1S27O1S28O1S29!wn$2:O2S2;!t6&<O2S2=!t62TkS2>!zA$!v7-!s8+Q1Wg00V7S2?g00VWS2@Q!|X$W7g00XXS2A!vM'!tu$BO1S2Cg00Z6Q!sA2DO2S2E!vm'2F!tS/[YS2G!tS-b!tS$!s8'g00\dS2H!tH%^<!t$3IO2S2J!t$+KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2!tM$jQ2Rg00_[S2SQ1=!s%$Eg00`5S2Tg00aCS2Up,3RNGg00b^S2Vp,2fxf>Q1KQ1;!|W:!|`22!|f-!s/%!wn$WO1S2!#4o$2Y!|i+2Z!|~5O1S2[Q1NO3S2\f<g00ceS2]O5Q!t^'0!t^:!t[2!tR-!tA,!t2,^!s51_!tA&`f<Q2]O5O4Q16Q15O1S2a!#6W$e?S2bg00e_S2cf0g00flS2dQ2a!#8-,XO1!sp$g00gLS2eQ2aO1O3S2fO2g00glS2gO3S2h!#8m+2f!xH$iQ1Jf@f1O2O3!#=2$i201rpB1120O2i211RpB0121O2f0!x>%!xG$qQ2QQ!xB-Q2TQ!x8'!vS+BQ2\f@Q!vg22`!s:&O4Q2aQ!td+!t[%D!t[/!tV'!tQ/!tH$1EQ1vQ2P!tQDFQ2\fD!tQ6D!tQ=H!tQC!tH$1EQ1xQ2O!tQDJQ2\fH!tQ6H!tQ=L!tQC!tH$1EQ1|Q2N!tQDNQ2\fL!tQ6L!tQ=P!tQC!tH$1EQ24Q2M!tQDRQ2\fP!tQ6P!tQ=T!tQB!tH%1EQ2=Q2L!tQDVQ2\fT!tQ6T!tQ=X!tQC!tH$1EQ2FQ2K!tQDZQ2\fX!tQ6X!tQ=\!tQCFQ2Kg00hL!#A3e!#C$$C!#:G%Cp,1K!#B:%ig!t,^AO<Q1b!sw+g00kD!t|j!sO'O2S2jQ1a!s6'Q1L!#BD$2kO2S2l!tD$lc!u;cEQ1ag00n@Q!#He%!uH%S2m!vR$!#DV%!#FD-mO1S2nO1S2oO2S2pO2S2qO2f[Q!#LbKQ1Cf_f^f]!tP$g00oZS2rQ2U!#:-?!#:1-1!#:=0!sA%!#Gz$2sO1S2tO1S2u!#:O2v!s71!s;%w!tD:!#;=$vO1S2x!s\5y!tz<!sT7zg010a!v1>O6S2{!vW1Q21f_f^O;!vB$129S2|!w#N`f_g013QS2}f^O1g0151S2~!s2&6OS30f^O1Q2Af^O1O?!xz$IQ1^Q1t!s?$!#H3+3!sB-z!sB%z!sB-!s?$2!st&!#F<&!#PZ$O2!#3JCcQ2\fa!#3J5a!#3J<e!#3JB!yc$2wQ2yQ2zQ!vx7af`!vx$Q!vsPcfbQ2}faO1Q2~!s,$30!s4%Afa!vd4a!vd>a!vd;a!vd8!twSdfcQ2}fb!tw%b!tw%!s4$Afb!tw4b!tw>b!tw;b!tw5!x[DgQ2\fe!x[6e!x[=i!x[C!v6OffeQ2}fd!v6%d!v6%!s4$Afd!v64e!v6>e!v6;e!v65f1!ttQhfgQ2}ff!tt%f!tt%!s4$Aff!tt&g017mS31Q2Ufh!#S1'Q1LQ13!~A$96S32g019US33O1Q2H!to$}fg!#WU$1:4S34!s:/O7Q1EQ!sy+!#S-'MQ32!s%$!#6`$35!sr'~!s^%Q!sm&~!sm8y!sm-!s`'30!s`0!s5'!s`$g01;LS36!se%!#Qw&!vH&1SQ2A!sS$6!sQ%<]S37!sQ$!sH$!sD'4!sD%=lS38!sA2!#^\$1?OS39!wZNifh!sh'<g01@kS3:!sL$!v]&!uu&!uB&!sQ'5!}v%!#5bIlQ2\fj!|,6j!|,=n!|,B!wN%j!y84!x?'!y-,i!x:/!s5&!x:/k!y%1!xt-j!xt1j!s`6!xt:j!xt1!s`/!xo$k!xo9j!xo&Q!xj%k!xO+j!xj&Q38!s<2!}t$!x`Plfk!sc'<Q!x[-j!x[%j!x[%!s4$!sL%!x[1!ut+l!vV<k!vV1k!vV3l!vV<k!vV1k!vV3l!vV9k!vV1l!v@+k!vV-!s<1!vVUmfl!sc'!vV0k!vV%k!vV%!s4$!sL%5!|1NpQ2\fn!|16n!|1=r!|1Hn!wm<m!wm1m!wm3o!wm<n!wm1n!wm3o!wm9n!wm1o!wW+n!wm-!s<1!wmUpfo!sc'!wm0n!wm%n!wm%!s4$!sL%5!{C7p!ur<o!ur1o!ur3p!ur9o!ur1p!u\+o!ur-!s<1!urUqf!sc+!ur0o!ur%o!ur%!s4$!sL%5!z_LtQ2\fr!z_6r!z_=v!z_Hr!w1<q!w11q!w13s!w19r!w11s!vs+r!w1-!s<1!w1Utfs!sc'!w10r!w1%r!w1%!s4$!sL%5!y{0!u6$t!u69s!u61t!tx+s!u6-!s<1!u6Uuft!sc'!u60s!u6%s!u6%!s4$!sL%5!y?JxQ2\fv!y?6v!y?=z!y?C!vM$v!vM9u!vM1w!v7+v!vM-!s<1!vMUxfw!sc'!vM0v!vM%v!vM%!s4$!sL%5!x[-!tf$x!tP+w!tf-!s<1!tfUyfx!sc'!tf0w!tf%w!tf%!s4$!sL%5!x3H|Q2\fz!x36z!x3=~!x3C!u}$z!ug+y!u}-{!s<+z!u}X|f{!sc'!u}0z!u}%z!u}%!s4$!sL%5!wc+8f|!tK+{!tKX}f|!sc'!tK0{!tK%{!tK%!s4$!sL%5!wHEp+01AQ2\f~!wK6~!wK<p+01C!wNC8f~!uh+}!uhW!tk$p+01@Q2Af~!un3~!un%~!un%!s4$!sL%5!w9&!t9RB!v'&!tA%!t<2!s:&Q2~!s0'30!s:+!sX+5!w6GEQ2\!v_$!w95!s=,!w<;G!w<C!ukRD!tA&!u9$B!uk$1Eg01BDS3;!sG$O1Q1E!s{&!s6+g01CbS3<g01DoS3=!t7A!t,&CO1O8!ux$!so%!#PY%FHS3>!s8$Q2mp,1KO3Q1<Q1]!ur$@!u@%f0O1g01GRS3?Q1?O1S3@O3O1S3A!sP,+01Ff1O1Q!sB%!vC%i221x!vH$!#;_&!xD1D!xD+D!xD+D!xD+D!xDKI!xD&G!xD9G!xD@K!xD?!s<%f0Q!wW%F!wW2G!s6$Q3<Q!wMJF!wM'H!se%!}N%>!tt&!wH-!vy2I!vy4!vt0!tb/H!tbSG!tb'I!se%!tb-H!tb?J!tb>!xV2H!xV+H!xV+H!xV+H!xVKM!xV&K!xV9K!xV@O!xVG!ve,J!veSJ!ve'L!tZ$!ve/K!ve?M!ve?!tPPK!tP'!u7$L!tP/L!tP?N!tP<!x52L!x5+L!x5+L!x5+L!x5KQ!x5&O!x59O!x5@S!}eI!vSLM!vS'O!v%$!vS/O!vS?Q!vS=!sg+P!sg?R!sg:!w:2P!w:+P!w:+P!w:+P!w:KU!w:&S!w:9S!w:@W!w:I!uj$R!uj?U!ujIS!uj+S!uj+S!uj+SO1O5g01H4!#p9B!tA$p+01Tfb!#<K&I?S3B!s_/!sK%!yA'+01TO8!sQ%JPS3CQ2U!sH,!sD$!#ew%K`S3D!s8%!#=+%M=S3E!sV-p!sV,Q3<!to,+0!$Ch$!y='!t&$g01NLS3F!s?0!$;j+21!vo8W!#8f?O!#QE-!uk4V!uk/U!uk$Q!uf+V!uf'U!u6&!ua$U!#5k%E!sL-p!sL/!u\1V!uC/!sx$Q!uW1V!uWDX!uWF!{fGZ!{f&X!{f9X!{f@!$+#B!vz5X!vz/W!vz2Y!vz'X!vz/X!vz2Y!se'X!vz8Y!vf/Y!vz6Y!vzD[!vzG!u//Z!u/'Y!u//Y!u/2Z!u/'Y!u/8Z!ts/Z!u/6Z!u/D\!u/D!y%G^!y%&\!y%9\!y%@`!y%C!vR'\!vR'[!vR/\!vR2]!vR'\!vR8]!v>/]!vR6]!vRD_!vRE!tl+]!tl2^!tl']!tl8^!tX/^!tl6^!tlD`!tlB!x>Gb!x>&`!x>9`!x>@d!x>C!v7$_!v72a!v7'`!v78a!u{/a!v76a!v7Dc!v7C!t]/b!t]'a!t]8b!tI/b!t]6b!t]Dd!#KN@!wlFf!wl&d!wl9d!wl@h!wlC!v$'d!v$'c!v$8e!ul/e!v$6e!v$Dg!#NPB!tB3f!t-/f!tB6f!tBDh!#JI>!wBFj!wB&h!wB9h!wB@l!wBC!ue1h!uQ/i!ue6i!ueDk!#M0B!sn$j!t&6j!t&Dl!#I5<!vgFn!vg&l!vg9l!vg?20!vgC!u9$l!uM6m!uMDo!#K\En!slC!tp$!#Hu7!v9E22!v9%20!v98!s=&!v9;4!v9G20!u7D3!u7:!uu&!$h1A!u=$!#I{&OZS3G!sz$!#I]&Q8S3H!#3n$23p!#I1$RLS3I!#3q%!sB+!$-7,u!sB5w!sB>!#v''{!sB5!uq-!sB3!#pJ&g01SVS3J!sG%1^!s%$a!$]B+f1O2S3K!$]Y$!$V@%3LQ2EO2S3M!$bw$f2O2S3Ng01TdS3O!t2&8f4f3O4!vr%S3P!v{+000i234len'!w1$3i242P!s2%4!vV%V7S3Q!u>,!$j&&CO2S3R!s6$!wD$O2S3SO!sZ&WNS3T!wD,!uB-G!uB0UQ1aQ3LQ2JO2S3VQ!th1!t`%!tZ/Y1S3W!wk5!|z%W!w05!s?0!$a&+2DO3!vM%Q2IO2S3X!sK&4!to,Q2I!{8'!#BJ+!s$3!|hG7!|h&5!|h95!|h@9!|hC!{J$5!#@n%!yi'6!#43$!{@36!{@>6!{@>6!{@>6!{@>6!$fK+!{;13KQ3MQ3NQ!z_+;!z_1Y!xu>Q!zL+6Q3RQ!z3&Q!z-%6!z-/3UQ3VQ!ssBW!v853!s?0!ye96!ye3!yZ+7!yZS!vQ/7!x$97!x$>7!x$>7!x$>7!x$>7!x$M<!x$1Z!x$H7!x$57!x$6Z!x$E7!x$;7!x$;7!x$<8!x$P!~ZG;!~Z&9!~Z99!~Z@=!~ZC!wt'9!yK9:!yK>:!yK>:!yK>:!yK>:!yKM?!yK1[!yKH:!yK5:!yK6[!yKE:!yK;:!yK;:!yK<;!yKQ!vO/;!wg>;!wg>;!wg>;!wg>;!wgM@!wg1\!wgH;!wg5;!wg6\!wgE;!wg;;!wg;;!wg<<!wgN!~2G?!~2&=!~29=!~2@A!~2K=!y2>>!y2>>!y2>>!y2>>!y2MC!y21]!y2H>!y25>!y26]!y2E>!y2;>!y2;>!y2<?!y2O!vM/?!wI>?!wI>?!wI>?!wIMD!wI1^!wIH?!wI5?!wI6^!wIE?!wI;?!wI;?!wI<@!wIL!}SGC!}S&A!}S9A!}S@E!}SKA!xl>B!xl>B!xl>B!xlMG!xl1_!xlHB!xl5B!xl6_!xlEB!xl;B!xl;B!xl<C!xlM!vK/C!w'>C!w'>C!w'MH!w'1`!w'HC!w'5C!w'6`!w'EC!w';C!w';C!w'<D!w'J!|oGG!|o&E!|o9E!|o@I!|oKE!xN>F!xN>F!xNMK!xN1a!xNHF!xN5F!xN6a!xNEF!xN;F!xN;F!xN<G!xNK!vI/G!ve>G!veML!ve1b!veHG!ve5G!ve6b!veEG!ve;G!ve;G!ve<H!veH!|3GK!|3&I!|39I!|3@M!|3KI!x0>J!x0MO!x01c!x0HJ!x05J!x06c!x0EJ!x0;J!x0;J!x0<K!x0I!vG/K!vGMP!vG1d!vGHK!vG5K!vG6d!vGEK!vG;K!vG;K!vG<L!vGF!{OGO!{O&M!{O9M!{O@Q!{OKM!wjMS!wj1e!wjHN!wj5N!wj6e!wjEN!wj;N!wj;N!wj<O!wjFg01Z!%9+^A!$;e&[oS3f!$=Y&2S3g!tp$!#{5%IO2S3h!s8%!uW02S3i!s='!%Pr-S3j!s='!#=],2S3k!s='!v'-2S3l!s=&!xU/2S3m!s:$!v=/2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3t!~=&gQ3t!{#GT!{#&R!{#9R!{#@V!{#C!tT$1EQ3hQ3s!t]GX!t]&V!t]9V!t]@Z!t]C!tT$1EQ3iQ3r!t]G\!t]&Z!t]9Z!t]@^!t]C!tT$1EQ3jQ3q!t]G`!t]&^!t]9^!t]@b!t]C!tT$1EQ3kQ3p!t]Gd!t]&b!t]9b!t]@f!t]C!tT$1EQ3lQ3o!t]Gh!t]&f!t]9f!t]@j!t]C!tT$1EQ3mQ3n!t]Gl!t]&j!t]9j!t]@!%+QCmQ3ng01]G!#5S]H!%2C&!s%%5O1S3uO1S3vO1S3wO1S3xg01^eS3yg01_PS3zQ3x!sV'xO1S3{O1S3|O!%Z0$LQ2sO1S3}Q1VO2S3~g01_hS40g01`MS41Q1^Q3zQ2?Q1bg01`l!su$}g01aNS42!sE$}O2Q3|Q1VQ!s7%!sq$43O<g01ahQ2BO1S44!%I_%2CO2S45g01bMS4!#vn,!%F?/!%4s$47O2S48O2S49Q!%^m%`Q!s7%:!%\W&1c>S4!#gN,48O2O2!#;?-S4<g01c[S4=!t1$gO2S4>!#|<%1MO2S4?!%KM&g!v7&`Q1h!sl3@!sK'!sY$Ag01dCS4Bg01d_S4C!t&%f1O3pB0000i252Ha!xq$5S4DQ4AQ4B!si'!t'/!sF$EQ!tl%!uj%FQ!ta+47!ta+!up%G!td1H!t#&!tO%47!tO,!tI'I!sH':!tA1J!tA&2oO2S4K!tA,2o!tA+2p!u|3L!t>02o!t>5M!ua0!sh0!sF$NQ4!#~,$!uF%OQ1kQ!x>'Q4;!sA-P!tK3QQ4!#z~,!sK%RQ1~!sf/!sF1!sh3S!sh$QQ22!%6c&O2S4T!sr&U!sl'TO2!sz0!sH&!st3V!st';!st/W!st&X!sf'W!st3W!st8Y!st&1o!st/Z!st&[!sf'Z!st3!sH'\!sw3]!w0%G!sF&^!sZ%p,1G!si1!sJ+!sg3_!t`'W!sI$!%Me%Y!}T%`O!vb0a!t4&b!s}'a!tv3a!t28cQ2eg01eCS4dO1g01eoS4eQ!s3&fOS4fQ1!%M$$fmS4g!s3'gKS4hg01goS4i!s;'hZS4jg01i9S4kQ4kg01iYS4lg01j9S4mQ1^g01jdS4n!#4j&S4og01kGS4pQ!s<%!#4o$qO4g01knS4rO7g01lNQ!t6&Q4lO2S4sg01m0f0f2Q42Q2bg01mbS4tO2S4uQ1I!s9%nBf0f2O2Q4tO3dg01n!t2%`f1O3O4S4vi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q3~f0i297__arith!s<$9i2:7__sat64!s7$:i2;!s7&5!s7$;i2<!s7&6!s7$<i2=!s7&7!s7$=i2>!s7&8!s7$>i2?!s7&9!s7$?i2@!s7%70!s7$@i2A!s7&1!s7$Ai2B!s7&2!s7$Bi2C!s7&3!s7$Ci2D!s7&!tx%Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H4cstr!s4$HO4O>Q3>!#<A$g01oMS4w!#Lx$g01ojg020FS4x!s9%O2Q3xg020fp,1K!#<p$!#<U$!#<u,O6g0228S4y!#Mh%1`Q1`O4O4S4zO3g022XS4{!sC&4zO3O3Q1!%[i&!#:'&g0235S4|Q1;f0O2S4}!#6W$4}Q2;O2O2S4!$hs$f1f2f1f0O2O2i2I2HxpB012I!s+$2Q1<Q4~!$>v/!$Au1!sQ$1122g023_p+02n!#?A'+02mp+01FO5g025<S50!#PT%nQ1[Q3|Q1!sX$mO1O5!#@w$1EQ!&$:%!t:$!sD%3!s=$!&$;8!sM$O5Q!&$9,!s9%!%Q%$!sv030!tJ$!svC30!sv430O3!#U<G34!#CQ$32!#CQ7!s=&!#CQ936!#CQA!uA-2!td&!uAB3!uA53!&%C$!s]@4!s]54O3!uvG8!uv&6!uv96!uv@:!uvC!u$=6!u$57O3f1Q1EQ!z5'38Q1WQ3RQ1LQ29O1O2S51!zE$WQ4;!%{W3!sH&2!#9T$53!%a@<!s%;1!s%@f!%a@2!s$CS54!s,%5O2S5!uh$!uS91:O1S57O2S58Q3|Q52!sR>!ty$!%y1%59O1S5:O2S5;!v7/p,!&'n/1Q2W!ta'<O1S5=O2S5>!vG&?Q!to%@!tC:4`O2S5A!tg$>!tgC12Q1l!t:'B!wX%C!ti%!tc%VO2S5D!smF2t!sk%E!st$2S5F!uX,5D!u2&G!u2&H!tfG1!#L2$5I!wi+2S5J!yg:!tv$K!t5&L!t5&M!t5:2!wI$N!vA$K!tYG!&2D$5O!tT'PQ3|!%mC'!uAH18O1S5Q!z&,RO2S5S!uD-[!u3&T!u3&UO5!s|;5!&+`$5!uk$WQ3|!v#+!%Re0!s$'!to09Q!}L%!{H49Q!{5:9Q!zm%!z149Q!y~:9Q!y\%!yP49Q!y-%!xp49Q!xI%!wz49Q!wo:9Q!wM?9Q!v{%!ve19Q!vME!#7,F=!#7,%;!#7,8;!#7,??!#7,A!t|+;!wp;<!wp;<!wp;<!wp;<!wp;<!wp;<!wp;<!wp;<!wp@<!wp8<!wpG!sm/=!v2;=!v2;=!v2;=!v2;=!v2;=!v2;=!v2;=!v2@=!v28=!v2D!zzGA!zz&?!zz9?!zz@C!zzK?!wU;@!wU;@!wU;@!wU;@!wU;@!wU;@!wU;@!wU@@!wU8@!wUE!sk/A!uo;A!uo;A!uo;A!uo;A!uo;A!uo;A!uo@A!uo8A!uoB!zDG!%FE%3!%FE83!%FE?3G!zDKC!w:;D!w:;D!w:;D!w:;D!w:;D!w:;D!w:@D!w:8D!w:C!si/E!uT;E!uT;E!uT;E!uT;E!uT;E!uT@E!uT8E!uT@!yfG!%Gg%3!%Gg83!%Gg?3K!yfKG!vw;H!vw;H!vw;H!vw;H!vw;H!vw@H!vw8H!vwA!sg/I!u9;I!u9;I!u9;I!u9;I!u9@I!u98I!u9>!y0G!%HA%3!%HA83!%HA?3O!y0KK!v\;L!v\;L!v\;L!v\;L!v\@L!v\8L!v\?!se/M!tv;M!tv;M!tv;M!tv@M!tv8M!tv<!xRG!%H^%3!%H^83!%H^?3S!xRKO!vA;P!vA;P!vA;P!vA@P!vA8P!vA=!sc/Q!t[;Q!t[;Q!t[@Q!t[8Q!t[:!wtG!%I@%3!%I@83!%I@?3W!wtKS!u~;T!u~;T!u~@T!u~8T!u~;!sa/U!t@;U!t@@U!t@8U!t@8!w>GY!w>&W!w>9W!w>@[!w>KW!uc;X!uc@X!uc8X!uc9!s_/Y!s}@Y!s}8Y!s}6!v`G]!v`&[!v`9[!v`@_!v`K[!uH@\!uH8\!uH7!s]/]!s]8]!s]4!u}Ga!u}&_!u}9_!u}@c!u}K_!u$8`!u$4g026DS5Xg026eS5Yg0283S5Z!sW&ag029?S5[!tK$g02:IS5\Q1^Q2dQ!%Cs%!s0$Q1T!s9'!w?%!s=&!t8'!sL'_!tU$O1Q2eQ1^O1O3!s$'g02:fS5]!s0$<3S5^g02=<S5_O4S5`O3S5ag02>FS5bg02?TS5c!$1p0!s%b|O1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5!tK$}Q5RQ3|g02@bS5~g02B0S60Q5~Q5cQ!sO$61g02C>S62Q1ZO1O2S63!$/E$64Q62Q55O1S65O2S66O4S67Q2dQ5YQ5bQ64Q55!u`$3O1Q62Q1`O1O4S68!sJ%g02DLS69Q4tg02EZS6:!sL'!sT/;!sx-1Q1Z!y|$!wP-!uA$6<O1S6=O1S6>O1S6?O4S6@!s`&69Q2gQ6:Q6?!t#/A!t#,5}Q5:!t#$~Q!uv%6!tR$5=O1O2!uf&BQ!u^%CO4S6D!td-B!u^:E!tN/g02FL!uV7FQ2eQ5YO1O3S6GO3S6HO3S6IO3S6JO3S6KO3S6LO3S6Mg02G>S6N!|<'Q1WQ1TQ5RO2S6O!}6%Q5Uf1g02HRS6PQ1^Q5U!{p$I!s2%f0O3i2J1z!}|$J!$8<%5UO2g02I0S6Q!sW$!$7n$sQ1VQ2?!zj%6!t4$SO2S6T!sT%PS6UQ5UQ6Tg02J3S6VQ1[Q1VO2!#{m&^Q1VQ1`O3S6WO1S6X!s<'[!u1$!t-$!#jn$1VO2S6YO2Q6Q!s6,Z!#4++g02JTS6[!t1,!$80$!sN$\Q1!&\s&6Z!sB%6Z!sB$!$-g&g02K;S6]!se0!tj$2S6^!se$!s7$!se%a!se$`!se1bS6_!se+6W!uA&6Y!uW$!sM+LHS6`!sM6ZQ1[!sM'!s[$!s:%^Q3y!u3,1Wf1!#mi$6aO2S6b!u@$aQ6TO2S6cO2S6dQ1EQ!s?+!wo/!v%%eO2S6fO2S6gO2S6hg02LnS6iQ6bQ6c!s+$gg02MWS6j!s4$bQ42p-0Q6bO2O3Q40!$&-%1bQ1^f0!$%4&b!s=%g02N=Q1b!$%_%1i2K1y!sJ$K!sP%S6k!u$$a!yq&6aO2Q6TQ6fg02N[S6l!t-'!s%/c!t:0!s19c!sS&!s~$g02OAS6m!td+OdS6nQ1c!tg&4O2i2L1m!sc$Li2M1n!s1$M!vN$M!$@t&MO2Q6SQ6eQ!tf9s!tfFs!tf/Q!ta'Q6nQ1s!t\,!tW%!tR'V!{`$3Q6RQ1Vg02PHQ!$C-$!s%%2?Q2?!t>:41!t8&2?f0O1!t$&!$CD'3O<OBOBS6oO<O6S6pQ44Q45Q4>Q4@Q4DQ4EQ4KQ4LQ4MQ4N!$>}%!yM%q!$>}+6e!|q+6fO!$8<06r!$>}/6e!$>}36s!$>}/!sh0!sF$tp-0p-0!w962dQ4dg02PmS6ug02QYS6v!xQ%RBS6wQ1^Q5dO2S6xQ!s?+kS6y!s1%ST!s-%T5!$:r&6zQ!s\%3{O2S6{O3!s^%!s<'wO2S6|g02TS!sa%U<!tY$!}u$!sI%3O2S6}O3S6~!#>{'UeS70O2S71!u%%Q6u!s~1|O2S72!s:'{!sC1xO2S73Q!sv'Q!sq%4!sq&!s/,1Q2!$<4$!#@E&S75Q!$<G'2VQS76Q1^Q!s+%!$<S%f2g02VoS77Q1^f4O2S78O4f1Q!sR/!sX16Q!sS%6O2S79O4f3!sA'O4!sC+5O2S7:O4O4S7;Q!$=['2WMS7<!$<F+jQ4k!s%$lQ!s=:4h!s=9!|I$!$=U%`O2S7=Q4pQ4qO4Q4rO7Q3?Q4k!tA$X1S7>!t&U7=g02XUS7?g02Y<S7@Q1^Q2uO2S7A!t4'!shAA!ta0O7O8S7B!th'Q!u~Pg02Y_S7C!vBVqg02ZCS7DQ7=!tY'6S7E!tW+!se?g02ZjS7F!uF$!ux$1dO2S7G!wB'ZO2S7HO3S7IQ7DQ!sP$g02[MS7J!tM%!s^'3O2S7KO3Q7AO3S7L!tZ'8!v0Bg02\0S7M!vL9!xHXQ7?Q7G!tO&S7N!sVB!ut%!ui+nO2S7OO3S7PQ7?!s<&5!{X$Q!xZ+!thX!t/&!$5Gp!s%5!se2R!$-<'7RO1S7SO1!s$aS7TO2S7U!w,0!w&BPQ!|w$\TS7V!v%-MO2S7WQ10Q2nO1O3S7X!|],7!|ZD!y4WU!tX%]7S7Y!{],2sO2S7Z!{3'!'A]%2S7[O3!t`&g02]ZS7\!t'7f8O6S7]!u%z!{7%!th%4O2S7^!{B+_Q!t_:9O6S7`!t_F!#3zU7^Q!#3u2a!t6C!}9GF!y0-SO2S7b!s4&2:O2S7cO3!|Q,!{2%dO2O3!v<$[!v1+e!tY,!w3]!t_%KQ7QO3S7f!t'+g!sdBfQ4pQ!{I%7WQ1;O3S7h!#8p,!s$'S7iO8O8Q4sQ4vpB212!$M2$!$M#$8i2N4__x1pB012Ni2O4__x!#Ce$Oi2P4__x3!s4$Pi2Q4__x4!s4$Qi2R4__x5!s4$Ri2S4__x6!s4$Si2T4__p!sz%Ti2U4__p!sz%U!#Bb;!#Mf,!#>P$jQ1bf6!#Mg/S7kQ6Wg02^>S7l!s:'m!#OG&Wf6Q1ZO2!#ON'f2O2f7O2S7n!#MD,^[S7oQ1EQ7j!t>$!s]$nO2S7pQ5!#av'1aQ7Tf6!#NX$7pQ2p!#f7+!sB$Q1Qf6f4O2O2f9!s>%7jf;O2!t]%f7Q1`O3Q!tv'!t9%!s%$S!y}$Q7dO2S7qf7!s{+!#NL$7!#8R%r!#G4$7r!#N0%5!u@$sO!$XW1!s+5S7t!s;212N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$Uf0Q1b!#]]%oO1Q1hO2Q2qf8!$Hm'!sC,p,1Kf9f=f>p+0!#`N$Bp+03gp+03hp,3HKWO?S7u!z+$!$Uc$:!s+$;!s+$<!s+$=!s+$>!s+$?!$TI&!s-$0i2V1q!s1$Vi2W2H!$Ub$Wi2X2H!$V#$Xi2Y2H!$VD$Yi2Z2H!$Va$Zi2[1H!s1$[O3O6O8Q2SQ4e!&Hn$7vQ7!'J/$IQ1>Q7vO1S7wg02_5S7x!#X;%bQ1PQ1Wg02`;S7yQ!#aZ$dQ!#aUda!#aU6Q5]O3Q5^Q5_O4S7zQ5}O2S7{Q5RO2O1Q3|O4g02aES7|Q7vf0O2S7}O!&z=%g02agS7~f0O1Q7yQ7zQ66O2O3O2i2\2bs!}7$\O2eQ!#d&+Q5`Q67O4eQ5XQ5YQ5aQ68Q6Lg02bdS8!#e'&!%}p$1nQ1[p+01X!#OF&6!$E,'81!{#'[O2S8!$`O,5T!#O1183Q49Q4<Q4FQ4HQ4IQ4J!#P9<OQ!$f;$!$Kf&8!$m#&5>!$a]-5?!t435Q4RQ4SQ4UQ4VQ4XQ4YQ4[Q4]Q4^Q4_Q4bQ4c!#4:%!#L_%!#LT&!#KB%1O2S86!#K;&!#<WuK!#8<&87!#<L:3O6S88O7S89!#9d'87!#7v<!#7n$!#6x$S8:!#6j&!#6X&0O2S8;!uP%<!s:&!s3$=!#323TS8>f0Q1p!~U$+03bO!}3%9i2]8__sat13!tD%]i2^!s8'!$a8$^i2_!s8'!~T%_i2`!s8&4!}W%`i2a!s8'!}u%ai2b!s8'!~;%bi2c!s8'!tL%ci2d!s8'!#3&$di2e!s8'!$a?$ei2f!s8'!v<%fi2g!s8'!u&%gi2h!s8'!u&%hi2i!s8'!u&%ii2j!s8&5!u&%ji2k!s8'!u&%ki2l!s8'!u&%l!s+$HS8?!|5&81Q!{ZV84Q!{&I!z|4!#SL%!zw+!zIC4pQ7O!#H+'!yn9!#d%&nO2f!v%%!vA%]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!$i%$g!s+$!$hV$i!s+$j!s+$k!s+$!ve+@!ve7!$w8$LQ5OO1S8AO2!#\5+!s4$!t}&cQ1M!s7$S8B!#3#0!#\=/8A!#\=2!#\:/!sb0!sC$!x4v46Q!$]C%!#5%&2!#57/3!u636Q!$W7%!sH'K!sV0L!sV6D!sV0D!sV0G!#?=1-0!#C2/!#5y3!#Zj/!#[-'7Q1^f2O2S8Cf2!#Zn+O4!#6EC!#TFO!#6+94O6S8D!#IyGKQ7OO3S8EQ7?Q!#SvE!t@:5O6S8F!t@A!t2&!#Q#e!#ND<6O6S8G!t#Fa!#ZMG!u&'!#J~'0!|x$!#QY'!#Jz$!#9{EO!#:%$!#Is$i2m4__p!#Jo$m!yx37oQ1Ef!'am%f0!#Hb$8H!#Hb+f3Q1aQ8H!#HZ2!&'Q%8If5!#HL'3!#HL6f3!s{$Q!~j3!#;B3O!#G6-!s+$m!#G<,47!#G<&1aQ7Tp,1SO2Q1k!sD,!#;y%1Rp+03op+040O!#9[$!#64~B212li2n!#:,&!#;w$ni2o!s8'!#;w$oi2p!s8'!#;w$pi2q!s8'!x8%qi2r!s8'!xD%!$v2%S8J!#:u~!#:u,!#3{5!#Bl-!#BUVK!#Sy0HO3S8!#Bc+L!{yBKQ4pQ8E!#31+!{e@Q!#BV&f0!{6&ZO2S8MO2S8NQ1bQ8MQ8H!#O4%12Nf0!y_$!#?<$!#<K~!#<K,O:Q2SQ!#Lz-7wQ!#Lm2!#Jk&4O2!}B%!'>]'O4Q!#KF+Q!#KA0!$#T%2O3S8O!#s7%!#KC68!#KC0;Q6K!#v#&`!~+'Q7y!sR$!sz'S8PQ8PO3eS8Q!sv3;!sv1@Q6JQ!$$L-!$zW+3`O1!s0,fbQ!$$J$!sB-!$$Q&!#Nr'f0O!#4k$!{j~!{jN!{SDD!#K&+!zkFIQ1^f0!uZ%!zP%!#5$%2O1!zV~!zV6Q6Q!wN-6TO2Q6U!s80!$$Q0!s?'O2S8R!#Wd+!sc'S8S!#8{$!sC4fO2S8!t,$iQ8RQ8S!s+$TQ6j!s/$R!$$6%8R!$$6A6k!yj7!{/'!tm,!$#|$Q!#{o$!yZ~!yZ%6qQ6rQ6sQ6t!#6RH!#?sO8!#kQBK!#c%00!${z$3S8U!#6q'V!#@@-!t5`!#d&-!#7?G8;Q1bf0!'zn$8W!y7&!$,>$Q!#_M1!{s/4O1p+03lO!#OT$!{x~!{x-n!s+$o!s+$HO4!#]f+!#7bI1O2Q1Z!#\4'!#7]<?!#[x$!#7U;@!#6]0AQ6Ip+03Y!$6<+!#7R%?O2Q8PO3O1!sj4A!sj1DQ6HQ!$8o4:O2S8XQ3|Q5@Q5@fM!#7F%5@!#7?+5@!#78-!$8e$@!$76$5@!#3>'!s1$Q6VQ5>!$&A%!$7z&5>!$7z/!sF&S8!$7z%!s6+!$7z,Q6[!sn,!$7j,8!$7j%8!$7j0Q6]!sU,!$7Z,!sU%a!sU$!$7Z,Q6_!sU,!$7-&8!$7U-Q6`!sH6ZQ5>!sH+8Y!s:&!$7P$6dQ6hQ!$0cC!#33,!#kk;!$+7+Q!$&l+!#3=;!$$1YQ!$#9I!#|>25=O2S8[O3S8\Q7DQ!#~X7i!#K~OP!s+$Q!s+$!'~[$S!s+$!#L>%!vF=kQ!#nU05=O2Q!#nD+Q!#kh`Q!#jn\!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!#3dM{!}^$!#3\CC!#3\AD!~p1EQ6GQ!#hK45>!#hK$8?Q8@Q!#KN~!#KN~!#KN4!zr%]!#C/'!#KK?]!#KK`!|3%^!#4Z%^!#KH~!#KHtB!#KH;!#K%?E!yt1!$L+'Q!#J\4FO4eg02d@S8_!sV%O2O6!s$1g02daS8`!s_/!$ML%7Q6MO3O4S8aeQ8ag02en!sm$!t4'bQ7zO3!sU'F!s/'!$N5'!$Nb&!$OP'!$Ox+!$Pc&!$QB&Q67!$NE+!s$1S8bf0O4Q!tr+bQ7zQ8bO4S8ceQ8cg02gBS8d!}c$<!$Y/%e!+5}&MQ1NO3O2S8eQ!'&f&!sO8V!sO+fQ1\O3S8gQ4BO2p+03]Q8dQ!s6$p+03\Q1NO4!%t?%!sq$8eQ1PQ!#vS'e!#vSeb!#vSD8hQ5}O2!'H~&!tY&f!tY&8hQ63!sD&4BO2O2S8ieQ8ieg02g]Q8h!ty%2dQ4x!#vq$hkS8jO2S8kQ!%Nq$8jQ1MQ5}O4Q2dQ!s=0VQ63O4Q2eQ8k!tq%S8lO3S8meQ8mQ8d!ta$kQ!&t$%!$6}S!s%~!s%0!$7?d!s$GS8nO1S8oO2S8p!#`z%!#OW'TO2S8qQ1bQ1TQ!sJ%rO2S8s!sM&2j!vd$!yJ&3}O2S8tO2S8u!sG'6Q1b!y],!si%vO2S8w!t81!yp$c!#Pi$x!#PL+c!s[+yO2S8z!yF$S8{O2S8|O2S8}O2!x@$kQ8p!#:G~!#:G,8:Q!#wY1e!#wY&!s+$!#Te~!#Te$!u^~!u^,!#}J9!#Q~\8!#j%F!#Qk'O7S8~!#EwIKQ!%`j'!yC$90!#RX&91!#}ZH!#}W'f1!#is%!+Jy%92!#Q`$!s~%3!#Dw3Tf0Q1k!xw~!xw?O4Q8dQ8sQ8}!s/$qQ8r!y3~!y31!#mn2!s%+!$RR2|!$R>0!#?8%2Q6}O!$R>&!$R%+S94!#uR1!$QJ65Q78O4f2!s=23Q!$Q:$f!#}3'O4S95!$,1w!$Fl$!$D`$KQ7[O3S96!#E2&!#sD97O6O7S9!$DC~!$F;$7O2!tY+]O7S98!tA~!tA%t!tA-`O7S99!tA~Z!w/B:O6S9:O7S9;!tTDe!#3kI=!x_1bO3S9<!#wN/!#RRa!#RL&B012mi2s4__p!$CM$s!|}?1!$@w,!''X$2f5O2S9=!#<M'!s6%>f7O2S9?Q1EQ9>f9O2S9@!s3&;O2S9A!so$q!sT%!%zi'Qf5!$HL$9CO!$@`A!#SgE!#x;/!s+$sf0Q1pQ23Q2<Q2q!#>k+!%x6&!$@^$!+d+%p+03Hp+03Qp+03Up+03e!$@N%!#T7$!#<r~!#<r~!#<r~!#<rK!#S8$!#<r-9D!|,I9<Q4pQ!#<g'!#<dV!#gK%O2S9!#`M$Qf1!z8&FQ8o!#gN0!#<k+i!y-+i!#<l~!#<l;uQ8|Q8dQ2jQ8t!#EY~!#EY52l!#HK&p+03I!#E]~!#E]~!#E]~!#E]R!{i%!$Ve%k!#:s'!#pO,!#EbFo!{na!tG$!#EP%3}!{`:2j!xk~!xkC!{c&wQ8{!{c$6Q8v!{c~!{c8<!#8z'p+03Q!{d~!{d~!{d~!{dW!$1''c!$_-$!#8Z,!{g+!#MkY1Wf0!$YI$!#85$Q!#Me9!'5|,!xF~!xF;!{?&zQ4B!s/$xQ8y!#VW~!#VW6!$:_&5!$:_'!s5'p+03m!{O~!{O~!{O~!{O9!$%+/!zrW8W!zc=!#]M,45O1!wj~!wjGO4!#fw%!s$%!#_A-g02j9S9G!#g#%f!#g#ec!#g#D9HQ5{O2S9I!#oi$9IQ8o!$D:'!#a+&9GQ9HQ5|O2S9J!sO&J!sO=6<O2S9K!sO&KQ3}!sO;=O2S9L!sO&L!sx>>O2S9M!sO&M!sO'!#hc$!s$%S9NeQ9Neg02kCQ9H!#hd%41Q1^O2S9OQ4y!%0o%5{Q8oO4S9PQ2dQ!s@0|!s@&Q!s@36<Q3}O4S9R!s@4=!sZ&S!s@4>!s@&TQ2eQ9OO1S9U!#nU,9VO2S9WeQ9WQ1NQ4BeQ4Beg02lR!xt&g!xtfd!xtDQ9UO2S9XeQ9XQ8dg02maS9Y!#p;%f!tZ&h!tZfe!zPFZQ4yg02noS9[Q2bg030;S9\!%C$%5VO3S9]Q2gO4S9^O4S9_Q1EQ!t}-!sh$Q!sc$Q9\!%E[%1LQ11Q!&2Q%9`O3S9a!sk&bO4S9c!skB1Q1ZQ1LQ5EO1S9dO3S9e!sf&fO4S9g!sfBBQ55Q!tF%h!s^&iO4S9j!#jH$9kO2S9l!#jC%!$/h$XO!,4{'TQ5VO2Q7sO2!#an~!#anH!#a0,!#`BD!#_'D!#^2D!#]9D!#\,sFQ!#S2%!$/q$:O2O3S9m!#\5{!s+$!#\,?9=Q9?Q9@Q9AQ!#[;+WQ9C!tm%!#[9~!#[9L!%ex$p+03Wp+03g!#[9~!#[9~!#[9:=!$y0'9n!$dQ+5!&Zz+7s!wP1S9o!$dI/5!&Zw49p!$dL/!sh0!sF$q!#B_g!#[hJ!{b3V!%'1'h!#S3V9!#=`$WQ9F!#4s+!#[hB!#Bu~!#Bu4!$D<1!#?c+!$09$9Z!$y0$9r!|x&!uG'r!uG,O2eg031GS9sQ9ZQ9]O2eQ2bp-0Q4{!#8U&^O3g032RS9t!#8v/w!sG-S9uO4Q!sl&uO2n010!s#$20101eQ9_eQ8dQ9cQ9l!#8z+5U!td+5TQ9`!#8z~!#8z6!#4R%!$iKH!%Ey'Q8C!$iAG!s=9!#7mFI!#n>&!#8lA!srG!$N7-!&iQ&O3S9v!t2387O8S9wO!#r&Z7NQ8D!u&/g!$gCQ!#93+!{+&f1!$^l$9xO2S9yQ4:Q8I!#4N&z!s/%Q1EQ8If3!y_&!s]$!$8m%2!#9??T!$&A'Q5Tf@p+03gO!$d6$!#8?~!#8?,g033\S9{Q1[!{X~9nQ9oQ9pQ!#76i!$%lJ8K!#6{]!x;$9x!#6s=!$%J'iO3S9|!sq$!#6u~!#6u:2!#6w764O2S9}!$ns'!#6w$}!#59+O2e!#6+&a!#6r6bO3Q!#6m:bO3S9~!#6m+~!#6m5c!#6m$gQ9kQ8dQ8!tR&!{U$9d!#6f~!#6f:!z$V9!#FzN!$l0'!z$P8<Q9y!yx9!$6='g!#^O~!#^O~!#^O3!~j~!~j@!#fu'!#Bz$9d!#Bza!$xl&1!{2,!x25Q!~t~!~tC!~r81O2S:!$r_$!~r+:0!u9,!~r-e!~r7f!~r>fO3S:1!~r+:1!~r6g!~r%j!#hI%!#Ba%@!#Ba+?!#Ba~!#Ba9!#PA/!#BgP3!#Bw3!%,N$3O2!#c-%!#C${8\!#At2!#Ao]!$4sK1e!$4s+8F!%+m\NQ!%+R0g!#UkW!$^<:!#CC+5=O2S:2O2Q!#C4-!sG$f3O2S:3f4!#df$:3!%M:&!sb%3!#CH8!#Ug<!%K;,p!#w`/,1SQ5?f7!#U7'g!%&a~!%&a-!s+$HQ9{Q5>!#Cf~!#Cf~!#Cf>]!#7gb:!#7`~!#7`Z!#CV9BO2S:4!#CV0:4!#CV7h!#7b6i!#7b=iO3S:5!#7b+5!#7b5je!#q8,g0359!sr/!#mJ$!su$O2S:6Q9^Q2dQ:6Q9b!s/'f!s/'iQ2eQ:6!%qO,:7O4S:8eQ:8Q5XQ4xQ4xQ8jQ1^O2S:9Q41O2S::Q::Q4xQ!s7$p-0f0!sM+p-0f1g036HS:;!&7/%4yQ1<Q41!$`J+!#kV$n!#kVek!#kVCf1O2!%}}$f!%|@%t1si2u1kn200112K00012112t12ui2v1a!s?&v!s?'K12M!zt$vS:<Q4y!uo%Q4y!uj%Q5}Q5RO4Q3|O4S:=!v}$:!sN66!yM$4!$c2+S:>!sS=1Q1Z!s{+?!sN<5}Q5:!sN+@!sv=B!tK4A!xn$:O1S:BO3S:CO3S:DO3S:EO3S:Fg037SS:G!&<?&mp,1KQ!&0s$6Rp,3FRf!%~p&RO2S:!#}Y~!#}Y,!#4z3!%KgO!%o2+!%jG$:IQ7?!%wG,!#4k9!~I$!,L<%1V!%K|~!%K|7:!$oD~!$oD1!#B^;8C!$Qg/:K!#B6C!%iI`96!#o26RO2O3S:!$wt&!#K7F:LQ4q!#K/%F!t$'[O3S:M!$3<'!#A,HQ!#@j'7qf!yU$N!#8t&Qf1f2O2S:O!#gT&!{{$P!#8u+P!&6u%WQ:O!sQ%QO2!#;>5Of0!#nS+!#n?$3S:R!t\$!$'o~!$'o-:Q!#7gCi!#7gef!#|?D:S!#i5$:T!%c?-O2S:UeQ!s&'5XQ::Q:<Q:>Q:EQ!#4c'1WQ4P!%iw$:VQ1WQ1QQ4\Q4!w\$!~b,WQ5U!&@N'2?!#5|'1S:Xp,4FRsd!#5@%:XO2S:Y!#5@~!#5@j!#50$:I!#50N!v1'!#55~!#556ZQ6!+t]$48O2S:[!%2^+48!&At$:\O1S:!s<&!$ow$WQ1sQ48!x<%6Q!sf-^!%0o+S:_Q6[!sB-`Q4G!#C`+:!${B%:^!'IK/S:aQ6]!s\-bQ1b!tZ&2S:c!sg$!s7$!sg%aQ:^!%10/S:dQ6_!sg-eQ:\!uI'P!%17,S:fQ6`!sO-g!sO,:!u_$!sP,h!sa$^!t:$^Q!&EB$48O2Q!v6'!&E++48Q5TO!&Dy&!t$%i!%3}0!sc'!v,0i!v,&i!v,0Q!&Dd$!t:%!us/i!us&i!%3}3!sU+!uC'5T!%3}1!sH4:i!&DO-5T!s:'!ua$!'P+&:j!ud,4Z!xs-\!ud%!sN+k!xr/lQ6[!sA,m!uj1k!uj&k!xq2nQ6]!s[,o!up1k!up&k!xe2pQ6_!s[,q!xd-\!xd0rQ6`!sN,s!u|-kQ4Z!sN,t!s_$!s=$1^!#3}%!#3qE!$_m<!#YZ'!$iu1!&?2%Q!&=G5y!s+$zQ6|O!&=G+!$j1'!sn173!$jn9vO2!sv4!s@%uO2!s~7!#5J$!#K_$u!$k3E8!s657Q1^f7!#[M$!%av-!&>G2:!sc<8!sc&3!tA;9O4f4!t$,O4O4S:v!#\`y4pQ!#wV'S:w!#B<B9:!sxB!#\<$1Q2!-CB$:x!t00O7O8S:y!#\LC!s=:!&0oU9v!&0o2:z!#h$I!$ig$F!uM,2WO2S:{Q7OO3Q:IO3!&=^'Q!&=Y$9v!uw,!#>G&|O3Q:x!%bv,S:}!uvZ!weE!#`~K28O2S:~!#FpG:~!x25;0!u:[z!#lFN:{Q7H!w-9[O3Q:~O3S;1!#[n+!vv~!vvI11Q5I!xg$;!$rs+!$q`8;O6!u&_!vfJ:{!v[7KO3Q;2!zS-!#fn\!uT:<O6!&;xyG!~/2!x&af!#O%+7[!&:B$;3!#OoM;!~h'!sl+f!s/'Y!wF$|!w4%:IO3!w6,!$@~'S;4!$A/eSi2w4__x7!s4$wi2x4__x!s`%x!#jp/B!%o>6!s%54GQ1Ef9Q1bf8!#@Q0;5Q:\!%nt'S;6!#DU&QQ7p!#Id+!#A|'f4!&94$!#?e';7!#Aa-f9O2S;8Q1bf9!t729Q!t',Wf8!&;?-48f5O2f:O2S;:!#Ce'!s}/:O2f>!#Dk'!so'f:!sg,6O2f;!#F=,1EQ;8f@O2!sQ,!%qV0!$<d%f8!#Oc$;;Q1Wf9!s3&<!#TB';<!u|1!sN$Q1Qf:f8!#P1-!s$%!t'%!s+5S;=!sA;!#ne9!%NJ4w!s+$x!#o'-!s+$!%s0/C!$_O'bfF!#Gd$!v`%8O2f8f?fF!#M0$!sS'f9f@fGf=f>fDfEfKfLp+04;p+04<OCS;!$En-!%O^Gi2y2r!%IH$yi2z2q!s2%zi2{3H1!$%U${i2|3H1!%]f$|i2}3H1!sM%}i2~3H1!#Pj$~i302H!tJ$30i312r!s>$31i322q!s2%2i332H8!s2$3i342H!|u$34i352H!}/$35i362H5!s2$6i372H4!s2$!}G%!%QXH!#X<?:S!%nk8O2S;?eQ!s&'!#W%+?Q:D!#W%'!wW%!'hq&!#df%sQ:HQ:!%Q$~!%Q$c!%tmB!#65$8K!#_@'!%PSR8N!}:&8M!#^V$!%PJ~!%PJI!xtB!%c}1O2S;@eQ!s&'!xo,@Q:CQ!#jW2!%b[$!#jW'!xo~!xo7!xr6!#f>~!#f>,!$V4'!yfG9m!yf+!#erZ!#eh'!#e_+:O2S;A!#8C+A!z/%!#eU:Q!#eB~!#eBO:T!%^O-O2S;BeQ!s&'!z-,AQ:B!z-,:VQ:WQ5@!#cW'!#cJ+:YQ:ZQ:[Q:_Q:`Q:aQ:bQ:dQ:eQ:fQ:gQ!#\Q4!&Fg%!#Yk+!%i['48Q5?!%iP'48O2S;C!%iP34!#\Q2;C!#Ye$;C!#?%/!%iP%4!#\Q2!sU%aQ;C!%iP6!#\/05?!%iP4!sH1;C!%iP-5?!s:&1^Q:jQ:lQ:mQ:nQ:oQ:pQ:qQ:rQ:sQ!#Yz|!#W~,!#V2D!#T8D!#QbD!#Op~!#Op08[!#Op$!#OW6!#Gmh!#Ge$!#G]\;5Q;7Q!#F835=O2Q!#F#,!#Cb~Q!#B`T!s+$y!s+$z!s+${!s+$!$/O$}!s+$~pB213!#B+%!s+$2!s+$3!s+$!#AT$!#Af%p!#A`sB!#A`9DeQ!s&'8_!#4g$!%d:-g038dS;E!#4r&S!$$X%:=Q:FO3S;!s'$GeQ;GQ42Q4!$$H%;HQ;F!#I|$;Hg03:0S;IQ2Ug03;=Q9UQ2e!$,s%8j!tb$2dQ8j!'5T&!#rA$;JQ2eQ8!-HG$!#tK%!'t|1!%]G-1Q!-tv8!#u=&_!sj7!s^%^!sV6!t99!&o=11Q5B!tB7!sp@!-uq6!s8/!'wE+!t#R!sp2!s/-5<!suA!#x82O3Q2eg03<FO1O5S;KQ5oQ4tQ2dQ2b!s/,2g!s/-eQ2b!sj'S;L!tr$>!x,$Q7|Q8jQ66!#hd$!s<2!&7T';M!sD6?!sZ8C!s<1;M!u9$!s4%!u>/S;Ng03=QS;OQ2[Q8lQ9VQ2!#`J$!#{d]g!vR82Q:7O5O7Q!{z%PdQ;Pg03>cp,2fxQ2UQ!vf%;LQ;N!tZ&:7p+03k!t\`h!t\7S;QQ5]!#}C$Q2[!'GP%iQ2]g03@4Q62Q2_O1S;RQ!}1,3!}?+;J!s='}!sF-u!}_0v!s40w!s40x!s40{!s4+63!s=,5d!s=,!'>{%!sB,f!s40g!s40h!s40i!s40j!s40k!s40l!s40m!s40n!s40o!s40p!s40q!s40r!s40s!s40t!s40!v[05!v[05!v[05!v[05y!s40zO1!#5l+!s$a!~A%ACS;S!#8c$6>!t9%9OQ!%,Y'!%,H'!%,7'!%+~'9TQ!%,/13!+5T&8nO1O1S;T!%p,$!sJ0!#F{%!sB85!s=9u!s=9v!s=9w!s=9x!s=9{!s=9|!s=85d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9!y#95!y#95!y#95!y#95y!s=9z!s=%!%5?-!s$c!t2$[Q9]!s/'a!s/'e!s/'hQ2eQ9[!~K,!#Ao%9[Q9[!#Ao$!sF%Q!$JA$::Q8jO2S;UQ4y!s4%Q:A!'NS+Q2dQ!sB0@Q6C!s=6?Q6?!s=6>!sp>=Q66O4Q2eQ;U!#4K/9S;VQ8b!#Et&2Q4xg03BOS;WQ4!&$h%2S;XQ4yQ!s9,Q!s[$O4S;Y!#Dv%Xg03C^!#<6+4t!#<9%!#=s4;Q!#<|%S;ZQ!&%t&8Q;YO3dQ4ug03DeS;[Q16f0O1Q16f1O!+tM$IQ16f2O1f1f0!&4T'4|f3!+S&$|f3!'[~$S;!,G[%!sI,2f1!sI%!$K_$!sc%6f3O1!sA$!#l%']Q;!#RU$6f4O1!t$$!sB&g03EC!+N$%3f0n20!$P5&12!s-%0i382b2pB0138i392b1!s2$9pB012MS;^Q!uM4;]pB1138!s+$9pB1!sO$_f0Q1;Q2\Q1PQ2[O1S;`!'HL&[!#l-&Q4|!sK%!uO$Q1;Q;`O2O3d!&8v%[f6f5f4f3f2Q6PQ;HQ;F!s+$!#JN&!$?8$l!$?8eiO!$?8C;af0O3i3:1l!v3$:f1Q;I!yG7ZO7f0O6O!/86/g03EgS;bQ;ag03G2Q;VO1S;c!xw%EQ2aQ1IQ2bQ!/>u$3H<g03IJQ8lg03JXO2Q;cO2O2Q2gO3S;!&0D&!'bP'!+kI5!tD%KaS;e!$UE%jQ;aQ;VO4!'c{:!+lt%3!+lt3!&-Z$!u2$Lk!u2&fO2O1g03N3S;gQ;a!s_$g03O@!sG&hO3!'dT%!#pX&!'d/$!'eU/;b!x6&m!x6fj!x6FiQ!w<0!vi5o!vi8Q!vd+kQ;i!vd@m!vd&k!vd:iQ!vZ%Q;gQ;i!sy&!vK9!'hxF!,u=%3!,u=83!,u=?4!,u=B!wk2o!wkfl!wkFj!wkB41!wkBmQ;j!wk@o!vT&m!wk:j!wk/j!sy&!wk3!v:/40!v:fm!v:FkQ;cf1!v:51J!#96$!v@&2!v@BnQ;k!v@?40!v@&!-t{11!v@'k!v@/k!sy&!v@1!z}F4!,z%%4!,z%84!,z%?4!,z%B!wc+2!wcfo!wcDQ;cf3!w`86!w`-5!w`A41!u&&3!u&e40!ygFl!xu@3!wf&1!wf14!xu'l!xu/l!sP%!xu3!v-57!v--6!v-B2!v-&4!v-f1!v-Fm!v-@!+e5%4!+e515!v-'m!v-/m!sP%!v-0!{{G6!t3&4!{{94!{{@8f1O2S;n!{~>!wT29!wT$!sX3!wK05!wK&7!wKf4!wKFo!wK@!,|T%4!,|T18!wK'o!wK/o!sP%!wK1!uR/6!uR&8!uRf5!uRFp!uR@!+i6%4!+i619!uR'p!uR/p!sP%!uR-!yuG:!t1&8!yu98!yu@<!#6rB!vu'8!vu&:!vuf7!#6zE!vr>!,w@%4!,w@1<Q!&Of,4;!tvf8!xmFq!x//q!te%!x/0!u:9<!u:&:!sN$S;r!u=+=Q1P!#eH%s!sH,O4S;t!&s#'!s{/!sa3!ux+<!uxf9!uxFuQ;R!ux+u!u%&eQ;SO1!u}D!+b6%4!+b61>Q!ur%!+b6&!z]%ef0O1Q;tQ;^Q!#QL'`Q;s!#QD&_!#QD2`!#QD+s!#QD/!#6+&K!sM$_!/wE&;!sj$dO3Q;sO3Q6PQ1<Q;s!|@$!u79!,sX%4!,sA$S;v!u:+@f0!s?,O4i3;1bpB013;f1Q2`f0O6!s{;>!s{&<!v41?!~0&!/i#&g03PI!~}D@!ss&>!~}9>!~}@B!~}=f@Q8d!zH1!us-!t+&!,vP71JfB!#>p,!,vV5!#:s$2hf:f1g03Pcf1Q2fQ2fQ4uf0O5O2i3<2Hr!vn$<!t^$0O4O4i3=3HmspB213!#|h$[i3>4__rc!s:$>!sW$=i3?4Hinv!s4$?!'z=$n211100001012!#YB%!t#$[i3@3Hf!t:%@!sSEA2HR!sR$A!sRC!vf&!sL&0!sL-122000i3B1e!u-$Bi3C5Hacc!uQ%Ci3D4Hac!uK%Di3E4Hsok!s4$Ei3F3Hfb!s3$Fi3G3Hv!s3%Gi3H5Hpin!sk%Hi3I4Hsc!$#F$Ii3J4Hsc!$#Z$J!#QaF!,Gj%3!,Gj83!,Gj?3!,Gj?ei3K3_H7!ve$Ki3L4Q136!s4$L!vs+0!wG;M3_H!sS%M!vz7!sS1N3_H5!sS$N!sSEO3_H4!sS$O!xvEP3_H3!sS$P!sSEQ3_H!#`:$Q!tUER3_H!#`[$R!sSES3Q7!t$%S!tUET3_H!s3$3T!t$EU2_H!sR$U!t#?2!{O&3Ti3V5HSPL!v3%V!t/+!x7:!t%1!sL7!~=%W3C!'Tn$3Wi3X3MZm!s3$Xi3Y2T!$/E$Y!vx%i3Z2A!y0%Z!tLCi3[2A!y/%[!txHR!sLH!vuD!ul2!wC<\2A!xq%\!sRE]2A!xC%]!sR?!wo+Qi3^3SST!s3$^!t,E_3SPB!sS$_!uTHR!sLH!vHl`3SSS!sS$`!sSEa3RTC!sS$a!vJHPi3b2MP!s2$b!t,Ec2M!tY%c!uTHQ!vn~!vn\d3Hsc!sS$d!sS'!~V;i3e2H!vm%ei3f3HG!#;`$fi3g2MF!s2$g!t@Eh3HAG!sS$h!sSEi3HRD!sS$i!sSEj3HR!tn%j!sSC!sF+!~=?O!sLHP!sLHQ!sLH!xk~!xk1!x>%k3HS!#7f$ki3l3HRZ!s3$l!tzCi3m2H!#3'$m!yL+!#7y;n3HHIpB213ni3o3Hfl!s3$oi3p3HFK!s3$pi3q3HKF!s3$qi3r3HIN!t/$ri3s4HOU!#4o$s!tiEt5Hstrm!sU$t!yKEu3H!#5F%u!sSEv3HH!zM%v!sSEw3HPV!sS$w!sSEx2HW!sR$x!sREy2H!#3~$y!sREz3Hsp!sS$z!x~E{4Hp6!y#%{i3|3Hp!sn$3|i3}2P8!s2$}i3~2P!#?j$~i404HFR!sY$40i413HA!~g$41i423HDI!s3$2i435regs!su$43i441Y!s1$!&a^$Li452m1!s8$5i464regs!s4$6o").
Qed.

(** * The shared `last_flush := -1; return Z_OK` block (output still pending after a flush in EXTRA's copy loop):
    s->last_flush := -1, a0 := Z_OK, to the epilogue.
    BOTH image (both-patched.dis deflate+0x2bf8 = f + 0x2bf8: `li a0,0; li a1,-1; ld a2,80(sp); sw a1,0(a2)`, then the
    epilogue deflate+0x2c08 = f + 0x2c08 = pc_epiA): the block loads &s->last_flush itself from SP + 80 (SPLD's 4th cell),
    so it takes NO register from its predecessors (the template's shared +0x147c takes a2 = S + 76); the shadow
    check of &s->last_flush is the predecessors' (deflate+0x1760 .. deflate+0x1768: DGzA_N's l4_ret and this text's exA_ret end
    behind it), so the block has no branch *)
Lemma exA_retE : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2bf8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.pc_epiA M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_last_flush Y (-1)) /\ AF M /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRs G HH HKW.
  intros regs m1 m Y regs0 HDI HAF HFR3 P2.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  open_mE HDI HAF.
  (* both: SPLD's cell the run reads: SP + 80 = S + 76 (4th) *)
  pose proof HFR3 as (_ & HSPL3 & _). unfold SPLD in HSPL3.
  pose proof HSPL3 as (_ & _ & _ & Q80 & _).
  unfold cell in Q80.
  unfold HIGHMEM_LO, DEFL_FR6a, ds6a_SIZE in *.
  (* both (from deflate+0x2bf8): no branch; one first read: SP + 80; one store: the four bytes of -1 at S + 76 *)
  run_genC ([(2, EVar 33%nat)]) 20%nat
    ([] : list bool)
    [RVal (EAdd (EVar 32%nat) (ELit 76))]
    ([] : bounds) ([] : list Z).
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-EXRE" g; fail end.
  exists R. eexists. split; [exact Hms|].
  split; [eapply DI_st_last_flushD; first [exact HA | exact HDI | reflexivity]|].
  split; [af_chain; exact HAF|].
  split; [aparts; fr_chain; exact HFR3|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. fr_weak Hfr.
Qed.

(** * After the first trip's flush_pending, nothing pending: on to the copy loop's re-entry.
    BOTH image (both-patched.dis: from flush_pending's return deflate+0x1748 = f + 0x1748 as exA_ret; `deflate+0x1750: beqz
    a0,deflate+0x1758` TAKEN, `deflate+0x175c: beqz a0,deflate+0x17c0` TAKEN (pending = 0); the re-entry is deflate+0x17c0 = f + 0x17c0, where seat
    A2's DGzA_J.l0_blk starts): the re-entry reads its shadow addresses from the frame itself, so no register is
    handed on (the template hands a1 = sh(&s->pending)) *)
Lemma exA_re0 : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y = 0 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1748)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x17c0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRs FRsd G HH HKW.
  intros regs m1 m Y regs0 HDI HAF HFR3 P2 P8 Hp0.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  open_mE HDI HAF.
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. rewrite Hp0 in C40.
  (* both: SPLD's cell the run reads: SP + 136 = the shadow address of S + 40 (10th) *)
  pose proof HFR3 as (_ & HSPL3 & _). unfold SPLD in HSPL3.
  pose proof HSPL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Q136 & _).
  unfold cell in C40, Q136.
  unfold HIGHMEM_LO, DEFL_FR6a, ds6a_SIZE in *.
  (* both (from deflate+0x1748): the shadow of S + 40 (taken), the pending test (taken: pending = 0); the three first
     reads in order: SP + 136, the byte, pending *)
  run_genC ([(2, EVar 33%nat); (8, EAdd (EVar 32%nat) (ELit 40))]) 20%nat
    [true; true]
    [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0)]
    ([] : bounds) ([] : list Z).
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-EX0" g; fail end.
  exists R. split; [exact Hms|]. fr_weak Hfr.
Qed.

End Walk.
End FXG.
