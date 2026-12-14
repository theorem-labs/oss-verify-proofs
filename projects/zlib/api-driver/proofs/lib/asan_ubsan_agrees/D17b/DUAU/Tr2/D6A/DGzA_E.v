(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 257b170bc5e5312cf9d56203989bd379 *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): the first trip's crc32 return
   (+0x12e4) [t1c_blk]: strm->adler := the crc, gzindex += copy, on to the inline flush_pending (+0x1324,        's
   DflA6a_U.ifp_extA). On DGzA_1's kit, the EXTRA head (                     ) and DGzA_9's spill cells. NEW. *)
(* BOTH image (ASan + UBSan; subagent C of           ,           ): a re-walk of D6A/DGzA_E.v on the both code
   (both-patched.dis, deflate at deflate+0x0, frame 256): t1c_blk runs from the first trip's crc32_z return (+0x1718)
   to flush_pending's ENTRY (a call on both: `deflate+0x1744: jal flush_pending`, a0 = strm, ra = +0x1748); the both EXTRA
   code spills only below SP + 56 and keeps the other values in callee-saved registers. The kit lines are the
   both DGzA_9's, DGzA_A's and DGzA_C's (the templates agree on them) *)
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
Ltac2 kr_t_DGzA_E () := KReplay.lz_vm "#%7SC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF6a!w}25Logic3and!vJp!uJ+5FRMSD!t$w4SPL!t#x7SPLD176!t&n6DGzA_95EXSP0!s~z1!s~u6EXSP2!yI92eq00C8!~@[PropExec4getrK!#3tC!#51=1Z!#5&-!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!sC=add!sC=div!to_8DSLayout6p_strm!t7=po!u6=2le!wI@1!s`>tC!#8Ww:ds_gzindex!#84w<region_facts!wHh8p_wind!w,>3mul!vLy9ds_w_size!yckpre!zWlhead!uny<ds_hash!uqm=p_pending_buf!u+y>ds_lit_buf!u-dZ!w,'zp_out!z:<6of_natC!#C^;length!~'zcs_out_rev!t/y7ds!#5U$!y|ycs_avail!w$$!wtg5zp_in!t|l6ZIface7arr_len!u|y8cs_input!#>p9x00I!v:[4LibA5ExecF7mstepsF!#F0o6Segs6a8s6a_segs!#@iemkst!tpu7s6a_rom!y|_6MemRel9!s7$_outK!~S;4list02!#OS;4prod00K!sFA1!t-B1!zNy;set!#>a'!{Xyset!#3]}:cset_adler!#JTy!xH>bool00!y}_9!#GB$Tac6reg_inK!t;A2!#CNw5dsh_K!#SYx6dka_fr!u-x9dsh_flush!u2~hiC;!t'h7!#:U$A:HIGHMEM_LO!yQ\3D6S@DeflSlow6_1_free6wf_lbs!w1x6dsh_w!#On_7BitsLib2BR!tqx2Fd!s~yRZ!#K7}!#L\$!#CW{p!#D]~!#K[$!#<Td5cells!#5Q;3nat!#Wh3!sE21!#D6wge!#F%h;zsl_scalars!swh9zsl!#Dw$!{Yn!xM$BlkApi6a:zsl_outA!#eBo!#3W,RZmisc!t&x3CST!v6{5rod!v1z3GDo!|\f6mappedC!#i=7no!#FH<!#nU&2!#84f6BR!#OPc!#VN&;d!|Mj!sw':dsl_arrays!#3>k9TreeM!s0$tree_len!t{i9dsl_pendA!suh8dsl_SIZE!{&n8RtCellsA9rt_c!s0$!#AkjShadowA4shz0!#Ae_3DS68ds6!ur%!#7'f8z!vh'!ubq3shz!syj6StackA8stk_!v`$!xbi5AUB218Ck6aStmt<ck_tabs!t1o!#HY14rwin!t%y!#i<%s_amem!#Ibq8amem_rng!#9#w8!#88$_iC4!#c8%9micromega;ZifyClasses;rew_iff_rev!#8e2Peano2lt!siB5mkrelI!#Bb?0!#dg24Znat5Nat2Z6inj_lt!#t572eq!#p+4!sb-9is_nonneg!ts69SatDivModCZ_div!sP&!sW'!#fI:>pow_po!t#'!#_u7!#uu$0!sj<:pow!sf+!tg4:ZM!vg,!s_$!xe$!$+E=!#[0$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#ZtA1!sxA=!sx0C!xo<4find!#n[;3fs!#nx,5Lists7ListDef3nth!#W2d!#GI%_free3ZRF!tY=snd!$#[@;bv_unsigne!#U'n6DKitDA=ds6a!#c}&D!#HAe4cellK!~bM2!zjD5Psatz06!sOK2!tLN1!#3h?3!sD@2!#3hE8!sJF5!}dI3!~VE4!sIE!u'G!t8F!sIF7K!|p:6Forall02I!z+_!#gT$8sidecond!#hJ`!st+c_deno!#Ni_!#i>+3mkE!~W=app!t5i6NoVals!ssi2F!#l3i3F0'K!xOo5!st_!$67,4expr0:!stp3!stp2!stp1!wLp1K!$K+?5Instr;branch_!sX&!tNo3!stf6!#LT$0!$@Sn9!#Qg$Sym6sh0_rd!#6fE6!$%08or!$@zf3rdnC!y^i2ed!#^gC1!$Q4:?!s<26BvBase=bytes_le_to_Z!#Oyxapart_ij!u}`FillWinMem5!sv$!#DJp:zr_!#Sz%!#6uh=symex_read_le!#d#78eq_ind_r!#?^H!$BK<6modulo!sF<9mod_small!#SXA9and_morph!sOB6eq_iff!uM9!#U+$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#V&Dapp!v@<7div_mo!$H^<=mod_pos_boun!sMBneg!sM25!u&%PreOmega1Z;div_0_r_ext!sL>mod!sL'!#HCJ!#EQ>3Pol!$MkA3!t6K5!sOK7!#7#E7!#FDD5!#7J75False!$48-!#Fa81!#Eke9scs!#Eln=!tj%_of_rev!#\t73and!u2a!t=,7pins_okI!#@bn0!#:xjvv!u\i8vb_go!#HTk8f!sup7rg!su$I!#Arl!$\GtE:sh_top_leS!|Ef7flat_ok!sqf6sok_ok!#@pJ>Riscv!sE+8store!tXb!x:,>!#=w$!s{'!#4M2!#i:%e!#hPEe!#:ZA7!#jI%!#>><to_na!#4Ei8!zb&!{Y]!$I',6acc_in!sqg<rng_acc_litZ!ua_7!ua%F7accs!x}b!sr'8run_accs!#M+e3cfg01!#3%e5aview!$CSj;entry!$q6$!vQg<!|N$F!#h[%!ude9sym!$r|%!v[g6s!uf$00K!srm!tfg!u]-!#_Pf3run!$vJ=N00!#j3@5bv_eq!#8ufregs!#8uj_reg!#=Ijchanged!stjsr_pi!#Pr`!~<'sr_id!vMginv!w?i4s_pc!snf9mem!#H8d!vF+_log!#Zf[7CatExec6wbytes!#YTRZ_to_le_!sc$!$#P9x!#Kea!#rN$>!s7$!$d}%flC>!sxZ!#DE;3FXG4Walk>DI_s!$YY'E!#ubt<!t/%adlerD!t,vAF_!x<%_ZD!y/dD!$j?$_!xX0!#Xg76!#[6$!xZf:in_franges!v=vframe_keep3D!y]~;spill!t6$D!#^^;tra!#6+g6s!$Lhc!#7l+:!$]n$_sub".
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

(* the stops of this text's EXTRA walk: the three callees of the both EXTRA code (__asan_memcpy, crc32_z,
   flush_pending: a call on both); its one run ends at flush_pending. The inner stops of the EXTRA code (NAME's body,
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
Local Abbreviation EXSP2a := (DGzA_9.EXSP2a p sp).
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

(** * The first trip's crc32 return (+0x12e4, a0 = the crc): strm->adler := a0, gzindex += copy, on to the inline
    flush_pending (+0x1324). zlib 1.4 (                  , a14.dis +0x12e0 .. +0x1330): the call is crc32_z; on its
    return s10 := strm + 32 (SP + 208), s1 := S + 24 (from s3), s8 := strm + 24 (SP + 144); &s->pending_buf_size goes
    to SP + 72 (EXSP2's first cell; EXSP2a's &strm->adler is at SP + 48) and the copy is read back from SP + 24 *)
(* BOTH image (both-patched.dis deflate+0x1718 .. the call at deflate+0x1744): from the first trip's crc32_z return (+0x1718):
   the shadow byte of strm + 96 through s4 (x20), strm->adler := a0 through s7 (x23), strm from SP + 144 into a0,
   then gzindex += copy through s6 (x22: the shadow address of S + 64), s9 (x25: S + 64) and s11 (x27: the copy),
   and flush_pending IS A CALL: the run ends at its entry with a0 = strm and ra := +0x1748. The both code loads
   none of the ASan run's three registers for the inline flush (S + 24, strm + 24, strm + 32): no exit fact on
   them. The run stores nothing into the frame *)
Lemma t1c_blk : forall regs m1 m Y (regs0 : bvmap 5 word) lft c v,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  EXSP0 m -> EXSP1 m lft c -> EXSP2a m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 96) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 96) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 64) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 64) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v ->
  0 <= v < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzindex Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1718)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a)] m1 m1'
    /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzindex (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzindex Y + c))
    /\ AF M /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M)
    /\ EXSP0 M /\ EXSP1 M lft c /\ EXSP2 M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1748)) : word) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRs FRsd FRz FRzd G HH HKW.
  ltac2:(KReplay.run1z (kr_t_DGzA_E ()) [] "#9ZZp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nQ1>g005TS1CQ!s%$g0062S1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg007JS1Ef6f5f4O<g008hS1F!sY>Q1Ef6O8g00:CS1Gg00:^S1H!sF$f7f5O3Q!s<$<8S1I!sn,5flush!sL&O5g00=QS1J!sG%!s;%3O2O2g00>mS1K!tP-spf8O4g00@ES1L!sX,9f6f5!sq$A]!sQ,:O3g00C6S1M!vm%CPS1Nf=g00DWS1OQ!ww$E:S1P!we/Qg00EXS1Rg00F4S1SQ15Q1QO2dO3!td$FWS1Tg00GaS1U!t9$Q!sh&2Q1;!sk%VO1S1WO2S1XO1S1YO3Q!tT$Q1Nf>Q!tJ$!s[-!yT$ZO1S1[O1S1\Q1RQ!tF&\!tF&Q!tA$H>S1]g00H[S1^Q!s1$I8S1_p,1pO1!sx-!s%+1!uN+`O1S1aO1S1bO1S1c!s<%dO2S1eg00JDS1fQ1Q!sk$!s\,gO2S1hO2S1i!t,7!s%A1!s%O!t?&jO1S1kO1S1lO1S1mO1!s$QS1n!s,%oO2S1pO1S1q!wD/?!wD-!tG%!wD$rO1S1sO1S1t!wD-t!wD,Q1eO1S1u!sr/@!x81!sj$vO1S1w!sj-w!sj/]Q!w~$p,1S!s\$!~V$xO2S1yQ!w,%zQ!u0%{O1S1|!t</A!u01!x9$}O1S1~!t<-~!t</yO1S20!sj/B!ut4`O1S21O1S22O1S23!sr,23!sr,f<O1!sn/C!sn-ZO1S24!s^-4!s^5Gg00JaS25g00K=S26f=!|Z$K[S27f=Q!z9&xO2S28O2O2Q1GQ25Q26g00L7S29fBO1O2Q27Q!s2%Q!zl,lO1S2:O2S2;!sa0f@!sW$f@Q!s?%g00MX!#5fB!#4M'ra!#5@-p,2HHO<Q1G!t,%p,1K!sF$O2S2<!s7$!~g$!tc+mO1S2=O2S2>O2S2?O2S2@!se+Q26p,1SO2S2AQ25!y%/!|O2!s++s!{R62BO2S2CQ!t2%DO2S2E!t2'7!v[%O:S2F!~~%O2!t9%Q!s7'g00PHS2GQ1Qg00PeS2H!u|$O1O2S2IO2S2J!t&$O2S2K!u3/g00RES2L!t#3!s7&Q!sc%M!sc+N!sc2SQS2O!sc3!s7&Q!t_'T]S2P!t_-QO2S2R!sz+S!sz2V@S2T!sz'S2U!s}'T!s}+g00WSS2V!sz&!w5$7!sT%WO2S2X!vg&YO2S2Z!t,/Q!#6b&O2S2[!t$&!#6v;jO1S2\!wh%]!s,%^O2S2_!t-&`O2S2a!u52Y8S2b!zH$!v2/!s8'!#8;$ZDS2cg00ZdS2d!#={$[Dg00\eS2e!vH'!tr$fO1S2gg00^CQ!sA2hO2S2i!ve+j!tS/_fS2k!tS-7!tS$!s8'g00a1S2l!tH%bI!t$3mO2S2n!t$+oO2S2!|/$qO2S2rO2S2sO2S2tO2S2uO2S2v!}e&@Q2vg00chS2wQ1>Q1>Q2wQ1BQ1B!s/,1Gg00dBS2xg00ePS2yp,3RNGg00fkS2zp,2fxfLQ1OQ1<!#;S91!|i1!s>21!x~$S2{O1S2|!|{3}O!}86~Q1RO3S30fJg00h2S31O5Q!t['2!t[71!s+11!tj4!s5$!tS$32!t4$33O1S34!tN5!tV+35!tV&6f1Q31O5S37O4!vQ%iLS38g00jYS39g00k9S3:!#DT$O2S3;g00kYS3<!s9%Q1XQ1EO4g00l9S3=Q3;O1S3>O3S3?fKf0O3!zx$!#E0JQ1Ef0f1g00lYS3@g00n;S3AfIg00oZS3BQ2efIO1fE!#7c$]Q29!s6$FO2O2!#6q%!#E^B1O8S3C!|`&!#EZ&1fH!tz&!#EU91O5Q!#EP-1O3O2S3D!zS%!#EQ21O4S3!#6]$!#ER,1fGfFO5!w0$11;S3F!sX/3S3!ta%!#<#&2!#<#,3O1!w{&HO2!zt:!zn-!z>83I!si&JO3S3K!t:824!sJ&L!#>V%!#4z&1S3MO3S3N!tq9Q!s]&OO2Q1YO3S3PQ16Q15O1S3QQ1Mg012SS3Rg0133S3Sf0Q39Q3QQ3H!s/'L!s/&!ul,r!ul&Q3=Q3QO1O3O3O3S3TO2g014@S3UO3S3V!t_,4f1O2S3WQ1NfNf1O2O3!#Ln$i201rpB1120!yB$!s$4i213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2f0!#42$Q1GQ2EQ2uQ!#46?Q2xQ!#4+&!~J+PQ30fN!}3$Q!}3&Q38Q3?fO!|C[Q3@Q3AfMQ!|4%MO1fI!|4-MO1fJ!|4,!{g6LO3Q!{6'!zz7KfJ!zz$Q!ze%!yW%!x~%3P!x/$!wN'!wE%R!wE/!w@?!w9'!w4'!w//!v~$1GQ2KQ2t!w/VTQ30fR!w/7S!w/bQ!w/&QO1fM!w/-QO1fN!w/@P!w/BOfN!w/PV!w/g!v~$1GQ2NQ2s!w/VXQ30fV!w/7W!w/bU!w/&UO1fQ!w/-UO1fR!w/@T!w/BSfR!w/PZ!w/g!v~$1GQ2SQ2r!w/V\Q30fZ!w/7[!w/bY!w/&YO1fU!w/-YO1fV!w/@X!w/BWfV!w/P^!w/g!v~$1GQ2ZQ2q!w/V`Q30f^!w/7_!w/b]!w/&]O1fY!w/-]O1fZ!w/@\!w/B[fZ!w/Pb!w/g!v~$1GQ2aQ2p!w/VdQ30fb!w/7c!w/ba!w/&aO1f]!w/-aO1f^!w/@`!w/B_f^!w/Pf!w/g!v~$1GQ2jQ2o!w/VhQ30ff!w/7g!w/be!w/&eO1fa!w/-eO1fb!w/@d!w/Bcfb!w/Pj!w/gjQ2og014`p!#[Hc!#Ui%E!#TU%Ep,1KO2O2g016;!t,^AO<Q27!sw+g017X!t|j!sO'O2S3XQ25!s6'Q1P!#d0$3YO2S3Z!tD$97!u;b!tD$g01:TQ!#jA%!uH%S3[!vR$!s9$Q!#h>/sO1S3\O1S3]O2S3^O2S3_!t\$;n!tC$g01=C!v+aO!#aR&!#N<&!#[Q'!#b8%!#[`+!ti+9O1S3`O2S3aO2S3bO2fe!|`Qlfkfj!v3$g01>_S3cQ2y!#WE6!#OU0!s%3!#Od1S3d!#Ou6e!t#:!sy$3dO1S3f!s\5g!t]<!sT7hg01?f!ul>O6S3i!v:1Q2WflfkO;!u}%A>S3j!vbNmflg01BVS3kfkO1g01D6S3l!s2&ETS3mfkO1Q2efkO1O?Q1!#R/$CQ2H!s?%!#c`'3!sB-P!sB%P!sB-!s?%V!s?%!y5+3!#3f$!#7FUrQ30fp!#7F6q!#7Fao!#7F%oO1fk!#7F,oO1fl!#7F?n!#7FAmfl!#7FOt!#7Fe!{|%3eQ3gQ3hQ!yV7nfm!yV$Q!yQPpfoQ3kfnO1Q3l!s,%m!s,$2efn!yB4n!yB>n!yB;n!yB8!twSqfpQ3kfo!tw%!s,$m!s,$!xR%!tw2o!tw>o!tw;o!tw5!{9VvQ30ft!{97u!{9bs!{9&sO1fo!{9-sO1fp!{9@r!{9Bqfp!{9Px!{9g!xlOsfrQ3kfq!xl%!s,$m!s,$2efq!xl4r!xl>r!xl;r!xl5f1!ttQuftQ3kfs!tt%!s,$m!s,$!w{%!tt$g01G2S3nQ2yfu!#sr'!#<b&g01H;S3og01HZS3pO1Q2lQ1CQ3kftO1O2g01I9S3q!s:/O7!wo$!sy'!#sl&1QQ3o!s%$!#cT%r!sr'l!s^%Q!sm&l!sm8O!sm-!s`+m!s`1m!s`-g01JQS3s!se%!#dt&!vH&1SQ2e!sS$6!sQ%KbS3t!sQ$!sH$!sD'!#kZ$1M1S3u!sA2!#{n$1NTS3v!wZNvfu!sh'<g01P0S3w!sL$!v]&!uu&!uB&!sQ'5!{'/!~cV{Q30fy!~c7z!~cbx!~c&xO1ftO!~c,xO1fuO!~c?w!~cBvfu!~cP}!~cg!z+$w!{n4!zu'!{d,v!z6/!s5&!zp/x!{_1!{R-w!{R1w!s`6!{R:!s`0m!s`0!{M$x!{M9w!{M&Q!{H%x!{,+w!{H&Q3u!s<2!y$$!{>P!u-$!sc%<Q!{9-w!{9%!s,$!u%$!sL'!{91!ut+y!vV<x!vV1x!vV3y!vV<!s`0m!s`0!vV$y!vV9x!vV1y!v@+x!vV-!s<1!vVUzfy!sc'!vV0x!vV%!s,$!u%$!sL'!vV-!~gUp+01@Q30f}!~j7~!~jb|!~j&|O1fxO!~j,|O1fy!u%$!~j;{!~jBzfy!~jOp+01B!~ml{!zQ<z!zQ1z!zQ3|!zQ<{!zQ1{!zQ3|!zQ9{!zQ1|!z;+{!zQ-!s<1!zQU}f|!sc'!zQ0{!zQ%!s,$!u%$!sL'!zQ/!ur+}!ur<|!ur1|!ur3}!ur9|!ur1}!u\+|!ur-!s<1!urU~f}!sc'!ur0|!ur%!s,$!u%$!sL'!ur+!}CYDQ30!zl$!}F6p+01C!}Iap+01A!}L%!s1$O1f|O!}O+!s9'}O!}R>p+01@!}UB~f}!}USF!}Uk!#5%$!z&;~!z&1~!z&2!v>%!z,7!um%!z0/!sR$!yu'!sE'!z6&!sB8!z<T!xw$!ta%!sl,!zE/!s:&Q3l!s0+m!s0'!sX,!zQ,!u]/B!u]<A!u]4B!uA/A!u]1!sB4!u]XC!ta%!sl,!u]3A!u]+A!u]+A!u]+A!u],!}-YH!}-&F!}-:G!}-eE!}-,EO!|U$AO!}10!s<&BO!}4BD!}4A!vm,!}:SJ!}:g!yv'D!yv<C!yv4E!yZ/D!yv1!sB4!yvXF!wH%!sl,!yv3D!yv+D!yv+D!yv+D!yv-!u//F!tk/E!u/1!sB4!u/XG!sq$!sl-!u/3E!u/+E!u/+E!u/+E!u/'!{}YL!{}&J!{}:K!{}eI!{},I!{g%E!{}1!s<&F!{}CH!{}E!vk%!{}SN!{}g!yH'H!y+/G!yH1I!sB/H!yH[J!vt%!sl,!yH3H!yH+H!yH+H!yH+H!yH+!tf+J!tf/I!tf[K!sq$!sl-!tf3I!tf+I!tf+I!tf+I!tf%!{-YP!{-&N!{-:O!{-eM!{-,M!zp%I!{-1!s<&J!{-CL!{-E!vi%!{-S!$=Uf!y#%L!y#/K!y#[!tc$M!sl&L!y#6L!y#+L!y#+L!y#+L!y#&!tHVO!tM$!wt,!tH4M!tH+M!tH+M!tH+MO1O5!zGYT!zG&R!zG:S!zGeQ!zG,Q!z1%M!zG1!s<&N!zGCP!zGE!vg%!zGS!$@mf!xaSQ!uH$!v6&O!xa$1Gg01QIS3x!v4&Q1G!s{&!s6+Q38g01RgS3y!t2A!t$&PO1O8p+01R!sj%3!t4%T@S3z!s8$Q3[p,1KO3Q1=g01UJS3{!v>$A!u@%f0O1g01UcS3|Q1@O1S3}O3O1S3~Q!sP+!y?$1O1Q!sB%!vg%i241x!vl$4!v\%!{:2Q!{:+Q!{:+Q!{:+Q!{:]X!{:&V!{::W!{:eU!{:,U!z|%Q!{:1!s<&R!{:CT!{:ES!so%!{:R!$Dxc!s`%f0Q!zM%S!zM2T!zM'Q!zHJS!zH'U!un'1GQ!zC%T!zC/Q!yo2V!yo4!yj0!tb/U!tbST!tb'V!se%!tb-U!tb?W!tb>!{L2U!{L+U!{L+U!{L+U!{L]\!{L&Z!{L:[!{LeY!{L,Y!{6%U!{L1!s<&V!{LCX!{LEW!so%!{LR^!{Lk!y[,W!y[SW!y['Y!ua'!y[+X!y[?Z!y[?!tPPX!tP'Z!w[%!tP-Y!tP?[!tP<!{'2Y!{'+Y!{'+Y!{'+Y!{']`!{'&^!{':_!{'e]!{',]!zm%Y!{'1!s<&Z!{'C\!{'E[!so%!{'Rb!#7Ql!yILZ!yI'\!u-$!yI/\!yI?^!yI=!sg+]!sg?_!sg:!z02]!z0+]!z0+]!z0+]!z0]d!z0&b!z0:c!z0ea!z0,a!yr%]!z01!s<&^!z0C`!z0E_!so%!z0Rf!z0m!x`$_!x`?b!x`I`!x`+`!x`+`!x`+`O1O5g01VE!$=/B!tA$!w+$fb!#G{&WPS40!s_/!sK%!xB'!wY$8!sQ%XaS41!#Xj%!sH%!sD$4!sD%Z1S42!s8%1!s8%[NS43!sV-p!sV,!yk$!to'+01b!|t/!t&$g01\]S44!s?0!$~b,W!vo8d!#AH?!s$'Q1GQ!uk5c!uk/b!uk$Q!uf+c!uf'b!u6%!ua%b!#;W$!u\+c!se,!u\7c!uC/!sx$Q!uW1c!uWDe!uWF!~\Yi!~\&g!~\:h!~\ef!~\,f!~F%bO!~\0!s<&c!u>$!~\>e!~\Ed!so%!~\Rk!#RMe!yp5e!yp/d!yp2f!yp'e!yp/e!yp2f!se'e!yp8f!y\/f!yp6f!ypDh!ypG!u//g!u/'f!u//f!u/2g!u/'f!u/8g!ts/g!u/6g!u/Di!u/D!{wYm!{w&k!{w:l!{wej!{w,j!{a%fO!{w0!s<&g!u>$!{w>i!{wE!zH$g!{wSo!{wg!yH'i!yH'h!yH/i!yH2j!yH'i!yH8j!y4/j!yH6j!yHDl!yHE!tl+j!tl2k!tl'j!tl8k!tX/k!tl6k!tlDm!tlB!{4X21!{4&o!{4920!{4en!{4,n!zv%jO!{40!s<&kO!{4Bm!{4El!so%!{4Q23!{4g!y,$l!y,2n!y,'m!y,8n!xq/n!y,6n!y,C20!y,C!t]/o!t]'n!t]8o!tI/o!t]6o!t]D1!#\j@!zbX5!zb%23!zb:4!zbd22!zb+22!zL%nO!zb/!s<'oO!zbA21!zbD2!|~%!zbS7!zbg!xv&21!xv&20!xv722!xb-22!xv522!xvD4!#bbB!tB33!t-/3!tB63!tBD5!#[e>!z8X9!z8&7!z8:8!z8e6!z8,6!yz$22!z81!s<&3!z8C5!z8E4!so%!z8R;!#rJf!x[15!xG/6!x[66!x[D8!#aBB!sn$7!t&67!t&D9!#ZQ<!y]X=!y]&;!y]:<!y]e:!y],:!yG%6!y]1!s<&7!y]C9!y]E8!so%!y]R?!y]g!x/$9!xC6:!xCD<!#_nD2;!slD=!#Z9:!y/XA!y/&?!y/:@!y/e>!y/,>!xq%:!y/1!s<&;!y/C=!y/E<!so%!y/RC!y/l=!x,D@!x,:p+028!%PuC!wq$!#^5&]kS45!sz$!#]o&_IS46!#<P%@p!#]C$`]S4!xD&!sB,!$b'+2I!sB5L!sB>!%^a'Q!sB5!uq-!sB3!$Bf&g01agS48!sG%!%UE$25!%\T+f1O2S49!%\k$f2!s5%:Q2iO2S4;!%b2$f2O2S4<g01c5S4=!t2&Ef4f3O4!vr%S4>!v{+000i254len'!w1$5i262P!s2%!$k0%dHS4?!tz,!%pb&EO2S4!s6%!wD$O2S4A!u0$g01e_S4B!wD,!uB-k!uB0!s:$4:Q2nO2S4DQ!th1!t`%!tZ/gBS4E!wk5!};$!s?+!y{1!s?-!%`<'2hO3!vM%Q2mO2S4F!sK&A!to,Q2m!{\'!{V9O!#@F[F!#3^%D!#3^9E!#3^dC!#3^+C!#3H$?O!#3^/!s<&@!u>$!#3^=B!#3^D!}q%!#3^RH!#GXf!~@$B!#O<%!|_'C!#9w$!~63C!~6>C!~6>C!~6>C!~6>C!%hP+!~1149Q4;Q4<Q!}U+H!}U1G!{k>Q!}B+CQ4@Q!}%&Q!||%C!||/4CQ4DQ!ssBE!v853!s?0!|[9C!|[3!|P+D!|PS!vQ/D!x$9D!x$>D!x$>D!x$>D!x$>D!x$MI!x$1H!x$HD!x$5D!x$6H!x$ED!x$;D!x$;D!x$<E!x$P!#5PXJ!#5P%H!#5P9I!#5PdG!#5P+G!#5:$CO!#5P/!s<&D!u>$!#5P=F!#5PD!vp%!#5PRL!#5Pf!zj'F!|A9G!|A>G!|A>G!|A>G!|A>G!|AML!|A1I!|AHG!|A5G!|A6I!|AEG!|A;G!|A;G!|A<H!|AQ!vO/H!wg>H!wg>H!wg>H!wg>H!wgMM!wg1J!wgHH!wg5H!wg6J!wgEH!wg;H!wg;H!wg<I!wgN!#5$XN!#5$%L!#5$9M!#5$dK!#5$+K!#4j$GO!#5$/!s<&H!u>$!#5$=J!#5$DI!so%!#5$QP!#5$nJ!|$>K!|$>K!|$>K!|$>K!|$MP!|$1K!|$HK!|$5K!|$6K!|$EK!|$;K!|$;K!|$<L!|$O!vM/L!wI>L!wI>L!wI>L!wIMQ!wI1L!wIHL!wI5L!wI6L!wIEL!wI;L!wI;L!wI<M!wIL!#4IXR!#4I%P!#4I9Q!#4IdO!#4I+O!#43$KO!#4I/!s<&L!u>$!#4I=N!#4IDM!so%!#4IQT!#4InN!{b>O!{b>O!{b>O!{bMT!{b1M!{bHO!{b5O!{b6M!{bEO!{b;O!{b;O!{b<P!{bM!vK/P!w'>P!w'>P!w'MU!w'1N!w'HP!w'5P!w'6N!w'EP!w';P!w';P!w'<Q!w'J!#3eXV!#3e%T!#3e9U!#3edS!#3e+S!#3O$OO!#3e/!s<&P!u>$!#3e=R!#3eDQ!so%!#3eQX!#3enR!{D>S!{D>S!{DMX!{D1O!{DHS!{D5S!{D6O!{DES!{D;S!{D;S!{D<T!{DK!vI/T!ve>T!veMY!ve1P!veHT!ve5T!ve6P!veET!ve;T!ve;T!ve<U!veH!#3%XZ!#3%%X!#3%9Y!#3%dW!#3%+W!~k%SO!#3%/!s<&T!u>$!#3%=V!#3%DU!so%!#3%Q\!#3%nV!z~>W!z~M\!z~1Q!z~HW!z~5W!z~6Q!z~EW!z~;W!z~;W!z~<X!z~I!vG/X!vGM]!vG1R!vGHX!vG5X!vG6R!vGEX!vG;X!vG;X!vG<Y!vGF!~EY^!~E&\!~E:]!~Ee[!~E,[!~/%WO!~E0!s<&X!u>$!~E>Z!~EEY!so%!~ER`!~EoZ!z`M`!z`1S!z`H[!z`5[!z`6S!z`E[!z`;[!z`;[!z`<\!z`Fg01h]!y\C!&-~Cg01j@S4!$|V'2S4U!tp$T!#jm&2S4V!s8%!uW02S4W!s='L!s=0X!s='!#CI,2S4Y!s='!v'-2S4Z!s=&!xU/2S4[!sQ$!v=/2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4b!#53%UQ4b!}uYc!}u&a!}u:b!}ue`!}u,`!}_%\O!}u0!s<&]O!}uB_!}uE^!so%!}uRe!}ug!wJ$1GQ4VQ4a!wSYg!wS&e!wS:f!wSed!wS,d!w=%`!wS1!s<&a!wSCc!wSEb!so%!wSRi!wSg!wJ$1GQ4WQ4`!wSYk!wS&i!wS:j!wSeh!wS,h!w=%d!wS1!s<&e!wSCg!wSEf!so%!wSRm!wSg!wJ$1GQ4XQ4_!wSYo!wS&m!wS:n!wSel!wS,l!w=%h!wS1!s<&i!wSCk!wSEj!so%!wSQ31!wSg!wJ$1GQ4YQ4^!wSX33!wS%31!wS932!wSd30!wS+30!w=%l!wS0!s<'m!wSCo!wSEn!so%!wSR5!wSg!wJ$1GQ4ZQ4]!wSY7!wS&5!wS:6!wSe4!wS,4!w=$30!wS1!s<&1!wSB33!wSD32!so%!wSR9!wSg!wJ$1GQ4[Q4\!wSY;!wS&9!wS::!wSe8!wS,8!w=%4!wS1!s<&5!wSC7!wSE6!so%!wSR=!wSg[Q4\g01k!&S'_!&99&!s%%rO1S4cO1S4dO1S4eO1S4fg01m6S4gg01maS4hQ4f!sV&4fO1S4iO1S4jO!'%f$P!'5j$4k!s1$8O1S4lO2S4mg01n9S4ng01n^S4oQ1CQ4hQ2cQ27g01o=S4pQ4fQ4kg01o_S4q!sH$kO2S4rQ4jQ4lQ!s:&!sw$sO<g0209Q2!tS$t!&W=%2gO2S4ug020^S4v!#J_+1hO2S4wQ!'->$26!s7&x!s4'^!sQ3yO2!#OE-S4zg021OS4{Q1QQ2=O2S4|!$LT%1QO2S4}!tR'=!v'%26Q2>!sl3~!t?'QO2S50g0227S51g022SS52!t&%f1O3pB0000i272Ha!xe$7S53Q50Q51!t6'!t'/!sF$4Q!tl%1gO2S55Q!ta+1g!ta+!uT$56!td057!t#&!tO%1g!tO,!tI'8!sH&4x!tA19!tA&3]O2S5:!tA,3]!tA+3^!u|25;!t>03]!t>5<!ua0!sh0!sF$=Q4vQ1e!uE&>!u^'eO2S5?Q!xF,i!tI3@Q4vp,1S!s`&AQ2A!sU-^!sA-B!sa3C!tB$!'?R%5D!sZ'yO2S5E!sk-z!s_3FQ4v!#RA+!se%GQ2U!tG/!sF1!sh3H!tI$UQ2X!&<1&O2S5I!sr&J!sl&5IO2S5K!s}0!sK&!sw3L!sw'_!sw/M!sw&N!sw'MO2S5O!sw1!sK'P!sz3Q!sz'C!sz/R!sU&S!sz'RO2S5T!sz1!sK'U!sz3V!yv'`O2S5W!yv-!s7$X!yy'a!s_3Y!yy1`!yy5Z!yy1a!yy3[!tI&2:O2S5\!tI,2:!~?,;!tF3]!tF02:!tF5^!}|1;!tF3_!}|'xO2S5`!}|-x!tF,8!tF3a!}y1x!tF5b!tF18!tF3c!|$%G!wQ&d!sO%p,1GO2S5e!|42G!ym8f!xq&1]!sI%!&_?'[O1S5gO1S5hO1S5iO2!y:/j!tB&k!y:'jO2S5l!y:1j!t@8mQ3=g0237S5nO1g023cS5oQ!s3&4CS5pQ1C!s3%aS5q!s3'5?S5rg025cS5s!s;'6NS5tg026mS5uQ5ug027MS5vg027mS5wQ1Cg028XS5x!#:='5yg029;S5zQ!s<&lO2S5{O4g029bS5|O7g02:BQ!t6&Q5vO2S5}g02:df0f2Q4qQ3Rg02;VS5~O2S60Q1M!s9%<6f0f2O2Q5~O3dg02<bQ1CQ26f1O3O4S61i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q4mf0i2;7__arith!s<$;i2<7__sat28!s7$<i2=!s7&9!s7$=i2>!s7%30!s7$>i2?!s7&1!s7$?i2@!s7&2!s7$@i2A!s7&3!s7$Ai2B!s7&4!s7$Bi2C!s7&5!s7$Ci2D!s7&6!s7$Di2E!s7&7!s7$Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7%4!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7&!tx%Li2M!s7&!tx%Mi2N!s7&!tx%Ni2O!s7&!tx%Oi2P!s7&!tx%Pi2Q!s7&!tx%Qi2R4cstr!s4$RO4O>Q3z!#CO$g02=AS62!#h@$g02=^S63Q3;Q4fg02>:p,!'<Q&!#CY$!#Cy,O6S64Q!'?y'26Q26O4S65O4S66O3g02?LS67!sF&66O3O3Q1=Q1!&m6$!#A?%g02?iS68Q1<f0O2S69!#4,$69Q2_O2O2S6:p+01Lf1f2f1f0O2O2i2S2HxpB012S!s+$4Q1=Q6:!$nG-3!$t<1!sQ$1124g02@Sp+03;!#FF'+03!t3$FO5g02B3S6;!#kk$3;Q1yQ4j!#IJ%:O1O5p+034!#I=,!t:$!sD%!#Jr$!'@Y8!sM$O!'@\/!s9%!&aZ$!sv1=!tJ$!svD=!sv5=O3!#sIY3C!#ML%A!#ML9B!#MLd@!#ML+@!#M6$<O!#ML/!s<&=O!#MLA?!#MLD>!v@+!#MLNE!#MLe!x7-?!wZ&!x7B@!x75@!'Z>$!s]@A!s]5AO3!xlYG!xl&E!xl:F!xleD!xl,D!xV%@!xl1!s<&A!xlCC!xlEB!v>+!xlOI!xlg!wv=C!wv5DO3f1Q1GQ!#3y'EQ1]Q4@Q1PQ2]O1O2S6<Q4jQ!'bx&!#PR,PQ1:!sH%=!#@j$6>!'bz$6?!up%!s{5xO2S6@Q4jQ6=!sJ;!#B-&!'Sf$S6AO1S6BO2S6C!tW/p,!'^N$3!#B>$6D!tR&E!tR&F!t-:5iO2S6G!tR$D!tRC1v!tR%H!t2%I!tO%!tI$4lO2S6J!sh;dO2S6K!u#,6J!tn&L!tn&M!tJD2Q2!&}'+6NO2S6O!wQ9!tZ%P!t0&Q!t0&R!t0:2^O2S6S!ux$P!tTF1kO1S6TO1S6U!t\$2S6VQ4j!',I'!siF1!#Xx$6W!'#N'2S6X!x>75gO1S6YO2S6Z!uG&[!uG&\O5!t5;6A!vD%]O2S6^!s~$!v;&!&al0!s$'!u$0FQ!{J%!zv4FQ!zk:FQ!zK%!y|4FQ!yq:FQ!yT%!yH4FQ!y=%!y#4FQ!x]%!x64FQ!x':FQ!w^?FQ!w7%!ve1FQ!vME!#7yX!&DG%3!&DG93!&DGd3!&DG+3!&D1$3!&DG0!s<'!&DGB3!&DGD3G!so%!vr$!#7yL!&DGf!wr+H!zf;I!zf;I!zf;I!zf;I!zf;I!zf;I!zf;I!zf;I!zf@I!zf8I!zfG!sm/J!v2;J!v2;J!v2;J!v2;J!v2;J!v2;J!v2;J!v2@J!v28J!v2D!}pY!&G1%3!&G193!&G1d3!&G1+3!&Fs$3!&G10!s<'!&G1B3!&G1D3K!so%!vp$!}pMR!}poL!zK;M!zK;M!zK;M!zK;M!zK;M!zK;M!zK;M!zK@M!zK8M!zKE!sk/N!uo;N!uo;N!uo;N!uo;N!uo;N!uo;N!uo@N!uo8N!uoB!}:Y!&I|%3!&I|93!&I|d3!&I|+3!&If$3!&I|0!s<'!&I|B3!&I|D3O!so%!}:RV!}:oP!z0;Q!z0;Q!z0;Q!z0;Q!z0;Q!z0;Q!z0@Q!z08Q!z0C!si/R!uT;R!uT;R!uT;R!uT;R!uT;R!uT@R!uT8R!uT@!|\Y!&KF%3!&KF93!&KFd3!&KF+3!&K0$3!&KF0!s<'!&KFB3!&KFD3S!so%!|\RZ!|\oT!ym;U!ym;U!ym;U!ym;U!ym;U!ym@U!ym8U!ymA!sg/V!u9;V!u9;V!u9;V!u9;V!u9@V!u98V!u9>!{~Y!&Kx%3!&Kx93!&Kxd3!&Kx+3!&Kb$3!&Kx0!s<'!&KxB3!&KxD3W!so%!{~R^!{~oX!yR;Y!yR;Y!yR;Y!yR;Y!yR@Y!yR8Y!yR?!se/Z!tv;Z!tv;Z!tv;Z!tv@Z!tv8Z!tv<!{HY!&L=%3!&L=93!&L=d3!&L=+3!&L#$3!&L=0!s<'!&L=B3!&L=D3[!so%!{HRb!{Ho\!y7;]!y7;]!y7;]!y7@]!y78]!y7=!sc/^!t[;^!t[;^!t[@^!t[8^!t[:!zjY!&Lw%3!&Lw93!&Lwd3!&Lw+3!&La$3!&Lw0!s<'!&LwB3!&LwD3_!so%!zjRf!zjo`!xt;a!xt;a!xt@a!xt8a!xt;!sa/b!t@;b!t@@b!t@8b!t@8!z4Yh!z4&f!z4:g!z4ee!z4,e!yv%a!z41!s<&b!z4Cd!z4Ec!so%!z4Rj!z4od!xY;e!xY@e!xY8e!xY9!s_/f!s}@f!s}8f!s}6!yVYl!yV&j!yV:k!yVei!yV,i!y@%e!yV1!s<&f!yVCh!yVEg!so%!yVRn!yVoh!x>@i!x>8i!x>7!s]/j!s]8j!s]4!xsX40!xs&n!xs:o!xsem!xs,m!x]%i!xs1!s<&j!xsCl!xsEk!so%!xsQ42!xsol!wv8m!wv4p+03e!+PZ2!wQ$!wI%!sa+oQ1]Q1XQ!#|J$_!sl$!+gU2bO1S6`O2S6a!#|j%b!#|j%c!zD2!st'1PQ1cO1S6dO2S6e!s|%!sv$3!sn$f!u4/!s['!sA%g!sS$e!#4$[4!&C>%4!&C>94!&C>d4!&C>+4!&C$$3!&C>0!s<'!&C>B4!&C>D4!|O$!&C>R47!z3n41Q!y/%!x]342Q!xJ%!x>042Q!x30!sW/3!sW83!sW-!xbY!&Ah%4!&Ah94!&Ahd4!&Ah+4!&AR$42!xb1!s<&!&AhB4!&AhD44!so%!xbR;!xbo5!wp86!wp-!#4#$!u2-!wG$!u53!sa+8!~D&!$3\$h!sl$^Q6f!#3X%i!t5/!sR'!#3{$j!#4C%6i!#3|%k!y=[>!y=&<!y=:=!y=e;!y=,;!y#%7!y=1!s<&8!y=C:!y=E!sv$8!y=S@!y=o:Q!x9%!x-1;Q!w{%!wp$4tQ4uQ4wQ4zQ4|Q4~Q53Q54Q55Q57Q58Q59Q5:Q5;Q5<Q5=Q5>Q5@Q5AQ5CQ5DQ5FQ5GQ5HQ5JQ5LQ5NQ5QQ5SQ5VQ5WQ5YQ5ZQ5[Q5\Q5]Q5^Q5_Q5`Q5aQ5bQ5cQ5dQ5fQ5kQ5mp-0!s%+!$O$%!s%+39Q5ng02C;S6lg02CgS6m!$PN$DPS6nQ1CQ4eO2S6oQ!s?$Q!s:%!+#+&2S6p!s9'pO2S6qO3O3g02E9S6rO2Q3=Q5nO1O3Q!$YZ+EeS6s!sr$!s+3g02FCS6tQ1Cf5O2S6uf3Q!$Z-%O4f5!s2-2!s^&!s8&f5Q!s]%4O2S6vO4O4f1!sU,Q!$Zf+FaS6w!$YQ+tQ5u!s%$vg02GES6x!sB7Q5r!s=9w!tR$x!vm$!+>I:!s%;1!s%R!se2V!$@]+yO1S6zO1!s$aS6{O2S6|g02GiS6}g02HPS6~!w_%I3S7!yV%3O2S71Q!s4&!,1B%2S72O3S73O4Q!$]X%IVS74!vU7f7O6S75O7Q3|Q5uO1Q!wX9Q!wS]26O2S76Q6}!tv'9O2S77!tl&S78Q!tj:8O6S79!tjy!t_/2\O2!t\&!tY;9O6S7:!tY~!tY&18!tYD:O6S7;!tYE!tB?g02J:S7<!tM$<!|G-WO2S7=!x$'^O2S7>O3!|e,!{F$7?O!yw$@!u-$!t~'S7A!ta+!ufF!{3$Q71Q7=O3S7B!sl+CO8!s$'Q5}Q6!$a/$!$_n$!$_c$:i2T4__x1pB012Ti2U4__x!#8l$Ui2V4__x3!s4$Vi2W4__x4!s4$Wi2X4__x5!s4$Xi2Y4__p!sl%Yi2Z4__p!sl%Zi2[4__p!sl%[i2\4__p!sl%\!#7l>!$_m$6{Q1Uf0f1O2O2f!#EY%25Q26f5O2S7Df7!s:%7Df9!s0+;O!,%4&1]Q1W!wE$Q7?O2S7E!sk$!$jn%Uf5!wo$O!$jm/!s+812T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\f0Q2DQ2YQ2`Q3_!#O7'!$u:'!#?q%K!#O6'Zp!#]t&gp+047p,3HKWO>!wq$;i2]8__sat1!$eT%]i2^!s8'!$eU$^i2_!s8'!$eV$_i2`!s8'!xg%`i2a!s8'!xs%ai2b!s8&5!$gS$bi2c!s8'!yK%ci2d!s8'!$gU$di2e!s8'!$gV$ei2f!s8'!$gW$fi2g!s8'!u&%gi2h!s8'!u&%hi2i!s8'!u&%ii2j!s8'!u&%ji2k!s8'!u&%ki2l!s8&6!u&%li2m!s8'!u&%mi2n!s8'!u&%ni2o!s8'!u&%oi2p!s8'!u&%pi2q!s8'!u&%qi2r!s8'!u&%!$hz%!y]'XO2S7F!#AS~!#A;-!#A_:!#AS/Q1C!#@5&!#@3&!#?2%1O2S7G!#>z&!#6|Q!#6G93O6S7H!#4ZA1Q6}g02J]S7I!#5~,QO2S7JQ10Q1mO1O3S7K!#4o%O7S7L!#5_I!#6~$BQ7=O3Q6}Q!t1%7JQ1<O3S7M!sy'!#5_;!#5W$!#4o$!#4<&Gf1Q25f0!,3U&7N!#3\&Uf1!#80%O!s-$!$y?2!#32$Yf0Q2<!#Mf'<O!z2%;!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!$u7$g!s+$!$td$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!$ua$q!s+$!{$-!#[+%!u<'g02K@S7Pg02KaS7Qg02LoS7R!#J,%>g02N;S7Sp+04@g02OES7T!z,$9Q1!&R5$!s0$Q1X!s9'!#ck$!s='!#5]&!sC%+04:!s1,9!sK&!#Mu$=O1Q3=!xb$!,'i$!s$'g02ObS7U!s0$PoS7Vg02R8S7WO4S7XO3S7Yg02SBS7Zg02TPS7[g02U^S7\g02VlS7]!%7[0!s%g4jO1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7!sg$kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yg02X:S7zQ1d!#FH${!%5$$7|Q1!u$%pO1Q7zQ26O1O4S7}Q39Q!x^$YHQ5~g02ZV!sF'!sN/~!sN+[HS80g02\VS81Q7]Q!tS$82Q6]Q1PQ34O1S83O3S84Q81Q7yQ1dQ6NO3S85O2S86!sp%Q7ZQ!s[%4jQ7yO4S87!s@&80!s_$[Q7\!t-$uO1S88Q7zQ1x!uL$89!uL%8:Q1oQ1!+g/$!,N=$8;O3S8<Q!t:%=!t:-:!ux98>!sJ'~!tM088Q1xQ6BO3S8?!su&@!su-!sE$4jQ!yj/!wK$8AO1S8BO1S8CO1S8DO4S8EQ3=Q7QO1O3S8FO3S8GO3S8HO3S8IO3S8JO3S8KO3S8LO3S8Mg02]bS8N!}7'!#?/,^Q1ep+01T!#9r~!#9rg!#9h[!#IfF1!#Fp&8OQ7HO7S8P!#9,'8O!#8BHS8Q!#8E'!#E7%0O2S8Rf!y}$!%6v%!s3%T!#884S8Uf0Q2`!wc+p+03e!#8?~!#8?Y!y?~!y?Q!y94!#W~%!y>+!xhC5zQ7>!#OH&!xP:!%87&^O2f!#DU$!wR~!wR[vQ!$o-&8V!#E%%6ZO2!%7^+6[!#Kg0S8W!x0'!%;&$PQ6UO1S8XO2S8Y!%;2+8XO!%F0'fQ1Q!s7$S8Z!su3[!%;=/8X!%;=38\!%;=/!sh0!sF$]!yW0!yo0!yc:4v!#gW'8^!u_'f!um0!%EM28_!s\$!$wn%8`!sN'D!s\0E!s\3a!zw64vQ!#uW&8b!s`'a!sn0b!sn3c!{U`4vQ!${L&8!%>T%Q6=!t@0!%LV28e!s\$!$w\%8f!sN'P!s\0Q!s\3g!s\$!$yD%8h!sN'J!s\0L!s\3i!#T5+!#7cSg02_>S8j!#JiOH!#IIG1Q7>O3S8kQ6}!#JQ&oO2S8l!#JD'!#KsQ4O6S8m!tKA!t=%!#Jc+0Q3\!#=H$n!tE+!#[~,!srR6U!sr%o!#K\PB012Z!wl+g02_bS8p!#Km&Q1]f0!#\W$8q!vB$O2Q1Gf2Q25Q8qQ!$=G%!#Xg%f1!sQ&r!~'3T!#Wu-f0Q!#Y{%!$#t&2Q2[!#;'-1XO!#S>$!#6W~!#6WKi2s!#TX&!#VJ$si2t!s8'!vx%ti2u!s8'!w+%ui2v!s8&7!#8s$vi2w!s8'!w\%wi2x!s8'!#VJ$xi2y!s8'!#=}$yi2z!s8'!v2%zi2{!s8'!#VJ${!s+$!#<u~!#<uR!~NB!#BtV1!{W$!}v'!}k&dO2S8sO3S8t!#C5'u!|HBtQ5zQ8k!~H,!|5@!#CC'f0!{s%!tB%vO2S8wQ27Q8vQ8q!#`|%12Tf0!{=,1S8x!sr$!#>^~!#>^QO:Q2wQ5o!+18$8yQ8yQ1!+wL$?Q8yO1S8zg02`<S8{!#J;%?!,rA$g02aBS8|Q!#TU$AQ!#TPa;!#T[3!#TP%>!#TP:Q7UO3Q7VQ7WO4S8}Q7|O2!#4D$!+nv'O4g02bLS8~Q8yf0O2S90O!+yc%g02bnS91f0O1Q8|Q8}!#Ng'2O3S92O2i2|2bs!xi$|O2eQ!#WI+Q7XQ7}O4eQ7PQ7QQ7YQ7~Q8L!%d&%26O2S9!+zt&8|!sU$!t''S94Q94O3!sv4~O4eS95!sy,86Q8Kg02ckS96p!%geWW!%ge%!%f3$gQ4h!s2%!#C<'4kO2S97Q4nQ!%fl0Q4pQ3pQ26Q93!%fp$Q4rO<!#IU~!#IU~!#IU85y!#IUB97!#IM~!#IMXO4!x9&4fQ7^!x9%!%l9$2{O1S98O2S99!xA9!x8'Q7^Q98!zn&!sX%:!xL~!xL~!xL75yQ!%[-'!uS%;!xWD9!xW~!xW\S9<O@S9=g02eIS9>Q!%V[$3pg02fVp!%V[?9?Q65O4S9@!s\&4fQ!s:+AO2S9B!x^&8VQ!#OW'!#M|R8^Q8_Q8`Q!#Lt78bQ!#LDa8dQ8eQ8fQ8gQ8hQ!#Jd&!s%8Q!#x02!$0y%Q6l!$0V/7_O2S9C!$0j0rO2S9DQ6qO3S9EO3Q!$0X$!sf74jO2S9F!s:1fO2S9GQ9DO3!sc&S9H!sf&!s/+!tW3^O2S9I!s:&9GQ9E!sd+!$1{+!#;7%!#pt'sQ!$1|6!#q4%6O2S9Jf6!$1k,!s2/2!s2-!sq2v!sO03!$2H16Q6uO4O4O4!#_NB!#Nd9!#NJE!$#N+!x9%!-5H%2S9KO3S9LQ!s-%M!$$Z/!#OKG2!#OK$9NQ6}Q9L!#Cv+!$&wA!#Q$Q9!t[A!tM%!#Pg'S9O!#Pj<!so@6|!$'U09PQ7:!uFv;!uFBM!uF0!uC`!w[+S9Q!#S_:;O6S9R!u^G!$9F`!z3&S!w'$!$4k&!tc;<O6S9T!ta\!ud==O6S9U!$46~7!$4-B>O6S9VO7S9W!$5d~!w>$k!$5dC?O6S9X!$8r~!$8r%{O2S9Y!zN+Z!t_;@O6S9[!$7E`Q!$6Y$9!$#z&S9\!#mq+!#6H[7B!{5&83!#L=$]!#S8,2Q8sO3S9^!#6@P!sw%6NO2S9_O3S9`!sz-!t>'6]!t>%a!~r+!$81+!$89B!#\z,U!s+$V!s+$W!s+$Xi2}4__x6!s4$}!#]H/B012[!s+$\i2~4__p!$8E$~i304__p!sZ$30i314__p7!s4$1i324__p8!s4$2i334__p9!s4$3!#?JP8pQ!$'<'0f2O2S9bf2O2f!-:B%8rQ9!+7T$!#_3$7!#^`%2!#^`$9c!#_3+!#^K$!sc$8!sX-:!t/,2f4O2S9df4!#RM&!s^,Q9dO2f!-Cg-!#4|%f8O2f=!sP/1Uf4f6O2O2f?!$:R-6O2fA!s7/:O2S9efC!s:%9ef!,g8%7Ef:!tn%!ti+9!$-0$9f!z4$Q1]f:Q1d!#aI,:!yT$Q1]Q9f!y@%!$:wF!s+;!$;7B}!#bF-!s+$!$;=%!s+$~pB113!sn$31!s+$2!s+$3!$;[13b!uW&!&^c'9gQ3^!$=9'!,fl%Q2_!s<$S9hQ2[!,e<,!$<:2!#ca+,2spfOp!+WL&o!$<J'dp+03mp+041p+04A!$<T%H!|4$!#Ke~!#KePs!s+$!&$>$u!s+$v!s+$w!s+$!#^'$y!s+$Ri341ApB2134!yH,!#Xf$8!|>$i!yI'!#X|&yO2S9j!#_G$9k!$Ad'9j!#4/%l!s4$i!y\+!#YD286!#Z</87Q8Jg02goS9m!$$v+!$[>$]O2S9nQ!$iI,!s/+f@g02iCS9oQ!#]N-1C!#Zz%!sN+0O3i351zpB0135!#eT~!#eTo!#8H@1g02iaS9p!$%8+!#7b@S9q!v:+f0f0O3!}^%S9rQ!#d,~!#d,Xg02jHS9s!xF-fQ1QQ2GQ4lQ2c!$6-$9tO2S9uO2S9vO2g02jhS9w!sZ,9vQ4gQ1G!~U$7!s>/O2S9x!#6J%!sB1!t6/4lO2S9!{V$zO2S9{!t3$kKS9|Q2[Q9x!s+${g02l4S9}!sq$[Q4qp-0Q2[O2O3Q4n!#:$%27!w?$!wS$4!s4%!#cq$lZS9~Q27!&+-%1i361y!zj$!#<>$4S:0!{d5!#[e%!#qQ,9vQ9zg02m8S:1!#;Q51f!tO/!s1:f!sS&!t+$g02m^S:!&/h+nAS:3Q1f!ty&4O2i371m!t{$7i381n!s1$8Q1QQ1Q!tq'QO2Q9uQ9yQ!tf82G!tfE2G!tf/Q!ta'Q:3Q2G!t\,!tW%!tR&!x-$Q4sQ9tQ4lg02ne!#_[%!tF&cQ2c!t>:4o!#gU&cf0O!$d%&4Q!&Lt%sO<S:4OBOBS:5O<O6!#3[~!#3[K!$+>$!zm$:6!$+6+9y!#gx'9!&G>2:!&K=09y!$+'3:8!$+'/!sh0!sF$9!#sQH!#J,O8O!#5T@!#|D%!#Hf'::O7S:;!#Ib+!s}Y71Q5zQ!$If'S:<O7S:=!#G<B!yf$GQ8RQ!#|[$2>O2S:!s'$?!s?$T!~<$Q!-aP$S:@!#A]-!#t6,p+03gO!#yW$!#?1~!#?1\RO4O3O6O8Q2wQ!#tB-8zQ!#t52!#qo%82O2!#>H$1Q4jO4Q!#rE+Q!#r@0yO2O3!|x&!#r2587!#>t0=Q8Ig02oJS:AQ1yQ4lO2!&;%&CQ4lQ26O3S:BO1S:!#>Q'yQ1]!#8&%1^!s\'S:DO2Q9s!s6,E!$o~+g02okS:F!t1+!#qR%!sN$G!#HZ'Q:E!sB%:E!sB$!|4'g030RS:H!se/!tj%2S:I!se$!s7$!se%5Q:E!sB$!se-19S:J!se+:B!uA&:D!uW$!sM,_S:K!sM6EQ1y!sM'Q:D!s:'CQ:AQ6f!sT&!v>'6f!v>0!sF&S:L!v>%!s6+M!v>,Q:F!sn,!v-/M!v-&M!v-0Q:H!sU,!uv/M!uv&M!uv0Q:J!sU,!uJ+L!uq-Q:K!sH6MQ6f!sH,L!s:&!ul&a!ul3a!ul1!sF%S:N!ul&!s6'O!ul2a!ul6O!ul&O!ul5a!ul6O!ul&O!ul5a!uJ3N!ul3!sH4OQ6a!sH,N!s:&!ul&=!ul3=!ul1!sF%S:P!ul&!s6'Q!ul2=!ul6Q!ul&Q!ul5=!ul6Q!ul&Q!ul5=!uJ3P!ul3!sH4QQ6=!sH,P!s:&!ul&D!ul3D!ul1!sF%S:R!ul&!s6'S!ul2D!ul6S!ul&S!ul5D!ul6S!ul&S!ul5D!uJ3R!ul3!sH4SQ6D!sH,R!s:&!ul&J!ul3J!ul1!sF%S:T!ul&!s6'U!ul2J!ul6U!ul&U!ul5J!ul6U!ul&U!ul5J!uJ3T!ul3!sH4UQ6J!sH,T!s:&!ul&P!ul3P!ul1!sF%S:V!ul&!s6'W!ul2P!ul6W!ul&W!ul5P!ul6W!ul&W!ul5P!uJ3V!ul3!sH4WQ6P!sH,V!s:&!ul&Z!ul3Z!ul1!sF%S:X!ul&!s6'Y!ul2Z!ul6Y!ul&Y!ul5Z!ul6Y!ul&Y!ul5Z!uJ3X!ul3!sH4YQ6Z!sH,X!s:&!ul%1e!ul21e!#=p0!sF%S:Z!#=p%!s6'[!ul1!sn+!ul/[!ul&[!ul4!sU+!ul/!#\S%:[!ul4!sU+!uJ+Z!ul2!sH5[Q1e!sH,Z!s:'C!#K$&!#Jz,!&pk-!sl$!&ph'!ub%\!s4&!&ph-!uH/!t3&!#K]-!&k_%!st%AQ!si-!s>+!sd2!&ju-!s]%U!s]/!sC1!sb55I!s\%5K!s\0!s=&!sV6!#?5$Q5O!sV1M!sV;R!sV&T!sV1R!v$8!#N%E!&ew%!s{%e!v@2G!tT;j!sW&l!tT1j!sV6!#iPJ!s%%!$$I8bO2!s7%g032ES:]!s1&n!s-%3O!#vF&:^!sY'`O2S:_O3!s^+3mS:`!s1%4VQ!&e'&:aQ9CO3S:b!$%O&FQ!sM$Q:aQ6p!$=Z,6rO2S:c!tp&!s/+!ty3aO2S:d!s:&:_!s/'b!$'G0cO2S:e!t8-qO3S:f!t;0!t/3!s|>9IQ!sc4!$'XQ9Jf8!$&q,8!%6G56u!s=/!$'[4!s+%tQ1Cf7O2S:gf4!sx:3!sY0!$'}&8!sc&8O2!sV1!$+8F!#ueW!$<G${!#bN&!#SuA!#w{L2O2S:h!#uIG:h!tR0O7O8!#yjC!$Vu935?S:i!u1U5{Q9pQ76!tQ'6!$y]O!~&%ZO2S:j!$$f&xO2S:kO3!s~$<!}'%5cS:l!t=&71O3Q:hO!%8Y&!ujE!$+{S!$-n>9PQ!$'aH!tDQ!y6F:j!#Z&'m!v|G!vq+2BO2S:nO3S:o!$//l!t]+!zbB!tA%!$[47!$%Nm!$/'%!yg$6WO2S:p!tm'!$-s]!u}F!$7r$9YQ9K!zQ+Q!$/5F!$-%[78Q!$,4]:mQ!$+9F!$'dh!$WZ&8;O2!%+}$!$'SI!$':/1Q8lO3S:qO!$'2<!$'4Z!s+$}i394__x!#jL$9i3:4__x!$&P$!sf%!$'H5!s+$~!sJ$0!s+$1!#@<P!#H5,f8O2S:rQ27f8!#A</Q:Bg036FS:s!s7&!#IX%]f!'&^%!#I_&f2O2f9!#IG,!$&o/f3!$'I$:t!$'I33!$&h'!sX$!t_&7O2S:u!sc&7!#3H%v!sc47!#Ie%v!$dC+!sB%!$'V&:O2f>!$'V18!t+%wO2f@!sA%:ufB!$'R-<O2S:xf!%TV%:xfFO!$'R&;!$'R,f:!yo$Q1]f;!$'G0;!$'G&f:!u&&!#E-1!s+U!$'LG39!s+$:p!$'XK!$'L49hQ2[f|!$&y;!$XB'!#}i&}p!-2w&Cp+02Jp!'^U%4Vp+04Wp+04`p+04dp+054!$''%I!|'$!#jx~!#jx8Ri3;2r7pB213;i3<2q!s2%<i3=3H!'$~$3=i3>3H!'%D$3>i3?3H!'%b$3?i3@3H!'&$$3@i3A3H!'&F$3Ai3B2r6!s2$Bi3C2q!s2%Ci3D3H!'&|$3Di3E3H!''B$3Ei3F3H!''`$3Fi3G3H!''~$3Gi3H3H!'+D$3Hi3I2r!s?%Ii3J2q!s2%Ji3K3H!'+z$3Ki3L3H!',@$3Li3M3H!',^$3Mi3N3H!',|$3Ni3O3H!#4H$3Oi3P2r!t3%Pi3Q2q!s2%Qi3R3H!#4s$3Ri3S3H2!u$%Si3T3H2!u$%Ti3U3H2!t[%Ui3V3H2!sg%Vi3W2r!tg%Wi3X2q!s2%Xi3Y3H2!s3%Yi3Z3H2!u$%Zi3[3H2!u$%[i3\3H2!u$%\i3]3H1!u$%]i3^2r!sY%^i3_2q!s2%_i3`3H1!u$%`i3a3H1!u$%ai3b3H1!u$%bi3c3H1!u$%ci3d3H1!u$%di3e2r!tM%ei3f2q!s2%fi3g3H1!u$%gi3h3H1!tA%hi3i3H1!sM%ii3j3H1!u$%ji3k2H!u#%ki3l2r!s>%li3m2q!s2%mi3n2H!t~%ni3o2H!t}%oi3p2H!t|%pi3q2H!t{%qi3r2H!tz%!#rh$0i3s1q!s7$si3t2H!tr%ti3u2H!tq%ui3v2H!tp%vi3w2H!tK%wi3x1H!s1$x!$3+3:O2S:y!#5-$!$2n&!$2c$:y!#4y'!#rm3=!#rm0>Q8HQ!%4V+p,1SQ2BQ1yp+01h!$1k~!$1kQ8QQ!%1e$Dp,1Sp+049O!%1`~!%1`~!%1`~!%1`m:!#HX&!%1`BB!%1`~!%1`a!$`W-8YQ8[Q8\Q!%/aU!$`c~!$`c=Q!$+NW!%+Dy!#P#$z!#P#I!%'vB!so&!%'cT!s_&!%'P_Q!%'K3BO2S:{!%'K2:{!%'K5!sQ$|!%'KGp,1SO2Q2A!#4d%1l!%'A~!%'AR!s+$!$F3Lz!s+$!%&,~!%&,~!%&,]:kO3S:}!#YK'~!z_B}Q5zQ:z!|1,!%%zQxO2S;0O2S;1Q27Q;0Q:{!#K_%12Tf0!yl$!sv%!%%r~!%%rW!$4NI:O!%$%4!$4S$9!u_$!$4<9>!%#H3GQ!$~_/@Q8FQ!$~Zb!%Pu%!$~_+!s7+!#u:$!#Qj%!$~i$;2!$~i9!s[&!sS+!$Bu$!$d{';!%#'~!%#'~!%#'>9S!%#'H;2!%#'~!%#'[9<O@S;4Q!$yM+!x3&!$xt&;5Q9AO2S;6!$xw~!$xwzQ!#uT%!%h32sQ!#pa'2O2S;7!&$A-S;8!$u6v!#=\$!$tbI!$s,$!$Sy'!#>h,!#bQe6BO2S;9O3S;:!#bWS!#8d'!#?oIU!wJ&!#O4$:{!$d@+!'VE$!#]I+1!tg&;!$dG$!#]L/2!#]L'1!#8|%<!#]O/!#\q'!$Ff-,1SfO!#MK~!#MKW!$^rMpB!$^m78O2S;=!vL$!#Rg1;=!v<$!#Rg7@!#Rg0!%`q'Q!$^L-!'Y^+4=O1!s0,frQ!$^>$!sB,1!$/z&!%<T'!$[3$!$^;~!$^;U9qQ9rf0!tt&UO1!#?-~!#?-XQ9s!vv-9vO2Q9w!s80!$\M&5Q26!s?,O2S;>Q27!sc2S;!$l=%!sC4zO2S;@O2Q9|Q;>Q;?!s+$@Q9}!s/$>!$\A%;>!$\AA:0!y:7!$Wq&!tm,!$[r$Q!$Wb~!$WbQ:6Q:7Q:8Q!$VN~!$VN;!$UO%!%Sl,1lO1!#ur'S;A!#87,!$UgO7f0Q2;O2S;BO2Q!$UQ3!wZ%!+`P$4DO!$UR~!$UR~!$UR:8O2!#5N$!$URA8D!$URAEO4eg036cS;C!#6#$O2O6!s$3g037DS;D!sa/!%px%}Q8MO3O4S;EeQ;Eg038Q!s?$!t6'?Q8}O3!sU&8E!s/'!%qa'!%r4'!%rF&!%rs'!%sv+6!sS37}!#7s&O3!s$3S;Ff0O4Q!t}+?Q8}Q;FO4S;GeQ;Gg039eS;H!vO$=!&HB%BQ3OO2S;IQ!-I+&!sD1!0$6%\Q1RO3O2S;JQ1qO3S;K!sR<t!sR+LQ1uO3S;M!sR<w!sR+NQ1|O3S;O!sR<~!sR+PQ20O3S;Q!sR;23!sR+RQ1Tp+04<O1O3S;S!sY53LO2S;T!sN&;!sN%UQ51O2S;VO2S;WO2S;XO2S;YO2S;ZO2p+044Q;HQ;KQ;Zp+043!s4$MQ;Yp+042!s4$OQ;Xp+041!s4$QQ;Wp+040!s4$SQ;V!&\R$;HQ!t=$p+03nQ1R!$6n$!s$'!t~,;IQ1TQ!%SN'B!%SNb<Q!%SY2!#3E%?!%SNH;[Q82O2!-ib&!ts&J!ts&;!%{m$|Q7zQ1oO1S;\O2S;]!sW4L!sW-{!sD4N!su08:Q!sm%^!sO4P!sO,89!sD4R!sm-]Q8AO1S;_!sL4T!sL1BO1S;`!sL&51O!&Q:/S;aeQ;aeg03:@Q;[!yb&9Q3:!$6n$;NS;bO2S;c!'w^%;bQ1QQ82O4Q39Q!s=0\Q;]!s=6tQ7{!s=6wQ;^!s=6~Q89!s=523Q;_!s=64Q;`O4Q3=Q;c!xV3S;dO3S;eeQ;eQ;HQ1GQ2AQ!,sC%!&M[S!s%~!s%0!&MuHS;f!sKE!s$AS;gO1S;hO2S;i!#B`$1GQ7FQ27Q1XQ!s?%jO2S;k!sB&3X!v\$!}G&!#YS$lO2S;m!sG&!$y&1!si%nO2S;o!sH'5Q26p+04=O2S;pQ27!s3$Q1PQ;fO1S;qO2S;rO2S;s!sY3<O2S;t!sY&!0;Z&;g!uB%uO2S;vO2S;w!s^/!~j&@!#ET$x!#E7+@O1Q!t;%yO2S;z!#6#%{O2S;|O2S;}O2S;~O2S<0O2Q;HQ2AQ;i!#vp~!#vpc<!#vp~!#vp~!#vp~!#vp&!&/kr!#qLB!#Y6%!$w3'<1O7S<2!$G;I1!%Zl+!|T$<!#HC'<4!&AgVQ:{!$w#$<5O2S<6!$vy$!t%%7!#p34f0!#oy+!ym~!ym\O!#@D$kQ<0Q;HQ7FQ;jf4!z'~!z'~!z'0!&H'KBQ5zQ<3!#vbP!td%7NQ27Q7O!xm$!xj9!&GG+@!xk~!xkamQ;~Q;HQ3XQ;l!#7>~!#7>Y3Z!#o,'!'<h$!u4$!#7B~!#7B~!#7B~!#7B~!#7B7!#y5$!#6]$3YO2S<8!#i04!#7GFy!}6W!&Qz+!'K9%27f!#tZ$!}C83X!y^~!y^g!}F&oQ;}Q;HQ2[Q;n!#A^~!#A^Z!&D70h!}G~!}G~!}G~!}G~7HQ::O7S<9!|m+!#@VV:>O2S<:Q!#@A:[!xP~!xPh!|9&sQ;|!s/$pQ;r!|9~!|9\7p+04U!+Za$+04Up+04D!|?~!|?~!|?~!|?~7HQ!#j|/!#JLLq!%g{'!&SkI<;!|q/;B!#:/&;q!#:/6S<<!$;B$!#TB$U!y7~!y7f!|~&wQ;{!s/$tQ;v!|~~!|~aT!&i$$+04Tp+04F!#:?~!#:?~!#:?~!#:?~<!|~Xu!|~R!#D3/7f0!%L-%!}&&u!#NP:!}#'T!y8~!y8f!}#&zQ5!#mD$xQ;y!}#~!}#]!#a=%XO1Q2;O2!s5,p+04E!$Vy~!$Vy~!$Vy~!$Vy'<;Q!#8S+!vW,!vc~!vckO4!#tG8!#gS%g03<\S<=!#tI%C!#tIb=!#tT3!#hK,!#tIE<>Q7uO2S<?!$Em$<?Q;!,??%!#iX,<=Q<>Q7vO2S<!1:9$Q<@!sO>wO2S<A!sO&AQ4k!sO;xO2S<!#>M$Q<B!sx=8AO2S<C!sO&!#?i%!sO8BO2S<D!sO&D!#6:$!sO8CO2S<!%UQ%<E!sx'!#tk3<FeQ<Feg03=fQ<>!#tf%4oQ1!sg$GQ3<!$I/%7uQ;hO4S<HQ39Q!s@0v!s@&I!s@4wQ4kO4S<J!s@4x!sZ&K!s@38AQ;qO4S<L!s@4BQ;uO4S<M!s@4C!sZ&NQ3=Q<GO1S<O!#ty1<PO2S<QeQ<QQ1RQ51eQ51eg03?5!zl&D!zlc>!zw4!zl&A!zlHQ<OO2S<ReQ<RQ;Hg03@DS<S!$'L%C!tt&E!ttc?!u#4!tt&B!|bJTQ3<g03ARS<UQ3RQ81Q!&|m$8;O3S<VQ3UO4S<!sR$XQ1GQ!u:-!sc$Q!s^&5!sP&YO4S<Z!sP?4!sP&[O4S<\!sP?<!sP&]O4S<^!sP??!sP&_O4S<`!tvA5~O4S<aO4S<b!szA!sP%cO4S<d!#uh$<eO2S<fO2S<gO2S<hO2S<i!#uh%!}i$1p!$F5&Q1i!$nm$28O2!#:O/!$MP;!#:C$!#:U-!#DZ{!$M/;!%>7&!%?-6;7!&D--S<j!&D=/!s2-O!%>Yz!$]>':pQ8s!%2w+!%1+A!s}G!$=/-!1S1&O3S<k!t238OO8S<l!%>RE!%:1\!%6c&S<mQ8m!#HYK!sc%!%2-&S<n!%1wO!#H\'C!{3']f1!&&a$<oO2S<p!&qU'f2O2S<q!#Hl$S<r!s/%!|]$qf3!{i%!sg%!&3k&!%+e?Y!#bp0Q1ifAp!'n}$!tz$!#Al~!#AlQg03B^S<!%UE$!#Og~!#Og~!#Og'!#ba,!yp@8t!|2$!'?LW<:Q25Q<o!'?%=!#c10jO3S<!$D?$!#GU~!#GUR2!#GF$!{@'Q8|Q<TQ7|O2S<u!$pY&!#8I$<u!#8I+O2eg03D;S<vQ<TQ<VO2eQ3Rp-0Q67!#9c%<WO3g03EFS<w!#:+-62!sG-S<xO4Q!sl&xO2n010!s#$20101eQ<XeQ;HQ<ZQ<iQ;HQ5?!#:#&!|e'6N!tb&S<y!z{~!z{~!z{0!'5[,!#5mE!&r4+<z!#aCJ{!tj&8SQ<p!#a56|!#pY4j!#OP~!#OPXS<}!#4Z~!#4Z~!#4ZU!$cw'9_!'MA%!&&K'<~!#4hU!$b|$!|I+=!#:c4YQ!#4]~!#4]Y!#4[7yO2S=!#=j%=!#4^+=!uW-O2S=3e!#3n%85!#4\6YO3Q!#4W:YO3S=4!#4W'=4!#4W5Z!#4W$\Q<h!#G`+9n!#G`+X!&CU$!#G`3!#[1~!#[1D!$42XC!#4SN!&RV+!$[EE!xK&Uf0!'`r%!x],7O!&Em$=5!#<a0f0!&JU$N!$[M~!$[MWR!$9f~!$9f~!$9fU!&YD%M!$9fZ5!xQ&!|3+!$9nBB!#b\~!#b\\!#4N382O2S=6!&NT%!#4K&6!u_,O2!#4H'4!#4H6[!#4H=[O3S=7!#4H+7!#4H5\!#4H$^Q<g!#U&,{!#4H+z!#U&R!zo~!zo/!#Ny+!#U0W!${U$3O2S=8!#U'/3!s29!#U7~!#U7$9YQ:k!#U74!#S~]<m!&e^:5O6S=!'y3\!&f_<6O6S=!'xY-!#T@$!%_;S!%=#3!#TT-;<O2S=;Q!#T4-!#TS$!x>$<!&`x$GQ=<f6!#TH-3!#TH8!#TN6!%Z5$!%=D,D!#Ft/,1SQ1zf=p+03jp+04>O!uL%!#9U~!#9UR<!&Ar$!#G,~!#G,~!#G,+!$RTI:}!#Ta]6Q25Q;<!#9S=!$R/'>O3S==!sq$!#T\~!#T\h8:O2S=>!#T\0=>!#T\/!#9W&<!#9W6]!#9W=]O3S=?!#9W+?!#9W5^!#9W$`Q<fQ;HQ5E!tR%!|Q$6B!#K&'@!#TM~!#TM~!#TM[!%D_+=A!#TMI=B!#TM+=;!#TM5=Cf!$``->!#TH~!#THY=D!#4A~!#4A~!#4AU!%9$$!#T=+=E!#4DV;!|2&F!#T65!#47~!#47Y!#457!u7$G!%:+$=H!#48+G!~c,O2S=I!#4;'?!#4;6_!#4;=_O3S=J!#4;+J!#4;5`!#4;$bQ<!$r1&5?Q<yO!%st'd!&p<$=KQ!,so%3FPS=L!t@+1u!%&R$5~O3S=M!#T\~!#T\~!#T\+!&`-D<zQ<~!#TNH!&_@$<pQ=0!#T42!#ah1!#T;~!#T;X;HQ=KQ=M!x?~!x?S!x<3!%N%O8sQ6}Q9_!#Jn&!x':Q=K!%N%~!%N%Xg03GPS=N!},,eQ4jQ!#fS~!#fS~!#fS]8tQ5{O3S=O!#9?1P!#>qJQ!#fY1Q<o!&Dc$=R!#9M%S!#?/6T!#f`~!#f`YQ4gg03HeS=U!%Yj+j!#9B%!%Y=&!uQ$V!%Yj+=UQ2cQ25g03I?!%Yl3;3!&sD,!~Y~!~Y~!~Y5!&9y$!&D@+!~Y<V!~Y~!~YZS=WO4S=XQ!-&U+eQ!-&@,1]Q1eQ9tO2S=YO2O2fzf1g03IaS=Z!sX-8Q1<f1O2S=[O2S=\Q27Q=[Q=YO2S=]!#Uv%!s<'!s{%!yQ%^!#?o$_Q9|Q=\Q=]!sM3!&z/-lO1S=`O2S=aO2Q9~Q=\O1!%J%@=[Q=[!%Is%!tj%bQ=YQ=a!&|v81]!&~^E]!sS&!&|v41]!&|v8S=c!uB$e!%bV&eO2S=dQ9tQ=`Q:4OBS=eO<O6f0O4Q=_!#@u~!#@uT!#6w5!%\tD!$3cV!$+4%!'RXI2Q5zQ=O!#V~&7!#B8B!stA1!tI0S=f!tLG!'ph,!#_ZH!y}'!|G$8v!%\^$7f1Q1]Q8v!{z&gO!$H7%25f1f!|-$hQ27f2Q8rO!%\G:!}9%JO2S=i!&8r+H!#QI~!#QIXi3y3Hx!&/y$y!%L]%!-6b%O8!$OK&=3!s+$!#J6%Q!#J1-TQ=2O1g03JHS=jQ1UQ6N!%_v$1!#JH%!#Y\%!#L#/85O4!#LO4a!#LO=aO3S=k!#LO+k!#LO5b!#LO$d!$Y7%1GQ5EQ=@!#LO+x!%am$=l!u?520!#LJ-m!#LJ~!#LJ~!#LJ+!%Vv<<1!}TE=AQ=E!#LfH!%VU$<!+\z%=;Q=F!#y|4!#Z1&!#Li~!#Li\lQ=m!#A6~!#A6~!#A62:kQ6}Q;9!#A6Cl!&3^~!&3^Y!#Ld-yQ4jQ!#^o~!#^o~!#^oW!$Kr%}!#Ld%n!#Ld1o!#LdJp!#_$/1]Q;<!#:j%q!#Ld%r!#Ld6s!#_6~!#_6YQ!#G3/y!#G32y!#G3%tO2O2p!0?9$Q!#G1+y!#E;%u!#G#&!sS$!2iX%!s<+!so%!v?%w!#G#$xQ9|Q=uQ=v!sM3!#Fo$y!#Fo%u!#FoH=bQ=tQ=y!#Fd_=cQ1y!tx$!#F3$yO2S=z!#F3/{!#F3+x!#F3~!#F3~!#F3a!#u^%!#F3On!#F3K!#E^H!&4L,!#E^U;0!#E^/;0!zY&!1g:%GQ!#EU&:|!#EU;=ip,1S!#EF~!#EFZp!#E?@I!s+$l!#E?8HO1Q!#E:%B!%l3%!#E:>?!#E:6c!#E:=cO3S=}!#E:+}!#E:5de!$om3g03Jh!$aL/9Q3:!s{%O2S=~Q<WQ39Q=~Q<Y!s/'[!s/']!s/'_!s/'a!s/'cQ3=Q=~!%_B3>0O4S>1eQ>1Q7PQ3:Q3:Q;bQ1CO2S>2Q4oO2S>3Q>3Q3:Q!s7$p-0f0!sM+p-0f1g03L7S>4!,8Y%3<Q1=Q4o!%p=+!$hD$K!$hDbE!s1,D!$hD/H!$hDGf1O2!'VD$f!'TM%z1si3{1kn200113600012113z13{i3|1a!s?&|!s?'613!&gl$|S>5Q3<!v1%Q3<!v+%!$i:$O4!&;s+S>6Q39!v^$!sS5yQ1dO4Q4jO4S>7!sN<82Q6]!sN+8!sN=:!tK49!sS=8Q1x!s{+:!sN&>:Q3=Q>3O1S>;O3S><O3S>=O3S>>O3S>?O3S>@g03MBS>A!x^&1]Q4!&Wr$Q1]Q1UQ5PQ4yO!-j`,Q1!&<W+2c!to+1S>Bp,4FRzd!#:%%>BO2S>C!#ax~!#ax~!#ax89S!#GhB!#eO,!vR+!#b2~!#b2Y>DQ:!1v=+Q1h!'Pc-1hQ26O3S>EO1S>F!s<'!sS+]Q2GQ1h!y0%!'cB/hO2S>G!'9r1!t3056Q!#{R'>G!#C>$>!-r@0Q:H!s[227!tb&2S>!%mM$!s7$!sf%5Q>G!':14!sf0>E!u:&4y!':72!sN9>!0:e+!sT+4y!s@'!'=1&!sZ%!v>+e!v8,1i!'<~'!v2%I!'<~3!v+5I!v+&I!v+5!t:'!us/I!us&I!'<~6!uE11i!'<~4!ug2I!'<~-1i!s:'!ua$!-|v%!ua,5M!ua,5!'M_%!-}C&>J!ua1!sc'!ua0J!ua&J!ua4!t:+!ua/J!ua&J!ua4!sU+!u?'5!'M_2!sH4>JQ5M!sH+5P!s:&!'?a'!$HUG!#4%D!&yY>!+=$8d!':l&Q:e!'7g&D!s8']!s+$^Q6pO3Q!'8`A!sv&i!sv+9G!s@'o!sv3:e!sv7!#6$$!#?>$K!$Iz1!$J$0!,Gt27!s649J!#AH$S>Lf!sj9!sZ5!+=>$S>M!'8a16vf7!$Jl,!s_5:gO4S>N!%3Q%!$J~x5zQ!$wx'S>O!#J=B7:!sxB!y;%lO2S>P!t'0O7O8S>Q!$JqC!$-F9!'8AU<k!'8A1S>R!#WMH!+A-%<!uH,32O2S>SQ7>O3Q9S!'8D,Q!'8?$<kQ9KO3Q>PO3S>T!tB'!';-YQ!wPE!xGC6!'3l'TO2S>U!#P=G>U!wz6V!u:[R!#[[N>SQ8s!vv872O3Q>UO3S>W!vv~!vvS11Q2\O1O2S>X!v{'7;!vQ%Y!vQ~!vK&!vF61O3Q>XO3S>Z!vF6!#ViVq!$V~+72!'54$>[!#VwH!xC%[!|;%!%,}+q!s/&!':,%K!u+%9SO3!'A_+7S>\!'60jpB0139!s2$!$V39!s%/56Q1Gf8Q27f7!#=d/S>]Q>EQ!'55&S>^!#?t&UQ1]f5!,JO$!#Jw,!#?8%f4!+90$S>_!#=<+6Q1GQ!'6E&!t41`Q!t$,]f7Q1d!ss/5!'6:$S>a!ss2!$X,$!sA$bf=!#?:'!sr'f9!sj,6O2f:!#@d,!#b#%]f6Q1oO2S>c!tH&!s3$d!$Bi'>d!uU1!sN$!'5}$6!uq/O!'4s3S>e!s5/!s+2!$YO6!'4^9!$Yg-7fL!#C%%!+{k%f>O2S>gf>fEf!0HH+f?fFfMfCfDfJfKfQfRO?!yS$;i3}!/2t$!'+I%}i3~!s7&!'&j$~i40!s7&6pB2140i41!s7&7!s7$1i42!s7&!zV$42i43!s7&!za$43i44!s7%!'-e$44i45!s7&!{7$45i46!s7&2!s7$6i47!s7&3!s7$7i48!s7&!tx$48i49!s7&!tx$!,NS%!#\g$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$q!s+$!#Mx$!#|&$s!s+$t!s+$u!s+$v!s+$w!s+$xO:Q!#Y`CF!#Y`b@Q!%C12!#Y`%C!%B~H>h!+nU8O2S>ieQ!s&'7PQ>3Q>5Q>7Q>?Q!#VP+!t_'2!'c4$jQ9tp,3FRz!+f7&tO2S>jQ=W!#|K~!#|Kp!#|49!+wPA!$?X$!+wPR8wQ25Q=g!+w</Q!+w/~!+w/[!{3>>hQ7yO!&e'%!&S+$O2S>keQ!s&'!yW,8Q>>!yW,!+F2$Q!+@k$!yR&fQ!yG~!yG[!#o4W!,bc,!#B;W!'N7$a!#?FM9aQ5{!#?F-73Q72!#?0,!#n\O!'I0$1!$/t+U!$4}%>lQ=5!$W;+5!'g?$1]Q>l!sF%m!#nf:!,`<+!'FM$!$ym~!$ymX!{PC!+2&2O2S>neQ!s&'!{P,9Q>=!#6%,]Q5B!#eS/UQ5B!#AZ0{!#eS'!#eF%sdQ>CQ>DQ:A!$pR$!#ZG-!s8%!#ZH'BO2Q9s!sM+S>o!#ZI/!sf,!#ZJ/o!#ZJ%o!#ZJ2!t>-!#ZK-o!#ZK%o!#ZK2!sV-!#ZL'B!#ZL0!sI6>op,1S!#CC+B!s;%Q!#_l%y!uh1Q!+4i'1hQ1z!#_l%!/^G%>p!#_l1y!ue6p!ue&p!ue3!t:,!ud/!%Sr%>p!#_l4y!u@21z!#_l2!sH3>p!+44-1z!s:'!#_l$R!ua25R!xJ-U!#_l%!/]5%>q!#_l1R!ua6q!ua&q!ua4!t:+!ua/q!ua&q!#_l4R!xF3U!#_l2!sH3>qQ5R!xD,U!s:&!#_l~!#_l2!#]p3!#]7,!#\h-vf7Q!#\AJ!#ZL[!#Y^\1rO2S>rQ:n!#Y^,!#YEM!#WS~!#WS-rQ!'li&!#W:M!#Um~!#Um$r!t`$!#UT5!#SW~!#SW>>]Q!#S14!#8U0!#Rx,!#R]4xO2Q!#RL,!#PXu>fQ!#PD&p,1S!#P?<pB213}!s+$~pB21!'Z{$!'[6$!'[I$!'[\$!/]Q$!,vp$!,vd$!,vX$!,vL$!#Nk~!#Nkj>h!';h8O2S>seQ!s&'!#>9+:Q><!#>9'p,!'Tt&!#Fc,sQ!#M+~!#M+~!#M+/!'BZB!$?x$!'BZR;1Q25Q=|!'BF~!'BFn!yQB!&y71O2S>teQ!s&&S>u!yO1;Q>uQ;C!s8%!&xo0g03NSS>v!t<&>h!$+<&6Q>@O3S>wO3S>xeQ>xQ4qQ5o!$+P%yQ>wO2Q1MQ>yg03O_S>zQ2yg03PlQ<OQ3=!$2F%;b!{G%9Q;b!,kS&pO1!#VJ$;bO1!&yS$1!-:41!3RO7!s5$6H!&iH<!sp:1!sp12!s83!/QU,!t#A35!#XP0Q3=g03R5O1O5S>!#H:$oQ8CO1S>|O1S>}Q5~Q39Q3R!s/1=Q3R!#v-&!s>$1?!v'$Q8~!vF$!,Fw'?0!sD6y!#wi$!s<'!sJ78D!#w=$!s<&!#ZQ+S?1g03S@S?2Q2~Q;dQ<PQ2dQ!#[y^AQ!#\+2!#[y%D!#[y:O2Q>0O5O7Q!yw$?3dQ?3g03TRp,2fxQ2yQ>{Q>}Q>~Q?1!tt&>0p+04H!tv]B!u%4!tv&E!tv;S?4Q7U!#]r$Q2~!-Kd%FQ31g03UcQ7zQ35O1S?5Q!{H,p!{V,zQ3I!s4+82!sK,4c!{{/4d!s40e!s40f!s40i!s40j!s4/7^!s4,y!s/'\Q8DQ;_O2S?6!sQ-a!s_0b!s40!ti07!ti07!ti07!ti07g!s40h!s4+;]!s=-!u$,;^!s='{!sF-m!sF+89!s=-o!s],_!s=-q!tA0r!s40s!s40tO!#3x,!s$aS?7Q39g03W2S?8g03X>S?9!,yi+?6!&zF$?8Q?9!,|O%4j!&zF'?8!~X&?:Q>|Q!&+z$!&-U'!&-D'!&-3'!&,z'!&,i'!&,X'<NQ!&,a13pQ;u!tM%!s=0!#U[%!sB8r!s=84c!s=9d!s=9e!s=9f!s=9i!s=9j!s=87^!s=9_!s=9`!s=9a!s=9b!s=9!us97!us97!us97!us97g!s=9h!s=9!vI97!vI:k!s=9l!s=9m!s=9n!s=9o!s=9!z097q!s=9!z'97s!s=9t!s=%!&5d2!s$c!t6$UQ<V!s/&85!s/'4!s/'<!s/'?!sJ4?Q3=Q<U!}|';!s~1!$N3$<UO2S?<Q!&0j$!s\%85!uX%!s=0<!s=94!s=&=Q?<!#?T'?;!t/&>3Q;bO2S?=Q3<!s4%Q>:Q8D!sp&!s=/9!-/s+!sB48Q7y!s=66!sY/=Q?=!#62,9S?>Q;F!#D^%4qQ3:g03YJS??Q5o!'=&$2S?@Q3<Q!s9,Q!s[$O4S?A!#Dd$?@g03ZY!#>#+5~!#>&%!#?~4?4!#>m%S?BQ!'>6&8Q?AO3dQ60g03[`S?CQ16f0O1Q16f1O!0nQ$MQ16f2O1f1f!'AX+68f3f2O2!s/%!,cA$?D!#_&&!sI'!,:$$!s/$0O2!sc&6f3O1!sA$!#S4%S?EQ?D!sB&4O1!t$$!sB&g03\>!0+m%3f0n20!$Tu&12!s-%0i4:2b2pB014:i4;2b1!s2$;p!$~`$?FQ!uM4?EpB114:!s+$;pB1!sO$Gf0Q1<Q30Q1TQ2~O1S?H!'Ke&~!w8%!uM$!sK%!uO$Q1<Q?HO2O3d!'np$3x!4e{$f3f2Q9oQ>yQ>w!s+$!#J<&!#yX$I!#yXbCQ!#Bp2!#Be%FO!#yXG?If0O3i4<1l!vM$<f1Q>z!ya7BO7f0O6ON!-h\+1Gg03\bS?JQ?Ig03]mQ?>O1S?!/nV'3QQ!$[?$3Sf0g03_7g03`EQ;dg03aSO2Q?!1EB$3UO3S?L!v{$!4F`$f!{b$M!'B1%K!-fF4!tM%b\S?!$mz&GQ?IQ?>O4!-j1:I!#EK%G!-j1$!s@&f0!'=:%!u;$cf!u;&OO!${N$dnS?PQ?I!s_$g03f;!sG&QO!-vt$O!260%pB!-gY$!v?/Q?J!xY&J!xYcD!xd4!xY&G!xYJRQ!w_0!w4+!w'+L!w'8Q!v~+HQ?R!v~@!1g@%4H!v~:RQ!vt%Q?PQ?R!sy&!ve9!-oZXM!tO&K!sx$S?S!-o]/9Q3;Q!4SJ/WO4Q3>O3S?T!uw%!-oyTW!-oy0J!-oy+J!&Ti$F!{G$1!-oy&!s<&G!uc$<!t;$F!t/B1O8S?U!sQ$!-pF1I!-pFDH!t<%!-pFQO!}5%V!x|1O2!s$7!ww$!0/q9!{j1L!{jcF!s1,E!{j0I!{jJW!{jCN!{jBJQ?W!{j@!/}J%4J!{j:W!{j/W!sy&!{j3!vT0M!vTcG!v_4!zJ,!vTHXQ?Kf1!vT51N!#>4$Q!y?3!vQ0KQ?X!vQ5?S!v:+1!v:'X!v:/X!sb&!v:1!~vYQ!w[&O!~v&Y!~v/!~Z%P!~ZeN!~Z,N!~D%J!~Z1!s<&K!~Z,!~59M!~5EL!so%!~5RS!~5%Z!~5b!zY+O!zYcI!s1,H!zY0L!zYHQ?Kf3!zV86!$/?$!ul$R!~2BN!uD&P!uDcJ!uO4!uD&M!|wJ[!#3a?!0#;%4N!#3a04!|M'[!|M/[!sP%!|M3!vH57!}x%Z!v?>O!v?&Q!v?cK!vJ4!|$,!v?H\!#3O5Y!v$+5!v$'\!v$/\!u9%!v$0!#3MXU!wG&S!#3M%]!#3M4T!#3MdR!#3M+R!#37$N!#3M0!s<&O!#3MBQ!#3MDP!so%!#3MQWf!//|d!zD29!}f-U!}fBR!zM&T!zMcN!s1,M!zM0Q!zMJ^!}f@!0#g%4R!}f18!zd'^!zd/^!sP%!zd1!ul/S!ul&U!ulcO!uw4!yn,!ulH_!};6]!uU+9!uU'_!uU/_!u9%!uU-!}9YY!vr&W!}9&`!}95X!}9eV!}9,V!|{%R!}91!s<&SO2S?a!}<AU!}<E!u,$S!}<S[!}<f!yt+U!yt&W!ytcQ!s1,P!yt0T!#=hI!|_>!0#j%4V!|_1<Q!'o'-X!u8cR!uC4!u8&U!|-Jb!{_/b!u#%!{_0!|G/`!u=+=Q1T!#uY%cg03gDS?dQ?d!w\%1ug03hLS?eQ4jp!zO&3Q20Q!s8$Q!zD$!t0'S?f!%?]+!t;>!vR+Y!vRcS!v]4!|7,!vRHgQ?5!vR+g!uj%?:!vR9!y$-!1b{%4X!y$1>Q?cQ!v\+XQ1uQ!vW+S!vW1!~1+!+$p%!1bB$!tF'!|k%ef0O1Q?fQ?FQ!#aV'6Q?c!#aN%35!#aN26!#aN+c!#aN/!#;8&O!sM$5!5<A&<!sj$dO3Q?cO3Q9oQ1=Q?cQ1=!up;!0#^%4!0#^$S?h!us+@f0!ur,Z!ur0UO2S?iO3S?j!ux6!0#,$4VO2S?kO2S?lO3S?!1C1$O4i4=1bpB014=f1Q36f0O6!tk;[!tk&Y!w]1?!vT$!ti'Y!ti0T!w]:!'/#%U!w]0g03iIS?n!#97U_!ti&]!ti%!#943^!#94d\!#94+\!u4%X!#940!s<&YO2S?o!#94@[!#94DZ!sr%!#94Qa!#94`f@Q?n!w<M!1b<%4\!y#1BQ!54{'!wM2]!wMe!1bM+4!1b7$4!1bM0!s<'XO2S?p!wMA!1bPD4Y!sr%!wM-!#F['BQ3HO2Q3J!'~Y-!s>%LO2Q3M!s>5!51G&!x'01NfD!#GN,!1c4YQ?m!x&,!wy=]!wy&[!wy1A!}z0[!}z0VO2S?q!}}8Z!wH+S?rO2S?sO3S?t!xi7\!xiYQ?t!xj,Z!xj,Z!#5+'O2Q?r!#eLJQ?t!3=E$!xy,Q?t!xW$!tl&!0lU8Q?tO!0lS/Q?t!0x1,!/h30Q?t!';<%L!sV/!y`$!vM%!ye%F!sX0!yC1A!ys$S?u!yv5A!+3O$?v!yy5A!yy=C!yy-_!yyQ!y%%;H!#?\0!#:9,!yS$m!xd7[!s'$O3S?w!xjS!tD%?m!xm,!0;8+!#:s&UO2O2S?xQ?kO2O<S?y!xsImO8S?z!xv3m!wh$!xvBm!xv3m!xv%S?{!xy8mO4S?|!x|4!t:$!uZ$VO5S?}!y#4mO3S?~!xL0@!y&%@0!y&$S@1!sD3LO2S@!#4$$S@3!sD3OO2S@4!5>O$@5!y63B!y6-!0=O5S@6O2S@7O2S@8O2S@9O2S@:O2S@;O2S@<O2S@=O2S@>O2S@?O2f0Q;HQ?wQ@?g03ic!y$'!'5/$?yQ@>g03k5!xV&jQ!x5$Q1yg03l_p!+b\Up,2HA!z4+!#</$!y<$!/2N$4TQ=dp+04GOCQ=zO7!tV$zQ@=g03n>S@@!tC\Q?jQ1yQ?lQ!sk^!u'$Q1eQ?ip+04S!$Pv~!$PvQ<{Q!&zt54AO!'O'~!'O'X5?eQ9oQ4oQ4jQ4o!$oU%1e!-%G'S@A!&Wh%0138S@B!w-~!w-S=QQ=T!'-z3!w-~!w-]25Q=Y!%m~$@CeQ2dQ1@Q?iO2g03o]S@D!#Kc+O6Q1!%c}&1ef0O2!'Z5$!w^'!sc'qO2!%0K&g0413S@E!x0$!sD%!#?u&!#Cu$4o!sw,2O2S@F!%d\$@A!#:V&38f0Q4jQ!tX+W!tX%!s\'!%eT'!&5z$!%mf%!sn'=YO2S@G!#=v$!s;+!&5O$@HQ9|Q@FQ@!sA-!&53%@F!%mBAf2!1BS$!+gO%@I!&50%!&3Q,@H!zQ%!,Ey>!$[=2!&l+4!%IF+;7!-_J12Q7G!$jXD!${EW!$i}-aO2S@J!-O>$@KQ!-P_-!slA9KQ5z!sr&@KQ5{!${S,!$g4'!+i,98m!s@;=9!s@<:!s@;75!s@<!st<7:!,VMn@J!vW[JQ7>!vW/7;O7!s$0!$jaL!,Mhd!}+$<o!~[,=!#eR$8pf3Q8pf4Q8pf5Q8pf6Q8pf7Q8pf8!,LT'!$8G%@L!}h%9cO!,MX&!#F'/1!$jb6!,IPJ!,Mh+!30c'5!t{%5Q!1s]$Q:sO2S@M!sN'!,I`%!sM-X!~~%N!sH'O!sH4!ul$S@O!sH'L!sH4M!sH%P!sH'F!sH4J!sH%Q!sH%p,1S!sC-!2ui%!sb$3[!s?,9g!s\%R!#9P'f5f2O:!x`$!#9O$!%ql%!s2$Sg041OS@SQ!$5w1!-Q$%4!s>2p!$jO$!s>4!2fp1!sC3L!sC?!2MH/!sC3!2Ab/!$7k2!#cP&2^!s`6!21:-!$87$!s$1!z%%TeQ@SQ6!5]Y$@Ue!{V$Si4>2x!{V$4>O!#>x~!#>xSBQ!&iO1U!#B{~!#B{ZE!#B{7y!#B{,V!#B{/!$p{~!$p{R=pQ=s!&u</U!#Bv~!#Bv]t!#Bv%X!#Bv'lO2!#A?$!#S0$!#Bo-y!#Bo0y!#Bo,s!#Bo+Q!#Bj3Q?pO!#Bh0y!#@`$Y!#Bh%VO!#Bh6!s]%!#Bf'y!#Bf,!5#Z$!#Bf%!sl&=tO2S@Z!#Bf%!s;'!&16$@[Q9|Q@YQ@Z!sA,!&1&%@Y!#BfF@I!&1$%!&/z,@[!#B\-Q!#BM><j!#B%~!#B%-7O2S@\!,;L$@]!#>PZ]!#B%j!#@WW\!u,[\Q:n!u,/=9!#@MY!#?x4;<!#?x,!'oi$!#?x%!z-$!#?V%!-j5$!4f[$2f4O!#?SC!#?5$@Q!s+$P!s+$O!s+$N!#?M+!#<u+!#=R'_!|x%MO!#@b'Q@R!#=v$f2!']L/!#=A/Q@TeQ!#:A'!#:;';HQ?{Q@<!,<zc!%~^+!/<['!$y[&2Q!/Xv%!,<B'@^!/<eA!&b=4!/<o~!/<o~!/<o:!&#:D@^f!,<j~!,<jZ!,BI0!/<t&!wo'98O2S@_!,BIH;3!/<{%!/<p~!/<p~!/<p6!,B9$!/<eD@_!xM~!xM\O@S@`Q9>Q9@Q;5O2S@a!~yf4e!/HQ,e!~o+3YO2S@b!/HQBeQ3Y!$&M&!sX$c!~k~!~k~!~k=!+W^'!yD=b!~k~!~kc4e!~f+3Y!~a&d!/HT9!x;$@c!~W~!~W~!~W@<8!~WJd!x9~!x9\S@eO@!~W&!/G[%e!,Me'@fO2Q9=Q9B!,Tbke!,Tb2e!#9?0!~H%g!#9?K!yo'!#9?~!#9?~!#9?:!~yFg!~y~!~y]!yf';5Q!yU$;4Q;6!yUc4e!,[4+!s2$!#3|'4kO2S@h!#3|A!,Zh~!,Zh~!,Zh<!#3|$!,ZhD@hf!,Zh~!,Zh^Q9>Q@fQ9AO2g042]S@i!#|S]dp+04`!$3c/[O2S@jO3Q1y!$3c2_!#v;$\O2S@!yX$lp+04^!#`C~!#`Cc[!#`C~!#`Cf!#_x~!#_xe!v^~!v^\!#_m+@lO2S@m!#^G%!zS%nO6!#dA/!,YQ$@VQ3!{A$o!5|c+yO2S@p!#_9&!wM&!,d'~!,d'z!#_6;;7f1Q=8O4S@q!#_9B!,bT\!%eG%2!/Yo$@r!&?Z$6!0:p-@s!soA!,2X$@r!sV+t!,d>a!%Y&$!sw-!&#`A72Q!,d$V!s+$V!wM,!z'%>mf0O2S@vQ!,3L$>!ze$w!,d8'=q!/Hr$3O2S@xO2S@yQ25f2Q!,cy:!s+$V!%xG/1SfT!,|f~!,|f~!}|$!v%&t!}N&zQ@pO2eQ@mQ!}y$!#:v]!#:s%eQ@j!#:?~!#:?V!$7^9G!$7^~!$7^f!$7;~!$7;j!vc~!vc\!$70+@jO2S@{!$5T+!{\$|!#:K8A!{{&}!#:K+eO2S@~!#:K~!#:K~!#:K@!#:;[!#9MB!/=4$!#8T+A0!#9MbO!sw21!#9MF!+?{'!#9M]!#9C$8q!#9C$A2!#9C+RQ@xO2SA3!#9:$<o!#9:I!#p?+R!#9?~!#9?~!#9?-Y!|B%A4Q@~O2eQ@{Q@|O6p+04XOCOCi4?3A!0ks$4?i4@3A!&Gh%@i4A3A!&H-$4Ai4B3A0!s@%Bi4C3A0!s@%Ci4D3A0!%w@$DQ;HQ?|Q@;Q;H!1,;$Q?m!19J6!s=$eQ!13}%SA5!s=-!13~'SA6O2Q@`Q@a!#\%%!}x:!%{\5!$?_?v!/wq1=8O!/w@~!/w@$2Q71O3SA7!s-&8!|B$\!|B+9!srG@\!/w3$A:Q6}QA!0~['A!0{/E!u8W!tt%!/k#+A<!ttG9K!-D0$A=!tt2>!+,~[=:!#3YG!'/c&SA?!+^Xb=Q5z!#Hz,A@!u0Z!t4A6!xt2A!wVB!'t4$!wV,B!vp\!tfF!xf-C!tfB=!tf2D!xX]fQ!1070!sM9A@!sg>!sZ;?!s@<C!s@<D!s@<A!s@<B!s@;!}::A>QA<O7!sE<;QA9!$G<17O!-np1!&3/W!&2u<!/n[-1f0O2SAEf0O2!+ch&:tQA!2GT$!sP/!$G#$AFf1!sP,!-mA$BO2QA!%P]%Gf6Q25f3!-MH%Q27Q1Wf!2[x%!-m9-^O2!0wE%!s@,:v!s9-25f6f7!-n,$!s6$!sp$7!sC+7f8!s2+8!/n9$1GQ>b!$/C&]f9!-Nd$AG!s|$Q1GQ9e!sD,:!-oJ$AH!sD+!ud%AGQ:w!uU'Q:wf7O2SAI!$Ib$!sJ'H!sJ+AIf:O2!s$5!#?v'!s+G!&62<!&_R,?Q!-oz$3[O2!#I~+!$fO&p,1Kf5f6p!1^#&ip!1Q/%4Dp+04HO!'GZ%i4!2mj%0!&5f$Ei4!2mj%0!&5q$Fi4!2mj%0!y~$4Gi4!2mj%!-db$4!&CH'Wp!/rZ$AJ!s8$!1G0$_!s2$A!s+$D!s+$[!s+$`!w&,2C!/s#'9gp,1SO2O2SAK!sE'_!sE-!ua+!sJ%LO2SAMO2SANO2SAOO2SAP!w;'SAQeSARQAQg044<SAS!#fq%]!#fq/XO2SATO3SAUQ6YQ6c!#fz+?oO2SAVQAS!s]%!sE&eQATf[!#}dc!,VO'6YO2SA!&@B&!#k^;!&G{$6Y!'1f+SAX!tTb<Q1CQAW!&T`'!01V+2Q5hO1O1SA!tl$Z!tlF1!v@$4lO2QA!tt0[!#CW@!$TO2!&8R>!#9YO7H!#7F;m!#9L;9!#@%=!t6;5!t6<OQ7!#7x/!#;5'!+ewJ!#7_%B!$X99!$X08Gf1!-]G$1Gf3Q1Gf4Q1Gf5!}&$R!0$a$!s$'!+fs7!#3n$!s+$!$WJ5f0QANQ2DQ2AQ3_Q2<QAJ!$>~-8!#3b&I6!#3@$pB214Ii4J!s6%!#Jc$Ji4K!s6%!&C/$Ki4L!s6%!&C9$LSA\!#Yy0!#U,:!#TI+!v,5!yi~!yi~!yi?7!st<::!0@0%!z,6!+#dJ!z,B!$_@A!z6=f!&v_$>f7!#;`0Q!+$Z6!z=Ap!$^a&AMQ2[!zF<7O!uU%;!z<%!z2%!z$%!yv%i4M!z-%!&J;$Mi4N!s6%!#RP$N!#]U,ATO2SA]!#]U+XO2SA^O6SA_!#]X2@}!s+$~!#]d+6_!#?$'6_!'Rv$A`!#]j$A!3^9$!#]n'!#5}J!w@4!#\HY!zp~!zpG7!st=;!s@;9R!s@<T!#H#;0Q@sO!#G}27SAb!#^NBA!s@<9U!s@<V!#<dF!#V32=O3SAcQAWO3!'dy$Ad!#^|27!#_$P!~0NB013!zC%3i4O5__p1!$b5$O!z:K!~P9f7Q1Gf8Q1Gf9Q1Gf:Q8pQA2Q@v!~e1O2O2SAe!sD$3Q8pf<Q8pf=!|D&!#K:%!0;A$AfQ6YO2!|V&g!#a$%O!#a+=!#3[Lp!0:B,pB114Of0Q25Q=^!}{%@~QAKQ2`!#3~4!#b655!1Nr&!#4/:!ud$4!#34/=Y!t7%!~v'eQA]QA^O6O;QAXQ!#B$H!#;7~!#;7a8OQ=:!#:;4A!#:;[!zJ3!#9x2Q8Rf!5?j+!+SH6!y-5f0QAP!xH/Sf5O6!x:ASAh!$-T0!#@;S!#@5~!#@5{<1Q75O!#?U5o!#?Ua!#3m5!#?C7Q<5f!2Ki-!'s'6!~X;f0QAO!}{2Sf7O7!xYA!s+$Mp!#>b%!$0\'AVO2SAi!$g}&oO2SAjO6SAk!#>`3!s+%p!#>`&V!#>`'A`!$0f$AlO!#>U~!#>U~!#>U~!#>UX!#v<:tQ@s!/TQ%!s$1SAm!#>UB@u!#>Ut!#>-$!$0S-!#>-~!#>-'p!#=}t!{E$wQ@v!'?~%!#=}1n!sF$y!#=}0Ag!$1v%O!#=`~Q=w!#=`%pQAL!#=`@!#8G%!#=[E@z!~/0=t!#=[%!}|&eQAiQAjO6O;i4P3SAP!sa$!s+%B!s+$DQ;HQA5QA6!#u^/ARQAQQASQAUQ6dQ6fQ1yQ!#]#-!s:%eQATfW!#]#mdO2SAo!#]#Id!#[1-p!#]#go!#]#'!#\gKd!#\g6qQA\Q!#NaGe!#Na+!+J5%Ar!#Na%s!#72~!#72D!#Kj~!#KjHAcQAo!#K\'t!#K\~!#K\;!#4TP!#Jh>Af!zq$!xS&u!#J^~!#J^/e!#J^~!#J^-eO2Q!zs'!#J^/pQAqQAhQ!#?xG!{w&Ar!#?x%v!{l~!{lG!#=%~!#=%<t!#=%~!#=%i!#<>9u!#<>~!#<>/e!#<>~!#<>%!{;$v!#<>3p!#<74!#<-:3`Q1e!#<-1!s:&eQATfV!#<-l3`O2SAw!#:XB5X!#:H+x!#;~gw!#;~S3`!#;~6y!#;~Kg!#;~+g!#6Q%z!#;~%{!#;~~!#;~~!#;~nw!#;~'|!#;~~!#;~~!#;~+3`!#;~'}!#;~~!#;~/g!#;~~!#;~-gO2Q!zs'!#;~/xQAy!#;~K!{w&Az!#;~%~!#;~~!#;~~!#;~_|!#;~~!#;~~QA}!#;~~!#;~/g!#;~~!#;~%!{;$~!#;~ESB0O4O4Q?|eQ;HQ?}Q@:!$Hl0!2O=1!s:$!2O;+!#<e:4lQ6i!#<e1!s:&eQATfR!#<eg!+uOC:\!#:|'B1!#<Zf5{!#<ZS!0t7%!#<Z0B2!#<ZKh!#<Z+h!#7,$B3!#<Z$B4!#<Z~!#<Z~!#<Zm!wU$5{O3SB5!#<Z~!#<Z~!#<Z+!y@$!xS%6!#<Z~!#<Z/h!#<Z~!#<Z-hO2Q!zs'!#<Z-B1QB2!#<ZK!{w&B3!#<Z$B7!#<Z~!#<Z~!#<Z^!{S%!#<Z~!#<Z{B6!#<Z~!#<Z/h!#<Z~!#<Z%!{;$7O!#QZ]6`Q6k!#fb2!s:%eQATfQ!#fbm`O2SB8!#fbI`!#:P-9!#<-fB8!#fbT!#Qb6B:!#<-Kj!#<-+!0ZO$SB;!#<-%<!#<-~!#<-~!#<-mB8!#<-'=!#fb~!#fb~!#fb,!#Qb'B>!#<-~!#<-/j!#<-~!#<--jO2Q!zs'!#<-/9QB:!#<-K!{w&B;!#<-%?!#<-~!#<-~!#<-_=!#<-~!#<-~QB>!#<-~!#<-/j!#<-~!#<-%!{;$?!#<-EO4Q?}!#Q]$~Q@9QB0Q?~!s6$@1Q@8g045cSB@Q1=Q@0!&a:/\!&a:bV!s1,U!&a:/Y!&a:HBAg046ASBBQ?7Q3!5i@$1Q1TQ3IO1SBCf<Q3H!/fj%=QBC!%sd$M!uB&BC!&^w'BCQ1=!s@%f!&G%$!yi$=!&`N-BCQ3J!%]#&IO!&`N0BC!&`N'3J!&`N0?uf0!$:P$34!vu$3Q@7Q!vp&2!vp&BAQ!u<&!5^3$1Q3Mf<Q3L!u4+3MO2SBDO6Q@!u+'3M!u+0M!u++BDQ?v!tD25Q@6!s^&!&HX$\!&O7%!sh,1Y!sh'p+04NQ@4f8Q3OQ4q!'B0$Q3OQ3!&cu$2O6!&I\$f:f1g047Kf1Q3TQ3TQ60f0O5O2i4Q2Hr!sv$Q!}u$0!+uK0!s$1i4R3Hms!zR$!%o$$xi4S4__rc!s:$!%nz$Ri4T4Hinv!s4$T!$jC$n211100001012!s/$0!#3&$xi4U3Hf!tR%U!sSEV2HR!sR$V!sRC!uF$3!sL'0!sL-124000i4W1e!u-$Wi4X5Hacc!uQ%Xi4Y4Hac!uK%Yi4Z4Hsok!s4$Zi4[3Hfb!s3$[i4\3Hv!s3%\i4]5Hpin!sk%]i4^4Hsc1!s4$^i4_4Hsc!$Zx$_i4`3HB!sA%`i4a3HB!s@%!53aX4!6Ee%4!6Ee94!6Eed4!6Ee+4!6EO$4!6Ee0!s<'!6EeB4!6EeD4<!so%!&d&Q!6Eecei4b3F24!yu$bi4c2F8!s2$c!z%?!{l%d3F16!sS$di4e3F4!s`%e!{7Ef3F4!$PI$f!t5Eg4Q14!to%gi4h3_H!t6%h!sa+0!t6;i3_H7!sS$i!{z7!sS1j3_H!uE%j!sSEk3_H5!sS$k!ueEl3_H!u7%l!sSEm3_H!#5D$m!tUEn3_H!x:$4n!sSEo3_H!'Ub$o!tUEp3_H!wi%p!t$Eq2_H!sR$q!x=C!sx%i4r5HSPL!u^%r!t/+!x7:!t%1!sL7!y@%s3C!2wA$4si4t3MZm!s3$ti4u2T!%3v$u!vK%i4v2A!x[%v!tLCi4w2A!xZ%w!txHo!sLH!vuD!ul2!wC<x2A!xD%x!sREy2A!xC%y!sR?!wo+ni4z3SST!s3$z!t,E{3SPB!sS${!uTHo!sLH!vHl|3SS!#=F$|!sSE}3RTC!sS$}!vJHmi4~2MP!s2$~!t,D502M!tY$50!uTHn!vn~!vn[513Hsc!u;$1!sS'!#7m;522H!vm$52i533HGR!s3$3i542MF!s2$4!t@E53HAG!sS$5!sSE63HRD!sS$6!sSE73HR!tn%7!sSC!sF+!~=?l!sLHm!sLHn!sLH!xk~!xk1!x>%83HS3!vO$8i593HRZ!s3$9!tzCi5:2HB!sR$:!yL+!#7y:5;4WlbspB215;i5<3HHI!s3$<i5=3Hfl!s3$=i5>3HFK!s3$>i5?3HKF!s3$?i5@3HIN!t=$@i5A4HOUT!s4$A!twEB5Hstrm!sU$B!yYEC3H!#5T$5C!sSED3HH!z[%D!sSEE3HPV!sS$E!sSEF2HW!sR$F!sREG2H!#44$G!sREH3Hsp!sS$H!y4EI2H!~x%Ii5J3Hgz!s3$Ji5K2Hv!s2$Ki5L3P!$mX$5Li5M3P27!s3$Mi5N3P25!s3$Ni5O3P22!s3$Oi5P3P2!z5%Pi5Q3P2!sg%Qi5R2P!sL%Ri5S3HX!s3%Si5T3HX1!s3$Ti5U3HX!sY%Ui5V4HFR!st%Vi5W3HA!#48$Wi5X3HDI!s3$Xi5Y1!u&%Yi5Z1!uN%Zi5[3lft!s3$[i5\5regs!t$%\i5]1Y!s1$]pB0137i5^2m!tR%^i5_4regs!s4$_o").
Qed.

End Walk.
End FXG.
