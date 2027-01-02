(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 a1502736ba1ed1c5de093dd0fa6542cc *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): the copy loop's re-entry (+0x22d8)
   [l0_blk]: left -= copy, then the final copy (+0x14dc) or the loop's pre-header to its head (+0x236c), with the
   loop's own spills [EXSPL]. On DGzA_1's kit, the EXTRA head (                     ) and DGzA_9's spill cells.
   NEW. *)
(* BOTH image (ASan + UBSan; A2 =              ,           ): a re-walk of D6A/DGzA_J.v (template         ) on the
   both code (both-patched.dis e786d02d, deflate at deflate+0x0, frame 256), on seat C's kit and forms of Both/D6A/DGzA_9
   (frame_spillD with one window, EXSP0 / EXSP1 / EXSP2, no SPLD144). l0_blk runs from the copy loop's re-entry
   after the first trip's flush (deflate+0x17c0 = f + 0x17c0; the template's +0x22d8) to the loop head (deflate+0x1804 = f +
   0x1804; the template's +0x2350) or, with room for the rest, to the final copy's head (deflate+0x19f4 = f + 0x19f4; the
   template's +0x14d8). WHAT THE BOTH CODE DOES DIFFERENTLY (the OLD / NEW rows are in my note for this text):
   - left and the copy are REGISTERS (s2 = x18, s11 = x27; the template: s11 and the frame cell SP + 24);
     &s->pending and &s->pending_buf_size are s0 (x8) and s10 (x26); the shadow base is s5 (x21);
   - the shadow address of &s->pending is read from SPLD's cell SP + 136, that of &s->pending_buf_size from EXSP0's
     cell SP + 40 (the template had them in a1 and at SP + 88);
   - the pre-header stores NOTHING: it loads s7 := &strm->adler (EXSP0's cell SP + 16) and s4 := its shadow address;
     so the loop's own cells (EXSPL) are the two the first trip stored (SP + 8, SP + 24);
   - with room, the code stores beg := 0 into the frame cell SP + 32 and loads a5 := (&s->pending_buf) >> 3 from
     SP + 8 (the template: s4 := 0, the stage registers reloaded from the frame). *)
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
Ltac2 kr_t_DGzA_J () := KReplay.lz_vm "#%=#C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF6a!w}25Logic3and!vJp!uJ+5FRMSD!t$w4SPL!t#x7SPLD176!t&n6DGzA_95EXSP0!s~z1!xH82eq00C8!}?[PropExec4getrK!~sD!#40=1Z!#4%-!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!sC=addC!#5&w:ds_pending!v`@1!tj<2le!tiyC!ti,_buf_size!tT>t!v\=pow!#74w<region_facts!y:_8DSLayout8p_windo!y>>mul!w6y9ds_w!w+%!uAg6p_prev!srkhea!{iz<ds_hash!uqm=p!zw/!u+y>ds_lit_buf!wyostrm!sr`Z!sr'zp_ou!}K=6of_natC!#CR;length!#5Lycs_out_rev!t/y7ds!vi%!zpycs_avail!w$$!wtg5zp_in!t|l6ZIface7arr_len!u|y8cs_input!#?e9x00I!v:[4LibA5ExecF7mstepsF!#E|o6Segs6a8s6a_segs!#A^emkst!tpu7s6a_romC>!t$mDGzA_J3FXG4Walk5l0_pc!{,_6MemRel9!s7$_outK!#3\:4list02!#PP;4prod00K!sFA1!t-B1!vL~5EXSPL!#>]<div!vif4cell!u\<3nat!#Gz3!sE21!w&=bool00!tt_9!#Gz$Tac6reg_inK!t;A2!#D,w5dsh_K!#S8x6dka_fr!u-x9dsh_flush!u2~hiC;!t'h7!#:@$A:HIGHMEM_LO!yQ\3D6S@DeflSlow6_1_free6wf_lbs!w1x6dsh_w!#PN_7BitsLib2BR!#\AxFd!s~yRZ!#Kn}!#M;$!#CB{p!#DH~!#L:$!#7Kd5cells!#C;wge!#E-h;zsl_scalars!swh9zsl!#C|$!zsn!wg$BlkApi6a:zsl_outA!#d;o!~q-RZmisc!t&x3CST!v6{5rod!v1z3GDo!{vf6mappedC!#h67no!#DD<!#mN&2!#7Nf6BR!#NUc!#T?&;d!|Mj!sw':dsl_array!#3>l9TreeM!s0$tree_len!t{i9dsl_pendA!suh8dsl_SIZE!{&n8RtCellsA9rt_c!s0$!#A,jShadowA4shz0!#A#_3DS68ds6!ur%!#7'f8z!vh'!ubq3shz!syj6StackA8stk_!v`$!xbi5AUB218Ck6aStmt<ck_tabs!t1o!#Gs14rwin!t%y!#i5%s_amem!#H|q8amem_rng!#9#w8!#88$_iC4!#Rf%9micromega;ZifyClasses;rew_iff_rev!#8e2Peano2lt!siB5mkrelI!#RJ?0!#T=24Znat5Nat2Z6inj_lt!#t/72eq!#pg4!sb-9is_nonneg!ts69SatDivModCZ_div!sP&!sW'!#Uw:>pow_po!t#'!#^z7!#uo$0!sj<:pow!sf+!tg4:ZM!vg,!s_$!xe$!$'>=!#Y+$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#Z6A1!sxA=!sx0C!xo<4find!#m`;3fs!#m},5Lists7ListDef3nth!#VLd!#GI%_free3ZRF!tY=snd!$#U@;bv_unsigne!#TEn4DS6a<ds6a!#tH&!#GL76eq_in!#QRf:fields_!v~_!#F73l!s1$!#D;lvals!yl+!y/%4List9nth_errorK!#55L2!}=D5Psatz06!sOK2!tLN1!#6;?3!sD@2!#6;E8!sJF5!#47H3!#5%D4!sIE!u'G!t8F!sIF7!#@Qxapart_ij!{5_:FillWinMem5!sv$!#4zp:zr_!#DR%!w4F6!#w-8or!#?0=7div_mod!#~e<modulo!sF<=mod_pos_bound!sMAneg!sM25!u?$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!~'K5!sOK7!sOK!|3?3Pol!$:rA3!xAF7!~0I!#@3E5!y385Fals!#E@>8ltb_spec!#BP;8BoolSpec!sl>3ltbK!#>@96Forall02I!#;;^!#t>$8sidecond!#u4`!st+c_deno!#;7_!#v$+3mkE!#@#<app!t5i6NoVals!ssi2F!#xui3F0'K!xOo5!st_!$CY,4e!#:k$!sto3!stp:!stp1!wLp1K!$WM?5Instr;branch_!sXZ6!uvp;!stp4!|+i=symex_read_le!#J878!#J8$_r!#6c;9mod_small!#YHA9and_morph!sOB6eq_iff!t^9!#Zt$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#[rDapp!$72d3rdnC!y>i2ed!#o]C1!$`{:?!s<26BvBase=bytes_le_to_Z!#GDn!#g-$Sym6sh0_rd!#=KB1!#<Ue9scs!#<Vn=!tj%_of_rev!#a-73and!u2a!t=,7pins_okI!#3^n0!z<kvv!u\i8vb_go!#?>k8f!sup7rg!su$!#Dqe6!#N-$00K!srm!|4g7flat_ok!sqf6sok_ok!#3>m!$@r%:sh_top_leS!y=j!xF&!y=]!$I~,6acc_in!sqg<rng_acc_litZ!ua_7!ua%F7accs!xLb!sr'8run_accs!{$f3cfg01!|ef5aview!$Dcj;entry!$q}$!vQg<symexF!#jQ%!ude9sym!$sk%!v[g6s!uf$!$Rm]!ti8!#S&f3run!$vE=N00!#k5@5bv_eq!#5vfregs!#5vj_reg!#:9jchanged!stjsr_pi!$1U`!}H'sr_id!vMginv!w?i4s!$VFb!{J&mem!#E$d!vF+_log!#~}9x!#=ra!#qb$>!s7$!$cW%fl!#Of;tra!xih6s!$DOc!zQ,:!$To$_sub!#L5J>Riscv!sE+8store!yYb!t_,>!#SS$!s{'!#c~2!$,M%e!$+cEe!#P}A7!$-\%!#j[<to_natK!#8Ql1!#R;[7CatExec6wbytes!#Q%RZ_to_le_!sc%!{Ze@!{Z,!t_&!uOcD!$n/$_!txtsub_franges_here!#G_oKitDA:DI_st_topD!t'u<AF!w%&_ZD!v-f:in!v,'!$dU}<frame_spillD!t6~;!t0$_keep!v;`<BuildTreeLibBcell_write_same_at".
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

(* BOTH image: the stops of this text's walk: the copy loop's head (deflate+0x1804 = f + 0x1804), the final copy's head
   (deflate+0x19f4 = f + 0x19f4), and the three callees of the both EXTRA code (__asan_memcpy, crc32_z, flush_pending: a
   call on both), as Both/D6A/DGzA_9's dgCC lists them. The other inner stops of the EXTRA code are listed by the
   texts that walk to them *)
Definition dgCC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1804)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x19f4));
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

(* a spill cell (SP + k in the spill area) across a store outside the stack window or into another slot. BOTH image:
   the frame is 256 (the template: 336); the bound on k is the template's (the family rule of          ) *)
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
                    | apply cell_write_same_eqD;
                      [clear - SAP; lia | first [reflexivity | clear - SAP; lia] | clear - SAP; lia | cbn; clear - SAP; lia]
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
(* DGzA_9's spill cells at this Section (BOTH image: EXSP0 takes p: its third cell is &strm->adler; this text does
   not use EXSP2) *)
Local Abbreviation EXSP0 := (DGzA_9.EXSP0 S p sp).
Local Abbreviation EXSP1 := (DGzA_9.EXSP1 S sp).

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

(** * The copy loop's own cells. BOTH image (both-patched.dis deflate+0x17c0 .. deflate+0x1804): the pre-header stores NOTHING (it
    loads s7 := &strm->adler from SP + 16 and s4 := its shadow address); the loop reads, beside EXSP0's three cells,
    (&s->pending_buf) >> 3 at SP + 8 and the shadow address of &s->pending_buf at SP + 24, which the first trip
    stored (deflate+0x1578, deflate+0x1580): EXSP1's two cells. (The template's six ASan cells are in D6A/DGzA_J.v.) *)
Definition EXSPL (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 8) 8 ((S + 16) / 2 ^ 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 24) 8 ((S + 16) / 2 ^ 3 + 2147450880).

(** * The copy loop's re-entry (BOTH: deflate+0x17c0 = f + 0x17c0; pending = 0 after the first trip's flush): left -= copy;
    room for it -> the final copy, else the pre-header to the loop head. BOTH image: left is s2 and the copy s11
    (registers); &s->pending is s0 and &s->pending_buf_size s10; their shadow addresses are read from SP + 136
    (SPLD) and SP + 40 (EXSP0); room -> deflate+0x19ec (beg := 0 into SP + 32; a5 := SP + 8's (&s->pending_buf) >> 3) and
    on to the final copy's head at deflate+0x19f4 = f + 0x19f4; else the pre-header (deflate+0x17f4) to the loop head deflate+0x1804 = f +
    0x1804 *)
Definition l0_pc (Y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (lft : Z) : word :=
  if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y <? lft then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1804)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x19f4)) : word).

Lemma l0_blk : forall regs m1 m Y (regs0 : bvmap 5 word) lft c,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  EXSP0 m -> EXSP1 m lft c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 24) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y = 0 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y < 2 ^ 31 -> 0 <= c < lft -> lft < 2 ^ 31 ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x17c0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (l0_pc Y (lft - c)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a)] m1 m1' /\ DI m1' M Y /\ AF M
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M) /\ EXSP0 M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (lft - c) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y < lft - c ->
          EXSPL M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 96) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 96))
    /\ (lft - c <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y ->
          EXSP1 M (lft - c) c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 16) / 2 ^ 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP + 32) 8 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 12; 13; 15; 18; 20; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRs FRsd G HH HKW.
  ltac2:(KReplay.run1z (kr_t_DGzA_J ()) [] "#;Rgp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nQ1>g005TS1CQ1Cg0062S1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg007JS1Ef5f4f3O<g008hS1F!sY>Q1Ef5O8g00:CS1Gg00:^S1H!sF$f6f4O3Q!s<$<8S1I!sn,5flush!sL&O5g00=QS1J!sG%!s;%3O2O2g00>mS1K!tP-spf7O4g00@ES1L!sX,8f5f4!sq$A]S1M!vX%B7S1Nf;g00C>S1OQ!wb$CaS1P!wP/Qg00D?S1Rg00D[S1SQ15Q1QO2dO3!tR$E>S1Tg00FHS1U!t=$Q!sh&2Q1;!sk%VO1S1WO2S1XO1S1YO3Q!tT$Q1Nf<Q!tJ$!s[$1!s[$!y?$Z!s`%[Q1RQ!tC&[!tC&Q1T!t1-!s%J1!s%O!ur&\O1S1]O1S1^O1S1_O1!s$QS1`!s,%aO1S1b!ul/=!ul-!{N$c!u_-c!u_,g00FeS1dp,1S!uk-ZO1S1eO1S1fO1S1gO2S1hO1S1i!t3/>!t3-2!v|'!uU,jO1S1kO1S1lO1S1m!tP-m!w1/!tK3!s^$nO1S1oO1S1pO2S1qO1S1r!tK/?!tK4!~3$sO1S1tO1S1u!t>-u!t>,f:O1!sn/@!y61k!u2%v!sc-v!sc8Cg00GBS1wf>O1g00HcS1x!}%'IAS1yQ1xg00I]S1zf?O1!{4$KGS1{Q!s7%g00KcS1|Q1Q!tL$!xs$}O2S1~O2O2Q1GQ!sk$f=O2Q1{f=f>!s>%{f?Q1~!sv$L@!#3fB!~M+ra!#3@-p,2HHO<!t3$GQ1yp,1K!sF$O2S20!s7$!|y$!tl+_O1S21O2S22O2S23O2S24!se+Q1xp,1SO2S25!s5$!xC32!y91!|@+4O1S26O1S27!{G628O2S29Q!tB%:O2S2;!tB'{!v~%MbS2<p,1pO1O2!tI%Q!s7'g00O0S2=Q1Qg00OMS2>!v4$O!u>$?O2S2@!t&$O2S2A!uC/g00PmS2B!t#3!s7&Q!sc%C!sc+D!sc2R9S2E!sc3!s7&Q!t_'SES2F!t_-GO2S2H!sz+I!sz2ThS2J!sz'S2K!s}'J!s}+g00V;S2L!sz&!wE$7!sT%MO2S2N!vg&OO2S2P!t,2W`S2Q!t,,R!t,'!s:&!x:4\!wh%SO1S2T!s2%UO2S2V!t3&WO2S2X!t32XlS2Y!z]$!v7/!s8'Q1dg00Z8S2Zg00ZXS2[!|w%[8g00\YS2\!vM'!tr$]O1S2^g00^7Q!sA2_O2S2`!vj+a!tS/_ZS2b!tS-{!tS$!s8'g00`eS2c!tH%b=!t$3dO2S2e!t$+fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2m!~'%24Q2mg00c\S2nQ1>Q1>Q2nQ1BQ1B!s/,1Gg00d6S2og00eDS2pp,3RNGg00f_S2qp,2fxfJQ1OQ1<!w[11!|{41!s54t!|j,r!s1,sO!}04tQ1RO3S2ufHg00gfS2vO5Q!tN'2g00i@S2wfGQ1UfEfDO2S2xO2f1Q2vO5O4!u?%jaS2yg00knS2zg00lNS2{Q1CQ1CO2S2|g00lnS2}!s9%Q1XQ1EO4g00mNS2~Q2|O1S30O3S31fIf0O3!x6$!#B3JQ1Ef0f1fG!#5?%!#B+B1O8S32!zq'!#B$%1fF!tE&!#A{91O5Q!#Av-1O3O2S33!#7i%!#Aw11O4S3!#67$!#9y&2!#9y&u!w:%35O2S36Q1TQ2x!#9g$!sT7PQ1nO1!sY&7!#<;%!sV$S38!sY<k!sY+9O2S3:!s\$zfG!xf$!t8%{!s7&Q2x!u:$g00mnS3;f2O1!s~03!s~-e!s~+<!#=n&g00oOS3=!#3M9oO1S3>!z+$3?O2S3@!#9e,!#?,'3AO2S3BO2S3CQ1aO2O1S3D!#=X-!tT-27!tT+E!tT%3@O1S3F!#FQ$S3G!#I+$!~l&2x!uq'!wq%!#FQ,2Q1UfFfEO2fEO5!ul<]!t>+H!t>&=!#;B-9O1S3IO2S3JQ!u:%KO1S3LO3g00olS3MQ2!t:$d!{a$PQ1:O1S3NO2S3Og0114S3PQ!s%7g011SS3Q!vB%RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XQ1xO5S3YO2S3ZO2!uz'6Q15O1S3[Q1Mg0122S3\g012RS3]f0Q2zQ3[!ub-Z!ub+^!sB&37!s/'9!s/'H!s/'5!s/'<!s/'EQ2~Q3[O1S3_O3O3O3S3`!s/%O3S3aO2g013_S3bO3S3c!w7,4f1O2S3dQ1NfLf1O2O3!u9%i201rpB1120O2!s$7i213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2f0!#7E$Q1GQ2;Q2lQ!#7I?Q2oQ!#7?&!#5j'NQ2ufLQ!#5~0Q2wfKQ1UfIfHO2S3e!#5y0Q2yQ31fM!#51[K!#51$!#4d5JO3Q!#43&!#3w-!#3_$3e!~M'!#32-!~m+K!~m3KO1Q3eO2Q!|Q23e!sU'!|Q9JfIO2fIO5Q!z8-3[Q!xN+!xE%P!xE/!x@?!x9'!x4'!x//!w~$1GQ2AQ2k!x/VRQ2ufP!x/6OQ1UfMfLO2S3f!x/8Q!x/\O!x/<N!x/Af!x/@O!x/3OO1Q3f!x/6f!sU'!x/9NfMO2fM!x/CT!x/g!w~$1GQ2DQ2j!x/VVQ2ufT!x/6SQ1UfQfPO2S3g!x/8U!x/\S!x/<R!x/Ag!x/@S!x/3SO1Q3g!x/6g!sU'!x/9RfQO2fQ!x/CX!x/g!w~$1GQ2IQ2i!x/VZQ2ufX!x/6WQ1UfUfTO2S3h!x/8Y!x/\W!x/<V!x/Ah!x/@W!x/3WO1Q3h!x/6h!sU'!x/9VfUO2fU!x/C\!x/g!w~$1GQ2PQ2h!x/V^Q2uf\!x/6[Q1UfYfXO2S3i!x/8]!x/\[!x/<Z!x/Ai!x/@[!x/3[O1Q3i!x/6i!sU'!x/9ZfYO2fY!x/C`!x/g!w~$1GQ2XQ2g!x/VbQ2uf`!x/6_Q1Uf]f\O2S3j!x/8a!x/\_!x/<^!x/Aj!x/@_!x/3_O1Q3j!x/6j!sU'!x/9^f]O2f]!x/Cd!x/g!w~$1GQ2aQ2f!x/VfQ2ufd!x/6cQ1Ufaf`O2S3k!x/8e!x/\c!x/<b!x/Ak!x/@c!x/3cO1Q3k!x/6k!sU'!x/9bfaO2fa!x/Ch!x/gaQ2fg014?p!#epdyQ1xQ1EO!#^h$Ep,1KO2O2g015Z!t,^AO<!vo$!sw&g0177!t|j!sO'O2S3lQ1y!s6'Q1P!#fk$3mO2S3n!tD$8V!u;cGQ1yg01:3Q!#r{%!uH%S3o!vR$!s9$!#VT/27O1S3pO1S3qO2S3rO2S3s!t\$;M!tC$g01<b!v+a!zD&y!tB$3O1Q!#ei'O2Q1{!s5,!ti&!#Uy$tO2S3uO2fd!}7Qjfifh!v'$g01>>S3vQ2p!#f,3!#aY1!#tF7nO!#a=23w!s93O1S3x!t+:!s~$3wO1S3y!s\5z!tb<!sT7{g01?E!uq>O6S3|!v?1Q2MfjfiO;!v&%@]S3}!vgNkfjg01B5S3~fiO1g01CUS40!s2&E3S41fiO1Q2\fiO1O?!#4`&CQ2>!s?%!#mu'3!sB-F!sB%F!sB-!s?%L!s?%!y2+3!#3c$!#8CUpQ2ufn!#8C5mQ1UfkfjO2S42!#8C7o!#8C[m!#8C;l!#8C?42!#8C?m!xp$!#8C,mO1Q42!#8C442!sU'!#8C8lfkO2fk!#8CBr!#8Ce!}%%3xQ3zQ3{Q!zV7lfk!zV$Q!zQPnfmQ3~flO1Q40!s,%1!s,$2\fl!zB4l!zB>l!zB;l!zB8!twSofnQ3~!wr%0!s,%1!s,$2\!wi$!tw1m!tw>m!tw;m!tw5!|9VtQ2ufr!|96qQ1UfofnO2S43!|98s!|9\q!|9<p!|9A3!|9@q!|93qO1Q43!|963!sU'!|99pfoO2fo!|9Cv!|9g!ylOqfpQ3~fo!yl%!s,$1!s,$2\fo!yl4p!yl>p!yl;p!yl5f1!ttQsfrQ3~!wC%0!s,%1!s,$2\!w:$?!#:,$FQS44Q2pfs!$$/'!#>_'3PQ3QO1Q2cQ1CQ3~frO1O2g01GZS45!s:/O7Q1GQ!so+!$#w&1QQ3R!se&40!sQ%Q!s`%!s5'!s`2E!s`71!s`11!s`-g01I2S46!se&!#r-%!v1&1SQ2\!sS$6!sQ%JCS47!sQ$!sH$!sD'4!sD%KRS48!sA23!sA%M5S49!wCNtfs!sh'<g01NQS4:!sL$!vP&!uu&!uB&!sQ'5!zl/!#3LUyQ2ufw!#3L5vQ1UftfsO2S4;!#3L7x!#3L[v!#3L;u!#3L@;!#3L?v!#3L2vO1Q4;!#3L5;!sU'!#3L8uftO2ft!#3LB{!#3Le!{+%u!|WFt!{6-!s5'!{p/v!|R<u!|R1u!s`6!|R:!s`01!s`06!s`&!|M7u!|M&Q!|H%v!|,+u!|H&Q48!s<2!w|$!|>Pwfv!sc'<Q!|9-u!|9%!s,$!u%$!sL'!|91!ut+w!vV<v!vV1v!vV3w!vV<!s`01!s`06!s`&!vV7v!vV1w!v@+v!vV-!s<1!vVUxfw!sc'!vV0!|;$!u\$!u%&!sL'!vV-!#3gU}Q2uf{!#3g5zQ1UfxfwO2S4<!#3g7|!#3g[z!#3g;y!#3g@<!#3g?z!#3g2zO1Q4<!#3g5<!sU'!#3g8yfxO2fx!#3gAp+01@!#3jky!{N<x!{N1x!{N3z!{N<y!{N1y!{N3z!{N9y!{N1z!{8+y!{N-!s<1!{NU{fz!sc'!{N0y!{N%!s,$!u%$!sL'!{N/!ur+{!ur<z!ur1z!ur3{!ur9z!ur1{!u\+z!ur-!s<1!urU|f{!sc'!ur0!zn$0!s,%!u%$!sL'!ur+!~@Up+01BQ2u!zl$!~F6~Q1Uf|f{O2S4=!~F7p+01A!~I\~!~I<}!~IA=!~I@~!~I3~O1Q4=!~I6=!sU'!~I9}f|O2f|!~IFD!~Il}!zs<|!zs1|!zs3~!zs9}!zs1~!z]+}!zs-!s<1!zsT!#5D$~!sf'!zv0}!zv%!s,$1!s,$!sL&5!}h06Q2p!zE&!u<7~!u<0!sO$!u%+~!u?,!s?5!uBXA!tX&!si%!uE0!yb$0!s,%1!s,$!sL&5!};_F!};&D!};5p+01CQ1U!tf,O2S4>!}D;E!}D[!t6$!}G;p+01B!}JA>!}J?!t'%!}M1!s:&Q4>!}P6>!s[-!}S8!t`$!v2$O2!s,%!}\EH!}\g!zg'B!zg8!tY%!zj3C!zQ'!vf%!zm0!sB4!zpXD!sq$!sl-!zs/!s:&Q40!s0+!x@&1!sX-5!}D-!u/'D!tk/C!u/1!sB4!u/X!u4%!sl-!u/3C!u/+C!u/+C!u/+C!u/'!}-YJ!}-&H!}-9G!z#&!ts%O2S4?!}-;I!}-_G!}-?F!}-A?!}-CG!}-6GO1Q4?!}-6?!s[-!}-<F!v2$!}-%E!}-FL!}-g!zQ'F!z5/E!zQ1G!sB/F!zQ[H!sq$!sl-!zQ3F!zQ+F!zQ+F!zQ+F!zQ+!tf+H!tf/G!tf[I!sq$!sl-!tf3G!tf+G!tf+G!tf+G!tf%!|7YN!|7&L!|79K!y0&!tq%O2S4@!|7;M!|7_K!|7?!$JK@4@!|7CK!|76KO1Q4@!|76@!s[-!|7<J!v2$!|7%I!|7F!$J`f!z0%J!z0/I!z0[L!xJ%!sl%J!z06J!z0+J!z0+J!z0+J!z0&!tHVM!tM$!sn&K!tH6K!tH+K!tH+K!tH+KO1O5!{PYR!{P&P!{P9O!xI&!to%O2S4A!{P;Q!{P_O!{P?!$Ml@4A!{PCO!{P6OO1Q4A!{P6A!s[-!{P<!z}$M!{P%M!{PF!$N%f!yjSO!tw$!y8&M!yj$1Gg01OjS4B!uy'1G!s{&!s6+Q2yg01QHS4C!t2A!t$&NO1O!}:$P!sj%3!t4%RaS4D!s8$Q3op,1KO3Q1=g01SkS4E!v>$A!u@%f0O1g01TDS4FQ1@O1S4GO3O1S4HQ!sP+!yv$1O1Q!sB%!vg%i241x!vl$4!v\%!|C2O!|C+O!|C+O!|C+O!|C]V!|C&T!|C9S!y<&Q!v5$O2S4I!|C;U!|C_S!|C?!$R$@4I!|CCS!|C6SO1Q4I!|C6I!s[-!|C<R!v2$!|C%Q!|CF!$R=c!s`%f0Q!{V%Q!{V2R!{V'Q!{QJQ!{Q'S!w#'1GQ!{L%R!{L/Q!zx2T!zx4!zs0!tb/S!tbSR!tb'T!se%!tb-S!tb?U!tb>!|U2S!|U+S!|U+S!|U+S!|U]Z!|U&X!|U9W!yN&!s'$TO2S4J!|U;Y!|U_W!|U?!$VN@4J!|UCW!|U6WO1Q4J!|U6J!s[-!|U<V!v2$!|U%U!|UF\!|Uk!zd,U!zdSU!zd'W!vr'!zd+V!zd?X!zd?!tPPV!tP'X!w#%!tP-W!tP?Y!tP<!|42W!|4+W!|4+W!|4+W!|4]^!|4&\!|49[!y,&Y!uS$O2S4K!|4;]!|4_[!|4?!$ZS@4K!|4C[!|46[O1Q4K!|46K!s[-!|4<Z!v2$!|4%Y!|4F`!#9ck!zRMX!zR'!t{&!zR-Z!zR?\!zR=!sg+[!sg?]!sg:!{92[!{9+[!{9+[!{9+[!{9]b!{9&`!{99_!x2&]!uc$O2S4L!{9;a!{9__!{9?!$]]@4L!{9C_!{96_O1Q4L!{96L!s[-!{9<^!v2$!{9%]!{9Fd!#Avl!yi$]!yi?`!yiI^!yi+^!yi+^!yi+^O1O5g01Tf!$HjB!tA$!vP$fb!#LG&V1S4M!s_/!sK%!xy'!v}$8!sQ%WBS4N!#_H%!sH%!sD$4!sD%XRS4O!s8%1!s8%YoS4P!sV-p!sV,!zJ$!to'+01`!}}/!t&$g01[>S4Q!s?0!%=Z,M!vo8b!#Dc?!s$'!sx$!uk4a!uk/`!uk$Q!uf+a!uf'`!#b&%!ua$`!#=i$!u\+a!se,!u\7a!uC/!sx$Q!uW1a!uWDc!uWF!#3eXg!#3e%e!#3e8d!|^&b!u?%2S4R!#3e:f!#3e^d!#3e>c!#3e@R!#3eBd!#3e5dO1Q4R!#3e5R!s[-!#3e;c!v2$!#3e$b!#3eEi!#Wzf!zy4c!zy/b!zy2d!zy'c!zy/c!zy2d!se'c!zy8d!ze/d!zy6d!zyDf!zyG!u//e!u/'d!u//d!u/2e!u/'d!u/8e!ts/e!u/6e!u/Dg!u/D!}$Yk!}$&i!}$9h!yy&f!u=%2S4S!}$;j!}$_h!}$?g!}$AS!}$Ch!}$6hO1Q4S!}$6S!s[-!}$<g!v2$!}$%f!}$Fm!}$g!zQ'g!zQ'f!zQ/g!zQ2h!zQ'g!zQ8h!z=/h!zQ6h!zQDj!zQE!tl+h!tl2i!tl'h!tl8i!tX/i!tl6i!tlDk!tlB!|=Yo!|=&m!|=9l!y6&j!u;%2S4T!|=;n!|=_l!|=?k!|=AT!|=Cl!|=6lO1Q4T!|=6!s[/!|=<k!v2$!|=%j!|=E21!|=g!z6$j!z62l!z6'k!z68l!yz/l!z66l!z6Dn!z6C!t]/m!t]'l!t]8m!tI/m!t]6m!t]Do!#cH@!{kW23!{k%21!{k820!xd&n!u9%2S4U!{k:22!{k^20!{k?o!{kAU!{kB20!{k520O1Q4U!{k6U!s[-!{k<o!v2$!{k%n!{kF5!{kg!z#'o!z#'n!z#720!yk-20!z#520!z#C22!#jIB!tB31!t-/1!tB61!tBD3!#bC>!{AX7!{A&5!{A94!x:%22!u7%2S4V!{A;6!{A_4!{A>23!{AAV!{AC4!{A64O1Q4V!{A6V!s[-!{A;23!v2$!{A$22!{AF9!{Af!yd23!yP/4!yd64!ydD6!#i%A!sn%5!t&65!t&D7!#a/<!zfX;!zf&9!zf98!w_&6!tl$O2S4W!zf;:!zf_8!zf?7!zfAW!zfC8!zf68O1Q4W!zf6W!s[-!zf<7!v2$!zf%6!zfF=!#7%f!y8$7!yL68!yLD:!#gUD29!slD;!#`o:!z8X?!z8&=!z89<!w1&:!tj$O2S4X!z8;>!z8_<!z8?;!z8AX!z8C<!z86<O1Q4X!z86X!s[-!z8<;!v2$!z8%:!z8FA!z8l;!y6D>!y6:p+027!%q>Cp+02=!#et&\LS4Y!sz$!#eV&]jS4Z!#?k$2>p!#e&$_>S4[!#Qr%!sB+!$sd+2?!sB5B!sB>!%}@'G!sB5!uq-!sB4!$R4%g01`HS4\!sG%!%u1%y!%{-+f1O2S4]Q1yQ1df2!s5%^Q2`O2S4_!y7$xf2O2S4`g01aVS4a!t2&Cf4f3O4!vr%S4b!v{+000i254len'!w1$5i262P!s2%!$}i%biS4c!tz+!&5c'EO2S4d!s6$!wD$O2S4e!u0$g01d@S4f!wD,!uB-b!uB0g!zv$^Q2eO2S4hQ!th1!t`%!tZ/ecS4i!wk5!#4y$i!w05!s?1!%~n'2_O3!vM%Q2dO2S4j!sK&?!to,Q2d!{\'!{V9O!#Ca[D!#4g%B!#4g8A!}`&?!v_%2S4k!#4g:C!#4g^A!#4g>@!#4g@k!#4gBA!#4g5AO1Q4!%NE54k!s[-!#4g;@!v2$!#4g$?!#4gEF!#4gfY!v&%!#Ti$!}h'A!#<1$!#3?2A!#3?=A!#3?=A!#3?=A!#3?=A!%{d+!#3:04]Q4_Q4`Q!~^+F!~^1l!|t>Q!~K+AQ4dQ!~2&Q!~,%A!~,/4gQ4hQ!ssBi!v853!s?0!}d9A!}d3!}Y+B!}YS!vQ/B!x$9B!x$>B!x$>B!x$>B!x$>B!x$MG!x$1m!x$HB!x$5B!x$6m!x$EB!x$;B!x$;B!x$<C!x$P!#6YXH!#6Y%F!#6Y8E!#3R%C!v1%2S4n!#6Y:G!#6Y^E!#6Y>D!#6Y@n!#6YBE!#6Y5EO1Q4n!#6Y5n!s[-!#6Y;D!v2$!#6Y$C!#6YEJ!#6Yf!{s'D!}J9E!}J>E!}J>E!}J>E!}J>E!}JMJ!}J1o!}JHE!}J5E!}J6o!}JEE!}J;E!}J;E!}J<F!}JQ!vO/F!wg>F!wg>F!wg>F!wg>F!wgMK!wg1p!wgHF!wg5F!wg6p!wgEF!wg;F!wg;F!wg<G!wgN!#61XL!#61%J!#618I!#3&%G!v/%2S4q!#61:K!#61^I!#61>H!#61@q!#61BI!#615IO1Q4q!#615q!s[-!#61;H!v2$!#61$G!#61EN!#61nH!}1>I!}1>I!}1>I!}1>I!}1MN!}11r!}1HI!}15I!}16r!}1EI!}1;I!}1;I!}1<J!}1O!vM/J!wI>J!wI>J!wI>J!wIMO!wI1s!wIHJ!wI5J!wI6s!wIEJ!wI;J!wI;J!wI<K!wIL!#5RXP!#5R%N!#5R8M!~K&K!v,%2S4t!#5R:O!#5R^M!#5R>L!#5R@t!#5RBM!#5R5MO1Q4t!#5R5t!s[-!#5R;L!v2$!#5R$K!#5RER!#5RnL!|k>M!|k>M!|k>M!|kMR!|k1u!|kHM!|k5M!|k6u!|kEM!|k;M!|k;M!|k<N!|kM!vK/N!w'>N!w'>N!w'MS!w'1v!w'HN!w'5N!w'6v!w'EN!w';N!w';N!w'<O!w'J!#4nXT!#4n%R!#4n8Q!}g&O!v'%2S4w!#4n:S!#4n^Q!#4n>P!#4n@w!#4nBQ!#4n5QO1Q4w!#4n5w!s[-!#4n;P!v2$!#4n$O!#4nEV!#4nnP!|M>Q!|M>Q!|MMV!|M1x!|MHQ!|M5Q!|M6x!|MEQ!|M;Q!|M;Q!|M<R!|MK!vI/R!ve>R!veMW!ve1y!veHR!ve5R!ve6y!veER!ve;R!ve;R!ve<S!veH!#42XX!#42%V!#428U!}'&S!v%%2S4z!#42:W!#42^U!#42>T!#42@z!#42BU!#425UO1Q4z!#425z!s[-!#42;T!v2$!#42$S!#42EZ!#42nT!|/>U!|/MZ!|/1{!|/HU!|/5U!|/6{!|/EU!|/;U!|/;U!|/<V!|/I!vG/V!vGM[!vG1|!vGHV!vG5V!vG6|!vGEV!vG;V!vG;V!vG<W!vGF!#3NX\!#3N%Z!#3N8Y!|G&W!v#%2S4}!#3N:[!#3N^Y!#3N>X!#3N@}!#3NBY!#3N5YO1Q4}!#3N5}!s[-!#3N;X!v2$!#3N$W!#3NE^!#3NnX!{iM^!{i1~!{iHY!{i5Y!{i6~!{iEY!{i;Y!{i;Y!{i<Z!{iFg01g>!z;C!&K+Cg01haS50!$uK&2S5!ut$5!$LG%[O2S5!y1$50!uW02S53!s='!'2Z/54!s='!#E[,2S55!s='!v'-2S56!s='!xU-2S57!s:$!v=/2S58O2S59O2S5:O2S5;O2S5<O2S5=O2S5>!{%%51Q5>!~~Ya!~~&_!~~9^!{w&\p+02!v7$!%[?:2`!~~_^!~~?]!~~@5!%[?B2^!~~6^O1Q5!%[?55?!s[-!~~<]!v2$!~~%\!~~Fc!~~f!xS%1GQ52Q5=!x\Ye!x\&c!x\9b!uU&`p+0!z=%!%Wd:2d!x\_b!x\?a!x\A!%WdB2b!x\6bO1Q5!%Wd55@!s[-!x\<a!v2$!x\%`!x\Fg!x\g!xS$1GQ53Q5<!x\Yi!x\&g!x\9f!uU&dp+02cO2S5!%Tp:2h!x\_f!x\?e!x\A!%TpB2f!x\6fO1Q5!%Tp55A!s[-!x\<e!v2$!x\%d!x\Fk!x\g!xS$1GQ54Q5;!x\Ym!x\&k!x\9j!uU&hp+02gO2S5B!x\;l!x\_j!x\?i!x\AB!x\Cj!x\6jO1Q5B!x\6B!s[-!x\<i!v2$!x\%h!x\Fo!x\g!xS$1GQ55Q5:!x\X31!x\&o!x\9n!uU&lp+02kO2S5C!x\:30!x\_n!x\?m!x\AC!x\Cn!x\6nO1Q5C!x\6C!s[-!x\<m!v2$!x\%l!x\E33!x\g!xS$1GQ56Q59!x\Y5!x\%33!x\83!uU&30!y$$O2S5D!x\;4!x\^32!x\>31!x\AD!x\B32!x\532O1Q5D!x\6D!s[-!x\;!{E&!x\$30!x\F7!x\g!xS$1GQ57Q58!x\Y9!x\&7!x\96!uU&4p+033O2S5E!x\;8!x\_6!x\?5!x\AE!x\C6!x\66O1Q5E!x\6E!s[-!x\<5!v2$!x\%4!x\F;!x\g7Q58g01j9!#QL]HQ3Vg01kWS5Fg01lBS5GQ3VQ3XO!'W6$P!'d5$5HQ1cO2S5Ig01lZS5Jg01m?S5KQ1CQ5GQ2ZQ1{g01m^S5LQ3VQ5Hg01n@S5M!sH$HO2S5NQ3XQ1cQ!s:%!sw%OO<g01nZQ2]O1S5PQ!&zJ$2^O2S5Qg01o?S5!#lR,3BO2S5SQ!'[^%x!s7&T!s4'=!sQ1!wN'!s+%S5Ug0200S5VQ1QQ21O2S5W!$[?%1QO2S5X!tO'1!ux&xQ2!sl4Y!sK&!sY%Zg020XS5[g0214S5\!t&%f1O3pB0000i272Ha!x&$7S5]Q5ZQ5[!t6'!t'/!sF$^Q!tl%3AO2S5_Q!ta+3A!ta+!uk%`!td1a!t#&!tO%3A!tO,!tI'b!sH'T!tA1c!tA'qO2S5d!tA-q!tA,r!u|3e!t>1q!t>5f!ua0!sh0!sF$gQ5Rp,1S!uF&hQ25Q!x9-!sA-i!tK3jQ5!#pE,!sK%kQ2K!sf/!sF1!sh3lQ5RQ1UQ2N!&[;&O2S5m!sr&n!sl&5mO2!sz0!sH&!st3o!st'V!st/p!st&q!st'p!st3p!st8r!st'9!st/s!st&t!st's!st3!sH'u!sw3v!xP'IO2S5w!xP-!s7$x!xS't!s_3y!xS1I!xS5z!xS1t!xS3{!tI&1}O2S5|!tI,1}!ys+1~!tF3}!tF01}!tF5~!tF0!sh0127S60!ys%G!v1%61!sO%p,1G!vT1!sJ+!tQ262!wK&1d!sI$!'#[%fO1S63O1S64O2!wd-65!t7&6!t$&65!wd2!sH&!t537Q2~g021XS68O1g022DS69Q!s3'dS6:Q1C!s3$3BS6;!s3+`S6<g024DS6=!s;'4oS6>g025NS6?Q6?g025nS6@g026NS6AQ1Cg0279S6B!#7>'6!s9$\S6DQ!s<%1cO2S6EO4g028CS6FO7g028cQ!t6&Q6@O2S6Gg029Ef0f2Q5MQ3\g02:7S6!sy$IQ1!s9'Wf0f2O2Q6HO3dg02;C!t2$xf1O3O4S6Ji284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q5If0i2;7__arith!s<$;i2<7__sat28!s7$<i2=!s7&9!s7$=i2>!s7%30!s7$>i2?!s7&1!s7$?i2@!s7&2!s7$@i2A!s7&3!s7$Ai2B!s7&4!s7$Bi2C!s7&5!s7$Ci2D!s7&6!s7$Di2E!s7&7!s7$Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7%4!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7&!tx%Li2M!s7&!tx%Mi2N4cstr!s4$NO4O>Q4D!#?+$g02;bS6K!#k\$g02<?S6LQ2|Q3Vg02<[p,!'gu&!#?6$!#?V,O6S6MQ!'jh+xQ1xO4S6NO4S6OO3g02=mS6P!sF&6OO3O3Q1=!#BO%!#=T&g02>JS6QQ1<f0O2S6R!#33$6RQ2VO2O2S6Sp!&?~$f2f1f0O2O2i2O2HxpB012O!s+$4Q1=Q6S!$yJ-3!%$H1!sQ$1124g02?4p+039!#A{'+038p+01FO5Q3M!#o&$39Q1hQ3XQ1w!sF$!%aT$2@QS6T!uJ$!s=$9O1Q1C!s[,;!s[%f0O5i2P1z!tl$Pf0Q1xp+02jO6!sR,:!t/'x!t$%m!sj'p,1Sg02B;S6Ug02CK!%WK-3:!wN%1SO6S6VQ3SQ1p!sm$z!sD$O1p+01HQ5MQ1?Q!'oc$5KO2S6W!w4$DYS6XQ6WQ6UQ3SO3O2!sQ&!~P%X!ws$V!sA&O<!uQ0q!t60O5p+035!#I-,p+03<!sD%!#HE$!'o$8!sM$!'o'0!s9%!''&$!sv1=!tJ$!svD=!sv5=!uS$!#M5WC!#M5%A!#M58@!#J-%>!t5%2S6Y!#M5:B!#M5^@!#M5>?!#M5?6Y!#M5B@!#M55@O1Q6Y!#M546Y!s[-!#M5;?!v2$!#M5$>!#M5EE!#M5e!y@-!tM$=!y@D@!y@5@!+0=$!s]@A!s]5AO3!yuYG!yu&E!yu9D!vn&B!t3%2S6Z!yu;F!yu_D!yu?C!yuAZ!yuCD!yu6DO1Q6Z!yu6Z!s[-!yu<C!v2$!yu%B!yuFI!yug!y#=C!y#5DO3f1!sZ?!'x%%!#6R'FQ1dQ4dQ1PQ2TO1S6[O2S6\Q3XQ1dQ!'zh13NO2S6]Q3BO2Q1aO2S6^!sv=1;O1S6_O2S6`Q3XQ6]!sR>!'G?$tO1O1S6a!#Ff$b!tT/p,!+5t/1Q1!+'I%S6c!sU%d!tf/e!t::64O2S6f!t^$d!t^D2Q26!t4'g!t4%!#;w$!t]&cO2S6i!sm:3?O2S6j!u;,6i!tp/k!tLD!%\2$!tD$l!wW9!tO%m!s}/n!s}:2UO2S6o!uo$m!uoF1]O1S6pO1S6q!tT'rQ3X!'RM'!siF1!+B%$6!+0;'S6tO2S6u!uD-h!#L;%v!u6&w!#A8-!s|1!y-$1S6xO2S6yQ3!$2b+!''y0!s$%!#5oX!$nQ%3!$nQ83!$nQ%3G!tl$O2S6!$E%:3!$nQ^3!$nQ>3!$nQ@6!$E%B3!$nQ53IO1Q6!$E%56z!s[-!#5o;H!v2$!#5o$!$nQE3!$nQf!y;+HQ!#4^$!#4:3IQ!#4#9IQ!#3b$!#3+3IQ!~y:IQ!~W%!~K4IQ!~@%!~,4IQ!}k%!}G4IQ!}<:IQ!|o?IQ!|E%!|/1IQ!{oF!sm/J!v2;J!v2;J!v2;J!v2;J!v2;J!v2;J!v2;J!v2@J!v28J!v2D!~yY!$kx%3!$kx83!$kx%3K!tR$O2S6{!~y;!$kx^3!$kx>3!$kx@6{!~yC!$kx53MO1Q6{!~y6!sG-!~y=L!v2$!~y%!$kxE3R!~yoL!{T;M!{T;M!{T;M!{T;M!{T;M!{T;M!{T;M!{T@M!{T8M!{TE!sk/N!uo;N!uo;N!uo;N!uo;N!uo;N!uo;N!uo@N!uo8N!uoB!~CY!$iM%3!$iM83!$iM%3O!tP$O2S6|!~C;!$iM^3!$iM>3!$iM@6|!~CC!$iM53QO1Q6|!~C6|!s[-!~C<P!v2$!~C%!$iME3V!~CoP!{9;Q!{9;Q!{9;Q!{9;Q!{9;Q!{9;Q!{9@Q!{98Q!{9C!si/R!uT;R!uT;R!uT;R!uT;R!uT;R!uT@R!uT8R!uT@!}eY!$g$%3!$g$83!$g$%3S!tN$O2S6!$ZX:3!$g$^3!$g$>3!$g$@6!$ZXB3!$g$53UO1Q6!$ZX56}!s[-!}e<T!v2$!}e%!$g$E3Z!}eoT!zv;U!zv;U!zv;U!zv;U!zv;U!zv@U!zv8U!zvA!sg/V!u9;V!u9;V!u9;V!u9;V!u9@V!u98V!u9>!}/Y!$da%3!$da83!$da%3W!tL$O2S6~!}/;!$da^3!$da>3!$da@6~!}/C!$da53YO1Q6~!}/6~!s[-!}/<X!v2$!}/%!$daE3^!}/oX!z[;Y!z[;Y!z[;Y!z[;Y!z[@Y!z[8Y!z[?!se/Z!tv;Z!tv;Z!tv;Z!tv@Z!tv8Z!tv<!|QY`!|Q&^!|Q9]!yJ&[!tJ$O2S70!|Q;_!|Q_]!|Q?\!|Q@70!|QC]!|Q6]O1Q70!|Q570!s[-!|Q<\!v2$!|Q%[!|QFb!|Qo\!z@;]!z@;]!z@;]!z@@]!z@8]!z@=!sc/^!t[;^!t[;^!t[@^!t[8^!t[:!{sYd!{s&b!{s9a!xl&_!tH$O2S71!{s;c!{s_a!{s?`!{sA1!{sCa!{s6aO1Q71!{s61!s[-!{s<`!v2$!{s%_!{sFf!{so`!y};a!y};a!y}@a!y}8a!y};!sa/b!t@;b!t@@b!t@8b!t@8!{=Yh!{=&f!{=9e!x6&c!tF$O2S72!{=;g!{=_e!{=?d!{=A2!{=Ce!{=6eO1Q72!{=62!s[-!{=<d!v2$!{=%c!{=Fj!{=od!yb;e!yb@e!yb8e!yb9!s_/f!s}@f!s}8f!s}6!z_Yl!z_&j!z_9i!wX&g!tD$O2S73!z_;k!z__i!z_?h!z_A3!z_Ci!z_6iO1Q73!z_63!s[-!z_<h!v2$!z_%g!z_Fn!z_oh!yG@i!yG8i!yG7!s]/j!s]8j!s]4!y|X40!y|&n!y|9m!vu&k!tB$O2S74!y|;o!y|_m!y|?!+HQ@74!y|Cm!y|6mO1Q74!y|64!s[-!y|<l!v2$!y|%k!y|E42!y|ol!y#8m!y#4p+03f!,1&2!xZ$!x$%!sa+oQ!,':%gO2S75Q!$+1+q!$+1$76!$+1$77!{92!s`+PQ3>O1S78O2S79Q3XQ3J!tl/!sO'3IO2S7:!sG$@!#5r[4!$mg%4!$mg84!wm&40!tI$O2S7;!zt:4!$mg^4!$mg>41!ztA;!ztB4!$mg542O1Q7!+:l57;!s[-!zt;4!te$!$mg$4!$mgE47!ztn41Q!yp%!yZ342Q!yG642Q!y<0!sW/3!sW83!sW-!ykY!$nv%4!$nv84!$nv%44!t<$O2S7<!yk;!$nv^4!$nv>4!$nv@7<!ykC!$nv546O1Q7!+4p57<!s[-!yk<5!v2$!yk%!$nvE4;!yko5!xy86!xy-p+03n!u//!xP$!x6-!zK18!#5#&cO2S7=!sl$K!t&/!sG+pO2S7>!#6&&K!#5w%?!z;[>!z;&<!z;9;!w4&9!tR$O2S7!%:9:4=!z;_;!z;?:!z;A!%:9B4;!z;6;O1Q7!%:957@!s[-!z;<:!v2$!z;%9!z;F@!z;o:Q!y77;Q!y+%7?!z;$44!#<p54<!#<p04=!#5s:=!{G8=Q!#<1d!$W,%4!$W,84!$W,%4>!t>$O2S7!%;d:4!$W,^4!$W,>4!$W,@7!%;dB4!$W,54@O1Q7!%;d57A!s[-!z/<?!v2$!z/%!$W,E4E!z/o?!y<;@!y<8@!#<1<A!sW8A!#<1c!$V{%4!$V{84!$V{%4B!t<$O2S7!%<s:4!$V{^4!$V{>4!$V{@7!%<sB4!$V{54DO1Q7!%<s57B!s[-!yk<C!v2$!yk%!$V{E4I!ykoC!xy8D!#<104<!#<12E!x6-!zK1F!#5m7F!#5m,!yrY!$N~%4!$N~84!$N~%4G!t<$O2S7!%>1:4!$N~^4!$N~>4!$N~@7!%>1B4!$N~54IO1Q7!%>157C!s[-!yr<H!v2$!yr%!$N~E4!$N~n4H!xy8I!xy/5PQ5QQ5R!$V,'7DQ!$||%h!${B-6v!u-'!s+%S7EQ5SQ5UQ5_Q5aQ5bQ5cQ5WQ5YQ5]Q5^Q5dQ5eQ5fQ5gQ5hQ!%'t$!,Vz&7F!s~&3J!$|P/K!t43GQ5kQ5lQ5nQ!%&~%!#Rr&H!tv'qO2S7I!sk,76!sk3JQ5qQ5rQ5tQ5vQ5wQ5yQ5zQ5{Q5|Q5}Q5~Q60Q61Q62Q66Q67p-0!s%+!$u[&!s%'2zQ68g02E7S7Kg02EcS7L!$va$FLS7MQ1CQ3UO2S7NQ!s?$Q!s:&!+b+$O2S7O!s9'QO2S7PO3S7QO3g02G5S7RO2Q2~Q68!zH$!%#++GaS7S!t6%H?S7TQ1Cf2O2S7Uf1Q!s@$!s+1!sG$5O2S7Vf3Q!%#g%O4S7Wf5!s5/Xf5!sY&!s;&f5!sc&4O2S7YO4O4O4S7ZQ!%$F+H]S7[!%#1+>Q6?!s%$@g02IAS7\!sB7Q6<!s=9A!tK$!%$E$!,+::!s%;1!s%R!se2V!~O$1O1S7]O1S7^!s6'!s$[S7_O2S7`g02IeS7ag02JLS7b!x#%JoS7c!u^$3O2S7dQ!s4&!-#j%2S7eO3S7fO4Q6FO7S7gg02KRS7h!vX7f7O6S7iO7Q4FQ6?O1Q!w[9Q!wV^xO2S7jQ7a!ty&6sO2!tl+kQ!tg:8O6S7lO7S7m!tjw!t_/1]!t_-n!t_;9O6S7oO7S7p!t_~!t_%sO2S7q!tb+r!tb;:O6S7sO7S7t!tbC!tK?g02L6S7u!tV$u!x%-WO2S7v!s4&2UO2S7wO3!|w,!{X%xO2O3!u4$e!u%+y!t^+!ulGb!s2$dQ7vO3S7z!sl+{O8!s$'Q6GQ6JpB21!%1Q%!%/L$:i2Q4__x1pB012Qi2R4__x!#:i$Ri2S4__x3!s4$Si2T4__x4!s4$Ti2U4__x5!s4$Ui2V4__p!sl%Vi2W4__p!sl%Wi2X4__p!sl%Xi2Y4__p!sl%Y!#84>!#=z%_Q1Uf0f!}Q$|O2f!#I?%1yQ1x!#6[$}f7!s:%7}f9!s0+;O!,yG&1dQ1W!wE$Q7!|[$~!s^$80!#:]&Uf5!wr$!#:S0!s+812Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Yf0Q2:Q2OQ2WQ3!+|Y+!%AM'!#BS%K!#E/&3ip+042p+046p+04Fp,3HKWO>!ww$;i2Z8__sat1!%4y%Zi2[!s8'!xI%[i2\!s8'!xU%\i2]!s8&!%4|%]i2^!s8'!%4}$^i2_!s8'!%4~$_i2`!s8'!%5#$`i2a!s8'!%5$$ai2b!s8'!%5%$bi2c!s8'!%6|$ci2d!s8'!u&%di2e!s8'!u&%ei2f!s8'!u&%fi2g!s8&5!u&%gi2h!s8'!u&%hi2i!s8'!u&%ii2j!s8'!u&%ji2k!s8'!u&%ki2l!s8'!u&%li2m!s8'!u&%mi2n!s8'!u&%n!s+$N!yK'XO2S81!#CD%7DQ!#BlU7FQ!#B<17HQ!#Aa2VQ1QQ6_O2S82!%C<+6_O!%C<'|!sH,3O2S84!#BY/85!%CJ/6_!%CJ386!%CJ/83!{n-!sF$7!#C7IQ1C!#An&!#Al&!#@V%1O2S88!#@M&!#8FQ!#7c93O6S89!#5vAdQ7ag02LYS8:!#7?,QO2S8;Q10Q1_O1O3S8<!#63%O7S8=!#6{I!#8?$z!#6u$8>Q7aQ!t4%8;Q1<O3S8?!s|'!#6~;!#6v$!#66$!#5[&Gf1Q1yf0!-,+&8@!#4x&Uf1!#9L$8A!s-$!ws3!#4K$Vf0Q20!#Q_'MO!{o%;!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!%DW$g!s+$!%D+$i!s+$j!s+$k!s+$l!s+$m!s+$ni2o!|_'!ux%oi2p!s8'!v+%!%EA$N!ud'X!ub&B!u]$g02M<S8C!#QgB!$#`$!%Y_2W!%Y_%Q!,,&'5FQ5G!s7-O2S8D!|b'!%Jo'8EQ5JQ!%YX0Q5LQ3QQ1x!%Y:&xO2S8F!t$+!sd&!sD'!sr,GO<S8H!#3:~tQ5vQ82Q85Q86Q!}pI!}j4!#KL%!}e+!#?iB!%Ky+!ua,I!{`&!{^;Q8Ef!#7|$!zU~!zU/S8!tT%!zX6!s+$o!s+$!z@&O4!y5'!xA&3PQ3XO1S8KO2S8L!y=$!xT&1PQ1sO1S8MO2S8N!yE:!y128GQ8KQ8M!y:&!sb%OO<S8P!y5~!y5~!y5;8I!y5,!u\%Q!y0DN!y0~!y08R!s/$!y0JO@g02NZS8SQ!%NL%Qg02Ogp!%NL?8TQ6NO4S8U!s\'!y$&!s?+VO2S8WQ!#57eV!#52,!s|$X!#5,%5HO2S8Y!#5$>8F!%g^$Q5NO<S8Z!#4[~!#4[~!#4[?C!zADY!zA~!zA8!t'%!#4KQVQ!#4>$\!x1$H!|o&]!xN:!xE&!#4#%!#3t$^!xN~!xN~!xN;6CQ6DQ!#3iE]!xN~!xN8!sk%!#3iKQ8SQ!#31+V!#3++`O2S8a!w^;!#SP5!#H_3!#c$-Yf2!#bg,8bf!#I#&3O2S8cO4S8d!#I+Ag02Q@S8e!#ZQU!#Gf$!#Wc$eQ7dO3S8f!s-&g!#Zm,7O2S8h!#W|&8i!s}G8hQ7wO3S8jQ7aQ8!#`^'8k!#`;D!uCW!u#01!#A='l!tF+m!u+Hl!#[s&8O2S8nO3S8o!u72p!#bL[!#M_96O6S8q!tmBe!#LL00Q3p!#MO$r!tg+s!tgE!t2AvQ6DQ7d!sw+t!#a_|!ye-u!xGB!sV%!#P-&S8v!#flx!tf&!yG,w!tfBo!tf2x!tfzd!#by08yQ!#ig0!sz98t!s@<y!s@<s!s@<w!s@<x!s@<u!s@<v!s@<!~X98pQ8mO7!sE<kQ8iO7!s$48!s$/!#UWE!-J^$S!#e7$!#Ui%B012WS8z!#8$4g02QdS8{!#Ur,f0O2S8|f0O2f3!#d-&f3!#d&$8|O2O2Q!sW/!'bJ$8}f1!sW38O2Q8}!sW$1Gf6Q1yf3Q3r!s7%{Q1W!#8p$~!#ea+7O2S9!#e%$df7!tA%!#Wf$Q1GQ!s@/8!s@01yf6f7O2!#f/$!#~4$W!#fP&1yf7f8!s2+8!tQ$!tB,9O2S91!s6'df9!#66$9!t-%!sN,:!s3,df:!#kP$93!sK+!v1%92Q1Uf8!u?%4!#gd'94!s8%5f9!v^-93Q!sJ'95f:O!#~]7!#grA!#g~H!#gx%S96f0Q23Q!#j2$3oO2S97!#gt'!#K?-Kf5f6p!$v\&]p!$bS%48p+04<O=!z6$;i2q!%t8$0!#ce$qi2r!s7&!z^%ri2s!s7&!zi%si2t!s7%1!#As$t!wv+p!&^E$98Q1GQ20Q1GQ3s!s2$5!s+$:!s+$R!s+$W!w9,29Q!-&y%Q1d!&_4+99p,1SO2O2S9:!sQ'V!sQ+99!$TQ+!w2&S9;!s/'<!s/'=eQ9=g02R>S9>Q3@Q1cO2!%t2&CQ1cQ1xO3S9?O1S9@!s<&3@Q1dQ2=Q1cQ3=!s\'S9AO2g02R_S9B!s;,C!$+V+g02S?S9D!t6+!#\6%!sN$E!zH+Q9C!sB%9!%}v$!y<'g02SfS9F!se0!to$2S9G!w,'c!se&y!se$x!se0TMS9H!se+9?!uF&9A!u\$!sM+U3S9I!sM6CQ3@!sM'!s[$!s:$1C!&+d&PQ6qO1S9JO2S9K!#hV+9JO!#hV0!sH%L!$+-19M!#hS/9J!#hS39N!#hS/!sh0!sF$O!#FrM1!$+U+Q7K!$+2/8KO2!$+C0XO2S9P!s:1SO2S9Qg02UY!#6h$V!&&q'Q7PO3S9RO3S9SO3O3Q7RO2S9T!t>93PQ8KO1S9U!tF'g02VkS9V!s1%WT!s-%X5!#Db&9WQ9PO3!sl1!t1$XQ9R!-]v$!tB&Y!tB&!s/,T!$-7+!sP&!#In;!#I_$6O2S9ZO4f1Q7WO4!#kiC!#C^V!#S{$E!#?$&9[!#>{B!#A_E!#H8%jO2S9\!t$+]!saA9\!tX0O7O8!#AiC!#Lc:XSS9^!u4U6Eg02Y7S9_Q7j!tV'6S9`!#n2O!us%4O2S9a!#JP%3?O2S9bO3Q9_!sM%g02Y^S9!$+c$E!#Mn$9dQ9\O3!tG'8!#D`w!#I>$!#D`'9e!smYe!#G7/!sjX8l!sj$r!sjB!#DY<7l!zb^9a!u2_!xY%9a!#Q~$9f!#Ie/!t~<o!#QtW!t+%!#T9$8lQ7eO3S9g!t:'!tuGg!s[$!ul0!s$5!~Vg!#P,'9h!#L#C6D!#Qi/6qO1O3S9i!~^-!#Hi[Ui2u4__x6!s4$u!#H}-!#:0;!#>H,!#6w$jQ1{f6!#>I/Q9?g02ZAS9k!#<'&l!#@A&df6!~F$!#@2'f2O2S9mf7!#?p+Q1GQ!#Hf&f3f4!#Gc'4!#Gc'7}Q1Gf8Q1GQ9j!t`'df6!#G?%n!#G?&f9!#Fl&nQ1Uf4f3O2S9!#C7+9of3O2f6O!#F|5!u_,!s[$pQ1{f3Q9LO!#G@:!$0$Bu!#G4-f0Q9:Q2:f!#G$:8f<f=f>O;!#Fk&v6__sat!$+/$vi2w!s6%!$+,$wi2x!s6%!$+'$xi2y!s6%!#GB$yi2z!s6%!y6%zi2{!s6%!y@%{!s+$0i2|1q!s1$|i2}2H!#|e$}i2~2H!$,t$~i302H1pB2130i312H0!s2$1i321H!s1$!vX,Q3CO2S9qQ1{Q3C!vZ&g02Z^!$K}%OO1!$Kj%Mp+04LO2S9r!sI$[@S9sQ!$Lo'OO1Q9r!#Di%r!s;,!sR%dS9t!sO2O3Q!s:+P!t4+N!$#4$2O2Q3\Q!t//Q!sJ+O!sO$O2S9u!t>&u!sJ,!$_PZY!$Qo%W!$Qo23\Q1=f4!/-=3!$DX-1Q!/,g59v!-ys$9w!sb:!sh1!sn&rO!$Db:9x!sv&yn010!s#$20000!$SE22zQ2|Q!/,x/WO4Q30O3S9!vE$X!$SaUW!$Sa&V!$Sa$!+;YAWf1O8S9{!sQ$!$T-1U!$T-?!xR%Tp+04SO2S9!%d}B4!$Hl$!$T=0VO1Q9!%d}59|!s[-!{m%!$T=5!tP%!$T=$T!$T=E[!$T=c1!u1,R!{N+Pp!|=$2S9}O2S9~g02\AS:0g02\bS:1g02^0S:2!$T`%Tg02_<S:3!uV$g02`FS:4Q!#Kl$1Cp,1S!s0%Q1X!s9'!#x6$!s=&!$>5+!sC$+04Q!s1,P!sb'!ts$SO1Q2~Q1C!#I|+!s$%g02`cS:5!s0$b0S:6g02c9S:7O4S:8O3S:9g02dCS::g02eQS:;Q3P!s%f9UO1S:<O1S:=O1S:>O1S:?O1S:@O1S:AO1S:BO1S:CO1S:DO1S:EO1S:FO1S:GO1S:HO1S:IO1S:JO1S:KO1S:LO1S:MO1S:NO1S:OO1S:PO1S:QO1S:RO1S:SQ6tQ3Xg02f_S:Tg02gmS:UQ:TQ:;Q!sO%Vg02i;S:WQ1!&46$:X!&`E$:YQ:WQ1aO1S:ZO2S:[O4S:\Q2zQ:1Q::Q:YQ1a!uY$QO1!sR$xO1O4S:]!sJ%g02jIS:^Q6Hg02kW!sI'!sQ/_!su-SQ1gQ3X!tl$!tr%V!sQ$p!te%`!te&aQ!t]%bO4S:c!sf-a!t]:d!sJ'!t;/V!t;'!sN,e!sE1p!sE$!xq4!vx%fO1S:gO1S:hO1S:iO1S:jO1S:kO4S:l!sp'^Q3bg02lIS:mQ:kg02m;Q6_g02nI!wI$!sd$n!s1$!sj$oO2S:pO2S:qO4S:r!v=03I!v=';Q:g!u[%3?!v<%sO4S:tQ2~Q:1O1O3S:uO3S:vO3S:wO3S:xO3S:yO3S:zO3S:{O3S:|O3S:}g02oWS:~!}c'!$94%6tO2S;0Q3XQ6wQ6wfWg030kS;1Q1CQ6w!}%$M!s2%f0O!$Kh$P!$1I%6wO2Q9B!sM$|Q1Q!#\C%2Z!$2g$;2O2S;3O2S;4O2g031IS;5Q6wQ;4Q9>Q1h!#ZA%!#]0&1h!#]0/!sF&S;6!t5%!s6+!#D9-9D!sn,!#\s,;7!#ZS$;7!#EP1F!sU,!#\c,!sU%y!sU$!#\c,Q9H!sU,!#\7&;6!#\^,Q9I!sH67Q1h!sH+;6!s:'CQ5F!tq,1df1!$~O$;8O2S;9!t~$8Q;4O2S;:O2S;;Q1GQ!s?+!w&/!v#%<O2S;=O2S;>O2S;?g031lS;@Q;9Q;:!s+$>g032US;A!s4$9Q5Mp-0Q;9O2O3Q5J!#=;&{Q1Cf!#]?$4!s4%Q1Cg033;S;BQ1{!&W_%1i331ypB013!xy%4S;C!u'$8!y&&;8O2Q;4Q;=g033YS;DQ!#JC41|!t=0!s19|!sS&!s~$g034?S;E!tg+4bS;FQ1|!tg&4O2i341m!ti$4i351n!s1$5Q1QQ1Q!$?N&QO2Q;3Q;<Q!tf82=!tfE!sJ$!tf+Q!ta'Q;FQ2=!t\,!tW%!tR'cQ1cQ5OQ;2Q1cg035F!$-<%!tF&ZQ2Z!t>:5K!t8&2Zf0O!#=S&4Q!&tP%OO<S;GOBOBS;HO<O6S;I!$jN&!$-W9!$-,F!#dB$!yw%J!#d:+;<!#d:'!z6%K!#LQ-S;L!#d2/;<!#d23;M!#d2/;=!#d21;N!$iC:!#bT3VO2S;O!s:'!$i=1TO2S;P!#b'1;Q!sq:WO2S;R!s:&9V!s+$WQ7NO3Q!#d/-;S!sf&!s/,Q!#bk2S;T!#bn8!$i32!s63VO4O4f2!#cE+!$iv,!#cB$!sn-8c!sE/!sQ1S;U!#ciY!#c<m2SO2S;V!#YUG;V!#c93S;W!#c<XQ!#bDWZO2S;X!$Hp&gO2S;YO3S;Z!#bG'Q9dQ;VO3S;[!#b7K!#]<9!vy];X!#[_&;\!uTG;XQ8nO3S;]Q7!#dr&!#9g$^!w2+!t]Y`!t]0!xMB]!#c#/O7O7S;_!#elw`!#`q+7qQ7e!#g+'Q7iO7S;`!tDDy!{hg!yq%dQ;^O3S;!#ab&S;b!vGBaQ6DQ!$X_+!#`I%S;c!#`P\!s+$V!#6R5!#Ac$7}Q1{f5!#AZ/S;dQ!#_v-5!{x$Q1dQ9mf6O2S;e!#@j'8{!sl'y!sQ%28O2S;f!/V6$!#[-&7_!$ha$yQ;f!$&@%O2S;g!sE+Q1Uf5f4O2O2f!sg$hQ80!#A`/5!zw&i!#C]%iQ83O!#_N7S;j!s;2!$h_Cf0Q3sf>!#_E0?fCf!+s%$p+041!$h0%;S;!$@/$;i36!&tU%!wO$36i37!s7%!$ea$37i38!s7&!#^L$8i39!s7&2!s7$9i3:!s7&3!s7$:i3;!s7&4!s7$;i3!&x|%!$e\$3<i3!&x|%!$e[$3=i3!&x|%!$eZ$3>i3!&x|%!$\2$3?i3!&x|%!$\1$3@i3!&x|%6!tx%A!uH$NO!#ap$!$%/$|!s+$}!s+$~!sL$!#`U%!s+$2O3O6O8Q2nQ69!,y,$;lQ;l!#Xp&?Q;lO1S;mg035kS;n!#K=%UQ1!/]>$371S;oQ!#V'$WQ!#U~aRQ!#V12!#U~%T!#U~:Q:5O3Q:6Q:7O4S;pQ:SO2S;qQ6tO2O1Q3XO4g038;S;rQ;lf0O2S;sO!/t8'38]S;tf0O1Q;oQ;pQ:[O2O3O2i3B2bspB013BO2eQ!#Xm+Q:8Q:\O4eS;uQ:0Q:1Q:9Q:]Q:|g039ZS;v!sQ'!uz%8Q1hp+02@!$KGA9KQ9MQ9NQ!$##2RQ3@!%,^$;w!#eF&@O2S;xQ5TQ9q!|E1y!$L+~!$L++!$i{9!$iq[9hQ89O7S;z!#7a'9h!$gsHS;{!$gv'!#l8%!xV$|f1O2S;!#5+$x!s3%~!#3U3VS<0f0Q2:p,1S!{C$!$gk~!$gkL!s+$!$MD%i3C!$ge%!~I&Ci3D!s8'!~%%Di3E!s8'!#4E$E!sb$NS<1!z7Z;wQ!yd~!yd0!$X:f8n!#@V'!$Rj9!#L`$28O2!$Rr~!$Rr4!s+$!$RoE3C!s+$Dp!x,02!x,6!wy0!$Wk9!x,~!x,3!#y=+!~nU!#H,P!$u]C!#C;&8nO3S<3Q7aQ!#GME!$P>94O6S<4!t@A!t2%!#G>/!#L%H!s_%!#}y+!$v7HB!#}M08{!$vC&Q1df0!#C?$<5!#C?+f2Q1yQ<5!#C7'!sQ&1!$Et$!$9t1Q!#zY11yQ7_!$@1$Q!,<]$p+02?!#?I%!|M~!|Mm6!#5T~!#5Ti!|GB!#L1Vd!#L10YO3S<7!#L1&<8!zYB7Q6DQ<!$6;'7!zYA!#<i'f0!zD%1gO2S<9O2S<:Q1{Q<9Q<5!#I^%12Qf0!yi$!%-W$!y[~!y[kO:Q2nQ!#G@-;mQ!#G32!#Do&YO!&|r$!/&r+O4Q!#EJ+Q!#EE0!#o8%2O3S<;!#bM%!#EG6]O4eS<<!#EG,_Q:{Q8F!s|'o!sM$!su'S<=Q<=O3!sn4_!sn$>!sn-cQ:zQ!#mg,!%[}&Q77fRQ!#mW$7!za$!t8%77!#mW377!#lH$77Q;4O2Q;5!s1%Q9>Q1q!#m42q!#m40!sF%S<?!#m4%!s6'@!#m41q!#m44<@!#PU$<@!#m44q!#m44!sU%y!sU$!#m42q!#lj1<?!#m42!sH4@Q1q!sH+<?!s:'CQ5FQ;;Q;?Q!#fAg;JQ;LQ;MQ!#e&7!#c,,!#afD!#_t~!#_t,!#_i+pO2S<AO3S<BQ9_Q!#_[6!#Xdw!#XI4pO2Q!#X?,!#V[TQ!#V/&!~w$!#Tc$!#TX$!#TM$!#TB$:!s+$!sJ%<!s+$=!s+$>!s+$?!s+$@!s+$!#T[_!#49CqQ1g!#R_'!#4+<b!#RK$!#3|;cO4eS<C!#34,dQ:yQ!#R@5q!#R@$<1Q<2Q!#<b~!#<b~!#<bp!{_%D!#<b'E!#<bAD!#<ba!|{$FO2S<GQ1{Q<F!#<b~!#<b~!#<bTa!#<b;!#<C?d!{E$H!#<C0xQ!#;e/eQ:w!#;e-!'RI&!'Rg$1J!#;h%1xQ!#;h'1x!#;h-!#T%~!#T%~!#T%K!$U6-!#T%<!v8&Q1xO3!#T+~!#T+pQ9BQ1x!#@d'!s1$!$++0xO2S<I!#|;&4O2S<J!#jP$<IQ;KO2Q;@Q<IQ<J!s7%Q;A!s5$I!$'I%<I!$'IA;!vU&Q8F!$&o$Q!#~_$!yp~!ype!#@C,!y|J!#q^]j!#tnG!#[k%?!#6^C!x&&84!#[m~!#[mli3F!#a-&!#n<$Fi3G!s8'!#n=$G!sb$NO4!#?$M!#6W$VO2S<K!#?34!#6U?eO4eS<L!#6C,lQ:v!#6C/!'_g+4SO1!s0,p+01I!#6Q&!sE,!#6X'!#l|&!#6_~!#6_s!#?P@!#?9B9_!$[P+!#>QEMQ1Cf0!v>%!#>6$!vT&oO1!#><~!#><pQ9B!xn-!#6}'!s8-!#7+0!s?'O2S<MQ!$L3'!sc'S<N!#7:%!sC3=O2S<O!#7L%MQ<N!s+$OQ;A!s/$M!#7L&M!#7LE!{55!$9f&!tm,!#7i~!#7i~!#GXE!#rMR!{_C!$cY11^O1O3S<P!#Gw'Q!$e=D!t5J!#8c+S<R!#QDB!x@$GQ;|Q1{f0Q1~O2S<S!yv%;~Q1{f1!$$d2!}>-51O1p+04aO!$^f$!}C~!}Ci3Fp!#9:Y<KQ1p!#Q<Ek!#Q<AlO4eS<T!#9F,rQ:u!#8t&Up+04Qp+04PO2S<U!}U'!#8y,2!#8y~!#8yr!s%%!%Eb9Uf1Q8cO4S<V!}/C!{^F!%E#'8l!$5y'S<!#[k+<W!#Z8N!u3,!{~%Uf1f2O2S<!+<J$f1!%6F$3O2S<Y!#n45!#Yq%f0p+04lp+04m!#:Y+fL!#n2~!#n2pQ9BQ<U!~b$S<ZQ;5!s4%!z=~!z=j!&2e@!$GU+9Q!s/'XQ7P!$G?'!$G&+!zu,Z!#8nY7k!$=B$<[!$>`Y7nQ7lO7S<\!sg[rQ7oO7S<]!sgC<Q!$@Tw!#LK$e!#LKHe!%J/0<^!$yyhf!tLIf!#<43_!%CUa!#fZ&B012W!s+$X!&%5A1xf4O2S<`f5O2S<aQ1GQ<`f7O2S<b!s3&9O2S<c!$wG$1~O!$xq'{!$?]$S<dO2S<e!#E/,Uf5f6O2S<f!#n%%f!$?X;!#gxR!s+$!&%6%!&%0-!&%,8!#5j'p+04Ap!&G<&Up+04]p+04^!%@=&!s+$!#`j~!#`jd3O6Q1{!#tc&kO2S<g!s4'qO2S<h!#>E5rO4e!#>B,!$d-'!#tk/!&Jg%Q3@fM!#>`%3@!y;$M!s2%!#PH~!#PH~!#PHS!#hU&9bO3S<iQ9_Q<i!#PVP!#h#$3?O2S<jQ<j!#Pb,!%E,'!#Pa~!#Pas3@!#PZ'!s1$!#PS%;xQ1{!sC'S<k!#IB%!s<+=O2S<l!#P3$;xQ<k!s+$lQ;AQ;xQ;x!$d|&x!#P3D!zY$!#O}%3@!#Ov~!#Ov~!#Ov~!#Ov9!{5'7w!%6:$!%Zm+<m!#;2g!|'-!#q]?i!$TL3!#P=K!$6b&!%UG&S<nO!%/',1df1!||&o!#9d%o!#PX8!%2$'+04C!#PW~!#PW~!#PWL;qQ3I!#PWEs!#PWAtO4eg03;6S<p!#9=$O2S<qO6!s$5g03;WS<r!sf/!$wE%\Q:}O3O4S<seQ<sg03<dS<t!sB$!t>'UQ;pO3S<u!s['t!s/'!$x4'!$y-'!$z%'!$zQ'!$zc'c!sA4]!tT,!$xM'!s$1S<v!s,%wf0O4Q!u9+UQ;pQ<wO4S<xeQ<xg03>8S<y!vh$=!%+q%X!1,M&QQ1RO3O2S<zQ!/5'&!sO8[!sO+{Q1bO3S<|!sR<c!sR+}Q1iO3S<~!sR<m!sR'=0Q1rO3S=1!sR535O2S=2Q1!%0v%1O3S=!tz=v!sz+4!sY&R!sY%5Q5[O2S=6O2S=7O2S=8O2S=!&rK%LQ<yQ<|Q=9p+04K!s4$~Q=8p+04JQ<yQ=1Q=7p+04I!s4$3Q=6p+04H!s4$5Q5[p+04GQ1R!&V]$!s$%!tt,<zQ1TQ!$XU'X!$XUbSQ!$X`2!#SN%U!$XUH=:Q:SO!'C7'!ts&{!ts&=:Q:Z!sD4}!sD-X!sD3=0!sD-`!sD42!sD-n!sD44!sD-o!sD&5[O!%4=,S=;eQ=;eg03>SQ=:!vc%2z!+O[$g03?aS=<O2S==!%9F%=<Q1QQ:SO4Q2zQ!s=0[Q:Z!s=6cQ:X!s=6mQ:`!s=6uQ:n!s=6vQ:oO4Q2~Q==!wI1S=>O3S=?eS=@Q=?Q<yQ!%aI%{p,!1NN5!s%~!s%Q!&\3HS=A!sKE!s$AS=BO1S=CO2S=DO2S=!$=^$GQ8!%9k$XQ!sB%FO2S=!$=K$GQ3l!v_$!|>&5HO2S=!s'$!1Na&2RQ1!05O+!si&JO2S=K!sH&1y!$'p$4TO2S=LQ1{!s3$Q1PQ=AO1S=MO2S=NO2S=O!sY3SO2S=P!sY&SQ!sQ%QO2S=R!sQ/!}T&VO1O2S=SQ!%>=/!s[%!tK$U!#4T%VO2S=WO2S=XO2S=YO2S=ZO2S=[Q<yQ25Q=D!#LJ~!#LJi;{Q!$^w1X!$^w~!$^wXp!#Jk:!#`Z~!#`ZjQ!#Hon!$Y/B<!#Hd0O7S=\!$C{IdQ!&@F'!}7%]!#IQ&=^!&O5VQ<5!&O6&=_!#hH$!s~%`!#Z;3Vf0!$W>+!z?~!z?tO4S=aQ<yQ=GQ=ZQ<yQ81Q=Ff<!zX~!zX~!zXH!&V+KzQ6DQ!y\+!yYP8@Q1{Q8A!yH$!yE9!&UE+\!yF~!yFvb!yF$IQ=YQ<yQ3lQ=H!#8v~!#8vq3n!&H^'+04<!#8z~!#8z~!#8z~!#8z~!#8zn!$LW$!%qC%mO2S=c!$<D+!#9&NC!~AW!&a'+3m!$iG${f1Q5H!~N:3l!z6~!z6~!~Q$d!~Q$KQ=XQ<yQ2RQ=J!#DI~!#DIrW!#^$/D!~R~!~R~!~R~!~R~!~RV!#e_/!#CAV<nO2Q!#C+:R!xz~!xz~!}>%e!}>$OQ=W!s/$LQ=N!$+=~!$+=q!#|b6!$+C4XQ7QO3S=f!$+;1S=g!$452!s+5Vf6!%KO,!s2-S=h!sA0!sj79Z!'7[-!sp2!%M802Q7YO4S=iO4O4!{QZ!#:8?8IQ!&0B+9O2S=!$Pm'7l!&P^\kQ7o!sd]nQ7s!sd]!'1K;;O6S=k!&Nc~!vf&\O2S=l!#qVG=l!$/0/!tk-9h!$,jg!&$N0B012X!s+$!'00@!$,|'!&nT$f4!%~L$Q1GQ9j!&HF&7}!&Gf&7}f<O2Q<eQ7}!$,@c!%~N/!s+$!'/V6u!#gp,!1Fe'!$,Y2op+050p!']d&Dp!'I+&Xp+04aO?!ve$!#7;~!#7;i!#9:$4S=mQ<yQ=RQ=V!s/$PQ=Q!#AX~!#AXq!#b9$!w\%!#nk$o!wO%!#;d~!#;doS=n!#;P~!#;P~!#;P:;OQ=f!$@b=!%`W56Q7U!#:{<4!#;a:o!#:~33!%a8%S=p!#:~D!#6G?!&CH$!$IY$=lQ7d!%XT+!#8=B!'FFD!'E/D!'Cm_!#8T%!$UB+=q!#:BY9]Q!#;$/!#cPLM!'H9+=rO8!#9r~!#9rD!$MT'0O!&[m&jf7O2S=s!s3&9O2S=t!s3&;O2S=u!&;x%~!sW+>!#S3$6!uS$!#:5C!#:;d!#oo&52O1!$Xv$=v!$@vD50!s\,p+04ofO!#:J5`p+04bO@!wB$!#Jd~!#JdkQ<yQ=UQ5[!s/$SQ=T!#:G~!#:Gq=v!w[1b!#Tz~!#Tz~!#Tz~!#Tz~!#TzR!$dK-=r!#TzUS!#_@&!#33/!#U%-!#{C,5!+2&%!y9~!y9~NO4Q1RO4S=w!$1X3!#}z%g03@oS=x!$1Z%Y!$1ZbT!$1e3!#~r,!$1ZFyQ:QO2S=z!$>h$=zQ=C!#8j&!$$#'=xQ=yQ:RO2S={!sO&{!sO>fO2S=|!sO&|Q5H!sO;gO2S=!,iE%=}!sx>hO2S=~!sO&~!#<D$!sO8iO2S>0!sO%>0!sO>jO2S>1!sO&1!sO'!$2p0O2S>2eQ>2eg03B9Q=!&D}${!&&L$O2S>3Q2}!&&Z%:QQ=CO4S>4Q2zQ!s@0R!s@&5!s@4fQ5HO4S>6!s@4g!sZ&7!s@4hQ=MO4S>8!s@4i!s@&9!s@4j!s@&:Q2~Q>3O1S>;!y-1S><O2S>=eQ>=Q1RQ5[eQ5[eg03CH!zl&Z!zlcU!zw4!zl&W!zlHQ>;O2S>>eS>?Q>>Q<yg03DWS>@!$@&%Y!tw&[!twcV!u&4!tw&X!|eI>AQ2}g03EeS>BQ3\g03G1S>C!&<@%6xO3S>DQ3bO4S>EO4S>FQ1GQ!u?-!sh$Q!sc$Q>C!&A-%1!2M/$!2ft$>GO3S>H!sk&IO4S>J!skBaQ1aQ!s^%K!s^&LO4S>M!s^BVQ1pQ78O3S>N!s^&OO4S>P!$3P$>QO2S>RO2Q<y!|s&7:O!'`['XQ6x!'RW%S>S!$X}~!$X}~!$X}'!#<2:{!#J;I!%}k-z!#uT&IO2S>TO3S>U!#tzI!zR$!$b;&0!'S~$>VO2S>W!s>'dQ8A!t%&X!$Ob2!&OI$ZO2S>Y!s}$!#B`~!#B`~!#B`~!#B`~!#B`0!']XS!yN%6!'nH'!']OX!']>'8A!}[,!$-mB^O3S>!y?%!#\G~!#\Gj>!/R/%!{{+;oQ>A!%}8$>\!$Uh$!#4Z&>\!#4Z-]O2eg03H=S>^Q>AQ>DO2eQ3\p-0Q6P!#5v&EO3g03IHS>_!#6?-6K!sG-S>`O4Q!sl&`O2!&]I,101eQ>FeQ<yQ>JQ>R!#6C+6w!tg+6vQ>G!tg&!{m~!{mq1!%#f;!#qB2!s<%U!'FZ-O4f!%B|'O!&{lz7aQ;Z!#]eI!srF!%3-/!2cH&O3S>a!t239hO8S>b!&x][;\Q<4!sv-;b!#\AO!%]C-y!$aj'1gO2S>c!+2{,f2O2S>d!~p%S>e!s/%Q1GQ>d!'9u'!sd$!%RW%2!#[=?V!$Hv'Q6vfJp+04ZO!&m#$!#3P~!#3Pig03JRS>fQ1h!#:$~!#:$~!#:$E!$H=J<7!#9m\=_Q1yQ>c!#9e=!$Gs'ZO3S>!x8%!#UX~!#UXj2!#9c8YO2S>h!%{U'!#9c$h!#7z+O2e!#8m&H!#9[6IO3Q!#9V:IO3S>i!#9V+i!#9V5JeS>jQ<yQ>MQ>Q!#Hv,7!t]+76!#9Y~!#9Yu!#i]5!#9e>!s+/8c!#p[/!s21!sI&b!s=/!#:+~!#:+-<B!#8x2!#8s]!$&7Lt!#nc+>kQ8q!$'R~!$//'S>lQ!+<8];\!$/p0!#;I$O!'Nwa!s+$!%2B:!#;q,pO2S>mO2S>nQ!#;^'<aQ<bQ<c!sP,4!#;]8!#p$H!%1QPQ76f;p+04Fp+04!#<K%!#61$!#OB~!#OBj>fQ1q!#<F~!#<F~!#<FnD!#<Fcm!#<F9Q!#<6~!#<6~!#<6+aO2S>o!#<61o!#<67K!#<66L!#<6=LO3S>p!#<6+p!#<65MeS>qQ<yQ>P!#w$%7I!tU%!}9%8!#Nb~!#Nbv!{/U!&LH,!#:oFD!{/W;}Q>n!#DG8:!#DG,!sf$!#]O~!#]O~!#]O~!#]O~!#]O0!$kdK!%67&!#]O$78O2S>r!#]R^!#5C$1df1!},,!#5J~!#5J~!#5J$!#5H7VO2S>s!%]X$!#5H's!ui,!#5H,N!#5H6O!#5H=OO3S>t!#5H+t!#5H5PeS>u!%,J,g03KoS>v!#mC/zQ2{!s{%O2S>wQ>EQ2zQ>wQ>I!s/'L!s/'OQ2~Q>wO1S>x!#t'+yO4S>zeQ>zQ:0Q2{Q2{Q=<Q!#vd${!-S8$>|Q>|!t8${Q5Kp-0f0!sM+p-0f1g03M>S>}!'?v&}Q1=Q5K!%sR+!#r}$a!#r}b\!s1,[!#r}/^!#r}Gf1O!$6@$1f!&~i%H1si3I1kn200113300012113H13Ii3J1a!s?&J!s?'3135pB013JS>~Q2}!v1%Q2}!v+%Q:SQ6tO4Q3XO4S?0!wB$|!sN7YQ1aO4!&-,+S?1!sS=SQ1g!s{+2!sN=a!s{43!sS=V!s{/4!sN@p!sN+5!ts?3I!sN+!#|F$|Q?6!z4$|O1S?7O3S?8O3S?9O3S?:O3S?;O3S?<O3S?=O3S?>g03NIS??!y`&!'i_$Q!'3`$;2p,3FRf!'&Q&2O2S?@!#u-~!#u-i!#8+2!#R-%!#81'!#7g?!$W7$!&{]'!#7O:Q1!2o\+1cO2S?A!&];~!&];q?B!#z=~!#z=l1!%k`?!$IP+?C!#WQC!&yYaf!#zl56tO2O3S?!#D%&!#>XF?DQ6E!+dC%u!t$'eO3S?!'fz/!#U0EQ!#T['7~f1O2S?!%}8&<X!#uA&tO2S?G!#<>'?G!&M'$1dQ<Xf!~-$HO2!%m26f0!+`G+!&w%$3S?I!tS$!#?H~!#?Hj:Q!#;cC\!#;cbWQ!$/m2!#;c%Y!$/bH?J!#wB$?K!&uT-O2S?LeQ!s&&S?MQ:0Q>|Q>~Q?1Q?=Q!#7R'1dQ5i!&}6$?NQ1dQ1UQ5uQ5iO!-y,-?OQ6w!'HH'2Z!#:K'1S?Pp,4FRsd!#8/%?PO2S?Q!#8/~!#8/~!#8/P!+TuD!#8/-!vm'!#81~!#81rRQ9>!{>$3BO2S?!-tS'CQ3BQ1xO3S?TO1S?U!s<%!%Fv$dQ2=Q3B!y\%9B!sf-V!&Z~+S?WQ9D!sB-XQ5`!#IJ+?V!$>l$?V!/#v/S?YQ9F!s\-ZQ1{!tZ&2S?[!sg$!s7$!sg%yQ?V!&[?/S?\Q9H!sg-]Q?T!uI&5i!&[F,S?^Q9I!sO-_!sO,?Vp,1S!sP,`!sa$C!t:$C!'LM%3BO2Q!v6'!'LM+3BQ6v!'LB'!t$%a!'LB3!sc$!v,0a!v,&a!v,0!'LB%!t:%!us/a!us&a!'LB6!sU%!uC'6v!'LB4!sH1?a!'LB-6v!s:'!ua$!/1E&?b!ud,5s!xs-u!ud%!sN+c!xr/dQ9D!sA,e!uj1!++X%?c!xq2fQ9F!s[,g!up1c!up&c!xe2hQ9H!s[,i!xd-u!xd0jQ9I!sN,k!u|-cQ5s!sN,l!s_$!s=$1C!#5E%!#59-!#5,-!#5#-!#4UE!$\A<!$c}4P!%}u6!'FJ1OO3!'G4'!$dQ'!sn2R!$dv+!'G|1!sn+9Q!sn7!$eA&O3S?m!$yjD!s+%TQ1Cf7O2S?nf7!#sV,!s217Y!'G<,!$/#&7!s65V!#Ss$!$fH'!$en,!saB9Z!#TX&S?o!#tWy6DQ!$-Q'S?p!#DpB7o!sxB!#t3$:O2S?q!t'0O7O8S?r!#s$C!s=9!+'tV>aQ!+'o1?s!#]xI!&44$u!uH-nO2S?tQ8nO3Q8I!+'o,Q!+'j$>aQ8lO3Q?q!+'g,S?u!ufZ!wPE!#x`L^O2S?v!#I7G?v!wz6w!u:[s!#b-N?tQ;Y!vv87eO3Q?vO3S?x!#b<+!vv~!vvI6pO2S?y!vv'7s!te_!vIJ?t!v>7dO3Q?y!+2w7!uZV;a!#Nx,e!'JI$?z!#OfNz!|0%!sl+;!su+!+-b'd!|U&!u',7O8O8S?{!$ozfi3K4__x7pB013K!#h9%B!++L?1C!#=t$f8Q1{f7!#=j1|Q?TQ!++B'?}!#An&UQ;f!#Ga+!#?='f4!'JM$!#<~+~!#>z-f8O2S@0Q1{f8!t71@1Q!t',df7!'LO'!s}%5O2f9O2S@!#Bp+!s}%91f!']F'!sh+f9!s`,6O2f:O!+,~/!#k8$!,u1%@3!t>&!s3$!+MW+@4!uU1!sN$!+N%$6!#NC-!s$%!t'%!uB'5!s5/!s+2!$%`<!$rb,3K!#lg$!s+$Wf!vO$L!#D+$!vf%>O2f>fEfLp,1Sf?fFfMfCfDfJfKfQfRO?S@!+,&$;i3!/Bj%1!&\n$Li3!/Bj%1!'L,$Mi3N!s7&!&vH$Ni3O!s7&!&vS$Oi3P!s7&!zO$3Pi3Q!s7&!zZ$3Qi3R!s7%!&v<$3Ri3S!s7&!&v/$Si3T!s7&!'@`$Ti3U!s7&!&^i$Ui3V!s7&!tx%Vi3W!s7&!tx%W!uH$Ni3X2r!s|%Xi3Y2q!s2%Yi3Z3H1!ss%Zi3[3H1!t9%[i3\3H1!sM%\i3]3H!+Oq$3]i3^2H!u:%^i3_2r!s>%_i3`2q!s2%`i3a2H!uo%ai3b2H!v4%bi3c2H!vQ%ci3d2H!tt%di3e2H!u9%!#Oj$!&yGH!#W}??J!'-K8O2S@7eQ!s&&S@8!#VP,2Q?<Q!#f|2!',$$!#f|'?@Q!#ae~!#ae~O1Q!#aP~!#aP6;YO3S@9!#8`M@9Q6EO3S@:Q7aQ!#a=Z!#a341gO2S@!,Cs+@;!#a3$!#a%:Q!#`n~!#`n~!#`n/?!&it/O2S@<eQ!s&&S@=!{b-3Q?;!{b,?NQ?OQ77!#^i'!#^\+?QQ?RQ?SQ?WQ?XQ?YQ?ZQ?\Q?]Q?^Q?_Q!#VC5!,[O$!#VC,q!#S]+7!'{_&!,[t%@>!'5Q33!#VC2@!%+z$Q@>!#;Z/!'5Q%3!#VC2!sU%yQ@>!'5Q6!#Uy07!'{_3!sH3@>!'5Q-76!s:'CQ?bQ?dQ?eQ?fQ?gQ?hQ?iQ?jQ?kQ!#Sl~!#Sl>!#R$,!#O~D!#N1D!#KkD!#Iy~!#Iy0<A!#Iy$!#I`6!#DJh!#DBP?|Q?~Q!#Bu4pO2Q!#Bd,!#@zrQ!#@F&!~q$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!#>r%!s2$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!#=roa!#=r9?eQ!s&&S@@!#56,4Q?:!#56'!#oG$8!'/5%!#=r%s!#=r~!#=rr!$6q>!#=M8!'LdB!|f%<7!#w7'!'73R<!#m;$dQ<9!#<I$!'7#~!'7#~!'7#%!z?BVO2S@A!#<M2BeQ!s&&S@C!z=-5Q?9!z=5q!z=~!z=~!z=XE!z=HD!z=]!#Q]%Q<F!z=~!z=~!z=J@A!&tF-O2S@DeQ!s&&S@E!z2-6Q?8!#L=4:!#L=~!#L=~!#L=~!#L=@!%&<'!{%G>U!#L/%F!#L/j>X!#K|'>X!#K|~!#K|~!#K|Q!&S8,O2S@GeQ!s&&S@H!{I17Q@HQ<p!s8%O2S@I!&Rl5OZS@J!#LJ&J!$=t&0Q?>O3S@KO3S@LeQ@LQ5MQ69!$>0$@MQ@KO2Q1MQ@Mg03PfS@NQ2pg03R3Q>;Q2~!$Dv%=<!t{$2zQ=<!+M^&!$,'$@OQ2~Q=!-JK$!$/<$9v!s/'x!$/N&!/[51!s/+!+]5-1Q6g!&E6<!sp:1!sp12!s836s!sy=!t#@!sp2!s/-6c!suA!$2$2Q2~g03S<O1O5S@PQ:OQ6!4Zl$\!s/63bQ2~Q3\!sh'S@!+%a$?!w&$Q;r!wH$[O2S@R!s?6!'aW'@S!sD6bO2S@T!s?/!sM1!s[8kO2S@U!s?6s!#yJ$!s<&O1S@VO!$4n/S@Wg03TGS@XQ2tQ=>Q><Q2[Q!$6D^X!s1,!$6O%!$6D%Z!$6D:O2S@YQ>yO5O7Q!{p%ZdQ@Zg03UYS@[p,2fxQ2pQ!wb%@QQ@W!tz&>yp+04^!t|]Y!u/4!t|&[!t|;S@\Q:5!$8C$Q2t!+gU%\Q2vg03VjS@]Q:WQ9vO1S@!tg$!}G&Q!}U+@O!s='S!sF-SO1S@_!s7-TO1S@`!s7-UO1S@a!s7-VO1S@b!s7-WO1S@c!s7'X!s@,8KO1S@d!s7's!s@,:<O1S@e!s7'!+[{%!s4&k!sN-?O1S@f!s7-@!#3v-:AO1S@g!s7-BO1S@h!s7'p!s@-DO1S@i!s7'!+\n$s!0?S$:Z!$&,$=<Q:Z!sY-GO1S@j!u57I!tT0J!s4,!vX+o!sF-M!sT0N!s40O!s40P!xn%!#66$!xp3k!s93!s$CS@l!#3l$X9S@m!#P?$:jO1S@nQ!%Kx$!%MS'!%MB'!%M1'!%Lx'!%Lg'!%LV'>:!s/&!%L_'3!4>-$2Q=B!~Q%oO!%NU3!#_8&!sB8R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=88K!s=89!tA9:<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9!wM9:L!s=9M!s=9N!s=9O!s=9P!s=%!%To2!s$cS@p!t9$BQ>D!s/'H!s/'K!s/'NQ2~Q>B!~m,!#B[%>BQ>BO2O1S@q!sI'Q!$b6%|Q=<O2S@rQ2}!s4%Q?6Q:s!uR%!s=05Q:k!s=64!+jR+!sB43!sB>2Q:b!s=61!sY>0Q:[O4Q2~Q@r!#5K0S@sO3O9S@tQ<w!#FA%5MQ2{g03YES@uQ69!&pY$2S@vQ2}Q!s9,Q!s[$O4S@w!#FG%vg03ZTS@!#=i,6H!#=l%!#?n4@\O2S@yQ>yO5S@zQ!&qk&8Q@wO3dQ6Ig03[[S@{Q16f0O1Q1!2ER$1!&iw$6f2O1f1!+{0$!$BB$Qf3!0DN$Qf!0cz%S@!14r%!sI,2f1!sI%!$cw$!sc%6f3O1!sA$!$%a&@}Q@|!sB&4O1!t$$!sB&g03\9!0>i%3f0n20!$hp&12!s-%0i3f2b!&vm$fi3g2b1!s2$g!s+$5S@~Q!uM4@}pB113f!s+$g!s+$5SA0f0Q1<Q2uQ1TQ2tO1SA!'RZ&2t!w>%!uM$!sK%!uO$Q1<QA!ut$d!'C`$32SA2f6!5Gn$f2Q;1Q@MQ@K!s+$!#L$&!$Sq$_!$SqbZQ!#B`2!#BU%\O!$SqGA3f0O3i3h1l!vJ$hSA4f1Q@N!yj7zO7f0O6ON!,+@+1Gg03\]SA5QA3g03]hSA6Q@!vW$7!,%L&3[Q1MQ3\Q3]f0g03_2SA8g03`@Q=>g03aNO2SA9QA7O2O2Q3bO3SA!'k0$!5,S$f1O2SA;!&vD%a!z&&A<!#S;,0!tY%bWSA=!$nW%]QA3Q@tO4!,,y:_!#EJ%]Q2vO5SA>!,,|'!&s,&!uJ$caSA?!uJ&@O2O1g03diSAAQA!x3$]g03f6SAB!sJ&CO!-|O$O!2Ve%pB!,#{$!vT/QA5!xq&`!xqc[!x|4!xq&]!xqJDQ!wq0!w@+!w7+!/JQ%SAE!w72Q!w2+^QAD!w2@!/OC%4!/OC$SAF!w25DQ!v}%QAAQAD!s|&!vk9!,3YXc!tR&a!tR&G!,3\,9w!,1m%SAH!,1p'!,1T$b!,1T^`!,1T$!,1/8_!,1/E^!x9%2SA!3M:B4`O1O!,1/2`O1QA!3M:5AI!s[-!%oE$!,1/5_!tP$!&7v$^!,1/Ee!}`%J!#7a&!y@%O2!s$5SAKO!,15<0!|43b!|4c]!s1,\!|40_!|4JL!|4C!356%SAM!|4<`QAL!|4@!3:$%4!3:$$SAN!|45L!|4/L!s|&!|43!vZ0c!vZc^!ve4!ys-!vZGOQA7f1!vZ51N!#>w$QAJO3SAP!vW<aQAO!vW5!}w-1!v='O!v=/O!sb&!v=1!#3CX!31|%4!31|$SAQQ!#3/3f!#3/^d!#3/>c!#3/Eb!uc$O2SA!31dB4!31d54dO1QA!31d5AR!s[-!#3/;c!tP$!#3/$!31dE4i!#3/$S!#3/FT!#3/?!{M+e!{Mc`!s1,_!{M0b!{MJUQA7f3!{M86!{M$!ur%!4s&%SAV!{V<d!uJ&f!uJca!uU4!uJ&c!uJJW!#4^?f!{{&!4x|$SAX!}G+!'5C&AW!}G/W!sS%!}G3!vN57!~u%SO3SAY!vE<e!vE&g!vEcb!vP4!{|-!vEGZ!#4L5Q!v'+5!v''Z!v'/Z!u9%!v'0!#4JX!35F%4!35F$SA[!#4J4j!#4J^h!#4J>g!#4JEf!ua$O2SA\!#4JB!35-54hO1QA\!#4J5\!s[-!#4J;g!tP$!#4J$!35-E4!35-ISA]!#4G?!{829!~`-!1CD%SA^!{A<h!{A&j!{Ace!s1,d!{A0g!{AJ_!~`@j!z9&h!z9&`!{[+8!{['_!{[/_!sS%!{[1!uo/i!uo&k!uocf!uz4!yd-!uoGa!~26[!uU+9!uU'a!uU/a!u9%!uU-!~0Y!379%4!379$SAb!~05n!~0_l!~0?k!~0Fj!u_$O2SAc!~0C!36y54lO1QAc!~06c!s[-!~0<k!tP$!~0%!36yE5!36yISAd!#?Q@!zb'k!zb&m!zbch!s1,g!zb0j!zbJe!}S@n!y\&l!y\&f!z|+<Q!'Ng-n!u>ci!uI4!u>&k!u>Jg!|S/g!u&%!|S0!};/b!u=+=Q1T!#xq$Ahp!|=+O4SAi!,Ev+!sa>!ux+o!uxcj!v'4!{P-!uxGjQ@^!ux+j!uC&~Q@m!|J$!u}6!xV,5!/b,%4!/b,$SAk!u\+>Q!v7%!s@%!1k{&ef0O1QAiQ@~Q!#cy&9wQAh!#cq%9v!#cq19w!#cq+h!#cq/!#;#&O!sM$!5zS'<!sj$dO3QAhO3Q;1Q1=QAhQ1=!u:;2!u:%50!u:&l!u:+@f0!s?,O4i3i1bpB013if1Q9wf0O6!s{;!1Qg%4!1Qg$SAm!s{+?Q9w!s@,O4g03g?SA!#7RU5!/^U%5!wl%SAo!#7R354!#7R]52!#7R=51!#7RD!&p5$oO2SAp!#7RA5!/^=55!zS$p!#7R5p!s[-!#7R:5!tt$!&m%$5!/^=E5!/^=ISAq!#7R:f@QA!x,N4!x,&2!x,&r!y:+B!#aL+!x>23!x>_1!x>?0!x>:1NfBQ35O2!#<q+o!~7$O2SAsO1SAt!t`&!sU-!5qI/!sC39!sC&!uG$1O1O1SAu!xi21O1QAs!t\&!5q44CQ3<O2Q!5os0CQ3EO2Q!5oX&!yI1s!t>-!yI6Ap!zi%5!t53HO2Q!0_s$Y!s{-!yW/1NfD!#H1+56!y]Kv!y]3!wL$!yX,!yO=!3JP%5!#g^&w!yO+A!#3c$5!yR82f0O3SAx!yUUp!|],!,rQG!w/%8!y}1!sk'4o!xZ&!0zz;5!5yM1!s9%!11H+!/YW351O!zp1A!'iN$Ay!zs,np+04mO2SAzO1SA{O3SA|!s[37O2SA}!zy,SA~!sI39O2SB0!{#,0!{#$B1O3SB!tm%{!s@,QAzO2SB!#5P$;p!&l6&!{v1<O2SB4!{32B!{3$SB5!{6&SB6!{93z!tP-2SB7Q!{<1!t<$QAs!}c%5!tD3HO2SB8!{B$SB9!/H}'52Q3O!+e6$O5!{X=C!{X-!3Mq5SB!-K+7!{X'!za%<y!#AY0!#<g,!{,&0!{,7!#9t&SB;!{0S!se+!#:7%<SB!{6L0O8SB=!{95!sq$n!{9D0!{950!{9%SB>!{<:0O4SB?!x#0@!{?%B@!{?,mp+04lO2SBAO1SBBO3SBC!s[37O2SBD!{?-BE!sI3!{?$F!#MT+o!{?%GO3SBH!{?/4oO1QBAO2SBI!{?,1!{?2A!{?&J!{?$SBK!sA0!{B$L!{B$SBMO2SBN!z%'SB!'g+$yQBA!tY-2SBP!{H61QA!sI$m!{H2A!{H&Q!{H&R!{H,1!{H8SBS!{K3B!{K-4!{K7TO2SBUO2SBVO2SBWO2SBXO2SBYO2SBZO2SB[O2SB\O2SB]O2f0Q<yQB;QB]g03gY!{8'O2SB^!sA$<QB\p+04k!s4$=QB[p+04j!s4$>QBZQ!/,%o8DQ8EQ8!'Wj`!/$9L!%s@95FQ8LQ8NQ8!+8_`!-{`L!tW9O@SB_Q!-zthU!-zt,UO2!|J$x!'TX$B`!-zqBUQ3m!+4O&!sX$aO<!%Za~!%Za~!%ZaJ!%Hi$!'Wl'!%Za;B`!%ZO~!%ZOp!-{B+U!-Ty$1{Q3m!-{?$Bb!xt:!xk$Ba!-{?,!xi~!xi~!xiM=cQ!-{NGBb!xi~!xitSBcO@SBd!-{c0U!-{c'BeO2SBf!//ik8XQ8YQ!//&C!#6AA[!uka!tW$\Q8]Q!/'3C!tWB_!tWaSBgO@SBhQ8a!w$d!#;v%!#7z+!s7+!#8#%!%gy%!#7R$i!/;ZK!~I'!~@~!~@~!~@O!/;^$!#8'Ei!#8'~!#8's!~@%j!~@$VQ!~/%k!z,lV!z,3V!z,15HO2SBl!z,M!/;0'!z,~!z,~!z,S!/;?DBl!z,~!z,vgO@SBm!z,&8`O2SBn!z,dU!z$-U!y{+3m!yv&o!#@5A!yl~!yl~!ylW!#@5$!ylFo!yl~!yl{pQ8SQBe!yl&qp+04oi3j3A!,z{%ji3k3A!%V%%ki3l3A!%VG%li3m3A0!s@%mi3n3A0!s@%ni3o3A0!%;T$oQ<yQB?QB!+%p$!#T:&0!04R950!0,~,SBr!s?0!0-%'SBsO2Q!#Ns$!#>&$!%EX;zQ!/#z&!/#oA!07Z$Ap!'LY&\p+04`!+fX/!-^u$!1tt$s!s+$tQ9=eSBtQ9=fci3p!$DB$213!w@%m!uy-rQBs!u%0!s\%_!sU6!sL5^!sL5O4O4QB?e!t'$CQBXg03hkSBuQ1=Q!#[n$!#yc&52!#ycbm!s1,l!#yc/o!#ycHBvg03iISBwQ@lQ3!0lp$1QBBf<Q35O1SB!/\U$=QBBO2SByO6QBC!#wl&{Q1=!#Z<$f0QAtO3!#w3$!sX&A{O2QAyf0O6SBzi3q1A!v@$q!v8$EQBWQ!v3&D!v3&BvQ!tW&7!tW&!#^^%f<Q37O1SB{!t&&!#^v&2SB|O6QBE!ta&!s>&!tf/!#_I'!tk&B|QA}!tc%}!t^-HQBV!t^'F!t^49!v7'Gf<Q39O1SB~!v7'GO2SC0O6QBH!tT&B!tO0Au!v72B1O2QB0!tR$C1!tR-OQBUQBI!}G$!#`R'BN!}W01!01J651!01J-!}6r@p!08y&Ip!+ph&a!}6HC2Q9=f[!|XB!sL%Z!|X7!u},!|]%KQBM!wk'J!|X03!|Xcn!|c4!#mL,!|XFC3!yB'!/2b$1Q3Df=Q3<!,:Q%=Q3DO2SC4O6QBK!y?&3D!y?/3D!y?+C4QB4f0O!#7l$q!uj'L!uj&!t;,E!t;'Ff=Q3E!t;,FO2SC5O6QBM!t;'F!t;0F!t;,5QB5!t;,O4O4i3r2_H!sF$r!w@$SQBTQB!+s#~!+s#i!%SP/!&Eo9!&%=2UO4!&%D'88f3Q8cO4O4SC6!%>HB!#_%@!'h7&9\O3SC7Q!-z~-SC!%wRC!t'@9aQ6DQC!,t-'C9!su,!'zy85O6SC:!%WeU!,g51yQ8}f!'QM$!'eY$3f2O2SC;O2f!%W,2!%Vy6Vf0!#mN5!1`3%5Jp+05!5Ab$5I!#mZ1]!#~=-!#5Q&M!#mT2!sk+!}w&LO1fLfiO!%Wx,!#D3~!#D3di3s3Hc'!}4$s!#oj$f:f1g03jSSC<f1Q!6nD%!6nz6!6nE&Q3aQ6If0O5O2i3t2Hr!sv$t!x@$0O4!s$=i3u3Hms!t`$u!s+$2i3v4__r!%Yn$v!so$ui3w4Hin!s4%w!-Z=$n211100001012!s/$00!sF$2i3x3Hf!tR%x!sSEy2H!z@$3y!sRC!uF$3!sL'0!sL-124000i3z1!wr$3zi3{5Hacc!uQ%{i3|4Hac!uK%|i3}4Hso!wy$3}i3~3Hf!%\\$~i403Hv!s3$40i415Hpin!sk$41i424Hsc1!s4$2i434Hsc0!s4$3i442L!w7$44!$y#$yQ9!1Om%4RO1O2SC=!,'E,!-m2'!+o8'!+oJ'!+o\'!-kS4!+p:'!-jT,6HQ:mQ:kQ:qO4SC>!s@'!-m<$cQ3X!-m9/!1sI%3AO2SC?O4SC@Q!-j$+CAO3SCBO3SCCO3SCDO3SCEO3SCFO3SCGO3SCHO3SCIQ!-B]1CHQ!,|N1CG!,g10cQCFQ!,ot1CEQ!,gg1CD!,gg2CCQ!,X\1CBQ!,FN-C>QCA!,-l%!,F?%y!,JN&4TO!$1Z&!,F?~!,F?~!s-$!,F/b!/7{$!/[:'CJ!#98'CJ!#8sN!#8j/7|!#8\$K!%Pv$f!&op6!,Em'!#Ks+p!,73'!,Em~!,Ems!,Eb~!,Eb|!+'|M7Q!&Ea3SCLQ!&`x5!+&|c!zN%!+:r+!%rPB!+&q~!+&q'!%Z~9=kQ!,D>0!sdP!#C#9<O6SCMQ=!':Q-!,C|-!%s~d!+&F6i454__p5pB0145!y:ECKQ=sQ=tQ=uQ1Gf=Q<dO2Q1Gf?!&9o$!7I$1Q1U!/_I$SCN!#cQ$CN!,CvJ!#Dr<!+&MGpB1145!'w<0!$4%$!s8%p!$6f$!':&B!#4R7p!,Da4^p+04_O!-,\$!#bJ~!#bJj3O6Q1yQ<hQ<g!,294C>!,DK/!#>Q+!,DK/!#W2%Q3Kf!,m{&3K!y@$!$/U$Kf!-:823K!&&y$3K!,>w+K!-:8%3J!-:813JQ!/^P/!sF%SCO!sj&!s6'P!&'e0!sn+!-:8,CP!z=&P!-:83!sU+G!$;]&c!sU&y!sU$!&'e1!sU+!-9n&COQ!&'e0!sH5PQ3!%-J'!sV$!s:$!/$F'!,ck&;4O2SCQ!|N%!s;+=O2SCR!,Ac%~QCQ!s+$RQ;AQ;~Q;~!,Ac&~O!,AcBf1f!%?+%f1!,A`8!#[w;!#9bE!-;^~!-;^{>T!&'x$!-t,M!-prD!-ovO<R!#80g!-<dG3I!-<d1gQ!-m%'!-nq&!,T<j!-=6~!-=6wc!#_1$!,AG>C?O!,AG?C@O4eQ!,A78Q!,A29CIO3O4SCSeQCSQ!,A,$!,@u'C@!s/'>Q!,?m%CT!,?m5CTO4SCUeQCUQ!,5G'=EQ=[Q!+{\-!+uH-!+j%-!+_u-!+Og7!+KZ~!+KZ~!+KZ&!+_X3!#a6&!#FC'Xf5Q!+^CH!,dpD!,dQD!,d2D!+Ho[7s!#5QAdQ6D!#H7+!+:t1!#48gB!+H\N!'Vi+{f4!+H'&f<!s5$f!1Z5%{f5!+H1H!#4DC!#DV4!#DP&!#Cm$2!+GuFp!$dd&!+Gi6a!0ct&!s+$!$#V~!$#Vf!+=71!+83%Q!+5T%!+3d&!+/y>SQ1c!+1~$CV!+/y$CWO4SCXQ1GQ!+1?%!+0e$PQ!+0k@SQ3NQ1gO3SCYQ6HO4SCZO4SC[!+0k$C\O2SC]O2SC^!+0p/=O2Q!+0]~!+0]~!+0]|EO3SC_!#@d+!&4_C!+0=1!#H%$`!#Z_0Q!+02~!+02q!+%e3>\!#Ir%Q>]!'K3+CV!'K35CW!'K3<CWO3SCa!'K3'Ca!'K34CX!+%=&C^Q!'nn'C]Q!'Yj'C\Q>uQ<yQ!{E$!{4$!ty'3OO2SCbQ1yQ7!#Bn&!sD&!|/%2SCcQ!3%U%3kdSCd!tw+1TQ3OO1SCe!#@X$6HO3SCf!'Zf~!'Zf~!'ZfG!|0-!sH:!+3[,!&pF]!|i+!+:H$NO2SCgO3SC!0Bo'C!0IVA@9Q!'U|/7!#<YI!#IS&>W!-sG&f1!09~/!{H&1Uf2!+;G$Cj!to$!#X;%dQCj!&kS$!#IT7!#;|&!+55,fZp+04^!#ec~!#ecryQCcQCf!$@G~!$@G~!$@GJCgQ7aQ;Y!$@GBCc!$@G~!$@Gpg03l!#4r+!#}h$!#=e~!#=e~!#=eLCi!~[CSCk!#=05!#4$$lO2SCm!}z/SCnQ!+FB~!+FB~!+FB~!+FB~!+FBeCh!#C3%o!#8k/SCp!#8jHSCq!tx&!+FC'Cl!#CE%r!+CG$Cs!#8:4SCtQ!+F;~!+F;pQ5Fg03n9SCu!$Y9+XO2Q?A!$R1+CuQ2ZQ1yg03nS!$Y'7!/`&'Q?BO4Q1!3>3&3OQ!3=v,1dQ3O!'^M$Cv!$2t%2nf1g03o5SCw!s[-QQ1<f1O2SCxO2SCyQ1{QCxQCvO2SCz!#=5$!s<+!s~%!w`%{O!t,$|Q;@QCyQCz!sM4!#f;,cO1SC}O2SC~O2Q;BQCyO1!-%N@CxQC!0}{&CxO2QCvQC~!/e581d!/e5D!sJ$Q!/e571d!/e593OQ3O!#lg&OO2SD0Q;2QC}Q;GOBSD1O<O6f0O4QC|!#\N~!#\Nq!v`6!#{[4!s+$=hf2Q=oO4!-JD%!#8kC!#EsUCh!$'O/!$_2AlQ6DQCo!#EW'SD2!#\VY>k!,<n^>l!,<n^;\!,<nH!&Y`CCJ!vNG!&Y$,SD3!#}#{!yv>!#I[%dQ>V!#>=$D4f!#^X%2Q1dQD4!#3]$D5O2O2SD6!#}<+!/ZO'<f!0]1${f7Q1dQ<f!0;D&!#_<c!#|r5!+7KD!#69$NO2p!'bf&!#|F$Ip!08c&]!1D+0!s+$!$BY~!$BYd463Hx!$=V$6!$8r%!3Om%O8O!+uW1!#W8%!x<%!+ES+>\!#Ng-Q1GQ!#UB&Q!#U=0D7O1g03o\Q1UQ1g!#OU$1!#UI%O!'|<$!#Wg/CYO4!#X74Z!#X7=ZO3SD8!#X7'D8!#X75[e!-&e/Q!'|>3>wQCW!s/&!'|38!sJ%ZQ!'|4+O3SD9O4SD:eQD:!&_C,!'xN&!'x&'!'wc'!'w?'!'vx'!'vYAN!'vY&D;!sN?1c!sN+<Q?7O3SD=O3SD>O3SD?O3SD@O3SDAO3SDBO3SDCQ!'fQ1DBQ!'791DAQ!'-g1D@Q!&xi1D?Q!&qd1D>Q!&jj-D;QD=!&jj3!#MR$!&jj~!&jj~!&jj~!&jj<!#Z^'!#<WAo!&j\jCl!$,4%r!&jT~!&jT~!&jTMN!#|E'O2SDDeQ!s&'!{0,<Q?7!&rt4=!{0~!{0~!{0~!{0E_!{0H!#Q-%_!#Q-$DE!{>l`!#bN+`Q!&rt~!&rt~!&rtP!$+e,O2SDFeQ!s&'!&rT4Q!&rO7DCO3SDGO3SDHeQDHQ5MQ@MQDGO!&rG%!&L52!&nH:6HQ!&nH0DIQ2!&mB,!&n=/!&m^1!&mzK!&mo6C?O2Q!&mb3DJ!&Tm/@YQD9O5O7Q!ub%KdQDKQ!&l<3DIQDJ!sY&D9p+04^Q!&k$;Q!&j{%xO1SDLQ!&f+'!&j{?!&js'!&jk'!&jc'!&j['!&jS4!&jK+!&i1&!&jCB!&j;'C?!s8'!&j-&!&i~4!&iv+;Q:E!ss,!&ik&!&ic+;Q:HO1Q!&hBUDMQ2zQ@mg040<!#|]%!0Gk-Q!%rF'SDNQ@nQ!&^F'CV!s/&!&^F8!sJ%YQ!&^O'SDO!tD'Q@qQD!wJ$!&\K-D!yK$4Q!&\7%DPQCT!|%&5MQ!&[z3!sF$O4SDQ!{z&vQ!&[u1!yM%!z-0y!z-$SDR!$\|'8QDQ!&[j$Q!&X$5DGQ!&V36!t$%DR!&V36QA5QA3QA6QDPO1SDS!&V%7QA8QA9QDSO!&Um'DTQ!&UM3Q!&UH0DP!%yf2!&U-6QA?!tJ&U!%w\'!&T|$QAB!s@&V!&TwIADQ!u80DTQ!&S1B!ts5!&Ro7!tk-!&Ro%!tc:!&,|M!&RU0y!&RU&DWO4Q!&NSJAL!uh5!&LeA!uh5!&LK7!uh-!&LK%!uh4!tR'OQDS!&Jt,DTQ!&J`B!tR5!&J`7!tR-!&J`%!tR2!w4OQQ!vx%!&FDCAUQDS!&Dm,DTQ!&DP?AW!uF6!&B_7!uF-!&B_%!uF3!t@,!&BK>AZ!t@6!&@t7!t@-!&@t%!t@0!v^O[!v^&!&<[CDTQ!&<>?A_!u46!&:M7!u4-!&:M%!u41!&:M0Aa!s~6!&8v7!s~-!&8v%!s~-!v2Ob!v2&!&4]KAe!tr6!&2l4Ag!tr/!&1=%!tr0!tT1!sf'!&1=$xO1SDXg041HSDYp+04mQCeg042P!$xx%2SDZ!ss+SD[!&1ZJAjQDL!tf+!&0'%DN!tf:!&/d-DXQ!tY%nQCeQ!tL-!y?%!&/o$D[!&/o/yQDX!&/o&xO!&/o1y!&/o'DX!&/o=x!&/o,x!&/o$DX!&/o'DXQ!&/o1!&/U0!u&%50!u&'SD\!u,+!&/^&y!&/^3!&/D0y!uo&o!uo2Q!&/JLAo!y~&!&'1_!&&o0y!&&o+!%}Q4QD\!%}O;!%}50!uT&51!vA,]!s~'1GQ!%}4VQD]!%3?$!%tzGQD]!%}02!sg%!%}-AQD]!%tq0QD]!%}&;QD]!uF&|!s+$~Q1GQ!%{e$!%{S&!u~&2!u~,^O1Q!%{+0!%zr3QD^!%zp0!%zX&QD^!%zV8!%z#@QD]Q!%y}?yQ!{$+Q!%y{/!ut$SD_!wuSQD]QD\!w5%<SD`!wyI\O8SDa!w|3!sm$!%yq@QD\!w|3\!%ym%Db!x#8\O4SDc!vz$C!s+$E!s+$H!s+$!%x>%QD]O1Q!%wY,Dd!sE$!%wG2QD]!%wE+SDe!sK$!%w0%QD]!wx-SDfO2SDg!sx,hQBTO2SDiO2SDjO2SDkO2SDlO2SDmO2SDnO2SDoO2SDpO2SDq!%v]&D_QDqg043M!%~o/Q3OQDZQB^!#\A~!#\AiCkQCn!,Pw&qO!-yT~!-yTm2NSDrQ;1Q5KQ3XQ5!95|&3O!0cx'SDs!+nk%0135SDt!wS~!wSlqQCt!,O,/55O!+v~~!+v~p1yQCv!$23$DueQ2[Q1@QDZO2SDvg044a!#@q+wO6SDxg0467Q1XQ1WQ30!x+%QDvO1SDy!$<R~!$<R~!$<R'!#dT@z!#m31!$R_B1yQ>VQD4O2!#cp$!}i&!'`1~!'`1pSDz!}[$X!$0|%{eQD{e!}z3DsQ8B!}k'!xq~!xq~!xqK!$<A%>!xqOD5!$'-%!2G='!xy~!xy|!#3/&BO2SD|eQ!s&$vQDwO6O7O9Q<yQD`QDpg047Kp!%hAUp,2HAp!&<00!#='$!#OQ$!zI%4d!zI$!zB6!vn%!zD~!zD~!zDX!/mJNyQD5!/^e$!z;~!z;~!z;$!xP&!z6,C!z4$aQDog048h!z4`0!z&,jQDrQCbeQD!0'y$!$Bz%!%Ps&0!#@C%Dy!#JI$Q6TQ5KQDv!zI$!sS'2O2SD}!$6N$Ds!#Jq&35f0Q3X!u5$!sR,1!t#%1Q!$DK$Q!$D?$!sd'CvO2SD!-82%!s;+!$Cu$E0Q;@QD}QD~!sA,!$CY%D}!$CYAf2!4cn$!2eP$!$CV%!$Az,E0!%?'~!%?'w!$;39!%?139P!%?16!$BQ7!$x,04Q?n!0}T-V!+]\-!+]+=9Z!sO1!$CAD!$A~[!$?f@!-XK,26!,QR'!-Wb_g!-Wb^!$dVE?t!tt'!-Wq];\QCM!sd\8u!%A\:=O6!$DfO!0]c9D3!t/;>O6O!1|,f!+7V<B!$|F,B0145i474__p6!s4$!|qLD!#5$&!$R~%f6!+Td$!s<&7_Q<Y!+S=$Q!+Si$!8ws%@0!-F5$!s0$!0N?%7~f7!1yV%!sy%U!1{B$SE1!2bu${!+T<$E1f8!#7+$f!-~L-!s+G!$EZG!+9=0!s+$!%CT/!s+$7f!0{f&1yp,1SfO!tp%OQ2!1{m+!u=$!5Wf&!sH-@!sH2B!sH4C!sH2E!sH4H!sH2J!sH4N!sH2Q!sH4V!sH2!6e#'!sI,`!sI$9kO!#^h/!2eg/!-]:DfO!$Hm1Wp!-]3'p+04ep+055!$Hw%D!{>$!#@/~!#@/ipB2!2ew&Og04:GSE2Q!1X-1!1}i%4!s>2p,1SQ28!s>4!6@N1!sC3B!sC?!5|l/!sC3!wS&!5o}$!sC3!x'+U!sC6!5^L-!1ZF$!s$1f1O2eQE2Q6M!s1$pB012Oi482x0pB0148OBQ<yQDbQDn!%vs&dQBf!&$S&jQBkQBmQBnQBpQBqg04;Up+056p+054!#C%+oQDz!#Q=5!-5&%[O2SE3!#J&~!#J&~!#J&W!$yA06!1$2$!#Q[V!sa$!#Q[~!#Q[~!#Q[%E3!#JD-!%Cj$!s~$3!s~$3!s~$!%}m%!s~$!&0J$DcQDmQ!&$l&QD\!&3C6!s=$!&3A+E4!s=-!&3?+E5!&3?1BtQ9=g04==SE!{3$3Q1gQ77!{9%fc!$wi`!-&N%!$wiC!$U~%g!,3]+!tFb!%K|$Y!+?w'!2cA+2Q63O1O1SE7O2SE8!tiGdQ1g!$Cl$E7!tq-!}L/!}F-!#?u8!,%i>!0$W?!2N[C!#DJ:!1}i_!#Ts+!#EP:q!s@<!2CN;7i!#FF>lO7!s$,!$y2MpB!,r<[!%Wl$Wf!&{b&!%vE%Q1Gf4Q1GQ>dQ1Gf!|s$9p!1vB0Q!$z10!#C99!$aa29;Q2:!2~`-!#Uf%!#?_%5O!uV%;i49!1tj$!$_J$9i4:!s6%!%v@$:i4;!s6%2!s6$;i4<!s6%3!s6$<SE9!#9}+Dt!zi;!#8_-!vA0!$~,U!xG:9!s@;<4!z]YdQ!1$C-QC:!yG3!$yDI!y5=Gf1!%3D%G!/=D%r!2Ga$!xf%!$yY5!xT3<Q20Q98!xC%7!-4^-!1BJ$4:!w}%!ws%!sD$v!s+$wQDueSE:!#8s&SE;!#?5/!1~%$Ds!2DJ$E<!s7%!#zS$3OO2SE=!sJ,7!1F2%1dQ7!1GH$!sJ&>O!$#2'35!x`E!2M$:9!2-EW!x/%!%8Y+E?!smX!#?F$!+n]I!+nO$!tB+!yH&!%9EL8{f1!vv%f0QD4O2SE@!w-'!#jd'gO2SEA!w9+E!%DH$!sU$!w6'!%97/1yQC{!x7$!#aw%SEB!y?%!t%&Cv!xU&CQ8{Q!xH+Cv!xH%!x5'!#?8+!yf$!&HJ4E4QE5!#>44Q!#>/&78Q3J!#>/%_!#>/f>r!#>/H78!#>/p>r!#>/'!#=oJ78!#=o5E9Q!}-5!|{%!|n09!|n,9!|n/D!|n~Q6@Q!|A`!#Ha'>rO3SEE!|OH!s[%EE!v~+!|Ze!|P578O2SEF!|P,F!|P?Q!|</!|169O2Q!wP'!|1A!|$=3IQ3@!|$&^!|$hT!zUC5x!{xpT!{xT3I!{x^!-`R+7:!{x/G!{x~!{xd!+[iI!+[[$!{_w3IO2SEH!{_,H!{__:O2Q!w7'!{_@O4O4QDc!&Y9&DlQ!&Y41!&TG$DM!&WX-QBxQ!&WF&Bz!so$!&Vh&Dk!&Vh8DM!&Vh3QB{Q!&VQ&!&Uv1Dj!&Uv8DM!&Uv-QB~Q!&Ud&!&U3-DdQDiQBI!%Ak~!%Ako!#P+%!{r2!&M%D!&KO-!sH:!%wG+!&KVf{f0Q8}!zb%C;f1!&KMP!$Fw'M!$Fw&!';>1]!'Ka6]!'Ka1!&K:~!&K:~!&K:'pB013s!zg$h!&UA%<yQDeQDg!#[#,]!&\k3!s:$!&\i8C2!#:P+4Q1cQ3K!#:P%[!#:Pf!,xMH!2d4$!#:Xn6E!#:XS!2,+%!#:XX=!#:X+=!#:X-I!#:X~!#:Xb!${MI!${?$!#:Xv1cO2SEJ!#:X+J!#:X^=O2Q!w7'!#C9L!{g2pQ7?!{g&Z!{gg<A!{gJp!{gq<A!{gUp!{g^>!{g,>!{g/KO!#L;~!#L;j<AO3SEL!#L;NL!#L;~!-UE$EM!|$,M!|$_>O2Q!wP'!#CZAQDe!#CX$RQDf!#B%&QQ!&iH-DMQ3H!#B%%3Lf=Q3H!&iH+LO2SENO6QBR!&iH&L!&iH/L!&iH'ENQB8!&j]-!}L3g04>!%Bj%!#u|$!$XH&QD0!zW$:O9!u:7!$df%r!&_|+Q!&_wB!:Os4!:OY&O!&`51!t%$!&`/E!t[$!&`$%!s+$!&_x%!s+$w!&^oF!&_iD!s+$!&_cc!tl$!#HZ${!s+$|!s+$!#G~$~pB2!3fO%!3fC$!3f7$43i4=2GepB014=f0O1n200213i!t'%2!t4$!s'$i4>2b!sg%!&8|$!:BFUp!/5-$up!/>u$!4,q6RQ9!53c5!+%r$T!+%r^R!+%r>Q!'qF?9!53cB4R!'q7+9~!'q$/C!%^r$!'jN/<Up+04P!+4CEWf!2Wyaei4?4HD9!}S$4?i4@4SAP!x5%!&>#$!|}&i4A3HB!y1%Ai4B3HB!sL%B!xUYO!xU&M!xU9L!'_f%Jp+04IO2SEO!43H:N!xdV!43H'L!43H>K!xd@EO!xdCL!+/I5LO1QEO!'vu4EO!s[-2!y&5!v,%K!v2$!+/I$J!y6FQ!y6fC3F24!~_$Ci4D2F8!s2$D!#4=>2132i4E3F1!$<4$Ei4F3F4!s`%F!&n0C4G3F4!$0B$G!t5EH3X!tn&Hi4I2X!t4%I!s_EJ3X!tn&Ji4K3X!tn&K!tnEL3X!tn&L!t5EM3_H!t$%Mi4N4Q13!tC%N!sa+0!t6;O3_H7!sS$O!#7~6!sS1P3_H!t$%P!sSEQ3_H!&\T$Q!ueER3_H!w$%R!sSES3_H3!sS$S!tUET3_H!z&$4T!sSEU3_H1!sS$U!tUEV3_H!wi%V!t$C!s+$r!x7C!sr%i4W4HSPL!s4$W!t$+0!t$G!sL7!y9%X3C!,kg$4Xi4Y3C!#<w%Y!s+%i4Z3MZm!s3$Zi4[2T!#7T$[!vW%i4\2A!xg%\!t_Ci4]2A!xf%]!u3G!w0,!sL@!w%R!xQ=^2A!xP%^!sRE_2A!xO%_!sR?!x%+Ti4`3SST!s3$`!t,Ea3SPB!sS$a!uTG!vH-1!vH~!vH+b3SSS!sy$b!sSEc3RTC!sS$c!vJHSi4d2MP!s2$d!t,Ee2M!tY%e!uzHT!vn~!vn\f3Hsc!sy$f!sS'!#7y<g2H!vm%gi4h3HGR!s3$hi4i2MF!s2$i!t@Ej3HAG!sS$j!sSEk3HRD!sS$k!sSEl3HR!tn%l!sSC!sF+!~=?R!sLHS!sLHT!sLH!xk~!xk1!x>%m3HS!#:R$mi4n3HRZ!s3$n!tzCi4o2H!#3'$o!yL+!#84;p4Wlb!'-%$pi4q3HHI!s3$qi4r3Hfl!s3$ri4s3HFK!s3$si4t3HKF!s3$ti4u3HIN!t=$ui4v4HOU!#4}$v!twEw5Hstrm!sU$w!yYEx3H!#5T%x!sSEy3HH!z[%y!sSEz3HPV!sS$z!sSE{2HW!sR${!sRE|2H!#44$|!sRE}3Hsp!sS$}!y4E~2Hl!sR$~i502HcpB0150i513Hpb!s3$1i523Hp!t,$52i533P27!s3$3i543P18!s3$4i553P26!s3$5i562P!s?%6i573P21!s3$7i582P!zz$58i593HX!s?%9i5:3HX!t4%:i5;4HFR!zu$5;i5<3HAF!s3$<i5=3HDI!s3$=i5>1!u%%>i5?3lft!s3$?i5@5regs!su%@i5A1Y!s1$ApB0134i5B2m!tG%Bi5C4regs!s4$Co").
Qed.

End Walk.
End FXG.
