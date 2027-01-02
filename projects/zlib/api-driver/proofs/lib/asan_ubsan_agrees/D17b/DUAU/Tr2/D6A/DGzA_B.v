(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 9104c8b61b65d970a662533ade17595a *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;          ): the extra field's copy into pending_buf:
   [call_mcxA] __asan_memcpy(pending_buf + pending, extra + gzindex, n) from deflate()'s frame against the model's
   copy_extra (D6U/Defl6x_3.call_mcx on the ASan kit), with DI's pending_buf block store [DI_pb_updD], the extra
   field's cells in a stage memory [ext_cellsD] and asan_win across a growth [aswin_growD]; [call_mcx0A] the empty
   field's copy of size 0 (on DeflApiF6a r1's gzx_apartA,          's        FIT) and [call_mcxE] the two as one.
   On DGzA_1's kit and the EXTRA head (                     ). NEW. *)
(* BOTH image (ASan + UBSan; subagent C of           ,           ): the same lemmas on the both layer (deflate()'s
   frame 256; the both callee contracts) *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkStmtF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DGzA_B () := KReplay.lz_vm "#%2UC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV>4list!sF/!vv4Z!sd>3nat00C<!u9Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF6aC8!t%Z5Hoare6ret_ok!w<25Logic2eq00C!yJk8GzHeader9gzh_extraK!zpC1C56Stdlib6ZArith6BinInt1Z2lt!}V>Z!s`>4land!uLu=!uL+_len!tj@2!uL>eC!}Zx:ds_gzindex!tK<3add!sC<6of_nat!tl}pending!tl=mul!tLy>ds_lit_bufsize!|_\8PropExec4getrK!#7WC1K!}'74True01C!se@4BvWfC9!twZ2E1:SymEx2Expr2zw!w;=sub!t5_8DSLayout=p!xO'_bufC>!#5ek6DGzA_B3FXG4Walk:ext_cellsD!#5&73and00!uJ_6MemRel5!t3$!#8#m6Segs6a8s6a_segsK!#;O?2!sEA1!|9l9!|9&Gz7buf_get!yD=pow!#9?9x00I!w:[4LibA5ExecF7mstepsF00!}\fmkst!x-u7s6a_rom!wGv:copy!#9Z$!{#f9!s7$_outK!#C7@2!#CW<prod00K!sFA1!#B:nCallee6a6AM_STK!u1B1!u1=bool!~ga9!#6B$Tac6reg_in!u^w=!sS$mem_clobK!uEA2!#E>rApiF6a:gzx_apartAC4!~Z&5Lists4List2In!tFy;gzx_rcellsA!{Wf<disj_franges!u$y<!u$$egionsAC!#9v7not!#ESt8gzh_name!#M5rPremA8nul_lenA!u/u;gzh_comment!#918or00!#9h24Znat5Nat2Z9is_nonneg!zY+9micromega9SatDivModCZ_div!sP&!sW'!#@gf6p_strm!#;Z<div!sC<>pow_po!u8'I!#D><0!sj<:pow!sf+!ux4:ZM!s1';!s_%!u_$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#7i<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!#Ck<!ur%1!#SGC2!utF7!t~I1!wn<8B!sq&C!z?@CZ!sT$Checker_sound!#Lq72eq!uQ>!#;1$1!t:A=!t:0C!{5<4f!yx5!tS%5False!#\_tPremA7gzx_shA!t'x:aslice_ok!#;|\!#HB,3rngC;!tvh7ShadowA3shz!#9B[!sy,6DAUImg5psegs!#B[v8!sS$w!#C`o9!t'%F6a<win_shad_rng!#c^w<!#?q$_facts!#;5g8p_window!#Z%x9ds_w_size!#=3jprev!srkhead!uny<ds_hash!uqeZ!t}'zp_outC!#8o;length!#`^ycs_out_rev!t/y7ds!#BU$!wTycs_avail!v`$!wTg5zp_in!t|l6ZIface7arr_len!u|y8cs_input!#n{x!#4J%s_amem!#9Vj!w4%A8amem_rn!#IY\3D6S3DS68ds6_SIZE!xuh8zsl!st%!#8<v5dsh_K!wty6dka_fr!t'~hi!xsr:HIGHMEM_LO!xu`@DeflSlow6_1_free6wf_lbs!x2x6dsh_w!#lI_7BitsLib2BR!tqx2Fd!s~yRZ!#?;}!#@C}7ds!#?M$!t+|!#?_o!#93-ge!#:~h;zsl_scalars!swh9zsl!#9ts!vv$BlkApi6a:zsl_outA!$&|o!~$-RZmisc!t&x3CST!v6{5rod!v1z3GDo!#fFe6mappe!{wt3ar!#:~n8RtCellsA9r!#z/%A!#SLq4shz0!szj6StackA8stk_!s}$!v#i5AUB218Ck6aStmt<ck_tabs!t1o!#?214rwin!#k@75proj!#p0n8DKBase6a8IMG6A_LO!$';@;bv_unsigned!tU~HI!#@}\Lib3Mem7mem_inv!~dx8dsh_roml!t+y!~{%_i!#a&5;ZifyClasses;rew_iff_rev!yE3Peano2lt!siB5mkrel!#nZ=6inj_lt!#k1?1!#TP;3fs!#Tm,!#vn$7ListDef3nth!#FSd!#8A%_free3ZRF!tY=snd!}evF6a8dkf_ope!#_Hn7DGzA_R09disj_linD!~n87and_i!uOp4DS6a9ds6a!#OLn5AsanW5ABase7al_fake!t%p;AFake_iface6FAKESZ!#:Iq9s!s-$_ofK!#x3:!{o>app!wkn6FrameA8fak!$-|%!#m_>!#v4/2!#p8C5Psatz06!sOK2!tLN1!#3O?3!#rHE5!#rHH!sqG3!#tlD3!$D;<eq_dec!#q-16Specif7sum!$0k$!yB<!wNL5!sOK7!uEE5!#3L76or!#3Kq!#:j,apart_ij!#G[^:FillWinMem5!sv$!#9-p:zr!$-o&!$Bt};aswin_growD!~ioDKitDA6shz_mD!zm=modulo!#5ji9!#5j$WrA3shw!|yF6!zZE7!#Gsx8shz0_sub!tPE4!zbj6fbytes!|z88eq_ind_r!t:j=!t:%_!#oq%!s{i9cells_rdn!$E9d3rdn!#5[73an!$ANl2Zd7A_dkitF7shz_sub!#>=q!y^&hz!#3%}!$@w$win_subD!{vy!t2,rwin!yG\!$KW-rng!w7$!#H+xwsr!}u$!$i,@3Sem7reg_get!#VNp7stk_out!{q\7CatExec6w!}a$!$fy=N00!#T,@5bv_eq!#\ne@!s7$_out_!td%!szf>!sz,refl!ttgsub!$F'&_her!$Can8!~6%E1:!~7$!sM$!}$yBnogap!$J[$_!#Jc$!v:f:in!$I>'!$4HqSHB!v$y?!|Y&_tighten!#WC'!#@<%:!s,%_dec;Z_lt_le_dec!#F38!#<7$!vhf=!{h%_insid!$hJy?set!$a4/!#opvup!$1Qy>!$hj+!u3p!$Zu+8buf_take!#[t;seq!#F[<to_na!$_{=max!#Y68iff_sym!#^?=7inj_iff!#_/Dapp!sK68ZifyInst@!$mT$_!tz%_!uE>8max_spec!#O`J4!#FZ=3Pol!$|s>1Z03!$Wx6:!#E$$_seq!wZ<map!sa?map!$i\~DI_pb_updD!#Bq~n!u?%_seq0D!y>>2i!}3m7ZChkAdl4bn!#IJk:!#JG%nth!{1B7!#g}%!#Q[t<AF!#?U%_ZD!$Le9x!$dZo!#9s,:DI!sM%!%#qz8AF!sM%!#O_8!#ko$fl!wDB9and_morp!wmC6mkapp2!sLB3inj!#4D>7Inj_Z_Z!#4;;7add_0_r".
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

(* the record is the stream's: gzhead = G at deflate()'s entry *)
Hypothesis HGd : ds_gzhead ds = G.

(* BOTH image: this text walks no code of deflate() (its lemmas are callee calls from deflate()'s frame), so the
   kit's stop list holds the callees of the both EXTRA code only (__asan_memcpy, crc32_z, flush_pending); the
   inner stops are listed by the texts that walk to them (as ruled for DGzA_9) *)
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
    its temporaries at SP + 8 .. 48, NAME .. HCRC at SP + 40 / SP + 48: all below SPLD's first cell (SP + 56), so
    the window is [SP, SP + 56): the saved registers (SP + 152 .. 248) and the spill cells (SP + 56 .. 144) stay
    (the form ruled for DGzA_9,                     ) *)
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
(** * asan_win across a growth of the mapped bytes (its shadow words are writability facts) *)
Lemma aswin_growD : forall (m m' : word -> option byte) P n,
  asan_win m P n -> (forall x, m x <> None -> m' x <> None) -> asan_win m' P n.
Proof using.
  intros m m' P n (Ha & Hn & RLO & RHI & H1 & H2 & H3 & H4 & H5) Gr.
  split; [exact Ha|]. split; [exact Hn|]. exists RLO, RHI. do 4 (split; [assumption|]).
  unfold ShadowWrA.shw, Mem.wr_at in *. destruct H5 as (Wh0 & Wh1 & Wh). split; [exact Wh0|]. split; [exact Wh1|].
  intros i Hi. exact (ShadowKitA.wmono_grow s6a_segs m m' Gr _ (Wh i Hi)).
Qed.

Lemma asan_win_subD : forall m P n P' n', asan_win m P n -> P <= P' -> 0 <= n' -> P' + n' <= P + n -> asan_win m P' n'.
Proof using .
  intros m P n P' n' (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) L1 L2 L3.
  clear - AR NB A1 A2 A3 A4 SW L1 L2 L3.
  split; [unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI.
  split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia | exact SW].
Qed.

(** * A block of bytes stored into pending_buf at [i] (D6U/Defl6x_3.DI_pb_upd on the ASan kit) *)
Lemma DI_pb_updD : forall m1 m X i (vs : list Z) (bs : list byte),
  DI m1 m X -> length bs = length vs -> (forall j, (j < length vs)%nat -> ZChkAdl.bnth bs j = nth j vs 0) ->
  0 <= i -> i + Z.of_nat (length vs) <= ds_lit_bufsize ds * 4 ->
  DI m1 (wbytes m (zw (p_pending_buf p + i)) bs) (set_pending_buf X (arr_upd (ds_pending_buf X) i vs)).
Proof using G HH.
  intros m1 m X i vs bs (HB & HR & HS3) Hlen Hnth Hi0 Hin.
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HSr & HPBr & Hdisj & HF40 & HF5936 & HF5940 & HFPB).
  split.
  2: { split; [eapply (RZ_st_PB _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite Hlen; lia]
             | exact HS3]. }
  pose proof HB as (A & B & Cc & D & Ee & Gg & H1 & I1 & J1). unfold BitsLib.BR. unfold dsl_SIZE in *.
  split.
  { apply (proj2 (scalars_set_pending_buf _ _ _ _ _ _ _ _ _)).
    apply dsl_scalars_frame; rewrite ?Hlen; unfold dsl_SIZE; try lia. exact A. }
  split.
  { change (dsl_arrays s6a_segs ?M S (set_pending_buf X ?x)) with (dsl_arrays s6a_segs M S X).
    apply arrays_write_other; rewrite ?Hlen; unfold dsl_SIZE; try lia. exact B. }
  split; [unfold tree_lens in *; cbn; exact Cc|].
  split.
  { change (ds_pending_buf (set_pending_buf X ?x)) with x.
    pose proof (cells_wbytes_bytes s6a_segs m (p_pending_buf p) (ds_lit_bufsize ds * 4) (arr_get (ds_pending_buf X))
                  i bs D ltac:(lia) ltac:(rewrite Hlen; lia) ltac:(lia) ltac:(lia)) as Hc.
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros j Hj. cbn beta.
    rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Ee, Hlen. unfold zlength.
    destruct (Z.leb_spec i j), (Z.ltb_spec j (i + Z.of_nat (length vs))), (Z.leb_spec 0 j),
      (Z.ltb_spec j (ds_lit_bufsize ds * 4));
      cbn [andb]; try reflexivity; try lia.
    apply Hnth. lia. }
  split; [change (ds_pending_buf (set_pending_buf X ?x)) with x; rewrite arr_len_upd; exact Ee|].
  split; [apply agree_out_wbytes; rewrite ?Hlen; try lia; [exact Gg|]; intros x Hx; apply HFPB; lia|].
  split; [apply mapped_wbytes; exact H1|]. split; [apply mapped_wbytes; exact I1|].
  intros x Hx. apply wbytes_grows. exact (J1 x Hx).
Qed.

(** * The extra field's bytes, in a stage memory *)
Lemma ext_cellsD : forall m1 m X l, DI m1 m X -> gzh_extra gzh = Some l ->
  cells s6a_segs m E 1 1 (Z.land (gzh_extra_len gzh) 65535) (buf_get l)
  /\ (forall i, 0 <= i < Z.land (gzh_extra_len gzh) 65535 -> 0 <= buf_get l i < 256)
  /\ 0 < E /\ E + Z.land (gzh_extra_len gzh) 65535 < 2 ^ 64.
Proof using HGA HGX.
  intros m1 m X l HDI EX.
  pose proof HGX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (E0 & E1 & Cs & Bs).
  pose proof HGA as (_ & AE & _). specialize (AE ltac:(lia)).
  assert (AEz : disj_franges (ZRF K S sp p zp ds) E (Z.land (gzh_extra_len gzh) 65535)) by (eapply disj_zrf_of_gzxD; exact AE).
  split; [| split; [exact Bs | lia]].
  intros i Hi. pose proof (Cs i Hi) as Ci.
  apply (cell_mD ROM mem S p zp ds sp K m1 m X) in Ci;
    [exact Ci | exact HDI | intros x Hx Hz; apply (AEz x); [cbn in Hx; lia | exact Hz] | lia | cbn; lia].
Qed.

Lemma nth_map_seq0D : forall (f : nat -> Z) k j d, (j < k)%nat -> nth j (map f (seq 0 k)) d = f j.
Proof using.
  intros f k j d Hj. rewrite (nth_indep _ d (f O)) by (rewrite length_map, length_seq; exact Hj).
  rewrite map_nth, seq_nth by exact Hj. reflexivity.
Qed.

(** * __asan_memcpy(pending_buf + pending, extra + gzindex, n) from deflate()'s frame: the model's copy_extra (a
    positive extra length: every copy but the empty field's final one) *)
Lemma call_mcxA : forall regs m1 m X l (n : nat) (ra' : word),
  DI m1 m X -> AF m -> ret_ok ra' -> gzh_extra gzh = Some l -> 0 < Z.land (gzh_extra_len gzh) 65535 ->
  0 <= ds_gzindex X -> ds_gzindex X + Z.of_nat n <= Z.land (gzh_extra_len gzh) 65535 ->
  0 <= ds_pending X -> ds_pending X + Z.of_nat n <= ds_lit_bufsize ds * 4 ->
  getr regs 1 = ra' -> getr regs 2 = zw SP ->
  getr regs 10 = zw (p_pending_buf p + ds_pending X) -> getr regs 11 = zw (E + ds_gzindex X) ->
  getr regs 12 = zw (Z.of_nat n) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI m1 m' (copy_extra gzh X (Z.of_nat n)) /\ AF m'
    /\ agree_out [(SP - AM_STK, AM_STK); (p_pending_buf p + ds_pending X, Z.of_nat n)] m m'
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r).
Proof using AMEMCPY HF HGA HGS HGX HH HKW.
  ltac2:(KReplay.run1z (kr_t_DGzA_B ()) [] "#<pyp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&8!sP%?O1S1@pB1000S1AQ1Ag003ng005TS1Bg0064S1CO1g006RS1D!sq%71S1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg008IS1Ff5f4f3O<g009gS1G!sY>Q1Ff5O8S1Hg00;Bf2!tN$<HS1IQ1>Q1BQ1C!u6%Jg00<bS1Kp,3gzh!sN$>>S1L!sK'f5O2O3g00>`S1Mg00?<S1Ng00?Zg00@8!s^-AXS1OQ11!s%O!wH&PO1S1QO1S1RO1S1SO1!s$5S1TO1O2S1UO2S1Vg00B6S1WQ!t\$BRS1Xf8O1O2Q1Wg00D3S1YQ1Xf9!tj$DPS1Zf7!sF%U!sK$!s_%E0S1[f:!s_&Q1YQ1[f;O1Q1Zf9O1O2g00FQS1\g00FnS1]!w0$O1Q1OQ!yO%^O2S1_O2Q1I!xK%HSS1`f?g00IZS1aQ15!sS$3!tW$J=S1bg00JYS1c!sA-O2dO3O2f9O3!so%Q1`f@Q!se,!zm,dQ1bQ!sc&d!s^$S1e!tw$K<S1fg00LFS1g!x|$!sa'2Q1:!sd%hO1S1iO2S1jO1S1k!t>/A!t>1!|R$lO1S1m!tA-m!tA&nO2Q1fQ1Yg00LcS1op,1pO1Q1[f>O1O2O1!t%/B!t%-1!t%&pO1S1q!t%-q!u|&!s~%p,1EQ1Xf?!st5C!tw12!yb/rO1S1sO1S1t!t%-t!t%/Z!tp$1!{>$N6fCfBfAf@f=f:O6g00O\S1ug00P7S1vg00Q@S1wfB!t^%!x8+R[S1xg00S:S1yO1Q1Ug00SYS1zf@O1O7Q1uQ1C!s+$WQ1Nf0O2S1{Q1Mf0!zA$O2S1|!sE+Q1zfBf!{F$}O2Q1MQ1}Q1iO2O2!#3d$i201ipB1120!s[$MQ1Np,1EO2S1~!s5$!vO&UO2S20g00U4S21Q1d!u&$:O1S22O2S23O2S24O2S25O2O2!ss$vQ1wfC!uW/Q1xQ!uM&Q1zfA!uH/!u+1C!u+$26!u+%26!u+0!u#&25!z^$UQS27Q1=Q1=Q27Q1A!s%$ug00UkS28Q1wp,3RNGg00W9S29p,2fxfH!x[$;!x[-!x^%!s/+!s%+!s>/2Q1p!#3M6!s$/S2:Q1bO3S2;fFg00X@S2<O5Q!tH'1fBf0Q2<O5O4!uj$!#7ZJQ1FfGf0g00YZS2=!#5{$fEQ1ZfCO1O3O<!su$!#7jB0O8S2>!v@%[8S2?g00\ES2@g00\e!wR$CO2S2Ag00]ES2B!s9%Q1gQ1jg00]eS2!sG$DQ2CO4S2EQ2@Q2AQ!sP,YQ!}o/E!#5^$!tt%4g00_@S2FQ2AO1S2GO3O3fFf0O3!u4$!}C'1!}C'd!vk&HO2Q1kO3S2IQ16Q15O1S2JQ1Ig00_`S2Kg00`@!v=$aM!y/$boO3S2L!sz,3!yk%MQ1`fJf1O2O3!{m'11r!yl$1O2!s$'i222m'pB012!s4$31R!s3$3O2f0!{D&E!{D>C!{D=F!tW%N!{D&N!{D;!sd9G!sd%O!sd&O!sd9Q!{{7Q!{v-!zO+LQ2;fJQ!zc2F!zc]Kf0Q!z^+IQ1ZfG!z^,!z9$Q2?!yK'!yTCI!yT'GO1O4Q!yG&J!yG'2IQ2JQ!xT+!xK%N!xK/!xF3!x@'!x;/!w&4I!w&%P!w&&P!w&:1uQ1~Q24!w3MPQ2;fN!w33J!w3]O!w3/MQ1ZfK!w3]M!w3'K!w3/N!w3@R!w3S~Q24p,3HGAg00cO!uV>p,1Lp,1Gp,1Ep,1Np,1C!#DJ%<!|&'Cg00e0S2Q!uN/f1f0O4g00eGO3g00fiS2Rg00h9!t<BO7S2S!#;<$Gf2O2f1!#3&+41w!uU$4i251o!s1$5S2T!#6H$i\S2U!v6$!#;8%NO3O1S2VQ2RQ2S!#<4&3S2W!#IO%2X!u9$!#G8$!s`$Jg00j5!#F{&Q!#GV,0O2S2YO3S2Z!sv+N!x'$Zg00kPf1O1!#Dm%3O!zx$[!u-,61l!t{$6!t>7ln!t>+!t/%\!t/+CQ!sl,!sg&2Vg00nLS2]!#FV$!#5U-O2Q!#DN%p,1KO2S2^O2Q1W!s9'E!|O,O2O2S2_O2S2`!|IMUQ2;fS!|I3O!|I]T!|I/RQ1ZfP!|I]R!|I'P!|I/S!|I@W!|IR2TQ2`!st$XQ2_!vXMYQ2;fW!vX3S!vX]X!vX/VQ1ZfT!vX]V!vX'T!vX/W!vX@[!vXSXQ2_f1g00nfS2afUO1!#8;&ZfU!#NQ%oKS2bg010<S2c!tn&!#Fk+!#J''2dO2S2eO2S2f!sk&!sU'O2S2g!s:'!sH$h!#O{&11HS2i!sP+!sE$!#9G,!~p$jg011eS2kQ1dQ!t5%l!#Hc$Q1!s4$m!t&'d!#IE%!t5%!sl1n!uP'!sY$og012MS2pg012iS2q!t&%!#5/$0000i272Ha!vJ$7S2rQ2oQ2pQ2h!vz-7S2sQ2bp,1S!uM&t!t2%p,1SO2S2uQ!u_'Q2i!sM+!tg3vQ2b!xh,!so%w!t{'o!v`,x!st/!sW1!sy3y!sy$g!yi1_O2S2z!#5d-{!t<&|!s}'{O2!t30!sH&!t,3}!t,,!x#+!#JP/2Q1PO1S2~O1S30!#Iw%31O2S32!tO-33!tO%34!tA&33!tO2!sH&!tO235!tO+!vt$!tJ31!s+1pO1S36!#K[52S37!t]/8!t]&9!t]'8!t]38!t]8:Q!zZ&2O2S3;Q!zO,2!zO,3!s\3<!yj'!z:%2!z:,!z4&3=!sH&!ss&!sh/!sF$>!z<%G!u,&?!z<+G!u-1!sJ+!tQ3@!vf/G!vf1lO1S3AO1S3B!x,%CO!x&0D!tD&E!vK'D!vK3D!tB8FQ1CQ2Fg013MS3GO1Q1BQ3GO1g0149S3HQ1!#RE$3Ig014WS3JQ!#`d$155S3Kg015YS3L!s;'6DS3Mg016cS3NQ3Ng017CS3Og017cS3PQ!sQ&Q3MQ!sG$Q!sB$8GS3QQ1Cg0192S3RQ1CQ1NO2S3Sg019US3Tg01:<S3U!sA$3O2S3VO4g01:_S3WO7S3Xg01;?S3YQ3N!tZ$;aS3Z!t?7Q!tV9Q!tQ$Q3Vg01<ES3[Q3SO4Q!t+%\O6O8g01<l!sa,OO2S3]g01=Nf0f2g01>@S3^Q2Kg01>ZS3!#^[%!s6$?:f0f2O2Q3_O3dg01?f!u\%f1O3O4S3`i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!z^$;S3a!su$M!#Yh&3b!#Cp$f1Q1NO3g01@ES3c!xm/!zx$;S3df0p,1EfHO2i2<7__arith!t4$<i2=7__sat13!s7$=i2>!s7&4!s7$>i2?!s7&5!s7$?i2@!s7&6!s7$@i2A!s7&7!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D!s7%20!s7$Di2E!s7&1!s7$Ei2F!s7&2!s7$Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I4cstr!s4$IO1Q2Wp,3HGSg01@b!#?;&3RNG!#IG97Q1ug01B?S3e!sU3Q3CO4S3fQ1uQ2VQ1VQ!sJ4EQ1UO4S3g!}:1h!#Fr-2Z!s^5NQ2[O4!wz-!#GL/2\!sX5C!sX52Vg01C_S3i!t^/N!#@-&O2O2S3jO2S3k!#C;L_Q2;f]!#C;2Y!#C;\^!#C;-\Q1ZfZ!#C;\\!#C;&Z!#C;-]!#C;?a!#C;Q3fQ3kQ1uQ3hQ3j!vXMcQ2;fa!vX3]!vX]b!vX/`Q1Zf^!vX]`!vX'^!vX/a!vX@e!vXShQ3jf1Q2af_!#Fh-_!tJ$2fQ2jQ2lQ2nQ2rQ2sQ2tQ2vQ2wQ2yQ2|Q2}Q34Q35Q39Q3:Q3;Q3<Q3=Q3>Q3?Q3@Q3EQ3FQ3aQ!#56'RO!#31$<!#4x$!#4m$!#4b$!#4W$!#4L$!#4A$!#46$!#4'$!#3x$!#3m$!#3b$!#3W$!#3O$fYO2Q3g!~z%DgS3lg01F:!w|+!~U'm!sH%GJS3n!sC13S3o!yZ$!}R0!s>$pg01HgS3q!s@4rO2S3sO2S3t!z5MhQ2;ff!z53b!z5]g!z5/eQ1Zfc!z5]e!z5'c!z5/f!z5@j!z5SmQ3t!w3$oQ3s!vXMlQ2;fj!vX3f!vX]k!vX/iQ1Zfg!vX]i!vX'g!vX/j!vX@n!vXS!vO$1uQ3pQ3r!vXMpQ2;fn!vX3j!vX]o!vX/mQ1Zfk!vX]m!vX'k!vX/n!vX@r!vXSpQ3rg01JI!u\C5flushp,2ra!ui/p,2HH!#b-%uQ1W!#aA$2spO2S3u!#]W&!#U_,SO1S3vO2S3wO2S3xO2S3y!se&2uQ1WQ37Q!sB%zO2S3{!t%'M!#U_$KkS3|!#RL'3}Q1WQ1YQ!s:'Q1\Q1dg01M9S3~!#~X%O2S40O2S41!t$%42O2S43!u'+!t$%NYS44!t$+45!t$&!s:'Q!si%6!si&7O2S48!si2OeS49!si,:!si'9!tk2Q1S4;!tk-<O2S4=!t$&>O2S4?!v1'xQ1WQ2z!sB&@O2S4A!sB'g!vM$2!sB&BO2S4C!t`2RTS4D!x6$!t8%E!ta'!s;'!#d6&1S`S4F!#LX$T@S4Gg01UaS4H!tu'!se$IO1S4Jg01W?S4KQ!sD-S4LO2S4MO2S4N!t`&OO2S4P!t]/XbS4Q!t]-R!#{m$Q!s;+g01YmS4S!tW%[ES4T!t41UO2S4VO2S4W!t4&XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2Q1uQ3yQ4!#dfMuQ2;fs!#3&2o!#3&\t!#3&-rQ1Zfp!#3&\r!#3&&p!#3&-s!#3&?w!#3&R!vO$1uQ3{Q4!#dfMyQ2;fw!vX3s!vX]x!vX/vQ1Zft!vX]v!vX't!vX/w!vX@{!vXS!vO$1uQ43Q4^!vXM}Q2;f{!vX3w!vX]|!vX/zQ1Zfx!vX]z!vX'x!vX/{!vX?p+01@!v[R!vR%1uQ48Q4]!v[Lp+01BQ2;!tA$!va3{!va\p+01A!vd/~Q1Zf|!vd]~!vd'|!vd-!vF%!vgBD!vgS!v^$1uQ4?Q4\!vgPF!vg&D!vg2!tv&!vj^E!vj-p+01CQ1Z!w&$!vp\!sl$!vs&!sp'!vv/D!vvCH!vvS!vm$1uQ4AQ4[!vvPJ!vv&H!vv6D!vv`I!vv2G!v+&E!vv`G!vv-E!vv2H!vvCL!vvS!vm$1uQ4CQ4Z!vvPN!vv&L!vv6H!vv`M!vv2K!v+&I!vv`K!vv-I!vv2L!vvCP!vvS!vm$1uQ4PQ4Y!vvPR!vv&P!vv6L!vv`Q!vv2O!v+&M!vv`O!vv-M!vv2P!vvCT!vvSPQ4Yg01\dp!#MZ\A!ub$g01^GS4aQ2^p!$+5$4b!wx$ap,1Sg01__S4cO2S4d!s=%!#Lf+!#Kd$e!s=&!#K{1f!s='!#KO&!#K8$g!s=&!#xK04h!s=&!#w[&g01`iS4iO2S4j!sm$!#J['!#If$kO2S4lO2S4mO2S4nO2S4oO2S4pO2S4q!#HF$4bQ4q!z4PW!z4&U!z46Q!z4`V!z42T!yB&R!z4`T!z4-R!z42U!z4CY!z4S!vm$1uQ4dQ4p!vvP[!vv&Y!vv6U!vv`Z!vv2X!v+&V!vv`X!vv-V!vv2Y!vvC]!vvS!vm$1uQ4eQ4o!vvP_!vv&]!vv6Y!vv`^!vv2\!v+&Z!vv`\!vv-Z!vv2]!vvC!#nMR!vm%1uQ4fQ4n!vvPc!vv&a!vv6]!vv`b!vv2`!v+&^!vv``!vv-^!vv2a!vvC!#nkR!vm%1uQ4gQ4m!vvPg!vv&e!vv6a!vv`f!vv2d!v+&b!vv`d!vv-b!vv2e!vvCi!vvS!vm$1uQ4hQ4l!vvPk!vv&i!vv6e!vv`j!vv2h!v+&f!vv`h!vv-f!vv2i!vvCm!vvS!vm$1uQ4jQ4k!vvPo!vv&m!vv6i!vv`n!vv2l!v+&j!vv`l!vv-j!vv2m!vvB21!vvSjQ4kg01b7!#E\]!#l8&!#{8$FO2S4r!s4$F!#Ee&sO2g01cR!#FibM!sz+g01do!sucuQ1Wg01fLS4tQ2^O2S4!#n;61Q36O1S4vO1S4wO2S4xO2S4y!tT$gf!t;$g01i;!vba!#Fo$1W!$]2+!$mz&O2S4z!ut$!$n4'!tl,9O1S4{O2S4|O2S4}O2!{T%!{4R23p+022!y[$!#Jt&jWS4~Q1w!$@R3!$eQ=!s%+s!$@`2S50!s93O1S51!t+:!s~$50O1S52!s\53!tb<!sT74g01k^!uz>O6S55!vH1Q1_!v5,O;!v0%m6S56!vvQ4!sl$g01nNS57!st%1g01onS58!s5+21LS59!s5&Q4H!s0&O!#r0$IQ1CQ3~!sE'!#tQ+3!sE,4;!sd+;!sE-!sB$1]!sB'!yj,3!~s%!#6JN28!#6J$26!#6J422!#6J^27!#6J025!#5X$23!#6J^25!#6J+!sp$!#6J,26!#6JB:!#6JR!|9$51Q53Q54Q!yf:5p+024!yf$Q!yaS!yT$6Q!y\%5O1Q!yW%!s0$9!s0'!yR%5!yR75!yRA5!yR>5!yR8!u:V!u$$7!u:&6!u:+6!u:+6!u:+6!u:76!u:A6!u:>6!u:5!{dP<!{d&:!{d66!{d`;!{d29!zr&7!{d`9!{d-7!{d2:!{dC>!{dR!xvS:!u^%!xv%8!xv+8!xv+8!xv+8!xv79!xvA9!xv>9!xv5f1!u7T<p+02;!u7&:!u7+:!u7+:!u7+:!u7+vQ1w!sc$!$,Q,!$t814SQ1C!s}&;O1O2g022jS5:!s=2!$tW%!sx,!#`L'1d!ss$!sv%O1S5;!s{'8!sd+Q!sv&8!sv>!$,V'dQ!si,9!si49!si1g024BS5<!sn+!#aG&!vi&1S!v4&;O1O6!sW%5SS5=!sW'!sN$!sJ-4!sJ%6bS5>!sG83!sG%8ES5?!x2Q=!u`&!sq+<g029aS5@!sU$!w5,!vG,!uf,!s]-5!|%,!#3ZQA!#3Z%?!#3Z5;!#3Z_@!#3Z1>!~h&<!#3Z_>!#3Z,<!#3Z1?!#3ZBC!#3ZQ!zK+>!|=I=!zU/!s8,!{@2?!|80!|'2>!|'4>!si9!|'=>!|'4!si-!{~+?!{~<>!{~&Q!{y+?!{X/>!{y&Q!{t%!sB4!wH$!{oS@!uL&!sl+<Q!{j1>!{j+>!{j+>!{j+>!{j4!vL/@!w7??!w74?!w76@!w7??!w74?!w76@!w7<?!w74@!vs/?!w71!sB4!w7XA!uL&!sl+!w73?!w7+?!w7+?!w7+?!w71!#3yOE!#3y%C!#3y5?!#3y_D!#3y1B!#3/%@!#3y_B!#3y,@!#3y1C!#3yBG!#3yZB!zs?A!zs4A!zs6C!zs?B!zs4B!zs6C!zs<B!zs4C!zW/B!zs1!sB4!zsXD!uL&!sl+!zs3B!zs+B!zs+B!zs+B!zs2!vJ/D!vJ?C!vJ4C!vJ6D!vJ<C!vJ4D!v-/C!vJ1!sB4!vJXE!uL&!sl+!vJ3C!vJ+C!vJ+C!vJ+C!vJ/!~=PI!~=&G!~=6C!~=`H!~=2F!}K&D!~=`F!~=-D!~=2G!~=CK!~=[F!z-?E!z-4E!z-6G!z-<F!z-4G!yj/F!z-1!sB4!z-X!sd$G!sl-!z-3F!z-+F!z-+F!z-+F!z-0!u]/H!u]<G!u]4H!uA/G!u]1!sB4!u]XI!ta%!sl,!u]3G!u]+G!u]+G!u]+G!u],!|cPM!|c&K!|c6G!|c`L!|c2J!{q&H!|c`J!|c-H!|c2K!|cCO!#UQR!yA'J!yA<I!yA4K!x}/J!yA1!sB4!yAXL!ww%!sl,!yA3J!yA+J!yA+J!yA+J!yA-!u//L!tk/K!u/1!sB4!u/XM!sq$!sl-!u/3K!u/+K!u/+K!u/+K!u/'!{HPQ!{H&O!{H6K!{H`P!{H2N!zV&L!{H`N!{H-L!{H2O!{HCS!{HS!xk'N!xO/M!xk1O!sB/N!xk[P!wK%!sl,!xk3N!xk+N!xk+N!xk+N!xk+!tf+P!tf/O!tf[Q!sq$!sl-!tf3O!tf+O!tf+O!tf+O!tf%!zQPU!zQ&S!zQ6O!zQ`T!zQ2R!y_&P!zQ`R!zQ-P!zQ2S!zQC!%DFR!xJ%R!xJ/Q!xJ[T!w+%!sl%R!xJ6R!xJ+R!xJ+R!xJ+R!xJ&!tHVU!tM$!sn&S!tH6S!tH+S!tH+S!tH+SO1O5!yjPY!yj&W!yj6S!yj`X!yj2V!xx&T!yj`V!yj-T!yj2W!yjC!%GXR!x+SW!u^%!wR%U!x+6V!x++V!x++V!x++VO1O5f1!tETY!w5$!sk&WO!$$=&2;:S5A!sG$O1Q1u!s{&!s6+Q2?g02<XS5B!t2A!t$&XO1O!u2$!wC$Y!w1$g02>1S5C!s8$!$MF&3!w;$!%U`$@!u;%f0O1Q3YQ1?O1S5DO3O1S5E!sK,!wc&1Q!sB%!wh%i2J1x!wm$JO!#EyT^!{@&\!{@6X!{@`]!{@2[!zN&Y!{@`[!{@-Y!{@2\!{@C`!{@SA!tA&!y-0\!y-'Q!y%J[!y%']!se%!#6l$C!w=&!x|-!xZ2^!xZ4!xU0!tb/]!tbS\!tb'^!se%!tb-]!tb?_!tb>!z7Pb!z7&`!z76\!z7`a!z72_!yE&]!z7`_!z7-]!z72`!z7Cd!z7Q!xF,_!xFS_!xF'a!tg$!xF/`!xF?b!xF?!tPP`!tP'b!tU$!tP/a!tP?c!tP<!ynPf!yn&d!yn6`!yn`e!yn2c!x|&a!yn`c!yn-a!yn2d!ynCh!#5#Q!x4Mb!x4'd!ts%!x4-d!x4?f!x4=!sg+e!sg?g!sg:!xsPj!xs&h!xs6d!xs`i!xs2g!x%&e!xs`g!xs-e!xs2h!xsCl!#:tR!wK$g!wK?j!wK:fA!#C11h!#C1'h!#C1'h!#C1'hO1O!%uQ$!$02$!#|c,!%;q$4!uQ&!sF08!sF,!$0y8!#eJ,!sm&;!sM2g02?;S5FQ4!#JD&iO1O1Q4U!so/1YQ1ZQ4F!s{$G!sO/O2O1S5GQ4K!s</S5HO2Q4M!sj&WQ1NQ!s9$1WQ4JQ5G!w=,!#4cQ!$P<%2!$P<52!$P<_2!$P<12!$P<%2!$P<_2!$P<,2!$P<12!$P<B3!$P<R!yS5k!ySBl!ySIl!yS9Q!yN/l!yNKl!yN,I!yN,!s<$S5J!yN5J!yN,I!yN0!uH8m!uHIm!uHFm!uHKm!uH,K!uH,!s<$S5L!uH5L!uH,K!{nY33!{n%31!{n6m!{n_32!{n130!z|&n!{n_30!{n-n!{n131!{nC5!{n_!y+$o!y+H!tt&!y+@!%nP$!y+F!%ny%!y+$M!y++!s<%S5N!y+5N!y+,M!{L>!tw$1!twF1!twK1!tw,O!tw,!$TI%P!tw5P!tw,O!z{X7!z{&5!z{531!z{`6!z{24!z1%32!z{`4!z{,!sp$!z{/5!z{C9!z{_!x[$3!x[F4!x[K4!x[,Q!x[,!s<$S5R!x[5R!x[,Q!zR2!tN/5!tNK5!tN,S!tN,!s<$S5T!tN5T!tN,S!z%V;!z%&9!z%65!z%`:!z%28!y7&6!z%`8!z%-6!z%29!z%C=!z%U!x2/7!x2K8!x2,U!x2,!&Xx$5V!x25V!x2,UO!#5+1!t/89!t/,W!t/,!&ZS$5X!t/5X!t/,W!y9T?!y9&=!y969!y9`>!y92<!xG&:!y9`<!y9-:!y92=!y9CA!#4<W!wk8;!wk'!wh,!s9&!we2!sE+<!sE&!wq%!sx5!sF&!s&$2!sf6=!sfB=!sf,!xpPC!xp&A!xp6=!xp`B!xp2@!w~&>!xp`@!xp->!xp2A!xpCE!xpS!wJ1?!wJB@!wJ,!xA$!&R[C!vE$O8!#lk$@OS5Y!wY$O1!s8%AmS5Z!#~\$3Cp,1SQ4c!#~T%!s=+!%;6/!sB3!%;;-!sB4!%;@,!sB3!w:,_!sB4!&4#'4i!y-&!wp%W!%;K+f1O2S5[!v]$Yf2!s5%\Q4NO2S5]!&%/%2O2S5^Q3l!t$&Hf4f3!%{O&S5_!wk+000i2K4len'!wy$Ki2L2P!s2%L!vG%CAS5`!u4,!&aM&FO2S5a!s6$!w5$O2S5b!u'$g02DXS5c!w5,!u=-Q!u=0dQ1WQ5\Q4WO2S5eQ!th1!t`%!tZ/F;S5f!wa5!zV$!s?'!v~/!s?0!%?-/3!&4p%4VO2S5g!sK&D!to,Q4V!{3'!{,,!s$3!~lPH!~l&F!~l6B!~l`G!~l2E!}z&C!~l`E!~l-C!~l2F!~lCJ!#^QRY!tA&!{x0F!}O9F!}O>F!}O>F!}O>F!}O>F!}O;5[Q5]Q!|x/K!|x1h!{6>Q!|e+FQ5aQ!|L&Q!|G%F!|G/5dQ5eQ!ssBf!v85!{e-F!{~;F!{~3!{s+G!{sS!vQ/G!x$9G!x$>G!x$>G!x$>G!x$>G!x$ML!x$1i!x$HG!x$5G!x$6i!x$EG!x$;G!x$;G!x$<H!x$P!#4sOL!#4s%J!#4s5F!#4s_K!#4s1I!#4%%G!#4s_I!#4s,G!#4s1J!#4sB!&b:R!z5+I!{d9J!{d>J!{d>J!{d>J!{d>J!{dMO!{d1j!{dHJ!{d5J!{d6j!{dEJ!{d;J!{d;J!{d<K!{dQ!vO/K!wg>K!wg>K!wg>K!wg>K!wgMP!wg1k!wgHK!wg5K!wg6k!wgEK!wg;K!wg;K!wg<L!wgN!#4KOP!#4K%N!#4K5J!#4K_O!#4K1M!#3Y%K!#4K_M!#4K,K!#4K1N!#4KBR!#4KZM!{K>N!{K>N!{K>N!{K>N!{KMS!{K1l!{KHN!{K5N!{K6l!{KEN!{K;N!{K;N!{K<O!{KO!vM/O!wI>O!wI>O!wI>O!wIMT!wI1m!wIHO!wI5O!wI6m!wIEO!wI;O!wI;O!wI<P!wIL!#3lOT!#3l%R!#3l5N!#3l_S!#3l1Q!~z&O!#3l_Q!#3l,O!#3l1R!#3lBV!#3lZQ!{,>R!{,>R!{,>R!{,MW!{,1n!{,HR!{,5R!{,6n!{,ER!{,;R!{,;R!{,<S!{,M!vK/S!w'>S!w'>S!w'MX!w'1o!w'HS!w'5S!w'6o!w'ES!w';S!w';S!w'<T!w'J!#30OX!#30%V!#305R!#30_W!#301U!~>&S!#30_U!#30,S!#301V!#30BZ!#30ZU!zg>V!zg>V!zgM[!zg1p!zgHV!zg5V!zg6p!zgEV!zg;V!zg;V!zg<W!zgK!vI/W!ve>W!veM\!ve1q!veHW!ve5W!ve6q!veEW!ve;W!ve;W!ve<X!veH!~LP\!~L&Z!~L6V!~L`[!~L2Y!}Z&W!~L`Y!~L-W!~L2Z!~LC^!~L[Y!zI>Z!zIM_!zI1r!zIHZ!zI5Z!zI6r!zIEZ!zI;Z!zI;Z!zI<[!zII!vG/[!vGM`!vG1s!vGH[!vG5[!vG6s!vGE[!vG;[!vG;[!vG<\!vGF!}hP`!}h&^!}h6Z!}h`_!}h2]!|v&[!}h`]!}h-[!}h2^!}hCb!}h[]!z'Mc!z'1t!z'H^!z'5^!z'6t!z'E^!z';^!z';^!z'<_!z'G!v%>d!v%1u!v%H_!v%5_!v%6u!v%E_!v%;_!v%;_!v%<`!v%D!}+Pd!}+&b!}+6^!}+`c!}+2a!|:&_!}+`a!}+-_!}+2b!}+Cf!$/<R!ye:f!ye/!ybHb!yb5b!yb6!t2-g!t2L!y,$b!yy;b!yy;b!yy<c!yyE!uR/c!uR5c!uRAh!uRQc!uR;c!uR;c!uR<d!uRB!|KPh!|K&f!|K6b!|K`g!|K2e!{Y&c!|K`e!|K-c!|K2f!|KC!&z2R!y6+e!y65f!y6Ak!y6Qf!y6;f!y6;f!y6<g!y6C!u:+g!u:Al!u:Qg!u:;g!u:;g!u:<h!u:@!{HPl!{H&j!{H6f!{H`k!{H2i!zV&g!{H`i!{H-g!{H2j!{HC!&~zR!xv%i!xvAo!xvQj!xv;j!xv;j!xv<k!xvA!u'=40!u'Qk!u';k!u';k!u'<l!u'>!zyO40!zy&n!zy6j!zy`o!zy2m!z/&k!zy`m!zy-k!zy2n!zyB42!#@hX!xg42!xgQn!xg;n!xg;n!xg<o!xg?!sf+o!t@;o!t@;o!t@;40!t@<!z#P4!z#%42!z#6n!z#_43!z#141!y5&o!z#_41!z#-o!z#142!z#C6!#5zR!w0$1!w|:42!w|:42!w|<3!w|=!sd+3!s};3!s}<4!s}:!xyP!&;a%4!&;a542!xy`!&;a14!&;a%4!&;a_4!&;a,4!&;a14!&;aB4:!xyX5!wa;6!wa<7!wa;!sb+7!sb<8!sb8!xCP!&8@%4!&8@54!&8@_4!&8@14!&8@%4!&8@_4!&8@,4!&8@14!&8@B4>!xCX9!wF<;!wF8g02GV!w?%!vP%f1O1Q1!uh$1Wg02H1g02INS5vQ1;f0O2S5wO2Q1MQ5wg02J8!~N%IQ1@f3f1O1f4f1O1!u/0J!t%&2!%0C,!sB'2i2M1m!s1$M!tS,0O1g02KUS5xQ1w!$W|$y!s\-Mg02L^!xRC!&OG@!v3$p+01LO5Q!t6$!s8$O2g02N<!t&_!&8>&xQ5;O1S5zO1S5{O1S5|g02OZS5}g02PES5~Q5|!sT-|O1S60O1S61O1S6!vx$MQ1O!+<G$6!&M|$8O1S64O2S65g02P]S66Q1DQ1CQ5~Q1ZQ1Mg02QBS67Q5|Q63Q3^Q1CQ63O2S68Q62Q64!s:'4O2O<Q2FQ!'e302QdS69!'a~%!'e%$!'btAR!t1,:Q3T!s7'!tu$;!'c,%Q3]Q3`pB212!'_?$!'_4$:Q65f!'_-$<O4O>Q5C!w=%g02R!|k&g02R_S6<Q2AQ!vc$S;p!+#V$S!wD'!wd-O6S6=!}O-NQ1NO4S6>O4S6?O3g02TM!sC&6?O3!s8%j!#3,=!#4:$p,2HFO8Q!'Rj,!&S4<2Q1hO1!s$%S6@O1S6A!s6,BQ1g!sb@!s%/!+;L-!s2+s!ss'!s$CQ6BO2O3S6C!u/0!%;+&S6DQ!'U30SQ4cO3S6E!sV0!#>v/S6F!sC0!$4C-3S6G!sC1!$$V,3S6H!v^1!#9z-S6I!tr1!#k$,3S6J!s}1!#5?/S6K!sD$q!u=4L!s>/!u=3M!sC0!u=2N!sC1!u=1O!sC0!u=2P!sC0!u=0!sz1!#7S01uQ5g!uX-!#;w65g!se-!#Hv;S6QO2S6RO2S6SO2S6TO2S6UO2S6VO2S6WO2S6XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^!#=n$6CQ6^!#==O!$qV%4!$qV54!$qV_4!$qV14!$qV%4!$qV_4!$qV,4!$qV14!$qVB4!$qVR!vm%1uQ6DQ6!'@`O4G!vv&E!vv6A!vv`F!vv2D!v+&B!vv`D!vv-B!vv2E!vvCI!vvS!vm$1uQ6EQ6!'@oO4K!vv&I!vv6E!vv`J!vv2H!v+&F!vv`H!vv-F!vv2I!vvCM!vvS!vm$1uQ6FQ6!'@oO4O!vv&M!vv6I!vv`N!vv2L!v+&J!vv`L!vv-J!vv2M!vvCQ!vvS!vm$1uQ6GQ6!'@oO4S!vv&Q!vv6M!vv`R!vv2P!v+&N!vv`P!vv-N!vv2Q!vvCU!vvS!vm$1uQ6HQ6!'@oO4!'9a%4!'9a54!'9a_4!'9a14!'9a%4!'9a_4!'9a,4!'9a14!'9aB4!'9aR!vm%1uQ6IQ6X!vvP!'9a%4!'9a54!'9a_4!'9a14!'9a%4!'9a_4!'9a,4!'9a14!'9aB4!'9aR!vm%1uQ6JQ6W!vvP!'9a%4!'9a54!'9a_4!'9a14!'9a%4!'9a_4!'9a,4!'9a14!'9aB4!'9aR!vm%1uQ6KQ6V!vvP!'9a%4!'9a54!'9a_4!'9a14!'9a%4!'9a_4!'9a,4!'9a14!'9aB4!'9aR!vm%1uQ6LQ6U!vvP!'9a%4!'9a54!'9a_4!'9a14!'9a%4!'9a_4!'9a,4!'9a14!'9aB4!'9aR!vm%1uQ6MQ6T!vvP!'9a%4!'9a54!'9a_4!'9a14!'9a%4!'9a_4!'9a,4!'9a14!'9aB4!'9aR!vm%1uQ6NQ6S!vvP!%hK%4!%hK54!%hK_4!%hK14!%hK%4!%hK_4!%hK,4!%hK14!%hKB5!%hKR!vm%1uQ6OQ6R!vvO5!%cS%5!%cS54!%cS_52!vv15!%cS%4!%cS_5!%cS,4!%cS15!%cSB5!%cSR!vm%1uQ6PQ6Q!vvP!%_N%5!%_N55!%_N_5!%_N15!%_N%5!%_N_5!%_N,5!%_N15!%_NB5!%_NR!vm$g02VIS6_!+g5+!#d5%p+04Mg02WfS6`Q3uQ3xQ2]Q1I!u90!#da%4S6aQ6aO3S6b!sL5p,1Sg02XCO4S6c!sN$!sq6!#be-4S6d!sN;!$rL/S6e!sN<!$fj-S6f!sN;!#c--4S6g!sN;!$QR/S6h!tF<!#cG-4S6i!sO:g02Y]S6jp,1LO1g02[8S6kO4S6l!sX=\XQ!sX'O1Q2iQ6k!#nq$4S6m!s]%3c!xd,!s$'S6nO2S6o!x6&6`Q2uQ3zQ6o!s/'`Q3}Q42Q6o!s/'`Q45Q47Q6o!s/'`Q4:Q4>!s8$!s/%`Q2xQ4@!sn$!s/%`Q2gQ4B!s8$!s/%`Q4EQ4O!s\$!s/%`Q4RQ4X!s8$!s/%`Q4rQ4s!s8$!s/%`Q4uQ4y!s8$!s/%`Q4zQ4}!s8$!s/%`!{h$!'0>%5M!'0>0S6p!~6$!%gs$;!sH'!'0A9!sB$!'0A/Q6oQ!si5N!si>N!si5`!sc0O!sc1S6q!sf0O!sf1!tO$!sH1P!sH1g02^1S6rQ6bQ6nQ3^Q2AQ6aO2O3i2N3H34!~L$Ni2O3H33!s3$Of0O5i2P3H3!~j%Pi2Q3H3!+VT$Qp+03DO5i2R3H3!+^H$Ri2S3H29!s3$Sp+03KO5i2T3H28!s:$Ti2U3H27!s3$Up+03JO5i2V3H26!s:$Vi2W3H25!s3$W!sG+X3H2!tp%Xi2Y3H2!tp%Yp+03fO5i2Z3H2!ts%Zi2[3H2!ts%[p+03eO5i2\3H2!ts%\i2]3H1!ts%]p+03gO5i2^3H1!ts%^i2_3H1!ts%_p+03iO5i2`3H1!ts%`i2a3H1!ts%ap+03kO5i2b3H1!ts%bi2c3H1!ts%cp+03mO5i2d3H1!ts%di2e3H1!ts%e!$40$5i2f3H1!ts%fi2g2H!tr%gp+041O5i2h2H!sE%hi2i1H!s1$ip+043O5Q!+y8$6ag02^K!~j$@!s7%!s/'c!s/'d!s/'e!s/'f!s/'g!s/'h!s/'i!#9N%!s$'S6sO!#xB$^h!#3d%3S6tO3e!tP+Q2SO3e!#D'%a!%^315!%o;%S6uO!+O@+Q6uO1O2Q!vm$54!s@-!#;2+2aQ4IO1S6v!%_N&JO2S6w!+Ov&kQ1dQ3vO2S6x!+fX+3v!#~F%!+;Y$!#;9'000S6y!+fX/3v!+fX36z!+fX/!sh0!sF${!+Q>0!tR$4wO2S6|!tR,4w!tR+4x!tR3}!tR04w!tR5~!tR0!sh0127S70!+R^A!td&{O2S71!td-{!td,|!td272!td1{!td473!td1|!td34!+S~:p-0!s%+!#;O%!s%+2@Q3Gg02`CS75g02`oS76!#:n$aXS77Q1CQ5|O2S78Q!s?$Q!s:%!'=w&2S79!s9'yO2S7:O3S7;!zn$bAS7<O2!$'7&O3!$'9,bmS7=!su$!s+-!$'K%f5Q!+ib$3O2S7>O4f2!sM0!sC%4O2S7?f5!s\'O4!s2/O4f1!s|4!sk55O2S7@!sk=O4!$,$+K!+jN82cKS7A!+iQUSg02coS7BQ!+jg%!,GC%2S7C!+ia&7Dg02dVS7E!sp7f7O6S7FO7Q!+k/%!ts:Q!tnYQ!ti,!$'N$7O1S7GO1O2!tn+HQ!ti:8O6S7I!ti~!ti'2Q!ta%S7J!td+K!td;9O6S7L!td~!td'sO2S7M!t_+N!t_;:O6S7O!t_E!tH?g02e:S7P!{C$!s+%!$4R&3!v7$QO3!s6&1OQ6@O1S7RO2S7SO3!u%$V!$4a'!tS'XO8!s$'!$4v:pB012;i2j4__x!#<T$ji2k4__x!#<v$ki2l4__x!#=9$li2m4__x!#=[$mi2n4__p!#=#$ni2o4__p!sl%oi2p4__p!sl%pi2q4__p!sl%q!#4z>1!%w:%f!uk$Tf!,@_&!s:$!~H$Uf7O2S7VQ1uQ7Uf9O2S7W!s3&;O2S7X!%oy$Q1Yf5!v[$Q7RO2f4!#7_&f5!#7^0!s+812;!s+$j!s+$k!s+$!,5h$!$>8$n!s+$!,7w$p!s+$qf0Q3zQ4@Q4BQ4s!#L>+!#Lo&p,1SQ!'hM$p+03Np+041p+045p+04Ep,3HKWO!+dn$!+e$ki2r!+qj%!+sS$ri2s!s7&!+sS$si2t!s7&!+sS$ti2u!s7&!yB%ui2v!s7&!yM%vi2w!s7%3!$;K$wi2x5cstr!+sQ$xi2y!s5$!sD%y!s+$IO9Q!,8P$20!'jI$7Y!wo&!+3<'7Z!,8A$S7[O2g02e]Q1_Q1N!s3$f=S7\!#H}&!s<$3S7]Q2UQ7]O1S7^O2Q7\Q7]Q7^!t8,!wC'O2S7_!s:$z!t2'`O2S7af0Q7]g02f]S7bQ7_Q7`!#B^5!&+^%S7cO1S7d!#Ba+7c!s>%e!#Bd%8!#Bd18!sE%fQ6vQ!#BT'6xQ6yQ6zQ!#A@16|Q6}Q6~Q!#@+C71Q72Q73Q!#>pH!|z:!#?#/Q75!#>\/62O2S7gg02g7S7h!#4R$g`S7i!s\$!x0$j!sR'!u[$kO3O3Q!#>m8Q!#>h<4!#=^%6O2S7lO4f2!#=`,1!#?C?!~h$mO4f3!#>V58O2S7nf8!st,S7o!s5/!#>YE!#7ZBhIS7pQ!#7T-!v7%qO3S7rQ!,%%-!#:Mw!#8_&!#?[&sQ7BQ!#?a'Q!#:4F!#;mc!wK$t!#;m'u!#;m:;O6S7v!t_\!#@5<<O6S7w!u`~!#<L+S7x!tT;=O6S7yO7S7z!#CQ~!#CQ&r!x_%{!tg+|!tg;>O6S7}!v=z!t^%4O2S7~!z:$!#Af&!t\;?O6S80!#Ac`Q!#A^/tQ7QO3Q!#A@&7~!}#4!sqE3VQ7r!#B$%!w%+!|b%81!sv&!#B,+!#B3F!#B'$!#A{$!#As$!#Ak&z4__x!#Xc$zi2{4__x!#Y,${i2|4__x!#YH$|!#B5$!#B,$!#A}$!#Au$i2}4__p!#Bc$}i2~4__p!sv%~!#8CM!#<8%\f1Q1^O2Q1N!#iu$1!'~~'f2O2f9O2Q7X!#Bb+:O2S82f=!#Bv-4O2S83f?!s:/;O2S84fA!s:'f:f;O2fCO!,oD'Yf:!#B},;!s?'f8Q1\f9!#6G$85O2f:!#C6E!#CHTz!s+${!s+$|!#CZ:!s+$}!s+$~f0Q3x!#Ci/4}!#Cl'p!$U-,!$YL$1E!#b&+!#?m'fFp+03Op+03R!#D%'9p+04Ip+04M!#D3%!#CI$!,&5p!,6d$s!s+$!,:P$u!s+$v!s+$w!s+$x!s+$!#C7&3i302Z0pB0130f0O1Q7^Q!#o1/!#lJ,p+04QQ!#o146aQ6gO3S86!s:-c!s:&7!s:-d!s:&8!s:-e!s:&9!s:-f!s:&:!s:-g!s:&;!s:-h!s:$!s7-i!s73l!s73m!s7%!#lP+S8<O2S8=O2S8>O2S8?O2S8@O2S8AO2S8B!#l_28B!#l_28B!#l_28B!#l_28B!#l_28B!#l_28B!#l_28B!#l_28B!#l_28B!#l_28B!#l_28B!#l_8QO!#l_08C!#kt2Q!#kt=Q!#kt38BQ!si5R!si>R!#l_BS!#l_18D!sf0S!#l_18BQ!sH2T!#l_3hlQ7YQ7[Q8B!s/$bQ86Q8A!s/$7Q8@!s/$8Q8?!s/$9Q8>!s/$:Q8=Q6rQ8;Q8<!#m@&gO2!#g'/8EpB012P!t,$!s2&fOO!#7a$N!s+$Of0O!#8#$P!s+$Qp+03H!s9&!,ma$Sp+03O!s9&T!s+$Up+03N!s9&V!s+$W!s9/X!s+$Yp+03j!s9&Z!s+$[!#ko%!s3$\!s+$]!#ka%!s3$^!s+$_!#kS%!s3$`!s+$a!#kE%!s3$b!s+$c!#k8%!s3$d!s+$e!#k,%!s3$f!s+$gp+045!s9&h!s+$ip+047!#kS+gQ!#j8/g!#j8'51Q7dQ!#N%/!#Mo~!#MoF!#<@/!#M]2h!s+$!#M:&5{O2S8FO3Q7:!#M=^2O2S8GO4f4!sS1>f4!#MN,4!#du?!sa2?!sa=!#M8E!,O9U!#MJ$3VQ7qO3S8H!#M?/O6!#F$v!#M1$!#^e+!#Eu96O6!#Kh_!#fG\7KQ!#eB]7NQ!#dB0!#JjA3TQ8H!#FW3!#FQW!#Ey5!#EW<!#EK&0!#EK,!,Rc&!#ET11O2f5O2Q7VQ7WQ7X!,c[&\f5!#DK%I!#`W_!#`QB}!#`Q:!#9#&!#CS+!#CN-O!#C7$!#CC~!#CCF9p!#C='i311si321ei331nn200113101021113!s'$3pB2131Q7ag02iHp!$yB_yQ5|Q5}Q5~!s2%!#v1'63O2S8JQ!$xN3Q67Q1yQ1N!$x5%1NO2!$xZ%68!$x>4!#4P&!$x9I!{U$6:!#O~'!$w{98J!$w{+!u5&!${2$62O1S8K!u=%!$zr$7GO1S8LO2S8M!uE9!u4'Q8KQ8L!uN&8L!$z]6!uEQ!$zM-!sv$!uMCM!$zJ,@g02jfQ!$z6$1yg02l3p!$z6?8NQ6>O4!sY&5|Q!s7&O2g02mL!y:&+059!#J4%p+04?p+02AO6Q3n!sA/O3g02o3!ytWp,2HAp+05;p+05:!t?255!#>Y~!#>YKQ1C!xJ43I!#<0CX!#7]'7x!#7'BS8O!{:$bQ7T!#5;-S8P!,S\$p+052O!,S_v!#43S!#C:$!+xW&EQ1YQ1U!$;V$2S8Q!#8>&U!+VK+3BO1S8RO2S8S!%;F%!#B9$!s/'!#J]&g030LS8Tf1!,m]%!#Wd&I!{}$Tf0!s>2Wf1!#lg$!tD&20f0O2g030l!$Eq$memf1Q1gf0f1O2S8UO4!#Om&i343RHIpB0134O2i353RLO!s5$5!uB%V!#n,%4xO2p+04@Q8QQ8V!#m`5!&lq%S8WO1S8X!#m`+8W!s>%Y!{&&<!#m`1!&pd$!#Fl~!#Fl=!wM'!{B2!#Dn$8Gf1!#k',8Z!$&NC32AS8[!#@nO!#C584O6S8\!#`pJ!#|F&6;!#NN$]Q7B!#jb,2!s%OTO!%-A?O1S8^O2S8_!#BC&7!uQR5O6S8`!uQA!u8$g032eS8aQ!#m#+dO2S8bQ10Q4v!#Rx$c!tU+!#dGTCO3S8dQ7BQ!sm,!#DYL!#DM&!y^0]Q1uf!#a#&0Q1Yf1!~v+eQ8^O!%Gy$f3Q1WQ8e!|f$!s:%!sX$1!#Lt$f!$7>2!#Cq-!#Ce%!&s#%!xMS1!s%Q!%5?+!s$[S8g!#4N&W!-M#'Q1Up,1EfGO!#}T$!#7v~!#7vEi362_HpB0136i373SEa!s3$7f1f0O2n20110!s#$12!s/&p+04DOE!%U<'5:!#>I&4g033HS8hp+05;!-I`$!&rd'iO2S8iO2Q8i!s@&7RO2S8jQ7Rp!,C$$!#6X3:!vg$2S8kO1S8l!#6X,k!s>%m!#6X%9!#6X19!sE%n!#6[~!#6[;!#6X9!#6CC!#RcXC!#Rc08\!#PAM7Bg034gS8oQ1CQ!s+%3V!#3y&!wx$pO3S8q!sB&7CQ!s7%rO3S8s!#3@V!#PL+!#=X$f0O2f!~e'N!y0$gf1!tK&tQ1gf2!s3&uO2S8v!~{=f0Q3x!#E-%spp+04NO!,z4$!|r~!|rGQ8lQ!zh0!zV~!zV<!zS\!#w\K8p!#w\+S8w!$$E/S8x!zSI8sQ7B!z+&8q!sr&y!z#P!yv'!#tA%Q1i!#tB+S8z!#D9${Q1WQ8vQ1gQ8t!sA&|!yr7f0!yi,!#r$$3S8}!tD$!ym~!ym~!ym~!ym9!yVE8y!xW&!$#V$!s:%sQ8rO3!#RhA!xf=gQ1gf0!#3A$90!xP$!xU%9!,gO$gQ90Q8tO2!s'$!xh$!xb7O2S9!#N7~!#N7K!#X~f7S!#VWB!#Zr$7RO2!#V_&S93O:!%|l'5;!#=O%4S94eQ94g035JS95Q1z!#=G%Q1X!sO$O1!zV%3Q1B!'{:$96g036XS97Q1D!sT$Q1!#qs'Zf0O!%h_%5;O!$S+$13!%UN&!s>%!-op$4FQ1?Q!tA+;!tA+<!tA%:O3O2g0376S98!sK,!t?&!sP'O3O6!tJ+!sz%f0O2!tR+:!#sD$38K!up&>!#{h'z!t;-;!sx&=!s5$4hQ8XQ8Y!#@Y&!tu-=!tu+>!s`%<O3O2S99O1S9:!#@h+9!#@I$9;!~7&=!#@h1=!sE%<!#XX~!#XXn7x!#XXN9=!wW${!#XX29>f0!v]&T!v]%K!#X^~!#X^:i385cstr!tI$3!u7%!#7:1!xm$9:Q!x/0!wu~!wu@1!#U9B7>O4S9?!#>B_!#PV%!$5j&S9@!x`+9@!#n?N!u$,!#PS%f!{Q$A!#DM&8ff!|A$B!#lx:f0!}V$!|6$R!|~+!yG&J!#D;~!#D;>!y>~!y>h8OQ!#bG-7!#bG~!#bG>!vF~!vFD!v:/!vR0!#Gg~!|K&3TQ!#[0$8bQ1;O3S9!$H{'!#GYH!}6$!s[+!#GKPMQ9AQ23!|o'!-S:2!#AG'!#W]%p+056O!-I3$!y7~!y7MO<Q1IQ1>Q96O1g039\!#=E&!/'-/!#<$'!#=L%O4Q1LQ9!&#e&,7AMEMCPY!%-N$p+05?p+05A!%+_5>!#<o$D!t'1!s<&!v?$<f2p!#Aa%f0!#W|5>!#W|%9FO1S9G!#>:,F!s>%H!#>~'!#5G$IO1S9J!sN-I!sN%K!{y&>!#>b1!t[&L!$V`~!$V`J!$EF?!$0/4g!$Vo/5zO2S9MQ7:O3S9N!$02'!$WC70O2S9OQ!sM-!$0Y&!$0[G9Q7n!$nR99O2S9Pf6!#j0,9Q!$0^9!s+&@f9!sT/R!$W5+m!s@/!$0\F!$/A]U!s2$GO2S9!-Xu'9TQ!$Sy]!#K+@!#z_$gO2S9U!#Tv+!$MU%pO2S9VQ81O3S9W!t]+XQ!$TWF!#mq:z!twX!tl%!$Tq+9YQ7}O7S9Z!$1b^80O7S9[!sg[!$VE;@O6S9\O7S9]!$2i]!t&9AO6S9^O7S9_!t&C!#PoE!xX&lO2S9`!v{+a!u+DD!tJmrO2S9b!tJ+c!t$`!#]\$!#FY,d!#e1MQ8d!#=%'S9eO8O8S9f!$V/f!s+$z!s+${!s+$|i394__x!$2@$!%-m$!$7&6B012}!s+$~i3:4__p7!sX$:S9g!#7aS!$7A04O2S9hf9!#||'8gQ1gf7f!,@Z$;O2!#s%$!#:G$f2O2S9i!$V2,8g!s:%jf>!#s0%Q84f@!s0&3fBO2S9k!sg,<O2S9lfD!$3O&f;O2S9!%&r%f8O2S9nQ!s6%8z!sC%o!#;k&Y!$Vx$S9p!$VEW!s+/!$VQS39!s2$!$VWA!sP$:S9!$9u/!-F}$4xO2S9r!s4&8^O2S9sQ4y!$Vy:!$Vr/U!#qB$[p+05UO!$:d,+03Up+03Vp+03^p!&2t%4?p+04Op+058p+05Jp+05!$W8&J!zi$!#JE~!#JEL9GQ9HQ9JQ!#AJ/!#A8s!#JEE!#A5`kQ9NO3S9tQ7!{G$u!sH&9u!#@\Q4Q7nO4S9v!#@_19P!#?e-!#@30w!#@U4l!sT0!#@R,!%/u,S9x!#@U]7v!#=AAV!$$40!#>h[!tM:w!#hoF3V!$Kf%9S!$Kf$9yO3S9z!ti$!$+=Ey!uZBz!uZ2!$JP_}O7S9{!#?l\!#@U$|!#?Q\!#@:$}!#<h_!$1O'!#D]$~Q7BQ9y!#Rv3!#>lbPO2S:0!#=u&:1!#>le!$uN+:2!#>lH!#oW%d!ub%:3Q3T!#T}-S:4!#>sx!#>kL!#>WRf9Q1Wf6!$1Z%!$2:%;!#`e%1Q1\f6!$Nn$:5O2S:6!$2=,<Q1WQ:6!$2=,uQ82f>O2S:7!#>=+3O2S:8!#>^'4fB!$2h'6f7O2S:9Q1\f:!t5&:!#>e':O2S:;!#>U%!s3$!,qz$YQ1Yf8f9!$ms$!/,T3!#>M~!#>MD!#>D18g!%-C-:=!-^Z%8g!%/l$:>!#>G4!#>C5Zp!$d?&!#>M7!#>H;I!#>C-!#=S$!#>C~!#>C~!#>CW!%07p!s%%!#>F2!%G|05;O2S:?!#XU$:@!#X-%S:A!s^&:A!#>\-S:B!#>_=7@f:!#=i,!#X=6!{|$Cf7!#=y,:D!s\/S:EO4S:F!#>l19Q!t%0!#>l'n!#Xy-S:G!%03b!#Mu%!#7^,H!#:KY9TQ!%+Tz!#XO-9`Q81!$$Z+7y!#@Tr!vLF!%$R+!%96$:I!v\+J!#:=F:IQ9yO3S:K!#A'/S:LO7S:M!vB^!tX-N!#@L$:!%3jE!#Y^[:J!#@/$:P!xew!w3%9!#\H':QQ9^O7S:R!#?ACX!#Age!xT&8O2S:SQ:0!%->$!#Ao'S:T!#Arb7BQ:!#b&':U!vbD!#Zy+!#XQ$!s$5!#@]pi3;5__x!%`N$3;!#@luCQ:8!#XK16!%-+&!#XH,8f4O2S:VO!%/@$!#XK$8!/HG$Yf;Q1\f8!#@+%WO2S:X!#Tz$:Y!#Xa-;O2S:Zf?!#A@&!#A3$=O2S:[!%/o&:[!%/i$!s0$E!#@w'7!#AG'<!tj%\f=!t>$O2Q:[!tX&8z!ss%\Q!#Xi'<!s8%]!#Xic!#ANe3;!#ATR9r!#XY1!$ko/!#AA3!#A0+!#AD&!#AR$X!s>&p,1EfD!#XlII!#Xq'L!#AT%L!{0$!#Xq~!#Xq~!#Xq~!#Xq&!|xB!#AQ'!#@z-:B!#XSA7l!$z\/!#@r6!|g$^!%I@/:_f;!s5/`O4S:a!#@r1:D!sK/!#@r'9P!#X`/:b!#@ri!#hI+:c!#>qY!#Q1F!#@4&7tO3S:d!s-$!#=1/!slA!#>R$:!#ie'7!#Bm]yO7S:e!#Bp|!tt+!sSB`Q!#\eg!#AP<:N!vsG!#[[O!#[<[:JQ!%GgF!sd;QQ9\!#Z4a!#_N':0O!#XO0!s}f:SQ81!#AA1!s}C!#@iD!yVA~!#Ki/!sr+!#Zj2!#A=z!#A4$i3<5__x!%{#$3<pB!%&zR!s%79i!%^J%1YQ:Vf4!#Y$%!#?R$:Q1\f7!#@f%fO2S:gQ:V!#@M-!#Ai%8O2S:h!#r_/Q1gf:f6!$fS%f:!#\,/Q:!+VV&=Q::O2S:i!#Ag%j!#Ag-=O2S:kQ1WQ:i!#\2/!#Ap$?O2S:l!#Ap'lfCO2S:m!s3&EO2S:n!#[U$f8f<!#[N%!tF&>!#9'$oQ1\f?!uX&pO2Q:l!t=$]!%Ks$WQ8z!s0%!#\C&=!#]S$q!tK%r!#\IZ!#B?}3<pB!%-|\!#B3=!#\X3!#B60fM!#B8D7!#B80K!#B8~!#B8~!#B8d!#\fv!%f$:!'&l'!s%%8KO1S:sO1S:tO1S:uO1S:vO1S:wO2S:x!sb&9O!s/'MQ79O3S:yO3S:z!#]G'{!t<<:wO1S:|O2S:}Q!sX-~!#C}&!s/+!sj4!tM+!#^t'8F!#^i$;0O3S;1!ss';!$8H3:}Q!sE+!s}=!tr$:uO2S;3!s:1sO2S;4!ut7!si%?!u}%;5O3S;6!%I+&!t\&7!t@&!te+!s/,7!vF4!%D#$!%jF$dO2S;8!vZ-|O1S;9O2S;:O3!sX0;8Q;3!s:64!s:59O!s:578!s:5:?O3Q7;!%KM-!v^9}!vJ1vO2S;;!s:'!wq-:@!sn7!xV+!xq9!#cu+!s$?!#{oG:C!#JB,:_!$==-!#{W,9x!#Ic-!#JG-;<!#IcF!#HlcVQ9bO3S;=!s-&>Q!%}:0!#B<G!#zd%`!#zd$;?O3S;@Q7BQ;=!#Fhb!tOF7tQ9SO3S;A!u2N!tn%!#vT'!tny!t`%!u{+!sSB>!t`R!#KtV!$B`$!$;L+;B!#g^G!#M/\!us,!%lHF!$&DQx!xRG!#g{+;CO7S;D!#P6;Y!$$3$;E!v/\7K!#g+$;F!sg[x!#fW$;G!sg[!$B2;BO6S;HO7S;I!#KJe;?!vt+J!tyDD!#N+e7~!#N++S!#O'f!#XY$!%q;5!srV!$'&$!$Cg'!sr+!#3;V:!%r{$!#51&7~O3S;K!#77M;K!vH+!$Cr+7!#P/:!#P3z!#P&AB!#jG]!%7>%!$vP%f8f5O2S;Lf5O2f0!#Mo'0Q:fO2Q;L!#OT'!s=$4f7O2f1!sM+1Q:W!&63$!sL/5f8O2!#PH$7O2S;M!sV'Q;M!sg$5!#Q35:O2S;Nf>!#Q31<f9O2O2f@!#Q''7U!t5'Q1\f<!#O\$;OO2S;P!$-3+!#Q2%!uS$QfB!#Q%0@O2S;RfDO2S;S!s=,!t{$TfF!sQ/AO2S;Uf!,UK%9pQ1\f@!tB&VO2!#mT+?f=O2fAO2Q;R!#Q%%BO2S;W!w5-Yf>f?O2S;X!$/L$YfA!sK%Y!v@,Y!sA$;XO2!#QIu!#QO~!#lnL!$/$>!#QD-!$/6?fMfNfO!#QcD!#Q^-!#lu,O!}[$!#Qc~!#QcL!'W<&!$bx5?O1O2S;ZQ!'WC+!y<$Z!$y1-!yA$+02If1ftf1!$b}5!,4|%S;[O1S;!#s`'ZQ;[!s>%]!$b}+!|A$^O1S;_!sN-^!sN%`!#ST%@O!$b}0@!sE%a!#Sf~!#Sf{;:!$b@+S;b!#QH60O3S;c!sH&d!sg6!sH%e!sH&f!#P;3!#P#&;9O1S;gO2S;h!tD/i!#Pv&!s/+!sj'!t=+!th+!s/,d!sS4!sn~!sn~!#PJI!s$C!#PjG9PO4S;j!#t1+m!#PI-!$MF6;!#QF$3!#QF+!#s_-;kO4O4S;l!#sbe!$fQ+;m!#L0w!#Q'&9`O3S;nQ!%=#/;o!sdBCQ3T!#A^&nQ9S!$5V'S;p!#Q[~!%E@%M!#uc$;q!s-&rQ!#Su[81!#Su%sO3S;tQ7BQ;q!#Cu'S;u!uC}9!#p_$S;v!u5N!tq%!$42'O7S;w!#S{wv!v%0!sSBr!tc4x!#S~|!#|f+;y!#S~~!uv/S;z!#T%~!#T%:!x[$!$W',S;{Q!#S_^H!#S_%!$UWC!#S@\|Q;H!#Pbd3T!$<V,;!$Vmf9`!#]v%!#T#$s!#Ps2!#7R]!#[N'<0!suC!$W+D!$VW,!zvW3V!#7q/!#7nF;!#^k+!#R'+S<1!#R@4S<2!#RG~!#RG|7U!#H#'f1f7O2S<3f2O2S<4Q1Mf2Q1YQ<3!#z}$S<5!#Qz,!#Qt$5O2S<6f5!%W5,Yf2Q1\f4!#Oi$<7O2Q<6!#R]0!#RT$<8f!#zF+3Q8IO2S<9f:!sR1;f8O2S<:!#RI$!s^$!&Fa'Q<;f7!$?l$!#S437!#Rq%!#S1->!#S1%B!#S1';T!t5&7Q85O2!#R|37O2fD!#Ry0BO2S<<!#Rb09O2S<=!#Rb$!s:'CO2S<>fJO!$@&&!s_$!0^|$YfBfAO2S<@Q1\f>!vI&AO2Q<>Q<?Q;W!sn%f@!#~4$MfAQ1Yf!sT$B!$@^%!#R]}!#Ri~!#Ri[!#RN$[p+05W!$@J'!#}G-!#S0'!+$?$HO2S<B!#Rl+DfGfOfPfQp+03Wp+03Xp+03`p+04=p+04Ap+04Qp!%|D&!#Rk%+05O!#Rp%Q!~+$!%7h~!%7hL2O2i3=2Hx!~~$=!~`$J!-46$5?Q9D!%v',3e!&2P&!%v>+S<Cg03:bS<D!%ha+@!%7D0!#S`$<E!#SO,4Q1u!sV/!#Sl/4S<!'xi$n!sC%!s`03S<G!s@+!s]03S<!wq$IO2g03;=!sI$!%PE&!sj/f5!#Tf5!,c+%S<JO1S<K!#Sy'Q<J!s>%L!#Tf+4O2S<MO1S<N!sN-M!sN%O!#Tf%?!#Tf1!u|&P!%E:~!%E:H9!%E:~!%E:S<KQ<LQ<NQ!vX0!vF~!vF=!#WY%!%mPT!#mO,!#>yD!#ic'S<Q!#>%HS<R!#<U&TQ1Wf1Q8f!%DW6S<S!%TW'V!#`g$p+05M!%Da~!%DaRS<T!xa~!xaW!&2~_3X!x1C!xg$b!#=Q%!~a$U!x$/f!'Po%5TO1fGO2S<V!sd$!ws~!wsOW!}V~!}VZ!}\9!#\7/?!&ta2>O4S<X!#[}_!#yF$!$%-'!~PI!#u{-3VQ7t!#Zf'!#I[TS<Y!ux09B!#F;%!%Z8%<Z!#HK$4!#CW/!#BU7S<[!%ZL-T!$?C'!#3<,L!&%Y~!&%Y>!zG9\O:Q<DQ<FQ<Ig03<W!#>z7!zl~!zlT9gQ!%9809rQ!%8zXVO!$yS5Wp+03_p+04<p+04@p+04Pp+059p!#EK&N!%8z~!%8zY<WQ!&,x$@!&h{-!x30p+01!#3~~!#3~R!#R_%!%kDU!#]';!$-z93!&X;/!%kxD!#T|%!#TO%uQ1{f1O2!%l,1!#MP$f0Q4@!y\/4@!#>U~!#>UR!}o~!}oT<RQ!#B#$!}375K!#B+~!#B+T]!#=7~!#=7n!#<mh!'1R$t!#mi$<^!#<{^<^!#<{__!ud01WQ8fQ1\f3!#YL%S<`Q1WQ!#='%Q<7!#=+Faf0!#8R-!#=3+!zH8J!#=8~!#=8TbQ<WO:O7Q<DQ<GQ<Hg03=op!#T4;6Q!#J%~!#J%T8OQ8PQ!#HM~!#HMTcQ<\O9g03?X!#;z@fzQ<]Q<bQ<c!vrtkQ1dQ8RO2!'Y++!s4$!#[S$8S!#au0!'Y%/8R!'Y%2!'X~/!sb0!sC$!$Z\~!$Z\D!&s#&;;!$Th'!$W>'78Q7:O3O3S<d!$+z&<e!si<:xO3Q!sP-!$&j&!s/,e!s/4!sJ~!$UJe7l!$Tg/<g!$UM-!%9Z-<h!$'a3:Df3!#NP,;Q!$x2H!$w;fCO3S<i!s-&jQ!$w>L!$od%I!#9k%:!%Q3%<kO3S<lQ7BQ<i!#r6'!#zUY!#vUFS!$GB$<m!u2N!tn%!$-b'!tny!t`%!u{+!sSBj!t`R!#Gc:!%T|A:S!%}i00Q19O!%>=+!$$Z~!v$,!$$Wt!%>eB!x_%!%X\E:N!$UT$<n!tqE!$U5[:J!$U5$<o!sg[QQ;HO7S<p!sgC!#eG@!$$v$!$SNg!~m&0Q3V!$Q'$<k!s}J!%GGD!~eGb!tG+!$Tzh!$&9%!%qc'<q!w1f!ti+S<r!{gD!&PcI!#jT%!~0-3B!~0/8!s$A!$UK~!$UK~!$UK$7!#gY$sf1!'I1%!#~4$9Q8IO2Q<s!$$r07f3!%#61:5O2f7!sL1!%AR$<tQ1gf9!#aq$u!$%@+u!sj$!+|B%uf>Q1Mf8Q4|!$$^/Q1gf;!$';$v!$UI/!$$A$>O2S<!1fS$Yf>!%#X$<x!$%K3>!$%y$S<yO2Q!$U5$;RfFO2S<z!s3&HO2S<{!#j\%?O2S<|!s}'!u^$!%#&,1Yf?f<O2f>!$U0%M!$V?&<}!t?$z!s3%~Q1Wf@!#F63!s+z!$%,~!$%,<z!%#S=!#bH2[p+05X!#g%'XO!%#a1VO1fPfQfR!$$y'Yp+03ap+04>p+04Bp+04Rp!&~I&Lp+05Mp+05Np+05Op+05P!$%0~!$%0@i3!1_5%31pB213>i3!1_5%3!&J#$!tJ$!$%R7:!&2A$i3@2H!~F$3@p+01jfs!%^+~!%^+~!%^+67Q1CQ8KO2S=0Q7;!#Kx&=1!sP&!s/~!s/J!#L%W!%^_6!#KJ-:Q!%^JH!#=TD!#Klb!&wy&=2!s-&!%D+T=2!#KP~!#KP&`!#KP$=4!tnT!$B`'!tny!t`%!u{+!sSB3!t`R!#J0\!t`+S=5!&;o_!#Lz;:LO7Q!%`@h!%_yD!%_,D!%]xD!%C`D!#Dhl!%g+%y!#DXC!#DRz!%^:v!#DL-!'&U$=6!'fW'!#DL&:5O2Q=!$Fl-<t!#DF&:g!#Cd%!#D?'9!+&t$gf3f4O2S=!%]S'Q=7f4!t%%!#D'14f5O2S=8!#BM%2]Q1uf@Q!%D=&:kfA!sZ$:mQ:n!s8$lfG!to+=f<O2Q!$E>$w!#C/%=O2Q!%^H$!t0$Q1gf=Q1i!&lg%!%C;~!%C;V!#BrQ2xQ4y!#Br:!#Bm5!%^S/!#Bm%p,2spfD!$p\+!$pWE!%xw&M!{6$!$pR~!$pRMWQ4tQ2DO2e!#A}~!#A}W!|u&!$=YT!#7_P!';$B!#:A$!#ZlE!'9FB!so&!%Wm-S=9!#6<H8q!sb1!#5|L!#5L%S=:!vt1!'8s-Q8Uf1O2S=;!'8l2=;!%PI'S=<!~o$t!'8fES==f0Q:>!t,$N!&&j$=>!',$/2!#v/~!#v/Rf3!$yD+2D!$y+1!2Xe$2S=?O!$y$%Jf1Q;\Q;]Q;_Q!$x'/!$wq~!$wq}:x!#K3-@!#Ie&!s/~!s/I!#K3HS=A!&'m@;Q9P!%FX-D!#p1/=B!#p1,<gf3Q:`O4O4S=C!#KVCU!#F-v8yQ!$l#-!sSB1Q3TQ8!#`z&O7S=D!#IMw!#cu$J!tcH!#Kj$7JQ;?O3S=E!#M,1S=F!#M0}!%J=%=G!u#N!tq%!$qJ-=!#Pyw!tc%!#M3P!tc/I!z-Z=5!%mf$=J!#Ldq}!vvG!#<'E!#JZE!+Q5+=!&aX%=LO7S=M!uIC;!&HP[K!#pI$=N!t1D!%Ev`!#yT':!+5~%!%F%+=O!tJD!%%&C!&`JD!#O+,!wgW=2!#4`/S=P!#4cF=!#xW+!#Ou<!#mK~!#mKFS=Q!#<OV8!+7U&8|!$o7$Mf3Q1YQ8|!';B$=R!#B2$S!#PR/2f3O2S=Tf3!+6s+:XQ=T!sS%U!$p<-6O2S=Vf<!#O/'<Q!+77&O2S=W!$p<-7O2S=XQ=8!#P[+!%EX$=Y!$p6$S=Z!#Pa/5!$r<$f@O2S=[!#D\%!$QZ%f?Q;O!$o}5?!+98$O2S=\Q1uQ;UfEO2S=!$pb$UfGO2S=^!s3&IO2S=_!sw'!#m=$VO2S=`Q;RQ!#mo$8zf>O2S=a!#o3&g!%CO%=b!tg%cQ1Mf@!uE$b!&28$!%CC~!%CC~1!z$$d!#Q`a!$oi2Q<B!#Qc-!$oQ,!$oL;!$oG4!%C9~!%C9QO2p!$o?6!#Ho$3e!#lw~!#lw~!#lw5;;Q;0!#H_'!$8[&!s/b!%l?4!%hT'!%l=2tO2S=f!$;t,!s/$8F!$<7&MQ:?O3S=g!#HV-!t|&h!tF'h!uL6!sx+;5O3S=i!s\+j!sS4!%md&=0Q=i!t--k!t-'!s/+j!s/4k!$;jh!%@E%=lf2Q:E!$;P-@!&NS-!&Nj,!#o+G!&4/~!%=J$!%Yz%=m!s-&nQ!&}</=!%?YA!%bd$=m!#C=+!#H}~:SO3S=pQ!%j$R!#G@/q!#H}wp!u~0!sSBn!tc2!#ELY!#G1E!t`+S=r!#o2x;CO7S=sQ!''NF!#o5D!'&MD!'%kD!%f2~!vy$!$5L$!&NQ+=t!su`!&i:%!$6C'=!%F[+!zIW!$X?$!'gE-7t!'g%$=vQ7!%J2+!zbBvQ!%e96S=w!#HH~!#HH2!#qAs!&6G'=Y!%dU0fO2Q=!#pp37!%9P1:WO2S=x!#pi%!#H2,!%e#%!&i~$=y!#Gd+y!s8%z!%9O%!#Ga-7!#r0$S={!#qD/!sy%5Q1\f;!%7A$=|!#Gk/;Q!#q]+1uQ;T!&Q8$uQ;R!#qd&9p!$5z$84Q<}Q<~!ty&:r!#qZ%@!'_K$=}!#q]%!v0$}Q:qO!#qj~!#qj~!#qj8!#G#6!#qM+!#qc-!%cF4!#qj~!#qj~!#qj+!#P?'!%77/2Q2D!z^&jQ9DO2!#r1~!#r1Z!#SJP!#FFC;:!#FO&}!#FX;7k!#F2&OQ!#F,5!syE!#GA'!#G6+!sy-:?!sy4S=!&0m&!s/,j!uC<!s/6j!s/F!s\/!$6QX!&T>5!,6d-3Q!&1DH!#FKx!#B&$!$Z{R;?O3S>0!#F:~!#F:/3!#F:%>1!t|N!tn%3V!tn~CQ!t`%!#F7+=o!#Ee[=r!&puu!#g^B!vC%!#g^-!$X2h!$WkD!$WLa!#fH'!&$]&!#fH'!u3Dm!tG`!&S,%!$Xm3!#C`8O!$SS~!$SS{!#Cm-!$Rw/W!#Cm52!%Tt&!s6&;!#dM$2!sL13f8O2Q!#Ca&=z!'GK$Q1uQ={f?!#CF'A!sU&>!#d%/!$RJ&<zQ<{!sH&?!tA$;V!&#x':]f@!&m?$!%T2$!#fn+Yf?f@O2S>!&$O$!#CJ$B!#CJ$>3!#CJ,>3Q>!%TI~!%TI$!$R<~!$R<8!#cf=!&Rd=!#Ck3!&Ri2!#CfM!#cu+!#Cp&P!{k$!#Cp~!#CpVE!#Cp;EO2O2ep!&pH&1p+050p+04op+04np+04mfng03A<S>4!,lT&^p,1K!#dg$fj!#DU~!#DUQ!~G&!$7ZU!$DuI!#tX%!+46W!+3q$=6Q!+3f8Q!+3S~!+3S>!$=0:2^!$=0~!$=0W!xNF!#YJ?~Q7B!#y-+!x&N1WQ91Q=;!x#$!wy,9!%XL~!%XLR1WQ=?Q7ZO2eO8Q!}c'!%0>&!~b/p+04A!xE~!xET!%;m'!#72-p+05L!%??~!%??S!vP~!vPTYQ!%N70!#:i3p+05K!$@t~!$@tR!zS-!%4&/!#W--fV!zU~!zU]!'G~65J!zZ~!zZ~!zZ~!zZ'_Q!%?e7!'Ki;5I!zf~!zfW<CQ<D!-bw+!%mL0!s>,!%mJ0g03BHS>5!#6v0!sb/!#6v$!%ht~!%ht~!%ht,!'@qD!#p[,!#Tr:xQ<QO7O8S>6!#A~O3bQ9iQ1u!s+$Wf2!#Nl$3O2S>!%G@,S>8!#BB4!%iI69p+05M!+8b~!+8bS!%C2%Q!yb'!%C1<;!%X&~!%X&X1!+^/m7x!+]]0!y@K!#V@%!#Uk+uQ1{f2O2Q!y+7!#Q1$!%W|%!%M564@p!#<;~!#<;V!y:$bO9O4pB013@O!-H3O5CQ1fQ2:O1S>!{f$!-oC55!-oC1IQ1<g03CgS>:f1Q!4;`+!z\-!v[$@O1O2O1S>;!+w]+<Q!s[%eO!40C$!ti$!-;O6!-n?5!sR$?g03DQQ1j!$X[$><g03EgS>=!u4%>;f4O3!-<T&5`Q1wf0!sT&4S>>!tV$!1M^,+05Bf0!14k'!s?+f2!15%,S>?!tV-J!/&4$f0O2S>@O2!s$/i3A4me!41S$3AO2i3B5regs!s7%BO!/7TO5DQ!w[%B!w[6>!w[5!vy&!44L$m!44L$>AO2S>B!wg9A!wg'C!wg4!45++>D!wj<F!wj;Q><Q!wX%BQ>Cf5!wX,!wH8C!wH/!w22!w$3!vx'!vo%!vmP!2,i%5!2,i55!2,i[i!wo$!-Dw1!2,i%5!2,i,!0ggAif0O8S>EQ!-ED/!-?u&8!+YX%>FQ!-EUC!2-G,5!2-G15!2-GB5!2-GS!w?HF!{-&!36%55@!{-7!zn:C!zn'G!yc&!zY=H!zYEDQ>Gf7!zYBE!zYV!v1GG!v1&!-{;12p+05A!~992Q>A!#6i:D!v8'H!~$22!~$,!vJ31`f4!$-d$!vP$I!vPEEQ>Hf8!vPBF!vPT!}{P!2,O%5!2,O55C!}{`!2,O15!2,O%5!2,O,!}V2!}EG!+I7$>I!ss-!}H/!2,RB5Kf!sf$J!}KO!v^A!z7%!v^24!v^6!yZ'4!z7+>IO1S>K!yz24!yz@6!yz$!u73!yq3GQ>Kf:!yqBH!yqN!uy>J!uy&!3?H15!wf$f1!uy75!}2>G!}2'L!v625!v6@7!}2-L!}2EHQ>Lf;O3f1!#@i-1!#@i&!vL6I!#@f73!1S6:5y!v]0!}JO!2-6%5!2-655G!}J`!2-615!2-6%5H!}J`!&At$>M!ss-!}J/!2-9B5O!}J%N!}JN!vX:L!zI&!0iW17p+05Ff3!zI78!}D,MO1S>O!z428!z4@:!}D%N!z'AKQ>Of>O3f4!z'/4!z'>L!z'86!z'<x!sw$!}i5!u=+9!}$>K!}$'P!ur29!ur@;!}$-P!}$ELQ>Pf?O3f5!u{/5!u{>M!u{87!u{A!2Z4[5!2/s%5!2/s55K!},`!2/s15!&JN&L!},`N!},%Q!ss-!},/!2/vB5S!},%R!#;QN!y0';!ye>M!ye%!yb2<!yb@>!|V%R!yYAO!}]$QO1fBO3f8!y^/8!y^>P!y^8:!#QH/S!ya68!|\<=!uC@?!|#-T!|#EP!ve9O!ve%fCO3!4lF$!ua'9!ua>Q!ua8;!|AA9!|?Z!21a%5!21a55O!|?`!21a15!21a%5P!|?`R!|?%T!ss-!|?/!21dB5W!|?%U!|?W?!yH@B!{e%U!y?AS!{e$TO1fFO3f<!y&/<!y&>T!y&8>!{e0V!y,6<!{c1!u%2C!{K-X!{KET!{K9S!{K&GO3f=!uG/=!uG>U!uG8?!{KA=!{IX!23@%5!23@55S!{I`!23@15!23@%5T!{I`V!{I%W!ss-!{I/!23CB5!4SuS!y'1E!y'-Z!y'EW!{7$WO1fJO3f@!xn/@!xn>X!xn8B!{70X!xq6@!{50!tV-X!z[9W!z[&KO3fA!tk/A!tk>Y!tk8C!z[AA!zYV]!zY&[!zY6W!zY`\!zY2!#p#&X!zY`Z!#_/,X!zV2[!zVC_!zVS!xL-Z!xL9Y!xL&MO3fC!xL/D!xL>\!xL8F!z90Y!xO6D!z7,!t3%E!t3>]!t38G!yYAE!yWTa!yW&_!yW6[!yW``!yW2^!xe&\!yW`^!yW-\!yW2_!yWCc!yWR!wl%G!wl>`!wl8J!xy0Z!wo6H!xw'!sv2a!sv8K!xdAI!xbRe!xb&c!xb6_!xb`d!xb2b!wp&`!xb`b!xb-`!xb2c!xbCg!xbR!wW2c!wW8M!wWALO2g03FoS>[Q16!sh$1!#Te$!#J^%6f2O1f!/7w%IQ1CQ5vf3f2O2!s/%!u%$S>\!t&%!sI,!'U?$!s/$0O2!sc&6f3O1f!4tk,S>]Q>!-_X$6f4O1!t$$!sB&g03GMf2!tJ%f0n2001!,ap&!s-%0i3C2b!v1$3Ci3D2b!+%N$D!s+$3Q!uJ4>]pB113C!s+$D!s+$3f0Q1;Q2;Q>9!,J:%5vQ1;Q>!#K,$!$+>$i!wr&!50j$2:!56&&;Q2:O2dO3Q1<eQ>9O3Q97Q1<Q>9!we$!{<9hf0p+05!0Mm1S!yW$f!#T}$O4i3E1b!u?$EfJQ2;f0O6!sw;!/Jb%5!/Jb1Rp!}^$N!|5'!#9V$f!#9V8e!#9V%YO3Q1Ag03H1!{VEf!#CF$^!,La+Z!#Z9$_!{a&S>!{A%!tt%>^fZg03IEQ!s=&O2!&{>5f!&{>%>aO1S>bQ1!&zn&>a!s>%c!&{>+[O2S>dO1S>e!sN-!s7$fO2S>g!$/3%fO!&{A0!u/&h!$6'~!$6'9!&e[k6=O!$,u0=p!&%v&Fp+04cp+04!w@$7p+05`p+062p+065!&e[~!&e[Y>bQ>cQ>eQ!wy0!wgt!w[/!ws0!%;;l=0Q9t!$q;&>!'Qp&>i!$p0-!%7V7!+wB-m!%740!'Pe4:!%[S$!-hc0:C!+_W/!/$1P!$RRA1Q3[!&@FL!$7/:!+v\BMQ7!+BDf=s!$laZ!'th%!+vyfH!+AzG!,7&\|Q9^!t-E!$m>E7CQ9S!$m>Q!'EkO!%2qE!+u6,!$m8~!$m8-!%S:C>j!$m5TIQ1Cf2!#mK%f;Q1Wf8!+uM0=Q1WQ=!&?a,f>!s8&!+@,-9lf@O2Q!,4P$:[fDO2S>k!$lL%7!$lL$OO2Q9mQ!,46%Y!%2t$:O2S>l!,5v$!+??^!%/~~~S>m!#;H-!+t`$!+tUBZp+06;!#;K,!#?Z&q!#?Z$n!#;]5fp!#;Z>61!#;U-I!ym$!#;U~!#;UKg03JWQ>^Q>_Q2G!s/&!#;i~!#;i,!$dn~!$dn%d!%=U/!$dnQAQ9AO!$dn/!$YQ&!xh0O!$e&~!$e&R!x%~!x%Y!x+6!,f4-!#7VD:!$itN!s+$!,ee2Q!,e_$S>oQ>o!x?1!s+$kf0Q!~28O!,[u~!,[uR7O9Q2?!#L>&f0O3g03KkQ1w!#MTD!2Y~$>f!#MB'pp+05hf1!$C8$f0g03MJQ>p!s6%!-Ei$O3S>q!t&E!/me&!#5y%\O2S>rO1S>s!t<&f0O!&S$-!sg4i!#M8$t!#jA$Mf1Q1YQ>t!sy,]O!23k%O2Q>qQ!3KL$S>u!s{$Mf2g03PAS>vO2Q1WQ4t!%%&$f0!t@<j!t@%w!%FS$!'YX%>w!t@,^!t@-!#PE4k!#PE&xO1S>y!#Ou,x!s>%z!#PE+`O2S>{O1S>|!sN-!s7$}O2S>~!}\&k!#PE1!-84$?0!&%U~!&%U{!%>A4=0!%>J&8Q79O!%>=-!sc4;!sZ,;0!sM-!#LCA!%\W';!,^M0;<f;!s1&!'v\&;Q:^!#Kp$!#L]4!&qa0=BO!,]~z!%~1&:SO3S?1Q!%ZlL3V!'u7+?1!/N',Q!yK%2!&l`M!t7@?2Q3[!+b%5!u}n!,-'/!&Or$!t<'!%<4~!%<48!wZ+9yO3S?!&:#0S?4O7Q=!/N&E!%|-D!%{gf!&K5~!&K57!%B6V!zi%!vb+Q9Y!%zZ:!%<L~!%<Lx!#9T$<t!+?6$Mf0Q1Y!&K1%!#Mr$IQ1Cf;!$@&&!%X?'8!,\G%!,&z'f?Q!,&Z&:Z!#|{$!#NJ%BO2Q>!#NW&FO!%=1'f:!#NT'l!#NW%!#;R$!&?7$Q:ZO!%;Bh!%;&~!%;&>!#<x'vO2O1S?5!+g#M6B!#O&'@!#O&'fJfGfup+04Cp+04Kp+04!0+&$p+05<p+066p+067p+06:!+fi~!+fiY!xN%3Q!#@u,!y]$e!{K$=f0O1!#AS%2O2S?6Q3c!sZ&4!sZ/4!#AQ$n!#oH&!'3`$if0O1!#o^,2110!s3&!sF%!s+$J!#AB5g!#AB%?7O1S?8!#@r+?7!s>%9Q2aQ>rO1S?!-8:&>sO2S?!-%L&g!#A01g!s^%<!#A0~!#A0D!~W?!#@?17g!&CS+!#@4+!#eO8Rf2Q!,]D6!s+%n!+a8-!#?p/9!sI'm!/$`R!,E8[=5!,vl^7K!,Ev^:J!+/a^:Q!',[G!&`>~!&`>T!,0D%y!#b{~!#b{12!+}#]!,?/'8gQ=6!&|g&uQ82f<O2Q!,X?$8!'~<%W!#ag$8O2Q::O2Q8!'||&!&`E%8z!&`O'!-XV&9!&^=g!#:]Y2!+z-B!%NCI6>!#:$'<O!&]a1p!%Mx&d!#:%&58!#v6'3!#:-$!#9|$!#9:$!#9|~!#9|KS?=Q93Q?8Q?9Q?:Q!#7k/!#7Y~!#7Y@!zR&!%'LT!&[UK~Q7!-mGl!&Zw$=R!-l_H:>Q!&Zi1[O5S?!xr%!#]1~!#]1Mf\O9i3F3AGW!sK$F!%$`-7RO4S??eQ??g03QTf1fQ!s>%f=f0f9Q!yk~!ykXQ=:Q==Q!w%~!w%U:!$8,0GO3S?@f1fQO3Q1CQ>qQ?@f0O2S?A!#_R+8j!#_:/!$}4$2S?!+a^$>!5DS&2^!#Db$C!#^J%j!#^}/8j!#^e+!s`&!#D54!32D%S?DO1S?E!#D5,D!s>%!-oJ'?faO2S?GO1S?H!sN-G!sN%I!xj&l!#DD1l!sE%J!#^N~!#^Nl!&^_,!&]kf!&\PD!&[#D!&YVD!&X;D!&WtD!&Usf!#Xkf!&Tt~!&TtN!&TGH8!+TB,?KO8!s$=!#Xt~!#Xtx83Q=SQ=UQ=WQ=ZQ=[Q=\Q=]Q=^Q=_Q!&Q5'!&Q'$!&Pp'gf>!6>/%O!&Pp~!&Pp~!&{Oc6C!#Dl'AO1Q1UfJp!&Pl/{f|f}p+04Dp+04Lp+04ip+04mp+05=!#Wt'8p+06;!&Pl~!&PlXp!#W_+!#WU$!#:+'!0,t$f4!#:%'!#WU81!#WUB1CQ?A!s},1O2S?L!#;U%!t$$S?M!x~-J!$Ko-f4!$Kl,S?Nf9f1g03S:S?O!+Es%!sv$P!#sf5!#qs%Q!0&c$1MQ?PQ!s4$1WQ?QQ?PO2!sA+!sq%!tZ$R!sq6!#;>%S!sc&SQ?RO2!$Md/nf3!tv+f0!sy,3O2S?T!sy6m!sy%UO2g03SaS?VQ1@!$HA%o!$HA8n!sY%WO1fbf4O4Q1@!vG,0!$Ns'0125S?Xf3!sq$f4O1g03T=S?Y!t&%?Wfbf4!#>}5n!#>}&ZO1S?[!#>U,Z!s>%\!#>}+cO2S?]O1S?^!sN-]!sN%_!#>}%n!#>}1!u7&`!#>}~!#>}J!#65>!#\I$!-;C'!#\R+8!-U4[8Q7m!,b%-o!-TmB8!#\r/!#uo'!0+ZQ!#;W99T!0&f^9X!#]&G!#rtQx!#]A$!tB;YQ7y!#vIF!,]ZD!-9QD!-92,!-MG0!#>7n!#=}CB013:!zwQ1uQ9h!&I6$!#oQ,6!#oQ%:!$+0'9i!&j`$uQ9j!$sA$!#[o%!/{v%83!,X1&84fCO2Q;TQ:;Q:<!~,&>l!#[U~!#[U2!#=wBpB113:!$S%K!$R}:EO!$R}0E!$>D'Np+04kp!&$,%5?!#n\$+06=!#=f%!#<p$!#na~!#naL?[Q?\Q?^Q!#7,/!#6ss!$RxEQ>jQ!$C?[CO!$C?4y!#t5$a!ww6fx!wt@9!wt/!$C?~!$C?QS?b!ww~!ww0!%dyO!$>-A!#658!#MzFd!$-D3Z!#9qO@Q8`O7O6!#72Sn!#660Mf2Q9!#5:%9Bf4O2Q!6@G6!#4W3n!#Cc-KO2S?c!$Ma$!#C316!38p$?aO2O2Q?c!zq7G!%t,~!%t,S7O6!#FP/of4!#FP,!s]$=i3G2LopB013G!$jG$WQ?UQ?TO2Q!#H_'4O2S?dQ1YQ?W!#[~0e!#HY+dQ!s4$1WQ?eQ?d!#HY35O2S?f!vy85o!st%!3u3%!#Gp&h!su&hQ?f!#Hk061f6!#Hk76O2S?i!x-90!s|%j!#F90k!3H0$:f7p+01ff7!#Gm461!#Gm&lO1S?m!#GE,!u}&n!#Gm+fO2S?oO1S?p!sN-!uW&q!~m%61!#Gm06!t,&r!$?<~!$?<{:}!,9@,?s!sE&!,9{4;h!&xZ,?t!sN'!,7m3!sA,!si'!s{+!t+5!sn~!sn~!sn-!&XCH!s$C!#7z'!,8VD!#`/D;!&PIC;!&Q5+!+}s$!#_$~!#_$z7UQ<!63O%f2f8O2f3O!&Mh+!'yD$6O2S?u!s,%v!+}$&<9Q?u!#X5$w!sV&<:!#YS$!ss$4!'{$$!'3W$?x!&Nc+<!#|}$gf=f8O2S?!&kO+?y!s8%z!%?k$S?{Q1uQ:h!0Eq+!#Ip%?f:O2S?|O2S?}fC!#Iv+!6dJ$Yf8!#~I%!+I#$?~!sd+!t/$@0!%0F%1uQ<>!&kV$uQ82fI!t6+1NfDO2S@1fKO2S@!$#9&CO2S@3!t3&CfB!'{-&@1Q!s=%8z!->s&1W!,Pg$Q1MfBQ1YfAQ1\f!0Vt%@4!#b\FS@5!#KT[!s+5!#bq~!#bq8!+}=C6H!#G>'FO!+}=;NO2S@6!#?F+DfGfJp+01Ap+01Bp+01Cp+04Hp!0Hk&Qp!&MD%52p+05Bp+05kp+06<!#GV$+06@!#G[%R!}W$!#@9~!#@9L2O2i3H3Lo!%{/$H!#?q'kQ?iO2Q!#_2,6!%T48!#<2%@7O1fef7O4Q?Xf6!sV$f7O1Q?Y!sb%@7fef7Q?mQ?nQ?pQ!#=&/!#<p~!#<p:!$~MmH!#RN1!y,F!y$0!$~M~!$~MR!wg~!wg/!#RS~!~;3!#RS&|O2O1S@8!w|6f{!wy?!}{%@!#RS~!#RSX!|]~!|]S!#_EQ!s%-!#Br$!#F,-!#F^'7:O3S@9!#F;&@:!sS3!,YW+gO1S@;O2S@<!so':!sf&=!sf+>!sf&!s/,:!s/4!sJ~!'>Sj!s1%!-Lm$!uN$?!-~=/@@!#j>-mf<!$`m%!#j91!#jo&5Q:CO4S@A!'?9-<!#j<P!,G2D!$\WE8dQ9`!%%D$!'b[,!#h/A@!tGatQ3[!++-+!#kOY!uRG!'61${!'AF$@B!s-&CQ!-+i\!0M7%@DO3S@EQ7BQ@B!$cnK!u@]7M!$ey$@F!u2N!tn%!0ln'!tny!t`%!u{+!sSBC!t`R!$iKW!-+i$!vB+!0pxz!$g\$!up,!%4mF!#s[S!xOF!'e?E9Y!,W<$@G!v%y!-p2-3AO2S@!0R$&S@I!%6vG!ux=;HO7S@J!u,~!u,$2~!1<-+@!1:H;CO6S@!$kDE!tEC3T!{l,S@M!#7ne7C!#7n'@D!#6XI!'GbD!'G5D!'F`,!#j&P!w$:DO6S@N!#kSF!#:^'!,6S,S@O!#j}$!s$E!#Zb|i3I5__x!1RC$3IpB!#{ty!s%/WQ1Nf6!#YY'8ff7!#[&%1WQ>7!#ZO$IQ1Cf6f9!0pq%WQ?z!#Zh/=|O2Q?yO2!#[a,f=f:!0[=%1WQ;P!#|^%!sE%:oQ?|!#Zv+|!sQ$!/J_'1!,Y:+>!0y_&!#Z|,A!#[E$fE!#Zv'<=!tB&9!'&j$!'h;29O2fG!t+/NfEO!#Zm'84fK!sA/FO2fMO!#Zq&EO2S@P!t-&?!/L#$\fE!-r1&;RQ!sD%8z!'HQ%fTQ1MfD!#j}$fB!#[Z$Q!#\@$!#p}6!s+~!s+-!#Z|e3IpB!$#|M1!%-;56!2>=$@6O2!#[PL!#P;<@8Q@6!#P/6DfGfJf{!#[KjU!~@$!#t^~!#t^[!#ZW%!#t^0p!#[e'!0aX'00211126!s'$!sL$!%`S$G!sLC!%d:$!'je'1<Q?N!$<,+U!%c~:97Q1J!7W&,p+05iO2!s;$!1r_Qmf5g03UNS@R!wj$g03W4S@S!%7O$XLS@Tp!%3K&!$@P&g03Z1S@U!7yQ,!s-'f0f0Q2F!s2$n10112J!un$01260!&h@&k!z,'5iO1O3O4O2O!#k&$5!uQ$DQ4FQ1Dg03[MS@VQ1yg03[iS@!#xI&hO1O1S@XO2S@YO2S@Z!0/[&D!%bu$iO!0/Q%S@[!sy&@XQ@[Q5}!sM%Q@!tX$h!%g8&g03\IS@\!$>V+h!#`[$]!s5-3!0cH+!sk$!u=$!sf%O1!s?$Dg03\f!s9%Q1Z!%hS$Zf0O!0}J&D!%g1$g03]!7^G$2O3i3J1y!t}$J!xv%S@^!t}$]g03]!7Ad$!tC%CQ@WQ1Cf0!yF'Z!s:$\Q!7A2$!s<%g03^K!u+,!s0-!02U-!uU&_O<!s4$!sL-@_O<!$Bg5j!#yx%@`O!#y0+Q@!23i$!#yr'_O2S@a!sH0!3=e$!$,[$jO!$B[0j!sB$6vQ6wg03_8!$Zt1!$]F&M!s>3!w#%!wu/!#{M$@b!s5-3!#9n+!s:'!0jO$!sd&b!7a?$2O2!sp0!2}{%C!#[y~!#[yi!#[v9g03_Z!s-%`C!s-&d!1<V%Q!-_5$:O3S@c!#[T'!-776!#\[,!'RA&!s/,d!s/4!sJ~!sJ~!sJ_75Q@!-:p%@!#|>&!s/P!$$N-!s/&!'x]<8FQ!-eD+!w`+g!sz'g!t'O!'wv,!t'+:y!t'4!'y+&!s/,f!t=4!sJ8!$#8h!s$C!$dwM!#U8P!#P6F!-8B'@i!sVBVQ3[!sV/j!+<%Y!0W;%!%i4+\!#ZJGD!#^>|9W!/Z<$@kQ!+B~L!%A2$!/{2'O7S@l!tq~`!+Dq$@m!tqU!--]'@n!#`4ym!v%0!sSBk!tc2!'\6E!/3:[9X!,6'u80Q?4!{c==!-cD$!#]+\H!+Ci$@p!sg[K!-7%G!sd;NQ!#\rF!/~7D!{<F:SQ7C!#\E$!/1rm!$o<D!/~%,@j!#Zi~!#Zi@!s>$!#ZZ~!#XG%!#NF$Cf0f!#D{,f!#Ds-f0!#Dr+!/2a-1gf9f4O2S@qf4!'^:1:fO2Q@q!#Zn09f6O2!+D0/:WO2S@r!'{P/<8Q?!,2r%?v!'{7+;N!-4y0?y!-4s-fD!sz&@!+Cs8@!#[4$!s9%<<!$6P&<<!#Za&<<!#Za$MQ!-`]%@s!sx'!/4Y$\fA!#ZP'UQ!sD%8z!$8G$!vD$@fA!&7z,!s+}!$5|~!$5|%p!$Zv6!$qu$!/2j?!$q}<!,23,6AO1fCfDfF!$qx+Cp!$q}=5fp!$r&7!$5o-!#YD~!#YD+>i3K3z!7jK$3K!s?$cp!#Y]:4Q@Zg03aBQ@XQ1yO2O6!#P}$g03aaS@t!#RO&D!0[/%j!|c$!#V;,f0O1O2O2i3L1k!~J$LS@uQ@Y!16/$3b=!si&!s;'!0]-$!#VX$CQ@Up+05i!sy&j!#S+-O3S@vO2!s4%3S@weQ@wg03b\p+05!w@$l!tV$!#X^+!su&j!#X,8S@xf_p+05gQ!0`3'i!#WV,!ta0k!sj&l!sj+!2UP$2S@y!#Wz&!sm7!sP$f0O!0`p-!sI%!0`k%CQ@xO2S@zf0!w3&!0_-,!uw$!u2'!s\%3O2Q!0`x'j!s<&!sK,!0`x$DQ5~f0Q@y!$:~%!v}1l!sU&m!uB+k!#TD&!s_$2!#WZ&33!#ZT$kf2O6Q5~!&FZ$kO2!u`$C!tS&m!xr,n!xr%!%jh%S@{!sL$!#77%6<Q1Cf3!tS&n!sY&o!tS+m!w[%|Q1NO4O3i3M1z!tT$M!t=&!su-!tI&n!tI,!sn%f3!tI%!w8+M!#YS%@{O2!tP&2Q!{-5!so5!{-&!{%'}Q@VQ1yQ@!$WL-1S@!#u^$1NO4g03dBQ@}Q@~f2Q1N!x|,l!vv&3!vv/Q@~g03ek!sr'6O5!0ez'@{!ty,U!w%&!v~-!sY'3!vH&eg03fI!yL,m!yL+n!y6%lO3f2!}5$g_!sJ,p!xy-nO1f2!1Cz$!'1_$lO2SA0Q1M!x>&!#Zl/A1!1Cy7f2!sS'!#]g&f!4y]&5l!#[2,!#^,-!sw$O<SA2g03i1SA3QA0QA1QA2f0O4!s0$3!#3%0|O2SA4!u;%!1^o'ZQA4O1SA5!yc0A6!#aP?@^QA4QA5!t`&A5!tz%m!sj,!tz0m!tz%f4O4QA6!$Zk5!5>O%SA7O!#_O,A!8]C$2af5!s=-f!3Of$!#`/&!x++!$Z_$Xp+06!0Tn$60O3O2SA!2&8-QA!53M$!$;V6a!~J/64!sr&5!x1'6!3Ql$2SA!1+u-QA!3L$$!&'n~!&'nT!#HVU!%p7%!#U+'A:!#G@'A:!'T1O1M!0ej$Q1M!,3?$!#@\4f!-9C%6!u7$ZfM!&eT$!sy$!#pF~!#pF3i3N5cstr4pB213Ni3O!s5$!#>3$Op!#>,9i3P3Lt!#pL$Pi3Q3Hj!s3%QO4!ux$!#ez$!#5l&!%ik/!#7c6!$T'$!&r;$QA3Q5~!'6z$n!#E{%Zf4!sV+!$dQ$A;!#3O84!sS'!#3O'4!#3O&n!sg,!}S0n!}S&2O4QA;!#3;3!{s$!#oN%!|q%Z!u7&!{s%<!s4%!#3V-<O1SA=!sO/SA>!#3VC<QA=!#3V&=!u%%o!sj,!u%0o!u%&6O4QA>!#3V52!#3V&!-LK-QA?!#3V&!#3m-!8j1%!#3V43!#3V'4!#3V$2!uh%!-{/-QA@!#3V,3O!$gi0!#hn$!#3e76!t%&7!#3e'5!vp'A!t-0A!#3e~!#3e6!#PmV!s%%!#e}1@<!$hR,AB!sE&!$eH'!sN/!$hR+A!/Qa<@!6f:$!sz-D!sR&!s/,C!t43!tF+!tO5!sS+!sn~!sn~!$hus!$Jo7=!/MO&!,vk57mf=!%5V5@@!2S4'!$Je&=!$KW%=O2SAE!$JU$O!/pHf!&'V%RO2SAF!#[~I!s}@AFQ3T!&'M~CQ9bQ!&->X9b!-xu$AG!#h9'!tnC!#hX~!,{;&AH!#hX0!#h'z!t6%!#h'+@!+Df\9T!/op^9X!/opG!$GkQK!#grC^!#gr`!#g1^K!#g1G!#go=N!#gof!%t4f!yyA!,6V$C!~\J!,tyD@i!ulD!#hP+!v];xQA:!,t-D!s$%!#hr~013Ii3R5__x!2p<$3!2,/$!&2Nv!s%$9lQ1Mf=f!2Z&'f5!&Du-!,+8&!#hE,Q<vf5!&2N%!#fP$=Q85O2SAIQ<v!#hp0;!sP$>!sP%<x!-vS%!$xg,6O!$xg%7O2SA!5p{%1YQAJf7!#iR$O!$Do2<O2SAK!$Dr3?!#ik$SAL!$Du-!%C-$YfB!,WH$8^O2SAM!sa-fB!$Dx$SAN!s<%@1fIO2SAOQ@!s6'MO2SAP!$x>%<@Q@4O2SAQQ<>Q1WQ@Qf@!-vc'!#i;$DO2SAR!tO$>Q1MfC!'+F$!#i=~!s+<!$DUk3RpB!$x_Y1ZfOO1!#i_RK!#I-'I!#JE'K!s[$KQ1UfLfGfJfKp+01Dp+01Ep+0!3:n$K!#io'Tp!+G:&5p+05Ep+05np+06?p+06@p+06Ap+06Bp+06C!#i~%!-C|~!-C|>Np!#Rp?!s>$P!s+$QO2i3S2HipB013S!~b$0O6O6i3T2Hj!sJ$T!sB$Ti3U1j!s1$U!#Q-+@zp!#f-$!#P`+@zO1SAS!#Od%!#hR$AT!#P`B@zQAS!#P`&S!#P`$i!sj,!#P`/i!#P`%0O4SAUQATQ?EQ?FQ?HQ!%pu/!%pc+!#O5/5o!xq&0!#TV/3O2SAVO1SAW!#O8,!'@m$AX!$zo~!$zo4=Q!1F\$!z|$D!#R/$!-v_~!-v_@!y_B!#m#2!#yy$[!wL'!#h4&Q1_!#g>&Q!w|HAWQ!w>~!w>7!#:j'!%HwrdQ!/9s-SAY!#?,'AY!#>EN!#<_,WQ9AQ1\f2!#{B&<`!#7P:f!+<o3!&D8$!yt/8!+5M~!+5M?!ytC!#s:$O;i3V2L!sk$3V!$P6Slf4Q!$P1$jQ@S!~i$Tp!#t%&[!s0'@v!$O3$eQ1!9J?'p+05cO6!t@X!':<-!%Ft&hO1O3O<SAZeQAZg03iXp!2/O^lQ?Q!#x/$fQ>yQ>zQ>|Q!&^|/!&^j~!&^j:!%0bmBO!%0b0Bp!&Kr=5ep!&Kr2!'01~!'01S!wg~!wg-!%0b~p!&PL/Q?5!wm6!&P^F:!%0S~!%0SY1!#l|&?S!#lu/?SQ>}!#L'%7bQ1uQ!%vl&7Z!#KN'u!8U7$S!&3`-p!40|%2SA[!#Jr$\!sR+!3MA'!sW,4!$#7$A]!sK,!3M>&!sK-!/F,$A^!sK-9!sK4=!sK%_!sK,!wc+!sK+2z!sK%`!sK,!xj'!&5u/!#H<'4iO2SAa!ui-5[!t>&N!s;$!2^R$SAbO2SA!um$dO2SAeO2SAf!v[%A\QAf!s/$]QAe!s/$^QAd!s/$_QAcQ6rQA`QAb!$Zc5!6?G%SA!&Ry-QAg!#m&/f!tK$h!sH0hO1SAi!#li&!#~y$W!$Y&2!%UQ~!%UQk!#l$'!/e#'!$XC-;!$Xb'A!,L54hQ;e!sE+k!#iY;!sA,j!t93!s/+!sA+!sn~!sn~!sn-!#k]}!/h20<!#k+1<Q@?O4O4SAl!&p|6<!/hB&!/h,$!%VRd!#]F9!/frQ!&pQr!'?tK!/ehD!/d?D!/b|[;y!%1g^;z!%1=^;{Q!%00F!$PED!%-m[7|Q@LO7SA!yz,!/[l6!#cY~!#cY+!sD$!#cJx!/[t$!/[a0!'t@%!$=4%=f7O3Q?wQ?xQ!%[g'B!#`|$?}fD!#;]$!%[9$@0fFO2SAn!sE%<>fHO2SAoQ!%[5$JO2SAp!sO$1fLO2SAqQ!%Yi~!%YiV!$}kH!#`69!#<{%xO2!#`>,!%Y~6D!#QK0!%Y~1fH!$}P0wf|f}f~!$Jt'Ep+04Mp+04jp!$}J&>p!'WV%!$Jt$9p+06<!#EE%S!zM$!$}E~!$}EL!#97-!'2o'!3[['!'2x&!#Dr&4SArQ!3[$$f1O2eQ>qQ6=!s1$!|%$!$|t%OBQ1Hg03k7SAs!'e}K61!'\n%o!'e}5k!'e}^60!'e}1!$4I&!$u:$!'e}H!%uL/!'eh-o!'ehA6!'ce%!{}-!$7$%O!'eh3fZQAs!vGD!4w[%5!4w[1!#VB$!'iF_!4w[1!$B?'k!#dq$t!vJKU!s^-!vJ'SAu!u'$!vM'1!'|-&[!++T,!'|I1]!#I{$!'\c$!veEfVQ<D!'ce:!4#Y%5!4#Y1!#fM$fV!vT^nfV!vT0!$Gi&j!vT%vO<SAw!t#$!+YvBVO8SAx!v|CS!t--!zH/mfVO3SAy!v|0Z!+_,,Az!w#3\!w#-!4$55SA{O2SA|O2SA}O2SA~O2f7Q<DQAwQA~g03kQ!#\%V!2kH%A!v\%6fVQAvQ?@f1f4f3f1!#^$Snf6QAv!z\%!8,3Df7QAt!8,-W5of7Q5!se$1Q58!s-&9!s-%4H!s-$!7|o0!sA%!7|m9!s^&!3,+5!s@%!#9y'O!8+u'<!&b,$Q5wO2SB0Q!+<r0!80&Gf9!zl0o!#Q8,3!v4X62f:Q57!s|/60!#o=-SB1!vN%!s-%9!s-%4H!s-$!vN2!sA$!vN;!s^%!vN7!s@$!vN6!uCU3f;!uC3!$E[/SB2!uC&2!uC&!89>$!s-$!uC3!89:=!s^&!uC8!8965Q1<QB0Q!+9k0f!8+|S65f=!uU33!#A3%1!uU%3!uU&3!uU&3!uU&3!8&z/f!7y`E!t40!4-W%62!t4%4O1SB5!7as'B5!7m'/f>!7mk:Q!s`%6!s`,6!s`49!s`79!s`&7!s`,7!7c0/f!#bV-!v]$1S!uo$!s]$8!7Z4,f>!sG$QB8!#9#$5>!s8-!+/{$!7C/P66f>QB8!7DD,B5QB6QB7QB8!7x~5!yv'!v~/!$YG%!$V5$SB!81l=QB!81j:!s@%!z8:!+8l/!s2%f!9~%&@!x{R6!t{&4!t3$1SB:!w\,:!x>1A!xx<!sw/7!sw&5!ut%;O1SB<!sz,<!sz4!y:;!s`$=!s`,=!y:1A!y::!s]$>!y:/A!y$&>!y:+!s8,!y:X9fAQB>!7JX/!tF$QB<QB=QB>!8#?9fB!v`H!6jT%66!v`%?O1SB@!u~,@!v`1B!v`=!s`$A!s`,A!v`1B!v`:!s]$B!v`/B!vN&B!v`+!s8,!v`X:fBQBB!v`2?O1QB@QBAQBB!7vs3!|w7!5,W%67!vG%C!|w?C!|w<C!|w=Y!|w>D!x:H:!tq&8!|m'D!wU,D!x71E!x7<!sw/;!sw&9!uj%EO1SBF!sz,F!xQ1E!xQ:!s]$G!xQ/E!x?&G!xQ+!s8,!xQX=fEQBG!xQ2E!#:p%EO1QBFQBG!7|K7fF!v%H!6mQ%6:!v%%HO1SBI!v%,I!v%1F!v%:!s]$J!v%/F!uo&J!v%+!s8,!v%X>fFQBJ!v%2H!v%&HO1QBIQBJ!7tz0!{W8!$_A%6;!uh%K!{W?K!{W<K!{W=Z!{W>H!w[H!8<a%6<!{W'L!wX,L!wX1I!wX9!st/?!st&!0/d$BMO1SBN!wr/I!w`&N!wr+!s8,!wrXAfIQBN!wr2M!wr&M!#Bg%MO1QBN!7ys5fJ!uJE!4|~%6>!uJ%OO1SBP!uJ/J!u8&P!uJ+!s8,!uJXBfJQBP!uJ2!7ir$!s-&9!s-%BP!7sE-!zA8A!u4&?!u4%Q!zA?!3T[:!s@%!zA9!%[8'N!%[89!zT+!w7%L!w7E!,0N%6!,0N$!7w{-fM!vw%!sW2!$>Z%6A!uZ%RO1SBS!wS+!sZ&BS!wSYEfMQBS!wS2!7h{$!s-&9!s-%BS!7wr3fN!t~8!,RH%6B!t~%TO1SBU!t~+!sZ&BU!t~YFfNQBU!t~2T!t~&T!t~&TO1QBU!7q|+!yQ8!,Ky%6C!tu%V!yQ?V!yQ<V!yQER!yQD!vk$P!vk8!,'o%6!,'o$1!ve+Q!sT8!9>4%6E!uJ%WO1SBX!w/YIfQQBX!w/2W!w/&W!w/&WO1QBX!7v,-fR!tg8!5%|%6F!tg%YO1SBZ!tgYJfRQBZ!tg2Y!tg&Y!tg&YO1QBZ!7pb&!xn8!,-t%6G!ta%[!xn?[!xn<[!xnEV!xnD>fT!vT8!,#8%6!,#8$1!vNYMfU!s~3!%:s&I!uq%\O1SB]!vp2\!vp&\!vp&\O1QB]!7tTY6NfV!tS3!5+/%6J!tS%^O1SB_!tS2^!tS&^!tS&^O1QB_!7SN-!xC2!,%m%6K!s{%`!xC?`!xC<`!xCEZ!xCD!v@RPfX!v@3!$we&!+zx$!7q[$Q5Af!7qS-f!7qP'!7]dF!t,0!9BQ%6!9BQ$!7]y$6Q!+My$uQ5CfY!7Xe:f[!ut:!#8o%!x1-!t?/!5,q%6N!wc%a!xK&a!xK&a!#\>%a!7Xx0!xP2!+}8%6O!sk%b!xP?b!xP<b!xPE!7n0-SBc!xS5!xY,Af!7o~-f\!wY\!+wA%6P!wY/Tf!7p5'f!7p23!tg1!#=7'!tX&]!tX\!#mb%6Q!tX/Uf!7p''f!7p$;f!7o}?!y1:!+y=%6R!xD%d!y1&d!y1&d!y1&d!y1@!#sd%6S!sk%e!y1?e!y1<e!y1E!7m7-SBf!y1=!wM&_!wM\!+tw%6T!wM/Xf!7o2'f!7o/3!t]1!#=/&!tIV!#zv%6U!tI/Yf!7o''f!7o$;f!7n}=!xn:!51|%6V!x%%g!xn&g!xn&g!xn&g!xn@!6IC%6W!sk%h!xn?h!xn<h!xnE!7lG-SBi!~y>!w>JBh!w#'[f!7mv'f!7ms3!t91!#<x%Cf!7mZ;f!7mW;!wM:!52S%6Z!v`%j!wM&j!wM&j!wM&j!wM@!%}/%6[!sk%k!wM?k!wM<k!wME!7k`-SBl!#7H>Cf!7lR3!sW1!v0;!7{w%6]!uC%m!v0&m!v0&m!v0&m!v0@!52R%6^!sk%n!v0?n!v0<n!v0=!'[C+Q?!:dl%?P!'ZX&>qQ2G!s>%!vY+nf2O!&{&-!sd+!0,~%?R!sd&SBof7f3!%::5e!$Kx%BpO!$KV,Bp!$Kx/p+01[O2SBq!sK0q!%9c,eO!%9c0e!$Kx~!$Kx<Q=QQ!-xkb7<O!#xa%7:O1Q1U!&k1%JO2p!'O+-p!9,\&6p!9,&%!%[z$Ep+05bp!%\+&6p+070p+071p+074!'O5~!'O5XO2i3W3HinpB013W!+#w+!y_$SBrQ3c!z3,p!'+R/!'OFH1!sF+!$8R$i3X4_!4o&%3Xi3Y4_!4n|%3Yi3Z3_!4n}$3Zi3[3MFw!s3$[!3TM11!3TM,!t&$i3\3_H8!sS$\!sSE]3_H!2gq$]!sSE^3_H6!sS$^!sSC!sF+0!ss;_3_H5!ss$_!sSE`3_H!,pH$`!tuEa3_H!%&'$a!sSEb3_H!$oW$b!sSEc3_H!wv%c!sSEd3_!4st$3d!vLc!sl$6!sL'1!sl6212if2OFQ<DQAxQA}g03m2!#NvB!$4#8ip,2HAQ?@!'j<+f6fVf0f4Q1CQ?Af5!tY%Q?MQ6rQ1uQ!'kC'YQ2^Q8!'^9%SBs!$_[02O!%,@%!$_O$!$_L5!sH+!$_L$!$_I5!sH,6!sH29!sH4=!sH1!$Ez'!sH+!$_C$!$_@5!tx,a!t42!5,I&!+MT/!5,_+!7Vc35o!#9T&tO1SBu!v9%!5+i3Q2aQ!sH%!4wD&BuO2SB!${^'?fdO2SBxO1SB!+N3,B!+N3$Bz!$^t%o!#9z0!'8B%B{!#9}~!#9}91!$Nr&!$wOT?K!%7%B!'hiH!$Xa$=2!3Pa-!0NrP!u<,!#?@%U!xg,9!62M'1WQ=6!/<h/=6Q8!xZ&!#B{,!$x@1fI!#<;+G!--Q~!--QSBse!$L^-!$B8'!~<%4!s=&Ar!$L~&d!s/'e!s/'f!s/'!5%I3!ss+!|D,Bu!$C,'!s$/f2!$MY%!#K@Ai!|y-8!s[$i3e4WIN'!uW$!$N9/!%,]C!%U-~!%U-j1!+Vs@:O!&;g'B|!sP&!s/~!s/J!&vLc!$el&!&vQ&@?f9!%Q}%>O2O4!&vF0>!&vF87lf>!s1&AE!+~<1!&vP,!+}jQ!$fYD!&t;ftO3SB}!s-&~Q7BQ!&jM'!soG@HQ@DO3SC0Q7BQB}!$gJK!&t,`0O3SC1!t|N!tn%!&t,~1CQ!t`%!u{+!sSAB~!t`R!%V@@!&o[-0O2SC2!$k#I!w8F3VQC2O3Q3[Q9!0CtJ!%Y&WU!v^1!%T-t9^!y=G!/[4h!zX,;H!&yUz!2fN2!%x~$!tE&!%T{]@I!%T{G!sd;!&ta;E!4LnF!&t1a!1Np$!&s~K!1NCq!wuAVQ7B!|R,!$pZ:!$pb~!$pb23Ri3f5__x!5Ff$3!4Y>$!%UC{!$p}$2!&>o,:f4O2SC3f4!&>H+@rQC3!#M;'WQ=V!%UB&AI!1Lx/=XQ1g!%Ts$SC!&sD'QC4!2e]&!&=2$!#a]%Yf5!'Lm$!,nc%AL!$qq&1ufFQAMO2QANO2Q!%T%$!%Sw$!%Sl$!1KD%Wf@Q;Y!%SN~!%SN'!%S<q3f!sP$!+0nV!8%2&6CO1!%SJTC!#a+&!+1&%p,1KQ4L!8%t7!t0%O2O1fD!&>I'34p+038p!&>NUT!|>$!#aC~!#aCLDQ<DQAyQA|Q!+/{$>qQAuQ5wO2O1Q97Q1@f8!&jX$@!#aI%0p+060f2O!3tq%25Q!++g/1!'nn~!'nnQ!%C?m!'xKO5hp!'xP2!'L{~!'L{Sb!#Tz%?W!#n;-!'kW$A!#]k&C5f1Q7bQBo!#R~5!'j{/!#R1$!#nH$!#^f$1WQ?g!#nY/hO2O2QBrQBvQBwQByQ!#Zi/!#ZW~!#ZW:!#9#Y!#OO$!&hQ'!%:1-!'Hb+C6!sE&!s/+!&i34!sJ~!0t{`=lf2Q!%7p/!'Gl,:_!'GlR7u!#C9Y9@!#^:L8d!%7us!1E_5!#NUl!#RQ/M!'G^$C7!s-&8Q!/`CRC7!upL!/`b~!tU+!#L@A!uW$!/`bd;B!'ER~!uF0!%;;^D!%;;~!%;;/A!'qDD!3K}i!2w$&!,TOK!'AAq!#39<@O!%zPF!%=q~!%=q~!+qK'9B!#kJ'8f!%=q35!'?h'!'t&&7O2SC9!'@C-!1r%$5O2QC!/`11;f9!5UT&!s6$4Q::!#L%'!sL+<!+rl$gf=f9O2SC!/Dj'QC:!sg$!%zE'AK!%??&!%z6,!st$!#LZ+!'sz-!%z3'O2QAnO2QAoQApQAqQ!'s:'>f@O2Q@4!0oB%M!'so%Q!%yV$1WQ;Y!%{R$MfCQ!2Dy$D!#ne1!s+~!s+$!%@C~!%@CMz!%@C>!#Fk3Zp!%@T%!$/-$IO2!#G#%FO!'>u1yf~p+01@!'>z&!#G4$Gp!/D=%!%^a$0p+05@p+05i!#G9';p+06>!%@Q~!%@Q]1i3g2H!'7i$gQ2UQC5O1eO7fXf1O1f6f1!%0E%!$6\$]QBoQBrQ3cf0f!#F|,8j!+4c$1MQ?T!$7=-!#Gm1!+2]-!#Gm&T!&]b$O1Q3c!t#$!$0F+!+X\>O2!55m$!#r_'AyeQ<DQAzQA{fJfF!&@K&!s$%i3h4HAF!v+%hi3i4HDI!s4%ii3j3HG!&PY$!%{}$ei3k4Hag!#so$ki3l4HSW!&PI$li3m2M!sa%mi3n3Hm!wB$3n!vv$ii3o4HMI!'w2$oi3p4HGR!s4%p!$'r'!$/9;q4HSW!sT%q!$,cDr3Hag!sS$r!sSEs3Hfr!sS$s!sSEt2R!$/f$t!sREu3R!$4P%u!sSC!sL$n!sLG22!sL7!'Bs$!sL-3!sL?2132i3v3Hrd!s3$vi3w3LB!wu%wi3x2b!s2%xi3y3HS!+x6$y!-/JO!8eQ%5!8eQ55!8eQ+SC;!|9$!%=5Q!8eT15!$w%%!4KT$O<SC!6:E6!-/PF!8eW,5!8eW+SC=!%AG$!8eZB5!8eZ7SC>!#9j$!%Hl2O2e!vr9!v4%!u<82EQ!t\1!t'>i3z3SEz!x+$zi3{4SEw!}q%{i3|4Ap05!s4$|i3}4AEPb!s4$}i3~4AES!%z6$!&}M$Zi403FPwpB0140!{4H\!sLH]!sLH^!sLH_!sLH`!sLH!$;RD412FP!v-$1!sxHb!sLHc!sLHd!sLH6!u:E22FK!u:$2!sRE32FI!sR$!#3b'!$<I:i442M!yq$44i453HMI!s3$5i463WIN!sl$6i474WOUT!s4$!4pW+!#8Q:483WPB!sS$8!sSE92WW!sR$9!uOE:2!5$p$4:!sRE;2T!tR%;!sRE<2!$E0$4<!sRE=2!$E/$4=!sRE>2!$E-$4>!sRE?2!$De$4?!sRE@2!$Dd$4@!sREA2!$Dc$4A!sREB2!$Db$4B!sREC2!$Da$4C!sRED3RTC!sS$D!sS?!zP%E3Hol!sS$Ei4F3Hao!s3$F!yaEG4Eout!sT$G!sTCp!~H~!~H[!uv%H3HGR!u;$Hi4I2MF!s2$I!tSii4J3HRD!sy$J!u$kK2H!xL%Ki4L2HM!s2$L!wHH`!sLHa!x<R!sL?!x<~!x<7M3HS!}6%Mi4N2H!xH%N!tyCi4O2H!#4n$O!sR'!#HB6!t3%P4Wl!#D7$4Pi4Q3HH!#7m$Qi4R3HFK!s3$Ri4S3HKF!s3$Si4T2A!#4w$Ti4U2A!#4W$U!tgEV2A!#4W$V!sREW2A!#4W$W!sREX2A!vG%X!{'EY2A!#4W$Y!sREZ2A!#4W$Z!sRE[2A!s2$4[!xHE\3H!#;g%\i4]4H!#;g&]!uaE^5Hstrm!sU$!#AhCi4_3H!#<>%!#AoCi4`3HH!~>%!$VQD4a3HPV!sS$!#A}Eb2H!#=@$!$VPD4c2HS!sR$!$VOD4d3Hsp!sS$d!w<Ee3SEs!sS$ei4f3SEr!s3$f!w;Eg3SE!#G=$g!tbCpB013z!sL=i4h2SE!|W$h!sR$d!s~$h!sX'1!#3;ai2A!t+%i!t+-i!u+H!t+Fj2E!{w%ji4k2E!{W%k!wnEl2Be!sR$l!u^Ci4m2C!sR%m!vd?n1a!u]$ni4o3P!'~]$4oi4p3P!$av$4pi4q3P!#TK$4qi4r2P!sL%ri4s2P!sK%si4t3H!6<S$4ti4u3Hp!sX%ui4v3Hg!s@%vi4w3Hg!s@%wi4x3HL!s3%xi4y2EX!s2$yi4z4Hre!#?-$zi4{3HA!#<r${i4|3HD!#EY$|i4}3ra'!s3$}pB01!6X,%6i4~1!sr%~!s7$Mi502m!tR$50i514reg!{%$51o").
Qed.

(** * The same for the empty extra field: its one copy, of size 0 (the pointer apart from the stack window by
    gzx_apartA's last clause, in the footprint by gzx_shA's last) *)
Lemma call_mcx0A : forall regs m1 m X l (ra' : word),
  DI m1 m X -> AF m -> ret_ok ra' -> gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 = 0 ->
  ds_gzindex X = 0 -> 0 <= ds_pending X <= ds_lit_bufsize ds * 4 ->
  getr regs 1 = ra' -> getr regs 2 = zw SP ->
  getr regs 10 = zw (p_pending_buf p + ds_pending X) -> getr regs 11 = zw (E + ds_gzindex X) ->
  getr regs 12 = zw (Z.of_nat 0) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI m1 m' (copy_extra gzh X (Z.of_nat 0)) /\ AF m'
    /\ agree_out [(SP - AM_STK, AM_STK); (p_pending_buf p + ds_pending X, Z.of_nat 0)] m m'
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r).
Proof using AMEMCPY HF HGA HGS HGX HH HKW.
  ltac2:(KReplay.run1z (kr_t_DGzA_B ()) [] "#81|p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&8!sP%?O1S1@pB1000S1AQ1Ag003ng005TS1Bg0064S1CO1!si%71S1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg008IS1Ef4f3f2O<g009gS1F!sY>Q1Ef4O8g00;Bf2O1g00<HS1GQ1>Q1BQ1C!u'%Hg00<bS1Ip,3gzh!sN$>>S1J!sK'f4O2O3Q1GQ1Cg00?Zg00@8!sT-AXS1KQ11!s%O!w3&LO1S1M!s2%NO1!s$5S1OO1O2S1Pg00?<S1Q!tY-BRS1Rf7O1Q1QO3g00O\S1Sg00B6S1TQ1Qg00E0S1Uf8O1O2Q1TQ!s2%g00FQS1Vg00FnS1W!vW$O1Q1KQ!xn%XO2S1YO2O2!t;$<g00HSS1Zf<g00IZS1[Q15!sU$3!st$J=S1\g00JYS1]!sA-O2dO3O2f7!u+&<Q1Zf=Q!se,!z6,^Q1\Q!sc&^!s^$S1_O2g00K<S1`g00LFS1a!xM$!sa'2Q1:!sd%bO1S1cO2S1dO1S1e!t>/>!t>1!{s$fO1S1g!tA-g!tA&hO2Q!t<$D3S1ig00LcS1jp,1pO1Q1Uf;O1O2O1!t-/?!t--1!t-&kO1S1l!t--l!v%&Q1`Q1ip,1EQ1Rf<!st5@!t|12!yE/mO1S1nO1S1o!t%-o!t%,g00DPS1pg00S:S1q!y[$3g00N6f@f?f>f=f;f8O6Q!y>$P7S1rg00Q@S1sf?!td%!xC+R[S1tQ1qO1Q!z=$SYS1uf=O1O7Q1SQ1C!s+$TQ1Qf0O2S1vg00>`S1wf0Q1PO2O2S1x!sJ+Q1uf?f!{2$yO2Q1wQ1yQ1cO2O2!#38$i201ipB1120!s[$wQ1Qp,1EO2S1z!s5$!vU&P!y+$U4S1{Q1^!u#$:O1S1|O2S1}O2S1~O2S20!z}%SQ1rQ1sf@!uT/Q!uO,Q1uf>!uJ/!u%1@!u%$2!|M$wQ21!u%0!t|&20!t`%QS22Q1=Q1=Q22Q1A!s%$Sg00UkS23Q1sp,3RNGg00W9S24p,2fxfE!x^$;!x^-!xa%!s/+!s%+!s>/2Q1k!#366!s$/S25Q1\O3S26fCg00X@S27O5Q!tH'1f@f0Q27O5O4!uj$!#73JQ1EfDf0g00YZS2!#5a%fBQ1p!vs$O3O<!sv$!#7DB0O8S29!vA%[8S2:g00\ES2;g00\e!wS$CO2S2<g00]ES2=!s9%Q1aQ1dg00]eS2>O2S2?Q2>O4S2@Q2;Q2<Q!sP,iQ!}s/B!#5]$!tu&4g00_@S2AQ2<O1S2BO3O3fCf0O3!u5$!}H'1!}H'^!vm&CO2Q1eO3S2DQ16Q15O1S2EQ1Gg00_`S2Fg00`@!v?$aM!y1$boO3S2G!sz,3!ym%HQ1ZfGf1O2O3!{l'11r!yn$1O2!s$'i222m'pB012!s4$31R!s3$3O2f0!{F&B!{F>@!{F=C!tW%I!{F&I!{F;!sd9D!sd%J!sd&J!sd9Q!{}7Q!{x-!zQ+IQ26fGQ!ze2D!ze]Hf0Q!z`+F!z`3!z;$Q2:!yM'!yVCF!yV1Q!yI&G!yI'2DQ2EQ!xV+!xM%K!xM/!xH3!xB'!x=/!w+4F!w+%K!w+&K!w+:1SQ1zQ1~!w5MMQ26fK!w53H!w5]L!w5/J!w5cJ!w59K!w5@O!w5SzQ1~p,3HGAg00cO!uX>p,1Lp,1Gp,1Ep,1Np,1C!#D6%<!|-'Cg00e0!uL/f1f0O4g00eGO3g00fiS2Lg00h9!t9BO7S2M!#;<$Gf2O2f1!#3'+41w!uR$4i251o!s1$5S2N!#6J$i\S2O!#DT$!~s%QO3O1S2PQ2LQ2M!#<4&!ss&S2Q!u3$!#Fl$!s]$Hg00j5!#Fa&Q!#G2,0O2S2RO3S2S!ss+N!w~$pg00kPf1O1!#Dw%3O!zt$T!u',61l!tx$6S2U!tA7ln!tA+!t2%V!t2+CQ!so,!sj'WQ2Pg00nLS2X!|;$i!#5Y-O2Q!#D\%p,1KO2S2YO2Q1T!s9'EO2O2S2Z!u{'[O2S2\O2S2]O2S2^!|TMRQ26fP!|T3M!|T]Q!|T/O!|TcO!|T9P!|T@T!|TR2NQ2^!st$QQ2]!vZMVQ26fT!vZ3Q!vZ]U!vZ/S!vZcS!vZ9T!vZ@X!vZS!vQ$1SQ2UQ2\!vZMZQ26fX!vZ3U!vZ]Y!vZ/W!vZcW!vZ9X!vZ@\!#;1$_!v]O!vT$1SQ2WQ2[!v]M^Q26f\!v]3Y!v]]]!v]/[!v]c[!v]9\!v]@`!z9SWQ2[f0g00oKS2`g010<S2a!tT'!#Mv'!#Q9'2bO2S2cO2S2d!#@/%!sU'O2S2e!s:'!sH$f!s4%g011HS2g!sP+!sE$!#@N,000S2hg011eS2iQ1^Q!t5%j!#Ok$Q1^O2S2k!t&'b!#A>$!t5&!sl1l!#Al&!sY$mg012MS2ng012iS2o!t&%!#<7$0000i272Ha!v/$7S2pQ2mQ2nQ2f!v_-7S2qQ2`p,1S!uM&r!t2%p,1SO2S2sQ!u_'Q2g!sM+!tg3tQ2`!xN,!so%u!t{'j!v`,v!st/!sW1!sy3w!sy$a!yO1YO2S2x!#<o-y!t<&z!s}'yO2!t30!sH&!t,3{!t,,!y$,!#Q[-2Q1LO1S2|!#Q#+}O2S2~!tL-30!tL%31!t>&30!tL2!sH&!tL232!tL+!vq$!tG31!s+1kO1S33!#Rc52S34!t]/5!t]&6!t]'5!t]35!t]87Q!zW%1|O2S38Q!zL+1|!zL+1}!s\39!yg'!z7$1|!z7,!z1&3:!sH&!ss&!sh/!sF$;!z9%G!u,&<!z9+G!u-1!sJ+!tQ3=!vf/G!vf1fO1S3>!x&&3?O2!vH/@!tA&A!vH'@!vH3@!t?8BQ1CQ2Ag013MS3CO1Q1BQ3CO1g0149S3DQ1!#Q&$3Eg014WS3FQ1!sE%55S3Gg015YS3H!s;'6DS3Ig016cS3JQ3Jg017CS3Kg017cS3LQ!sQ&Q3IQ!sG$Q!sB$8GS3MQ1Cg0192S3NQ1CQ1QO2S3Og019US3Pg01:<S3Q!sA$3O2S3RO4g01:_S3SO7S3Tg01;?S3UQ3J!tZ$;aS3V!t?7Q!tV9Q!tQ$Q3Rg01<ES3WQ3OO4Q!t+%XO6O8g01<l!sa,KO2S3Yg01=Nf0f2g01>@S3ZQ2Fg01>ZS3[O2Q1G!s6%?:f0f2O2Q3[O3dg01?f!u\%f1O3O4S3\i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!z[$;S3]!su$w!#`o&3^!#Jr$f!#h>$S3_g01@ES3`!xp/!zx$;S3af0p,1EfOO2i2<7__arith!t7$<i2=7__sat13!s7$=i2>!s7&4!s7$>i2?!s7&5!s7$?i2@!s7&6!s7$@i2A!s7&7!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D!s7%20!s7$Di2E!s7&1!s7$Ei2F!s7&2!s7$Fi2G!s7&!tx%Gi2H!s7&!tx%HO1Q2Zp,3HGSg01@b!#>i&3RNG!#P;97Q1Sg01B?S3!sU4Q3?O4S3cQ1SQ2P!#3`&PO2Q!sR4EQ1PO4!}41dQ!#Mn,2S!s[5NQ2T!s[-126S3e!s[0V!s[5C!s[6fQ2Pg01C_S3g!ta/!y0$h!t^'iO2S3jO2S3kO2S3l!#B}LdQ26fb!#B}2_!#B}\c!#B}-a!#B}ba!#B}8b!#B}?f!#B}Q3cQ3lQ1SQ3dQ3k!vZMhQ26ff!vZ3c!vZ]g!vZ/e!vZce!vZ9f!vZ@j!vZS!vQ$1SQ3eQ3j!vZMlQ26fj!vZ3g!vZ]k!vZ/i!vZci!vZ9j!vZ@n!vZS!vQ$1SQ3fQ3i!vZMpQ26fn!vZ3k!vZ]o!vZ/m!vZcm!vZ9n!vZ@r!vZSfQ3if0Q2dQ2hQ2jQ2lQ2pQ2qQ2rQ2tQ2uQ2wQ2zQ2{Q31Q32Q36Q37Q38Q39Q3:Q3;Q3<Q3=Q3AQ3BQ3]Q!#<:'aO!#:5$<!#;|$!#;q$!#;f$!#;[$!#;P$!#;E$!#;:$!#;/$!#:|$!#:q$!#:f$!#:['3hg02iH!w[C5flushp,2ra!wh/p,2HHQ1qQ1t!s%1q!#E'$mO1S3nO1S3oO1S3pg02OZS3qg02PES3rQ1qQ3p!#Gi+K!#|-$3sO2S3tg02P]S3ug006RS3vQ1CQ3r!x0$wg02QBS3w!tK$QQ3Z!#Ch+xQ3pQ3s!s:&!sr%yO<Q2AQ!#Eg02QdS3z!#BZ%!#E]$!#CPAOQ3PQ!#D|$!s~%{!#CV%Q3YQ3\!vt$!#?e$!#?Z$:Q3tf!#?T$<O4Q3qQ3rQ3p!vJ03pO1S3|O1S3}O1S3~O1S40!v2%3s!#T-&7O1S41O1S42O2S43Q3uQ!v01Q3w!uo'yQ40Q42!ux&42O2!uu5Q!upQ{!up,!sv$!umB43!um,O@g02jfg02R_S44Q2<Q1qg02l3!#ia%S!yi'!z1-O6S45!~%-QQ1QO4S46O4Q!sj%3pQ45Q46O4O2g01JI!{&_!#l0%SQ1T!tc%2sp!#gV+!#XY,NO1S47O2S48O2S49O2S4:!sb&2sQ1TQ34Q!sB%;O2S4!s~+w!#XY$KkS4=!#UF&Q1TQ1iQ!s7'Q1VQ1^g01M9S4>!u}%1O2S4?O2S4@!s}$O2S4A!tz+!sz%NYS4B!sz3!s7&Q!sc%C!sc+D!sc2OeS4E!sc3E!t_2Q1S4F!t_-GO2S4H!sz+I!uw'vQ1TQ2x!uw&JO2S4K!sB'e!sB$~!sB&LO2S4M!tZ2RTS4N!wy$!t[/!s8'!#m~&1S`S4O!#OC$T@S4Pg01UaS4Q!to'!tq$RO1S4Sg01W?S4TQ!sD-S4UO2S4VO2S4W!u:+X!tW/XbS4Y!tW-w!tW$!s8'g01YmS4Z!tQ%[ES4[!t-1\O2S4]O2S4^!t-+_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2Q1SQ4:Q4f!#<dLwQ26fu!#<d2r!#<d\v!#<d-t!#<dbt!#<d8u!#<d?y!#<dQ!vQ%1SQ4<Q4e!vZM{Q26fy!vZ3v!vZ]z!vZ/x!vZcx!vZ9y!vZ@}!vZS!vQ$1SQ4AQ4d!vZLp+01@Q26f}!v]3z!v]]~!v]/|!v]c|!v]9}!v]?p+01B!v`S!vW$1SQ4DQ4c!v`PDQ26!tA$!vc3~!vc\p+01C!vf-p+01A!vib!sj$!vl8!vN%!voBF!voS!vf$1SQ4IQ4b!voPH!vo&F!vo2!v4+!vr\G!vr2E!vrfE!vr<F!vrCJ!vrS!vi$1SQ4KQ4a!vrPL!vr&J!vr6G!vr`K!vr2I!vrfI!vr<J!vrCN!vrS!vi$1SQ4MQ4`!vrPP!vr&N!vr6K!vr`O!vr2M!vrfM!vr<N!vrCR!vrS!vi$1SQ4XQ4_!vrPT!vr&R!vr6O!vr`S!vr2Q!vrfQ!vr<R!vrCV!vrSXQ4_g01\dp!#M:\A!u`$g01^GS4gQ2Yp!$5o$4h!wt$gp,!sD$__S4iO2S4j!s=%!#LL+!#KP$k!s='!#Kg0l!s='!#KA&!#K&$m!s=&!#{$04n!s=&!#z8&g01`iS4oO2S4p!sm$!#JS'!#I^$qO2S4rO2S4sO2S4tO2S4uO2S4vO2S4w!#HG%hQ4w!z0PY!z0&W!z06T!z0`X!z02V!z0fV!z0<W!z0C[!z0S!vi$1SQ4jQ4v!vrP]!vr&[!vr6X!vr`\!vr2Z!vrfZ!vr<[!vrC_!vrS!vi$1SQ4kQ4u!vrPa!vr&_!vr6\!vr``!vr2^!vrf^!vr<_!vrCc!vrS!vi$1SQ4lQ4t!vrPe!vr&c!vr6`!vr`d!vr2b!vrfb!vr<c!vrCg!vrS!vi$1SQ4mQ4s!vrPi!vr&g!vr6d!vr`h!vr2f!vrff!vr<g!vrCk!vrS!vi$1SQ4nQ4r!vrPm!vr&k!vr6h!vr`l!vr2j!vrfj!vr<k!vrCo!vrS!vi$1SQ4pQ4q!vrO21!vr&o!vr6l!vr_20!vr2n!vrfn!vr<o!vrB23!vrSpQ4qg01b7!#E@]!#kT&!$:s$EO!#g0$E!#EF$O2g01cR!#FGbw!sw+g01do!sucSQ1Tg01fLS4xQ!$V%-!$G+/33O1S4yO1S4zO2S4{O2S4|!tQ$gf!t8$g01i;!vYa!#FJ$1T!$fK+!$wG&O!#i@$!$wV+!ti+9O1S4}O2S4~O2S50O2!zJ$!z|T5p+024!yO$!#JL&jWS51Q1s!$Bb3!$ni=!s%+n!$Bp2S52!s93O1S53!t+:!s~$52O1S54!s\55!tb<!sT76g01k^!uz>O6S57!vH1Q1Y!v5,O;!v0%m6S58!vvQ6!sl$g01nNS59!st%1g01onS5:!s5+21LS5;!s5&Q4Q!s0&O?!y#$GQ1CQ4>!sE+!#sg'3!sE-F!sE+F!sE-!sB$1W!sB'!yg,3!~g%!#6:O:!#6:$28!#6:425!#6:_9!#6:027!#6:d27!#6::28!#6:B<!#6:Q!|5%53Q55Q56Q!yb:7p+026!yb$Q!y]S!yP$8Q!yX%7O1Q!yS%!s0$;!s0'!yN%7!yN77!yNA7!yN>7!yN8!u:V!u$$9!u:&8!u:+8!u:+8!u:+8!u:78!u:A8!u:>8!u:5!{`P>!{`&<!{`69!{``=!{`2;!{`f;!{`<<!{`C@!{`S!xrR<!uZ%!xr%:!xr+:!xr+:!xr+:!xr7;!xrA;!xr>;!xr5f1!u7T!tT$=!u7&<!u7+<!u7+<!u7+<!u7+rQ1s!sc$!$+_,!$}F14ZQ1C!s}&=O1O2g022jS5<!s=2!$}e%!sx-!#_t&1^Q3m!sn':!sW+Q!si&:!si>E!si7;!si4;!si1g024BS5=!sn+!#`b&!v\&1S!v#&=O1!%3?%25SS5>!sW'!sN$!sJ-4!sJ%6bS5?!sG83!sG%8ES5@!w}Q!sv%!sq-<g029aS5A!sU$!w$,!vG,!uf,!s]-5!{t,!#3IQC!#3I%A!#3I5>!#3I_B!#3I1@!#3Ie@!#3I;A!#3IBE!#3IQ!zG+@!|+I?!zQ/!s8,!{<2A!|#?@!|#4@!si9!|#=@!|#4!si-!{z+A!{z<@!{z&Q!{u+A!{T/@!{u&Q!{p%!sB4!wH$!{kSB!uL&!sl+<Q!{f1@!{f+@!{f+@!{f+@!{f4!vL/B!w7?A!w74A!w76B!w7?A!w74A!w76B!w7<A!w74B!vs/A!w71!sB4!w7XC!uL&!sl+!w73A!w7+A!w7+A!w7+A!w71!#3uOG!#3u%E!#3u5B!#3u_F!#3u1D!#3ueD!#3u;E!#3uBI!#3uZD!zo?C!zo4C!zo6E!zo?D!zo4D!zo6E!zo<D!zo4E!zS/D!zo1!sB4!zoXF!uL&!sl+!zo3D!zo+D!zo+D!zo+D!zo2!vJ/F!vJ?E!vJ4E!vJ6F!vJ<E!vJ4F!v-/E!vJ1!sB4!vJXG!uL&!sl+!vJ3E!vJ+E!vJ+E!vJ+E!vJ/!~9PK!~9&I!~96F!~9`J!~92H!~9fH!~9<I!~9CM!~9[H!z&?G!z&4G!z&6I!z&<H!z&4I!yf/H!z&1!sB4!z&XJ!ta%!sl,!z&3H!z&+H!z&+H!z&+H!z&0!u]/J!u]<I!u]4J!uA/I!u]1!sB4!u]XK!ta%!sl,!u]3I!u]+I!u]+I!u]+I!u],!|_PO!|_&M!|_6J!|_`N!|_2L!|_fL!|_<M!|_CQ!#U4R!y='L!y=<K!y=4M!xy/L!y=1!sB4!y=XN!ws%!sl,!y=3L!y=+L!y=+L!y=+L!y=-!u//N!tk/M!u/1!sB4!u/XO!sq$!sl-!u/3M!u/+M!u/+M!u/+M!u/'!{DPS!{D&Q!{D6N!{D`R!{D2P!{DfP!{D<Q!{DCU!{DS!xg'P!xK/O!xg1Q!sB/P!xg[R!wG%!sl,!xg3P!xg+P!xg+P!xg+P!xg+!tf+R!tf/Q!tf[S!sq$!sl-!tf3Q!tf+Q!tf+Q!tf+Q!tf%!zMPW!zM&U!zM6R!zM`V!zM2T!zMfT!zM<U!zMCY!zMS!xF$T!xF/S!xF[V!w$%!sl%T!xF6T!xF+T!xF+T!xF+T!xF&!tHVW!tM$!sn&U!tH6U!tH+U!tH+U!tH+UO1O5!yfP[!yf&Y!yf6V!yf`Z!yf2X!yffX!yf<Y!yfC]!yfS!x$RY!uZ%!wN%W!x$6X!x$+X!x$+X!x$+XO1O5f1!tET[!w1$!sk&Y!tE$1Sg02;:S5B!sG$O1Q1S!s{&!s6+Q2:g02<XS5C!t2A!t$&ZO1O8p+02\!sj%3!t4%>1S5D!s8$!$LE&3!w;$!%^D$@!u;%f0O1Q3UQ1?O1S5EO3O1S5F!sK,!wc&1Q!sB%!wh%i2I1x!wm$IO!#EiT`!{<&^!{<6[!{<`_!{<2]!{<f]!{<<^!{<Cb!{<SB!t?&!y&0^!y&'Q!x}J]!x}'_!se%!#6d$D!w9&!xx-!xV2`!xV4!xQ0!tb/_!tbS^!tb'`!se%!tb-_!tb?a!tb>!z3Pd!z3&b!z36_!z3`c!z32a!z3fa!z3<b!z3C!%<=Q!xB,a!xBSa!xB'c!tg$!xB/b!xB?d!xB?!tPPb!tP'd!tU$!tP/c!tP?e!tP<!yjPh!yj&f!yj6c!yj`g!yj2e!yjfe!yj<f!yjC!%?MR!x0Md!x0'f!tq%!x0-f!x0?h!x0=!sg+g!sg?i!sg:!xoPl!xo&j!xo6g!xo`k!xo2i!xofi!xo<j!xoC!%AbR!wG%i!wG?l!wG:fA!#By1j!#By'j!#By'j!#By'jO1O5!w$$!$/Q$!#|;,k!uf$4?!uQ%!sF0:!sF-!$0@7!#e&,!sM&F!sM2g02?;S5GQ!%/M$!sO&1Q4\!so/1!x#$4O!s{$P!sO/O2O1S5HQ!%1<$!s<'S5IO2Q4V!sj&TQ1QQ!s9$1TQ4SQ5H!w=,!#4[P3!$OC%2!$OC52!$OC_3!$OC12!$OCe2!$OC;2!$OCB3!$OCR!yO5m!yOBn!yOIn!yO9Q!yJ/n!yJKn!yJ,J!yJ,!s<$S5K!yJ5K!yJ,J!yJ0!uH8o!uHIo!uHFo!uHKo!uH,L!uH,!s<$S5M!uH5M!uH,L!{jZ5!{j%33!{j5!{+%!{j\4!{j132!{je32!{j;33!{jC7!{j_:p+031!y$H!tr&!y$@!sJ$!y$G!sO%!y$%N!y$+!s<%S5O!y$5O!y$,N!{H>!tw$3!twF3!twK3!tw,P!tw,!%x[$5Q!tw5Q!tw,P!zwX9!zw&7!zw64!zw`8!zw26!zwf6!zw<7!zwC;!zw_!xW$5!xWF6!xWK6!xW,R!xW,!s<$S5S!xW5S!xW,R!zN2!tN/7!tNK7!tN,T!tN,!s<$S5U!tN5U!tN,T!y}V=!y}&;!y}68!y}`<!y}2:!y}f:!y}<;!y}C?!y}U!x-/9!x-K:!x-,V!x-,!&YU$5W!x-5W!x-,VO!#4|1!t/8;!t/,X!t/,!s<$S5Y!t/5Y!t/,X!y5TA!y5&?!y56<!y5`@!y52>!y5f>!y5<?!y5CC!#44W!wg8=!wg'!wd,!s9&!wa2!sE+!&#b$!wm'!sx5!sF&!s&$2!sf6?!sfB?!sf,!xlPE!xl&C!xl6@!xl`D!xl2B!xlfB!xl<C!xlCG!xlS!wF1A!wFBB!wF,!wU$!&ZqC!vA$O8!#lC$@OS5!tt$EO1!s8%AmS5[!#~+$3Ep,1SQ4i!#}|%!s=+!%9e/!sB4B!sB>!%9o,!sB3!w8,Y!sB4!&53'4o!y&&!wn%T!%9z+f1O2S5\!v]$if2!s5%]Q4WO2S5^!&&A%2O2S5_g01DgS5`!t,&Jf4f3!%|i&S5a!wp+000i2J4len'!w~$Ji2K2P!s2%K!vL%CAS5b!u9,!&iq&EO2S5c!s6$!w:$O2S5d!u0$g02DXS5e!w:,!uB-Y!uB0fQ1TQ5]Q4^O2S5gQ!th1!t`%!tZ/F;S5h!wf5!z[$!s?'!w'/!s?0!%=b/3!%mA%4]O2S5i!sK&F!to,Q4]!{8'!{2,!s$3!~mPJ!~m&H!~m6E!~m`I!~m2G!~mfG!~m<H!~mCL!#^:R!#3K$!yA%!{y+H!}P9H!}P>H!}P>H!}P>H!}P>H!}P;5\Q5^Q5_Q!|t+M!|t1j!{2>Q!|a+HQ5cQ!|H&Q!|C%H!|C/5fQ5gQ!ssBh!v85!{a-H!{z;H!{z3!{o+I!{oS!vQ/I!x$9I!x$>I!x$>I!x$>I!x$>I!x$MN!x$1k!x$HI!x$5I!x$6k!x$EI!x$;I!x$;I!x$<J!x$P!#4oON!#4o%L!#4o5I!#4o_M!#4o1K!#4oeK!#4o;L!#4oBP!#4oR!z1'K!{`9L!{`>L!{`>L!{`>L!{`>L!{`MQ!{`1l!{`HL!{`5L!{`6l!{`EL!{`;L!{`;L!{`<M!{`Q!vO/M!wg>M!wg>M!wg>M!wg>M!wgMR!wg1m!wgHM!wg5M!wg6m!wgEM!wg;M!wg;M!wg<N!wgN!#4GOR!#4G%P!#4G5M!#4G_Q!#4G1O!#4GeO!#4G;P!#4GBT!#4GZO!{G>P!{G>P!{G>P!{G>P!{GMU!{G1n!{GHP!{G5P!{G6n!{GEP!{G;P!{G;P!{G<Q!{GO!vM/Q!wI>Q!wI>Q!wI>Q!wIMV!wI1o!wIHQ!wI5Q!wI6o!wIEQ!wI;Q!wI;Q!wI<R!wIL!#3hOV!#3h%T!#3h5Q!#3h_U!#3h1S!#3heS!#3h;T!#3hBX!#3hZS!{%>T!{%>T!{%>T!{%MY!{%1p!{%HT!{%5T!{%6p!{%ET!{%;T!{%;T!{%<U!{%M!vK/U!w'>U!w'>U!w'MZ!w'1q!w'HU!w'5U!w'6q!w'EU!w';U!w';U!w'<V!w'J!#3+OZ!#3+%X!#3+5U!#3+_Y!#3+1W!#3+eW!#3+;X!#3+B\!#3+ZW!zc>X!zc>X!zcM]!zc1r!zcHX!zc5X!zc6r!zcEX!zc;X!zc;X!zc<Y!zcK!vI/Y!ve>Y!veM^!ve1s!veHY!ve5Y!ve6s!veEY!ve;Y!ve;Y!ve<Z!veH!~HP^!~H&\!~H6Y!~H`]!~H2[!~Hf[!~H<\!~HC`!~H[[!zE>\!zEMa!zE1t!zEH\!zE5\!zE6t!zEE\!zE;\!zE;\!zE<]!zEI!vG/]!vGMb!vG1u!vGH]!vG5]!vG6u!vGE]!vG;]!vG;]!vG<^!vGF!}dPb!}d&`!}d6]!}d`a!}d2_!}df_!}d<`!}dCd!}d[_!z#Me!z#1v!z#H`!z#5`!z#6v!z#E`!z#;`!z#;`!z#<a!z#G!v%>f!v%1w!v%Ha!v%5a!v%6w!v%Ea!v%;a!v%;a!v%<b!v%D!}$Pf!}$&d!}$6a!}$`e!}$2c!}$fc!}$<d!}$Ch!$-yR!ya:h!ya/!y^Hd!y^5d!y^6!t2-i!t2L!vx$d!yu;d!yu;d!yu<e!yuE!uR/e!uR5e!uRAj!uRQe!uR;e!uR;e!uR<f!uRB!|GPj!|G&h!|G6e!|G`i!|G2g!|Gfg!|G<h!|GCl!#:IR!y2'g!y25h!y2Am!y2Qh!y2;h!y2;h!y2<i!y2C!u:+i!u:An!u:Qi!u:;i!u:;i!u:<j!u:@!{DPn!{D&l!{D6i!{D`m!{D2k!{Dfk!{D<l!{DB40!{DSe!t?&!xr>41!xrQl!xr;l!xr;l!xr<m!xrA!u'>2!u'Qm!u';m!u';m!u'<n!u'>!zuO42!zu%40!zu6m!zu_41!zu2o!zufo!zu;40!zuC4!#@\X!xc44!xcP40!xc:40!xc:40!xc;41!xc?!sf+1!t@;1!t@;1!t@<2!t@<!y{P6!y{&4!y{5!y=%!y{\5!y{143!y{e43!y{<4!y{C8!#5rR!u'&!wx:4!wx;4!wx<5!wx=!sd+5!s};5!s}<6!s}:!xuP!&:5%4!&:554!&:5_4!&:514!&:5e4!&:5;4!&:5B4<!xuX7!w];8!w]<9!w];!sb+9!sb<:!sb8!x?P!&6l%4!&6l54!&6l_4!&6l14!&6le4!&6l;4!&6lB4@!x?X;!wB<=!wB8g02GV!w;%!vL%f1O1Q1!uf$1Tg02H1g02INS5xQ1;f0O2S5!+<X%5yg02J8!~F%GQ1@f3f1O1f4f1O1!u/0!'<r%f2!%/P,!sB'2i2L1m!s1$L!tS,0O1g02KUS5zQ1s!$WD${!s\-Lg02L^!xNC!&Mh@!v3$p+01LO5Q!t6$!s8$O2g02N<!t&_Q3p!'C[+3~O!'C;-8O1S5|O2S5}!'C3A3~Q5|!'C3%5|!'C3p!sv$!'C3A5}!'C3,>Q5D!v'%g02RB!{W&!'BQ&g02S;p!'C=?5~Q46O4S60O3g02TM!si&60O3!s8%j!}Y>!~f%p,2HFO8Q1SQ!'\M&!&P0<2Q1bO1!s$%S6!s'$!&Ps'S63Q1a!sb@!s%/!+A`-!s2+!&Q{3!s$;Q63O2O3S64!u/0!%8i&S65!s>/p!$Ky%3S66!sV0!#=F/S67!sC1B!sC0!vA1!#~b-3S69!v^1!#8N-S6:!tr1!#i<,3S6;!s}1!#3o/S6<!&Rf$HgS6=!uB4>Q1SQ!s>'!uB3?!sC1!uB1@!sC1!uB1A!sC0!uB2B!sC0!uB0!sz1!#6001SQ5i!u]-!#:P65i!se-!#GG;S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2S6OO2S6P!#<G$64Q6P!#;nO!$oT%4!$oT54!$oT_4!$oT14!$oTe4!$oT;4!$oTB4!$oTR!vi%1SQ65Q6O!vrPI!vr&G!vr6D!vr`H!vr2F!vrfF!vr<G!vrC!+E4R!vi%1SQ66Q6N!vrPM!vr&K!vr6H!vr`L!vr2J!vrfJ!vr<K!vrC!+DqR!vi%1SQ67Q6M!vrPQ!vr&O!vr6L!vr`P!vr2N!vrfN!vr<O!vrCS!vrS!vi$1SQ68Q6L!vrPU!vr&S!vr6P!vr`T!vr2R!vrfR!vr<S!vrCW!vrS!vi$1SQ69Q6K!vrP!'5~%4!'5~54!'5~_4!'5~14!'5~e4!'5~;4!'5~B4!'5~R!vi%1SQ6:Q6J!vrP!'5~%4!'5~54!'5~_4!'5~14!'5~e4!'5~;4!'5~B4!'5~R!vi%1SQ6;Q6!%]}O4!'5~%4!'5~54!'5~_4!'5~14!'5~e4!'5~;4!'5~B4!'5~R!vi%1SQ6<Q6H!vrP!'5~%4!'5~54!'5~_4!'5~14!'5~e4!'5~;4!'5~B4!'5~R!vi%1SQ6>Q6G!vrP!'5~%4!'5~54!'5~_4!'5~14!'5~e4!'5~;4!'5~B4!'5~R!vi%1SQ6?Q6F!vrP!'5~%4!'5~54!'5~_4!'5~14!'5~e4!'5~;4!'5~B4!'5~R!vi%1SQ6@Q6E!vrO5!%ea%4!%ea54!%ea_5!%ea14!%eae4!%ea;4!%eaB5!%eaR!vi%1SQ6AQ6D!vrP!%`i%5!%`i55!%`i_5!%`i152!vre5!%`i;5!%`iB5!%`iR!vi%1SQ6BQ6C!vrP!%\d%5!%\d55!%\d_5!%\d15!%\de5!%\d;5!%\dB5!%\dR!vi$g033H!uC$!+|&$!%Dk'cO2S6QO2Q6Q!s@'KQ!#eX$RO2S6SQ6Rp+01Ag00nfS6T!%J@15!%[<%S6UO1S6V!%K#%1pQ6U!s>%WQ6TQ4RO1S6X!%KE&SO2S6Y!+5x&iQ1^Q47O2S6Z!+S^+47O!+2s&48O!+Pr06[!+S^/47!+S^36\!+S^/!sh0!sF$]!+7@0!tR%zO2S6^!tR-z!tR,{!tR3_!tR1z!tR5`!tR1{!tR3a!+8`A!td&}O2S6b!td-}!td,~!td3c!td1}!td5d!td1~!td3e!+:$:p-!$-u&!+6F4bmS6fQ1CQ!+U5$2O2S6gf!#o\'O4S6h!#oa+G!+Tb82cKS6i!+SeU!+Tp$!,8Y%2S6jg02coS6kQ3R!#pI%g02dVS6l!sm7f4O6S6mO7Q!+U@%!+8RC6kg034gS6nQ1CQ!s+%3R!#qg%!|c%oO3S6p!sB&6jQ!s7%qO3S6r!tb&O8!#r/:!wr$;i2M4__x!~+%Mi2N4__p!+TK$N!wS,1SQ1Tf!+w@$6sf2O2!};'aQ1af!,3w$S6tQ1af2!s3&uO2S6v!xh0;!s+$M!s+$Nf0Q49p!+5]&p+04HO!+RM$!+?`ki2O!+SN%!+U7$Oi2P!s7&!+U7$Pi2Q!s7&!+U7$Qi2R!s7&!vK%Ri2S!s7&!vV%Si2T!s7%3!#ue$Ti2U5cstr!s5%Ui2V4cstr!s4$VQ6VQ6WQ6XQ!#4;'6ZQ6[Q6\Q!#3#16^Q6_Q6`Q!}kD6bQ6cQ6dQ!|W=!|T9Q!|0D!zU@g02e:S6w!z,$!s+%o!zO&2}O2O3!s3&!#7~$xO3S6yQ6kQ6j!+]#&6z!{fI6r!s^$!{?%pQ!sr%{!{:J!{2%!zy'TQ1i!s%$c!ts$!tk&|f!}|$}Q1TQ6vQ1aQ6t!sA&~!zr7f0!zi,,3HKWO3S7!#{V%!s+$!zmf!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$!yr~!yrd!xJ@!yP%{!xD%71!xX$w!xd'qO3!$#pA!xS=aQ1af0!#4-$7!xX&73!s-&4!sI&72Q6tO!s'%!xX$!xR7O2S7!#3:$!xL~!xLB!$'d`OQ3PQ6x!$'\B!#=z$6RO2!$'d&S76O:!$U#'58Q1dQ6RO4S77eQ77g035JS78Q1u!#Bz%Q1R!sO$O1Q1qO3Q1B!&R\$79g036XS7:Q3vQ1q!s+$!%m0$pf0O1!#Fb+i2W1n!x?$W!+Mz&!sA&2Q4OQ1?Q!t>+8!t>+9!t>&O2g0376S7;!sI/q!sL,O3O6!tG+!sv%f0O2!tO/g038K!ug&;!+c|%!st&9!st/:O!#U?$g03i1S7<!s}2!tu,9!tu+:!tu+O1S7=!tB,!sb&7=!+cU$7>Q3u!{5'G!xE%1Cf!#B1$I!s9-Q1Cg03nQS7?!s<%f1f0O3O1i2X1y!sU$X!s[%S7@!t,$!sl,7=O1S7A!w'&7AO2!tT,7AO3!&G>'!tI0QO1S7Bg03]fS7C!$3j%!s%&p!s%$!sS-!s1,3v!x;+f0O1!#JP%I!+SR&xO<S7DO<f0O4S7EQ7>Q!#Iq4!%wv%S7FO1S7G!#Iq+7F!s>%H!s['!wC-;!wC+<!wC+S7IO1S7J!sh-I!sh%K!#6?~!#6?8p-0!s%2!vp-!s%12;Q3Cg02`CS7Lg02`oS7!#<y$3_ZS7N!s1%`!y+&`d!#Ev&7Og02aXS7PQ1CQ3mO2S7QO3Q!s6%1qO2S7RO3S7Sg02bAS7TO2S7U!t>%Q7U!#4+&O3!~0%!#80$fQ1C!s+&!#4<%f2Q!#Hc-6O2S7Vf3!#Hc,7WO4f!sb1!sX/8O2S7Xf5!sX/Yf8!s5,f8!sV07O2S7Zf4!sV/[O4O4!#@gB!#IlW!#H;$!+zO'7\Q6k!#J&&LO2S7]!#@h&7^Q!#Ip9:O6S7_!#Ip-!tow2!s%O1!s%Q62!$:1@!s$ES7`O2S7a!#C\+!vc%4!vt$bQ6j!#>5+!ve:;O6S7c!veDg032AS7d!w%mO!xb-fO2S7e!xb+f!#@xF7eg02hIS7g!s4$]!w{'XO2S7hO3S7iO3!t2$!x;YO!wCEjO2S7k!#Ge&7S7l!v%X!x-%!uv-m!ws;<O6S7nO7!{\z!wY/1!,lI$!$EV&S7o!tc;=O6S7pO7S7q!tdZ7f!t&;>O6S7rO7S7s!uh~!uh%kO2S7t!uf+u!tb;?O6S7vO7S7w!tb~!tb%mO2S7!#ED+!y\@x!y\$i!zM-y!tnC3X!u8Dz!#YPM!#ZR+S7zO8!s$3!#K@Fi2Y4__x3!s4$Yi2Z4__x4!s4$Zi2[4__x5!s4$[i2\4__x6!s4$\i2]4__x7!s4$]i2^4__x8!s4$^!s+$Ni2_4__p!#Ae$_i2`4__p!t6%`i2a4__p!t6%ai2b4__p!t6%bi2c4__p!t6%c!#?JM1!'xW-f3O2S7{f8O!&5c&7`Q1af5f2O2O2f:O2Q2!+cM+!#<~$|!#N@$f7Q1Vf5!#51%}O2Q7jO2!so-f7O2f<O2S7~!s<+1Qf:O2S80f>O2S81!s=,9O2S82f@O2S83!s=,;O2S84fBO2S85!s=,8O2S86Q1Tf8Q1Vf9!tT%87O!$VO&Cf7!#H9$88Q1TQ6|!t/%9Q8!#cf/!s+P!#]j0Y!s+$Z!s+$[!s+$\!s+$]!s+$^!#^6$!s+$_!s+$`!s+$a!s+$b!s+$cf0Q4;Q4JQ4LQ!+i\%{O2S8:Q4|Q50!$K='p,1S!#l`'p,2sp!'}I-Up+05Q!sL$K!#G1%QO1p+03Op+03Pp+03Xp+045p+049p+04Ip+05Hp+05I!#X/%!#Qn$!#R^~!#R^3i2d5cstr!,5@$d!s+$!#Rm%i2e4LBs!#Q[$eQ!#JO$7GQ7HQ7JQ!#I<~!#I<e!#I?&Q7LQ7!#5[$!#Hf$nO2S8;Q7SO3S8<Q7TO2S8=!sS&8=!#HTM7[!#H5?!{Q$>f6!#G~,9!#Gi,8?f3Q7Y!#Gn]7^Q!#B|E!#?]]!#De$7b!#>6,!#Hc$8@O3S8A!#7w&8BQ7nO7S8C!tZC!#DS9!#AS<7mQ7pO7S8D!u_\7oQ7rO7S8E!#?i\7vO7S8F!sg[!#>n;@O6S8GO7S8H!vYD!#=He!#Ga@jQ!,E`/8I!suayQ6kQ8@!su+J!#>lH!#I8$3RQ3OO3S8K!#iD/!#>w4!#>yH!#>q$!#>i$!#>a$!#>Y$!#>Q$!#>I$i2f4__x9!s4$f!#>W$!#>O$!#>G$!#>?$!#>7$!#>/T!#>224O2S8L!#3'$M!#>5/6f!'z\$;O2S8N!#>8%8!,QP$i!#<X$6!#<X%O!#>-%S8P!#>1-8O2S8Qf=O2O2S8R!sf$4f?O2S8S!s3$0fAO2S8T!#=a+<O2S8UfCO2S8V!sJ$2Q1Tf9Q1Vf:!t<&W!sv%XQ88!#=t%9!#=t%Y!#=t%!u%$Z!tx&:Q1Q!u=%!#>&[!#>0Zf!#>6R!#>'_P!#>-U+05J!#>3%I!zm$!#ik~!#ik8!#>&/!s+$!#=z~!#=zKQ!#oN53E!#vBCT!#3d'7z!~rCQ1CQ3^!{`&1O2S8[!z'/!,<D$p+057O!,<Gq!s+$!wc~!wc`!wW/!wo0!#{&~!#8A/6jO3S8\Q3Pg032eS8]Q!#_X+^O2S8^Q1;O3S8_!#RV'!#9JF8\Q6kQ!s[+!#zlPwQ1if0!y>%`Q1}!$&h%if1f2O2S8a!,`-2!#u2'Q1P!y`'6O!,V#$!y`~!y`MO!#pT$>Q79O1g039\!#q?&!-?,/!#pZ%!#qn$qO4Q1JQ79!$9_%,7AMEMCPY!$<c$p+05<p+05>!$:v5;!#Dc$b!t%1!s<&cQ1qf2p+059Q1df0Q!#rB3f2O2O1S8d!#r$38d!#9w%e!#r$G7@!sX$!s?,8dO1S8f!#pC%8f!#qS'8dQ8f!#qS-7BQ7DO<f1O4S8gQ8e!#pH5<O1!uI%hO1S8iQ!#o^'8h!s>%j!#pH'!#>=$kO1S8l!sN-!s7$mO2S8n!#Ms~!#MsJ!#@b>!#Ms8|O2S8o!s:'QQ7RO3S8pO3S8q!#N%%r!sa:oO2S8sQ8pO3!sP$!#NGC!#N&-!vm$tf7!#N&,!#p405O2S8u!sG/O4S8v!#N}77Z!so0!s2-S8wf3!sL'V!s@1x!sy%y!#o{v!#ok/8O2S8z!#G}'{!#Jz:9O6S8|!#P-~!#P-%eQ8@!#mb+!#q-F!#mBP7z!#RF$!tw]!#bZ+8}Q!#jCH!#i#\z!#P}%~!t1D!#gJ}!$7f+90Q8G!ufE!#N]J!t,%8\!#<9'S91!#NNw!#N:Ai2g4__p!#fS$gi2h4__p!#fS$hS92!#4{P1SQ7{f7!#eV3!#NG$9!#eV1!#N[%!#N-+2!#e9$!s9%82f>!#e@-4O2S93f@O2S94!#N<%BO2S95!tE$|fDO2Q89!#8T&if8f9O2S96!#MNW!#MBN!#M6A!s+$g!s+$hS97!&s,%Up+05RO1Q1YO2S98!#MZ/!#dm$7jO2S99!#Mh5!#M_1!#MU$!sx,!#N,&!#MV&Qp+03Yp+046p+04:p+04Jp!#d^~!#d^D!s+$!#Hl6!#>T$8iQ8jQ8lQ!#=Xs!#HlE!#=US!#<{'8r!#<]7!#:l[8|!#7=AeQ6kQ!#IU$8^Q10Q4yO1O3S9:!#tR'!#9;q_!#KJI!#~r$8zQ7hO3S9;O3S9<Q6kQ!#}d,!t3<c!t3A!so%!uZ-!#c[_nO7S9=!#:E]pO7S9>!sg[u!#;-$9?!sg[v!#bnC6kQ9;!y#L!#b@P8\!#b@$9@Q3P!#P&-S9A!#:m~!#:m8!#:e$!#:QOf7Q1Tf4Q4{O2!#:@&f9!#QR&Q1Vf4!#`G$9BO2S9C!#xh+f:Q1TQ9C!sa&!#:V%6f<O2S9D!#:Y+3O2f>O2S9EQ83Q1SfBQ1Tf6Q1Vf8!t%&F!se%TQ6|f8O2S9G!,^S%1if7!#zp$QO2!-4r3!#:f~!#:f8!'-d'!#9f'O2S9H!#xI/7!&-q+O2S9I!,c>%7`Q2YO2S9J!#:kY!#:fC!#:&$!#:f~!#:f~!#:fP!#x5~!#x5,pO2S9KQ7S!#P]%S9L!sP&!s/9!#;D+!#Q#A8u!#wm-!#Pu'7Z!#x+/9M!#xj,8?!#PD+X!$A>/9N!#xN]8{!#xNG!#w<[!#ue<!#6]E7eQ!#<&$O!#<&/S9PO7S9QQ!#wwF!#wXD!#w9D!#vWE!ut9!#99FAQ8@!$>G$!$<P'!#>?A!#MT$A!#:rK!#iN,!y3Q!#O'E!$G0'!#C2A]!#<v1S9R!w<D!#y2+!#P,2!#<Do!$6~$!#wSu8MQ8NQ8RQ8SQ8TQ8VQ!-aC&Q1af;!#;2$Sf8!#O`$!#<c%<Q8WO2Q9S!#;[$w!$6k%!#v~$Q1Tf;Q1Vf<!#<%%TO2O2S9U!#vJ%:Q!/&c$TQ6|!#<x$!$v5'if;!s8%W!#vJc!#<LT!#vP~!#vP1R!$5U/!s4%E!#OtC4!$]b$p!#vV2J!yh$!#P'~!#P'~!#P'~!$$5@!#<@38oQ8<!#<5'X!#;{&X!#exI7Vf:!#;w/9N!$5N?:O2!#e0/9Y!sf0!#<8&8>!$W$-!#<5an!#NG[8B!#6<Ab!#OY1!#:,Y9Q!#<~;m!#9jF!#Q'O!#d'D!$MJD!#cdD!#T>IxO3!#N`/!s}C!#:<O!tiW7x!$5?/!#;0+A!#;0~!#;0$i2i5__x1!#tp$i!#;?;!~KM!$3]05!$JN%!#d6-7!#d6$Q1Tf7!#P|/!$2C$Q1i!$2F$7!#:w%ZO2S9[!$Jg39O2S9\Q1TQ9[!#Q00U!#d`&84!#dV$]!#Q:+=O2S9^fB!#<?%if6f9!#P_%Q9UQ8Y!#<,%<!#<,$9V!#Q6%9W!#Q0Y!#;zri!#<$:!#;t-!#;nS!$#A$!#;qR57!#;l,+05K!$3I~!$3IY!#Q6~!#Q6I!|-0!$-j3!#Or-tf2!#:H-_f1!#:c%3O2S9`!#:2,!#K+V9@Q!$|W'8@!#xN&7O2S9aO3S9b!#I6G!sf%9bQ3O!#Kr$!#qs+7!#4KR!v81!#G8&8`!|z&if2!up%c!#G:&Q9c!sB%8`O!$}R1!|V/f0!{01!#Y?5!%30r!s+$!zc[!&/E&!$-k5<!#\'$dQ!&/L+!u~$!$-<+!%B2$+02Df1fof1Q7!st==!st%eQ!&0L$!s3$fO2S9gQ1wQ9f!t%$!+@j+2S9hO2S9i!#6N$!sL3Q!tJ%S9jg03noQ9gQ9i!sL37BO2S9kO2Q7?Q9gO1!$0&,w!$/}/w!s=&7?Q1w!%8z$O!%9?$!$zm&9lQ9fQ9!$00&9fO2Q9hQ9kg03oXS9mQ!#:/5iQ!$z<8!s1/i!sS&!s~$g040>!s7%g040a!$6[$0O2O4!$za%L!s+$WS9nQ9eQ9e!t^'eO2!$1Y1BO<O6f0O4Q9j!$3Q55O2O1S9o!$3Q39o!$3Q$9p!$3QJ9o!s?/9oO1S9q!tg'qO2!t#,9q!$3Q64O4Q9p!$3N5!'oE%S9rO!-uu&1pQ9rO1O2!$3H+7O2S9s!sH0s!sH%!#`}~!#`}9!xl,!#6m9g!#JO19`!$zP-!s2/O4S9t!$0Sv!#Eh+bO3S9u!$&E1!#o4D3P!#72&uQ3O!$/X'S9w!#Ds,!$1C95O6S9x!#D|SN!#D-0!#3k%!-r>$S9yf1O2!}q$!~Y$y!#3#%S9zO2f4!#A0?Nf0!su'!#4_&!#4P$IO2S9{!#5P$9{Q2x!#Cl$Up+05UO1Q9{!sX+fGO!%6o~!%6o>!#7z5i2j3Hx!$c3$jO2O2i2k2Hx!ve$k!}[&5Dp+05<Q8!%gx,e!%6O%!#7%,|Q7<Q9|!s?'QO2S9}!#6D=9l!sN%Q3x!~D40O4S9~Q9}!#4;+8m!$@W4m!#4+$:0!$@WKm!$@W/mO1S:1!#4+%:1!#4+'8mQ:1!#4+63O4S:2Q:0!#4/5!'}6%S:3O1S:4!#3h+:!$a5$:5!#45+6O2S:6O1S:7!sN-6!sN%8!#4;~!#4;<!%<uC!#PCU!-`q%!$^\':9!~QC2O6!~NBNS::p-0Q9}f!+Og-NS:;!}U%!&[F&5U!$Ga0T!v}%<!y^+4!sT4!#?o2!sY&=!sY0g01GJS:>!s[%!sv-3Q!s;+!%;F,!#?d$fG!$Rt~!$RtRi2l3Hn!~U%li2m2H!%?}$mp+01efn!#uf~!#ufr!#u`8~O2S:?!s:0!-jh&2S:@!$H2$:A!#`o&:B!sn&:B!#`o=!$Fy,8wf7Q7WO4O4S:C!$F=w!%3K-!$U<%:D!|X+EQ8|O7S:F!#_AY!$2P<9P!$1b=mQ7c!#_3F!$0q\fQ7p!t-F?!#^Pd!%&iJ!wP&!%TE+!#^$u!#q~j!#]X,!$Yt$:GO2f7O2S:H!$/T15Q9B!%%15!#^K%O2Q!$/<$7|f>O2!$/2$Q7|!#^O$!$/%/7!s0%!tD$Q1af7Q1c!%W#%!$/#~!$/#@!#qM12vQ4|!#\]8!#qH:!%`>&!$-HD!#7J$!#TS~!#TSMTQ4xQ2?O!$-T~!$-TR!z\&!$d0T!#4kP6m!#L;F:D!#6K%I!$@/I9x!s}A!so%!#n&/S:!$<EJp!sb1!#3VL!#38%S:K!w&1!~B$!#\w&:G!~c%L!$:f,3Q1TQ:L!#h\'S:M!~#$t!%pe2!%i=/!||%S:Nf0Q9!%Pm&2YO2S:O!|<0m!#LN~!#LNRf3!#]L+2?!#]41!/tY$2S:P!#]2&Ef1Q!#IV$:4Q:5Q:7Q!#H]~!#H]=!#8<H!#A491tQ40O1S:QO2S:RQ!#@v,S!#@v&S!#@v-S:T!$7c>tf8Q7Z!$7^,!#{&%X!%Qv1!#g;+:U!#{438u!sT0!$aH,8!#Wn/:VO4S:W!#Wsw{Q!%&<-!sSA8@Q3PQ71!~4+S:X!#@bY:EQ7_O7S:Y!#C3qc!#5FF7t!$N]%7b!$N]$:Z!$6}%!#5QD!#ANE!%Hp+:[!$a]%S:\!vHZ!#P\B!$fO+2Q41O!%L},:]!$NY$:^!#Did!tkdnO2S:!#}Q&S:`!%4y$:a!tG}!$iR'!{;BzQ6kQ:Z!{;-b!#GMM!tnW:D!}'0S:c!}-G:I!#<<+!$#B~!#HFAS:d!#73M!#Gj%3!%~w$wf2Q74!#<P$e!#Hh/!${J$:f!$dU$S:g!#=L%;!#Hh%7Q!%3k'O2Q7~O2S:hQ81Q83Q85Q8XQ9G!#bg&a!$d%%:if:O2S:jQ1wf:Q1iQ:if9!#=x$!#HRO!#HXT!%IgGS:k!#Ha]T!#eA'HO2!#?U'fGp+03Sp+03[p+048p+04<p+04Lp!#~#,!#?4$!%#'~!%#'L!#qP$!#e12!#?p$3e!#Yn~!#Yn~1CQ9K!$;?&sQ7RO3!#?X'l!sP=;!${:+:@!#?n$m!s^+n!#@8&!s/+l!$Q#A9_!$z8:!$;:,!$zD/3Q!$yx$!#Z^~!u`$@Q9aO3S:o!#5\'pQ!$y]F!$f,y:ZO3S:q!#>C/S:r!#>F<8}!#[>k!$djD!#=7D!$Q4\:o!wP$Q!$z~-!#:^A!vE$!x$+!$A&[90!tnBj!#=1/S:sO7S:t!t<C!szAyQ6kQ9a!sz+u!su+!$0i]!&<W,8@!&<;$:vQ6x!&-P,!vo@vQ!$0^0O8S:w!#_<~!#_<n2!$=n$S:xf7!$gg5!%aD71!#_9-!$g>$!$Rw-7f8O2S:yf8O2f5!$2c&f5Q87O2Q:y!ss'!#_c&8WO2S:z!#_f':O2S:{!sy,96!$3`%aQ1af:!&2F$:|!#_w%Q1TQ:|Q96!#>X~!#>X%!#`2d!$gO-!$=n%!$gTO!$RF$!$gY~!$gYZ!$8W+!#|F+2Q2?!xn&dQ8bO2O!$h&~!$h&~!$h&,8oQ!#=m,}!sE6!#>D%N!s+$OQ8;O3!#?&0~!#>A&!s/+}!$hKP4!$SR0!$h6<!$h]-;0!#>Z]:p!$h6G!#=wQn!#UGGeQ!#U96!$gc~!$gc~!$gc-3RQ7\!uQ%!#=$'!#P]C!#>&-!uyE!#RoD!$Rh,!#:V2!$ez~!$ezh1SQ:xf9O2Q!#Pa-!#4;&f!0fl,Q:yO!$Qv$f!,{o'80Q1Tf:Q1Vf;Q1X!#Pm$!$P[%8!$0\$;1Q8Z!#:~,if9f:O2S;2!#:4-;!#:4$;3!#:4,;3Q;!#QfZ!#::T!$ey\!#sRZ!$Q-4!#:T;ep!$eo2!#9c$!#:Y~!#:YVc!#:Y9cO2O2!u;$6p+05!&jm$p+04op+04np+04mfig03A<S;4!&gi&Yp,1K!#Rk$f!$R2~!$R2R!#tfT!$#AJ!#^[$!&T`X!&TC$:fQ!&T88Q!&S}~!&S}?!#z592Y!#z5~!#z5P!xGF!#U2?1Q6k!#c&+!%]oNTQ74Q:L!$U+0Q7!#v2~!#v2Q!yl$PQ1!,du'2S;5O2eO8Q7:!u:$QQ1C!'R%,ip,1Ef0O!&u8,i2n1z!uo$n!s[%!$<6$!s\,f0!sS,!sN%p+04<!$<`'QO2g041Ep,1!-PW%!%]U&p+053O6Q!#3='!#6z+Y!#Gr,fQ!#G_~!#G_M!#3J\!#VF;!&j>MR!#Sr0!$#EN!#?-+SQ8[!&iC%f1Q8a!#~d<f0Q98!#Na85I!$\{~!$\{S!y3~!y3U!$Tq@9`O4S;6!yF[x!#\fF!%HO%@!#xp$;7!#GU5!#[`E!#Hr&;7O3S;8!z4U!$T/8f3!z8%1Vf2!$p=$;9!#Dc&1iQ8a!$P=$;:!%Bc'3!#Es'!#DJ?!zn$H!$mA8!zx0!#7E~!#7EQO8Q9|Q!$R<$!$-&~!$-&IQ::Q!$MP&!'`&'!$LC/!s<,!$LD/!$L@~!$L@T!s+$l!z<$mOT!'-mO@Q1`Q25O1S;;p+05>!'-u5;!'-u0GQ1<g03CgS;<f1Q!13o%Q9eO1S;=!',K$!sK$Q!sF%_O!1$3$!tT$!',`6!/u{5!sR$:g03DQQ1d!$4X$;>g03EgS;?!tw%;=f4O!'2Y'5bQ1sf0!sT&4S;@!tV$!-<i,+05?f0!,|-'!s?+f2!,|D,S;A!tV-I!'rB$f0O2S;BO2!s$/i2o4me!1%C%oO2i2p5regs!s7%p!+#ZP5AQ!wF%!,[m55<!wF5!vy&!1+<$g!1+<$;CO2S;D!%w7$!$T{2>O1O2O1S;E!wg4!1+t+;F!wj<C!wj;Q;>Q!wX%?Q;Ef5!wX,!wH8@!wH/!w22!w$3!vx'!vo%!vmPB!'7+%@!vm6=!'7+Zc!wo$!'7+1?!~u-!$<[$!,W@@cf0O8S;GQ!'7Q/!'7H&6S!&q=$;HQ!'7bC!/$F$!$Z;+!'7b+@!'7bBD!'7bQ!w;IC!{&&!/,h55>!{&7!zj:@!zj'I!y_&!zU=E!zUEAQ;If7!zUBB!zUV!v1GD!v1&!0&s12!x-$!~592Q;!}G$!v87A!v8'J!}|22!}|,!vJ31Zf4!$ld$!vP$F!vPEBQ;Jf8!vPBC!vPT!}wPF!}w&D!yb6A!}w`E!}w2C!}w3!}R2!}AGCO1O2S;K!}D8D!}DCHf!sd$L!}GO!vZA!z3%!vZ24!vZ6!yV'4!z3+;KO1S;M!yv24!yv@6!yv$!u73!ym3DQ;Mf:!ymBE!ymN!uy>G!uy&!/-+15p!#?U$!uy75!}->D!}-'N!v625!v6@7!}--I!}-EEQ;Nf;O3f1!#@a-1!#@a&!vL6F!#@^73!-BE:5{!v]0!}FO!,c@%5!,c@55E!}F`!,c@15G!}FfG!}F%O!}F8!,cCB5L!}F%P!}FN!vT:I!zE&!'~;17!yj$f3!zE78!}@,OO1S;Q!z028!z0@:!}@%P!z#AHQ;Qf>O3f4!z#/4!z#>I!z#86!z#<z!sw$!}e5!u=+9!||>H!||'R!ur29!ur@;!||-M!||EIQ;Rf?O3f5!u{/5!u{>J!u{87!u{A!/Ho[5!,_R%5!,_R55I!}%`!,_R15K!}%fK!}%%S!}%8!,_UB5P!}%%T!#;IN!y+';!ya>J!ya%!y^2<!y^@>!|R%T!yUAL!}Y$SO1fBO3f8!yZ/8!yZ>M!yZ8:!#Q8/U!y]68!|X<=!uC@?!{{-Q!{{EM!ve9L!ve%fCO3f9!ua/9!ua>N!ua8;!|=A9!|;Z!,[F%5!,[F55M!|;`!,[F15O!|;f!1j%$;V!|;8!,[IB5T!|;%W!|;W?!yD@B!{a%W!y;AP!{a$VO1fFO3f<!x~/<!x~>Q!x~8>!{a0X!y%6<!{_1!u%2C!{G-U!{GEQ!{G9P!{G&GO3f=!uG/=!uG>R!uG8?!{GA=!{EX!,V{%5!,V{55Q!{E`!,V{15S!{EfS!{E%Y!{E8!,V~B5!1K<S!y#1E!y#-W!y#ET!{3$YO1fJO3f@!xj/@!xj>U!xj8B!{30Z!xm6@!{10!tV-UQ1`Q:=O1fKO3fA!tV/A!tV>V!tV8C!zBAA!z@V!,R7%5!,R755U!z@`!,R715W!z@f!,R7;5!,R7B5!,R7R!x3/W!#3d8V!#3d%MO3fC!xH/D!xH>Y!xH8F!yx0[!xK6D!yv,!t3%E!t3>Z!t38G!yUAE!yST!,MB%5!,MB55Y!yS`!,MB15[!ySf!,MB;5!,MBB5!,MBS!wh$G!wh>]!wh8J!xu0\!wk6H!xs'!sv2^!sv8K!x`A!-wKQ5!,H<%5!,H<55]!x^`!,H<15_!x^f!,H<;5!,H<B5!,H<R!wS2`!wS8M!wSALO2g03FoS;]Q16!sh$1!#T8$!#J5%6f2O1!'[7$!s6$CQ5xf!$qN$!s/$!u%$S;^!t&%!sI,2f1!sI%2f0O!22H&6f3O1f!1ky,S;_Q;!1Gg$6f4O1!t$$!sB&g03GMf2!tJ%f0n20010!s#$12!s-%0i2q2b!v1%qi2r2b!%a5$r!s+$WQ!uJ4;!$Eo$q!s+$!1yF$Wf0Q1;Q26Q;;!+hz&xQ1;Q;;!w?$4i2s1!#|?$s!ww&!2$$$25!2,C&;Q25O2dO3Q1<eQ;;O3Q7:Q1<Q;;!wj$!{=9ef0p+05!+>}1S!x8%!+RW$O4i2t1!$Kc$tfJQ26f0O6!sw;!//G%5!//G1R!zT$fN!|6'!#9S$c!#9S8b!#9S%YO3Q1Ag03H1!{YEc!#C$$`Q!%c,'Z!#Yi$a!{f&S;b!to$!tt%;`fZg03IEQ!s=&O2!%V[+;!/0K,!s9-QO3S;c!%V[J;a!s?/;aO1S;d!xK&;dO2!t#,;d!%V[6YO4S;eQ;c!%V[5d!%V[%;fO1S;gQ1!%V3&;f!s>%h!%V[+\O2S;iO1S;j!sN-!s7$kO2S;l!$,{~!$,{992Q!&^K/6:O!&^K$!$NW/!&^=P!sj%!y'&!$y5'9p+04Ap+04^p+04!xZ$2p+061!&^=~!&^=Y!x]%;gQ;hQ;jQ!wat!&58Q!$W#D!$a21:?Q8q!$`t&;m!sE&;m!&t5J!$`9$f4Q7ZO4S;nf2Q!%90%:V!$`HD!$[~B!&--7!$<kP!$w8B7tQ!&4Wg!%8/<!$w|>!$b,B!$uQ$!&4sO!%6=D!&qYD!%5>[8GQ:s!trFu!$@cH!&]I'8@O3S;oQ!'-M0!$a-}!&]NGS;p!}3Q1GQ1Cf2!&Fq%!$td$f6!&]a0!%3I&2Q8OO2S;q!%Io,<Q1TQ;q!&3M+81Q94Q85Q1SfDQ:zO2Q:{!$Bs%96!&5%$!&2hX!%3Es!s+$gS;r!&]%06!-r'$!#9;'!&\m$!&\bF!#>s&q!#>s$s!#9J5fF!#9G~!#9Gvg03JWQ;`Q;aQ2B!s/&!#9[~!$ZM~!$ZM+!'9@%\!$ZMW8`Q8`O!$ZM/f0!x\6O!'?\~!'?\R!wz~!wzR!w}6!$R%-!w}?!#6p$;o!w}N!s+$Y!#5I,!$P/$`f2O2S;tQ;tO!&5e5f0Q!}w8O!'>=~!'>=R7O9Q2:!#KD&f0O3g03KkQ1s!#LZDd!#U5&!#4b$[!#4b$u!#LW'vp+05ef1!$As$f0g03MJQ;v!s6%!+%j$O3S;w!t9E!/Nm$;k!t&&f0!''N/!sU4!#KE%x!#i$$!&&3%;x!tz,]O2S;yO1S;z!#9l%;wQ2B!#r^$!%-s$wf2g03PAS;|O2Q1TQ4x!'kK%0!tF<g!tF%}!%H9+1iQ;}!tF,^O!-{1%!#ON-!sD+_!v`%~!#O]4~!#O]$<!&#:K;~!#O]/~O1S<!&#:&<1!#O]+~Q<!&#:7^O4S<2Q<!&#:6i!#O]%<3O1S<!&#:,<!&#:$<!&#:,aO2S<6O1S<!&#:,!s7%8O2S<9!%,M~!%,Mu!%w[+tQ:QO1S<:O1S<;O2S<<!sJ0<:O2S<=Q:!%,I,<>!sv&<>!#KS+S<?!#KV?8tf9!%^#07Y!%,$-!%]j3!#L/&9!s648>O4S<@O4f9!%xu%!&&#`!'g2&2|!xg%A!'am0<B!#HAY!%,eFtQ7]O3S<CQ!%AlL3R!&7`+<CQ<A!%>['!#NJ[!#NG@!'AR0!+06-!%1=~!%1=?tQ9;!%_PK:[Q7p!v<^:]!',0$<D!ubD!'A8Z:`Q8GO7S<!%3'C!%|jO!%2lV!yu%!vu+Q8}!'hu6!%1B~!%1Bf;!'~C'i!'hO$S<F!#<7/<F!$2l&Q!'hc&f=Q!'hF&8Qf>!sB$9]Q!'@g$8U!'@g$XQ89!#<I%9Q7jO2Q9\O!%0e~!%0el!#=9'vO2O1S<G!&[&M6?!#OD$fJfFfGp+04>p+04Fp+04cp+04gp!&Zm%66!%0e~!%0e]wf3Q!#A=,3O2O2e!yr$kf0O1!#As%2O2S<HQ3`!sZ&4!sZ/4!#Aq$n!#nv&!#@%$sf0O1!#o4,2110!s3&!sF%!s+$I!#j2,u!#AS4u!#AS%I!#ASKu!#AS/uO1S<J!#AS&J!#AS+uQ<J!#AS6ZO4S<KQ<I!#AS5e!#AS&LO1S<M!#A',L!s>%NQ6TQ;yO1S<O!sD&;zO2S<P!#AA~!#AAD!~k9!&9~8}O2!%we+!#@X+!#@S'!&92D:!'|/[oQ!+H]]7f!+%^^7u!&seG!&7Jl!'To%!&7J6!%W2}!y'D:HQ!&6A$9!$%@%TQ1Qf6O2S<Q!'Rm&86f=!s0%<Q!#aH$9Z!#a%$TQ6|f6!s0%1!+nC&6!&6\U!#8ON!&k{A!%ApJ6;!&6D0!%AS$_!#7q&53p+062!#7l%!#7H$!#7l~!#7lKS<RQ76Q!#4c$<MQ<NQ<OQ!#3y~!#3y@!#3d&!%4,S!&40J!%;R$!&40]!tv0!&3R$1iQ6~!za$!&3ZE!&3W$!&3L04VO5S<!wq%!#[E~!#[EMf\O9i2u3AGW!s9$u!$}F-6RO4S<TeQ<Tg03QTf1fQ!s>%f=f0f9Q!yl~!ylQQ:KQ:NQ!vz~!vzU:!$5C0BO3S<Uf1fQO3Q1CQ;wQ<Uf0O2S<V!#]b+6S!#H9/!$ym$2S<W!#];${!sM&2Y!#BL$!#]>$Q1d!#]//6S!#\o+!s`&!#\[4`!#FH$Y!#B-3<Y!#B-%Z!#B-J<Y!s?/<YO1S<[!#B-&[!#B-'<YQ<[!#B-6_O4S<\Q<Z!#B-5j!#B-&]O1S<^!#B-,]!s>%_!#\[+bO2S<`O1S<a!sN-!s7$!sA$c!#\[~!#\[c!&:L,!&8wD!&7\D!&7=D!&4~D!&3}f!#|fD!&1cf!&16H6p!#X@'S<d!#TG~!#TAm:eQ:gQ!&097!&/~'af8!31%%!#{_~!#{_L!%]2\6@O1fJp!&/s/4?p+04!s0$dp+04hp!'Cl%67!&/s~!&/sX!xN$!#Ru$!#Rk$!#7X'4!#7:$4!#7U'!#Rk81!#RkB1CQ<V!s},1O2S<e!#9%%!t$$S<!2se-I!$F[-f4!$FX,S<gf9f1g03S:S<h!&~v%!#o:1!+-/$<iO2g02f=S<j!'#I%<i!#I:$<iQ9fO2O2Q!sA%!&5$$!tU$k!sv6i!sv%l!sc&lQ<kO2!$HK/kf3!tq+f0!sy,3O2S<m!sy6j!sy%nO2g03SaS<oQ1@!$B{%l!$B{8k!sY%pO1fbf4O4Q1@!vB,0!$IZ'0125S<qf3!sq$f4O1g03T=S<r!t&%<pfbf4!#<L+<b!#<=4b!#<=%s!#<=Kb!#<=/bO1S<t!#<=&t!#<=+bQ<t!#<=6aO4S<uQ<s!#<=5l!#<=&vO1S<w!#;m,!s7$xO2S<y!#<@+dO2S<zO1S<{!sQ-!s7$|O2S<}!$BT~!$BTJBO!$BTd!sj$!$BT,@!$0-'Ip+04fp+04jp+05:p+069!$03~!$03XS<~Q!xc%<wQ<yQ<{Q!wdt!$BWEQ;pQ!$4}3!-'W$!$4}]yO2O1S=0!ws6!$4}$!wp~!wpu=1!wp~!wp%!%[-b!%ZvD!#BLE!$51,!#Ce&!2zy8!#vYV!$6<%!&N?'=2Q9xO7!&|WC!%ZvCwf!'@0$!#<O%8af3O2S=3f4O2Q!2z#6!#Ap3N!#:S-KO2S=!,?d$!#9{2!{~&=!-R<$=4!{D7!'/~~!'/~SO7O6!#=@/lf4!#=@,!sK$ki2v2Lo!vx$v!$[v$TQ<nQ<mO2Q<h!v4&4O2S=5Q1iQ<p!#;x'2S=6!#?+'=5Q=!#a[%=6Q=5!#?G35O2S=7!vw85l!st%8!t%/9!ss&9Q=7!#?W1nf6!#?W76O2S=:!t19m!s|%;!t1/<!0$S$5f7p+01af7Q7<!st,7O2S==!st9n!sg%>!st/?O2!v#$!sY$=>!%b+$=@O2S=A!'3H@==Q==!#>o%==O2S=BQ=?!sm&7BO2S=CQ!'BO^9nQ=>Q=>!t2'>O!'Ar3S=!'4a%Q=A!#V|5f!#7x$E!#Ae3=!2}w%=F!#AeJ=E!s?/=EO1S=G!th'G!#Ae'=EQ=G!#Ae6eO4S=HQ=F!#Ae460!#Ae%=IO1S=!,>~,=!,>~$=K!#Ab+hO2S=LO1S=!#rT,=!#rT$=N!#8/~!#8/U!'AND9!$&oC9v!sH+9x!#SGU!#6w09!3><$if1f3O2f2O2f5!#6kJ!#nA$!|a'!|}%OO2S=O!|R&O!'?d/6FO1Q=O!#6d,fKO!,[Z$!#6f~!#6fKi2w4Lo'!#6O$wO2O2i2x3Lo!%b`$x!#6T&=<Q=:O2Q!#L]-oQ1`Q=>O1fef7O4Q<qf6!s>$f7O1Q!#K}$oQ=>fe!#4L%TQ=?Q==!#5s%@!#36%P!}3-T!}-0T!s=&7?Q6s!'OI0!sp$CQ=D!#4/%=B!'@C%=QQ=PQ!|r%=JQ=KQ=MQ!{y~!{y<!#JZ4F!#JZeF!#JZ1Dp+04Ep+04M!#Ec&4np+05>p+06=!#Eh~!#EhX!s+$wQ!wm~!wm-!#JcZF!#Jcb}!#9i$R!w|6!#Jc$!wy~!wy~!wy~!wy'!#i^W!$G>P<=!$kC&R!&M;-!sM4<!sV-!sM/!&~4,=S!$G37;n!$F~+V!&M$/=T!$G%;5Q7X!&}m,!$Gw%>!+7]/!$Gq/!$G8a9a!$lNO!srA@!#M8/!#k&C!$EvV\Q!,J1/=U!,2e~!,2e':_!$JY&4O2S=V!$G<,n!$G<sz!$G<F!+OS'7e!&-&$=W!$GJK8}!&}z$=X!vXy!,MF1!'#G/Q7r!$4|\z!&~?$=Y!u+~!u+'1mO1S=ZO2S=[!z++\!+bmG!tL:!&i0H=WO!$OGJ!stAy!st$V!#X``!'Uu9AO6S=]!#uWG!$sC&9a!$Qq,O6!#ua2O!$K-~!$K-<B!+QpR!s%%GQ1Cf3!$sH%TQ;:f3!#Z^'1!+$\%7O2S=^!+eC/Q1af9f7O2O2f=!$aG'93!#KN%4!&hx$!&im24O2f?O2S=_!s<%9^fA!s0%<QfCO2S=!#rQ&1Qf>O2S=afE!sG%!,4w,=!&8@$=b!$:r,!$;6$fIQ1wf<!#U~$f:f;!tl%!sN$!#\m3!s+Y!$Lhy!s+$!+R|&!#^'3!#CF$=O!#H:1!#H7H=RQ=O!#C?7!#xo$!#HAH!+=]~!+=]Q!s+$w!#_73!#Ne$!#_70!{|$xf0O1i2y1sn200112y!#xo$126!s'$!sQ$!,r^$v!$M&'!sL:!%@G%!''5&1<Q<g!#uS+U!%@3:7:Q1H!4&H,p+05fO2!s;$!-@@Qjf5g03UNS=cp+05hg03W4S=d!$lB$XLS=e!s>$O!#y{,g03Z1S=f!4LK,!s-'f0f0Q2A!s2$n10112I!un$01260!+#5&!ss$!#\[&O4O2O<!uw$5Q!,zA$4OQ3vg03[MQ1qg03[iS=!/SN+1S=hO2S=iO2S=j!,zk%3vf0Q1qO!&OR$WS=k!sr&=hQ=kQ3q!sK%Q=h!sL$!#4W$g03\IS=!'lV%O2S=!'kw%=n!/'J+!s^$!u#&!#^$%3v!tn%\f!#_2'!%DJ$!,v^$3!t_&1!$q:%]!,xh$2!tk&!'|t&=o!tk$mQ7CQ1!,wt,=g!#U</p!s:$l!3e-%!s<%g03^!%mg'Q1QQ7DO<!,wv,g03_8!uL'!#6K&}Q=n!#72+!uh'p!s<$O2Q=mQ1C!#80+!$P<2!&pJ&:@!&pJ%!$P?:!,=+D!#C|P:9!#<Z:3O6S=q!#CT<6mQ3X!#>m0X!#<:G!$Df3!v`'!$=g$Sf!&h`&0!yE$!#8^$_!#7z3!$Dm+=pQ3_f1f2!&QX&i2z2z!#3[$zi2{2H!s2%{O4Q=jg03aB!zh&2O6!#d7$g03aa!/2u&v!,|O%gQ1i!|b0!z>$2O2i2|1!#3[$|S=rQ=i!3Le$3b=!si&!s;'6!{~&!#eC$=fp+05f!sy&g!}]/S=sO2!|J$S=teQ=tg03b\p+05jp+05i!tR$!#3%+!sq&g!~P7S=uf_p+05eQ!-,i1!}|$!tY/h!sf&i!#38/2S=v!~H'!si5Q1qf0!sE+3Z!s9%!--@%CQ=uO2S=wf0!vx&!-$>,!ug$!t~,qO3O2Q!--M'!sD$q!sG,O3O6!~i$rf0Q=v!#a4$!vi2!wd'j!u61!s]&2!~0+Wf0Q1qf2O6Q3rf!tJ$2Q7<!sK$!s3%1wQ1pf2!~M$O2S=x!/8t7f2!sL'!-'x'!-TA%!~z+!#lw$x!#lw%!t~2k!t~&l!w63y!#65,Q1pQ=yO1S=z!#6,%{!#6,?=oQ=yQ=z!#lw&z!t^14O4Q={!$1/,!3CP,!s9-!t7$|!$1/K|!$1//|O1S=}!tO'}O!$1/'|Q=}!#nH6cO4Q=|!$1+5!1?V%S=~O!+0s,=~!w+$6Tf6!s=-f!-Ti$!#nU'gO2S>0!s^/>0!sH/!wL&6!#;n%61!wL2>1!sb0!tW$!#o3~!#o3?!&\>9!#ZR/1!s6D3E!#ZI$!-Oe-!$zg`!'T20!3:&$S>2!#Zef>2!'~l/!sr+=q!#NcI!#pu'v!$=z%QO2f3!#J19Nf!%[~%g03fIf}fMO2Q44Q1CfM!y?&!'~x%!#HV$!|B,QO4O3Q1pfMO1fFfJ!&dF~!&dF:i2}5cstr!%58$}i2~!s5$!%:b$~!s+$!#p}6303Lt0pB2130i313Hj!s3%1i322Hj!s2$2pB0132i331j!s1$3!#4{+=w!#4W2wO1S>!#QH$S>4!#4WCwQ>3!#3-%>3!#673S>5Q>4Q!$R@$<^Q<_Q<aQ<cQ6T!#5i$>!42J&=zO2S>7!}U~!}UQ!#BuD!#\J<=q!{S-!,Y?D!{Q1SQ1vf1O2Q!,YE0!{I,!#r^&AO!#r^%!s5+p+068!%;j~!%;j?!zc<p!z\$!#?_0!#Sm$U!#@:+!#Bh$!uG$!#?p%!yQ;>6Q!y>~!y>C!&s@n!'u5B!&s3$!#et$6j!#et$>8!#`d5!#^|?KQ6kQ>!&ljU!&sx/f2Q1Tf0Q1Vf1!'3/,!$%,$!#MN$;9O!&t6>!#uh-!3X<%!$R^1!{%+!&tF~!&tF>!{%C!#G,$O;i342Lt!s;$4!#V@Sif4Q!#V;$gQ=dQ1CQ!#V1$gO!%AB,Q=s!#U?$eQ!4{C+p+05aO6!t@X!%tO-!0&B/S>9eQ>9g03iX!s}C!/ZK6p,2HA!#I2$<i!#Kn$dQ!%A6$<4Q<5Q<7Q!%@:~!%@::!$%g4?O!$%gd!sj$!$%g,=p!%-SF!#|l~!#|lQ!wa~!wa%!$%[Z?!$%[Y<G!wa6!$%L$!w^~!w^u!#>:%TQ<l!'11$wf0Q1iQ<lQ<Y!#6m$g02f]S>:Q1SQ!$^5&;!2F'%!$pT%p,1!$pU/p!/\%%2S>;O2O2S><!$q$+!/\,&!sW,4@!sK%=!sK-B!sK4C!sK%>!sK-E!sK4H!sK%?!%P{,j!sK3!$:8$S>@!sK,!x]'!$rj/!s;'Q4oO2S>A!ui-5\!t>&!$rK$3`!sx%BO2S>CO2S>DO2S>EO2S>FO2Q>:Q><Q>F!s/$=Q>E!s/$>Q>D!s/$?Q>Cg02^1S>GQ>@Q>B!#Sn,8!#Sn4!'GI%>H!#SnK8!#Sn/8O1S>I!#Gf&I!#Sn+8Q>I!#Sn6`O4Q>H!#Sn5!1rj%S>J!#RR/J!#SX0cO2S>K!sH0KO1S>L!#Rw~!#Rw=!$0DS!%Om/!%Pn9<!/s4$!$0E'<=!%PU+>M!s]&>M!$0H-!%u-;!$0I,;0!%PI?8uf9Q<@O4f3Q=TO4O4S>N!#DGB!%OM[!+_OQ!%Nm~!%Nm$!$W:0!-;Y~!-;Y+t!#~J-!,Tx$>O!$/j~!$/j4;8!$/Q2!$/2F!%O:D!$,pD<E!$-:|7!+vR&S>P!wVBbQ6kQ!'9U7!tc9!%x:,!tnXRQ!+h?-!{kG!':U+7!$+Z~!$+ZM!#5NO!%Pb-1f5O2S>Q!%dS/>Q!%Pb'1SQ8L!$+W38f6O!$+W%S>R!$+Z5!+,r,!$+I&8UfAO2S>SQ!$+B$9^fEO2S>T!sC%Q1T!,C-%O2Q9!$w8%!$'x$Q1wf;Q1if:Q!,B{$!%Q^]!$'z~!,BF8!$GY'xO2O1!#ES6!#Q`',1K!#Ea+fH!$'_3?p!$p[&Hp!'[H%4ip+059p+068!#EY%!,,K~!,,KQ!#;O&O3O3Q!%mq4!'PK%4!s>2!#E8&4S>U!sY3!/z>-4S>V!sF4!10&-S>W!sF4!0|D-S>X!sF3!$0v+YO4S>Y!u%4!#Df,4S>Z!t-4!/zP-!&GK&!s$/f1O2eQ;wQ5~!s1$!}w$!$,T%OB!5A;D5O8g03k7S>[!&K0L!0P]%5!0P]55i!&K0_!0P]15!0P]3!&K0C!$i&,!&Js-!0PHB6!0PHMfZQ>[!vCD!/VN%5!/VN1[p+05h!vC`!/VN15!/VN,S>\!vFKn!vF4S>]!u#$!vI'1!&`l&[!&i6,!&a/1]!#Lu$Zp+05!/VWEfVg03:bS>^!vU;!2DX%5!2DX1!t/$gfV!vU^kfV!vU0!2DX,S>_O<S>!$>[$!'>IBVO8S>a!v}Cl!zE8jfVO3S>b!v}0Z!'CT,>c!z]1_!vz&!2E-5S>dO2S>eO2S>fO2S>gO2f7Q>^Q>`Q>gg03kQ!#^nVQ!3c^%!vR%6fVQ>_Q<Uf1f4f3f1!#`kSkf6Q>_!zU%!3X2Df7Q>\!3X,W5lf7Q59Q>\O1Q5:!s-&;!s-%4Q!s-$!3Or0!sA&!3Op8!sC&!3On5!s@%!#<H'!3Wt+<!%Io$Q5yO2S>hQ!&yK0f!3[%Ff9!zb0!y\,3!v2Yof:Q5!sz1!,#},S>i!vJ&i!vJ&i!vJ&i!vJ5i!vJ?i!vJ<iO!3[@h60f;!uA3!/a+,S>!2Lm$Q!s-%;!s-%4Q!s-$!uA3j!uA?j!uA<j!uA5Q1<Q>hQ!&vB0f!3WyS62f=!uS26!'h~,S>k!uS&k!uS&k!uS&k!3Uu/f!3UrE!t20!$7'->lO1S>m!35,'>m!3@9/f!3U|;Q!s`%n!s`,n!s`4E!s`7;!s`&o!s`,o!36B/f!3Ue8!s]&p!3,J,f!3U=%>p!#8k$5?!s8-!&lk$!2nQP63f>Q>p!2of,>mQ>nQ>oQ>p!3L05!yr'!v|/!'n],S>q!z2?q!z2<q!z2=!&uA/!s2%f!5Z-&@!xwR!0]2-1S>r!wX,r!x:1!3Rq;!su04!up/sO1S>t!sx,t!sx4!y4;!s`$u!s`,u!y41!3Rw8!s]&v!y4/!3RY%>v!y4+!s8,!y4X6fAQ>v!2ut/!tF$Q>tQ>uQ>v!3RC9fB!v^H5!v^/wO1S>x!u|,x!v^1!3RO;Q!s`%y!s`,y!v^1!3RF8!s]&z!v^/!3R$%>z!v^+!s8,!v^X7fBQ>z!v^2wO1Q>xQ>yQ>z!3Iy3!|o7!/jl,S>{!|o?{!|o<{!|o=[!|o>D!x6H7!|e1|!wQ,|!x31!3Ok;!su0!#lO,S>}O1S>~!sx,~!xK1!3Oz8Q!s]$?0!xK/!3O\%?0!xK+!s8,!xKX:fEQ?0!xK2}!#:`%}O1Q>~Q?0!3OK7fF!v#H9!v#-?1O1S?2!v#+?2!v#1!3OW8Q!s]%3!v#/!3O9%?3!v#+!s8,!v#X;fFQ?3!v#1?1!v#%!s-$?2Q?3!3G|0!{O8!2I|,S?!3}U=Q?!3}S:!s@%!{O:\!{O>H!wWH!0d2-1S?5!wT,5!wT1!3M%8!sr0!'r%,S?6O1S?7!wl/!3L{%?7!wl+!s8,!wlX>fIQ?7!wl26!wl&!s-$;!s-%?7!3Lo5fJ!uHE!'t5,S?8O1S?9!uH/!3Lf%?9!uH+!s8,!uHX?fJQ?9!uH2!3{s$!s-&;!s-%?9!3FC-!z98!2K$,S?:!z9?:!z9<:!z9<!$ca'N!$ca9!zL+!w3%L!w3E!'lK-!3Ju-f!3JV'!sU0!3oO,S?;O1S?<!wM+!sX&?<!wMYBfMQ?<!wM2;!wM&;!wM&;O1Q?<!3Jj3fN!t|8!4kP,S?=O1S?>!t|+!sX&?>!t|YCfNQ?>!t|2!3t{$!s-&;!s-%?>!3Dv+!yI8!0[/,S??!yI??!yI<?!yIER!yID!vg$P!vg8!'gh-!,M/&?fQ!sR8!3hk,S?@O1S?A!w%YFfQQ?A!w%2!3p>$!s-&;!s-%?A!3Hy-fR!te8!%H/,S?BO1S?C!teYGfRQ?C!te2B!te&B!te&BO1Q?C!3CX&!xf8!0\{,S?D!xf?D!xf<D!xfEV!xfD?fT!vP8!'c,-1!vJYJfU!s|3!3cg,S?EO1S?F!vj2!3fC$!s-&;!s-%?F!3GDY6KfV!tQ3!4o_,S?GO1S?H!tQ2G!tQ&G!tQ&GO1Q?H!2~P/!x;1!0^D,S?I!x;?I!x;<I!x;EZ!x;D!v<RMfX!v<3!'^i-!3DI$Q5Bf!1iX$!t'%!s3&Q!30^H!t'0!3_t-!30q$6Nf!1%Y&DfY!3'a:f[!up:!#8W%!x'-!t=/!4qE,S?J!xC&J!xC&JO1Q4Q!s-$!xH>!0_r,S?K!xH?K!xH<K!xHE^!'@}-?L!xK5!xQ,Bf!3Hn-f\!wS\O!wS5Qf\!wS+\!wS3!te1!#<q'!tV&]!tV\P!tV5Rf]!tV+]!y'<_!y'>!y%;Q!x>/!3a3$Q!s-%;!s-%4Q!s-$!y%>!0b%,S?N!y%?N!y%<N!y%Eb!y%0O!y%=!wG&_!wG\S!wG5Uf`!wG+`!xw4O!w44!tGYT!tG5Vfa!tG+a!xh<c!xh<!xf;U!w{/!3a2$Q!s-%;!s-%4Q!s-$!xf>!0cu,S?Q!xf?Q!xf<Q!xfEf!xf0R!~i>!w8J?Q!v{'Xf!3Ed'fd!xD4R!vh2!sN%e!wK<g!'I<;!wI9!&;h,S?S!wI&S!wI&S!wI&S!wI@!0dL,S?T!wI?T!wI<T!wIEj!wI0U!#74>Df!3CW3!sW1!v+;\!uA/V!v+&V!v+&V!v+&V!v+@!3VG,S?W!v+?W!v+<W!v+=!&B%+!-,{$!&-l%!&Ax%wQ2B!s>%!vU+nf2O!%mU-!sd'<k!sd%<k!sd&S?Xf7f3!%j,4p+01!'Hv$?!&B-4?!&B-%?!&B-K?!&B-/?YO1S?!&B-&?!&B-+?YQ?!&B-6p+01YO4Q?!&B-56c!$My%?\O!$MW,?\!$My/p+01\O2S?]!sK0]!$yr~!$yr<Q:dQ!,BF^79O!%g{&J!,BF2!-V'$!'Zo$p+05ap+061p+070!,BF~!,BFZi353HinpB0135!&eQ+!zi$S?^Q3`!{=,p!%x'/!&9bH1!sF+!z;%i364_H11!t?$6i374_H!-K7$37i383_H9!s3$8i393MFw!s3$9!%:X$n2!sv%010121!tJ/i3:3_H8!sS$:!sSE;3_H7!sS$;!sSE<3_H6!sS$<!sSC!sF+0!ss;=3_H5!ss$=!sSE>3_H4!sS$>!tuE?3_H3!sS$?!sSE@3_H!${F$@!sSEA3_H!wv%A!sSEB3_H!x=%B!vLeC2_H!sr$!%@I%n21!sr6212sf2OFQ>^Q>aQ>fg03m2!#OfB!$438cp,2HAQ<U!',p+f6fVf0f4Q1CQ<Vf5!tY%Q<fQ>GQ1SQ!&S9'iQ2YQ6!-A=&?_!$b\02O!$Kb%!$bP$!$bM5!sH+!$bM$!$bJ5!sH,C!sH2E!sH4H!sH1!$HU'!sH+!%uV%!$bA4!tx,A!t42!$DF&!$N#/!$D\+<!sx$!$bM'!s$,!#:~+>L!#:l3>L!#:l%`!#:lJ>L!s?/>LO1S?a!#:l&a!#:l'>LQ?a!$ad6bO4S?bQ?`!$ag5m!#:l&cO1S?d!#:J,!'_/$?!/Ms'?feO2S?fO1S?!'\X,?!'89$?h!#:u~!#:u9!v[&!&6|V<d!$W#B!&RoI!,sB'q!%\>-8!'@dW!z4$:G!z,,7!#n4+TQ:f!%Zt$wf3Q1iQ:fQ6u!z-%!#EM,!'A71fI!#=D,!+q_~!+q_S?_e!$Pn9Q6Q!$Pm'!$P['!$PD'!$P,'!$On'!$OW'!$O@><x!$O@82!$O@&!#Mf@c!&It,8!s[$i3D4WIN'pB213D!x9$!%VN&!%4V5!$js~!$jsd!s%%!%s=9!%>z04Q9Y!';O-Vf;Q8>!$j#8;!%sB6!so';!-Z{%;O2O4f;!%sIm!%jW1=Z!#4O$i!%?rf!%oS'?iO3Q3W!s7&6j!'\;$?j!t3J!#3z9=U!-4TG!$jQb:_!$jQ0!%oiE!$jNP=\!veG=[Q!%s+M!uTF!%p$'Q7v!$oIz!yt/3>!%sN+!%q?]=\Q=]!t|~!t|&2!1bD,!%Zz9BO6!tV\!$m:H!%sUM!'fNJ!$l{$?!0#}~!0#}&!s+$!$lL$ii3E5__x!#OA%E!s;$!,Hap!s%$8!3O6+f1f;O2Q9!#`Z%=^!'+O&!%r',!$lR$?!#FE'8!'P+$if;!%r'8;O2!+;;$!sx$afCO2Q>!0#r,?!+}h$Q!$l^,!%qi%9V!,Ij$!//oe!$lIZipB1!wA$!$lUY!3M;&6@O1!$lU1!%7E+,!'?86@!$lh%4U!3Ml7!sw%O2O1p+02op+033!%3Q'!&kRCK!z[$!#Y#~!#Y#LDQ>^Q>bQ>eQ!&i{$;wQ>]Q5yO2O1Q7:Q1@f8!%kM$@!#Y,%0p+05mf2O!,=Z&5Q!&fl/1Q<~Q=!$t~&<p!#bC-!&R-$<!yx$O2S?kf1Q>:Q?X!#DX5!&QT,!#Ca$!#bN$>!,{J&=8!#b_-=!,2y$?^Q!#Ly$?dQ?eQ?gQ!#L$~!#L$:!~g5!&8;]P!z8$0O2O!&7t'!'Ww/!%,V}=2!#M:L8\!%,V~!%,V-!%$F'!%,VG!%+Zu:r!%+0~!%+0S!,s4D!#<Y,=]O!%%U~!%%ULB!&/1W!%%^$=3!#S,'8a!%%N-1!&/6+6!/mP%!%%B69F!%%B1!%%8$!%%-%!&-C%!%$f$Q9VfI!#;F~!#;F=!&,eK!uo%!&,h3!+}3$?lQ!-m{,1iQ?lQ!-z|&!%%R>z!%%R:!#;r&p,1K!sy$!t;'!%%S3Ap+04Bp!,]u&gp+04kp+05;p+06:!&-4~!&-4XO3O3O1i3F2HypB013FQ2OQ?kO1eO7fXf1O1f6f1!$na%!#u|$XQ?XQ?^Q3`f0f!#:>,6S!&fR$1wQ<m!#v]-!#;,1;!#;,3mO2f0O3O1Q3`!s}$!#nZ+!'%4>O2O!0]t$!#WO&>beQ>^Q>cQ>dfJfF!#T'$!s$'i3G4HAFwpB213Gi3H4HDI!s4%Hi3I3HG3!s3$I!s+$Di3J4Hag!#X_$Ji3K4HSW!%gm$Ki3L2M!sa%Li3M3Hms!s3$M!vt$si3N4HMI'!vp$Ni3O4HGR!s4%O!#j$'!#jT;P4HSW!sT%P!#kwDQ3Hag!sS$Q!sSER3Hfr!sS$R!sSES2R!#mz$S!sRET3R!#rd%T!sSC!sL$M!sLG22!sL7!&2&$!sL-3!sL=i3U1!%]<$Ui3V3Hr!{i$3Vi3W3LB!wz%Wi3X2b!s2%Xi3Y3HSW!s3$Y!+RgO<!%#i%:!%-]57!%'@'S?m!|<$!${TQ;!%'C1!$]`,O<S?n!tf$!1O:0!+RmF9!%bN$!}D0S?o!%#\$:!+RpB>!%'@6S?p!#6h$!%-~2O2!6Fa9!v0%!u:82@Q!t\1!t'>!ym$8i3Z3FP!#yl$Z!zHH:!sLH;!sLH<!sLH=!sLH>!sLH!#xzE[2FP!sR$[!sxH@!sLHA!sLHB!sLHC!u:E\2FK!sR$\!sRE]2FI!sR$]!sR'!#yk:i3^2M5!~J$^i3_3HM!#8I$_i3`3WIN!sl$`i3a4WOUT!s4$a!tN+!#7e;b3WPB!sS$b!sSEc2WW!sR$c!uOEd2H!uO%d!sREe2T!tR%e!sREf2!$&X%f!sREg2!$&W%g!sREh2!$&V%h!sREi2!$&5%i!sREj2!$&4%j!sREk2!$&3%k!sREl2!$&2%l!sREm2!$&1%m!sREn3RTC!sS$n!sS?!zP%o3Hol!sS$oi3p3Hao!s3$p!yaEq4Eout!sT$q!sTC!sL$!~H~!~HW!uv%r3HGR!sS$ri3s2MF!s2$s!tSii3t3HRD!sS$t!u$ku2H!xL%ui3v2HM!s2$v!wHH>!sLH?!x<R!sL?!x<~!x<7w3HS!}6%wi3x2H!xH%x!tyCi3y2H!#4n$y!sR'!#GV6!t3%z4Wl!#CF%zi3{3HH!#7m${i3|3HFK!s3$|i3}3HKF!s3$}i3~2A!#4w$~i402A6pB0140!tgD412A5!sR$1!sRE22A4!sR$2!sRE32A!vG$43!{'D442A2!sR$4!sRE52A1!sR$5!sRE62A!s2$46!xHD473H!#;g$47i484H!#;g%48!uaE95Hstrm!sU$!$=pD4:3H!#<>$4!$=pD4;3HH!~>$4!$=pD4<3HPV!sS$!#C?Ci4=2HW!sR$!#CECi4>2HS!sR$!$=ND4?3Hsp!sS$?!w<E@4Ap05pB214@i4A3RE!sA$4A!sg$!s+$!~gT!sL?!~g+1!~ga4B3A!ty&!x9%Bp!#4b~!#4b^4C2E!|@%Ci4D2E!{x%D!x7EE2Be!sR$E!vSCi4F2C!sR%F!s~=i4G1a!vQ$Gi4H3P1!~R%Hi4I3P!#wL$4Ii4J3P!#T$$4Ji4K2P!sL%Ki4L2P!sK%Li4M2H!yz%Mi4N3Hg!sW%Ni4O3HL!s3%Oi4P2EX!s2$Pi4Q4Hret!s4$Qi4R3HAF!s3$Ri4S3HDI!s3$Si4T3ra'!s3$!~^$26i4U1!sl%U!s7$Li4V2m!tX%Vi4W4reg!wR$4Wo").
Qed.

(** * __asan_memcpy(pending_buf + pending, extra + gzindex, n) at any extra length: call_mcxA when the field is
    not empty, call_mcx0A (n = 0) when it is *)
Lemma call_mcxE : forall regs m1 m X l (n : nat) (ra' : word),
  DI m1 m X -> AF m -> ret_ok ra' -> gzh_extra gzh = Some l ->
  0 <= ds_gzindex X -> ds_gzindex X + Z.of_nat n <= Z.land (gzh_extra_len gzh) 65535 ->
  0 <= ds_pending X -> ds_pending X + Z.of_nat n <= ds_lit_bufsize ds * 4 ->
  getr regs 1 = ra' -> getr regs 2 = zw SP ->
  getr regs 10 = zw (p_pending_buf p + ds_pending X) -> getr regs 11 = zw (E + ds_gzindex X) ->
  getr regs 12 = zw (Z.of_nat n) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI m1 m' (copy_extra gzh X (Z.of_nat n)) /\ AF m'
    /\ agree_out [(SP - AM_STK, AM_STK); (p_pending_buf p + ds_pending X, Z.of_nat n)] m m'
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r).
Proof using AMEMCPY HF HGA HGS HGX HH HKW.
  intros regs m1 m X l n ra' HDI HAF Hret EX Hg0 Hg1 Hp0 Hp1 P1 P2 P10 P11 P12.
  assert (Rn : 0 <= Z.land (gzh_extra_len gzh) 65535) by (apply Z.land_nonneg; right; lia).
  destruct (Z.eq_dec (Z.land (gzh_extra_len gzh) 65535) 0) as [L0|L0].
  - assert (Hn : n = 0%nat) by lia. subst n.
    exact (call_mcx0A regs m1 m X l ra' HDI HAF Hret EX L0 ltac:(lia) ltac:(lia) P1 P2 P10 P11 P12).
  - exact (call_mcxA regs m1 m X l n ra' HDI HAF Hret EX ltac:(lia) Hg0 Hg1 Hp0 Hp1 P1 P2 P10 P11 P12).
Qed.

(** * The crc32 call over pending_buf (HCRC_UPDATE). zlib 1.4: HCRC_UPDATE calls crc32_z; its contract is mmap-port's
    CkZF6a.crc32_z_run6aF (            's              ) *)
Hypothesis CRCF : CkStmtF6a.crc32_run6aF.
Hypothesis CRCZF : CkZF6a.crc32_z_run6aF.

Lemma ck_tabs_rngD : CkStmtF6a.ck_tabs_rngF RNG.
Proof using HF.
  pose proof (dkf_imgsh _ _ _ _ _ _ _ HF) as H. unfold CkStmtF6a.ck_tabs_rngF, win_shad_rng.
  split; [|split; [|split]]; (eapply rng_sub; [exact H | ..]); vm_compute; intro Hc; discriminate Hc.
Qed.

(** * crc32's facts for the pending_buf slice [b, b + n) from deflate()'s frame (DGzA_7.ck_facts_pbD at an offset) *)
Lemma ck_facts_pbBD : forall m1 m X b n,
  DI m1 m X -> AF m -> 0 <= b -> 0 < n -> b + n <= ds_lit_bufsize ds * 4 ->
  1 <= p_pending_buf p + b
  /\ HIGHMEM_LO + CRC_FR6A <= SP /\ SP <= 2 ^ 47 /\ mapped m (SP - CRC_FR6A) CRC_FR6A
  /\ amem_rng (p_pending_buf p + b) n /\ (p_pending_buf p + b + n <= SP - CRC_FR6A \/ SP <= p_pending_buf p + b)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs m /\ shbase_ok s6a_segs m
  /\ stk_shz0 s6a_segs m SP CRC_FR6A
  /\ shz s6a_segs m (p_pending_buf p + b) n /\ ck_tabs_shz0 m
  /\ rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (SP - CRC_FR6A) CRC_FR6A
  /\ rng RNG (p_pending_buf p + b) n /\ win_shad_rng RNG (p_pending_buf p + b) n.
Proof using G HF HKW HL HROMI.
  intros m1 m X b n HDI HAF Hb Hn HnP.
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

(** * crc32(strm->adler, pending_buf + b, pending - b) from deflate()'s frame: HCRC_UPDATE(b) (DGzA_7.call_crcPD from
    an offset). zlib 1.4: crc32_z (the EXTRA copy loop's +0x2440 and the final copy's +0x15c8) *)
Lemma call_crcBD : forall regs m1 m X (b : Z) (ra' : word),
  DI m1 m X -> AF m -> ret_ok ra' ->
  getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw (cs_adler (ds_strm X)) ->
  getr regs 11 = zw (p_pending_buf p + b) -> getr regs 12 = zw (ds_pending X - b) ->
  0 <= b < ds_pending X -> ds_pending X <= ds_lit_bufsize ds * 4 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  (forall i, b <= i < ds_pending X -> 0 <= arr_get (ds_pending_buf X) i < 256) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f_crc32_z) : word) m s6a_rom) (mkst R ra' M s6a_rom)
    /\ DI m1 M X /\ AF M /\ agree_out [(SP - CRC_FR6A, CRC_FR6A)] m M
    /\ getr R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) b (ds_pending X - b)))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r ck_clob6a = false -> getr R r = getr regs r).
Proof using CRCZF G HF HKW HL HROMI.
  intros regs m1 m X b ra' HDI HAF Hret P1 P2 P10 P11 P12 Hp HpL Had Hbt.
  assert (Esl : arr_slice (ds_pending_buf X) b (ds_pending X - b)
                = map (fun c : byte => bv_unsigned c)
                      (fbytes (arr_get (ds_pending_buf X)) b (Z.to_nat (ds_pending X - b)))).
  { unfold arr_slice. symmetry. apply bZ_fbytes_slice. intros i Hi. apply Hbt. lia. }
  pose proof HDI as (HB & HR & HS3).
  pose proof (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & Hpb).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  set (bs := fbytes (arr_get (ds_pending_buf X)) b (Z.to_nat (ds_pending X - b))).
  assert (Lbs : Z.of_nat (length bs) = ds_pending X - b) by (unfold bs; rewrite fbytes_length; lia).
  assert (Hrd : rdn s6a_segs m (zw (p_pending_buf p + b)) (length bs) = Some bs).
  { unfold bs. rewrite fbytes_length.
    apply (cells_rdn s6a_segs m (p_pending_buf p) (ds_lit_bufsize ds * 4)); [exact Hpb | lia | lia | lia | lia]. }
  destruct (ck_facts_pbBD m1 m X b (ds_pending X - b) HDI HAF ltac:(lia) ltac:(lia) ltac:(lia))
    as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15).
  destruct (CRCZF RNG m regs (cs_adler (ds_strm X)) (p_pending_buf p + b) bs SP ra' Hrd Had B1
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
  split; [change (reg_get R 10 = zw (crc32_upd (cs_adler (ds_strm X))
                                              (arr_slice (ds_pending_buf X) b (ds_pending X - b))));
          rewrite R10, Esl; reflexivity|].
  split; [exact R2 | exact Hfr].
Qed.

End Walk.
End FXG.
