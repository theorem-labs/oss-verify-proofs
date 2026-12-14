(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,             ):                (         ) with the AddrA qualifier wrote no change:
   the text holds no image value. Relabel only: the statements are the 11-15 ones. *)
(* reloc14 9104c8b61b65d970a662533ade17595a *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;          ): the extra field's copy into pending_buf:
   [call_mcxA] __asan_memcpy(pending_buf + pending, extra + gzindex, n) from deflate()'s frame against the model's
   copy_extra (D6U/Defl6x_3.call_mcx on the ASan kit), with DI's pending_buf block store [DI_pb_updD], the extra
   field's cells in a stage memory [ext_cellsD] and asan_win across a growth [aswin_growD]; [call_mcx0A] the empty
   field's copy of size 0 (on DeflApiF6a r1's gzx_apartA,          's        FIT) and [call_mcxE] the two as one.
   On DGzA_1's kit and the EXTRA head (                     ). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkStmtF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DGzA_B () := KReplay.lz_vm "#%&BI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr23D6A8DeflStgA7SPLD144C56Stdlib6ZArith6BinInt1Z2le!sB<3sub!vt>Z!vOI1!ug25Logic2or00!tH=add!sC<6of_natC!wN<length!tE83and!w%i9DeflKit6a<region_facts!x+p9DEFL_FR6a!vH=pow!wj@1!xi>tC9!t|T2E18DSLayout8p_window!tm=mulC:!t3T8ZlibSpec6zmodel<DeflateState9ds_w_size!u5b6p_prev!slehead!u\s<ds_hash!u_g=p_pending_buf!txs>ds_lit_buf!w[istrm!slZZ!sl'zp_out!uas:cs_out_rev!t%s7ds!uo%!y^scs_avail!v-$!vta5zp_in!tpf6ZIface7arr_len!ujs8cs_input!#87p5dsh_K!szg:!sz&A6a6dka_fr!s|whiC;!s|a7!xf%A:HIGHMEM_LO!#8924Znat5Nat2Z9is_nonnegC4!sK&9micromega9SatDivModCZ_div!sP&!sW'!#97;div!sC<>pow_po!tD'!#>074True!#?Q=:pow!sf&K!#Bx@2I!uL5:ZM!s1';!t#%!w+$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@2!sD@1I!sD?!wF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!#IJ<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp24!sIE!zR=!va%!t~F7K!#NXB2!skE3!ukI5!y#<8B!w%&!sH6!|T-CZ!sT$Checker_soundK!#M?7eq!#MY3!v;-bool!#RZ-!sF8!#NA9eq!{?8!tt-=!tt0!sR6!}$&4find!#?CX6MemRel@cell_write_othe!#;Wg6Segs6a8s6a_segs!|QF3!sJF6C8!tjT7CatExec6wbytes!vJY:SymEx2Expr2zwC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI!#B@q=d!s3%_state!#W{=3nat!#Swr2DI!#Aeq4AF6a!xDV5Hoare6ret_ok!#FDe8GzHeader9gzh_extra!#5'C!#U7<4land!tdo=!td+!#I+v:ds_gzindex!t%w!#R`%!xTV8PropExec4getrK!#biC1K!#E_<1C!se@4BvWfC>!#5QeDGzA_B3FXG4Walk:ext_cellsD!#7N_5!sj$!wff9!wf&Gz7buf_get!#:C9x00I!u$U4LibA5ExecF7mstepsF00!xj`mkst!#:3m7s6a_rom!vip:copy!}X%!xT`9!s7$_out!#?`<prod!#?`>!sF$1!#d>gCallee6a6AM_STK!uQY9!#<'$Tac6reg_in!tip=!sL$mem_clob!#BnA2!#:]kApiF6a:gzx_apartA!#C&'5Lists4List2In!t?r;gzx_r!~i$A!z#`<disj_franges!tsr<!ts$egionsAC!#3c63not!#;fn8gzh_name!#@~kPremA8nul_lenA!tzo;gzh_comment!#FrE7!#M-H!#K085False!#D5m!v5$7gzx_shA!s|q:aslice_ok!{@W!#9m,3rng!#_fcShadowA3shz!xkV!sr+5DAImg5psegs!#5Mo8!sL$w!#6Kh9!s|%F6a<win_shad_rng!#Ibq!#wU%s_amem!#dOj8amem!t{$!yJU3D6S3DS68ds6_SIZE!#kla8zsl!sn[3D6S@DeflSlow6_1_free6wf_lbs!#O'p6dsh_wf!ubY7BitsLib2BR!#PiqFd!swrRZ!#L;r9ds!#|e&!#t2up!#u2y!#{ji!#s@-ge!#u#b;zsl_scalars!sqb9zsl!#s{l!v]$BlkApi6a:zsl_outA6a!}:rRZmisc!s{q3CST!uyt5rod!uts3GDo!#F;_6mappe!{<n3ar!#c~g8RtCellsA9r!#UK%A!#?pj4shz0!ssc6StackA8stk_!sv$!ujb5AUB218Ck6aStmt<ck_tabs!t&h!#>|14rwin!#Jk75proj!#O@g8DKBase6a8IMG6A_LO!#[{@;bv_unsigned!tNwHI!#?0VLib3Mem7mem_inv!}rq8dsh_roml!s}r!~0%_i!#oQ5;ZifyClasses;rew_iff_rev!x{3Peano2lt!siB5mkrel!$&+=6inj_l!$@5<3fs!sC-!#UE$7ListDef3nth!#D+^!#6u%_free3ZRF!tS=snd!|poF6a8dkf_ope!#Jqg7DGzA_R09disj_linD!}r87and_i!uAi4DS6a9ds6a!#HS$!#52csanW5ABase7al_fake!szi;AFake_iface6FAKESZ!#8tj9s!s-$_of!#zr8or01!yj=app!wOg6FrameA8fake_out!$J/<eq_dec!#Wa16Specif7sum!#|S7!uA,!$17K5!sOK7!$$7D5!{/86or!{-k!#5l,apart_ij!#zTYFillWinMem5!sp$!#4Hj:zr!#`n&!#pAv;aswin_growD!zNhDKitDA6shz_mD!zL=modulo!}Ac9!}A%WrA3shw!#A<q8shz0_sub!y$d6f!$%F$!{378eq_ind_r!t4d=!t4%_!$U0$!sud9cells_rdn!#sX^3rdn!#3Z73an!#pHe2Zd7A_dkitF7shz!wt$!#8,i!xm&hz!},w!#pX$win_subD!zwr!t',rwin!#f_`7rng!vt$!#A6qwsr_subK!$1V@3Sem7reg_get!#NNi7stk!#xB0!$d850!#KR@5bv_eq!#S]_@!s7$_out_!$5C^!st&>!st,refl!thasub!#t[&_her!#rFg8!|c%E1:!|d$!sL$!{\rBnogap!#xp$_!#By$!u~`:in!#wZ'!#oHjSHB!ulr?!{5&_tighten!#NO'!#<`%:!s,%_dec;Z_lt_le_dec!#B68!#:%$!vT`=!{4%_inside!#e:r?set!$`4q!#eB-up!$c$s>!$6S+!u#j!$//+8buf_take!#S$;seq!#Ba<to_na!#JO<3max!#PV8iff_sym!#U,=7inj_iff!#UuDapp!sK68ZifyInst@!$o,$_!tz%_!uE>8max_spec!#KEJ!$N->3Pol!$:@-!$mI53!$,[6:!#BZ$_seq!wZ<map!sa?map!$:ywDI_pb_updD!#@^wn!u1%_seq0D!y0>2i!|qg7ZChkAdl4bn!#Fhe:!#G_%nth!zoB7!#^Q%!#M@m<AF!#>@%_ZD!$R;9x!$8qh!#9,,:DI!sL%!#n-h!#ML-AF!sL%!#L\8!#b-$fl!w/B9and_morp!wXC6mkapp2!sLB3inj!#3m>7Inj_Z_Z!#3d;7add_0_r".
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
      [(addr! (AddrA.f_deflate + 0x1620)); (addr! (AddrA.f_deflate + 0x14dc)); (addr! (AddrA.f_deflate + 0x1468));
       (addr! (AddrA.f_deflate + 0x1330)); (addr! (AddrA.f_deflate + 0x2484)); (addr! (AddrA.f_deflate + 0x259c));
       (addr! (AddrA.f_deflate + 0x22d8)); (addr! (AddrA.f_deflate + 0x236c)); (addr! (AddrA.f_deflate + 0x147c));
       (addr! (AddrA.f_deflate + 0x29f0)); (addr! (AddrA.f_deflate + 0x23c4)); (addr! (AddrA.f_deflate + 0x2444));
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
  ltac2:(KReplay.run1z (kr_t_DGzA_B ()) [] "#$2Qp%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1g002;Q10Q11Q!sG'9O1pB1000g002]S1:g003;S1;Q19!sX$3[S1<p,1pp,2spf2O3g0050S1=g005LS1>!s?$g005iS1?!te26GS1@!s4$!s+%!tq&AO1S1BO1!s$,S1CO2S1Df2O!s^$lS1EQ!t2$7FS1Ff3g007cS1Gg008CS1HQ19f2O2O1O2S1IQ1FQ1DQ1?Q!ui%JO2O2Q1Eg008cS1KQ1=!sI-!tn%!tN$S1L!si%Mf3O2!sM$I!sP4!s%+@!u8+N!s,%O!u4'PO2!tA%!t95!wE$Q!t4%R!t4D@Q14!v71SO2S1T!t-%!v;$9>p,3ROMp,3memp,1S!wf&zpp,2dsp,5flushp,2ra!wd$p,1Kg00:YS1Up,2HHO<!tx$KQ1=p,1K!sK$!tg$!x;'<0S1V!tk'!uj&W!s6$@!s%1!sB&X!t|'YO1S1ZO2S1[O2O2S1\!t8+g00<MS1]p,!uJ%^!vI%p,1S!u}7!s+/@Q1A!t-%_!v;/!s$&2S1`Q!t>%!t;%g00<kS1aQ1]g00=GS1bp,1pO1!wC&FQ!s7'g00>OS1cQ1Wg00>l!v_$!sy%dO2!s{0!s`$]g00@FS1e!sv3!s7&Q!s]=ALS1f!s]3!s7&Q!tP'BR!tP+!sn;CoS1g!sn'S1h!sq'g!sq+g00E<!sn&!vx$4!sv%S1i!sy9F[S1j!sy,k!sy'!s:&!wd4X!wC1l!s|9GaS1m!zU$!uh/!s8'!s3$GQ1HQ1:g00Hgg00JBS1n!uw'1O2!wf$KZQ!s;1!v60!t:&M7S1o!t:-a!t,$!s8'g00N<!t6%ON!st:!s$1S1p!t/&\Q1p!t8'C!|7&S1qQ1!|i%!sd$S1rO2S1sf0!sV%g00Pg!}[WQ!}V1=Q1]Q1U!v[&Up,1KO!~b%R;!t,^AO<!v@$!sw&g00SQ!suc!~?&TgQ!#8`%!t{'!#3[&Q1VQ!#3I+_O1S1tO1S1uO2S1v!uM&V:S1w!y&$9f;O2S1xO1!u}'GQ1xO1!sM%_S1y!z]-!t$/!#4?%zO2S1{O2S1|Q!{7&]Q!s7%}!yL+WPS1~!sn-{O2O2!#;V$!s+%S20Q1y!|j-{O2S21Q1hQ!sm'Q1~!sF1!sh32g00WmS23!ts$ZO2S24!wE$]Q1WO2S25!so'Z!zx&]!yk$!sl16!sK'!sY$7g00XUS28g00Y1S29!t&%f1O3pB0000i202HapB0120S2:Q27Q28!si'!t'/!sF$;Q!tl&zO2S2<Q!ta,z!ta,{!ta3=!s|&!tL&z!tL,!tF'>!tF'}!t>1?!t>'uO2!t;-u!t;,v!t;1!t81u!t83!uU1v!uU1!x/$>Q1l!y8$3O1O2S2@!x9&A!s[&2@O2!xA0!sH&!uj3BQ1y!#:O$!se$CQ1^!s]/!sA+!s^3D!tT'i!tT/E!sm&F!tT'E!tT3E!st8G!st'`!st/H!st&I!st'H!st3H!st8J!uJ%G!se&!#3~%p,1G!sf1!sJ+!sg3L!t]'F!sI%!#8|$L!#6_$!tp/M!t1&N!tp'M!tp3M!t/8OQ1:!#7e$YUS2Pg00Z5S2Qg00ZaS2Rg00[MS2S!sI%\6S2T!s1&_S2UQ!s%$g00]>S2V!~|$2WO1S2XO2Q!s[$Q!sV$!sN$V!u%$!s6&VO2O3S2YO3g00]]S2ZO2g00^IS2[Q2QO1O3Q1;!s0$g00^iS2\!tF%_GS2]Q1:f2O2S2^f1g00_eS2_Q1:O1O4g00`CS2`!s5$g00`aS2ag00aES2b!s;'b0S2cg00bOS2dQ2dg00boS2eg00cOS2fQ!sQ&Q2cQ!sG$Q!sB$d3S2g!sB;WS2h!tq%eBS2i!vu$!#Fe4!s%A@!s%R!sh5Q!#>}+S2j!#?2,!s$ZS2k!w_$eeS2lg00fLS2m!u]%foS2n!u]$3O2S2oQ!s4&2!zR+pO3!wW$gRS2qO7Q!v[9Q!vV$Q2oQ!t0$h2S2r!s7$!vb%WO2S2sQ11Q1tO1O3O4Q2qO7O7g00hUS2tQ2dO1Q2a!t&9!tA>g00i7S2u!t;$u!tA-CO2S2v!s4'PO2S2wO3!s6'?Q2jO1S2xO2O3Q2lQ2p!tb&Q!t[+f!t[TQ2v!sr$o!sr&S2y!vNCg00iZS2zQ!vN&!vC%YO1O3S2{!sn+|O7O8O8g00jA!sv,eO2S2}g00jcf0f2g00kUg00koS2~g00lOS30!xh$loQ!s8$mIf0f2O2Q30O3dg00n5!v,$]f!w[$S31i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$!t$%:!#C/%2kQ1>f0f!#E%%=f0Q!#@d$Q1!#Fv$FQ1C!wn$Q2xO2f!#F>,C!s3%af!#Ea$S3!#5V1pB1124!s+$5f0!#Nn'f@p,3HKWO4i267__arith!u+$6i278__sat145!s8$7i28!s8'6!s8$8i29!s8'7!s8$9i2:!s8'8!s8$:i2;!s8'9!s8$;i2<!s8&50!s8$<i2=!s8'1!s8$=i2>!s8'2!s8$>i2?!s8'3!s8$?i2@!s8'4!s8$@i2A!s8'!u&%Ai2B!s8'!u&%Bi2C!s8'!u&%Ci2D!s8'!u&%Di2E4cstr!s4$EQ1sei2F3HHI!s7$Fi2G3HFK!s3$Gi2H3HKF!s3$Hi2I2_H!xI$Ii2J3Hsp!s3$Jf1f0O2n20110!s#$12!s/&i2K1H!sd$KQ1sg00nTg00obf6Q1TQ!#9q&!s%'!#ML,S33!#Mw3OO1O2f5f4f3Q!#G''4O2S34O1S3!#A\'GQ!s7%6O2S37Q1|Q20Q21Q22Q24Q26Q2:Q2;Q2<Q2=Q2>Q2?Q2AQ2BQ2CQ2DQ2FQ2GQ2IQ2JQ2KQ2LQ2NQ2Op-0!}V$!#:w$!#:u&Q!#:e$1O2S38Q!#:O%!#4u;!#3W9yg0116S39!sE7f3O6S3:!#4F-!#3W?!#55$]O2S3;Q2l!#5j&m!#3t$Q2vO3S3<!sN'SO2S3=O3S3>!#79&8Q2}Q3!zi%!s+%!zc%3!~A'L4__p!~O%L!v4&!}_+0O2f!#R&&]!x0$>f1Q1CO2!t:&?!#ER/!}k%Lf0Q1r!}j%>O!{g%!{7%!{'%!zw%!|o%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$EQ35Q!xzc3!#M[&7O1S3@O2S3A!#Hk+3@!#Hk+VQ1W!s7$S3B!#C113C!#Hy/3@!#J333D!#H|/!sh0!sF$E!zUF!zK\3:Q2|!z'L!yr$3>!#<C+15O1S3F!#<C'!#:r'8O3S3G!yzJ!yr2f1Q1af0!#W|'=Q1FQ3?Q3FO2!v>3!yh-q!#8T%!yhxC!s+$D!s+$E!#:a&TQ1GQ3!#An$3H!ti$e!z8g!x]41:Q2PQ2QQ2R!#Hp0WO2Q2YO3Q2ZO2S3I!y/'O3S3J!#4c+\!sS$!#H<$f!s6+^f2!s;'O4O4!#4}Z!#AVE!#E:$AO2S3K!#BU&!#5U94O6!zM/!#DOT!#5R%3KQ2v!zT&o!#Cq3!sf?!#6F%!s['O8!z}H5!{'1!#5z,1!#@l&=Q1>f2Q1C!#63-f!#@k=!#6+3Cf>f@O!#>M$!#60~!#60X3AQ3CQ3DQ!#4a3!s%%!v7'!{3'3I!s/,3JO3!#PL+!z`'!zv02!#<k%3O2S3LO4f1!z|,!#5TZ!zB95O6S3M!y|B!{:%NO2S3NQ2zQ!#I3'!z}Dg011ZS3O!{AV!#=s$oQ2pO3S3P!#>/23N!#>/%Q!#7I&JO2S3R!#N?'Q!tD;!v>P6O6S3S!|TB!tk-3QQ2w!#Ok,!t=R7O6S3T!t=P3=!t=-!wY1!slE!#:V,!~YIi2M4__x!s:%M!~g%i2N4__p!#M1$Ni2O4__p!sH%!{x71Kf3Q32O2Q1!#9U%f1f2O2S3U!#B5%3!#RA$3VQ!#wt'Q1Kf5Q1=Q!sK%3VQ!#vv,f6!s@1SO!#l;'!t/&2!|Y%WQ!#@D2!#423M!#48$!s+$N!s+$Of0!sl$RfE!sv&M!s0%!#<t$!#o0&9fDO2O1fEf@fAO!#4U$!#=/~!#<kr!#4g3!#J,2!#<8&1Q3L!#45D!~R^p!#3x&!#lA%2O3S3X!{[-<Q!~F^!#5CA!t72!~'IS!szG!#KN'S3Y!}`2!u9:3TQ!sQ$!#='L!}H&!}@%!}8=E!|>,1>f0!|}&Z!|}13!|c-Z!|}04!s@1!|}0E!}C&WQ3?O2!#F?5!|uCFQ1TQ3FO2fC!|}&R!s0+M!s0%!}#'B!}#$!#w@$f?O!|v%!#>kr!vK&Hf5!#3T'5Q36O2Q!$&x$eO=Q!$/M,g012>f6g013@f5O1f4O3O3ei2P2H!sy%Pi2Q3Ha!#Pu$Qi2R3Ha!#M8$Ri2S4H14!x@%Si2T2bs!s2$Ti2U1!#r2$Ui2V1m!s1$Vo").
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
  assert (SAP : 336 < K /\ K <= sp /\ sp <= 2 ^ 47 /\ 0 <= S /\ S + 5968 <= 2 ^ 63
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
Proof.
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
Proof.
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
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros j Hj. cbn beta.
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
Proof.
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
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI m1 m' (copy_extra gzh X (Z.of_nat n)) /\ AF m'
    /\ agree_out [(SP - AM_STK, AM_STK); (p_pending_buf p + ds_pending X, Z.of_nat n)] m m'
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_B ()) [] "#=-ip%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4p'5g014Dg000SS10g006GS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g002;S1>Q!ss&8!sP%?O1S1@pB1!t6$AQ1Ag0150g003;S1Bg002]S1CO1g016PS1D!sq$16oS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00:YS1Ff5f4f3O<g018@S1G!sY>Q1Ff5O8S1Hg019Tf2O1g00loS1IQ1>Q1BQ1C!u6%Jg01:TS1Kp,3gzh!tv$;jS1L!sK'f5O2O3g00<kS1Mg00<MS1Ng01<Lg01<j!s^,05iS1OQ11!s%O!wH&PO1S1QO1S1RO1S1SO1!s$5S1TO1O2S1UO2S1Vg0050S1WQ!t\$>DS1Xf8O1O2Q1Wg007FS1YQ1Xf9!tj$7cS1Zf7!sF%U!sK$!s_%?_S1[f:!s_&Q1YQ1[f;O1Q1Zf9O1O2g00>OS1\g00E<S1]!w0$O1Q1OQ!yO%^O2S1_O2Q1I!xK%A:S1`f?g01B;S1aQ15!sS$3!v{$B^S1bg01C:S1c!sA-O2dO3O2f9O3!so%Q1`f@Q!se,!zm,dQ1bQ!sc&d!s^$S1eO2g013@S1fg005LS1g!x|$!sa'!s%+1!s+$!|+$hO1S1i!w#/jO2S1kO1S1l!tU/A!tU-!s[$m!tP-m!tP&nO2Q1fQ1Yg00CoS1op,1pO1Q1[f>O1O2O1!sy/B!sy-1!t^&pO1S1q!t%-q!v3&!s~%p,1EQ1Xf?!st5C!vF12!yq/rO1S1sO1S1t!t%-t!t%/Z!tp$1O3g01C]fCfBfAf@f=f:O6g008cS1ug01E<S1vg00obS1wfB!t^%!xG'0\_S1xg00]>S1yO1Q1Ug01F?S1zf@O1O7Q1uQ1C!s+$WQ1Nf0O2S1{Q1Mf0!zP$O2S1|!sE+Q1zfBf!{U$}O2Q1MQ1}!uU-:!uR%~O1S20O2O2!#40$i201ipB1120!sp$MQ1Np,1EO2S21!s5$!vd&UO2S22g00<0S23Q1d!t&$:O1S24O2S25O2S26O2S27O2O2!ss$vQ1wfC!ul/Q1xQ!ub&Q1zfA!u]/!uA1C!uA$28!uA%28Q!u+/!u#&27!{&$GTS29Q1=Q1=Q29Q1A!s%$ug01GnS2:Q1wp,3RNGg01I6S2;p,2fxfH!xp$;!xp1!s++!s//!s22p!#3o4!s$1S2<Q1bO3S2=fFg01J7S2>O5Q!tH'1fBf0Q2>O5O4!uj$!#7~JQ1FfGf0g01KJS2?!#6G$fEQ1ZfCO1O3O<!su$!#86B0O8S2@!v@%LbS2Ag00YUS2Bg01Mi!wR$CO2S2Cg01NIS2D!s9%Q1gQ1kg01NiS2!y7$FQ2EO4S2GQ2BQ2CQ!sP,YQ!~+/E!#6&$!tt%4g00^IS2HQ2CO1S2IO3O3fFf0O3!u4$!}X'1!}X'd!vk&JO2Q1lO3S2KQ16Q15O1S2LQ1Ig00koS2Mg01P=!v=$QD!y/$R_O3S2N!sz,3!yk%OQ1`fJf1O2O3!{m'11r!yl$1O2!s$'i222m'pB012!s4$31R!s3$3O2f0!{D&E!{D>C!{D=F!tW%P!{D&P!{D;!sd9G!sd%Q!sd&Q!sd9Q!{{7Q!{v-!zO+LQ2=fJQ!zc2F!zc]Kf0Q!z^+IQ1ZfG!z^,!z9$Q2A!yK'!yTCI!yT'GO1O4Q!yG&J!yG'2KQ2LQ!xT+!xK%N!xK/!xF3!x@'!x;/!w&4I!w&%R!w&&R!w&:1uQ21Q26!w3MPQ2=fN!w33J!w3]O!w3/MQ1ZfK!w3]M!w3'K!w3/N!w3@R!w3R!vO$p,3HGAg01S?!uV>p,1Lp,1Gp,1Ep,1Np,1C!#Dn%<!|&'Cg01TYS2S!uN/f1f0O4g01U0O3g01VKS2Tg01WU!t<BO7S2U!#;<$Gf2O2f1!#3&+41w!uU$4i251o!s1$5S2V!#6H$Y1S2W!v6$!#;8%NO3O1S2XQ2TQ2U!#<4&3S2Y!#Is%2Z!u9$!#G\$!s`$Jg01YJ!#GG&Q!#Gz,0O2S2[O3S2\!sv+N!x'$Zg01Z_f1O1!#E9%3O!zx$]!u-,61l!t{$6!t>7\6!t>+!t/%^!t/+CQ!sl,!sg&2Xg006lS2_!#Fz$!#5U-O2Q!#Dr%p,1KO2S2`O2Q1W!s9'E!|O,O2O2S2aO2S2b!|IMUQ2=fS!|I3O!|I]T!|I/RQ1ZfP!|I]R!|I'P!|I/S!|I@W!|ISVQ2b!st$ZQ2a!vXMYQ2=fW!vX3S!vX]X!vX/VQ1ZfT!vX]V!vX'T!vX/W!vX@[!vXSZQ2af1g00V:S2cfUO1!#8;&ZfU!#Nu%V_S2dg00F[S2e!tn&!#Fk+!#J@'2fO2S2gO2S2h!sk&!sU'O2S2i!s:'!sH$j!#PG&0WPS2k!sP+!sE$!#9G,!~p$lQ2d!v9,!sg%m!tv'o!t1,nQ!s~'Q2k!sW1!sy3og00WmS2pQ1dQ!u0%q!#I^$Q1dO2S2r!so'f!#JU%!u0%!sl1s!tS'!sY$tg00XUS2ug00Y1S2v!t&%!#6&$0000i272Ha!wE$7S2wQ2tQ2uQ2j!wu-7S2x!ud$gQ1Y!v4,!#Q42PO1S2yO1S2z!#H-%2S2{!#5?-|!vF&}!u>'|O2!v=0!sH&!uI3~Q2dp,1S!se%30!sW%p,1SO2S31!si/!sM+!sj232!u8,!{7,_O2S33!tq-34!t2&5!sx&34!tq2!sH&!t,36!t,+!tP$!#TH8!s++pO1S37!#KX52S38!t]/9!t]&:!t]'9!t]39!t]8;Q!y\&4O2S3<Q!yQ,4!yQ,5!s\3=!xl'!y<%4!y<,!y6&3>!sH&!ss&!sh/!sF$?!wp%G!u,&@!wp+G!u-1!sJ+!tQ3A!vf/G!vf1hO1S3BO1S3!#]w$3DO2!vK/E!tD&F!vK'E!vK3E!tB8GQ1CQ2Hg00Z5S3HO1Q1BQ3HO1g00_GS3IQ1!#RB$3Jg00`CS3KQ!#a,$0`aS3Lg00aES3M!s;'b0S3Ng00bOS3OQ3Og00boS3Pg00d3S3QQ!sQ&Q3NQ!sG$Q!sB%WS3RQ1Cg00eBS3SQ1CQ1NO2S3Tg00iZS3Ug00foS3V!sA$3O2S3WO4g00gRS3XO7S3Yg00hUS3ZQ3OO1g01]NS3[!t?7Q!tV9Q!tQ$Q3Wg01^2S3\Q3TO4Q!t+%]O6O8g00jA!sa,PO2S3^g00jcf0f2g00kUS3_Q2Mg00lOS3`O2Q1I!s6%mIf0f2O2Q3`O3dg00n5!u\%f1O3O4S3ai284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!z^$;S3b!su$M!#Yz&3c!#Cm$f1Q1NO3g01^YS3d!xm/!zx$;S3ef0p,1EfHO2i2<7__arith!t4$<i2=7__sat13!s7$=i2>!s7&4!s7$>i2?!s7&5!s7$?i2@!s7&6!s7$@i2A!s7&7!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D!s7%20!s7$Di2E!s7&1!s7$Ei2F!s7&2!s7$Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I4cstr!s4$IO1Q2Yp,3HGSg01_6!#?8&3RNG!#ID97!#Gk$`LS3f!sU3Q3DO4S3gQ1uQ2XQ1VQ!sJ4EQ1UO4S3h!}:1i!#Fo-2\!s^5NQ2]O4!wz-!#GI/2^!sX5C!sX52Xg01aeS3j!t^/N!#@'&O2O2S3kO2S3l!#C8L_Q2=f]!#C82Y!#C8\^!#C8-\Q1ZfZ!#C8\\!#C8&Z!#C8-]!#C8?a!#C8Q3gQ3lQ1uQ3iQ3k!vXMcQ2=fa!vX3]!vX]b!vX/`Q1Zf^!vX]`!vX'^!vX/a!vX@e!vXSiQ3kf1Q2cf_!#Fe-_!tJ$2hQ2lQ2mQ2oQ2qQ2sQ2wQ2xQ2}Q2~Q30Q32Q35Q36Q3:Q3;Q3<Q3=Q3>Q3?Q3@Q3AQ3FQ3GQ3bQ!#56'RO!#31$<!#4x$!#4m$!#4b$!#4W$!#4L$!#4A$!#46$!#4'$!#3x$!#3m$!#3b$!#3W$!#3O$fYO2Q3h!~z%bgS3mg01d3!w|+!~U'n!sH%e;S3o!sC13S3p!yZ$!}R0!s>$qg01fQS3r!s@4sO2S3tO2S3u!z5MhQ2=ff!z53b!z5]g!z5/eQ1Zfc!z5]e!z5'c!z5/f!z5@j!z5SnQ3u!w3$pQ3t!vXMlQ2=fj!vX3f!vX]k!vX/iQ1Zfg!vX]i!vX'g!vX/j!vX@n!vXS!vO$1uQ3qQ3s!vXMpQ2=fn!vX3j!vX]o!vX/mQ1Zfk!vX]m!vX'k!vX/n!vX@r!vXSqQ3sg009>!u\C5flushp,2ra!ui/p,2HH!#b'%uQ1W!#a>$2spO2S3v!#]T&!#U\,SO1S3wO2S3xO2S3yO2S3z!se&31Q1WQ38Q!sB%{O2S3|!t%'M!#U\$=GS3}!#Tx'3~Q1WQ1YQ!s:'Q1\Q1dg00>lS40!#~y%O2S4!s'$2!t$%43O2S44!u'+!t$%@FS45!t$+46!t$&!s:'Q!si%7!si&8O2S49!si2ALS4:!si,;!si':!tk2BRS4<!tk-=O2S4>!t$&?O2S4@!t$&2n!v1$3!sB&AO2S4B!sB'iQ1WQ2{!sB&CO2S4D!t`2GaS4E!x6$!t8%F!ta'!s;'!#d3&08CS4G!#LX$HgS4Hg00JBS4I!tu'!se$JO1S4Kg00KZS4LQ!sD-S4MO2S4NO2S4O!t`&PO2S4Q!t]/M7S4R!t]-S!#{j$Q!s;+g00N<S4T!tW%ONS4U!t41VO2S4WO2S4X!t4&YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2!y{$zQ4!#a1MuQ2=fs!#3&2o!#3&\t!#3&-rQ1Zfp!#3&\r!#3&&p!#3&-s!#3&?w!#3&R!vO$1uQ3|Q4`!vXMyQ2=fw!vX3s!vX]x!vX/vQ1Zft!vX]v!vX't!vX/w!vX@{!vXS!vO$1uQ44Q4_!vXM}Q2=f{!vX3w!vX]|!vX/zQ1Zfx!vX]z!vX'x!vX/{!vX?p+01@!v[R!vR%1uQ49Q4^!v[Lp+01BQ2=!tA$!va3{!va\p+01A!vd/~Q1Zf|!vd]~!vd'|!vd-!vF%!vgBD!vgS!v^$1uQ4@Q4]!vgPF!vg&D!vg2!tv&!vj^E!vj-p+01CQ1Z!w&$!vp\!sl$!vs&!sp'!vv/D!vvCH!vvS!vm$1uQ4BQ4\!vvPJ!vv&H!vv6D!vv`I!vv2G!v+&E!vv`G!vv-E!vv2H!vvCL!vvS!vm$1uQ4DQ4[!vvPN!vv&L!vv6H!vv`M!vv2K!v+&I!vv`K!vv-I!vv2L!vvCP!vvS!vm$1uQ4QQ4Z!vvPR!vv&P!vv6L!vv`Q!vv2O!v+&M!vv`O!vv-M!vv2P!vvCT!vvSQQ4Zg01glp!#MZ\A!ub$g01iHS4bQ2`p!$+2$4c!wx$bp,1Sg01jYS4dO2S4e!s=%!#Lf+!#Kd$f!s=&!#K{1g!s='!#KO&!#K8$h!s=&!#vz04i!s=&!#yK&g01k]S4jO2S4k!sm$!#J['!#If$lO2S4mO2S4nO2S4oO2S4pO2S4qO2S4r!#HF$4cQ4r!z4PW!z4&U!z46Q!z4`V!z42T!yB&R!z4`T!z4-R!z42U!z4CY!z4S!vm$1uQ4eQ4q!vvP[!vv&Y!vv6U!vv`Z!vv2X!v+&V!vv`X!vv-V!vv2Y!vvC]!vvS!vm$1uQ4fQ4p!vvP_!vv&]!vv6Y!vv`^!vv2\!v+&Z!vv`\!vv-Z!vv2]!vvC!#nMR!vm%1uQ4gQ4o!vvPc!vv&a!vv6]!vv`b!vv2`!v+&^!vv``!vv-^!vv2a!vvC!#nkR!vm%1uQ4hQ4n!vvPg!vv&e!vv6a!vv`f!vv2d!v+&b!vv`d!vv-b!vv2e!vvCi!vvS!vm$1uQ4iQ4m!vvPk!vv&i!vv6e!vv`j!vv2h!v+&f!vv`h!vv-f!vv2i!vvCm!vvS!vm$1uQ4kQ4l!vvPo!vv&m!vv6i!vv`n!vv2l!v+&j!vv`l!vv-j!vv2m!vvB21!vvSkQ4lg00Pg!#E\]!#l8&!#{8$FO2S4!$?`$F!#Ee&tO2g00R;!#FibM!sz+g00SQ!sucu!$mZ$TgS4uQ2`O2S4!#n;61Q37O1S4wO1S4xO2S4yO2S4zO2g01le!t;$g01n4!vba!#Fo$1W!$]/+!$nC&O2S4{!ut$!$nU'!tl,9O1S4|O2S4}O2S4~O2!{T%!{4R23p+022!y[$!#Jt&oIS50Q1w!$@R3!$@U4!s//!s%%s!$@^0S5!s,&2!s>1O1S53!t/:1Q!sT74!t]=!s/$5!sX2!s^'5g020J!v#>O6S56!vM1Q1_!v:,O;!v5$21[S57!v{Q4!sl$g022lS58!st%1g024FS59!s5,5^S5:!s5&Q4I!s0&O?!y/$IQ1CQ40!sE+!#tV'3!sE-<!sE+<!sE-!sB$1]!sB'!yo,3!~x%!#6ON28!#6O$26!#6O422!#6O^27!#6O025!#5]$23!#6O^25!#6O+!sp$!#6O,26!#6OB:!#6OQ!|>%53Q54Q55Q!yf:5p+024!yf$Q!yaS7!wB%!y\%5O1Q!yW%!s0$:!s0'!yR%5!yR75!yRA5!yR>5!yR8!u:V!u2$7!u:&6!u:+6!u:+6!u:+6!u:76!u:A6!u:>6!u:5!{dP<!{d&:!{d66!{d`;!{d29!zr&7!{d`9!{d-7!{d2:!{dC>!{dS!xvR!xZ$9!xv&8!xv+8!xv+8!xv+8!xv79!xvA9!xv>9!xv5f1!u7T!t5$;!u7&:!u7+:!u7+:!u7+:!u7+vQ1w!sc$!$,V,!$t:14TQ1C!s}&;O1O2g0276S5;!s=2!$tY%!sx,!#`Q'1d!ss$!sv%O1S5<!s{'9!sd+Q!sv&9!sv>!$,['dQ!si,:!si4:!si1g028HS5=!sn+!#aL&!vi&1S!v4&;O1O6!sW%9SS5>!sW'!sN$!sJ-4!sJ%:\S5?!sG83!sG%<8S5@!x2Q=!u`&!sq+<g02=MS5A!sU$!w5,!vG,!uf,!s]-5!|%,!#3ZQA!#3Z%?!#3Z5;!#3Z_@!#3Z1>!~h&<!#3Z_>!#3Z,<!#3Z1?!#3ZBC!#3ZQ!zK+>!|=I=!zU/!s8,!{@2?!|80!|'2>!|'4>!si9!|'=>!|'4!si-!{~+?!{~<>!{~&Q!{y+?!{X/>!{y&Q!{t%!sB4!wH$!{oS@!uL&!sl+<Q!{j1>!{j+>!{j+>!{j+>!{j4!vL/@!w7??!w74?!w76@!w7??!w74?!w76@!w7<?!w74@!vs/?!w71!sB4!w7XA!uL&!sl+!w73?!w7+?!w7+?!w7+?!w71!#3yOE!#3y%C!#3y5?!#3y_D!#3y1B!#3/%@!#3y_B!#3y,@!#3y1C!#3yBG!#3yZB!zs?A!zs4A!zs6C!zs?B!zs4B!zs6C!zs<B!zs4C!zW/B!zs1!sB4!zsXD!uL&!sl+!zs3B!zs+B!zs+B!zs+B!zs2!vJ/D!vJ?C!vJ4C!vJ6D!vJ<C!vJ4D!v-/C!vJ1!sB4!vJXE!uL&!sl+!vJ3C!vJ+C!vJ+C!vJ+C!vJ/!~=PI!~=&G!~=6C!~=`H!~=2F!}K&D!~=`F!~=-D!~=2G!~=CK!~=[F!z-?E!z-4E!z-6G!z-<F!z-4G!yj/F!z-1!sB4!z-XH!ta%!sl,!z-3F!z-+F!z-+F!z-+F!z-0!u]/H!u]<G!u]4H!uA/G!u]1!sB4!u]X!sd$H!sl-!u]3G!u]+G!u]+G!u]+G!u],!|cPM!|c&K!|c6G!|c`L!|c2J!{q&H!|c`J!|c-H!|c2K!|cCO!#UQR!yA'J!yA<I!yA4K!x}/J!yA1!sB4!yAXL!ww%!sl,!yA3J!yA+J!yA+J!yA+J!yA-!u//L!tk/K!u/1!sB4!u/XM!sq$!sl-!u/3K!u/+K!u/+K!u/+K!u/'!{HPQ!{H&O!{H6K!{H`P!{H2N!zV&L!{H`N!{H-L!{H2O!{HCS!{HS!xk'N!xO/M!xk1O!sB/N!xk[P!wK%!sl,!xk3N!xk+N!xk+N!xk+N!xk+!tf+P!tf/O!tf[Q!sq$!sl-!tf3O!tf+O!tf+O!tf+O!tf%!zQPU!zQ&S!zQ6O!zQ`T!zQ2R!y_&P!zQ`R!zQ-P!zQ2S!zQC!%DHR!xJ%R!xJ/Q!xJ[T!w+%!sl%R!xJ6R!xJ+R!xJ+R!xJ+R!xJ&!tHVU!tM$!sn&S!tH6S!tH+S!tH+S!tH+SO1O5!yjPY!yj&W!yj6S!yj`X!yj2V!xx&T!yj`V!yj-T!yj2W!yjC!%GZR!x+SW!u^%!wR%U!x+6V!x++V!x++V!x++VO1O5f1!tETY!w5$!sk&WO!$$B&2>_S5B!sG$O1Q1u!s{&!s6+Q2Ag02@6S5C!t2A!t$&XO1O!u<$!wC$Y!w1$g02AHS5D!s8$!$MK&3!w;$!%Ub$@!u;%f0O1Q3ZQ1?O1S5EO3O1S5F!sK,!wc&1Q!sB%!wh%i2J1x!wm$JO!#EyT^!{@&\!{@6X!{@`]!{@2[!zN&Y!{@`[!{@-Y!{@2\!{@C`!{@SB!tA&!y-0\!y-'Q!y%J[!y%']!se%!#6l$D!w=&!x|-!xZ2^!xZ4!xU0!tb/]!tbS\!tb'^!se%!tb-]!tb?_!tb>!z7Pb!z7&`!z76\!z7`a!z72_!yE&]!z7`_!z7-]!z72`!z7Cd!z7Q!xF,_!xFS_!xF'a!tg$!xF/`!xF?b!xF?!tPP`!tP'b!tU$!tP/a!tP?c!tP<!ynPf!yn&d!yn6`!yn`e!yn2c!x|&a!yn`c!yn-a!yn2d!ynCh!#5#Q!x4Mb!x4'd!ts%!x4-d!x4?f!x4=!sg+e!sg?g!sg:!xsPj!xs&h!xs6d!xs`i!xs2g!x%&e!xs`g!xs-e!xs2h!xsCl!#:tR!wK$g!wK?j!wK:fA!#C11h!#C1'h!#C1'h!#C1'hO1O5!w+$!$02$!#|c,!%;v$4!$0R0!#p:,!sF&!$0y7!#eJ,!sM&<!sM2g02BLS5GQ!%0e$!sO&1Q4V!so/1YQ1ZQ4G!s{$H!sO/O2O1S5HQ4L!s</S5IO2Q4N!sj&WQ1NQ!s9$1WQ4KQ5H!w=,!#4cQ!$PA%2!$PA52!$PA_2!$PA12!$PA%2!$PA_2!$PA,2!$PA12!$PAB3!$PAR!yS5k!ySBl!ySIl!yS9Q!yN/l!yNKl!yN,J!yN,!s<$S5K!yN5K!yN,J!yN0!uH8m!uHIm!uHFm!uHKm!uH,L!uH,!s<$S5M!uH5M!uH,L!{nY33!{n%31!{n6m!{n_32!{n130!z|&n!{n_30!{n-n!{n131!{nC5!{n_!y+$o!y+H!tt&!y+@!sJ$!y+G!sO%!y+%N!y++!s<%S5O!y+5O!y+,N!{L>!tw$1!twF1!twK1!tw,P!tw,!$TI%Q!tw5Q!tw,P!z{X7!z{&5!z{531!z{`6!z{24!z1%32!z{`4!z{,!sp$!z{/5!z{C9!z{_!x[$3!x[F4!x[K4!x[,R!x[,!s<$S5S!x[5S!x[,R!zR2!tN/5!tNK5!tN,T!tN,!s<$S5U!tN5U!tN,T!z%V;!z%&9!z%65!z%`:!z%28!y7&6!z%`8!z%-6!z%29!z%C=!z%U!x2/7!x2K8!x2,V!x2,!&YF$5W!x25W!x2,VO!#5+1!t/89!t/,X!t/,!&Zy$5Y!t/5Y!t/,X!y9T?!y9&=!y969!y9`>!y92<!xG&:!y9`<!y9-:!y92=!y9CA!#4<W!wk8;!wk'!wh,!s9&!we2!sE+<!sE&!wq%!sx5!sF&!s&$2!sf6=!sfB=!sf,!xpPC!xp&A!xp6=!xp`B!xp2@!w~&>!xp`@!xp->!xp2A!xpCE!xpS!wJ1?!wJB@!wJ,!xA$!&R]C!vE$O8!#lk$CZS5!uM$CO1!s8%E1S5[!#~\$3Cp,1SQ4d!#~T%!s=+!%;;/!sB3!%;@-!sB4!%;E,!sB3!w:,_!sB4!&5t'4j!y-&!wp%W!%;P+f1O2S5\!v]$Yf2!s5%]Q4OO2S5^!&%4%2O2S5_Q3m!t$&Hf4f3!%{T&S5`!wk+000i2K4len'!wy$Ki2L2P!s2%L!vG%F>S5a!u4,!&as&FO2S5b!s6$!w5$O2S5c!u'$g02GNS5d!w5,!u=-R!u=0eQ1WQ5]Q4XO2S5fQ!th1!t`%!tZ/HjS5g!wa5!zV$!s?'!v~/!s?0!%?3/3!&4u%4WO2S5h!sK&D!to,Q4W!{3'!{,,!s$3!~lPH!~l&F!~l6B!~l`G!~l2E!}z&C!~l`E!~l-C!~l2F!~lCJ!#^QRZ!tA&!{x0F!}O9F!}O>F!}O>F!}O>F!}O>F!}O;5\Q5^Q!|x/K!|x1i!{6>Q!|e+FQ5bQ!|L&Q!|G%F!|G/5eQ5fQ!ssBg!v85!{e-F!{~;F!{~3!{s+G!{sS!vQ/G!x$9G!x$>G!x$>G!x$>G!x$>G!x$ML!x$1j!x$HG!x$5G!x$6j!x$EG!x$;G!x$;G!x$<H!x$P!#4sOL!#4s%J!#4s5F!#4s_K!#4s1I!#4%%G!#4s_I!#4s,G!#4s1J!#4sB!&b<R!z5+I!{d9J!{d>J!{d>J!{d>J!{d>J!{dMO!{d1k!{dHJ!{d5J!{d6k!{dEJ!{d;J!{d;J!{d<K!{dQ!vO/K!wg>K!wg>K!wg>K!wg>K!wgMP!wg1l!wgHK!wg5K!wg6l!wgEK!wg;K!wg;K!wg<L!wgN!#4KOP!#4K%N!#4K5J!#4K_O!#4K1M!#3Y%K!#4K_M!#4K,K!#4K1N!#4KBR!#4KZM!{K>N!{K>N!{K>N!{K>N!{KMS!{K1m!{KHN!{K5N!{K6m!{KEN!{K;N!{K;N!{K<O!{KO!vM/O!wI>O!wI>O!wI>O!wIMT!wI1n!wIHO!wI5O!wI6n!wIEO!wI;O!wI;O!wI<P!wIL!#3lOT!#3l%R!#3l5N!#3l_S!#3l1Q!~z&O!#3l_Q!#3l,O!#3l1R!#3lBV!#3lZQ!{,>R!{,>R!{,>R!{,MW!{,1o!{,HR!{,5R!{,6o!{,ER!{,;R!{,;R!{,<S!{,M!vK/S!w'>S!w'>S!w'MX!w'1p!w'HS!w'5S!w'6p!w'ES!w';S!w';S!w'<T!w'J!#30OX!#30%V!#305R!#30_W!#301U!~>&S!#30_U!#30,S!#301V!#30BZ!#30ZU!zg>V!zg>V!zgM[!zg1q!zgHV!zg5V!zg6q!zgEV!zg;V!zg;V!zg<W!zgK!vI/W!ve>W!veM\!ve1r!veHW!ve5W!ve6r!veEW!ve;W!ve;W!ve<X!veH!~LP\!~L&Z!~L6V!~L`[!~L2Y!}Z&W!~L`Y!~L-W!~L2Z!~LC^!~L[Y!zI>Z!zIM_!zI1s!zIHZ!zI5Z!zI6s!zIEZ!zI;Z!zI;Z!zI<[!zII!vG/[!vGM`!vG1t!vGH[!vG5[!vG6t!vGE[!vG;[!vG;[!vG<\!vGF!}hP`!}h&^!}h6Z!}h`_!}h2]!|v&[!}h`]!}h-[!}h2^!}hCb!}h[]!z'Mc!z'1u!z'H^!z'5^!z'6u!z'E^!z';^!z';^!z'<_!z'G!v%>d!v%1v!v%H_!v%5_!v%6v!v%E_!v%;_!v%;_!v%<`!v%D!}+Pd!}+&b!}+6^!}+`c!}+2a!|:&_!}+`a!}+-_!}+2b!}+Cf!$/<R!ye:f!ye/!ybHb!yb5b!yb6!t2-g!t2L!y,$b!yy;b!yy;b!yy<c!yyE!uR/c!uR5c!uRAh!uRQc!uR;c!uR;c!uR<d!uRB!|KPh!|K&f!|K6b!|K`g!|K2e!{Y&c!|K`e!|K-c!|K2f!|KC!&z7R!y6+e!y65f!y6Ak!y6Qf!y6;f!y6;f!y6<g!y6C!u:+g!u:Al!u:Qg!u:;g!u:;g!u:<h!u:@!{HPl!{H&j!{H6f!{H`k!{H2i!zV&g!{H`i!{H-g!{H2j!{HC!'##R!xv%i!xvAo!xvQj!xv;j!xv;j!xv<k!xvA!u'=40!u'Qk!u';k!u';k!u'<l!u'>!zyO40!zy&n!zy6j!zy`o!zy2m!z/&k!zy`m!zy-k!zy2n!zyB42!#@hX!xg42!xgQn!xg;n!xg;n!xg<o!xg?!sf+o!t@;o!t@;o!t@;40!t@<!z#P4!z#%42!z#6n!z#_43!z#141!y5&o!z#_41!z#-o!z#142!z#C6!#5zR!w0$1!w|:42!w|:42!w|<3!w|=!sd+3!s};3!s}<4!s}:!xyP!&;a%4!&;a542!xy`!&;a14!&;a%4!&;a_4!&;a,4!&;a14!&;aB4:!xyX5!wa;6!wa<7!wa;!sb+7!sb<8!sb8!xCP!&8@%4!&8@54!&8@_4!&8@14!&8@%4!&8@_4!&8@,4!&8@14!&8@B4>!xCX9!wF<;!wF8g02J>!w?%!vP%f1O1Q1!uh$1Wg02JYg02KoS5wQ1;f0O2S5xO2Q1MQ5xg02LY!~N%IQ1@f3f1O1f4f1O1!u/0J!t%&2!%0C,!sB'2i2M1m!s1$M!tS,0O1g02MoS5yQ1w!$W|$z!s\-Mg02O2!xRC!&OL@!v3$p+01LO5Q!t6$!s8$O2g02PI!t&_!&8>&xQ5<O1S5{O1S5|O1S5}g02Q`S5~g02RKS60Q5}!sT-}O1S61O1S62O1S63!w/%1O!+<^$6!&N-$8O1S65O2S66g02RcS67Q1!zC$60Q1ZQ1Mg02SHS68Q5}Q64Q3_!sC$4O2S69Q63Q65!s:'5O2O<Q2HQ!'e82eS6:!'b'%!'e-$!'byAS!t1,;Q3U!s7'!tu$<!'c2%Q3^Q3apB212!'_D$!'_9$:Q66f!'_3$<O4O>Q5D!w=%g02Sj!|k%g02TGS6=Q2CQ!vc$Tcp!+#X$S!wD'!wd-O6S6>!}O-NQ1NO4S6?O4S6@O3g02Uo!sC&6@O3!s8$VL!#3,=!#4:$p,2HFO8Q!'Ro,!&R`6!s%+~O1!s$%S6AO1S6B!s6,!+7u$!sb>!s%2!&U+12Q1sO1S6D!sx'!s$AQ6CO2O3S6E!u20!%;/&S6FQ!'U;0SQ4dO3S6G!sV0!#>y/S6H!sC0!$4F-3S6I!sC1!$$Y,3S6J!va1!#9}-S6K!tr1!#k',3S6L!s}1!#5B/S6M!sD$r!u=4N!s>/!u=3O!sC0!u=2P!sC1!u=1Q!sC0!u=2R!sC0!u=0!sz1!#7V01uQ5h!uX-!#;z65h!se-!#Hy;S6SO2S6TO2S6UO2S6VO2S6WO2S6XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2S6`!#=q$6EQ6`!#=@O!$qY%4!$qY54!$qY_4!$qY14!$qY%4!$qY_4!$qY,4!$qY14!$qYB4!$qYR!vm%1uQ6FQ6_!vvPG!vv&E!vv6A!vv`F!vv2D!v+&B!vv`D!vv-B!vv2E!vvCI!vvS!vm$1uQ6GQ6!'D`O4K!vv&I!vv6E!vv`J!vv2H!v+&F!vv`H!vv-F!vv2I!vvCM!vvS!vm$1uQ6HQ6!'DoO4O!vv&M!vv6I!vv`N!vv2L!v+&J!vv`L!vv-J!vv2M!vvCQ!vvS!vm$1uQ6IQ6!'DoO4S!vv&Q!vv6M!vv`R!vv2P!v+&N!vv`P!vv-N!vv2Q!vvCU!vvS!vm$1uQ6JQ6!'DoO4!'9i%4!'9i54!'9i_4!'9i14!'9i%4!'9i_4!'9i,4!'9i14!'9iB4!'9iR!vm%1uQ6KQ6!'DoO4!'9i%4!'9i54!'9i_4!'9i14!'9i%4!'9i_4!'9i,4!'9i14!'9iB4!'9iR!vm%1uQ6LQ6Y!vvP!'9i%4!'9i54!'9i_4!'9i14!'9i%4!'9i_4!'9i,4!'9i14!'9iB4!'9iR!vm%1uQ6MQ6X!vvP!'9i%4!'9i54!'9i_4!'9i14!'9i%4!'9i_4!'9i,4!'9i14!'9iB4!'9iR!vm%1uQ6NQ6W!vvP!'9i%4!'9i54!'9i_4!'9i14!'9i%4!'9i_4!'9i,4!'9i14!'9iB4!'9iR!vm%1uQ6OQ6V!vvP!'9i%4!'9i54!'9i_4!'9i14!'9i%4!'9i_4!'9i,4!'9i14!'9iB4!'9iR!vm%1uQ6PQ6U!vvP!%hN%4!%hN54!%hN_4!%hN14!%hN%4!%hN_4!%hN,4!%hN14!%hNB5!%hNR!vm%1uQ6QQ6T!vvO5!%cV%5!%cV54!%cV_52!vv15!%cV%4!%cV_5!%cV,4!%cV15!%cVB5!%cVR!vm%1uQ6RQ6S!vvP!%_Q%5!%_Q55!%_Q_5!%_Q15!%_Q%5!%_Q_5!%_Q,5!%_Q15!%_QB5!%_QR!vm$g02WdS6a!+g:+!#d5%p+04Mg02Y:S6bQ3vQ3yQ2_Q1I!u90!#da%4S6cQ6cO3S6d!sL5p,1Sg02YWO4S6e!sN$!sq6!#be-4S6f!sN;!$rO/S6g!sN<!$fm-S6h!sN;!#c--4S6i!sN;!$QU/S6j!tF<!#cG-4S6k!sO:g02ZjS6lp,1LO1g02\>S6mO4S6n!sX=]WQ!sX'O1Q2kQ6m!#nt$4S6o!s]%3d!xd,!s$'S6pO2S6q!x6&6bQ31Q3{Q6q!s/'bQ3~Q43!s8$!s/%bQ46Q48Q6q!s/'bQ4;Q4?!s8$!s/%bQ2nQ4AQ6q!s/'bQ2iQ4C!s8$!s/%bQ4FQ4P!s\$!s/%bQ4SQ4Y!s8$!s/%bQ4sQ4t!s8$!s/%bQ4vQ4z!s8$!s/%bQ4{Q4~!s8$!s/%b!{h$!'0A%5MO!'0A/S6r!~6$!sH%<!sH+!'0D8!sB$!'0D/Q6qQ!si5N!si>N!si5b!sc0O!sc1S6s!sf0O!sf1!tO$!sH1P!sH1g02^iS6tQ6dQ6pQ3_Q2CQ6cO2O3i2N3H34!~L$Ni2O3H33!s3$Of0O5i2P3H3!~j%Pi2Q3H3!+V\$Qp+03DO5i2R3H3!+^P$Ri2S3H29!s3$Sp+03KO5i2T3H28!s:$Ti2U3H27!s3$Up+03JO5i2V3H26!s:$Vi2W3H25!s3$W!sG+X3H2!tp%Xi2Y3H2!tp%Yp+03fO5i2Z3H2!ts%Zi2[3H2!ts%[p+03eO5i2\3H2!ts%\i2]3H1!ts%]p+03gO5i2^3H1!ts%^i2_3H1!ts%_p+03iO5i2`3H1!ts%`i2a3H1!ts%ap+03kO5i2b3H1!ts%bi2c3H1!ts%cp+03mO5i2d3H1!ts%di2e3H1!ts%e!$43$5i2f3H1!ts%fi2g2H!tr%!$3D$O5i2h2H!sE%hi2i1H!s1$ip+043O5Q!+y=$6cg02_C!~j$B!s7%!s/'e!s/'f!s/'g!s/'h!s/'i!s/'j!s/'k!#9N%!s$'S6uO!#xE$_`!#3d%3S6vO3e!tP+Q2UO3e!#D'%c!%^615!%o>%S6wO!+OH+Q6wO1O2Q!vL$54!s@-!#;2+2cQ4JO1S6x!%_Q&KO2S6y!+O~0pQ1dQ3wO2S6z!+ff+3w!#~O%NQ3xO!+cw06{!+ff/3w!+ff36|!+ff/!sh0!sF$}!+QF0!tR$4xO2S6~!tR,4x!tR+4y!tR270!tR04x!tR471!tR0!sh0!sF$2!+Rf;!t^&|O2S73!t^-|!t^,}!t^34!t^1|!t^55!t^1}!t^36!+T-:p-0!s%+!#;O%!s%+2BQ3Hg00ZaS77g00[MS78!+?x$\6S79Q1CQ5}O2S7:Q!s?$Q!s:%!'=z&2S7;!s9'yO2S7<O3S7=O3g00]]S7>O2!$':&O3!$'<,^iS7?!su$!s+-!$'N%f5Q!+ij$3O2S7@O4f2!sM0!sC%4O2S7Af5!s\'O4!s2/O4f1!s|4!sk55O2S7B!sk=O4!$,'+L!+jV9cOS7C!+iYUTg00eeS7DQ!+jo%!,Gl%2S7E!+ii&7Fg0116S7G!sp7f7O6S7HO7Q!+k7%!ts:Q!tnYQ!ti,!$'Q$7O1S7IO1O2!tn+JQ!ti:8O6S7K!ti~!ti'2Q!ta%S7L!td+M!td;9O6S7N!td~!td'sO2S7O!t_+P!t_;:O6S7Q!t_E!tH?g00i7S7!tS$!s+&E!$4D%!$1,'!$0M&S7SO2S7TO3!sH,6AO1S7UO2S7VO3!u;$W!$4v'!te'YO8!s$'!$53:pB012;i2j4__x!#<f$ji2k4__x!#=0$ki2l4__x!#=K$li2m4__x!#=m$mi2n4__p!#=9$ni2o4__p!sl%oi2p4__p!sl%pi2q4__p!sl%q!#54>1!#6+%f!y6$Wf!&h:%!s:%!~Z$Xf7O2S7YQ1uQ7Xf9O2S7Z!s3&;O2S7[!%p6$Q1Yf5Q7SO2Q7UO2f!+ze'f!+zd1!s+812;!s+$j!s+$k!s+$!,6#$!$>M$n!s+$!,86$p!s+$qf0Q3{Q4AQ4CQ4t!#LP+!#M%&p,1SQ!'hg$p+03Np+041p+045p+04Ep,3HKWO!+e0$!+eBki2r!+r+%!+sm$ri2s!s7&!+sm$si2t!s7&!+sm$ti2u!s7&!yB%ui2v!s7&!yM%vi2w!s7%3!$;`$wi2x5cstr!+sk$xi2y!s5$!sD%y!s+$IO9Q!,8g$22!'jc$7!%u#%!+3V+7]!,8X$S7^O2g02a4Q1_Q1N!s3%TS7_!#I7&!s<$3S7`Q2WQ7`O1S7aO2Q7_Q7`Q7a!t8,!wC'O2S7bQ1WQ33!t2'cO2S7df0Q7`g02b4S7eQ7bQ7c!#Bp5!&+s%S7fO1S7g!#Bs+7f!s>%h!#Bv%8!#Bv18!sE%iQ6xQ!#Bf16zQ6{Q6|Q!#AR16~Q70Q71Q!#@>=73Q74Q75Q!#?&H!|z:!#?9/Q77!#>n/63O2S7jg02bNS7k!#S8$c7S7l!s\$^O2S7m!sR'2O2S7nO3O3Q!#?#8Q!#>z<4!#=p%6O2S7oO4f2!#=r,1!#?U?!~h$pO4f3!#>h58O2S7qf8!st,S7r!s5/!#>kE!#7lA2c`S7sQ!#7f/!v7$tO3S7uQ!,%C-!#:_w!#9%'!#?m%vQ7DQ!#?s'Q!#:FF!#<#c!wK$w!#<#'x!#<#:;O6S7y!t_\!#@G<<O6S7z!u`~!#<L+S7{!tT;=O6S7|O7S7}!#Cc~!#Cc&r!x_%~!tg'80!tg;>O6S81!v=z!t^%4O2S82!z:$!#Ax&!t\;?O6S83!#Au`Q!#Ap/wQ7TO3Q!#A@&82!}#4!sqE3WQ7u!#B$%!w%+!|b%84!sv&!#B,+!#B3F!#B'$!#A{$!#As$!#Ak&z4__x!#Xu$zi2{4__x!#Y?${i2|4__x!#YZ$|!#B5$!#B,$!#A}$!#Au$i2}4__p!#Bc$}i2~4__p!sv%~!#8CM!#<8%\f1Q1^O2Q1!$IW%1!+#@'f2O2f9O2Q7[!#Bb+:O2S85f=!#Bv-!xm$6f?!s:/;O2S87fA!s:'f:f;O2fCO!,p#'Yf:!#B},;!s?'f8Q1\f9!#6G$88O2f:!#C6E!#CHTz!s+${!s+$|!#CZ:!s+$}!s+$~f0Q3y!#Ci/4~!#Cl'p!$UC,!$Ya$1E!#b<+!#?m'fFp+03Op+03R!#D%'9p+04Ip+04M!#D3%!#CI$!,&Op!,6~$s!s+$!,:j$u!s+$v!s+$w!s+$x!s+$!#C7&3i302Z0pB0130f0O1Q7aQ!#oC/!#l\,p+04QQ!#oC46cQ6iO3S89!s:-e!s:&:!s:-f!s:&;!s:-g!s:&<!s:-h!s:&=!s:-i!s:&>!s:-j!s:$!s7-k!s73n!s73o!s7%!#lb+S8?O2S8@O2S8AO2S8BO2S8CO2S8DO2S8E!#lq28E!#lq28E!#lq28E!#lq28E!#lq28E!#lq28E!#lq28E!#lq28E!#lq28E!#lq28E!#lq28E!#lq8Q!#lq18F!#l-2Q!#l-=Q!#l-38EQ!si5R!si>R!#lqBS!#lq18G!sf0S!#lq18EQ!sH2T!#lq3dCQ7\Q7^Q8E!s/$eQ89Q8D!s/$:Q8C!s/$;Q8B!s/$<Q8A!s/$=Q8@Q6tQ8>Q8?!#mR&iO2!#g=/8!#h]$P!t,$!s2&fOO!#7a$N!s+$Of0O!#8#$P!s+$Qp+03H!s9&!,mx$Sp+03O!s9&T!s+$Up+03N!s9&V!s+$W!s9/X!s+$Yp+03j!s9&Z!s+$[!#l%%!s3$\!s+$]!#ks%!s3$^!s+$_!#ke%!s3$`!s+$a!#kW%!s3$b!s+$c!#kJ%!s3$d!s+$e!#k?%!s3$f!s+$!$r;$!s9&h!s+$ip+047!#ke+iQ!#jJ/i!#jJ'51Q7gQ!#N%/!#Mo~!#MoF!#<@/!#M]2k!s+$!#M:&5|O2S8IO3Q7<!#M=^2O2S8JO4f4!sS1@f4!#MN,4!#e/?!sa2A!sa=!#M8E!,OSU!#MJ$3WQ7tO3S8K!#M?/O6!#F$v!#M1$!#^e+!#Eu96O6!#Kh_!#fY\7MQ!#eT]7PQ!#dT0!#JjA3UQ8K!#FW3!#FQW!#Ey5!#EW<!#EK&0!#EK,!,R}&!#ET11O2f5O2Q7YQ7ZQ7[!,bw&\f5!#DK%L!#`W_!#`QB~!#`Q:!#9#&!#CS+!#CN-O!#C7$!#CC~!#CCF9p!#C='i311si321ei331nn200113101021113!s'$3pB2131Q7dg02d_p!$yW_yQ5}Q5~Q60!s2%!#vC'64O2S8MQ!$xc3Q68Q1yQ1N!$xJ%1NO2!$xo%69!$xS4!#4P&!$xNI!{U$6;!#O~'!$x898M!$x8+!u5&!${G$63O1S8N!u=%!${/$7IO1S8OO2S8P!uE9!u4'Q8NQ8O!uN&8O!$zr6!uEQ!$zb-!sv$!uMCP!$z_,@g02f6Q!$zK$1yg02g=p!$zK?8QQ6?O4!sY&5}Q!s7&O2g02hP!y:&+059!#J4%p+04?p+02AO6Q3o!sA/O3g02j0!ytWp,2HAp+05;p+05:!t?255!#>Y~!#>YKQ1C!xJ43J!#<0CY!#7]'7{!#7'BS8!{:%cQ7W!#5;-S8S!,Sv$p+052O!,Syv!#43S!#C:$!+xq&EQ1YQ1U!$;h$2S8T!#8>&U!+Ve+3CO1S8UO2S8V!%;[%!#B9$!s/'!#J]&g02kBS8Wf1!,mw%!#Wd&I!{}$Wf0!s>2Wf1!#lg$!tD&22f0!{%$kb!$F'$memf1Q1gf0f1O2S8XO4!#Om&i343RHIpB0134O2i353RLO!s5$!uB&Y!#n,%4yO2p+04@Q8TQ8Y!#m`5!&m-%S8ZO1S8[!#m`+8Z!s>%\!{&&<!#m`1<!sE%]!#Fo~!#Fo>!wP'!{E2!#Dq$8Jf1!#k-,8^!$&cC11ZS8_!#@qO!#C884O6S8`!#`sJ!s5%EQ6<!#NQ$aQ7D!#|h2!s%KTO1!s$AS8bO2S8c!#BF&7!uQR5O6S8d!uQA!u8$g00h2S8eQ!#m&+dO2S8fQ10Q4w!#R{$g!tU+!#dJTEO3S8hQ7DQ!sm,!#D\L!#DP&!y^0_Q1uf!#a&&0Q1Yf1!~y+iQ8bO!%H9$f3Q1WQ8i!|i$!s:%!sX$1!#Lw$j!$7M2!#Ct-!#Ch%!&s?%!xMS1!s%Q!%5W+!s$[S8k!#4Q&W!-MA'Q1Up,1EfGO!#}W$!#7y~!#7yEi362_HpB0136i373SEa!s3$7f1f0O2n20110!s#$12!s/&p+04DOE!%UT'5:!#>L&4g02m0S8lp+05;!-Iz$!&r|'jO2S8mO2Q8m!s@&7UO2S8nQ7Up!,CE$!#6[3:!vg$2S8oO1S8p!#6[,o!s>%q!#6[%9!#6[19!sE%r!#6[~!#6[;!#6X9!#6CC!#RfXE!#Rf08`!#PDM7Dg00fLS8sQ1CQ8!#Tt&!#3y%!wx$tO3S8u!sB&7EQ!s7%vO3S8w!#3@V!#PO+!#=[$f0O2f!~e'N!y0$gf1!tK&xQ1gf2!s3&yO2S8z!~{=f0Q3y!#E1%spp+04NO!,zQ$!|r~!|rGQ8pQ!zh0!zV~!zV<!zS\!#w_K8t!#w_+S8{!$$H/S8|!zSI8wQ7D!z+&8u!sr&}!z#P!yv'!#tD%Q1j!#tE+S8~f1O2S90Q1WQ8zQ1gQ8x!sA%91!yr7f0!yi,!#r'$3S9!#H\~!#H\K!ym~!ymp!yVE8}!xW%93!yK$!xw'8vO3!#RkA!xf=gQ1gf0!#3A$94!xP$!xU&5!sF&94Q8xO2!s'$!xh$!xb7O2S9!$;_$!x\~!x\H!#Y%e7V!#VZB!#Zu$7UO2!#Vb&S97O:!%}+'5;!#=O%4S98eQ98g02nHS99Q1z!#=G%Q1X!sO$O1!zV%3Q1B!'{R$9:g02oPS9;Q1D!sT$Q1D!#ay&Zf0O!%hw%5;O!$SA$133!#\-&Z!#>M&2Q4GQ1?Q!tA+;!tA+<!tA%:O3O2g02onS9<!sK,!t?&!sP'O3O6!tJ+!sz%f0O2!tR+:!#sG$31!+@/%5>!#{k'z!t;-;!sx&=!s5$4hQ8[Q!#OY/!#OG+c!u03?!u0+@!ss%>O3O2S9=O1S9>!#@{+9=O1O2S9?!#XI~!#XIh7{!#XIN9@!wE${!#XI29Af0!v8&T!v8%K!#XO~!#XO:i385cstr!tI$3!u7%!#7$1!x[;9>Q!wu~!wu:1!#U#B7@O4S9B!#>0_!#PD%!$5[&S9C!x`+9C!#n0N!u$,!#PA%!#=/$D!#D;&8jf!{t$E!#li:f0!}D$!}d$R!|Y+!yG&J!#D%~!#D%>!y>~!y>h8RQ!#b8-7!#b8~!#b8>!vF~!vFD!v:/!vR0!#GU~!|K&3UQ!#Zv$8fQ1;O3S9F!#=''!#GGG!}6$!s[+!#G9PMQ9DQ25!|o'!-SE2!#A5'!#WK%p+056O!-I>$!y7~!y7MO<Q1IQ1>Q9:O1g032H!#=3&!/'K/!#=#%O2!#=:%O4Q1LQ9!%yp&,7AMEMCPY!%-Q$p+05?p+05A!%+b5>!#<i$G!t'1!s<&H!zf$f2p!#AO%f0!#Wj5>!#Wj%9IO1S9J!#=m,!$c{$9K!{W&=!#Wj1!#>4%L!#>~1f5O2S9MO1S9N!ss-M!sT%O!$VQ~!$VQD!$E7?!$/x4j!$V`/5{O2S9PQ7<O3S9Q!$/{'!$W47!ud$RQ!sM-!$0J&!$0LG9Q7q!$nU99O2S9Sf6!#iv,9T!$0O9!s+&Bf9!sT/U!$V~+p!s@/!$0MF!$/2]V!s2$IO2S9!#I_&S9WQ!$Sj]!#Jr@!#zP$kO2S9X!#Td+!$MF%pO2S9YQ84O3S9Z!t]+[Q!$THF!#m_:}!twX!tl%!$Tb+9\Q81!#jT0!$1PR83O7S9]!sg[!$V3;@O6S9^O7S9_!$2W]!t&9AO6S9`!$Spa!#PW$!xR&hO2S9a!vu+b!u%DF!tJmrO2S9!#q@&S9d!t$`!#]D$!#FS,e!#dqMQ8h!#<{'S9fO8O8S9g!$Urf!s+$z!s+${!s+$|i394__x!$2'$!%-j$!$6m6B012}!s+$~i3:4__p7!sX$:S9h!#7[S!$7+04O2S9if9!#|g'8kQ1gf7f!,@Z$;O2!#ri$!#:9$f2O2S9j!$Uu,8k!s:%kf>!#rp%Q87f@O2S9l!s3$6fBO2S9m!sj,<O2S9nfD!$3=&f;O2S9o!sD&8O2S9pQ!s6%8~!sC%q!#;`&Y!$Vf$S9r!$V3W!s+/!$V?S39!s2$!$VEA!sP$:S9s!$9c-!-G,$4yO2S9t!s4&8bO2S9uQ4z!$Vg:!$V`/U!#q,$[p+05UO!$:R,+03Up+03Vp+03^p!&2w%4?p+04Op+058p+05Jp+05!$V~&J!zl$!#JB~!#JBL9JQ!#Ai/!#AW'9NQ!#A5m!#JBE!#A2`nQ9QO3S9vQ7>O2S9w!sH&9w!#@YQ4Q7qO4S9x!#@\19S!#?b-!#@00y!#@R4o!sT0!#@O,!%/u,S9z!#@R]7y!#=>AY!$#w0!#>e[!tM:z!#hZF3W!$KT%9V!$KT$9{O3S9|!ti$!$+$E|!uZB|!uZ2!#?l_1O7S9}!#?l\!#@U$~!#?Q\9^O7S:0!#<k_!$1:'84O3S:1Q7DQ9{!#Rs3!#>obPO2S:!%4e':3!#>oe!$u<+:4!#>oH!#oB%h!ub&5Q3U!#Tz-S:6!#>vx!#>nL!#>ZRf9Q1Wf6!$1E%!$1}%!-[R%f1Q1\f6!$N\$:7O2S:8!$2$,<Q1WQ:8!$2$,uQ85f>O2S:9!#>=+3O2S::f@!#>k'BO2S:!t1'6f7O2Q1\f:!t5&<!#>e':O2S:=!#>U%!s3$>!s@$YQ1Yf8f9!$ma$!/,\3!#>M~!#>MD!#>D18k!%-1-:?!-^b%8k!%/Z$:@!#>G4!#>C5Zp!$d,&!#>M7!#>H;I!#>C-!#=S$!#>C~!#>C~!#>CW!%/}p!s%+!#>I2!%H#05<O2S:A!#XU$:B!#X-%S:!s^':C!#>_-S:D!#>b=7Bf;!#=l,!#X=6!|#$Ef7!#=|,:F!s\/S:GO4S:H!#>o19Tf;!#?p1;!sy&;O2S:IO4S:J!#?1-q!#Y;-S:K!%0>b!%%:22!%KU$:!%D4':M!#83_:LQ3\Q!#9&,N!#;oY9WQ7|!#Y{x!#Yp-9aQ84!$%i+!%'jF!#AxP!wSO1!%:H$:!%G$':!#>EG:OQ9{O3S:Q!#BO/S:RO7S:S!vB^!tX-T!#A/$:U!#B[^!#A1$V!sgZ:PQ9`O7S:W!y+w!wR%9Y!uh+X!#[[:BO6S:YO7S:Z!|:DY!#Cme!y6&8O2S:[Q:2!%02$!#Cu'S:\!#Cxb7DQ:[!su+!#`1D!#]&+!#ZZ$!s$7!#Bepi3;5__x!%bV$3;i3<!s5$1!s5$<p!#C't!s%$85!$-m$f;f4O3S:^!#Zw17O2!#ZE/Q1gf9f5O2S:_O2f?!#Zw'9n!#BY%<Q8!x6$`!#CZ+!sa%f<O2fA!s9-1N!#C\$a!%1f$uQ:afE!s0+G!#C8'8O!$O5&=f<!#C]$>!#C]%bO2Q:a!tK&8~!sv%cQ!#[,'=!s8%d!#[,c!#Cpk3!s\$3<p!#C|Q9t!#[%%!$3^'IO2O1S:e!$n?8!#C{3!#Cj+!#C~&!#D4$X!s>&p,1EfCfH!#[PII!#[U'L!#D8%N!{d$!#[U~!#[U~!#[U~!#[U&!}EE1!#CU-!s/':D!#[:A7o!$}1/!#CV0:I!%Kc/:ff<!s5/gO4S:h!#CL1:Ff<!#CL1<!#CL%<O2S:iO4S:j!#CL,9S!#[W/:k!#CLF!#Bgg!#ke+:l!#@fY!#TJF!#B%&7wO3S:m!s-$!#>~/!tzBQ!sS$m!#U&&7!#Db\81O7S:n!#De|!tt+!sSBa!#_~h!#CE<:T!vsG!#^tO!#wC[:!#]l$!sd[XQ!#vbc!#bg':2O3!#[h/!s}f:[Q84!#BT1!s}C!#A|D!x+A1!z'$!%M^3!#^'2!#BP|!s+$!s\$3<i3=5__x!%~U$3=pB!%-1R!s%:87!#B>%<f3O3S:o!%ak%1YQ:_f5!%KY/;Q1\f8!#@h%pO2S:qQ:_!#Ag-!#Bs%9O2S:r!%Lx,!#Bv$;f7O2S:s!sw$f;!#_c/Q:a!t4&>Q1\f;!t4&tO2S:u!#sK$:v!#C3->O2S:wQ1WQ:u!#_r/!#C?$@O2S:x!#C?'xfEO2S:y!s3&GO2S:z!#_=$f9f=!#_6%!tP&?!#9;${Q1\f@!tW&|O2Q:x!t=$d!#`c$WQ8~!t5%}!#`-+>f?O2S:!s?%;0!#`4Z!#Cf~!#Cf,3=pB!%2aG!#CKU!#`R3!#CN2fM!#CPD7!#CP0K!#CP~!#CP~!#CPd!#`b~!#`b,!&%Z'!s%-8NO1S;1O1S;2O1S;3O1S;4O1S;5O2S;6!sb&9R!s/'PQ7;O3S;7O3S;8!#a@&;9!t<<;5O1S;:O2S;;Q!sX-<!sX&!s/,!sj4!tM+!#bm'8I!#bb$;=O3S;>!ss+?!sa4;Q!sE+!s}=!tr$;3O2S;@!s:11O2S;A!ut7!s/$:A!u}&BO3S;C!%Ln&!t\&D!uH'?!s/4D!vF4!%Gi$!%n0$dO2S;E!vZ-:O1S;FO2S;GO3!sX0;EQ;@!s:6A!s:59R!s:57:!s:5:!sb$=!%O7-!v^9;!vJ14O2S;H!s:'!wq-:B!sn7!xV+!xq9!#gn+!s$?!$#kG:E!#KW,:f!$A6-!$#S,9z!#Jh-!#h4-;I!#JhF!#IOcYQ9cO3S;J!s-&KQ!&$|0!#BwG7!#JC'tO3S;LO3S;MQ7DQ;J!#GKb!tOF7wQ9VO3S;N!u2N!tn%!#zP'!tny!t`%!u{+!sSBK!t`R!#LWV!$FY$!$?K+;O!#kQ~!us0!#kFt7{!xRG!#jS+;PO7S;Q!#Pq;\!#i~$;R!#IyE!#i_Z7{!#i_$;S!sg[PQ:YO7S;T!#KKe;!#rz';U!t^DF!#N,e82!#N,+V!#O+f!$Da%2!srg!$-D$!$G+'!sr+!~YW:5Q!$vz'7wQ82O3S;V!#6UM;V!vH+!$G7+7!#P0<!#P2~!#O{;B!#kJ`!#Ox'1gf8f5O2S;Wf5O2f0O!%:X,\f7!#MB$;XO2Q;W!#OB'!sG$4f7O2f1!sW+1Q:p!&9E$!sL/5!#jj$gf:f7O2S;!,8T%1YQ;Y!sg$5!#P|5:O2f>!#Py1<f9O2O2f@!#Pn'7X!t2'Q1\f<!ty&ZO2S;[!#lx35O2fB!s9':xfDO2S;\!#Pl+!tk$]fF!#Q$-AO2S;^fHO2S;!uF$9rQ:|O2Q87!#Pf'=!#mx$!#PX%8~fBO2S;`!uw&;0Q1YfA!s;%a!uq,a!u=$:~O2!#P[~!#P[b!#mCW!$1}F!#PG-!$23?fMfNfO!#PdD!#P_-!#m6,O!}>$!#Pd~!#PdL!'Z<&!$er5?O1O2S;bQ!'ZC+!y<$b!$do-!yA$+02If1ftf1!$ew5!,7|%S;cO1S;d!{'%Q1ZQ;c!s>%e!#R3%?O!$ew0!tN&f!$ew2!{z$gO1S;h!ss-g!sT%i!#Rg~!#Rgf!#Rj=;FO1S;jO2S;k!$eP+S;l!#Lc3GQ!#Q'$m!sH&n!sH4k!sH$!sE&o!tA=jO1S;pO2S;q!tA/r!#Ls&!s/+!sj'!t:+!te+!s/,n!sS4!sn~!sn~!#O^'S;s!#OcB!s$A!#P%G9S!#tZ-pf<Q:jO4S;t!$PT6<!#PX$3!#PX+!&YF1S;u!$8Dl2Q1Q!|g%v!#DH'w!#KOw!tJ%WQ9aO3S;xQ!%@,/;!$R9A7EQ3U!#A_&xQ9V!$7M'S;z!#D4a;vQ3\!#EtL!#T0b7O!#vY$;{!s-&|Q!#T0[84!#T0%}O3S;~Q7DQ;{!#P^K!u@]9YQ:2O3S<0!u2N!tn%!$6S'!tny!t`%!u{+!t`B|!t`R!#T0\!#}S'Q!&D%z!#T,%!up+!&C[F!#T,q!xO$!$['E9\!$><$<!v%]7J!#S]$<2!sg[{!#S]$<3!sgZ!&IW<CO6S<4O7S<5!#RIb3U!$?l,<6!#T?e9a!#^{$<7!yE$}!#5LI!#9HE!#\S+<8!suC!$\,D!$[X,!{tW3W!#9W/!#9TF;!&Nz&!#S|@O8S<9!#T,~!#T,$!#}0=!#T3a!#}B%!#J3%f1f7O2S<:f2O2S<;Q1Mf2Q1YQ<:f6O!s:$<O!'}J$Cf=f7!&C#%!#Tt&;f6O2S<=f6O2f3!#TC'3Q8LO2Q<=!#TD0;f8O2S<>!&f{$!#T}$Q:!tN$?f;!sR1<f9O2S<@Q1gf=!s^%A!#R$'<A!s8%Bf<!#Tv58!#S{$!#Tv/?f:O2S<CO2fD!$Bi+!%cY$Yf8Q:<O2!#Tl38O2fFO2S<D!#TN-CO2S<EfHO2S<FQ!$_[$JO2S<G!sJ,DO2S<HfLO2S<I!$B|%!s^$!%4/$YfCfBO2S<KQ1\f?!#VB$<!vQ$HQ!sJ%8~!sW%M!s{%!#T|$Q1MfBQ1YfAQ1\f!&]t%<!,xa%!#U$y000S<O!s;2!#~r~!$C`MKO2O1S<P!$wu:[p+05W!$CQ'!$#6-!#Ut'!+-'$!x<$Q!#UX+CfGfJfOfPfQp+03Wp+03Xp+03`p+04!'t^$p+04Qp!&%u&!#UY%+05O!#U^%S!~o$!%=P~!%=PL2O2i3>2HxpB013>pB012J!-9|$5?Q9G!%{\,3e!&8%&!%{o,<Rg033HS<S!%n7+@!%=+0!#T~$<T!#V=,4Q1u!sV/!#VZ/4S<U!sF$o!sC%!s`03S<V!s@+!s]03S<WO2S<XO2g033c!sI$!%Us&!sj/f5!#WT5!,hr%S<YO1S<Z!#V_+<Y!s>%[!#WT%>!#WT1!%?Z$<\!#WT26O2S<]O1S<^!ss-]!sT%_!%Jz~!%JzB9!%Jz~!%JzS<ZQ!vz0!vh+<^Q!vF~!vF7!#ZD%!%r~T!#ox,!#?cD!#l4'S<`!#>lHS<a!tj&7WQ1Wf1Q8j!%J?6S<b!%Z?'V!#cU$p+05M!%JI~!%JIRS<c!xa~!xaW!&8W_3Y!x1C!xg$c!#>%%!~[$d!x$/f!'VZ%5TO1fGO2S<e!sd$!ws~!wsOf!}V~!}VZ!}\9!#^l/A!&z:2@O4S<g!#^]_!#{o$!$&u'!~PI!#xL-3WQ7w!#]6'!#JFTS<h!ux09E!#Fs%!%_x%<i!#I,$4!#Cz/!#Bo7S<j!%`4-T!$A4'!#3<,L!&//~!&//>!zG9kO:Q<SQ<UQ<Xg0356!#>z7!zl~!zlT9hQ!%>{09tQ!%>eXVO!%#>5Wp+03_p+04<p+04@p+04Pp+059p!#EK&N!%>e~!%>eY<fQ!&3N$@!&nT-!x30p+01W!x8~!x8S!#SD%!%q+U!#\Q;!#[h93!&]l/!%q`D!#Ua%!#U4%uQ1{f1O2!%qm1!#Md$f0Q4A!y\/4@!#>U~!#>UR!}o~!}oT<aQ!#B#$!}375K!#B+~!#B+Tl!#=7~!#=7n!#<mh!#p9$w!#oE$<m!#<{^<m!#<{_n!ud01WQ8jQ1\f3Q1^!#^]$oQ1WQ!#='%Q1\f4!s@&!#=3Dpf0!#8Y-!#=:+!zO8J!#=?~!#=?TqQ<fO:O7Q<SQ<VQ<Wg036Gp!#T;;6Q!#J0~!#J0T8RQ8SQ!#HT~!#HTTrQ<kO9g037i!#<%@fzQ<lQ<qQ<r!vr~!'_,%8UO2!'_&+!s4$!#[f$8V!#bS0!'_#/8U!'_#2!'^|/!sb0127!$\R~!$\R:!&x_&;H!$V^'!$Y4'7:Q7!&W:$<s!$/\&<t!si=6O3Q!sP-u!sP&!s/,t!s/4!sJ~!$W@e7o!%@I7:f!%?+/<v!$-B3:Ff3!s_-;Q!${&H!$yifEO3S<w!s-&xQ!$ylL!$r:%O!#9o%:[!#9o%yO3S<zQ7DQ<!$UP~!#wC'V!$Io$<{!u2N!tn%!$->'!$&6y{!u{0!sSBx!t`R!#Gg:!%ZkA:[!&'U00Q19!{Z$!tFb!tC@!$&F$!v$,!$WMt!%C0B!x_%!$&F-!%B$F!$W$D!%ABD!%@3E!#dF?!$$_$!$Tvg!}h&2Q3W!$RS$<y!s}g!%@O%!%K:'<|!ttf9c!tt+!$Vwh!$&O%!$]?'<}!w^f!ti+S<!%bpC!&UeJ!#j$%!}X-!-QG%!#H^&!s$A!$WH~!$WH~!$WH$7f1O2S=0f1!'N6%!#~8$9!$%R$=0!$$~07f3!%^O%!s6%:Q:7O2f7!sL18f4O2S=1!%DL$3O2S=2!$%L'=2!sj$8!$$S%f>Q1Mf8Q4}!$$d/!$'=$5O2S=3!$W?/!%%/,:<O2S=4!$%G,:w!$W-%!$V|$:x!$Vr&:xfH!#D@&!%&G$!sj%!uA$<L!s7&!sA$S=5Q1WQ:{f>!$Vy%M!%%X&=6Q:}Q1Wf@!#E+3!s+z!$Vg~!$Vg<{!%$M=!#aQ2[p+05X!#f2'XO!%$[1VO1fPfQfR!$$&'Yp+03ap+04>p+04Bp+04Rp!'''&Lp+05Mp+05Np+05Op+05P!#aq%Q!|g$!#Lu~!#Lu3i3!1cx%31pB213?i3!1cx%3!&Np$!tD$!$$[7:!$L8$i3A2H!}{$3Ap+01jfs!%%<~!%%<~!%%<>8NO2S=7Q7!$T_'=8!sP&!s/~!s/J!#K-W!%cS63Q:J!#JM$K!%FQh!%aeD!#K9b!&|x&=9!s-&:Q!%F#R=9O!#Ju~!#Ju%a!#Ju$=;!tnT!$Bs'!tny!t`%!u{+!sSB:!t`R!#IU\!t`+S=<!${7G!#IXP81Q:R!#I-~!#I-S!%a-D!%E[D!#Del!%jt%}!#DUE!#DQ~!#DQx85Q:^!#DW/2!#CO$=!#D03;XO2Q=!$G'19!%FK-:q!$sf$!sE,:f6O2Q1gf4!#Cj$>!#DM+>!s`$:!#D<35f6O2S=?!#D<-fBQ!%E}&:wfC!sZ$:yQ:z!#Cz%I!#Cp,=!#Cp&=5!#CY%>O2Q!%aT$!t0$Q1gf>Q1j!&qz%!$sC~!$sC~!$sC52nQ4z!%E+=!#CX5!%aP/!#CX%p,2sp!%Dz$!$s@&!$s;EM!$s6~!$s6ZWQ4uQ2FO2e!#Bj~!#BjW!}7&!$=OT!#8+Q`!#:fF!$]~E!'>jB!so&!%Z5-S=@!#6aH8u!sb1!#6GL!#5i%S=A!vt1!'>?-Q8X!#R[$B!'>82=B!%RB'S=!#vN$x!'>2ES=Df0Q:!27u%!&0K$=E!'2L/2!#uv~!#uvRf3!$|$+2F!${h1!2^K$2S=FO!${d%Jf1Q;dQ!${1/!$zw';hQ!$zU~!$zUz;;!#Kx-G!#JR&!s/~!s/I!#KxHS=H!&1N@<!$w=0:Ff4Q:j!&b<6o!%lv-f3Q:gO4O4S=I!#3}B!$vHx8}Q!$mg/!sSA4Q3UQ9!#jq+S=J!tcC!sw@!$v+$!%~`+=K!#Jvw:Q7DQ!+P^'!#M;F7LQ;LO3S=L!#NV1S=M!#NY}!%L~%=N!u#N!tq%!$s~,S=O!vdxN!#N\T!tc/P!z}Z=<!%q2$=Q!#N5q3!vvG!#=/E!#L'E!+Wr+=RQ9^!v/%!%HRC!$t=\M!$t=$=T!sg[PQ<4O7S=U!~=`!#zf':[!#oW$!%Ih+=V!t$`!#oZ%!&p$'=!#RTC!&g{D!#QF,!xXW=9!#6H/S=X!#6KF=:!#C6+8!#R9~!#R9@!$s#HS=Y!#>LY!$s&'91!$r7$Mf3Q1YQ91!'Bf$=Z!#D2$[!$rz'6O3S=\!#Rx/3!#oU$]f4O2!&3X$WQ:`Q=]!sb%^!$ry-7O2S=_!&5Z$!s9$=Q:<!#S0$O2S=`!$ry-8O2S=aQ=!#nn'Q=!$e`$=b!$rp$S=c!#S%/6!#q?$fBO2S=!,&d$ufD!sv&@Q1\f=!$p[$=e!$rf5@O2fE!s}%fQ!$rB'!sr$gfGO2S=hQ1uQ=gfIO2S=i!s3&KO2S=j!t3'!#pk$\fA!t7&kO2S=lQ;^Q=6!t6$~!#pr$!&k@'gf?!#pj$nfAO2S=oQ1MfA!uc$nf@O!$rR~!#T=k!$rCHS=p!#TF7!$r7,!#TFD!$rE2Q<Q!#TI-!$r,/!$r$;!$q{4!#ph~!#ph9p!$q{;p!$qs6!#KU$3e!#pJ~!#pJ~!#pJ8!%o7'=!#p\':Q;BO3S=qO!%n}'=r!s^4HQ=q!sE+s!#JW&!s/+r!s/4s!si4!%mJ&!%q3'!%mH'!%q12!~r$t!$>r,!s/$8I!$?5&PQ:AO3S=u!#Kd0!tl&v!tQ'v!u<6!%Hn+=!&nZ&!s/]!&WW,=xO!#ML;!&;CD9SO4S=yf2Q:G!+`^=!&Vx2;!%EZ0!#r|e!&9z~!$Q4&!#q+$z!s-&{Q!'-E/=!$:<A!%gt$=z!#Ed+!#KL~:[O3S=}Q!%o8R!#Ig/~!#KLw}!u~0!sSB{Q!%B1~!%B1$!#s&%!t`'S>0!#s&x;PO7Q!%m4h!%lmD!%lND!%ky~!#IY&3U!#Ur,>1!su`!'24%!$:5'>!#Ms+!zFW!$[]$!'p9-7w!'ou$>!'ik$!z_H>!%k$8S>4!#I{~!#I{:!&WO~f;f3!%=D'=b!'rC'Yf2Q:pO2S>5Q=?O!#tk18!%=^28O2S>6!#td%!#Ie,9O2S>7!$;n$!sJ$!&V{'Q>8!s8%9!%=j%!#I?-8!#v-$S>:!#uB/!s|%6Q;Z!#I556!+c/$!#uX$1uQ9p!&XB$uQ;^!#u_,;f<O2!%jH$9n!#u_%!%>q%8~!s0$2!%j<'gQ1gfA!'hm$>;!#ul%Q1WQ>;!%j>~!%j>~!%j>:!#uy3!#HP6!#u\+!#ur-!%j74!#uy~!#uy~!#uy-!#R?'!%;</2Q2F!ya&kQ9GO2!#v@~!#v@Z!#U\S!#E&;s!s/F!#ErF!#HK4k!s/'G!#H]3!#HK&!#H@+n!#H7&RQ:A!#FH17>O2S>!&6m&!s/+!t8H!#Io3!t8/!#ID7Q!#G~O!&[O65Q!&[02<!#G\~!#G\l=!$]EN!$_Q';LO3S>=!#GK~!#GK/3W!#GK$>>!t|N!tn%!#Gx'!tny!t`%!#GH+=!&5x\>0!$]#u!#k>B!vC%!#k>E:T!#ji%!uTZ7M!%`D$>?!sgZ:!&4{$!sd[XQ<4O!$ZY`!$fg+4!#k#1!s}C!#jOD!#F}@!&[L$[!t<3!#F7:O!%]9~!%]9~!%]9'!&[I'=b!&[B/88O2!#F833f8!#hq+1Yf<!#hK$3!sL14f9O2Q!#F%&>9!&2U%1uQ>:!#DP'uf!'uj&?Q!#gu7?!%\3$!#EY'FO2Q;_!s3&J!tQ+@!t]$=kO2Q;^Q!&ZO$A!&w,$<JQ<M!#k0,Yf@fAO2S>@!%[+$gQ1gf!+=Y%>A!#Eu-AQ>@!#g_~!#F%p!%[&W!$=&@!&['=!#F>3!&[04!#F9M!#gq+!#FC&R!|L$!#FC~!#FCVH!#FC;HO2O2ep!&z#&1p+050p+04op+04np+04mfng039FS>B!,xo&`p,1K!#hc$fj!#G$~!#G$Q!~w&!$><U!$K|I!#yE%!+@<W!+?w$1g!+Rf%>CQ!+?u8Q9!%Z2~!%Z2R1WQ2`!$Cs~!$CsW!xWF!#aT?3Q7D!#}|+!x3N1WQ95Q=B!x#$!wy-!+?#~!+?#=!wy;=FQ7]O2eO8Q!}l'!%6p&!~k/p+04A!xE~!xET!%BN'!#7=-p+05L!%Ex~!%ExS!vP~!vPThQ!%Tp0!#:t3p+05K!$G_~!$G_R!zS-!%:\/!#Yb-fV!zU~!zU]!'TJ65J!zZ~!zZ~!zZ~!zZ'nQ!%F?7!'X5;5I!zf~!zfW<RQ<S!-oC+!%t,0!s>,!%t'0g03:LS>D!#6v0!sb/!#6v$!%oU~!%oU~!%oU,!'K7D!#sv,!#UH:{Q<`O7O8S>E!#B/O3cQ9jQ1u!s+$Wf2Q1Y!$e>%>F!#Ln+S>G!#BB4!%p&69p+05M!+E'~!+E'S!%Id%Q!yb'!%Ic<;!%^c~!%^cX1!+j>m7{!+il0!y@K!#V|%!#VO+uQ1{f2O2Q!y+7!#Q?$!%^]%!%Sg64@p!#<;~!#<;V!y:$qO9O4pB013AO!-LgPCQ1fQ2<O1S>Hp+05!-{g55!-{g1IQ1<g03;dS>If1Q!4HF+!z\-!v[$@O1O2O1S>J!,'o+<Q!s[%eO!4<l$!ti$!-Gs6!-zc5!sR$Ag03<NQ1k!$_F$>Kg012>S>L!u4%>Jf4O3!-Hx&5aQ1wf0!sT&4S>!&5@$!1Z,,+05Bf0!1A:'!s?+f2!1AP,S>N!tV-J!/6[$f0O2S>OO!-Cl,O2i3B4me!4=|$3BO2i3C5regs!s7%CO!/C{O5DQ!w[%B!w[6>!w[5!vy&!4@u$m!4@u$>PO2S>Q!wg9A!wg'R!wg4!4AU+>S!wj<F!wj;Q>KQ!wX%BQ>Rf5!wX,!wH8C!wH/!w22!w$3!vx'!vo%!vmP!2:8%5!2:855!2:8[j!wo$!-QC1!2:8%5!2:8,!0t6Ajf0O8S>TQ!-Qh/!-LA&8n!+eg$>UQ!-QyC!2:n,5!2:n15!2:nB5!2:nS!w?HF!{-&!3BU55@!{-7!zn:C!zn'!1+R%!zY>H!zYEDQ>Vf7!zYBE!zYV!v1GG!v1&!//_12p+05A!~992Q>P!#6i:D!v8'W!~$22!~$,!vJ31`f4!&u;$!vP$I!vPEEQ>Wf8!vPBF!vPT!}{P!29v%5!29v55C!}{`!29v15!29v%5!29v,!}V2!}EGFO1O2S>X!ss-!}H/!29yB5Kf!sf$Y!}KO!v^A!z7%!v^24!v^6!yZ'4!z7+>XO1S>Z!yz24!yz@6!yz$!u73!yq3GQ>Zf:!yqBH!yqN!uy>J!uy&!3Kt15!wf$f1!uy75!}2>G!}2'[!v625!v6@7!}2-L!}2EHQ>[f;O3f1!#@i-1!#@i&!vL6I!#@f73!1_]:5z!v]0!}JO!2:]%5!2:]55G!}J`!2:]15!2:]%5H!}J`J!}J%\!ss-!}J/!2:`B5O!}J%]!}JN!vX:L!zI&!0u~17p+05Ff3!zI78!}D,\O1S>^!z428!z4@:!}D%]!z'AKQ>^f>O3f4!z'/4!z'>L!z'86!z'<y!sw$!}i5!u=+9!}$>K!}$'_!ur29!ur@;!}$-P!}$ELQ>_f?O3f5!u{/5!u{>M!u{87!u{A!2f[[5!2<B%5!2<B55K!},`!2<B15!&QW&L!},`N!},%`!ss-!},/!2<EB5S!},%a!#;QN!y0';!ye>M!ye%!yb2<!yb@>!|V%a!yYAO!}]$`O1fBO3f8!y^/8!y^>P!y^8:!#QH/b!ya68!|\<=!uC@?!|#-T!|#EP!ve9O!ve%fCO3!4y;$!ua'9!ua>Q!ua8;!|AA9!|?Z!2>0%5!2>055O!|?`!2>015!2>0%5P!|?`R!|?%c!ss-!|?/!2>3B5W!|?%d!|?W?!yH@B!{e%d!y?AS!{e$cO1fFO3f<!y&/<!y&>T!y&8>!{e0e!y,6<!{c1!u%2C!{K-X!{KET!{K9S!{K&GO3f=!uG/=!uG>U!uG8?!{KA=!{IX!2?g%5!2?g55S!{I`!2?g15!2?g%5T!{I`V!{I%f!ss-!{I/!2?jB5!4`FS!y'1E!y'-Z!y'EW!{7$fO1fJO3f@!xn/@!xn>X!xn8B!{70g!xq6@!{50!tV-X!z[9W!z[&KO3fA!tk/A!tk>Y!tk8C!z[AA!zYV]!zY&[!zY6W!zY`\!zY2Z!yd&X!zY`Z!#_/,X!zV2[!zVC_!zVS!xL-Z!xL9Y!xL&MO3fC!xL/D!xL>\!xL8F!z90h!xO6D!z7,!t3%E!t3>]!t38G!yYAE!yWTa!yW&_!yW6[!yW``!yW2^!xe&\!yW`^!yW-\!yW2_!yWCc!yWR!wl%G!wl>`!wl8J!xy0i!wo6H!xw'!sv2a!sv8K!xdAI!xbRe!xb&c!xb6_!xb`d!xb2!#|<&`!xb`b!xb-`!xb2c!xbCg!xbR!wW2c!wW8M!wWALO2g03=]S>jQ16!sh$1!#Te$!#J^%6f2O1f!/DC%IQ1CQ5wf3f2O2!s/%!u%$S>k!t&%!sI,!'^?$!s/$0O2!sc&6f3O1f!5%<,S>lQ>k!sB&4O1!t$$!sB&g03>;f2!tJ%f0n2001!,n#&!s-%0i3D2b!v1$3Di3E2b!+Mx$E!s+$3Q!uJ4>lpB113D!s+$E!s+$3f0Q1;Q2=Q>H!,VI%5wQ1;Q>!27M$!$+>$i!wr&!5=;$2<!5Bh&;Q2<O2dO3Q1<eQ>HO3Q9;Q1<Q>H!we$!{<9hf0p+05!0Z<1S!yW$f!#T}$O4i3F1b!u?$FfJQ2=f0O6!sw;!/W-%5!/W-1Rp!}^$N!|5'!#9V$f!#9V8e!#9V%YO3Q1Ag03>_!{VE!-o2$>m!'/V+Z!#Z9$n!{a&S>o!to$!tt%>mfZg03?mQ!s=&O2!'%w5f!'%w%>pO1S>!,'o'ZQ>!+jB$>r!'%R+[O2S>sO1S>t!sN-!s7$uO2S>v!$/9%fO!'&J0!u/&w!$/K%!$6'~!$6'2!&l<k6=O!$,u0=p!&1N&Fp+04cp+04!w@$7p+05`p+062p+065!&l<~!&l<Y>qQ>rQ>tQ!wy0!wgt!w[/!ws0!$u^]!$s;1=7Q9v!$sc'x!sE&>x!%;i-!%;J7!,'f-pf:!+&|7!%;n':!%b;$!-tu0:E!s]/!/4UQ!%09A4!'W&O!$7/:!,'$BOQ7!,+O~|!%60$!%6O<!tl@!'}T%!,'afJ!'R\G!,Cj[80!+Kkj7EQ9V!$nFQ!'MRO!%6PE!,%v,!$n>~!$n>-!%XDC>y!$n5TIQ1Cf2!#mg%f;Q1Wf8!,&50=Q1WQ>5!%ui,>!s8&!+I,-9nf@O2Q!,A8-=O2S>zfDO2S>{!$m4%7f;O2!%4^$9oQ!,A$%YQ1Yf9f:O2S>|!,Bk$!+HF^!$l0_!%TcC>}!#;n-!,%R$!,%GBZp+06;!#;q,!#@$&q!#@$$~!#<'5fp!#<$>61!#;{-I!yw$!#;{~!#;{Kg03A9Q>mQ>nQ2I!s/&!#<7~!#<7,!$e<~!$e<$!,m^%h!$e<XDQ9DO!$e</!$Yw&!xh0O!$jK~!$jKR!x%~!x%Y!x+6!,r{-!#7`D:5!x+N!s+$!,rT2Q!,rN$S?0Q?0!x?1!s+$kf0Q!~28O!,hd~!,hdR7O9Q2A!#Ld&f0O3g03BGQ1w!#MzD!2fs$>u!#Mh&?1p+05hf1!$C^$f0g03C_Q?!s6&Q1Cg03EAS?2!t&E!/zW&!#5y%\O2S?3O1S?4!t<&f0!#::&!#94&!sg1iO1O2S?5!#jg$Mf1Q1YQ?5!sy,]O!2@`%O2Q?2Q2!5]`$?6!s{$Mf2g03FIS?7O2Q1WQ4uf!sQ$f0!t@<j!t@%8!%JL$!'aA%?8!t@,^O2S?9O1S?:!tF&!#Pq4k!#Pq%?;O1S?<!#PI+?;!s>%=!#Pq+`O2S?>O1S??!sN-!s7$@O2S?A!}b&k!#Pq1k!sp%B!}t~!}t:!%/7V!%@H2!%A?3!%dS-7;O!%@#/!sc3H!sZ,;=!sM-!#LoA!s+&Bf;!,kB0;If;Q:J!#Lw8!&xX0!%@y'!-tBQ!%['V!&+D':[O3S?CQ!%^XL3W!'~l+?CQ;v!&sYM!#Ki@v!,:0/!#J]Y!${D@!,9G-YQ7E!%W~+!%]zw!wJI9{O3S?D!%>e/S?E!#OS<=RQ83!#O%`!+sLF!%?/D!%_=D!&SA~!&SA7!%E9V!{9%!wB+Q9\!&$L:!%]G~!%]Gx!#:&$=1!+I<$Mf0Q1YQ=1f!#9W&!,6%'!%\0&!,ia$=!#O>'?Q1WQ:q!%=>3;O2S?F!#~$$Q1uQ>zfBO2Q>{!s3&!%6%&Yf;f:!#O3'n!#O6%!#<1$;!s|$Q?FO!%<ah!%<Ce!%<=W!#=W'vO2O1S?G!+pVM6B!#Oa'@!#Oa'fJfGfup+04Cp+04Kp+04!09S$p+05<p+066p+067p+06:!#OE%L!zJ$!%<0~!%<0PMf3Q!#AT,!yo$e!{T$>f0O1!#B2%2O2S?HQ3!&,N$Mf4!sZ/4!#B0$n!#pM&!';3$if0O1!#pc,2110!s3&!sF%!s+$J!#As5g!#As&IO1S?!---,?!---$?KQ2cQ!#Dv$L!sD&?4O2S?M!#Aa%g!#Aa1!+Fx$?N!#Aa~!#AaD!~`?!#@p17j!&K@+!#@e+S?O!#fW8Uf2Q!,jp6!s+%q!-+x/?P!#@a/9!sL'p!':t/?Q!#@dF!',2D!#;c:<!-+C^7MQ!/Xl]:P!+f?^:X!%WEG!&h\~!&h\T!+a%%!&h\2S?R!#;|~2!,/;]::!#;8+>C!&g{&uQ85!%oI$9!s3&@!#:_'9f8O2!+-C%!&fC&!'-1%8~!'-;'!-ev&9!&fJg!#:iY2!,'lBz!%O_H6>!#:4'<O!&e_0Dp!%O:&d!#:5&58!#wG'3!#::$!#:0$!#9F$!%8+~!%8+M7Q?JQ?KQ?LQ!#7t/!#7b~!#7b@!zO&!%+ZT!&cNJ!%H|$!-zdj!&bp$=Z!-y|H:@Q!&bb1[O5S?!+1,~!+1,R7f\O9i3G3AGW!sK$G!%%n-7UO4S?TeQ?Tg03GUf1fQ!s>%f=f0f9!ye&!#ct6cQ!#Zd$U!#?%&:O2S?V!#>\~!#>\Z1CQ!#>99!#Wy':!'Q`5!#>\%S!sC0!#~6>?P!#~/'!&:g&:Q:E!sP$:Q!#>RH!'-Uf!#>t=z!#>t_!#>6]P!+Q-^:X!#|~0!#<g-!#y[~!#y[5!#QOMW!#<2%S?!$=D$Cf:!$k9&!#=0$==!%h@&uQ87f>O2Q9lQ!,{`':f9O2Q:t!+q/$:=Q:>!#<s/:!&|?m!#xws!#=#1!#PL'rO2O1!#=6cCfq!#=8L!#6?$!#=8~!#=8U!#6Q5?UQ!#6>~!#6>4Q=AQ=DQ!#:N~!#:NS:!$H`0IO3S?Xf1fQO3Q1CQ?2Q?Xf0O2S?Y!#o_+8n!#oG/!%5g$2S?Z!#o>$!5}>$WQ2`!#T8$[!#nW%k!#o2/8n!#nr+!s`&!#Sc4!3OF%S?\O1S?]!#Sc,\!s>%^!#n,,!#ms+!#nk&cO2S?_O1S?`!sa-_!sa%a!#nC~!#nCf1CQ!&uk,!&tmf!&sRD!&r}D!&qTD!&p'D!&nhD!&nID!&lKf!&l+D!&keD!&k,D!&jX~!&jX+!&j'H8u!#ph'S?bO8!s$?!&#t~!&#t~!&#t$=[Q=\Q=^Q=`Q=cQ=dQ=fQ=hQ=iQ=jQ!&fG'!&f=$!&f&'gf?Q1j!#i?$!#=za!#>@}!%}Cc!#>^'w!#h+$c!&f6L6C!#>e'AO1Q1UfJ!#>g-Gfvf{f|f}p+04Dp+04Lp+04ip+04mp+05=!#h3'8p+06;!&f5~!&f5Xp!#gv,HQ3d!#:m+!0KJ$f4!#:j'!#gl81!#glB1CQ?Y!s},1O2S?d!#<>%!t$$S?!$w:0!$]3,f4!$]0,S?ff9f1g03I4S?g!+]r%!sv$h!$+\5!$&c%i!0H9$1MQ?hQ!s4$1WQ?iQ?hO2!sA+!sq%!tZ$j!sq6l!sq%k!sc&kQ?jO2!$_$/nf3!tv+f0!sy,3O2S?l!sy6m!sy%mO2g03I[S?nQ1@!$Y]%o!$Y]8n!sY%oO1fbf4O4Q1@!vG,0!$`7'0125S?pf3!sq$f4O1g03J7S?q!t&%?ofbf4!#?f5n!#?f&rO1S?s!#?',!0=V$?t!#?f%mO!#l20!uB&u!#?x2eO2S?vO1S?w!ss-v!sT%x!#?x~!#?xD!#6[>!#l`$!-Y''!#li+:!-rq[8Q7p!#UU-r!-rRB!,}C,!$TX+o!0J0R!#<,99W!0H<^9[!#m8G!$SfQ{!#V?$!tB;\Q7|!$'9F!-WXD!-W9D!-Vr,!-k20!#>cn!#>KCB013:!zwQ1uQ9i!,IS$!$#z,6!$#z%:!$<~'9j!#Uq&9k!%+]$!#kz%!,sR%86!0AB&87fCO2Q;]!#Uz/>|!#k`~!#k`2!#>3BpB113:!$dEK!$dA:EO!$dA0Ep!$O:&Np+04kp!&9R%5?p+06:p+06=!#U\~!#U\Y?sQ?tQ?`Q?a!#7U%n!#7U1!#9>%y!$dN~!$dN8Q>yQ!$TG[CO!$TG4y!#CX$z!x16fx!x-@9!x-/!$TG~!$TGQS?{!x1:!wwt!%vOO!$O6A!#6G8!#NbFh!$?V3[!#:'OCQ8dO7O6!#7DSn!#6H0Mf2Q9!,%A%9Ef4O2Q!6^I6!#4i3n!#Cu-KO2S?|!$^i$!#CE16!3Vm$?z!#[~$|!zq7G!&,[~!&,[S7O6!#Fb/of4!#Fb,!s]$>i3H2LopB013!%^b$1WQ?mQ?lO2Q!#Hq'4O2S?}Q1YQ?o!#42%!#Gx%~!#Hk+}Q!s4$1WQ?~Q?}!#Hk35O2S@0!vy85!/k7$@1!#Ef/@2!su%@2Q@0!#H}061f6!#H}76O2S@3!x-90!s|%4!#6D/@5!3f,$:f7p+01ff7!#H#46!/q%$2S@6O1S@7!#G2+@6!s>%8!~E%60!#7P0!tA'9!#H#2hO2S@:O1S@;!ss-:!sT%<!#`y~!#`yi!$O\2G!,T,,@=!sE&!,Th4;q!'3?,@>!sN'!,RZ3!sA,!si'!s{+!t+5!sn~!sn~!sn-!'[zH!s$C!#7}'!,SHD!#eRD;z!sHDy!sH+!,>p$!#_i~!#_i~!#_i&<!$[Q$Yf2!'#M+IQ1Cf>f8!,>V1<f7O2S@!,`[$@@!,>/&<?Q@!&a/-<@f!-;4+5Q;X!#wx$O!&a%,=f:O2S@AQ1gf>f9O2S@B!sY'Q@Bf9!$Ji$!#:t$:r!-<W&!#J9'@!'$S$fE!#J9'?W!t%&9!#xl%!$K=19O2fGO2S@!sq&<HfIO2S@D!#JL%KO2S@EQ!$sd'EO2S@FfMO2S@G!$7b%DO2S@H!t6&D!tc$:|O2Q@FQ!s=%8~!sJ%I!sn%fB!u/%MfCQ1YfBQ1\fD!'K/$@J!#cE~!#cE%!s+5!#cW~!#cW>!,=x1|O2O1S@K!,=x>6H!#Gh'FO!,=x;NO2S@L!#?p+!'Jq${p+01Ap+01Bp+01Cp+04Hp!0g#&Qp!&_O%52p+05Bp+05kp+06<!#H&$+06@!#H/%T!~$$!#@e~!#@eL2O2i3I3Lo!&51$I!#@E&@5Q@3O2Q!#_p,6!%f686!#=e%MO1fef7O4Q?pf6!sV$f7O1Q?q!sb%@Mfef7Q@7Q!#=x/!#=f'@;Q!#=D~!#=D4!%8OmHO!#S40!y,F!y$0!%8O~!%8OR!wg'!|d&fO2S@NO1S@O!#B<,!%mZ$@P!x7&1!#C11!y%&Q!#S[~!#S[u!~q-@!xI7!~a$!xF<!~H%@!#SL~!#SLX!xA&@OQ!ww0!wet!#hIs!s%/!#Ch$!'205;!-Ga$@R!#G1'S!sS4q!#H%+!sS%T!sS+U!#Dj&!s/+S!s/4!sJ~!#F/J!$AK>o!0g<':i!/Dk/@V!,sT3I!#k#5!#k]&5Q:EO4S@W!'T}-!'4GQ!,`_D!$nEE8hQ9a!%;2$!'{C,!#i?AC!tGawQ3\!+EH+!#l=Y!uRG!'KV$~!'Vh$@X!s-&YQ!-GC\Y!+o%$@ZO3S@[Q7DQ@X!$u\K!u@]7O!$wW$@\!u2N!tn%!132'!tny!t`%!u{+!sSBY!t`R!#_b9!vPA!-GC$!'X;&!,r9~!up0!,r9~!,r98!xO%!'8p-<!19xz!-$+,3BO2S@]!tC&S@^!%HEG!,r0[!tfL2y!1Yv+@_!'9Jd!08+%!/5w'@`!#6me7E!#6m'@Z!#5WI!'\-D!'[YD!'[+,!#i]P!,Ab9DO6S@a!#k-F!#9]'!,N=,S@b!#jX$!s$E!#Z:~!#Z:K!#{XV!s%/WQ1N!+PO$WQ!,PA$7!'Zo+>F!#Y~$IQ1Cf6f9!#ZR'<B!,qH0tO2Q<A!#Y~,@A!#ZF&;[f!+R-1>f;O2Q<!1>H+<C!-G0&!#YL'!,qP&>!1>q&!#Z?,A!#[8$!#Z?9|!#Z?+!#Z-&@FfIO2Q!#Yy-FO2fMO!+o+&EO2S@!/4J$Yf?!/i/$\fE!,=-%Q:xQ!sD%8~!/5\%fTQ1MfD!#j3$!#Z%$S@d!%vD$!#p36!s+~!s+-!#Yx~!#Yx/p!$#D&!x-%!#U`1HO1O2Q@LO2!#ZF5!#SWC!#NA5@L!#ND6D!#Z,pU!}s$!#sl~!#sl[!#Y9%!#sl0p!#ZG'!0~N'00211126!s'$!sL$!%q7$H!sLC!%tv$!+#N'1<Q?f!$;M+U!%tb:9;Q1J!7t7,p+05iO2!s;$!27gQmf5g03KBS@e!wj$g03LbS@f!%Ge$N4S@gp!%C[&!$?p&g03OSS@h!8?&,!s-'f0f0Q2H!s2$n10112J!un$01260!&x|&k!z,'5iO1O3O4O2O!%4b$5!uQ$DQ4GQ1Dg03PiS@iQ1yg03QES@j!s]&hO1O1S@kO2S@lO2S@m!0LN&D!%sY$iO!0LD%S@n!sy&@kQ@nQ5~!sM%Q@k!so%!%wt%g03QeS@o!$,o+h!#Y:$p!s5-3!1$>+!sk$!u=$!sf%O1!s?$Dg03RB!s9%Q1Z!%y7$Zf0O!1B@&D!%wm$g03R_!0_y$O3i3J1y!t}$J!xv%S@q!t}$pg03SB!sq$!%L%&@jQ1Cf0!yF'Z!s:$oQ!7^B$!s<%g03Sg!u+,!s0-!0OH-!uU&rO<!s4$!sL-@rO<!$B/5j!#y-&s!#\[,Q@sO1O!2%Q&i!#\u0!%M'$!#x}2aO2S@t!sj0tO1O2g03TT!sb,!2F1$!$]O%M!s>3!w#%!wu/!#}Z$@u!s5-3!#:s+!s:'!1/E$!sd&u!7~L$2O2!sp0!3C-%C!#Z6~!#Z6|!#Ya%g03U6!s-&_!s-%V@!1YO%Q;kO!1AB$S@!%qW'@!$DO3!'f3-@RO3S@x!sS+y!#Y7&!s/+w!s/4!sJ~!sJ~!sJ_77Q@!/zC%@z!s:,!#^:+!#^p'!s/%!'iq'!+6?38IQ;7!#\n/!s|%{!tA'{!t,O!+5i38IQ!/#D+!t,-|!t,'z!t63!s/,!sA+|!s/4z!s/R!#~jh!s$C!$e^M!#T9P!#P8F!-RV'@}!sVBWQ3\!sV/~!+RsY!0tU%!1oc+]!#YKF!$%|D!tC@!%Su$!-Bc,!#^3z9Z!/x_$A0Q!+ZdL!%Rm$!0AR'O7SA1!tq~a!+\W$A2!tqU!-H#'A3!vdy!tc%!v%+!sSB0!tc2!#Y5E!/ND[9[!#^lu9^Q!%XJA9`O7SA5!#^a[7J!+[U$A!1SBZ7M!+[U$A!tP\PQ@aO7SA!#liC!0DfD!{EF:[Q7EO!/M,r!$pVD!0DX,@~!#[j~!#[j~!#[jP!#F|$<d!#[N%0f!#FR,f!#FJ-f0!#FI+9n!s:&=!+8c,!$7Q$:f5O2SA!,-U$!'q7/pO2QA!,-]3!/i_'!$7E$!+8p$A:!+8p/<>Q@!+Zz%@@!+8T/!#\8&;!-Nb2@B!-NY-f!7ar%fA!'qy8A!$7J$!s9%<E!+8T$!s0$K!s0+!#\?+BO2SA!%26&A!-}z$\fB!#\?&=gQA;Q;`!vA&AfB!&JF,!s+~!s+$!#[l~!#[l8!$sE44~Q!$s9<2!,LH8!$WS0p!$sE$fCfDfE!$s9-Cp!$s>=5fp!$sC7!$6J-!#[=~!#[=+?i3K3z!81T$3K!s?$cp!#[V:4Q@mg03V^Q@kQ1yO2O6!#Rv$g03W=SA<!#TH&D!0y`%!$q#$!#X4,f0O1O2O2i3L1k!~o$LSA=Q@l!1Tv$3WY!si&!s;'!0{r$!#XQ$CQ@hp+05i!sy&j!#T}-O3SA>O2!s4%3SA?eQA?g03X8p+05!w@$l!tV$!#ZW+!su&j!#Y~8SA@f_p+05gQ!0~w'i!#YO,!ta0k!sj&l!sj+!2tQ$2SAA!#Ys&!sm7!sP$f0O!1#\-!sI%!1#W%CQA@O2SABf0!w3&!0}_,!uw$!u2'!s\%3O2Q!1#d'j!s<&!sK,!1#d$DQ60f0QAA!$;Y%!v}1l!sU&m!uB+k!#V=&!s_$2!#YS&33!#\M$kf2O6Q60!&Y7$kO2!u`$C!tS&m!xr,n!xr%!%~9%SA!#8$$!#7Y%6=Q1Cf3!tS&n!sY&oO!$UP-3SADQ1NO4O3i3M1z!tT$M!t=&!su-!tI&n!tI,!sn%f3!tI%!w8+M!#[L%ACO2!tP&2Q!{-5!so5!{-&!{%'EQ@iQ1yQ!#_z'!5_a$AFO2O4!u$$g03YWQAEQAFf2Q1N!x|,l!vv&3!vv/QAFg03[9!sr'6O5!1+f'AC!ty+!vK%m!v~0!sY'3!vH&eg03[W!yL,m!yL+n!y6%lO3f2!}5$\g!sJ,p!xy-nO1f2!1bi$!'D<$lO2SA!$Ij$!x>$!#\e/AH!1bh7f2!sS'!#_`&f!5@a&5l!#]',!#_~-!sw$O<SAIg03^3SAJQAGQAHQAIf0O4!s0$J!#3%/ADO2SAK!u;%!1}^'ZQAKO1SAL!yc1M!#cI?@qQAKQAL!y:'L!tz%m!sj,!tz0m!tz%f4O4QAM!$[r5!5]S%SANO!#`~,A!6C\$2cf5!s=-f!3nj$!$E05!s~+!xj$63!wi%64!wK'62!#4$&O!t50!7ZM$!#bW&!x}+!s_%!si$5!xc$63!sd%P!sd0!3E2$!&=}~!&=}T!#I'U!&&@%!#VV'A!%<M+AQ!'ffO1M!1+h$Q1M!+%r$!#@g4f!-RY%6G!#3:$M!&x1$!sy$!#r?~!#r?3i3N5cstr4pB213Ni3O!s5$!#>3$Op!#>,9i3P3Lt!#rE$Pi3Q3Hj!s3%QO4!ux$!#FV$!#5l&!%{L/!#7c6!$T{$!'+p$QAJQ60!'IW$n!#F,%Zf!{&+!$eX%AR!#3O84!sS'!#3O'4!#3O&n!sg,!}S0n!}S&2O4QAR!#3;2!|Y%!#qG%!$Iv$Z!u7&!{s%S!s4%!#3V-SO1SAT!sO/SAU!#3VCSQAT!#3V&T!u%%o!sj,!u%0o!u%&6O4QAU!#3V52!#3V&V!}a0V!#3V&7!#3V-7!#3V,2O!$LO0!5U4$!#3e75!v2&6!#3e'4!v2'W!tD0W!#3e96!#3e'7!#3e$5!sd%X!sd0X!#3e~!#3e6!#Q:Y!#my'!/;n4!$f?'!%2r+!/?3'p!uU$!$i~+AY!sR&!s/+!$f}4!/=%=!sS+!sn~!sn~!$iMs!$Jd7=!/h$&!-7Q57pf=!%6C5@V!2qa'!$Jd&=!04C%=O2SAZ!$JT$O!0PLmRO2SA[!#\#I!#b}@[Q3U!&=:~CQ9cQ!&?sX9c!/;>$A\!#hC'!tnC!#hb~!-;y&A]!#hb0!#h5{]!#h50!#g`F!#fA:W!#g>G!#g|<!&?DF!$GjQM!#g|$!#g]F!#g>D!#fwD!#fXf!&'of!xaA\Q!/6F0!srA!-4wD@!%@KD!#g9+!$L\<AQ!-4+D!s$%!#gY~013=i3R5__x!35Q$3!2J2$!$whx1C!+un$f=f!2w,'f5!&U@-!,m`$!#fo/Q=3f5!#fp+A:Q=3!#W\$!,CC/5!/d%&WQ=4f;O2SA_!#g]-<!,o<&=f7O2SA!9+\$Q1YQA`f7!#hG$SAaO!#gM2!s=$b!$Db3?!/e+%!$Db+=!2q{$YfBQ:b!#gW5B!#gW'!$wn$<H!#gP'HfMO2Q!/6X'BfAO2Q<NO2Q<EQ1WQ@!05~$<EQA;Q!$wW$<EQ1MfC!'<x$!#gE~!s+<!#g]k3RpB!$wK[fO!%sT:!#g^<K!#Gi'I!#G:'K!s[$KQ1UfLfGfJfKp+01Dp+01Ep+0!3Wl$K!#gl'Tp!+Wu&5p+05Ep+05np+06?p+06@p+06Ap+06Bp+06C!#g{%V!}n$!$D@~!$D@8Np!#Pm?!s>$P!s+$QO2i3S2Hi!~i$S!~K$0O6O6i3T2Hj!sJ$T!sB$Ti3U1j!s1$U!#O'+ABp!#d'$!#N],BO1SA!'WK&!#fO%d!#N]CBQAc!#N]&c!#N]$i!sj,!#N]/i!#N]%0O4SAeQAdQ?]Q!%q>;!#\m$f!#La%ALO2SAg!$=]+dO2SAhO1SAi!#M+,!$?<$Aj!$y>~!$y>4@Q!1cN$!zs$D!#Ns$!/5i~!/5i@!yVB!#js2!#x'$[p!#kR'!#f$$Q1_!#e2&Q!wsBAfQAgQAiQ!w>~!w>7!#:J'!%GrrhQ!/Qg-SAk!#>e'Ak!#=}N!#<?,WQ9DQ1\f2!#y@&<o!#7G:f!+M@3!&S\$!yt/8!+Ev~!+Ev?!ytC!#q-$O;i3V2L!sk$3V!$O{Slf4Q!$Ov$jQ@fQ1CQ!$Ol$j!u~'!s0$A>!$Nx$eQ1!9g]'p+05cO6!t@X!'Je-!$OP-3O<SAleQAlg03^Zp!2L2^lQ?i!#u{$fQ?<Q?=!|_&j!#\O0!&pl$!$L%2bO2SAmO1SAn!#5J,!s7$oO2SAp!%/e~!%/e}BO!%/e0Bp!&[r=5ep!&[r2!%/e~!%/eR!xC%??Q!&t>/!&t+s!%/1~p!&`L/Q?G!wm6!&`^F:!%/1~!%/1Y1!#kL&?k!#kE/?kQ?!'e~%Q7eQ1uQ!%vU&7]!#LT'u!8rh$S!&42-p!4NM%2SAq!#L\$r!sR+!3jj'!sW,4!t1$SAs!sK,!3jg&!sK-7!sK%t!sK-:!sK4>!sK%u!sK,!wc+!sK+3!#N@%v!sK,!xj'!&6G/!#Hg'4jO2SAw!ui-5\!t>&O!s;$!2{i$SAxO2SAyO2SAzO2SA{O2SA|!v[%ArQA|!s/$sQA{!s/$tQAz!s/$uQAyQ6tQAvQAx!$[+5!6\s%SA}!#5g,QA}O1O2QAnQAp!%v5,!%u{+!%TR~!%TRm!0&^7!$S='!&}9,SA~!sP4kQ;m!sE'B0!#h2;!sA+!si+!%RY4!sA+!sn~!sn~Q!0&&k!%TMD=!11mZ!0#OQ!'#a8!/ln~!/ln~!/ln'7XQ1uQ!/l[0!'}w%Q!/fi~!/fi^x!&L$/!%Ol6D!#Hh0!%Ol1fH!$tZ0wf|f}f~!$@,'Ep+04Mp+04jp!$tT&>p!'_D%!$@,$9p+06<!#<-%!&I+~!&I+R!|S/!':7'!3om'!':@&!#;[&4SB1Q!3o:$f1O2eQ?2Q6>!s1$!z8$!$s~%OBQ1Hg03`2SB2!'mkK61!'d\%o!'mk5k!'mk^60!'mk1!$%Z&!$lD$!'mkH!%kd/!'mV-o!'mVA6!'kS%!{}-!'mV;fZQB2!vGD!53p%5!53p1!#M_$!'q4_!53p1!$7P'kO1O3SB!vJL!s^/!vJ'SB!$-k$!vM'1!+'t&[!+4B,!++71]!#@d$!'dQ$!veEfVQ<S!'kS:!4;k%5!4;k1!#]a$fV!vT^nfV!vT0l!#O[,3SB5O<SB!&R%$!+adBVO8SB7!v|Ck!t--!zH/mfVO3SB8!v|0Z!+fs,B9!w#3\!w#-!4<G5SB:O2SB;O2SB<O2SB=O2f7Q<SQB6QB=g03`L!#SFV!3#H%A!v\%6fVQB5Q?Xf1f4f3f1!#UESnf6QB5!z\%!8AHDf7QB3!8ACW5of7Q58QB3O1Q59!s-&:!s-%4I!s-$!89+0!sA&!89&8!sC&!3A+5!s@%!#9y'O!8A2'<!&Y@$Q5xO2SB>Q!+D`0f!8D?Ff9!zl0!#5-&m!t5$!v4W62f:Q58!s|/6!/i'&n!{j%!8$#$Q!s-%:!s-%4I!s-$!vN3?!vN??!vN<?O!8DZh63f;!uC3!$:l/SB@!uC&@!uC&@!uC&@!uC5@!uC?@!uC<@!uC5Q1<QB>Q!+AY0f!8A9S65f=!uU33!#A3%1!uU%A!uU&A!uU&A!uU&A!8?7/f!85uE!t40!%~Z%!$H+$SBBO1SBC!7v0'BC!8%@/f>!8&$:Q!s`%D!s`,D!s`4!7wK8!s`&E!s`,E!7wE/f>!#DS,!v]$1S!uo$!s]$F!7nI,f>!sG$QBF!#9#$5?!s8-!+7i$!7WDP66f>QBF!7XY,BCQBDQBEQBF!85;5!yv'!v~/!5=8%63!v~%G!z8?G!z8<G!z8=!+@Z/!s2%f!::@&@!x{R6!t{&!$AB$1SBH!w\,H!x>1A!xx<!sw/7!sw&5!ut%IO1SBJ!sz,J!sz4!y:;!s`$K!s`,K!y:1A!y::!s]$L!y:/A!y$&L!y:+!s8,!y:X9fAQBL!7^m/!tF$QBJQBKQBL!8;T9fB!v`H!6~i%66!v`%MO1SBN!u~,N!v`1B!v`=!s`$O!s`,O!v`1B!v`:!s]$P!v`/B!vN&P!v`+!s8,!v`X:fBQBP!v`2MO1QBNQBOQBP!8303!|w7!5Al%67!vG%Q!|w?!3Xg:!s@%!|w:h!|w>D!x:H:!tq&8!|m'R!wU,R!x71E!x7<!sw/;!sw&9!uj%SO1SBT!sz,T!xQ1E!xQ:!s]$U!xQ/!4NS$QBU!xQ+!s8,!xQX=fEQBU!xQ2!7l~$!s-%BTQBU!88`7fF!v%H!7%f%6:!v%%VO1SBW!v%,W!v%1F!v%:!s]$X!v%/F!uo&X!v%+!s8,!v%X>fFQBX!v%2!7j{$!s-%BWQBX!8170!{W8=!uh&;!uh%Y!{W?Y!{W<Y!{W=i!{W>H!w[H!8Pv%6<!{W'Z!wX,Z!wX1I!wX9!st/?!st&!0>3$B[O1SB\!wr/I!w`&\!wr+!s8,!wrXAfIQB\!wr2[!wr&[!#Bg%[O1QB\!8605fJ!uJE!598%6>!uJ%]O1SB^!uJ/J!u8&^!uJ+!s8,!uJXBfJQB^!uJ2]!uJ&]!uJ&]O1QB^!8/Z-!zA8A!u4&?!u4%_!zA?_!zA<_!zA<!%RB'N!%RB9!zT+!w7%L!w7E!,8<%6!,8<$!848-fM!vw%!sW2!$5n%6A!uZ%`O1SBa!wS+!sZ&Ba!wSYEfMQBa!wS2`!wS&`!wS&`O1QBa!84/3fN!t~8!5<&%6B!t~%bO1SB!5vt&?!sZ'Bc!t~YFfNQBc!t~2b!t~&b!t~&bO1QBc!8-9+!yQ8!0|_%6C!tu%d!yQ?d!yQ<d!yQER!yQD!vk$P!vk8!,3]%6!,3]$1!ve+Q!sT8!,^Q%6E!uJ%eO1SBf!w/YIfQQBf!w/2e!w/&e!w/&eO1QBf!82B-fR!tg8!,gl%6F!tg%gO1SBh!tgYJfRQBh!tg2g!tg&g!tg&gO1QBh!8+w&!xn8!6xY%6G!ta%i!xn?i!xn<i!xnEV!xnD?fT!vT8!,-~%6!$`a$1!vNYMfU!s~3!%0-&I!uq%jO1SBk!vp2j!vp&j!vp&jO1QBk!80iY6NfV!tS3!$y$%6J!tS%lO1SBm!tS2l!tS&l!tS&lO1QBm!7gc/!xC1!6pQ%6K!s{%n!xC?n!xC<n!xCEZ!xCD!v@RPfX!v@3!$m\&!,&f$!8,p$Q5Bf!8,h-f!8,e'!7qyF!t,0!9Vk%6!9Vk$!7r6$6Q!+Ug$uQ5DfY!7lz:f[!ut:!#8o%!x1-!t?/!5B'%6N!wc%o!xK&o!xK&oO!#\>$o!7m51!xP1!6i5%6O!sk%p!xP?p!xP<p!xPE!8&E-SBq!xS5!xY,Bf!8+;-f\!wY\!,#/%6P!wY/Tf!8+J'f!8+G3!tg1!#=7'!tX&]!tX\S!tX&Q!tX/Uf!8+@'f!8+=;f!8+:?!y1:!$x=%6R!xD%r!y1&r!y1&r!y1&r!y1@!,u&%6S!sk%s!y1?s!y1<s!y1E!8%L-SBt!y1=!wM&_!wM\!+|e%6T!wM/Xf!8'G'f!8'D3!t]1!#=/&!tIV!%h]%6U!tI/Yf!8'@'f!8'=;f!8':=!xn:!,L_%6V!x%%u!xn&u!xn&u!xn&u!xn@!6]X%6W!sk%v!xn?v!xn<v!xnE!8$\-SBw!~y>!w>JBv!w#'[f!8&3'f!8&03!t91!#<x%Df!8%o;f!8%l;!wM:!,Fb%6Z!v`%x!wM&x!wM&x!wM&x!wM@!6W=%6[!sk%y!wM?y!wM<y!wME!8#u-SBz!#7H>Df!8$g3!sW1!v0;!884%6]!uC%{!v0&{!v0&{!v0&{!v0@!,@R%6^!sk%|!v0?|!v0<|!v0=!'RV+Q?hO2!'<#&!'RM%2Q2I!s>%!vY+nf2O!&qB-!sd+j!sd&j!sd&SB}f7f3!%/K5e!$Ba%B~O!$Ba,B~!%/5,dO!%/50d!$Qd5p+01]O2SC!&q>-QC0!%-6~!%-66Q=YQ!/+c9!$8@&p+021!']E<!$hj67<O!#xs%7:O1Q1U!&a1%JO2p!'Ej-p+02!9@d$p+026p!9AV%!%QJ$Ep+05bp!%QT&6p+070p+071p+074!'Ev~!'EvXO2i3W3HinpB013W!+-w+!yv$SC1Q3d!zJ,p!&{%/!'F/H1!sF+!$8i$i3X4_!5'S%3Xi3Y4_!5'M%3Yi3Z3_!5'N$3Zi3[3MFw!s3$[!3ha11!3ha,!t&$i3\3_H8!sS$\!sSE]3_H!2|E$]!sSE^3_H6!sS$^!sSC!sF+0!ss;_3_H5!ss$_!sSE`3_H!,xM$`!tuEa3_H!$y?$a!sSEb3_H!$g3$b!sSEc3_H!wv%c!sSEd3_!50E$3d!vLc!sl$6!sL'1!sl6212if2OFQ<SQB7QB<g03af!#O5B!$4>8jp,2HAQ?X!'af+f6fVf0f4Q1CQ?Yf5!tY%Q?eQ6tQ1uQ!'bm'YQ2`Q8m!#IK$SC!$V[12O!$|T%!$VO$!$VL5!sH+!$VL$!$VI5!sH,7!sH2:!sH4>!sH1!$F9'!sH+!$VC$!$V@5!tx,w!t42!5Ar&!+U3/!5B0+!7k735o!#9k%C3O1SC!,[X%!5A:3Q2cQ!sH%!:uJ&C4O2SC6!'7@6!&c6%!$nO~!$nOl?b!%,aB!'_LH!$P^$=9!3dA-!0\|P!u<,!#>{%X!x3,9!-]['1WQ>C!/H|/>CQ8!+oB%!#B^,!$o@1fI!#;d+G!-5z~!-5zSC2e!$LA-!$As'!}`%4!s=&B1!$La&!5=>N!ss+!{h,C!+`#&!s$1f2!$M<%!#J{Aj!|E-8!s[$i3e4WIN'!uW$!$Mt/!$w_<!'@c%!%Iz~!%Izj!wS&BQ!+]s;<O!$^{'C7!sP&!s/~!s/J!&kdc!%G=&!&ki/!%GH$>O2O4!&kh0?!&kh87of?!s1&AZf:!sf&?!sf&!&kt,!,,@Q!2UDg!1]f~!1]f0~!1]^$C8!s-&9Q7DQ!&a+'!soG@]Q@ZO3SC:Q7DQC8!%H'K!&jE`2O3SC;!t|N!tn%!&jE~1CQ!t`%!u{+!sSB9!t`R!%LY@!&dR-zO2SC<!y[J!w8F3WQC<O3Q3\Q:1!s}J!%OCWX!v^1!&hAF!%JGP:Y!y=G!/i=h!zX,<4!&omz!%Tw/i!4Qw+@a!t>\@^!&g5:E!4`_]@_!s|;F!s|G!&k]a!1^p$!&kRK!1^Cq!x0AWQ7D!|e,O!%M'~!%M'G!s+$Ri3f5__x!5[i$3fi3g!s5$!#T%$g!sh$!%M@{!s%%:a!#aH$f?f6O3Q!%Lb'=_f>O2Q!%LR,=aQA`O2QAa!&2o$!#b#%Yf6!%L'$Y!/Fe$!#b^%!'E3+:O2!1[k$!#Nf$f!'Cz&C!0<@$!%L52CO2fI!s9'@FfKO2Q@G!s3&OO2!'DL%<KQ@J!1[T'<MQ1WfAQ@d!%Ks~!%Ks1!%Kgq3f!s+$g!sV$!+$qV?c!8>g'6CO1!%K~TC!#b:&!+$v%p,1KQ4M!8?Q7!t0%!,|`$!&4|,34p+038p!&5%U!%L+~!%L+>!#bN6DQ<SQB8QB;Q!+#o$?2QB4Q5!$wI$9;Q1@f8!&c+$@!#bT%0p+060f2O!428%25Q!'|[/1!'fP%!%+u5?wQ!'{P~!'{P4!%;Jm!'p?O5hp!'pD2!%;J~!%;JS{!#45%?o!#o]-!'c9$Ao!#Vc$SC=f1Q7eQB}!#Te5!'b]/!#Sp$!#oj$!#_q$1WQ@1!#o{-@!#\N$C1QC5QC6!%KT&c!#Sk%Q!%B:-o!#oT-!'`l~!'`lp@x!#R|%!%v53;kQ!'?x+C!2_;&!s/,>!s/4!sJ~!#S:_=yf2Q!23t/@W!0;N'!+&~Cx!#CtY9C!#`%L8h!,2Ds!1UX5!#OKl!#SG/O!'>l$C@!s-&AQ!/lsRC@!upL!/m:~!tU+!#M6A!uW$!/m:d;O!'<`~!uF0!&\r];Q!';rG!+KcD!':vD!2,FD!2+qg7E!31K'!,]KK!'9Pq!#39<@b!#Ln~!#LnN!#LJy!+yR$9E!#m9'8j!%=R'!#LZ$=f5!&[%-:s!'8R/6Q:sO!#s^&WQ>7!'8I0!06p'!sg+f<!+z]$gf=f9O2SC!'kE+C!'kE$!2&b'Ab!2&V5!'kE$!2&S8!%rH,<DO2Q<FQ<GQ<I!%r++>!%qr$N!0b|$@H!%qw%1WQ;a!'jQ-Q;a!-/~&!#M3~!#M3%!s+%!%AP~!%APMz!%AP>!#FV3Zp!%Aa%!$0%$IO2!#Fj%FO!'741yf~p+01@!'79&!#Fw$Gp!/MA%!%VW$0p+05@p+05i!#F|';p+06>!%A^~!%A^]1i3h2H!'0$$hQ2WQC=O1eO7fXf1O1f6f1!%1R%!$7i$_QB}QC1Q3df0f!#Fg,8n!++0$1MQ?l!$8J-!#GX1!+&&-!#GX&l!&T$$O1Q3d!t#$!$1<+!+P;>O2!5Jz$!#t1'B8eQ<SQB9QB:fJfF!&7=&!s$%i3i4HAF!v+%ii3j4HDI!s4%ji3k3HG!&Fw$k!s+$ei3l4Hag!#uA$li3m4HSW!&Fg$mi3n2M!sa%ni3o3Hm!wB$3o!vv$ii3p4HMI!'n'$pi3q4HGR!s4%q!$+h'!$0/;r4HSW!sT%r!$-YDs3Hag!sS$s!sSEt3Hfr!sS$t!sSEu2R!$0\$u!sREv3R!$5F%v!sSC!sL$o!sLG22!sL7!';2$!sL-3!sL?2132i3w3Hrd!s3$wi3x3LB!wu%xi3y2b!s2%yi3z3HS!,#{$z!-8EO!8zs%5!8zs55!8zs+SC!$$z$!%>BQ!8zv15!$x6%!4`^$O<SCD!th$!6Od0!-8KF!8zy,5!8zy+SCE!%BT$!8z|B5!8z|7SCF!#9j$!%Iy2O2e!vr9!v4%!u<82GQ!t\1!t'>i3{3SEz!x+${i3|4SEw!}q%|i3}4Ap05!s4$}i3~4AEPb!s4$~i404AEStpB214!{#%Zi413FPwpB0141!{4H\!sLH]!sLH^!sLH_!sLH`!sLH!$<HD422FP!v-$2!sxHb!sLHc!sLHd!sLH6!u:E32FK!u:$3!sRE42FI!sR$4!sR'!$=?:i452M!yq$45i463HMI!s3$6i473WIN!sl$7i484WOUT!s4$8!tN+!#8Q:493WPB!sS$9!sSE:2WW!sR$:!uOE;2!5=}$4;!sRE<2T!tR%<!sRE=2!$E~$4=!sRE>2!$E}$4>!sRE?2!$E|$4?!sRE@2!$E[$4@!sREA2!$EZ$4A!sREB2!$EY$4B!sREC2!$EX$4C!sRED2!$EW$4D!sREE3RTC!sS$E!sS?!zP%F3Hol!sS$Fi4G3Hao!s3$G!yaEH4Eout!sT$H!sTCp!~H~!~H[!uv%I3HGR!u;$Ii4J2MF!s2$J!tSii4K3HRD!sy$K!u$kL2H!xL%Li4M2HM!s2$M!wHH`!sLHa!x<R!sL?!x<~!x<7N3HS!}6%Ni4O2H!xH%O!tyCi4P2H!#4n$P!sR'!#HB6!t3%Q4Wl!#D7$4Qi4R3HH!#7m$Ri4S3HFK!s3$Si4T3HKF!s3$Ti4U2A!#4w$Ui4V2A!#4W$V!tgEW2A!#4W$W!sREX2A!#4W$X!sREY2A!vG%Y!{'EZ2A!#4W$Z!sRE[2A!#4W$!$WXD4\2A!s2$4\!xHE]3H!#;g%]i4^4H!#;g&^!uaE_5Hstrm!sU$!#ABCi4`3H!#<>%!$VrD4a3HH!~>%!#APEb3HPV!sS$!$VrD4c2H!#=@$!$VqD4d2HS!sR$!#4@Ee3Hsp!sS$e!w<Ef3SEs!sS$fi4g3SEr!s3$g!w;Eh3SE!#G=$h!tbCpB013{!sL=i4i2SE!|W$!#35%!s~$!$Y4'1!#3;aj2A!t+%j!t+-j!u+H!t+Fk2E!{w%ki4l2E!{W%l!wnEm2Be!sR$m!u^Ci4n2C!sR%n!vd?o1a!u]$oi4p3P!3gj$4pi4q3P!$bl$4qi4r3P!#TK$4ri4s2P!sL%si4t2P!sK%ti4u3H!6Q`$4ui4v3Hp!sX%vi4w3Hg!s@%wi4x3Hg!s@%xi4y3HL!s3%yi4z2EX!s2$zi4{4Hre!#?-${i4|3HA!#<r$|i4}3HD!#EY$}i4~3ra'!s3$!'CL$!$&%$6i501!sr$5!v,%Mi512m!tR$51i524reg!{%$52o").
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
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI m1 m' (copy_extra gzh X (Z.of_nat 0)) /\ AF m'
    /\ agree_out [(SP - AM_STK, AM_STK); (p_pending_buf p + ds_pending X, Z.of_nat 0)] m m'
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_B ()) [] "#844p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g014Dg000SS10g006GS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g002;S1>Q!ss&8!sP%?O1S1@pB1!t6$AQ1Ag0150g003;S1Bg002]S1CO1!si$16oS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00:YS1Ef4f3f2O<g018@S1F!sY>Q1Ef4O8g019Tf2O1g00loS1GQ1>Q1BQ1C!u'%Hg01:TS1Ip,3gzhO1g01;jS1J!sK'f4O2O3Q1GQ1Cg01<Lg01<j!sT,05iS1KQ11!s%O!w3&LO1S1M!s2%NO1!s$5S1OO1O2S1Pg00<MS1Q!tY->DS1Rf7O1Q1QO3g008cS1Sg0050S1TQ1Qg01?_S1Uf8O1O2Q1TQ!s2%g00>OS1Vg00E<S1W!vW$O1Q1KQ!xn%XO2S1YO2O2!t;$<g01A:S1Zf<g01B;S1[Q15!sU$3!vO$B^S1\g01C:S1]!sA-O2dO3O2f7!u+&<Q1Zf=Q!se,!z6,^Q1\Q!sc&^!s^$S1_O2g013@S1`g005LS1a!xM$!sa'!s%+1!s+$!{M$b!v]1cO2S1dO1S1e!tR/>!tR-bO1S1f!tM-f!tM&gO2Q!tH$7FS1hg00CoS1ip,1pO1Q1Uf;O1O2O1!s~/?!s~-1!t`&jO1S1k!t--k!v5&Q1`Q1hp,1EQ1Rf<!st5@!vH12!yQ/lO1S1mO1S1n!t%-n!t%,g007cS1og00]>S1p!v0$3g01C]f@f?f>f=f;f8O6Q1Sg01E<S1qg00obS1rf?!td%!xO'0\_S1sQ!uo%Pg01F?S1tf=O1O7Q1SQ1C!s+$TQ1Qf0O2S1ug00<kS1vf0Q1PO2O2S1w!sJ+Q1tf?f!{>$xO2Q1vQ1x!u[-:!uX%yO1S1zO2O2!#3Y$i201ipB1120!sp$vQ1Qp,1EO2S1{!s5$!vj&PO2g00<0S1|Q1^!t#$:O1S1}O2S1~O2S20O2S21!{F%SQ1qQ1rf@!ui/Q!ud,Q1tf>!u_/!u>1@!u>$2!sq$vQ22Q!u%/!t|&21!{/$GTS23Q1=Q1=Q23Q1A!s%$Sg01GnS24Q1rp,3RNGg01I6S25p,2fxfE!xs$;!xs1!s++!s//!s22jO1!s$AS26Q1\O3S27fCg01J7S28O5Q!tH'1f@f0Q28O5O4!uj$!#7TJQ1EfDf0g01KJS29!#6&$fBQ1o!vs$O3O<!sv$!#7eB0O8S2:!vA%LbS2;g00YUS2<g01Mi!wS$CO2S2=g01NIS2>!s9%Q1aQ1dg01NiS2?O2S2@Q2?O4S2AQ2<Q2=Q!sP,hQ!~0/B!#5~$!tu&4g00^IS2BQ2=O1S2CO3O3fCf0O3!u5$!}]'1!}]'^!vm&DO2Q1eO3S2EQ16Q15O1S2FQ1Gg00koS2Gg01P=!v?$QD!y1$R_O3S2H!sz,3!ym%IQ1ZfGf1O2O3!{l'11r!yn$!z~$!s$%i222m'pB012!s4$31R!s3$3O2f0!{F&B!{F>@!{F=C!tW%J!{F&J!{F;!sd9D!sd%K!sd&K!sd9Q!{}7Q!{x-!zQ+IQ27fGQ!ze2D!ze]Hf0Q!z`+F!z`3!z;$Q2;!yM'!yVCF!yV1Q!yI&G!yI'2EQ2FQ!xV+!xM%K!xM/!xH3!xB'!x=/!w+4F!w+%L!w+&L!w+:1SQ1{Q20!w5MMQ27fK!w53H!w5]L!w5/J!w5cJ!w59K!w5@O!w5S{Q20p,3HGAg01S?!uX>p,1Lp,1Gp,1Ep,1Np,1C!#DW%<!|-'Cg01TY!uL/f1f0O4g01U0O3g01VKS2Mg01WU!t9BO7S2N!#;<$Gf2O2f1!#3'+41w!uR$4i251o!s1$5S2O!#6J$Y1S2P!#Du$!~s%QO3O1S2QQ2MQ2N!#<4&!ss&S2R!u3$!#G5$!s]$Hg01YJ!#G&&Q!#GS,0O2S2SO3S2T!ss+N!w~$og01Z_f1O1!#E@%3O!zt$U!u',61l!tx$6S2V!tA7\6!tA+!t2%W!t2+CQ!so,!sj'XQ2Qg006lS2Y!|;$h!#5Y-O2Q!#D}%p,1KO2S2ZO2Q1T!s9'EO2O2S2[!u{'\O2S2]O2S2^O2S2_!|TMRQ27fP!|T3M!|T]Q!|T/O!|TcO!|T9P!|T@T!|TR2OQ2_!st$RQ2^!vZMVQ27fT!vZ3Q!vZ]U!vZ/S!vZcS!vZ9T!vZ@X!vZS!vQ$1SQ2VQ2]!vZMZQ27fX!vZ3U!vZ]Y!vZ/W!vZcW!vZ9X!vZ@\!#;1$`!v]O!vT$1SQ2XQ2\!v]M^Q27f\!v]3Y!v]]]!v]/[!v]c[!v]9\!v]@`!z9SXQ2\f0g00V_S2ag00F[S2b!tT'!#Mv'!#QN'2cO2S2dO2S2e!#@/%!sU'O2S2f!s:'!sH$g!s4%g00WPS2h!sP+!sE$!#@N,000S2iQ2a!uw,!sg%j!#A:&i!t1,kQ!s~'Q2h!sW1!sy3lg00WmS2mQ1^Q!u0%n!#Pf$Q1^O2S2o!so'c!#B9$!u0&!sl1p!tS'!sY$qg00XUS2rg00Y1S2s!t&%!#=2$0000i272Ha!w&$7S2tQ2qQ2rQ2g!wZ-7S2u!ud$aQ1!v4-1!#XD1LO1S2v!#O6'2S2w!#<G-x!vC&y!u;'xO2!v:0!sH&!uF3zQ2ap,1S!se&{!sW%p,1SO2S2|!si/!sM+!sj3}!u5,!zr,YO2S2~!tq-30!t2%31!sx&30!tq2!sH&!t,232!t,+!tP$1!#[U7!s++jO1S33!#R`52S34!t]/5!t]&6!t]'5!t]35!t]87Q!yY%1}O2S38Q!yN+1}!yN+1~!s\39!xi'!y9$1}!y9,!y3&3:!sH&!ss&!sh/!sF$;!wp%G!u,&<!wp+G!u-1!sJ+!tQ3=!vf/G!vf1bO1S3>!#V$%3?O2!vH/@!tA&A!vH'@!vH3@!t?8BQ1CQ2Bg00Z5S3CO1Q1BQ3CO1g00_GS3DQ1!#Q#$3Eg00`CS3FQ1!sE%`aS3Gg00aES3H!s;'b0S3Ig00bOS3JQ3Jg00boS3Kg00d3S3LQ!sQ&Q3IQ!sG$Q!sB%WS3MQ1Cg00eBS3NQ1CQ1QO2S3Og00iZS3Pg00foS3Q!sA$3O2S3RO4g00gRS3SO7S3Tg00hUS3UQ3JO1g01]NS3V!t?7Q!tV9Q!tQ$Q3Rg01^2S3WQ3OO4Q!t+%XO6O8g00jA!sa,KO2S3Yg00jcf0f2g00kUS3ZQ2Gg00lOS3[O2Q1G!s6%mIf0f2O2Q3[O3dg00n5!u\%f1O3O4S3\i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!z[$;S3]!su$v!#a%&3^!#Jo$f!#h\$S3_g01^YS3`!xp/!zx$;S3af0p,1EfOO2i2<7__arith!t7$<i2=7__sat13!s7$=i2>!s7&4!s7$>i2?!s7&5!s7$?i2@!s7&6!s7$@i2A!s7&7!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D!s7%20!s7$Di2E!s7&1!s7$Ei2F!s7&2!s7$Fi2G!s7&!tx%Gi2H!s7&!tx%HO1Q2[p,3HGSg01_6!#>f&3RNG!#P897!#Nb$`LS3b!sU3Q3?O4S3cQ1SQ2Q!#3`&PO2Q!sR4EQ1PO4!}41dQ!#Mk,2T!s[5NQ2U!s[-126S3e!s[0W!s[5C!s[6fQ2Qg01aeS3g!ta/!y0$h!t^'iO2S3jO2S3kO2S3l!#BzLdQ27fb!#Bz2_!#Bz\c!#Bz-a!#Bzba!#Bz8b!#Bz?f!#BzQ3cQ3lQ1SQ3dQ3k!vZMhQ27ff!vZ3c!vZ]g!vZ/e!vZce!vZ9f!vZ@j!vZS!vQ$1SQ3eQ3j!vZMlQ27fj!vZ3g!vZ]k!vZ/i!vZci!vZ9j!vZ@n!vZS!vQ$1SQ3fQ3i!vZMpQ27fn!vZ3k!vZ]o!vZ/m!vZcm!vZ9n!vZ@r!vZSfQ3if0Q2eQ2iQ2jQ2lQ2nQ2pQ2tQ2uQ2yQ2zQ2{Q2}Q31Q32Q36Q37Q38Q39Q3:Q3;Q3<Q3=Q3AQ3BQ3]Q!#<:'aO!#:5$<!#;|$!#;q$!#;f$!#;[$!#;P$!#;E$!#;:$!#;/$!#:|$!#:q$!#:f$!#:['3hg02d_!w[C5flushp,2ra!wh/p,2HHQ1pQ1s!s%1p!#E'$mO1S3nO1S3oO1S3pg02Q`S3qg02RKS3rQ1pQ3p!#Gi+K!#|@$3sO2S3tg02RcS3ug016PS3vQ1CQ3r!x0$vg02SHS3w!tK$QQ3Z!#Ch+xQ3pQ3s!s:&!sr%yO<Q2!#E_$!#Eg-eS3z!#BZ%!#E]$!#CPAOQ3PQ!#D|$!s~%{!#CV%Q3YQ3\!vt$!#?e$!#?Z$:Q3tf!#?T$<O4Q3qQ3rQ3!vM13pO1S3|O1S3}O1S3~O1S40!v2%3s!#T'&7O1S41O1S42O2S43Q3uQ!v01Q3w!uo'yQ40Q42!ux&42O2!uu5Q!upQ{!up,!sv$!umB43!um,O@g02f6g02TGS44Q2=Q1pg02g=!#i^%S!yi'!z1-O6S45!~%-QQ1QO4S46O4Q!sj%3pQ45Q46O4O2g009>!{&_!#l,%SQ1T!tc%2sp!#gS+!#XV,NO1S47O2S48O2S49O2S4:!sb&2|Q1TQ34Q!sB%;O2S4!s~+v!#XV$=GS4=!#Wr&Q1TQ1hQ!s7'Q1VQ1^g00>lS4>!u}%1O2S4?O2S4@!s}$O2S4A!tz+!sz%@FS4B!sz3!s7&Q!sc%C!sc+D!sc2ALS4E!sc3E!t_2BRS4F!t_-GO2S4H!sz+I!uw'kQ1TQ2~!uw&JO2S4K!sB'f!sB$w!sB&LO2S4M!tZ2GaS4N!wy$!t[/!s8'!#m{&08CS4O!#OC$HgS4Pg00JBS4Q!to'!tq$RO1S4Sg00KZS4TQ!sD-S4UO2S4VO2S4W!u:+X!tW/M7S4Y!tW-v!tW$!s8'g00N<S4Z!tQ%ONS4[!t-1\O2S4]O2S4^!t-+_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2Q1SQ4:Q4f!#<dLwQ27fu!#<d2r!#<d\v!#<d-t!#<dbt!#<d8u!#<d?y!#<dQ!vQ%1SQ4<Q4e!vZM{Q27fy!vZ3v!vZ]z!vZ/x!vZcx!vZ9y!vZ@}!vZS!vQ$1SQ4AQ4d!vZLp+01@Q27f}!v]3z!v]]~!v]/|!v]c|!v]9}!v]?p+01B!v`S!vW$1SQ4DQ4c!v`PDQ27!tA$!vc3~!vc\p+01C!vf-p+01A!vib!sj$!vl8!vN%!voBF!voS!vf$1SQ4IQ4b!voPH!vo&F!vo2!v4+!vr\G!vr2E!vrfE!vr<F!vrCJ!vrS!vi$1SQ4KQ4a!vrPL!vr&J!vr6G!vr`K!vr2I!vrfI!vr<J!vrCN!vrS!vi$1SQ4MQ4`!vrPP!vr&N!vr6K!vr`O!vr2M!vrfM!vr<N!vrCR!vrS!vi$1SQ4XQ4_!vrPT!vr&R!vr6O!vr`S!vr2Q!vrfQ!vr<R!vrCV!vrSXQ4_g01glp!#M:\A!u`$g01iHS4gQ2Zp!$5l$4h!wt$gp,!sD$jYS4iO2S4j!s=%!#LL+!#KP$k!s='!#Kg0l!s='!#KA&!#K&$m!s=&!#yZ04n!s=&!#|$&g01k]S4oO2S4p!sm$!#JS'!#I^$qO2S4rO2S4sO2S4tO2S4uO2S4vO2S4w!#HG%hQ4w!z0PY!z0&W!z06T!z0`X!z02V!z0fV!z0<W!z0C[!z0S!vi$1SQ4jQ4v!vrP]!vr&[!vr6X!vr`\!vr2Z!vrfZ!vr<[!vrC_!vrS!vi$1SQ4kQ4u!vrPa!vr&_!vr6\!vr``!vr2^!vrf^!vr<_!vrCc!vrS!vi$1SQ4lQ4t!vrPe!vr&c!vr6`!vr`d!vr2b!vrfb!vr<c!vrCg!vrS!vi$1SQ4mQ4s!vrPi!vr&g!vr6d!vr`h!vr2f!vrff!vr<g!vrCk!vrS!vi$1SQ4nQ4r!vrPm!vr&k!vr6h!vr`l!vr2j!vrfj!vr<k!vrCo!vrS!vi$1SQ4pQ4q!vrO21!vr&o!vr6l!vr_20!vr2n!vrfn!vr<o!vrB23!vrSpQ4qg00Pg!#E@]!#kT&!$:s$EO!#g0$E!#EF$O2g00R;!#FGbv!sw+g00SQ!sucSQ1Tg00TgS4xQ!$U~-!$G%/33O1S4yO1S4zO2S4{O2S4|O2g01le!t8$g01n4!vYa!#FJ$1T!$fH+!$we&O!#i@$!$wt+!ti+9O1S4}O2S4~O2S50O2!zJ$!z|T5p+024!yO$!#JL&oIS51Q1r!$Bb3!$Be4!s//!s%%m!$Bn0S52!s,%!$C23S54!t/:1Q!sT75!t]=!s/$!t7%!s^56g020J!v#>O6S57!vM1Q1Y!v:,O;!v5$21[S58!v{Q6!sl$g022lS59!st%1g024FS5:!s5,5^S5;!s5&Q4Q!s0&O?!y+$GQ1CQ4>!sE+!#sl'3!sE-F!sE+F!sE-!sB$1W!sB'!yl,3!~l%!#6?O:!#6?$28!#6?425!#6?_9!#6?027!#6?d27!#6?:28!#6?B<!#6?Q!|:%54Q55Q56Q!yb:!vZ$6!yb$Q!y]S!yP$8Q!yX%7O1Q!yS%!s0$;!s0'!yN%7!yN77!yNA7!yN>7!yN8!u:V!u$$9!u:&8!u:+8!u:+8!u:+8!u:78!u:A8!u:>8!u:5!{`P>!{`&<!{`69!{``=!{`2;!{`f;!{`<<!{`C@!{`S!xrR<!uZ%!xr%:!xr+:!xr+:!xr+:!xr7;!xrA;!xr>;!xr5f1!u7T!tT$=!u7&<!u7+<!u7+<!u7+<!u7+qQ1r!sc$!$+d,!$}H14ZQ1C!s}&=O1O2g0276S5<!s=2!$}g%!sx-!#_y&1^Q3m!sn':!sW+Q!si&:!si>E!si7;!si4;!si1g028HS5=!sn+!#`g&!v\&1S!v#&=O1!%3V%29SS5>!sW'!sN$!sJ-4!sJ%:\S5?!sG83!sG%<8S5@!w}Q!sv%!sq-<g02=MS5A!sU$!w$,!vG,!uf,!s]-5!{t,!#3IQC!#3I%A!#3I5>!#3I_B!#3I1@!#3Ie@!#3I;A!#3IBE!#3IQ!zG+@!|+I?!zQ/!s8,!{<2A!|#?@!|#4@!si9!|#=@!|#4!si-!{z+A!{z<@!{z&Q!{u+A!{T/@!{u&Q!{p%!sB4!wH$!{kSB!uL&!sl+<Q!{f1@!{f+@!{f+@!{f+@!{f4!vL/B!w7?A!w74A!w76B!w7?A!w74A!w76B!w7<A!w74B!vs/A!w71!sB4!w7XC!uL&!sl+!w73A!w7+A!w7+A!w7+A!w71!#3uOG!#3u%E!#3u5B!#3u_F!#3u1D!#3ueD!#3u;E!#3uBI!#3uZD!zo?C!zo4C!zo6E!zo?D!zo4D!zo6E!zo<D!zo4E!zS/D!zo1!sB4!zoXF!uL&!sl+!zo3D!zo+D!zo+D!zo+D!zo2!vJ/F!vJ?E!vJ4E!vJ6F!vJ<E!vJ4F!v-/E!vJ1!sB4!vJXG!uL&!sl+!vJ3E!vJ+E!vJ+E!vJ+E!vJ/!~9PK!~9&I!~96F!~9`J!~92H!~9fH!~9<I!~9CM!~9[H!z&?G!z&4G!z&6I!z&<H!z&4I!yf/H!z&1!sB4!z&XJ!ta%!sl,!z&3H!z&+H!z&+H!z&+H!z&0!u]/J!u]<I!u]4J!uA/I!u]1!sB4!u]XK!ta%!sl,!u]3I!u]+I!u]+I!u]+I!u],!|_PO!|_&M!|_6J!|_`N!|_2L!|_fL!|_<M!|_CQ!#U4R!y='L!y=<K!y=4M!xy/L!y=1!sB4!y=XN!ws%!sl,!y=3L!y=+L!y=+L!y=+L!y=-!u//N!tk/M!u/1!sB4!u/XO!sq$!sl-!u/3M!u/+M!u/+M!u/+M!u/'!{DPS!{D&Q!{D6N!{D`R!{D2P!{DfP!{D<Q!{DCU!{DS!xg'P!xK/O!xg1Q!sB/P!xg[R!wG%!sl,!xg3P!xg+P!xg+P!xg+P!xg+!tf+R!tf/Q!tf[S!sq$!sl-!tf3Q!tf+Q!tf+Q!tf+Q!tf%!zMPW!zM&U!zM6R!zM`V!zM2T!zMfT!zM<U!zMCY!zMS!xF$T!xF/S!xF[V!w$%!sl%T!xF6T!xF+T!xF+T!xF+T!xF&!tHVW!tM$!sn&U!tH6U!tH+U!tH+U!tH+UO1O5!yfP[!yf&Y!yf6V!yf`Z!yf2X!yffX!yf<Y!yfC]!yfS!x$RY!uZ%!wN%W!x$6X!x$+X!x$+X!x$+XO1O5f1!tET[!w1$!sk&Y!tE$1Sg02>_S5B!sG$O1Q1S!s{&!s6+Q2;g02@6S5C!t2A!t$&ZO1O8p+02\!sj%3!t4%AHS5D!s8$!$LJ&3!w;$!%^F$@!u;%f0O1Q3UQ1?O1S5EO3O1S5F!sK,!wc&1Q!sB%!wh%i2I1x!wm$IO!#EiT`!{<&^!{<6[!{<`_!{<2]!{<f]!{<<^!{<Cb!{<SB!t?&!y&0^!y&'Q!x}J]!x}'_!se%!#6d$D!w9&!xx-!xV2`!xV4!xQ0!tb/_!tbS^!tb'`!se%!tb-_!tb?a!tb>!z3Pd!z3&b!z36_!z3`c!z32a!z3fa!z3<b!z3C!%<BQ!xB,a!xBSa!xB'c!tg$!xB/b!xB?d!xB?!tPPb!tP'd!tU$!tP/c!tP?e!tP<!yjPh!yj&f!yj6c!yj`g!yj2e!yjfe!yj<f!yjC!%?RR!x0Md!x0'f!tq%!x0-f!x0?h!x0=!sg+g!sg?i!sg:!xoPl!xo&j!xo6g!xo`k!xo2i!xofi!xo<j!xoC!%AgR!wG%i!wG?l!wG:fA!#By1j!#By'j!#By'j!#By'jO1O5!w$$!$/Q$!#|;,k!uf$4?!uQ%!sF0:!sF-!$0@7!#e&,!sM&F!sM2g02BLS5GQ!%/R$!sO&1Q4\!so/1hQ1oQ4O!s{$P!sO/O2O1S5HQ!%1A$!s<'S5IO2Q4V!sj&TQ1QQ!s9$1TQ4SQ5H!w=,!#4[P3!$OH%2!$OH52!$OH_3!$OH12!$OHe2!$OH;2!$OHB3!$OHR!yO5m!yOBn!yOIn!yO9Q!yJ/n!yJKn!yJ,J!yJ,!s<$S5K!yJ5K!yJ,J!yJ0!uH8o!uHIo!uHFo!uHKo!uH,L!uH,!s<$S5M!uH5M!uH,L!{jZ5!{j%33!{j5!{+%!{j\4!{j132!{je32!{j;33!{jC7!{j_:p+031!y$H!tr&!y$@!sJ$!y$G!sO%!y$%N!y$+!s<%S5O!y$5O!y$,N!{H>!tw$3!twF3!twK3!tw,P!tw,!%x]$5Q!tw5Q!tw,P!zwX9!zw&7!zw64!zw`8!zw26!zwf6!zw<7!zwC;!zw_!xW$5!xWF6!xWK6!xW,R!xW,!s<$S5S!xW5S!xW,R!zN2!tN/7!tNK7!tN,T!tN,!s<$S5U!tN5U!tN,T!y}V=!y}&;!y}68!y}`<!y}2:!y}f:!y}<;!y}C?!y}U!x-/9!x-K:!x-,V!x-,!&T\$5W!x-5W!x-,VO!#4|1!t/8;!t/,X!t/,!s<$S5Y!t/5Y!t/,X!y5TA!y5&?!y56<!y5`@!y52>!y5f>!y5<?!y5CC!#44W!wg8=!wg'!wd,!s9&!wa2!sE+!&#g$!wm'!sx5!sF&!s&$2!sf6?!sfB?!sf,!xlPE!xl&C!xl6@!xl`D!xl2B!xlfB!xl<C!xlCG!xlS!wF1A!wFBB!wF,!wU$!&ZsC!vA$O8!#lC$CZS5!tt$EO1!s8%E1S5[!#~+$3Ep,1SQ4i!#}|%!s=+!%9j/!sB4B!sB>!%9t,!sB3!w8,Y!sB4!&7$'4o!y&&!wn%T!%:#+f1O2S5\!v]$hf2!s5%]Q4WO2S5^!&&F%2O2S5_g01bgS5`!t,&Jf4f3!%|n&S5a!wp+000i2J4len'!w~$Ji2K2P!s2%K!vL%F>S5b!u9,!&j<&EO2S5c!s6$!w:$O2S5d!u0$g02GNS5e!w:,!uB-Y!uB0fQ1TQ5]Q4^O2S5gQ!th1!t`%!tZ/HjS5h!wf5!z[$!s?'!w'/!s?0!%=g/3!%mF%4]O2S5i!sK&F!to,Q4]!{8'!{2,!s$3!~mPJ!~m&H!~m6E!~m`I!~m2G!~mfG!~m<H!~mCL!#^:R!#3K$!yA%!{y+H!}P9H!}P>H!}P>H!}P>H!}P>H!}P;5\Q5^Q5_Q!|t+M!|t1j!{2>Q!|a+HQ5cQ!|H&Q!|C%H!|C/5fQ5gQ!ssBh!v85!{a-H!{z;H!{z3!{o+I!{oS!vQ/I!x$9I!x$>I!x$>I!x$>I!x$>I!x$MN!x$1k!x$HI!x$5I!x$6k!x$EI!x$;I!x$;I!x$<J!x$P!#4oON!#4o%L!#4o5I!#4o_M!#4o1K!#4oeK!#4o;L!#4oBP!#4oR!z1'K!{`9L!{`>L!{`>L!{`>L!{`>L!{`MQ!{`1l!{`HL!{`5L!{`6l!{`EL!{`;L!{`;L!{`<M!{`Q!vO/M!wg>M!wg>M!wg>M!wg>M!wgMR!wg1m!wgHM!wg5M!wg6m!wgEM!wg;M!wg;M!wg<N!wgN!#4GOR!#4G%P!#4G5M!#4G_Q!#4G1O!#4GeO!#4G;P!#4GBT!#4GZO!{G>P!{G>P!{G>P!{G>P!{GMU!{G1n!{GHP!{G5P!{G6n!{GEP!{G;P!{G;P!{G<Q!{GO!vM/Q!wI>Q!wI>Q!wI>Q!wIMV!wI1o!wIHQ!wI5Q!wI6o!wIEQ!wI;Q!wI;Q!wI<R!wIL!#3hOV!#3h%T!#3h5Q!#3h_U!#3h1S!#3heS!#3h;T!#3hBX!#3hZS!{%>T!{%>T!{%>T!{%MY!{%1p!{%HT!{%5T!{%6p!{%ET!{%;T!{%;T!{%<U!{%M!vK/U!w'>U!w'>U!w'MZ!w'1q!w'HU!w'5U!w'6q!w'EU!w';U!w';U!w'<V!w'J!#3+OZ!#3+%X!#3+5U!#3+_Y!#3+1W!#3+eW!#3+;X!#3+B\!#3+ZW!zc>X!zc>X!zcM]!zc1r!zcHX!zc5X!zc6r!zcEX!zc;X!zc;X!zc<Y!zcK!vI/Y!ve>Y!veM^!ve1s!veHY!ve5Y!ve6s!veEY!ve;Y!ve;Y!ve<Z!veH!~HP^!~H&\!~H6Y!~H`]!~H2[!~Hf[!~H<\!~HC`!~H[[!zE>\!zEMa!zE1t!zEH\!zE5\!zE6t!zEE\!zE;\!zE;\!zE<]!zEI!vG/]!vGMb!vG1u!vGH]!vG5]!vG6u!vGE]!vG;]!vG;]!vG<^!vGF!}dPb!}d&`!}d6]!}d`a!}d2_!}df_!}d<`!}dCd!}d[_!z#Me!z#1v!z#H`!z#5`!z#6v!z#E`!z#;`!z#;`!z#<a!z#G!v%>f!v%1w!v%Ha!v%5a!v%6w!v%Ea!v%;a!v%;a!v%<b!v%D!}$Pf!}$&d!}$6a!}$`e!}$2c!}$fc!}$<d!}$Ch!$-yR!ya:h!ya/!y^Hd!y^5d!y^6!t2-i!t2L!vx$d!yu;d!yu;d!yu<e!yuE!uR/e!uR5e!uRAj!uRQe!uR;e!uR;e!uR<f!uRB!|GPj!|G&h!|G6e!|G`i!|G2g!|Gfg!|G<h!|GCl!#:IR!y2'g!y25h!y2Am!y2Qh!y2;h!y2;h!y2<i!y2C!u:+i!u:An!u:Qi!u:;i!u:;i!u:<j!u:@!{DPn!{D&l!{D6i!{D`m!{D2k!{Dfk!{D<l!{DB40!{DSe!t?&!xr>41!xrQl!xr;l!xr;l!xr<m!xrA!u'>2!u'Qm!u';m!u';m!u'<n!u'>!zuO42!zu%40!zu6m!zu_41!zu2o!zufo!zu;40!zuC4!#@\X!xc44!xcP40!xc:40!xc:40!xc;41!xc?!sf+1!t@;1!t@;1!t@<2!t@<!y{P6!y{&4!y{5!y=%!y{\5!y{143!y{e43!y{<4!y{C8!#5rR!u'&!wx:4!wx;4!wx<5!wx=!sd+5!s};5!s}<6!s}:!xuP!&:5%4!&:554!&:5_4!&:514!&:5e4!&:5;4!&:5B4<!xuX7!w];8!w]<9!w];!sb+9!sb<:!sb8!x?P!&6l%4!&6l54!&6l_4!&6l14!&6le4!&6l;4!&6lB4@!x?X;!wB<=!wB8g02J>!w;%!vL%f1O1Q1!uf$1Tg02JYg02KoS5xQ1;f0O2S5yO2Q1vQ5yg02L!+Cy+@f3f1O1f4f1O1!u/0I!t%&2!%/P,!sB'2i2L1m!s1$L!tS,0O1g02MoS5zQ1r!$WD${!s\-Lg02O2!xNC!&Mm@!v3$p+01LO5Q!t6$!s8$O2g02PI!t&_Q3p!'C`+3~O!'C@-8O1S5|O2S5}!'C8A3~Q5|!'C8%5|!'C8p!sv$!'C8A5}!'C8,>Q5D!v'%g02Sj!{W&!'BV&g02Tcp!'CB?5~Q46O4S60O3g02Uo!si&60O3!s8$VL!}Y>!~f%p,2HFO8Q1SQ!'\R&!&O\6!s%+yO1!s$%S6!s'$!&Oi'S63Q1a!sb@!s%2!&R$12Q1mO1S64!sx'!s$AQ63O2O3S65!u20!%8l&S66!s>/p!$K|%3S67!sV0!#=I/S6!v#1!$2N-3S69!sC1!#~e,3S6:!va1!#8Q-S6;!tr1!#i?,3S6<!s}1!#3r/S6=!&Ux$fQS6>!uB4?Q1SQ!s>'!uB3@!sC1!uB1A!sC1!uB1B!sC0!uB2C!sC0!uB0!sz1!#6301SQ5i!u]-!#:S65i!se-!#GJ;S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2S6OO2S6PO2S6Q!#<J$65Q6Q!#;qO!$oW%4!$oW54!$oW_4!$oW14!$oWe4!$oW;4!$oWB4!$oWR!vi%1SQ66Q6P!vrPI!vr&G!vr6D!vr`H!vr2F!vrfF!vr<G!vrC!+E9R!vi%1SQ67Q6O!vrPM!vr&K!vr6H!vr`L!vr2J!vrfJ!vr<K!vrC!+DvR!vi%1SQ68Q6N!vrPQ!vr&O!vr6L!vr`P!vr2N!vrfN!vr<O!vrCS!vrS!vi$1SQ69Q6M!vrPU!vr&S!vr6P!vr`T!vr2R!vrfR!vr<S!vrCW!vrS!vi$1SQ6:Q6L!vrP!'6-%4!'6-54!'6-_4!'6-14!'6-e4!'6-;4!'6-B4!'6-R!vi%1SQ6;Q6K!vrP!'6-%4!'6-54!'6-_4!'6-14!'6-e4!'6-;4!'6-B4!'6-R!vi%1SQ6<Q6J!vrP!'6-%4!'6-54!'6-_4!'6-14!'6-e4!'6-;4!'6-B4!'6-R!vi%1SQ6=Q6!%atO4!'6-%4!'6-54!'6-_4!'6-14!'6-e4!'6-;4!'6-B4!'6-R!vi%1SQ6?Q6H!vrP!'6-%4!'6-54!'6-_4!'6-14!'6-e4!'6-;4!'6-B4!'6-R!vi%1SQ6@Q6G!vrP!'6-%4!'6-54!'6-_4!'6-14!'6-e4!'6-;4!'6-B4!'6-R!vi%1SQ6AQ6F!vrO5!%ed%4!%ed54!%ed_5!%ed14!%ede4!%ed;4!%edB5!%edR!vi%1SQ6BQ6E!vrP!%`l%5!%`l55!%`l_5!%`l152!vre5!%`l;5!%`lB5!%`lR!vi%1SQ6CQ6D!vrP!%\g%5!%\g55!%\g_5!%\g15!%\ge5!%\g;5!%\gB5!%\gR!vi$g02m0!uC$!+|/$!%Dn'cO2S6RO2Q6R!s@'KQ!#e[$SO2S6TQ6Sp+01Ag00V:S6U!%JC15!%[?%S6VO1S6W!%K&%1oQ6V!s>%XQ6UQ4RO1S6Y!%KH&!t%$Z!+6$0mQ1^Q47O2S6[!+Sl+47O!+3%&48O!+Q$06\!+Sl/47!+Sl36]!+Sl/!sh0!sF$^!+7H0!tR%zO2S6_!tR-z!tR,{!tR3`!tR1z!tR5a!tR1{!tR3b!+8h;!t^&}O2S6c!t^-!+Vx+4!+Vx26d!t^1!+Vx46e!t^1!+Vx26f!+:0:p-!$-x&!+6N4^iS6gQ1CQ!+U=$2O2S6hf!#o_'O4S6i!#od+G!+Tj9cOS6j!+SmU!+Tx$!,9#%2S6kg00eeS6lQ3R!#pL%g0116S6m!sm7f4O6S6nO7Q!+UH%!+8ZC6lg00fLS6oQ1CQ!s+%3R!#qj%!|c%pO3S6q!sB&6kQ!s7%rO3S6s!tb&O8!#r2:!wr$;i2M4__x!~+%Mi2N4__p!+TS$N!wS,1SQ1Tf!+wE$6tf2O2!};'aQ1af1!t^&uQ1af2!s3&vO2S6w!xh0;!s+$M!s+$Nf0Q49p!+5e&p+04HO!+RU$!+?hki2O!+SV%!+U?$Oi2P!s7&!+U?$Pi2Q!s7&!+U?$Qi2R!s7&!vK%Ri2S!s7&!vV%Si2T!s7%3!#uh$Ti2U5cstr!s5%Ui2V4cstr!s4$VQ6WQ6XQ6YQ!#4;16[Q6\Q6]Q!#3#16_Q6`Q6aQ!}k>6cQ6dQ6eQ!|W=!|T9Q!|0D!zU@g00i7S6x!z,$!s+%p!zO'!#v=&!#u]&S6yO2O3!sE&!#88$zO3S6{Q6lQ6k!+]A&6|!{xI6s!s^$!{Q%qQ!sr%}!{LJ!{D%!{3'TQ1h!s%$cQ6yO2!tk&~f1O2S70Q1TQ6wQ1aQ6u!sA%71!{+7f0!z{,,3HKWO3S7!+Giq!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$!z+~!z+d!xJ@!yb%}!xD%73!xX$x!xd'rO3!$$,A!xS=aQ1af0!#4@$74!x=&5!s-&6!sI&74Q6uO2!s'$!xX$!xR7O2S7!#3&$!xL~!xLB!$'y`OQ3PQ6z!$'qB!#>4$6SO2!$'y&S78O:!$U<'58Q1dQ6SO4S79eQ79g02nHS7:Q1t!#C4%Q1R!sO$O1Q1pO3Q1B!&Rq$7;g02oPS7<Q3vQ1p!s+$!%mE$of0O1!#Ft+i2W1n!x?$W!+N<&!sA&2Q4OQ1?Q!t>+8!t>+9!t>&O2g02onS7=!sI/p!sL,O3O6!tG+!sv%f0O2!tO/g031!&o;%5;!+d>%!st&9!st/:O!#UQ$g03^3S7>!s}2!tu,9!tu+:!tu+O1S7?!tB,!sb&7?!+co$7@Q3u!{5'G!xE%1Cf!#BC$I!s9-Q1Cg03c>S7A!s<%f1f0O3O1i2X1y!sU$X!s[%S7B!t,$!sl,7!w^$C!w'&7CO2!tT,7CO3!&GS'!tI0QO1S7Dg03SBS7E!$4#%!s%&!$M>$!sS-!s1,3v!x;+f0O1!#Jb%I!+Sl&xO<S7FO<f0O4S7GQ7@Q!#J'4!%x3%S7HO1S7I!#J'+7H!s>%J!#5U%!sa&!wI-<!wI+=!wI+S7KO1S7L!sn-K!sn%M!#6?~!#6?2p-0!s%2!vp-!s%12<Q3Cg00ZaS7Ng00[MS7!+Kv$3U6S7P!s1&_!s-%V@!#F0&7Qg00\6S7RQ1CQ3mO2S7SO3Q!s6%1pO2S7TO3S7Ug00]]S7VO2S7W!t>%Q7W!#4+&O3!~0%!#80$gQ1C!s+&!#4<%f2Q!#Hu-6O2S7Xf3!#Hu,7YO4f!sb1!sX/8O2S7Zf5!sX/[f8!s5,f8!sV07O2S7\f4!sV/]O4O4!#@yB!#I~W!#@|'!vt&^Q6l!#J<&LO2S7_!#@h&7`Q!#J&9:O6S7a!#J&-!tow2!s%O1!s%Q62O1!s$aS7bO2S7c!#C\+!vc%4!vt$dQ6k!#>5+!ve:;O6S7e!veDg011ZS7f!w%mO!xb-!u<$g!xb+h!#@xF7gg02c`S7i!s4$_!w{'XO2S7jO3S7kO3!t2$!x;YO!wCElO2S7m!#Ge&7S7n!v%X!x-%!uv-o!ws;<O6S7pO7!{\z!wY/1!,m%$!$Ek&S7q!tc;=O6S7rO7S7s!tdZ7h!t&;>O6S7tO7S7u!uh~!uh%jO2S7v!uf+w!tb;?O6S7xO7S7y!tb~!tb%!yx$!#ED+!y\@z!y\$k!zM-{!tnC3X!u8D|!#YbM!#Zd+S7|O8!s$3!#K@Fi2Y4__x3!s4$Yi2Z4__x4!s4$Zi2[4__x5!s4$[i2\4__x6!s4$\i2]4__x7!s4$]i2^4__x8!s4$^!s+$Ni2_4__p!#Ae$_i2`4__p!t6%`i2a4__p!t6%ai2b4__p!t6%bi2c4__p!t6%c!#?JM1!'xq-f3O2S7}f8O!&5x&7bQ1af5f2O2O2f:O2Q2Y!sZ'Q!#<~$~!#N@$f7Q1Vf5!#51$80O2Q7lO2!so-f7O2f<O2S81!s<+1Qf:O2S82f>O2S83!s=,9O2S84f@O2S85!s=,;O2S86fBO2S87!s=,8O2S88Q1Tf8Q1Vf9!tT&9O!$Vd&Cf7!#H9$8:Q1TQ6~!t/%;Q8!$j>8!s+G!#]|0Y!s+$Z!s+$[!s+$\!s+$]!s+$^!#^H$!s+$_!s+$`!s+$a!s+$b!s+$cf0Q4;Q4JQ4LQ!+iv%{O2S8<Q4|Q50!$KO'p,1S!#lr'p,2sp!'}c-Up+05Q!sL$K!#G'%QO1p+03Op+03Pp+03Xp+045p+049p+04Ip+05Hp+05I!#X/%!#Qn$!#R^~!#R^3i2d5cstr!,5Z$d!s+$!#Rm%i2e4LBs!#Q[$eQ!#JO$7IQ!#Ix'7LQ!#I<~!#I<_!#I?&Q7NQ7OQ1C!#HV%3nO2S8=Q7UO3S8>Q7VO2S8?!sS&8?!#HTM7]!#H5?!{Q$@f6!#G~,9!#Gi,8Af3Q7[!#Gn]7`Q!#B|E!#?]]!#De$7d!#>6,!#Hc$8BO3S8C!#7w&8DQ7pO7S8E!tZC!#DS9!#AS<7oQ7rO7S8F!u_\7qQ7tO7S8G!#?i\7xO7S8H!sg[!#>n;@O6S8IO7S8J!vYD!#=He!#Ga@kQ!,Ez/8K!sua{Q6lQ8B!su+L!#>lH!#I8$3RQ3OO3S8M!#iD/!#>w4!#>yH!#>q$!#>i$!#>a$!#>Y$!#>Q$!#>I$i2f4__x9!s4$f!#>W$!#>O$!#>G$!#>?$!#>7$!#>/T!#>224O2S8N!#3'$O!#>5/6f!'zq$;O2S8P!#>8%88!#>-%8Q1Vf6!#<X%Q!#>-%S8R!#>1-8O2S8Sf=O2O2S8T!sf$6f?O2S8U!s3$2fAO2S8V!#=a+<O2S8WfCO2S8X!sJ$4Q1Tf9Q1Vf:!t<&Y!sv%ZQ8:!#=t%9!#=t%[!#=t%!u%$!&GK&:Q1Q!u=%!#>&[!#>0Zf!#>6R!#>'_P!#>-U+05J!#>3%I!zm$!#ik~!#ik8!#>&/!s+$!#=z~!#=zKQ!#oN53E!#vTCT!#3d'7|!~rCQ1CQ3^!{`&1O2S8]!z'/!,<^$p+057O!#sv~!#sv>!wc~!wc<!wW/!wo0!#{<~!#8A/6kO3S8^Q3Pg00h2S8_Q!#_X+^O2S8`Q1;O3S8a!#RV'!#9JF8^Q6lQ!s[+!#zlPvQ1hf0!y>%bQ1~!$&z%hf1f2O2S8c!,`H2!#u2'Q1P!y`'6O!,VA$!y`~!y`MO<Q1GQ1>Q7;O1g032H!#q?&!-?Y/!#pZ%!#qn$pO4Q1JQ7!$9q&,7AMEMCPY!$<u$p+05<p+05>!$;05;!#Dc$d!t%1!s<&eQ1pf2p+059Q1df0Q!#rB3f2O2O1S8f!#r$38f!#9w%g!#r$G7B!sX$!s?,8fO1S8h!#pC%8h!#qS'8fQ8h!#qS-7DQ7FO<f1O4S8iQ8g!#pH5<O1!uI%jO1S8kQ!#oX'8j!s>%l!#pH1f5O2S8mO1S8n!sT-!s7$oO2S8p!#Ms~!#MsD!#@b>!#Ms8|O2S8q!s:'SQ7TO3S8rO3S8s!#N%%t!sa:!ug$uQ8rO3!sP$!#NGC!#N&-4O2S8vf7!#N&,!#p40!w0$w!sG/O4S8x!#N}77\!so0!s2-S8yf3!sL'X!s@1z!sy%{!#o{v!#ok/8O2S8|!#G}'}!#Jz:9O6S8~!#P-~!#P-%gQ8B!#mb+!#q-F!#mBP7|!#RF$!tw]!#bZ+90Q!#jCH!#i#\|!#P}$91!t1D!#gJ}!$7f+92Q8I!ufE!#N]J!t,%8^!#<9'S93!#NNw!#N:Ai2g4__p!#fS$gi2h4__p!#fS$hS94!#4{P1SQ7}f7!#eV3!#NG$9!#eV1!#N[%!#N-+2!#e9$!s9%84f>!#e@-4O2S95f@O2S96!#N<%BO2S97!tE$~fDO2Q8;!#8N&hf8f9O2S98!#MNW!#MBN!#M6A!s+$g!s+$hS99!&sB%Up+05RO1Q1YO2S9:!#MZ/!#dm$7lO2S9;!#Mh5!#M_1!#MU$!sx,!#N,&!#MV&Qp+03Yp+046p+04:p+04Jp!#d^~!#d^D!s+$!#Hl6!#>T$8kQ!#=}'8nQ!#=Xm!#HlE!#=US!#<{'8t!#<]7!#:l[8~!#7=AgQ6lQ!#IU$8`Q10Q4yO1O3S9<!#tR'!#9;qa!#KJI!#~r$8|Q7jO3S9=O3S9>Q6lQ!#}d,!t3<e!t3A!so%!uZ-!#c[_pO7S9?!#:E]rO7S9@!sg[w!#;-%A!sg[x!#bnC6lQ9=!y#L!#b@P8^!#b@$9BQ3P!#P&-S9C!#:m~!#:m8!#:e$!#:QOf7Q1Tf4Q4{O2!#:@&f9!#QR&Q1Vf4!#`G$9DO2S9E!#xh+f:Q1TQ9E!sa&!#:V%8f<O2S9F!#:Y+3O!#xp$9GQ85Q1SfBQ1Tf6Q1Vf8!t%&H!se%TQ6~f8O2S9I!,^m%1hf7!#zp$QO2!-543!#:f~!#:f8!'-y'!#9f'O2S9J!#xI/7b!#9z'O2S9K!,cX%7bQ2ZO2S9L!#:kY!#:fC!#:&$!#:f~!#:f~!#:fP!#x5~!#x5,pO2S9MQ7U!#P]%S9N!sP&!s/9!#;D+!#Q#A8w!#wm-!#Pu'7\!#x+/9O!#xj,8A!#PD+Z!$A>/9P!#xN]8}!#xNG!#w<[!#ue<!#6]E7gQ!#<&$Q!#<&/S9RO7S9SQ!#wwF!#wXD!#w9D!#vWE!ut9!#99FCQ8B!$>G$!$<P'!#>?A!v+$!#|$'!uyE!#iN,!y3Q!#O'E!$G0'!#C2A_!#<v1S9!tcD!#y2,!#P,2!#<Do!$6~$!#wSu8OQ8PQ8TQ8UQ8VQ8XQ!-aZ&Q1af;!#;2$Uf8!#O`$!#<c%<Q8YO2Q9U!#;[$v!$6k%!#v~$Q1Tf;Q1Vf<!#<%%VO2O2S9W!#vJ%:Q!/'C$TQ6~!#<x$X!#Oz+;!s8%Y!#vJc!#<LT!#vP~!#vP1R!$5U/!s4%E!#OtC4!$]b$p!#vV2J!yh$!#P'~!#P'~!#P'~!$$5@!#<@38qQ8>!#<5'Z!#;{&Z!#exI7Xf:!#;w/9P!$5N?:O2!#e0/9[!sf0!#<8&8@!$W$-!#<5ap!#NG[8D!#6<Ad!#OY1!#:,Y9S!#<~;o!#9jF!#Q'O!#d'D!$MJD!#cdD!#T>IzO3!#N`/!s}C!#:<O!tiW7z!$5?/!#;0+C!#;0~!#;0$i2i5__x1!#tp$i!#;?;!~KM!$3]05!$JN%!#d6-7!#d6$Q1Tf7!#P|/!$2C$Q1h!$2F$7!#:w%\O2S9]!$Jg39O2S9^Q1TQ9]!#Q00W!#d`&86!#dV$_!#Q:+=O2S9`fB!#<?%hf6f9!#P_%Q9WQ8[!#<,%<!#<,$9X!#Q6%9Y!#Q0Y!#;zri!#<$:!#;t-!#;nS!$#A$!#;qR57!#;l,+05K!$3I~!$3IY!#Q6~!#Q6I!|-0!$-j3!#Or-vf2!#:H-af1!#:c%3O2S9b!#:2,!#K+V9BQ!$|W'8B!#xN&7O2S9cO3S9d!#I6G!sf%9dQ3O!#Kr$!#qs+7!#4KR!v81!#G8&8b!|z&hf2!up%e!#G:&Q9e!sB%8bO!$}R1!|V/f0!{01!#Y?5!%3Br!s+$!zc[!&/Z&!$-k5<!#\'$fQ!&/a+!u~$!$-<+!%BD$+02Df1fof1Q7>!st<=!st%gQ!&0a$!s3$hO2S9iQ1vQ9h!t%$!&VM+2S9jO2S9k!#6N$!sL3Q!tJ%S9lg03c\Q9iQ9k!sL37DO2S9mO2Q7AQ9iO1!$0&,v!$/}/!$yL&7AQ1v!%94$O!%9Q$!$zm&9nQ9hQ9!$00&9hO2Q9jQ9mg03dES9oQ!#:/5hQ!$z<8!s1/h!sS&!s~$g03dk!s7%g03eN!$6[$0O2O4!$za%L!s+$WS9pQ9gQ9g!t^'gO2!$1Y1BO<O6f0O4Q9l!$3Q+8o!$3B4o!$3B$9q!$3BK!$|e/8oO1S9r!tX'rO!$3B'oQ9r!$3B64O4Q9q!$3?5!'oK%S9sO!-v$&1oQ9sO1O2!$3928O2S9t!sN0!-BB$!#`n~!#`n4!x],!#6^9h!#J@19b!$zA-!s2/O4S9u!$0Dv!#EY+dO3S9v!$&61w!#n}C3P!#6{&vQ3O!$/I'S9x!#Dd,!$1495O6S9y!#DmSN!#Cw0!#3\%!-rI$S9zf1O2!}b$!~J$z!~p&S9{O2f4!#@y?Nf0!su'!#4P&!#4A$IO2S9|!#5A$9|Q2~!#C]$Up+05UO1Q9|!sX+fGO!%C-$!#7k~!#7kKi2j3Hx!$b|$jO2O2i2k2Hx!ve$k!}[&5Dp+05<Q8d!~^,e!%6@%!#6r,}Q7>Q9}!s?'QO2S9~!#65=9n!sN%Q3x!~D40O4S:0Q9~!$@W54O2O1S:1!#4;3:!-vT%:2!#4;J:!s?0:1O1S:3!#4;%:3!#4;':1Q:3!#4;63O4S:4Q:2!#4>5!'}K%S:5O1S:6!#3q+:5!s>%7!#4D27O2S:8O1S:9!sT-8!sT%:!#4J~!#4J6!%<uC!#PCU!-a3%!$^\':;!~`C2O6!~]BNS:<p-0Q9~f!+O|-NS:=!}d%!&[[&5U!$Ga0T!vw%!+,O+4!sT4!#?o2!sY&?!sY0g01e;S:@!s[%!sv-3Q!s;+!%;F,!#?d$fG!$Rt~!$RtRi2l3Hn!~d%li2m2H!%?}$mp+01efn!#uf~!#ufr!#u`8~O2S:A!s:0!-k&&2S:B!$H2$:C!#`o&:D!sn&:D!#`o=!$Fy,8yf7Q7YO4O4S:E!$F=w!%3K-!$U<%:F!|X+GQ8~O7S:H!#_AY!$2P<9R!$1b=oQ7e!#_3F!$0q\hQ7r!t-FA!#^Pd!%&iJ!wP&!%TE+!#^$u!#q~j!#]X,!$Yt$:IO2!#9`$J!$/T15Q9D!%%15!#^K%O2Q!$/<$7~f>O2!$/2$Q7~!#^O$!$/%/7!s0%!tD$Q1af7Q1c!%W#%!$/#~!$/#@!#qM12kQ4|!#\]8!#qH:!%`P&!$-HD!#7J$!#TS~!#TSMTQ4xQ2@O!$-T~!$-TR!z\&!$d0T!#4kP6n!#LJF:F!#6K%K!$@/I9y!s}A!so%!#n&/S:!$<EJq!sb1!#3VL!#38%S:M!w&1!~B$!#\w&:I!~c%N!$:f,3Q1TQ:N!#h\'S:O!~#$u!%pq2!%iO/!||%S:Pf0Q9!%Pg&2ZO2S:Q!|<0m!#L]~!#L]Rf3!#]L+2@!#]41!/tp$2S:R!#]2&Ef1Q!#IV$:6Q!#I#':9Q!#H]~!#H]7!#8<H!#A491sQ40O1S:SO2S:TQ!#@v,U!#@v&U!#@v-S:V!$7c>vf8Q7\!$7^,!#{&%Z!%Qv1!#g;+:W!#{438w!sT0!$aH,8!#W}/:XO4S:Y!#X&w}Q!%&<-!sSA8BQ3PQ7!#Wf&O7S:Z!#@bY:GQ7aO7S:[!#C3qe!#5FF7v!$N]%7d!$N]$:\!$6}%!#5QD!#ANE!%Hp+:]!$a]%S:^!vHZ!#P\B!$fO+2Q41O!%L},:_!$NY$:`!#Did!tkdmO2S:!#}Q&S:b!%4y$:c!tG}!$iR'!{;B|Q6lQ:\!{;-d!#GMM!tnW:F!}'0S:e!}-G:K!#<<+!$#B~!#HFAS:f!#73M!#Gj%5!&#1$vf2Q76!#<P$g!#Hh/!${J$:h!$dU$S:i!#=L%!$cV$hf7Q!%3k'O2Q81O2S:jQ83Q85Q87Q8ZQ9I!#bv&a!$d%%:kf:O2S:lQ1vf:Q1hQ:kf9!#=x$!#HRO!#HXT!%IgGS:m!#Ha]T!#eP'HO2!#?U'fGp+03Sp+03[p+048p+04<p+04Lp!#~#,!#?4$!%#'~!%#'L!#qP$!#e@2!#?p$3e!#Yn~!#Yn~1CQ9M!$;?&uQ7TO3!#?X'n!sP==!${:+:B!#?n$o!s^+p!#@8&!s/+n!$Q#A9a!$z8:!$;:,!$zD/3Q!$yx$!#Z^~!u`$BQ9cO3S:q!#5\'rQ!$y]F!$f,y:\O3S:s!#>C/S:t!#Lq=0!#[>k!$djD!#=7D!$Q4\:q!wP$Q!$z~-!#:^A!vE$!x$+!$A&[92!tnBk!#=1/S:uO7S:v!t<C!szA{Q6lQ9c!sz+w!su+!$0i]!&<i,8B!&<M$:xQ6z!&-P,!vo@xQ!$0^0O8S:y!#_<~!#_<n2!$=n$S:zf7!$gg5!%aD71!#_9-!$g>$!$Rw-7f8O2S:{f8O2f5!$2c&f5Q89O2Q:{!ss'!#_c&8YO2S:|!#_f':O2S:}!sy,98!$3`%aQ1af:!&2F$:~!#_w%Q1TQ:~Q98!#>X~!#>X%!#`2d!$gO-!$=n%!$gTO!$RF$!$gY~!$gYZ!$8W+!#|U+2Q2@!xn&dQ8dO2O!$h&~!$h&~!$h&,8qQ!#=m+;0!sE6!#>D%P!s+$QQ8=O3!#?&/;1!s[&!s/,0!$hKP4!$SR0!$h6<!$h]-;2!#>Z]:r!$h6G!#=wQp!#UGGgQ!#U96!$gc~!$gc~!$gc-3RQ7^!uQ%!#=$'!#P]C!#>&-!uyE!#RoD!$Rh,!#:V2!$ez~!$ezh1SQ:zf9O2Q!#Pa-!#4;&f!0gL,Q:{O!$Qv$f!,|+'8!s7$:Q1Vf;Q1X!#Pm$!$P[%8!$0\$;3Q8\!#:~,hf9f:O2S;4!#:4-;!#:4$;5!#:4,;5Q;4!#:4Y!#::T!$ey\!#sRZ!$Q-4!#:T;ep!$eo2!#9c$!#:Y~!#:YVe!#:Y9eO2O2!u;$6p+05!&k#$p+04op+04np+04mfig039FS;6!&g{&Zp,1K!#Rk$f!$R2~!$R2R!#tfT!$#AJ!#^[$!&T`X!&TC$:hQ!&T88Q7!%_,~!%_,R1TQ2Z!#z5~!#z5P!xGF!#U2?!#9x$!#c&&!%]oNTQ76Q:N!$U+0Q!&SK~!&SK?!wr::RQ1h!/K6+;7O2eO8Q7<!u:$QQ1C!'R;,hp,1Ef0O!&uJ,i2n1z!uo$n!s[%!$<6$!s\,f0!sS,!sN%p+04<!$<`'QO2g03f2p,1!-Pl%!%]U&p+053O6Q!#3='!#6z+Y!#Gr,fQ!#G_~!#G_M!#3J\!#VF;!&jPMR!#Sr0!$#EN!#?-+SQ8]!&iU%f1Q8c!#~d<f0Q9:!#Na85I!$\{~!$\{S!y3~!y3U!$U$@9bO4S;8!yF[y!#\fF!%HO%B!#xp$;9!#GU5!#[`E!#Hr&;9O3S;:!z4U!$T>8f3!z8%1Vf2!$p=$;;!#Dc&1hQ8c!$PL$;<!%Bc'3!#Es'!#DJ?!zn$J!$mA8!zx0!$-Q~!$-QQO8Q9}Q!$RK$!$-&~!$-&IQ:<Q!$MP&!'`<'!$LC/!s<,!$LD/!$L@~!$L@T!s+$l!z<$mOT!'/#O@Q1`Q26O1S;=p+05>!'//5;!'//0GQ1<g03;dS;>f1Q!14C%Q9gO1S;!'~k%!sK$Q!sF%_O!1$J$!tT$!',r6!/v=5!sR$;g03<NQ1d!$4X$;@g012>S;A!tw%;?f4O!'2k'5bQ1rf0!sT&4S;B!tV$!-<~,+05?f0!,|C'!s?+f2!,|Y,S;C!tV-I!'rW$f0O2S;DO2!s$/i2o4me!1%Z%oO2i2p5regs!s7%p!+#oP5AQ!wF%!,\&55<!wF5!vy&!1+S$f!1+S$;EO2S;F!%w7$!$T{2>O1O2O1S;G!wg4!1,3+;H!wj<C!wj;Q;@Q!wX%?Q;Gf5!wX,!wH8@!wH/!w22!w$3!vx'!vo%!vmPB!'7>%@!vm6=!'7>Zc!wo$!'7>1!~u/!$<[$!,WU@cf0O8S;IQ!'7c/!'7Z&6T!&q=$;JQ!'7tC!/$[$!$Z;+!'7t+@!'7tBD!'7tQ!w;IC!{&&!/,}55>!{&7!zj:@!zj'K!y_&!zU=E!zUEAQ;Kf7!zUBB!zUV!v1GD!v1&!0'512!x-$!~592Q;E!#6P$!v85A!v8'L!}|22!}|,!vJ31Zf4!$ls$!vP$F!vPEBQ;Lf8!vPBC!vPT!}wPF!}w&D!yb6A!}w`E!}w2C!}w3!}R2!}AGCO1O2S;M!}D8D!}DCHf!sd$N!}GO!vZA!z3%!vZ24!vZ6!yV'4!z3+;MO1S;O!yv24!yv@6!yv$!u73!ym3DQ;Of:!ymBE!ymN!uy>G!uy&!/-A15p!#?U$!uy75!}->D!}-'P!v625!v6@7!}--I!}-EEQ;Pf;O3f1!#@a-1!#@a&!vL6F!#@^73!-BZ:5{!v]0!}FO!,cU%5!,cU55E!}F`!,cU15G!}FfG!}F%Q!}F8!,cXB5L!}F%R!}FN!vT:I!zE&!'~M1!#50$f3!zE78!}@,QO1S;S!z028!z0@:!}@%R!z#AHQ;Sf>O3f4!z#/4!z#>I!z#86!z#<z!sw$!}e5!u=+9!||>H!||'T!ur29!ur@;!||-M!||EIQ;Tf?O3f5!u{/5!u{>J!u{87!u{A!/I+[5!,_g%5!,_g55I!}%`!,_g15K!}%f!'01$;U!}%8!,_jB5P!}%%V!#;IN!y+';!ya>J!ya%!y^2<!y^@>!|R%V!yUAL!}Y$UO1fBO3f8!yZ/8!yZ>M!yZ8:!#Q8/W!y]68!|X<=!uC@?!{{-Q!{{EM!ve9L!ve%fCO3f9!ua/9!ua>N!ua8;!|=A9!|;Z!,[[%5!,[[55M!|;`!,[[15O!|;f!1ja$;X!|;8!,[^B5T!|;%Y!|;W?!yD@B!{a%Y!y;AP!{a$XO1fFO3f<!x~/<!x~>Q!x~8>!{a0Z!y%6<!{_1!u%2C!{G-U!{GEQ!{G9P!{G&GO3f=!uG/=!uG>R!uG8?!{GA=!{EX!,W8%5!,W855Q!{E`!,W815S!{EfS!{E%[!{E8!,W;B5!1KSS!y#1E!y#-W!y#ET!{3$[O1fJO3f@!xj/@!xj>U!xj8B!{30\!xm6@!{10!tV-UQ1`Q:?O1fKO3fA!tV/A!tV>V!tV8C!zBAA!z@V!,RL%5!,RL55U!z@`!,RL15W!z@f!,RL;5!,RLB5!,RLR!x3/W!#3d8V!#3d%MO3fC!xH/D!xH>Y!xH8F!yx0]!xK6D!yv,!t3%E!t3>Z!t38G!yUAE!yST!,MW%5!,MW55Y!yS`!,MW15[!ySf!,MW;5!,MWB5!,MWS!wh$G!wh>]!wh8J!xu0^!wk6!%3j%!sv4^!sv8K!x`A!-w`Q5!,HQ%5!,HQ55]!x^`!,HQ15_!x^f!,HQ;5!,HQB5!,HQR!wS2`!wS8M!wSALO2g03=]S;_Q16!sh$1!#T8$!#J5%6f2O1!'[7$!s6$CQ5xf3f2O2!s/%!u%$S;!1G,%!sI,2f1!sI%2f0O!23$&6f3O1f!1l8,S;aQ;`!sB&4O1!t$$!sB&g03>;f2!tJ%f0n20010!s#$12!s-%0i2q2b!v1%qi2r2b!%a5$r!s+$WQ!uJ4;!$Ec$q!s+$!1y]$Wf0Q1;Q27Q;=!+i7&xQ1;Q;!#B;$4i2s1!#|?$s!ww&!2$?$26!2,o&;Q26O2dO3Q1<eQ;=O3Q7<Q1<Q;=!wj$!{=9ef0p+05!+?71S!x8%!+Ri$O4i2t1!$Kc$tfJQ27f0O6!sw;!//\%5!//\1R!zT$fN!|6'!#9S$c!#9S8b!#9S%YO3Q1Ag03>_!{YEc!#C$$bQ!%V#'Z!#Yi$c!{f&S;d!to$!tt%;bfZg03?mQ!s=&O2!%Vj+;!,Hc,!s9-QO3S;e!%V[J;c!s?/;cO1S;f!xK&;fO2!t#,;f!%V[6YO4S;gQ;e!%V[5d!%V[%;hO1S;iQ1!%V,&;h!s>%j!%VU+\O2S;kO1S;l!sN-!s7$mO2S;n!$-%%!$,{~!$,{294Q!&^K/6:O!&^K$!$NW/!&^=P!sj%!y'&!$y5'9p+04Ap+04^p+04bp+052p+061!&^=~!&^=Y!x]%;iQ;jQ;lQ!wat!&58Q!$W#D!$a21:AQ8s!$`t'o!sE&;o!&t5J!$`9$f4Q7\O4S;pf2Q!%90%:X!$`HD!$[~B!&--7!$<kP!$w8B7vQ!&4Wg!%8/<!$w|>!$b,B!$uQ$!&4sO!%6=E!&qYC!%5>[8IQ:u!trFw!$@cH!&]I'8BO3S;qQ!'-M0!$a-}!&]NGS;r!}3Q1GQ1Cf2!&Fq%!$td$f6!&]a0!%3I&2Q8QO2S;s!%Io,<Q1TQ;s!&3M+83Q96Q87Q1SfDQ:|O2Q:}!$Bs%98!&5%$!&2hX!%3Es!s+$gS;t!&]%06!-r@$!#9;'!&\m$!&\bF!#>s&q!#>s$u!#9J5fF!#9G~!#9Gvg03A9Q;bQ;cQ2C!s/&!#9[~!$ZM~!$ZM+!'9@%^!$ZMW8bQ8bO!$ZM/f0!x\6O!$_U~!$_UR!wz~!wzR!w}6!$R%-!w}?!#6p$;q!w}N!s+$Y!#5I,!$P/$bf2O2S;vQ;vO!&5e5f0Q!}w8O!'>=~!'>=R7O9Q2;!#KD&f0O3g03BGQ1r!#LZDd!#U5&!#4b$[!#4b$w!#LW'!#OA%1!$As$f0g03C_Q;x!s6%!&2@$EAS;y!t9E!/O&$;m!t&&f0O!''N-!sU4f!#KE$!&&B0;z!tz,]O2S;{O1S;|!#9l%;yQ2!1z-$;!%-s$vf2g03FIS;!'Cm%4x!'kK%0!tF<g!tF$<0!%H9+1hQ<0!tF,^O2S<1O1S<!#Wq%!&#@5_!vf$<3!#Oc3<3!#Oc$<4!#OcJ<3!s?/<3O1S<5!#Oc%<5!#Oc'<3Q<5!#Oc6^O4S<6Q<4!#Oc5i!#Oc%<7O1S<8!#O;+<7!s>%9!#Oc+aO2S<:O1S<;!sN-!s7$<O2S<=!#3O~!#3O8!#@pN!%]g<1sQ:SO1S<>O1S<?O2S<@!sJ0<>O2S<AQ:!%,O,<B!sv&<B!#KY+S<C!#K\?8vf9!%^,07[!%,--!%]p3!#L5&9!s648@O4S<DO4f9!%x{%!&&,`!'g8&2v!xg%E!'as0<F!#HGY!%,kFvQ7_O3S<GQ!%ArL3R!&7u+<GQ<E!%>a'!#NP[!#NM@!'AX0!+0<-!%1C~!%1C?vQ9=!%_VK:]Q7r!v<^:_!',6$<!%~UD!'A>Z:bQ8IO7S<I!#P8C!%|pN!%2rV!yu%!vu+Q90!'h{6!%1H~!%1Hf;3!#;+'!'hU$S<J!#<=/<J!$2r&Q!'hi&f=Q!'hL&8Sf>!sB$9_Q!'@m$8W!'@m$ZQ8;!#<O%9Q7lO2Q9^O!%0k~!%0kl!#=9'v!#=9$K!&[0M6?!#OJ$fJfFfGp+04>p+04Fp+04cp+04gp!&Zs%66!%0k~!%0k]vf3Q!#AC,3O2O2e!yr$kf0O1!#Ay%2O2S<LQ3`!sZ&4!sZ/4!#Aw$n!#n|&!#@%$sf0O1!#o:,2110!s3&!sF%!s+$I!#j8,w!#j84w!#AS%M!#j8Kw!#j8/wO1S<N!#AS&N!#j8+wQ<N!#AS6ZO4S<OQ<M!#AS5e!#AS&PO1S<Q!#A',P!s>%RQ6UQ;{O1S<!&dM%Q;|O2S<T!#AA~!#AAD!~k9!&:+8}O2!%wk+!#@X+!#@S'!&98D:!'|5[qQ!+Hc]7h!+%d^7w!&skG!&7Pl!'Tu%!&7P6!%W8}!y'D:JQ!&6G$9!$%F%TQ1Qf6O2S<U!'Rs&88f=!s0%<U!#aN$9\!#a/$TQ6~f6!s0%1!+n[&6!&6bU!#8ON!&l%A!%AvJ6;!&6J0!%AY$_!#7q&53p+062!#7l%!#7H$!#7l~!#7l3S<!#7]$!#7o678Q!#4c$<QQ<RQ<SQ!#3y~!#3y@!#3d&!%43S!&46J!%;X$!&46]!tv0!&3X$1hQ71!za$!&3`E!&3]$!&3R04VO5S<W!tG$!#[K~!#[KMf\O9i2u3AG!te%u!$}L-6SO4S<XeQ<Xg03GUf1fQ!s>%f=f0f9!yf0!y`%6UQ!#X4$!,'i&<2O2S<ZQ!zWM!so%<YQ<!#b>~!#b>4:MQ:PQ!we~!weU:!$640CO3S<[f1fQO3Q1CQ;yQ<[f0O2S<\!#^S+6T!#H|/!$z^$2S<]!#^+$}!sM&2Z!#C7$^!#]E%d!#]x/6T!#]`+!s`&!#]F4`!#G3$_!#]F4_!#Bq%`!#]FK_!#]F/_O1S<a!#Bq&a!#]F+_Q<a!#Bq6_O4S<bQ<`!#Bq5j!#Bq&cO1S<d!#Bq,!$1&$<e!z{,!uO%cO2S<fO1S<g!sT-!s7$hO2S<i!#]F~!#]F]!&;=,!&9hD!&8MD!&8-D!&5oD!&4nf!#}WD!&2Tf!&2#H6!%vw+S<j!#U2~!#U+m:gQ:iQ!&1&7!&0o'af8Q1c!#U-$!#T<~!#T<'!%]{{6@O1fJp!&0d/4?p+04!s0$dp+04hp!'D]%67!&0d~!&0dX!xN$!#S`$!#SV$!#7X'4!#7:$4!#7U'!#SV81!#SVB1CQ<\!s},1O2S<k!#9%%!t$$S<!/Is+!sW$!$GL+f4!$GI,S<mf9f1g03I4S<n!'#g%!#p'1!$=j$<oO2g02aTS<p!'$:%<o!#I}$<oQ9hO2O2Q!sA%!&5q$!tU$q!sv6i!sv%r!sc&rQ<qO2!$I</kf3!tq+f0!sy,3O2S<s!sy6!+0k$<tO2g03I[S<uQ1!$VA&l!$Cl8k!sY%vO1fbf4O4Q1@!vB,0!$JK'0125S<wf3!sq$f4O1g03J7S<x!t&%<vfbf4!#<L5bO2S<yO1S<z!#<O4z!#<O%{!#<OKz!#<O/zO1S<!-32&<|!#<O+zQ<|!#<O6aO4S<}Q<{!#<O5l!#<O&~O1S=0!#;y,!s7$1O2S=!'$R3eO2S=3O1S=4!sW,=!+Uq$=5!$CT~!$CTDBO!$CTd!sj$!$CT,@!$1-'Ip+04fp+04jp+05:p+069!$13~!$13XS=6Q!x`%=0Q=!&xq'?fdO2S=7O1S=!#xJ,!s7%9O2S=:!$C|~!$C|8Q;rQ!$6J3!-,6$!$6J]yO2O1S=;!x@6!$6J$!x=~!x=v<!x=0=8Q!wpt!%\Sb!%\CD!#C$E!$6V,!#DA&!2|`8!#wxV!$7a%!&Od'==Q9yO7!&}|C!%\CCvf!'AU$!#='%8cf3O2S=>f4O2Q!2{f6!#BL3N!#;/-KO2S=?Q1!#<}5!{~&=!%]I$=?!{D7!'1Z~!'1ZSO7O6!#=t/lf4!#=t,!sK$ki2v2Lo!vx$v!$]C$TQ<tQ<sO2Q<n!v4&4O2S=@Q1hQ<v!#<B'2S=A!#?`'=@Q!s4$1TQ=AQ=@!#?{35O2S=B!vw85l!st%!,@U,S=D!ss&DQ=B!#@31nf6!#@376O2S=E!t19m!s|%F!t1/G!0&5$5f7p+01af7Q7>!st,7O2S=H!st9n!sg%I!st/!3Y{%!sY%=I!%cQ$=!yf$L!'4|@=HQ=H!#?9%=HO2S=MQ=J!sm&7DO2S=NQ!'Ct^9pQ=IQ=I!t2'IO!'C?3S=O!'6=$Q=L!#B25fO2S=PO1S=Q!#B23=Q!#B2$=R!#B2J=Q!s?/=QO1S=S!tk'S!#B2'=QQ=S!#B26eO4S=TQ=R!#B2460!#B2%=UO1S=V!#<W,U!s>%W!#B/2iO2S=XO1S=Y!sT-X!sT%!#82~!#82P!'C,D9x!#V1C!$S8+9y!#S~U!#6z09!3?d$hf1f3O2f2O2f5!#6nJ!#oc$!|d'!}$%OO2S=[!|U&[!'AC/6FO1Q=!/B9+fGfKO!,]<$!#6i~!#6iKi2w4Lo'!#6R$wO2O2i2x3Lo!%d0$x!#6W&=GQ=EO2Q!#M<-oQ1`Q=IO1fef7O4Q<wf6!s>$f7O1Q!#L\$oQ=Ife!#4O%TQ=JQ=H!#5v%K!#39%\!}3-T!}-0T!s=&7AQ6t!'Pq0!sp$NQ=O!#42%=M!'Az%=]Q=\Q!|r%=VQ!|C+=YQ=!$gX~!$gXEF!#K&eF!#K&1Dp+04Ep+04M!#Ef&4np+05>p+06=!#Ek~!#EkX!s+$wQ!wm6!#5+&hO2S=^O1S=_!#5+,^!#5+$`!#K0~!#K0MF!#K0b}!#K0$a!xF6!#K0$!xC~!xC~!xC2=_Q!wyt!#j_W!$I&P<!'An&:T!&O,-!sM4@!sV-!sM/!$/E&O3S=b!$Hw7;p!$Hj+X!&Nr/=c!$Hm;5Q7Z!'#_,!$Ic%@!+9O/!$I]/!$H|a9c!$n@O!srAB!#M]/!#l'C!$GbV^Q!,K{/=d!,4W~!,4W':a!$LE&4O2S=e!$I$,p!$I$s|!$I$F!+QE'7g!&/t$=f!$I6K90!'#l$=g!vXy!,O81!'%9/Q7t!$6h\|!'$1$=h!u+~!u+'1lO1S=iO2S=j!z++k!+d_G!w=;!&jzG=fO!$Q3J!stA{!st$e!#Y,`!'Wg9AO6S=l!#vXG!$u5&9c!$S],O6!#vb2O!$Lr~!$Lr<B!+SbR!s%%GQ1Cf!$_e$Q1TQ;<f3!#[''1!+&N%7O2S=m!+g5/Q1af9f7O2O2f=!$c9'95!#Kp%4!&jj$!&k_24O2f?O2S=n!s<%9`fA!s0%<UfCO2S=o!tI'Qf>O2S=pfE!sG%!,6i,=!&:2$=q!$<^,!$<z$fIQ1vf<!#VK$f:f;!tl%!sN$!#]:3!s+Y!$NTy!s+$!+Tn&!#^P3!#CF$=[!#H\1!#HYH=aQ=[!#C?7!#yp$!#HcH!+?O~!+?OQ!s+$w!#_\3!#O/$!#_\0!{|$xf0O1i2y1sn200112y!#yp$126!s'$!sQ$!,tP$v!$Nn'!sL:!%B9%!',#&1<Q<m!#vT+U!%A}:7<Q1H!4+Q,p+05fO2!s;$!-BDQjf5g03KBS=rp+05hg03LbS=s!$n4$N4S=t!s>$O!#z|,g03OSS=u!4Nu,!s-'f0f0Q2!s2%n10112I!un$01260!+%#&!ss$!#\}&O4O2O<!uw$5Q!,|3$4OQ3vg03PiQ1pg03QES=!#cG+1S=wO2S=xO2S=y!,|]%3vf0Q1pO!&QD$WS=z!sr&=wQ=zQ3q!sK%Q=w!sL$!#4W$g03QeS={Q1!'o#%=|!#^R%!/,Q,!s^$!u#&!#^J%3v!tn%RB!#_W'!%F<$!,xP$3!t_&1!$s+%R_!'}0%!tk%!'~f&=~!tk$|Q7!&Sa$!+#@&=!#bJ0o!s:${!3g:%!s<%g03S!+%7'Q1QQ7FO<!,yh,g03TT!uL'!#6K&~Q=}!#72+!uh&>0!s<$O2Q=|Q1C!#80+!$R$2!&r<&:B!&r<%!$R':!,>vD!#C|P:;!#<Z:3O6S>1!#CT<6nQ3X!#>m0X!#<:G!$FR3!v`'!$>h$Sf!&jR&0!yE$!#8^$_!#7z3!$FY+>0Q3_f1f2!&SJ&i2z2z!#3[$zi2{2H!s2%{O4Q=yg03V^!zh&2O6!#dY$g03W=!/4|&v!,~;%gQ1h!|b0!z>$2O2i2|1!#3[$|S>2Q=x!3Nq$3WY!si&!s;'6!{~&!#ee$=up+05f!sy&g!}]/S>3O2!|J$S>4eQ>4g03X8p+05jp+05i!tR$!#3%+!sq&g!~P7S>5f_p+05eQ!-/[1!}|$!tY/!uT'i!#38/2S>6!~H'!si5Q1pf0!sE+3Z!s9%!-02%CQ>5O2S>!%LC$4O!-&&/!ug$!t~,pO3O2Q!-0?'!sD$p!sG,O3O6!~i$rf0Q>6!#aV$!vi2i!sU&j!u61!s]&2!~0+Wf0Q1pf2O6Q3rf!tJ$2Q7>!sK$!s3%1vQ1of2!~M$O2S>8!/:{7f2!sL'!-,j'!-VE%!~z+f0O4Q>8!#mD%!t~2k!t~&l!w639!#65,Q1oQ>9O1S>!+Yv$S>;!#6,?=~Q>9Q>:!tb&>:!t^14O4Q>;!#n|+=9Q!#nj3!,RS%><!#njK9!#nj/!t|$!%Sq&>=O!#nj'9Q>=!#nj6cO4Q><!$1s5!1A]%S>>O!+2n,>!1#2$6Uf6!s=-f!-Vm$!sk+!w&%o!w&%60!w&3?!sx0!&F[$!#f>~!#f>=!#5N&!$Vo2!#Z651!s6D3E!#Z,$!-QM-!$|7`!'U`0!3;r$S>@!#ZIf>@!+$B/!sr+>1!#NGI!#p{'u!$>_%QO2f3!#Im9Nf!%]T%g03[Wf}fMO2Q44Q1CfM!yE%6!+$N%!#H:$!{~,QO4O3Q1ofMO1fFfJ!&et~!&et:i2}5cstr!%6f$}i2~!s5$!%<8$~!s+$!#q'6303Lt0pB2130i313Hj!s3%1i322Hj!s2$2pB0132i331j!s1$3!#4_+>7!#4;27O1S>A!#3&%B!#4;C7Q>A!~j'A!#5s3S>CQ>BQ!$R}$<dQ<e!}x3j!#5|%k!}x3DO1S>E!}{-D!zX%F!}~'8Q=:!}~~!}~K3!+$AZ7|Q>1!{|-!,[>D!{z1SQ1uf1O2Q!,[D0!{r,!#s5&AO!#s5%!s5+p+068!%=i~!%=i?!{4<p!{,$!#?l0!#Sz$U!#@G+!#Bu$!uG$!#?}%!yz5>EQ!y>~!y>I!&u?n!'w4B!&u2$!#f%$6k!#f%$>G!#`q5!#_1?MQ6lQ!s],!&uwYf2Q1Tf0Q1Vf1!'5-,!$%\$!#M[$;;O!&v5>!#uu-!3ZU%!$Sl1!{%+!&vE~!&vE>!{%C!#G:$O;i342Lt!s;$4!#VMSif4Q!#VH$gQ=sQ1CQ=!#Gc+U!s0'>!#UL%eQ!4}z+p+05aO6!t@X!%vN-!0+V/S>HeQ>Hg03^Z!s}C!/\_6p,2HA!#I?$<o!#K{$dQ!%C/$<8Q<9!$l5,y!#CD'<zO2!$&K~!$&KD?O!$&Kd!sj$!$&K,=p!%0YF!#}-~!#}-Q!wn0<;Q!%F{s!$%uZ?!$%uY<!wa7!$%f$!w^~!w^u!#>G%TQ<r!'3=$vf0Q1hQ<rQ<_!#6z$g02b4S>IQ1SQ!$_P&;7O2!%QD,p,1S!$qp-p!/^G%2S>JO2O2S>K!$rC+!/^K&!sW,4@!sK%L!sK-B!sK4C!sK%M!sK-E!sK4H!sK%N!%S/,i!sK3!$:t$S>O!sK,!x]'!$t,/!s;'Q4oO2S>P!ui-5\!t>&W!#n?%!sx%QO2S>RO2S>SO2S>TO2S>UO2Q>IQ>KQ>U!s/$LQ>T!s/$MQ>S!s/$NQ>Rg02^iS>VQ>OQ>Q!#T0+<<!#T03<!+s2$S>W!$_$K<!$_$/<O1S>X!#HD&X!#T0'<<Q>X!#T06`O4Q>W!#T05!1u3%S>Y!#S6/Y!|d$<gQ<i!$0B~!$0BJ!vB'!s%7!%QK+!s/1!%RU4<!#32$!$0@'<A!%R<+>!,,+&>!,,+/!%vs;!$0D,;2!%R0?8wf9Q<DO4f3Q=cO4O4S>[!#D5B!%Q4[!+aKQ!%PT~!%PT$!$WZ0!-=F~!-=F+v!#~E-!,Ve$>\!$/e~!$/e4;:!$/L2!$/,F!%PyD!$,kD!%PZD!$-5\7!+x?&S>]!wVBdQ6lQ!';B7!tc9!%z#,!tnXRQ!+j;-!{kG!'<B+7!$+U~!$+UM!#5NO!%RI-1f5O2S>^!%f@/>^!%RI'1SQ8N!$+R38f6O!$+R%S>_!$+U5!+/_,!$+D&8WfAO2S>`Q!$+=$9`fEO2S>a!sC%Q1T!,Ds%O2Q9!49J%!$'s$Q1vf;Q1hf:Q!,Dh$!%SE]!$'u~!,D38!$GT'xO2O1!#E46!#QN',1K!#EB+fH!$'Z3?p!$qH&Hp!']5%4ip+059p+068!#E:%!,/8~!,/8Q!#;O&O3O3Q!%o^4!'R8%4!s>2!#Dq&4S>b!sY3!/|=-4S>c!sF4!12+-S>d!sF4!0~F-S>e!sF3!$0q+YO4S>f!u%4!#DG,4S>g!t-4!/|O-!&I8&!s$/f1O2eQ;yQ5~!s1$!}w$!$,O%OB!5C?D5O8g03`2S>h!&LuL!0R_%5!0R_55i!&Lu_!0R_15!0R_3!&LuC!$iJ,!&L`-!0RJB6!0RJMfZQ>h!vCD!/XM%5!/XM1[p+05h!vC`!/XM15!/XM,S>i!vFKt!vF4S>j!u#$!vI'1!&bY&[!&j{,!&bt1]!#LV$Zp+05!/XVEfVg033HS>k!vU;!2FZ%5!2FZ1!t/$gfV!vU^kfV!vU0!2FZ,S>lO<S>m!s}$!'@6BVO8S>n!v}Cr!zE8jfVO3S>o!v}0Z!'EA,>p!z]1`!vz&!2G05S>qO2S>rO2S>sO2S>tO2f7Q>kQ>mQ>tg03`L!#^\VQ!3ee%!vR%6fVQ>lQ<[f1f4f3f1!#`YSkf6Q>l!zU%!3Z4Df7Q>i!3Z/W5lf7Q59Q>iO1Q5:!s-&;!s-%4Q!s-$!3Qt0!sA&!3Qr8!sC&!3Qp5!s@%!#<H'!3Yv+<!%Jk$Q5yO2S>uQ!&{80f!3]'Ff9!zb0l!#5V,!v2Xof:Q5!sz1!4f>,S>v!vJ&v!vJ&v!vJ&v!vJ5v!vJ?v!vJ<vO!3]Bh60f;!uA3!/c',S>w!uA&w!uA&w!uA&w!uA5w!uA?w!uA<w!uA5Q1<Q>uQ!&x/0f!3Y{S62f=!uS26!'jk,S>x!uS&x!uS&x!uS&x!3Ww/f!3WtE!t20!$6~/yO1S>z!37/'>z!3B;/f!3W~;Q!s`%{!s`,{!s`4!38J8!s`&|!s`,|!38D/f!3Wg8!s]&}!3/L,f!3W?%>}!#8k$5?!s8-!&nX$!2pSP63f>Q>}!2qh,>zQ>{Q>|Q>}!3N25!yr'!v|/!'pJ,S>~!z2?~!z2<~!z2=!&w-/!s2%f!5\2&@!xwR!0_4-1S?0!wX+?0!x:1!3Ts;!su04!up-?1O1S?2!sx,2!sx4!y4:!s`%3!s`,3!y41!3Ty8!s]&4!y4/!3T[%?4!y4+!s8,!y4X6fAQ?4!2wv/!tF$Q?2Q?3Q?4!3TE9fB!v^H5!v^/5O1S?6!u|,6!v^1!3TQ;Q!s`%7!s`,7!v^1!3TH8!s]&8!v^/!3T&%?8!v^+!s8,!v^X7fBQ?8!v^25O1Q?6Q?7Q?8!3K{3!|o7!/lk,S?9!|o>!sC%!|o7!s@$!|o:]!|o>D!x6H7!|e1:!wQ,:!x31!3Qm;!su08!uf/;O1S?<!sx,<!xK1!3Q|8Q!s]%=!xK/!3Q^%?=!xK+!s8,!xKX:fEQ?=!xK2;!#:`$!s-$?<Q?=!3QM7fF!v#H!$D;,S?>O1S??!v#,?!v#1!3QY8Q!s]%@!v#/!3Q;%?@!v#+!s8,!v#X;fFQ?@!v#2>!v#&>O1Q??Q?@!3I~0!{O8!2K~,S?A!{O?A!{O<A!{O=^!{O>H!wWH;!{O1B!wT,B!wT1!3O'8!sr0!#tV,S?CO1S?D!wl/!3N}%?D!wl+!s8,!wlX>fIQ?D!wl2C!wl&!s-$;!s-%?D!3Nq5fJ!uHE=!uH/EO1S?F!uH/!3Nh%?F!uH+!s8,!uHX?fJQ?F!uH2!3XJ$!s-&;!s-%?F!3HE-!z98!'xD,S?G!z9?G!z9<G!z9<!$c\'N!$c\9!zL+!w3%L!w3E!'n8-!3Lw-f!3LX'!sU0!3qQ,S?HO1S?I!wM+!sX&?I!wMYBfMQ?I!wM2!3Um$!s-&;!s-%?I!3Ll3fN!t|8!4mW,S?JO1S?K!t|+!sX&?K!t|YCfNQ?K!t|2J!t|&J!t|&JO1Q?K!3Fx+!yI8!0]-,S?L!yI?L!yI<L!yIER!yID!vg$P!vg8!'iU-!,Nt&?fQ!sR8!3jm,S?MO1S?N!w%YFfQQ?N!w%2!3Po$!s-&;!s-%?N!3J{-fR!te8!4o_,S?OO1S?P!teYGfRQ?P!te2O!te&O!te&OO1Q?P!3EZ&!xf8!0^z,S?Q!xf?Q!xf<Q!xfEV!xfD?fT!vP8!'dr-1!vJYJfU!s|3!3ei,S?RO1S?S!vj2R!vj&R!vj&RO1Q?S!3IFY6KfV!tQ3!4qf,S?TO1S?U!tQ2!3J|$!s-&;!s-%?U!3$R/!x;1!0`C,S?V!x;?V!x;<V!x;EZ!x;D!v<RMfX!v<3!'`V-!3FK$Q5Bf!1kZ$!t'%!s3&Q!32`H!t'0!3av-!32s$6Nf!1'[&DfY!3,c:f[!up:!#8W%!x'-!t=/!4sL,S?W!xC&W!xC&WO1Q4Q!s-$!xH>!0aq,S?X!xH?X!xH<X!xHE^!'Bj-?Y!xK5!xQ,Bf!3Jp-f\!wS\O!wS5Qf\!wS+\!wS3!te1!#<q'!tV&]!tV\P!tV5Rf]!tV+]!y'<_!y'>!y%;!%Y|,S?Z!y%&Z!y%&Z!y%&Z!y%@!0d$,S?[!y%?[!y%<[!y%Eb!y%0\!y%=!wG&_!wG\S!wG5Uf`!wG+`!xw4\!w44!tGYT!tG5Vfa!tG+a!xh<c!xh<!xf;U!w{/]!xf&]!xf&]!xf&]!xf@!0et,S?^!xf?^!xf<^!xfEf!xf0_!~i>!w8J?!3NW&6Xf!3Gf'fd!xD4_!vh2!sN%e!wK<g!'K%;!wI9Y!v^/`!wI&`!wI&`!wI&`!wI@!0fK,S?a!wI?a!wI<a!wIEj!wI0b!#74>Df!3EY3!sW1!v+;\!uA/c!v+&c!v+&c!v+&c!v+@!3XI,S?d!v+?d!v+<d!v+=!&B}+!-/h$!&/h%!&Bt%yQ2!-0$%!vU+nf2O!%mu-!sd'<q!sd%<q!sd&S?ef7f3!%jM4p+01!'Jc$?!/;=4?!/;=%?!/;=K?!/;=/?fO1S?!-23&?!/;=+?fQ?!/;=6p+01YO4Q?!/;=56c!$MZ%?iO!$MZ,?i!$yj,!%\A&p+01]O2S?j!sQ0!0^D$!&JO~!&JO3fQ!,D3^79O!%h@&J!,D32!-Wp$!'\\$p+05ap+061p+070!,D3~!,D3Zi353HinpB0135!&g8+!zi$S?kQ3`!{=,p!%xK/!&:^H1!sF+!z;%i364_H11!t?$6i374_H!-L|$37i383_H9!s3$8i393MFw!s3$9!%:S$n2!sv%010121!tJ/i3:3_H8!sS$:!sSE;3_H7!sS$;!sSE<3_H6!sS$<!sSC!sF+0!ss;=3_H5!ss$=!sSE>3_H4!sS$>!tuE?3_H3!sS$?!sSE@3_H!${]$@!sSEA3_H!wv%A!sSEB3_H!x=%B!vLeC2_H!sr$C!sR'1!sr6212sf2OFQ>kQ>nQ>sg03af!#OfB!$438cp,2HAQ<[!'/W+f6fVf0f4Q1CQ<\f5!tY%Q<lQ>VQ1SQ!&T5'hQ2ZQ6!3;Q%S?l!$b=02O!$Kb%!$b1$!$b-5!sH+!$b-$!$b'5!sH,C!sH2E!sH4H!sH1!$HU'!sH+!%us%!$az4!tx,P!t42!$DF&!$N#/!$D\+=!$<h%!$b-%!s$,!$aE,h!#:l3<h!#:l%m!$aEK!&$B/<hO1S?n!#:l&n!#:l'<hQ?n!$aE6bO4S?oQ?m!$aH5m!#:l&pO1S?q!#:D,p!s>%r!#:r+=P!#:e'=Q!#:`~!#:`5!vF&!&7/V<j!$VjB!&SVI!,tr'r!%[|-8!'B<W!yw$:I!yp,74!yP$!s?&h!%ZZ$vf3Q1hQ:hQ6v!yq%!#E8,!'Bg1fI!#=/,!+s7~!+s7S?le!$PY9Q6R!$PX'!$PF'!$P/'!$Op'!$OY'!$OB'!$O'>=1!$O'82!$O'&!#MQ@c!&JI,8!s[$i3D4WIN'pB213D!x9$!%V4&!%4X/!|6$!$jd$!$j^~!$j^_!s%%!%r{9!%>|04Q9[!'<y-Xf;Q8@!$ij8;!%s$6!so';!-\S%;O2O4f;!%s/m!%j=1=!&Su$?s!%?tf!%o9'?sO3Q3W!s7&6k!']k$?t!t3J!#3z9=d!-6+G!$j<b:a!$j<0!%oOE!$j9P=k!veG=jQ!%rjM!uTF!%of'Q7x!$o4z!yt/3>!%s4+!%p}]=kQ=l!t|~!t|&2v!t|,!%Z`9BO6!tV\!$l}H!%s;M!'g~J!$lf$!}1+!$l7~!$l7,ii3E5__x!#O+%E!s;$!,J9p!s%$8!#CP&1hf1f;O2Q9!+GP%=m!',y&!%qi,!$l=$?!#F0'8!-Qp$hf;!%qi8;O2!+<k$!sx$pfCO2Q!$l8$1TQ1Qf?!,#@$Q!$lI,!%qO%9X!,KB$!/1Ge!$l4ZipB1!wA$!$l@Y!3O$&6@O1!$l@1!%6i+,!'@b6@!$lS%4U!3OY7!sw%O2O1p+02op+033!%2u'!&l9CK!z[$!#Xj~!#XjLDQ>kQ>oQ>rQ!&jb$;yQ>jQ5yO2O1Q7<Q1@f8!%k3$@!#Xp%0p+05mf2O!,?2&5Q!&gS/1Q=6Q=!-7m&<v!#b--!&R9$<z!#FV$S?uf1Q>IQ?e!#DX5!&Q_,!#Ca$!#b9$>!01H&=C!#bJ-=D!zt$?kQ!#Ld$?qQ?rQ=4Q=5!&7y~!&7y~!&7y%R!z8$0O2O!&7Z'!'YI/!%,A}==!#M:L8^!%,A~!%,A-!%$1'!%,AG!%+Eu:t!%'s~!%'sS!,tdD!#<Y,=lO!%%@~!%%@LB!&-oW!%%I$=>!#S,'8c!%%9-1!&-t+6!/o$%!%%,69H!%%,1!%${$!%$q%!&-%%!%$Q$Q9XfI!#;F~!#;F=!&,KK!uo%!&,N3!+~c$?vQ!-ob,1hQ?vQ!-|T&!%%=>z!%%=:!#;r&p,1K!sy$!t;'!%%>3Ap+04Bp!,_M&gp+04kp+05;p+06:!&,r~!&,rXO3O3O1i3F2HypB013FQ2PQ?uO1eO7fXf1O1f6f1!$nL%!#ug$YQ?eQ?kQ3`f0f!#:>,6T!&f]$1vQ<s!#vH-!#;,1F!#;,3sO2f0O3O1Q3`!s}$!#nE+!'%s>O2O!0_L$!#WO&>oeQ>kQ>pQ>qfJfF!#T'$!s$'i3G4HAFwpB213Gi3H4HDI!s4%Hi3I3HG3!s3$I!s+$Di3J4Hag!#X_$Ji3K4HSW!%go$Ki3L2M!sa%Li3M3Hms!s3$M!vt$si3N4HMI'!vp$Ni3O4HGR!s4%O!#ik'!#j?;P4HSW!sT%P!#kbDQ3Hag!sS$Q!sSER3Hfr!sS$R!sSES2R!#me$S!sRET3R!#rO%T!sSC!sL$M!sLG22!sL7!&1h$!sL-3!sL=i3U1!%\m$Ui3V3Hr!{i$3Vi3W3LB!wz%Wi3X2b!s2%Xi3Y3HSW!s3$Y!+T?O<!%#T%:!%-H57!%'''S?!7Bd$!${?Q;!%'-1!$]K,O<S?x!tf$!1P|0!+TEF9!%b#$!}D0S?y!%#G$:!+THB>!%''6S?!#Fj%!%-i2O2!6HS9!v0%!u:82AQ!t\1!t'>!ym$8i3Z3FP!#yW$Z!zHH:!sLH;!sLH<!sLH=!sLH>!sLH!#xeE[2FP!sR$[!sxH@!sLHA!sLHB!sLHC!u:E\2FK!sR$\!sRE]2FI!sR$]!sR'!#yV:i3^2M5!~J$^i3_3HM!#8I$_i3`3WIN!sl$`i3a4WOUT!s4$a!tN+!#7e;b3WPB!sS$b!sSEc2WW!sR$c!uOEd2H!uO%d!sREe2T!tR%e!sREf2!$&C%f!sREg2!$&B%g!sREh2!$&A%h!sREi2!$%x%i!sREj2!$%w%j!sREk2!$%v%k!sREl2!$%u%l!sREm2!$%t%m!sREn3RTC!sS$n!sS?!zP%o3Hol!sS$oi3p3Hao!s3$p!yaEq4Eout!sT$q!sTC!sL$!~H~!~HW!uv%r3HGR!sS$ri3s2MF!s2$s!tSii3t3HRD!sS$t!u$ku2H!xL%ui3v2HM!s2$v!wHH>!sLH?!x<R!sL?!x<~!x<7w3HS!}6%wi3x2H!xH%x!tyCi3y2H!#4n$y!sR'!#GV6!t3%z4Wl!#CF%zi3{3HH!#7m${i3|3HFK!s3$|i3}3HKF!s3$}i3~2A!#4w$~i402A6pB0140!tgD412A5!sR$1!sRE22A4!sR$2!sRE32A!vG$43!{'D442A2!sR$4!sRE52A1!sR$5!sRE62A!s2$46!xHD473H!#;g$47i484H!#;g%48!uaE95Hstrm!sU$!$=[D4:3H!#<>$4!$=[D4;3HH!~>$4!$=[D4<3HPV!sS$!#C?Ci4=2HW!sR$!#CECi4>2HS!sR$!$=9D4?3Hsp!sS$?!w<E@4Ap05pB214@i4A3RE!sA$4A!sg$!s+$!~gT!sL?!~g+1!~ga4B3A!ty&!x9%Bp!#4b~!#4b^4C2E!|@%Ci4D2E!{x%D!x7EE2Be!sR$E!vSCi4F2C!sR%F!s~=i4G1a!vQ$Gi4H3P1!~R%Hi4I3P!#wL$4Ii4J3P!#T$$4Ji4K2P!sL%Ki4L2P!sK%Li4M2H!yz%Mi4N3Hg!sW%Ni4O3HL!s3%Oi4P2EX!s2$Pi4Q4Hret!s4$Qi4R3HAF!s3$Ri4S3HDI!s3$Si4T3ra'!s3$!~^$26i4U1!sl%U!s7$Li4V2m!tX%Vi4W4reg!wR$4Wo").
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
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI m1 m' (copy_extra gzh X (Z.of_nat n)) /\ AF m'
    /\ agree_out [(SP - AM_STK, AM_STK); (p_pending_buf p + ds_pending X, Z.of_nat n)] m m'
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r).
Proof.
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
Proof.
  pose proof (dkf_imgsh _ _ _ _ _ _ _ HF) as H. unfold CkStmtF6a.ck_tabs_rngF, win_shad_rng.
  split; [|split; [|split]]; (eapply rng_sub; [exact H | ..]); vm_compute; intro Hc; discriminate Hc.
Qed.

(** * crc32's facts for the pending_buf slice [b, b + n) from deflate()'s frame (DGzA_7.ck_facts_pbD at an offset) *)
Lemma ck_facts_pbBD : forall m1 m X b n,
  DI m1 m X -> AF m -> 0 <= b -> 0 < n -> b + n <= ds_lit_bufsize ds * 4 ->
  1 <= p_pending_buf p + b
  /\ HIGHMEM_LO + CRC_FR6A <= SP /\ SP <= 2 ^ 47 /\ mapped m (SP - CRC_FR6A) CRC_FR6A
  /\ amem_rng (p_pending_buf p + b) n /\ (p_pending_buf p + b + n <= SP - CRC_FR6A \/ SP <= p_pending_buf p + b)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs m /\ shbase_ok s6a_segs m
  /\ stk_shz0 s6a_segs m SP CRC_FR6A
  /\ shz s6a_segs m (p_pending_buf p + b) n /\ ck_tabs_shz0 m
  /\ rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (SP - CRC_FR6A) CRC_FR6A
  /\ rng RNG (p_pending_buf p + b) n /\ win_shad_rng RNG (p_pending_buf p + b) n.
Proof.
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
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_crc32_z) : word) m s6a_rom) (mkst R ra' M s6a_rom)
    /\ DI m1 M X /\ AF M /\ agree_out [(SP - CRC_FR6A, CRC_FR6A)] m M
    /\ getr R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) b (ds_pending X - b)))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r ck_clob6a = false -> getr R r = getr regs r).
Proof.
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
  replace (zw A6A_CRC32Z) with ((waddr! AddrA.f_crc32_z) : word) in Hms by (apply bv_eq; reflexivity).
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
