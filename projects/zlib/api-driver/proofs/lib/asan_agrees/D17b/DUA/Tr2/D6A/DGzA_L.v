(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 36e54e8884dc87c784399c61e96dec70 *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): the copy loop's memcpy return
   (+0x23e8) with a header crc [l2_crc]: pending := pending_buf_size, then HCRC_UPDATE(0)'s crc32 call. On DGzA_1's
   kit, the EXTRA head (                     ), DGzA_9's spill cells and DGzA_J's loop spills. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_9.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DGzA_L () := KReplay.lz_vm "#%UwI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr23D6A8DeflStgA7SPLD144C56Stdlib6ZArith6BinInt1Z2le!sB<3sub!vt>Z!vOI1!ug25Logic2or00!tH=add!sC<6of_natC!wN<length!tE83and!w%i9DeflKit6a<region_facts!x+p9DEFL_FR6a!vH=pow!wj@1!xi>tC9!t|T2E18DSLayout8p_window!tm=mulC:!t3T8ZlibSpec6zmodel<DeflateState9ds_w_size!u5b6p_prev!slehead!u\s<ds_hash!u_g=p_pending_buf!txs>ds_lit_buf!w[istrm!slZZ!sl'zp_out!uas:cs_out_rev!t%s7ds!uo%!y^scs_avail!v-$!vta5zp_in!tpf6ZIface7arr_len!ujs8cs_input!#87p5dsh_K!szg:!sz&A6a6dka_fr!s|whiC;!s|a7!xf%A:HIGHMEM_LOC4!#89%9micromega9SatDivModCZ_div_nonneg!s,&!#8j<div!sC<>pow_pos!sk&!#=c74True!#?+=:pow!sf&K!#BS@2I!uL5:ZM!s1';!t#%!v_$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@2!sD@1I!sD?!wF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!#H}<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp24!sIE!zR=!va%!t~F7K!#N3B2!skE3!ukI5!y#<8B!w%&!sH6!|T-CZ!sT$Checker_soundK!#Lr7eq!#M43!v;-bool!#R5-!sF8!#Mt9eq!{?8!tt-=!tt0!sR6!}$&4find!#>vX6MemRel@cell_write_othe!#;2g6Segs6a8s6a_segs!|QF3!#8w24Znat5Nat2Z9i!#9`&!soF6C8!u7T7CatExec6wbytes!voY:SymEx2Expr2zwC!#R?7not!#;W;7div_mo!#Sa=modulo!sF<=mod_pos_bound!sMAneg!sM25!vl$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!{:@!#:^/!~ME!#<A%!#4q>3Pol!#;P-!#Sg53!yHF7!#4%H!#5`E5!~N85False00!ymd6szwrapC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI!#I3q=d!s3%_state!#ZKr2DI!#H9q4AF6a!#[=o5FRMSD!syp4SPLD!#b8u76!#7sgDGzA_95EXSP0!sws2!swmJ!sw$L!#8MU8PropExec4getrK!#iDC1K!#L_<1C!se@4BvWf!#_Zvgz!#]~vCds!#]3-!#^,$!#Ufuadler!t#f8GzHeader8gzh_hcrc!#3VkApiF6a:gzx_cellsA!#BU_4cell!ugtt!#=A-!#U$3opp!t@uime!s{o6gzh_os!syo=gzh_extra_len!x~r8gzx_bufA!u$o9!u$+!x;<4land!uBwstrA!y<tna!y<q;gzh_comment!#My9x00I!}WU4LibA5ExecF7mstepsF00!#9H_mkst!#Mim7s6a_rom!#4'_9!s7$_out!#R><prod!#R>>!sF$1!#8Zr;set!#9g&!uYY9!#GU$Tac6reg_in!#TQA2!#F@p9dsh_flush!u5V3D6S@DeflSlow6_1_free6wf_lbs!tuq6dsh_wf!xm<3nat!#WJ,5Lists4List2I!#6Ar;gzx_r!#<B%!#D<gKitDA@disj_zrf_of_gzxD!#>Hvapart!#>H`<!tv$franges!trr<!vy$egionsA!#`4C1!yzlPremA8nul_lenA!{p_BlkApi6!{p$3ZRF!tqq7gzx_shA!s|q:aslice_ok!uqW!#9y,3rng!#s'cShadowA3shz!#7TU!sr+5DAImg5pseg!$/mhCallee6a8!sL$wi!#3]g9!s|%F6a<win_shad_!vcg!#vh%8amem!swg9!w\%WrA3shw!#w\Bmod!#w\1!#5}l6shz_mD!sxn9shz_shz0D!#d278eq_ind_!#iL+!#fo'div9Zplus_mod!{_k4shz0!uUn7cell_m!uS97and_i!#mh:o!#p}4!s@,!#VS82ex01!t986!vf%!#bsD6C>!usgGzA_L3FXG4Walk<!#bi$32_nzL!#;FX7BitsLib2BR!#@kp2Fd!swrRZ!#ZQv!$<L%!t$r7ds!$;?$!s~vhea!#st`5cell!#U4f!$3j-ge!$5Qb;zsl_scalars!sqb9zsl!$4Ml<!#A:,a:zsl_outA!#iHh!#J+,RZmisc!s{q3CST!uyt5rod!uts3GDo!{;`6mapped!#5\`6BR!$=Z]!$B>&;d!{/d!sq':dsl_array!}fg9TreeM!s0$tree_len!toc9dsl_pendA!sob8dsl_SIZE!#FVgRtCellsA9rt!#gO\3D6S3DS68ds6!ti%!#4D`8z!uY'!#B4a6StackA8stk_!#B7f5AUB218Ck6aStmt<ck_tabs_!#C;j!#xY-r!#K'i!sz-!$Ut%s_amem!#4Ep8!#3\$_i!#J<5;ZifyClasses;rew_iff_rev!#DW2Peano2lt!siB5mkrel!$0O=6inj_l!$Z3<3fs!sC-!#[t$7ListDef3nth!s_=snd!#v/@;bv_unsigne!#C\g4DS6a@ds6a!$S</!#J>l<!t&$!#w5$D!#9N_:fields_nth!#7rfl!s1$!#6&fvals!#aR69nth_error!#A{f!#xb$!#Li65proj1!sA=!#M{,!zJ16Forall02I!w^Y!#h&$8sidecond!$1IZ!sn+c_deno!wZZ!#i`+3mkE!|q=app!t/c6NoVals!smc2F0!uadF0'K!x'i5!snY!$6N,4e!$G$$!sni3!snj:!snj1!w-j1K!$9f?5Instr;branch_!sX&!tHi3!sn`6!#=r$!u6V!y$k;!snj<!}+c=symex_read_!$sY=9mod_small!#?WA9and_morph!sOB6eq_iff!#b#8!#A'$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#B%Dapp!$EsJ5!sOK7!$#j^3rdnC!y`c2ed!$Df:?!s<26BvBase=bytes_le_to_Z!#GCg!#fQ$Sym6sh0_r!#D?g7DGzA_R06DGS_lG!#I;qapart_ij!wFZFillWinMem5!sp$!#PYY!#vI3:zr!#xf&!#AbB1!#@r_9scs!#@sh=!t^%_of_rev!#jK73and!t~[!t7,7pins_okI!#6{h!$Nud2vv!uJc8vb_go!#CIe8f!soj7rg!so$I!#=9f!#HV`7flat_ok!sk`6sok_ok!#PWhGzA_L:sh_top_leS!#6xJ>Riscv!sE+8store!uP\!ws,>!#>>$!su'I!#Ve8!$qd5!#VB3e!#<-A7!#Wt%!$][<to_na!#3Tc8!z=&!{-W!$'$,6acc_in!ska<rng_acc_litZ!uOY7!uO%F7accs!x_\!sl'8run_accs!#Gf_3cfg01!~>`5aview0!#PDc;entry!$\b$!v9a<!{p$F!$lf%!uR_9sym!$^D%!vCa6s!uT$00K!slg!tZa!uK-!#7:`3run!%A`=N00!#am@5bv_eq!#8e`regs!#8ed_reg!#;tdchang!#sjZ!sn-sr_pi!#q1Z!}L'sr_id!v5ainv!vyc4s_pc!sh`9mem!#Es^!v-+_log!#M4RZ_to_le_!$s8]!#gN%>!s7$!%9q%fl!$1ev>DI_s!$Mp'!$8<n<AF_!$v4$_ZD!$vy]D!%IN$_!vum:in!$G}n!uf'frame_keep3!vfo>!s~$144!t%$D!xsw;spill!t-&!#Z07eq_tra!#3ea6s!$1I]!#5A+:!$Tm$_sub".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*               speed (            , statements unchanged): E1.SymEx2F.symexF word for word, but each of its six assert
   branches is left OPEN (idtac) and closed afterwards by one sentence per branch (sxF_* below = the branch tactics word
   for word), last goal first: `symexF_open .. . 6: sxF_acc. 5: sxF_sok. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.`
   (the open-assert split of                      ; no engine change). In this text the acc, sok and sc branches are
   split further, one goal per sentence (sxF_acc_g / sxF_sok_g below; see the proof). *)
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac sxF_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sxF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sxF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_acc := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (         's DGzA speed editions, proof only) *)
(*               (2) (proof only): ShadowSym.sh_rd with each fact tried only when the read address mentions that fact's
   base (round b4o: sh_rd's wrong-fact tries, one whole-context lia each, cost 1.6-2.4 s per read); sh_rd stays the
   fallback *)
Local Ltac sh_rd_pick :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ =>
                  lazymatch x with context [P] => idtac end; apply (sh0_rd segs m P len x H); lia
              end
            | match goal with
              | H : StackA.stk_shz0 segs m ?sp' ?STK |- _ =>
                  lazymatch x with context [sp'] => idtac end; apply (stk0_rd segs m sp' STK x H); lia
              end ]
  end.
Local Ltac symex_read_hook ::= first [ sh_rd_pick | sh_rd ].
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
   exit, the shared Z_OK return, the epilogue, and the three callees. zlib 1.4 (                  ): NAME's body
   +0x1620, the final copy from the loop's exits +0x14d8, the pending test after the first trip's flush +0x145c, the
   first trip's flush +0x1330, the loop's flush +0x2484, its pending test +0x259c, the re-entry +0x22d8, the loop
   head +0x2350, the copy's return +0x23c4, the crc's return +0x2444, the shared +0x147c, the epilogue +0x29d0 *)
Definition dgCC : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate + 0x1620)); (addr! (AddrA.f_deflate + 0x14d8)); (addr! (AddrA.f_deflate + 0x145c));
       (addr! (AddrA.f_deflate + 0x1330)); (addr! (AddrA.f_deflate + 0x2484)); (addr! (AddrA.f_deflate + 0x259c));
       (addr! (AddrA.f_deflate + 0x22d8)); (addr! (AddrA.f_deflate + 0x2350)); (addr! (AddrA.f_deflate + 0x147c));
       (addr! (AddrA.f_deflate + 0x29d0)); (addr! (AddrA.f_deflate + 0x23c4)); (addr! (AddrA.f_deflate + 0x2444));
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
Local Ltac run_genC_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCC in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
(*               (2) (proof only): the catch-all after the sc sentences for any goal left (none in round b4t): by the
   goal's shape a cheap closer first (a spill read: the read automation; a shadow-address bound: the arithmetic facts
   with the division equations; a range disjunction: the arithmetic facts), side_fastB (the old tail) as every fallback *)
Local Ltac is_arithZd T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZd A; is_arithZd B
  | ?A \/ ?B => is_arithZd A; is_arithZd B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith_d :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZd T then fail else clear H
         end.
Local Ltac tail_fast :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- exists _ : list byte, _ => first [ solve [ symex_read_auto ] | solve [ sh_rd ] | side_fastB ]
  | |- context [_ / 2 ^ 3] =>
      first [ solve [ keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia ]
            | solve [ keep_arith_d; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia ] | side_fastB ]
  | |- _ <= _ \/ _ <= _ => first [ solve [ keep_arith; lia ] | solve [ keep_arith_d; lia ] | side_fastB ]
  | |- _ => side_fastB
  end.
Local Ltac tail_shadow := keep_arith_d; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia.
(* the open split's acc and sok branches, one goal per sentence: sxF_acc / sxF_sok after their Forall / conjunction
   split, word for word *)
Local Ltac sxF_acc_g := cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sxF_sok_g :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.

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
  ltac2:(KReplay.run1z (kr_t_DGzA_L ()) [] "#$3;p%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1g002;Q10Q11Q!sG'9O1pB1000g002]S1:g003;S1;Q19!sX$3[S1<p,1pp,2spf2O3g0050S1=g005LS1>!s?$g005iS1?!te26GS1@!s4$!s+%!tq&AO1S1BO1!s$,S1CO2S1Df2O!s^$lS1EQ!t2$7FS1Ff3g007cS1Gg008CS1HQ19f2O2O1O2S1IQ1FQ1DQ1?Q!ui%JO2O2Q1Eg008cS1KQ1=!sI-!tn%!tN$S1L!si%Mf3O2!sM$I!sP4!s%+@!u8+N!s,%O!u4'PO2!tA%!t95!wE$Q!t4%R!t4D@Q14!v71SO2S1T!t-%!v;$9>p,3ROMp,3memp,1S!wf&zpp,2dsp,5flushp,2ra!wd$p,1Kg00:YS1Up,2HHO<!tx$KQ1=p,1K!sK$!tg$!x;'<0S1V!tk'!uj&W!s6$@!s%1!sB&X!t|'YO1S1ZO2S1[O2O2S1\!t8+g00<MS1]p,!uJ%^!vI%p,1S!u}7!s+/@Q1A!t-%_!v;/!s$&2S1`Q!t>%!t;%g00<kS1aQ1]g00=GS1bp,1pO1!wC&FQ!s7'g00>OS1cQ1Wg00>l!v_$!sy%dO2!s{0!s`$]g00@FS1e!sv3!s7&Q!s]=ALS1f!s]3!s7&Q!tP'BR!tP+!sn;CoS1g!sn'S1h!sq'g!sq+g00E<!sn&!vx$4!sv%S1i!sy9F[S1j!sy,k!sy'!s:&!wd4X!wC1l!s|9GaS1m!zU$!uh/!s8'!s3$GQ1HQ1:g00Hgg00JBS1n!uw'1O2!wf$KZQ!s;1!v60!t:&M7S1o!t:-a!t,$!s8'g00N<!t6%ON!st:!s$1S1p!t/&\Q1p!t8'C!|7&S1qQ1!|i%!sd$S1rO2S1sf0!sV%g00Pg!}[WQ!}V1=Q1]Q1U!v[&Up,1KO!~b%R;!t,^AO<!v@$!sw&g00SQ!suc!~?&TgQ!#8`%!t{'!#3[&Q1VQ!#3I+_O1S1tO1S1uO2S1v!uM&V:S1w!z6-!sY/!#3p%xO2S1yO2S1zQ!zh&]Q!s7%{!x}+VkS1|!sn-yO2O2!#;/$!s+%S1}Q1w!|C-!sg$~Q1hQ!sm'Q1|!sF1!sh220g00WHS21!ts$ZO2S2!z8%]Q1WO2S23!so'ZO!s?+[!sl34!sK'!sY$5g00X0S26g00XLS27!t&%f1O3pB0000i202HapB0120S28Q25Q26!si'!t'/!sF$9Q!tl&xO2S2:Q!ta,x!ta,y!ta3;!s|&!tL&x!tL,!tF'<!tF'{!t>1=!t>'uO2!t;-u!t;,v!t;1!t81u!t83!uU1v!uU1!x/$>Q1l!y8$3O1O2S2>!x9%2?!s[&2>O2!xA0!sH&!uj3@Q1w!#:$$!se$AQ1^!s]/!sA+!s^3B!tT'i!tT/C!sm&D!tT'C!tT3C!st8E!st'`!st/F!st&G!st'F!st3F!st8H!uJ%G!se&I!sW%p,1G!sf1!sJ+!sg3J!t]'F!sI%!#8U$L!#68$!tp/K!t1&L!tp'K!tp3K!t/8MQ1:!#7>$Y0S2Ng00YPS2Og00Z<S2Pg00ZhS2Q!sI%[QS2R!s1%\:S2SQ!s%$g00\YS2T!~|$2UO1S2VO2Q!s[$Q!sV$!sN$T!u%$!s6&TO2O3S2WO3g00]8S2XO2g00]dS2YQ2OO1O3Q1;!s0$g00^DS2Z!tF%^bS2[Q1:f2O2S2\f1g00_@S2]Q1:O1O4g00_^S2^!s5$g00`<S2_g00``S2`!s;'aKS2ag00ajS2bQ2bg00bJS2cg00bjS2dQ!sQ&Q2aQ!sG$Q!sB$cNS2e!sB:d2S2f!tq%d]S2g!vu$!#F>4!s%A@!s%R!sh5Q!#>V+S2h!#>c,!s$ZS2i!w_$e@S2jg00egS2k!u]%fJS2l!u]$3O2S2mQ!s4&2!zR+nO3!wW$fmS2oO7Q!v[9Q!vV$Q2mQ!t0$gMS2p!s7$!vb%WO2S2qQ11Q1tO1O3O4Q2oO7O7g00h0S2rQ2bO1Q2_!t&9!tA>g00hRS2s!t;$s!tA-CO2S2t!s4'PO2S2uO3!s6'?Q2hO1S2vO2O3Q2jQ2n!tb&Q!t[+d!t[TQ2t!sr$m!sr&S2w!vNCg00i5S2xQ!vN&!vC%YO1O3S2y!sn+zO7O8O8g00i\!sv,cO2S2{g00j>f0f2g00k0g00kJS2|g00kjS2}!xh$lJQ!s8$ldf0f2O2Q2}O3dg00mP!v,$]f!w[$S2~i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5!t$$:!#B`%2iQ1>f0f!#DZ%=f0Q!#@=$Q1!#FO$FQ1C!wn$Q2vO2f!#Eo,C!s3%af!#E:$S30!#5V0pB1124!s+$5f0!#NG'f?p,3HKWO4i267__arith!u+$6i276__sat1!s6$7i28!s6%2!s6$8i29!s6%3!s6$9i2:!s6%4!s6$:i2;!s6%5!s6$;i2<!s6%6!s6$<i2=!s6%7!s6$=i2>!s6%8!s6$>i2?!s6%9!s6$?i2@7!t^%0!s7$@i2A!s7&!tp%Ai2B!s7&!tq%Bi2C!s7&!tr%Ci2D!s7&!ts%DQ1sei2E3HHI!s7$Ei2F3HFK!s3$Fi2G3HKF!s3$Gi2H2_H!w|$Hi2I3Hsp!s3$If1f0O2n20110!s#$12!s/&i2J1H!sd$JQ1sg00mog00o=f6Q1TQ!#9L&!s%'V!#4;,31!#M'3OO1O2f5f4f3Q1zQ1}Q1~Q20Q22Q24Q28Q29Q2:Q2;Q2<Q2=Q2?Q2@Q2AQ2BQ2DQ2EQ2GQ2HQ2IQ2JQ2LQ2Mp-0!|^$!#:#$!#9}&Q!#9m$1O2S32Q!#9W%!#3};!~_:wg010QS33!sE7f3O6S34!#3N-!~_@!#4=$]O2S35Q2j!#4r&k!~|%Q2tO3S36!sN'SO2S37O3S38!#6A&8Q2{Q2~!wQ$!yC%!y8%3!}I'K4__p!}W%K!v4&!|g+0O2f!#Pc&]!w]$>f1Q1CO2!t:&9!#DZ/!|s%Kf0Q1r!|r%=O!z=%!{_%!{U%!{K%!{A%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!xna1!#LW&7O1S3:O2S3;!#Gg+3:!#Gg+VQ1W!s7$S3<!#B,13=!#Gu/3:!#I/33>!#Gx/!sh0!sF$?!zIF!z?\34Q2z!ywL!yf$38!#;?+15O1S3@!#;?'!#9n'8O3S3A!ynJ!yf2f1Q1af0!#VQ'=Q1FQ39Q3@O2!v>3!y\-q!#7P%!y\s!s+$C!s+$D!#9W&TQ1GQ31O!~[$B!tc$e!#3tq1:Q2NQ2OQ2P!#G`0UO2Q2WO3Q2XO2S3C!x{'O3S3D!#4K+Z!sS$!#G+$f!s6+\f2!s;'O4O4!#4eZ!#@FE!#D&$AO2S3E!#AE&!#5=94O6!zA/!#C?T!#5:%3EQ2t!zH&m!#Ba3!sf?!#6-%!s['O8!zqH5!zw1!#5b,1!#?\&=Q1>f2Q1C!#5s-f2!#?[<!#5l3Bf=f?O!#>[$!{:lg0115Q!#ky$4O2S3FO1S3!#R'&1GQ!s7%HO2S3I!{?`3;Q3=Q3>Q!#4v3!s%%!vX'!{T'3C!s/,3DO3!#O]+!{%'!{?02!#<t%3O2S3JO4f1!{E,!#5iZ!zc95O6S3K!zEB!{[%NO2S3LQ2xQ!#HD'!{FDg011ZS3M!{bV!#=|$mQ2nO3S3N!#>823L!#>8%O!#7^&JO2S3P!#MP'Q!tD;!v>P6O6S3Q!|uB!tk-3OQ2u!#N|,!t=R7O6S3R!t=P37!t=-!wY1!slE!#:k,!~zIi2L4__x!s:%L!#30$i2M4__p!#LB$Mi2N4__p!sH%N!{x61Kf3Q30O2Q1E!#9p$f1f2O2S3S!#B>%3!#QR$3TQ!#v^'Q1Kf5Q1=Q!sK%3TQ!#u`,f6!s@1SO!#j}'!t/&2!|Y%UQ!#@Y2!#4S3L!#4Y$!s+$M!s+$Nf0!sl$RfE!sv&M!s0%!#=1$!#mr&9fDO2O1fEf@fAO!#4v$6i2O8!#K9%!#5B$Oi2P!s8'!#5N$Pi2Q!s8'!#5Z$Qi2R!s8'!sn%Ri2S!s8'!#5r$Si2T!s8&5!#M$$Ti2U!s8'!x,%Ui2V!s8'!x9%Vi2W!s8'!#?6$Wi2X!s8'!#M+$Xi2Y!s8'!u&%Yi2Z!s8'!u&%Zi2[!s8'!u&%[i2\!s8'!u&%\i2]4cstr!s4$]Q3GQ!#6sa!#6gA!#L62!#>Y&1Q3J!#65D!#4R]n!#5x&!#mR%2O3S3V!}[-6Q!#4F]!#7CA!t72!#4'HQ!szG!#MW'S3W!#3`1!u9:3RQ!sQ$!#?LL!#3H%!#3@$!#38<E!~>,1>f0!~}&X!~}13!~c-X!~}04!s@1!~}0E!#3C%UQ39O2!#HT5!~uCFQ1TQ3@O2fC!~}&R!s0+M!s0%!#3#&BO2O1fC!#IH&!|H%!|`%O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$]!vK'Bf5!#5T'5Q3HO2Q!$'b$eO=Q!$07,g012>f6g013@f5O1f4O3O3ei2^2H!#JC$^i2_3Ha!#R~$_i2`3Ha!#OM$`i2a4H14!x@%ai2b2bs!s2$bi2c1!#sC$ci2d1m!s1$do").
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
Local Abbreviation EXSPL := (DGzA_J.EXSPL S p sp).

(* a nonzero loaded int stays nonzero once sign-extended (the beqz on lw) *)
Lemma szwrap32_nzL : forall x, 0 <= x < 2 ^ 32 -> x <> 0 -> szwrap 32 x mod 2 ^ 64 <> 0.
Proof. ltac2:(KReplay.run1z (kr_t_DGzA_L ()) [] "##^ap%1p%2p'2g002]S10g008cS11g0050S12g00<MS13f0O!s2$kS14f0g00<0S15g005iS16g0011S17g001VS18O1O1S19Q16Q17!s%1!sB&:O1S1;!s2%<O1S1=O2S1>O2O2g014DS1?g00lJS1@Q10f1Q13O3O1g014]S1Ag005LS1Bg015>S1Cg007FS1Df2Q15Q!tH$g006GS1EQ!s%,!tJ&F!s,%GO1S1HO2S1IO2S1JQ1>O2Q1IO!sj,!u$$!tm$KO1S1LO2S1MO2Q1?Q!tf$Q1M!tg$S1NO1!s9'BQ1CQ1Df3!sr&!s|'S1OQ1Dg00>OS1PQ1Mg00VkS1QQ1OQ1MO2O2!s`$!s3'O3pB1000g015^S1R!s@'Q14Q13!s1$S1SQ11Q12!s7$C!tJ,4!tJ4T!sW&U!sg&U!t4&!t2+6ES1VQ!sN&!sI$!uR$2!t/$!s4%!t/-5!t/4W!t/&XO2!t_$X!sd$!t//lS1YQ!sN&Q1N!vN'Q!s|,6!s|4Z!sT&3!v+-7RS1[Q!sA+!so+!tm-7!so4\!sT&\!so'!tG$!s<'!sd18!sd2!sK,AQ1Df9!sE/!xx+>!xx&]!xx,Df:!tL&^Q1DQ1P!sL$QQ1^!sc$O!x^%!s3'!tg,R!s;'!xY'>O2S1_!xY1Df;!t'&`!sG&a!sW&a!sw&!su'VQ!sI&!sD$>!xD0>!sr&<!sr&b!sr&cO!x4%c!x40Q1YQ!sI&Q1]!x/-Df=!sg&d!sD&!ww+Q1[Q!s<+]!wr-Df>!sZ&e!sD&e!wb0!s<'!sT'?!w=/0g00V:S1fg00F[S1gp,1pO1!}p-!~N,hO2S1i!uG&3Q!sR'!s7,iO2S1j!s4'Q!sH+!s@$!ur'!th'fg00CoS1k!sJ-!sa'k!t$,!su/k!su<g00WHS1l!u'$h!x_,9O2S1m!si'!s?-i!t]32!sV,ng00X0S1og00XLS1p!s|%f1O3pB0000i202HapB0120Q1nQ1oQ1j!su+!s;$!tX%=O2Q!tM,!s4$_!tE1!sc%!t0%=!t0,!t&12!z{'!t21f!|x$D!w,-!#8u1FO1!s$+2!sD$8O1O2S1q!w40q!w-3q!ww9p,1S!s_-p,1S!s`1!sG+!sa4!tx'!x0+Pg00E<p,2ds!u/&:O1!~%%!tu,r!tu0r!tu3r!t:?!tZ%!v/2E!s+1E!s2'!{G&s!vN-1!vZ;t!tc0t!tc3t!tc8!x}%H!x}0H!zL,I!sV3!y,/H!y,AI!y,3!t:%L!t:0!s4$S!t2=L!t2AM!z94p,1G!xz1G!xz4G!wfBG!wf4s!w;;u!w;0u!w;3u!t88!s%0g00Y!s'$PS1vg0188S1wg00ZhS1x!sF$18dS1y!s1%9M!s-&n!tQ+zg00[QS1{!ss%\:S1|Q!s%-g00\YS1}!u7'S1~O1S20O2S21O3Q!t4$Q!t/$Q1zQ!sn$Q1~O2S22!sE,!s<%|Q!sn$2S23!sX4}O2S24O3!s$%Q1w!sa320!v\%!s<$21!s/'2Q2!sZ&g00Z<!s='3Q24!s9$]8O2O2O2g00]dQ1vO1!s=$3;!s2$g00^DS25!sZ$!s+,g00^bS26Q10f4O2f5g00_@S27Q10O1O4f5Q!sC%2O2O4f1!sb/!s@&5O2f5Q!sX53O2O4O4g00_^!sB$g00`<S28g00``S29!s;'aKS2:g00ajS2;Q2;g00bJS2<Q28Q!sL&Q2:Q!sB$Q2<g01:LS2=!sB90cNS2>!sB:d2S2?!ul%gMS2@!s1%d]S2A!wB$9O2S2Bg000SS2CQ1<O1O3S2Dg01;0S2EQ!sN&3O2S2F!uR$fmS2GO7O6g00h0S2HQ2;O1Q!tQ9Q!tL'hRS2I!s1%fJS2J!s|$7!#=B+O2S2KQ!to$Q2BQ2CQ1G!tZ%LO3Q2EQ!sd&1;WS2M!sL$DQ!sm&E!#71&3!s8'FO2S2NO3O4Q!tz$8Q!tu+!w$8!s=<!w:8!ub@!u:1K!u:%O!u8$F!t]'6Q!vTJeg!sr$NQ!u|0Q!uw&O!ue';!ur/8O2S2P!urO!u[WK!uH<!{%:0bj!t5VFg00e@Q2K!t7&!tdCg00i5Q2D!tf'7!tf,!u\WP!u\2O8!s$%g00i\!s_,<O2g00j>f0f2g00k0g00kJS2Qg00kjS2RO2Q1@Q!s6$ldf0f2O2Q2RO3dg00mP!w}$3f1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8!tO$!s%/]g01<:S2!#<n%!#I1&J!#L:'f5O2f3!#L$-NQ!sT3B!#QB'!s[%M!s[$!#L]/@Q10f3Q13O3!se-!#LZ%f4O2Q14f4!#MI'!sU$4!sU1!s+>124!s+$5!s+$6!s+$7!s+$8f0fBfIfAfQfHfGfNfOfPO9i297__arith!v}$9i2:6__sat9!s6$:i2;7!s6$10!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&5!s7$@i2A!s7&6!s7$Ai2B!s7&7!s7$Bi2C!s7&8!s7$Ci2D!s7&!tx%Di2E!s7%2!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J2r!sv%Ji2K2q!s2%Ki2L2H!tX%Li2M2H!tu%Mi2N2H!u:%Ni2O2H!uW%Oi2P2H!sz%Pi2Q1r!s1$Qi2R1q!s1$Ri2S2H!tU%Si2T2H!tr%Ti2U2H!u7%Ui2V2H!tP%Vi2W1H!s1$W!#TG,Cg01<WQ1=!}#$!#VM'O1ei2X2Hn!{d$Xi2Y2Hx!s2$Yi2Z1!s1%Zo").
Qed.

(** * The loop's memcpy return (+0x23e8), with a header crc: pending := pending_buf_size, then HCRC_UPDATE(0)'s
    crc32(adler, pending_buf, pending) (ra := +0x2464). zlib 1.4 (                  , a14.dis +0x23c4 .. +0x2440):
    the return is +0x23c4; &s->pending_buf_size comes from SP + 72, s3 := &strm->adler (SP + 48); the shadows of
    &strm->adler and &s->pending_buf from SP + 24 / 56, &s->pending_buf from SP + 64; the call is crc32_z
    (ra := +0x2444) *)
Lemma l2_crc : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  EXSP0 m -> EXSP2 m -> EXSPL m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  getr regs 19 = zw (S + 56) -> getr regs 25 = zw (S + 40) ->
  ds_gzhead Y = G -> 0 < ds_pending_buf_size Y < 2 ^ 31 -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 -> gzh_hcrc gzh <> 0 ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x23c4)) : word) m s6a_rom)
      (mkst R ((waddr! AddrA.f_crc32_z) : word) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1' /\ DI m1' M (set_pending Y (ds_pending_buf_size Y))
    /\ AF M /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M) /\ SPLD144 p sp M
    /\ EXSP0 M /\ EXSP2 M /\ EXSPL M
    /\ getr R 1 = ((waddr! (AddrA.f_deflate + 0x2444)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
    /\ getr R 11 = zw (p_pending_buf p) /\ getr R 12 = zw (ds_pending_buf_size Y)
    /\ getr R 19 = zw (p_strm p + 96)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 19]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_L ()) [] "#Dvxp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3p'4p'5p'6g01=_g000SS10g006GS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g002;S1?Q!sv&8!sd%@O1S1ApB1!t9$BQ1Bg01>KQ1>g01?kS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00:YS1Df3f2f1O<g01A<S1E!sY>Q1Df3O8g008cS1Fg01BPS1G!sF$f4f2O3Q!s<$CcS1H!sn,5flush!sL&O5g01E5S1I!sG%!s;%3O2O2g003[S1J!tL&spf5O3g01FJS1K!sT,6!s;$G[S1L!tz-spf7O4g01HlS1M!s?18O4g00lJS1N!vw$1J=S1Of;g01K>S1PQ!x%$5iS1Q!wo/Rg01KaS1Sg01L=S1TQ15Q1RO2dO3O2g013@S1Ug005LS1V!t9$Q!sh&!s%+1!s+$!y5$W!s|%XO1!s$%S1YO2S1ZO1S1[O3Q!tk$Q1Of<Q!ta$!sr'1Q!yI%\O1S1]O1S1^Q1SQ!t]&^!t]&Q1U!tK4!s%D1!s%O!v4&_O1S1`O1S1aO1S1b!uE'!s$/S1c!s=7!sE,d!s,%eO1S1f!ur/=!ur4!vZ$gO1S1hO1S1i!ur-i!ur,g007FS1jg00VkS1kQ1jp,1S!v1-WO1S1lO1S1mO1S1nO2S1og00<0S1pQ1R!sQ$!u],qO2S1rO2S1sQ1eO2S1tO1S1u!t{/>!t{-1Q!wg%vO1S1w!ts-w!wg/!tc32Q1_!v2'xO1S1yO2S1zO1S1{!t8/?!t81!x++!t{&|O1S1}O1S1~O1S20!tM,20!tM/oO1S21!t#$g002]S22g01L`S23f=O1p,1G!}z&0<kS24g00<MS25g01N:S26f>O1O2Q24Q!s2%Q!vX,aO1S27O2S28O2O2!sk%50S29Q!sf$O^S2:g00JBS2;f?!u-$2<!ss&<!so-;O1S2=O2S2>!~s%14DS2?Q1NQ!t|$Q7S2@p,3gzhO1Q25O3O1p,3HGXg01RL!#5N'Gp,1Ep,1Np,1C!sV&6Q1F!t?$5!ua$2S2A!s8$9!w`%G!w`'mO1S2BO1S2CO2S2DQ2>O2S2EQ1F!tV+5>S2F!s[+8O1S2!sx$H!tb$S2I!#5b$SfS2Jg00o=S2K!tk,g00\:S2LQ!s%'g00\YS2M!v7%NO1S2OO1S2PQ2Fg01ThS2Q!ul+!vL,:O1S2RO2S2SO2S2TO5S2U!tu$FQ29g01V=Q2!tk$VQ!sg,O2S2W!v#$!sz,28O2S2XO2S2Y!sd$JQ!u#'!v<'2GO2Q!u&-Q2PO1S2ZO1S2[O1S2\O1S2]g01VZS2^!t<+5S2_!tb+Q25Q!sB-2S2`!tX$!s9+!w3&aO2S2b!tX:1QQ!~&$2cO2Q!vB'WoS2d!sl,!v/$eO5S2f!sl>2Q!|G$2gO1S2hO2Q2]p,1EO5S2i!u&/!s;$2S2jQ24p,1E!tt&kO2S2l!vN;R!tl$g01YBS2m!v-/n!v-1m!v-/o!v-$m!u@2pO2S2q!u@;n!u0'NO5S2r!u02NO2S2s!u0%N!u0&tO2S2u!sv;y!sv'CO5S2v!sv2!{|$w!sv%C!sv&xO2S2y!w0A!#4c$!zM$zO1S2{O1S2|O1S2}O2S2~!x9%Q!~>/SO2S30O5S31!tS-V!sJ-O2S3!#3M$@!{3133O2S34!}>%Z\g01\4!sH'p,1Eg01]J!w//1QQ1c!sw%5!u6%O4S36!sg%]hS37g01_@S38!sm-N!sP&3S39Q!sH$`US3:!sH-C!sH,;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3MO2S3Ng01amS3OQ1>Q1>Q3OQ1BQ1B!s/,!uA$bGS3P!wj%RNGg01cOS3Qp,2fxfIQ1PQ1<!#:B01!s/FvO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3X!#>I53YQ1SO3S3ZfGg01dPS3[O5Q!t]'2!t]4!#?y-!tW21!s5-]O1S3\O1S3]!tD5!tN/^!tN&_f1Q3[O5S3`O!yJ&ecS3ag00Y0S3bg01fjS3cQ22Q22O2S3dg01gJS3e!s9%Q1ZQ1DO4g00]dS3fQ3dO1S3gO3S3hfHf0O3!{$$!#HoJQ1Df0f1g01gjS3ifFQ26fFO1O2O<!so$!#HyB1O8S3j!|D&!#Hu&1fE!tV&!#Hp91O5Q!#Hk-1O!|U$kO2!s\$!#Hl,1O3S3l!s<$K!sV0S3m!s<$!#Hn11O4S3!#5O$M!s@6o!s@$!#A$&2!#A$,3O1!wk&pO2!z^C1Q!y~9q!si&rO3S3s!t:<W!t:+tO2S3uQ1UQ2:Q2;!wA$1O1!v\&!sb7g!sb+v!#Ek&CoS3wp,1p!tS%xO3S3y!sg<}!sg+zO2S3{!tK$!xc%!tF<w!sX&|!#E9&g00F[S3}!tD%!vG,2gO1S3~!tW$40O2S4!s0$2O3S43Q16Q15O1S44!#DK$kJS45g01iFS46f0Q3bQ44Q3p!s/'t!s/'v!s/'z!s/&!#F$/|O1S47!uM&!sP'|Q3fQ44O1O3S48O3!s$'S49O2g01jMS4:O3S4;!uf,4f1O2S4<Q1OfKf1O2O3!#Rc$i201rpB1120O2!s$=i213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2f0Q2AQ3NQ1FQ2EQ3MQ!#6M?Q!#6H,!#4d'MQ3ZfKQ!#4x$!#3U$Q3aQ3hfL!~e[Q3ifJQ26fJ!~`,!~;6IO3Q!}b'!}R%!}B%!}-%!|r%!{d/!{G/J!{G/!zd/!zG+J!sF,43Q44Q!wh+!w_%O!w_/!wZE!wS'!wN'!wI/!w@$1FQ2IQ3L!wIVQQ3ZfO!wI7P!wI_NQ26fN!wI@M!wI^N!wIDN!wIBS!wIm!w@$1FQ2UQ3K!wIVUQ3ZfS!wI7T!wI_RQ26fR!wI@Q!wI^R!wIDR!wIBW!wIm!w@$1FQ2YQ3J!wIVYQ3ZfW!wI7X!wI_VQ26fV!wI@U!wI^V!wIDV!wIB[!wIm!w@$1FQ2_Q3I!wIV]Q3Zf[!wI7\!wI_ZQ26fZ!wI@Y!wI^Z!wIDZ!wIB_!wIm!w@$1FQ2bQ3H!wIVaQ3Zf_!wI7`!wI_^Q26f^!wI@]!wI^^!wID^!wIBc!wIm!w@$1FQ2fQ3G!wIVeQ3Zfc!wI7d!wI_bQ26fb!wI@a!wI^b!wIDb!wIBg!wIm!w@$1FQ2iQ3F!wIViQ3Zfg!wI7h!wI_fQ26ff!wI@e!wI^f!wIDf!wIBk!wIm!w@$1FQ2lQ3E!wIVmQ3Zfk!wI7l!wI_jQ26fj!wI@i!wI^j!wIDj!wIBo!wIm!w@$1FQ2nQ3D!wIVqQ3Zfo!wI7p!wI_nQ26fn!wI@m!wI^n!wIDn!wIBs!wIm!w@$1FQ2qQ3C!wIVuQ3Zfs!wI7t!wI_rQ26fr!wI@q!wI^r!wIDr!wIBw!wIm!w@$1FQ2rQ3B!wIVyQ3Zfw!wI7x!wI_vQ26fv!wI@u!wI^v!wIDv!wIB{!wIm!w@$1FQ2uQ3A!wIV}Q3Zf{!wI7|!wI_zQ26fz!wI@y!wI^z!wIDz!wIAp+01@!wLm!wC$1FQ2vQ3@!wLUp+01BQ3Z!td$!wR6p+01A!wU_~Q26f~!wU@}!wU^~!wUD~!wUED!wUm!wL$1FQ2yQ3?!wUYF!wU&D!wU:E!wU^p+01CQ26!s-$!w[?!y-$!w^]!t-'!wa@!sK,!wd@H!wdm!w[$1FQ31Q3>!wdYJ!wd&H!wd:I!wdbG!v7&G!wdCF!wdaG!wdGG!wdEL!wdl!w[%1FQ34Q3=!wdYN!wd&L!wd:M!wdbK!v7&K!wdCJ!wdaK!wdGK!wdEP!wdm!w[$1FQ36Q3<!wdYR!wd&P!wd:Q!wdbO!v7&O!wdCN!wdaO!wdGO!wdET!wdm!w[$1FQ39Q3;!wdYV!wd&T!wd:U!wdbS!v7&S!wdCR!wdaS!wdGS!wdEX!wdm9Q3;g009>!vWC!$,^'ra!vd/p,2HH!vQ%1FQ29p,1K!sF$O2S4=!s7$2sp!$@d,bO1S4>O2S4?O2S4@O2S4A!se+!$9z$SO2S4B!$CB'!$G|12!$2~01Q1gO1S4CO1S4D!w$&!s$+S4EO2S4FQ!t=%GO2S4H!t='4Q25g00=GS4Ip!$+7$2S4J!tG%Q!s:'g00>OS4KQ1Rg00>lS4L!v2$!sT%MO2S4N!t,&OO2S4P!uD/g00@FS4Q!t,,R!t,'!s:&Q!si%S!si&TO2S4U!si2ALS4V!si,W!si'!s:&Q!tk'BRS4X!tk-YO2S4Z!t$&[O2S4\!t$/Q!$-~'2S4]!s{&!s:'Q4Kg00E<S4^!sx&!wM$7O1S4_O2S4`O2S4a!t'&bO2S4c!t'1}!t',d!t''!$-y1x!wj%eO2S4f!sq&gO2S4h!ux2GaS4i!zN$!sw%j!uy'!s;'!$0+$7cS4kg008CS4lQ22g00HgQ2;!v2'!sb$mO1S4ng00KZ!sA3oO2S4p!tW&qO2S4r!tT/M7S4s!tT-tQ24!tT$!s;'g00N<S4u!tI%ON!t-3vO2S4w!t-&xO2S4yO2S4zO2S4{O2S4|O2S4}O2S4~O2S50O2S51!#3w$4AQ51!#6?X[!#6?%Y!#6?9Z!#6?aX!#4j%X!#6?BW!#6?`X!#6?FX!#6?D]!#6?k!w[%1FQ4HQ50!wdY_!wd&]!wd:^!wdb\!v7&\!wdC[!wda\!wdG\!wdEa!wdm!w[$1FQ4PQ4~!wdYc!wd&a!wd:b!wdb`!v7&`!wdC_!wda`!wdG`!wdEe!wdm!w[$1FQ4UQ4}!wdYg!wd&e!wd:f!wdbd!v7&d!wdCc!wdad!wdGd!wdEi!wdm!w[$1FQ4\Q4|!wdYk!wd&i!wd:j!wdbh!v7&h!wdCg!wdah!wdGh!wdEm!wdm!w[$1FQ4cQ4{!wdYo!wd&m!wd:n!wdbl!v7&l!wdCk!wdal!wdGl!wdD21!wdm!w[$1FQ4hQ4z!wdX23!wd%21!wd922!wda20!v7%20!wdCo!wd`!t-$!wdC!sK&!wd@5!wdm!w[$1FQ4rQ4y!wdY7!wd&5!wd:6!wdb4!v7&4!wdB23!wda4!wdG4!wdE9!wdmrQ4yg00Pgp!#W9c!#Q?$1DO2S52Q29!sD$1KO2S53O2g00R;!t3^AO<Q24!sz+g01jm!u&j!sO'O2S54Q29!s6'Q1Q!${}$55O2S56!u;$SQ!u;b!tD$g00TgQ!%${%!vD'7O2S58!#Ze51Q4CO1S59O1S5:O2S5;O2S5<!u}$lE!tF$g01mT!v/a!{>%29!$ab'!#W3'O2S5=Q24!s8,!tl-!td$>O2S5?O2S5@O2!$x#$niS5Ag01oHS5BQ3dQ!$f_&f1Q4kf0O1O4g01o_S5CO3S5Dg021:!}k>p,1L!$oo%f2O2S5EQ4kf1!$zU%Ag022V!seB!$zn9!w\%2Q22Q!ty3f0O4Q5CO3g0240S5Fg025!ttCO7S5GQ5Ef1!}\'i241w!}a$4i251o!s1$5S5!$D;$!$}+%!$uf$5O3O1S5IQ5FQ5!t|$Q35!sn'!$~N$3;S5JQ22O1!~y$?Q!s4&O1S5KQ!$pe+g026VS5L!sF'f0O2S5MO3S5N!t,+NQ1jQ4kg0278f1O1!#[w%3!xe%O!u8,61l!u,$6Q1FQ!tN-5KQ!$q^+Q!t,%P!t,+CQ!sj,!se&5Ig006lS5QQ!#bU&E!tB,Q57O2!{l'!$x}$O2!sf%!#4~$S5R!t+%!x{'4O2Q4kf3O1O3f0Q5HQ5Rf1f7Q4kf6O1f5O3i272_HpB0127i282AG!s2$8!xO$2n20110!s#$12!s/&i291HpB2129O:i2:3Hin!sZ$:!s+$4!s+$5!yI$AQ5DQ!y0$8O!xq&S!u4'!y9-O6S5SQ!zt+!v304!y#%!{0$Sg029[!}|'3RNG!zu:7!x|$2;1S5T!sU3Q2CO4S5U!wr$I!#eU$Q35O2Q!sR4!yv$4!t[+!y|%!xO+5N!sX5NQ5O!sX-!y%25P!sX5C!sX55Ig02<JS5V!tX-2!{P+!xZ'W!#>rX!$-L%2!$-L92A!#>ra?!#=E%?!#>rB>!#>r`?!#>rF?!#>rD!$-[l!yj$g02=LS5Xg02>X!vY+!z4'Y!sH%?`!s@13S5Z!y?$V!zf13S5[g02A6!s=4\O2S5]O2S5^Q!xx[!$/o%2!$/o92!$/oa2!$/o%2!$/oB2!$/o`2!$/oF2!$/oD2!$/oi!sf%f0Q5YQ5^!xE$ZQ5]!wm\!$/x%2!$/x92!$/xa2!$/x%2!$/xB2!$/x`2!$/xF2!$/xD2L!wms!wd$1FQ5[Q5\!wm\!$0%%2!$0%92!$0%a2!$0%%2!$0%B2!$0%`2!$0%F2!$0%D2P!wms!wd'1Fg02BQS5_!%7`$jQ2CQ2GO2S5`O2S5aQ!#L-%C!#HZ&nO2O2Q3O!#FH%!s/+!uQ%22Q2Ff1Q2=O2Q25!wk&!s>'0!s>129f!%E\$!#J1&2Df0O2g02Cb!y,%memf1Q1Vf0f1O2S5bO4!uZ'i2;3RHI!uQ$;O2i2<3RLO!s5$<O2O2S5c!sy%Q!#L6$df6Q5aQ5cg0115Q4mO1S5e!#P^%4nO2S5fg00V:S5gQ1oQ1rO2S5h!#Q#&oO2S5i!s4'!sB$j!s4's!vx'!s+%S5kQ5g!#{_,!sT$lQ4dQ!sZ,k!sF3m!sk3ng02E0S5o!%C>/SO2!si&!%Cg-!s9'SO2S5p!s4'T!sy1!tc$w!tC0qQ4]!tc1!sF/!t`3rg00WHS5sQ1RQ4>O2S5t!#Cz%1RO2S5u!vm'>!%Ia%5Q4?!sl3v!t<'!sY$wg00X0S5xg00XLS5y!t&%!#LB$!#GH$=2Ha!xF$=S5zQ5wQ5x!t6'!t'/!sF${Q!tl%1qO2S5|Q!ta+1q!ta+!uq%}!td1~!t#&!tO%1q!tO,!tI&60!sH'j!tA061!tA&5:O2S62!tA,5:!tA+5;!u|263!t>05:!t>54!ua0!sh0!sF$5!tF&2RO2S66!tF,!%E_$4!y#+67!tI18!tI02R!tI59!sH'p!tA1:Q5gQ1VQ4f!#N{,6;!vp%6<!tN&6;O2!yk0!sH+=!u|3>Q5gp,1S!sF&?Q4B!s`/!sA-@!sa3AQ5o!%Dj36B!uz'!%D_,Q!{x+30O2S6C!so1D!uK'a!uK/E!tF&!#\`&6E!uK3E!|276G!st'F!st/H!st&I!st'H!st3!sH'J!sw3K!yu'>O2S6L!yu-!s7$M!yx'!|v36N!yx1>!xU5O!yx1!|[36P!yx'7O2S6Q!yx-7!yx,8!tF3R!yu17!tF5S!tF0!sh0!sF$T!tF'=O2S6U!tF-!s7$V!tI'!uw$W!tL1X!tL1=!tL5Y!tL1!sk$Z!tO1[Q5op!%Rb&S6\!sR%!#:I$S6]!sa'!s4$^!s4'HO2S6_!t\1`!{F%G!xK&aQ6]!{F2!sA'b!ve3c!y_&2D!y_/d!sU&!#:W&6d!y_3!sH'f!sw3g!|?$d!#9A7d!|<72e!si1p-0p-0Q22Q3fg00YPS6hO1Q5JQ6hO1g00^bS6iQ22f!ty$jg00_^S6kQ22!sE$`<S6lg00``S6m!s;'aKS6ng00ajS6oQ6og00bJS6pg011ZS6qQ!sQ&Q6nQ!sG$Q6pg00bjS6r!sB910QS6s!sB7f3O6S6tg00cNS6u!t%:d2S6v!$7T$hRS6w!s1%fJS6xQ22Q13O2S6yQ!s?'d]S6zQ22Q2CO2S6{Q!s4&!y3$|O3S6}O3S6~g00e@S70!sF&1eO2S71O4g00fmS72O7O7Q!uJ9Q!uE:4O6S73Q!u@9Q!u;$Q6~Q70g00gMS74!s7$!tM%RO2S75Q10Q59O1O3S76O4Q!tU%O7g00h0S77Q6oO1!t/Bw!s+$yQ6{O3S78Q70Q!sr+S79O8g00i\!sh,pO2S7:g00j>f0f2g00k0S7;Q45g00kjS7<O2S7=Q1N!s9%ldf0f2O2Q7<O3dg00mP!w#$5f1O3O4S7>i2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!~o$Ai2B4__p!s4%Bi2C4__p!#GX$C!{X,5QQ1Ff1Q29Q1jf0Q5`O2S7?!x5$O2Q1Ff!|Z$7?Q5;!#Ev$!sQ&1!y-%7@!#=X2A!s+$B!s+$Cf0Q!#j0%2!s%O1!s%R!sk8;O1S7A!#Ko%1O1S7BO1S7C!s8,!s$YS7D!#IS%6]p,1GfNO4i2D7__arith!wR$Di2E8__sat145!s8$Ei2F!s8'6!s8$Fi2G!s8'7!s8$Gi2H!s8'8!s8$Hi2I!s8'9!s8$Ii2J!s8&50!s8$Ji2K!s8'1!s8$Ki2L!s8'2!s8$Li2M!s8'3!s8$Mi2N!s8'4!s8$Ni2O!s8'!u&%Oi2P!s8'!u&%Pi2Q!s8'!u&%Qi2R!s8'!u&%Ri2S!s8'!u&%Si2T!s8&6!u&%Ti2U!s8'!u&%Ui2V!s8'!u&%Vi2W!s8'!u&%Wi2X!s8'!u&%Xi2Y!s8'!u&%Yi2Z!s8'!u&%Zi2[!s8'!u&%[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8&7!u&%^i2_!s8'!u&%_i2`4cstr!s4$`!|j$7i2a3WG!%Na$a!#j?<Q5dg02Eap!#s{Up,2HAp+02Np+02Mp+02L!#a,%p+02JQ5eQ5fQ5hQ5kQ5lQ5nQ5qQ5rQ5tQ5vQ5zQ5{Q5|Q5~Q60Q61Q62Q63Q64Q65Q66Q68Q69Q6:Q6<Q6>Q6?Q6AQ6FQ6GQ6IQ6KQ6LQ6NQ6OQ6PQ6QQ6RQ6SQ6TQ6UQ6XQ6YQ6[Q6\Q6`Q6aQ6cQ6eQ6g!#<O$Q!#<J-Q6jQ!#<6%Q6l!#738!#7J?!#:1$5O2S7Eg00i5S7FQ6y!#7L'GQ!#8:G7EQ70!s^/HO8Q7:Q7>!xH$!s+%?!s+$@!#6\$S7I!tI$4Q25f0O2S7J!#?D$f1O2S7K!#5g-S7Lf0p,1Gp+02QO!{D%Di2b7!yd$2!ze%bi2c!s7&!zd%ci2d!s7&!zc%di2e!s7&!zb%ei2f!s7%3!za%fi2g!s7&!z`%gi2h!s7&!tE%hi2i!s7&!|b%ii2j!s7&!|a%ji2k!s7&!|`%ki2l!s7&!tx%li2m!s7&!tx%mi2n!s7&!tx%ni2o!s7&!tx%oi2p!s7%4!tx%pi2q!s7&!tx%qi2r!s7&!tx%ri2s!s7&!tx%si2t!s7&!tx%ti2u!s7&!tx%ui2v!s7&!tx%vi2w!s7&!tx%wi2x!s7&!tx%xi2y!s7&!tx%y!s+$`!|Q~!|Q_!|N2g00_@S7M!{>&!|X'!{QCFQ6{!{Q&!{L;!#KQ&CO2f!wx%DS7N!s/$b!s+$c!s+$d!s+$e!s+$!#@5$g!s+$!#;L$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#@_$q!s+$!#6L$s!s+$!#@h$u!s+$v!s+$w!s+$x!s+$!wr&S7Of0f;OEQ5XQ2K!#5j$!#p]&g02G3!s<&N!s<&g02HHS7!#BM$FQ1jQ2HQ2F!#aY'7QO!#Fg$Q22!#`s$f0!%{V$7Ri2z1z!~b$zQ!sh&5!sM+!st%f0Q!sh-5O3!sU';!#4\+SQ2Hp+020O6!tH$D!sT$g02Hf!ts&Q2GO3O6!zG~!zG_7IQ!#5+-R!#5+&!s+$!y8~!y8YQ7Of0O8g02IES7T!x}2!y;$JR!#k7Ip+02Pp+02O!sj$Q!%x>$30p+02LfDQ2}Q2Pg02KeS7U!#k;&!sV+MO3S7VQ1!%nx;!sP$!%n{0!s9%3O!#H|$N!$00-Q25Q4_O4!s7-}Q4k!&$a$7WO4S7XO3S7Y!sa7GQ2GO4Q!sH%Z!sH7c!t'%!sH%[!sH7h!sj/\!sH7R!sj/]!sH61n!sj/^!sH7y!sH/_!t47}!t4/`g01<:S7aO2S7bO2S7cO2S7dO2S7eO2S7fO2S7gO2S7hO2S7iQ!wYDP!wY5P!wY$7U!#6%&6!s;%1O2S7jQ!$@e'P!%}_%Q7iQ!s>/Q!s>+U!#W>&!#pl&R!#K,$kO2S7lQ24Q7kQ2>!si&!s7$!sQ+SO1!&,B%!sn$WQ2XQ7i!s/'UQ2`Q2a!s8$!s/%UQ2jQ2k!s8$!s/%UQ2oQ2p!s8$!s/%UQ2sQ2t!s8$!s/%UQ2wQ2x!s8$!s/%UQ32Q33Q7i!s/'UQ4=Q4@Q7i!s/'UQ4BQ4G!s8$!s/%UQ4JQ4O!s8$!s/%UQ4RQ4T!s8$!s/%UQ4WQ4[!s8$!s/%UQ4]Q4b!s8$!s/%UQ4dQ4g!s8$!s/%UQ4jQ4q!s8$!s/%UQ4tQ4!u&$!s/&UQ52Q5!u&$!s/&UQ54Q56!s8$!s/%UQ58Q5<!s8$!s/%UQ5=Q5!uN$!s/&U!y?>3=O5S7m!yB23=O!tE$!s?5>O3g02LBS7nQ7YQ7hQ7nQ7ZQ7g!s/$[Q7f!s/$\Q7e!s/$]Q7d!s/$^Q7c!s/$_Q7bg02L\Q7`Q7aQ7;Q3dQ7XO2!%tB+!s$%i2{3H47pB012{i2|3H46!s3$|f\O5i2}3H45!s7$}i2~3H4!$6e$~fqO5i303H43pB0130i313H42!s3$1fpO5i323H41!s7$2i333H40!s3$3foO5i343H39!s7$4i353H38!s3$5!sD%63H3!td$36i373H3!td$37fnO5i383H3!td$38i393H3!td$39fmO5i3:3H3!td%:i3;3H3!td%;!t$%<3H3!td%<i3=3H3!td%=!uH%>3H2!td%>i3?3H2!td%?fsO5i3@3H2!td%@i3A3H2!td%AfuO5i3B3H2!td%Bi3C3H!$:1$3CfwO5i3D3H2!td%Di3E3H2!td%EfyO5i3F3H2!td%Fi3G3H2!td%Gf{O5i3H3H1!td%Hi3I3H1!td%Ip+01GO5i3J3H1!tg%Ji3K3H1!tg%Kp+01MO5i3L3H1!tj%Li3M3H1!tj%Mp+01SO5i3N3H1!tm%Ni3O3H1!tm%Op+01YO5i3P3H1!tp%Pi3Q3H1!tp%Qp+01_O5i3R2H!tr%Ri3S2H!tq%Sp+01iO5i3T2H!tp%Ti3U2H!to%U!$Si$5i3V2H!tn%Vi3W2H!tm%Wp+02BO5i3X2H!tl%Xi3Y2H!tk%Yp+02AO5i3Z2H!tj%ZpB0129p+02JO5!$Dk%7XQ5CO3eO3!#Re~!#Re~!#Re6!#R$Q!#cB'!#S#$}O2S7oO3S7p!#d;&!#R>Cq!su$!#R4%!#a$%!sn$rO2S7s!#R?0t!#D9+S!#D9~!#D9e!y'~!y'%!xk/!y7;!#Xj~!#Xj%!#i$%4!s2$5Q1<O3S7u!#X0'vQ!#i|M7p!y`&4_O2S7wO3S7x!t,$u!yfJ!zE$!#h2%!#g_$y!#tQ$7z!s>%Q7r!t+$!s<$!ys/!yp,O!yp~!ypg!u>%2~Q7W!u>&efxOC!&D8%+02O!#JK'O5g015^S7{!#~%0!z\U!zP/!zh/!#Vu~Q!#VpU!zG,0Q1:!#qP$|!#W'B67!#V{&!s+$!xa~!xaY!$7U$6CQ24Q30Q2SO2O2S7}g02M6S7~!#Kd%!#VA&30O3S80i3[1vpB013[S81Q30!#Up%30O2O4!$90%81!$9D'8!%/1X2X!$>k%V!$>k9W!$>ka!$=>&U!$>kBT!$>k`U!#q0%!$>k?U!sI,!$>k:Z!$NCk22Q80!#[E%3!s5$!~B+W!~B%f0O!#Gp$zf6f1f0O6!sI,V!sI&1O5!sj0!$d@&f0O2S82Q24f!yj%S83O2S84!sw+2f1!&Zd%!sV$2O2S85Q24f2!zB&!z1&3!#]L$8!$Ft$g02MPS87Q22f!}D%Ri3\4hc!#GZ%\!za$f3O6!#]d%3!#^4$g014]S88!$3\389!$^{'Q2S!t:&:!$],$22!sU/1jQ4KQ2SQ1k!sl5;O!{b&!wa&S8<Q!#5o2O2S8=Q67Q7!$:>%S8>g016ES8?!sP5!#cE$!t`$!vu%!s4$30!#z\$!uM%!$4P'S8Ag016lS8B!sp5CQ8:!uE&8;!$Xn,S8Dg017RS8E!s[5F!s[,30!$6q-!sc+G!st$!xg'!#7k/!#7;,!#X&%2Q3bQ6hg0188S8Hg00ZhS8I!$ff$8dS8J!s1%9M!s-&n!$/}&8Kg00[QS8L!so$PO2S8MO3S8NQ!sf$Q!sa$Q8KQ!sH&OO2S8OO3S8P!s9'LQ2M!ss%QO3O3Q8H!sb'!sF%ZO2S8R!s:'MQ!sM%g00Z<S8S!s>'Q!sU'MO2S8TO3S8Ug00]8S8VO2S8W!zt$!u^$!t0-!tu+PQ8T!tL2!tA/O!sB%!sk&!#:K$!s9$!$1:,DS8XQ22Q!$1@$!|A$Yf1!s5&!|n$ZO4S8[!#BSC!s=8g01:LS8\!#C-U|g01;0S8]Q7E!#B+&6!#B|IyQ8]!$1$&1;WS8^!sy%Q!$1J%1!xx+_O3!s;'2!s;+`O3!#CF,!t@'!#ECU8`Q!u6/!srDr!t1Tg02Ml!uS$!#?/-aO1O3S8aO2!#wg/!vTD7FQ8a!#G2&8b!u$/!w6E!u]+S8cO8O8!#FzBi3]4__x!#6c$]i3^4__x!#R?$!wu$!s%%8:Q7a!~~%!#7d%!#65+f3O!zq$!#3G&!sG&!#mt$S8d!#8Y&Vf2O2!#8V%!&n?$86!$:H/!$0u13]!s+$^f0f6f!$DK-f;f<p+01LO!#vG$Di3_6!#u}$pB213_i3`!s6%5!s6$`i3a!s6%!sV$3ai3b!s6%7!s6$!#C@$0i3c1q!s7$c!s+$X!s+$Y!s+$Zi3d2H0!s2$!#Cc$9i3e2E!s8%eO!#UI$eQ2?Q86O1S8eeQ8eg02NOf4f1f0O3!#:+,Fg01<WS8fQ2Rf4!#H]%!$r<%!#==$!#A'Np+02[p+02Zp+02YO<!$Uv$P0S8gQ2K!$4O6!%S~11!$4F0~!$2o/8h!s,%iO!$3128j!t&:1Q!sT7k!tX=!s/$8h!sZ3!s^%lg02Q1!uz>O6S8m!vH1Q4`!v5,O;!v0%RBS8n!vvQ\!sl$g02SSS8o!st%1g02TmS8p!s5,VES8q!s5&!#DF%ZO1O?Q!$Y>'4L!sE'!%Vt+!$Y],4X!sE+X!sE-!sB%^!sB+!$|c'3!#D4$!#HIXa!#HI%_!#HI9`!#HIa^!#Ft%^!#HIB]!#HI`!&B\C!sK,!#HI?!&Bbl!}#%8jQ8kQ8lQ!zT:]p+02\!zT$Q!zOS_!w#%!zJ%]O1Q!zE%!s0$q!s0'!v=%]!z@7]!z@A]!z@>]!z@8!u:V!u{$_!u:&^!u:+^!u:+^!u:+^!u:7^!u:A^!u:>^!u:5!|RYe!|R&c!|R:d!|Rbb!z}&b!|RCa!|Rab!|RGb!|RE!&Gkl!ydSb!u|$!yd&`!yd+`!yd+`!yd+`!yd7a!ydAa!yd>a!yd5f1!u7Tdp!y^$!u7%b!u7+b!u7+b!u7+b!u7&g02W]S8r!#Tb%d!%iZ'!%6^'!#M0%Q4uQ22!t&&cO1O2g02X`S8s!s=2O7Q1FQ!sx/!%iM&1RQ2N!sn'p!sW+Q!si&p!si>V!si7q!si4q!si1g02Z2S8t!sn+!$k:&!va&1S!v+&cO!#Vg$g02[=S8u!sW'!sN$!sJ-4!sJ%\FS8v!sG83!sG%]bS8w!x&Qe!tp%!sq,<g02_7S8x!sU$!w$,!vG,!uf,!s]-5!|'/!#4@Xj!#4@%h!#4@9i!#4@ag!~k&g!#4@Bf!#4@`g!#4@Fg!#4@Dl!#4@l!{9'f!|vIe!{C/!s8,!|-2g!|q?f!|q4f!si9!|q=f!|q4!si/!|l'g!|l<f!|l&Q!|g+g!|F/f!|g&Q!|b%!sB4!wb$!|]S!zg$g!sl-<Q!|X1f!|X+f!|X+f!|X+f!|X4!vL/h!w7?g!w74g!w76h!w7?g!w74g!w76h!w7<g!w74h!vs/g!w71!sB4!w7X!~8$h!sl-!w73g!w7+g!w7+g!w7+g!w71!#4gXn!#4g%l!#4g9m!#4gak!#3:%k!#4gBj!#4g`k!#4gFk!#4gC30!#4gtj!{a?i!{a4i!{a6k!{a?j!{a4j!{a6k!{a<j!{a4k!{E/j!{a1!sB4!{aXl!ta%!sl,!{a3j!{a+j!{a+j!{a+j!{a2!vJ/l!vJ?k!vJ4k!vJ6l!vJ<k!vJ4l!v-/k!vJ1!sB4!vJXm!ta%!sl,!vJ3k!vJ+k!vJ+k!vJ+k!vJ/!#3'W32!#3'$30!#3'831!#3'ao!}V&o!#3'Bn!#3'`o!#3'Fo!#3'D4!#3'tn!zt?m!zt4m!zt6o!zt<n!zt4o!zX/n!zt1!sB4!ztW!$Ql$o!sl-!zt3n!zt+n!zt+n!zt+n!zt0!u]-30!u]<o!u]330!uA/o!u]0!sB5!u]X1!ta%!sl,!u]3o!u]+o!u]+o!u]+o!u],!}QY6!}Q&4!}Q:5!}Qa33!{|%33!}QB32!}Q`!t-$!}QC!sK&!}Q@8!}Qm!z/'2!z/;31!z/43!yk-32!z/1!sB4!z/X4!w\&!sl+!z/232!z/'!s0%q!s0'!sX,!z/'!u//4!tk/3!u/1!sB4!u/X5!sq$!sl-!u/33!u/+3!u/+3!u/+3!u/'!|6Y:!|6&8!|6:9!|6b7!za&7!|6C6!|6a7!|6G7!|6E<!|6m!yY'6!y=/5!yY17!sB/6!yY[8!w0&!sl+!yY36!yY+6!yY+6!yY+6!yY+!tf+8!tf/7!tf[9!sq$!sl-!tf37!tf+7!tf+7!tf+7!tf%!{?Y>!{?&<!{?:=!{?b;!yj&;!{?C:!{?a;!{?G;!{?E!&pJl!y8%:!y8/9!y8[<!vi&!sl$:!y86:!y8+:!y8+:!y8+:!y8&!tHV=!tM$!w'-!tH3;!tH+;!tH+;!tH+;O1O5!zXY!%kp%3!%kp93!%kpa3!%kp%3!%kpB3!%kp`3!%kpF3!%kpD3!%kpl!xrS?!u|$!uE&=!xr$1Fg02`IS8y!u4&Q1F!s{&!s6+Q3ag02a`S8z!t2A!t$&>O1O8!x`$!sj%3!t4%c2S8{!ww%57p,1KO3Q1=!$0`%1A!u;%f0O1Q77Q1@O1S8|O3O1S8}!sK,!yF$1O1Q!sB%!vc%i3f1xpB113f!vR%!{A2?!{A+?!{A+?!{A+?!{A]!%n9%3!%n993!%n9a3!%n9%3!%n9B3!%n9`3!%n9F3!%n9D3!%n9r!zT%A!zT2B!zT'Q!zOJA!zO'C!vJ'1FQ!zJ%B!zJ0!z$2D!z$4!y{0!tb/C!tbSB!tb'!}P$C!tb/C!tb?E!tb>!{]2C!{]+C!{]+C!{]+C!{]]!%r%%3!%r%93!%r%a3!%r%%3!%r%B3!%r%`3!%r%F3!%r%D3!%r%q!yl,E!ylSE!yl'G!v='!yl+F!yl?H!yl?!tPPF!tP'H!v[%!tP-G!tP?I!tP<!{<2G!{<+G!{<+G!{<+G!{<]!%uP%3!%uP93!%uPa3!%uP%3!%uPB3!%uP`3!%uPF3!%uPD3!%uPr!yZMH!yZ'J!y0$!yZ/J!yZ?L!yZ=!sg+K!sg?M!sg:!zA2K!zA+K!zA+K!zA+K!zA]!'%0%3!'%093!'%0a3!'%0%3!'%0B3!'%0`3!'%0F3!'%0D3T!#?6r!xq$M!xq?P!xqIN!xq+N!xq+N!xq+NO1O5g02d6!$DyE3P!v+$fb!#H]&e;S8~!s_/!sK%!xS'!vY$8!sQ%fFS90!#Yn%!sH%!sD$4!sD%gPS91!w1&!s8%hgS92!sV-p!sV,!}V$!to'+03P!},/!t&$g02j0S93!s?0!&zA,`!vo8R!#A{?!s$'!sx$!uk4Q!uk/P!uk$Q!uf+Q!uf'P!u6%!ua%P!#;y$!u\+Q!se,!u\7Q!uC/!sx$Q!uW1Q!uWDS!uWF!~mYW!~m&U!~m:V!~mbT!}@&T!~mCS!~maT!~mGT!~mEY!#S@l!z%4S!z%/R!z%2T!z%'S!z%/S!z%2T!se'S!z%8T!ym/T!z%6T!z%DV!z%G!u//U!u/'T!u//T!u/2U!u/'T!u/8U!ts/U!u/6U!u/DW!u/D!|0Y!'&&%3!'&&93!'&&a3!'&&%3!'&&B3!'&&`3!'&&F3!'&&D3!'&&l!yY+W!yY'V!yY/W!yY2X!yY'W!yY8X!yE/X!yY6X!yYDZ!yYE!tl+X!tl2Y!tl'X!tl8Y!tX/Y!tl6Y!tlD[!tlB!{EY!',c%3!',c93!',ca3!',c%3!',cB3!',c`3!',cF3!',cD3!',cl!y>%Z!y>2\!y>'[!y>8\!y&/\!y>6\!y>D^!y>C!t]/]!t]'\!t]8]!tI/]!t]6]!t]D_!#]x@!zsX!'0r%3!'0r93!'0ra3!'0r%3!'0rB3!'0r`3!'0rF3!'0rD3!'0rl!y/+_!y/'^!y/8`!xs/`!y/6`!y/Db!#d%B!tB3a!t-/a!tB6a!tBDc!#\s>!zIX!'3W%3!'3W93!'3Wa3!'3W%3!'3WB3!'3W`3!'3WF3!'3WD3!'3Wl!xl2c!xX/d!xl6d!xlDf!#baA!sn%e!t&6e!t&Dg!#[_<!ynX!'5a%3!'5a93!'5aa3!'5a%3!'5aB3!'5a`3!'5aF3!'5aD3!'5al!x@%g!xT6h!xTDj!#a5Ei!slDk!#[G:!y@X!'7=%3!'7=93!'7=a3!'7=%3!'7=B3!'7=`3!'7=F3!'7=D41!y@rk!x>Dn!x>:!x|%!+esB!x&$!#_T&k8S94!sz$!#Df$!%wN&3np!#^]$lOS95!xP%!sB,!$h>+4M!sB5Q!sB>!'[X'Y!sB4!ul/!sB4!$E=%g02mSS96!sG%!%7m%9!'Y\+f1O2S97!%XD%!&Ir$98Q4pO2S99!&2X%2O2S9:!&$F'43f4f3!&wP&S9;!vq+000i3g4len'!w#$gi3h2P!s2%h!v^%n[S9<!tu+!,0Y'DO2S9=!s6$!w:$O2S9>!u'$g02okS9?!w:-!u=,s!u=0@Q29Q98Q4wO2S9AQ!th1!t`%!tZ-31GS9B!wf5!z{$!s?'!yq2!s?,!']?+4oO3!%v]%4vO2S9C!sK&o!to,Q4v!{X'!{P=!#3eW44!#3e$42!#3e843!#3e`41!~8%41!#3eA40!#3e_!t-$!#3eB41!#3eD6!#H:l4!uM%!~G041!#:7$!~B241!~B=41!~B=41!~B=41!~B=41!&hQ+!~=197Q99Q!}f/6!}f1D!{|>Q!}S'41Q9=Q!}:&Q!}5$41!}5/9@Q9AQ!ssBB!v853!s?/!|l941!|l3!|a'42!|aS!vQ/2!x$92!x$>2!x$>2!x$>2!x$>2!x$M7!x$1E!x$H2!x$52!x$6E!x$E2!x$;2!x$;2!x$<3!x$P!#5aX8!#5a%6!#5a97!#5aa!&/f%45!#5aB4!#5a`5!#5aF5!#5aD:!#5ak!z{+4!|R95!|R>5!|R>5!|R>5!|R>5!|RM:!|R1F!|RH5!|R55!|R6F!|RE5!|R;5!|R;5!|R<6!|RQ!vO/6!wg>6!wg>6!wg>6!wg>6!wgM;!wg1G!wgH6!wg56!wg6G!wgE6!wg;6!wg;6!wg<7!wgN!#59X<!#59%:!#599;!#59a9!#3d%9!#59B8!#59`9!#59F9!#59D>!#59t8!|9>9!|9>9!|9>9!|9>9!|9M>!|91H!|9H9!|959!|96H!|9E9!|9;9!|9;9!|9<:!|9O!vM/:!wI>:!wI>:!wI>:!wIM?!wI1I!wIH:!wI5:!wI6I!wIE:!wI;:!wI;:!wI<;!wIL!#4ZX@!#4Z%>!#4Z9?!#4Za=!#3,%=!#4ZB<!#4Z`=!#4ZF=!#4ZDB!#4Zt<!{s>=!{s>=!{s>=!{sMB!{s1J!{sH=!{s5=!{s6J!{sE=!{s;=!{s;=!{s<>!{sM!vK/>!w'>>!w'>>!w'MC!w'1K!w'H>!w'5>!w'6K!w'E>!w';>!w';>!w'<?!w'J!#3vXD!#3v%B!#3v9C!#3vaA!~I&A!#3vB@!#3v`A!#3vFA!#3vDF!#3vt@!{U>A!{U>A!{UMF!{U1L!{UHA!{U5A!{U6L!{UEA!{U;A!{U;A!{U<B!{UK!vI/B!ve>B!veMG!ve1M!veHB!ve5B!ve6M!veEB!ve;B!ve;B!ve<C!veH!#3:XH!#3:%F!#3:9G!#3:aE!}e&E!#3:BD!#3:`E!#3:FE!#3:DJ!#3:tD!{7>E!{7MJ!{71N!{7HE!{75E!{76N!{7EE!{7;E!{7;E!{7<F!{7I!vG/F!vGMK!vG1O!vGHF!vG5F!vG6O!vGEF!vG;F!vG;F!vG<G!vGF!~VYL!~V&J!~V:K!~VbI!}%&I!~VCH!~VaI!~VGI!~VEN!~VuH!zqMN!zq1P!zqHI!zq5I!zq6P!zqEI!zq;I!zq;I!zq<J!zqFg032[!ymC!+1ZD5_!$hT&2S9Q!s8%!#ke&2S9R!sJ&!uR/2S9S!s='Q!s=0T!s='!#Cf,2S9!'}s$_!u~02S9V!s='!xP-2S9W!sh$!v8/2S9XO2S9!ss$ZO2S9[O2S9\O2S9]O2S9^!{a%9QQ9^!~%YQ!~%&O!~%:P!~%bN!|T&N!~%CM!~%aN!~%GN!~%E!,aMl!w[%1FQ9RQ9]!wdYU!wd&S!wd:T!wdbR!v7&R!wdCQ!wdaR!wdGR!wdE!,ahl!w[%1FQ9SQ9\!wdYY!wd&W!wd:X!wdbV!v7&V!wdCU!wdaV!wdGV!wdE!,b'l!w[%1FQ9TQ9[!wdY]!wd&[!wd:\!wdbZ!v7&Z!wdCY!wdaZ!wdGZ!wdE!,bFl!w[%1FQ9UQ9Z!wdY!&F}%4!&F}94!&F}a4!&F}%4!&F}B4!&F}`4!&F}F4!&F}D4!&F}l!w[%1FQ9VQ9Y!wdY!&B7%4!&B794!&B7a4!&B7%4!&B7B4!&B7`4!&B7F4!&B7D4!&B7l!w[%1FQ9WQ9X!wdYi!wd&g!wd:h!wdbf!v7&f!wdCe!wdaf!wdGf!wdE!,c?l!w[$g0347!#K#]HQ2[g035NS9_g0369S9`Q2[Q2]!'xI$1Q!-1e$9a!'Or$9bg036QS9cQ5AQ22Q9`Q4kQ24g0376S9dQ2[Q9a!&xQ%9aO2S9eQ2]Q2G!'OW&!sm$fO<!&~[xBQ6D!&~a~!&~aF!',3$!us%gQ7FQ6!&~YC9b!&~Y/!&~/~B212yi3!'^6%!'jT$3ii3!'^6%!'jS$3ji3!'^6%!'jR$3ki3!'^6%!'jQ$3li3!'^6%!'jP$3mi3!'^6%!'jO$3ni3!'^6%!'jN$3oi3!'^6%!'jM$3!u4%`O4O>Q8{!{$%g037XS9h!#U3$g0385S9iQ3!yq$5S!'OS/25O4S9jO4S9kO3g038QS9l!#Um&kO3O3Q1=Q1FQ2!$0K+g038nS9mQ1<f0O2S9n!{R%9nQ4fO2O2S9op!,I}$f!+Yk$2O2i3q2HxpB013q!s+$fQ1=Q9o!$\,-4!$b31!sQ$113fg039Xp+04i!}U++04hp+01FO5!&|9'4i!,:U&5>O2S9pQ2!$w<+O5g03;2!t5$!sl/i!'A?%!sl,jQ1z!}%$3!sF$O1O5Q87!v3$!s8$jO1!s3$!sV'l!sV%!&}z,!'3j&4\!&~#,4k!sN%p,1G!t[$<!sg+p,1Sg03=RS9qg03>\!%5D-4k!#4>$1SO6S9rQ2OQ2h!tn$6!sD$O1p+01IQ7;Q1?Q!-Gr$5AO2S9s!wr$?dS9tQ9sQ9qQ!'UO%!sQ%!}4$9t!xY$r!sA&O<!uN0!vl%2hO2S9u!tB0!u8$@B!sQ&m!y3+!#66%!%|]&4l!tR$AK!%}1'!sRAO6S9vQ1!%{'+4m!sL$!sH-4!sE$v!sB83!sB$!%e@P4n!td%!sl,!%k414lO!%Dn%!s0%q!s0'!sX,!%}4%S9wg03AfS9x!&2D'4m!&2D=!sc$!&2D/!s8%O7S9yQ1FQ9vQ9wO2S9zQ!sz2!&?E;!sz1p!sz0{!sz$yQ9zO2S9|!sz3!#^>&!&N&=!t+1!s8,!&4F$9{Q9|O2p+02<!'P7'7!yi,mQ41!y]$:!v[-1O5p+04g!-L`-p+04n!x=%!sc+oQ1jQ1Z!'>/$9}Q2]!s7$!|e$1rO2S9~!++^$:0O5!s`8!&ou$2|O1O1S:1O2S:2!sm%!zD%=O2S:3!sc=7AO1S:4O2S:5!tM,:3!tM%:6!tM&7!#3T-!tJ112Q!,$}$S:8O1S:9O2S::!sr,9u!sr&;!sr&<!&%w]55!#Dk$53!#Dk854!#Dk`52!~n%52!#DkA51!#Dk_!t-$!#DkB!sK&!#Dk>57!#Dkk!xM'51Q!zH%!z2352Q!yr%!yf352Q!yS%!y=052Q!xu%!x_+!sY/3!sr;3!sr83!sr0!yQY9!yQ&7!yQ:8!yQb6!w|&6!yQC5!yQa6!yQG6!yQE;!yQu5!xD;6!xD86!xD1!sW/7!sW87!sW-!xsY=!xs&;!xs:<!xsb:!wF&:!xsC9!xsa:!xsG:!xsE?!xsu9!x%8:!x%-p!~|$!-`l1!w\$!#xy%!s['<!#;f&GO2S:=!#9K%!'z0$!#t,'2RO2S:>!#9\%?!+Tp$:@!z@2!sq'5>O2S:A!#:>+!,VH/nO2S:B!sq&C!#:O%D!sq:2hO2S:E!sq,4!+Xl%:F!s`&G!s`:!t6%H!v-$B!t+;=O2S:IQ2]Q9p!vh/!sk+yO2S:J!tM,9p!tM&K!tM&L!&S8a5!&/b%5!&/b95!&/ba5!&/b%5!&/bB5!&/b`5!&/bF5!&/bD5D!|<u>Q!{>%!zo4?Q!zd%!z=4?Q!z2%!yt4?Q!yi:?Q!y^7?Q!yS%!y=0!s]/@!tP;@!tP;@!tP;@!tP8@!tP4!zeY!&/-%5!&/-95!&/-a5!&/-%5!&/-B5!&/-`5!&/-F5!&/-D5H!zeuB!xz;C!xz;C!xz;C!xz8C!xz5!s[/D!t5;D!t5;D!t58D!t52!z/Y!&,X%5!&,X95!&,Xa5!&,X%5!&,XB5!&,X`5!&,XF5!&,XD5L!z/uF!x_;G!x_;G!x_8G!x_3!sY/H!sr;H!sr8H!sr0!yQY!&'m%5!&'m95!&'ma5!&'m%5!&'mB5!&'m`5!&'mF5!&'mD5P!yQuJ!xD;K!xD8K!xD1!sW/L!sW8L!sW-!xsY!&&G%5!&&G95!&&Ga5!&&G%5!&&GB5!&&G`5!&&GF5!&&GD5T!xsuN!x%8O!x%-p!~0$!/,T1!w\$!#KL1Q!#^-+3]O1S:MO2S:N!t+$u!t+/!sO/~O1S:OO2S:PQ2]Q4!&0cZ5!%|t%5!%|t95!%|ta5!%|t%5!%|tB5!%|t`5!%|tF5!%|tD5Y!yBuSQ!x<7TQ!x%,p!yh$!#fL05!%z7%!sW+V!#^w:V!#Xe:V!#S17V!#^w2!yNX\!yN&Z!yN:[!yNbY!wy&Y!yNCX!yNaY!yNGY!yNE^!yNuX!x_;Y!x_;Y!x_8Y!#dX>Z!sr;Z!sr8Z!#dXe`!yQ&^!yQ:_!yQb!#vs%5]!yQC\!yQa]!yQG]!yQEb!yQu\!xD;]!xD8]!#dX<^!sW8^!#dXcd!xs&b!xs:c!xsba!wF&a!xsC`!xsaa!xsGa!xsEf!xsu`!x%8a!#dX1Y!#dX6b!#@21c!#\5:c!#Tg:c!#Mw:c!#Ge:c!#B17c!#\56!z0X!$=o%5!$=o95!$=oa5!$=o%5!$=oB5!$=o`5!$=oF5!$=oD5k!z0ue!y=;f!y=;f!y=;f!y=;f!y=8f!#bLBg!tP;g!tP;g!tP;g!tP8g!#bLim!ze&k!ze:l!zebj!y8&j!zeCi!zeaj!zeGj!zeEo!zeui!xz;j!xz;j!xz;j!xz8j!#bL@k!t5;k!t5;k!t58k!#bLf61!z/&o!z/960!z/bn!xZ&n!z/Cm!z/an!z/Gn!z/D63!z/um!x_;n!x_;n!x_8n!#bL>o!sr;o!sr8o!#bLd6!$5E%6!$5E96!$5Ea6!$5E%6!$5EB61!yQ`6!$5EF6!$5ED6!$5Et61!xD:62!xD762!#bL;63!sW83!#bLb6!$4g%6!$4g96!$4ga6!$4g%6!$4gB6!$4g`6!$4gF6!$4gD6!$4gt65!x%86!#bL1o!#bL567!#I@068!#\{668Q!#a~a6!';h%6!';h96!';ha6!';h%6!';hB6!';h`!t-$1S:Q!xwC!';kD6@!xwu:!x+8;!x+-g03BAS:Rg03BbS:Sg03CjS:!%-x%6<g03E0S:U!wz$g03F4S:VQ!+Kj$2!%y=$!s0$Q1Z!s9'!-76%!s=%!$4;'!s5%!v'+!sf+G!s0&!&W]$!sK$:Q!sc'!%'1&3fQ22O1O3S:W!+u<2g03FQS:X!s0$GXS:Yg03H[S:ZO4S:[O3S:\g03I_S:]g03JgS:^!0'V0!s%b]O1S:_O1S:`O1S:aO1S:bO1S:cO1S:dO1S:eO1S:fO1S:gO1S:hO1S:iO1S:jO1S:kO1S:lO1S:mO1S:nO1S:oO1S:pO1S:qO1S:rO1S:sO1S:tO1S:uO1S:vO1S:wO1S:xQ:9Q2]g03KoS:yg03M7S:zQ:yQ:^Q!sO%{g03N?S:|Q2!/~}$:}!$9R%~Q:|Q1eO1S;0O2S;1O4S;!xO$:SQ:]Q:~Q1e!u`$MO1Q:|Q25O!sJ$3!sJ%g03OGS;4Q7<g03POS;5!sL'!sT/6!sx-!ti%{!tG$n!t\$;7!t\%;8!t;:9!se&!sn0xQ:MQ2]Q:}O4S;:!s@-{!$Yz%!xZ/!vK$;;O1S;<O1S;=O1S;>O4S;?!s`01y!s`,!sK%@O1S;AO4S;B!uj+QAS;Cg03RIS;D!uI&;A!u%$}O1O2!uF&EQ1eQ1!/rv$!0=W$;FO3S;GQ;DQ:{Q5>Q2=O3S;HO2S;I!tW,!s`%!v$6J!v$'4Q4:g03SO!w57K!sL'CQ;DQ;AQ2}Q:MO3S;LQ!t:%M!t:-!sE$2P!uk'!uf$NO1S;OO4S;P!sr0:xQ2hQ40O3S;Q!sr&R!w[1O!v_$!z<$!w1%SQ:|Q40!xY%TO4S;U!u</Q;5g03TAQ2=g03UIQ2RQ;OO2O2S;V!uL/W!s\2Q;>!sE/X!tU0!xp&yQ:zQ;T!wV&YQ!{L%ZO4S;[!vC1YQ1eQ!we%\!uO&]!vC-Y!wW:^!zY9!y]&y!{U05>!uz%_!t]&`!t]&aO4S;b!t]1`!t],c!t]&d!t]-`!t]:e!t]3!su&SQ40!+JO/4!'W^&1S;fO3S;g!t4&h!t4-!s\$!{u,!y'$iO1S;jO4S;k!w71=Q2]Q;_O4S;l!s@-!{L%!sj+!se$mO1S;nO4S;oQ3fQ:SO1O3S;pO3S;qO3S;rO3S;sO3S;tO3S;uO3S;vO3S;wO3S;xO3S;yO3S;zO3S;{O3S;|O3S;}O3S;~O3S<0O3S<1O3S<2O3S<3O3S<4O3S<5O3S<6O3S<7O3S<8O3S<9O3S<:O3S<;O3S<<g03VQS<=!#;N&!#d4'Q:<fq!+fF%:<Q!,CQ':<f0O!,CA0:<O2Q2FQ:!0C0&4KQ2GQ4k!#9&$<>O2S<?O2S<@O2g03W_S<AQ:<Q<@Q88Q9u!,DA%?!t1&2G!+UW$<BO1S<C!s<&9uQ!+V6%G!$]7%2GO2S<D!tK%!s6+E!#?C+Q7{!t+,4!,l2'<FQ1!,rF&<E!sB%<E!sB$O!''}%Q8?!s`0!t`$2S<!/`2$!s7$!s`%9!s`$5!s`/B!s`+<B!u2&<DQ!+e:+Q8E!sH6EQ9u!sH+<D!s:&22Q88Q!$M=&<H!vC,1r!vC&IO1S<J!wd'>!vC&1rQ1k!s_,KO2Q:?!v8,S<LQ7{!sF,MQ5}!v3,:!ws$NQ24Q:?!sH$!uT'S<OQ8?!s^,PQ24!tY&2S<Q!v<&1r!si$Q29Q:?!v<0S<RQ8B!sf,SQ<I!ux'K!vB-S<TQ8E!sN,U!sN,:?Q:>!sN,V!s_$!s=$!vK%8fQ2Rp+03f!+Xm%S<W!yr->!vU&XO1S<Y!s<&!sZ+gO2S<Z!z#'>Q1kQ<Z!sl$!y|%!s3+!tO,[Q7{!s>'S<\Q6W!vg,2F!t%,hO2S<]!sM&^!z4&^!su&!ss'_Q8?Q!sL+!0Fz$>!v|&a!z:'>!s~0iO2S<b!sX&c!zR&c!w<2dQ8BQ!sL+eQ<X!y]'k!sp,jO2S<f!+\A+!sc'gQ8EQ!s?&S<h!sc,!tU/kO2S<i!sc%<i!sc,j!vb$!s?%S<k!s]3l!wk+l!wO$9Q8<Q8=Q8>Q8@Q8AQ8CQ8DQ8FQ!+ms188p!,wX'<mQ!#3,&!,va$!#3-+!sK-nO2Q2H!x%/oQ7{!sG-pQ!~x%6_!w,$H!~p0S<qQ8?!sT-rQ!~l/2H!w@%!0OH$!s\-sQ8B!s\-t!~Q-n!w+0uQ8E!sO-v!sO,2Hp,1G!sP,w!sa$2!t:$2Q9_!z-,1jfM!$VD$<xO2S<y!y{$xQ<@O2S<zO2S<{Q1FQ!s?+!#7V-!tF%|O2S<}O2S<~O2S=0g03XBS=1Q<yQ<z!s+$~g03XkS=2!s4$yQ7;p-0Q<yO2O3Q9!0A:%!v6$2f!,;g$f!s4%!$~E$YQS=3Q2!+cc$2O1i3r1y!sM$r!sS%S=!u'%x!#9V%<xO2Q<@Q<}g03YoS=5!t1'!s%-1p!t=0!s18!sJ$Q22!s~%g03ZUS=6!tg+[8S=7Q1p!tg&4O2i3s1m!sc$si3t1n!s1$tS=8Q1RQ1R!tn&1RO2S=9Q<?Q<|Q!tl84K!tlE!sJ$!tl+Q!tg'Q=7Q4K!tb,!t]%!tX':!x$%Q9fQ<>Q2Gg03[\S=;!%1L%!tL&kQ4k!tD:5A!t>&!-^<%2!wJ'<Q!%1d$9fO<S==OBOBS=>O<O6S=?!%1j&!%1L,!%1d-!%1X;!,8SE!-+:$!zF$=@!-+:+<|!#=['<}O!-$7/S=A!-+4/<|!-+43=B!-+4/!sh0!sF$!,xJ%!,xM%!s%5!+wi%S!+xs/:`O2S=D!+yk9]O2S=EO3S=F!+yQ0[O2S=Gg03\AS=H!z:%\jS=!,jY$GO2S=JQ8TO3S=K!#UR$Q8VO2S=L!tU:_O2S=M!s:&=E!t<1\O2S=NQ!sq2O!sq&!s/,L!+yX-O3O3S=P!%5M'!+yZ$!s+;!+yc$5O2S=Qf3!%5z&O4f7!s2:!sk=6O2S=R!s_<7!sY67O2S=S!sY;O4S=TO4S=Uf1!tD<4O2S=V!si;S=W!sx3X!+|=X!,8`G!,?s'=Y!+we+r!suY0!+{c%2{O2S=Z!t$+[!-,::9O6S=\O7O8S=]!+{6C!u[\!%;O,!uXj3RO2S=^!+{pG=^!tR0!ud%_!udZ!,%SV6|!+|_/O6S=`!,EON!xC&zO2S=a!,L<&hO2S=bO3S=c!,%u'Q!,%p$6|Q6yO3Q=^O3S=d!,%SL!-6N7!wr^=!,$+'=e!u_G!uT+4EO2S=fO3S=gQ70Q71!x'+!t]X!s|%7DO2S=h!th0!yQBg!-4_/!tN$!vcB!y7W=Z!y74i!t6w!,/a%:O2S=j!tA4k!,-ou!xw'j!xw+l!#4:::O6S=m!,0EwQ!xc$g00egS=n!v$-9O2S=oQ!,2a,!tl;;O6S=p!tlF!~,Fw!zQ,1YO2S=q!{]'0O2S=rO3!sD'QQ7BO1S=sO2O3S=tQ70Q8`!vj+u!#6Nf!,Xt&71O3S=v!t'+w!vqBv!#:]/O7!,2c$O8O8S=xO8S=y!,2uFpB013]!s+$^i3u4__x!,^G$ui3v4__x!,^a$vi3w4__x!,_&$wi3x4__x!,_D$x!sp$B!s+$Ci3y4__p!,3_$y!#CmA!#Tk,!#?q$zf8O2S={!#E@&|Q!#\+,!sB%}Q24f8!#P;0=~Q<B!,4g'S>!,4I%Q1jf6Q2hO2!#QZ'f3O2S>1f9O2S>!#]P+5QQ1FQ=!,U\%f6!#5W$>3!-?$+Q29Q7D!tt$>4Q29Q>3!-?3+!t<$f9Q25O3!tU-5Q>5!u4,:O2S>6f>!su-Q1Vf9f8O2O2f@!#R0$1j!s%$Y!zJ$Q=sO2S>7f9!s[+!#Q,$9!#Q,$>8!#Ht$>8!#X#/!s+;S>9!s/':!sJ8!,771!s+$u!s+$v!s+$w!s+$x!sP$!-AR%!s8$yf0Q5<Q24p+04M!,EV$>;Q24fP!#Vm$><f^fP!sD$!$[d+,1Kf_fUfcfdp!,zm%4Hp+04Ip+04Jp!%Nw$3HKWOCS>=!zt$!%TV$E!s+$F!s+$G!s+$!-}<$I!s+$J!s+$K!s+$L!s+$M!s+$!-+g$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$`O4i3z2r!%Sx$zi3{2q!s2%{!s+$C!s+$!tZ$3!tZ$3!tZ$3Gi3|2r!%Tg$|i3}2q!s2%}!s+$!tr$3!tr$3!tr$3!tr$3Li3~2r!%UV$~i402q!s2$!-3j$3!u2$3!u2$3!u2$3!u2$3Qi412r!sJ$41i422q!s2%!t@%!uJ$3!uJ$3!uJ$3U!s+$VpB212!t$%!,;D$W!s+$!,;J/!sJ$9O3O6O8Q3OQ5J!+0z$>>Q>>Q!$#o%?Q>>O1S>?g03]SS>@!#iJ%=Q!0ip%3^SS>AQ!#}{$?Q!#}vd<!#}v8Y!sK'!$%s&<O1O1S>BQ!#}l4Q:XO3Q:YQ:ZO4S>CQ:xO2S>DQ:9O2O1Q2]O4Q5LQ>>f0O2S>EO!,#/%g03_WS>Ff0O1Q>AQ>CQ;1O2O3O2i432bspB0143O2eQ!$$t+Q:[Q;2O4eQ:RQ:SQ:\Q;3Q<;g03`TS>G!sN'!v-$4EQ9up+028!%`06g!%5N'>H!~e&41O2S>I!-V^+:F!#TW1>J!%`i&!#V7R!%`i35g!%5P'>K!t>&9pO2S>L!tO-K!tO3MQ5g!%LW'>N!sN'3!-Xe-:6!s\3O!%b$%5g!%LG'>P!tC'uO2S>Q!se-!-f;2>R!%baY5o!#ix'>S!t+'>!ty%<!&?h/S>T!uO$!%:c%>!-%r&:B!uO0C!th3V!%cm%5g!%Q3'>W!#7|&z!sb/9~!sb3X!-Z|'!,kgS!#@&87HQ6tO7S>!#RV+!-D`D!#>%$S>Z!t\&1FQ8!'9L$>[Q!-D_0!#8t$S>\f0Q4Gp,1Sp+053O!-A>$Di44!-KN%!-B^$44i45!s8'8!s8$5i46!s8'9!s8$6i47!s8&!#5u$47i48!s8'!#65$8i49!s8'2!s8$9i4:!s8'!tL$4:i4;!s8'4!s8$;!td$!#9O~B212U!s+$!#7'$W!s+$X!s+$Y!s+$!#6w$[!s+$\!s+$`S>]!~m6>HQ!~:n>KQ>MQ>NQ!}/+>PQ!|T\>SQ>TQ>UQ!{T+>WQ>X!,l+f=f!#Wm'!-Cv?4EO2!%lF-!xQ&5!s+$6!s+$!z1%!y}%!yq%:p!xu~!xue^!xuC!-vW$!$&f'`!#;K$_O1S>`O2S>a!#f[+>`!#f['!#nP$!sH%!-i[2>c!#ff/>`!#ff3>d!#ff/!sh0!sF$e!z]=!,zoF!z]G!,{/K5o!#u^'46O2S>!#va%>g!u5'fO2Q6Z!s4&!#v5,48O2S>h!sU&i!vE3j!{`A!#Lr2!{o3!#dH$!{u&f!s632!s6EYO4!s$%S>k!#8ZC!#\QO!-i5C!#Qr&=fO3S>l!#[qJ!#U985O6S>m!t@A!t2&!#[W~Q!#WE+aO2S>n!#ZG2>o!#ZG|>n!#UV&>!vF<6O6S>qO7S>r!#cLH!vS&!,c9,>_O1O3S>s!uL'!#V$O!#UB&!#U:8!-kS$!-&G+!#SQ$t!-kS,3Q29Q>t!#SF+8d!#S<,u!#S9+3O2S>v!#S{$w!sw&3!sw&xQ!#4_2!#?c2!#Q}$!#Q_3!#Q\$=!#Q\%yQ29Q7Dp,1SO2Q4B!sB$!#@;%2@p+049p+04:O!-Y`$!#Q6~!#Q6+!#8nR]!s+$^!s+$_i4<!-f_&!#A5$<i4=!s8'!#A5$=i4>!s8'!#;b$>i4?!s8'!#;n$?i4@!s8'!#;z$@i4A!s8'!#<-$Ai4B!s8'!#<:$Bi4C!s8'!#<F$C!td$`S>z!#@W~!#@W~!#@W1!#HRA!#j<Vy!#a?/=bO3S>!-]r&S>|!~<B{Q7FQ>l!#6u+!-4rC!|o$f0!-4w%hO2S>}O2S>~Q24Q>}Q>t!#\;%!-4h&SO!-cf$!#B,~!#B,~!#B,1O:Q3OQ!#Wu->?Q!#Wh2!#U=%:~O!-~N$!%zw+O4Q!#Up+Q!#Uk/!$Fo&2O3S?0!$'e$!#Um73!#Um06Q<:Q7S!sy'AQ:[!sr,S?1Q?1O3eS?2!sn36O4eS?3!sq-9Q<9Q!#V[41o!#V[$>]Q>^Q!}D~!}D~!}D~!}D<!#lx%nO2S?4O3S?5!}O'?6!soA?5!}Oa!tB%7O2S?8Q24Q?7!}O~!}O~!}Oz;8!}O<!}0@9!}048Q!|O0:Q<7Q!$Mz-!$c3%Q9ufX!$Mz%9uQ!$Mz'9u!$Mz,!|d~!|d~!|dR!#:,A8]Q>!-qQB!{Z-!#5I$}Q>}O3!{A~!{A~!{AG!$RT%<@O2Q<A!s1%!$D<%>QQ24!sC'S?!#rK%!s<,}O2S?:O2Q=1Q>QQ?9!s+$:Q=2Q>QQ>Q!$CY%>Q!$CYA=!su$9u!&I]&u!$C/&Q!$>h$!z{~!z{}=@Q=AQ=BQ=C!{/U!#d_S!#M}P1bO1O3S?;!#9%'<O7S?=!#~ue!|o,!#DKE!#~d/!#9|G82!#Nb%4?O2S?>O2S??!#yy/1!#Dg$?!zq$AQ24Q?@!#y|2!~%+p+055O2S?B!t:$!~1~!~1~!~13!#N4-`O4!#v-+!#:^CDQ:M!#sv+!#Dz;}!#sg$!#:h;:!#:h0?Q<6!#:V-!&Ga,6;O1!s0,p+01@!-~6&!sE,!-~='!#vl&!#:u~!#:u~!#:uv!-@3%y!#:uGS?C!vm+f0!ve%1!s>$Df!0<u%6]O1!#;#~!#;#~!#;#<!yd,!#;-&!s8/!$XK/!%%?,S?EQ24!sc2S?F!#;N$!sC4}O2S?G!#;U$?EQ?!sI$?GQ=2!s/$E!#;U%?E!#;UD!|'6!&^-&!tm,!#;j~!#;j~!#;j~!#;j;GQ!-E_0!#<9X!-F[$!$Mr+?HO7S?I!#:[I7J!-Vt%8O2S?J!y]%7KQ24f!/#L$O2S?!#zJ/!}L+_O1p+06PO!-e{,!#:G~!#:G~!#:Ge!#9~${O2S?LQ2h!#:RD;>!#:RA?!#:R0BQ<5!#:R-!&]A'!&]a%1A!#:F$!$eA$!#6Q%p,1G!#::~!#::~!#::;?CQ?D!&`Q$!#8f~!#8f~!#8f;!x+$!#8`%!s2&!#8Z%6]!23@$!sE%S?M!}c%!s=-}O2S?N!#8<$6]Q?M!s+$NQ=2Q6]Q6]!#8<%6]!#8<C!ym'!#80$!w/$!#8&~!#8&~!#8&~pQ!-vU-!sH:!-}_+?I!#sADQ22Q7z!$#Y$f1!xQ%!-fi'!$EO6!-v0-6Fp+06J!$2V&p!#78~!#78~!#78g?LQ1y!#7,EAO2S?O!#70?B!#700IQ<4Q88Q2~!%$z%!%'P&2~!%'P/!sF&S?P!$|R$!s6+Q!%'P0!sn+!%'E,?Q!$,O$?Q!$N>/Q8?!sU,!$wL,!sU%9!sU$!%':1!sU+!$vt&?P!%':1!sH5QQ2~!sH+?P!s:'!%#m0!-}S&S?RQ!%#W4`O2S?S!%#W/?S!{%&Q2F!s3,!$xM'?TQ7{!s>'S?U!%#W;aO2S?V!sM&W!vF&W!|,0S?XQ8?Q!sL+YQ!%#L:bO2S?!%$s%?[!vd&[!${20?\Q8BQ!sL+]!%#L8cO2S?!%%-$!${F-?_Q8EQ!s?&S?`!%#L8dO2S?a!sc%?a!sc,b!vW$!s?%S?c!s]3e!wJ+d!wD$!%#LK<mQ<oQ<pQ<qQ<rQ<sQ<tQ<uQ<vQ!$|u1!#88%!$u[h!$%8'!$WR>!s%+!-m52!$rs$eO2S?e!s:1!wB$f!$t^8:!yF$gO3Q8M!$s1&!$sn&=K!sZ:fO2S?hO3!sN'!v%$=JQ!sn%!s:%!-pc4RO3!sQ,!$tU%NO2S?i!$M1/8V!{l$!uU3!sm'?e!t2+!t\&!zc$j!s:&?gQ8N!sp'!sc'?h!sX'R!u]&Q!-qC/!s/%T!sT'jQ!ta'!t[&O!-pV7!$uo;!s+%=Sf:!$s`,!s2;!$uk<8O2S?k!sS05!sG0:O2S?l!sG/S?m!t,$!ss59O2S?n!tT;O4O4!$v#7=R!t,1of4!sh-!$xC,O4!$urY!$oiK!$5a$4O2S?p!$oP6!sF%XO2S?q!-r=+WO2S?r!-r8N!tu:!$w<C!$v\<<O6S?s!tKG!$t=[!$sOP?pQ7oO3Q8]Q!$ru|!v&9=O6S?t!tsG8`!$=e$?u!$=e/S?v!$r[Y!$rP$!$jU+?w!ts;>O6S?x!$=kF!$qVD!$p][!$p0<?O6S?y!$nBg?pQ6{O3!$@[/!t~Z!wBF!$q&$=aQ8_!}H+S?z!u^;@O6S?{!u^b?r!-|{P!#pABFQ?!/Im&S?|!su`!$q~%_!su+}!su,q!x@[!$,A';FO2!xH%!|^+!s?%5>O2S?~O3S@0!#r[G!sf22=O2S@1O3S@2!xD$v!#rt,S@3!$r_+!s$1!$r_L!s+$u!s+$!/=q$w!s+$xi4D4__x8pB014Di4E4__x9!s4$Ei4F5__x!/Sb$4Fp!$DN3i4G4__p4!sF$Gi4H4__p5!s4$H!#BXP!$r6&f4!$r-+:O2f5!#L$,!$sY-9O2S@4f<!#K?'!$sS-;O2S@5Q24f;!#L;0!$sD-7Q2}!$sD-4O2f<O!$s>1f?!$Eq%!$Vx$!$qQ$@6!$s=-5O2S@7f@O!$s4+<!$s41@8Q@8!tm,!xZ$9fD!$rt&f;Q2CO2Q5;!$sF1>f;O2O2fG!t$+!%MJ%@:!#T_%>O2S@;Q29Q>7f>!/kG$!sz%=!zk$Q1jf>!z\$!t;+>!0Ty$!sI$!uE%<O!$seC!s+V!$swM4D!s+$E!s+$Fp!$IP3!s>$G!s+$H!$t=-B!$I_$@=Q29Q4F!0V-$@>Q4BQ24fL!#Ko$@?f?fSfL!sW$!%q=$>!#\]%Kp,1SfTfDfQfXfYp+02E!$JC$+04>p+04?!$t]'^p+06Hp+06P!$tg%!#W5$!'J<p`pB213|!s+$!$s`A!s+$~pB!$sTD!sJ$!$do$!$sHk!z#+!$@_%;EO2S@@!z3'!$@u&{O2S@A!#5u$@B!${M'@A!#5H%C!s4$@!$PO%!#XX5I!#XX0JQ<3!$A70!/z$$~p+03^!#h=~!#h=~!#h=1!/zY06H!#oW~!#oW~!#oW7`!wk~!wk~!wk5!vA$!wU~!wU~!wUN>aQ>cQ>dQ!$fn>!$+y~!$+yt!#E+879!#OTH!/c<$!$_D,!/b5G7y!#:;%D!s4$@!$jn2!#jq+4D!#z~~!#z~~!#z~D!$QN~!$QN~!$QN~!$QN,!/ob'S@E!zCBpQ7FQ78!#JC'!$[^R}O2S@FO2S@GQ24Q@FQ7yO!$Q50G!$Q5~!$Q5~!$Q5eE!$Q5XJ!#@;0KQ<2Q!$Zu4K!sL1MQ<1g03ai!&8x=!1?B<!1@&$O=Q!1;3,GQ:MO2S@H!$ip%29Q4F!#|B$O2!}:[!$wz~!$wzC5O2S@I!#IF%!/x@&@I!$wz:7O2S@K!#qV/!#NH&L!$wwC!#QJ+!$wt88Y!$wo33!s6EZ!$wo'@M!$woZ!#WOM!xo%NO3S@O!#`0/!#ZwAuQ!0P5/@P!#Z|D!$v1[>pQ>mO7S@Q!#ZA_!uW%!#YmI!#YT$!0#K+7!#Y=V2B!y=0!#Sy'0!w=$f1!#Sq'1!$t~$@Rf0O2S@SO2Q86!#Um,T!#Uj+4O2S@U!#VK$V!sy,3!sy$Q1jf4!#M[%W!t++4!#MZ%X!sO%2}!#MY$!#T;J2B!$v/'<!#SN%Y!s3$!#46%GfSp+048p+049O7!v/$!$uy~!$uyipB214<!s+$=!s+$!x?$4!x?$4@!s+$A!sP$`!s+$!#R#4AO2S@Z!w>%!#Qi&!#Q^%Z!w'+!#8I3M!#7{0PQ<0!$;B-2~Q2Pp+03X!s'+V!$;D%!,y]$!$;E&+03Y!$;F~!$;F~!$;FC!+|%$!w>$!$;G~!$;G~!$;G5!x/$!%}U-7WO2S@[O2S@\!$;^$!sI$@\!$M;-!s:$O2S@]!};%!sG$O2S@!+Mk%!s>-!&71/_O2S@!s'$`O2S@a!$<+$@]Q@^!s+$aQ=2!s/$!$<+&@!$<+E!zW+!$<-%!tj%Q@\Q@`Q!%}{^!%}6'=9Q@[Q@_!%}'_!%|R-7WQ4_Q!%|MM=<Q2PQ4_!%|S&_O2O<OBOB!$>]~!$>]I!%=8$@_O!13K,!s4$!%<x$@`!#7}0!%<j/@_!%<j2!%<g/!sb012=!#Sl~!#SlD!$PB`!%s,&S@bO7S@c!#>v'@c!#T6F84Q!$P;-SO!$cV4+04<!#;7$!$P3~!$P3~!$P3o?O!#;8$1Q2P!$?y>O!$P$AP!#;d0RQ;~g03c<S@d!&^jB!+;08Y!+;0%M!&Jm'9_Q9`!s7-!|K+!10R+@eQ!+;'3Q9d!s[$5Q7S!sr+!+$;&!&2s%!sg,!+;&8!#=%~!#=%z!%N1e!%on'!v<'g!#~N'!%NA9@e!%N9~!%N9~!%N98O4!z5'!&R2&!#7Z%!yW'1Q!3mE$@hO2S@i!z=:!z42@fQ:_Q@h!z=&!sb%j!z8~!z8~!z8s@g!z8,!v7%k!z3Di!z3~!z3~!z3=O@S@lg03dSS@mQ!+B#%Mg03eZp!1m5?@nQ9jO4S@o!s\'!z9&!s?+pO2S@q!#[j~!#[jo@JQ!#ZpE!s%>Q!#Eb4!s%/!&=;1!$I;'?i!07U'VO2S@r!sP&!s/~!s/J!$G9+!s$?!$GUC!#]P&:Q?k!$GC9!sI-o!$F&;?mf5!sb-!$F#0!sn3!$F]%Sf:Q?n!#^n&!#^k|!&,D%yQ8_O3S@s!s-&t!#^nS@s!#kN,!$C6n?sQ!$B8>?wQ?t!tDvx!#7&AtQ!&7]e!$?d$!vY+S@uQ?y!%ZR~!03/$9O1O2Q!0?q:!#cht!$AbG!v]V@gQ!&Ag'4CO2S@!&2<'@!$Gj;AO6!t\\@u!s|;B!s|^!#E=C!&Fu'gO2!uW+x!tY;C!tY~!tY+1h!tY-y!tY;D!tY~!#4O0!tN9E!tNG!$GSD!||^\!|wT!$H;g!#7}'=qO3S@zQ=rO3S@{!#m<S!su%@z!%Yk$@|!#mJ1!$GwzpB014D!s+$Ep!$G^9!s>$G!s+$Hi4I4__p6!s4$Ii4J4__p7!s4$Ji4K4__p!$Hk$Ki4L4__p!$Hk$Li4M5__p!$Hk%M!#A^_!#jb'1V!1Ta$S@}f2!#or+@RQ@}!#yt$QQ1Ff;!#o%%!&J+%@~!&;S32!$Gt%!sX'>!t/,!&U;$A0f4!#}<&!$Ft,A0O2f?!s:$!$G\'@9fC!sJ+!#M|%f<O2fE!$GV17f9O!$GV'!#qP&?O2SA1fI!s:/>O2SA2fK!#f%%5fMO2Q@;!$H3%@!$I50Q!$H+$?O!vF1>!&DO$A3!&<}$1jf?!$H70?!$H7&QA3!%'#$!$H5v!#^<'p!$H;u!s+$I!s+$J!s+$K!s+$L!s+$Mf0Q4GQ4bQ4gQ5<Q5@Q@Y!v>&!,:z'A4!$LE$!#cS$57O2Q!$Ho%!#~-,<!$mk%!#tz$!&8/'!2D<+!'6U'!0Og+!$I9-!$IL$Sp+02?p+02Cp+047!#uT+p+04Wp+04Xp+04ap+04ep+055p+06Jp+06N!$IJ%!#OF$!#u}~!#u}~!#u}7i4N1!s1$4N!#v&2:xO2SA5!{#%!#v&0A5!zq+!#aD3R!#aD0UQ;}!%YJ/!'=A%Q41fW!%Ea%4!%EZ,4!%ES~!%ES~!%ESx!%m1'rO3SA6Q8]QA6!#XcApB!%YX0!%w3$0O2SA7QA7!%Yb+!|[+O1SA8!sc$!%Ei~!%Ei~!%Ei54!%Eb+4!%E[,>IQ24!sC'SA!%Yj&!s<+}O2SA!%Yj&IQA9!s+$!%Yj$IQ>I!%Yj&I!%E;D!{L$!#t@&1!%Yj~!%Yj~!%Yj~!%Yj\!$5%14eO2SA;O3SA<Q70Q!%Yp+A=O!%ElC!#HaE!}++SA>!sVAA6!%Yp^!}c%!uD$?!%Yz$A@!#@',!$3?%!~'$AO2SABQ24QAA!$:m2!~>1p+04a!#uK~!#uK~!#uKp>DQ:O!%6FET!#uKAU!#;,0WQ;|p+03S!'41+!$38%VO2Q?1O3O1!sj4W!sj1XQ;{!#;9~!#;9~!#;90!&K8sG!&K8$AC!~$+!#Qq98c!xw$!#NfC!$=<'1FQ7Jf1O2SAD!#IX%1!#IX0!#Gm2!$;a%!%Zl+!1Q~$!s5+p+06N!%@C~!%@C~!%@C7`!{;4>!{;=X!{;1[Q;z!#D-/!'lx%Q:Gfe!'EN&!%OH+Q:G!'EN4GO!'EN$!%Ji'!s1%Q88Q41!%?k$AE!%@F+4!0t$'G!+fv%!sI%F!sm%!s6+G!%=D,AHQ7{!sA,I!%@L/A!'DM%AG!&gd0AJQ8?!s[,K!%@R/!s[%9!s[$!%<l-ALQ8B!s[,M!%@6+AF!%<W-ANQ8E!sN,O!sN-GQ4!1&k+AP!s_$!s=$22Q<HQ<LQ<MQ<OQ<PQ<RQ<SQ<TQ<UQ!'Az1<WQ<[Q<\Q<_Q<`Q<dQ<eQ<gQ<hQ<jQ!'=Y$!'=DR!%<vL9_Q<{Q=0Q!'3k~!#@>-!#X<A!'/k3!',_9!#o7&7Q=V!'/`<!#o@D!''<D!%3a~!%3a,!#`^%~O2SAQ!#K-%R!%3o1SAS!tZD!'#irAQ!#BO'T!u>GAQQ!#D-$U!#o#l!tR+!#CxA!tA%!&Jz-SAV!vP+=x!#avp!&Gl@!{>3|Q=~!%$i/6!#U$$!&ts?eO2SAW!#_f,!&ti$AW!&HI+!&rq&!#\`b!&rn6>;Q!&rW,!,<n-!&r\4<p!&r\=!v}$!#ZO~!#ZO+`O4pB213z!s+$!&rMA!s+$!$}_~!$}_i!#G~O!%gMGZ!#G~A[!#>}0]Q;yQAEQAHQAIQAJQAKQALQAMQANQAOQ!#;D1?RQ?TQ?UQ?XQ?YQ?\Q?]Q?_Q?`Q?bQ!%Q#$!%Pj~!%Pj~!%Pj9!$-D2j!%N>2=D!%OJ+E!%Og2=NO3SAX!%OM,QO3SAY!$+z'8VO2SAZ!t54g!sp'!'G=&!'Eo'AX!'E['!sf+[!sf&!s/,Z!$-L2!%NcJRf8!#<b,!s2;!sa8S!sa>!$-V/k!sO;!%N5<Vf8Q=Q!s}2!%N,g!%L6F=m!%Ksh!#=~D!#:v,!#>Hg=p!$/+Cs!%IN~!%INH?t!#~,[?zQ?x!sd-!%BM6!#yNn!#yB<!#3XJ!%A@-7O2SA\f9O!%A@0@4Q24f9!%A6>!#uN%Q>1f:!%A/2QA\!#?R%7!#?R%]!#xr3!30V$QA]!#?Y+!#x{$=Q!%AY&@7f!#vQ$!#Tf$;!%AO1A^QA^!uA,<O2SA_fB!#xe1;!tm$2!%Ag&>7f;!%@x-:!%@x';!#wg0;!%@x':!%@x$A`!#wie!#wQS!%@ZB@=!#vQ%@!%@6+!#B/4!%@9%!%@7'1!%@<:^!#B8%!#Ax$!%@,~!%@,~!%@,rYO2SAa!y@%!#v$1a!%?d<]!#@y0^Q;x!%?d,!#{0,eQ41p+01d!#ug~!#ug~!#ug1>ZQ!''c$g!#hp/_!#^s~!#^s~!#^s9!$[R~!$[R~!$[RsA;!#zPA!$_s%4e!'&]~!'&]~!'&]:!%A6f!$S>~!$S>7>gQ!'$%b!'#6~!'#66!#xC$!#[;E!&~eB!so&!&~eN!$IwD!&|]J!tK%!&|J~Q29QA?!&|@2A!2hm,>uQ!&{x-eO2SAb!&{xZ!&{k&!$,?+2Q4dp!-sQ/p+01lp!&{u~!&{uypB!$5{H4B!s+$!&zm%!%E|~!%E|~!%E|~!%E|,!$&E,c!$&EFA<!~Q,!%E|KA7O2SAdQ24QA7QA?O!%Er'Q!$4u~!$4u~!$4u8!%EmOYO!%EmW^!&o|2;w!&o|0bQ;v!#xP/!+Yl%Q:Lf\!#xP&LQ!#xP+L!#xP4L!#xP%L!#xP+L!+>U&p!#ux%e!#xP+9p!#xP/!sI+f!sm%!s6+g!#xP-hQ7{!sA,i!#xP0g!#xP%g!#xP1jQ8?!s[,k!#xP0g!#Qy%g!#xP1lQ8B!s[,m!#x$,f!#xP/nQ8E!sN,o!sN-gQ9p!sN,p!s_$!s=$!#xP~!#xP~!#xP~!#xPT!'~6D!#we~!#weO=aQ?~O3SAq!&+K:!'kUTp!#t'~5>!#t'0!'g8rQ!'f/~!'f/6pB!#rT~!#rT~!#rTg!&JtGa!#rTAb!#9;0dQ;uQAeQAhQAiQAjQAkQAlQAmQAnQAoQ!#5H1!#rT~!#rT~!#rTZ!#qB1!+7y4!#r+%!s2$1Q!5r}$2!#rJ%r!+810!ss4!#r-'!+:+&ArQ!#rn&!sX&!&APTQ!+7P=!#qk-=T!#pn,=W!#pOP!#7:~!#7:I@0!&<Q~Q=m!#p;B=p!#p;~!#p;Is!#p;_t!#p;?!#:dw!#p3R!#:v1@W!$/t3!$i;'4!&1Q+!#oD-!&2-&2Q!'}C'>6f@!#nZ1:!$hA%B!#nZ':!#nZ-9!#nZ':!#nZ0:!#nZ$>8!#nP_!#<q[p!#nDG!#n;;!#n6>!#=f$!#n6~!#n6~!#n6r`O2SAs!#n67s!#n6<d!#<[0eQ;t!'I,59p!'I,~!'I,~!'I,~!'I,D!#H\$t!#Wm'u!#WmAt!'Hz`5>O2SAvO2SAwQ24QAv!'Hz~!'Hz~!'Hzx`!#W|Xe!#W|3s!#W|0hQ;rQ!%Pob!%AW%2[!%I`12[O!%I`/9aO2SAx!%IXK!-e&$9e!%IM~!%IM~!%IMv9!%POCAx!%PO~!%PO~!%POB[!%PJ'9a!%LH$Ay!yc:!yP&!%P3%!%P$~!%P$~!%P$r!-k]$!%OuDAy!yY~!yY~!yY=SAzO@SA{Q@mQ@p!%O@&[!%O;'A|O2SA}!%O;~!%O;~!%O;9!#Ia+!yM3!&&?[@P!#xKF!%<h'!#ynf!&%2a!&\M2fO2O3SA~!%;2SA!#|=,!#O'U!&%H4@S!#zU$f1O2O2Q@TQ!&$e0;fO2Q!&$[&!&$Q&4!,D,%!#LZJ2Bf0Q!&$D,!#zP'!&$I~!&$I~!&$IN!%1E4;SO2SB0!vz&!#K3/B0!v{+!#B#3h!#B#0kQ;q!#rk-!-j=$:QQ:Qf~!#rk&QQ!#rk'>B!&$>~!&$>~!&$>B!+Im+!,zg%!wC$!$rO~!$rO~!$rO3FQ:Q!#wS+Q!'NC2:QO2SB1Q24!sN'SB!#Xo%!s<,}O2SB3!%/q$B1QB2!s+$3Q=!s/%1!%/q%B1!%/qD!yx$!#yD&Q!%/q~!%/q~!%/q~6pQ?I!#8~'!'LaK!2|W'>O2SB4O2Q!'LO4!{O'_!{M$+06!33Q/!%+z~!%+z~!%+ze!#QY$SO!+f?$!#pTCj!#pTAk!#6j0lQ;p!$&W/!,][%Q9pf]!'sU&p!#6j+9p!%A1~!%A1~!%A1vAtQ8]Q!#Zg'!%@{JAvQA!/`'$!'sU~!'sU~!'sUFp!'sU+p!%@i,LQ24!sC'SB!,ix%!s<,}O2SB6!%@i%LQB5!s+$6Q=2Q>LQ>L!%@i&L!#7vD!{+$!'sU&p!#7v~!#7v~!#7v~6pQ!'rNg!#cQ+B7!#cQF!%?_Q!'r;35>O2SB8O2SB9Q24QB8!%?B5Q!'r-~!'r-~!'r-s2=!#9/E_!#9/Al!#9/0!,V@'!'r3/!/>\/!s/+p+01C!3<6&!%XW'!#5d&!s8'!#I;~!#I;~!#I;C!/Ad'!#82~!#82~!#82;!x;+!#88&!s7-!#8>%4]Q24!sO1SB:!#8D$!sB3}O2SB;!#8J$4]QB:!s+$;Q=2Q4]Q4!&J-&4!&J-D!zB5!#8V%!wR+!#8\~!#8\~!#8\J!$$+;!$1B2!$1},4_O2SB<Q=G!'L|+O!,D+$B=!$1P3!$1NC!#dl%f5!$zS$2!$1<,!&&q-!sg8Z!sI0!s21!t+3!${d'!sM-O4SB>!s,%?!%IGY!%zd<7O6SB@O7SBA!$-BY!%y7<8O6SBBO7SBC!t&Z!%W<K!'LT$@vQ7wO3!'=k$!%W9+BD!$0o[=eQ=\O7SBE!sgD!#?ABF!%>9&7O2SBF!tk+!'f`2!$1nb!$EHI!#?l$!%qw&3!'=4$SBH!#@,'!s6%If!t}$JQ!'gp%9Q!%sp$Kf5!&Td$2!%Y+$B!%qu%BIf:O2SBLQ!':r$!sk$M!s@%Q24f5!&lw5!$0\V!$^z34GQ4gQ5@!%np5!&dr&!#=[-!%nA$!%n<2O!$G2,!#BE~!#BE~!#BEd?L!$5u$!#BEBn!#BEAoO4eg03fmSBN!#BJ$O2O6!s$[g03gNSBO!t1/!,tO%2Q<<O3O4SBPeQBPg03hU!t?$!t^'=Q>CO!-#V%Q;o!s/'!,sk&!,t6'!,ti'!,uS+!,ue'!,v:&!,ve+!sJ+!,wh'!,x=&!,xh+!,yI&!,yq+!,zX'!,{;&!,{f+!,|A&!,|l+!,}C'!,}p&!-#$&Q!-#['!-$F'!t^,!-${3!-&J&Q;2!#Fj&O3!s$[SBQf0O4Q!wQ+=Q>CQBQO4SBReQBRg03icSBSQ!-3h$!-3e%!6tR&RQ1SO3O2SBTQ!7Az$F!sO9^!sO+UQ1fO3SBV!sR<i!sR+WQ1uO3SBX!sR53|O2SBYQ1{O3SBZ!ss;20!ss+[Q21O3SB\Q5xO2SB]O2SB^O2SB_O2p+064QBSQBVQB_p+063!s4$XQB^p+062!s4$ZQB]p+061!s4$\Q5xp+06!t1$4!&B5'!tX+BTQ1UQ!,6L'@!,6Le=!,6L8!sh&!#c4+=O1O1!,6ICB`Q:xO2!-9C&!u+&U!u+&B!-#v$!sD2W!sD,:yQ;8!-$B$Ba!sO4Y!sO0!-1W%yO1O2SBb!sT4[!tC-7!sD&5x!#qN$O2O2SBceQBceg03j>QB`!xs&b!/d2$g03kFSBdO2SBe!/ik%BdQ1RQ:xO4Q3bQ!s=0^Q;0!s=6iQBa!s=6wQBb!s=520Q;7O4Q3fQBe!}8/SB!{E$geQBgQBSQ1F!'Ld$!x`$1!4\}R!s%~!s%0!4]2HSBhO1SBi!sPE!s$?SBjO1SBkO2SBl!#?P$!#Y=+ZO2SBmQ24Q1ZQ!sJ%nO2SBo!sM&54!vj$!|9&9aO2SBpO2SBq!sG&4dQ24!|L,!si%rO2SBs!t80!|_%!-0Q$B!4|b$!s8'Q1QQ!u`%uO2SBvO2SBw!sc&!+03+1!6%e4!3TY1!s%~!s%:c!wDE!s$cSBxO2SByO2SBz!vp/p+03[O2SB{!&v^%[!vf$iO1SB|O2SB}O2SB~!wK1!#4_&>!t%$C0O2SC1Q24QC!-3f&Bj!sA%2O2SC3O2SC4!xX'!#TU0!xX$C5O2SC6!#81$C7O2SC8O2SC9O2SC:O2SC;O2SC<O2SC=O2QBSQ4BQBl!%8l~!%8l~!%8l:!,=Q'6!%8g~!%8g~!%8g~!%8g~!%8gFp!%x2q6tQ?<O7SC>!#R8+!$NuB!&fk&!|E%?!#Qy&C@!%xQQf1Q?>O2SCA!&xL$!sv%B!#Ob22Bf0Q4B!zU~!zU~!zUDO!#Dj$oQC=!s/$mQBn!zi~!zi~!zi6!$aG>!#`D2GQ8U!#_x3SCC!#_{C=Vf6Q=R!%[?0!&dA36!$js+6!#_;-O4f!$FT'O4SCD!|W[!|D?!'w}-6yQ8`O3SC!'vi'BBO7SCF!#__\=\O7SCG!sg[yQ=mO7SCH!sgZ!#vME=o!uc'=pO7SCI!t9CB!uDD!,kT-!tOE@z!$ms'!$j4l!$j-7!{\A!$hv'5bO!-&n$CJQ={Q1FQ=zf:O2SCK!s3&<O2SC!#_#&!sP$MQ!$iE$!s3$!,YT&1Vf6!&Qm$CO!$i,K!$hsG!$hm6!&P-1!#Py+!#_:&!#_K%p!6JF&p+04Yp+04bp+04fp+056p+06K!$hi%@!w9$!#?J~!#?J~!#?J~!#?J~!#?J~!#?J6!$g1E!#ko'O7SCP!~:I@zQ7FQ!#?i'!#?fT29f0Q4?O2O2SCQQ24Q1Vf1!|]&RQBk!$&_0!#?u+=!{C'5:!#?v~!#?v~!#?v?qQC<QBSQ54QBp!#LQ~!#LQ~!#LQ956!$h0'+04Z!#LU~!#LU~!#LU~!#LU~!#LU~!#LU=!#41E!+7^%5O2SCS!$\@5!#M/D!$jM'!#49Y5!//H$24f!$n}$!#4'754!z~~!z~~!z~H!#4-%sQC;QBSQ4dQBr!#YY~!#YY~!#YY:!%kG0b!#4/~!#4/~!#4/~!#4/~!#4/~!#4/=A=O7SCT!#3U'!#X~VA@O2SCUQ!#Xt:d!yp~!yp~!ypI!~y&wQC:!s/$tQBv!z+~!z+~!z+l!&YQ,!,}cJ!t:&AD!,}V7!&Xs-`!&Xs0`!$\t$Q!#4]~!#4]~!#4]~!#4]~!#4]~!#4]=!4PoO!#g:+u!'6G'!#g4UJ!#A2&Bu!#A292!53}+6`!'[X$!z[~!z[~!z[H!#5H%zQC9QBSQ6]QBy!#AC~!#AC~!#AC1!+FO1KO!+FO~!+FO~!+FO~!+FO~!+FOF!#3YW!+AlJ!#3=/x!#3=KQ22Q@D!#3,%x!#3,0!+Ah+E!yf~!yf~!yf;!~g&~QC8!s/${QB}!#M+~!#M+~!#M+9>yp!%Q7&:!#?I~!#?I~!#?I~!#?I~!#?I~!#?I=@!#?IX|!#?I]83!#?I'|!#?I:!$3Y%4=!'?d$!zQ~!zQ~!zQA!#3V$C4QC7!s/$1QC3!#3V~!#3V~!#3V92!5P?+6!-@l$C!,6G$QCVp+06P!$4M~!$4M~!$4M~!$4M~!$4M~!$4M>H!#3kVC2!#3k]B4!#3k&C2!#3k>QCV!zM~!zM~!zME!#3g%6Q5xQBSQ4]QC5!#fE~!#fE~!#fE:b!$a@/f!#3V~!#3V~!#3V~!#3V~!#3VI!$rUPB<!,A7$!$r<>!$pND!$olD!$o2[=\Q!$nGa!-}JE!$6<,C@!$mdu!$5@CBHQBJQ1Ff9Q!$m%,;O2QBM!$ln$!$&y/!$4UY!$4O=]!$luPX!$4P6O!vC%!#7x~!#7x~!#7x4!$bK-!$bS/!$S[%g03lNSCW!$bU%A!$bUe>!$bU8[!sK&C0!$bICCXQ:vO2SCY!%eb$CY!yR$!$[D1CWQCXQ:wO2SCZ!sO&Z!sO=;;O2SC!%mF%C[Q9a!sO;<O2SC\!sO&\!sx>=O2SC!1T>%C]!#dw$!sO8@O2SC!/Va%C^!#Y1$!sO8NO2SC!%hP%C_!#MN$!sO8iO2SC!-`s%C`!#A2$!sO8mO2SCa!sO&a!uC'!$d\-!s$'SCbeQCbeg03mRQCX!$d_%5AQ2!sD$cQ3e!%j#%:vQBkO4SCdQ3bQ!s@0w!s@&e!s@3;;Q9aO4SCf!s@4<!sZ&g!s@4=QBuO4SCh!s@4@QBxO4SCi!s@4NQB|O4SCj!s@4iQC2O4SCk!s@4m!tP&lQ3fQCcO1SCm!zb3O3SCnO2SCoeQCoQ1SQ5xeQ5xeg03n[!|O&B!|Of?!|O9\Q!$k~1?O!$k~EQC!xp$peQCpQBSg03odSCq!$qw%!$n,&C!u,f@!u,9]!u,3@!u,GSCrQ3eg040lSCsQ45Q;QQ4:O4SCtO4SCuQ1FQ!u=-!sU$Q!sP&D!/y1%;FO3SCv!s^&wO4SCx!s^A!/xT$!s^%y!s^&zO4SC{!s^?H!sP&!z5$}!sP?G!sP&~O4SD0!sP?L!sP%D1O4SD2!sP?\!sP&3O4SD4!sP?c!sP&5O4SD6!sP?g!sP&7O4SD8!w2B{Q1nQ:OO3SD9Q7<O4SD!sc$;!$e/$D<O2SD=O2SD>O2SD?O2SD@O2SDAO2SDBO2SDC!$e4$!#4h$:!/l7%!0lt$40O!5AL%!$Xq~!$Xq~!$XqN!$XK,!$W>D!$V?D!$UxD!$UYD!$Th~!$Th9|!$Th~!$ThL!$TV$CKQCLQCMQ!$T-+jQCO!'vW%!#FOC!#FUG!$T+q[p+0!&lm$hp+058p+06M!$T+~!$T+~!$T+~!$T+b!~Z/!~~;!#_%}!$S;K{Q!5u[Np!#^]-C!%u4&CR!#72+!#^_7!$S$,<!#^Y~!#^Y~!#^Y;!%#[+jQ>AQCr!+&U$D!'Md%!#:O&DD!vC,O2eg0422SDEQCrQ;QO2eQ45p-0Q9l!#<-%CtO3g0437SDF!#<O-9h!sG-SDGO4Q!sl%DGO2n01!6YS$20101eQCueQBSQCxQDC!#<5,<!td+:;!&F9$!#<5~!#<5~!#<5=!#7W/!|P3!$l~0!$mf7Yf4!'aW$!+R3-4!s`24!%NP+4!$m`0O4SDH!#i`C!s=:!$jcEc!$jc&!#\'B!srE!-W]/!9P\&O3SDI!t237HO8SDJO8!#]IYATQ>q!#^/[!#>_F!+M<'DKQB@!#_B^BB!sd-=w!#?R$SDL!#?WX!%MYF?AQ5jQ85!#6B$SD!2ea%Q@VQ1FQ@Uf7!#Tx$@Uf9!}x%!%fp$4!&Pw%!#?F4SDN!#?OD!%Lf7b!$QP-!#?:/Q:;f>!#?,1O!#7E$!#7{~!#7{~!#7{1g044;SDOQ9u!#?,~!#?,~!#?,j!%+8I>!#?,^AQ29!-aw&!#>}8!%'v'8O3SD!x\%!#?#~!#?#~!#?#22!#?%8~O2SDQ!&c;&!#?%%Q!#=C+O2e!#>6%Cv!#>|6wO3Q!#>w:wO3SDR!#>w+R!#>w5x!#>w${QDB!#>w+1t!#T-+s!#>w~!#>w~!#>w=Q!#>k]!%f>,SDS!%fM/!s2-!'az[!#;BE!'#t+4!/oy+!}u'!#=K]=eQ73!#;R3!#;KJ!&Di/!#:P&!1l8%DTO2SDUQ!#;0'1FQ85f3!#:{-2!#:{8!#:l/!#3+$G!%LJ$sfP!#31$!~t$!#R-~!#R-~!#R-3DOQ1o!#:,~!#:,~!#:,~!#:,5?5!#:,bDT!#:,9Q!#9u~!#9u~!#9uO;8O2SDV!#9u1V!#9u7y!#9u6z!#9u=zO3SDW!#9u+W!#9u5{!#9u$}QDAQBSQ>LQ29Q:3!#9e~!#9e~!#9e<!{kU!/eJ,B!{AQ>[QB9!#B@8G!#B@/!yK%!#a@~!#a@~!#a@~!#a@~!#a@y!%NKJ!%{>&@1!-?B%!#6=]!/+R$=!#aJ;!#6D~!#6D~!#6D:!#I97{O2SDY!'+E/QDY!v5,!#6B+;H!#6B6|!#6B=|O3SDZ!#6B+Z!#6B5}eQBSQD0QD@!#I9,j!-`W%1rO2SD[!'uO$D\!tp,[!#IO~!#IO~Q5g!uO'!uc&2~O2SD!7S_,D[!#Dw0!#a{P!#J9;!#I{'!&1/G=Q!&1&3!&0[$!#J9~Q22QBFQ7o!#J9oAT!#_K^DK!#_K0!sd:!&/OD!#y],!#`7&O!&-o~!&-o&7s!#L%/BIf6O2SD^!s3&8O2QBLQBM!#L<+5!#`9;!#LN>!&-&I!#`B<p,1GQD[f5p!&,s%4ip+059p+06N!&,x~!&,x~!&,x=`QDOQ2~!#>9~!#>9~!#>90Q!#>6W!6oFJ7p!#>'O!sY$zQ29Q7r!#=s3!$wi+IO2SD_!s_$!#M@~!#M@~!#M@IEO2SD`!#M@1`!#M@6;G!#=|6~!#=|=~O3SDa!#=|+a!#=|4D0!#=|$2QD?!s/$]Q29Q@H!#M@~!#M@~!#M@5Q7qQ!6|N,6M!$~]~!$~]~!$~]~!$~]\!#4S~!#4Sj!-'J$!#4SU1jf1!,}A$!#4Z2Q!#4M~!#4M~!#4M9!#4K7AO2SDb!-#|%!#4K&b!v/,!#4K,L!#4K5D1!#4K<D1O3SDc!#4K+c!#4K52!#4K$4QD>!$,U,G!tZ+:F!$,U~!$,U~!$,U@Q!$,O`!-7v$!%t1/3!#mZ~!#mZ+AR!#J<p>m!$&a^!$+Z/!#IP&!#ILP!#I@'!#I72!#mv+!'/_$!#I@/>vf4O2!+/m%!sN%3!#I0>!#H|5!#Hp&!#Hj%!6A:-1SQ:FfN!$%z&58!+/X-!#ni~!#ni~!#ni041!#_]~!#_]~!#_]jT!#:xHA6!#_R]UQ29!,1p&!#fV8!%Tr0dO3SD!6mq$!#Hd~!#Hd~!#HdIYO2SDe!#Hd1e!#Hd7\!#;?63!#;?=3O3SDf!#;?+f!#;?54!#;?$6QD=!#;?,L!#;?+K!$An~!$An~!$An`!$@a~Aq!#:Z?!$<h~B9!#95+!$;ywKfA!$;y~!$;y~!$;yGQDOQ9p!#qa~!#qa~!#qa~!#qa5At!#qVb!''X%!#9&4!$$m~!$$m~!$$mQ`O2SDg!#8m1g!#8m7c!#8m65!#8m=5O3SDh!#8m+h!#8m56!#8m$8QD<QBSQ>I!tR&!~\+;fO2!$${~!$${~!$${yA>!$${RA!%o?9g!#AK2!sk$!$$}~!$$}~!$$}~!$$}~!$$}y!#HFJ~!#HFb1jf!}^-!#6I6!#H8~!#H8~!#H88!#6G7SO2SDi!#SI&!#6G%i!v5,!#6G,g!#6G67!#6G=7O3SDj!#6G+j!#6G58!#6G$;!%DI%1FQ!8dy$!3F]%:O!tV+!u4&!$yG$2SDkQ!8I}%45QSDl!tQ+2!&yY%7<O3SDm!#7$~!#7$H!#ev~!#evB!'EUg!0K|+Dn!$3JI!-m{%!wo$o!$3U2!#f}G!'Ek$D!}`,!xy-!#ta3!$:X%!#mm~!#mm~!#mm8BSQDkQDm!#rc~!#rc~!#rc1!z{3!#d=%!{$,!$IG?4Q70QD!&UO'!yU:QDk!'xK~!'xK~!'xK8g046Q!#51'1oQ2]!#E#~!#E#~!#E#tDn!#>4HSDp!#E&+DU!#>$4SDqQ!$Fr~!$Fr~!$Fr~!$Fr~!$Fr~!$FrQ?5Q6|O3SDr!#:F/SDs!yvKt!#TK/1jQDT!+fp$DuQ2>O2SDv!z47w!#T\~!#T\~!#T\9Q9_g047`SDx!+;N+]!#E-%!3ev&!v5$!+4i,DxQ4kQ29g048:!+;P7!1nZ'!#;P~!#;P~!#;Pn!-IN%!3yTCD!+4u~!+4u~!+4u9SDzO4Q!3x#'1oQ!3wj,1jQ1oQ<!|x${O2!3l<$Lf1g048\SD|!s[-mQ1<f1O2SD}O2SD~Q24QD}QD{O2SE0!#K,$!s<+!s~%!zq$E1O2O2SE2Q=1QD~QE0!sM4!'Xs,GO1SE3O2SE4O2Q=3QD~O1!'YI@D}QD}!'Y=%D}O2QD{QE4!-|K9j!-{UD!sJ$Q2!1yZ61j!1yZ8Q1oQ1o!-o<&oO2SE5Q<>QE3Q==OBSE6O<O6f0O4QE!$9R~!$9R~!$9R2!#oM8!$'P'!&wu-E7!#obC!#MzU!$hz$!-\>I8`Q7FQDr!#Ma'!#OE_!&]?$!/v[+E8!tLG!+RG,!#qGH!zs'!}:$?7!-Ij$4!7lK$?7!|m&9!#U:+f1!7l3+@RO!%v453]f0!~%&TO2p,1SfR!#a<~!#a<~!#a<8i4O3Hx0pB214O!}\&!4,[%O8!%eA2Q!$\G$1nO2SE:!#Zf+Y!#Y62!#Y'&Q!#X~,1UQE:O1g049CQ1VQ:O!9Bh$1!#Y:%!#[J%!#[&/D9O4!#[R4:!#[R=:O3SE;!#[R'E;!#[R5;e!%g{7O4g049c!%U{/bQ3c!t%%O2SE<QCtQ3bQE<QCw!s/'z!s/'|!s/'~!s/&D1!s/'3!s/'5!s/'7!s/':Q3fQE<!'QK8SE=O4SE>eQE>Q:RQ3cQ3cQBdQ22O2SE?!4-K$E@QE@Q3cQ!s7$p-0f0!sM+p-0f1g04:lSEA!2aB&eQ1=Q5A!+,q+!%_%$I!%_%eF!%_%8cQ!%_%1F!%_%Ff1O2!277$f!25R$4P1si4Q1kn200113r!8wN$14P14Qi4R1a!s?%4R!s?&3r13tpB014RSEBQ3e!vB%Q3e!v=%Q:xQ:9O4Q2]O4SEC!w\$@!sN7~Q1eO4!+[_+SED!sS<;8!sS4E!t$=xQ:M!tP+F!sN={Q2h!sN+G!sN?1y!sN+H!sN@n!sN+I!uC=E!uC4J!sS=AQ2}O4Q2PO4SEK!uk@O!tK+L!sN?!uk-M!tF=Y!ts4N!s{?!v@-O!s{=`!s{4P!sS=SQ40!s{+Q!uH@=!sN+R!we?5>!sN+SQ3fQE@O1SETO3SEUO3SEVO3SEWO3SEXO3SEYO3SEZO3SE[O3SE\O3SE]O3SE^O3SE_O3SE`O3SEaO3SEbO3SEcO3SEdg04<1SEe!~|&!-X@$!2S{%<>p,3FRf!#C2%<>O2SEfQDz!#Bt~!#Bt~!#BtG!#B_D!1{\aC!$jK,@z!#i<&9O2SEgO3SEh!#C'G!sf%EhQ6|!01B-CE!'<Z$Ei!#AvX!'6m$1O2SEj!#L?&V!#Ab$SEkQ!%Y>$!t{%l!#>B'ElQ2GO2!s1$k!sQ%m!#B0:!%`w+!%`^$3SE!+w$$!#uX~!#uX~!#uX2:Q!#<ZCD!#<ZeA!#<Z8^Q!#<Z1A!%t]GEo!%[V$Ep!1s/-O2SEqeQ!s&':RQE@QEBQEDQEcQ!#3;'1jQ6!0%3$SErQ1jQ1VQ6JQ6@O!/<G-EsQ:<!#Yq'4k!#6X'1SEtp,4FRsd!#3p%EtO2SEu!#Z$~!#Z$~!#Z$t!/?{D!#^;,!w9+!#Z:~!#Z:~!#Z:9Ev!2Y[$!9YI%EwQ!2bE&!s;%!2bF&!z6$2F!sP-x!,N=,Ey!2Y[$!sB'z!2bH/Ex!#[5$Ex!2bE0E{!2Yc$!s\'|Q!2b;-!s\%9QEx!,N?0E}!2Yc$!s\'~!2al+6@!,N@-F0!2Yc$!sO&F1!sO,Exp,1S!sP,!sa%2!t:$2!2h}%1rO2!v'+Q!2hg'1rQ:;O!2h\&!t$%3O!2h\2!sc$!uz/F!&Vo$QF3!uz0!2hQ%!t:%!us-!sU%9QF3Q!2hF5!sU%!2dZ';!0d21!sH4F3!2hF-:;!s:&!ua%!9\T&F4!ud,6H!xh-J!ud%!sN+!0An,SF6Q7{!sA,7!uj15!uj&5!xf1F8Q8?!s[,9!up15!up&5!xe1F:Q8B!s[,;!xd-J!xd0<Q8E!sN,=!u|-5Q6H!sN,>!s_$!s=$2!0g3/43!#T$%SF?!0g3444O2SF@Q!0g3-F!1:a&Q2F!s3,!t9,AQ7{!s>'SFB!0g32!/tm&FC!vN&C!$%d/SFDQ8?!sL,E!0f~2!1nQ&FF!vY&F!vY2GQ8B!sL,H!0fq/!/uc%!va0IQ8E!s?'SFJ!sV,>iQ>h!sN,KQ1kQ!1oH&F!0aY$!-wb,9!vf+M!v`$!,I5|!#:SR!#u;D!$P;'!$P>2!s%2!&J\2N!'\v,!+=~$!8TZ'N!-;`2Q!,I4;!2[,4!-=f'GO3SF!sq6!#;V$O3O3SFO!#d<2!s+4!$i<&9!s6&=Sf9!$hu-!s?+!sE&R!sE/!sQ2!t-7=Q!sW2!s=%?n!t54!s4-SFP!-S|?!sl+k!sl=SFQ!/Dm'!tY&V!u2=O4SFR!$W}Y!2ZWm3\O2SF!'DY&SFT!,J$$8SFU!$kHC!$YjYFQ!%rA'SFV!u@C?s!#j$Aq!sx2W!u5%X!u5Z!/9QVDI!1vp2FY!$#2H!'e#%!-X_-vO2SFZQ=fO3Q@g!0eR$!sG%!+Cb$DIQ8_O3Q?qO3SF[!tB'8SF\!uiZ!wKE!yeL11Q!:_3$SF]!#RUGF]!x,0!u?%^!u?[Y!$'HNFZQ=b!v~9`O3QF]O3SF!0_Y&O8!v{~!v{KmO2SF!#q/'Fa!/N#$8SFb!vO~!vI&!vD56yO3QF`O3SFc!vDL!|mWFS!|m4d!t6C!,WPD!$y7:[!-G]0!w{W=vQ!0d{-71O3SFe!#[MMFe!~Y%!%j~+v!s/'n!s{$_!wD%@gO3!0t`+7SFf!%~o%Fg!s,%h!&?Wl!/D24!&?iU!s%+6WQC!'CC%SFi!#I2$f<Q24f:!#I$1jQ<I!-H&+Fk!#Dn&VQ>3!#Rz+!#JS'f5O2f;O2SFl!#D\+m!#J;%!0dm&!t01nQ!s|,jf8!2Y6-1rf6O2SFof<O2SF!,v:'!sv&A_fA!#M7'!sk'f:!sc,7O2SFqf=!#Nd,!/D/-!/Cq+A`Q1jf!4o3%Fr!#_q'Fr!uZ1!sN$Q1Vf<f:!#Z,-O!,4Q<!s++SFs!sGApB!%IxB!/BQ:!&Cq9!07/$X!07/$FtQ24fc!#M4%!0#7%fUO2SFvQ24f!<OB%FwfUf\fc!%$y$Xp,1SfVf]fdfSfZf[fafbfhfip+04Sp+04Tp+04UOGSF!5,I$D!s+$!5-Wv`i4S2r!#Yo$Si4T2q!s2%TpB213!|c$3!|c$3@!s+$A!s+$B!s+$!,rF~!,rF~!,rF8!#dB?Eo!2#i8O2SFyeQ!s&'!#b\+EQEb!#b\+ErQEsQ1t!#b9'!#b++EuQEvQEwQEyQEzQE{QE|QE}QE~QF0QF1Q!#YD4!:A0%!#V^+1o!#V^+1s!#S>$!:AU&Fz!#YD0!sc'!#VX/z!#S0%z!#3L/Q8?!t:,!#VR-z!#Rw%z!#YD3!sU+!#U|&1s!#YD1!sH4FzQ1o!sH+1s!s:&22QF4QF6QF7QF8QF9QF:QF;QF<QF=Q!#Vm1F?QFAQFBQFDQFEQFGQFHQFIQFJQFKQ!#SQ$!#S<~!#S<~!#S<E!#QX,!#N>D!#LsD!#K-D!#HeD!#Fn~!#Fn0?4!#Fn$!#FU6!#>j~!#>j`FiQFjQFmQ!#=@31nO2Q!#=+,!#;#~!#;#4Q!#9h~!#9h$pB214Sp!#9\~!#9\~!#9\~o!2/v8O2SF{eQ!s&'!#9\+FQEaQ!$%O3N!$%O/!$%D~!$%D~!$%D~!$%D`@NO3SF|!#LjN|!$%9'!$%'Z!$$y'!$$p+MO2SF}!#G}+}!$$p$!$$f:Q!$$S~!$$S~!$$SSEp!1}q-O2SF~eQ!s&'!|L,GQE`!|L+p,!2qu&!|L-s!|L~!|L~!|L=!$a8>!|#9!2L#B!{G%>{!{G+!,weR>~!z~&>!z~&!,wY~!,wY~!,wYM!#K0A{O2SG0!/1z-O2SG1eQ!s&'!{&,HQE_!{&4!5Q9$!{&~!{&~!{&w!{#A!2JH7yO2SG2O3SG3!#86MG3!{m\!2JP,!tJ$4!#7~'G4!{~~!{~~!{~nG0!-GA-O2SG5eQ!s&'!{s,IQE^!{s5o!{s~!{s~!{s{!2ROB!$qs$!z}S?8Q29QE9!zd~!zd~!zdmn!zd06eQ!s&'!zd,JQE]!$??0bQ1e!#d9$1VQ6fQ6b!#d5-QD\!#[~2g!#[~&!3kX%!#[U/!s8%!$36'bO!$8x%!:cM%G7!#[W/!sf,!#[X-G!:gd%G7!#[X2!t>-!#[Y,!sV%9QG7!#[Y2!sV-!$3$'b!#[Z0!sI6G7p!3kE,!sX$2!t'$2!1ut%!#^?0!1ut'1rQD[O!1ui&!uf%8!#^?0!sc'!ue0!3Ay%G8!#^?3!t:+!ud/8!ud&8Q!1ui5!u@1D[Q!1ui3!ub28!1ui-D[!s:'!$8]$d!ua26d!xJ-!-eZ%!:gw&G9!ua1!sc'!ua09!ua&9!ua4!t:+!ua/!&oF%G9!ua4!sU+!xF+f!ua2!sH4G9Q6d!xD,f!s:&!#`P~!#`P~!#`Pl!#R7%!$4/$!1ql4f!/JT5N!1r{,Q!$4++!1t,4!1rF$dO2SG:!$5n2F!s/'?i!-W?'!$4t'!1sN4!1u^'!$5i'!$5`+NO3!tW+!1u\>G:!uC+!1s~/!ui2iO3!t`9!$6X+!$6UK;!$4X+;!$4X/;!$4I0S!sE/!sQ2!$6U7R!sW2!t5&l!sb24!t^:!1sc$;O2!sV1O!/LG:!uF4n!uF4!t\,!$6u&=Q!t+3!$6`Z!1srP|O2SG;!1sr;4DO2!1so+gO2SG<!1so~!1so&FT!$,8%!#hnZ!$7DDxQ!$6o$!#ix~!$5~1G;!1nH$!$5s&!$5Z,!#kp~!#kpMG;!1v4'!$3G~!$3G&Fa!0WK$!wK~!wK$!{H%!$2KM!$1]~[Q!1rOcG<Q!1rO7!$0T&!s$5!#pft4Fi4U5__x!:C>$4Up!#p{a!s%%!1n76;!1n77=}f!;4u'!$1=%?Q24f<!#Ai0!$1--!1m}$C!#I-/1jQFo!$/N/!$1$%9Q24f=!ss;jf9!1no'Fqf>!sf4A2fD!s^4f;!#DF'f8!0Mp%!s]'@!9r-+SG=QG=!sl$1fHO!/T]&?Q2!;C7'Q1jf<!$1'$G>Q@!'?I+@<!uS1G>!#Ky$f>f<!$1-R!s+P!#u6Y!0Lb$4Up!$1C<FtQFuQFvQFwfA!$0r/f@p,1G!$0t%F!$0v?p+06^O!#Q<$!#v6~!#v6~!#v6~!#v6~!#v6'E!#v68G?eQ!s&'!#T1+KQE\!#[o-!1mq%Q2PQ7Wp,3FRg!$km%7W!&N{~!&N{~!&N{3!$kje7w!#8f'!$kjD4_!/PP~!/PP~!/PPY!#am~!#am~!#amG!1c/C!:M[$!1c/Q@G!#9R&F!:MI$!1b{~!1b{~!1b{M!#4wAAO2!1<y-O2SG@eQ!s&'!#4r+LQE[!$+&4P!$+&~!$+&~!$+&~!$+&mDoO3SGA!#rrNA!$+&vOO2SG!2&E+GB!$+&~!$+&~!$+&vO!#kK/CeQ!s&'!|L,MQEZ!|L5E!|L~!|L~!|L~!|Lh@!$5BN@!$5Bv2hO2SG!2<6'QGD!|>~!|>~!|>x!$,>1EeQ!s&'!|>,NQEY!#tc/5m!#tc/=Q5m!#R[/:G!#tc2z!#tc+!%7U+!#oC0!s=,!#oI&!s|$2F!sW1SGF!#oO0!su1!#oU/F!#oU%F!#oU3!tR2!#o[-!$}P%GF!#o[3!s[2!#o?&5m!#oa1!sN:G!u@,!#U'+m!s@&22!0Rd%!v314!v,-:!th$F!sK'SGG!v#14!uy7!0RP%GG!uy44!us7!&g;%GG!us44!uE3:F!um2!sH4G!0R>-!sV$!s:$!ua%!;g[%!#u3,!#Wk+Q6=!#u3%!;h$%GH!#u31;!ua6H!ua&H!ua4!t:+!ua/!4g#%GH!#u34;!u?26=!#u32!sH3GHQ6;!#\8+=!s:&!$V]~!$V]~!$V]w!#nQ$!%#?,!$~^3!#oJ&9!'qi$9!#nyP!$WCf!#g8a!$z]51!5$]$2SGIQA;!#km~!#kmdIQ=r!#kmS!$vk~!#he$I!#k,:!$r4$O!$ZE~!$ZEd!#gO,AW!#;k,!$qF+!$Zf440!$Zf~!$ZfB!#dJ1!#dH-!#:`'!$nAG!wD$!#dD~!#dD~!#dD~!#dD~!#dD'Y!#dD9JeQ!s&'!#Cj+OQEX!#M&4J!#VP~!#VP~!#VP~!#VPm!$JD$K!#VPNK!#M8u!$JT$!&o~+GL!#M8~!#M8~!#M8u!$J[1MeQ!s&'!|L,PQEW!$wX2:L!$wXh!4ML%!%Qv,p!#J2,KO!/|8&!#GO$N!%Qv1p!#GO5N!#GO%N!#GO3!t:+!#GO-N!#GO%N!#GO3!sU+!#J2'K!#GO1!sH4GN!/{x,!sV$!s:$2!$wX~!$wX~!$wX~!$wX~!$wX~!$wX~?~!$wX~!$wX~!$wX85>!$wX~!$wX~!$wX~!$wX~!$wX~!$wXS`!#C&9OeQ!s&'!#9\+QQEV!#9\+!#\T'4e!/CD%!#C/%z!$]>~!$]>~!$]>l!0?ZB!#3U$A6!#B&'!0?eRA!=Ke&A!&;A$!0?c~!0?c~!0?cI!{+B!/<#1O2SGPeQ!s&'!{#,RQEU!#K'4I!%#Y~!%#Y~!%#Y~!%#Yn1O3SGQ!#K'NQ!#q=v=O2SGR!#K'+R!#q=~!#q=~!#q=v=!|L0SeQ!s&'!|L,SQET!%#Y4p!$n`~!$n`~!$n`x!/x5B!#8H%t!$vj[A!0YK%QAv!$vY~!$vY~!$vYn!-wv,O2SGTeQ!s&'BN!zw%!-wAFg04=<SGU!#SG&o!&=P%ECQEdO3SGVO3SGWeQGWQ7;Q5J!&=E$GXQGV!$KN$GXg04>BSGYQ2Kg04?IQCmQ3f!&Hz%Bd!tu$3bQBd!5v:&MO1O1Q3fQBdO1!-wk$2!#zd$!-dr'!s//!>u;33SO1O1SGZO!-b|9!sx71!su1!s5'GZO1SG[O1SG\!s|%]!stD2!s}6G\O!tWJ!-gK42QG[!sd7!tI91!tR33W!saK!sg;U!sg7O!vgL2Q3VO!vZ$^!siI!v#1!s\H!s%1!wkF!tr41!uh/T!tA5!sp2!5,s'3q!t&@!t,21Q:8O1SG_!t,B!vq6!sm1!s8,1Q3\!st;!sz0!&;j'!t'9!z421Q!ts=O!6/H,!s$AQ3fg04@LO1O5SG`Q;mQ7<Q3bQ45!s/64:!s/<!sS0fQ45!tJ3SGaQ3bQ1?QBdO1Q5LQBdQ;1!$oV$!s<1!4Yu+Gb!sD/!s41!sR&}!sh7;>!s<8A!s<1!sv7;O!s`8T!s<8Z!svFa!sJFj!t+8_!s<8n!$qF$!s<&!xPESGcg04AQSGdQ3YQBfQCnQ4l!z/$b!&Cm\BO!&Cm7_!sK'!&Cm&BO!&Cm8O2QE=O5O7Q!#:B$edQGeg04B]p,2fxQ2KQ!zM%GaQGc!u,&E=p+06F!u/`C!u/9`!u/3C!u/:SGfQ:X!&Ew$Q3!82D%6DQ3[g04ChQ:|Q3^O1SGgQ!#;|+M!tC%!{B%3q!s4,x!sK-O!s=,^Q2P!s40Z!s40[!s40\!s40]!s4/:_!s4+;j!s/'n!s/'>!sO-c!s]0d!s40e!s40f!s40g!t/,0!s/'T!sF-j!sT0k!s4+Ba!s=-m!sK0n!sy,7!s=-p!sK0q!s40r!s40s!s40t!s40uO!#@I,!s$aSGhQ3bg04E1SGig04F7!,<c%2]Q;>!/,-$GiO1O3SGjQ2LQ;!u_&CcQ!,Hq'!,H`'!,HO'!,H>'!,H,'!,Gt'!,Gc'!,GR'ClQ!,G[12MQC2!/-j$!s=0!#pb%!sB8N!s=9O!s=9P!s=9Z!s=9[!s=9\!s=9]!s=8:_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=%!,O^6!s$c!t:$sQ;Q!s/&Cv!s/'y!sA'H!s/'G!s/'L!s/'\!s/'c!s/'!}n%sQD9Q3fQCs!~X%k!tG9!&qy$CsO2SGlQ!,I/$!sk%;H!u}%!s=0c!s=9\!s=9Q!s=9L!s=9G!s=&fQGl!#5m0QGk!tz&E@QBdO2SGmQ3e!s4%QESQ;n!sv&!s=/RQ;_!s=6QQ;j!s=6P!6?R+!sB4OQ;a!s=6N!sY>MQ;Z!s=6LQ;T!s=6KQ;O!s=6J!t/>HQ;A!s=6G!#8A%!s=2FQ:}!s=6E!t/>D!sB>CQ;1!wq&m!#:`E9SGnQBQ!#Uu%7;Q3cg04G=SGoQ5J!/JU$2SGpQ3eQ!s9,Q!s[$O4SGq!#U{%pg04HF!#Bs+7<!#Bv%!#E'4Gf!#Ca%SGrQ!/Ka&8QGqO3dQ7=g04IGSGsQ16f0O1Q16f1O1Q1!/D3$6f2O1!;kS%!$';%mf3f2O!s/&!4}u$Gt!#xC%!sI+!2Ly$!s/$0O2!sc%16f3O1!sA$!#xs%SGuQGt!sB&4O1!t$$!sB&g04Ie!8-<%3f0n20!&}7&12!s-%0i4V2b!/R{$Vi4W2b!%%`$WpB013tSGvQ!uM4GupB114V!s+$WpB1!sO$wf0Q1<Q3ZQ1UQ3YO1SG!619&3Y!$~]&!''h$Q3ZO!s1'GxO2O3d!0vo$29f6f5f4f3f2Q7PQGXQGV!s+$!#[S&!&fQ$G!&fQeD!s6'!#GY0aQ!#GY1D!#GY9!&fQ0Gy!/p['6f1QGY!ym7rO7f0O6ONQ!6aD'1Fg04JISGzQGyg04KNQGnO1SG{!6`i&44Q!''g$46f0g04LRg04MZQBfg04NbO2QG{O2O2Q4:O3SG|Q!/P;&!9e5%G}!/PG%I!6^x4!tM%OeSG~!'&j%EQGyQGnO4!6bq:G!#J:%E!6bq%!s@%f0Q!/LT$!u;$Pi!u;%H0O2O1g04QkSH1QGy!s_$g04S2!sG&2O!6oL$O!=H8%!v_$3O!6pH,1FQGz!xe&H!xefE!xe9b!xe3E!xeHH3Q!wp0!wE+!w<+J!w<8Q!w7+FQH3!w7@!8yh%6F!w79H3Q!w,%QH1QH3!sy&!vv9Q!6hSWK!tO&I!sx$SH4!6hV/b!<b30ZQ1YO4Q3gO3SH!/c4$f!6hrTY!6hr,H!x#&HO!6hr'!9pPAYf1O8SH6!sQ$!6i?1G!6i?`HO1O1SH!;&M'!6i?:!sN$O!6i??M!}T$H8!y21O2!s$=!x3$!6iB8!|72J!|7fG!|79d!|73G!|7I9!|7CL!|7BHQH9!|7@!7ew%6H!|7:9!|7/9!sy&!|73!ve0K!vefH!ve9e!sK&H7!vYE:QG{f1!vY51O!#>{$Q!y[3!vV0IQH:!vV5H4!v?+1!v?':!v?/:!sb&!v?1!#3HXO!w`&M!#3H%;!#3H-!#3+$N!#3+aL!w5&L!#3++!~_9K!~_aL!~_%<!~_CL!~_EQ!~_%=!~_h!zr+M!zrfJ!zr9g!~Y3J!~YGQG{f3!z{86!z{$!v'%P!~\BL!uU&N!uUfK!uU9h!uU3K!#50H>!#4D?!7lj%6L!#4D04!}''>!}'/>!sP%!}'3!vY5!'MH$!yR3!vP0M!vP&O!vPfL!vP9i!sK&H<!vDE?!#425;!v,+5!v,'?!v,/?!u>%!v,0!#40XS!wL&Q!#40%@!#404R!#40aP!vJ&P!#40BO!#40`P!#40$A!#40BP!#40DUf!7&&j!z]29!~8-S!~8BP!zf&R!zffO!zf9l!~83O!~8IB!~8@!7r/%6P!~818!{1'B!{1/B!sP%!{11!u}/Q!u}&S!u}fP!u}9m!}e'A!uqEC!}e6@!uZ+9!uZ'C!uZ/C!u>%!uZ-!}cY!7od%6!7od$SHD!}c5V!}cb!7og%6T!}cC!7og`!t-$1SHE!}cC!7ojD6!7ojl!z2+S!z2&U!z2fR!z29o!}13R!#>rH!}->!>||%6T!}-1<Q!0#y-V!uIfS!uI840!uI3S!#3THF!|:/F!u8%!|:0!|z/D!uN+=Q1U!#|k$HGg012>SHH!w{%21g04T5SHIQ!5B7'!{7%!sz'SHJ!'lk'!t,?!vU+W!vUfT!vU9!sK'HE!vIEKQGg!vI+!zi$UQGj!vI9!y0-!<kb%6V!y01>QHGQ!vS%VQ21Q!vN/U!vN0!|k%ef0O1QHJQGvQ!#c]'_QH!8t&&3^!#cU2_!#cU'HG!#cU/!#;Y&P!sM$!@M3'<!sj$dO3QHGO3Q7PQ1=QHG!~t$!uQ9Z!uQ&X!#5j%L!uT+@f0!uS&X!uS3WO1O2SHMO3SHN!uY&i4X1bpB014Xf1Q3_f0O6!tC;!$+6&W!vn1?!v+$!tA$W!tA3V!vn0Q7~!#8NU!945%6!9454!#8K$\!#8Ka!945%6Z!#8KB!945`6!945F6!945D6!945gf@!wS$!wJK!8#0%6Z!xi1BQ!@:''!w[2[!w[b!8#A%6Y!w[CX!w[F!#E_'BQ3pO2Q3r!tj&!s>-tO2!wt0!8#Z%SHO!sR5vO2Q3x!s>5z!sj&!u0+1SHP!sM5|O2Q42O!xM11OfD!#GM,!8$9_QHN!xL,!xC=!;#a%6Y!xC1A!~-,Y!~-3X!#3I$QO3SHR!xf7Z!xfYQHR!xg&X!t8/!#f^HQH!;-l%!y2,QHRp+06W!tZ&!=D98QHRO!=JP/QHR!'t|$!s[$!@>~+!s>$!s:$K!sR1!s:$!7T~0QHR!'vy%M!s>:!x]'A!zK$SHS!zN5A!zN$SHT!zQ0!;&A%SHU!sU5vO2SHV!zT5A!zT$SHW!zW,!sm$SHX!sP5|O2SHY!zZ8C!zZ-!;'%W!ye%BS!#?_0!#:V,!z4$N!yj7Y!|]%3SHZ!ypS!tD%HN!ys&W!#;P-O<SH[!yvINO8SH\!yy3Np+06V!yyBN!yy3N!yy%SH]!y|4NO3SH^!z#4!s=$_!z&8NO4SH`!z,8!sA$a!xQ0@!z0&b!z0$SHc!sD3!z3$d!z30!@g2$HeO1SHfO3SHg!s[3!z9$h!z9$SHi!sD3!z<$j!z<,!sv&kO3SHl!sS3!z?$m!z?$SHn!zB3B!zB-\!zB5SHoO2SH!uX$qO2SHrO2SHsO2SH!uN$uO2SH!t{$wO2SHxO2SHyO2SH!tq${O2f0QBSQHZQH{g04U2!z='!-U6$H[QHzg04V>!zR+X!yj2!6$T$6UQE5O7!sZ$\QHyg04W!=sI_6XQ1oQHMp+06T!$eV~!$eV~!$eV1DpQDq!,m,/OO!+k'~!+k'~!+k'9ieQ7PQ5AQ2]!s+$9Q!+=\$!752&SH|Q2>!#5v$3tSH!/AX~!/AXG!%2dD!xIItQDw!-5j/!xI~!xI~!xI=29QD{!':_$H~eQ4lQ1@QHMO2g04Y9SI0!#N21O6Q2!&d:%Q1of0O2Q24f0!x~+!sh'QO2!sU$2O2Q87Q5A!s?'!#B`,!#G7$2Q5!@l~'of2O2SI1!+:m$H|!#<b&3tf!tW$!t]/!sd%6!sa,1!tZ%1Q!+FT$Q!+FH$!ss'D{O2SI!#AG%!s;'!+E~%I3Q=1QI1QI2!sA,!+Eb%I1!+EbAf2f!+De%f2!+E_'!+D',I!/=u%!%4l/!$qg2!%Z6$DSf2Q6j!&ItE!&jbVwQ!,iL$?4O3SI4Q!50h-!saA8_Q7F!sg&I4Q6|!'I2,!$|p+!1Sx873!3-inBF!u,ZBFQ=f!u,/>m!$}BL!s2$!,GA6!z:%DT!{n,D!-ys$5Qf3!2l%%29!$@=%!zZ$@~O2O2f4!{@%1!$}b1!s2$!,G1+!sg'!9<g'f!'m5$f5Q4N!t6&!sH'Q!sH4S!sH2V!sH4Z!sH1!,6C&!sH-a!sH2}!sH4f!t42!:zn'!sI,p!sI$7!sr$!s$'!sU&57!sN,A!v3%,1Sf5f2!-9G-!%:|%!%9>$qg04ZISI5Q!$6`1!3cl%4!s>2p!$~@$!s>4!:VZ1!sC3Q!sC?!:<h/!sC2!0WB'4`!sC6!%9C+!s}6!9x=-!$8x$!s$1f1O2eQI5Q5S!s1$!z\$qi4Y2x!3n6$YOBQBSQH]QHxQ@lQ@qQ!4CZeZ!4CU,!/'h%25!0'3$I6!4CKBZQ55!#b<%!sX%7!4C<~!4C<~!4C<v!0-k'!&=C;I6!1q[~!1q[~!1q[BZ!1q['55!1q[$I8!yd:!y[$I7!1q[~!1q[~!1q[yCSQ!1q[GI8!1q[~!1q[~!1q[;I9O@SI:Q@mQ!4Au+Z!1q['I;O2SI<!#5Sf[!#5S,[!#5S'9aO2SI=!#5SB!2#}~!2#}~!2#}w!#5H$!2#}DI=!#5H~!#5H~!#5H;AzO@SI>!zm&A|O2SI?!2/tkZ!2/t2!#=;%!&OK&!#<f$@!2/tL!#6m%!2/t~!2/t~!2/tv!#=?E@!zu~!zu~!zu>!#6d$A!2%A%!#6S$BQA{QA}!z{dZ!#6Y,Z!#6Y'5!#6Y&C!#>HA!#6Y~!#6Y~!#6Yx!#>H$!#6YEC!#6Y~!#6Y~!#6YADQ@mQI;!#6Y%Eg04[Q!#hv_^Q1o!#]C/]O1O2SIFp+06\!#i0~!#i0~!#i0CU!#i0~!#i0~!#i0<SIG!#i3+!#hh~!#hh~!#hhE!x%~!x%~!x%=!#h]+IFO2SIH!#f|/!}E&IO6SIJ!#n[/!21=$H|Q57O2SIK!?^a+oO2SIL!#gx&!xw~!xwq!5Aq-VO2SIM!+J]%9Q25QIM!5An:XO!,O%3000!ynA!%v^2!#hv8!5AkE!/6y4=V!'5N&!#iTC!4P|a8`!4as$IN!+>p$7!5A;-IO!soA!6gB$IN!sV+!5Akg!3:0-!uTV!'Nn$!tc-Q!#ipA`Q!,VI-O7!%}C\!-yH/!#e>$!|o$Emf0O2SIRQ!6hM$EkO2SIS!$D-&f4Q!3Us/QD^!2;g+!-2?$nO2SI!,CA$Q1Vf4f!0dp%9f4QIT!zv3!#jK8!,xu0!+10']Q2S!02a$]p!+kn+1SfXp!0zs&Z!3;?~!3;?~!3;?<2`!w%&D{!#5S%UQILO2eQIHQ!#6%$V!#v8$Ci4Z3A!:8C$4Zi4[3A1!s3%[i4\3A1!#9/$\i4]3A0!s@%]i4^3A0!s@%^i4_3A0!%}^$_QBSQH^QHw!#hB%I:QI<QI>QI?QIAQ!#JR'IDQIEg04\i!#BzdIFQIGQIJQ!uJ%XO!3>4$!vi$4!vi$4!vi$4!vi$4^!tx-_QHvQBS!8bo$QHN!9?^6QHN!99J,SIW!s@1!93o'SIX!s=-!93p'SIYO2SIZO2!v1'!v'$!#9?/!#93+!&-W5!#6w9!s+$=V!/-o/1Q8Z!#6S~!#6S'6yO3SI[!s-&\Q70Q!1i=+I]!#yuIA;O3SI^Q70QI!&Sa&SI_!':rE!u8V!tt%!6+o+I`!ttG8_!65o$Ia!tt2bO!-B>Z>q!#7XF!?6o+Ic!'={a=qQ!?#B/Id!u0Z!#`bC!xt0!8,TA!xf%!1qP+If!vp\!tfF!xf-g!tfBa!tf2h!tf\E8!-kl1!sM9Id!sg>!sZ;c!s@<g!s@<h!s@<e!s@<f!w;<!}:9IbQI`O7!sE<_QI]O7!s$4!&[[c!-K6;!4f[0!?zi$Iif0O2!/:N&AbQIi!$$J&!sP+!%=o$Ijf1!sP,>xQIj!$$B%f6Q29f!7~O&Q24Q1Y!sN$!3pr'A]!13\%Q!3q,1E!1v$%!$%2&f6f7!+Nq$!s6$!sp$7!sC+7f8!s2+8!62j'@!,yM&1jf9!4kt$Ik!s|$Q1FQ>!$4{'jf:!3VI$Il!sD+!u]%IkQ1Vf8f7O2SImO!&+S&Im!s8%n!3%w$!sS'lQ!sJ'In!3qm$!s$3!#C%7!s+;!#CA=!$-r'4@Q!1A]%7O!$%f+p!$Iy&p,1Kf5f6p!1wh&Yp+04`p+054!,tF$!-pn%i4`!:R$$0!#RW$`i4a!s7&!#Rb$ai4!?4@%0!#Rm$bi4!?4@%10!s7$c!w_+p!4iu$IoQ1FQ4=!vm$<!s2$B!s+$G!s+$d!s+$g!w3,4F!@$,&QA4p,1S!vz-4f!sB-!u^+O2O2SIp!vz%SIqO2SIr!w2'SIseSItQIsg04^CSIup+06[Q2CQ:0!#]F2Z!#S#$vfr!#qld0!?0OF!#Q6$!?0O,!tFa6}!tF$!5El'2Q2BO1O1SIwO2SIx!t^F5`QIw!t^-!#B\?!#3I+!&/3>!#:@Pt!s@;73!#>f;m!sZ<HQ>q!#69&!#9T'!,qMJ!#5~%!&M&=1Ff1!3c:$1Ff3Q!7x>$!?km'!,r%7!}k%pB!&ha/IrQ5<Q4=QIo!$72$!>Br'4d!>BB$!|l%di4e!s6%!#Jd$ei4f!s6%2!s6$fi4g!s6%3!s6$gSIy!#`W0!x=9!#YP-!uZ/!xL~!xLf>q!s@;?<QB@!#;{+!xh,s!xh\B!3<g9!xq4f4Q1FQ?>!#TI$!xx'v!xxG!s+$Hf0QIqQ4B!y%17!2lt-4d!xm%!xc%!xY%pB213_!s+$!#a?/vO2SIz!#a?/!#5>%{O6SI|!#a?2IK!s+$L!#aK+9!+AB+9!+9B%!#aN$!5p~'!#aR$!#31D!s%5Q!#N|<[!y{Z!yGWB@!s@<B!s@;=\!s@<!tP<=!|%=!#D59PQIOO7!48o%!s$/SI~!#^^BIQ!s@;?t!s@<x!#OTF!#RD1=qO3SJ0!'k2$!&?d&!#_1-7!$ImN3^!}<BB014I!s+$J!s+$K!s+$L!s+$!51}K!}e/f5!#E~$1Ff7Q1Ff8Q1Ff9!#?{%ISQIRO2!#CR4SJ1!#\'&u!#G/$!$eq$J2Q5Qf<Q5Qf=!|F&!#GP%!1S1$J3!'d@$!|X$DT!su'!#Cy>!#34<!s+$!5,w>29QE1!}z%ILQIpQ4gQ4dQ4G!#3i1!#a$,5!0O2/!#3r5!v5$U!#3-/D{!t2&!5xn'IzQI{O6O;i4h3SAP!sa$h!s+$!#\N$_QBSQIWQIZ!#[7/ItQIsQ!#C/&:1Q:3Q1oQIvfn!#Bug!,S:$1O2SJ4!#C$H:1!#C$k!|F$J4!|3+!#BsG1jQ:!-$#$!#B{0IyQ!#7fF:2!#7f':2!#7f,J5!#7f~!#7fD!#4o~!#4oHJ0QJ4!#4a~!#4ap!#3v$!#3e8J3!ze$!#3[~!#3[3!yo$!#3[~D{!t2%!zh'!#3[,p!#3T8XQIY!#3T>4Q:7!#3T%j!#3Tm4O2SJ6!#3TI4!#3Tq6!#3TT4!#3T]5!#3T+5!#3T-7!#3T~!#3T~!#3Tn6!#3T~!#3T~!#3T44!#3T~!#3T65!#3T~!#3T%5O2Q!zh'!#3T@!#3K=9Q:<!#3K%i!#3KfEg!#3@I9!#3@pEg!#3@T9!#3@]!-+$+::!#3@-8!#3@~!#3@~!#3@mEg!#3@~!#3@~!#3@49!#3@~!#3@6:!#3@~!#3@%:O2Q!zh'!#3@?!$6o%H_eQBSQH`QHu!$%p/!9eu2!s:$!9jy+!#3~=MQ9u!#3~%P!#3~f@N!#3~IM!#3~p@N!#3~TM!#3~]N!#3~+N!#3~-9!#3~~!#3~~!#3~m@N!#3~~!#3~~!#3~4M!#3~~!#3~6N!#3~~!#3~%NO2Q!zh'!#@@[OQ41!#3@%O!#3@f!-hwD!#3@%O!#3@pDo!#3@TO!#3@]P!#3@+P!#3@-:!#3@~!#3@~!#3@mDo!#3@~!#3@~!#3@4O!#3@~!#3@6P!#3@~!#3@%PO2Q!zh'!#@@AQH`!#@<$aQHt!#@<0!:H<4!s=$!:@l'SJ;!s@1!:9}'SJ<!s@1!:3l'SJ=!s@1!:-9'SJ>!s=-!:-:'SJ?O2SJ@O2SJAO2SJB!$Cl1!#5F02GQ:@!#5F%e!#[,g!?\vD^!#5>n6|!#5>S!9]L%!#5>X=!#5>+=!#5>-C!#5>~!#5>~!#5>m!wO$!#5>~!#5>~!#5>0!xH$!#5>~!#5>3=!#5>~!#5>%=O2Q!zh'!#gHCJ;QJB!#3A=5>Q:D!#3A%a!#3Af?~!#3ACM!#3An?~!#3AS5>!#3A]A!#3A+A!#3A-D!#3A~!#3A~!#3Am?~!#3A~!#3A~!#3A35>!#3A~!#3A6A!#3A~!#3A%AO2Q!zh'!#3AD<QJA!#?\>hQ:G!#3A%]!#3Af=b!#M|H2h!#M|p=b!#?dTh!#3I]!1?[+:E!#3I-E!#3I~!#3I~!#3Im=b!#?d~!#?d~!#?d4h!#3I~!#3I6E!#3I~!#3I%EO2Q!zh'!#3ID=QJ@!#3I=1nQ:B!#3I%Y!#?dg!$4QI1n!#3Ip?!$4QT!@Nc$!#3IYH!#3I+H!#3I-F!#?l~!#?l~!#?ln!$4Q~!$4Q~!$4Q4!CT,$!#3I~!#3I2H!#3I~!#3I%HO2Q!zh'!#3ID>QJ?!#?l>=Q9p!#3I%U!#3If@1!#L/CV!#r|o1!#?dT=!#3A]I!#3A+I!#3A-G!#3A~!#3A~!#3Am@1!#?d~!#?d~!#?d4=!#3A~!#3A6I!#3A~!#3A%IO2Q!zh'!#r|Z1yQ:L!#38%T!#38fG2!#?[Iy!#?[pG2!#?[Ty!#3@]J!#3@+J!#3@-H!#3@~!#3@~!#3@mG2!#?[~!#?[~!#?[4y!#3@~!#3@6J!#3@~!#3@%JO2Q!zh'!$4>E!$4B$a!#s+$cQHsg04_cSJIQ1=QHb!&_^/Z!&_^eW!&_^84!&_^&e!&_^CJJg04`ASJKQGhQ3!$x/$1Q1UQ3qO1SJLf<Q3pO1Q7;Q1=QJL!&3a$N!uG&JLO!&]b&JLQ1=!s@%f0Q3rO3!yv$X!&_9-JLQ3r!&_9&!'Gz%!&_9'JL!&_9'3r!&_90HSf0!$qd$4N!vz$gQHrQ!vu&d!vu&JJQ!u<&t!u<&Hff<Q3t!u4+Hf!u4$Hg!u%&HU!u%/HO!u%+!sU&UO2QHT!tI2iQHq!tI'h!tI4v!tI&3xf<Q3v!tI+3xO2SJMO6QHi!tL&3x!vO0x!tL+JMQHV!tD2lQHp!tD'j!tD4z!ug'kf<Q3z!ug,k!ug%l!ug'X!ug0P!ug3XO2QHW!tI2nQHo!tI'm!tI4|!tI&42f<Q3|!tI+42O2SJNO6QHn!tL&42!tL/42!ug,NQHY!tD-44Q4;f:f1g04aEf!{J$!CfmC!Cf9+Q49Q7=f0O5O2i4i2Hr!t6$ipB0120O4!s$Ci4j3Hms!t[$!+Ec$9i4k4__rc!s:$k!su$ji4l4Hinv!s4$l!A>`&1!A>`$10!A>`'!tE$9i4m3Hf!tX%m!sSEn2HR!sR$n!sRC!s+$3!A@/1!sL$13f000i4o1!#5A$oi4p5Hacc!uQ%pi4q4Hac!uK%qi4r4Hsok!s4$ri4s3Hfb!s3$si4t3Hv!s3%ti4u5Hpin!sk%ui4v4Hsc!${q$vi4w4Hsc0!s4$w!&xZXA!&]I%?!&g23!;-@$@f!;-@`>!#6;%>!&\l+!;-@8=!&g2WC0!&f~B>!&f~DC!&xHhei4x3F4!6}/$xi4y3F7!sC$4y!ym?!{X%z4FL5!6~-$zi4{4FL6!8G$${!z}E|4FL!@yp$4|!sTE}4FL!@w^$4}!sTE~4FL!@vi$4~!sTD503FL!uv$50!uiD513F8!sS%1i524F1!@z$$52!t6E34F1!@{v$53!sTE43F8!s3$54!tdE53X!x1%55i563X!x1%56!s`E74X!x1&57i584X!x1&58!tqE94X!x1&59!sTE:4X!x1&5:!sTE;4X!x1&5;!sTE<3X!x1&<!uiE=3X!x1&=i5>4X!x1'>!t6E?4X!x1'?!sTE@3X!x1&@!tdEA3Z96pB215Ai5B3C24!s3$Bi5C3C!%WU$5C!s+%i5D3C!%W[$5Di5E3MZm!s3$Ei5F2T!s?%Fi5G3_!@}$$5Gi5H2A!u/%H!tZ'00!u/;I2A5!sR$I!sREJ3_!@}z$5J!sSEK3_H!v0%K!sS+!v]:!s+$7!sLCi5L2A!tM%L!sREM2A!tL%M!sR?2!tL&5Gi5N3SST!s3$N!t,EO3SPB!sS$O!uTG!vO-!sL?!vHlP3SSS!sy$P!sSEQ3RTC!sS$Q!vJCi5R3_!A+5$5Ri5S2MP!s2$S!t4ET2M!t`%T!v%HG!vu~!vu\U3Hsc!sy$U!sS'!~D=V2H!vt%Vi5W3HGR!s3$Wi5X2MF!s2$X!t@EY3H!BG}$5Y!sSEZ3HRD!sS$Z!sSE[3HR!tn%[!sSC!sF+!~K<\3_!A2N$5\!sSC!sL$R!sLHG!sLH!xr~!xr1!xE%]3HS!{g%]i5^3HRZ!s3$^!vCE_2H!#39$_!yS+0!t4;`3HszpB215`i5a3Hhc!s3$ai5b5R!@rz$215bi5c3C!sB&ci5d5E!@s>&5dpB013!wU8!#J%$pB214o!sn%!sg'e2SG!s2$e!s+%i5f3WG1!s3$f!w4%!vl%!vL2!uj<g2W!z}%g!x:He!sLC!wfEh2DA!t~$hi5i4Wlbs!s4$ii5j3HHI!s3$ji5k3Hfl!s3$ki5l3HFK!s3$li5m3HKF!s3$mi5n3HIN!ti$ni5o4HOU!#8q$o!uqEp5Hstrm!sU$p!z<Ci5q3H!#9H%q!sSEr3HH!~H%r!sSEs3HPV!sS$s!sSEt2HW!sR$t!sREu2H!#7y$u!sREv3Hsp!sS$v!x2Ew2S!#6e$wi5x2Sn!s2$x!w9Ey2Bx!sR$y!sREz3Rh!t3%z!zYHc!uZE{2R!sx%{!sRE|2C!sR%|!sRE}2R!uy%}!sRE~2C!sR%~!sRD603RxlpB0160!sSE13C!sS&1!sSE22Re!sR$2!sRE32C!sR%3!sRE43Cos!sS$4!sSE53Rt!}5$65!sSE63C!sS&6!sSE72Rt!sR$!#>rD682C!sR%8!sRE92G8!sR$9!sRE:2G1!sR$:!sRE;2G!s2$6;!sR?!#G3&3di6<3Had!sY$<i6=3Hpb!s3$=i6>2EG!s2$>i6?3P!AME$6?i6@3P!ALP$6@i6A3P!AM4$6Ai6B3P!AL]$6Bi6C2P!s?%Ci6D3HXL!s3$Di6E3HX!s@%Ei6F3HX!u%%Fi6G4H144!s4$Gi6H4HFR3!s4$Hi6I3HAF!s3$Ii6J3HDI!s3$Ji6K5regs!sk%Ki6L1Y!s1$!t>$3si6M2m!v_%Mi6N4reg!yo%No").
Qed.

End Walk.
End FXG.
