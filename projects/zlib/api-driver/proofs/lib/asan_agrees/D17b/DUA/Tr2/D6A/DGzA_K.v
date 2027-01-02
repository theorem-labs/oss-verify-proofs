(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 8a6451e5553bc8cbdaaf1f03a2dcb13d *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): the copy loop's head (+0x236c) to its
   __asan_memcpy [l1_blk]. On DGzA_1's kit, the EXTRA head (                     ), DGzA_9's spill cells and
   DGzA_J's loop spills. NEW. *)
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
Ltac2 kr_t_DGzA_K () := KReplay.lz_vm "#%<^I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr23D6A8DeflStgA7SPLD144C56Stdlib6ZArith6BinInt1Z2le!sB<3sub!vt>Z!vOI1!ug25Logic2or00!tH=add!sC<6of_natC!wN<length!tE83and!w%i9DeflKit6a<region_facts!x+p9DEFL_FR6a!vH=pow!wj@1!xi>tC9!t|T2E18DSLayout8p_window!tm=mulC:!t3T8ZlibSpec6zmodel<DeflateState9ds_w_size!u5b6p_prev!slehead!u\s<ds_hash!u_g=p_pending_buf!txs>ds_lit_buf!w[istrm!slZZ!sl'zp_out!uas:cs_out_rev!t%s7ds!uo%!y^scs_avail!v-$!vta5zp_in!tpf6ZIface7arr_len!ujs8cs_input!#87p5dsh_K!szg:!sz&A6a6dka_fr!s|whiC;!s|a7!xf%A:HIGHMEM_LOC4!#89%9micromega9SatDivModCZ_div_nonneg!s,&!#8j<div!sC<>pow_pos!sk&!#=c74True!#?+=:pow!sf&K!#BS@2I!uL5:ZM!s1';!t#%!v_$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@2!sD@1I!sD?!wF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!#H}<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp24!sIE!zR=!va%!t~F7K!#N3B2!skE3!ukI5!y#<8B!w%&!sH6!|T-CZ!sT$Checker_soundK!#Lr7eq!#M43!v;-bool!#R5-!sF8!#Mt9eq!{?8!tt-=!tt0!sR6!}$&4find!#>vX6MemRel@cell_write_othe!#;2g6Segs6a8s6a_segs!|QF3!#8w24Znat5Nat2Z9i!#9`&!soF6C8!u7T7CatExec6wbytes!voY:SymEx2Expr2zwC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI!#B@q=d!s3%_state!#SXr2DI!#AFq4AF6a!#TJo5FRMSD!syp4SPLD!#[Eu76!}$hDGzA_95EXSP0!swmJ!sw$L!|aV8PropExec4getrK!#aXC1K!#Ds<1C!se@4BvW!#S>sCds!#TE-!#U?$!#Xzugz!#WFv:!u4,!t%wgzindex!~elApiF6a:gzx_cellsA!#b=<modulo!#;9_4cel!#^6f8GzHeader8gzh_text!#Md<opp!t@uime!s{o6gzh_os!syo=gzh_extra!#VHi!ux1hcrc!zCr8gzx_bufA!t{o9!u}+!y8<4land!uBwstrA!w?tna!z9q;gzh_comment!#GZ9x00I!~TU4LibA5ExecF7mstepsF00!#:m_mkst!#GJm7s6a_ro!#e%Y9!#EJ$Tac6reg_in!#KWA2!#D9p9dsh_flush!u5V3D6S@DeflSlow6_1_free6wf_lbs!tuq6dsh_wfI!#Yt?!#NP+5Lists4List2In!#Oi<prod!#Oi>!sF$1!~2r;gzx_r!#;l%!#CngKitDA@disj_zrf_of_gzxD!#=rvapartA!#=R_<!tv$franges!trr<!vy$egionsAC!#4463not!#X;C1!z{lPremA8nul_lenA!|q_BlkApi6!|q$3ZRF!tqq7gzx_shA!s|q:aslice_ok!uqW!#8G,3rng!#k2cShadowA3shz!#;?U!sr+5DAImg5pseg!$#thCallee6a8!sL$win!wKh!s|%F6a<win_shad_!vcg!#no%8amem!swg9!w\%WrA3shw!#ocBmod!#oc1!#6>l6shz_mD!sxn9shz_shz0D!#4978eq_ind_!#aS+!#^v'div9Zplus_mod!{_k4shz0!uUn7cell_m!uS97and_!#lM4!sC%5False!#<g3!$4$+2!s@<1!#9rX7BitsLib2BR!#@#p2Fd!swrRZ!#WKv!$2f%!t$r7ds!$1Y$!s~vhea!#j6`5cell!#Rjf!$&+-ge!$'kb;zsl_scalars!sqb9zsl!$&gl<!#?M,a:zsl_outA!#fUh!#I@,RZmisc!s{q3CST!uyt5rod6a!zA`9!s7$_o!$/Pr3GD!#_#`6mapped!#6K`6BR!$4c]!$9G&;d!{vd!sq':dsl_array!~Ug9TreeM!s0$tree_len!toc9dsl_pendA!sob8dsl_SIZE!#EXgRtCellsA9rt!#f<&!#KpX3DS68ds6!ti%!#53`8z!uY'!#A6a6StackA8stk_!#A9f5AUB218Ck6aStmt<ck_tabs_!#B=j!#vU-r!#J,i!sz-!$L}%s_amem!#4Ep8!#3\$_i!#I>5;ZifyClasses;rew_iff_rev!#Dl2Peano2lt!siB5mkrel!$#X=6inj_l!$Q<<3fs!sC-!#[w$7ListDef3nth!s_=snd!#t|@;bv_unsigne!#DKg4DS6a@ds6a!$JE/!#I@l<!t&$!#tv$!#IE86!#Kr$!tBn=!tB&indexDK!wP:6Forall02I!#;4X!#e3$8sidecond00C!snac_deno!#;9Y!#fi+3mkE!yw=app!t/c6NoVals!smc2F0!uadF0'K!x'i5!snY!$1L,4e!$;7$!sni3!snj:!snj1!w-j1K!$4h?5Instr;branch_!sX%!y<c=symex_read_!$cx=9mod_small!sI<7div_mo!$b}<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_!#~{-!sL5mod!sL+!#:x@9and_morph!sOB6eq_iff!#\J8!#<L$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#=JDapp!$ClC!$M`%5!sOK7!sOK!$G2>3Pol!$40-!$f$53!$?aE7!$FBH!$GyE5!#{%^3rdnC!#3[b2ed!$@Q:?!s<26BvBase=bytes_le_to_Z!#E2g!#cB$Sym6sh0_rd!#>gB1!#=w_9scs!#=xh=!t^%_of_rev!#cU73a!#68f7pins_okI!#9:h0!yMevv!uJc8vb_go!#@Ne8f!soj7rg!so$!#E]_6!#N8$00K!slg!{Pa7flat_ok!sk`6sok_ok!#J4hGzA_K:sh_top_leS!xjd!wy&!xjW!#yq,6acc_in!ska<rng_acc_litZ!#8J5!$`r:3!u{Y7!u{%F7accs!xS\!sl'8run_accs!zu`3cfg01!|N`5aview0!#KYc;entry!$Ry$!v9a<symexF!$\2%!uR_9sym!$T[%!vCa6s!uT$!$;qW!t]8!#S9`3run!%0>=N00!#YB@5bv_eq!#5A`regs!#5Ad_reg!#9>dchang!#k?Z!sn-sr_pi!#h^Z!|^'sr_id!v5ainv!vyc4s_pc!sh`9mem!#C=^!v-+_log!$g19x01!$'L;tra!wQb6s!#yQ$3!{r%7tactics<f_equal_hel!#[Zc:!$DN$_sub".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*               speed (            , statements unchanged): E1.SymEx2F.symexF word for word, but each of its six assert
   branches is left OPEN (idtac) and closed afterwards by one sentence per branch (sxF_* below = the branch tactics word
   for word), last goal first: `symexF_open .. . 6: sxF_acc. 5: sxF_sok. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.`
   (the open-assert split of                      ; no engine change). *)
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
   base (DGzA_L rounds b4o..b4t: sh_rd's wrong-fact tries, one whole-context lia each, cost 1.6-2.4 s per read); sh_rd
   stays the fallback *)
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
(*               (2) (proof only): DGzA_L EDITION 2's per-goal closers (        ), for the open split's branches and
   the wrapper tail one goal per sentence; every closer is tried first and the old closer stays the fallback *)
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
Local Ltac tail_shadow := keep_arith_d; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia.
Local Ltac sxF_acc_g := cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sxF_sok_g :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
(* a region disjunction: the one pairwise apartness fact of the two regions it mentions (0 the frame at sp, 1 the state
   S, 5 the pending buffer, 6 the stream; DGzA_L ed.2: pairs 0 1 and 1 6), the record's hull by apart_closeB *)
Local Ltac apart_pair i j := let A := fresh "A" in apartF i j A; lia.
Local Ltac apart_pick :=
  lazymatch goal with
  | |- context [G] => apart_closeB
  | |- context [sp] =>
      lazymatch goal with
      | |- context [p_strm p] => apart_pair 0%nat 6%nat
      | |- context [p_pending_buf p] => apart_pair 0%nat 5%nat
      | |- context [S] => apart_pair 0%nat 1%nat
      end
  | |- context [p_strm p] =>
      lazymatch goal with
      | |- context [p_pending_buf p] => apart_pair 5%nat 6%nat
      | |- context [S] => apart_pair 1%nat 6%nat
      end
  | |- context [p_pending_buf p] => apart_pair 1%nat 5%nat
  end.
Local Ltac tail_route :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- exists _ : list byte, _ => first [ solve [ spill_rd ] | side_fastB ]
  | |- context [_ / 2 ^ 3] => first [ solve [ tail_shadow ] | side_fastB ]
  | |- _ \/ _ => first [ solve [ apart_pick ] | side_fastB ]
  | |- _ => side_fastB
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
  ltac2:(KReplay.run1z (kr_t_DGzA_K ()) [] "#$3;p%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1g002;Q10Q11Q!sG'9O1pB1000g002]S1:g003;S1;Q19!sX$3[S1<p,1pp,2spf2O3g0050S1=g005LS1>!s?$g005iS1?!te26GS1@!s4$!s+%!tq&AO1S1BO1!s$,S1CO2S1Df2O!s^$lS1EQ!t2$7FS1Ff3g007cS1Gg008CS1HQ19f2O2O1O2S1IQ1FQ1DQ1?Q!ui%JO2O2Q1Eg008cS1KQ1=!sI-!tn%!tN$S1L!si%Mf3O2!sM$I!sP4!s%+@!u8+N!s,%O!u4'PO2!tA%!t95!wE$Q!t4%R!t4D@Q14!v71SO2S1T!t-%!v;$9>p,3ROMp,3memp,1S!wf&zpp,2dsp,5flushp,2ra!wd$p,1Kg00:YS1Up,2HHO<!tx$KQ1=p,1K!sK$!tg$!x;'<0S1V!tk'!uj&W!s6$@!s%1!sB&X!t|'YO1S1ZO2S1[O2O2S1\!t8+g00<MS1]p,!uJ%^!vI%p,1S!u}7!s+/@Q1A!t-%_!v;/!s$&2S1`Q!t>%!t;%g00<kS1aQ1]g00=GS1bp,1pO1!wC&FQ!s7'g00>OS1cQ1Wg00>l!v_$!sy%dO2!s{0!s`$]g00@FS1e!sv3!s7&Q!s]=ALS1f!s]3!s7&Q!tP'BR!tP+!sn;CoS1g!sn'S1h!sq'g!sq+g00E<!sn&!vx$4!sv%S1i!sy9F[S1j!sy,k!sy'!s:&!wd4X!wC1l!s|9GaS1m!zU$!uh/!s8'!s3$GQ1HQ1:g00Hgg00JBS1n!uw'1O2!wf$KZQ!s;1!v60!t:&M7S1o!t:-a!t,$!s8'g00N<!t6%ON!st:!s$1S1p!t/&\Q1p!t8'C!|7&S1qQ1!|i%!sd$S1rO2S1sf0!sV%g00Pg!}[WQ!}V1=Q1]Q1U!v[&Up,1KO!~b%R;!t,^AO<!v@$!sw&g00SQ!suc!~?&TgQ!#8`%!t{'!#3[&Q1VQ!#3I+_O1S1tO1S1uO2S1v!uM&V:S1w!z6-!sY/!#3p%xO2S1yO2S1zQ!zh&]Q!s7%{!x}+VkS1|!sn-yO2O2!#;/$!s+%S1}Q1w!|C-!sg$~Q1hQ!sm'Q1|!sF1!sh220g00WHS21!ts$ZO2S2!z8%]Q1WO2S23!so'ZO!s?+[!sl34!sK'!sY$5g00X0S26g00XLS27!t&%f1O3pB0000i202HapB0120S28Q25Q26!si'!t'/!sF$9Q!tl&xO2S2:Q!ta,x!ta,y!ta3;!s|&!tL&x!tL,!tF'<!tF'{!t>1=!t>'uO2!t;-u!t;,v!t;1!t81u!t83!uU1v!uU1!x/$>Q1l!y8$3O1O2S2>!x9%2?!s[&2>O2!xA0!sH&!uj3@Q1w!#:$$!se$AQ1^!s]/!sA+!s^3B!tT'i!tT/C!sm&D!tT'C!tT3C!st8E!st'`!st/F!st&G!st'F!st3F!st8H!uJ%G!se&I!sW%p,1G!sf1!sJ+!sg3J!t]'F!sI%!#8U$L!#68$!tp/K!t1&L!tp'K!tp3K!t/8MQ1:!#7>$Y0S2Ng00YPS2Og00Z<S2Pg00ZhS2Q!sI%[QS2R!s1%\:S2SQ!s%$g00\YS2T!~|$2UO1S2VO2Q!s[$Q!sV$!sN$T!u%$!s6&TO2O3S2WO3g00]8S2XO2g00]dS2YQ2OO1O3Q1;!s0$g00^DS2Z!tF%^bS2[Q1:f2O2S2\f1g00_@S2]Q1:O1O4g00_^S2^!s5$g00`<S2_g00``S2`!s;'aKS2ag00ajS2bQ2bg00bJS2cg00bjS2dQ!sQ&Q2aQ!sG$Q!sB$cNS2e!sB:d2S2f!tq%d]S2g!vu$!#F>4!s%A@!s%R!sh5Q!#>V+S2h!#>c,!s$ZS2i!w_$e@S2jg00egS2k!u]%fJS2l!u]$3O2S2mQ!s4&2!zR+nO3!wW$fmS2oO7Q!v[9Q!vV$Q2mQ!t0$gMS2p!s7$!vb%WO2S2qQ11Q1tO1O3O4Q2oO7O7g00h0S2rQ2bO1Q2_!t&9!tA>g00hRS2s!t;$s!tA-CO2S2t!s4'PO2S2uO3!s6'?Q2hO1S2vO2O3Q2jQ2n!tb&Q!t[+d!t[TQ2t!sr$m!sr&S2w!vNCg00i5S2xQ!vN&!vC%YO1O3S2y!sn+zO7O8O8g00i\!sv,cO2S2{g00j>f0f2g00k0g00kJS2|g00kjS2}!xh$lJQ!s8$ldf0f2O2Q2}O3dg00mP!v,$]f!w[$S2~i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5!t$$:!#B`%2iQ1>f0f!#DZ%=f0Q!#@=$Q1!#FO$FQ1C!wn$Q2vO2f!#Eo,C!s3%af!#E:$S30!#5V0pB1124!s+$5f0!#NG'f?p,3HKWO4i267__arith!u+$6i276__sat1!s6$7i28!s6%2!s6$8i29!s6%3!s6$9i2:!s6%4!s6$:i2;!s6%5!s6$;i2<!s6%6!s6$<i2=!s6%7!s6$=i2>!s6%8!s6$>i2?!s6%9!s6$?i2@7!t^%0!s7$@i2A!s7&!tp%Ai2B!s7&!tq%Bi2C!s7&!tr%Ci2D!s7&!ts%DQ1sei2E3HHI!s7$Ei2F3HFK!s3$Fi2G3HKF!s3$Gi2H2_H!w|$Hi2I3Hsp!s3$If1f0O2n20110!s#$12!s/&i2J1H!sd$JQ1sg00mog00o=f6Q1TQ!#9L&!s%'V!#4;,31!#M'3OO1O2f5f4f3Q1zQ1}Q1~Q20Q22Q24Q28Q29Q2:Q2;Q2<Q2=Q2?Q2@Q2AQ2BQ2DQ2EQ2GQ2HQ2IQ2JQ2LQ2Mp-0!|^$!#:#$!#9}&Q!#9m$1O2S32Q!#9W%!#3};!~_:wg010QS33!sE7f3O6S34!#3N-!~_@!#4=$]O2S35Q2j!#4r&k!~|%Q2tO3S36!sN'SO2S37O3S38!#6A&8Q2{Q2~!wQ$!yC%!y8%3!}I'K4__p!}W%K!v4&!|g+0O2f!#Pc&]!w]$>f1Q1CO2!t:&9!#DZ/!|s%Kf0Q1r!|r%=O!z=%!{_%!{U%!{K%!{A%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!xna1!#LW&7O1S3:O2S3;!#Gg+3:!#Gg+VQ1W!s7$S3<!#B,13=!#Gu/3:!#I/33>!#Gx/!sh0!sF$?!zIF!z?\34Q2z!ywL!yf$38!#;?+15O1S3@!#;?'!#9n'8O3S3A!ynJ!yf2f1Q1af0!#VQ'=Q1FQ39Q3@O2!v>3!y\-q!#7P%!y\s!s+$C!s+$D!#9W&TQ1GQ31O!~[$B!tc$e!#3tq1:Q2NQ2OQ2P!#G`0UO2Q2WO3Q2XO2S3C!x{'O3S3D!#4K+Z!sS$!#G+$f!s6+\f2!s;'O4O4!#4eZ!#@FE!#D&$AO2S3E!#AE&!#5=94O6!zA/!#C?T!#5:%3EQ2t!zH&m!#Ba3!sf?!#6-%!s['O8!zqH5!zw1!#5b,1!#?\&=Q1>f2Q1C!#5s-f2!#?[<!#5l3Bf=f?O!#>[$!{:lg0115Q!#ky$4O2S3FO1S3!#R'&1GQ!s7%HO2S3I!{?`3;Q3=Q3>Q!#4v3!s%%!vX'!{T'3C!s/,3DO3!#O]+!{%'!{?02!#<t%3O2S3JO4f1!{E,!#5iZ!zc95O6S3K!zEB!{[%NO2S3LQ2xQ!#HD'!{FDg011ZS3M!{bV!#=|$mQ2nO3S3N!#>823L!#>8%O!#7^&JO2S3P!#MP'Q!tD;!v>P6O6S3Q!|uB!tk-3OQ2u!#N|,!t=R7O6S3R!t=P37!t=-!wY1!slE!#:k,!~zIi2L4__x!s:%L!#30$i2M4__p!#LB$Mi2N4__p!sH%N!{x61Kf3Q30O2Q1E!#9p$f1f2O2S3S!#B>%3!#QR$3TQ!#v^'Q1Kf5Q1=Q!sK%3TQ!#u`,f6!s@1SO!#j}'!t/&2!|Y%UQ!#@Y2!#4S3L!#4Y$!s+$M!s+$Nf0!sl$RfE!sv&M!s0%!#=1$!#mr&9fDO2O1fEf@fAO!#4v$6i2O8!#K9%!#5B$Oi2P!s8'!#5N$Pi2Q!s8'!#5Z$Qi2R!s8'!sn%Ri2S!s8'!#5r$Si2T!s8&5!#M$$Ti2U!s8'!x,%Ui2V!s8'!x9%Vi2W!s8'!#?6$Wi2X!s8'!#M+$Xi2Y!s8'!u&%Yi2Z!s8'!u&%Zi2[!s8'!u&%[i2\!s8'!u&%\i2]4cstr!s4$]Q3GQ!#6sa!#6gA!#L62!#>Y&1Q3J!#65D!#4R]n!#5x&!#mR%2O3S3V!}[-6Q!#4F]!#7CA!t72!#4'HQ!szG!#MW'S3W!#3`1!u9:3RQ!sQ$!#?LL!#3H%!#3@$!#38<E!~>,1>f0!~}&X!~}13!~c-X!~}04!s@1!~}0E!#3C%UQ39O2!#HT5!~uCFQ1TQ3@O2fC!~}&R!s0+M!s0%!#3#&BO2O1fC!#IH&!|H%!|`%O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$]!vK'Bf5!#5T'5Q3HO2Q!$'b$eO=Q!$07,g012>f6g013@f5O1f4O3O3ei2^2H!#JC$^i2_3Ha!#R~$_i2`3Ha!#OM$`i2a4H14!x@%ai2b2bs!s2$bi2c1!#sC$ci2d1m!s1$do").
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

(** * The copy loop's head (+0x236c, pending = 0, a1 = 0, a2 = pending_buf_size): __asan_memcpy(pending_buf,
    extra + gzindex, copy) with copy = pending_buf_size (masked to 32 bits; s1 := it, s10 := pending_buf_size -
    pending, ra := +0x23e8). zlib 1.4 (                  , a14.dis +0x2350 .. +0x23c0): the head is +0x2350; it reads
    &s->pending_buf and its shadow from SP + 64 / 56 (EXSPL), copy := pending_buf_size - pending into s1, and the
    copy's length is 64 bits (no mask); ra := +0x23c4 *)
Lemma l1_blk : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> EXSP0 m -> EXSPL m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 19 = zw (S + 56) -> getr regs 11 = zw 0 ->
  getr regs 12 = zw (ds_pending_buf_size Y) ->
  ds_gzhead Y = G -> ds_pending Y = 0 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 -> 0 <= ds_gzindex Y < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x2350)) : word) m s6a_rom)
      (mkst R ((waddr! AddrA.f___asan_memcpy) : word) m s6a_rom)
    /\ getr R 1 = ((waddr! (AddrA.f_deflate + 0x23c4)) : word) /\ getr R 10 = zw (p_pending_buf p + 0)
    /\ getr R 11 = zw (E + ds_gzindex Y) /\ getr R 12 = zw (ds_pending_buf_size Y - 0)
    /\ getr R 9 = zw (ds_pending_buf_size Y - 0)
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_K ()) [] "#8dlp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4p'5g014Dg000SS10g006GS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g002;S1?Q!sv&8!sd%@O1S1ApB1!t9$BQ1Bg0150Q1>g016PS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00:YS1Df3f2f1O<g017aS1E!sY>Q1Df3O8g008cS1Fg0195S1G!sF$f4f2O3Q!s<$:HS1H!sn,5flush!sL&O5g01;ZS1I!sG%!s;%3O2O2g01<oS1J!s?,5O3g01>@S1K!te-spf6O4g00lJS1L!vI$1?QS1Mf9g01@RS1NQ!wS$5iS1O!wA/Pg01A5S1Qg01AQS1RQ15Q1PO2dO3!tN$3@S1Sg005LS1T!t9$Q!sh&!s%+1!s+$!x_$UO1!s$,S1VO2S1WO1S1XO3Q!th$Q1Mf:Q!t^$!so'1Q!xp%YO1S1ZO1S1[Q1QQ!tZ&[!tZ&Q1S!tH4!s%D1!s%O!v1&\O1S1]O1S1^O1S1_!uI/!uQ,`!s=7!sE,a!s,%bO1S1c!ur/;!ur-1Q!uj%dO1S1e!uj-e!uj,g007FS1fp,!uv3!tv$g!t6%hO1S1iO2S1jO1S1k!t@/<!t@1!wn$lO1S1m!t@-m!t@0<MS1nO1!sl/=!wz12!vP/oO1S1pO1S1q!sy-q!sy/1B4S1rf:!v>$3Q1Lg002]S1sg01CXS1tf;O1p,1G!tB&sg01E2f<O1Q1n!|T&050S1uQ1nQ1rf=O1O2g00<kS1v!s7&g00<0S1wQ1P!tv$!x-$xO2S1yO2O2Q1FQ!sf$g01FMS1zf>O1O2Q1vQ!s2%Q!sN%p,3HGXg01Gh!#3:'Gp,!~g$Np,1Cp,3gzhO6!sw$vQ1n!u/$2S1{!t1'fp,1G!wu1UO1S1|O1S1}!vT%~O2S20Q!t},;O1S21O2S22O2S23!ss$!v&&IBS24!s{+8O1S25O2S26!v=$S27!#3n$IbS28g00o=S29!u3,g00\:S2:Q!s%'g00\YS2;!tX$2<O1S2=O1S2>Q24g01JdS2?!u\&1!tp-:O1S2@O2S2AO2S2BO5S2C!tu$FQ1ug01L9Q1yO1S2DQ!sg,O2S2EQ1v!s9-!w0$S2FO2S2GQ1FQ28Q!u#'!v\'25O2Q!u&-Q2>O1S2HO1S2IO1S2JO1S2Kg01LVS2L!t<+5S2M!tb+Q1nQ!sB-2S2N!tX$!s9+Q!w3%OO2S2P!tX:1OQ!x$$2QO2Q!vB'MkS2R!sl,!v/$SO5S2T!sl>2Q!|6$2UO1S2VO2S2WQ2Kp,1EO5S2X!u,/!s;$2S2YQ1vp,1E!tw&ZO2S2[!vQ;!wb$\Q2>g01O>S2]!v4/^!v41]!v4/_!v4$]!uF2`O2S2a!uF>}O1S2bO2!u;%NO5S2c!u;2NO2S2d!u;%N!u;&eO2S2f!s~;i!sv'CO5S2g!sv2CO2S2h!sv%C!sv&iO2S2j!w>A!#4`$!|H$k!{]%lO1S2m!xA-PXS2n!uy2oO5S2p!tR,2DQ!sJ,O2S2q!vX$n!{@2rO2S2s!}K%Qmg01SE!sH'p,1Eg01T[!w6/1OQ1`!sw%t!u5%O4S2u!sg%U9S2vg01VQS2w!sm-N!sP&3S2xQ!sH$WfS2y!sH-C!sH,zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>g01Y>S3?Q1>!s%$Fg01YXS3@!wW%RNGg01Z`S3Ap,2fxfEQ1NQ1<!we1!s+/1!s2'!sD/2Q1dO1S3BO1S3CO1S3DO1S3EO1S3F!xE$3G!#<~53HQ1QO3S3IfCg01[aS3JO5Q!tZ'0!tZ@2!tW:2Q1l!t-'KO1S3L!tH5!sF'M!tN&NfCQ3JO5O4Q!#8+%=Q1M!tO&!#<L$3O1!sS&OO2!tg4!td81Q3FO1S3PO1S3Q!tN7R!sy&SO3S3T!tJ<U!tJ+U!#BP%fg00CoS3Vp,1p!#<|$2S3WO1S3XO3S3Y!sr9m!sm&ZO2S3[!sp%p,1EQ1zfBO1O2!#>E$!sa7q!sa&\O2S3]!sa$TQ1rfB!tL&O1S3^!sc;OQ1Y!u:+_O2S3`Q!sT%6Q15O1S3a!#?c$kJS3bg01]4S3cf0g00Y0S3dQ3aQ3OQ!s/&_!s/'U!s/'Z!s/'\!s/&!#B:/oO1S3e!tN&!sG4g!s?;]!s?&g00]dS3fQ3aO1O3O3O3S3g!s/%!s3%hO2g01^;S3iO3S3j!ux,2f!}y$kQ1MfGf1O2O3!#M%$i201rpB1120O2!s$,i211RpB0121O2f0Q1{Q3>Q1FQ23Q3=Q!}~-Q!}y-!|@+IQ3IfGQ!|T23N!s:&!{E%!z#%!y9/!xy3F!xy5!xa/F!xa-l!sK0`Q!s7$3aQ!u{+!ur%K!ur/!um5!uh-!u_%1FQ27Q3<!uhDMQ3IfK!uh6K!uhPJ!uhAJ!uh-m!uh3m!uh8O!uhM!u_$1FQ2CQ3;!uhDQQ3IfO!uh6O!uhPN!uhAN!uh-n!uh3n!uh8S!uhM!u_$1FQ2GQ3:!uhDUQ3IfS!uh6S!uhPR!uhAR!uh-o!uh3o!uh8W!uhM!u_$1FQ2MQ39!uhDYQ3IfW!uh6W!uhPV!uhAV!uh-p!uh3p!uh8[!uhM!u_$1FQ2PQ38!uhD]Q3If[!uh6[!uhPZ!uhAZ!uh-q!uh3q!uh8_!uhM!u_$1FQ2TQ37!uhDaQ3If_!uh6_!uhP^!uhA^!uh-r!uh3r!uh8c!uhM!u_$1FQ2XQ36!uhDeQ3Ifc!uh6c!uhPb!uhAb!uh-s!uh3s!uh8g!uhM!u_$1FQ2[Q35!uhDiQ3Ifg!uh6g!uhPf!uhAf!uh-t!uh3t!uh8k!uhM!u_$1FQ2^Q34!uhDmQ3Ifk!uh6k!uhPj!uhAj!uh-u!uh3u!uh8o!uhM!u_$1FQ2aQ33!uhDqQ3Ifo!uh6o!uhPn!uhAn!uh-v!uh3v!uh8s!uhM!u_$1FQ2cQ32!uhDuQ3Ifs!uh6s!uhPr!uhAr!uh-w!uh3w!uh8w!uhM!u_$1FQ2fQ31!uhDyQ3Ifw!uh6w!uhPv!uhAv!uh-x!uh3x!uh8{!uhM!u_$1FQ2gQ30!uhD}Q3If{!uh6{!uhPz!uhAz!uh-y!uh3y!uh7p+01@!ukM!ub$1FQ2jQ2~!ukCp+01BQ3I!t2$!uq5!s=,!utK~!utA~!ut-z!ut3z!ut;D!utM!uk$1FQ2pQ2}!utGF!ut&D!ut9D!utOp+01C!uw@!sH&!uz+{!uz3{!uz;H!uzM!uq$1FQ2sQ2|!uzGJ!uz&H!uz9H!uzSG!uzDG!uz-|!uz3|!uz;L!uzM!uq$1FQ2uQ2{!uzGN!uz&L!uz9L!uzSK!uzDK!uz-}!uz3}!uz;P!uzM!uq$1FQ2xQ2z!uzGR!uz&P!uz9P!uzSO!uzDO!uz-~!uz3~!uz;T!uzMxQ2zg009>p!$&YA!$%@'ra!$&3-p,2HHO<!tg$FQ1up,1K!sF$O2S40!s7$2sp!#tH,_O1S41O2S42O2S43O2S44!se+!#mP$SO2S45!#wF'!$#54!#hO1lO1S46!#d|547O2S48Q!t:%9O2S4:!t:'vQ1ng00=GS4;!#da$O2S4<!tD%Q!s:'g00>OS4=Q1Pg00>lS4>!v/$!sT%?O2!t&&@O2S4A!u>/g00@FS4B!t&,C!t&'!s:&Q!sf-DO2S4E!sf2ALS4F!sf,G!sf'!s:&Q!te'BRS4H!te-I!s}+JO2S4K!s}/Q!#gG&O2S4L!sx&!#g['4=g00E<S4M!su&!wA$7O1S4NO2S4OO2S4P!t'&QO2S4R!u&2F[S4S!t0,T!u&'!s:&!x9'h!wf%UO2S4V!sv&WO2S4X!sv2GaS4Y!zG$!sw%Z!sw'!s;'!#ip$7cS4[g008CS4\Q1sg00Hgg00JBS4]!v9'!sg$^O1S4_g00KZQ!sA2`O2S4a!t\&bO2S4c!tY/M7S4d!tY-e!y[$fQ!s;+g00N<S4f!tN%ON!t-3gO2S4h!t-&iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4!|S$q!$%F$44Q4q!#4SFW!#4S%U!#4S8U!#4SRT!#4SCT!#4S+4!#VO24r!#4S:Y!#4SK!uq%1FQ4:Q4p!uzG[!uz&Y!uz9Y!uzSX!uzDX!uz-!#Va24s!uz;]!uzM!uq$1FQ4AQ4o!uzG_!uz&]!uz9]!uzS\!uzD\!uz-!#Vs24t!uz;a!uzM!uq$1FQ4EQ4n!uzGc!uz&a!uz9a!uzS`!uzD`!uz-!#W,24u!uz;e!uzM!uq$1FQ4KQ4m!uzGg!uz&e!uz9e!uzSd!uzDd!uz-!#W?24v!uz;i!uzM!uq$1FQ4RQ4l!uzGk!uz&i!uz9i!uzSh!uzDh!uz-!#WQ24w!uz;m!uzM!uq$1FQ4XQ4k!uzGo!uz&m!uz9m!uzSl!uzDl!uz-!#Wc24x!uz:21!uzM!uq$1FQ4cQ4j!uzF23!uz%21!uz8!s=&!uzM20!uzC20!uz-!#Wu24!#Wu:25!uzMcQ4jg00Pg!#I7e!$BQ$DO2S4z!s4$Dp,1KO2S4{O2g00R;!t3^AO<Q1v!sz+g01^[!u&j!sO'O2S4|Q1u!s6'Q1O!$G,$4}O2S4~!u;$SQ!u;cFQ1ug00TgQ!$M?%!vD&50O2S51!#Lc51Q46O1S52O1S53O2S54O2S55!u}$`3!tF$g01aB!v/a!$Fx+!$3d%!#I='O2S56Q1v!s8,!tl-9O1S57O2S58O2S59O2!$Ea$bWS5:g01c6S5;g01cMS5<Q1sQ1sO2S5=g01cmS5>!s9%f1Q4[f0O1O4g01dMS5?O3S5@g01eh!$S`=p,1L!|d%Gf2O2S5AQ4[f1O1p,3HGAg01gD!seB!$I,9!wq%sQ1sQ5;Q5=Q!ty,f0O4Q5?O3g01h^S5Bg01i!ttCO7S5CQ5Af1!}Q'i221w!}V$2i231o!s1$3S5D!$;\$kDS5E!~:$s!#3;$nO3O1S5FQ5BQ5C!s:$2t!ss'!$Li$3;S5GQ1!wh$LQ1?Q!s4&O1S5HQ!$>T+g01k]S5I!sF'f!z;$JO3S5K!t,+NQ1fQ4[g01l?f1O1!#N>%3!y#%L!u=,41l!u2$4Q1FQ!tN-5HQ!$?M+Q!t,%M!t,+CQ!sj,!se&5Fg006lS5N!#Nf$!un%!tB'Q50O2!|-'p,1E!#4|$100!#56%S5O!t+%!y$'4O2Q4[f3O1O3f0Q5DQ5Of1f7Q4[f6O1f5O3i252_HpB0125i262AG!s2$6!xT$2n20110!s#$12!s/&i271HpB2127O:i283Hin!sZ$8!s+$!#6^$3!yN$:Q5@Q!y5$mV!xv&S!u4'!y>-O6S5PQ!zy+!v302!y+%!{5$Sg01nb!~>'3RNG!zz:!$OM$208S5Q!sU3Q1~O4S5R!wr$!#Wp%Q2tO2Q!sR4!yv$4!t[+!y|%!xO+5K!sX5NQ5L!sX-!y%25M!sX5C!sX55Fg021QS5S!tX-1n!v5'!xZ'T!#=JF>!#=J%<!#=J8<!#=JR;!#=JC;!#=J+5U!#=J1!s7$!#=J7!#nAL!x$$g022SS5Vg023_!#8?'!xJ'W!sH%4g!s@13S5X!wU$S!x|13S5Yg026=!s=4ZO2S5[O2S5\Q!w6I!#oU%2!#oU82@!w6S?!w6D?!w6-]!w63]!w6;!#o[I!sF%f0Q5WQ5\!v[$XQ5[!v'J!#od%2!#od82!#odR2!#odC2!#od,5^!v'3^!v';H!v'S!uz$1FQ5YQ5Z!v'J!#om%2!#om82!#omR2!#omC2!#om,5_!v'3_!v';L!v'S!uz'!}&$7XS5`!|P%fQ1~Q25O2S5aO2S5bQ!#B=%~!#At%2bO2O!$%T$sQ1s!s/,!tw&sQ24f1Q21O2Q1!$A&,!s>$0!s>2uf!$dF$!#CK&20f0O2g028i!wU%memf1Q1Tf0f1O2S5cO4!uJ'i293RHI!uQ$9O2i2:3RLO!s5$:O2O2S5d!sy%Q!#EP$ef6Q5bQ5dg0115Q4^O1S5f!#Ix%4_O2S5gg00V:S5h!#f:,!#FO,!$g9%5iO2S5jO2S5kQ!#fl%nQ!s7%l!#dh'VkS5m!sn,5jO!#>6'!s+%S5ng02:7S5o!$as-2AO2!sy&!$bD-!s9'AO2S5p!s4'B!sy1Q5h!#iN+!t_%qQ4LQ!te'Q5m!sF1!t`3rg00WHS5sQ1PQ4!w8$t!#<[%1PO2S5u!vN'!$h&&nQ4!sl4v!#Mm&!sY$wg00X0S5xg00XLS5y!t&%!#E$$!#@%$;2Ha!x#$;S5zQ5wQ5x!t6'!t'/!sF${Q!tl%!wL%|Q!ta+5i!ta+!uq%}!td1~!t#&!tO%5i!tO,!tI&60!sH'l!tA061!tA'3O2S62!tA-3!tA,4!u|263!t>13!t>54!ua0!sh0!sF$5!tF&2@O2S66!tF,2@!tF+2A!tF37!tF02@!tF58!sH'p!t>19Q5hQ1TQ4V!#GY,6:!vm%6;!tK&6:O2!yh0!sH&!tV3<Q5hp,1S!se&=Q45!s]/!sA->!sa3?Q5oQ!$c41!uq'!$b~,Q!{o,o!{o51TQ4P!u?/@!t=&A!u?'@!u?3@!u?8B!st'8!st/C!st&D!st'C!st3!sH'E!sw3F!yf'7O2S6G!yf-7!yf,8!s\3H!yf17!xF5I!yf18!yf3J!tF&1xO2S6K!tF,1x!tF+1y!tF3L!tF01x!tF5M!tF0!sh0!sF$N!{-'!vW$O!{--!#3L+2!w=4P!{-11!tF5Q!tF02!#3126RQ5op!$p|&S6S!sO%!#9g$S6!#7_&25!ys,6O2S6U!tV1V!{-%G!x<&WQ6T!{-2!sA'X!u93Y!yP&20!yP/Z!sU&[!yP'Z!yP3!sH'\!sw3]!|#$R!|#8R!|#8S!si1p-0p-0Q1sQ3fg00YPS6^O1Q5GQ6^O1g00^bS6_Q1sf!ty$`g00_^S6aQ1s!sE$`<S6bg00``S6c!s;'aKS6dg00ajS6eQ6eg00bJS6fg011ZS6gQ!sQ&Q6dQ!sG$Q6fg00bjS6h!sB910QS6i!sB7f3O6S6jg00cNS6k!t%:d2S6l!#z1$hRS6m!s1%fJS6nQ1sQ13O2S6oQ!s?'d]S6p!s?$~O2S6qQ!s4%!yM%rO3O3S6sg00e@S6t!sC&1bO2S6uO4g00fmS6vO7O7Q!uG9Q!uB:4O6S6wQ!u=9Q!u8$Q6sQ6tg00gMS6x!s7$!tM%PO2S6yQ10Q52O1O3S6zO4Q!tU%O7g00h0S6{Q6eO1!t/Bm!s+$oQ6qO3S6|Q6tQ!sr+S6}O8g00i\!sh,fO2S6~g00j>f0f2g00k0S70Q3bg00kjS71O2S72Q1L!s9%ldf0f2O2Q71O3dg00mP!u8$nf1O3O4S73i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1!~f$?i2@4__p!s4%@i2A4__p!#Fp$A!{U,5NQ1Ff1!{}$ff0Q5aO2S74!x5$O2Q1Ff!|W$74Q5!#E8%!sQ&1!y'%75!#=72?!s+$@!s+$Af0!sU$!%19~11!sk:;O1S7!$2%,S77O1S78O1!s$aS79!#Hk%6Tp,1GfMO4i2B7__arith!wR$Bi2C7__sat20!s7$Ci2D!s7&1!s7$Di2E!s7&2!s7$Ei2F!s7&3!s7$Fi2G!s7&4!s7$Gi2H!s7&5!s7$Hi2I!s7&6!s7$Ii2J!s7&7!s7$Ji2K!s7&8!s7$Ki2L!s7&9!s7$Li2M!s7%3!tx%Mi2N!s7&!tx%Ni2O!s7&!tx%Oi2P!s7&!tx%Pi2Q!s7&!tx%Qi2R!s7&!tx%Ri2S!s7&!tx%Si2T!s7&!tx%Ti2U!s7&!tx%Ui2V!s7&!tx%Vi2W!s7%4!tx%Wi2X!s7&!tx%Xi2Y!s7&!tx%Yi2Z!s7&!tx%Zi2[!s7&!tx%[i2\!s7&!tx%\i2]4cstr!s4$]!|>$5i2^3WG'!s3$^!#b'<Q5eg02:h!#l%Vp,2HAp+02Lp+02Kp+02J!#Z[%!#SX$5fQ5gQ5kQ5nQ5qQ5rQ5tQ5vQ5zQ5{Q5|Q5~Q60Q61Q62Q63Q64Q65Q66Q67Q68Q69Q6;Q6<Q6=Q6?Q6AQ6BQ6DQ6FQ6GQ6HQ6IQ6JQ6KQ6LQ6MQ6NQ6OQ6PQ6QQ6RQ6SQ6VQ6WQ6YQ6[Q6]!#;r$Q!#;m-Q6`Q!#;Y%Q6b!#6Y8!#6p?!#7h$nO2S7:g00i5S7;Q6o!#6r&7<Q!#7`G7:Q6t!s^/=O8Q6~Q7!xr%<!s+$=!s+$>!#6&$S7!#l}$vQ1nf0O2S7?!#>g$f1O2S7@!#55-S7Af0p,1Gp+02PO!z#%B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#h5$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$]!yE~!yEY!yB2g00_@S7B!x2&!yL'!xEB7;Q6q!xE&!x@;!#I#&~O2f!#3-$BS7!w`%!wf~!wfSS7Df0f;OEQ5VQ29!~R%!#fs&g02<:!s<&L!s<&g02=OS7EQ1sQ24Q1fQ26!s/$!#],%7FO2!#I&%s!#\G$f0Q1nO3i2_1z!{M$_Q!se%1n!sJ+!sq%f0Q!se-nO3!sU'0!}G,GQ26p+020O!tE$20!sT$g02=!#ha&Q25O3O6!z8~!z8Y7>Q!}i/Q!}i~!}ia7Df0O8g02>LS7H!xn2!y+$?Yp!%QMHp+02Np+02!#d4$Q!%>q'p+02JfDQ2VQ2Kg02@lS7IQ!%Q4%!sW+KO3S7JQ1FQ!%Q89!sP$O5Q!%Q6,!s9%3O2Q5NQ1L!#|S-Q1nQ4NO4!s7,2VQ4[Q2KO1S7KO4S7LO3S7M!sa625Q25O4Q!sH%N!sH7Q!t'%!sH%O!sH7V!sj/P!sH7@!sj,!sE7b!sg,!uU7i!sE@2m!t',g02AIS7Q!#f+&S7RO2S7SO2S7TO2S7UO2S7VQ!wDDN!wD5N!wD$7I!#Vo&r!s;%1O2S7WQ1v!s8,Q1yO2Q7VQ!s>/O!s>+!sh+zp+02P!sh%X!sP$!s8'!sh,!s>-Q!sh-2EQ2FQ7V!s/'IQ2NQ2O!s8$!s/%IQ2YQ2Z!s8$!s/%IQ2_Q2`!s8$!s/%IQ2dQ2e!s8$!s/%IQ2hQ2i!s8$!s/%IQ2qQ2r!s8$!s/%IQ40Q43Q7V!s/'IQ45Q49!s8$!s/%IQ4<Q4@!s8$!s/%IQ4CQ4D!s8$!s/%IQ4GQ4J!s8$!s/%IQ4LQ4Q!s8$!s/%IQ4TQ4W!s8$!s/%IQ4ZQ4b!s8$!s/%IQ4eQ4!u&$!s/&IQ4zQ4{!s8$!s/%IQ4|Q4~!s8$!s/%IQ51Q55Q7V!s/'IQ56Q5!u<$!s/&I!y9>3;O5S7Y!y<23;O!v7$!s?5<!z\%fS7ZQ7MQ7UQ7ZQ7NQ7T!s/$OQ7Sg02B@Q7PQ7RQ70Q5=Q7LO2!%9a&i2`3H46pB012`i2a3H45!s3$af\O5i2b3H44!s7$bi2c3H4!#9^$cfqO5i2d3H4!#QU$di2e3H4!#Qp$efpO5i2f3H4!#]w$fi2g3H39!s3$gfoO5i2h3H3!$'7$hi2i3H37!s3$i!sD%j3H3!td%ji2k3H3!td%kfnO5i2l3H3!td%li2m3H3!td%mfmO5i2n3H3!td%ni2o3H3!td%o!t$%p3H3!td%pi2q3H2!td%q!uH%r3H!$+u%ri2s3H2!td%sfsO5i2t3H2!td%ti2u3H2!td%ufuO5i2v3H2!td%vi2w3H2!td%wfwO5i2x3H!$,q%xi2y3H2!td%yfyO5i2z3H2!td%zi2{3H1!td%{f{O5i2|3H1!td%|i2}3H1!td%}p+01GO5i2~3H1!tg%~i303H1!tg$30p+01MO5i313H1!tj$31i323H1!tj$32p+01SO5i333H1!tm$33i343H1!tm$34p+01YO5i353H1!tp$35i362H!to$36p+01_O5i372H!tq$37i382H!tp$38p+01iO5i392H!to$39i3:2H!tn%:p+01oO5i3;2H!tm%;i3<2H!tl%<p+02AO5i3=2H!tk%=i3>2H!tj%>p+02@O5i3?2H!ti%?pB0127p+02HO5!$8F%7LQ5?O3eO3!#NO~!#NO~!#NO0!#MjQ!#^R'!#a?$VO2S7[O3S7\!#_K&!#N$C!tw$!#Mv&!#\8$!sn%^O2S7_!#N%0`!#C>+R!#N%~!#N%~!#N%^!x_/!y';!#TH~!#TH&!#d+$!#e>$yQ1<O3S7a!#Sf'bQ!#e$M7\Q6rO3S7cQ6tQ!sl+!yOCQ1s!#c''!#bX$d!%Zg$7e!s>%Q7^!%a5%!#oW0?!yY,N!yY~!yYa!u8%2WQ7K!u8&e!#6'$C!%]4%+02M!#I<+O5p+02KQ!%tUKQ1Dp+02Op!#J6'O<!$-b$BZS7fQ29!#e{6!%YS4!#er1pO1S7g!#dK0!$kU$7i!#de4j!t2:1Q!sT7k!t`=!s/$!t7%!s^5lg02C[!v&>O6S7m!vP1Q4O!v=,O;!v8%DlS7n!v~QP!sl$g02F=S7o!st%1g02GWS7p!s5,HoS7q!s5&Q4]!s0&O?!$22+4>!sE+!$s''!$2Q,4H!sE+H!sE-!sB%M!sB+!$Nq'3!#l%%!$7@ES!$7@%Q!$7@8Q!$7@RP!$7@CP!$7@+7!$lb27!$lb:2U!$AZK!{E%7jQ7kQ7lQ!xj:Q!tY%;Q1FQ!xeSSp+02RQ!x`%QO1Q!x[%!s0$q!s0'!xV%Q!xV7Q!xVAQ!xV>Q!xV8!u:VT!u?$!u:&R!u:+R!u:+R!u:+R!u:7R!u:AR!u:>R!u:5!zhG!$tL%2!$tL82!$tLR2!$tLC2!$tL,7!$qP27!$qP:2!$tLL!wzSV!u^%!wz%T!wz+T!wz+T!wz+T!wz7U!wzAU!wz>U!wz5f1!u7TX!x6%!u7%V!u7+V!u7+V!u7+V!u7&g02JGS7t!#;[%X!%&='!$]@'2:Q2;O1Q4fQ1s!t&&WO1O2g02KJS7u!s=2O7!|>$!sx-!%&3&1PQ2<!sn'p!sW+Q!si&p!si>F!si7q!si4q!si1g02L\S7v!sn,!$@v%!va&1S!v+&WO1O6!sW%MgS7w!sW'!sN$!sJ-4!sJ%O0S7x!sG83!sG%PLS7y!x&QY!tp&!sq+<g02QaS7z!sU$!w$,!vG,!uf,!s]-5!{s/!~VG\!~V&Z!~V9Z!~VSY!~VDY!~V-!%>E27!%>E:2^!~VM!yO'Z!{4IY!yY/!s8,!zD2[!{/?Z!{/4Z!si9!{/=Z!{/4!si/v!si,!{&:Z!{&&Q!z}+[!z\/Z!z}&Q!zx%!sB4!wM$!zsS\!ta&!sl+<Q!zn1Z!zn+Z!zn+Z!zn+Z!zn4!vL/\!w7?[!w74[!w76\!w7?[!w74[!w76\!w7<[!w74\!vs/[!w71!sB4!w7X]!ta&!sl+!w73[!w7+[!w7+[!w7+[!w71!~}G`!~}&^!~}9^!~}S]!~}D]!~}-!%GH27!%GH:2b!~}U^!yw?]!yw4]!yw6_!yw?^!yw4^!yw6_!yw<^!yw4_!y[/^!yw1!sB4!ywX`!ta&!sl+!yw3^!yw+^!yw+^!yw+^!yw2!vJ/`!vJ?_!vJ4_!vJ6`!vJ<_!vJ4`!v-/_!vJ1!sB4!vJXa!ta&!sl+!vJ3_!vJ+_!vJ+_!vJ+_!vJ/!}AGd!}A&b!}A9b!}ASa!}ADa!}A-!%Ng27!%Ng:2f!}AUb!y2?a!y24a!y26c!y2<b!y24c!xn/b!y21!sB4!y2Xd!ta&!sl+!y23b!y2+b!y2+b!y2+b!y20!u]/d!u]<c!u]4d!uA/c!u]1!sB4!u]Xe!ta&!sl+!u]3c!u]+c!u]+c!u]+c!u],!{gGh!{g&f!{g9f!{gSe!{gDe!{g-!%TT27!%TT:2j!{gM!xE'f!xE<e!xE4g!x%/f!xE1!sB4!xEXh!sq$!sl-!xE3f!xE+f!xE+f!xE+f!xE-!u//h!tk/g!u/1!sB4!u/Xi!sq$!sl-!u/3g!u/+g!u/+g!u/+g!u/'!zLGl!zL&j!zL9j!zLSi!zLDi!zL,80!zL2!s7$!zL8n!zLM!wo'j!wS/i!wo1k!sB/j!wo[l!sq$!sl-!wo3j!wo+j!wo+j!wo+j!wo+!tf+l!tf/k!tf[m!sq$!sl-!tf3k!tf+k!tf+k!tf+k!tf%!yUF30!yU&n!yU9n!yUSm!yUDm!yU-1!yU31!yU:32!yUM!wN$n!wN/m!wNZ30p+02o!sl&n!wN6n!wN+n!wN+n!wN+n!wN&!tHV1!wc%!sn%o!tH6o!tH+o!tH+o!tH+oO1O5!xnG4!xn%32!xn8!s=&!xnM31!xnC31!xn-2!xn32!xn;6!xnM!w0R3!u^%!vV$!u5$!#vB%S3S8!sB$3O1Q1F!s{&!s6+g02TJS84g02UQS85!t7A!t,&2O1O8!w=$!so%3!so%VcS86!s8$Q50p,1KO3Q1=Q!%=r%A!u@%f0O1Q6{Q1@O1S87O3O1S88!sK,+035f1O1Q!sB%!vH%i3@1xpB113@!vG%!y\1!uB$!y\$!s0%q!s0'!t}%3!y\K8!y\&6!y\96!y\S5!y\D5!y\-9!y\39!y\;:!%+$Q!xo%5!xo26!s6$Q84Q!xeJ5!xe'7!se%!t}$!x`%6!x`0!x>28!x>4!x90!tb/7!tbS6!tb'!tg%!tb/7!tb?9!tb>!ys27!ys+7!ys+7!ys+7!ysK<!ys&:!ys9:!ysS9!ysD9!ys-:!ys3:!ys;>!ysQ!x&,9!x&S9!x&';!uw$!x&/:!x&?<!x&?!tPP:!tP'<p!$Dl%!tP+;!tP?=!tP<!yR2;!yR+;!yR+;!yR+;!yRK@!yR&>!yR9>!yRS=!yRD=!yR-;!yR3;!yR;B!#4GR!wpL<!wp'>!tl%!wp->!wp?@!wp=!sg+?!sg?A!sg:!xW2?!xW+?!xW+?!xW+?!xWKD!xW&B!xW9B!xWSA!xWDA!xW-<!xW3<!xW;F!xWS!w/$A!w/?D!w/IB!w/+B!w/+B!w/+BO1O5g02Wg!$/~E3Dp+03Cfb!#Ab&XlS8=!s_/!sK%!z^'+03CO8!sQ%Z7S8>!#OG$!sH&!sD$4!sD%[AS8?!s8%!#BC%\XS8@!sV-p!sV,Q84!to,+03D!{C/!t&$g02]aS8A!s?0!&#t,O!vo8F!#<e?!s$'!sx$!uk4E!uk/D!uk$Q!uf+E!uf'D!u6&!ua$D!#8M%@!sL-p!sL/!u\1E!uC/!sx$Q!uW1E!uWDG!uWF!}'GI!}'&G!}'9G!}'SF!}'D!&fF,8B!}'3B!}';!&fIL!x?5G!x?/F!x?2H!x?'G!x?/G!x?2H!se'G!x?8H!x'/H!x?6H!x?DJ!x?G!u//I!u/'H!u//H!u/2I!u/'H!u/8I!ts/I!u/6I!u/DK!u/D!zFGM!zF&K!zF9K!zFSJ!zFD!&j|,8C!zF3C!zF;!&k#L!wo+K!wo'J!wo/K!wo2L!wo'K!wo8L!w[/L!wo6L!woDN!woE!tl+L!tl2M!tl'L!tl8M!tX/M!tl6M!tlDO!tlB!y[GQ!y[&O!y[9O!y[SN!y[D!&no,8D!y[3D!y[;!&nrL!wT%N!wT2P!wT'O!wT8P!w@/P!wT6P!wTDR!wTC!t]/Q!t]'P!t]8Q!tI/Q!t]6Q!t]DS!#SL@!y1FU!y1&S!y19S!y1SR!y1D!&r8,8E!y13E!y1;!&r;L!wE+!#:y'R!wE8T!w1/T!wE6T!wEDV!#WkB!tB3U!t-/U!tB6U!tBDW!#RG>!x_FY!x_&W!x_9W!x_SV!x_D!&u/,8F!x_3F!x_;!&u2L!w&2W!vn/X!w&6X!w&DZ!#VKB!sn$Y!t&6Y!t&D[!#Q3<!x+F]!x+&[!x+9[!x+SZ!x+D!&wK,8G!x+3G!x+;!&wNL!vV%[!vj6\!vjD^!#TwE]!slD_!#Ps:!wVFa!wV&_!wV9_!wVS^!wVD!&y9,8H!wV3H!wV;c!wVR_!vTDb!vT:!w:%!'ZoB!vZ$!#S>&^iS8!vd$b!#=f$!%2&&3bp!#RG$`@S8!#DS%!sB,!$JY+4?!sB5B!sB>!&Tr'I!sB4!ul/!s^4!uF$O1g02aDS8!#Ef%!%/8%u!&Rt+f1O2S8!&U6%!'9&%8MQ4aO2S8N!%Ak%2O2S8O!%:k'3gf4f3!%~I&S8P!vq+000i3A4len'!w#$Ai3B2P!s2%B!v^%bLS8Q!tu+!'\0'DO2S8R!s6$!w:$O2S8S!u'$g02c\S8T!w:-!u=,d!u=0UQ1uQ8MQ4hO2S8VQ!th1!t`%!tZ/e8S8W!wf5!~5%W!w'5!s?0!&VW+4`O3!%m-&gO2S8X!sK&c!to,Q4g!{8'!{2/!s$1!}{Gf!}{&d!}{9d!}{Sc!}{Dc!}{-Y!}{3Y!}{;h!}{M!uF%!|]2e!#6c$!|X3e!|X>e!|X>e!|X>e!|X>e!%t|+!|S18LQ8NQ!{|/j!{|1Z!z:>Q!{i+eQ8RQ!{P&Q!{K%e!{K/8UQ8VQ!ssBW!v85!zi-e!{&;e!{&3!zw+f!zwS!vQ/f!x$9f!x$>f!x$>f!x$>f!x$>f!x$Mk!x$1[!x$Hf!x$5f!x$6[!x$Ef!x$;f!x$;f!x$<g!x$P!#3wFj!#3w%h!#3w8h!#3wRg!#3wCg!#3w,\!#3w2\!#3w:l!$,pL!y9'h!zh9i!zh>i!zh>i!zh>i!zh>i!zhMn!zh1]!zhHi!zh5i!zh6]!zhEi!zh;i!zh;i!zh<j!zhQ!vO/j!wg>j!wg>j!wg>j!wg>j!wgMo!wg1^!wgHj!wg5j!wg6^!wgEj!wg;j!wg;j!wg<k!wgN!#3OFn!#3O%l!#3O8l!#3ORk!#3OCk!#3O,!&8e28!&8e:40!#3OTl!zO>m!zO>m!zO>m!zO>m!zOL42!zO1`!zOHm!zO5m!zO6`!zOEm!zO;m!zO;m!zO<n!zOO!vM/n!wI>n!wI>n!wI>n!wIM3!wI1a!wIHn!wI5n!wI6a!wIEn!wI;n!wI;n!wI<o!wIL!~pF42!~p%40!~p8!s=&!~pNo!~pDo!~p-b!~p3b!~p;4!~pT40!z1=41!z1=41!z1=41!z1M6!z11c!z1G41!z1441!z16c!z1D41!z1:!uU2!s?0!z1:42!z1M!vK/2!w'>2!w'>2!w'M7!w'1d!w'H2!w'52!w'6d!w'E2!w';2!w';2!w'<3!w'J!~4G6!~4&4!~494!~4R43!~4C43!~4-e!~43e!~4;8!~4U4!yk>5!yk>5!ykM:!yk1f!ykH5!yk55!yk6f!ykE5!yk;5!yk;5!yk<6!ykK!vI/6!ve>6!veM;!ve1g!veH6!ve56!ve6g!veE6!ve;6!ve;6!ve<7!veH!}PG:!}P&8!}P98!}PS7!}PD7!}P-h!}P3h!}P;<!}PU8!yM>9!yMM>!yM1i!yMH9!yM59!yM6i!yME9!yM;9!yM;9!yM<:!yMI!vG/:!vGM?!vG1j!vGH:!vG5:!vG6j!vGE:!vG;:!vG;:!vG<;!vGF!|lG!&n?%4!&n?84!&n?R4!&n?C4!&n?,8k!|l3k!|l;@!|lU<!y/MB!y/1l!y/H=!y/5=!y/6l!y/E=!y/;=!y/;=!y/<>!y/Fg02fLp!$hwA!'+WD5`!$P$&2S8m!s8%!#b{&2S8n!sJ&!uR/2S8o!s='!'OO-S8p!s='!#@:,2S8q!s=&!u~/2S8r!sT'!xP-2S8s!s:$!v8/2S8tO2S8uO2S8vO2S8wO2S8xO2S8yO2S8z!$$Y%mQ8!'X5F4C!|?&A!|?9A!|?S@!|?D@!|?-!%Ib28!%Ib:4E!#tyL!uq$1FQ8nQ8y!uzGG!uz&E!uz9E!uzSD!uzDD!uz-!%@_28!%@_:4I!uzM!uq$1FQ8oQ8x!uzGK!uz&I!uz9I!uzSH!uzDH!uz-!%9@28!%9@:4M!uzM!uq$1FQ8pQ8w!uzGO!uz&M!uz9M!uzSL!uzDL!uz-!%3S28!%3S:4Q!uzM!uq$1FQ8qQ8v!uzG!%hl%4!%hl84!%hlR4!%hlC4!%hl,9!%/%29!%/%:4!%hlL!uq%1FQ8rQ8u!uzG!%c~%4!%c~84!%c~R4!%c~C4!%c~,91!uz31!uz;!%c~L!uq%1FQ8sQ8t!uzG!'YL%4!'YL84!'YLR4!'YLC4!'YL,9!%$Z29!%$Z:4!'YLL!uq$g02gh!#>i]HQ2Ig02i?S93g02ijS94Q2IQ2KO!&m#$O!+JN$95!&Ik$96g02jBS97Q5:Q1sQ94Q4[Q1vg02jgQ2IQ95!&I<%95O2Q2KQ2!s7'!sg%8O<!&P9~!&P9fQ!&P4O!&-X$9!uS$9Q7;Q6r!&P?B96!&P7&!s+$!&#>~!&#>QO4O>Q86!yb%g02kIS9!xV$1sg02kfQ5=Q2IQ5P!&H9/1nO4O4S9;O3g02lBS9!'H9%Q9;O3O3Q1=!{e$u!$>A-l_S9=Q1<f0O2S9>!z-%9>Q4VO2O2S9?p!'xd$f2!&^>$O2i3C2HxpB013C!s+$@Q1=Q9?!$B5-4!$FQ1!sQ$113@g02m!~`$]!|1++04\p+01FO5!&%k'4]!~F%S!&xc$9@Q2K!#F\'O5g02nc!t5$!sl/]!&:i%!sl,^Q1jQ2KQ1t!sF$!sa%30;!v5$!s:$^O1!{{$!sX'`!sX%f0O!&=,$_!&,\'4RO6!sN,_!sN%p,1G!sz%W!sd$!t]/_p+01I!t]/`!uK'21O2S9A!ti$z!sR$O1O5p+04[Q!+wh,p+04a!#4b$!sj+bQ1fQ1W!&/r$9B!si$fQ5mQ1j!&u|$9C!&qB$9DO5!s`9OQ12Q2lO1O1S9EO2S9FQ2KQ9A!sW=76O1S9GO2S9H!tA,9A!tA&I!tA&J!ud/!se-3KO!uh$K!t}-!v$&VO2S9L!sn&M!sn&N!%GCK4!$A'%4!$A'84!$A'R4!$A'C4!$A',9O!#9H2O!#9H:!$A'L!v_+dQ!xN%!x84eQ!wx:eQ!we%!wO1eQ!w?%!vu+!sY/f!sr;f!sr8f!sr0!wgG!$8s%4!$8s84!$8sR4!$8sC4!$8s,9P!wg3P!wg;l!wgUh!vZ;i!vZ8i!vZ1!sW/j!sW8j!sW-!w1G!$0U%4!$0U84!$0UR4!$0UC4!$0U,9Q!w13Q!w1:50!w1Ul!v?8m!v?-!xh$Q!,-i1!v4$!uh%!s[+o!#4F%!#A?$R!#4A%!&e2$!#Xx'2@O2S9!'6P%9T!';e$9U!xV2!sq'!#:C$V!#54-!sq-bO2S9W!sq&X!#59%Y!sq:!#5g$Z!sq9!&;`'2!,/c%S9[O2S9\!t'&]!t'&^!t';!sD$_!vQ$W!sJ;1O2S9`!sJ$@!w3/!sG'1!v%$a!tp,9!'8X%9b!tM&c!%h=O5!'jq%5!'jq85!'jqR5!'jqC5!'jq,9d!zu3d!zu;5!zuT51Q!yw%!yP352Q!yE%!xv352Q!xk%!x2352Q!x#952Q!wt652Q!wi%!wS0!s]/3!tP;3!tP;3!tP;3!tP83!tP4!x{G7!x{&5!x{95!x{S4!x{D4!x{-!$#I29!$#I:59!x{U5!w8;6!w8;6!w8;6!w886!w85!s[/7!t5;7!t5;7!t587!t52!xEG;!xE&9!xE99!xES8!xED8!xE-f!xE3f!xE;=!xEU9!vu;:!vu;:!vu8:!vu3!sY/;!sr;;!sr8;!sr0!wgG?!wg&=!wg9=!wgS<!wgD<!wg-g!wg3g!wg;A!wgU=!vZ;>!vZ8>!vZ1!sW/?!sW8?!sW-!w1G!#p'%5!#p'85!#p'R5!#p'C5!#p',9!$'229!$'2:5E!w1UA!v?8B!v?-g0320S9ig032QS9jg033YS9k!sQ&Cg034_S9l!tO$g035cS9mQ1sQ3d!'uZ$S!s0%Q1W!s9'!'}@%!s=%!#Ab'!sL&!uv$B!s6'p,1G!s@'z!s@0!#v:+!sO'EQ3fQ1!&Fe$3S9n!,&:+O3O3g036@S9o!s0$7GS9pg038JS9qO4S9rO3S9sg039NS9tg03:VS9u!,?H0!s%bKO1S9vO1S9wO1S9xO1S9yO1S9zO1S9{O1S9|O1S9}O1S9~O1S:0O1S:1O1S:2O1S:3O1S:4O1S:5O1S:6O1S:7O1S:8O1S:9O1S::O1S:;O1S:<O1S:=O1S:>O1S:?O1S:@Q1iQ2Kg03;^S:Ag03<fS:BQ:AQ9uQ!sO%Cg03=nS:DQ57O1O2S:E!#Gr$:FQ:DQ1bO1S:GO2S:HO4S:IQ3dQ9jQ9tQ:FQ1b!u`$;O1!sR$nO1O4S:J!sJ%g03?6Q71g03@>!sF'!sN/K!sr-@Q1~Q2KQ:AQ!to%:C!sQ$i!tb%L!tb&MQ!tZ%NO4S:O!sf-M!tZ:P!sJ&!t;0C!v6%Q!x_2!vS%QO1S:RO1S:SO1S:TO1S:UO4S:V!sh-!tq%UQ:DQ2VO1O2!tn&W!tU:X!tU7@Q9G!uj621!uj%Y!sz&Z!uj&[O4S:\!sf-Z!t;:]!t;:E!t;$YO4S:^!v+021!v+,!ug%_O1S:`O4S:a!sj0!sP%:EO4S:b!sj057!sj-!se$cO1S:dO4S:e!sP-U!'-`$!sP'!sK$fO1S:gO4S:hQ3fQ9jO1O3S:iO3S:jO3S:kO3S:lO3S:mO3S:nO3S:oO3S:pO3S:qO3S:rO3S:sO3S:tO3S:uO3S:vO3S:wO3S:xg03A0S:y!#4t&!#5G'Q9cf0!'6>%9cQ1!'6>&9cf0O!'6-09cO2Q24!sM$wQ1PQ4=Q25Q7KO2S:zO2S:{O2g03B>S:|Q9cQ:{g03BaS:}Q9@!&iz$!#eY%sQ25Q1!u>$~O1S;0!tD'@Q1f!s~&!#Nw$25O2S;1!tH&!s6'2!#8F+g03CBS;3!t1+!'\N%!sN$4Q1!+7Z&;2!sB%;!'8]$O2!se,iS;5!se/!tj%2S;!,R3&25!se&uQ;2!#:G$!se,DPS;7!se+:~!uA&;1Q!'~L+g03E6S;8!sM62Q9@!sM'!s[$!s:$1sQ:}Q!#U6&;9!vW,5j!vW%;:O1S;;!vW'S!vW&5j!vW$!s_'<O2Q9T!vL,S;=Q;3!sF,>Q5}!vB,9TO2S;?Q1vQ9T!sH$!u^'S;@Q;5!s^,AQ1v!tY&2S;B!vF&5j!si$Q1uQ9T!vF0S;CQ;7!sf,DQ;:!ux'<!vG-S;EQ;8!sN,F!sN,9TQ9S!sN,G!s_$!s=$!vK$p!'a/';HQ!yg'!'9Z$!yh,!sK-IO2Q26!v8/JQ;3!sG-KQ!yU%6U!xq$6!yM0S;LQ;5!sT-MQ!yD/26!u|%!,W9$!s\-NQ;7!s\-O!xw-I!u}0PQ;8!sO-Q!sO,26p,1G!sP,R!sa$s!t:$sQ93!x=,1ff?!#X@$;SO2S;T!{f$SQ:{O2S;UO2S;VQ1FQ!s?+!~5/!tF%WO2S;XO2S;YO2S;Zg03E\S;[Q;TQ;U!s+$Yg03FES;\!s4$TQ70p-0Q;!z3$Q97Q!#r]%vQ1sf0!#qF&v!s=%g03FkQ1v!#qq%1i3D1y!sJ$D!sP%S;]Q;SQ;S!#42%;SO2Q:{Q;Xg03GIS;^!t-'!s%/w!t:0!s19w!sS&!s~$g03GoS;_!td+HRS;`Q1w!tg&4O2i3E1m!sc$Ei3F1n!s1$FQ1PQ1P!'E#&PO2Q:zQ;WQ!tf84=!tfE!sJ$!tf+Q!ta'Q;`Q4=!t\,!tW%!tR&!wt$Q98Q7KQ25g03I6!#|e%!tF&[Q4[!t>:5:!t8&!+@#%!t$%@Q!#}$$98O<OBOBS;aO<O6S;b!#}'&!#|k,!#}'-!#|w;!#|_E!'mK$!z1%c!'mK+;W!#7{';!'k82;d!'mK/;W!'mK3;e!'mK/!sh0!sF$f!'ag%!s%/3dQ6^g00Z<S;gg00ZhS;h!'ga$[QS;iQ1sQ2IO2S;jQ!s?$Q!s:&HO2S;k!s:1>O2S;lg03I[S;!'hO$3JDS;nQ!$${&;o!sR';O2S;pO3S;q!#I<&0]8S;rO2S;!tf&Q;g!t/1JO2S;t!s:%g03JmS;u!s1%KV!s-%L7!'nK&;vQ;kO3!sg1=O2S;wQ!tB'Q!t=%x!t='!s/+!''E'!#K&&S;y!'ma-DS;z!s}$!s+-!$%Z%f5!s<0!'n1$!ur${f5!sK'O4!s2/O4f2!s[64O2S;|!s[>1Q!tT5!sa%3O2S;}!sa;S;~!sp1S<0!',sC!'-2U!'UE%!$+++!',y&h!srX6tQ!'oK%2Q1ZO1S<1O2S<2!t,+!sf?<2!tZ0O7O8S<3!ta,!ulOg03LUS<4!'1<Urg03M9S<5Q7:!tY'6S<6!'15N!u{&ZO2S<7!$0<%57O2S<8O3S<9Q<5!'r^&3M`S<:!tH%Q6oO3Q<2O3S<;!'1i,!uxB!'u:7!x1^<7!'3{&<<!udG!uY+4!uY$=O3S<>!xz$u!x:+!t]X!s|%79O2S<?!th0!y`B>!'sN/!tN%!vcB!tmV!tb$g00egS<@!xe,2kO2S<A!{p-!#5E$<BO3!u5+!'w:8!z$$C!t|F!zAFm!v`,1VO2S<D!$7]&[O2O3!sA'OQ77O1S<E!s;%tQ<B!xl+F!~ng!'@\'uO3S<G!t'+H!v{BGQ7;!':X,7O8O8O8S<IO8!':eBi3G4__x!#>}$Gi3H4__x!'Ex$Hi3I4__x!'F:$Ii3J4__x!'F[$J!sd$@!#<r5!#Nz,f5O2S<JQ1vf5!#HT0<KQ:~Q7Q!s5'L!#GJ%1ff5!+0+%!#Is%f2O2f6O2S<M!#N+'5NQ1FQ<J!%Oh%5!|[&N!'xs+Q1uQ79f!++`%<N!'x{,!sB&Q1Tf5f!s<$f8!sM%1f!s%$V!xd$Q<EO2S<O!sj%!#Hh,5!#Hh$<PO2S<QQ1vQ<PQ22!uS,!#@w/<R!s;2!'z-%3G!s+$H!s+$I!s+$J!sD$@f0Q55fP!$6j+,1KfQfUfVp+01Up+03dp,3HKWO;S<!$=R$Bi3K8__sat1!'tl$3Ki3L!s8'8!s8$Li3M!s8'9!s8$Mi3N!s8&!'to$3Ni3O!s8'1!s8$Oi3P!s8'2!s8$Pi3Q!s8'!yl$3Qi3R!s8'4!s8$Ri3S!s8'5!s8$Si3T!s8'6!s8$Ti3U!s8'!u&%Ui3V!s8'!u&%Vi3W!s8'!u&%Wi3X!s8&5!u&%Xi3Y!s8'!u&%Yi3Z!s8'!u&%Zp!$@L%i3[2r!sL%[i3\2q!s2%\!s+$!sR%!uJ%!u>%!u2%6i3]2r!t<%]i3^2q!s2%^!s+$!u2%!t~%!tr%:!s+$;!tB$0i3_1q!s7$_!s+$!}9$3!}9$3>!s+$?!sO$7O3O6O8Q3!+^T$@O1S<TQ<T!#jq&?Q<TO1S<Ug03NCS<!$d&%5D!#k|$g03OCS<WQ!#iW$FQ!#iRdC!#iR;CO1Q!#i,2Q9oO3Q9pQ9qO4S<XQ:@O2S<YQ1iO2O1Q2KO4Q5IQ<Tf0O2S<ZO!-/J'3PGS<[f0O1Q<WQ<XQ:HO2O3O2i3`2bspB013`O2eQ!#l;+Q9rQ:IO4eQ9iQ9jQ9sQ:JQ:wg03QDS<\!sN'!uq$47Q9@p+01K!$Jx0hQ!$-^&<]!#Y?&\!+7I-9]!#K}1<^!$KV&!#M]R!$KV,5h!$-W'<_!t8'!vK$`!tI-b!tI3a!s_$!$@g%<b!sN'AO2S<c!s_-I!s_3d!$Lp%5hQ!$@^&<e!sT'L!uf0M!sb3f!$MNY5o!#[Q'<g!t+'S!t:%;?!t21h!th$!$45%<i!sT'W!th0!#PO2<j!$NZ%5h!$E7'<k!#7L&j!sb0C!sb3l!+;a'!'QKS!#=r87=Q6jO7S<m!#>D'!'}zD!#<0$S<n!#<3&!#;|&!|-$of1O2S<pQ!'~'0!#8r$S<qf0Q49p!&'g$4:O!t4%BpB213K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Zi3a!#6X&!#5~$ai3b!s8'!#62$bi3c!s8'!#6>$ci3d!s8'!#8J$di3e!s8'!#6>$ei3f!s8'!#6J$fi3g!s8'!#6V$gi3h!s8&6!#7$$hi3i!s8'!#7p$ii3j!s8'!#7v$ji3k!s8'!u&%ki3l!s8'!u&%li3m!s8'!u&%mi3n!s8'!u&%npB212]S<r!#3L/<]Q!~th<_Q<aQ<bQ!}f+<eQ!}6\<gQ<hQ<iQ!|6+<kQ<l!$Wp`!#R_$<=!$WeB!%g}%7O2!$Wm-!zU~Z!s+$a!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$!x]+s!x]=!+M{$!'Uk']O1O1S<tO1S<uO2S<v!#^K+<u!#^K'!#f'$!sH%w!#4I2x!#^V/<u!#^V3<y!#^V/!sh0!sF$z!zE~!zEj!+Kc-!#7$S!#TpPj!#OfGoQ!#T8${!#T8J!+IBA!so&!#S[8!s_F!'c^'0Q<tO1O3S<|!#X2,!#9LD!s+$!+G<=!#MG$}!+G<2<}!+G<447O2!y}3!+G9579p,1SO2Q4!&Ur$+01PO!+?y$!~]~!~]}i3o!#8N&!#:@$oi3p!s8'!#:@$!+K{$]S<~!#8`~!#8`~<l!};C!#\xVo!#Wr/<8O3S=0!#Wr&=!{hB=0Q7;Q<{!}:-!'kLCFQ1uf0!+OV%7O2S=2O2S=3Q1vQ=2Q<}!#TK%!'kB&SO!+H,$!#:6~!#:6~12]O:Q3?Q!#P0-<UQ!#O{2!#Me&FO2!~H%!'N|'O4Q!#N@+Q!#N;0!$0_%2O3S=!#t`&!#N=6J!#N=0KQ:vQ7G!sy'W!sJ$!sr'S=5Q=5O3!sk4KO4eS=6!sn-OQ:uQ!$-o-!$bI%Q9DfN!$-o&D!xf$!$#E$D!$-o4D!$,M%DQ:{O2Q:|!s1%Q:}Q1j!$'O$!$-9'1j!$-9/!sF&S=7!sj%!s6+8!$#Y+Q;3!sn,!$-%,=8!#={$=8!#^+/Q;5!sU,!$#S,!sU%uQ=8!$#S/Q;7!sU+!#~{'=7!$#L,Q;8!sH68Q1j!sH+=7!s:'sQ;9Q;=Q;>Q;@Q;AQ;CQ;DQ;EQ;FQ!$&l1;HQ;JQ;KQ;LQ;MQ;NQ;OQ;PQ;QQ!$$=4;VQ;ZQ!#yP~Q;cQ;dQ;eQ!#x<7!#ts+Q!#rPD!#p+ZQ!#o4P!#lN'1iO2S=9O3S=:Q<5Q!#nc6!#evF!#en$!#ef$!#e^$!#eVA<KQ!#d}01iO2Q!#dl,!#bqTQ!#bE&pB!#6-~!#6-$2]!#>u$3[!s+$!#`%A!s+$]!s+$!#_uG!s2$!#_pK!#6^CYQ1~!#]u+!#6Q;N!#]f$!#6I;O!#6I0PQ:tQ!#][41j!#][$<rQ<sQ!#?\~!#?\~!#?\~!#?\+!}0%!}&'S=!#wCA=;!#?\`!~L%=O2S=>Q1vQ==!#?\~!#?\~!#?\lM!#?\;!#?=?P!#?=3sQ!#>_/VQ:r!#>_-!%$~'p,1GfS!#>a$!$>?$!#>b%!s?$!#>c+!|E~!|E~!|EF!|-B<5!+az+!+:sA=?!v[+f0!vY%1!s>$@!%,M$!{1~!{1~!{1/Q!-sP%!#DO%!s2&!$A}%6T!-jy$!sE%S=A!#xR$!s=,;XO2S=BO2Q;[Q6TQ=A!s+$BQ;\Q6TQ6!$AD&6!$ADB;]!zx'!#F:$!v{$!$@x%Q!$<k$!zn~!znq!#C4,!zzU!+CT9b!#C<B!+Cv-!#kc<!|$B!$%t-S=CO7S=D!#ByDQ1sQ7!,{/$nf1!#~e,f2O2S=EQ1vf2!#~Y8!+=\-5Mp+05Q!#l1~!#l1-!s+$!|av3o!s+$!#Xc%O4!#A|M!#8~$CO2S=F!#x~/!#B/;UO2S=G!#B2?V!#9>0XQ:q!#B20!+fa$Wp+02g!#8b~!#8b~<l!+g415OO!+DA,!#7A~!#7A}!wS~!wS~!wS$C!u?$!w=~!w=~!w=;<vQ<xQ<yQ!#mr~!#mrj!#9^X6}!#U;I|Q6tQ!#kSKQ1sQ1uQ7d!,Pi$=H!s4$5!#jm3!}u+3K!}u~!}u~!}u,!#8U0!#QY~!#QY~!#QY}!+\H'S=I!#|^A\Q7;Q6|!#QKZ2VO2S=JO2S=KQ1vQ=JQ7d!#QK1G!#QK~!#QK~!#QKYW!#QKXX!#QK3p!#QK0\Q:o!#i+/!%C[%Q9JfF!#i+&J!#Mk'Q9J!#i+4J!#i+%J!#i++J!#i+%9A!#i+19A!$p?0!sF%S=L!sj&!s6'M!#i+0!sn+!#i+-M!#i+%M!#i+3!sU+!#i+-M!#i+%M!#i+3!sU'!#hb+L!#i+1!sH5MQ9A!#i++!s:'!#i+~!#i+~!#i+~!#i+~!#i+&21O2S=NO3S=O!#i+~!#i+D21!#i+~!#i+~!#i+~!#i+j9G!#M{E[!#i+A\!#5k0]Q:n!#i+59A!#i+~!#i+~!#i+~!#i+9!}0$P!#>_'Q!#i+AP!#i+`!~L%RO2S=SQ1vQ=R!#i+~!#i+~!#i+lZ!#>_X]!#>_3m!#>_0^Q:l!#>_/!%_G%Q9AfJ!#>_&AQ!#>_+A!#i$~!#i$~!#i$j=PQ<5Q!{t+!{BF!#>|$RQ=R!#i#&!{%~!{%~!{%5!#CZ%!#DF'A!#hz+<cQ1v!sC'S=T!#bf$!s<+!#hx$U!#hx$<cQ=T!s+$UQ;\Q<cQ<c!#hx%<c!#hxC!zl%!#F+&A!#hu~!#hu~!#huu!#hHY!$C441_O1O3S=V!#8Q'WO7S=X!$m3e!|W-!#9JD!$lz/!#9LG<o!$D/%42O2S=YO2S=Z!#K'+!,/=$1O2S=[O2S=\Q1vQ=[!#j<2!}i+p+04<O2S=]pB!#j4~!#j4~!#j4aYQ9E!#C+EY!#C+A^!#:80aQ:k!#9~/!%}C+5BO1!s0,fR!,R|&!sB,!#6b&!$fE'!#:B~!#:B~!#:B/=?Q=@f0!uL&bO1!#8~~!#8~~!#8~0!w~,!#9,&!s8/!%>/0!s?'O2S=^Q!,L-&!sc+S=_!#9M$!sC3!#9T$`!#9T$=^Q=_!s+$`Q;\!s/$^!#9T%=^!#9TD!zB6!%;f&!tm,!#9i~!#9i~!#9i~!#9iN!#{3$!#9i/!%7>$!#9f&a!$Vi,=D!#8KMvf0!/k}$=b!yB%7@Q1vf!/rz$O2S=c!#840!xD&dO1p+05U!#in~!#in~!#in8!#87N=FQ21!#87E`!#87Aa!#870bQ:j!#87/!%cF%Q9@f1!#K7&@!#7z+9@!#K7~!#K7~!#K7k0Q<5Q!$Vi'!#K7K2Q=2!#K7~!#K7~!#K7?@!#K7+@!#K7,`Q1v!sC'S=d!#K7%!s<'!#8a$e!#K7%`Q=d!s+$eQ;\Q<`Q<`!#K7&`!#K7E@Q9@!#K7&@!#8L~!#8L~!#8Lu!#J0h!$_;+f!|$D!#J3T!#Iu3!$_A$gO2S=hQ1vQ=g!#Iu5Q!#Ih~!#Ih~!#Ihg!#8WGE!#8WAb!#8W0eQ:i!#8W/!&JR/!s/+fU!#8c%!s@+!#58'!sI+!#Id~!#Id~!#Id6!&MK'1S=!xE$!#7U~!#7U~!#7U&!w~+!#7[&!s7-!#7a%4LQ1v!sO1S=j!#7g$!sB2!#7m$k!#7m$4LQ=j!s+$kQ;\Q4LQ4L!#7m%4L!#7mD!z&4!#7y%!wI+!#8#~!#8#~!#8#>!$v;$!%[k:!%Z',m!s+$nQ1sQ4NO2S=lQ;j!%Ya+wQ;pO3S=m!%YW%!%YB+!#8~'!%W^4!%Y:3|O4f2!%WZ,=nf5Q;~!%XE9!s_-{!%X;0!%X81=o!#KnY!#Kk@!%L]&!%NL%=pQ!%WT'2UO2S=!--r'<CO7S=r!#{lC!%M&\!tD$7gO!%Xg&S=s!%Oy:8O6S=tO7S=u!t_Z!#N}C!$ul':Q1sQ=!-J`&4!$aX$3Q6tQ!#as,v!%SS[<<!u[;9O6S=wO7S=x!t&D!v}B7;!%T#&7O2S=y!u-+z!#Q9/!s$'!$#Y_B012Ai3q4__p!%Pm$q!}X<!#@E%!z>%f3O2f5O2S={Q1FQ<Jf!t{$|Q1FQ=E!%$u%2Q4=f5!wM%!/OF%=}!#G?%Jf:O2S=~Q!$OO$5O2S>0!s@%!%QP%!%N{9!$%#R!s+$!'+L$!%=5$Q4WQ5!'7p,!,QV'!&Oq%G!#7$'p+03^p+03hp+03lp+04<p+05QO!w&%!#TE~!#TE~!#TE`57!#BlEd!#BlAe!#Bl0!&'0'!#Bq-!-3T+!-3X%f!$bd'!#eY$L!s3&!#B`~!#B`~!#B`6p,1E!$a>~!$a>~!$a>2E!$a>,E!#BN+!0PF+:{O2S>!$['%!s=,;XO2S>2!#BD$2YQ>1!s+$2Q;\Q2YQ2Y!#BD%2Y!$a>F!yU$!$a>'E!#S6~!#S6~!#S6vD!#c[\22O2S>3O2Q!#cI2!}d&4m!#cC~!#cC~!#cCeGQ2V!#5|Eg!#5|AhO4eg03RYS>4!#6%$O2O6!s$Cg03S:S>5!sq/!&<r%IQ:xO3O4S>6eQ>6g03TA!t#$!tF'DQ<XO3!sU'h!s/'!&;z&!&<U'!&<x'!&=S'!&=v'!&>0+\!sA4!&?`'V!sA4!&AR'O!sA4!&CI%Q:I!#8u&!%]|0!s$7S>7f0O4Q!u}+DQ<XQ>7O4S>8eQ>8g03UOS>9!w_$=!&L2%G!0Li&PQ1QO3O2S>:Q!0m8$F!sO9[!sO+;Q1cO3S><!sR<e!sR+=Q1kO3S>>!sR53ZO2S>?!y`$nO1O3S>@!sL6\O2S>A!sL$r!uU$O1!sS%BQ5xO2S>CO2S>DO2S>EO2p+05=Q>9Q><Q>Ep+05<!s4$>Q>Dp+05;!s4$@Q>Cp+05:!s4$BQ5xp+059Q1QO4!s$'!tY,>:Q1SQ!%cc'G!%cceD!%cc;D!%ccC>FQ:@!&R72>;!tr&>FQ:G!sD4=!sD-L!sD4?!sD-!%<m'!sI1A!sI,9uQ:SO1S>!t5'5xO!&R['S>HeQ>Heg03UjQ>F!x3&dQ5<!%eC$W2S>IO2S>J!''&%>IQ1PQ:@O4Q3dQ!s=0[Q:G!s=6eQ:L!s=6m!&H[+!sB4qQ>!sp$fQ>J!|c/S>KO3S>LeQ>LQ>9Q1FQ45!#=4$!0u@U!s%~!s%0!-k:HS>M!sKE!s$AS>NO1S>OO2S>P!$tP%!#fR'WO2S>QQ1vQ1WQ!sJ%RO2S>S!sM&4|!vg$!{s&95O2S>TO2S>U!sG'TQ1v!|-,!si%VO2S>W!t81!|A$EO1O2S>!-M5$!s8'Q1OQ>MO1S>YO2S>ZO2S>[!sc&!$|]+1!/zB4!-124!s%~!s%7`!wDE!s$cS>\O2S>]O2S>!0n60!#3q$!vp&_Q!$'Z'EO1Q!vh%`O2S>a!wo'!#aR0!wo%bO2S>!0n#&!#FQ+!w2%>N!tO%dO2S>eO2S>f!#7T%gO2S>hO2S>iO2S>jO2S>kO2S>lO2S>mO2Q>9Q45Q>P!#LQ~!#LQ~<lQ<nQ!%jA1=!$}6~!$}6~!$}6&!$kS~!$kS~!#eb%Q!$04n6jQ=WO7S>n!$^dI!$0D$pQ1s!|K&!-pZ'>p!%_8I!%q[&f1Q=!}X$q!$0,$!sv%r!#[m22@f0!%^J+!z=~!z=~!z=1O4Q>9Q>SQ>m!s/$QQ>R!zQ~!zQ~!zQ&!#b^<!#m;4!&If1!$VX%2S>sQ;pO3!#m23S>t!#m58}!#lu-!#lk7;|f6!&F7%6O2S>uO4f6!sZ-6!#m;1!s6';{!sM/!s$%S>v!#m7v!&>`%!&<w$oQ<BO3S>w!#m&&=tO7S>x!#ipY=sQ=wO7S>y!#mk~Q1sQ46!#mk'!#k3::O6S>zO7S>{!t\}<A!tTB;O6S>|O7S>}!tTC!#l%,!$mp:F!#62H!tj&!xR+DO3S>~!$,X&8!#m,bi3r4__x!-^5$r!#m;-!#m3$i3s4__p!&>z$s!}dB!#B6$79Q5c!&>+%?0!#BK'!s6%1f8O2S?2Q1FQ?1f:O2S?3!s3&<O2S?4!#m6%!sT$5Q1uQ<O!s3%6!#C;&Tf6!&Cf$?7!#mFE!#mLG3r!#mR4!s+$s!#mX%QQ4WQ5!+0[,!#mI'!#mZ%p!0DD&p+03`p+03ip+03mp+04=p+05R!&>+%@p!#A6~!#A6~!#A6~!#A6~!#A6~!#@~B!#z#-O7S?8!~TI>~Q7;Q!#AU'!#ART1uf0Q4!#W1$?9!|b$Tf1!|E&:Q>OO2!#Aa80!'FV'A!#Ab~!#Ab~!#Ab3UQ>lQ>9Q4|Q>T!#Me~!#Me~!#Me-~!'fl'+03a!#Mi~!#Mi~!#Mi~!#Mi~!#Mi~!#3YH!$-l%}!#Ao'!&-WJ!#N@$99!#3^a}O!&}d$f1Q95!#3P:|!zc~!zc~!zc<!#3S%WQ>kQ>9Q4TQ>V!#3S~!#3S~!#3S-W!#@c'p+03i!#3T~!#3T~!#3T~!#3T~!#3T~!#3TC!&c0'!#3W$UO2!$;C1!#3_,!#ZAV!&:G'U!$7v%O2Q!#ZC:T!zF~!zF~!zF=!#37%[Q>j!s/$XQ>Z!#37~!#37~!#37,!#n6'eO!/<E%!s5+p+05W!#f`~!#f`~!#f`~!#f`~!#f`~6jQ!$o1/!#f]LY!#@&+!&Y7H?;!#fZ/b!#?G&>Y!#?G6S?<!/fB%n!z=,!zI~!zI~!zI@!#3J%^Q>iQ>9Q6TQ>!%eo~!%eo~Q!%jD4RO!%jD~!%jD~!%jD~!%jD~!%jD-1!%ey~!~k0\!~kLQ1sQ=H!~X&\O!%eu9L!yN~!yN~!yN/!~7&aQ>h!s/$_Q>`!#>[~!#>[~!#>[1z!#>[0z!#78,V!#>[~!#>[~!#>[~!#>[~!#>[-Q?;Q!#;}-z!#;},!wk~!wk~!wk<!|l&cQ>gQ>9Q4LQ>b!#TZ~!#TZ~!#TZ-Q!$\Y/m!#H9~!#H9~!#H9~!#H9~!#H91!$nZP=l!'I2$!$nA>!$lwD!$kkD!$jT[=wQ!$ia`>z!sdE!#{`,>p!$hcn!s8$qp!#zFC={Q=|Q1Ff9Q!$h&,;O2Q>0!$go$!#p'/!#yGY!#yA=L!$gvP_!#yB6O>p!#7H~!#7H~!#7H0fQ5xQ>9Q2YQ>e!#7H~!#7H~!#7H,2Z!$]d&n!#XV~!#XV~!#XV~!#XV~!#XV~6jQ=C!#XVWd!#XVQ!#XS->3!#XS'd!#pt92Y!z-~!z-~!z-8O4!$\$/!$\0/!$2d%g03X:S?=!$\2%H!$\2eE!$\2;E!$\2C?>Q:>O2S??!wp$Q??Q>OO2!$U91?=Q?>Q:?O2S?!0Zi%?@!sO>QO2S?A!sO&AQ95!sO;RO2S?B!sO&B!sx>SO2S?C!sO&C!#`+$!sO8TO2S?D!sO&D!#Th$!sO8_O2S?E!sO&E!sx>cO2S?F!sO&F!tr>fO2S?G!sO&G!|H%2!$^S/!s$'S?HeQ?Heg03Y>Q?>!$^V%5:Q1sO2S?IQ5>!'j`%:>Q>OO4S?JQ3dQ!s@0?!s@&K!s@4QQ95O4S?L!s@4R!sZ&M!s@4SQ>YO4S?N!s@4TQ>\O4S?O!s@4_!sZ&P!s@4c!t6&Q!s@4fQ>dO4S?RQ3fQ?IO1S?S!z`1O3O3S?!x7$UeQ?UQ1QQ5xeQ5xeg03ZG!|I&I!|IfF!|I<F!|ICQ?!zR$VeQ?VQ>9g03[PS?W!$kB%H!ts&J!tsfG!ts<G!~>EXQ5>g03\XS?YQ3bg03]^S?ZQ!+3c$!$^O'<1O1S?[O!s,$\O3S?]Q3iO4S?^O4S?_Q1FQ!uS-!s}$Q!sx$Q?Z!+3Q%1!0n3$!2X|$?`O3S?a!sk&bO4S?c!skBMQ1bQ!s^%d!s^&eO4S?f!s^BCQ57Q1OQ?[O1S?gO3S?h!sf&!s'$j!sfBW!tF,k!s^&lO4S?m!s^BZ!s^,n!s^&oO4S?p!s^B!+0Q$@O3S?q!s^&rO4S?s!$^X$?tO2S?uO2S?vO2S?wO2S?x!$^N$!#3v$9aO!'[/'WQ?\!/o@%!$Rc~!$Rc~!$RcC!$Qz,!$PVD!$OWD!$O8D!$M|D!$Lp~!$Lp8!$$y$>~!&sY$?y!$Lpkp!$Lh9p!$L`F?0Q?2Q?3Q?4Q?5Q!$Kj+fQ?7!&_&$!$Kh~!$Kh\bp+03kp+03op+04?p+05T!$Kh~!$Kh~!$Kh~!$KhJ!~P/!~t;!#Lf}!$JwJ!|U+!#LM$?\!$2P&!0%gK!#LU/?!#7:$fQ?:!#7/+!$2=8!$Jw+C!#LX~!#LX~!#LX0!%_{+Q<WQ?!'dY%?z!~U&!v7'z!v7,O2eg03^dS?{Q?XQ?]O2eQ3bp-0Q9<!#;h&^O3g03_iS?|!#<1-9:!sG-S?}O4Q!sl&}O2n01!0`x$20101eQ?_eQ>9Q?cQ?x!#;~,c!td+9bQ?`!#;~~!#;~~!#;~4!#7:/!|K3!%U,B4Q;}O4f4!$fZ,4!sO0!$g'$2O2S?~f4!%U[$4!+-r1!%Ui+@!+-4z6tQ<!$I/&!#fbC!#<?E!%z[-!15C&O3S@1!t237=O8S@2O8!#h$Y!$g0K12Q3!/QA$!tP%S@3!$eb:6O6O7!t^}!%Xh'S@4Q!+$,G!#js;=t!sd-<H!#@9$S@5!#@>X!#@21!{g8=hQ5lQ=E!#7-$S@6!s/%!#4`'f4O2S@7!'{Y&@7f7!s0+9!#3%%nQ1ff!0vm&!#@>4S@8!#@GD!%SQ7Q!$K7-!#@2/Q9bfA!#?}1O!&T$$!#8x~!#8x~12]g03`mS@9Q9@!#?}~!#?}~!#?}]!$~XJ=0!#?j\>qQ1u!%u\&!#?b8!$~>'?O3S@:p!#?d~!#?d~!#?d&2!#?f8FO2S@;!'aD'uQ1fQ@;!#>$+O2e!#>s&a!#?a6bO3Q!#?\:bO3S@<!#?\'@<!#?\5c!#?\$fQ?w!#?\,D!#?\+C!#?\~!#?\~!#?\D!#?_A!%m?$!%#h0!%m,4!#?12=!#?1|=:!#=}2!#=x]@3!#;k^@4!#;k0!#VP:x!#VrM!#<W&O8S@>!$$,m!#Ub;!#;z&2!#Iu&!#<e-<Jf6O!$$9&8O2Q=~Q>0Q<Q!#Uf:S@?!#UoJ!#<TQp,1GQ9Cf1!#UW6!%hu~!%hu~!%hu&2]Q@9Q1j!#<X~!#<X~!#<X~!#<X&;!#<Xb!1;k$i!#UC;Q!#<O~!#<O~!#<ODMO2S@@!#<O1@!#<O7d!#<O6e!#<O=eO3S@A!#<O+A!#<O5f!#<O$jQ?vQ>9Q<`!tR%p,1SQ?g!#<H~!#<H~!#<H-!{cY!+6o,=f!{9P<pQ=h!#Dc89!#Dc,pB!#d@~!#d@~!#d@~!#d@~!#d@c!%JsK!$oj0?g!#d@`!#5z,!}H+!#5z~!#5z~!#5z@!#5x7CO2S@B!%~1$!#5x'B!v%,!#5x,h!#5x6i!#5x=iO3S@C!#5x+C!#5x5j!#5x$mQ?u!#KI+!,Om$2!+E2%@D!+Ti$@E!tp,D!#K_~!#K_y5h!uI'!u]&2WO2S@F!+Fq+@D!#ZZ0!#L:]!#KQ~!}8%=yQ7[!+`},!#K\6!#IA~!#IA'7_!#I2+!#HU~GQ@Df4p!&2G&0p+04@p+05U!&2L~!&2L~!&2L0!#H[$2W!#9r~!#9r~!'csf!{c@\Q!0y_R!0yJ$7^!#9L3!$pa+PO2S@!,xa$!#HO~!#HO~!#HO=WO2S@H!#HO1H!#HO7k!#9U6l!#9U=lO3S@I!#9U+I!#9U5m!#9U$pQ?t!#]x,J!#]x+I!#9?~6?!{X&!{d%!#vV~!#vVE!#u?~=O!#8V@!#pL~\!#8M,!#oLvI!#oL~!#oL~!#oL=Q@9Q9A!#Ym~!#Ym~!#Ym~!#Ym&P!#oGc[!#Yf~!#Yf~!#Yf\ZO2S@J!#8=1J!#8=7n!#8=6o!#8==oO3S@K!#8=+K!#8=5p!#8=$s!$c'%@!tp$2\!#Y]~!#Y]~!#Y]%Q7]Q!1?h,5T!%0T~!%0T~!%0T~!%0TD!#E:~!#E:j!#X'12@!#X'SQ!#EM'!'>:$@!#Wz5Q!#EG~!#EG~!#EG,!#4-7UO2S@L!&H%$!#4-'L!u{,!#4-,q!#4-6r!#4-=rO3S@M!#4-+M!#4-5se!$d?3g03bC!sx/!$^:$!s{$O2S@NQ?^Q3dQ@NQ?b!s/'e!s/'i!s/'l!s/'o!s/'rQ3fQ@N!&Fi2S@OO4S@PeQ@PQ9iQ5<Q5<Q>IQ1sO2S@QQ5:O2S@RQ@RQ5<Q!s7$p-0f0!sM+p-0f1g03cLS@!2TC%Q5>Q1=Q5:!'Tc+!$[6$P!$[6eM!$[6;M!$[6Bf1O2!,Q@$f!,O[%t1si3u1kn200113D!1{]$13t13ui3v1a!s?&v!s?'D13FpB013vS@TQ5>!v0%Q5>!v'%!$\#$O4Q2KO4S@U!wD$R!sN7FQ1bO4!'Wd+S@V!sS=@Q1~!s{+W!sN=M!s{4X!sS=C!tx/Y!sN=W!s{4Z!tx?9G!s{+[!sN=Z!s{4\!s{@E!s{+]!uH?21!sN+^!sv?!sN-_!sv?57!sN+`!sN=UQ2V!sN+a!|w$RO1S@bO3S@cO3S@dO3S@eO3S@fO3S@gO3S@hO3S@iO3S@jO3S@kO3S@lO3S@mO3S@ng03dQS@o!|a'0p,1K!,fW%7Kp,3FRf!&x0%7KO2S@p!#@A~!#@A~!+zPb!&tg%!-S7C1!2ru+25!+zU~!+zU~!+zU/@q!xb~!xb~!xb$!#Vu8!$5U$?~!$5@0r!#xqC!,H$`>wQ6tQ!$am'!#BTF?yQ6r!#BL$!$Y+%w!&5y$@s!#BZ&!#OnG3!+Qx$sQ!&-J$1O2S@t!#@<&Tf1f2O2S@!$Y<&1iO2S@v!#@=+v!'}A$1fQ@u!sQ%wO!#PV53Gf0!$`p+!$`W$3S@xp!#C_~!#C_~!#C_&:Q!#?\CK!#?\eH!#?\;H!$slC@y!$[B$@z!+Fu-O2S@{eQ!s&'9iQ@RQ@TQ@VQ@mQ!#8F'1fQ6>!#u$%|Q1fQ1TQ6EQ6>O2!''B,@}Q9c!,{t'4[!#<G'1S@~p,4FRsd!#8{%@~O2SA0!#8{~!#8{~!#8{h=p!#8{M!w,+!#9$~!#9$~!#9$,A1!,vK$!,BU%A2Q!,y[&!s;$!,y\'!yv$24!sP-3O!,vK+A4!,vK$!sB'5!,y^/A!2d6%A3!,y[0A6!,vS$!s\'7Q!,yQ-!s\%uQA3!,vS0A8!,vS$!s\'9!,y&+6>!,vS-A:!,vS$!sO';!sO,A!t{$!sP,<!sa$s!t:$!,|y$!,H9$!v'+Q!-$9'5jQ9bO!-$-&!t$%=O!+6m0!sc&!uz0=!uz&=!uz0Q!-#q$!t:%!us/=!us&=!+6m4!sU'!,{p'b!+6m2!sH3A=!-#\-9b!s:&!ua%!2bg&A>!ud,6C!xh-E!ud%!sN+?!xg/@Q;3!sA,A!uj1!%5<%A?!xf2BQ;5!s[,C!up1?!up&?!xe2DQ;7!s[,E!xd-!3&#-SAFQ;8!sN,G!u|-?Q6C!sN,H!s_$!s=$1!+9DN!#5~%!#5lR!#5BD!$JH9!#AL$!%P01l!'?N,!&QX-<O2SAI!s:'u!s+$vQ>sO3SAJ!,rQ'!%P_'!s|2t!&RV3k!sq3;wO3SAK!sq5!#7&$O3O3SAL!$jkK7!$jR/7O2SAMf7!$R@/!sI';|!s?22!sr:!s+&{!sU/!sa1!&T1,!sc'3!ss@>u!ss?O4SAN!#usy7;Q!$k$'SAO!#FSB=!2aeB!$jW$}O2SAP!t'2QO7O8SAR!$TEC!#H@9!,riU@1Q!,rd1AS!#cpH!&QX%m!uK-|O2SATQ<=O3Q=pO3!,ra'!'BU%@1!sP'!$n}%2SAUO3QAPO3SA!&-@'8SAW!uyZ!wfE!$55F!tr+d!tr%X!#KKGAX!x=0!u?%Y!u?[S!#h>NATQ<8!w68<BO3QAXO3SAZ!#hO,!v{~!v{H3BO2SA[!{`+\Q>z!th_!vLJAT!zQ7oO3QA[O3SA]!vA6!u`V<G!#Q:+<B!,rt$A^!#R$MA^!|N%!sl,G!s/'!}+$AU!u+%=pO3!$<p'O7SA_O8O8SA`!%5xfi3w4__x!2;:$w!$'T/!#;n=5}Q1Ff8Q1vf7!#?[1aQ;:!,sB+Ab!#>T%1TQ<N!#II+!#A-'f4!,rA$!#>o+c!#@k-!,r\$vf8!t42dQ!t$,ff7!,tD-5jf5O2SAef9O2SAf!#Bo'!s}/9O2f=!#Cu'!sr'f9!sj,6O2SAgf:!#EJ,!sd&ff6!#P#$Ah!tK%!s3%i!#Us'Ai!u_1!sN$Q1Tf8!$bN$!sB'!s$%!t'%!uO'!/WQ2!s+/!$@zA!%9B$3w!$/e-f0Q1vfU!#C+%!,eY%fGO2SAlfGfNfUp,1SfHfOfVfLfMfSfTfZf[O?SAm!y\$Bi3x!2i%$1!+MR$!#Wb$!/4ep]i3y2r!+O8$yi3z2q!s2%z!sD$|!s+$}!s+$~!s>$!+Nr$!,s1%!s+$!+Oz~!+Oz:!#XR?@y!,IQ8O2SAneQ!s&'!#V~+WQ@lQ!#hF3B!#hF/@pQ!#bZ~!#bZ~!#bZ=!#bE~!#bE,!%;k+qO3SAo!#7QNo!#bS'!#bEZ!#b;'!#b2+~O2SAp!#3=+p!#b2$!#b$:Q!#am~!#am~!#amG@z!,C4-O2SAqeQ!s&'!|4,XQ@k!|4,@|Q@}Q9D!#_i'!#_\+A0QA1QA2QA4QA5QA6QA7QA8QA9QA:QA;Q!#W44!,tY%!#TN+!,Q4'5jQ9CO!,Q%&!#6K$rO!,Q%25!#W43r!#TH%r!#:]/!,Q%%5!#W43r!#TB%r!,Q%6!#Vj09C!,Q%4!sH1Ar!,Q%-9C!s:'sQA>QA@QAAQABQACQADQAEQAFQAGQ!#T]~!#T]t!#R`,!#P$D!#N0D!#KWD!#I`~!#I`0=9!#I`$!#IG6!#D$h!#CxPAaQAcQ!#BV31iO2Q!#BB,!#@NrQ!#?l&pB!#?az!t$$y!s+$!#?U~!#?U~!#?U%M!#?U9seQ!s&'!#6G+YQ@j!#6G'p,!,Q{&!#?U,s!#?U~!#?U~!#?U-!$=[>!#Zz9!-IaG=;!#>P'!+gIR=!#oL$fQ==!#>/$!+g=~!+g=~!+g=A!zlBCO2SAt!#wA1AueQ!s&'!zj,ZQ@i!#wA0!/@^$!#Mm$Q6\Q6X!#Mo-Q@E!#>P2g!#>P&!-hb%!#>#/!'Lu$!#kP'X!#q:&!3J1%Av!#>%/!sf,!#>&/v!#>&%v!#>&2!t>-!#>'-!$#3%Av!#>'2!sV-!#kB'X!#>+0!sI6Avp!-hO,!sX$s!t'$sQ:}!$nQ'!#@i'2W!ug,@!,kX%!$qA&Aw!#@i0!sc'!ue0w!ue&w!#@i3!t:+!ud/w!ud&w!#@i3!sU+!u@'@D!#@i1!sH4AwQ2W!sH+@D!s:&!#pw%Z!ua26Z!xJ-\!#pt%!3N[%Ax!ua1!sc'!ua0!3S^%Ax!ua4!t:+!ua/x!ua&x!ua4!sU+!xF+\!ua2!sH4AxQ6Z!xD,\!s:&!#Bz~!#Bzh!s%%!-f2%3e\!#oH3iQ1sQ9!|i$!#om3lQAJ!#o]&!#pE'q!#q:/9wO2!#q]2AK!s/'I!+2X&oQ>s!$+Q/;rO2!#qJ5!#r6$K!sz,!#q[4!u0+lO3!#qO>!#qLK9!#qL/8O2f9!#q0/!s4-!#q<34!#pG2!sS/9!#q<9!tSE9!tS@!#qt&;{!s]+!s+%AM!tN?O4!#qlY!,06K!#l:$oO2SAy!#f{26r!#lZ,|O1!$Sr$!s8%lO2SAz!#e3+!#jS|>|Q!#rX$!#J_~!#qg1AyQ6q!#q\,!#q3,!#LW~!#LWN!%#D$!#LW:!wKsA\!%bW:<O6!#nX~!#nX&!z[$!#n?7!t>:!st@z!#w|/!#P,+_!%|'+!#P5ji3{4__x!3%]${i3|4__x!3%~$|!#PQJ!s%%!,9?&f!/^8$=Q25f9!+8S$!#kp0f;Q1vf9!#<b0!#mf-!#kO$~!#D#/1fQAe!#k{/!#ld-:O2Q1vf:!sz;ff8Q2V!sm&gf;!sm:;O2f@!#mS4:!#?M'f7O2f<!#mP-!sG$;Q1!3{y'!t;%!#mP${Q1ff9!s3&|!#aF+|!uO2{!#Fn$f:!#o|$!#m]<!s+J!#T>M3{!s+$|p!#mr0AkQAlfA!#m`$f@p,1G!#mb%F!#md-p+05YO!#Tf$!#Tx~!#Tx~!#Tx~!#Tx3W!#Tx9}eQ!s&'!#M4+[Q@h!#mO4H!#mO~!#mO~!#mO~!#mOb!-s=$GO2O3SA~!#mWN~!#mWu9GO2SB0!#37'B0!#mW~!#mW~!#mWi!,G_,O2SB1eQ!s&'!|<,\Q@g!#mW3J!#mWh!-f?%!$Ee,A!#Q1+9I!$Ee%!-fd%B2!$Ee1A!#Q14B2!#Q1$B2!#Q13!t:+!#Q1,!sU%uQB2!$Ee4A!#Pg19I!$Ee2!sH3B2!,UT-9I!s:&1!#mW~!#mW~!#mW~!#mW~!#mWYN!#mW~!#mWk21!#mW~!#mW~!#mW~!#mW~!#mW=Z!#?]8B3eQ!s&'!#6G+]Q@f!#?]4F!#?]~!#?]~!#?]~!#?]hEO2O3SB4!#?]MB4!#?]vEO2SB5!#?]+5!#?]~!#?]~!#?]jE!#?]/6eQ!s&'!|<,^Q@e!#vm3!,Ce$!#vm~!#vm~!#vmiQ!#vmGP!#vm\!4>0$fQ=R!#vm~!#vm~!#vm_At!,%/-O2SB7eQ!s&'!z_,_Q@d!#7u4`!#7u~!#7u~!#7u~!#7ua=NO3SB8!#7mN8!#7mu21O2SB9!#7m+9!#7m~!#7m~!#7mi!|42:eQ!s&'!|4,`Q@c!#7m4@!#7m~!#7m~!#7mm!#K^G=0!#7m\3!#7m&2!#7m~!#7m~!#7mb!+v0,O2SB;eQ!s&'!z_,aQ@b!z_/!-G-%!z_-g!z_~!z_~!z_d!-76BcQ6t!-76S=K!zT'J!zT%!-7&~!-7&~!-7&A!#PGAUO2!+nh-O2SB<eQ!s&'>4!z\%!+n3>g03fHSB!4wn%Q@y!%BU%@UQ@nO3SB>O3SB?eQB?Q70Q5G!%BJ$B@QB>O2Q1LQB@g03gNSBAQ29g03hUQ?SQ3f!%Kx%>I!tm$3dQ>I!0/J&;O1O1Q3fQ>IO1!+nm$1s!+]f,!6?,1!6?<33CO1O1SBBO!+[j9!sx71!su1!s5'BBO1SBCO1SBD!s|%E!stD2!s}6!sd%O!tWF!+`942QBC!sd7!tI91!tR33P!saK!sg;E!sg7O!vgH!6FS6!s\&3H!tR=!s%$!w1F1!s+4!u-/!w:8!sp03R!va@!uB$!6En6!se'M!ux=1!sw1!v5-<!t`8!t'4!sz<1!s>3!'/2$!suX!s{/!s%$!6J&<!}J%1s!+wFDQ3fg03iXO1O5SBFQ:fQ7!tU$3b!s/CfQ3b!t/,SB!%=t$?!~i$Q5IQ>IQ:H!$87$!s<2!/-u'BH!sD6N!sZ1!sJ8U!sJF[!sJFY!tn8`!s<8E!s<8d!s<8g!$:/$!s<&!wM?SBIg03j]SBJQ3HQ>KQ?TQ4\Q!%BUaI!s6'!%BU3I!%BU5O2Q@OO5O7Q!#8t$KdQBKg03kip,2fxQ29Q!y2%BGQBI!ts&@Op+05M!tu`J!tu<J!tu6SBLQ9o!%DM$Q3H!0Me%KQ3Jg03m4Q:DQ3MO1SB!tc$!#:D%;!t1%!z6%3R!s4,@!sK-=!s=+9uQ2>!s40H!s40I!s40J!s40K!s4+>G!t4'd!s/'AQ:g!yq+!sI0`!sR4g!s{,9}!t1/9~!u6,!sf+L!sF,:!#=8/:3!s404!s405!s406!s407!s408!s409!s40:!s40;!s40<!s40!w%$!#>g&!s$aSBN!#4f$n=SBO!#k2$:f!t<%?IQ!'Ej'!'EY'!'EH'!'E7'!'D~'!'Dm'!'D\'!'DK'?RQ!'DT12;Q>d!+}U$!s=0!#{A%!sB8<!s=9=!s=9>!s=9H!s=9I!s=9J!s=9K!s=89v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=8:0!s=9!wd9:2!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9!z^9:!zB9:!zB&!'LW6!s$c!t:$YQ?]!s/'a!s/'d!s/'h!s/'k!s/'n!s/'qQ3fQ?Y!#302!#KR%?YQ?Y!#KR$!sL%Q!%rJ$@RQ>IO2SBPQ5>!s4%Q@aQ:g!uq%!s=0`Q:d!s=6_Q:E!s=6^Q:`!s=6]Q:Y!s=6\!,1_0!sB0[Q:[!s=6Z!sY>YQ:U!s=6X!sY>WQ:N!s=6V!sY>UQ:HO4Q3fQBP!#7H?9SBQQ>7!#Pu%70Q5<g03oCSBRQ5G!,=k$2SBSQ5>Q!s9,Q!s[$O4SBT!#P{%Sg040L!#?A+71!#?D%!#A?4BL!#@/%SBUQ!,>w&8QBTO3dQ72g041MSBVQ16f0O1Q16f!1zC&LQ16f2O1f1f0!,CA'9=f3f2O2!s/%!/NI$BW!$%u%!sI+2f1!sI%!%uP$!sc%6f3O1!sA$!$&M%SBXQBW!sB&4O1!t$$!sB&g041k!1;F%3f0n20!%zf&12!s-%0i3}2b!,De$}i3~2b!4J|$~!s+$FSBYQ!uM4BXpB113}!s+$~!s+$FSBZf0Q1<Q3IQ1SQ3HO1SB[!,hU&H!w8%!uM$!sK%!uO$Q1<QB[O2O3d!/\8%7f6f5f4f3f2Q7EQB@QB>!s+$!#VS&!%aM$N!%aMe!#Aa%!#D#5K!%aMCB\!,U~'4f1QBA!y[7UO7f0O6ON!0k`-g042OSB]QB\g043TQBQO1SB^!y3%FQ3aQ1LQ3bQ!6ku$44Xg045`Q>Kg046hO2QB^!$]S$iO3SB_!vu$!0jX,!67h5!tD%7kSB`!&$+%LQB\QBQO4!0m>:!6:N%5!6:N3!,@1$!u2$8o!u2&aO2O1g04:1SBbQB\!s_$g04;8!sG&cO3!0mo%!$Km&!0l,$!0np/B]!xJ&O!xJfL!xJ<L!xJEdQ!wU0!w&5Q!w&8Q!v}+MQBd!v}@!1YN%5M!v}:dQ!vs%QBbQBd!sy&!vd9!0rTFP!t=&N!0rT8N!0rTRMO!0rTBM!0rT+B!1$g2B!1$g;R!0rTK!yI2Q!yIfN!yI<N!yIEf!yICS!yIBOQBf!yI@!3##%5O!yI:f!yI/f!sy&!yI3!vS0R!vSfO!vS<O!vSEgQB^f1!vS51M!#;Z$!vY&T!vYBPQBg!vY@!6EO%5!6EO11!vY'g!vY/g!sy&!vY1!|tGT!t5&R!|t9R!|tSQ!|tDQ!|t-!0|J2B!0|J;V!|tL!yA+T!yAfQ!yA<Q!'mgCB^f3!y>86!y>-W!y>BS!uC&U!uCfR!uC<R!{^Ei!zl@!3+=%5!3+=14!zl'i!zl/i!sP%!zl3!vG57!vG-X!vGBT!vG&V!vGfS!vG<S!vGEj!vG@V!vG&T!vG15!vG'j!vG/j!sP%!vG0!~3GX!t3&V!~39V!~3SU!~3DU!~3-!2%u2B!2%u:5Zf1O2SBl!~6H!y229!y2$!sb3!y%0!&&m&Y!y%fV!y%<V!y%Em!y%@!30$%5!30$18!y%'m!y%/m!sP%!y%1!uk/X!uk&Z!ukfW!uk<W!ukEn!uk@Z!uk&X!uk19!uk'n!uk/n!sP%!uk-!{lG!4L-%5!4L-85!4L-R5!4L-C5!4L-,Bo!{l3o!{l;!4L-L!xS+Z!xS&\!xSfY!xS<Y!#;%D!xP>!339%5!3391<Q!,jR-]!u7fZ!u7<Z!zdEp!y~/p!t~%!y~0!uS9^!uS&\!sN$SBq!uV+=Q1S!#p\%r!sH,O4SB!,}/+!s{/!sa3!v9+^!v9f[!v9<[!v9EtQBM!v9+t!uB&fQBO!$-0$!v>@!6Q@%5!6Q@1>Q!v3%!6Q@&!{Z%ef0O1QBsQBYQ!#Z/'NQBr!#Z#&M!#Z#2N!#Z#+r!#Z#/!#8n&N!sM$M!7]H&<!sj$dO3QBrO3Q7EQ1=QBr!}=$!u79!36_%5!36H$SBu!u:+@f0!s?,O4i401bpB0140f1Q3Nf0O6!s{;!4MI%5!4MI1?!#4@%!4MI&g04<;!#55Cb!ss&`!#558`!#55R!4G}$1SBv!#58=_!#58%SBwO1SB!6IY2B!6IY:5d!#5;Ff@Q>9!|+1!w>-!uO&!3:z-!#>L'@Q3OO2SByQ3SO3SBz!sD3UO2SB{Q3XO3SB|!sD3ZO2SB}!v14!3;\%SB~O3SC0!s\3\O2SC1!v>0^!#8P+C2O3SC3!s[3_O2SC4Q!sD%5!vK01MfB!#Fp,!3<&5SC6O2SC7O2SC8O2SC9O2SC:O2f0Q>9QBzQC:g04<USC;!{I$y!#3Y/a!#3Ye^!#3Y;^!#3YCC<g04=3SC=QBN!wx$O2O!v_$3RO1SC>f<Q3O!-O-%=QC>O2O6!v;&ByQC>!}r+C>!vO$LQ1=f0!xb$!}9%!#3I-C>Q3!10v&3R!#3I1C>!#3I'3S!#3I1MfA!tk$f0O6i411ApB2141!w$$|QC9Q!v{&{!v{&C<Q!uH&U!uH-!-Q;&1SC?f<Q3U!uN,?!uN/{QC?!uN,?!uN0X!uN'g04>7SC!-jv$=!z1$!t1,Q3W!-u$&=!yD%Q1SO2SCA!$GQ~!$GQ~!$GQD!$Np?o!%A@+6oQ7:!'<t,!$G@CLQ1s!/?o&!~$$3!}1$?Q!-Zl~!-Zl~!-Zl+O8!{B&U!{B%p!{=+C0QC8!{='}!{=4Z!{=&B~f<Q3Z!{/+B~!{/$C0!#<@&v!z|/!#6L2!6dx'!}a&!sj&vO2!te&Z!te43QC7!te&C1!te4\!||,!#4J'O1SCBf<Q3\!|},BO2SCC!}$+C1QCB!}$+!sc+_!sc%D!u93!#8%&!6fe+!u8'SCEQ!}I2!#;l+BwQ!}6~!}6~!}6k!,ey'!}6YT!}62f0!v{%6?O!//o~!//o~!//o,O8SCF!{]&\!{]45QC6!{]'4!{]4_!{]&!{N%_O1Q!{C/4!{C/CDQCEQ!t8+_!t803aQ3jf:f1g04>Tf1Q!7dPG!7c9'Q3hQ72f0O5O2i422Hr!{|$!#CQ$0O!&xs/i433Hms!tG$!xm%7i444__r!vp$!5P|$43i454Hinv!s4$5!5qv&1!5qv$10!5qv'!t1$7i463Hf!tD%6!sSE72HR!sR$7!sRC!#Ec%!5sE0!sL$13@000i481!xl$48i495Hacc!uQ%9i4:4Hac!uK%:i4;4Hso!xs$4;i4<3Hf!y^$4<i4=3Hv!s3%=i4>5Hpin!sk%>i4?4Hsc!{J$4?i4@4Hsc0!s4$!3[bF5!6L/%5!6L/85!6L/R5!6L/C5!6L/,C!3`:2C!3`::5!6L/Iei4A4XL56!x'$Ai4B4XL6!yH%B!xeEC4XL!5W8$4C!sTED4XL!5T~$4D!sTEE4XL!5T1$4E!sTEF3XL8!sS$F!sS?!|'%G3X8!sS%Gi4H4X!6]?%4H!t6EI4X1!5Y>$4I!sTEJ3X8!v=%J!tdEK3C!0sa$4Ki4L3C!0uN$4L!s+%i4M3C1!s9%Mi4N3MZm!s3$Ni4O2T!s?%Oi4P3_!5U0$4Pi4Q2A!tz%Q!}#+0!tz;R2A5!sR$R!sRES3_!5V1$4S!sSET3_!5VK$4T!~U7!sS/!s+$5!sLCi4U2A!tM%U!sREV2A!tL%V!sR?2!tL&4Pi4W3SST!s3$W!t,EX3SPB!sS$X!uTG!vO-!sL?!vHlY3SSS!sy$Y!sSEZ3RTC!sS$Z!vJCi4[3_!5\D$4[i4\2MP!s2$\!t4E]2M!t`%]!v%HP!vu~!vu\^3Hsc!sy$!6/0'!~7=_2H!vt%_i4`3HG!#;p$`i4a2MF!s2$a!t@Eb3H!6kO$4b!sSEc3HRD!sS$c!sSEd3HR!tn%d!sSC!sF+!~K<e3_!5bV$4e!sSC!sL$[!sLHP!sLH!xr~!xr1!xE%f3HS!{g%fi4g3HRZ!s3$g!vCEh2H!#39$h!yS+0!t4;i2C!#AE$ii4j2SG!s2$j!s+%i4k3WG!#@Z$k!uy%!uY%!u92!tW<l2W!yj%l!w#Hj!sLC!vSEm2D!#[8$mi4n4Wlb!#Bv$ni4o3HHI!s3$oi4p3Hfl!s3$pi4q3HFK!s3$qi4r3HKF!s3$ri4s3HIN!ti$si4t4HOU!#7^$t!uqEu5Hstrm!sU$u!|3Ev3H!#85%v!sSEw3HH!}5%w!sSEx3HPV!sS$x!sSEy2HW!sR$y!sREz2H!x}%z!sRE{3Hsp!sS${!x2E|2S!#5R$|i4}2Sn!s2$}!w9E~2Bx!sR$~!sRD503Rh!t3$50!sSE13C!sS&1!uaD522R!sR%2!sRE32C!sR%3!sRE42R!v$$54!sRE52C!sR%!#9aD563Rxl!sS$6!sSE73C!sS&7!sSE82Re!sR$8!sRCpB014i!sxE93Cos!sy$9!sSE:3Rt!}6$5:!sSE;3C!sS&;!sSE<2Rt!sR$<!sRE=2C!sR%=!sRE>2G8!sR$>!sRE?2G1!sR$?!sRE@2G!s2$5@!sR?!}3$5A3Hgz!sS$Ai5B3Hpb!s3$Bi5C3Hp!sm%Ci5D2EG!s2$Di5E3P!5z$$5Ei5F3P!5z$$5Fi5G3P!5{^$5Gi5H3P!5{Z$5Hi5I2P!sY%Ii5J3HXL!s3$Ji5K3HX!t4%Ki5L4HFR3!s4$Li5M3HAF!s3$Mi5N3HDI!s3$Ni5O5regs!s]%Oi5P1Y!s1$PpB013Ei5Q2m!tb%Qi5R4reg!y[%Ro").
Qed.

End Walk.
End FXG.
