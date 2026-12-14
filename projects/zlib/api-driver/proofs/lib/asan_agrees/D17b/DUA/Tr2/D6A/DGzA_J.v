(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 a1502736ba1ed1c5de093dd0fa6542cc *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): the copy loop's re-entry (+0x22d8)
   [l0_blk]: left -= copy, then the final copy (+0x14dc) or the loop's pre-header to its head (+0x236c), with the
   loop's own spills [EXSPL]. On DGzA_1's kit, the EXTRA head (                     ) and DGzA_9's spill cells.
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
Ltac2 kr_t_DGzA_J () := KReplay.lz_vm "#%4mC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!s}g:!tv&A6a4AF6a!wb25Logic3and!v5i!u<+5FRMSD!syp4SPL!sxq7SPLD176!s{v44!s{g6DGzA_95EXSP0!sws1!sws2C9!swT2E16MemRel4cell!tahSegs6a8s6a_segsC56Stdlib6ZArith6BinInt1Z3add!sC=sub!#6w=Z!#6,-!#5=13nat!sEC1!vJY8DSLayout6p_strm!~,82eq00C8!#6aTPropExec4getrK!#87C1K!tL74True01C!se@4BvWf!uyY:SymEx2Expr2zw!x-=div!sC=powC!#9zq:ds_pending!yN@1!td<2le!tcsC!tc,_buf_size!tN>t!#;ap<region_facts!{Wb8p_windo!x`>mul!v^s9ds_w!vT%!}fdprev!slehead!u\s<ds_hash!u_g=p!z//!txs>ds_lit_buf!tz^Z!vm'zp_out!yh<6of_natC!#FN;length!#3Pscs_out_rev!t%s7ds_strm!yXtcs_avail!vn$!w\a5zp_in!tpf6ZIface7arr_len!ujs8cs_input!#<s9x00I!v$U4LibA5ExecF7mstepsF!#=camkst!#B6m7s6a_romC>!syfDGzA_J3FXG4Walk5l0_pc!#Du_9!s7$_out!#B_;4list02!#Q];4prod00K!sFA1!t-B1!v?xEXSPL!u0=bool00!v_Y9!#B7$Tac6reg_inK!t5A2!#>kp5dsh_K!#RRq6dka_fr!txq9dsh_flush!t|whiC;!s|a7!#6F$A:HIGHMEM_LO!y$V3D6S@DeflSlow6_1_free6wf_lbs!vnq6dsh_w!#J,Y7BitsLib2BR!tdq2Fd!swrRZ!#Euw!#G<$!#>gup!#?gyhead!#82_5cells!#>`qge!#@Gb;zsl_scalars!sqb9zsl!#?C$!zBg!wH$BlkApi6a:zsl_outA!#b?h!}}-RZmisc!s{q3CST!uyt5rod!uts3GDo!{;`6mappedC!#ew7no!#@]<!#jt&2!#6?`6BR!#I3]!#Oe&;d!{jd!sq':dsl_array!~Ig9TreeM!s0$tree_len!toc9dsl_pendA!sob8dsl_SIZE!zQg8RtCellsA9rt_c!s0$!#?7cShadowA4shz0!#?1Y3DS68ds6!u^%!#5t`8z!vN'!uOj3shz!src6StackA8stk_!vF$!x:b5AUB218Ck6aStmt<ck_tabs!t&h!#EN14rwin!szr!#a2%s_amem!#FPj8amem_rng!#7bp8!#6y$_iC4!#[P%9micromega;ZifyClasses;rew_iff_rev!#7N2Peano2lt!siB5mkrelI!#m2?0!#]#24Znat5Nat2Z6inj_ltK!#lf:1!sb>9is_nonneg!ts69SatDivModCZ_div!sP&!sW'!#^a:>pow_po!t#'I!#m$<0!sj<:pow!sf+!tg4:ZM!vg,!s_$!x^$!$#M=!#T-$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#W8A1!sxA=!sx0C!xo<4find!#fs;3fs!#g8,5Lists7ListDef3nth!#Sq^!#Ew%_free3ZRF!tS=snd!#v`@;bv_unsigne!#Q~g4DS6a<ds6a!#lN&!#F$76eq_in!#OE`:fields_!vkY!#Dq3l!s1$!#C%fvals!yM+!xh%4List9nth_errorK!#4nL2!|vD5Psatz06!sOK2!tLN1!#5t?3!sD@2!#5tE8!sJF5!#3pH3!#4bD4!sIE!u'G!t8F!sIF7!#;/;8ltb_spec!#8?;8BoolSpec!#;u=3lt!$,p,!#4/06Forall02I!}7Y!#g%$8sidecond!#gqZ!sn+c_deno!}3Z!#h_+3mkE!#5b<app!t/c6NoVals!smc2F!#kBc3F0'K!x'i5!snY!$0/,4expr0:!snj3!snj2!snj1!w-j1K!$H[?5Instr;branch_!sXZ6!ujj;!snj!$@,g9!#T,$Sym6sh0_rd!#7JE6!#|\8or!#{l`3rdnC!v9c2ed!#`4C1!$Nx:?!s<26BvBase=bytes_le_to_Z!#3db=symex_read_le!#CH78!#CH$_r!$/=<modulo!sF<9mod_small!sI<7div_mo!$Au<=mod_pos_boun!sMBneg!sM25!yQ$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!zI5!#Tv-9and_morph!sOB6eq_iff!w19!#VJ$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#WHDapp!#EJJ5!sOK7!sOK!#CR>3Pol!$W3>1Z!#C#7!#3J27!#EOH!#S3E5!#4<75False!$+p-!#C+81!#B<_9scs!#B=h=!t^%_of_rev!#\J73and!t~[!t7,7pins_okI!#9{h0!#7Xdvv!uJc8vb_go!#Dke8f!soj7rg!so$!#Iz_6!#f>$00K!slg!$V&mJ:sh_top_leS!|N`7flat_ok!sk`6sok_ok!#=kJ>Riscv!sE+8store!tR\!xa,>!#=n$!su'!#4D2!#hk%e!#h%Ee!#8mA7!#iz%!#>\<to_na!#4Bc8!{'&!{tW!$A:,6acc_in!ska<rng_acc_lit!#BaY7!uO%F7accs!x_\!sl'8run_accs!}S`3cfg01!#3+_5aview!$>pd;entry!$kE$!v9a<!{p$F!#gV%!uR_9sym!$m#%!vCa6s!uT$!#6Ib!sl&!tZa!uK-!#Zz`3run!$p5=N00!#hn@5bv_eq!#7g`regs!#7gd_reg!#<bdchanged!sndsr_pi!$,qZ!}L'sr_id!v5ainv!vyc4s!$NK\!zl&mem!#Fa^!v-+_log!#UuU7CatExec6wbytes!#TiRZ_to_le_!sc$!#}I9x!#I|[!#p;$@!s7$_out_!ts&!st_>!st,refl!vQ^D!$]r$_!uz0!u`asub_franges_here!#E&hKitDA:DI_st_topD!s|n>AF!w[&!t$l!$-3,apart_ij!vsY:FillWinMem5!sp$!smV!#zV7:zr_!$1r%!$Whv<frame_spillD!t/w?!t/$144!t2~;!t%$_keepD!#_k;tra!#8Va6s!$K]]<BuildTreeLibBcell_write_same_at!$2bBmod!$2b1!#;aa:!$\D$_sub".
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
(*           (proof only, kitfix7's idea for fr_peel applied here): a store into deflate()'s own frame (SP - 336 + k) in the
   goal tries the frame-top lemma FIRST, before AF_wbytes_ZD's failing whole-context kit_side lias (3.6 s u); the old two
   alternatives stay, in the old order, as the fallback *)
Local Ltac af_peel HAF :=
  repeat first [ (lazymatch goal with |- context [wbytes _ (zw (sp - 336 + _)) _] => idtac end;
                  eapply AF_wbytes_topD; [exact HA | | unfold DEFL_FR6a; lia
                                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia])
               | (eapply AF_wbytes_ZD; kit_side)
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

(** * The copy loop's own spills. zlib 1.4 (                  , a14.dis +0x2314 .. +0x2340): the pre-header puts
    (&strm->avail_out & 7) + 3 at SP + 8, sh(&strm->total_out) at SP + 16 and sh(&strm->adler) at SP + 24 (over the
    first trip's copy); &strm->total_out is at SP + 40 (the first trip's flush puts it there, +0x137c); the loop also
    reads &s->pending_buf and its shadow from SP + 64 / 56 (EXSP1's first two cells, which it keeps) *)
Definition EXSPL (m : word -> option byte) : Prop :=
  cell s6a_segs m (SP + 8) 8 ((p_strm p + 32) mod 2 ^ 3 + 3)
  /\ cell s6a_segs m (SP + 16) 8 ((p_strm p + 40) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 24) 8 ((p_strm p + 96) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 40) 8 (p_strm p + 40)
  /\ cell s6a_segs m (SP + 64) 8 (S + 16) /\ cell s6a_segs m (SP + 56) 8 ((S + 16) / 2 ^ 3 + 2147450880).

(** * The copy loop's re-entry (+0x22d8, a1 = sh(&s->pending), pending = 0 after the first trip's flush): left -=
    copy; room for it -> the final copy, else the pre-header to the loop head. zlib 1.4: left is in s11 (64 bits), the
    copy is read back from SP + 24; room -> +0x2b78 (s4 := 0, the stage registers back from the frame) and on to the
    final copy at +0x14d8; else the pre-header (+0x2314) to the loop head (+0x2350) *)
Definition l0_pc (Y : deflate_state) (lft : Z) : word :=
  if ds_pending_buf_size Y <? lft then ((waddr! (AddrA.f_deflate + 0x2350)) : word)
  else ((waddr! (AddrA.f_deflate + 0x14d8)) : word).

Lemma l0_blk : forall regs m1 m Y (regs0 : bvmap 5 word) lft c,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  EXSP0 m -> EXSP1 m lft c -> EXSP2 m -> cell s6a_segs m (SP + 40) 8 (p_strm p + 40) ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 11 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  getr regs 27 = zw lft ->
  ds_pending Y = 0 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 -> 0 <= c < lft -> lft < 2 ^ 31 ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x22d8)) : word) m s6a_rom)
      (mkst R (l0_pc Y (lft - c)) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1' /\ DI m1' M Y /\ AF M
    /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M) /\ SPLD144 p sp M /\ EXSP0 M /\ EXSP2 M
    /\ getr R 27 = zw (lft - c) /\ getr R 25 = zw (S + 40) /\ getr R 11 = zw 0
    /\ getr R 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) /\ getr R 19 = zw (S + 56)
    /\ getr R 24 = zw (p_strm p + 24) /\ getr R 26 = zw (p_strm p + 32)
    /\ (ds_pending_buf_size Y < lft - c -> EXSPL M /\ getr R 12 = zw (ds_pending_buf_size Y))
    /\ (lft - c <= ds_pending_buf_size Y -> EXSP1 M (lft - c) c /\ getr R 20 = zw 0)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 19; 20; 22; 24; 25; 26; 27]%bv = false ->
          getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_J ()) [] "#Bqap%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nQ1>g005NS1CQ1Cg005lS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg007=S1Ef5f4f3O<g008TS1F!sY>Q1Ef5O8g009hS1Gg00:CS1H!sF$f6f4O3Q!s<$;VS1I!sn,5flush!sL&O5g00<hS1J!sG%!s;%3O2O2g00>=S1K!tL&spf7O3g00?RS1L!sT,8!s;$@cS1M!s;,9f6f5!t&$B4S1N!u;-spf:O4g00CES1Og00DGS1Pf;g00E[S1Qg00F8S1R!sQ$g00FUS1S!x211!s+$!x]$TO1!s$%S1U!s,%VO2S1WQ!sZ,TO1S1XO1S1YO1S1ZO2S1[g00G3S1\Q!s%7g00GRS1]!sw%^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dQ!u%$H1S1ep,1pO1Q!t1%f!ut$I7S1g!y_%IQS1hf>g00JRS1iQ15!ts'!zR&jg00K5S1kg00KQS1l!sI$jO2dO3!wT$L4S1mQ1WO1S1nO3Q!t$$Q1hf?Q!sv01Q!{F%oO1S1pO1S1qQ1kQ!sw&q!sw&Q1mQ!vx3!s%D1!s%O!uN&rO1S1sO1S1tO1S1u!wy'!s$KS1v!s,%wO1S1x!uo/@!uo-1!y%&yO1S1z!ug-z!ug/Qg00M8S1{Q1Qp,1S!wt&|g00MUS1}Q1j!st'!u5&~O2S20O2S21Q1wO2S22O1S23!tV/A!tV11!vJ'!si%24O1S25O1S26O1S27!tk,27!tk,f<O1!s{&Cg00N2S28f?O1g00OMS29!~,'OkS2:Q29g00PGS2;f@O1!y6$QkS2<Q!s7%Q!uA,tO1S2=O2S2>O2O2Q1GQ!sf$f>O2S2?Q2<f>f?!sA$2<f@Q2>!st$RG!#4hB!#3O'ra!#4B-p,2HHO<Q1G!t9%p,1K!sF$O2S2@!s7$2sp!to-uO1S2AO2S2BO2S2CO2S2D!se+Q29p,1SO2S2EQ2:!w~+!~s8!s++yO1S2FO1S2G!yf42HO2S2IQ!t=%JO2S2K!t='<!vw%SbS2L!~-%O2!tD%Q!s7'g00TjS2MQ!}h$UGS2N!v/$O1O2S2OO2!t#$O2S2P!u;/g00VaS2Q!s|3!s7&Q!s`0R!s`2WgS2S!s`3!s7&Q!tY'XmS2T!tY-U!sw-V!sw2ZJS2W!sw'S2X!sz'W!sz+g00[WS2Y!sw&!w7$7!sT%ZO2S2[!v^&\O2S2]!t,/Q!#5a&O2S2^!t$&!#5u+!x#2rO1S2_O1S2`O1S2aO1S2bO1S2cO2S2d!t4&eO2S2f!u;2]6S2g!zP$!v5/!s8'!~K%^<S2hg00^\S2i!|h%_<g00`WS2j!vK'!tx$kO1S2lg00aoQ!sA2mO2S2n!vk+o!tS/cLS2p!tS-<!tS$!s8'g00dQS2q!tH%ec!t$3rO2S2s!t$+tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{!}y&DQ2{g00g<S2|Q1>Q1>Q2|Q1BQ1B!s/,1Gg00gVS2}Q1Pp,3RNGg00h^S2~p,2fxfKQ1iQ1<!w\-1!#4q0!s++2!s211Q1oO1S30!|a$3!s'$2O1S33O1S34!s<%5O!#7t436Q1kO3S37fIg00i_S38O5Q!t_'2g00k2S39fHQ1RfFfEO2S3:O2f1Q38O5O4!uK%lLS3;g00mSS3<g00n3S3=Q1CQ1CO2S3>g00nSS3?!s9%Q1WQ1EO4g00o3S3@Q3>O1S3AO3S3BfJf0O3!yr$!#C4JQ1Ef0f1f!#5>&!#C,B1O8S3C!z}&!#C%&1fG!tE&!#B|91O5Q!#Bw-1O3O2S3D!xp%!#Bx-1O3S3E!s<$L!sV0S3F!s<$!#Ba11O4S3!t[%!#:b&2!#:b%27!wf&HO2S3IQ1mQ3:!#:8$!sT6!#;8%2Q24O1S3JO1S3KO1!si&L!#<d%|O1S3MO3S3N!sl9z!sW&O!sW%29O!u2$P!tB<2!#81$3Q!t:+RO2Q23O3S3S!s\;30!sT+T!#>N&!#9C&2aO1S3UO2S3VO1S3WO3S3X!tN>!ub%YO1S3Z!s{&[!s{'!#5D+3ZO2S3\O1S3]O3S3^!sx>25O1S3_!tr+`!su51SQ1:O1S3aO2S3bO1S3cO3S3dQ!#:[%;fHO1Q3:!y9$g00oSS3ef2O1!tC,3!v/-J!t;+fO2S3g!wC$;fI!}b$3O2!#LR$!t'$:Q3:!t-&!z>&!#If,2Q1RfGfFO2fFO5!t:81X!t:+h!xT1i!t6,6Q1!u{$jQ1gg010mS3kg011MS3lf0Q3<Q3j!sy-T!sy+m!sB&3O!s/'f!sT325!sT+n!sB4!w<,o!sg'T!s/'h!s/'R!s/'[!s/'L!s/'`!s/'HQ3@Q3j!v]$!s$&S3p!s,%q!s:/rO2g012TS3sO3S3t!vS,4f1O2S3uQ1hfMf1O2O3!v>%i201rpB1120O2!s$Ci213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2f0!#9C$!xT$KQ2zQ!#9G?Q!#9B,!#7\'OQ37fMQ!#7p0Q39fLQ1RfJfIO2S3v!#7k0Q3;Q3BfN!#6{[L!#6{$!#6V5KO3Q!#5}&!#5m$!#5]$!#5I-!#51%v!#51&!#4I$!#3y$!#3I$!~]%!}i%!|p/LO1Q3v!t+&!|k/!|N+M!|N9v!sd&!|N:KfJO2fJO5Q!{y-3jQ!y2+!y%%Q!y%/!x|K!xu'!xp'!xk/!xb$1GQ2PQ2y!xkVSQ37fQ!xk6PQ1RfNfMO2S3w!xk8R!xk\P!xk<O!xkMw!xkUPO1Q3w!xk?Q!xk9w!sd&!xk:OfNO2fN!xkCU!xks!xb$1GQ2RQ2x!xkVWQ37fU!xk6TQ1RfRfQO2S3x!xk8V!xk\T!xk<S!xkMx!xkUTO1Q3x!xk?U!xk9x!sd&!xk:SfRO2fR!xkCY!xks!xb$1GQ2VQ2w!xkV[Q37fY!xk6XQ1RfVfUO2S3y!xk8Z!xk\X!xk<W!xkMy!xkUXO1Q3y!xk?Y!xk9y!sd&!xk:WfVO2fV!xkC]!xks!xb$1GQ2]Q2v!xkV_Q37f]!xk6\Q1RfZfYO2S3z!xk8^!xk\\!xk<[!xkMz!xkU\O1Q3z!xk?]!xk9z!sd&!xk:[fZO2fZ!xkCa!xks!xb$1GQ2fQ2u!xkVcQ37fa!xk6`Q1Rf^f]O2S3{!xk8b!xk\`!xk<_!xkM{!xkU`O1Q3{!xk?a!xk9{!sd&!xk:_f^O2f^!xkCe!xks!xb$1GQ2oQ2t!xkVgQ37fe!xk6dQ1RfbfaO2S3|!xk8f!xk\d!xk<c!xkM|!xkUdO1Q3|!xk?e!xk9|!sd&!xk:cfbO2fb!xkCi!xksoQ2tg0134p!#lMc!#fl%E!#eR%Ep,1KO2O2g014H!t,^AO<Q2<!sw+g015^!t|j!sO'O2S3}Q2:!s6'Q1S!#sF$3~O2S40!tD$76!u;b!tD$g018LQ!#zp%!uH%S4!#h~$!s9$!#op,1Q2FO1S42O1S43O2S44O2S45!t\$9_!tC$g01:n!v+a!zP%2:!tB$3O1Q!#lT'!#i7$!#lc,!ti+9O1S46O2S47O2S48O2fe!}{Qkfjfi!v3$g01<CS49Q1PQ1!#yy4!#hJ1!s//1Q3K!#gt/4:!s,%;!s</!s9%<!t&:1Q!sT7=!tX=!s/$!t7%!s^5>g01=D!uq>O6S4?!v?1Q2ZfkfjO;!v&%>US4@!vgNlfkg01?fS4AfjO1g01A@S4B!s2&BXS4CfjO1Q2jfjO1O?!#5\&CQ2N!s?%!#t_'3!sB-T!sB%T!sB-!s?%Y!s?%!y:+3!#3k$!#9/UqQ37fo!#9/5nQ1RflfkO2S4D!#9/7p!#9/[n!#9/;m!#9/K4D!#9/TnO1Q4D!#9/>o!y[$!#9/24D!sd&!#9/9mflO2fl!#9/Bs!#9/q!}e%4<Q4=Q4>Q!{:7mfl!{:$Q!{5PofnQ4AfmO1Q4B!s,%C!s,$2jfm!z~4m!z~>m!z~;m!z~8!twSpfoQ4A!xF%B!s,%C!s,$2j!wu$!tw1n!tw>n!tw;n!tw5!|uVuQ37fs!|u6rQ1RfpfoO2S4E!|u8t!|u\r!|u<q!|uME!|uUrO1Q4E!|u?s!|u9E!sd&!|u:qfpO2fp!|uCw!|us!zPOrfqQ4Afp!zP%!s,$C!s,$2jfp!zP4q!zP>q!zP;q!zP5f1!ttQtfsQ4A!wo%B!s,%C!s,$2j!wF$?!#;M$D0S4FQ1Pft!$09'!#@/'1\Q1]O1Q2qQ1CQ4A!xB$2g01E3S4G!s:/O7Q1GQ!so+!$0+&1jQ1^!se'B!sQ%Q!s`&B!s`8S!s`7C!s`1C!s`-g01FES4H!se%!#wX&!v1&1SQ2j!sS$6!sQ%GPS4I!sQ$!sH$!sD'!$$k$1HYS4J!sA23!sA%J5S4K!wCNuft!sh'<g01KJS4L!sL$!vP&!uu&!uB&!sQ'5!zl/!#40UzQ37fx!#405wQ1RfuftO2S4M!#407y!#40[w!#40;v!#40LM!#40TwO1Q4M!#40>x!#408M!sd&!#409vfuO2fu!#40B|!#40r!{h$v!};Fu!{r/!s5&!|T/w!}6<v!}61v!s`6!}6:!s`0C!s`0!}1$w!}19v!}1&Q!}+%w!|i+v!}+&Q4J!s<2!xt$!|zPxfw!sc'<Q!|u-v!|u%!s,$!u%$!sL'!|u1!ut+x!vV<w!vV1w!vV3x!vV<!s`0C!s`0!vV$x!vV9w!vV1x!v@+w!vV-!s<1!vVUyfx!sc'!vV0!|g$!u\$!u%&!sL'!vV-!#4KU~Q37f|!#4K5{Q1RfyfxO2S4N!#4K7}!#4K[{!#4K;z!#4KLN!#4KT{O1Q4N!#4K>|!#4K8N!sd&!#4K9zfyO2fy!#4KAp+01A!#4Nwz!|2<y!|21y!|23{!|2<z!|21z!|23{!|29z!|21{!{t+z!|2-!s<1!|2U|f{!sc'!|20z!|2%!s,$!u%$!sL'!|2/!ur+|!ur<{!ur1{!ur3|!ur9{!ur1|!u\+{!ur-!s<1!urU}f|!sc'!ur0!{B$B!s,%!u%$!sL'!ur+!~|Up+01CQ37!zx$!#3&4p+01@Q1Rf}f|O2S4O!#3,6p+01B!#30Z!t0$!#33;~!#33LO!#33S!tI%1Q4O!#36=!v7$!#398O!sj,!#3<9~f}O2f}!#3<EE!#3<w~!{f<}!{f1}!{f2!xf&!{i7~!{i0!sO$!{V+~!{l,!s?5!{oT!wA$!tX%!si&!{u0~!{u%!s,$C!s,$!sL&!{u,!uE/A!uE8!x-'!uH1A!u/'!sE'!uK-!sB4!uNX!|C$A!sl-!uQ/!s:&Q4B!s0+C!s0'!sX,!u]&!~RYG!~R&E!~R9DQ1R!tu,O2S4P!~X;F!~X_D!~X;p+01C!~[MP!~[XDO1Q4P!~[BE!~[9P!sj,!~[9!u8$!vb$O2!s,%!~dEI!~ds!{c'C!{c<B!{c4D!{G/C!{c1!sB4!{cX!s'$D!sl-!{c3C!{c+C!{c+C!{c+C!{c-!u//E!tk/D!u/1!sB4!u/XF!sq$!sl-!u/3D!u/+D!u/+D!u/+D!u/'!}jYK!}j&I!}j9H!z3&!ts%O2S4Q!}j;J!}j_H!}j?G!}jMQ!}jXHO1Q4Q!}jB!$T?84Q!sj,!}j=G!vb$!}j%F!}jFM!}js!{5'G!zq/F!{51H!sB/G!{5[I!sq$!sl-!{53G!{5+G!{5+G!{5+G!{5+!tf+I!tf/H!tf[!sq%!sl-!tf3H!tf+H!tf+H!tf+H!tf%!|sYO!|s&M!|s9L!y<&!tq%O2S4R!|s;N!|s_L!|s?!$T^L4R!|sXLO1Q4R!|sB!$Td84R!sj,!|s=K!vb$!|s%J!|sF!$Tsr!zl%K!zl/J!zl[M!y-%!sl%K!zl6K!zl+K!zl+K!zl+K!zl&!tHVN!tM$!sn&L!tH6L!tH+L!tH+L!tH+LO1O5!|4YS!|4&Q!|49P!xU&!to%O2S4S!|4;R!|4_P!|4?!$X#L4S!|4XPO1Q4S!|4B!$X,84S!sj,!|4=O!vb$!|4%N!|4F!$X<r!zNSP!u'$!yt&N!zN$1Gg01L\S4T!vP'1!%%_&!s6+Q3;g01N3S4U!t2A!t$&OO1O8!vz$!sj%3!t4%OES4V!s8$Q41p,1KO3Q1=g01PIS4W!vJ$A!u@%f0O1g01PbS4XQ1@O1S4YO3O1S4ZQ!sP+!zZ$1O1Q!sB%!vs%i241x!vx$4!v\%!}#2P!}#+P!}#+P!}#+P!}#]W!}#&U!}#9T!yH&!s'$QO2S4[!}#;V!}#_T!}#?!$\;L4[!}#XTO1Q4[!}#B!$\A84[!sj,!}#=S!vb$!}#%R!}#F!$\Po!sl%f0Q!|:%R!|:2S!|:'Q!|5JR!|5'T!wc'1GQ!|0%S!|0/Q!{\2U!{\4!{W0!tb/T!tbSS!tb'U!se%!tb-T!tb?V!tb>!}92T!}9+T!}9+T!}9+T!}9][!}9&Y!}99X!yZ&!uC$UO2S4\!}9;Z!}9_X!}9?!$`aL4\!}9XXO1Q4\!}9B!$`g84\!sj,!}9=W!vb$!}9%V!}9F]!}9w!{H,V!{HSV!{H'X!wV'!{H+W!{H?Y!{H?!tPPW!tP'Y!w3%!tP-X!tP?Z!tP<!|p2X!|p+X!|p+X!|p+X!|p]_!|p&]!|p9\!y9&Z!uS$O2S4]!|p;^!|p_\!|p?!$dfL4]!|pX\O1Q4]!|pB!$dl84]!sj,!|p=[!vb$!|p%Z!|pFa!#;'w!{6MY!{6'!u/&!{6-[!{6?]!{6=!sg+\!sg?^!sg:!{u2\!{u+\!{u+\!{u+\!{u]c!{u&a!{u9`!x>&^!uc$O2S4^!{u;b!{u_`!{u?!$gpL4^!{uX`O1Q4^!{uB!$gv84^!sj,!{u=_!vb$!{u%^!{uFe!#Czx!zM$^!zM?a!zMI_!zM+_!zM+_!zM+_O1O5g01QD!$QUB!tA$!v\$fb!#O/&RIS4_!s_/!sK%!y]'!w1$8!sQ%STS4`!#cP%!sH%!sD$4!sD%T^S4!t'%O1!s8%V5S4b!sV-p!sV,Q3;!to,!x\$!~a-!t&$g01W>S4c!s?0!%Mt,Z!vo8c!#Fg?!s$'!sx$!uk4b!uk/a!uk$Q!uf+b!uf'a!#f2%!ua$a!#?1$!u\+b!se,!u\7b!uC/!sx$Q!uW1b!uWDd!uWF!#4IXh!#4I%f!#4I8e!|j&c!u?%2S4d!#4I:g!#4I^e!#4I>d!#4ILd!#4IWeO1Q4d!#4IAf!#4I8d!sj,!#4I<d!vb$!#4I$c!#4IEj!#[Fr!{]4d!{]/c!{]2e!{]'d!{]/d!{]2e!se'd!{]8e!{I/e!{]6e!{]Dg!{]G!u//f!u/'e!u//e!u/2f!u/'e!u/8f!ts/f!u/6f!u/Dh!u/D!}dYl!}d&j!}d9i!z,&g!u=%2S4e!}d;k!}d_i!}d?h!}dMe!}dXiO1Q4e!}dBj!}d9e!sj,!}d=!}9$g!}d%g!}dFn!}ds!{5'h!{5'g!{5/h!{52i!{5'h!{58i!zy/i!{56i!{5Dk!{5E!tl+i!tl2j!tl'i!tl8j!tX/j!tl6j!tlDl!tlB!|yX20!|y&n!|y9m!yB&k!u;%2S4f!|y;o!|y_m!|y?l!|yMf!|yXmO1Q4f!|yBn!|y9f!sj,!|y=l!vb$!|y%k!|yE22!|ys!zr$k!zr2m!zr'l!zr8m!z^/m!zr6m!zrDo!zrC!t]/n!t]'m!t]8n!tI/n!t]6n!t]C20!#gP@!|OX4!|O%22!|O821!xp&o!u9%2S4g!|O:23!|O^21!|O>20!|OMg!|OW2!vu$g!|OA22!|O9g!sj,!|O<20!vb$!|O%o!|OF6!|Os!zc&20!zc'o!zc721!zO-21!zc521!zcD3!#o5B!tB32!t-/2!tB62!tBD4!#fK>!{}X8!{}&6!{}95!xF&3!u7%2S4h!{};7!{}_5!{}?4!{}Mh!{}X5O1Q4h!{}B6!{}9h!sj,!{}=4!vb$!{}$23!{}F:!{}r!zH24!z4/5!zH65!zHD7!#mmA!sn%6!t&66!t&D8!#e7<!{JX<!{J&:!{J99!wk&!{n%O2S4i!{J;;!{J_9!{J?8!{JMi!{JX9O1Q4i!{JB:!{J9i!sj,!{J=8!vb$!{J%7!{JF>!#8Ir!yt$8!z069!z0D;!#lAD2:!slD<!#dw:!ztX@!zt&>!zt9=!w=&!w~&2S4j!zt;?!zt_=!zt?<!ztMj!ztX=O1Q4j!ztB>!zt9j!sj,!zt=<!vb$!zt%;!ztFB!ztx<!yrD?!yr:p+028!&-7C!vD%!#j`%XFS4k!sz$!#jB&Y]S4l!#Ao%?p!#in$ZjS4!#IW%!sB,!%#s+2O!sB5Q!sB>S!sB'U!sB5!uq-!sB3!$[d&g01[nS4n!sG%!&2&$2:!&83+f1O2S4oQ2:Q1Qf2!s5%pQ2nO2S4q!yf$9f2O2S4rg01]6S4s!t2&Df4f3O4!vr%S4t!v{+000i254len'!w1$5i262P!s2%!%2\%^BS4u!tz,!%P%$Q!$X2$v!s6$!wD$O2S4w!u0$g01_RS4x!wD,!uB-p!uB0y!{&$pQ2sO2S4zQ!th1!t`%!tZ/`nS4{!wk5!#5]${!w05!s?1!&;s'2mO3!vM%Q2rO2S4|!sK&@!to,Q2r!{h'!{Z=!#5KXE!#5K%C!#5K8B!}l&@!v_%2S4}!#5K:D!#5K^B!#5K>A!#5KL}!#5KWBO1Q4}!#5KAC!#5K8}!sj,!#5K<A!vb$!#5K$@!#5KEG!#5Krk!vf%!#X5$!~L'B!#=Q$!#3{2B!#3{=B!#3{=B!#3{=B!#3{=B!&6e+!#3v04oQ4qQ4rQ!#3B'G!#3B0~!}X>Q!#3/'BQ4vQ!~n&Q!~i%B!~i/4yQ4zQ!ssB{!v853!s?0!~H9B!~H3!~=+C!~=S!vQ/C!x$9C!x$>C!x$>C!x$>C!x$>C!x$MH!x$050!x$HC!x$5C!x$5!ssB{!v853!s?0!x$9C!x$<D!x$P!#7=XI!#7=%G!#7=8F!#3^%D!v1%2S51!#7=:H!#7=^F!#7=>E!#7=K51!#7=WFO1Q51!#7=AG!#7=751!sj,!#7=<E!vb$!#7=$D!#7=EK!#7=r!|W'E!~-9F!~->F!~->F!~->F!~->F!~-MK!~-12!~-HF!~-5F!~-62!~-EF!~-;F!~-;F!~-<G!~-Q!vO/G!wg>G!wg>G!wg>G!wg>G!wgML!wg13!wgHG!wg5G!wg63!wgEG!wg;G!wg;G!wg<H!wgN!#6mXM!#6m%K!#6m8J!#36%H!v/%2S54!#6m:L!#6m^J!#6m>I!#6mL4!#6mWJO1Q54!#6mAK!#6m84!sj,!#6m<I!vb$!#6m$H!#6mEO!#6mzI!}m>J!}m>J!}m>J!}m>J!}mMO!}m15!}mHJ!}m5J!}m65!}mEJ!}m;J!}m;J!}m<K!}mO!vM/K!wI>K!wI>K!wI>K!wIMP!wI16!wIHK!wI5K!wI66!wIEK!wI;K!wI;K!wI<L!wIL!#66XQ!#66%O!#668N!~W&L!v,%2S57!#66:P!#66^N!#66>M!#66L7!#66WNO1Q57!#66AO!#6687!sj,!#66<M!vb$!#66$L!#66ES!#66zM!}O>N!}O>N!}O>N!}OMS!}O18!}OHN!}O5N!}O68!}OEN!}O;N!}O;N!}O<O!}OM!vK/O!w'>O!w'>O!w'MT!w'19!w'HO!w'5O!w'69!w'EO!w';O!w';O!w'<P!w'J!#5RXU!#5R%S!#5R8R!}s&!v>%O2S5:!#5R:T!#5R^R!#5R>Q!#5RL:!#5RWRO1Q5:!#5RAS!#5R8:!sj,!#5R<Q!vb$!#5R$P!#5REW!#5RzQ!}1>R!}1>R!}1MW!}11;!}1HR!}15R!}16;!}1ER!}1;R!}1;R!}1<S!}1K!vI/S!ve>S!veMX!ve1<!veHS!ve5S!ve6<!veES!ve;S!ve;S!ve<T!veH!#4nXY!#4n%W!#4n8V!}7&T!v%%2S5=!#4n:X!#4n^V!#4n>U!#4nL=!#4nWVO1Q5=!#4nAW!#4n8=!sj,!#4n<U!vb$!#4n$T!#4nE[!#4nzU!|k>V!|kM[!|k1>!|kHV!|k5V!|k6>!|kEV!|k;V!|k;V!|k<W!|kI!vG/W!vGM\!vG1?!vGHW!vG5W!vG6?!vGEW!vG;W!vG;W!vG<X!vGF!#42X]!#42%[!#428Z!|S&X!v#%2S5@!#42:\!#42^Z!#42>Y!#42L@!#42WZO1Q5@!#42A[!#428@!sj,!#42<Y!vb$!#42$X!#42E_!#42zY!|MM_!|M1A!|MHZ!|M5Z!|M6A!|MEZ!|M;Z!|M;Z!|M<[!|MFg01bB!zwC!&^3Cg01c^S5B!$~{&2S5!{9$5!$'p'2S5D!s8%!uW02S5E!s='!'LF-S5F!s='!#F{,2S5G!s='!v'-2S5H!s=&!xU/2S5I!sQ$!v=/2S5JO2S5!tr$LO2S5MO2S5NO2S5!tF$!%p[%5CQ5P!#3bXb!#3b%`!#3b8_!|'&]p+02\O2S5!%i[:2a!#3b^_!#3b>^!#3bL!%i[W2_O1Q5!%i[A2`!#3b8Q!sj,!#3b<^!vb$!#3b$]!#3bEd!#3bq!y7%1GQ5DQ5O!y@Yf!y@&d!y@9c!ua&a!vJ%2S5!%f$:2e!y@_c!y@?b!y@M!%f$W2cO1Q5!%f$A2d!y@9R!sj,!y@=b!vb$!y@%a!y@Fh!y@s!y7$1GQ5EQ5N!y@Yj!y@&h!y@9g!ua&e!vJ%2S5!%c4:2i!y@_g!y@?f!y@M!%c4W2gO1Q5!%c4A2h!y@9S!sj,!y@=f!vb$!y@%e!y@Fl!y@s!y7$1GQ5FQ5M!y@Yn!y@&l!y@9k!ua&i!vJ%2S5T!y@;m!y@_k!y@?j!y@MT!y@XkO1Q5T!y@Bl!y@9T!sj,!y@=j!vb$!y@%i!y@E30!y@s!y7$1GQ5GQ5L!y@X32!y@%30!y@9o!ua&m!vJ%2S5U!y@:31!y@_o!y@?n!y@MU!y@XoO1Q5U!y@A!'c9$!y@5U!sj,!y@=n!vb$!y@%m!y@F4!y@s!y7$1GQ5HQ5K!y@Y6!y@&4!y@833!ua%31!vJ%2S5V!y@;5!y@^33!y@>32!y@MV!y@W33O1Q5V!y@B4!y@9V!sj,!y@<32!vb$O!s,&!y@E8!y@s!y7$1GQ5IQ5J!y@Y:!y@&8!y@97!ua&5!vJ%2S5W!y@;9!y@_7!y@?6!y@MW!y@X7O1Q5W!y@B8!y@9W!sj,!y@=6!vb$!y@%5!y@F<!y@sIQ5Jg01do!#V8]HQ1bg01fFS5Xg01g1S5YQ1bQ1dO!'uk$S!'m9$5ZQ1SQ18O1S5[O2S5\g01gIS5]g01gnS5^Q1CQ5YQ2hQ2<g01hMS5_Q1bQ5Zg01hoS5`!sH$ZO2S5aQ1dQ5[Q!s:&!sw$bO<g01iIQ2kO1S5cQ!':E$!#;;$dg01inS5eQ1|Q20O2S5f!sG&1|O2S5g!sU'!sB$h!s4'1!wY'!s+%S5iQ5e!#WF+!sT%jQ2^Q!sZ+1{!sF1!sh3kQ5!%JY-!sh$lQ2X!sh0!sF0!sh3mg01j_S5nQ1jQ2AO2S5o!$fB%1jO2S5p!u5'A!wK%29Q2B!sl3q!t<'!sY$rg01kGS5sg01kcS5t!t&%f1O3pB0000i272Ha!yU$7S5uQ5rQ5s!t6'!t'/!sF$vQ!tl%1~O2S5wQ!ta+1~!ta,!uq$x!td1y!t#&!tO%1~!tO,!tI'z!sH'h!tA1{!tA&43O2S5|!tA,43!tA+44!u|3}!t>043!t>5~!ua0!sh0127S60!y$$RQ2d!&q$&O2S6!xH&62!s^&61O2!xP06!xJ863Q5ep,1S!se&4Q2E!s]/!sA-5!sa36!tW'[!tW/7!sU&8!tW'7!tW37!tW89!st'I!st/:!st&;!st':!st3!sH'<!sw3=!wf'6O2S6>!wf-6!wf,7!s\3?!wf16!wf46@!wf17!wf3A!tF&2=O2S6B!tF,2=!zI,>!tF3C!tF02=!tF5D!{i1>!tF3E!x8%G!v-&F!sO%p,1G!vQ1!sJ+!tQ3G!wH&1Q!sI$!'@6%YO1S6HO1S6IO2!wa/J!t7&K!wa'J!wa3J!t58LQ3@g01lGS6MO1g01m3S6NQ!s3'SS6OQ1C!s3$n1S6P!s3+OS6Qg01o3S6R!s;'o^S6Sg020=S6TQ6Tg020]S6Ug021=S6VQ1Cg021hS6W!#7t'6Xg022KS6YQ!s<&[O2S6ZO4g0232S6[O7g023RQ!t6&Q6UO2S6\g0244f0f2Q5`Q3kg024fS6]O2S6^Q1g!s9%5Ff0f2O2Q6]O3dg0262Q1CQ29f1O3O4S6_i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q5\f0i2;7__arith!s<$;i2<7__sat28!s7$<i2=!s7&9!s7$=i2>!s7%30!s7$>i2?!s7&1!s7$?i2@!s7&2!s7$@i2A!s7&3!s7$Ai2B!s7&4!s7$Bi2C!s7&5!s7$Ci2D!s7&6!s7$Di2E!s7&7!s7$Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7%4!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7&!tx%Li2M!s7&!tx%Mi2N!s7&!tx%Ni2O4cstr!s4$OO4O>Q4V!#?{$g026QS6`!#q?$g026nS6aQ3>Q1bg027Jp,1K!#B@'!#@M0O6Q!+2,'29Q29O4S6bO4S6cO3g028VS6d!sF&6cO3O3Q1=!#CO%!#=_&g0293S6eQ1<f!|s$f!#3A$6fQ2dO2O2S6gp+01Lf1f2f1f!|u$i2P2HxpB012P!s+$4Q1=Q6g!%'n-3!%3P1!sQ$1124g029]p+03:!#Bo'+039p!&T{%1O!#tb$3:Q1|Q1dQ28!sF$!%pd$2;3!ud$!s:$:O1!uT$!sX'<!sX%f0O5i2Q1z!ti$Qf0Q29p+02jO6!sR,;!t+'9!s}%!sj+p,1Sg02<WS6hg02=a!%et-3;!wH%1SO6S6iQ1_Q3Z!sm$;!sD$O1p+01HQ5`Q1?Q!+6}$5^O2S6j!w1$>iS6kQ6jQ6hQ1_O3O2!sQ&!~[%k!wp$i!sA&O<!uQ0!+1O$3ZO2S6l!tB0O5p+036!#Jg,p+03=!sD%!#Kj$!+6N8!sM$!+6Q0!s9%!'C-$!sv1!uv$<!svD>!sv5>!u_$!#NnWD!#Nn%B!#Nn8A!#K7%?!t5%2S6m!#Nn:C!#Nn^A!#Nn>@!#NnK6m!#NnWAO1Q6m!#NnAB!#Nn76m!sj,!#Nn<@!vb$!#Nn$?!#NnEF!#Nnq!y|-!tY$>!y|DA!y|5A!y|$!s]AB!s]5BO3!zYYH!zY&F!zY9E!vz&C!t3%2S6n!zY;G!zY_E!zY?D!zYMn!zYXEO1Q6n!zYBF!zY9n!sj,!zY=D!vb$!zY%C!zYFJ!zYs!yc=D!yc5EO3f1!sZ?FO5!u`$!#7~&GQ1QQ4v!'`9+3YO1S6oO1S6pO1S6qO2S6rQ1dQ1QQ1{!+A2/!#D|$sQ20O2!+Z$$6t!t-D_O1O1S6u!#H%$vQ1dQ6s!s\:2cO2S6w!tL/p,1SQ1SQ31!sg%x!tL/y!tLC12Q1sO1S6zO1S6{O!sk&|Q!%{=$!se@6H!u0%}O2S6~!sX$!'ip%!s\=U!t-$70!u8,3\!u#-71!u#F3Q!tF$7!%aC$2S73!v-4!wO$74!t$/5!t$C!+Y}'2S76Q1dQ74!uuAp!tU%7O2S78Q1dQ22!u4G!'h+'S79O2S7:!u4$|!t:Au!sW%;O2S7<Q1dQ3b!t:F!%[_%!sa$=O2S7>!w>-b!v</?O5!sq;2b!v4'@!sd$!{S&!'E00!s$,!#7bX!$z5%3!$z583!$z5%3H!tm$O2S7A!#7b:!$z5^3!$z5>3!$z5L7A!#7bWJO1Q7A!#7bA!$z587A!sj,!#7b<I!vb$!#7b$!$z5E3!$z5r!yx+IQ!#6A$!#5u3JQ!#5X9JQ!#5M$!#5%3JQ!#4\:JQ!#4D>JQ!#44$!#3y3JQ!#3W$!#383JQ!~v:JQ!~^:JQ!~<:JQ!}|:JQ!}Z%!}G1JQ!}2J!sq/K!vi;K!vi;K!vi<K!vi@K!vi;K!vi;K!vi;K!vi;K!vi;K!vi;K!vi8K!viH!#4sX!$xr%3!$xr83!$xr%3L!tV$O2S7B!#4s:!$xr^3!$xr>3!$xrL7B!#4sWNO1Q7B!#4sA!$xr87B!sj,!#4s<M!vb$!#4s$!$xrE3S!#4szM!|o;N!|o;N!|o<N!|o@N!|o;N!|o;N!|o;N!|o;N!|o;N!|o;N!|o8N!|oI!so/O!vN;O!vN<O!vN@O!vN;O!vN;O!vN;O!vN;O!vN;O!vN;O!vN8O!vNF!#4=X!$w]%3!$w]83!$w]%3!tT%O2S7C!#4=:!$w]^3!$w]>3!$w]L7C!#4=WRO1Q7C!#4=A!$w]87C!sj,!#4=<Q!vb$!#4=$!$w]E3W!#4=zQ!|T;R!|T<R!|T@R!|T;R!|T;R!|T;R!|T;R!|T;R!|T;R!|T8R!|TG!sm/S!v3<S!v3@S!v3;S!v3;S!v3;S!v3;S!v3;S!v3;S!v38S!v3D!#3_X!$vN%3!$vN83!$vN%3T!tR$O2S7D!#3_:!$vN^3!$vN>3!$vNL7D!#3_WVO1Q7D!#3_A!$vN87D!sj,!#3_<U!vb$!#3_$!$vNE3[!#3_zU!|9<V!|9@V!|9;V!|9;V!|9;V!|9;V!|9;V!|9;V!|98V!|9E!sk/W!uo@W!uo;W!uo;W!uo;W!uo;W!uo;W!uo;W!uo8W!uoB!#3$X!$uD%3!$uD83!$uD%3X!tP$O2S7E!#3$:!$uD^3!$uD>3!$uDL7E!#3$WZO1Q7E!#3$A!$uD87E!sj,!#3$<Y!vb$!#3$$!$uDE3_!#3$zY!{u@Z!{u;Z!{u;Z!{u;Z!{u;Z!{u;Z!{u;Z!{u8Z!{uC!si/[!uO;[!uO;[!uO;[!uO;[!uO;[!uO;[!uO8[!uO@!~DYa!~D&_!~D9^!ze&\!tN$O2S7F!~D;`!~D_^!~D?]!~DMF!~DX^O1Q7F!~DB_!~D9F!sj,!~D=]!vb$!~D%\!~DFc!~D{]!{U;^!{U;^!{U;^!{U;^!{U;^!{U;^!{U8^!{UA!sg/_!u4;_!u4;_!u4;_!u4;_!u4;_!u48_!u4>!}aYe!}a&c!}a9b!z&&`!tL$O2S7G!}a;d!}a_b!}a?a!}aMG!}aXbO1Q7G!}aBc!}a9G!sj,!}a=a!vb$!}a%`!}aFg!}a{a!{:;b!{:;b!{:;b!{:;b!{:;b!{:8b!{:?!se/c!tq;c!tq;c!tq;c!tq;c!tq8c!tq<!}'Yi!}'&g!}'9f!yL&d!tJ$O2S7H!}';h!}'_f!}'?e!}'MH!}'XfO1Q7H!}'Bg!}'9H!sj,!}'=e!vb$!}'%d!}'Fk!}'{e!zw;f!zw;f!zw;f!zw;f!zw8f!zw=!sc/g!tV;g!tV;g!tV;g!tV8g!tV:!|MYm!|M&k!|M9j!xn&!#6H$O2S7I!|M;l!|M_j!|M?i!|MMI!|MXjO1Q7I!|MBk!|M9I!sj,!|M=i!vb$!|M%h!|MFo!|M{i!z\;j!z\;j!z\;j!z\8j!z\;!sa/k!t;;k!t;;k!t;8k!t;8!{oX41!{o&o!{o9n!x8&l!tF$O2S7J!{o:40!{o_n!{o?!+tWL7J!{oXnO1Q7J!{oB!+t]87J!sj,!{o=m!vb$!{o%l!{oE43!{o{m!zA;n!zA;n!zA8n!zA9!s_/o!sx;o!sx8o!sx6!{9Y5!{9%43!{984!wZ&40!xC%2S7K!{9;4!{9^42!{9>41!{9MK!{9W42O1Q7K!{9A43!{99K!sj,!{9<4!u=$0!{9$40!{9F7!{9z41!y~:42!y~742!y~6!}M$!wj-!v:$!wm'1!$U{>43O!$O>243!$^P644!vp%!svC4!sv54!$^P[4!%-@%4!%-@84!%-@%45!t5%2S7L!{q;!%-@^4!%-@>4!%-@L7L!{qX7O1Q7L!{qB!%-@87L!sj,!{q=6!vb$!{q%!%-@E4<!$^P{!tY%4!y|D7!y|57!$^PD48!s]58!$^PY4>!zY&<!zY9;!vz&!s3$8O2S7M!zY;=!zY_;!zY?:!zYMM!zYX;O1Q7M!zYB<!zY9M!sj,!zY=:!vb$!zY%9!zYF@!$^P~!$^P/4:!yc5!$n?&!#7R&<!$UC/31O1S7NO1S7OO2S7PQ1dQ3V!#8'-!sW'3aO2S7QQ1dQ6xO!'kvX4B!z`&@!z`9?!w%&=!wj%2S7!%]#:4A!z`_?!z`?>!z`M!%]#W4?O1Q7!%]#A4@!z`9R!sj,!z`=>!vb$!z`%=!z`FD!#?-z>Q!yh7?Q!y],p+048!-+g-!ur%3!s>&L!{20A!{22BQ1QQ1WQ6IO2S7SQ1!$^''V!%-0$7T!$^-%U!#@V1!s`'!$dG/1!%>C$7V!wA$!|$$WO2S7X!t#%p!$eP%1;O1S7YO2S7Z!s}A!sO$[O1S7\O2S7]!to,7Z!to&^!to&_!v?/!sm-72O1S7`O2S7a!se,6l!se&b!se&c!#Qf^!$pW%4!$pW84!$pW%4C!ti$O2S7!'hx:4!$pW^4!$pW>4!$pWL7!'hxW4EO1Q7!'hxA4!$pW87d!sj,!}K=D!vb$!}K%!$pWE4J!}K{DQ!|9%!{{4EQ!{Q%!{=4EQ!zz%!zd1EQ!zQ%!z;+!sY/F!sr;F!sr8F!sr0!{,YL!{,&J!{,9I!wN&G!t>$O2S7!'fA:4K!{,_I!{,?H!{,M!'fAW4IO1Q7!'fAA4J!{,9e!sj,!{,=H!vb$!{,%G!{,FN!{,{H!yx;I!yx8I!yx1!sW/J!sW8J!sW-!zOYP!zO&N!zO9M!vp&K!wY%2S7!'co:4O!zO_M!zO?L!zOM!'coW4MO1Q7!'coA4N!zO9f!sj,!zO=L!vb$!zO%K!zOFR!zO{L!y]8M!y]-p+04D!u;/!ur$!xr-!{/1O!#>E%!#?R$gQ!#?l+46O2S7h!sV:3UO2S7i!#>m+7h!#>m%j!#>m%k!tp/!s]+ZO2S7lQ1d!vi&!#7/Z!$\w%4!$\w84!$\w%4!tK%O2S7!%8B:4!$\w^4!$\w>4!$\wM!%8BW4RO1Q7!%8BA4!$\w9m!sj,!{^=Q!vb$!{^%!$\wE4!$\wz4QQ!zZ%!zN4RQ!zC%!z,1RQ!yz+N!#713S!sY8S!sY,O!#73Z!$Wk%4!$Wk84!$Wk%4T!t>$O2S7!%8<:4!$Wk^4!$Wk>4!$WkM!%8<W4VO1Q7!%8<A4!$Wk9n!sj,!zS=U!vb$!zS%!$WkE4!$Wkz4U!y_8V!y_,R!#75$L!-VG2!ux%!x`$!s]+X!#P<3pO1S7oO1S7!s0$qO2S7!%$p$l!t>/!s_-6!sT$sO2S7t!#7@&!#jM%Q6!sf$u!{A[^!{A&\!{A9[!wb&Y!t`$O2S7v!{A;]!{A_[!{A?Z!{AMv!{AX[O1Q7v!{AB\!{A9v!sj,!{A=Z!vb$!{A%Y!{AF`!{A{ZQ!z%7[Q!yn%7u!{?%P!sA,\Q1[!z1$f!sA%T!#YN2]!#YN1^!#P0:^!#HB:^!#A27^!#P02!{EXd!{E&b!{E9a!wf&_!t@$O2S7w!{E;c!{E_a!{E?`!{EMw!{EXaO1Q7w!{EBb!{E9w!sj,!{E=`!vb$!{E%_!{EFf!{E{`!z;;a!z;;a!z;8a!#WE>b!sr;b!sr8b!#WEe!+IF%4!+IF84!+IF%4c!t>$O2S7x!{,;!+IF^4!+IF>4!+IFL7x!{,XeO1Q7x!{,B!+IF87x!sj,!{,=d!vb$!{,%!+IFE4j!{,{d!yx;e!yx8e!#WE<f!sW8f!#WEc!+F1%4!+F184!+F1%4g!wY%2S7y!zO;!+F1^4!+F1>4!+F1L7y!zOXiO1Q7y!zOB!+F187y!sj,!zO=!y|$!+F1$4!+F1E4n!zO{h!y]8i!#WE1`!#WE2j!xr-!{/1k!#O^:k!#HJ7k!#HJ+g!#6D[5!$AR%4!$AR84!$AR%4l!t@$O2S7z!zs:5!$AR^4!$AR>4!$ARMz!zsXnO1Q7z!zsB!$AR9z!sj,!zs=m!vb$!zs%!$ARE5!$ARz4m!yz;n!yz8n!yz,j!#6F3o!sY8o!sY,k!#6HY5!$@l%5!$@l85!vt&50!w]%2S7{!zS;!$@l^5!$@l>5!$@lM{!zSW52O1Q7{!zSA5!$@l9{!sj,!zS<5!u=$!$@l$5!$@lE5!$@lz51!y_752!y_,n!#6J$h!#VZ553!#VZ054!#O4654!#O4,!zRY!$?M%5!$?M85!$?M%55!t<$O2S7|!zR;!$?M^5!$?M>5!$?MM|!zRX7O1Q7|!zRB!$?M9|!sj,!zR=6!vb$!zR%!$?ME5<!zR{6!y]87!#Uk1l!sA,8!#Uk,Q5cQ5dQ5fQ5iQ5jQ5kQ5lQ5mQ5wQ5yQ5zQ5{Q5oQ5qQ5uQ5vQ5|Q5}Q5~Q60Q62Q63Q64Q!&=<$!#n&'}Q!&7E$7h!&7S-7j!v?'!s+%S7~!s\$!$/6%80!sN'Z!s\0^!s\281Q68Q!&=`$!$/3&8!&?w'lO2S83!se-b!se34Q6;Q6=Q6>Q6?Q6@Q6AQ6BQ6CQ6DQ6EQ6FQ6GQ6KQ6LQ5e!$2n'85!sx&3VO2S86!t1-T!t137p-0!s%+!&1;%!s%+3<Q6Mg02?GS88g02@3S89!&2^$@\S8:!sM$aO2S8;Q!s?$Q!s:&!-4_$O2S8<!s9']O2S8=O3S8>O3g02AES8?O2Q3@Q6!$A9$!&;:'2B1S8@!t6%BOS8AQ1Cf2O2S8Bf1Q!s@$!s+1!sG$5O2S8Cf3Q!&;u%O4f5!s2,S8Df5!sV&!s;&f5!s`&4O2S8EO4O4O4S8FQ!&<Q'2BmS8G!&;<+SQ6T!s%$Ug02CQS8H!sB7Q6Q!s=9V!tK$W!v,$!$78-!s%G1!s%R!sh47[!$8>&O1S8IO1S8J!s8,!s$YS8KO2S8Lg02D5S8Mg02D\S8N!x%%E?S8O!uc$3O2S8PQ!s4&!/Y0%2S8QO3S8RO4Q!&?H%EbS8S!vZ7f7O6S8TO7Q4XQ6TO1Q!w]9Q!wX]29O2S8UQ8M!tv&7VO2!ti&S8VQ!tg:8O6S8WO7S8X!tjw!t_/1s!t_-Y!t_;9O6S8ZO7S8[!t_~!t_%oO2S8\!tb+]!tb;:O6S8^O7S8_!tbC!tK?g02FFS8`!tV$`!|[-VO2S8a!s4&6qO2S8bO3!|y,!{U%cO2O3!u4$Q!u%+d!t^+!ulGN!s2$PQ8aO3S8e!sl+fO8!s$'Q6\Q6_pB21!&E^%!&CY$:i2R4__x1pB012Ri2S4__x!#;j$Si2T4__x3!s4$Ti2U4__x4!s4$Ui2V4__x5!s4$Vi2W4__p!sl%Wi2X4__p!sl%Xi2Y4__p!sl%Yi2Z4__p!sl%Z!#83>!#?/$8KQ1Rf0f!}N$gO2f!#K^%2:Q29!#6Z$hf!'ck%8hf9!s0+;O!/To&1QQ1V!wE$Q8cO2S8i!s^%j!#9s%1Rf5!wr$!#9z0!s+812R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Zf0Q2JQ2\Q2eQ45!#te+!&Zh&!#D8%K!#V2'Yp+04bp+04f!#A[$,3HKWO>!ww$;i2[8__sat20!x1%[i2\!s8&1!&He$\i2]!s8'!&Hf$]i2^!s8'!&Hg$^i2_!s8'!&Hh$_i2`!s8'!&Hi$`i2a!s8'!&Hj$ai2b!s8'!&Hk$bi2c!s8'!&Jf$ci2d!s8'!z%%di2e!s8'!u&%ei2f!s8&2!u&%fi2g!s8'!u&%gi2h!s8'!u&%hi2i!s8'!u&%ii2j!s8'!u&%ji2k!s8'!u&%ki2l!s8'!u&%li2m!s8'!u&%mi2n!s8'!u&%ni2o!s8'!u&%oi2p!s8&!&Ng%pi2q!s8'!u&%q!s+$O!yo'WO2S8k!#DNk7}Q7~Q80Q!#CF'82Q!#Bk'!&Ws$7YO2S8l!&Ws+!s7%mQ2!&a=$}!sK,nO2S8o!#BU0p!&X+/7Y!&X+38q!&X+/8n!|C-!sF$r!#DDG85Q87!~S&!#BH%!#BF&!#A3%!~O$s!#A&&!#8yQ!#8>93O6S8t!#6QAPQ8Mg02FiS8u!#7r,jO2S8vQ10Q1uO1O3S8w!#6f%O7S8x!#7VI!#8r$e!#7P%yQ8MQ!t4%8vQ1<O3S8z!s|'!#7Y;!#7Q$!#6i$!#66&Gf1Q2:f0!/a/&8{!#5S&Rf1!#:#%|!s-$!wy3!#4~$Wf0Q2@!#Sm'=O!|n%;!s+$[!s+$\!s+$]!s+$^!s+$!tj%`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!&Y9$g!s+$!&Xf$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!&Yc$qi2r!|z'!~l%ri2s!s8'!t|%s!s+$O!up'W!un&}!ui$g02G!$ir%5:O!+wL%58!#QZ$2S8~!sI%nS90!#R`+:O1Q8~!#9@$8~!s;,!sR$HRS91!sO2O3Q!s:+;!t4+9!t9$O2S92O2Q3kQ!t2/<!sM+:!sR$O2S93!tA%93!sJ,!#fqZ!&Oi%5!&Oi4kQ1=f4!/f-6!-|\0!/eL794!/X,$95!/foH!#Iq&7NO1S96O1S97O1S9!0%8$99!t/5:!t/&;n010!s#$20000!#Y\3<Q3>Q!/en/VO4Q3AO3S9<p+05!&QqVV!#Yx&!&Qq%!+^VAVf1O8S9=Q!#ZE5!&R>L!xt%?p+05>O2S9>!#ZTWAO1Q9>!#ZTA!&RM89>!sj,!#ZT<@!tt$!#ZT$?!#ZTE!&RMp1!u`,=!|H+!}:&2S9?O2S9@g02HoS9Ag02IPS9Bg02JXS9C!#Z\%?g02K^S9D!ub$g02LbS9EQ!#VX$1!+Q;$!s0$Q1W!s9'!$lZ$!s='!#CK&!sC%+05<!s1,;!sK&!ts%>O1Q3@Q1C!w6$!s$-g02M?S9F!s0$NFS9Gg02OIS9HO4S9IO3S9Jg02PMS9Kg02QUS9Lg02R]S9Mg02SeS9NQ!0,H9!s%UdO1S9OO1S9PO1S9QO1S9RO1S9SO1S9TO1S9UO1S9VO1S9WO1S9XO1S9YO1S9ZO1S9[O1S9\O1S9]O1S9^O1S9_O1S9`O1S9aO1S9bO1S9cO1S9!t<$eO1S9fO1S9gg02TmS9hQ1!sr$iO2S9!&xr%9kQ1w!tq$]O1Q9h!/fd$4S9lQ3<Q!xI$V5S9mQ6]g02W=!sI'!sQ/n!sQ%Q9KQ!vR%!tE%oO1S9pQ7`Q1dQ9MQ9L!s+$gQ9hQ3!tW$qO2S9r!tW&sQ9hQ1wO1S9tO2S9uO4S9v!t%-s!tx:w!sJ'!tV/pQ79!tF$jO4S9x!s@-gQ1Z!s@$!sh,y!s_1q!sE$rO4S9z!s_0!&d|$!y-5!ua%{O1S9|O1S9}O1S9~O1S:0O1S:1O4S:2!t20!sp+!sM%3O4S:4!sH'mQ3sg02WoS:5Q:1g02XaS:6Q7Yg02Yi!s]$}O1S:7Q:3O2S:8O2S:9O4S::!u@1s!wA'NQ!th$:;Q9hQ6qO1O2S:<O4S:=!sX1;!sX&!sP%3a!sP%>O4S:?!sP0!vc&!sP%iO2S:@O4S:A!su17!tO'kQ!xD$:BO4S:C!sK1O!sK'!y1%!&Ru$:DO4S:E!tB1SQ12Q7pO1O1S:F!tO-qO2S:GO4S:HQ3@Q9BO1O3S:IO3S:JO3S:KO3S:LO3S:MO3S:NO3S:OO3S:PO3S:QO3S:RO3S:SO3S:TO3S:UO3S:VO3S:WO3S:Xg02[1S:Y!#5;&p,1SQ2HQ1|p+02j!#KM~!#KM,8lQ8pQ8qQ!#J$f!#IvZ!#Y'FP!#Xu&:ZQ8tO7S:!#]/+:Z!#HMHS:\!#HP'!#W9%0O2S:]f!y8$^!s:&!s3$_!#HC4S:`f0Q2!$~q$+05>!#HE~!#HEX!s+$!&vx$!#H,%S:a!ya~!yad!y[4!#jt%!y`+!y2C!'#T'2HO2S:b!y=&!x};!#S_%2HO2f!#Um$!x+~!x+gc!x+=!'6X$SQ6{O1S:dO2!#VE+:!'<e%!#VB':dO2S:e!#^r0!#V</:d!#V<2!#V9/!sb0!sC$!#46~!#46K!#49Zg02\FS:f!#WMOt!#V,GPQ:bO3S:gQ8M!#W5&wO2S:h!#W$'!#XWQ4O6S:i!tKA!t=%!#WD+0Q42!#:S$j!tE+!#o_,!srR6{O1O3!#X:PB012X!wi+g02\jS:k!#XK&Q1Qf0!}k&l!v?$O2Q1Gf2Q2:Q:lQ4!,Nt'!sQ$1!sQ$!zD3R!#fD-f0Q2:Q8Kp,1SO2Q!+iD$!'%A$!#bK$!~H~!~H_i2t!#Xg&!tv%ti2u!s8'!#dC$u!s+$OS:m!#7r~!#7rc!}?B!#>;VP!zH$!|g'!|\&ZO2S:nO3S:o!#>T'p!{9BoQ6YQ:g!}9,!{%@!#>b'f0!zg%!tB%qO2S:rQ2<Q:qQ:l!#RX$112Rf0!z4$!#g}$!#9H~!#9HcO:Q2|Q6N!-JF$:sQ:s!#X#&?Q:sO1S:tg02]DS:!+%F%5@Q!0RY%2^DS:vQ!#T7$BQ!#T2a=Q!#T=2!#T2%?!#T2:Q9FO3Q9GQ9HO4S:wQ9kO!&ps$O!/:='O4g02_HS:xQ:s!#Ce$yO!0Ru'2_jS:zf0O1Q:vQ:w!#Nt'2O3S:{O2i2v2bs!xs$vO2eQ!#W'+Q9IQ9lO4eS:|Q9AQ9BQ9JQ9nQ:W!'Q6%29O2S:}!t:%Q:v!sX$!t-'S:~Q:~O3!sy4nO4eS;0!sy-vQ:Vg02`gS;1!sQ+!$K@&Q7cfag02b5S;2Q1CQ7c!v}$!tB$7cf0O!#wa$Q!tc&7cO2g02bSS;3!sR$}Q1jQ2MQ5[Q2h!#VH$;4O2S;5O2S;6!sT$c3S;7Q7cQ;6g02cVS;8Q6lQ5[O2!':T&C!sg$9O3S;9O1S;:!s<&6lQ1Q!t-&!%<'$5[O2S;;O2Q;3!s6,<!#\S+g02d7S;=!t1+!#@G$!sN%>!#Hz'Q;<!sB%;<!sB$!#8X&g02d^S;?!se/!tj%2S;@!#_S%5[!se&:Q;<!sB$!se-eES;A!se+;9!uA&;;!uW$!sM,kS;B!sM6<Q6l!sM'Q;;!s:&1CQ5X!u3,1Qf!0[G%;CO2S;D!u@$CQ;6O2S;EO2S;FQ1GQ!s?+!wo/!v%%GO2S;HO2S;IO2S;Jg02fQS;KQ;DQ;E!s+$Ig02g:S;L!s4$DQ5`p-0Q;DO2O3Q5]!y@$CQ2<Q1Cf!#Cl$4!s4%!|+%g`S;MQ2<!'@I%1i2w1y!sM$w!sS%S;N!u'$C!yt&;CO2Q;6Q;Hg02h>S;!$'X$!s%2}!t=/!s1:}!sS&!s~$g02hdS;P!tg+iGS;QQ1}!tg&4O2i2x1m!sc$xi2y1n!s1$yQ1jQ1j!tk&1jO2Q;5Q;GQ!tf82M!tfE!sJ$!tf+Q!ta'Q;QQ2M!t\,!tW%!tR&!ww$Q5bQ;4Q5[g02ikQ!']n$!tF&h!}0$!t>85^!#3S&hf0O!#e$&4Q!']~%bO<S;ROBOBS;SO<O6S;T!#>Q&!#>39!#=aF!#Ji$!yw%U!#Jd+;G!}C+!z6%V!#J\-S;W!#J_/;G!#yu3;X!#Jb/;H!#yu1;Y!$>,:Q88!$=b0bO2S;Z!s:'!$>#1`O2S;[g02jP!yF%k!sD$!}^$8=O3S;\!#98%8?O2S;]!t3:cO2S;^Q!$?D&kbS;_!s1%lK!s-&l!$9,&;`Q8;O3!sg1_O2S;aQ!t=2b!t=&!s/,]!$?W+!s$%S;c!#Aj+!$?A3!$>i,!s63CO4O4f2!sU'E!$?T-O4!$@72AQ1Cf3O2S;d!sO/!s[1S;e!#ZgCG!#ZgW6YQ6Z!#TP&!$7%'!$8Na2!xl$f!#UO'!s^?;f!tR0O7O8S;g!$:@C!#PQ:mJS;h!u4U6Zg02mnS;iQ8U!tY'6S;j!$#}O!#5%$TO2S;k!#G@%3ZO2S;lO3S;mQ;i!sP%g02nUS;n!tH%Q8PO3Q;fO3S;o!#O7+!uxB!#S/P!x%F;k!#I0&;p!udG;k!#S\$;qQ8MQ!#SQE!szAL!tR0!yJB!tA%!#SM7!#cnnL!$=s,\Q8Q!#Sv'Q!$EIGd!|_g!#Wh'hO3S;r!wj+s!vABrQ6YQ!$/3+7!$?l$S;t!$?s>pB!#V+'S!s+$T!s+$U!s+$V!s+$W!#8n5!#DA$8hQ2<f5!#D8/S;uQ;9g02o8S;v!s:'w!#C-%1Qf5!|0$!#Ew'f2O2f6O2S;x!#CF':k!t+':!sX%2HO2S;y!#WI+!#Vd$f5!#D|%y!#WQ+!$@R-5f!s<$f8O2Q8j!#D6/5!#D6%z!#FM%zQ8nO!$?u7S;{!s;2!$?xCf0Q45f>!#~F'p,1Kf?fCfDp!+A4%4[!$?I%;S;|!wP$!#QgpO!#Ye%0i2z1!#Q8$zi2{2H!#jL${i2|2H!$23$|i2}2H!#S<$}i2~2H!#ej$~i301HpB2130O3O6O8Q2|Q!#Qc-:tQ!#QV2!#O8&pO2S;}Q7`!#O}$dO4Q!#Oi+Q!#Od0uO2!$&5$!#OV9vO4eS;~!#N[,wQ:UQ!#ql46l!#ql$:aQ:cQ!#ZF~!#ZF~!#ZFj;lO3S<0!#3E&<!#:oA<0!#Z;`3ZO2S<2O2S<3Q2<Q<2!#Z;~!#Z;~:!{NNs!#XJ5!{P%:{!{9>wO4eS<4!#Wi0TQ!#W$/xQ:SQ!#V{,!%Ry%9O2S<5Q1dQ1|!#zF$1BQ!#W+$1|!s+$!#6g$|!#W+-!{n~!{n~O!#jABoQ;iQ!#b^'!zoAS<6!v<,:qQ:qO3!zY%S<7!z\~!z\rQ;3Q1|Q;6O2Q;7!s1%!#X2%5gQ2<!sC'S<8!#;S$!s<,HO2S<9O2Q;KQ5gQ<8!s+$9Q;LQ5g!s%$`p-0Q5g!#WOA;N!z9%!#U8&|!#V}&Q!#Rm$!z,~!z,Y;UQ;WQ;XQ;Y!#7%N!#E,O:Z!zjB!#r,$!$L/&S<:O7S<;!#D^e!{f-!|;B!#DM0S<<!#DEB!#83%:]!#rn%2BO2S<=O2S<>!#_<2ZO2S<?O2S<@Q2<Q<?!#B/%S<A!#Ao-!|x%p+05@O2S<B!t=$!}$~!}$d!+#P$!#r[%O4!#A@L;}Q79!#A5Ej!#A5AxO4eS<C!#8h,yQ:R!#8h/!'xf%!'y+%4!#8]%29!#5G+29!#8]~!#8]m!$,ab!#T}-!$,V;!v2'Q29O3!$,Y~!$,YjQ;3Q29!#8D'!s1$!#iP/29O2S<D!#a_&6O2S<!'&x%<DQ;V!#8D$<DQ<E!s7%Q;L!s5$!#hm&<D!#8DD!t6$Q:}!#8<~!#8<|!ypC!#T`]U!#7$G!#_b$!#7$,!z^=!w|$8o!$56~!$56k!#5w[!#5V%gO2S<FQ1Z!#6&1!#Gg?yO4eS<G!#5k,zQ:Q!#5k-!%,4&Q6lfT!#5h%6l!#5h+6l!#GG~!#GG~!#GGL<0Q;iQ!#Oj'!#GGBH!v<,<2Q<2!#GG+I!#GG~!#GGt6l!#6%'!s1$!#6%%83Q2<!sC'S<!&_R%!s<,HO2S<K!#6%$83Q<J!s+$KQ;LQ83Q83!#6%%83!#6%D!z6$!#GG%6l!#GG~!#GG~!#GGW!#FSg!#W^,L!#W^F!#FV/M!#FVF!#F@3!#Wg$NO2S<OQ2<Q<N!#F@'P!#F@-Q!#F3~!#F3~!#F3Jq!#F3Er!#F3AzO4eS<Q!#7F+:2Q:P!#7F-!+=h,5>O1!s0,p+023!#FA&!sE+!#FH+!$3e&!#7e~!#7e~!#7eL8PQ;i!$S<+!#7eBR!vC+f0!v;%!#7c$Sf0!vT&YO1!#7i~!#7in!xh,!#Fs'!s8-!#Fz0!s?'O2S<TQ!$hz'!sc'S<!+sT%!sC4HO2S<!#GB&TQ<U!s+$!#GB$TQ<T!#GB&T!#GBE!{/5!$+s&!tm,!#Xu~!#Xu~!#Xu~!#Xu08PQ6Y!$K|/1tO1O3S<W!#8_'X!$$FD!t5J!#9'-Y!#X[M<f0Q2>O2S<Z!yp%:_Q2<f1!#sJ212R!}2+[O1p+05JO!#q+$!#94~!#94~!#94?<FQ3Z!#94D:1!#94@:2O4eS<[!#94,4Q:O!#IT/!%Vx%!$t5$;fX!#9#$!s3$!#5]'p+05<!#8u+S<\!#8x~!#8xc<RQ<Sf0p+05V!#7M~!#7MjS<]Q;3!w9%!#6f$^Q;7!s6'!#7I-!s:$O2S<_Q2<!sW/`O2S<aQ1GQ!sA/HO2S<bO2S<cQ;KQ<_Q<`!s+$bQ;L!s/$_!#7@&_!#7@C!y;,!#76$!tZ&!#71/S<d!#74~!#74n!%B]-!%B`6!$<i3!$;Q&Q;aQ8>O3S<e!$:r%Q!%S63!$:N76Q8B!$9{4!$:%,!x8$ff4!$:%,6!%S4,<gf6!sy23!$;9%S<hO4S<i!#9CB!#7r@!$97$4O2S<jQ6Y!$15&!$6Y$rO2S<kQ8P!$1@'S<l!$1>C!%N?D!%M$D!%Kf_Q<kQ6YQ!#;<,m!$4^Y:Z!$bp:;O6S<n!$5_y!#O+$!$6n&S<o!tT;!}5$p!tT-<Y!%Lq+!$4$\i314__x6pB013!%LS%!s+$X!s+$Y!s+$Zi324__p5!sL$2!|jE2<f1Q1Rf2!+g<$S<q!#5:'!{m%rf7O2S<sQ1GQ<rf9O2S<t!s3&;O2S<uQ2<f6!#>|%vQ!%Lg$>O!%M7,!sg$wf!,`T%<wQ2<f7!$3d;!s+>!$3mA3!+hr$!%Lm5!sD$2f!%;7,[O1!u%$!#7J%Xp+05YO2!%M<+!%M98+05Y!#A50XfMp!%zL%50p!%4H&Hp+05Ip+05JO!#Sc~!#Sc~!#ScH!#AUG3!#AU0S<x!#AX34O4S<ye!#AX,:Q:N!$+6&Rp+05!#<<$O2S<z!zy%!#SA/!t+%!#SA~!#SAg!#:q%!#KE2!#9t$Bf1Q;dO4S<{!#98`P!#9,,Q!#90&!26z%2S<|!#92,}!#4V+}!#4JN!#3J/0Q1Rf1f2O2S<!,/j$!#3]&3!#J^2!}x/!#DJ%p+0!,9K&5YO1fK!$p%~!$p%d!s+$OQ;3Q<!$A[$S=0Q;7!s4%!z>~!z>d!%o2@!#B@,a!$V>0^O2S=1Q8=!$V<'!#BH6F!#SHY8VQ8TO7S=2!#=NY8YQ8WO7S=3!sg[]Q8ZO7S=4!sgC<!%i?~Q!#vsHQ!~:$!%3@'=5!$W\hR!tLIR!#Vf2=6!#@hb!#@Z5!%ef@29f4O2S=7f5O2S=8Q1GQ=7f7O2S=9!s3&9O2S=:Q2<f3!#>#$!$N\+!sc%;O2S=<!sx+!$M4$6O2S=!,68%==!#@2J!%egO!%ea-!#?K;!#5i$p!&<k&np+05>p+05Fp+05GO=!vv$!$Dd~!$Ddd3O6Q2<!$sx%:1O2S=>!s4'!wd$?!#Xw5:O4!#>B-=Q:M!#Xt/!&%B%Q7ufS!#>[%7u!y0$g!s2%!#jc~!#jc~!#jcM!$L>&8bO3S=@Q;iQ=@!#jqG!vG,1Qf0!%rl$=AQ=A!#jz&f0!'N@+1S=!#F9~!#F9hOQ;3Q7u!#jr'!s1$!#jk/7uO2S=CQ2<!sN'S=!%XX%!s<,HO2S=E!#jV$=CQ=D!s+$EQ;L!s/$C!#Z<%=C!#jVD!z[$!${,&u!#jA~!#jA~!#jA~!#jA3!{7'!%A%%cO2S=F!%z,%!$DN'=GO7S=H!#;1e!|;-!sS?=@!$au3!$DKM!%8W$cO!2P|$S=IO2S=JQ!#}80!}7%K!#9f%K!#k48!}G'p!&H_$S=L!tC$!#}D~!#}D~!#}DCs!#P_E<!#k6A=!#9=0?Q:L!$V85;O2S=MQ1dQ3bQ3bf}!#9H%3b!#6#+3b!#9H~!#9H~!#9HU!$qf%aO2S=NO3S=OQ;iQ=O!#9SV!sl%PQ=P!#9S&Q!#9F~!#9Fn3b!#9F'!s1$!#9F/3bO2S=QQ2<!sN'S=!'NH%!s<,HO2S=S!#9F%QQ=R!s+$SQ;L!s/$Q!#9F&Q!#9FD!zY$!#9F%3b!#9F~!#9F~!#9FW!#8<hO!#8<HO!#8<U!#7w3!{[%T!#7w%T!#7w5Q!#7e~!#7e~!#7eJ;!#7eE>!#7eA?O4eS=U!#7h,AQ:K!#7h/!&L$%Q1ffR!#a\&f!#41,f!#7]~!#7]m<6Q<7!#5p~!#5po1f!$e?+f!#5p21fO2S=VQ2<!sN'S=!,si%!s<,HO2S=X!#5p%VQ=W!s+$XQ;L!s/$V!#5p&V!$eJEfQ1f!$eJ&f!#5p~!#5p~!#5pb!$c;H=JQ!$bU0!#46~!#46~!#46J1!#nVF@!#46AA!#Du0CQ:J!#Du57O2S=YQ1dQ22Q22p+01F!$C5&2!#4A+22!%L5322O2Q;3Q22!$=k+!{,%8Q1|!%H`%!$`+&1|!%KJ/!sF&S=Z!sj%!s6+[O!%KJ'Q;=!sn,!$IU,=!%Jo%=[!%-$/Q;?!sU,!%K&,!sU%:Q=[!%K&/Q;A!sU,!%JV&=Z!%J},Q;B!sH6[Q1|!sH+=Z!s:'CQ5XQ;FQ;JQ!%D,g!}#-!%0~6!%@$+!%>WD!%<;ZQ!%;CP;kQ:nO3S=\Q;iQ!%:g6!%4%xuQ!%3U01!yi$!%3D+!%1fTQ!%1:~!&H<%z!s+${!s+$!t<%}!s+$~p!%0pQ;}!}z$!#34CB!#34ACO4eS=]!#37,EQ:I!#375OO2S=^Q1dQ3VQ3Vfp!#Q-&!xz$!#Q-%V!#Q-~!#Q-~!#Q-\UO2S=_O3S=`Q;iQ=`!#Q-W!sl$aQ=a!#c[+!$`9~!$`9r3V!#Q3+V!$`9,6Q2<!sC'S=b!#o8%!s<+HO2S=c!#B6$86Q=b!s+$cQ;LQ86Q86!$`9&6!#Q$EVQ3V!#Q$&VO!$`9~!$`9~!$`9~!$`9?!zv-!#Q$?`!#Q$U!$`34!{U$!%{_%=d!#Q$6!$`,~!$`,~!$`,JO!#7bED!#7bAE!#Cp0!&56'!#7d4:FO2S=eQ1dQ3\Q3\fn!#7d&\!#48+!,#k$!#7d~!#7di<HQ<I!#`#~!#`#p\!#5r+\!#`#3\O2S=fQ2<!sN'S=!0Hl%!s<,HO2S=h!#Q5%fQ=g!s+$hQ;L!s/$f!#Q5&f!#5}E\Q3\!#5}&\!#Q5~!#Q5~!#Q5cM!#Q5JP!#Q5~!#Q5~!#Q5V:F!#4CEG!#4CAHO4eg02oUS=i!#4H$O2O6O6S=jO6!s$?g0306S=k!st/!&Ci%lQ:XO3O4S=leQ=lg031=S=m!sB$!tL'@Q:wO3S=!&Ia&:H!s/'!&DX&!&E3'!&Ea'!&F7'!&Fj'!&GM'!&HB'!&Hm+!&Ih'!&J3'!&J['!&J~'!&K8'v!sA4l!#7E&!%|80!%hC%=o!s73pf0O4Q!v-+@Q:wQ=pO4S=qeQ=qg032KS=r!wk$=!&UH%C!34w&jQ1kO3O2S=sQ!0Z-&!sO8q!sO+tQ1xO3S=u!sR53OO2S=v!3<D$=w!sG6HO2S=xQ1mp!$jD%3S=yQ5sO2S=zO2S={!&W]$4Q=rQ=uQ={p+053!s4$wQ=zp+052!s4$yQ5sp+051Q1k!'&`$!'90%!t?$=sQ1mQ!&%0'C!&%0b>Q!&%;2!$Bq%@!&%0H=|Q9pO2!&[v&!ts&t!ts&=|Q9t!sD4v!sD,:B!sD4x!sD-7!sD&5sO!&Z<%S=}eQ=}eg032fQ=|!wE&<!-6r$g033nS=~O2S>0!&`%%=~Q1jQ9pO!{7$!s=0qQ9t!s=6zQ:B!s=527Q:7O4Q3@Q>0!%p<,>1O3S>2eS>3Q>!x1$1GQ2EQ2<p!+>7&2!s%~!s%\!'-kHS>4!sKE!s$AS>5O1S>6O2S>7O2S>8!x\$GQ8kQ2<Q1WQ!sB%9O2S>:!sB&3}!v_$!z|&5ZO2S>;O2S>!&dC$GQ2^!sc$!{7'!si%=O2S>>!sH'!$f2&?O2S>?!$UK%?Q1SQ>4O1S>@O2S>AO2S>B!sY3>O2S>C!sY&>Q!sQ%DO2S>E!sQ/!|:&AO1O2S>FQ!&d9/!s[%GO2S>H!~h%>IO2S>JO2S>KO2S>LO2S>MO2S>NQ=rQ2EQ>7!#EO~!#EOc:\Q!&PG1AO!&PG~!&PGi!$N]~!$N]e!#CUX!$LE:tQ<:O7S>O!#cKIPQ!&Q-'!|S%!$K''>Q!&xYT<!}9$R!$Ub$!sv%S!#b`3Wf0!&FR+!yY~!yYnO4S>TQ=rQ>:Q>MQ=rQ8kQ>9f8!yr~!yr~!yrC!'#<JeQ6YQ!yH+!yEP8{Q2<Q8|!y<$!y99!&~U+E!y:~!y:pU!y:$<Q>LQ=rQ3}Q>;!#7x~!#7xk40!+aK'+04e!#7|~!#7|~!#7|~!#7|~!#7|E!#7lB!&Z@'3~O2S>V!#c$'!#8VOX!~%W!'1{+3~O2!$g0&5Z!~6:3}!z&~!z&yO4S>W!~9$>Q>KQ=rQ2^Q>=!#C3~!#C3le!$Jl/m!~:~!~:~!~:~!~:~!~:J=G!}]-!#BUV=IO2Q!#BH:^!xn~!xnzO4S>X!|~$BQ>J!s/$?Q>A!y,~!y,g!%4>M=1!%45$>Y!$pi1S>Z!%467!s+0C!%3a-!%3m/>[!sA0!sj7<f!'`a/!sp1!%4P02Q8EO4S>\O4O4!{EZ!#9l?!'`J+!$zC$>]Q!&G3'19O2S>^!#w=&8W!%1Z[8VQ8Z!sd]YQ8^!sd]]Q!%3d~MQ<!&D%H!%6H$!$sH'!t`-:Z!$r&f!%3d<!|#B!#YB$!xq&f4!&@U$Q!%32$!&'C%8hf:!s0+<O2Q=<Q8h!$4M1!$qXS!%2X<!$qd-48!$qg,!3D<'!%2>3p+05Zp!+<v&mp!'zV&Ap+05JO?!ve$!#6q~!#6qcp+04nO4S>_Q=rQ>EQ>I!s/$CQ>D!#@v~!#@vl<!wP,!#k3$!s2$J!#;6~!#;6jS>`!#:z~!#:z~!#:z4;ZQ>Y!%+b<!%FgD!%Eq~!%EqN!%ED[<o!#8C0!#_hL@!'nP+>a!%D-d!#7@_<qQ<sQ<tQ<uQ!%C'$<rf!%A5$f6!ty$!#7%C!#7/e!#jq&\!%B[%S>b!%&&EZ!s\,!~h$fN!#7>5Ip+05KO@!vh$!#G6~!#G6eQ=rQ>HQ5s!s/$FQ>G!#7;~!#7;k>b!wO1K!#mF~!#mF~!#mF~!#mF~!#mFF!%gq->a!#lcUZ!#[:&!~s0!#Q;/!#v,,!24q$!y,~!y,zO4Q1kO4S>c!$&v&!$&z'!#x^%g0356S>d!$&|%D!$&|b?!$'/3!#yV,!$&|E>eQ9fO2S>!/=3%>fQ>6O!+]k&!#zc&>dQ>eQ9oO2S>g!sO&g!sO>{O2S>h!sO&!#}3$!sO9|O2S>i!sO&i!sx>}O2S>j!sO&j!#;L$!sO8~O2S>k!sO&k!sO=:0O2S>l!sO&l!sO'!$+v+!$+|%>meQ>meg036:Q>e!$+w%5^Q1CO2S>nQ3?!&{6%9!vY$4S>oQ3<Q!s@0o!s@&p!s@4{Q5ZO4S>q!s@4|!sZ&r!s@4}Q>@O4S>s!s@4~!s@&t!s@3:0!s@&uQ3@Q>nO1S>v!y-1S>wO2S>xeQ>xQ1kQ5seQ5seg037C!zl&E!zlc@!zw4!zl&B!zlHQ>vO2S>yeS>zQ>yQ=rg038LS>{!$7h%D!tw&F!twcA!u&4!tw&C!|eJ|Q3?g039TS>}Q3kg03:ZS>~Q!'a%%!4O0$!4eB$?0O3S?1Q3sO4S?2O4S?3Q1GQ!uL-!su$Q!sp$Q>~Q9pQ5[Q7=O3S?4!s^&5O4S?6!s^BsQ1wQ!t>%7!s^&8O4S?9!s^BgQ3ZQ7sO3S?:!s^&;O4S?<!tvD3ZQ3aO3S?=Q6]O4S?>O4S??!uVG46O3S?@!s^&AO4S?B!s^D46Q3ZO3S?C!s^&DO4S?E!$0+$?FO2S?GO2S?HO2S?IO2S?JO2Q=r!#9u&!'Gk'Q21Q?0!'yJ%!#>,~!#>,i1!%[D;!#`>2!%[Z&2!'%r1!s4+!#>fCG!#\xZ=!+9o&!#MLB!srF!&%2/!4ln&O3S?K!t23:ZO8S?L!&~7D!#A79;pQ:i!sv-;s!#N,O!$jz,<@!+IN'f2O2S?M!#AA$S?N!s/%Q1GQ?Mf!'{j%!$Zk$!&io%2!#MI?W!$62'Q21fI!#4Y$!'L~$!#Ah~!#Ahcg03;`S?OQ1|!#Gz~!#Gz~!#Gz?!$5{J:o!{:$!+/HW>RQ2:!&a?&!#H&8!$5a'CO3S?P!sq$!#Gp~!#Gpd2!#G^$!{l'Q:vQ>|Q9kO2S?Q!'$-&!#7P$?Q!#7P+O2eg03=6S?RQ>|Q?1O2eQ3kp-0Q6d!#8x%?2O3g03>;S?S!#9A-6`!sG-S?TO4Q!sl&TO2!+'0,101eQ?3eS?UQ=rQ?6Q?J!#99+!$aE$5[O2S?VO2S?WQ!+1''7=!tu&S?X!#TK~!#TKc!#PNXf!#]eI!'0M-eQ6ZO3S?Y!#]k&?!'n^CS?[Q1C!w5'Rf0!+4{$?\O2S?]!wM,8!%%1%?^O2S?!'nb/S?`f0!++%$UO2S?!{H%!#g#~!#g#d?b!$>H~!$>H~!$>Hh!yF+WQ1C!|Y$!%Tz%z!$>[Z:!y<&!}M+!#6;8!$>c+GO3S?!x^%!yB~!yBgd!#6=8pO2S?e!{}&fO2S?g!#6C&e!#4L-hO2e!#5S&4!#6A65O3Q!#6<:5O3S?i!#6<+i!#6<56eQ=rQ?9Q?I!#69+7c!#7z'7b!#HL~!#HLo!#j<5!#HX>!s+/;d!&7t/!s21!sU0E!#H}-S?j!sR/!#I4~!#I4-;m!#H$2!#G{]!#8pF!$'k$p!#oW+?k!&54:6O6S?l!$%|~!$,>'S?mQ!+c^];p!$-#0!#Jl$!#qw[!%u7E<OQ!#J~'=8Q=9Q=:!#J}+4!#J}8!#qTH!%t1PQ7bf;p+04op+053!#Ef$!#6G$!#l\~!#l\d?OQ6l!#Kf~!#Kf~!#Kfg<0!#KfcN!#<Q9Q!#KV~!#KV~>|Q9sO2S?n!#KV1n!#KV/!#;M&7!#<668!#<6=8O3S?o!#<6+o!#<659eS?pQ=rQ?<Q?HQ=rQ83!tU%!}#%s!#]X~!#]Xp!z{U!+:4,<L!zQP:^Q<O!#Ct8J!#S1,!sf$!#z#~!#z#~!#z#~!#z#~!#4CL!%Co17!}C$q!#J4^!#4Y$1Qf1!|I,!#4`~!#4`~!#4^7gO2S?r!&GE$!#4^'r!uc,!#4^,:!#4^6;!#4^=;O3S?s!#4^+s!#4^5<eS?tQ=rQ??Q?GQ!$zj%!#It$lO2S?uQ!#X|'3aO2S?v!tf&!sO&!#mg$2S?wQ!0?T%3??S?x!ta+1mQ7lO1S?y!%05$6]O3S?z!#5Y~!#5Y~!#5YA!#Yj,!#SfD!#HY]!#T'&;lO3S?{!#G1'|!#TcI=NO3S?}!}P17!#FtI!}T'?]!+:S&f1!+l<&?~!{M01Rf2!#[U$@!'X9%@1!{O+@!%y5$!%FK2!#UI;fU!#UK$4S@!&mc~!&mchO!|d$wQ?z!#b8~!#b8c!{I3!#Qn%!{N+!ye@;lQ8MQ=N!#Q>&!yQ:Q?w!'D[~!'D[jg03@?S@3!#4i'7lQ1d!#g>~!#g>~!#g>G?|!#f[C@4!~I&!#fF-!~$%5O2S@6!#fF/@7Q!#f;~!#f;k@8!#f;~!#f;~!#f;m?{!#l[$@9!#8V/S@:!#8UHS@;!#f<2@!'u'$S@<!#c@$@=!#7w4S@>Q!#f4~!#f4jQ5Xg03ANS@?!+jI'!0lA$!4y4+!uc%@Q5]!$7@%@?Q2hQ2:g03Ah!s],!sU'!%zd$!$d+'@A!+53,!#8v~!#8v~!#8vD!$fc$!+/d+!#8v:@@!#8v~!#8vjS@BO4S@CQ!0Xq'7lQ!0X\,1QQ7lQ;4O2S@DO2O2p+03Xf1g03BJS@E!s[-eQ1<f!xw$FO2S@GQ2<Q@FQ@DO2S@!/:z%!s<+!s~%!z0%IO2O2S@JQ;KQ@GQ@H!sM3!+<E-[O1S@KO2S@LO2Q;MQ@GO1!%XD@@FQ@F!zm&!tj%MQ@DQ@L!+?481QQ!+=i8!s1/Q!sS&!+?441Q!+?48S@NQ7l!ul$!sZ$7lO2S@OQ;4Q@KQ;ROBO<O6f0O4Q@J!#nU~!#nUx!s%%!$_248>!$_23S@P!#n|7>[f2Q<gO4!&m%&@Q!$qlv?{Q8MQ<|!}w+!#bz?|Q6YQ@9!#Ju'!#k`Y?k!$ra^?m!$ra^;p!$raH!+4#aR!vu0S@R!vxG!#O'%RQ8QO3S@S!#N}/O8O8S@T!$aus!$r-DQQ?\!#DG%Uf!%22%2Q1QQ@U!#4c%VO2O2!$b@+!+2x'==f7!sV%7Q1QQ==f6!$Nl$!#oj:S@W!#osE!$bI;!#p#D!#7?$MO2!,Kt'fKp+052p!,fI&F!,Kq&S@X!vw$!#:Q~!#:Qci333Hx0pB213!%bi&!0kV%O8!$Wz2!x9$e!x9&YO2S@Z!xO'e!#T_-Q1GQ!#[=&Q!#[80@YO1g03C1S@[Q1RQ3a!&~@%!#[G%!#]o%!#]O/?=O4!#]w4>!#]w=>O3S@\!#]w'@\!#]w5?!$$g$BQ?F!#]t%!$7g-46O2S@]!#]i0!$Kr$2S@^!uR8?VO1S@_!#]d,@`!#]d~!#]d~!#]d~!#]d%?Z!$2fO!w@%aO3S@b!#]4c!#\{1@0!&:f%!#\n+!t=%c!#\qAQ!#\^~!#\^n@^Q@`!#Jf~!#Jf~!#JfD6ZQ8MQ@a!#JfC^!#Jf~!#JfjQ!#\Y,?VQ1dQ!$>Q~!$>Q~!$>Qo?Y!#W<%d!#W<1e!#W<Jf!#W<2?^!#?h%g!#W<%h!#W<6i!#W<~!#W<l!#Q/-?V!#Q/1?V!#Q/%j!#Q/,Q!#Q&'?V!#O4%k!#Px&jO2S@l!#Px%k!#PQ+?V!vQ&m!#Px$nQ;KQ@kQ@l!sM3!#Ph$o!#Ph%k!#PhH@MQ@jQ@o!#P]_@NQ?V!tx$!yO%VO2S@p!#P+7n!#P+~!#P+~!#O^,!#OAyY!#OATd!#OA4!#K9~!#K9@!ze%q!#K90q!s=&rO2O2Q!#JM`Q!#IX~!#IXjp!#IQB!$J8-!#A+$s!#Fu,!#Fj:fO1Q!#I9$46!#As$!#I9?@!#I96A!#I9=AO3S@t!#I9+t!#I95B!#I9$E!%/1%!#CX'@]!#CP$7l!#I60!$mJ$2S@u!#Kb8]O1S@v!#I6-w!$#t~!$#t~!$#t~!$#tL@!,Dg&S@x!#\6F!#IJk@!$Po%@1!#I7~!#I7~!#I73uQ@w!#I7~!#I7~!#I7D@aQ8MQ;l!#I7Cu!#I7~!#I7v@]!#~j~!#~j~!#~jJ@x!#~jDyQ!#~j4!#9c$zO2S@{!#~j0|!#~j~!#~jk!#NQ~!#NQ~!#NQm@b!#NQ%!$8?0S@~!#NQIA0!#~g3z!#C$$A!#7a$SA!$Bv5SA3!#NQ~!#NQx@]!#NQ1@]!#NQ$A4!#NQ7@]!#NQ$A5!#Ml%A!sS$!%]i%!s<+!so%!vQ%7O2O2SA8Q;KQA5QA6!sM3@KO2SA9!#NQ$A5!#NQKA4QA9!#NQb@]!tx$!yO%]O2SA:!#NQ6A8!#NQ~!#NQ~!#NQ~!#;l$b!#NQT}!#NQ~!#NQR46O2SA;!#NQ/A;!z|&<!#NQ~!#NQ~!#NQs!#FC%s!#FC%Y!#NN-!#L&9s!#NN'3Z!w,$!#NN@C!#NN6D!#NN=DO3SA=!#NN'A=!#NN5Ee!&P7,!s$%g03CQSA>!s{/!%G@$!s~$O2SA?Q?2Q3<QA?Q?5!s/'8!s/';!s/'>!s/'A!s/'DQ3@QA?O1SA@!%BB0SAAO4SABeQABQ9AQ3=Q3=Q=~Q1CO2SA!1^O%ADQADQ3=Q!s7$p-0f0!sM+p-0f1g03DZSAE!-2o%3?Q1!%IH$!+X|&!%Ds$L!%DsbG!s1,F!%Ds/I!%DsGf1O!'|,$1f!,I;$341si351kn200112w000121134135i361a!s?%36!s?&2w12y!~:$6SAFQ3?!v1%Q3?!v+%!%Ed$O4!+|A+SA!u'$AD!sS7pQ7`O4Q1dO4SAH!sN=s!s{4I!s{@9!s{+J!sN=gQ1Z!sN+K!sv@q!sN+L!sv?3!sv,M!sv?!sN-N!tF@s!sN+O!sN@;!sN+P!sN?!uf-Q!sN&!tOA5[!sW+R!sN?46!sN+S!tw@7!sN+T!sN@O!sN+U!sN?:F!sN+V!~B$DO1SAWO3SAXO3SAYO3SAZO3SA[O3SA\O3SA]O3SA^O3SA_O3SA`O3SAaO3SAbO3SAcO3SAdO3SAeO3SAfO3SAgg03E_SAh!~=&1QQ6!,9;%AiQ1QQ1RQ6<Q65O!1xX-AjQ22!$B]'2!$Bh'O1SAkp,4FRsd!#@r%AkO2SAl!$B\~!$B\~!$B\J>]!#TcB!$FU,!vg+!$Bn~!$BnkAmQ;!4$R$20O2SAn!,`6+20!,`6$AoO1SAp!s<%!&_M$QQ2MQ20!yP%;3!sf-q!';a+SArQ;=!sB-sQ5x!#>:+Aq!#JH$Aq!sE$!#]W&SAtQ;?!s\-uQ2<!tZ&2SA!6V<$!s7$!sg%:!sg$!';z,SAwQ;A!sg-xQAo!uI&65!'<%,SAyQ;B!sO-z!sO,Aqp,1S!sP,{!|G$CQAqQ1C!'>z%20O2Q!v6'!'>z+20Q21!'>o'!t$%|!'>o3!sc$!v,0|!v,&|!v,0!'>o%!t:%!us/|!us&|!'>o6!sU%!uC'21!'>o4!sH1A|!'>o-21!s:'!ua$!20a&A}!ud,6:!xs-<!ud%!sN+~!xr-B!ug$!sA'B1!uj1!273%A~!xq1B2Q;?!s[,3!up1!-N#%A~!xe1B4Q;A!s[,5!xd-<!xd/B6Q;B!sN,7!u|-~Q6:!sN,8Q6<!s=&1C!#59&!#5#E!#4UE!#Jh<!$FR4[!++a2=1!s8'_!s+$`Q8<O3!,\&'!$F~'!+Hb:!,^K3!sn+;a!sn7!$Gn&O3SB9!$Gp7!s+6AQ1Cf7O2f7!%7o,!s218E!,\o,!%Z3&7!s65C!#H6$!&<M'!sA'3!saD<f!#Hs&SB:!#QdCG!#lrW6YQ!%Y]'SB!'53C8!$7yB!#W#$:O2SB<!t'0O7O8SB=!#o<C!s=9!,\]V?KQ!,\X1B>!#^yI!+:v$`!uH,3JO2SB?Q:bO3Q>]O3!,\U'Q!,\P$?KQ<|O3QB<!-+^,SB@!ufZB!'9]f!wS&tO2SBA!#W8GBA!wz6B!u:[>!#c/NB?Q:n!vv88QO3QBAO3SBC!vy+!vv~!vvJ6zO2SBD!vv'8^!te_!vIJB?!v>7PO3QBD!-3n-!uZ_;rQ!$y]+Q!,^Q$BE!yUH!x8&E!|0%!sl+;r!su'!|f$<|!u%%>]O3!u',7O8O8SBF!&4rfi374__x7!s4$7!#^K/!#:X=5xQ1Gf8!$QC$!#=g0GQAoQ!,_A'BH!#Ak&RQ;y!#GX+!#?:'f4!,^@$!#<{+I!#>w-f8!#_C$8!t42JQ!t$,Qf7!'Sl$!sz+5O2f9O2SBK!#@x'!sz/!sA$Lf=!#B%'!sr'f9!sj,6O2f:!#CS,!#a0&f6!#Mm$BM!tH&!s3$N!$GU'BN!u\1!sN$Q1Rf8!&HO$!sB'O!$Tj3SBO!s5/!s+2!#avG37!#a|-f0Q2<fL!#D0$2?f>fEfLp,1Sf?fFfMfCfDfJfKfQfRO?SB!%2=%i38!2Ad$!-xC$38i39!s7&5!s7$9i3:!s7&6!s7$:i3;!s7&7!s7$;i3!2Ez%!-x?$3<i3!2Ez%!-x>$3=i3!2Ez%!'W#$3>i3!2Ez%!-x<$3?i3!2Ez%!-x;$3@i3!2Ez%!-x:$3Ai3!2Ez%!-x9$3Bi3!2Ez%!-x8$3C!uH$Oi3D2r!s|%Di3E2q!s2%Ei3F3H!-{3$3Fi3G3H!-{R$3Gi3H3H!-{q$3Hi3I3H!-|8$3Ii3J2H!u:%Ji3K2r!s>%Ki3L2q!s2%Li3M2H!uo%Mi3N2H!v4%Ni3O2H!vQ%Oi3P2H!tt%Pi3Q2H!u9%Q!u$$!'Z2H:Q!#`\CG!#`\bBQ!%~\2!#`\%D!%~QHBQ!-6@8O2SBReQ!s&&SBSQ9AQADQAFQAHQAfQ!#Wp'!380$!-4K%;4p,3FR!'ng&;!sn$TQ@B!$#z~!$#zf1!%Xm;B!%Wm-SBU!#F;C!$d{f!$VM17`O2SBVO3SBW!#:\NW!#{w$BXQ8MQ!$e9/!#:1F!v6&2:Q8if1O2SBY!#6d%<~Q!%c&%!tg$Z!#6[+ZQ5[!#6V$<~f2O2SB[!#6E/!#5|'f0!//i+!$bb$3SB!#Z3$!#ZE~!#ZEc!~4ABQ!%cT$B]!,n{-O2SB^eQ!s&&SB_!|[-IQAe!|[,AiQAjQ7c!#a&'!#`u+AlQAmQAnQArQAsQAtQAuQAwQAxQAyQAzQ!#Xh4!/I`%!#V&,l!#V&+7b!#V&%!/J,%B`!#Xh0!sc'!#U|-B`!#U|$B`!#>,/Q!-<h$2!#Xh2!sU%:!sU$!#Xh1!sU+!#UH&7b!#Xh1!sH4B`!-<S-7b!s:&1CQA}QB0QB1QB2QB3QB4QB5QB6QB7Q!#V9~!#V9>!#TM,!#RND!#PYD!#N;D!#LI~!#LI0;l!#LI$!#L06!#Frh!#FjPBGQBIQ!#EH33ZO2Q!#E7,!#CCrQB!%N,,!2_#$!2^t$3:!s+$!s>%<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$!#AB%!s2$D!s+$E!s+$F!s+$G!s+$!,|>$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$!sn%!tp$!#@BlBQ!,ta8O2SBaeQ!s&&SBb!#56,JQAd!#>k3!,t0$!#>k'!#>`~!#>`~!#>K~!#>K=9O2O3SBc!#>HNcQ6Z!#Q~$!#>EZ!#>;59O2SBd!#>;+d!#>;$!#>1:Q!#=v~!#=v~!#=v%B]!,kY-O2SBeeQ!s&&SBf!{[-KQAc!{[+!#o=$HQ!,k-$!{[&s!{[~!{[n!$Bq>!{69:!-=bG:o!zN+!-+bR:r!z,&:!$^\$!-+V~!-+V~!#6hCgO2SBg!+7B-O2SBheQ!s&&SBi!z1-LQAb!#NS4r!#6f~!#6f~!#6f~!#6fJqO2SBjO3SBk!#6iNk!#N3%l!#6lq!t]$m!#6l+m!#6l~!#6l~!#6lLq!{a0neQ!s&&SBo!{a-MQAa!#6l3!,[g$!#6l~!#6l~!#6lJ<!#I'G<0!#6l[<!%w^%Q<2!#6l~!#6l~!#6lABg!,6U-O2SBpeQ!s&&SBq!y~-NQA`!#6a4l!#6a~!#6a~!#6a~!#6a:!%kj'!sSA!%Z%$!#6:f@!-Nb%@<!#6#~!#6#~!#6#F!{#2reQ!s&&SBs!{#-OQA_!{#5t!#>b~!#>b~!#>b~!#>bC?qO3SBt!#>WNt!#>W%u!#>WqsO2SBv!#>W+v!#>W~!#>W~!#>WLs!{V0weQ!s&'!{S,PQA^!{S4!+to$!#G7~!#G7~!#G7~!#G7F;!#Vw$x!{[Ox!#Vwv;O2SBy!{X,y!{X~!{X~!{XO;!{X0zeQ!s&&SB{!{[-QQA]!{[4!+lm$!{[~!{[~!{[~!{[C:nO3SB|!{SO|!#80%}!{Vq1ZO2SB~!{V,~!{V~!{V~!{VN!#XD0C0eQ!s&'!#H^/\Q!#@o/RQA[!{e4!%Js$!#Hp~!#Hp~!#Hp~!#Hp7Y!#HpHd!{Ik?^!#Hp%g!{6~!{6~!{6I!%>s$!{6+1eQ!s&'!z|,SQAZ!z|4!%0`$!z|~!z|~!z|~!z|:!%<r'!z|B!#7Gk@z!$Wi%1!z|~!z|~!z|I!$wI$!z|+2eQ!s&'!z|,TQAY!#H>4Y!#H>~!#H>~!#H>~!#H>J7O2O3SC3!#?iMC3!#H>v7O2SC4!#?f'C4!#H>~!#H>~!#H>L7!{X05eQ!s&&SC6!{[-UQAX!{[5^!{[~!{[~!{[~!{[NO!{[%7!{[O7!{[wOO2SC8!{[,8!{[~!{[~!{[OO!{[09eQ!s&'!{X,VQAW!{X5e!{X~!{X~!{X~!{XM:F!{X%:!{XO:!{Xv:FO2SC!0Re+C;!{X~!{X~!{XN!+hH,O2SC<eQ!s&'=i!{X%!+gk%C=!+gkCFjSC>!t8&B!%-Z'GQAgO3SC?O3SC@eQC@Q5`Q6N!%+V$CAQC?O2Q1gQCAg03H0SCBQ1Pg03I7Q>vQ3@!%7L%=~!tx$3<Q=~!01f&!%'P$C!{/$=!7[V$!$U>%!0Bz1!0C'1!s/$96!+\#:!sk&9:!st42!st-!0C%&!0Bo$!sj:1!0DS4!s/197!sd7!sf6!u3/!tR-34O1SCD!siK!so:33!sg7!sk-36!v3'4!s}=!s%$!0Eo4!v%=!tY82O!tY:!v3B!s/'C!yn$E!sdU1Q!s\H1!tE9!s2%72O1SCF!sm5!ss=!0lW4!0J,07o!st;!szI1!s>3!06k$!suX!s{/!s%$!ua=!$^}:!s$5Q3@g03J:O1O5SCGQ1\!s%c:0O1SCH!ti=!s$3SCIQ6]Q3<Q3k!s/63sQ3@Q3k!uB'SCJ!vE$?Q=~O1Q:xQ=~!/ne,CK!sD6uO2SCL!s?/!sM8jO2SCM!sMDrO2SCN!s?5:!tN$O!s?63O2SCP!s?6<!%&?$!s<2>O2SCQ!s?6@!sU8BO2SCR!s?6D!sU8G!%&k$!s<&!%&p%CS!y8;SCTg03K?SCUQ36Q>1Q>wQ2iQ!$fw^C!s1,!$g&%!$fw%E!zx<2SCVQAAO5O7Q!#:n$WdQCWg03LKSCXp,2fxQ1PQCGQCIQCJQCT!tz&A!'~u$!t|]D!u/4!t|&F!t|;SCYQ9F!$hv$Q!4Vo&5GQ38g03MVSCZQ9hQ94O1SC[Q!#<E+]O!#<S&CC!s='p!sF-_O1SC\!s7-`O1SC]!s7-aO1SC^!s7-bO1SC_!s7-cO1SC`!s7-dO1SCa!s7,9OO1SCb!s7'MQ9LQ:<!4F0$9tO2SCc!sB'!0L&%!s4%:1!sY,:6Q1!{/%Q9hQ1~!}Q%d!sz1@!sz/e!tO-UO1SCf!s7-VO1SCg!s7-WO1SCh!s7't!tP'D!sI-Z!tg+9NQ9[!tu,B!s=-!w7,:G!s='j!s8'>!s/'8!sX-b!s}0c!s40d!s40e!y4%!#AR$!s$7SCi!s?9!s$7SCjQ3<g03N_SCkg03OeSCl!'j~%1dQCe!+z\$CkQ!s=%5[!s=$d!s=2!0M@$Cc!+zs$C!#6U,mQCHQ!'tS$!'v-'!'uu'!'ud'!'uS'!'uB'!'u1'>uQ!'u:11]!#:j%>5!#88$n!+|Q%!sJ/!$gS%!sB8^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=89O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9!xh99!xh99!xh99!xh99!xh99!xh99!xh:e!s=%!'}J2!s$cSC!}2%}Q?1!s/'4!s/'7!s/':!s/'=!s/'@!s/'CQ3@Q>}!~6,p!t%'!#O6%>}Q>}O2O1SCqQC!~?$3=QADQ=~O2SCrQ3?!s4%QAVQ:GO4SC!~I$!s@0UQ:DO4SCt!s@4TQ:BO4SCu!s@4QQ:@!vg%!s=0PQ:>O4SCv!s@4OQ:<!sW6NQ:3!s=6MQ:1!s=6LQ9r!s=6K!0]G+!sB4JQ9j!s=6I!sY>HQ9u!s=6G!sY/@QCr!#8Z4SCw!s709SCxQ=p!#Tz%5`Q3=g03PkSCyQ6N!,;R$2SCzQ3?Q!s9,Q!s[$O4SC{!#U$%zg03R4SC|!#AL+6]!#AO%!#CQ4CYO2SC}QAAO5SC~Q!,<d&8QC{O3dQ6^g03S5SD0Q16f0O1Q16f1O!5=l$gQ16f2O1f!4v9%!$wU$ef3!4Q#$ef!1UI%SD!6NB%!sI,2f1!sI%!%e-$!sc%6f3O1!sA$!%6v&D2QD!0m/$6f4O1!t$$!sB&g03SS!4K4%3f0n20!%jK&12!s-%0i3R2b2pB013Ri3S2b!$q[$!$qy$ySD3Q!uM4D2pB113R!s+$!$pg$ySD4f0Q1<Q37Q1mQ36O1SD5!,J6&6!w>%!uM$!sK%!uO$Q1<QD5O2O3d!,cZ$30SD6f6!9tW$f2Q;2QCAQC?!s+$!#Za&!%0/$J!%0/bEQ!#FC2!#F8%GO!%0/GD7f0O3i3T1l!vP$TSD8f1QCB!yj7~O7f0O6O!523,1Gg03T7SD9QD7g03U<SD:QCxO1SD!6aJ'3jQ!%pv$3lf0g03V@SD<g03WHQ>1g03XPO2SD=QD;O2O2Q3sO3SD>!w2$!9U\$f1O2SD?!,B6%L!z&'@!#ak,0!tY%YSSDA!%p/%HQD7QCxO4!0z%:J!#I,%HQ38O5SDB!0z+'0Q!,?T$!uJ$ZWSDC!uJ&DO2O1g03[YSDEQD!se%g03\`SDF!sJ&GO!1[@$O!/vt%!zC$!2m7/1GQD9!xq&K!xqcF!x|4!xq&H!xqJHQ!wq0!w@+!w7+!8%g%SDI!w72Q!w2+IQDH!w2@!8/1%5!8/1$SDJ!w25HQ!v}%QDEQD!-jT$Q!vk:Q!1#aWN!tR&L!tR&K!1#d,95!0}_%SDLO!0}b&!0}F$Mf!0}F]K!0}F$!0|y8J!0|yQI!xE%2SD!2iCW5KO1QD!2iCA5L!#V1%!%/5&!#l5$DM!sj,!sg%!0|y6J!tt$!+`5$I!0|yEP!~8%N!#89&!yp%O2!s$ASDO!xw&!1XU9!|p1M!|pcH!s1,G!|p0J!|pJP!|pC!4;1%SDQ!|p<KQDP!|p@!4@S%5!4@S$SDR!|p5P!|p/!s|'!|p3!vZ0N!vZcI!ve4!zJ-!vZGSQD;f1!vZ51h!#?[$QDNO3SDT!vW<LQDS!vW5!~[-1!v='S!v=/S!sb&!v=1!#4#XR!wa&P!wa&UQ!#3k3Q!#3k^O!#3k>N!#3kQM!uo$O2SD!53?W5OO1QD!53?A5P!#3k8V!sj,!#3k<N!tt$!#3k$M!#3kET!#3k$W!#3kRX!#3k?!|1+P!|1cK!s1,J!|10M!|1JYQD;f3!|186!|1$!u~%!4:%%SDZ!|:<O!uJ&Q!uJcL!uU4!uJ&N!uJJ[!#5B?!4@z%5!4@z$SD\!~'+4!~''[!~'/[!sS%!~'3!vN57!#3Y$WO3SD]!vE<P!vE&R!vEcM!vP4!|S-!vEG^!#505U!v'+5!v''^!v'/^!u9%!v'0!#5-XV!wM&T!wM&_!#5-4U!#5-^S!#5->R!#5-QQ!um$O2SD`!#5-WSO1QD`!#5-AT!#5-8`!sj,!#5-<!tt%!#5-$Q!#5-EXf!1?nSSDa!#5'?!{t29!#3D,V!#3D&b!{}<S!{}&U!{}cP!s1,O!{}0R!{}Jc!#3D?!2b0%5!2b0$SDd!|?+8!|?'c!|?/c!sS%!|?1!uo/T!uo&V!uocQ!uz4!z;-!uoGe!~n6_!uU+9!uU'e!uU/e!u9%!uU-!~lYZ!vu&X!vu&f!~l5Y!~l_W!~l?V!~lRU!uk$O2SD!7IgW5WO1QD!7IgA5X!~l9g!sj,!~l=V!tt$!~l%U!~lF\!~lWh!#@q@!{F'V!{F&X!{FcS!s1,R!{F0U!{FJi!~7@!2el%5!2el$SDj!{`+<Q!,uv-Y!u>cT!uI4!u>&V!u>Jk!}7/k!u&%!}70!}w/f!u=+=Q1m!$#<$Dlg03]cSDmQ!s%$!we%?yg03^eSDnQ!2qe+u!%^@$Do!%s3$DpO2SDqO3Q@_Q!sO+!-ia$!sO%!1J?%DsO2SDtO3Q@vQ!sx/1f!sO&u!sx&vO2SDw!u4+SDx!&]S+!u?>!wV+Z!wVcU!wa4!}]-!wVGyQC[!wV+y!vk%Cm!wV9!z/-!8>`%5!8>`$SDz!uW+>QDlQ!wc/YQ?yQ!w=+!vt'!vS,!}o%ef0O1QDxQD3Q!#h[&95QD!'Xk&94O!#hS095!#hS+l!#hS/!#=]&i!sM$4!:Rr&<!sj$dO3QDlO!/sQ$=QDlQ1=!u[;!4<=%5!4<=$SD{!u[+@f0!uZ0[!uZ'SD|!u]'SD}!u`'SD~!uc&i3U1bpB013Uf1Q95f0O6!tM;\!tM&Z!tM%E0!tM+?!v9$!tN-Z!w&Bg03_bSE1!#:{U`!tT&^!tT&2!#:{4_!#:{^]!#:{>\!#:{Q[!v'$O2SE3!#:{W]O1QE3!#:{A^!#:{7E3!sj,!#:{<\!tt$!#:{$[!#:{Eb!#:{UE4!#:{:f@QE1!xiM!8@3%5!8@3$SE!1hC+B!#g]+!xz2^!xz_\!xz?!8?uF1hfBQ3HO2!y%,Zp!/W<$SE6O1SE7!tl&!sU-LO2Q3M!s>5!:JQ/!sC3!:J3&!s>3TO2Q3W!s>5[O2Q3]!s>5`O2Q3!7Pj%!,=r/E6!zE61hfCQ3f!tg&!z,+1SE8!zO56!st,!zO7E3!v=$O5!t&0!:Gh/!zZ81hfD!#M5,!8AjUSE9!z`3QD~!zY,!zP=!2wI%5!2wI$SE:!zP+A!#5i2\!#79'E;!#79'E<!#79'E=!z}7]f0O3SE!-/Z$!{$PQE=!zd%!1m}GQE=O!-1n&!{L&!sg&!6=J%!3V\9QE!5E>1QE!5E<-!3N~+!s>$!s:$L!sR1!s:$!2Mf0QE=O4!zW0A!-<p$E?!|V,Yp+05XO2SE@O1SEAO3SEB!s[3LO2SEC!|\$SED!sD3OO2SEE!yu,SEF!sI3RO2SEG!->W$EH!sD3TO2SEI!|n$SEJ!sD3[O2SEK!|t$SEL!sD3`O2SEM!|z$SENQ!|}/[O1QE@O2SEOQ!}$$!y_0]!#<J:SEP!}O/B!}O$SEQ!}R,\!}R%RO3SES!}U3@!tL,O2SETQ!}X1QEPQE6!w@$!}Y/B!}Y$SEU!ve/V!}_;C!}_-!2|75SEW!}bC!}_'QE=Q=r!#FT0!#AF,!}4$~!|`7\!z4$SEXQ!|aRQE=QD~!{y%<SEYQ!|eGD~O8SEZQ!|h1!sm%Y!|hAD~!|h2D~!|h%SE[Q!|k2D~O3SE\Q!|n2!s=%!:i%$!|q2D~O4SE^!zT0@!|t&_!|t,Xp+05WO2SE`O1SEaO3SEb!s[3!|t$c!|t&d!sD3!|t$e!y5/f!sI3!|t$g!|t&h!sD3!|t$i!|t&j!sD3!|t$k!|t&l!sD3!|t$m!|t&nQ!|t/ZO1QE!sF$oQ!|t%E=O1SEp!}]0!|Q$q!|Q,[!|Q%rO3SEs!{M'SEtQ!|T&`!t+,O2SE!-K3$!|T/=QE@!#4i$5!t70!|T$v!vE/w!t,,x!|W3B!|W-!4Zn5SEyO2SEzO2SE{O2SE|O2SE}O2SE~O2SF0O2SF1O2SF2O2SF3O2SF4O2SF5O2SF6O2SF7O2SF8O2SF9O2f0Q=rQEXQF9g03`<SF:!|],<Q@]QDwQ!s:/;Q?VQDt!s:-!s?%7lQDqg03aJ!s>'O2SF!-0R~!-0Rd@4Q@7!+{7&lO2SF<pB!$o6~!$o6fQ;2Q5^Q1dQ5!:tG&7l!1C1'SF!/^F$pB012ySF>!wG~!wGf;Q@>!+yB0^O3SF!,k|~!,k|iQ2:Q@D!'<c$F@eQ2iQ1@QDqO2SFAg03bVSFBQ1dQDpO2SFCO6g03cfSFDQ1WQ1VQ3A!w~%QFAO1!%mo~!%mo~O!%mUBeQ!%f30!%mHB2:Q?\Q@UO2pB!%m8&2sp!09F~!09FkF!;'c$W!+5v$FFeQFFe!}e3F=Q8}!}V'!xe~!xe~!xeE!+FH%y!xeO@VQ!';<$1VO2SFG!xp~!xp{!~r'}O2SFHeQ!s&$AQFCO6O7O9!x\~!x\e?[Q?`Q!#;G~!#;G}?V!#;G,I!#;G/!+?v~!+?vcQ@fQ@iQ!#;6~!#;6oj!#;6%K!#;6'tO2SFLQ!#;1%sO2SFMO6Q!#;+-!wc$QFL!#;+~!#;+~!#;+KY!#;+Rq!#;+~!#;+{N!#;+%?VO2SFOeQFO!#;+4I!#;+~!#;+~!#;+Nd!#;+UrQ!#:y~!#:y~!~]$}O2SFPeQ!s&$LQFM!#:y~!#:yi@yQ@|!#:y~!#:y~@]!#:y,Q!#:y/R!w<~!w<eA0QA3!#:y~!#:yoA4!#:y%S!#:y'wO2SFT!#:y&vO2SFU!#:y1!wc$QFT!#:y~!#:y~!#:yJ@b!#:yQA;!#:y~!#:y{V!#:y%@]O2SFWeQFW!#:y4Q!#:y~!#:y~!#:yN}!#:yTA<!#:y~!#:y~!~]%}O2SFXeQ!s&$TQFU!#:y%=rQEYQF8g03e4SFY!#moB!#lY'!6\P,p,2HAQE<QD}p+05Z!#e/&!ss_;QD|!ss%!#eh%!ss]!#fF'!$-U$!#fK$p+05VQ!#W{$4vQ7lO2eSFZ!#Ww4!xX%!#Wy~!#Wy~!#WyPP!#WyP!0WP$!#Wm~!#Wm{!xD&!#Wh'SF[OCQ!#It$4vQ?V!x}$\!#Ip4!x}~!x}~!x}Sd!x}Vr!x}~!x}~2:Q@j!x},!#Il$SF]OCQ!#;x$4vQ@]!x}$^!#;t4!x}~!x}~!x}S}!x}UA<!x}~!x}~2:QA4!x},!#;p$SF_OCQ=rQEZQF7g03fJSF`!#:|\D}!#;i&!sk_|!#;a&`!#;a_[!#;W+UQFZQF[OAQF\QF]OAQF^QF_OA!ur$[QF6g03gdSFa!t@WQ1V!6t7%]!%Gz'5XQ5Y!s7-O2Q2!2^S$!'k+'Fb!,-w+!6s}&Q5_Q1]Q!1WW$1!,-~1@A!,-e~!,-e~!,-eF!'Y@$!'k/DFb!'ju~!'jujO4!xq'!x3&9O!xq%1!'m;,oO1SFcO2SFd!xy:!xp4Q9OQFc!$Qk%!sb%e!,4k~!,4k~!,4kI!-`<'!ue%f!y7Dd!y7~!y7nO@SFgg03i;SFhQ!6gs%]g03jBp!6gs>SFiQ6bO4SFj!s\'!y=&!s?+kO2SFlQ!#4}ea!#4x,a!#4s'3~O2SFm!#4nBaQ3~!%C'&!sX$n!#4o~!#4o~!#4oMV!z^Dm!#4o~!#4ota!#4j'3~!}:&o!xh:!x_$Fn!#4S%!#4H~!#4H~!#4HIVQ6YQ!#4=Eo!x]~!x]nSFpO@SFqQFhQ!#3`+a!#3[+rO2SFs!#3[fb!#3[,b!#3['5ZO2SFt!#3[BbQ5ZQ5a!#3P~!#3P~!#3PL!/Cc'!yq=t!#3P~!#3Ptb!#3P'5Z!#3P%u!x]:!xT&!#3P~!#3P~!#3PO6X!#3PIu!#3P~!#3PnvO@SFw!#3P0b!#3P+xO2SFy!#3Pc!#GC&a!#H91!#@7&!#G\&!#?b$z!#H1K!#:e&!#G~~!#G~~!#G~L!#@;Ez!#3i~!#3im!#:\${!z2$kQ!#:K$|!yylb!yy3b!yy1!#:Z$}!yyM!#:d~!#:d~!#:dM!#Ny%!#:dD}!yy~!yypvO@SF~!yy'xO2SG0!yyda!yt-a!yo+3~!yj%G1!#H9A!y`~!y`~!y`RV!y`IG1!y`~!y`tG2!y`$r!y`&3g03kUSG4!$m1+a!$sj'G5!$sj'G6p+05_!#e?%G4QG5!s7%!#dc$G4!s`$!s9%!#d/'ZQFE!#lS/:k!#xT$Q?vO2SG7!2b\%2:Q1[!$R$$G8!sH&!,Nk$6qO2SG9O2O2SG:!sR&7]!sR&;!sR&=^!$lE/!#mP~!#mP~CO1!2n7:!#yeE?!+gu&SG<!2n~nB|Q!'@ZR!&V2'8bO3SG=!sa&O7SG>!&W1X!&_]1\O2SG?O3SG@!tk0SGA!tnG!&`>'!s$%!#q8D!zv%!$V4'3aO2SGBO2SGC!{%-!$VP$ZO2SGDQ@U!&WA$!s[+!{1%E!{1%F!sZ0!uF%G!sZ$SGH!s]07OO2SGI!{G,!#ra~!#rav!vZ&D!~R&J!vO&!~G%@DQ!~<'K!s<$;!s<&!~1,!$W},QFN!#3U6I!t%&L!#3U/?VO2SGM!sH&!t4'N!#3J+!sG%O!sG&!#3J~!#3J~!#3Jjd!#3J1P!#3Ju!''4N!#3</Q!tDX!~{&!-nU'GR!tGG!~{[rQ!~p%S!zD,GDQ@!+[3%@rQ!~Z'T!sD'G!sD$SGU!sG'!~D~!~D~!~D/j!}A&V!~D'M!s=&!}6'W!s<$!$OI&!~D0!$OH&QFV!~D7Q!t%&X!~D0@]O2SGY!sH&!t4'Z!~D,!sG%[!sG&!~D~!~D~!~Dm}!~D2\!~Du!'-TO!~D0]!~D^!,Ef+G^!tGG!~DZA<!~D&_!~D0A!&nF%A<!~D+`!~D,A;O2SGa!sG'!~D~!~D~!~D-A4!}A&b!~D'Y!s=&!}6'c!s<$[!s<&!~D0!$Fk&i3V3A5!+Dn$Vi3W3A!+HN%Wi3X3A!+Hl%Xi3Y3A0!s@%Yi3Z3A0!s@%Zi3[3A0!+FT$[Q=rQE\QF5QFgQFlQFqQFsQFwQFyQF{QF|QF~QG0QG2QG3g03m6SGdQG6!#L>&dQG5!#L9&d!#Ls$!#L4'Y!#L45!#L%$!#KX$!#KM+e!#3c~!#3c~!#3cJ!#Jx<!#IO<!#HaI:!}FU!#HK$!#Gr$!#G\1:FO2SGe!|x~!|x~!|x&!#GQ$!#G>2e!|Z-!#G>%6!#G>5!#G3$!#Fm$!#Fb+!z_~!z_~!z_O!#F5;!#Dr<!#DEI!z_WS!s+$T!wK$!#Cl'!zT~!zT~!zT+V!s+$!#CN1!zT/!#CN%6!#CN5!#CC$!#B}$!#Br+!zT~!zT~!zTO!#BE;!#A&<!#@UI!zTW_!s+$`!wK$!#?|'!zT~!zT~!zT+b!s+$!#?^1!zT/!#?^%!#?W%!s+$W!s+$X!s+$Y!s+$Zp!#?4+]QF4Q=r!4u'$QD~!5D$6!s=$!5<8'SGf!s@1!55%'SGg!s=-!55&'SGhO2SGiO2!#@E&wQFy!{B;!+IM5!zI4@Q1CQ?j!-C`&Gj!zY+!'829!#JdV!#_t%!21z'PO3SG!2C~$SGlQ8!+t/'7O2SG!/38&SGn!s}GGmQ=FO3SGoQ8MQG!3RU'Gp!-B9D!uCW!u#%!-B-+Gq!ttG<|!3Se$Gr!tt2s!-ES\l!tGBQQ!3S]-SGt!/Y:baQ!2'u/Gu!u0Z!t4AU!v@$!xt,v!wVB!/Rd$!1qS'Gw!/7x~!xf-!,o,A!xX%!tf-y!tfz!3J8$!4oR'Gz!/9`1!#8}9u!s@<z!s@<t!s@<x!s@<y!s@<v!s@<w!s@;!#;\:sQGqO7!sE<pQGn!#;9&!s$-!0//,!+YIY!+Y7%SG{!#6k5!#R[$!+uU$1f0O2SG|f0O2!/`9&1Qf3!1w>$G|O2O2!sW0!&bS$G}f1!sW3HO2QG}!sW$1Gf6Q2:f3!3Xq%Q2<Q1Vf!%vy%<w!s[&7!1xL+!s@5H!s@02:f6f7O2f;!s6&!sw$7!sC+7!0A4&2:f8!tD$Q1GQBLQ!#n]&f!4=R$SG~!s|$!s>&29!0Ab&!sK%:!1|I$H0!sK+!ur%G~!+xz$7O2SH1!ul'QH1!s8%2f9!vG-H0Q!sJ'H!+zL$!s$4!%\L'!s+G!'I1'!s+$!/@A5SH3f0Q2!+k{$KQ41O2SH4!&+~'!$R%-Kf5f6p+04ip+04kp!-O>&Fp+05J!25K&i3\!+wX$0!+uz$\i3]!s7&!zB$3]i3^!s7&!zM$3^i3_!+yA%!+vm$_!wl+p!9+9$H5!s8$@Q1GQ4!s2%!,gm$!1m7$^!s+$e!w9,2IQ4!w0,!9,$'H6p,1S!w4-2d!sN+H6!uj+!w/'SH7!s/'8!s/'9eSH:QH9g03nZSH;!#~p+^!#~p'H<!#~p'H=Q6IQ7U!#YY%H;QH<!s8&!#Y_$H!%~v$!s:&7lQDqfm!$EYc!0c$'6IO2SH>!#6F%!$'D;!+kr$6I!,K~+SH?!tTb`Q1CQH>!'Ql'!t_&}O2SH@!t_F1QQ6I!'QE$6}!tg/A!#DJ@!#DM3!,B1=!2GX6SHB!uh+!#DiD!#:|W!#?Z$!2D~'!sjXQQ!$of/!#B-<!#:|S8T!#:|>W!#9d-SHC!#=&'!-{YD!#9f@!s+$!,k0:!#7[&1!#7O'1f0!#8{$4Q1GQ?MQ1Gf5!#7@+3!0R<$!s$,SHDQ!-|b0!#5n@!s+$Yf0QH7Q2J!5&t-!$8v%!-]u%5O8SHE!#5Q&`6!#5/$pB213`i3a!s6%!#ew$ai3b!s6%!,,j$bi3c!s6%!,-/$cSHF!#V'+F>!#U6;!#Td,!vN0!#TC=!z}Q8!#AK;:i!zmYP!#I-/!/Wd:5O6SHG!yr'!1G++!-|GJ!y`=Gf1!/62$!yT%0Q44!#?j$!y2%IQ!-|_6!xx38Q2@QH5!xg%7O5SHJ!xg%!x]%!xS%!xI%!x?%i3d!xO%!&>~$di3e!s6%!#l,$eQF@eSHK!%'x'HL!$888!#=+$M!s7%!tM$!$7c$HN!sJ,7S!#;7'7!85F%HO!sM&P!u^%!v7$y!yCE!#ue:t!#S0X!xj$!$3e+HQ!#w]X!$5l0H>O3SH!2RtI!#:&$R!+6j$HS!t^0O!#[{E!yt&!vW%:kf1!w=%f0!$3t$HT!wM&!$4V+IO2SHU!#Cs+!-l9%HV!sX$!wU'!z%,!0C?$@!#@F$!#\d$2SHW!yu%!t+'D!xw&XQ:kQ!xj+@D!xj%!xT'!#j2+;QH?Q!#;vR!#;EO!#8N-Z!#8N|HDQ?_!#7bRQ!#7=&!}T;SHY!#6m,J!#6m~!#6m%!#5%-e!#5%aHIQ!-Z,6!ux1!#4NA!s+$dp!#4:%KeSHZ!%35'H[!$8u8!zA%\!#4:-?VO2SH]!sJ,!#4:&HO!sB&^!#4/~!#4/I!$4q'H_!#4/XdQ8MQ!#3yI!#3k%Y!#3khqO2SH`!~N'rQ!#3`&HV!sB$!#3U;m!#3U0!#hf$!#3U'j!x:&bQ:kQ!x,+@j!#3U%^!#3U'!#o3%!#3U~!#3U3!-AlD!#3U_!-B10!#3Uic!#3U,R!#3U~!#3U5~!#3Ud!-?16!#3U]SeSHd!%9e'He!$:-8!zA%f!#3U-@]O2SHg!sJ,!#3U,!sB%h!#3U~!#3UH!$6&+Hi!#3UX}!#3US!tB+!#3U`A;O2SHj!v~&A<!#3U-A;!#3U<A7!#3U0!#tY$!#3U&A4!x:&lQ:kQ!x,+A4!#3U%h!#3U'!#t4%;i3f3SA!,9$$f!s+$!#t/$[Q=rQGfQGi!#rp/H:QH9QH;QH=Q7WQ7Z!#YK/!s8%!#YK0!s:%!#YK$i!#YKl7WO2SHm!#YKH7W!#Wb-n!#YKgm!#YK'!#Y@J7W!#Y@6oQHFQ!#K:4!#K/$!#Jz/X!#Jz+X!#FH%!#KI&q!}B~Q6UQ!#JMimO3SHr!#JMNr!#JM%s!#JMh!#JC4!y^%t!#JC+t!vy&u!#JC9Q!#J/-!#I|5XO2Q!wV'!#I|/nQHoQHYQ!#CZ4!#CO$!#CB/!xZ&H!#C^&v!xO~!xO$!#Bm_!xAI!x3&!#Bmc!#Bc/!x$&Hu!#Bc9Q!#BO-!#BD5!wu$vO!#BD4!wu%cQ!#;z4!#;o$!#;b/!wu,!#;b$w!wu~!wu$!#;5_!wuO!#;5d!#;'/!wu,!#;'8Q!#:o-!#:d5!wu$wO!#:d2p!#:]8gQGh!#:]<\Q7_!#:]0!s8$!#:]1!s:$!#:]$e!#:]fG?!#:RI\!#8t-x!#:RfG?!#:RT\!#:R6y!#:RK]!#:R+!-[G%Hz!#:R%{O!#:R~!#:RaG@!#:DMG@!#:D%|!#:DtGG!v`+GG!v`&}!#:9Y]O2Q!w='!#:9/xQHy!#:9K!xA&Hz!#:9%~O!#:9~!#:9a!x6JH|!#:9t!x$'H}!#:9Y!wu$~O!#:94!wu%!#:9I!wu,@]O2SI0O!#:9~!#:9a!wuP!#:9p!wu-!#:9X]O2Q!v|'!#:9@!#:0;`Q7c!#:00!s8$!#:01!s:$!#:0$d!#:0fBV!#:0I`!#8R,I1!#:0fBV!#:0T`!#:05I2!#:0Ka!#:0+a!#6N$I3!#:0$I4O!#:0~!#:0a!,xQI!,xC$!#M@w`O2SI5!v]+I!/uD%I6!#:,YaO2Q!w:'!#:,-I1QI2!#:,K!x>&I3!#:,$I7O!#:,~!#:,a!x3Q!#:,o!x$'I6!#:,Y!wu$7O!#:,3!wu&!#:,I!wu,!#:,$8O!#:,~!#:,a!wuP!#:,p!wu-!#:,X!wu$8O!#:,D!-Mv$QE]eQ=rQE^QF3!$V+0!6L`1!s:$!6S=+!#:k;qQ6l!#:k0!s8$!#:k1!s:$!#:k$W!#:kgj!#:kIq!#95-9!#:kgj!#:kTq!#:k6:!#:kKr!#:k+r!#74%;!#:k%<O!#:k~!#:kb!,e1H!,d{$!#:kwqO2SI=!#:k+=!v]&>!#:kYrO2Q!w:'!#:k/9QI:!#:kK!x>&I;!#:k%?O!#:k~!#:kb!x3P!#:kp!x$&I>!#:kY!wu$?O!#:k4!wu%!#:kI!wu,!#:k$@O!#:k~!#:kb!wuO!#:kq!wu,!#:kX!wu$@O!#:kD!#:,<sQ7u!#:,0!s8$!#:,1!s:$!#:,$V!#:,f?q!#:,Is!#8O-A!#:,f?q!#:,Ts!#:,6B!#:,K!#pU+7!#pU%I!03~%IDO!#:,~!#:,b!,`_H!,`Q$!#:,wsO2SIE!#:,+E!v]&F!#:,YtO2Q!w:'!#:,/AQIB!#:,K!x>&I!/h,%IGO!#:,~!#:,b!x3P!#:,p!x$&IF!#:,Y!wu$GO!#:,4!wu%!#:,I!wu,!#:,$HO!#:,~!#:,b!wuO!#:,q!wu,!#:,X!wu$HO!#:,DO4QE^!#Mn$bQF2g040:SIIQ1=Q!'IM$!'lY']!'lYbX!s1,W!'lY/Z!'lYHIJg040XSIKQCjQ3!uT%1QEaf<Q3HO1SILQ5`!u0$aO2SIMO6QEbQ!'jF$EAQ1=!'G5$f0QE7O3pB013U!sX'AO2QE?f0O6SINi3g1!-FA$g!v8$dQF1Q!v3&c!v3&IJQ!tW&L!tW&3Mf<Q3LO1SIO!s}&3MO2SIPO6QEd!tW&3M!tW/3M!tW+IPQEC!tO%Q!tJ-fQF0!tJ'e!tJ4O!tJ&!'I|%f<Q3OO1SIR!tO&!'J<&2SISO6QEf!tT&!s>&!tY/!'Jg'!t^%SITQISQEE!ta%U!ta-hQE~!ta'g!ta4R!ta&23f<Q3RO1SI!/xQ$=Q23O2SIWO6QEh!tW&23!tR/23!v,,WQEG!tJ%X!tJ-jQE}!tJ'i!tJ4T!wQ'Wf<Q3TO1SIY!wQ'WO2SIZO6QEj!wQ'W!wQ0W!tJ,ZQEI!tJ%[!tJ-lQE|!tJ'k!tJ4[!tJ']f<Q3[O1SI\!tJ']O2SI]O6QEl!tJ']!tJ0]!tJ,]QEK!tJ%^!tJ-nQE{!tJ'm!tJ4`!tJ'cf<Q3`O1SI_!tJ'cO2SI`O6QEn!tJ'c!tJ0c!tJ,`QEM!tJ%a!tJ-tQEzQEo!s2$pQEs!#Ys+E=!,cL%D!9QB-QE=!,[e%DvO5SIb!s@0!-,o$DpO5SIc!s@0!7#o+SId!sZ1!77c'SIe!s=-!70M'SIfO2SIgO2SIhO2SI!%1_IQG{Q!$tI&!$t>Bj!4C%'3p+05Gp+05K!4&c-3\!s+$]!s+$!x'%_QH9eSIj!#I]%!$q}'_!$q}'Ik!$q}'IlQ5[QDs!#I{$g041\SImQ1PQIkQ!0&%$!w1$Q@pQHYQHZO9!#Ixf!0ZWD!#Ix$5[!#HB+!#Iuf6Z!#IuS!5s6%!#Iu/!#?cJ?V!#<B$@m!#?c%n!#?c~!#?cb!,ieP!#?co!%d6,!#?cW!w/$!v|'!$4qCIbQI!$HP0!|<%!{_&lQ!/c7$1dQDvQA!#XH$dO9!ss:cQIh!ss6H;QIlQ3ZQDp!#Sh+Ik!s8&!#Sh$!t?$p!%{\&!#4T&Q@OQHFQHK!|zi!/vZD!|z%3Z!#R>-o!|}g;l!|}T3Z!#St6p!#N\Kl!y_&I!#N\%!$I;~Q!#N\b!%{}O!#N\p!%yw,!#N\XlO2QI!$Ha+!#N\+oQIp!#N\K!wu,!#5w$r!#5w~!#5wc!-BPO!#5wp!wu,!#N\X!wu$r!#5wJdQIg!#5&;1ZQ1f!#5&/!s8%!#al-_!s:&!#alm:n!#4vH1!#4v/s!#4vf:n!#4vS1!#4v7t!#alJ1[!#^5'1!63w%Iu!#al%!$Qm~Q!#alc!-2CHB!|_1O!#alfGD!vR+GD!vR&w!#aaX!wE$I!$Qx+!#aa+sQIt!#:'J!x3'Iu!#:'%xO!#:'~!#:'a!x$Q!$C\p!x$&Iw!#:'X!wu%xO!#:'4!wu%!#:'H!wu-!#:'$yO!#:'~!#:'a!wuP!$C\q!wu,!#:'W!wu%yO!#:'IeQIf!#:';7YQ7h!#:'/!s8%!#:'0!s:%!#:'$a!#Qwg!$jN$YO2SIz!#8`B8!&p''SI{!#:-fIz!#ttTY!#:-6|!#ttKg!#6Z'7g!#6Z%}!#:-%!$Qb~Q6!$jFjIzO3SJ0!|CH!s[%J!-fi$SJ1Q!#u8zYO2SJ2!vy+J!-g?$SJ3!#u8YgO2QI!$R<+!#:U+{QI|!#MZK!xZ&I}!#:U$J!$I9~Q!#:Ub!xAJ!x3&!#:Uo!x$'J3!#MZYgO2QJ!$H{+!#:U+!wu%!#MZI!wu,@]O2SJ5O!#:U~!#:Ua!wuP!#:Up!wu-!#MZX!wu$5O!#:UE!#[U;UQ7k!#[U0!s8$!#:L0!s:%!#:L$]!#:Lf=_!#MQH3U!#8k,J6!#:If=_!#[ITU!#:I5J7!#:IKi!#:I+i!#6N%8!#:I$J9O!#:I~!#:Ij=_O3SJ!-/&NJ!-/&$SJ;!#:Iz3UO2SJ<!#:I+!6a+$SJ=!#:IYiO2Q!wV'!#:I-J6QJ7!#:IK!xZ&J8!#:I%>O!#:I~!#:Ib!xAI!x3&!#:Ip!x$&J=!#:IY!wu$>O!#:I3!wu&!#:II!wu,!#:I$!$HY~Q!#:Ic!wuO!#:Iq!wu,!#:IX!wu$!$HY+!$WOB!$WS$pe!#~,&q!$0U/^!$0UbY!$0`3!+[L,!$0UEJ@!$#\&f!uI$1QErf=Q3f!1Wg%=QErO2O6QEs!$#V%ER!$#V-E8!$0J2RO2QEQf0!&1h%gO4i3h2_H!sL$hQ=rQExQEyQEu!&8~6e!+{-&Q=C!7|6+Do!wj$!%sk'!&9N~!&9NDg0432!:i1'=Q!tv-r!tv3e!+|T&Q=V!sN-u!sN2!&:H,!zz&!s%%!}h4@Q1C!0,m4BO4!0,t'8sf3Q;dO4O4SJA!~?+!&-#W!/xL$kQ<jO3SJBQ!&3$+4O2SJ!/Xi&SJD!&/7_JCQ6YQJB!su+E!su+HG!&#:UW!vb02:QG}f0O2!5?%'3f2O2SJFO2f5!%zZEWf0Q!+Y~1!+e$,6:!+zL;1Rp+067p+066O2!s,%!+ZU,_!+n^4!sU+!}|%69O1fNfk!|Z%!&=d~!&=dc!40$%i3!7o1&!;<>$3!t$%Oi3j3Hc'!~c$j!+\}$f:f1g043cSJGf1Q!@7~%!@9W<!@9D'!@91/p!#52/3rQ6^f0O5O2i3k2Hr!t?$k!y+$0O4!s$Ii3l3Hm!uM$3!u}$30i3m4__r!%P|$m!s{$li3n4Hinv!s4$n!%r{$n211100001012!s/$00!sF$0i3o3Hf!t^%o!sSEp2H!{>$3p!sRC!uR$3!sL'0!sL-124000i3q1!xe$3qi3r5Hacc!uQ%ri3s4Hac!uK%si3t4Hso!xl$3ti3u3Hf!%Sj$ui3v3Hv!s3%vi3w5Hpin!sk%wi3x4Hsc!%st$xi3y4Hsc0!s4$yi3z2Lt!tu$!45;$2:Q9?!#:?%=O1O2SJHQ!63e+!7XI%!424,!42F'!7Vj4!42|'!436'!43H&!43Z'!7U0-6]Q:5Q:1Q:9O4SJ!45S&!44d+?Q:JO3SJ!s'$KO3SJLO3SJMO3SJNO3SJOO3SJPO3SJQO3SJRO3SJSO3SJTO3SJUQ!7/T1J!6Vi1vQJSQ!6_H1JRQ!6WG1JQ!6WG2JPQ!6Eo1JOQ!67<1JNQ!6#-1JMQ!5m21JL!5m2K<\Q<]Q!5hx3<aQ<cQ!5g,~!5g,yQ!%_o-1!&&},<e!5fc@!#<Q&!#<g'Df5Q!3X>$SJV!#<JB!5KDD!5J}D!5J^E!5c{]!#><@PQ6Y!3V?+SJ!1ev-!5b_-!#=4Q!5HqT!2RW+<f4!3Cm$JXQ1GQ=7!s9$f5O2SJY!&'-$!6p>&!13'7!s+5!#>/6!5H7`!,#A$p!5`P:!5H7~!5H7i!4Fd8<xeQ!5_5/JIQJK!#3>$Q!5^~%:f!5}a&?O!,/4&!5^~~!5^~}!5^nD@R!%j%+R!{mOQ!#Er-8g!#Ed$ZQ2:Q<~f3!zs-!z[2f!63j,p!5O9'!5]r~!5]rm!5]g~!5]gv!#4981!1#9/!05S,<hO4!#N'`!1r~$!$uL'!#7{B!3X2~!3X2'!#919<nQ!5[j0!sdQpQ<m!sd-!5[5-!#9D^!3Wq=B!5tiHJZ!1t`+1Gf=Q=!&N=$f?!0JB%!@x$0Q1R!&Nd$SJ[O2Q2<QJ[!#9nJ!#9tG!5t,F!tW$!~u+!#]s$!4E=$VO!5t'B!#3U8p!5[j4Gp+05HOA!wQ$!#3n~!#3nc!5[j$:Q=?Q=>O!4Y73JI!5'F2JJQ!4wG/?Q:JQ=UQ!4YG>Q!4Y>9JUO3O4SJ\eQJ\Q!4Y9$!4Y%>?!#KL2JIQ!4WQ-SJ]!4WM5J]O4SJ^eQJ^Q!4O}'>8Q>NQ!4?+-!48|-!4,u-!3|%-!3l=7!3h<~!3h<~CQ!3{d,!#Hm~!#Hm~!#Hm'8^Q!#H@/!3fo-!#H@kB!3fgB!#HI'JXQ1Gf<QJY!#_/$5!3faH!#H,O!#51$!#5'&!#4H$!6%vF!,R3$!3fA:J!8P1&!s+$!'ZD~!'ZD`!3\#1!3V{%Q!3TD%!3RT&Q!3P/E3Z!3P/$J_!3No$J`O4SJaQ1GQ!3OU$?<!3M'$JbO2SJcO2Q!3:m$JaQJc!t3$uQ?XQ@8Q!3,c&@ZQ!3,/-J_O!2b?4J`!19c<J`O3SJd!19c'Jd!19c4Ja!3,/&JbQ!2p$'5sQ?t!4c4-!19p3!19e-J`!s8'!19e,!19B+SJeO4SJfeQJ!048-!15O&!150'!14d'!14E'!13~'!13_'!13@'!11P'!109'APQAYO3SJgO3SJhO3SJiO3SJjO3SJkO3SJlO3SJmO3SJnO3SJoQ!0V:1JnQ!0Lo1JmQ!0>q1JlQ!06N1JkQ!0/U1JjQ!0#+1JiQ!/x>1Jh!/V^0TQJgQ!/>?/PQAYQB{Q!/,68Q!/,#7JoO3SJpO3SJqeQJqQ5`QCAQJpO!/+w%!-P+2!-w~:6]Q!-w~0JrQ3!-vx:!-wc>!-wX>!-wM0!-wB0!-w70!-v?0CQQ!-uh8SJs!-Y4/CVQJeO5O7Q!v2%tdQJtQ!-t>3JrQJs!sY&Jep+05IQ!-s&;Q!-r}%:O1SJuQ!-mh'!-r}?!-ru'!-rm'!-re'!-r]'!-rU'!-rM'!-rE'!-oJ+!-r29NQ9SO!s4/T!t[,!-qa&!-qY'!-qQ>!t-&!-obOJvQ!-nk%QCHQ!-dP4J_Q!-dP5!-d5-O3QCq!s9'Q!-`5$!-c]'!-cL'!-bb'CuQ!-_},9SJwQJ]!{t&5`Q!-_d3J!#CE&x!{m&zQ!-__1!xp%!yQ0}!yQ$SJyQ!-_T+Jx!-_T$Q!-[j5JpQ!-Yu6!t$%Jy!-Yu6QD9QD7QD:QJwO1SJz!-Yk7QD<QD=QJzO!-YW'J{Q!-Y73Q!-Y20Jw!,zh2!-Xp6QDC!tJ&|!,w$'7!sj&F!s@&}O!-XaHDHQ!u80J{Q!-VsB!ts5!-VY7!tk-!-VY%!tc:!-/bM!-V?0;!-V?&J~O4Q!-QYJDP!uh5!-OkA!uh5!-OQ7!uh-!sb&!uh4!tR'SQJz!-Mz,J{Q!-MfB!tR5!-Mf7!tR-!-Mf%!tR2!w4OUQ!vx%!-HfCDYQJz!-G7,J{Q!-Fr?D[!uF6!-E%7!uF-!-E%%!uF3!t@,!-Dm>D^!t@6!-C>7!t@-!-C>%!t@0!v^O_!v^&!->ACJ{Q!-=|?Dc!u46!-<37!u4-!-<3%!u41!-<30De!s~6!-:\7!s~-!-:\%!s~-!v2Of!v2&!-5_KDi!tr6!-3n4Dk!tr/!-2?%!tr0!tT1!sf'!-2?$:O1SK0p!-<:'O4SK1f!-0aIDyQJu!tI+!-/2%!/+8'!tN8!--u-!tF%!-/7$!--T0K1!--T/;QK0!--T&:O!--T1;!--T'K0!--T=:!--T,:!--T$K0!--T'K0Q!--T1!--:0p!--S'O4pB!-,c&;!-,c3!-,I0!%EC$!u~'!-+{LE2!yB%!-#~`!-#d0;!-#d+!,yC4!uU%!,yE:!,y'0!uK$\!sr'1GQ!,xJVp!-'`+!,xLG!sV$!,xN2!sk+!,xP@!sb%!:P-25\!,xT7!s@&!s<$L!sV3!s<$!9G@4\!u~&!vW$!,wk$!,wN$!,w6$!,vv$!,v^$!,vF$!,v4&p!-/g&!,uA/!,u/3!sM$!,u1,!,tl,!,t=L!w|%!,t??!$C[$!xH-!,tA+!uw&SK!vN%!xZNp!,'Y0O<SK!vf%!x`F[O8SK!1j<&!xc-!sq$Y!xcD[!xc5[!,tO%K!%Dk$!xf1[O3SK!<Ec$L!s\3SK7Q!xl9[O4SK!zX$!,s~$!,sf$!,sI$!,s1$!,rq$!,rY$!,rA$!,r/&!vu%1Q!,q_,K9!sG$!,qM2!x,%!,qO'SK:Q!,q5,K;QEyO2SK<O2SK=O2SK>O2SK?O2SK@O2SKAO2SKBO2SKCO2SKDO2SKEO2SKFO2SKGO2SKHO2SKIO2SKJO!,p^%K2QKJQF;!s2$3QKIp+05V!s4$4QKHp+05U!s4$5QKG!'j}F!xr$pB!'SmHK6QKF!s|KY!s|L7QKEQ!%Jp&!x0$!9qo95[!'To-KK!sB3!'Tq+KL!s?0!'Ts+KMO2SKN!%J:1H:QH9fm!tb$!$v03KKQKN!sU6i!sU:LQKM!sU6e!sU6!sL5d!sL5!#_%%K7e!t,$8QKD!vL3!9No5[!&%7?fW!t\HV!t\7QK8!%[u&KCQ!%[p1!%QH$Jv!%Z<-QILQ!%Z&&I!0wk$!%YL&KB!%YL8Jv!%YL-QIOQ!%Y:&!%Xi1KA!%Xi8Jv!%Xi3QIRQ!%XR&!%Wt1K@!%Wt8Jv!%Wt-QIVQ!%Wb&!%W91K?!%W98Jv!%W9-QIYQ!%W#&!%VV1K>!%VV8Jv!%VV-QI\Q!%VD&!%Us1K=!%Us8Jv!%Us-QI_Q!%Ua&!%U8-K9QK<QEo!#sK~!#sKe!#oJ+!$1p2!$RTD!$Po,!sH;!$R0+!$Q9f<f0QG}!$\h%Ff1!$Q0P3ep+067!-6]-\!-A-06!>v;++064p+063!s@,fKfh!$PQ~!$PQiOp!$P+$=rQK;!$[i%=rQK:QEw!#5</\!9l-95\!%[K-KO!s?0!$Fo&XO5SKP!#8C1IjQH9f!{k%!#7l4OQKP!sU6]pB!$tMDf\!sL5!#7j$:!$aJ'!5Qi&!$_s$JvQ3h!#4]0f=Q3hO1!#4a%wQ!%f50!%er%U!$_Z-!vi$h!$So+Q!$SjC!Adc%!$SI-p!$SCU!tO$!$S<%!s+$!$S4%p!$S+Gp!$R}Gp!$Rwg!tl$!zD$3!zD$3!$R0$t!s+$u!s+$v!s+$w!s+$x!s+$yi3{2Ge!t0${f0O1n200213U!t'%2!t4$!s'$i3|2b!t3%|!s+$U!#W7M!#Io%p!4KJ$7p!4U9$!9k96=Q9?!9k&4!#J8$?!-Q4^=!-Q4>!>tFL9?O!-VyM9@!s2$!-Vj:!>t75J!-G=$!-O2/<zp+05!>stE5!>stoei3}3HB!$XY$}i3~3HB!xo%~!xiY!;%p%5!;%p85;Q92!9pm:!;%a^5!;%a>5!;%aL92O!-\dV;O1!uO$Q!xx?!;%a892!sj,!#V<%!y/093p+05!;%UE5!;%Uoei403F!<xk$40i413F48pB0141i423F7!sP$42!#5$>2130i433F24!sS$3i443F56!s3$4!s`+0!#5b8i453F6!s`%5!t5E63F8!to%6i474F12!s4%7!$c?C484F13!td%8!sTE93F8!s3$49!tdE:3X!vb&:i4;3X!vb&;i4<3X!vb&<!smE=3X!vb&=i4>3X!vb&>!vbE?3X!vb&?!t5E@3X!vb&@i4A4X!vb'A!v4EB4X!vb'B!sTEC3X!vb&C!tdED4Q1!=#H$4Di4E3Q3!vV%Ei4F4Q15!s4%F!#;|'!v&<G3_H!tD%G!sSC!s+$h!sL?!tj%H3_H7!sy$Hi4I4Q20!vP%I!#=Z6!t\1J4Q2!s4%4J!sTEK4Q19!u`%K!v~EL3_H!wS%L!t%EM3_H5!sS$M!t$EN3_H!yf%N!sSEO3_H3!sS$O!tUEP3_H!uW%P!sSEQ3_H1!sS$Q!tUCp!x_1!sL>!x_,!zK;!sr%i4R4HSPL!s4$R!yakS3C!1jl$4Si4T3C!#3>%T!s+%i4U3MZm!s3$Ui4V2T6!s2$V!vP%i4W2A!x`%W!{oEX2A!x_%X!u3G!w%,!sL@!w%R!xJ=Y2A!xI%Y!sREZ2A!tL%Z!sR?!x%+Pi4[3SST!s3$[!t,E\3SPB!sS$\!uTG!vH-1!vH~!vH+]3SSS!sy$]!sSE^3RTC!sS$^!vJHOi4_2MP!s2$_!t,E`2M!tY%`!uzHP!vn~!vn\a3Hsc!sy$a!sS'!#:5<b2H!vm%bi4c3HGR!s3$ci4d2MF!s2$d!t@Ee3HAG!sS$e!sSEf3HRD!sS$f!sSEg3HR!tn%g!sSC!sF+!~=?N!sLHO!sLHP!sLH!xk~!xk1!x>%h3HS!#:K$hi4i3HRZ!s3$i!tzCi4j2H!#3'$j!yL+!#84;k4WlbspB214ki4l3HHI!s3$li4m3Hfl!s3$mi4n3HFK!s3$ni4o3HKF!s3$oi4p3HIN!t=$pi4q4HOU!#4}$q!twEr5Hstrm!sU$r!yYEs3H!#5T%s!sSEt3HH!z[%t!sSEu3HP!#:X$u!sSEv2HW!sR$v!sREw2H!#44$w!sREx3Hsp!sS$x!y4Ey2Hl!sR$yi4z2H!#3+$zi4{3Hpb!s3${i4|3Hp!zT%|i4}3P2!#DI$}i4~3P1!#:s$~i503P18pB0150i512P2!s2$1i523H4!sf$52i533HX!s@%3i543HX!sf$54i553HX!sM%5i564H144!s4$6i574HFR!{+$57i583HAF!s3$8i593HDI!s3$9i5:1!u8$5:i5;3lft!s3$;i5<5regs!t'%<i5=1Y!s1$=pB012xi5>2m!tU%>i5?4regs!s4$?o").
Qed.

End Walk.
End FXG.
